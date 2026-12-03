# -*- coding: utf-8 -*-
"""
Telegram bot hosting service (Render-ready).

সব গোপন তথ্য (token, Binance key) environment variable থেকে পড়া হয়,
কোডে কিছু লেখা নেই।
"""
import atexit
import hashlib
import hmac
import html
import logging
import os
import re
import resource
import shutil
import signal
import sqlite3
import subprocess
import sys
import time
import uuid
from datetime import datetime, timedelta
from threading import Lock, Thread

import requests
import telebot
from flask import Flask
from telebot import types

# ---------------------------------------------------------------------------
# Configuration (environment variables)
# ---------------------------------------------------------------------------


def require_env(name):
    value = os.environ.get(name, "").strip()
    if not value:
        raise SystemExit(f"Environment variable missing: {name}")
    return value


BOT_TOKEN = require_env("BOT_TOKEN")
OWNER_ID = int(require_env("OWNER_ID"))
OWNER_USERNAME = os.environ.get("OWNER_USERNAME", "")
UPDATE_CHANNEL = os.environ.get("UPDATE_CHANNEL", "https://t.me/")
BINANCE_API_KEY = os.environ.get("BINANCE_API_KEY", "")
BINANCE_SECRET_KEY = os.environ.get("BINANCE_SECRET_KEY", "")
BINANCE_PAY_ID = os.environ.get("BINANCE_PAY_ID", "")
USDT_BDT_RATE = float(os.environ.get("USDT_BDT_RATE", "120"))
DATA_DIR = os.environ.get("DATA_DIR", "./data")  # Render-এ /data (persistent disk)
PORT = int(os.environ.get("PORT", "10000"))

ALLOWED_EXT = {".py", ".js"}
MAX_UPLOAD_BYTES = 512 * 1024
SCRIPT_MEMORY_BYTES = 512 * 1024 * 1024
ADMIN_FILE_LIMIT = 999
DEFAULT_SUB_FILE_LIMIT = 5
SAFE_NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_\-. ]{0,80}$")

UPLOAD_DIR = os.path.join(DATA_DIR, "uploads")
DB_PATH = os.path.join(DATA_DIR, "bot.db")
os.makedirs(UPLOAD_DIR, exist_ok=True)

logging.basicConfig(
    level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s"
)
log = logging.getLogger("host")

bot = telebot.TeleBot(BOT_TOKEN, parse_mode="HTML")
app = Flask(__name__)


def esc(value):
    return html.escape(str(value))


# ---------------------------------------------------------------------------
# Database
# ---------------------------------------------------------------------------
DB_LOCK = Lock()


def db_exec(sql, params=(), fetch=False):
    with DB_LOCK:
        conn = sqlite3.connect(DB_PATH, check_same_thread=False)
        conn.row_factory = sqlite3.Row
        try:
            cur = conn.execute(sql, params)
            rows = cur.fetchall() if fetch else None
            conn.commit()
            return rows
        finally:
            conn.close()


def init_db():
    statements = [
        "CREATE TABLE IF NOT EXISTS users (user_id INTEGER PRIMARY KEY)",
        "CREATE TABLE IF NOT EXISTS admins (user_id INTEGER PRIMARY KEY)",
        """CREATE TABLE IF NOT EXISTS plans (
            plan_id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            file_limit INTEGER NOT NULL,
            price_usdt REAL NOT NULL,
            price_label TEXT NOT NULL,
            duration INTEGER NOT NULL,
            buy_link TEXT)""",
        """CREATE TABLE IF NOT EXISTS subscriptions (
            user_id INTEGER PRIMARY KEY,
            plan_name TEXT,
            file_limit INTEGER,
            expiry TEXT NOT NULL)""",
        """CREATE TABLE IF NOT EXISTS user_files (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            file_name TEXT NOT NULL,
            UNIQUE(user_id, file_name))""",
        """CREATE TABLE IF NOT EXISTS pending_payments (
            user_id INTEGER, plan_id INTEGER, paid REAL,
            PRIMARY KEY(user_id, plan_id))""",
        "CREATE TABLE IF NOT EXISTS used_txids (tx_id TEXT PRIMARY KEY)",
        "CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT)",
    ]
    for sql in statements:
        db_exec(sql)
    db_exec("INSERT OR IGNORE INTO admins (user_id) VALUES (?)", (OWNER_ID,))


def get_setting(key, default=None):
    rows = db_exec("SELECT value FROM settings WHERE key=?", (key,), fetch=True)
    return rows[0]["value"] if rows else default


def set_setting(key, value):
    db_exec(
        "INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)",
        (key, str(value)),
    )


def is_locked():
    return get_setting("locked", "0") == "1"


# ---------------------------------------------------------------------------
# Users, admins, subscriptions
# ---------------------------------------------------------------------------
def register_user(uid):
    db_exec("INSERT OR IGNORE INTO users (user_id) VALUES (?)", (uid,))


def is_admin(uid):
    if uid == OWNER_ID:
        return True
    rows = db_exec("SELECT 1 FROM admins WHERE user_id=?", (uid,), fetch=True)
    return bool(rows)


def active_subscription(uid):
    rows = db_exec(
        "SELECT plan_name, file_limit, expiry FROM subscriptions WHERE user_id=?",
        (uid,),
        fetch=True,
    )
    if not rows:
        return None
    expiry = datetime.fromisoformat(rows[0]["expiry"])
    if expiry <= datetime.now():
        return None
    return {
        "plan": rows[0]["plan_name"],
        "limit": rows[0]["file_limit"],
        "expiry": expiry,
    }


def file_limit(uid):
    if uid == OWNER_ID:
        return float("inf")
    if is_admin(uid):
        return ADMIN_FILE_LIMIT
    sub = active_subscription(uid)
    return sub["limit"] if sub else 0


def grant_subscription(uid, plan_name, limit, days):
    """মেয়াদ থাকলে তার ওপর যোগ হবে, না থাকলে আজ থেকে শুরু।"""
    now = datetime.now()
    current = active_subscription(uid)
    base = current["expiry"] if current and current["expiry"] > now else now
    expiry = base + timedelta(days=days)
    db_exec(
        "INSERT OR REPLACE INTO subscriptions (user_id, plan_name, file_limit, expiry)"
        " VALUES (?, ?, ?, ?)",
        (uid, plan_name, limit, expiry.isoformat()),
    )
    return expiry


def blocked(uid):
    return is_locked() and not is_admin(uid)


# ---------------------------------------------------------------------------
# Plans and price parsing
# ---------------------------------------------------------------------------
def parse_price(text):
    """'500 BDT' -> (4.17, '500 BDT'), '5 USDT' -> (5.0, '5 USDT')"""
    upper = text.upper()
    match = re.search(r"\d+(?:\.\d+)?", upper)
    if not match:
        return None, None
    value = float(match.group())
    if any(tag in upper for tag in ("BDT", "TK", "TAKA")):
        return round(value / USDT_BDT_RATE, 2), f"{value:g} BDT"
    return round(value, 2), f"{value:g} USDT"


def get_plan(plan_id):
    rows = db_exec("SELECT * FROM plans WHERE plan_id=?", (plan_id,), fetch=True)
    return rows[0] if rows else None


def all_plans():
    return db_exec("SELECT * FROM plans ORDER BY plan_id", fetch=True)


# ---------------------------------------------------------------------------
# Binance Pay verification
# ---------------------------------------------------------------------------
def verify_binance_order(order_id):
    """
    Binance account-এর Pay হিস্টোরিতে order_id আছে কি না দেখে।
    Returns: (ok, amount, currency_or_error)
    """
    if not BINANCE_API_KEY or not BINANCE_SECRET_KEY:
        return False, 0.0, "Binance API কনফিগার করা নেই।"

    query = f"timestamp={int(time.time() * 1000)}"
    signature = hmac.new(
        BINANCE_SECRET_KEY.encode("utf-8"), query.encode("utf-8"), hashlib.sha256
    ).hexdigest()
    url = (
        "https://api.binance.com/sapi/v1/pay/transactions"
        f"?{query}&signature={signature}"
    )
    try:
        resp = requests.get(
            url, headers={"X-MBX-APIKEY": BINANCE_API_KEY}, timeout=10
        )
    except requests.RequestException as exc:
        log.error("Binance request failed: %s", exc)
        return False, 0.0, "Binance-এর সাথে যোগাযোগ করা যায়নি।"

    if resp.status_code != 200:
        log.error("Binance API %s: %s", resp.status_code, resp.text[:300])
        return False, 0.0, "Binance API থেকে সঠিক উত্তর পাওয়া যায়নি।"

    data = resp.json()
    items = data.get("data", []) if isinstance(data, dict) else data
    for item in items or []:
        ids = {
            str(item.get("orderId", "")).strip(),
            str(item.get("transactionId", "")).strip(),
        }
        if order_id in ids:
            # TODO: Binance response-এর receiver/দিক (incoming) ফিল্ড দিয়ে
            # BINANCE_PAY_ID মিলিয়ে নিন, যাতে নিজের পাঠানো লেনদেন গ্রহণ না হয়।
            amount = float(item.get("amount", 0) or 0)
            currency = str(item.get("currency", "USDT")).upper()
            return True, amount, currency
    return False, 0.0, "এই Order ID টি Binance Pay হিস্টোরিতে পাওয়া যায়নি।"


# ---------------------------------------------------------------------------
# Files
# ---------------------------------------------------------------------------
def user_dir(uid):
    path = os.path.join(UPLOAD_DIR, str(uid))
    os.makedirs(path, exist_ok=True)
    return path


def user_files(uid):
    return db_exec(
        "SELECT id, file_name FROM user_files WHERE user_id=? ORDER BY file_name",
        (uid,),
        fetch=True,
    )


def resolve_file(fid):
    """file id -> (owner_id, file_name) বা None"""
    rows = db_exec(
        "SELECT user_id, file_name FROM user_files WHERE id=?", (fid,), fetch=True
    )
    if not rows:
        return None
    return rows[0]["user_id"], rows[0]["file_name"]


def can_manage(uid, owner_id):
    return uid == owner_id or is_admin(uid)


# ---------------------------------------------------------------------------
# Running user scripts
# ---------------------------------------------------------------------------
running = {}  # (owner_id, file_name) -> {"proc", "log"}
RUN_LOCK = Lock()
pending_installs = {}  # token -> (owner_id, file_name, package)


def limit_child_resources(memory_bytes):
    def apply():
        resource.setrlimit(resource.RLIMIT_AS, (memory_bytes, memory_bytes))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_NOFILE, (128, 128))

    return apply


def child_env(folder):
    # বটের token/API key যাতে স্ক্রিপ্টের environment-এ না যায়
    return {
        "PATH": os.environ.get("PATH", ""),
        "HOME": folder,
        "LANG": "C.UTF-8",
        "PYTHONUNBUFFERED": "1",
    }


def is_running(owner_id, file_name):
    key = (owner_id, file_name)
    with RUN_LOCK:
        info = running.get(key)
        if not info:
            return False
        if info["proc"].poll() is None:
            return True
        info["log"].close()
        del running[key]
        return False


def start_script(owner_id, file_name):
    if is_running(owner_id, file_name):
        return False, "ফাইলটি ইতিমধ্যে চলছে।"

    folder = user_dir(owner_id)
    path = os.path.join(folder, file_name)
    if not os.path.exists(path):
        return False, "ফাইল পাওয়া যায়নি।"

    if file_name.endswith(".py"):
        cmd = [sys.executable, file_name]
        memory = SCRIPT_MEMORY_BYTES
    else:
        node = shutil.which("node")
        if not node:
            return False, "এই সার্ভারে Node.js নেই, তাই .js ফাইল চালানো যাচ্ছে না।"
        cmd = [node, file_name]
        memory = 1024 * 1024 * 1024

    log_path = os.path.join(folder, file_name + ".log")
    logf = open(log_path, "w", encoding="utf-8", errors="ignore")
    proc = subprocess.Popen(
        cmd,
        cwd=folder,
        stdin=subprocess.DEVNULL,
        stdout=logf,
        stderr=subprocess.STDOUT,
        env=child_env(folder),
        start_new_session=True,
        preexec_fn=limit_child_resources(memory),
    )
    with RUN_LOCK:
        running[(owner_id, file_name)] = {"proc": proc, "log": logf}
    return True, f"PID {proc.pid}"


def stop_script(owner_id, file_name):
    with RUN_LOCK:
        info = running.pop((owner_id, file_name), None)
    if not info:
        return
    try:
        os.killpg(info["proc"].pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    info["log"].close()


def read_log(owner_id, file_name, limit=3500):
    path = os.path.join(user_dir(owner_id), file_name + ".log")
    if not os.path.exists(path):
        return ""
    with open(path, "r", encoding="utf-8", errors="ignore") as f:
        return f.read()[-limit:]


PACKAGE_MAP = {
    "telebot": "pyTelegramBotAPI",
    "telegram": "python-telegram-bot",
    "cv2": "opencv-python",
    "bs4": "beautifulsoup4",
    "PIL": "Pillow",
    "dotenv": "python-dotenv",
}
MISSING_MODULE_RE = re.compile(r"No module named '([A-Za-z0-9_.]+)'")


def watch_start(chat_id, owner_id, file_name, fid):
    """চালুর কিছুক্ষণ পরে এরর থাকলে ব্যবহারকারীকে সাহায্যের বাটন দেখায়।"""
    time.sleep(4)
    if is_running(owner_id, file_name):
        return
    text = read_log(owner_id, file_name)
    if not text.strip():
        return

    markup = types.InlineKeyboardMarkup()
    match = MISSING_MODULE_RE.search(text)
    if match:
        module = match.group(1).split(".")[0]
        package = PACKAGE_MAP.get(module, module)
        if not re.fullmatch(r"[A-Za-z0-9._\-]+", package):
            return
        token = uuid.uuid4().hex[:12]
        pending_installs[token] = (owner_id, file_name, package)
        markup.add(
            types.InlineKeyboardButton(
                f"📦 Install {package}", callback_data=f"inst|{token}"
            )
        )
        msg = f"⚠️ <b>{esc(file_name)}</b> চালু হয়নি।\nমডিউল মিসিং: <code>{esc(package)}</code>"
    else:
        msg = f"⚠️ <b>{esc(file_name)}</b> বন্ধ হয়ে গেছে। লগ দেখুন।"
    markup.add(types.InlineKeyboardButton("📄 Logs", callback_data=f"log|{fid}"))
    bot.send_message(chat_id, msg, reply_markup=markup)


# ---------------------------------------------------------------------------
# Keyboards
# ---------------------------------------------------------------------------
USER_MENU = [
    ["📤 Upload File", "📁 My Files"],
    ["💳 Plans", "📊 My Status"],
    ["📢 Updates Channel", "👑 Owner"],
]
ADMIN_EXTRA_ROW = ["🛡 Admin Panel"]


def main_menu(uid):
    rows = USER_MENU + ([ADMIN_EXTRA_ROW] if is_admin(uid) else [])
    markup = types.ReplyKeyboardMarkup(resize_keyboard=True)
    for row in rows:
        markup.row(*[types.KeyboardButton(text) for text in row])
    return markup


def admin_panel_markup():
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.add(
        types.InlineKeyboardButton("➕ Add Plan", callback_data="adm|planadd"),
        types.InlineKeyboardButton("🗑 Delete Plan", callback_data="adm|plandel"),
    )
    markup.add(
        types.InlineKeyboardButton("💎 Add Sub", callback_data="adm|subadd"),
        types.InlineKeyboardButton("❌ Remove Sub", callback_data="adm|subrm"),
    )
    markup.add(
        types.InlineKeyboardButton("👑 Add Admin", callback_data="adm|adminadd"),
        types.InlineKeyboardButton("➖ Remove Admin", callback_data="adm|adminrm"),
    )
    markup.add(
        types.InlineKeyboardButton("📣 Broadcast", callback_data="adm|broadcast"),
        types.InlineKeyboardButton("🔐 Lock/Unlock", callback_data="adm|lock"),
    )
    markup.add(types.InlineKeyboardButton("📊 Stats", callback_data="adm|stats"))
    return markup


def file_actions_markup(fid, owner_id, file_name):
    markup = types.InlineKeyboardMarkup(row_width=2)
    if is_running(owner_id, file_name):
        markup.add(types.InlineKeyboardButton("🛑 Stop", callback_data=f"stop|{fid}"))
    else:
        markup.add(types.InlineKeyboardButton("▶️ Start", callback_data=f"start|{fid}"))
    markup.add(
        types.InlineKeyboardButton("📄 Logs", callback_data=f"log|{fid}"),
        types.InlineKeyboardButton("🗑 Delete", callback_data=f"del|{fid}"),
    )
    return markup


def ask_next(chat_id, text, handler, *args):
    msg = bot.send_message(chat_id, text)
    bot.register_next_step_handler(msg, handler, *args)


# ---------------------------------------------------------------------------
# Commands and user menu
# ---------------------------------------------------------------------------
@bot.message_handler(commands=["start"])
def cmd_start(m):
    uid = m.from_user.id
    register_user(uid)
    if blocked(uid):
        bot.send_message(m.chat.id, "⚠️ বট সাময়িকভাবে বন্ধ আছে।")
        return

    sub = active_subscription(uid)
    if uid == OWNER_ID:
        status = "👑 Owner"
    elif is_admin(uid):
        status = "🛡 Admin"
    elif sub:
        days_left = (sub["expiry"] - datetime.now()).days
        status = f"💎 {esc(sub['plan'])} ({days_left} দিন বাকি)"
    else:
        status = "🆓 কোনো সক্রিয় প্ল্যান নেই"

    limit = file_limit(uid)
    limit_text = "সীমাহীন" if limit == float("inf") else str(limit)
    bot.send_message(
        m.chat.id,
        f"✨ <b>স্বাগতম, {esc(m.from_user.first_name)}!</b>\n\n"
        f"🆔 ID: <code>{uid}</code>\n"
        f"🔰 স্ট্যাটাস: {status}\n"
        f"📁 ফাইল: <code>{len(user_files(uid))} / {limit_text}</code>\n\n"
        "নিচের মেনু থেকে বেছে নিন।",
        reply_markup=main_menu(uid),
    )


def show_plans(chat_id):
    plans = all_plans()
    if not plans:
        bot.send_message(chat_id, "ℹ️ বর্তমানে কোনো প্ল্যান নেই।")
        return
    bot.send_message(chat_id, "💳 <b>উপলব্ধ প্ল্যানসমূহ:</b>")
    for p in plans:
        text = (
            f"📦 <b>{esc(p['name'])}</b>\n"
            f"📁 ফাইল সীমা: <code>{p['file_limit']}</code>\n"
            f"⏱ মেয়াদ: <code>{p['duration']} দিন</code>\n"
            f"💰 দাম: <code>{esc(p['price_label'])}</code> "
            f"(≈ <code>{p['price_usdt']} USDT</code>)"
        )
        markup = types.InlineKeyboardMarkup()
        markup.add(
            types.InlineKeyboardButton(
                f"🛒 Buy {p['name']}", callback_data=f"plan|{p['plan_id']}"
            )
        )
        bot.send_message(chat_id, text, reply_markup=markup)


def show_my_files(m):
    uid = m.from_user.id
    files = user_files(uid)
    if not files:
        bot.reply_to(m, "📂 আপনার কোনো ফাইল নেই।")
        return
    markup = types.InlineKeyboardMarkup(row_width=1)
    for f in files:
        state = "🟢" if is_running(uid, f["file_name"]) else "🔴"
        markup.add(
            types.InlineKeyboardButton(
                f"{state} {f['file_name']}", callback_data=f"file|{f['id']}"
            )
        )
    bot.reply_to(m, "📁 <b>আপনার ফাইলসমূহ:</b>", reply_markup=markup)


def show_upload_help(m):
    uid = m.from_user.id
    if blocked(uid):
        bot.reply_to(m, "⚠️ বট সাময়িকভাবে বন্ধ আছে।")
        return
    if file_limit(uid) <= 0:
        markup = types.InlineKeyboardMarkup()
        markup.add(types.InlineKeyboardButton("💳 Plans", callback_data="viewplans"))
        bot.reply_to(
            m,
            "❌ আপলোড করতে প্রথমে একটি প্ল্যান কিনুন।",
            reply_markup=markup,
        )
        return
    bot.reply_to(
        m,
        f"📤 <code>.py</code> বা <code>.js</code> ফাইল পাঠান।\n"
        f"সর্বোচ্চ আকার: {MAX_UPLOAD_BYTES // 1024} KB",
    )


def show_status(m):
    uid = m.from_user.id
    sub = active_subscription(uid)
    limit = file_limit(uid)
    limit_text = "সীমাহীন" if limit == float("inf") else str(limit)
    if sub:
        plan_line = (
            f"{esc(sub['plan'])}, মেয়াদ: {sub['expiry'].strftime('%Y-%m-%d %H:%M')}"
        )
    else:
        plan_line = "নেই"
    bot.reply_to(
        m,
        f"📊 <b>আপনার স্ট্যাটাস</b>\n"
        f"💎 প্ল্যান: {plan_line}\n"
        f"📁 ফাইল: <code>{len(user_files(uid))} / {limit_text}</code>",
    )


MENU_ACTIONS = {
    "📤 Upload File": show_upload_help,
    "📁 My Files": show_my_files,
    "💳 Plans": lambda m: show_plans(m.chat.id),
    "📊 My Status": show_status,
    "📢 Updates Channel": lambda m: bot.reply_to(m, f"📢 চ্যানেল: {esc(UPDATE_CHANNEL)}"),
    "👑 Owner": lambda m: bot.reply_to(
        m, f"👑 Owner: {esc(OWNER_USERNAME) or 'যোগাযোগ করুন'}"
    ),
    "🛡 Admin Panel": lambda m: (
        bot.reply_to(m, "🛡 <b>Admin Panel</b>", reply_markup=admin_panel_markup())
        if is_admin(m.from_user.id)
        else None
    ),
}


@bot.message_handler(func=lambda m: m.text in MENU_ACTIONS)
def on_menu(m):
    register_user(m.from_user.id)
    if blocked(m.from_user.id):
        bot.reply_to(m, "⚠️ বট সাময়িকভাবে বন্ধ আছে।")
        return
    MENU_ACTIONS[m.text](m)


# ---------------------------------------------------------------------------
# File upload
# ---------------------------------------------------------------------------
@bot.message_handler(content_types=["document"])
def on_document(m):
    uid = m.from_user.id
    register_user(uid)
    if blocked(uid):
        bot.reply_to(m, "⚠️ বট সাময়িকভাবে বন্ধ আছে।")
        return

    limit = file_limit(uid)
    if limit <= 0:
        bot.reply_to(m, "❌ আপনার সক্রিয় প্ল্যান নেই। প্রথমে প্ল্যান কিনুন।")
        return

    doc = m.document
    file_name = os.path.basename(doc.file_name or "")
    ext = os.path.splitext(file_name)[1].lower()
    if ext not in ALLOWED_EXT:
        bot.reply_to(m, "⚠️ শুধু <code>.py</code> ও <code>.js</code> ফাইল গ্রহণযোগ্য।")
        return
    if not SAFE_NAME_RE.match(file_name):
        bot.reply_to(m, "⚠️ ফাইলের নামে অনুমোদিত নয় এমন অক্ষর আছে।")
        return
    if doc.file_size and doc.file_size > MAX_UPLOAD_BYTES:
        bot.reply_to(m, "⚠️ ফাইল খুব বড়। সর্বোচ্চ আকার " f"{MAX_UPLOAD_BYTES // 1024} KB।")
        return

    existing = any(f["file_name"] == file_name for f in user_files(uid))
    if not existing and len(user_files(uid)) >= limit:
        bot.reply_to(m, f"❌ ফাইল সীমা শেষ ({int(limit)}টি)। পুরনো ফাইল মুছুন বা প্ল্যান আপগ্রেড করুন।")
        return

    status = bot.reply_to(m, f"⏳ <b>{esc(file_name)}</b> ডাউনলোড হচ্ছে...")
    try:
        content = bot.download_file(bot.get_file(doc.file_id).file_path)
    except Exception as exc:
        log.error("Download failed: %s", exc)
        bot.edit_message_text("❌ ফাইল ডাউনলোড করা যায়নি।", m.chat.id, status.message_id)
        return

    if len(content) > MAX_UPLOAD_BYTES or b"\x00" in content:
        bot.edit_message_text("⚠️ এটি বৈধ টেক্সট ফাইল নয় বা খুব বড়।", m.chat.id, status.message_id)
        return
    try:
        content.decode("utf-8")
    except UnicodeDecodeError:
        bot.edit_message_text("⚠️ ফাইলটি UTF-8 টেক্সট নয়।", m.chat.id, status.message_id)
        return

    # আগের ফাইল চললে থামিয়ে তারপর overwrite
    stop_script(uid, file_name)
    with open(os.path.join(user_dir(uid), file_name), "wb") as f:
        f.write(content)

    db_exec(
        "INSERT OR IGNORE INTO user_files (user_id, file_name) VALUES (?, ?)",
        (uid, file_name),
    )
    fid = db_exec(
        "SELECT id FROM user_files WHERE user_id=? AND file_name=?",
        (uid, file_name),
        fetch=True,
    )[0]["id"]

    bot.edit_message_text(
        f"✅ <b>{esc(file_name)}</b> আপলোড হয়েছে। চালানো হচ্ছে...",
        m.chat.id,
        status.message_id,
    )
    ok, info = start_script(uid, file_name)
    if ok:
        bot.send_message(m.chat.id, f"🚀 চালু হয়েছে ({esc(info)})", reply_markup=file_actions_markup(fid, uid, file_name))
        Thread(target=watch_start, args=(m.chat.id, uid, file_name, fid), daemon=True).start()
    else:
        bot.send_message(m.chat.id, f"ℹ️ {esc(info)}")


# ---------------------------------------------------------------------------
# Payments
# ---------------------------------------------------------------------------
def handle_order_id(m, plan_id):
    uid = m.from_user.id
    order_id = (m.text or "").strip()
    plan = get_plan(plan_id)
    if not plan:
        bot.reply_to(m, "❌ প্ল্যান পাওয়া যায়নি।")
        return
    if not order_id:
        bot.reply_to(m, "❌ Order ID খালি।")
        return
    if db_exec("SELECT 1 FROM used_txids WHERE tx_id=?", (order_id,), fetch=True):
        bot.reply_to(m, "❌ এই Order ID আগেই ব্যবহার হয়েছে।")
        return

    wait = bot.reply_to(m, "⏳ পেমেন্ট যাচাই হচ্ছে...")
    ok, amount, info = verify_binance_order(order_id)
    if not ok:
        bot.edit_message_text(
            f"❌ <b>যাচাই ব্যর্থ:</b> {esc(info)}\nসঠিক Order ID দিয়ে আবার চেষ্টা করুন।",
            m.chat.id,
            wait.message_id,
        )
        return
    if info != "USDT":
        bot.edit_message_text("❌ শুধু USDT পেমেন্ট গ্রহণযোগ্য।", m.chat.id, wait.message_id)
        return

    db_exec("INSERT OR IGNORE INTO used_txids (tx_id) VALUES (?)", (order_id,))
    paid_before = db_exec(
        "SELECT paid FROM pending_payments WHERE user_id=? AND plan_id=?",
        (uid, plan_id),
        fetch=True,
    )
    total = round((paid_before[0]["paid"] if paid_before else 0) + amount, 2)
    price = plan["price_usdt"]

    if total < price:
        db_exec(
            "INSERT OR REPLACE INTO pending_payments (user_id, plan_id, paid) VALUES (?, ?, ?)",
            (uid, plan_id, total),
        )
        remaining = round(price - total, 2)
        bot.edit_message_text(
            f"⚠️ <b>আংশিক পেমেন্ট পাওয়া গেছে।</b>\n"
            f"✅ জমা: <code>{total} USDT</code>\n"
            f"❌ বাকি: <code>{remaining} USDT</code>\n"
            "বাকি টাকা পাঠিয়ে নতুন Order ID দিন।",
            m.chat.id,
            wait.message_id,
        )
        return

    db_exec(
        "DELETE FROM pending_payments WHERE user_id=? AND plan_id=?", (uid, plan_id)
    )
    expiry = grant_subscription(uid, plan["name"], plan["file_limit"], plan["duration"])
    bot.edit_message_text(
        f"🎉 <b>পেমেন্ট সফল!</b>\n"
        f"💎 প্ল্যান: <b>{esc(plan['name'])}</b>\n"
        f"📅 মেয়াদ শেষ: <code>{expiry.strftime('%Y-%m-%d %H:%M')}</code>",
        m.chat.id,
        wait.message_id,
    )
    bot.send_message(
        OWNER_ID,
        f"🔔 নতুন সাবস্ক্রিপশন\n👤 <code>{uid}</code>\n💎 {esc(plan['name'])}\n"
        f"📑 <code>{esc(order_id)}</code>\n💰 {total} USDT",
    )


# ---------------------------------------------------------------------------
# Inline callbacks
# ---------------------------------------------------------------------------
@bot.callback_query_handler(func=lambda c: True)
def on_callback(c):
    uid = c.from_user.id
    chat_id = c.message.chat.id
    parts = c.data.split("|")
    action = parts[0]
    arg = parts[1] if len(parts) > 1 else ""

    def answer(text="", alert=False):
        bot.answer_callback_query(c.id, text, show_alert=alert)

    # ----- Plans & payment -----
    if action == "viewplans":
        answer()
        show_plans(chat_id)

    elif action == "plan":
        plan = get_plan(int(arg)) if arg.isdigit() else None
        if not plan:
            answer("প্ল্যান পাওয়া যায়নি।", True)
            return
        answer()
        paid = db_exec(
            "SELECT paid FROM pending_payments WHERE user_id=? AND plan_id=?",
            (uid, plan["plan_id"]),
            fetch=True,
        )
        already = paid[0]["paid"] if paid else 0.0
        due = max(0.0, round(plan["price_usdt"] - already, 2))
        markup = types.InlineKeyboardMarkup()
        markup.add(
            types.InlineKeyboardButton(
                "🔍 Order ID জমা দিন", callback_data=f"submit|{plan['plan_id']}"
            )
        )
        bot.send_message(
            chat_id,
            f"💛 <b>Binance Pay নির্দেশনা</b>\n"
            f"📌 প্ল্যান: <b>{esc(plan['name'])}</b>\n"
            f"💰 বাকি পরিমাণ: <code>{due} USDT</code>\n\n"
            f"১. Binance → Pay → Send\n"
            f"২. <code>{esc(BINANCE_PAY_ID)}</code> ID-তে <code>{due} USDT</code> পাঠান\n"
            "৩. Order ID নিয়ে নিচের বাটনে জমা দিন।",
            reply_markup=markup,
        )

    elif action == "submit":
        answer()
        plan_id = int(arg) if arg.isdigit() else 0
        ask_next(chat_id, "📩 আপনার Binance Pay Order ID লিখুন:", handle_order_id, plan_id)

    # ----- File management -----
    elif action == "file":
        info = resolve_file(int(arg)) if arg.isdigit() else None
        if not info or not can_manage(uid, info[0]):
            answer("অনুমতি নেই।", True)
            return
        answer()
        owner_id, name = info
        state = "🟢 Running" if is_running(owner_id, name) else "🔴 Stopped"
        bot.send_message(
            chat_id,
            f"📄 <b>{esc(name)}</b>\nস্ট্যাটাস: {state}",
            reply_markup=file_actions_markup(int(arg), owner_id, name),
        )

    elif action in ("start", "stop", "del", "log"):
        info = resolve_file(int(arg)) if arg.isdigit() else None
        if not info or not can_manage(uid, info[0]):
            answer("অনুমতি নেই।", True)
            return
        owner_id, name = info
        fid = int(arg)

        if action == "start":
            ok, msg = start_script(owner_id, name)
            answer(msg, not ok)
            if ok:
                Thread(target=watch_start, args=(chat_id, owner_id, name, fid), daemon=True).start()

        elif action == "stop":
            stop_script(owner_id, name)
            answer("বন্ধ হয়েছে।")

        elif action == "del":
            stop_script(owner_id, name)
            path = os.path.join(user_dir(owner_id), name)
            for p in (path, path + ".log"):
                if os.path.exists(p):
                    os.remove(p)
            db_exec("DELETE FROM user_files WHERE id=?", (fid,))
            answer("মুছে ফেলা হয়েছে।")
            bot.send_message(chat_id, f"🗑 <b>{esc(name)}</b> মুছে ফেলা হয়েছে।")
            return

        elif action == "log":
            answer()
            text = read_log(owner_id, name)
            bot.send_message(
                chat_id,
                f"📜 <b>{esc(name)}</b> লগ:\n<pre>{esc(text) or 'কোনো লগ নেই।'}</pre>",
            )

        # Start/Stop-এর পরে বাটন আপডেট
        try:
            bot.edit_message_reply_markup(
                chat_id,
                c.message.message_id,
                reply_markup=file_actions_markup(fid, owner_id, name),
            )
        except telebot.apihelper.ApiTelegramException:
            pass

    elif action == "inst":
        entry = pending_installs.pop(arg, None)
        if not entry:
            answer("এই অনুরোধের মেয়াদ শেষ।", True)
            return
        owner_id, name, package = entry
        if uid != owner_id and not is_admin(uid):
            answer("অনুমতি নেই।", True)
            return
        answer()
        status = bot.send_message(chat_id, f"⏳ <code>{esc(package)}</code> ইনস্টল হচ্ছে...")

        def install_and_restart():
            res = subprocess.run(
                [sys.executable, "-m", "pip", "install", package],
                capture_output=True,
                text=True,
                timeout=300,
            )
            if res.returncode == 0:
                bot.edit_message_text(
                    f"✅ <code>{esc(package)}</code> ইনস্টল হয়েছে। আবার চালানো হচ্ছে...",
                    chat_id,
                    status.message_id,
                )
                start_script(owner_id, name)
            else:
                bot.edit_message_text(
                    f"❌ ইনস্টল ব্যর্থ:\n<pre>{esc(res.stderr[-600:])}</pre>",
                    chat_id,
                    status.message_id,
                )

        Thread(target=install_and_restart, daemon=True).start()

    # ----- Admin -----
    elif action == "adm":
        if not is_admin(uid):
            answer("অনুমতি নেই।", True)
            return
        answer()
        handle_admin_action(chat_id, arg)

    elif action == "pdel":
        if not is_admin(uid):
            answer("অনুমতি নেই।", True)
            return
        db_exec("DELETE FROM plans WHERE plan_id=?", (int(arg),))
        answer("প্ল্যান মুছে ফেলা হয়েছে।")
        bot.send_message(chat_id, "✅ প্ল্যান মুছে ফেলা হয়েছে।")


def handle_admin_action(chat_id, arg):
    if arg == "planadd":
        ask_next(
            chat_id,
            "📝 ফরম্যাট:\n<code>Name | FileLimit | Price | Days | BuyLink</code>\n"
            "উদাহরণ: <code>Basic | 5 | 500 BDT | 30 | https://t.me/xyz</code>",
            admin_add_plan,
        )
    elif arg == "plandel":
        plans = all_plans()
        if not plans:
            bot.send_message(chat_id, "কোনো প্ল্যান নেই।")
            return
        markup = types.InlineKeyboardMarkup()
        for p in plans:
            markup.add(
                types.InlineKeyboardButton(
                    f"🗑 {p['name']}", callback_data=f"pdel|{p['plan_id']}"
                )
            )
        bot.send_message(chat_id, "কোন প্ল্যান মুছবেন?", reply_markup=markup)
    elif arg == "subadd":
        ask_next(
            chat_id,
            "💎 ফরম্যাট: <code>UserID | PlanName | Days</code>\n"
            "উদাহরণ: <code>123456 | Basic | 30</code>",
            admin_add_sub,
        )
    elif arg == "subrm":
        ask_next(chat_id, "❌ যার সাবস্ক্রিপশন সরাবেন তার User ID লিখুন:", admin_remove_sub)
    elif arg == "adminadd":
        ask_next(chat_id, "👑 নতুন অ্যাডমিনের User ID লিখুন:", admin_add_admin)
    elif arg == "adminrm":
        ask_next(chat_id, "➖ যে অ্যাডমিনকে সরাবেন তার User ID লিখুন:", admin_remove_admin)
    elif arg == "broadcast":
        ask_next(chat_id, "📣 ব্রডকাস্ট মেসেজ লিখুন:", admin_broadcast)
    elif arg == "lock":
        new_state = "0" if is_locked() else "1"
        set_setting("locked", new_state)
        bot.send_message(chat_id, "🔐 বট " + ("বন্ধ 🔒" if new_state == "1" else "চালু 🔓"))
    elif arg == "stats":
        users = db_exec("SELECT COUNT(*) AS n FROM users", fetch=True)[0]["n"]
        subs = db_exec(
            "SELECT COUNT(*) AS n FROM subscriptions WHERE expiry > ?",
            (datetime.now().isoformat(),),
            fetch=True,
        )[0]["n"]
        files = db_exec("SELECT COUNT(*) AS n FROM user_files", fetch=True)[0]["n"]
        with RUN_LOCK:
            run_count = len(running)
        bot.send_message(
            chat_id,
            f"📊 <b>Stats</b>\n👥 ইউজার: <code>{users}</code>\n"
            f"💎 সক্রিয় সাবস্ক্রিপশন: <code>{subs}</code>\n"
            f"📁 ফাইল: <code>{files}</code>\n▶️ চলছে: <code>{run_count}</code>",
        )


# ---------------------------------------------------------------------------
# Admin input handlers
# ---------------------------------------------------------------------------
def admin_add_plan(m):
    if not is_admin(m.from_user.id):
        return
    parts = [p.strip() for p in (m.text or "").split("|")]
    try:
        if len(parts) < 4:
            raise ValueError("ফরম্যাট ভুল")
        name, limit, price_text, days = parts[0], int(parts[1]), parts[2], int(parts[3])
        link = parts[4] if len(parts) > 4 else ""
        price_usdt, label = parse_price(price_text)
        if price_usdt is None:
            raise ValueError("দাম বোঝা যায়নি")
    except ValueError as exc:
        bot.reply_to(m, f"❌ {esc(exc)}")
        return
    db_exec(
        "INSERT INTO plans (name, file_limit, price_usdt, price_label, duration, buy_link)"
        " VALUES (?, ?, ?, ?, ?, ?)",
        (name, limit, price_usdt, label, days, link),
    )
    bot.reply_to(m, f"✅ প্ল্যান <b>{esc(name)}</b> যোগ হয়েছে।")


def admin_add_sub(m):
    if not is_admin(m.from_user.id):
        return
    try:
        uid_text, plan_name, days_text = [p.strip() for p in m.text.split("|")]
        uid, days = int(uid_text), int(days_text)
    except ValueError:
        bot.reply_to(m, "❌ ফরম্যাট ভুল। উদাহরণ: <code>123456 | Basic | 30</code>")
        return
    plan = db_exec("SELECT file_limit FROM plans WHERE name=?", (plan_name,), fetch=True)
    limit = plan[0]["file_limit"] if plan else DEFAULT_SUB_FILE_LIMIT
    expiry = grant_subscription(uid, plan_name, limit, days)
    bot.reply_to(m, f"✅ <code>{uid}</code> এর সাবস্ক্রিপশন চালু: {expiry:%Y-%m-%d}")
    try:
        bot.send_message(uid, f"🎉 আপনার <b>{esc(plan_name)}</b> প্ল্যান চালু হয়েছে।")
    except telebot.apihelper.ApiTelegramException:
        pass


def admin_remove_sub(m):
    if not is_admin(m.from_user.id):
        return
    try:
        uid = int((m.text or "").strip())
    except ValueError:
        bot.reply_to(m, "❌ সঠিক User ID দিন।")
        return
    db_exec("DELETE FROM subscriptions WHERE user_id=?", (uid,))
    bot.reply_to(m, f"✅ <code>{uid}</code> এর সাবস্ক্রিপশন সরানো হয়েছে।")


def admin_add_admin(m):
    if m.from_user.id != OWNER_ID:
        bot.reply_to(m, "❌ শুধু Owner অ্যাডমিন যোগ করতে পারেন।")
        return
    try:
        uid = int((m.text or "").strip())
    except ValueError:
        bot.reply_to(m, "❌ সঠিক User ID দিন।")
        return
    db_exec("INSERT OR IGNORE INTO admins (user_id) VALUES (?)", (uid,))
    bot.reply_to(m, f"✅ <code>{uid}</code> অ্যাডমিন হয়েছে।")


def admin_remove_admin(m):
    if m.from_user.id != OWNER_ID:
        bot.reply_to(m, "❌ শুধু Owner অ্যাডমিন সরাতে পারেন।")
        return
    try:
        uid = int((m.text or "").strip())
    except ValueError:
        bot.reply_to(m, "❌ সঠিক User ID দিন।")
        return
    if uid == OWNER_ID:
        bot.reply_to(m, "❌ Owner কে সরানো যাবে না।")
        return
    db_exec("DELETE FROM admins WHERE user_id=?", (uid,))
    bot.reply_to(m, f"✅ <code>{uid}</code> আর অ্যাডমিন নেই।")


def admin_broadcast(m):
    if not is_admin(m.from_user.id):
        return
    text = m.text or ""
    sent = failed = 0
    for row in db_exec("SELECT user_id FROM users", fetch=True):
        try:
            bot.send_message(row["user_id"], text)
            sent += 1
        except telebot.apihelper.ApiTelegramException:
            failed += 1
        time.sleep(0.05)  # Telegram rate limit-এর জন্য
    bot.reply_to(m, f"📣 পাঠানো: {sent}, ব্যর্থ: {failed}")


# ---------------------------------------------------------------------------
# Flask (Render health check + keep-alive)
# ---------------------------------------------------------------------------
@app.get("/")
def index():
    return "OK"


@app.get("/health")
def health():
    return {"status": "ok", "running_scripts": len(running)}


def run_web():
    app.run(host="0.0.0.0", port=PORT, threaded=True)


# ---------------------------------------------------------------------------
# Startup and shutdown
# ---------------------------------------------------------------------------
def shutdown():
    with RUN_LOCK:
        keys = list(running.keys())
    for owner_id, name in keys:
        stop_script(owner_id, name)


atexit.register(shutdown)


def main():
    init_db()
    log.info("Database ready at %s", DB_PATH)
    Thread(target=run_web, daemon=True).start()
    log.info("Web server on port %s", PORT)
    while True:
        try:
            bot.infinity_polling(timeout=60, long_polling_timeout=30, skip_pending=True)
        except Exception as exc:
            log.exception("Polling crashed, restarting in 5s: %s", exc)
            time.sleep(5)


if __name__ == "__main__":
    main()
