# @title **CropGT Ground Truth Survey (Streamlit)**
import hashlib
import io
import json
import math
import re
import secrets
import tempfile
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from concurrent.futures import TimeoutError as FuturesTimeout
from datetime import datetime, timedelta, timezone
from pathlib import Path

import folium
import geopandas as gpd
import httpx
import pandas as pd
import psycopg
import psycopg_pool
import shapely
import streamlit as st
from folium.plugins import Draw, LocateControl
from PIL import Image, ImageDraw, ImageFont, ImageOps, UnidentifiedImageError
from pillow_heif import register_heif_opener
from psycopg.rows import dict_row
from shapely.geometry import mapping, shape
from storage3.utils import StorageException
from streamlit_cookies_controller import CookieController
from streamlit_folium import st_folium
from supabase import create_client

# Configuration
APP_TITLE = "CropGT Survey"
IST = timezone(timedelta(hours=5, minutes=30))

# Pages
PAGE_HOME, PAGE_DRAW, PAGE_CROP, PAGE_PHOTOS = "home", "draw", "crop", "photos"
PAGE_RECORDS, PAGE_MAP = "records", "map"
ADMIN_DASHBOARD, ADMIN_RECORDS, ADMIN_USERS, ADMIN_MAP = "Dashboard", "Records", "Users", "Map"
ROLE_FIELD, ROLE_ADMIN, ROLE_MASTER = "field", "admin", "master"
ADMIN_ROLES = (ROLE_ADMIN, ROLE_MASTER)

# Login and sessions
COOKIE_NAME = "cropgt_session"
COOKIE_DAYS = 365
MAX_FAILED_LOGINS = 5
LOCK_MINUTES = 15
SESSION_RECHECK_S = 30
SESSION_TAKEOVER_MIN = 10   # a field login may replace a session idle this long
USERNAME_PATTERN = r"[a-z0-9_]{3,30}"
MIN_PASSWORD_LEN = 6
RESET_PIN_HOURS = 3
RESET_PIN_DIGITS = 6
MAX_USER_NO = 99
SESSION_TAKEOVER_MIN = 10   # a login may replace a session idle this long

# Database and storage
POOL_MIN_SIZE = 1
POOL_MAX_SIZE = 6
POOL_TIMEOUT_S = 15
CONNECT_TIMEOUT_S = 10
BUCKET = "cropgt-media"
SIGNED_URL_TTL_S = 3600
SIGNED_URL_REUSE_S = 3000
PENDING_RETRY_S = 60
STORAGE_BATCH = 50          # records per storage delete call

# Survey rules
MAX_AREA_HA = 25.0
HA_TO_ACRES = 2.47105
CROP_OPTIONS = [
    "Paddy", "Sugarcane", "Cotton", "Maize", "Coconut", "Banana", "Groundnut",
    "Turmeric", "Sorghum / Millets", "Pulses", "Vegetables", "Fallow / Barren", "Other",
]
RICE_METHODS = ["Transplanted", "DSR"]
STAGE_OPTIONS = ["Sowing", "Transplanting Stage", "Vegetative", "Flowering", "Maturity", "Harvested"]
DEFAULT_STAGE = "Vegetative"

# Photos
PHOTO_TYPES = ["jpg", "jpeg", "png", "heic", "heif"]
PHOTO_MAX_MB = 15
PHOTO_MAX_EDGE = 2560
PREVIEW_MAX_EDGE = 1000     # stamp preview on page 4 is drawn on a smaller copy
PHOTO_JPEG_QUALITY = 90
STAMP_FONT_RATIO = 0.022    # font height as a fraction of image width
STAMP_MIN_FONT = 16

# Map (Google tiles; check Google's terms before wide public use)
MAP_HEIGHT = 470
DEFAULT_CENTER = (11.1, 78.6)
DEFAULT_ZOOM = 7
LOCATE_ZOOM = 17
RECORD_ZOOM = 17
MIN_DATA_ZOOM = 13          # village boundaries and plots load from this zoom
BBOX_SNAP_DEG = 0.05        # view box snapped outward so small pans reuse the cache
MAX_BBOX_SPAN_DEG = 0.6
BOUNDARY_SIMPLIFY_DEG = 0.00002  # about 2 m, display only
BASEMAPS = [
    ("Google Hybrid", "https://mt{s}.google.com/vt/lyrs=y&x={x}&y={y}&z={z}"),
    ("Google Satellite", "https://mt{s}.google.com/vt/lyrs=s&x={x}&y={y}&z={z}"),
    ("Google Maps", "https://mt{s}.google.com/vt/lyrs=m&x={x}&y={y}&z={z}"),
]
COLOR_MINE = "#10b981"
COLOR_TEAM = "#a78bfa"
COLOR_VILLAGE = "#22d3ee"
COLOR_EDIT = "#f97316"
COLOR_DRAW = "#facc15"
COLOR_PIN = "#ef4444"

# Records and admin exports
RECORDS_PER_PAGE = 20
ADMIN_RECORDS_LIMIT = 2000
DASHBOARD_DEFAULT_DAYS = 30
MAX_ZIP_RECORDS = 150       # photos ZIP is built in memory: keep it bounded
DOWNLOAD_WORKERS = 4
DOWNLOAD_TIMEOUT_S = 300

# Errors treated as network problems (new surveys go to the pending queue)
NETWORK_ERRORS = (psycopg.OperationalError, psycopg_pool.PoolTimeout, httpx.TransportError)

FORM_DEFAULTS = {"f_crop": None, "f_crop_other": "", "f_rice": "Transplanted", "f_stage": DEFAULT_STAGE, "f_desc": ""}

APP_CSS = """
<style>
header[data-testid="stHeader"] { display: none; }
.st-key-cookie_box { position: absolute; height: 0; overflow: hidden; }
.stApp { background: linear-gradient(180deg, #ecfdf5 0%, #f0f9ff 40%, #ffffff 100%); }
.block-container { padding-top: 0.8rem; padding-bottom: 3rem; max-width: 1100px; }
.gt-header { background: linear-gradient(120deg, #059669 0%, #0d9488 55%, #0284c7 100%); color: #fff;
  border-radius: 16px; padding: 12px 16px; display: flex; justify-content: space-between; align-items: center;
  flex-wrap: wrap; gap: 8px; box-shadow: 0 6px 18px rgba(5, 150, 105, 0.25); margin-bottom: 8px; }
.gt-header .gt-title { font-size: 1.25rem; font-weight: 800; }
.gt-header .gt-sub { font-size: 0.78rem; opacity: 0.9; }
.gt-chip { background: rgba(255, 255, 255, 0.18); border: 1px solid rgba(255, 255, 255, 0.4);
  border-radius: 999px; padding: 4px 12px; font-size: 0.85rem; font-weight: 600; }
.gt-page-title { font-size: 1.15rem; font-weight: 800; color: #065f46; }
.gt-legend { display: flex; flex-wrap: wrap; gap: 12px; font-size: 0.8rem; color: #334155; margin: 2px 0 6px; }
.gt-legend span { display: inline-flex; align-items: center; gap: 5px; }
.gt-legend i { width: 12px; height: 12px; border-radius: 3px; display: inline-block; }
.gt-hint { background: linear-gradient(120deg, #fef3c7, #fde68a); border: 1px solid #f59e0b; color: #78350f;
  border-radius: 14px; padding: 10px 14px; font-weight: 600; font-size: 0.9rem; margin-bottom: 8px; }
.gt-welcome { font-size: 1.1rem; font-weight: 700; color: #0f172a; margin: 6px 0 10px; }
.gt-card-title { font-weight: 800; color: #065f46; font-size: 1.05rem; }
.gt-badge { display: inline-block; padding: 2px 10px; border-radius: 999px; font-size: 0.78rem; font-weight: 700;
  background: #d1fae5; color: #065f46; border: 1px solid #6ee7b7; margin: 0 4px 4px 0; }
.gt-badge.warn { background: #ffe4e6; color: #9f1239; border-color: #fda4af; }
.gt-badge.blue { background: #e0f2fe; color: #075985; border-color: #7dd3fc; }
.gt-badge.grey { background: #f1f5f9; color: #334155; border-color: #cbd5e1; }
div[data-testid="stMetric"] { background: #ffffff; border-radius: 14px; padding: 8px 12px;
  border-left: 6px solid #10b981; box-shadow: 0 2px 8px rgba(15, 23, 42, 0.06); }
div[data-testid="stVerticalBlockBorderWrapper"] { background: rgba(255, 255, 255, 0.88); border-radius: 14px; }
.stButton button, .stDownloadButton button, .stFormSubmitButton button { border-radius: 999px; font-weight: 700;
  min-height: 46px; }
</style>
"""

# Styles injected into the map frame: pin-like corners, near-solid guide line
MAP_DRAW_CSS = f"""
<style>
.leaflet-editing-icon, .leaflet-touch-icon {{ width: 20px !important; height: 20px !important;
  margin-left: -10px !important; margin-top: -10px !important; border-radius: 50% !important;
  background: {COLOR_PIN} !important; border: 3px solid #ffffff !important;
  box-shadow: 0 1px 6px rgba(0, 0, 0, 0.6) !important; }}
.leaflet-draw-guide-dash {{ background-color: {COLOR_DRAW} !important; width: 3px !important; height: 3px !important;
  border-radius: 50%; opacity: 1 !important; }}
.leaflet-draw-tooltip {{ background: rgba(15, 23, 42, 0.85) !important; color: #fff !important; border: none !important;
  border-radius: 8px !important; font-size: 12px !important; }}
.leaflet-draw-tooltip:before {{ border-right-color: rgba(15, 23, 42, 0.85) !important; }}
.leaflet-draw-actions a {{ background: #059669 !important; color: #fff !important; font-weight: 700; }}
</style>
"""

SESSION_SQL = """
update user_sessions s set last_seen = now()
from app_users u
where s.token_hash = %s and u.id = s.user_id and u.is_active and not u.is_pending
returning u.id, u.username, u.display_name, u.user_no, u.role
"""

LOGIN_SQL = """
select id, username, display_name, user_no, role, is_active, is_pending, locked_until,
       (password_hash = crypt(%s, password_hash)) as ok
from app_users where username = %s
"""

PREVIEW_SQL = """
with g as (select ST_SetSRID(ST_GeomFromText(%(wkt)s), 4326) as geom),
c as (
  select geom,
         case when ST_Intersects(ST_Centroid(geom), geom) then ST_Centroid(geom)
              else ST_PointOnSurface(geom) end as pt
  from g
)
select ST_Area(c.geom::geography) / 10000.0 as area_ha,
       ST_Perimeter(c.geom::geography) as perimeter_m,
       ST_Y(c.pt) as lat, ST_X(c.pt) as lng,
       v.district, v.taluk, v.village, v.village_code,
       o.ids as overlaps
from c
left join lateral (
  select district, taluk, village, village_code from villages
  where ST_Intersects(geom, c.pt) limit 1
) v on true
left join lateral (
  select coalesce(array_agg(s.plot_id order by s.plot_id), '{}') as ids
  from gt_surveys s
  where not s.is_deleted and s.id is distinct from %(exclude)s::uuid
    and ST_Intersects(s.geom, c.geom) and not ST_Touches(s.geom, c.geom)
) o on true
"""

INSERT_SQL = """
insert into gt_surveys (plot_id, user_id, username, crop_name, rice_method, crop_stage, description,
                        geom, photo1_path, photo2_path, survey_date, survey_time)
values (%(plot_id)s, %(user_id)s, %(username)s, %(crop)s, %(rice)s, %(stage)s, %(desc)s,
        ST_SetSRID(ST_GeomFromText(%(wkt)s), 4326), %(p1)s, %(p2)s, %(sdate)s, %(stime)s)
returning plot_id
"""

UPDATE_SQL = """
update gt_surveys set
  crop_name = %(crop)s, rice_method = %(rice)s, crop_stage = %(stage)s, description = %(desc)s,
  geom = coalesce(ST_SetSRID(ST_GeomFromText(%(wkt)s::text), 4326), geom),
  photo1_path = coalesce(%(p1)s, photo1_path), photo2_path = coalesce(%(p2)s, photo2_path)
where id = %(id)s::uuid and user_id = %(user_id)s and version = %(version)s and not is_deleted
returning plot_id
"""

RECORDS_SQL = """
select id::text as id, plot_id, crop_name, rice_method, crop_stage, district, taluk, village, village_code,
       description, area_ha, centroid_lat, centroid_lng, overlap_plot_ids,
       photo1_path, photo2_path, photos_purged_at, version, created_at, updated_at, survey_date, survey_time,
       ST_AsText(geom) as wkt
from gt_surveys where user_id = %s and not is_deleted
order by survey_date desc, survey_time desc
"""

ARCHIVE_SQL = """
update gt_surveys set is_deleted = true, archived_at = now(), archived_by = %s
where id = %s::uuid and user_id = %s and not is_deleted
returning plot_id
"""

PROGRESS_SQL = """
select u.id, u.user_no, u.username, coalesce(u.display_name, u.username) as name, u.is_active,
       count(s.id) as plots, coalesce(sum(s.area_ha), 0) as area_ha,
       count(s.id) filter (where s.survey_date = %(today)s) as today,
       count(distinct s.crop_name) as crops, count(distinct s.village) as villages,
       max(s.survey_date + s.survey_time) as last_survey
from app_users u
left join gt_surveys s on s.user_id = u.id and not s.is_deleted
     and s.survey_date between %(d0)s and %(d1)s
where u.role = 'field' and not u.is_pending and (%(all)s or u.id = any(%(ids)s))
group by u.id
order by plots desc, u.user_no
"""

FILTER_WHERE = """
s.survey_date between %(d0)s and %(d1)s
and (%(all)s or s.user_id = any(%(ids)s))
"""

DAILY_SQL = f"""
select s.survey_date as day, count(*) as plots
from gt_surveys s where not s.is_deleted and {FILTER_WHERE} group by 1 order by 1
"""

CROP_SQL = f"""
select s.crop_name as crop, count(*) as plots, sum(s.area_ha) as area_ha
from gt_surveys s where not s.is_deleted and {FILTER_WHERE} group by 1 order by 2 desc
"""

ADMIN_RECORDS_SQL = f"""
select s.id::text as id, s.plot_id, s.username, s.crop_name, s.village, s.taluk, s.district, s.area_ha,
       s.survey_date, s.survey_time, s.is_deleted, s.archived_at, s.photo1_path, s.photo2_path, s.photos_purged_at
from gt_surveys s
where {FILTER_WHERE}
  and (%(status)s = 'all' or (%(status)s = 'archived') = s.is_deleted)
order by s.survey_date desc, s.survey_time desc
limit {ADMIN_RECORDS_LIMIT}
"""

EXPORT_COLUMNS = """
select s.id::text as record_id, s.plot_id, s.username, u.user_no, s.crop_name, s.rice_method, s.crop_stage,
       s.district, s.taluk, s.village, s.village_code, s.description, s.area_ha, s.perimeter_m,
       s.centroid_lat, s.centroid_lng, s.overlap_plot_ids, s.is_deleted as archived, s.archived_at,
       s.photos_purged_at, s.photo1_path, s.photo2_path, s.survey_date, s.survey_time, s.created_at, s.updated_at,
       ST_AsBinary(s.geom) as wkb
from gt_surveys s join app_users u on u.id = s.user_id
"""
EXPORT_FILTER_SQL = f"{EXPORT_COLUMNS} where not s.is_deleted and {FILTER_WHERE} order by s.username, s.plot_id"
EXPORT_IDS_SQL = f"{EXPORT_COLUMNS} where s.id = any(%(rec_ids)s::uuid[]) order by s.username, s.plot_id"


class EditConflict(Exception):
    pass


# Session and authentication
def empty_wizard():
    return {"wkt": None, "preview": None, "photos": {}, "stamped": {}}


def init_state():
    defaults = {
        "auth": None, "logged_out": False, "do_logout": False, "session_checked_at": 0.0,
        "page": PAGE_HOME, "admin_nav": ADMIN_DASHBOARD, "map_nonce": 0, "up_nonce": {1: 0, 2: 0},
        "edit_rec": None, "focus": None, "preview": None, "wiz": empty_wizard(), "reset_pending": False,
        "pending": [], "pending_tried_at": 0.0, "signed_urls": {}, "flash": [],
        "export": None, "downloaded_ids": set(), "admin_tbl_nonce": 0, "auth_view": "login", "new_pin": None,
    }
    for key, value in {**defaults, **FORM_DEFAULTS}.items():
        st.session_state.setdefault(key, value)


def flash(kind, msg):
    st.session_state.flash.append((kind, msg))


def show_flash():
    for kind, msg in st.session_state.flash:
        getattr(st, kind)(msg)
    st.session_state.flash = []


def token_hash(token):
    return hashlib.sha256(token.encode()).hexdigest()


def load_session(token):
    row = db_one(SESSION_SQL, (token_hash(token),))
    return {**row, "token": token} if row else None


def normalize_username(username):
    return (username or "").strip().lower()


def bump_failed(conn, user_id):
    conn.execute(
        """update app_users set
             locked_until = case when failed_logins + 1 >= %s then now() + make_interval(mins => %s) else locked_until end,
             failed_logins = case when failed_logins + 1 >= %s then 0 else failed_logins + 1 end
           where id = %s""",
        (MAX_FAILED_LOGINS, LOCK_MINUTES, MAX_FAILED_LOGINS, user_id),
    )


def locked_message(row):
    if row["locked_until"] and row["locked_until"] > datetime.now(timezone.utc):
        return f"Too many wrong attempts. Account locked until {row['locked_until'].astimezone(IST):%H:%M} IST."
    return None


def attempt_login(username, password):
    with get_pool().connection() as conn:
        row = conn.execute(LOGIN_SQL, (password, username)).fetchone()
        if row is None:
            return None, "Invalid username or password."
        if locked_message(row):
            return None, locked_message(row)
        if not row["ok"]:
            bump_failed(conn, row["id"])
            return None, "Invalid username or password."
        if row["is_pending"]:
            return None, "Your registration is waiting for admin approval."
        if not row["is_active"]:
            return None, "This account is inactive. Contact the admin."
        token = secrets.token_urlsafe(32)
        if row["role"] == ROLE_FIELD:  # one device per field user; an idle session may be replaced
            conn.execute("select id from app_users where id = %s for update", (row["id"],))
            conn.execute("delete from user_sessions where user_id = %s and last_seen < now() - make_interval(mins => %s)",
                         (row["id"], SESSION_TAKEOVER_MIN))
            busy = conn.execute("select count(*) as n from user_sessions where user_id = %s", (row["id"],)).fetchone()["n"]
            if busy:
                return None, ("This account is in use on another device. Log out there, or try again "
                              f"{SESSION_TAKEOVER_MIN} minutes after it was last used.")
        conn.execute("insert into user_sessions (user_id, token_hash) values (%s, %s)", (row["id"], token_hash(token)))
        conn.execute("update app_users set failed_logins = 0, locked_until = null, last_login_at = now() where id = %s",
                     (row["id"],))
    auth = {k: row[k] for k in ("id", "username", "display_name", "user_no", "role")}
    return {**auth, "token": token}, None


def validate_new_account(username, password, confirm):
    if not re.fullmatch(USERNAME_PATTERN, username):
        return "Username: 3 to 30 characters, only letters, digits and _ ."
    if len(password) < MIN_PASSWORD_LEN:
        return f"Password must be at least {MIN_PASSWORD_LEN} characters."
    if password != confirm:
        return "The two passwords do not match."
    return None


def register_user(username, full_name, password):
    try:
        db_all(
            """insert into app_users (username, password_hash, display_name, role, is_active, is_pending)
               values (%s, crypt(%s, gen_salt('bf', 10)), %s, 'field', false, true) returning id""",
            (username, password, full_name),
        )
    except psycopg.errors.UniqueViolation:
        return "This username is already taken. Choose another."
    return None


def reset_with_pin(username, pin, password):
    with get_pool().connection() as conn:
        row = conn.execute(
            """select id, locked_until, reset_pin_expires > now() as pin_live,
                      coalesce(reset_pin_hash = crypt(%s, reset_pin_hash), false) as pin_ok
               from app_users where username = %s and is_active and not is_pending""",
            (pin, username),
        ).fetchone()
        if row is None:
            return "Invalid username or PIN."
        if locked_message(row):
            return locked_message(row)
        if not row["pin_live"] or not row["pin_ok"]:
            bump_failed(conn, row["id"])
            return "Invalid or expired PIN. Ask the admin for a new one."
        conn.execute(
            """update app_users set password_hash = crypt(%s, gen_salt('bf', 10)), reset_pin_hash = null,
                 reset_pin_expires = null, failed_logins = 0, locked_until = null where id = %s""",
            (password, row["id"]),
        )
        conn.execute("delete from user_sessions where user_id = %s", (row["id"],))
    return None


def cookie_secure():
    return str(st.context.url or "").startswith("https")


def write_cookie(value, max_age, expires):
    with cookie_box:
        try:
            CookieController(key="cookie_ctl").set(COOKIE_NAME, value, max_age=max_age, expires=expires,
                                                   same_site="lax", secure=cookie_secure())
        except TypeError:
            pass  # the helper's local copy can be empty; the browser cookie is already written


def set_cookie(token):
    write_cookie(token, COOKIE_DAYS * 86400, datetime.now() + timedelta(days=COOKIE_DAYS))


def clear_cookie():
    write_cookie("", 0, datetime.now() - timedelta(days=1))


def read_cookie():
    token = st.context.cookies.get(COOKIE_NAME)
    if isinstance(token, str) and token:
        return token
    with cookie_box:  # fallback: ask the browser directly (answers on the next rerun)
        cookies = CookieController(key="cookie_ctl").getAll()
    token = cookies.get(COOKIE_NAME) if isinstance(cookies, dict) else None
    return token if isinstance(token, str) and token else None


def render_header(auth=None):
    chip = ""
    if auth:
        tag = {ROLE_MASTER: "Master admin", ROLE_ADMIN: "Admin"}.get(auth["role"]) or f"User {auth['user_no']:02d}"
        chip = f"<span class='gt-chip'>{auth['display_name'] or auth['username']} | {tag}</span>"
    st.markdown(
        f"<div class='gt-header'><div><div class='gt-title'>{APP_TITLE}</div>"
        f"<div class='gt-sub'>Crop ground truth polygons with stamped field photos</div></div>{chip}</div>",
        unsafe_allow_html=True,
    )


def set_auth_view(view):
    st.session_state.auth_view = view


def render_register():
    with st.form("register_form"):
        st.markdown("<div class='gt-card-title'>Register</div>", unsafe_allow_html=True)
        username = st.text_input("Username (small letters, digits, _)", autocomplete="off")
        full_name = st.text_input("Full name")
        password = st.text_input(f"Password (min {MIN_PASSWORD_LEN} characters)", type="password")
        confirm = st.text_input("Confirm password", type="password")
        submitted = st.form_submit_button("Register", type="primary", width="stretch", icon=":material/person_add:")
    st.button("Back to login", on_click=set_auth_view, args=("login",), type="tertiary", icon=":material/arrow_back:")
    if submitted:
        username = normalize_username(username)
        error = validate_new_account(username, password, confirm) or (None if full_name.strip() else "Enter your full name.")
        if not error:
            try:
                error = register_user(username, full_name.strip(), password)
            except NETWORK_ERRORS:
                error = "Cannot reach the database. Check the network and try again."
        if error:
            st.error(error)
        else:
            st.session_state.auth_view = "login"
            flash("success", f"Registered as {username}. You can log in after the admin approves your account.")
            st.rerun()
    st.stop()


def render_reset():
    with st.form("reset_form"):
        st.markdown("<div class='gt-card-title'>Reset password</div>", unsafe_allow_html=True)
        st.caption(f"Ask the admin for a reset PIN. It works once and expires after {RESET_PIN_HOURS} hours.")
        username = st.text_input("Username", autocomplete="username")
        pin = st.text_input("Reset PIN", max_chars=RESET_PIN_DIGITS)
        password = st.text_input(f"New password (min {MIN_PASSWORD_LEN} characters)", type="password")
        confirm = st.text_input("Confirm new password", type="password")
        submitted = st.form_submit_button("Set new password", type="primary", width="stretch", icon=":material/key:")
    st.button("Back to login", on_click=set_auth_view, args=("login",), type="tertiary", icon=":material/arrow_back:")
    if submitted:
        username = normalize_username(username)
        error = validate_new_account(username or "xxx", password, confirm) if username else "Enter your username."
        if not error and not pin.strip():
            error = "Enter the reset PIN."
        if not error:
            try:
                error = reset_with_pin(username, pin.strip(), password)
            except NETWORK_ERRORS:
                error = "Cannot reach the database. Check the network and try again."
        if error:
            st.error(error)
        else:
            st.session_state.auth_view = "login"
            flash("success", "Password changed. Log in with your new password.")
            st.rerun()
    st.stop()


def render_login():
    box = st.empty()
    with box.container():
        render_header()
        show_flash()
        if st.session_state.auth_view == "register":
            render_register()
        if st.session_state.auth_view == "reset":
            render_reset()
        with st.form("login_form"):
            username = st.text_input("Username", autocomplete="username")
            password = st.text_input("Password", type="password", autocomplete="current-password")
            submitted = st.form_submit_button("Log in", type="primary", width="stretch", icon=":material/login:")
        with st.container(horizontal=True):
            st.button("Register", on_click=set_auth_view, args=("register",), type="tertiary",
                      icon=":material/person_add:")
            st.button("Forgot password", on_click=set_auth_view, args=("reset",), type="tertiary",
                      icon=":material/lock_reset:")
    if not submitted:
        st.stop()
    if not username.strip() or not password:
        st.error("Enter both username and password.")
        st.stop()
    try:
        auth, msg = attempt_login(normalize_username(username), password)
    except NETWORK_ERRORS:
        st.error("Cannot reach the database. Check the network and try again.")
        st.stop()
    if auth is None:
        st.error(msg)
        st.stop()
    box.empty()
    set_cookie(auth["token"])
    st.session_state.auth = auth
    st.session_state.logged_out = False
    st.session_state.session_checked_at = time.time()
    st.session_state.page = PAGE_HOME
    return auth


def login_gate():
    auth = st.session_state.auth
    try:
        if auth is None and not st.session_state.logged_out:
            token = read_cookie()
            if token:
                auth = load_session(token)
                st.session_state.auth = auth
                st.session_state.session_checked_at = time.time()
        elif auth and time.time() - st.session_state.session_checked_at > SESSION_RECHECK_S:
            fresh = load_session(auth["token"])
            if fresh is None:
                st.session_state.auth = auth = None
                st.session_state.logged_out = True
                flash("warning", "Your session has ended. Please log in again.")
            else:
                st.session_state.auth = auth = fresh
                st.session_state.session_checked_at = time.time()
    except NETWORK_ERRORS:
        if auth is None:
            st.error("Cannot reach the database. Check the network and reload the page.")
            st.stop()
    return auth if auth else render_login()


def request_logout():
    st.session_state.do_logout = True


def run_logout():
    if not st.session_state.do_logout:
        return
    st.session_state.do_logout = False
    auth = st.session_state.auth
    if st.session_state.pending:
        flash("error", "Sync pending surveys before logging out.")
        return
    try:
        db_all("delete from user_sessions where user_id = %s and token_hash = %s returning user_id",
               (auth["id"], token_hash(auth["token"])))
    except NETWORK_ERRORS:
        flash("error", "Cannot reach the database. Logout needs a connection.")
        return
    clear_cookie()
    for key in [k for k in st.session_state.keys() if k != "cookie_ctl"]:
        del st.session_state[key]
    init_state()
    st.session_state.logged_out = True
    flash("success", "Logged out.")
    render_login()
    st.stop()


# Data access
def _configure_conn(conn):
    conn.execute("set search_path to public, extensions")
    conn.commit()


@st.cache_resource(show_spinner=False)
def get_pool():
    return psycopg_pool.ConnectionPool(
        st.secrets["supabase"]["db_url"], min_size=POOL_MIN_SIZE, max_size=POOL_MAX_SIZE, open=True,
        configure=_configure_conn, check=psycopg_pool.ConnectionPool.check_connection, timeout=POOL_TIMEOUT_S,
        kwargs={"row_factory": dict_row, "connect_timeout": CONNECT_TIMEOUT_S},
    )


@st.cache_resource(show_spinner=False)
def get_bucket():
    cfg = st.secrets["supabase"]
    return create_client(cfg["url"], cfg["secret_key"]).storage.from_(BUCKET)


def db_all(sql, params=None):
    with get_pool().connection() as conn:
        return conn.execute(sql, params).fetchall()


def db_exec(sql, params=None):
    with get_pool().connection() as conn:
        return conn.execute(sql, params).rowcount


def db_one(sql, params=None):
    rows = db_all(sql, params)
    return rows[0] if rows else None


@st.cache_data(ttl=3600, max_entries=300, show_spinner=False)
def villages_in_bbox(bbox):
    rows = db_all(
        """select village, village_code, taluk,
                  ST_AsGeoJSON(ST_SimplifyPreserveTopology(geom, %s), 6) as gj
           from villages where geom && ST_MakeEnvelope(%s, %s, %s, %s, 4326)""",
        (BOUNDARY_SIMPLIFY_DEG, *bbox),
    )
    return [{"label": f"{r['village']} ({r['village_code']}) | {r['taluk']}", "geometry": json.loads(r["gj"])}
            for r in rows]


@st.cache_data(ttl=60, max_entries=300, show_spinner=False)
def plots_in_bbox(bbox):
    return db_all(
        """select id::text as id, plot_id, user_id, username, crop_name, area_ha, ST_AsGeoJSON(geom, 7) as gj
           from gt_surveys where not is_deleted and geom && ST_MakeEnvelope(%s, %s, %s, %s, 4326)""",
        bbox,
    )


@st.cache_data(ttl=60, show_spinner=False)
def my_records(user_id):
    return db_all(RECORDS_SQL, (user_id,))


def clear_survey_caches():
    plots_in_bbox.clear()
    my_records.clear()


def get_signed_urls(paths):
    cache = st.session_state.signed_urls
    now = time.time()
    missing = [p for p in paths if p and (p not in cache or now - cache[p][1] > SIGNED_URL_REUSE_S)]
    if missing:
        try:
            for item in get_bucket().create_signed_urls(missing, SIGNED_URL_TTL_S):
                if item.get("signedURL"):
                    cache[item["path"]] = (item["signedURL"], now)
        except (StorageException, *NETWORK_ERRORS):
            pass
    return {p: cache[p][0] for p in paths if p in cache}


# Processing: geometry, photos, saving
def drawing_to_polygon(map_out):
    drawings = (map_out or {}).get("all_drawings") or []
    polys = [d for d in drawings if (d.get("geometry") or {}).get("type") == "Polygon"]
    if not polys:
        return None, None
    note = "Several polygons drawn: only the last one is used." if len(polys) > 1 else None
    poly = shape(polys[-1]["geometry"])
    if len(poly.exterior.coords) < 4:
        return None, "A polygon needs at least 3 corner points."
    if not poly.is_valid:
        return None, "The polygon edges cross each other. Press Reset and redraw."
    return shapely.to_wkt(poly, rounding_precision=7), note


def get_preview(wkt, exclude_id=None):
    key = (wkt, exclude_id)
    cached = st.session_state.preview
    if cached and cached["key"] == key:
        return cached["data"]
    row = db_one(PREVIEW_SQL, {"wkt": wkt, "exclude": exclude_id})
    st.session_state.preview = {"key": key, "data": row}
    return row


def place_text(rec):
    return ", ".join(x for x in (rec["village"], rec["taluk"], rec["district"]) if x) or "Outside village boundaries"


def stamp_lines(stamp_time, plot_id, crop, preview):
    return [
        f"{stamp_time:%Y-%m-%d %H:%M:%S} IST  |  {plot_id}  |  {crop}",
        f"Lat {preview['lat']:.6f}, Lng {preview['lng']:.6f}  |  {place_text(preview)}",
    ]


def stamp_photo(raw, lines, max_edge=PHOTO_MAX_EDGE):
    with Image.open(io.BytesIO(raw)) as src:
        img = ImageOps.exif_transpose(src).convert("RGB")
    img.thumbnail((max_edge, max_edge), Image.Resampling.LANCZOS)
    width, height = img.size
    size = max(STAMP_MIN_FONT, int(width * STAMP_FONT_RATIO))
    font = ImageFont.load_default(size)
    measure = ImageDraw.Draw(img)
    while size > STAMP_MIN_FONT and max(measure.textlength(t, font=font) for t in lines) > width * 0.96:
        size -= 2
        font = ImageFont.load_default(size)
    pad, line_h = int(size * 0.6), int(size * 1.35)
    out = Image.new("RGB", (width, height + pad * 2 + line_h * len(lines)), "white")
    out.paste(img, (0, 0))
    draw = ImageDraw.Draw(out)
    stroke = size // 28  # bolder text only on large photos
    for i, text in enumerate(lines):
        draw.text((pad, height + pad + i * line_h), text, fill="black", font=font, stroke_width=stroke, stroke_fill="black")
    buf = io.BytesIO()
    out.save(buf, "JPEG", quality=PHOTO_JPEG_QUALITY, subsampling=0, optimize=True)
    return buf.getvalue()


def photo_path(username, plot_id, slot, replacement=False):
    suffix = f"_r{secrets.token_hex(4)}" if replacement else ""  # unique name, never overwrites a live photo
    return f"users/{username.lower()}/photos/{plot_id}_{slot}{suffix}.jpg"


def remove_photos(paths):
    if paths:
        try:
            get_bucket().remove(list(paths))
        except (StorageException, *NETWORK_ERRORS):
            pass


def save_new(auth, item):
    bucket, uploaded = get_bucket(), []
    try:
        with get_pool().connection() as conn:
            plot_id = conn.execute("select next_plot_id(%s) as pid", (auth["id"],)).fetchone()["pid"]
            lines = stamp_lines(item["stamp_time"], plot_id, item["crop"], item["preview"])
            paths = {}
            for slot in (1, 2):
                path = photo_path(auth["username"], plot_id, slot)
                bucket.upload(path, stamp_photo(item[f"raw{slot}"], lines), {"content-type": "image/jpeg", "upsert": "false"})
                uploaded.append(path)
                paths[slot] = path
            conn.execute(INSERT_SQL, {
                "plot_id": plot_id, "user_id": auth["id"], "username": auth["username"], "crop": item["crop"],
                "rice": item["rice"], "stage": item["stage"], "desc": item["desc"], "wkt": item["wkt"],
                "p1": paths[1], "p2": paths[2],
                "sdate": item["stamp_time"].date(), "stime": item["stamp_time"].time().replace(microsecond=0),
            })
        return plot_id
    except Exception:
        remove_photos(uploaded)
        raise


def save_edit(auth, rec, item):
    bucket, uploaded, replaced = get_bucket(), [], []
    paths = {1: None, 2: None}
    try:
        with get_pool().connection() as conn:
            lines = stamp_lines(item["stamp_time"], rec["plot_id"], item["crop"], item["preview"])
            for slot in (1, 2):
                raw = item.get(f"raw{slot}")
                if raw:
                    path = photo_path(auth["username"], rec["plot_id"], slot, replacement=True)
                    bucket.upload(path, stamp_photo(raw, lines), {"content-type": "image/jpeg", "upsert": "false"})
                    uploaded.append(path)
                    paths[slot] = path
                    replaced.append(rec[f"photo{slot}_path"])
            row = conn.execute(UPDATE_SQL, {
                "crop": item["crop"], "rice": item["rice"], "stage": item["stage"], "desc": item["desc"],
                "wkt": item["wkt"], "p1": paths[1], "p2": paths[2],
                "id": rec["id"], "user_id": auth["id"], "version": rec["version"],
            }).fetchone()
            if row is None:
                raise EditConflict()
    except Exception:
        remove_photos(uploaded)
        raise
    remove_photos([p for p in replaced if p])
    return rec["plot_id"]


def run_save(auth, item, rec=None):
    try:
        plot_id = save_edit(auth, rec, item) if rec else save_new(auth, item)
    except NETWORK_ERRORS:
        if rec:
            st.error("Network problem. The changes were not saved. Try again when the signal improves.")
            return False
        st.session_state.pending.append(item)
        flash("warning", "Network problem. The survey is kept as pending and will sync automatically.")
        return True
    except EditConflict:
        st.error("This record was changed or deleted since you opened it. Reopen it from My records.")
        return False
    except UnidentifiedImageError:
        st.error("One of the photos could not be read. Use a JPEG, PNG or HEIC photo.")
        return False
    except psycopg.Error as err:
        st.error(f"Not saved: {err.diag.message_primary or err}")
        return False
    except StorageException as err:
        st.error(f"Photo upload failed: {err}")
        return False
    clear_survey_caches()
    flash("success", f"{plot_id} {'updated' if rec else 'saved'} successfully.")
    return True


def retry_pending(auth, force=False):
    if not st.session_state.pending:
        return
    if not force and time.time() - st.session_state.pending_tried_at < PENDING_RETRY_S:
        return
    st.session_state.pending_tried_at = time.time()
    remaining = []
    for item in st.session_state.pending:
        try:
            plot_id = save_new(auth, item)
            flash("success", f"Pending survey synced as {plot_id}.")
        except NETWORK_ERRORS:
            remaining.append(item)
        except Exception as err:
            remaining.append(item)
            flash("error", f"A pending survey could not be saved: {err}")
    if len(remaining) != len(st.session_state.pending):
        clear_survey_caches()
    st.session_state.pending = remaining


# Wizard state callbacks
def reset_wizard():
    for key, value in FORM_DEFAULTS.items():
        st.session_state[key] = value
    st.session_state.wiz = empty_wizard()
    st.session_state.edit_rec = None
    st.session_state.preview = None
    st.session_state.focus = None
    st.session_state.map_nonce += 1
    st.session_state.up_nonce = {1: st.session_state.up_nonce[1] + 1, 2: st.session_state.up_nonce[2] + 1}


def apply_pending_reset():
    if st.session_state.reset_pending:
        reset_wizard()
        st.session_state.page = PAGE_HOME
        st.session_state.reset_pending = False


def go(page):
    st.session_state.page = page


def go_home():
    reset_wizard()
    st.session_state.page = PAGE_HOME


def new_survey():
    reset_wizard()
    st.session_state.page = PAGE_DRAW


def redraw():
    st.session_state.wiz["wkt"] = None
    st.session_state.wiz["preview"] = None
    st.session_state.preview = None
    st.session_state.map_nonce += 1


def start_edit(rec):
    reset_wizard()
    crop_known = rec["crop_name"] in CROP_OPTIONS
    st.session_state.f_crop = rec["crop_name"] if crop_known else "Other"
    st.session_state.f_crop_other = "" if crop_known else rec["crop_name"]
    st.session_state.f_rice = rec["rice_method"] if rec["rice_method"] in RICE_METHODS else RICE_METHODS[0]
    st.session_state.f_stage = rec["crop_stage"] if rec["crop_stage"] in STAGE_OPTIONS else DEFAULT_STAGE
    st.session_state.f_desc = rec["description"] or ""
    st.session_state.edit_rec = rec
    st.session_state.focus = (rec["centroid_lat"], rec["centroid_lng"], RECORD_ZOOM)
    st.session_state.page = PAGE_DRAW


def view_on_map(rec):
    st.session_state.focus = (rec["centroid_lat"], rec["centroid_lng"], RECORD_ZOOM)
    st.session_state.map_nonce += 1
    st.session_state.page = PAGE_MAP


def store_photo(slot, key):
    upload = st.session_state.get(key)
    if upload is not None:
        st.session_state.wiz["photos"][slot] = upload.getvalue()
        st.session_state.wiz["stamped"].pop(slot, None)
        st.session_state.up_nonce = {**st.session_state.up_nonce, slot: st.session_state.up_nonce[slot] + 1}


def sync_now():
    retry_pending(st.session_state.auth, force=True)


def refresh_data():
    clear_survey_caches()
    st.session_state.signed_urls = {}


def current_crop():
    if st.session_state.f_crop == "Other":
        return st.session_state.f_crop_other.strip() or None
    return st.session_state.f_crop


# Map
def build_base_map(focus, can_draw):
    location, zoom = ((focus[0], focus[1]), focus[2]) if focus else (DEFAULT_CENTER, DEFAULT_ZOOM)
    fmap = folium.Map(location=location, zoom_start=zoom, tiles=None, max_zoom=21, control_scale=True)
    for name, url in BASEMAPS:
        folium.TileLayer(url, attr="Map data &copy; Google", name=name, subdomains="0123",
                         max_zoom=21, max_native_zoom=20).add_to(fmap)
    if can_draw:
        fmap.get_root().header.add_child(folium.Element(MAP_DRAW_CSS))
        Draw(
            draw_options={
                "polyline": False, "rectangle": False, "circle": False, "marker": False, "circlemarker": False,
                "polygon": {
                    "allowIntersection": False, "showArea": True, "metric": True, "guidelineDistance": 5,
                    "drawError": {"color": COLOR_PIN, "message": "Edges cannot cross"},
                    "shapeOptions": {"color": COLOR_DRAW, "weight": 3, "opacity": 1, "fillOpacity": 0.25},
                },
            },
            edit_options={"edit": False, "remove": False},
        ).add_to(fmap)
    # Opens at the phone's GPS position unless a record is being shown
    LocateControl(auto_start=focus is None, setView="once", initialZoomLevel=LOCATE_ZOOM, flyTo=False,
                  showPopup=False, strings={"title": "My location"}).add_to(fmap)
    return fmap


def view_bbox(map_state):
    bounds = (map_state or {}).get("bounds") or {}
    sw, ne = bounds.get("_southWest") or {}, bounds.get("_northEast") or {}
    zoom = (map_state or {}).get("zoom") or 0
    if zoom < MIN_DATA_ZOOM or None in (sw.get("lat"), sw.get("lng"), ne.get("lat"), ne.get("lng")):
        return None
    snap = BBOX_SNAP_DEG
    bbox = (
        round(math.floor(sw["lng"] / snap) * snap, 4), round(math.floor(sw["lat"] / snap) * snap, 4),
        round(math.ceil(ne["lng"] / snap) * snap, 4), round(math.ceil(ne["lat"] / snap) * snap, 4),
    )
    if bbox[2] - bbox[0] > MAX_BBOX_SPAN_DEG or bbox[3] - bbox[1] > MAX_BBOX_SPAN_DEG:
        return None
    return bbox


def single_shape_group(name, wkt, color, label):
    fg = folium.FeatureGroup(name=name)
    if wkt:
        folium.GeoJson(
            mapping(shapely.from_wkt(wkt)),
            style_function=lambda f, c=color: {"color": c, "fillColor": c, "weight": 3, "fillOpacity": 0.22},
            tooltip=label,
        ).add_to(fg)
    return fg


def build_feature_groups(villages, plots, user_id, edit_rec, stored_wkt):
    fg_vil = folium.FeatureGroup(name="Villages")
    if villages:
        folium.GeoJson(
            {"type": "FeatureCollection", "features": [
                {"type": "Feature", "geometry": v["geometry"], "properties": {"label": v["label"]}} for v in villages]},
            style_function=lambda f: {"color": COLOR_VILLAGE, "weight": 1.5, "fillOpacity": 0.02},
            tooltip=folium.GeoJsonTooltip(fields=["label"], labels=False),
        ).add_to(fg_vil)
    groups = [fg_vil]
    mine = [r for r in plots if r["user_id"] == user_id]
    team = [r for r in plots if r["user_id"] != user_id]
    for name, rows, color in (("Team plots", team, COLOR_TEAM), ("My plots", mine, COLOR_MINE)):
        fg = folium.FeatureGroup(name=name)
        if rows:
            folium.GeoJson(
                {"type": "FeatureCollection", "features": [
                    {"type": "Feature", "geometry": json.loads(r["gj"]),
                     "properties": {"label": f"{r['plot_id']} | {r['crop_name']} | {r['area_ha']:.2f} ha | {r['username']}"}}
                    for r in rows]},
                style_function=lambda f, c=color: {"color": c, "fillColor": c, "weight": 2.5, "fillOpacity": 0.3},
                tooltip=folium.GeoJsonTooltip(fields=["label"], labels=False),
            ).add_to(fg)
        groups.append(fg)
    groups.append(single_shape_group("Editing", edit_rec["wkt"] if edit_rec else None, COLOR_EDIT,
                                     f"Saved polygon {edit_rec['plot_id']}" if edit_rec else ""))
    groups.append(single_shape_group("Current polygon", stored_wkt, COLOR_DRAW, "Current polygon"))
    return groups


def render_legend():
    st.markdown(
        f"<div class='gt-legend'><span><i style='background:{COLOR_MINE}'></i>My plots</span>"
        f"<span><i style='background:{COLOR_TEAM}'></i>Team plots</span>"
        f"<span><i style='border:2px solid {COLOR_VILLAGE}'></i>Villages</span>"
        f"<span><i style='background:{COLOR_DRAW}'></i>Current</span>"
        f"<span><i style='background:{COLOR_EDIT}'></i>Saved (editing)</span></div>",
        unsafe_allow_html=True,
    )


def render_map(auth, can_draw, stored_wkt=None):
    map_key = f"map_{st.session_state.map_nonce}"
    bbox = view_bbox(st.session_state.get(map_key))  # last view reported by the map
    villages = villages_in_bbox(bbox) if bbox else []
    plots = plots_in_bbox(bbox) if bbox else []
    groups = build_feature_groups(villages, plots, auth["id"], st.session_state.edit_rec, stored_wkt)
    render_legend()
    out = st_folium(
        build_base_map(st.session_state.focus, can_draw), key=map_key, height=MAP_HEIGHT,
        use_container_width=True, feature_group_to_add=groups, layer_control=folium.LayerControl(collapsed=True),
        returned_objects=["all_drawings", "bounds", "zoom"],
    )
    if bbox is None:
        st.caption(f"Zoom in (level {MIN_DATA_ZOOM}+) or tap the location button to load villages and plots.")
    return out


# Shared page parts
def render_page_title(title, home_label="Home"):
    with st.container(horizontal=True, vertical_alignment="center"):
        st.button(home_label, on_click=go_home, icon=":material/home:", type="tertiary")
        st.markdown(f"<div class='gt-page-title'>{title}</div>", unsafe_allow_html=True)


def info_line(preview):
    return (f"{preview['area_ha']:.2f} ha · {preview['area_ha'] * HA_TO_ACRES:.2f} ac · {preview['perimeter_m']:.0f} m · "
            f"{place_text(preview)} · {preview['lat']:.6f}, {preview['lng']:.6f}")


def survey_text(rec):
    if rec.get("survey_date") is None:
        return "Survey time not recorded"
    return f"Survey {rec['survey_date']:%Y-%m-%d} {rec['survey_time']:%H:%M:%S} IST"


def render_pending_banner():
    n_pending = len(st.session_state.pending)
    if n_pending:
        st.warning(f"{n_pending} survey(s) waiting to sync. Keep this page open.")
        st.button(f"Sync now ({n_pending})", on_click=sync_now, type="primary", icon=":material/sync:", width="stretch")


# Field pages
def page_home(auth):
    render_header(auth)
    show_flash()
    st.markdown(f"<div class='gt-welcome'>Welcome, {auth['display_name'] or auth['username']}</div>",
                unsafe_allow_html=True)
    render_pending_banner()
    st.button("New survey", on_click=new_survey, type="primary", icon=":material/add_location_alt:", width="stretch")
    st.button("My records", on_click=go, args=(PAGE_RECORDS,), icon=":material/list_alt:", width="stretch")
    st.divider()
    with st.container(horizontal=True):
        st.button("Refresh", on_click=refresh_data, icon=":material/refresh:", width="stretch")
        st.button("Log out", on_click=request_logout, icon=":material/logout:", width="stretch")


def current_polygon(map_out):
    drawn, note = drawing_to_polygon(map_out)
    rec, wiz = st.session_state.edit_rec, st.session_state.wiz
    if drawn:
        return drawn, drawn, note
    if wiz["wkt"]:
        return wiz["wkt"], wiz["wkt"], note
    if rec:
        return rec["wkt"], None, note
    return None, None, note


def page_draw(auth):
    rec = st.session_state.edit_rec
    render_header(auth)
    render_page_title(f"Edit {rec['plot_id']}: polygon" if rec else "Draw the field boundary", "Cancel")
    st.markdown("<div class='gt-hint'>Tap the pentagon tool, tap each field corner, then tap the first pin "
                "(or Finish) to close the polygon.</div>", unsafe_allow_html=True)
    map_out = render_map(auth, can_draw=True, stored_wkt=st.session_state.wiz["wkt"])
    wkt, new_geom, note = current_polygon(map_out)
    if note and wkt is None:
        st.error(note)
    elif note:
        st.warning(note)

    preview = None
    if wkt:
        try:
            preview = get_preview(wkt, rec["id"] if rec else None)
        except NETWORK_ERRORS:
            st.error("Cannot reach the database to check the polygon. Try again when the signal improves.")
    if preview:
        prefix = "Saved polygon: " if rec and new_geom is None else ""
        st.caption(prefix + info_line(preview))
        if preview["area_ha"] > MAX_AREA_HA:
            st.error(f"Larger than {MAX_AREA_HA:g} ha. Press Redraw and draw a smaller field.")
        if preview["overlaps"]:
            st.warning(f"Overlaps existing plot(s): {', '.join(preview['overlaps'])}")

    ok = preview is not None and preview["area_ha"] <= MAX_AREA_HA
    with st.container(horizontal=True):
        st.button("Redraw", on_click=redraw, icon=":material/restart_alt:", width="stretch")
        if st.button("Next", type="primary", icon=":material/arrow_forward:", width="stretch", disabled=not ok):
            st.session_state.wiz["wkt"] = new_geom
            st.session_state.wiz["preview"] = preview
            st.session_state.page = PAGE_CROP
            st.rerun()


def page_crop(auth):
    rec, preview = st.session_state.edit_rec, st.session_state.wiz["preview"]
    if preview is None:
        go(PAGE_DRAW)
        st.rerun()
    render_header(auth)
    render_page_title(f"Edit {rec['plot_id']}: crop and location" if rec else "Crop and location", "Cancel")
    code = f" ({preview['village_code']})" if preview["village"] else ""
    st.caption(info_line(preview) + code)
    if preview["overlaps"]:
        st.warning(f"Overlaps existing plot(s): {', '.join(preview['overlaps'])}")
    with st.container(border=True):
        st.markdown("<div class='gt-card-title'>Crop details</div>", unsafe_allow_html=True)
        st.selectbox("Crop type *", CROP_OPTIONS, index=None, placeholder="Select crop", key="f_crop",
                     persist_state="session")
        if st.session_state.f_crop == "Other":
            st.text_input("Crop name *", key="f_crop_other", persist_state="session")
        if st.session_state.f_crop == "Paddy":
            st.selectbox("Rice method", RICE_METHODS, key="f_rice", persist_state="session")
        st.selectbox("Growth stage", STAGE_OPTIONS, key="f_stage", persist_state="session")
        st.text_area("Field and crop description (optional)", key="f_desc", height=80, persist_state="session")
    with st.container(horizontal=True):
        st.button("Back", on_click=go, args=(PAGE_DRAW,), icon=":material/arrow_back:", width="stretch")
        st.button("Next", on_click=go, args=(PAGE_PHOTOS,), type="primary", icon=":material/arrow_forward:",
                  width="stretch", disabled=not current_crop())


def stamped_preview(slot, raw, lines):
    key = (hashlib.sha1(raw).hexdigest(), tuple(lines))
    cached = st.session_state.wiz["stamped"].get(slot)
    if cached and cached["key"] == key:
        return cached["jpg"]
    jpg = stamp_photo(raw, lines, max_edge=PREVIEW_MAX_EDGE)
    st.session_state.wiz["stamped"][slot] = {"key": key, "jpg": jpg}
    return jpg


def page_photos(auth):
    rec, wiz = st.session_state.edit_rec, st.session_state.wiz
    preview, crop = wiz["preview"], current_crop()
    if preview is None or not crop:
        go(PAGE_CROP if preview else PAGE_DRAW)
        st.rerun()
    render_header(auth)
    render_page_title(f"Edit {rec['plot_id']}: photos" if rec else "Photos and submit", "Cancel")

    rice = f" ({st.session_state.f_rice})" if crop == "Paddy" else ""
    st.caption(f"{crop}{rice} · {st.session_state.f_stage} · {info_line(preview)}")

    year = datetime.now(IST).year
    plot_label = rec["plot_id"] if rec else f"GT-{year}-{auth['user_no']:02d}-XXXXX"
    lines = stamp_lines(datetime.now(IST).replace(second=0), plot_label, crop, preview)
    titles = {1: "Photo 1: field wide view", 2: "Photo 2: crop close-up"}
    for slot in (1, 2):
        with st.container(border=True):
            required = "" if rec else " *"
            st.markdown(f"<div class='gt-card-title'>{titles[slot]}{required}</div>", unsafe_allow_html=True)
            raw = wiz["photos"].get(slot)
            if raw:
                try:
                    st.image(stamped_preview(slot, raw, lines), width="stretch",
                             caption="Stamp preview: the Plot ID and time are set on Submit" if not rec else "Stamp preview")
                except (UnidentifiedImageError, OSError):
                    wiz["photos"].pop(slot, None)
                    st.error("This photo could not be read. Choose a JPEG, PNG or HEIC photo.")
            elif rec:
                st.caption("Current photo is kept unless you choose a new one.")
            key = f"up{slot}_{st.session_state.up_nonce[slot]}"
            st.file_uploader("Change photo" if raw else "Take or choose photo", type=PHOTO_TYPES, key=key,
                             max_upload_size=PHOTO_MAX_MB, on_change=store_photo, args=(slot, key))

    have_both = all(wiz["photos"].get(s) for s in (1, 2))
    if not rec and not have_both:
        st.caption("Both photos are required.")
    with st.container(horizontal=True):
        st.button("Back", on_click=go, args=(PAGE_CROP,), icon=":material/arrow_back:", width="stretch")
        submit = st.button("Update" if rec else "Submit", type="primary", icon=":material/cloud_upload:",
                           width="stretch", disabled=not (rec or have_both))
    if submit:
        item = {
            "wkt": wiz["wkt"], "preview": preview, "crop": crop,
            "rice": st.session_state.f_rice if crop == "Paddy" else None, "stage": st.session_state.f_stage,
            "desc": st.session_state.f_desc.strip() or None,
            "raw1": wiz["photos"].get(1), "raw2": wiz["photos"].get(2), "stamp_time": datetime.now(IST),
        }
        with st.spinner("Stamping photos and saving..."):
            ok = run_save(auth, item, rec)
        if ok:
            st.session_state.reset_pending = True
            st.rerun()


def page_records(auth):
    render_header(auth)
    render_page_title("My records")
    show_flash()
    try:
        records = my_records(auth["id"])
    except NETWORK_ERRORS:
        st.error("Cannot reach the database. Try again when the signal improves.")
        return
    k1, k2, k3, k4 = st.columns(4)
    k1.metric("GT plots", len(records))
    k2.metric("Area (ha)", f"{sum(r['area_ha'] or 0 for r in records):.2f}")
    k3.metric("Crops", len({r["crop_name"] for r in records}))
    k4.metric("Photos", sum(bool(r["photo1_path"]) + bool(r["photo2_path"]) for r in records))

    s1, s2 = st.columns([3, 1])
    query = s1.text_input("Search", placeholder="Plot ID, crop, village, taluk, district").strip().lower()
    crop = s2.selectbox("Crop", ["All crops", *sorted({r["crop_name"] for r in records})])
    shown = [
        r for r in records
        if (crop == "All crops" or r["crop_name"] == crop)
        and (not query or query in " ".join(str(r[k] or "") for k in
             ("plot_id", "crop_name", "rice_method", "village", "taluk", "district", "description")).lower())
    ]
    if not shown:
        st.info("No matching records.")
        return
    pages = (len(shown) - 1) // RECORDS_PER_PAGE + 1
    page = st.number_input("Page", 1, pages, 1) if pages > 1 else 1
    page_rows = shown[(page - 1) * RECORDS_PER_PAGE: page * RECORDS_PER_PAGE]
    urls = get_signed_urls([p for r in page_rows for p in (r["photo1_path"], r["photo2_path"]) if p])
    for rec in page_rows:
        render_record_card(auth, rec, urls)


def render_record_card(auth, rec, urls):
    with st.container(border=True):
        top, area = st.columns([3, 1])
        rice = f" ({rec['rice_method']})" if rec["rice_method"] else ""
        badges = f"<span class='gt-badge'>{rec['crop_name']}{rice}</span>"
        if rec["crop_stage"]:
            badges += f"<span class='gt-badge blue'>{rec['crop_stage']}</span>"
        if rec["overlap_plot_ids"]:
            badges += f"<span class='gt-badge warn'>Overlaps {', '.join(rec['overlap_plot_ids'])}</span>"
        top.markdown(f"<div class='gt-card-title'>{rec['plot_id']}</div>{badges}", unsafe_allow_html=True)
        top.caption(f"{place_text(rec)} | {survey_text(rec)}")
        area.markdown(f"**{rec['area_ha']:.2f} ha**")
        area.caption(f"{rec['area_ha'] * HA_TO_ACRES:.2f} ac")
        if rec["photos_purged_at"] and not (rec["photo1_path"] or rec["photo2_path"]):
            st.caption(f"Photos archived offline on {rec['photos_purged_at'].astimezone(IST):%Y-%m-%d}")
        else:
            c1, c2 = st.columns(2)
            for col, slot in ((c1, 1), (c2, 2)):
                url = urls.get(rec[f"photo{slot}_path"])
                if url:
                    col.image(url, width="stretch")
                else:
                    col.caption(f"Photo {slot} not available")
        if rec["description"]:
            st.caption(rec["description"])
        with st.container(horizontal=True):
            st.button("Map", key=f"map_{rec['id']}", on_click=view_on_map, args=(rec,), icon=":material/map:")
            st.button("Edit", key=f"edit_{rec['id']}", on_click=start_edit, args=(rec,), icon=":material/edit:")
            with st.popover("Delete", icon=":material/delete:"):
                st.write(f"Delete {rec['plot_id']}? It will be archived and hidden from your records.")
                if st.button("Yes, delete", key=f"del_{rec['id']}", type="primary"):
                    try:
                        row = db_one(ARCHIVE_SQL, (auth["id"], rec["id"], auth["id"]))
                        clear_survey_caches()
                        flash("success", f"{row['plot_id']} deleted." if row else "Record was already deleted.")
                    except NETWORK_ERRORS:
                        flash("error", "Cannot reach the database. Not deleted.")
                    st.rerun()


def page_map(auth):
    render_header(auth)
    if auth["role"] in ADMIN_ROLES:
        render_admin_nav()
    else:
        with st.container(horizontal=True):
            st.button("Home", on_click=go_home, icon=":material/home:", width="stretch")
            st.button("My records", on_click=go, args=(PAGE_RECORDS,), icon=":material/list_alt:", width="stretch")
    render_map(auth, can_draw=False)


# Admin: dashboard, records, exports
def admin_filters(key):
    users = db_all("select id, user_no, username, coalesce(display_name, username) as name from app_users "
                   "where role = 'field' and not is_pending order by user_no")
    names = {u["id"]: f"{u['user_no']:02d} {u['name']}" for u in users}
    today = datetime.now(IST).date()
    f1, f2 = st.columns([1, 2])
    period = f1.date_input("Period", (today - timedelta(days=DASHBOARD_DEFAULT_DAYS), today), max_value=today,
                           key=f"{key}_period")
    picked = f2.multiselect("Users", list(names), format_func=names.get, placeholder="All users", key=f"{key}_users")
    if not isinstance(period, (tuple, list)) or len(period) != 2:
        st.info("Select both a start and an end date.")
        return None, None
    params = {"d0": period[0], "d1": period[1], "all": not picked, "ids": picked or [0], "today": today}
    return params, period


def page_dashboard(auth):
    render_header(auth)
    render_admin_nav()
    show_flash()
    params, period = admin_filters("dash")
    if params is None:
        return
    progress = pd.DataFrame(db_all(PROGRESS_SQL, params))
    daily = pd.DataFrame(db_all(DAILY_SQL, params))
    crops = pd.DataFrame(db_all(CROP_SQL, params))

    has = not progress.empty
    k1, k2, k3, k4 = st.columns(4)
    k1.metric("GT plots", int(progress["plots"].sum()) if has else 0)
    k2.metric("Area (ha)", f"{progress['area_ha'].sum():.2f}" if has else "0.00")
    k3.metric("Active surveyors", int((progress["plots"] > 0).sum()) if has else 0)
    k4.metric("Plots today", int(progress["today"].sum()) if has else 0)

    with st.container(border=True):
        st.markdown("<div class='gt-card-title'>User-wise progress</div>", unsafe_allow_html=True)
        if not has:
            st.info("No field users yet.")
        else:
            progress["last_survey"] = progress["last_survey"].map(
                lambda t: t.strftime("%Y-%m-%d %H:%M") if pd.notna(t) else "None")
            progress["user"] = progress["user_no"].map(lambda n: f"{n:02d}") + " " + progress["name"]
            st.dataframe(
                progress[["user", "plots", "area_ha", "today", "crops", "villages", "last_survey", "is_active"]],
                hide_index=True, width="stretch",
                column_config={
                    "user": "User",
                    "plots": st.column_config.ProgressColumn("Plots", format="%d", min_value=0,
                                                             max_value=max(int(progress["plots"].max()), 1)),
                    "area_ha": st.column_config.NumberColumn("Area (ha)", format="%.2f"),
                    "today": "Today", "crops": "Crops", "villages": "Villages",
                    "last_survey": "Last survey (IST)", "is_active": "Active",
                },
            )
    c1, c2 = st.columns([3, 2])
    with c1.container(border=True):
        st.markdown("<div class='gt-card-title'>Plots per day</div>", unsafe_allow_html=True)
        if daily.empty:
            st.caption("No surveys in this period.")
        else:
            st.bar_chart(daily.set_index("day")["plots"], color=COLOR_MINE, x_label="Date", y_label="Plots")
    with c2.container(border=True):
        st.markdown("<div class='gt-card-title'>Crops</div>", unsafe_allow_html=True)
        if crops.empty:
            st.caption("No surveys in this period.")
        else:
            st.dataframe(crops, hide_index=True, width="stretch", column_config={
                "crop": "Crop", "plots": "Plots", "area_ha": st.column_config.NumberColumn("Area (ha)", format="%.2f")})

    with st.container(border=True):
        st.markdown("<div class='gt-card-title'>Downloads (active surveys, current filters)</div>", unsafe_allow_html=True)
        sig = ("dash", params["d0"], params["d1"], params["all"], tuple(params["ids"]))
        render_export_buttons(sig, f"cropgt_{period[0]:%Y%m%d}_{period[1]:%Y%m%d}",
                              lambda: db_all(EXPORT_FILTER_SQL, params))


def build_gpkg(rows):
    df = pd.DataFrame(rows)
    geoms = shapely.from_wkb([bytes(w) for w in df.pop("wkb")])
    for slot in (1, 2):
        df[f"photo{slot}_file"] = [
            f"photos/{u}/{p}_{slot}.jpg" if path else None
            for u, p, path in zip(df["username"], df["plot_id"], df[f"photo{slot}_path"])
        ]
    df["overlap_plot_ids"] = df["overlap_plot_ids"].map(lambda v: ", ".join(v) if v else None)
    df["survey_date"] = df["survey_date"].map(lambda d: d.isoformat() if pd.notna(d) else None)
    df["survey_time"] = df["survey_time"].map(lambda t: t.strftime("%H:%M:%S") if pd.notna(t) else None)
    for col in ("created_at", "updated_at", "archived_at", "photos_purged_at"):
        df[col] = df[col].map(lambda t: t.astimezone(IST).strftime("%Y-%m-%d %H:%M:%S") if pd.notna(t) else None)
    gdf = gpd.GeoDataFrame(df, geometry=geoms, crs="EPSG:4326")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "gt_surveys.gpkg"
        gdf.to_file(path, layer="gt_surveys", driver="GPKG")
        return path.read_bytes()


def build_zip(rows, gpkg_bytes):
    jobs = {}
    for r in rows:
        for slot in (1, 2):
            if r[f"photo{slot}_path"]:
                jobs[f"photos/{r['username']}/{r['plot_id']}_{slot}.jpg"] = (r[f"photo{slot}_path"], r["record_id"])
    bucket, failed = get_bucket(), []
    buf = io.BytesIO()
    progress = st.progress(0.0, text=f"Downloading {len(jobs)} photos...")
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_STORED) as zf:
        zf.writestr("gt_surveys.gpkg", gpkg_bytes)
        pool = ThreadPoolExecutor(max_workers=DOWNLOAD_WORKERS)
        futures = {pool.submit(bucket.download, path): arc for arc, (path, _) in jobs.items()}
        done = 0
        try:
            for fut in as_completed(futures, timeout=DOWNLOAD_TIMEOUT_S):
                arc = futures[fut]
                try:
                    zf.writestr(arc, fut.result())
                except Exception:
                    failed.append(arc)
                done += 1
                progress.progress(done / max(len(jobs), 1), text=f"Downloaded {done} of {len(jobs)} photos")
        except FuturesTimeout:
            failed.extend(arc for f, arc in futures.items() if not f.done())
        finally:
            pool.shutdown(wait=False, cancel_futures=True)
        if failed:
            zf.writestr("missing_photos.txt", "\n".join(sorted(failed)))
    progress.empty()
    failed_ids = {jobs[arc][1] for arc in failed}
    ok_ids = {r["record_id"] for r in rows} - failed_ids  # records whose photos are all in the ZIP
    return buf.getvalue(), len(failed), ok_ids


def mark_downloaded():
    export = st.session_state.export
    if export and export.get("ok_ids"):
        st.session_state.downloaded_ids = st.session_state.downloaded_ids | export["ok_ids"]


def render_export_buttons(sig, stem, fetch_rows):
    export = st.session_state.export
    if export and export["sig"] != sig:
        st.session_state.export = export = None
    with st.container(horizontal=True):
        make_gpkg = st.button("Prepare GPKG", icon=":material/map:", width="stretch", key=f"gpkg_{sig[0]}")
        make_zip = st.button("Prepare GPKG + photos ZIP", icon=":material/photo_library:", width="stretch",
                             key=f"zip_{sig[0]}")
    if make_gpkg or make_zip:
        rows = fetch_rows()
        if not rows:
            st.warning("No surveys to export.")
        elif make_zip and len(rows) > MAX_ZIP_RECORDS:
            st.error(f"{len(rows)} surveys selected. The photos ZIP is limited to {MAX_ZIP_RECORDS} surveys: "
                     "narrow the selection.")
        else:
            with st.spinner("Building GeoPackage..."):
                gpkg = build_gpkg(rows)
            if make_gpkg:
                export = {"sig": sig, "data": gpkg, "name": f"{stem}.gpkg", "mime": "application/geopackage+sqlite3",
                          "note": f"{len(rows)} surveys", "ok_ids": set()}
            else:
                data, n_failed, ok_ids = build_zip(rows, gpkg)
                note = f"{len(rows)} surveys" + (f", {n_failed} photos missing (listed in the ZIP)" if n_failed else "")
                export = {"sig": sig, "data": data, "name": f"{stem}.zip", "mime": "application/zip",
                          "note": note, "ok_ids": ok_ids}
            st.session_state.export = export
    if export:
        st.download_button(f"Download {export['name']}", export["data"], file_name=export["name"],
                           mime=export["mime"], type="primary", icon=":material/download:", width="stretch",
                           on_click=mark_downloaded, key=f"dl_{sig[0]}")
        st.caption(f"{export['note']} | {len(export['data']) / 1e6:.1f} MB")


def delete_records_permanently(rec_ids):
    bucket, deleted, failed = get_bucket(), [], []
    for start in range(0, len(rec_ids), STORAGE_BATCH):
        batch = rec_ids[start:start + STORAGE_BATCH]
        try:
            with get_pool().connection() as conn:
                rows = conn.execute("delete from gt_surveys where id = any(%s::uuid[]) "
                                    "returning plot_id, photo1_path, photo2_path", (batch,)).fetchall()
                paths = [p for r in rows for p in (r["photo1_path"], r["photo2_path"]) if p]
                if paths:
                    bucket.remove(paths)  # an error here rolls back the row delete
            deleted.extend(r["plot_id"] for r in rows)
        except (StorageException, psycopg.Error, *NETWORK_ERRORS):
            failed.extend(batch)
    return deleted, failed


def purge_photos(rec_ids):
    bucket, purged, failed = get_bucket(), [], []
    for start in range(0, len(rec_ids), STORAGE_BATCH):
        batch = rec_ids[start:start + STORAGE_BATCH]
        try:
            with get_pool().connection() as conn:
                rows = conn.execute("select id::text as id, plot_id, photo1_path, photo2_path from gt_surveys "
                                    "where id = any(%s::uuid[]) for update", (batch,)).fetchall()
                paths = [p for r in rows for p in (r["photo1_path"], r["photo2_path"]) if p]
                if paths:
                    bucket.remove(paths)
                conn.execute("update gt_surveys set photo1_path = null, photo2_path = null, photos_purged_at = now() "
                             "where id = any(%s::uuid[])", (batch,))
            purged.extend(r["plot_id"] for r in rows)
        except (StorageException, psycopg.Error, *NETWORK_ERRORS):
            failed.extend(batch)
    return purged, failed


def render_confirmed_action(label, count, key, help_text):
    with st.expander(label, icon=":material/warning:"):
        st.caption(help_text)
        typed = st.text_input(f"Type {count} to confirm", key=f"confirm_{key}")
        return st.button(label, key=f"run_{key}", type="primary", disabled=typed.strip() != str(count) or count == 0)


def page_admin_records(auth):
    render_header(auth)
    render_admin_nav()
    show_flash()
    params, period = admin_filters("adm")
    if params is None:
        return
    status = st.segmented_control("Status", ["active", "archived", "all"], default="active", key="adm_status",
                                  format_func=str.title, required=True)
    rows = db_all(ADMIN_RECORDS_SQL, {**params, "status": status})
    if not rows:
        st.info("No records match the filters.")
        return
    df = pd.DataFrame(rows)
    df["status"] = df["is_deleted"].map({True: "Archived", False: "Active"})
    df["photos"] = [
        "Removed " + p.astimezone(IST).strftime("%Y-%m-%d") if pd.notna(p) else ("Yes" if (a or b) else "No")
        for p, a, b in zip(df["photos_purged_at"], df["photo1_path"], df["photo2_path"])
    ]
    df["survey"] = [f"{r['survey_date']:%Y-%m-%d} {r['survey_time']:%H:%M}" if r["survey_date"] else "" for r in rows]
    df["place"] = [place_text(r) for r in rows]
    if len(rows) >= ADMIN_RECORDS_LIMIT:
        st.caption(f"Showing the latest {ADMIN_RECORDS_LIMIT} records. Narrow the filters to see older ones.")
    event = st.dataframe(
        df[["plot_id", "username", "crop_name", "place", "area_ha", "survey", "status", "photos"]],
        hide_index=True, width="stretch", on_select="rerun", selection_mode="multi-row",
        key=f"adm_tbl_{st.session_state.admin_tbl_nonce}",
        column_config={"plot_id": "Plot ID", "username": "User", "crop_name": "Crop", "place": "Village, taluk, district",
                       "area_ha": st.column_config.NumberColumn("Area (ha)", format="%.2f"),
                       "survey": "Survey (IST)", "status": "Status", "photos": "Photos"},
    )
    selected = [rows[i]["id"] for i in event.selection.rows]
    st.caption(f"{len(selected)} record(s) selected. Tick rows in the table to act on them.")
    if not selected:
        return

    with st.container(border=True):
        st.markdown("<div class='gt-card-title'>Download selected</div>", unsafe_allow_html=True)
        render_export_buttons(("sel", tuple(sorted(selected))), f"cropgt_selected_{datetime.now(IST):%Y%m%d_%H%M}",
                              lambda: db_all(EXPORT_IDS_SQL, {"rec_ids": selected}))

    with_photos = {r["id"] for r in rows if r["photo1_path"] or r["photo2_path"]}
    purgeable = [i for i in selected if i in with_photos and i in st.session_state.downloaded_ids]
    blocked = len([i for i in selected if i in with_photos]) - len(purgeable)
    if blocked:
        st.caption(f"{blocked} selected record(s) have photos that are not in a downloaded ZIP yet, "
                   "so their photos cannot be removed.")
    if render_confirmed_action("Remove photos only", len(purgeable), "purge",
                               "Deletes the photos from storage. The records stay, marked as photos archived offline."):
        purged, failed = purge_photos(purgeable)
        finish_admin_action(f"Photos removed for {len(purged)} record(s).", failed)
    if render_confirmed_action("Delete permanently", len(selected), "delete",
                               "Deletes the records and their photos. This cannot be undone."):
        deleted, failed = delete_records_permanently(selected)
        finish_admin_action(f"{len(deleted)} record(s) deleted permanently.", failed)


def finish_admin_action(msg, failed):
    flash("success", msg)
    if failed:
        flash("error", f"{len(failed)} record(s) were not changed because of a storage or network error. Try again.")
    clear_survey_caches()
    st.session_state.export = None
    st.session_state.admin_tbl_nonce += 1
    st.rerun()

# Admin: users
USERS_SQL = """
select u.id, u.username, coalesce(u.display_name, '') as display_name, u.user_no, u.role, u.is_active, u.is_pending,
       u.created_at, u.last_login_at, u.locked_until, u.reset_pin_expires,
       (select count(*) from user_sessions s where s.user_id = u.id) as sessions
from app_users u
order by u.is_pending desc, case u.role when 'master' then 0 when 'admin' then 1 else 2 end, u.user_no nulls last, u.username
"""


def can_manage(actor, target):
    if target["id"] == actor["id"] or target["role"] == ROLE_MASTER:
        return False
    if actor["role"] == ROLE_MASTER:
        return True
    return actor["role"] == ROLE_ADMIN and target["role"] == ROLE_FIELD


def next_free_user_no():
    row = db_one(f"select min(n) as n from generate_series(1, {MAX_USER_NO}) n "
                 "where n not in (select user_no from app_users where user_no is not null)")
    return row["n"]


def fresh_target(user_id):
    return db_one("select id, username, role, user_no, is_pending from app_users where id = %s", (user_id,))


def user_action(actor, user_id, sql, params, done_msg, allow_zero=False):
    # Re-checks permission against the database before every change
    target = fresh_target(user_id)
    if target is None or not can_manage(actor, target):
        flash("error", "You are not allowed to change this account.")
        return False
    try:
        changed = db_exec(sql, params)
    except psycopg.errors.UniqueViolation:
        flash("error", "That user number is already in use.")
        return False
    except psycopg.Error as err:
        flash("error", f"Not changed: {err.diag.message_primary or err}")
        return False
    if not changed and not allow_zero:
        flash("warning", "Nothing changed: the account was already updated by someone else.")
        return False
    flash("success", done_msg.format(username=target["username"]))
    return True


def status_text(u):
    if u["is_pending"]:
        return "Pending"
    if not u["is_active"]:
        return "Inactive"
    if u["locked_until"] and u["locked_until"] > datetime.now(timezone.utc):
        return "Locked"
    return "Active"


def page_users(auth):
    render_header(auth)
    render_admin_nav()
    show_flash()
    if st.session_state.new_pin:
        username, pin, until = st.session_state.new_pin
        st.success(f"Reset PIN for {username}: {pin}  (valid until {until:%H:%M} IST, single use). "
                   "Share it with the user now; it is not shown again.")
        st.session_state.new_pin = None
    users = db_all(USERS_SQL)
    pending = [u for u in users if u["is_pending"]]

    with st.container(border=True):
        st.markdown(f"<div class='gt-card-title'>Pending registrations ({len(pending)})</div>", unsafe_allow_html=True)
        if not pending:
            st.caption("No registrations waiting.")
        suggested = next_free_user_no()
        for u in pending:
            with st.container(border=True):
                st.markdown(f"**{u['username']}** | {u['display_name']} | registered "
                            f"{u['created_at'].astimezone(IST):%Y-%m-%d %H:%M}")
                with st.container(horizontal=True, vertical_alignment="bottom"):
                    number = st.number_input("User number", 1, MAX_USER_NO, suggested or 1, key=f"no_{u['id']}")
                    if st.button("Approve", key=f"ok_{u['id']}", type="primary", icon=":material/check:"):
                        user_action(auth, u["id"],
                                    """update app_users set is_pending = false, is_active = true, user_no = %s,
                                         approved_at = now(), approved_by = %s where id = %s and is_pending""",
                                    (int(number), auth["id"], u["id"]), "{username} approved.")
                        st.rerun()
                    if st.button("Reject", key=f"rej_{u['id']}", icon=":material/close:"):
                        user_action(auth, u["id"], "delete from app_users where id = %s and is_pending",
                                    (u["id"],), "Registration of {username} removed.")
                        st.rerun()

    with st.container(border=True):
        st.markdown("<div class='gt-card-title'>All users</div>", unsafe_allow_html=True)
        table = pd.DataFrame([{
            "Username": u["username"], "Name": u["display_name"],
            "No.": f"{u['user_no']:02d}" if u["user_no"] else "",
            "Role": {ROLE_MASTER: "Master admin", ROLE_ADMIN: "Admin"}.get(u["role"], "Field"),
            "Status": status_text(u), "Logged-in devices": u["sessions"],
            "Last login (IST)": u["last_login_at"].astimezone(IST).strftime("%Y-%m-%d %H:%M") if u["last_login_at"] else "",
        } for u in users if not u["is_pending"]])
        st.dataframe(table, hide_index=True, width="stretch")
        if st.button("Log out all field users", icon=":material/logout:"):
            n = len(db_all("delete from user_sessions s using app_users u where u.id = s.user_id and u.role = 'field' "
                           "returning s.id"))
            flash("success", f"{n} field user session(s) ended.")
            st.rerun()

    manageable = [u for u in users if not u["is_pending"] and can_manage(auth, u)]
    with st.container(border=True):
        st.markdown("<div class='gt-card-title'>Manage a user</div>", unsafe_allow_html=True)
        if not manageable:
            st.caption("No accounts you can manage.")
        else:
            by_id = {u["id"]: u for u in manageable}
            uid = st.selectbox("User", list(by_id), key="mgr_user",
                               format_func=lambda i: f"{by_id[i]['username']} ({status_text(by_id[i])})")
            render_user_actions(auth, by_id[uid])

    with st.container(border=True):
        st.markdown("<div class='gt-card-title'>Add a field user</div>", unsafe_allow_html=True)
        with st.form("add_user_form", clear_on_submit=True):
            c1, c2 = st.columns(2)
            username = c1.text_input("Username")
            full_name = c2.text_input("Full name")
            c3, c4 = st.columns(2)
            number = c3.number_input("User number", 1, MAX_USER_NO, next_free_user_no() or 1)
            password = c4.text_input(f"Initial password (min {MIN_PASSWORD_LEN})", type="password")
            added = st.form_submit_button("Add user", type="primary", icon=":material/person_add:")
        if added:
            username = normalize_username(username)
            error = validate_new_account(username, password, password) or (None if full_name.strip() else "Enter the full name.")
            if error:
                st.error(error)
            else:
                try:
                    db_all("""insert into app_users (username, password_hash, display_name, user_no, role, is_active,
                                is_pending, created_by, approved_at, approved_by)
                              values (%s, crypt(%s, gen_salt('bf', 10)), %s, %s, 'field', true, false, %s, now(), %s)
                              returning id""",
                           (username, password, full_name.strip(), int(number), auth["id"], auth["id"]))
                    flash("success", f"{username} added as user {int(number):02d}.")
                    st.rerun()
                except psycopg.errors.UniqueViolation:
                    st.error("That username or user number is already in use.")


def render_user_actions(actor, u):
    uid = u["id"]
    st.caption(f"{u['username']} | {u['display_name']} | role {u['role']} | user no. "
               f"{u['user_no'] or '-'} | {status_text(u)} | {u['sessions']} logged-in device(s)")
    with st.container(horizontal=True):
        if u["is_active"]:
            if st.button("Deactivate", key="act_off", icon=":material/block:"):
                if user_action(actor, uid, "update app_users set is_active = false where id = %s", (uid,),
                               "{username} deactivated."):
                    db_all("delete from user_sessions where user_id = %s returning id", (uid,))
                st.rerun()
        elif st.button("Activate", key="act_on", icon=":material/check_circle:"):
            user_action(actor, uid, "update app_users set is_active = true where id = %s", (uid,), "{username} activated.")
            st.rerun()
        if st.button("Force logout", key="act_logout", icon=":material/logout:"):
            user_action(actor, uid, "delete from user_sessions where user_id = %s", (uid,),
                        "{username} logged out on all devices.", allow_zero=True)
            st.rerun()
        if st.button("Unlock", key="act_unlock", icon=":material/lock_open:"):
            user_action(actor, uid, "update app_users set failed_logins = 0, locked_until = null where id = %s", (uid,),
                        "{username} unlocked.")
            st.rerun()
        if st.button("Generate reset PIN", key="act_pin", icon=":material/key:"):
            pin = f"{secrets.randbelow(10 ** RESET_PIN_DIGITS):0{RESET_PIN_DIGITS}d}"
            until = datetime.now(IST) + timedelta(hours=RESET_PIN_HOURS)
            if user_action(actor, uid, """update app_users set reset_pin_hash = crypt(%s, gen_salt('bf', 10)),
                                            reset_pin_expires = now() + make_interval(hours => %s) where id = %s""",
                           (pin, RESET_PIN_HOURS, uid), "Reset PIN created for {username}."):
                st.session_state.new_pin = (u["username"], pin, until)
            st.rerun()

    with st.form(f"edit_user_{uid}"):
        c1, c2 = st.columns(2)
        name = c1.text_input("Full name", u["display_name"])
        number = c2.number_input("User number (changes future Plot IDs only)", 1, MAX_USER_NO, u["user_no"])
        saved = st.form_submit_button("Save name and number", icon=":material/save:")
    if saved:
        user_action(actor, uid, "update app_users set display_name = %s, user_no = %s where id = %s",
                    (name.strip(), int(number) if number else None, uid), "{username} updated.")
        st.rerun()

    if actor["role"] == ROLE_MASTER:
        if u["role"] == ROLE_FIELD:
            if st.button("Make admin", key="role_admin", icon=":material/shield_person:"):
                user_action(actor, uid, "update app_users set role = 'admin' where id = %s", (uid,),
                            "{username} is now an admin.")
                st.rerun()
        elif u["role"] == ROLE_ADMIN:
            if st.button("Change to field user", key="role_field", icon=":material/person:"):
                if u["user_no"] is None:
                    flash("error", "Give this account a user number first (Save name and number).")
                else:
                    user_action(actor, uid, "update app_users set role = 'field' where id = %s", (uid,),
                                "{username} is now a field user.")
                st.rerun()


def render_admin_nav():
    with st.container(horizontal=True, vertical_alignment="center"):
        st.segmented_control("View", [ADMIN_DASHBOARD, ADMIN_RECORDS, ADMIN_USERS, ADMIN_MAP], key="admin_nav", required=True,
                             label_visibility="collapsed")
        st.button("Refresh", on_click=refresh_data, icon=":material/refresh:")
        st.button("Log out", on_click=request_logout, icon=":material/logout:")


# Main workflow
st.set_page_config(page_title=APP_TITLE, page_icon=":material/agriculture:", layout="centered",
                   initial_sidebar_state="collapsed")
st.markdown(APP_CSS, unsafe_allow_html=True)
cookie_box = st.container(key="cookie_box")  # hidden holder for the cookie helper
register_heif_opener()
init_state()
apply_pending_reset()
auth = login_gate()
run_logout()
retry_pending(auth)

try:
    if auth["role"] in ADMIN_ROLES:
        admin_pages = {ADMIN_DASHBOARD: page_dashboard, ADMIN_RECORDS: page_admin_records, ADMIN_USERS: page_users,
                       ADMIN_MAP: page_map}
        admin_pages[st.session_state.admin_nav](auth)
    else:
        field_pages = {PAGE_HOME: page_home, PAGE_DRAW: page_draw, PAGE_CROP: page_crop, PAGE_PHOTOS: page_photos,
                       PAGE_RECORDS: page_records, PAGE_MAP: page_map}
        field_pages[st.session_state.page](auth)
except NETWORK_ERRORS:
    st.error("Cannot reach the database. Check the network, then press Refresh.")