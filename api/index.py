# ==============================================================================
# [api/index.py]
# 연세유업 아산공장 식품안전 · HACCP · FSSC 22000 통합 증빙 시스템 백엔드 (FastAPI)
# - 구글 드라이브 실물 1순위 + 마스터 시트(DB) 자동 정화·보정 하이브리드 엔진
# - 사번 + 초기 비밀번호(000) HMAC 토큰 인증 및 구글 시트 [접속계정] 동기화
# - 구버전 원위치 보존형 최신본 자동 선별 + 이전 버전(History) 묶음 엔진
# - 3MB 초과 대용량 Google Drive Resumable 직전송 & PDF.js 스트리밍 프록시
# - 마스터 시트 영구 텍스트 인덱스([텍스트인덱스]) + Gemini 12시간 캐시 + SSE 스트리밍 챗봇
# ==============================================================================
import base64
import calendar
import datetime
import hashlib
import hmac
import io
import json
import os
import re
import threading
import time
import traceback
import urllib.parse
import uuid
import xml.etree.ElementTree as ET
import zipfile
import zlib
from typing import Any, Callable, Dict, Generator, List, Optional, Tuple

import gspread
import requests
from fastapi import Depends, FastAPI, Header, HTTPException, Request as FastAPIRequest
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse, HTMLResponse, JSONResponse, StreamingResponse
from google.auth.transport.requests import Request as GoogleAuthRequest
from google.oauth2.credentials import Credentials as OAuthCredentials
from google.oauth2.service_account import Credentials as ServiceAccountCredentials
from pydantic import BaseModel

try:
    from pypdf import PdfReader, PdfWriter
    PYPDF_INSTALLED = True
except ImportError:
    PdfReader = None
    PdfWriter = None
    PYPDF_INSTALLED = False

try:
    from reportlab.lib.pagesizes import A4 as RL_A4
    from reportlab.pdfbase import pdfmetrics as rl_pdfmetrics
    from reportlab.pdfbase.cidfonts import UnicodeCIDFont as RLUnicodeCIDFont
    from reportlab.pdfbase.ttfonts import TTFont as RLTTFont
    from reportlab.pdfgen import canvas as rl_canvas
    rl_pdfmetrics.registerFont(RLUnicodeCIDFont("HYGothic-Medium"))
    REPORTLAB_INSTALLED = True
except ImportError:
    RL_A4 = (595.27, 841.89)
    rl_pdfmetrics = None
    RLUnicodeCIDFont = None
    RLTTFont = None
    rl_canvas = None
    REPORTLAB_INSTALLED = False

_EMBEDDED_KR_FONT_READY = False
_FONT_INIT_LOCK = threading.Lock()


def ensure_embedded_korean_pdf_font() -> str:
    """PDF.js 한쪽 맞춤·형광펜 뷰어에서도 글자 빈칸이 발생하지 않도록 완성형 한글 TrueType(.ttf) 글꼴을 PDF에 직접 임베딩"""
    global _EMBEDDED_KR_FONT_READY
    if not REPORTLAB_INSTALLED or rl_pdfmetrics is None or RLTTFont is None:
        return "HYGothic-Medium"
    if _EMBEDDED_KR_FONT_READY:
        return "YonseiNanumKR"

    with _FONT_INIT_LOCK:
        if _EMBEDDED_KR_FONT_READY:
            return "YonseiNanumKR"

        base_dir = os.path.dirname(os.path.abspath(__file__))
        local_candidates = [
            os.path.join(base_dir, "fonts", "NanumGothic.ttf"),
            os.path.join(os.path.dirname(base_dir), "public", "fonts", "NanumGothic.ttf"),
            "/tmp/YonseiNanumGothic.ttf",
        ]
        ttf_path = next((p for p in local_candidates if os.path.isfile(p) and os.path.getsize(p) > 500_000), "")

        if not ttf_path:
            font_urls = [
                "https://github.com/google/fonts/raw/main/ofl/nanumgothic/NanumGothic-Regular.ttf",
                "https://cdn.jsdelivr.net/gh/google/fonts@main/ofl/nanumgothic/NanumGothic-Regular.ttf",
            ]
            for f_url in font_urls:
                try:
                    resp_f = requests.get(f_url, timeout=12)
                    if resp_f.status_code == 200 and len(resp_f.content) > 500_000 and resp_f.content[:4] == b"\x00\x01\x00\x00":
                        ttf_path = "/tmp/YonseiNanumGothic.ttf"
                        with open(ttf_path, "wb") as wf:
                            wf.write(resp_f.content)
                        break
                except Exception:
                    continue

        if not ttf_path and os.path.isfile("/usr/share/fonts/NotoSansCJK-Regular.ttc"):
            try:
                from fontTools.ttLib import TTFont as _FTTTFont, newTable as _ftNewTable
                from fontTools import subset as _ftSubset
                from fontTools.pens.cu2quPen import Cu2QuPen as _Cu2QuPen
                from fontTools.pens.ttGlyphPen import TTGlyphPen as _TTGlyphPen

                _ft = _FTTTFont("/usr/share/fonts/NotoSansCJK-Regular.ttc", fontNumber=1)
                _unis = (
                    list(range(0x0020, 0x007F)) + list(range(0x00A0, 0x0100)) +
                    list(range(0x0390, 0x03CA)) + list(range(0x2000, 0x2670)) +
                    list(range(0x3000, 0x3400)) + list(range(0xAC00, 0xD7A4)) +
                    list(range(0xFF01, 0xFF60))
                )
                _sub = _ftSubset.Subsetter(options=_ftSubset.Options(desubroutinize=True))
                _sub.populate(unicodes=_unis)
                _sub.subset(_ft)
                _gorder = _ft.getGlyphOrder()
                _gset = _ft.getGlyphSet()
                _glyf = _ftNewTable("glyf")
                _glyf.glyphs = {}
                _glyf.glyphOrder = _gorder
                for _gn in _gorder:
                    _tp = _TTGlyphPen(None)
                    _gset[_gn].draw(_Cu2QuPen(_tp, max_err=1.5, reverse_direction=True))
                    _glyf.glyphs[_gn] = _tp.glyph()
                del _ft["CFF "]
                if "VORG" in _ft:
                    del _ft["VORG"]
                _ft.sfntVersion = "\x00\x01\x00\x00"
                _ft["loca"] = _ftNewTable("loca")
                _ft["glyf"] = _glyf
                _maxp = _ftNewTable("maxp")
                _maxp.tableVersion = 0x00010000
                _maxp.maxZones = 1
                _maxp.maxTwilightPoints = _maxp.maxStorage = _maxp.maxFunctionDefs = 0
                _maxp.maxInstructionDefs = _maxp.maxStackElements = _maxp.maxSizeOfInstructions = 0
                _maxp.maxComponentElements = _maxp.maxComponentDepth = 0
                _ft["maxp"] = _maxp
                _ft["post"].formatType = 3.0
                _ft["cmap"].tables = [t for t in _ft["cmap"].tables if t.platformID == 3 and t.platEncID == 1 and t.format == 4]
                ttf_path = "/tmp/YonseiNanumGothic.ttf"
                _ft.save(ttf_path)
            except Exception:
                ttf_path = ""

        if ttf_path:
            try:
                rl_pdfmetrics.registerFont(RLTTFont("YonseiNanumKR", ttf_path))
                _EMBEDDED_KR_FONT_READY = True
                return "YonseiNanumKR"
            except Exception:
                pass

    return "HYGothic-Medium"

try:
    from api.audit_config import (
        ARCHIVE_CATEGORIES,
        DEEP_SEARCH_SYNONYM_GROUPS,
        DEFAULT_AUTHORIZED_USERS,
        GW_DOC_LIST,
        KNOWLEDGE_BASE,
        MASTER_DOC_REQUIREMENTS,
        MASTER_SCAN_PROMPT,
        QUICK_AUDIT_GROUPS,
        SYSTEM_VERSION,
    )
    try:
        from api.audit_config import DOC_SUBHEADING_TAGS, GW_FORM_SUBTOPIC_ALIASES
    except ImportError:
        DOC_SUBHEADING_TAGS, GW_FORM_SUBTOPIC_ALIASES = [], {}
except ImportError:
    from audit_config import (
        ARCHIVE_CATEGORIES,
        DEEP_SEARCH_SYNONYM_GROUPS,
        DEFAULT_AUTHORIZED_USERS,
        GW_DOC_LIST,
        KNOWLEDGE_BASE,
        MASTER_DOC_REQUIREMENTS,
        MASTER_SCAN_PROMPT,
        QUICK_AUDIT_GROUPS,
        SYSTEM_VERSION,
    )
    try:
        from audit_config import DOC_SUBHEADING_TAGS, GW_FORM_SUBTOPIC_ALIASES
    except ImportError:
        DOC_SUBHEADING_TAGS, GW_FORM_SUBTOPIC_ALIASES = [], {}

# ==============================================================================
# 0. FastAPI 앱 & Vercel 경로 복원 미들웨어 & 전역 에러 JSON 방어막
# ==============================================================================
app = FastAPI(title="Yonsei Food Safety & HACCP Integrated Evidence API", version=SYSTEM_VERSION)


@app.exception_handler(Exception)
async def global_unhandled_exception_handler(_request: FastAPIRequest, exc: Exception):
    err_detail = f"{type(exc).__name__}: {str(exc)}"
    return JSONResponse(
        status_code=500,
        content={"ok": False, "detail": f"서버 처리 오류 — {err_detail}", "trace": traceback.format_exc()[-400:]},
    )


class VercelPathRestoreMiddleware:
    def __init__(self, app_inner):
        self.app = app_inner

    async def __call__(self, scope, receive, send):
        if scope.get("type") == "http":
            raw_qs = (scope.get("query_string") or b"").decode("utf-8", errors="ignore")
            if "__vc_path=" in raw_qs:
                pairs = urllib.parse.parse_qsl(raw_qs, keep_blank_values=True)
                vc_path = ""
                kept_pairs = []
                for k, v in pairs:
                    if k == "__vc_path":
                        vc_path = v
                    else:
                        kept_pairs.append((k, v))
                if vc_path:
                    if not vc_path.startswith("/"):
                        vc_path = "/" + vc_path
                    scope = dict(scope)
                    scope["path"] = vc_path
                    scope["raw_path"] = vc_path.encode("utf-8")
                    scope["query_string"] = urllib.parse.urlencode(kept_pairs).encode("utf-8")
        await self.app(scope, receive, send)


app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=False,
    allow_methods=["GET", "POST", "OPTIONS"],
    allow_headers=["*"],
)
app.add_middleware(VercelPathRestoreMiddleware)

KST_TZ = datetime.timezone(datetime.timedelta(hours=9))


def now_kst() -> datetime.datetime:
    return datetime.datetime.now(KST_TZ).replace(tzinfo=None)


GEMINI_DEFAULT_MODEL = os.environ.get("GEMINI_MODEL", "gemini-3.8-flash").strip()
SEARCH_INDEX_FILENAME = "_audit_search_index.json"

TAB_DB = "DB"
TAB_SCANNED = "SCANNED"
TAB_USERS = "접속계정"
TAB_SYS_STATE = "시스템캐시"
TAB_TEXT_IDX = "텍스트인덱스"
TAB_REV_HISTORY = "개정이력대장"

DB_COLS = ["키워드", "파일명", "문서_실제제목", "발급일", "만료일", "주기(개월)", "개정번호", "분류근거", "파일 ID", "뷰어 링크"]
USER_COLS = ["사번", "성명", "직급", "부서", "권한", "비밀번호해시", "최근접속일시", "상태"]
SYS_STATE_COLS = ["설정키", "설정값", "갱신일시"]
TEXT_IDX_COLS = ["파일 ID", "파일명", "폴더경로", "색인일시", "압축본문1", "압축본문2", "압축본문3", "압축본문4", "압축본문5", "압축본문6"]
REV_HISTORY_COLS = [
    "개정ID", "승인일시", "승인자사번", "승인자성명", "적용품목_체계", "개정구분",
    "개정시행일", "개정사유요약", "대상문서명", "보관폴더경로",
    "구버전파일명", "구버전링크", "신버전파일ID", "신버전파일명", "신버전링크",
    "신구대비핵심요약", "AI품질검증결과",
]

_TOKEN_LOCK = threading.Lock()
_OAUTH_CACHE: Dict[str, Any] = {"access_token": "", "exp_ts": 0.0}
_SHEET_LOCK = threading.RLock()

_MEM_CACHE: Dict[str, Any] = {
    "folder_roots": {},
    "folder_roots_ts": 0.0,
    "tree_files": None,
    "tree_subfolders": None,
    "tree_map": None,
    "tree_ts": 0.0,
    "auto_db": None,
    "auto_db_ts": 0.0,
    "users": None,
    "users_ts": 0.0,
    "search_index": None,
    "search_index_file_id": "",
    "search_index_ts": 0.0,
    "briefings": {},
    "gemini_cache_name": "",
    "gemini_cache_exp": 0.0,
    "resolved_models": {},
}


def invalidate_doc_caches(clear_index: bool = False):
    _MEM_CACHE["tree_files"] = None
    _MEM_CACHE["tree_ts"] = 0.0
    _MEM_CACHE["auto_db"] = None
    _MEM_CACHE["auto_db_ts"] = 0.0
    if clear_index:
        _MEM_CACHE["search_index"] = None
        _MEM_CACHE["search_index_ts"] = 0.0


# ==============================================================================
# 1. Google OAuth / ServiceAccount 인증 & 시트 초기화
# ==============================================================================
def api_call_with_retry(func, *args, **kwargs):
    for attempt in range(4):
        try:
            return func(*args, **kwargs)
        except Exception as exc:
            msg = str(exc)
            if any(k in msg for k in ("429", "Quota", "RESOURCE_EXHAUSTED", "500", "503", "SSL", "Connection")):
                time.sleep(1.2 * (attempt + 1))
                continue
            raise
    return func(*args, **kwargs)


def _load_raw_google_cred_dict() -> Dict[str, Any]:
    raw_cred = os.environ.get("GOOGLE_CREDENTIALS_JSON", "").strip()
    if raw_cred:
        return json.loads(raw_cred)
    client_id = os.environ.get("GOOGLE_CLIENT_ID", "").strip()
    client_secret = os.environ.get("GOOGLE_CLIENT_SECRET", "").strip()
    refresh_token = os.environ.get("GOOGLE_REFRESH_TOKEN", "").strip()
    if client_id and client_secret and refresh_token:
        return {
            "client_id": client_id,
            "client_secret": client_secret,
            "refresh_token": refresh_token,
            "token_uri": "https://oauth2.googleapis.com/token",
        }
    raise RuntimeError("환경변수 GOOGLE_CREDENTIALS_JSON 이 설정되지 않았습니다.")


def create_google_credentials():
    info = _load_raw_google_cred_dict()
    if "refresh_token" in info and "client_id" in info:
        with _TOKEN_LOCK:
            now_ts = time.time()
            if not _OAUTH_CACHE["access_token"] or now_ts >= _OAUTH_CACHE["exp_ts"]:
                seed = OAuthCredentials(
                    token=None,
                    refresh_token=info["refresh_token"],
                    token_uri=info.get("token_uri", "https://oauth2.googleapis.com/token"),
                    client_id=info["client_id"],
                    client_secret=info["client_secret"],
                )
                seed.refresh(GoogleAuthRequest())
                _OAUTH_CACHE["access_token"] = seed.token
                _OAUTH_CACHE["exp_ts"] = now_ts + 2400.0
            tok = _OAUTH_CACHE["access_token"]
        return OAuthCredentials(
            token=tok,
            refresh_token=info["refresh_token"],
            token_uri=info.get("token_uri", "https://oauth2.googleapis.com/token"),
            client_id=info["client_id"],
            client_secret=info["client_secret"],
        )
    scopes = [
        "https://www.googleapis.com/auth/spreadsheets",
        "https://www.googleapis.com/auth/drive",
    ]
    return ServiceAccountCredentials.from_service_account_info(info, scopes=scopes)


def get_drive_bearer_token() -> str:
    creds = create_google_credentials()
    if not getattr(creds, "token", None) or not getattr(creds, "valid", True):
        creds.refresh(GoogleAuthRequest())
    return str(creds.token)


def get_master_sheet_id() -> str:
    raw_id = (os.environ.get("MASTER_SHEET_ID") or os.environ.get("SHEET_ID") or "").strip()
    if not raw_id:
        raise HTTPException(status_code=500, detail="Vercel 환경변수 MASTER_SHEET_ID 를 설정해 주세요.")
    m = re.search(r"/spreadsheets/d/([a-zA-Z0-9\-_]+)", raw_id)
    return m.group(1) if m else raw_id


def get_drive_root_folder_id() -> str:
    raw_id = os.environ.get("DRIVE_FOLDER_ID", "").strip().strip('"').strip("'")
    if not raw_id:
        return ""
    m = re.search(r"/folders/([a-zA-Z0-9\-_]+)", raw_id)
    if m:
        return m.group(1)
    return raw_id.split("?")[0].strip()


def open_master_spreadsheet():
    sheet_id = get_master_sheet_id()
    creds = create_google_credentials()
    client = gspread.authorize(creds)
    return api_call_with_retry(client.open_by_key, sheet_id)


def safe_ws_update(ws, matrix: List[List[Any]], range_name: str = "A1"):
    try:
        api_call_with_retry(ws.update, values=matrix, range_name=range_name, value_input_option="RAW")
    except TypeError:
        api_call_with_retry(ws.update, range_name, matrix, value_input_option="RAW")


def rows_to_records(rows: List[List[Any]]) -> List[Dict[str, str]]:
    if not rows or len(rows) < 2:
        return []
    hdr = [str(h).strip() for h in rows[0]]
    out: List[Dict[str, str]] = []
    for r in rows[1:]:
        if not any(str(x).strip() for x in r):
            continue
        padded = [str(x).strip() for x in r] + [""] * max(0, len(hdr) - len(r))
        out.append(dict(zip(hdr, padded[:len(hdr)])))
    return out


def ensure_master_tabs(sh) -> Dict[str, Any]:
    ws_list = api_call_with_retry(sh.worksheets)
    by_title = {w.title.strip(): w for w in ws_list}

    def _ensure_tab(title: str, headers: List[str], init_rows: int = 800):
        if title in by_title:
            ws = by_title[title]
            r1 = api_call_with_retry(ws.row_values, 1)
            if not r1:
                safe_ws_update(ws, [headers])
            return ws
        ws = api_call_with_retry(sh.add_worksheet, title=title, rows=init_rows, cols=len(headers) + 2)
        safe_ws_update(ws, [headers])
        by_title[title] = ws
        return ws

    ws_db = _ensure_tab(TAB_DB, DB_COLS, 1500)
    ws_sc = _ensure_tab(TAB_SCANNED, ["파일 ID", "파일명"], 2000)
    ws_st = _ensure_tab(TAB_SYS_STATE, SYS_STATE_COLS, 50)
    ws_ti = _ensure_tab(TAB_TEXT_IDX, TEXT_IDX_COLS, 600)
    ws_rv = _ensure_tab(TAB_REV_HISTORY, REV_HISTORY_COLS, 600)

    if TAB_USERS not in by_title:
        ws_usr = _ensure_tab(TAB_USERS, USER_COLS, 100)
        seed_matrix = [USER_COLS]
        for u in DEFAULT_AUTHORIZED_USERS:
            seed_matrix.append([
                u["emp_id"],
                u["name"],
                u["title"],
                u["dept"],
                u["role"],
                hash_password(u["emp_id"], u.get("init_pw", "000")),
                "",
                "ACTIVE",
            ])
        safe_ws_update(ws_usr, seed_matrix)
    else:
        ws_usr = _ensure_tab(TAB_USERS, USER_COLS, 100)

    return {"db": ws_db, "scanned": ws_sc, "users": ws_usr, "state": ws_st, "text_idx": ws_ti, "rev_history": ws_rv}


# ==============================================================================
# 2. 사번 + 비밀번호("000") 인증 및 서명 세션 토큰
# ==============================================================================
def _auth_secret() -> str:
    return (
        os.environ.get("AUTH_SECRET_KEY", "").strip()
        or os.environ.get("GEMINI_API_KEY", "yonsei_haccp_fallback_secret")[:32]
    )


def hash_password(emp_id: str, raw_pw: str) -> str:
    salted = f"yonsei_fs_{emp_id.strip()}::{raw_pw.strip()}".encode("utf-8")
    return hashlib.sha256(salted).hexdigest()


def create_session_token(user_obj: Dict[str, str]) -> str:
    payload = {
        "emp_id": user_obj["emp_id"],
        "name": user_obj["name"],
        "title": user_obj["title"],
        "dept": user_obj["dept"],
        "role": user_obj["role"],
        "exp": int(time.time()) + 14 * 3600,
    }
    b64 = base64.urlsafe_b64encode(json.dumps(payload, ensure_ascii=False).encode("utf-8")).decode("ascii").rstrip("=")
    sig = hmac.new(_auth_secret().encode("utf-8"), b64.encode("ascii"), hashlib.sha256).hexdigest()
    return f"{b64}.{sig}"


def verify_session_token(token_str: str) -> Dict[str, Any]:
    if not token_str or "." not in token_str:
        raise HTTPException(status_code=401, detail="로그인이 필요합니다.")
    b64, sig = token_str.split(".", 1)
    expected_sig = hmac.new(_auth_secret().encode("utf-8"), b64.encode("ascii"), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(sig, expected_sig):
        raise HTTPException(status_code=401, detail="유효하지 않은 인증 세션입니다. 다시 로그인해 주세요.")
    pad = "=" * ((4 - len(b64) % 4) % 4)
    try:
        data = json.loads(base64.urlsafe_b64decode((b64 + pad).encode("ascii")).decode("utf-8"))
    except Exception:
        raise HTTPException(status_code=401, detail="세션 토큰 복호화 오류")
    if int(data.get("exp", 0)) < int(time.time()):
        raise HTTPException(status_code=401, detail="로그인 유효시간(14시간)이 만료되었습니다. 다시 로그인해 주세요.")
    return data


def require_user(
    x_auth_token: Optional[str] = Header(default=None),
    auth_token: Optional[str] = None,
) -> Dict[str, Any]:
    tok = (x_auth_token or auth_token or "").strip()
    return verify_session_token(tok)


def require_admin(user: Dict[str, Any] = Depends(require_user)) -> Dict[str, Any]:
    if user.get("role") != "ADMIN":
        raise HTTPException(status_code=403, detail="관리자(ADMIN) 권한이 필요한 기능입니다.")
    return user


def load_users_from_sheet(force: bool = False) -> List[Dict[str, str]]:
    now_ts = time.time()
    if not force and _MEM_CACHE["users"] is not None and (now_ts - _MEM_CACHE["users_ts"] < 300.0):
        return _MEM_CACHE["users"]

    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_rows = api_call_with_retry(tabs["users"].get_all_values)
        recs = rows_to_records(raw_rows)
        if not recs:
            raise ValueError("Empty users sheet")

        existing_ids = {r.get("사번", "").strip() for r in recs}
        appended = False
        for u in DEFAULT_AUTHORIZED_USERS:
            if u["emp_id"] not in existing_ids:
                recs.append({
                    "사번": u["emp_id"],
                    "성명": u["name"],
                    "직급": u["title"],
                    "부서": u["dept"],
                    "권한": u["role"],
                    "비밀번호해시": hash_password(u["emp_id"], u.get("init_pw", "000")),
                    "최근접속일시": "",
                    "상태": "ACTIVE",
                })
                appended = True
        if appended:
            matrix = [USER_COLS] + [[r.get(c, "") for c in USER_COLS] for r in recs]
            safe_ws_update(tabs["users"], matrix)

        _MEM_CACHE["users"] = recs
        _MEM_CACHE["users_ts"] = now_ts
        return recs
    except Exception:
        fallback = []
        for u in DEFAULT_AUTHORIZED_USERS:
            fallback.append({
                "사번": u["emp_id"],
                "성명": u["name"],
                "직급": u["title"],
                "부서": u["dept"],
                "권한": u["role"],
                "비밀번호해시": hash_password(u["emp_id"], u.get("init_pw", "000")),
                "최근접속일시": "",
                "상태": "ACTIVE",
            })
        return fallback


# ==============================================================================
# 3. 날짜 정규화 · 드라이브 실물 + 마스터 시트(DB) 정밀 결합 및 최신/구버전 슬롯 엔진
# ==============================================================================
def _clean_match_str(s: str) -> str:
    return re.sub(r"[\sㆍ·•._\-,/()\[\]]+", "", str(s or "")).lower()


def _safe_ymd(y: Any, m: Any, d: Any) -> Optional[Tuple[int, int, int]]:
    try:
        dt = datetime.date(int(y), int(m), int(d))
        return (dt.year, dt.month, dt.day)
    except Exception:
        return None


def parse_doc_date_tuple(filename: str, issue_date_str: str = "", fallback_time_str: str = "") -> Tuple[int, int, int]:
    """파일명 명시 날짜(연·월·일 / YYYY년 M월 포함) -> 마스터 시트(DB) 추출 발급일 -> 연도/반기 표기 -> 드라이브 수정일 순으로 정밀 판별"""
    fn = str(filename or "").strip()
    m_range1 = re.search(r'(20[12]\d)(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])\s*[~\-]\s*20[23]\d', fn)
    if m_range1:
        res = _safe_ymd(m_range1.group(1), m_range1.group(2), m_range1.group(3))
        if res:
            return res

    m_range2 = re.search(r'\(?(?:20)?([12]\d)[.\-/](\d{1,2})[.\-/](\d{1,2})\s*[~\-]\s*(?:20)?[23]\d', fn)
    if m_range2:
        res = _safe_ymd(2000 + int(m_range2.group(1)), m_range2.group(2), m_range2.group(3))
        if res:
            return res

    m_dot = re.search(r'(?:20)?(1[0-9]|2[0-9])\.\s*(1[0-2]|0?[1-9])\.\s*(3[01]|[12]\d|0?[1-9])', fn)
    if m_dot:
        res = _safe_ymd(2000 + int(m_dot.group(1)), m_dot.group(2), m_dot.group(3))
        if res:
            return res

    m_kor_ym = re.search(r'(?:20)?(1[0-9]|2[0-9])\s*년\s*(1[0-2]|0?[1-9])\s*월(?:\s*(3[01]|[12]\d|0?[1-9])\s*일)?', fn)
    if m_kor_ym:
        day_v = int(m_kor_ym.group(3)) if m_kor_ym.group(3) else 1
        res = _safe_ymd(2000 + int(m_kor_ym.group(1)), m_kor_ym.group(2), day_v)
        if res:
            return res

    for m_8 in re.finditer(r'(20[12]\d)(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])', fn.replace(" ", "")):
        res = _safe_ymd(m_8.group(1), m_8.group(2), m_8.group(3))
        if res:
            return res

    for m_6 in re.finditer(r'(?<!\d)([12][0-9])(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])(?!\d)', fn):
        res = _safe_ymd(2000 + int(m_6.group(1)), m_6.group(2), m_6.group(3))
        if res:
            return res

    if issue_date_str:
        m_iso = re.search(r'(19\d\d|20\d\d)[.\-/](\d{1,2})[.\-/](\d{1,2})', str(issue_date_str))
        if m_iso:
            res = _safe_ymd(m_iso.group(1), m_iso.group(2), m_iso.group(3))
            if res:
                return res

    m_yr = re.search(r'(?:(20[12]\d)|(2[0-9])\s*년|\((2[0-9])\.(1[0-2]|0?[1-9])\))', fn)
    if m_yr:
        if m_yr.group(3) and m_yr.group(4):
            res = _safe_ymd(2000 + int(m_yr.group(3)), m_yr.group(4), 1)
            if res:
                return res
        yr = int(m_yr.group(1)) if m_yr.group(1) else (2000 + int(m_yr.group(2)))
        month_guess = 10 if ("하반기" in fn or "2차" in fn) else (5 if ("상반기" in fn or "1차" in fn) else 6)
        res = _safe_ymd(yr, month_guess, 1)
        if res:
            return res

    if fallback_time_str:
        m_fb = re.search(r'(19\d\d|20\d\d)[.\-/](\d{1,2})[.\-/](\d{1,2})', str(fallback_time_str))
        if m_fb:
            res = _safe_ymd(m_fb.group(1), m_fb.group(2), m_fb.group(3))
            if res:
                return res

    return (1900, 1, 1)


def parse_rev_number(filename: str, rev_str: str = "") -> int:
    comb = f"{filename} {rev_str}"
    m = re.search(r'rev\.?\s*(\d+)', comb, re.IGNORECASE)
    return int(m.group(1)) if m else 0


def format_iso_from_tuple(dt_tuple: Tuple[int, int, int]) -> str:
    if not dt_tuple or dt_tuple[0] <= 1900:
        return "일자 미기재"
    return f"{dt_tuple[0]:04d}-{dt_tuple[1]:02d}-{dt_tuple[2]:02d}"


def format_doc_display_date(filename: str, folder_path: str, dt_tuple: Tuple[int, int, int], issue_date_str: str = "") -> str:
    """가설건축물처럼 파일명 끝 8자리 날짜가 존치만료일인 경우 심사원 오인 방지를 위해 '존치기한 YYYY-MM-DD'로 명확히 표기"""
    iso_d = format_iso_from_tuple(dt_tuple)
    fn_clean = str(filename or "").replace(" ", "")
    if ("가설건축물" in fn_clean or str(folder_path or "").startswith("가설건축물")) and re.search(r"20[23]\d(?:0[1-9]|1[0-2])(?:0[1-9]|[12]\d|3[01])", fn_clean):
        if issue_date_str and re.match(r"^\d{4}-\d{2}-\d{2}$", issue_date_str) and issue_date_str != iso_d:
            return f"{issue_date_str} (존치기한 {iso_d})"
        return f"존치기한 {iso_d}"
    return iso_d


def add_months_minus_one_day(base_dt: datetime.date, months: int) -> datetime.date:
    total_m = (base_dt.month - 1) + int(months)
    ny = base_dt.year + (total_m // 12)
    nm = (total_m % 12) + 1
    max_d = calendar.monthrange(ny, nm)[1]
    shifted = datetime.date(ny, nm, min(base_dt.day, max_d))
    return shifted - datetime.timedelta(days=1)


def is_system_junk_file(filename: str) -> bool:
    fn_low = str(filename or "").strip().lower()
    if not fn_low:
        return True
    if fn_low == SEARCH_INDEX_FILENAME.lower():
        return True
    if fn_low in ("thumbs.db", "desktop.ini", ".ds_store") or fn_low.startswith("~$"):
        return True
    return False


def is_pest_vendor_doc(row_or_name: Any, folder_path: str = "") -> bool:
    if isinstance(row_or_name, dict):
        combined = f"{row_or_name.get('파일명', '')} {row_or_name.get('name', '')} {row_or_name.get('문서_실제제목', '')} {row_or_name.get('rtitle', '')} {row_or_name.get('분류근거', '')} {row_or_name.get('folder_path', '')} {folder_path}"
    else:
        combined = f"{row_or_name} {folder_path}"
    pest_markers = ["삼양인터내셔날", "삼양인터네셔날", "소독,해충구제", "방제업무", "방충방서 관련 서류", "배동섭", "남정현", "권도훈"]
    return any(pm in combined for pm in pest_markers)


def is_blacklisted(filename: str, category_name: str = "") -> bool:
    fn = str(filename or "")
    if is_system_junk_file(fn) or fn.lower().endswith(".txt") or fn.lower().endswith(".hwp"):
        return True
    if category_name in ("인증서", "특수 인증") and any(x in fn for x in ["내부 심사", "내부심사", "실시(안)", "(안)", "리스트", "계획"]):
        return True
    if category_name == "인허가" and any(x in fn for x in ["폐기물", "실적보고", "수료증", "위생교육", "법정교육", "정기교육"]):
        return True
    return False


def is_excluded_from_ai_corpus(filename: str) -> bool:
    """제품설명서 및 원·부재료 위해요소분석 문서는 AI 기억 캐시·텍스트 인덱싱·RAG에서 원천 제외 (후순위 배정 없음)"""
    nm_compact = _clean_match_str(filename)
    if "제품설명서" in nm_compact:
        return True
    if ("원재료" in nm_compact or "원부재료" in nm_compact) and "위해요소" in nm_compact:
        return True
    return False


def normalize_education_key(fname: str, rtitle: str = "", reason: str = "") -> Tuple[Optional[str], Optional[str], int]:
    combined = f"{fname} {rtitle} {reason}"
    comb_nospace = _clean_match_str(combined)
    if "haccp" in comb_nospace:
        if any(x in comb_nospace for x in ["팀장", "경영자"]):
            return ("HACCP팀장및경영자교육", "식약처 HACCP 팀장·경영자과정 수료증", 0)
        if any(x in comb_nospace for x in ["정기교육", "통합과정", "정기과정"]):
            return ("HACCP정기교육", "식품·축산물 HACCP 정기교육 수료증 (연간)", 12)
    edu_rules = [
        (["책임수의사", "첵임수의사", "수의사회"], "법정위생교육_책임수의사", "축산물 위생교육 (책임수의사 보수교육)"),
        (["수입식품"], "법정위생교육_수입식품영업", "기존영업자 위생교육 (수입식품등 수입·판매업)"),
        (["식품제조가공업"], "법정위생교육_식품제조가공업", "기존영업자 위생교육 (식품제조가공업)"),
        (["축산물가공업", "유가공업"], "법정위생교육_축산물가공업", "축산물 위생교육 (축산물가공업·유가공업)"),
        (["집유업"], "법정위생교육_집유업", "축산물 위생교육 (집유업)"),
        (["우유류판매업", "축산물판매"], "법정위생교육_우유류판매업", "축산물 위생교육 (우유류판매업)"),
        (["유통전문판매업"], "법정위생교육_유통전문판매업", "위생교육 (유통전문판매업)"),
        (["일반판매업", "건강기능식품", "건기식"], "법정위생교육_건강기능식품판매업", "건강기능식품 보수교육 (일반판매업)"),
        (["집단급식소"], "법정위생교육_집단급식소", "식품위생교육 (집단급식소)"),
        (["화장품책임판매"], "법정위생교육_화장품책임판매", "화장품 책임판매관리자 법정교육"),
    ]
    for triggers, norm_key, disp_label in edu_rules:
        if any(t in comb_nospace for t in triggers):
            return (norm_key, disp_label, 12)
    return (None, None, 0)


def infer_canonical_keyword(f: Dict[str, Any], db_row: Optional[Dict[str, str]] = None) -> str:
    """실제 구글 드라이브 폴더 경로와 파일명을 최우선 기준으로 삼아 마스터 시트(DB)의 오분류 키워드를 자동 교정"""
    nm_raw = str(f.get("name", "")).strip()
    fp_raw = str(f.get("folder_path", "")).strip()
    root_cat = str(f.get("root_cat") or (fp_raw.split(">")[0].strip() if fp_raw else "")).strip()
    nm_c = _clean_match_str(nm_raw)
    fp_c = _clean_match_str(fp_raw)
    db_kw = str((db_row or {}).get("키워드", "")).strip()
    db_title_c = _clean_match_str((db_row or {}).get("문서_실제제목", ""))

    if root_cat == "방충방서 관련 서류" or is_pest_vendor_doc(nm_raw, fp_raw):
        return "방역업체증빙"

    if root_cat in ("기준서", "선행요건", "FSSC22000"):
        return "매뉴얼"

    if root_cat == "가설건축물" or "가설건축물" in nm_c:
        m_dong = re.search(r"\(([^)]*동)\)", nm_raw)
        return f"가설건축물_{m_dong.group(1).strip()}" if m_dong else (db_kw if db_kw.startswith("가설건축물_") else "가설건축물_총괄")

    if root_cat == "인증서":
        if "합본" in nm_raw or "외7종" in nm_c or "외 7종" in nm_raw:
            return "기타"
        if "china" in nm_c or "china" in fp_c or "延世" in nm_raw or "主证" in nm_raw or "002haccp" in nm_c:
            return "CHINA_HACCP"
        if "fssc" in nm_c or "fssc" in fp_c:
            return "FSSC22000"
        if "ffr" in nm_c or "시설등록" in nm_c:
            return "FDA_FFR"
        if "fce" in nm_c or ("fda" in fp_c and "공장" in nm_c):
            return "FDA_FCE"
        if "kmilk" in nm_c or "국산우유" in nm_c:
            return "K-MILK"
        if "무항생제" in nm_c:
            return "무항생제"
        if "유기가공" in nm_c or "유기식품" in nm_c or ("유기" in fp_c and "인증" in nm_c):
            return "유기가공식품"
        for sub_kw, token in [
            ("HACCP_유가공업", "유가공"),
            ("HACCP_가공두유", "가공두유"),
            ("HACCP_원액두유", "원액두유"),
            ("HACCP_과채주스", "과채주스"),
            ("HACCP_과채음료", "과채음료"),
            ("HACCP_혼합음료", "혼합음료"),
            ("HACCP_유산균음료", "유산균음료"),
            ("HACCP_커피", "커피"),
            ("HACCP_액상차", "액상차"),
            ("HACCP_환자식", "환자"),
            ("HACCP_환자식", "균형영양"),
            ("HACCP_환자식", "영양조제"),
        ]:
            if token in nm_c or token in fp_c:
                return sub_kw
        if db_kw in MASTER_DOC_REQUIREMENTS and db_kw != "HACCP_유가공업":
            return db_kw
        return db_kw or "기타"

    if root_cat == "인허가 서류":
        comb = f"{nm_c}{db_title_c}"
        if "사업자등록" in comb:
            return "사업자등록"
        if "공장등록" in comb:
            return "공장등록"
        if "건축물대장" in comb:
            return "건축물대장"
        if "지하수" in comb:
            return "지하수개발허가"
        if "화장품" in comb:
            return "화장품책임판매"
        if "집단급식소" in comb:
            return "집단급식소"
        if "방문판매" in comb:
            return "방문판매업"
        if "통신판매" in comb:
            return "통신판매업"
        if "건강기능식품" in comb:
            return "건강기능식품영업"
        if "우유류판매" in comb or ("축산물" in comb and "유통전문" in comb) or "축산물판매" in comb:
            return "축산물판매업"
        if "식품소분" in comb or ("유통전문" in comb and "축산물" not in comb):
            return "식품소분업"
        if "수입식품" in comb:
            return "수입식품영업"
        if "집유업" in comb:
            return "집유업"
        if "축산물가공" in comb or "유가공업" in comb:
            return "축산물가공업"
        if "식품제조가공" in comb:
            return "식품제조가공업"
        return db_kw if db_kw in MASTER_DOC_REQUIREMENTS else "기타"

    if root_cat in ("수질검사", "물탱크청소"):
        if any(ax in nm_raw for ax in ["청소사진", "청소 사진", "사업소 서식", "사업본부서식", "간이수질", "청소 기준", "신고증"]):
            return "기타"
        if root_cat == "물탱크청소" or "저수조" in nm_c or "물탱크" in nm_c:
            return "저수조청소"
        if "노로" in nm_c:
            return "수질검사_노로"
        if any(w in f"{nm_c}{fp_c}{db_title_c}" for w in ["먹는물", "상수도", "수돗물"]):
            return "수질검사_먹는물"
        return "수질검사_지하수"

    if root_cat == "PL보험가입증명서":
        return "책임보험"

    if root_cat == "모의회수":
        return "모의회수"

    if root_cat == "교육수료증":
        if "보건증" in nm_c or db_kw.startswith("보건증_"):
            return db_kw if db_kw.startswith("보건증_") else f"보건증_{nm_raw[:12]}"
        norm_k, _, _ = normalize_education_key(nm_raw, (db_row or {}).get("문서_실제제목", ""), (db_row or {}).get("분류근거", ""))
        if norm_k:
            return norm_k
        return db_kw if db_kw.startswith(("법정위생교육_", "HACCP")) else "일반수료증"

    return db_kw or "기타"


def extract_leading_num(filename: str) -> int:
    m = re.match(r'^\s*(\d+)[.\s)_]', str(filename or ""))
    return int(m.group(1)) if m else 999


def infer_general_doc_slot(f: Dict[str, Any]) -> str:
    """동일 기준서·규정·인증서의 신버전과 구버전을 하나의 계보(Slot)로 묶어 항상 최신 버전만 대표 노출"""
    nm = str(f.get("name", "")).strip()
    fp = str(f.get("folder_path", "")).strip()
    root_cat = str(f.get("root_cat") or (fp.split(">")[0].strip() if fp else "")).strip()
    kw = str(f.get("kw", "")).strip()

    m_ys = re.search(r'(YS-[가-힣A-Za-z]+-[MPI]-\d+)', nm, re.IGNORECASE)
    if m_ys:
        return f"FSSC::{m_ys.group(1).upper()}"

    if root_cat == "선행요건" or fp.startswith("선행요건"):
        lead = extract_leading_num(nm)
        if lead != 999:
            return f"PRP::{lead:02d}"
        base = re.sub(r'\([^)]*\)|_.*|-.*|\.pdf$', '', nm, flags=re.IGNORECASE).replace(" ", "")
        return f"PRP::{base[:12]}"

    if root_cat == "기준서" or fp.startswith("기준서"):
        parts = [p.strip() for p in fp.split(">")]
        prod = parts[1] if len(parts) >= 2 else "일반"
        lead = extract_leading_num(nm)
        if lead != 999:
            return f"HACCP::{prod}::{lead:02d}"
        clean_b = re.sub(r'\([^)]*\)|_.*|\.pdf$|\.xlsx$', '', nm, flags=re.IGNORECASE).replace(" ", "")
        return f"HACCP::{prod}::{clean_b[:14]}"

    if root_cat == "인증서":
        is_eng = ("영문" in nm or "영문인증서" in fp or "_EN" in nm.upper() or "英文" in nm)
        sfx = "_EN" if is_eng else "_KR"
        if kw == "HACCP_환자식":
            nm_c = _clean_match_str(nm)
            sub_p = "당뇨" if "당뇨" in nm_c else ("암환자" if "암환자" in nm_c else "일반환자")
            return f"CERT::HACCP_환자식_{sub_p}{sfx}"
        if kw and kw not in ("기타", "매뉴얼"):
            return f"CERT::{kw}{sfx}"

    if root_cat == "인허가 서류":
        if kw == "사업자등록":
            return "LIC::사업자_생활건강" if "생활건강" in nm.replace(" ", "") else "LIC::사업자_연세유업"
        if kw == "축산물판매업":
            return "LIC::우유류판매업" if "우유류판매" in nm.replace(" ", "") else "LIC::축산물유통전문"
        if kw and kw not in ("기타", "매뉴얼"):
            return f"LIC::{kw}"

    if root_cat in ("수질검사", "물탱크청소"):
        if kw in ("수질검사_먹는물", "수질검사_지하수", "수질검사_노로"):
            return f"WATER::{kw}"
        if kw == "저수조청소":
            sub_t = "필증" if "필증" in nm else "결과보고서"
            return f"WATER::저수조청소_{sub_t}"

    if root_cat == "교육수료증":
        if kw.startswith("법정위생교육_") or kw == "HACCP정기교육":
            return f"EDU::{kw}"

    if root_cat == "PL보험가입증명서" and kw == "책임보험":
        return "INS::책임보험"

    if root_cat == "모의회수" and kw == "모의회수":
        return "RECALL::모의회수결과"

    base_clean = re.sub(r'\([^)]*\)|(?:20)?[12]\d\s*년(?:\s*\d{1,2}\s*월)?|(?:20)?[12]\d[.\-/]\d{1,2}(?:[.\-/]\d{1,2})?|20[12]\d{5}|_rev\d+|_v\d+|\.pdf$|\.xlsx$', '', nm, flags=re.IGNORECASE)
    base_clean = re.sub(r'[_\-\s]+', '', base_clean).lower()
    keep_len = 45 if "qc공정도" in base_clean else 22
    return f"{root_cat}::{base_clean[:keep_len] or nm}"


def inspect_effective_date_status(filename: str, folder_path: str, issue_date_str: str = "", fallback_time_str: str = "") -> Tuple[bool, str]:
    """오늘(KST) 기준으로 제정·시행 예정일이 미래인 기준서/규정인지 판별 (가설건축물 존치만료일 제외)"""
    fn_clean = str(filename or "").replace(" ", "")
    if "가설건축물" in fn_clean or str(folder_path or "").startswith("가설건축물"):
        return (False, "")
    dt_t = parse_doc_date_tuple(filename, issue_date_str, fallback_time_str)
    if dt_t[0] <= 1900:
        return (False, "")
    try:
        doc_dt = datetime.date(dt_t[0], dt_t[1], dt_t[2])
    except Exception:
        return (False, "")
    today_dt = now_kst().date()
    if doc_dt > today_dt:
        return (True, doc_dt.strftime("%Y-%m-%d"))
    return (False, doc_dt.strftime("%Y-%m-%d"))


def select_active_and_upcoming_docs(files: List[Dict[str, Any]], slot_fn: Callable[[Dict[str, Any]], str]) -> List[Dict[str, Any]]:
    """
    AI 검증·캐시·RAG 전용 문서 선별기:
    가장 최신 문서의 시행일(제·개정일)이 오늘보다 미래인 '시행 예정본'(예: 27.1.1 문서관리기준서)일 경우,
    해당 시행 예정본에 [미시행/시행예정] 표식을 달아 유지함과 동시에,
    동일 슬롯 내 오늘 기준 이미 효력이 발효 중인 직전 '현행 시행본'도 함께 보존하여 시점 혼동을 방지합니다.
    """
    grouped: Dict[str, List[Tuple[Tuple[int, int, int, int, str], Dict[str, Any], bool, str]]] = {}
    for f in files:
        slot = str(slot_fn(f))
        dt_t = parse_doc_date_tuple(
            f.get("name", ""),
            f.get("issue_date", ""),
            f.get("modifiedTime") or f.get("createdTime", ""),
        )
        rev_n = parse_rev_number(f.get("name", ""), f.get("rev", ""))
        mod_s = str(f.get("modifiedTime") or f.get("createdTime", ""))
        score = (dt_t[0], dt_t[1], dt_t[2], rev_n, mod_s)
        is_fut, eff_iso = inspect_effective_date_status(
            f.get("name", ""),
            f.get("folder_path", ""),
            f.get("issue_date", ""),
            mod_s,
        )
        f_copy = dict(f)
        f_copy["doc_date"] = format_doc_display_date(f.get("name", ""), f.get("folder_path", ""), dt_t, f.get("issue_date", ""))
        f_copy["is_future_effective"] = is_fut
        f_copy["effective_date_iso"] = eff_iso
        grouped.setdefault(slot, []).append((score, f_copy, is_fut, eff_iso))

    selected: List[Tuple[Tuple[int, int, int, int, str], Dict[str, Any]]] = []
    for slot, items in grouped.items():
        items.sort(key=lambda x: x[0], reverse=True)
        history_list = []
        for idx, (_, ver_doc, ver_fut, _) in enumerate(items):
            history_list.append({
                "id": ver_doc["id"],
                "name": ver_doc["name"],
                "doc_date": ver_doc.get("doc_date", "일자 미기재"),
                "createdTime": str(ver_doc.get("modifiedTime") or ver_doc.get("createdTime", ""))[:10],
                "webViewLink": ver_doc.get("webViewLink", f"https://drive.google.com/file/d/{ver_doc['id']}/view"),
                "mimeType": ver_doc.get("mimeType", "application/pdf"),
                "folder_path": ver_doc.get("folder_path", ""),
                "is_current": (idx == 0),
                "is_future_effective": ver_fut,
            })

        top_score, top_doc, top_is_fut, _ = items[0]
        top_doc["history_versions"] = history_list
        top_doc["older_count"] = max(0, len(history_list) - 1)
        selected.append((top_score, top_doc))

        if top_is_fut:
            active_now = next((it for it in items[1:] if not it[2]), None)
            if active_now:
                act_score, act_doc, _, _ = active_now
                act_doc["history_versions"] = history_list
                act_doc["older_count"] = max(0, len(history_list) - 1)
                selected.append((act_score, act_doc))

    selected.sort(key=lambda x: x[0], reverse=True)
    return [x[1] for x in selected]


_AUDIT_DETAIL_SCAN_TERMS: List[str] = [
    "조도", "온습도", "환기", "배수", "방충", "방서", "포충등", "트랩", "청결구역", "준청결구역", "동선", "평면도",
    "복장", "위생복", "위생화", "손소독", "발판소독조", "포미", "건강상태", "식중독", "휴대폰", "CIP", "가성소다", "질산", "수세미",
    "장갑", "라텍스", "니트릴", "목장갑", "면장갑", "칼", "가위", "칼가위", "커터칼", "스테이플러", "유리", "테이프", "자석봉", "영구자석", "가우스",
    "금속검출기", "여과망", "메쉬", "mesh", "알러겐", "알레르기", "전용도구", "교차오염", "해동", "보관온도", "냉장", "냉동", "예비냉각",
    "검교정", "계측기", "온도계", "저울", "비중계", "유량계", "자가품질검사", "병원성", "PCR", "숙련도", "배지",
    "시운전", "설비폐기", "압축공기", "먹는물", "상수도", "지하수", "노로바이러스", "저수조", "물탱크", "마이크로필터", "활성탄", "이온교환수지",
    "회수등급", "회수계획서", "모의회수", "추적성", "부적합", "클레임", "시정조치", "문서번호", "양식번호", "보존연한", "보존년한", "보관기간",
    "식품보안", "시건장치", "CCTV", "식품사기", "취약성", "협력업체", "반할두", "침지", "마쇄", "원심분리", "유액멸균", "포장지멸균",
    "과산화수소", "테트라팩", "콤비팩", "카톤팩", "eBeam", "유당분해", "락토프리", "청정기", "그릭요거트", "호상발효유", "배양",
    "균질", "스위플", "세브란스케어", "바나나우유", "고칼슘두유", "약콩두유", "A2", "원유저장", "저유조", "탱크로리",
]


def _extract_doc_subtopics_and_pages(nm: str, fp: str, pages_list: List[str]) -> Tuple[List[str], Dict[str, int]]:
    comb_target = f"{fp} {nm}".lower()
    comb_compact = _clean_match_str(comb_target)
    curated_tags: List[str] = []
    for triggers, tag_list in (DOC_SUBHEADING_TAGS or []):
        if any((tr.lower() in comb_target) or (_clean_match_str(tr) in comb_compact) for tr in triggers):
            for tg in tag_list:
                if tg not in curated_tags:
                    curated_tags.append(tg)

    topic_pages: Dict[str, int] = {}
    extracted_headings: List[str] = []
    if pages_list:
        norm_pages = [_clean_match_str(p) for p in pages_list]
        candidate_terms = list(dict.fromkeys(curated_tags + _AUDIT_DETAIL_SCAN_TERMS))
        for term in candidate_terms:
            tc = _clean_match_str(term)
            if len(tc) < 2:
                continue
            for p_idx, p_norm in enumerate(norm_pages):
                if tc in p_norm:
                    topic_pages[term] = p_idx + 1
                    if term not in curated_tags and len(curated_tags) < 36:
                        curated_tags.append(term)
                    break

        hdr_pat = re.compile(r"(?:^|\s)(?:\d+[-.]\d+\.?|제\s*\d+\s*조|■|●|[가-하]\.)\s*([가-힣A-Za-z0-9·,/()\s]{3,22})")
        for p_idx, raw_p in enumerate(pages_list[:25]):
            if not raw_p:
                continue
            for m_h in hdr_pat.finditer(raw_p):
                h_clean = re.sub(r"\s+", " ", m_h.group(1)).strip()
                if 3 <= len(h_clean) <= 20 and not any(bad in h_clean for bad in ("목차", "개정이력", "페이지", "연세유업")):
                    if h_clean not in extracted_headings:
                        extracted_headings.append(h_clean)
                        hc_key = h_clean.split(" ")[0]
                        if len(hc_key) >= 2 and hc_key not in topic_pages:
                            topic_pages[hc_key] = p_idx + 1
                    if len(extracted_headings) >= 14:
                        break
            if len(extracted_headings) >= 14:
                break

    merged_sub_tags = list(dict.fromkeys(curated_tags + extracted_headings))[:42]
    return merged_sub_tags, topic_pages


def build_instant_launcher_catalog(all_files: List[Dict[str, Any]], idx_docs: Optional[Dict[str, Any]] = None) -> List[Dict[str, Any]]:
    """
    좌측 상단 '파스퇴르식 실시간 자동완성 빠른 호출창' 전용 경량 카탈로그:
    타이핑 즉시 서버 왕복(0ms) 없이 유형별 인증서 -> 인허가 -> 기준서·규정 -> 법정검사·교육 순으로 깔끔한 선택 버튼을 노출합니다.
    """
    valid_pool = [f for f in all_files if not is_blacklisted(f.get("name", ""))]
    deduped = group_latest_with_history(valid_pool, infer_general_doc_slot)
    out: List[Dict[str, Any]] = []

    for f in deduped:
        nm = str(f.get("name", "")).strip()
        fp = str(f.get("folder_path", "")).strip()
        rc = str(f.get("root_cat", "")).strip()
        kw = str(f.get("kw", "")).strip()
        is_fut, eff_iso = inspect_effective_date_status(nm, fp, f.get("issue_date", ""), f.get("modifiedTime", ""))

        # 그룹 코드 & 우선순위 (1: 인증서, 2: 인허가·건축물, 3: 기준서·규정, 4: 검사·교육·회수·기타)
        if rc == "인증서":
            if kw == "기타":
                continue
            grp_code, grp_rank = "cert", 1
        elif rc in ("인허가 서류", "가설건축물"):
            grp_code, grp_rank = "lic", 2
        elif rc in ("기준서", "선행요건", "FSSC22000"):
            grp_code, grp_rank = "std", 3
        else:
            grp_code, grp_rank = "rec", 4

        # 사람이 한눈에 고르기 쉬운 직관적 버튼명(short_title) 및 유형 배지(type_badge) 생성
        clean_nm = re.sub(r"\.(pdf|xlsx|xls|png|jpg|jpeg)$", "", nm, flags=re.IGNORECASE).strip()
        type_badge = rc or "증빙"
        short_title = clean_nm
        aliases = []

        if rc == "인증서":
            is_eng = ("영문" in nm or "영문인증서" in fp or "_EN" in nm.upper() or "英文" in nm)
            lang_sfx = " (영문)" if is_eng else ""
            if kw == "CHINA_HACCP":
                c_lang = "영문" if ("英文" in nm or is_eng) else "중문"
                type_badge = "해외인증"
                short_title = f"중국 수출 HACCP 인증서 ({c_lang})"
                aliases.extend(["중국", "해썹", "cqm", "china", "수출"])
            elif kw == "FSSC22000":
                type_badge = "FSSC인증"
                short_title = "FSSC 22000 국제 식품안전 인증서"
                aliases.extend(["에프에스에스씨", "국제인증"])
            elif kw in ("FDA_FFR", "FDA_FCE"):
                type_badge = "FDA등록"
                short_title = "미국 FDA 시설등록(FFR)" if kw == "FDA_FFR" else "미국 FDA 공장등록(FCE)"
                aliases.extend(["미국", "수출", "fda"])
            elif kw in ("K-MILK", "무항생제", "유기가공식품"):
                type_badge = "특수인증"
                short_title = MASTER_DOC_REQUIREMENTS.get(kw, {}).get("표시명", clean_nm)
                aliases.extend(["케이밀크", "국산우유", "유기농", "친환경"])
            elif kw.startswith("HACCP_"):
                sub_type = kw.split("_", 1)[1]
                if sub_type == "환자식":
                    nm_c = _clean_match_str(nm)
                    sub_type = "당뇨환자용" if "당뇨" in nm_c else ("암환자용" if "암환자" in nm_c else "일반환자용")
                type_badge = "HACCP인증"
                short_title = f"식약처 HACCP 인증서 — {sub_type}{lang_sfx}"
                aliases.extend(["해썹", "햇썹", "인증서", sub_type])
        elif rc in ("인허가 서류", "가설건축물"):
            type_badge = "가설건축물" if rc == "가설건축물" else "인허가"
            req_lbl = MASTER_DOC_REQUIREMENTS.get(kw, {}).get("표시명", "")
            if kw == "사업자등록":
                corp = "연세생활건강" if "생활건강" in nm.replace(" ", "") else "연세유업"
                short_title = f"사업자등록증 ({corp})"
            elif kw == "축산물판매업":
                sub_l = "우유류판매업 신고필증" if "우유류판매" in nm.replace(" ", "") else "축산물유통전문판매업 신고필증"
                short_title = sub_l
            elif rc == "가설건축물":
                dong = kw.split("_", 1)[1] if "_" in kw else ""
                short_title = f"가설건축물 신고·연장 ({dong})" if dong else clean_nm
            elif req_lbl:
                short_title = req_lbl
                if kw == "건강기능식품영업":
                    aliases.extend(["건기식", "건강기능식품"])
                elif kw == "축산물가공업":
                    aliases.extend(["유가공업", "축산물"])
            else:
                short_title = re.sub(r"^\d+\.\s*", "", clean_nm)
        elif rc == "선행요건":
            lead = extract_leading_num(nm)
            core_t = re.sub(r"^\d+\.?\s*\([^)]*\)\s*", "", clean_nm).split("_")[0].strip()
            type_badge = f"선행요건 {lead:02d}" if lead != 999 else "선행요건"
            short_title = core_t or clean_nm
            aliases.extend(["선행요건", "prp", "기준서"])
        elif rc == "기준서":
            parts = [p.strip() for p in fp.split(">")]
            prod = parts[1] if len(parts) >= 2 else "공통"
            core_t = re.sub(r"^\d+\.?\s*\([^)]*\)\s*", "", clean_nm).strip()
            type_badge = f"HACCP·{prod}"
            short_title = f"[{prod}] {core_t}"
            aliases.extend(["해썹", "햇썹", "기준서", prod])
            if prod == "두유":
                aliases.append("가공두유")
        elif rc == "FSSC22000":
            type_badge = "QC공정도" if "QC공정도" in f"{nm} {fp}" else "FSSC규정"
            short_title = re.sub(r"_rev\d+.*$", "", clean_nm, flags=re.IGNORECASE).strip()
            aliases.extend(["에프에스에스씨", "규정", "절차서"])
        else:
            req_lbl = MASTER_DOC_REQUIREMENTS.get(kw, {}).get("표시명", "")
            if kw.startswith("법정위생교육_") or kw in ("HACCP정기교육", "HACCP팀장및경영자교육"):
                type_badge = "법정·HACCP교육"
                _, edu_d, _ = normalize_education_key(nm, f.get("rtitle", ""), f.get("reason", ""))
                short_title = edu_d or clean_nm
                aliases.extend(["수료증", "위생교육", "해썹교육"])
            elif kw == "저수조청소":
                type_badge = "저수조청소"
                sub_lbl = "필증" if "필증" in nm else "결과보고서"
                short_title = f"저수조(물탱크) 청소 {sub_lbl}"
                aliases.extend(["물탱크", "저수조", "청소필증"])
            elif kw.startswith("수질검사"):
                type_badge = "수질검사"
                short_title = req_lbl or clean_nm
                if "먹는물" in kw:
                    aliases.extend(["상수도", "수돗물", "먹는물", "음용수", "용수"])
                elif "지하수" in kw:
                    aliases.extend(["지하수", "용수"])
                elif "노로" in kw:
                    aliases.extend(["노로바이러스", "지하수"])
            elif rc == "PL보험가입증명서":
                type_badge = "PL보험"
                short_title = "생산물·영업배상책임보험 증권"
                aliases.extend(["배상책임", "보험증권", "pl"])
            elif rc == "모의회수":
                type_badge = "모의회수"
                short_title = re.sub(r"^\([^)]*\)\s*", "", clean_nm)
                aliases.extend(["추적성", "리콜", "회수훈련"])

        pages_for_doc = ((idx_docs or {}).get(f["id"]) or {}).get("pages") or []
        sub_tags, topic_pages = _extract_doc_subtopics_and_pages(nm, fp, pages_for_doc)

        out.append({
            "id": f["id"],
            "name": nm,
            "short_title": short_title,
            "type_badge": type_badge,
            "group_code": grp_code,
            "group_rank": grp_rank,
            "kw": kw,
            "root_cat": rc,
            "folder_path": fp,
            "doc_date": f.get("doc_date", "-"),
            "expire_date": f.get("expire_date", ""),
            "is_future_effective": is_fut,
            "effective_date_iso": eff_iso,
            "mimeType": f.get("mimeType", "application/pdf"),
            "webViewLink": f.get("webViewLink", f"https://drive.google.com/file/d/{f['id']}/view"),
            "older_count": f.get("older_count", 0),
            "history_versions": f.get("history_versions", []),
            "sub_tags": sub_tags,
            "topic_pages": topic_pages,
            "search_blob": f"{short_title} {type_badge} {nm} {fp} {f.get('rtitle', '')} {' '.join(aliases)} {' '.join(sub_tags)}",
        })

    out.sort(key=lambda x: (x["group_rank"], x["type_badge"], x["short_title"]))
    return out


def group_latest_with_history(files: List[Dict[str, Any]], slot_fn: Callable[[Dict[str, Any]], str]) -> List[Dict[str, Any]]:
    """구버전 파일을 보존한 채, 파일명 날짜·시트 발급일·개정번호·드라이브 수정일을 종합해 최신본을 대표로 선별"""
    grouped: Dict[str, List[Tuple[Tuple[int, int, int, int, str], Dict[str, Any]]]] = {}
    for f in files:
        slot = str(slot_fn(f))
        dt_t = parse_doc_date_tuple(
            f.get("name", ""),
            f.get("issue_date", ""),
            f.get("modifiedTime") or f.get("createdTime", ""),
        )
        rev_n = parse_rev_number(f.get("name", ""), f.get("rev", ""))
        mod_s = str(f.get("modifiedTime") or f.get("createdTime", ""))
        score = (dt_t[0], dt_t[1], dt_t[2], rev_n, mod_s)
        f_copy = dict(f)
        f_copy["doc_date"] = format_doc_display_date(f.get("name", ""), f.get("folder_path", ""), dt_t, f.get("issue_date", ""))
        grouped.setdefault(slot, []).append((score, f_copy))

    representatives: List[Tuple[Tuple[int, int, int, int, str], Dict[str, Any]]] = []
    for slot, items in grouped.items():
        items.sort(key=lambda x: x[0], reverse=True)
        latest_score, latest_doc = items[0]
        history_list = []
        for idx, (_, ver_doc) in enumerate(items):
            history_list.append({
                "id": ver_doc["id"],
                "name": ver_doc["name"],
                "doc_date": ver_doc.get("doc_date", "일자 미기재"),
                "createdTime": str(ver_doc.get("modifiedTime") or ver_doc.get("createdTime", ""))[:10],
                "webViewLink": ver_doc.get("webViewLink", f"https://drive.google.com/file/d/{ver_doc['id']}/view"),
                "mimeType": ver_doc.get("mimeType", "application/pdf"),
                "folder_path": ver_doc.get("folder_path", ""),
                "is_current": (idx == 0),
            })
        latest_doc["history_versions"] = history_list
        latest_doc["older_count"] = max(0, len(history_list) - 1)
        representatives.append((latest_score, latest_doc))

    representatives.sort(key=lambda x: x[0], reverse=True)
    return [x[1] for x in representatives]


def sort_by_priority_patterns(files: List[Dict[str, Any]], patterns: List[Any]) -> List[Dict[str, Any]]:
    def rank_key(f: Dict[str, Any]):
        nm = _clean_match_str(f"{f.get('kw', '')} {f.get('name', '')} {f.get('rtitle', '')}")
        dt_neg = tuple(-x for x in parse_doc_date_tuple(f.get("name", ""), f.get("issue_date", ""), f.get("modifiedTime") or f.get("createdTime", "")))
        for idx, pat in enumerate(patterns):
            if isinstance(pat, tuple):
                inc, exc = pat
                if _clean_match_str(inc) in nm and not any(_clean_match_str(e) in nm for e in exc):
                    return (idx, dt_neg)
            else:
                if _clean_match_str(str(pat)) in nm:
                    return (idx, dt_neg)
        return (999, dt_neg)
    return sorted(files, key=rank_key)


def get_subtabs_for_category(category_key: str, files: List[Dict[str, Any]]) -> Dict[str, List[Dict[str, Any]]]:
    """실제 드라이브 실물 + 정규화 키워드를 기반으로 20개 버튼별 세부 분류 탭 및 최신본 정렬"""
    if category_key == "인허가":
        deduped = group_latest_with_history(files, infer_general_doc_slot)
        t_biz, t_dairy, t_food, t_bldg, t_etc = [], [], [], [], []
        for f in deduped:
            kw = str(f.get("kw", ""))
            if kw in ("사업자등록", "공장등록"):
                t_biz.append(f)
            elif kw in ("축산물가공업", "집유업", "축산물판매업"):
                t_dairy.append(f)
            elif kw in ("식품제조가공업", "수입식품영업", "식품소분업", "건강기능식품영업"):
                t_food.append(f)
            elif kw == "건축물대장" or kw.startswith("가설건축물"):
                t_bldg.append(f)
            else:
                t_etc.append(f)
        return {
            "🏢 사업자·공장등록": sort_by_priority_patterns(t_biz, [("연세유업", ["생활건강"]), "공장등록", "생활건강"]),
            "🥛 유제품(축산물) 인허가": sort_by_priority_patterns(t_dairy, ["축산물가공업", "유가공업", "집유업", "우유류판매", "축산물유통전문", "축산물판매"]),
            "🍱 식품·건기식 인허가": sort_by_priority_patterns(t_food, ["식품제조가공업", "수입식품", "식품소분", "건강기능식품"]),
            "🏗️ 건축물·가설건축물": sort_by_priority_patterns(t_bldg, ["건축물대장", "1~7동", "1동", "2~4동", "5~6동", "가설건축물"]),
            "📋 기타 영업·지하수": sort_by_priority_patterns(t_etc, ["지하수", "통신판매", "방문판매", "집단급식소", "화장품"]),
        }

    elif category_key == "인증서":
        valid_certs = [f for f in files if f.get("kw") not in ("K-MILK", "무항생제", "유기가공식품", "기타")]
        deduped = group_latest_with_history(valid_certs, infer_general_doc_slot)
        t_main_haccp, t_bev_haccp, t_eng_haccp, t_fssc, t_global = [], [], [], [], []
        for f in deduped:
            kw = str(f.get("kw", ""))
            nm = f.get("name", "")
            fp = f.get("folder_path", "")
            is_eng_domestic = kw.startswith("HACCP_") and ("영문" in nm or "영문인증서" in fp)
            if kw == "FSSC22000":
                t_fssc.append(f)
            elif kw in ("CHINA_HACCP", "FDA_FFR", "FDA_FCE"):
                t_global.append(f)
            elif is_eng_domestic:
                t_eng_haccp.append(f)
            elif kw in ("HACCP_유가공업", "HACCP_가공두유", "HACCP_원액두유"):
                t_main_haccp.append(f)
            else:
                t_bev_haccp.append(f)
        out_tabs = {
            "🥇 식약처 HACCP (유제품·두유)": sort_by_priority_patterns(t_main_haccp, ["유가공", "가공두유", "원액두유"]),
            "🥤 식약처 HACCP (음료·환자식)": sort_by_priority_patterns(t_bev_haccp, ["과채주스", "과채음료", "혼합음료", "유산균음료", "커피", "액상차", "일반환자", "당뇨", "암환자", "환자"]),
            "🌐 FSSC 22000 인증서": t_fssc,
            "🚢 해외 인증·등록 (China·FDA)": sort_by_priority_patterns(t_global, ["主证中文", "主证英文", "CHINA", "延世", "FFR", "FCE"]),
        }
        if t_eng_haccp:
            out_tabs["🔤 국내 HACCP (영문본)"] = sort_by_priority_patterns(t_eng_haccp, ["유가공", "가공두유", "원액두유", "과채주스", "과채음료", "혼합음료", "유산균음료", "커피", "액상차", "환자"])
        return out_tabs

    elif category_key == "특수 인증":
        t1 = [f for f in files if f.get("kw") == "K-MILK"]
        t2 = [f for f in files if f.get("kw") == "무항생제"]
        t3 = [f for f in files if f.get("kw") == "유기가공식품"]
        return {
            "🥛 K-MILK 인증서": group_latest_with_history(t1, lambda _: "KMILK"),
            "🌿 무항생제 인증서": group_latest_with_history(t2, lambda _: "무항생제"),
            "🌱 유기가공식품 인증서": group_latest_with_history(t3, lambda _: "유기가공"),
        }

    elif category_key == "FSSC 22000 기준서":
        deduped = group_latest_with_history(files, infer_general_doc_slot)
        t_q, t_m, t_p, t_prod, t_sup, t_qc_mr = [], [], [], [], [], []
        for f in deduped:
            nm = f["name"]
            fp_s = str(f.get("folder_path", ""))
            if any(x in nm for x in ["YS-품질", "품질경영매뉴얼", "YS-경영"]):
                t_q.append(f)
            elif "YS-관리" in nm:
                t_m.append(f)
            elif "YS-구매" in nm:
                t_p.append(f)
            elif any(x in nm for x in ["YS-생관", "YS-공무환경", "YS-환경", "YS-연구", "YS-원유"]):
                t_prod.append(f)
            elif "YS-지원" in nm:
                t_sup.append(f)
            elif any(x in f"{nm} {fp_s}" for x in ["QC공정도", "경영검토"]):
                t_qc_mr.append(f)
            else:
                t_q.append(f)
        out_fssc = {
            "📘 매뉴얼·경영·품질": sort_by_priority_patterns(t_q, ["M-100", "품질경영매뉴얼", "경영-P-100", "경영-P-200", "품질-P-100", "품질-P-200", "품질-P-210", "품질-P-300", "품질-P-500", "품질-P-600", "품질-P-700", "품질-P-800", "품질-P-900"]),
            "🛡️ 관리·보안·안전": sort_by_priority_patterns(t_m, ["P-210", "식품보안", "비상사태", "P-220", "P-300", "P-200", "파일링"]),
            "🤝 구매·협력업체": sort_by_priority_patterns(t_p, ["구매-P-200", "협력업체", "구매-P-100", "구매-P-300", "식품사기", "구매-P-400"]),
            "🏭 생산·설비·환경·연구": sort_by_priority_patterns(t_prod, ["원유", "생관-P-100", "생관-P-200", "생관-P-300", "생관-P-400", "공무환경", "환경-P-100", "연구"]),
            "🎓 문서·교육·자격지원": sort_by_priority_patterns(t_sup, ["지원-P-100", "지원-P-200", "지원-P-300", "지원-P-400", "지원-P-500"]),
        }
        if t_qc_mr:
            out_fssc["📊 QC공정도 · 경영검토"] = sort_by_priority_patterns(t_qc_mr, ["경영검토", "QC공정도"])
        return out_fssc

    elif category_key == "기준서":
        deduped = group_latest_with_history(files, infer_general_doc_slot)
        t_prp, t_dairy_h, t_soy_h = [], [], []
        for f in deduped:
            fp = str(f.get("folder_path", ""))
            nm = f["name"]
            if fp.startswith("선행요건"):
                t_prp.append(f)
            elif any(dk in f"{fp} {nm}" for dk in ["우유", "멸균유", "발효유", "집유장"]):
                t_dairy_h.append(f)
            else:
                t_soy_h.append(f)
        return {
            "📋 선행요건 기준서 (1~13번)": sorted(t_prp, key=lambda x: (extract_leading_num(x["name"]), x["name"])),
            "🥛 유제품·집유장 HACCP 기준서": sorted(t_dairy_h, key=lambda x: (x.get("folder_path", ""), extract_leading_num(x["name"]))),
            "🫘 두유·음료·환자식 HACCP 기준서": sorted(t_soy_h, key=lambda x: (x.get("folder_path", ""), extract_leading_num(x["name"]))),
        }

    elif category_key == "위생 절차":
        deduped = group_latest_with_history(files, infer_general_doc_slot)
        return {
            "🧼 개인위생·복장·장갑 기준서": sort_by_priority_patterns([f for f in deduped if any(x in f["name"] for x in ["위생관리", "장갑관리"])], ["위생관리", "장갑관리"]),
            "🦟 작업장·방충방서 기준서": [f for f in deduped if "작업장" in f["name"]],
            "🥜 알러겐 관리 기준서": [f for f in deduped if "알러겐" in f["name"]],
        }

    elif category_key == "보안 절차":
        deduped = group_latest_with_history(files, infer_general_doc_slot)
        return {
            "🔍 이물관리 기준서": [f for f in deduped if "이물" in f["name"]],
            "🔐 식품보안 관리 규정 (P-210)": [f for f in deduped if any(x in f["name"] for x in ["식품보안", "P-210"])],
            "🛡️ 식품사기 대응 규정 (P-300)": [f for f in deduped if any(x in f["name"] for x in ["식품사기", "구매-P-300"])],
        }

    elif category_key == "회수 절차":
        deduped = group_latest_with_history(files, infer_general_doc_slot)
        return {
            "🚨 제품회수 관리 기준서": [f for f in deduped if "제품회수" in f["name"]],
            "⚡ 위기관리·비상사태 규정": [f for f in deduped if any(x in f["name"] for x in ["위기관리", "비상사태"])],
            "📋 부적합·시정조치·고객불만 규정": [f for f in deduped if any(x in f["name"] for x in ["부적합", "시정조치", "고객불만"])],
        }

    elif category_key == "수질검사":
        t_tap = [f for f in files if f.get("kw") == "수질검사_먹는물"]
        t_gw = [f for f in files if f.get("kw") == "수질검사_지하수"]
        t_noro = [f for f in files if f.get("kw") == "수질검사_노로"]
        t_tank = [f for f in files if f.get("kw") == "저수조청소"]
        return {
            "🚰 먹는물(상수도) 수질검사": group_latest_with_history(t_tap, lambda _: "먹는물"),
            "💧 지하수 수질검사 (최신)": group_latest_with_history(t_gw, lambda _: "지하수"),
            "🧬 노로바이러스 검사": group_latest_with_history(t_noro, lambda _: "노로"),
            "🧼 저수조 청소필증·보고서": group_latest_with_history(t_tank, lambda x: "필증" if "필증" in x["name"] else "결과보고서"),
        }

    elif category_key == "방제 레포트":
        t_map = [f for f in files if any(x in f["name"] for x in ["도면", "배치도"])]
        t_con = [f for f in files if "계약서" in f["name"]]
        t_ven = [f for f in files if any(x in f["name"] for x in ["인허가", "보험", "삼양"]) and f not in t_con]
        t_hc = [f for f in files if "보건증" in f["name"]]
        return {
            "🗺️ 방역 도면·배치도": group_latest_with_history(t_map, lambda _: "방역도면"),
            "📝 방역 위탁 계약서": group_latest_with_history(t_con, lambda _: "방역계약서"),
            "🏢 방역업체 적격증빙 (인허가·보험)": sort_by_priority_patterns(group_latest_with_history(t_ven, lambda x: "방역보험" if "보험" in x["name"] else "방역인허가"), ["인허가", "보험"]),
            "🪪 방역기사 보건증": group_latest_with_history(t_hc, lambda x: re.sub(r'\(.*?\)', '', x["name"]).strip()),
        }

    elif category_key == "보건증/교육":
        t_dairy_edu, t_food_edu, t_haccp, t_hc = [], [], [], []
        for f in files:
            kw = str(f.get("kw", ""))
            if kw.startswith("보건증"):
                t_hc.append(f)
            elif kw in ("HACCP정기교육", "HACCP팀장및경영자교육"):
                t_haccp.append(f)
            elif kw in ("법정위생교육_축산물가공업", "법정위생교육_집유업", "법정위생교육_우유류판매업", "법정위생교육_책임수의사"):
                t_dairy_edu.append(f)
            elif kw.startswith("법정위생교육_"):
                t_food_edu.append(f)
        return {
            "🥛 유제품·축산·수의사 법정교육": sort_by_priority_patterns(group_latest_with_history(t_dairy_edu, lambda x: x.get("kw", x["name"])), ["축산물가공업", "유가공업", "집유업", "우유류판매", "수의사"]),
            "🍱 식품·건기식·기타 법정교육": sort_by_priority_patterns(group_latest_with_history(t_food_edu, lambda x: x.get("kw", x["name"])), ["식품제조가공업", "수입식품", "유통전문", "일반판매", "건기식", "집단급식소", "화장품"]),
            "🛡️ HACCP 정기·팀장·경영자 교육": sort_by_priority_patterns(group_latest_with_history(t_haccp, lambda x: "정기" if x.get("kw") == "HACCP정기교육" else x["name"]), ["정기", "팀장", "경영자"]),
            "🪪 자사 종사자 보건증": group_latest_with_history(t_hc, lambda x: x["name"]),
        }

    elif category_key == "설비이력":
        t_hist = [f for f in files if str(f.get("folder_path", "")).startswith("설비이력")]
        t_std = [f for f in files if f not in t_hist]
        return {
            "🔧 설비 유지보수 이력 문서": group_latest_with_history(t_hist, infer_general_doc_slot),
            "📘 제조시설·생산설비 관리 기준서": group_latest_with_history(t_std, infer_general_doc_slot),
        }

    elif category_key == "모의회수":
        t_rec_res = [f for f in files if "제품회수관리기준서" not in f["name"]]
        t_rec_std = [f for f in files if "제품회수관리기준서" in f["name"]]
        return {
            "📊 모의회수·추적성 훈련 결과 (최신)": group_latest_with_history(t_rec_res, lambda _: "모의회수결과"),
            "📘 제품회수 관리 기준서": group_latest_with_history(t_rec_std, lambda _: "제품회수기준서"),
        }

    return {f"📄 {category_key} 최신 증빙": group_latest_with_history(files, infer_general_doc_slot)}

# ==============================================================================
# 4. Google Drive 실물 폴더 스캔 · 마스터 시트(DB) 양방향 결합(Reconciliation) · 업로드
# ==============================================================================
def _drive_list_query(
    q_str: str,
    fields: str = "nextPageToken, files(id, name, mimeType, webViewLink, createdTime, modifiedTime, parents, size)",
) -> List[Dict[str, Any]]:
    token = get_drive_bearer_token()
    headers = {"Authorization": f"Bearer {token}"}
    out: List[Dict[str, Any]] = []
    page_token = None
    while True:
        params: Dict[str, Any] = {
            "q": q_str,
            "fields": fields,
            "pageSize": 1000,
            "supportsAllDrives": "true",
            "includeItemsFromAllDrives": "true",
        }
        if page_token:
            params["pageToken"] = page_token
        r = requests.get("https://www.googleapis.com/drive/v3/files", headers=headers, params=params, timeout=20)
        if r.status_code != 200:
            break
        rj = r.json() or {}
        out.extend(rj.get("files") or [])
        page_token = rj.get("nextPageToken")
        if not page_token:
            break
    return out


def resolve_category_root_folders(force: bool = False) -> Dict[str, str]:
    """최상위 DRIVE_FOLDER_ID(URL 형식 자동 정제 포함) 산하 15대 보관함 폴더를 정확히 매핑"""
    now_ts = time.time()
    if not force and _MEM_CACHE["folder_roots"] and (now_ts - _MEM_CACHE["folder_roots_ts"] < 1800.0):
        return _MEM_CACHE["folder_roots"]

    mapping: Dict[str, str] = {}
    raw_override = os.environ.get("FOLDER_IDS_JSON", "").strip()
    if raw_override:
        try:
            mapping.update({k: str(v).strip() for k, v in json.loads(raw_override).items() if v})
        except Exception:
            pass

    top_root = get_drive_root_folder_id()
    child_folders: List[Dict[str, Any]] = []
    if top_root:
        child_folders.extend(_drive_list_query(
            f"'{top_root}' in parents and mimeType='application/vnd.google-apps.folder' and trashed=false",
            fields="nextPageToken, files(id, name)",
        ))

    for cat in ARCHIVE_CATEGORIES:
        ckey = cat["key"]
        if ckey in mapping:
            continue
        hint = _clean_match_str(cat["folder_hint"])
        hit = next((f for f in child_folders if _clean_match_str(f.get("name", "")) == hint), None)
        if not hit:
            hit = next((f for f in child_folders if hint in _clean_match_str(f.get("name", ""))), None)
        if hit:
            mapping[ckey] = hit["id"]

    missing_cats = [c for c in ARCHIVE_CATEGORIES if c["key"] not in mapping]
    if missing_cats:
        search_tokens = set()
        for c in missing_cats:
            fh = c["folder_hint"].split("_")[0].strip()
            search_tokens.add("FSSC" if "FSSC" in fh.upper() else fh)
        or_clauses = " or ".join([f"name contains '{tk}'" for tk in search_tokens if tk])
        found_global = _drive_list_query(
            f"({or_clauses}) and mimeType='application/vnd.google-apps.folder' and trashed=false",
            fields="nextPageToken, files(id, name, parents)",
        )
        fssc_ids = {f["id"] for f in found_global if "fssc" in _clean_match_str(f.get("name", ""))}
        for cat in missing_cats:
            ckey = cat["key"]
            hint = _clean_match_str(cat["folder_hint"])
            exact = [f for f in found_global if _clean_match_str(f.get("name", "")) == hint]
            if ckey == "기준서":
                exact = [f for f in exact if not any(p in fssc_ids for p in (f.get("parents") or []))] or exact
            partial = [f for f in found_global if hint in _clean_match_str(f.get("name", ""))]
            candidates = exact or partial
            if top_root:
                in_root = [f for f in candidates if top_root in (f.get("parents") or [])]
                if in_root:
                    candidates = in_root
            if candidates:
                mapping[ckey] = candidates[0]["id"]

    _MEM_CACHE["folder_roots"] = mapping
    _MEM_CACHE["folder_roots_ts"] = now_ts
    return mapping


def load_auto_db_records(force: bool = False) -> List[Dict[str, str]]:
    now_ts = time.time()
    if not force and _MEM_CACHE["auto_db"] is not None and (now_ts - _MEM_CACHE["auto_db_ts"] < 300.0):
        return _MEM_CACHE["auto_db"]
    sh = open_master_spreadsheet()
    tabs = ensure_master_tabs(sh)
    raw = api_call_with_retry(tabs["db"].get_all_values)
    recs = rows_to_records(raw)
    _MEM_CACHE["auto_db"] = recs
    _MEM_CACHE["auto_db_ts"] = now_ts
    return recs


def load_entire_drive_workspace(force: bool = False) -> Tuple[List[Dict[str, Any]], Dict[str, List[Dict[str, Any]]], Dict[str, str]]:
    """15대 보관함 실물 파일을 스캔하고 마스터 시트(DB) 메타데이터를 결합하며 유령 행 배제 및 오분류 키워드를 자동 교정"""
    now_ts = time.time()
    if (
        not force
        and _MEM_CACHE["tree_files"] is not None
        and (now_ts - _MEM_CACHE["tree_ts"] < 900.0)
    ):
        return _MEM_CACHE["tree_files"], _MEM_CACHE["tree_subfolders"], _MEM_CACHE["tree_map"]

    roots = resolve_category_root_folders(force=force)
    auto_db = load_auto_db_records(force=force)
    db_by_fid: Dict[str, Dict[str, str]] = {}
    for r in auto_db:
        fid_r = str(r.get("파일 ID", "")).strip()
        if fid_r:
            db_by_fid[fid_r] = r

    folder_path_map: Dict[str, str] = {}
    folder_cat_map: Dict[str, str] = {}
    subfolders_by_cat: Dict[str, List[Dict[str, Any]]] = {}

    current_wave: List[Tuple[str, str, str, int]] = []
    for cat in ARCHIVE_CATEGORIES:
        ckey = cat["key"]
        rid = roots.get(ckey, "")
        if not rid:
            subfolders_by_cat[ckey] = []
            continue
        folder_path_map[rid] = ckey
        folder_cat_map[rid] = ckey
        subfolders_by_cat[ckey] = [{"id": rid, "name": ckey, "path": ckey, "depth": 0, "label": f"📂 {ckey} (최상위)"}]
        current_wave.append((ckey, rid, ckey, 0))

    for depth in range(1, 5):
        if not current_wave:
            break
        parent_ids = [w[1] for w in current_wave]
        parent_meta = {w[1]: w for w in current_wave}
        next_wave: List[Tuple[str, str, str, int]] = []

        for idx in range(0, len(parent_ids), 25):
            chunk = parent_ids[idx:idx + 25]
            p_clause = " or ".join([f"'{pid}' in parents" for pid in chunk])
            sub_res = _drive_list_query(
                f"({p_clause}) and mimeType='application/vnd.google-apps.folder' and trashed=false",
                fields="nextPageToken, files(id, name, parents)",
            )
            sub_res.sort(key=lambda x: x.get("name", ""))
            for sf in sub_res:
                sf_id = sf["id"]
                if sf_id in folder_path_map:
                    continue
                p_hit = next((p for p in (sf.get("parents") or []) if p in parent_meta), None)
                if not p_hit:
                    continue
                ckey, _, p_path, _ = parent_meta[p_hit]
                cur_path = f"{p_path} > {sf['name']}"
                folder_path_map[sf_id] = cur_path
                folder_cat_map[sf_id] = ckey
                indent = "  " * (depth - 1) + "└ 📁 "
                subfolders_by_cat[ckey].append({
                    "id": sf_id,
                    "name": sf["name"],
                    "path": cur_path,
                    "depth": depth,
                    "parent_id": p_hit,
                    "label": f"{indent}{sf['name']}",
                })
                next_wave.append((ckey, sf_id, cur_path, depth))
        current_wave = next_wave

    all_folder_ids = list(folder_path_map.keys())
    all_files: List[Dict[str, Any]] = []
    seen_fids = set()

    for idx in range(0, len(all_folder_ids), 25):
        chunk = all_folder_ids[idx:idx + 25]
        p_clause = " or ".join([f"'{fid}' in parents" for fid in chunk])
        f_res = _drive_list_query(
            f"({p_clause}) and mimeType!='application/vnd.google-apps.folder' and trashed=false"
        )
        for f in f_res:
            fid = f.get("id", "")
            nm = f.get("name", "")
            if not fid or fid in seen_fids or is_system_junk_file(nm):
                continue
            seen_fids.add(fid)
            p_hit = next((p for p in (f.get("parents") or []) if p in folder_path_map), "")
            f_path = folder_path_map.get(p_hit, "문서 보관함")
            c_key = folder_cat_map.get(p_hit, "")

            db_r = db_by_fid.get(fid, {})
            base_obj = {
                "id": fid,
                "name": nm,
                "mimeType": f.get("mimeType", "application/pdf"),
                "webViewLink": f.get("webViewLink", f"https://drive.google.com/file/d/{fid}/view"),
                "createdTime": f.get("createdTime", ""),
                "modifiedTime": f.get("modifiedTime") or f.get("createdTime", ""),
                "size": int(f.get("size") or 0),
                "parents": f.get("parents") or [],
                "folder_path": f_path,
                "root_cat": c_key,
            }
            canon_kw = infer_canonical_keyword(base_obj, db_r)
            iss_str = str(db_r.get("발급일", "")).strip()
            exp_str = str(db_r.get("만료일", "")).strip()
            rev_str = str(db_r.get("개정번호", "")).strip()
            dt_t = parse_doc_date_tuple(nm, iss_str, base_obj["modifiedTime"])

            base_obj.update({
                "kw": canon_kw,
                "rtitle": str(db_r.get("문서_실제제목", "")).strip() or nm,
                "reason": str(db_r.get("분류근거", "")).strip(),
                "issue_date": iss_str,
                "expire_date": exp_str,
                "rev": rev_str,
                "doc_date": format_doc_display_date(nm, f_path, dt_t, iss_str),
                "in_master_db": bool(db_r),
            })
            all_files.append(base_obj)

    _MEM_CACHE["tree_files"] = all_files
    _MEM_CACHE["tree_subfolders"] = subfolders_by_cat
    _MEM_CACHE["tree_map"] = folder_path_map
    _MEM_CACHE["tree_ts"] = now_ts
    return all_files, subfolders_by_cat, folder_path_map


def reconcile_and_clean_master_db_sheet() -> Dict[str, int]:
    """마스터 시트 [DB] 탭에서 삭제된 유령 파일 행 제거, 중복 압축, 오분류 키워드 일괄 교정"""
    all_files, _, _ = load_entire_drive_workspace(force=True)
    live_by_id = {f["id"]: f for f in all_files}

    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_db = api_call_with_retry(tabs["db"].get_all_values)
        recs = rows_to_records(raw_db)

        kept_by_fid: Dict[str, Dict[str, str]] = {}
        removed_orphans = 0
        fixed_keywords = 0

        for r in recs:
            fid = str(r.get("파일 ID", "")).strip()
            if not fid or fid not in live_by_id:
                removed_orphans += 1
                continue
            live_f = live_by_id[fid]
            canon_kw = live_f["kw"]
            old_kw = str(r.get("키워드", "")).strip()
            if canon_kw and canon_kw != old_kw:
                r["키워드"] = canon_kw
                cyc = MASTER_DOC_REQUIREMENTS.get(canon_kw, {}).get("주기", 0)
                if canon_kw.startswith("법정위생교육_") or canon_kw == "HACCP정기교육":
                    cyc = 12
                r["주기(개월)"] = str(cyc)
                fixed_keywords += 1
            r["파일명"] = live_f["name"]
            r["뷰어 링크"] = live_f["webViewLink"]
            kept_by_fid[fid] = r

        clean_list = list(kept_by_fid.values())
        pad_rows = max(0, len(raw_db) - (len(clean_list) + 1))
        matrix = (
            [DB_COLS]
            + [[row.get(c, "") for c in DB_COLS] for row in clean_list]
            + [[""] * len(DB_COLS) for _ in range(pad_rows)]
        )
        safe_ws_update(tabs["db"], matrix)

    invalidate_doc_caches(clear_index=False)
    return {
        "live_drive_files": len(all_files),
        "kept_db_rows": len(clean_list),
        "removed_orphan_rows": removed_orphans,
        "fixed_keyword_rows": fixed_keywords,
    }


def create_drive_subfolder_api(parent_id: str, folder_name: str) -> Dict[str, str]:
    token = get_drive_bearer_token()
    meta = {
        "name": folder_name.strip(),
        "mimeType": "application/vnd.google-apps.folder",
        "parents": [parent_id],
    }
    r = requests.post(
        "https://www.googleapis.com/drive/v3/files?supportsAllDrives=true&fields=id,name",
        headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
        json=meta,
        timeout=15,
    )
    if r.status_code not in (200, 201):
        raise RuntimeError(f"하위 폴더 생성 실패 (HTTP {r.status_code}): {r.text[:180]}")
    invalidate_doc_caches(clear_index=False)
    return r.json() or {}


def upload_bytes_to_drive(raw_bytes: bytes, mime_type: str, file_name: str, folder_id: str, existing_file_id: str = "") -> Dict[str, str]:
    token = get_drive_bearer_token()
    if existing_file_id:
        resp = requests.patch(
            f"https://www.googleapis.com/upload/drive/v3/files/{existing_file_id}?uploadType=media&supportsAllDrives=true&fields=id,webViewLink",
            headers={"Authorization": f"Bearer {token}", "Content-Type": mime_type or "application/octet-stream"},
            data=raw_bytes,
            timeout=30,
        )
    else:
        meta: Dict[str, Any] = {"name": file_name}
        if folder_id:
            meta["parents"] = [folder_id]
        boundary = f"yonsei_fs_{uuid.uuid4().hex}"
        body = (
            f"--{boundary}\r\n"
            f"Content-Type: application/json; charset=UTF-8\r\n\r\n"
            f"{json.dumps(meta, ensure_ascii=False)}\r\n"
            f"--{boundary}\r\n"
            f"Content-Type: {mime_type or 'application/octet-stream'}\r\n\r\n"
        ).encode("utf-8") + raw_bytes + f"\r\n--{boundary}--\r\n".encode("utf-8")
        resp = requests.post(
            "https://www.googleapis.com/upload/drive/v3/files?uploadType=multipart&supportsAllDrives=true&fields=id,webViewLink",
            headers={"Authorization": f"Bearer {token}", "Content-Type": f"multipart/related; boundary={boundary}"},
            data=body,
            timeout=30,
        )

    if resp.status_code not in (200, 201):
        raise RuntimeError(f"Drive 업로드 실패 (HTTP {resp.status_code}): {resp.text[:200]}")
    rj = resp.json() or {}
    fid = str(rj.get("id") or existing_file_id).strip()
    return {
        "file_id": fid,
        "view_url": str(rj.get("webViewLink") or f"https://drive.google.com/file/d/{fid}/view"),
    }


def create_drive_resumable_session(file_name: str, mime_type: str, folder_id: str, origin_url: str = "", file_size: int = 0) -> str:
    token = get_drive_bearer_token()
    meta: Dict[str, Any] = {"name": file_name}
    if folder_id:
        meta["parents"] = [folder_id]
    headers: Dict[str, str] = {
        "Authorization": f"Bearer {token}",
        "Content-Type": "application/json; charset=UTF-8",
        "X-Upload-Content-Type": mime_type or "application/pdf",
    }
    if file_size > 0:
        headers["X-Upload-Content-Length"] = str(int(file_size))
    if origin_url:
        headers["Origin"] = origin_url.rstrip("/")

    resp = requests.post(
        "https://www.googleapis.com/upload/drive/v3/files?uploadType=resumable&supportsAllDrives=true&fields=id,webViewLink",
        headers=headers,
        json=meta,
        timeout=15,
    )
    if resp.status_code not in (200, 201):
        raise RuntimeError(f"대용량 업로드 세션 발급 실패 (HTTP {resp.status_code}): {resp.text[:180]}")
    loc = (resp.headers.get("Location") or "").strip()
    if not loc:
        raise RuntimeError("Google Drive Resumable Location 헤더 누락")
    return loc


def download_drive_file_bytes(file_id: str, max_bytes: int = 46 * 1024 * 1024) -> Tuple[Optional[bytes], str]:
    if not file_id:
        return None, ""
    token = get_drive_bearer_token()
    with requests.get(
        f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media&supportsAllDrives=true",
        headers={"Authorization": f"Bearer {token}"},
        stream=True,
        timeout=30,
    ) as r:
        if r.status_code != 200:
            return None, ""
        ct = (r.headers.get("Content-Type") or "application/pdf").split(";")[0].strip()
        chunks: List[bytes] = []
        tot = 0
        for ch in r.iter_content(chunk_size=262144):
            if not ch:
                continue
            tot += len(ch)
            if tot > max_bytes:
                return None, "OVERSIZE"
            chunks.append(ch)
        return (b"".join(chunks), ct)


def extract_pdf_pages_text_from_bytes(raw_bytes: bytes) -> List[str]:
    if not PYPDF_INSTALLED or not raw_bytes or raw_bytes[:4] != b"%PDF":
        return []
    try:
        reader = PdfReader(io.BytesIO(raw_bytes))
        pages_out: List[str] = []
        for page in reader.pages:
            try:
                txt = page.extract_text() or ""
            except Exception:
                txt = ""
            pages_out.append(re.sub(r"\s+", " ", txt).strip())
        return pages_out
    except Exception:
        return []


def extract_xlsx_sheets_as_pages(raw_bytes: bytes, max_chars_per_sheet: int = 12000) -> List[str]:
    """엑셀(.xlsx) 문서의 각 시트를 개별 페이지 텍스트 배열로 추출하여 [텍스트인덱스] 및 AI RAG 검색에 통합"""
    full_txt = extract_xlsx_text_from_bytes(raw_bytes, max_chars=max_chars_per_sheet * 6)
    if not full_txt:
        return []
    parts = re.split(r"(?=\[시트: )", full_txt)
    pages = [re.sub(r"\s+", " ", p).strip()[:max_chars_per_sheet] for p in parts if p and p.strip()]
    return pages


def extract_xlsx_text_from_bytes(raw_bytes: bytes, max_chars: int = 25000) -> str:
    """외부 패키지 추가 없이 표준 zipfile+XML 파서로 .xlsx 엑셀 문서의 시트별 표 텍스트를 추출 (AI 심사 브리핑용)"""
    if not raw_bytes or raw_bytes[:2] != b"PK":
        return ""
    try:
        with zipfile.ZipFile(io.BytesIO(raw_bytes)) as zf:
            names = set(zf.namelist())
            shared_strings: List[str] = []
            if "xl/sharedStrings.xml" in names:
                root_ss = ET.fromstring(zf.read("xl/sharedStrings.xml"))
                for si in root_ss.iter():
                    if si.tag.endswith("}si") or si.tag == "si":
                        texts = [t.text or "" for t in si.iter() if (t.tag.endswith("}t") or t.tag == "t")]
                        shared_strings.append("".join(texts))

            sheet_titles: Dict[int, str] = {}
            if "xl/workbook.xml" in names:
                root_wb = ET.fromstring(zf.read("xl/workbook.xml"))
                idx_s = 1
                for el in root_wb.iter():
                    if el.tag.endswith("}sheet") or el.tag == "sheet":
                        sheet_titles[idx_s] = el.attrib.get("name", f"Sheet{idx_s}")
                        idx_s += 1

            sheet_files = sorted(
                [n for n in names if n.startswith("xl/worksheets/sheet") and n.endswith(".xml")],
                key=lambda s: int(re.sub(r"\D", "", s) or 0),
            )
            out_lines: List[str] = []
            total_len = 0
            for s_idx, sf in enumerate(sheet_files, 1):
                out_lines.append(f"[시트: {sheet_titles.get(s_idx, f'시트{s_idx}')}]")
                root_sh = ET.fromstring(zf.read(sf))
                for row_el in root_sh.iter():
                    if not (row_el.tag.endswith("}row") or row_el.tag == "row"):
                        continue
                    row_vals: List[str] = []
                    for c_el in row_el:
                        if not (c_el.tag.endswith("}c") or c_el.tag == "c"):
                            continue
                        c_type = c_el.attrib.get("t", "")
                        val_txt = ""
                        if c_type == "inlineStr":
                            val_txt = "".join(t.text or "" for t in c_el.iter() if (t.tag.endswith("}t") or t.tag == "t"))
                        else:
                            v_el = next((ch for ch in c_el if ch.tag.endswith("}v") or ch.tag == "v"), None)
                            if v_el is not None and v_el.text is not None:
                                raw_v = v_el.text
                                if c_type == "s":
                                    try:
                                        val_txt = shared_strings[int(raw_v)]
                                    except Exception:
                                        val_txt = raw_v
                                else:
                                    val_txt = raw_v
                        if val_txt and str(val_txt).strip():
                            row_vals.append(str(val_txt).strip())
                    if row_vals:
                        line_s = " | ".join(row_vals)
                        out_lines.append(line_s)
                        total_len += len(line_s)
                        if total_len >= max_chars:
                            break
                if total_len >= max_chars:
                    break
            return "\n".join(out_lines)
    except Exception:
        return ""


# ==============================================================================
# 5. 영구 텍스트 인덱스 (마스터 구글 시트 [텍스트인덱스] 압축 탭 영구 저장 엔진)
# ==============================================================================
def _get_or_create_text_index_ws(sh):
    ws_list = api_call_with_retry(sh.worksheets)
    for w in ws_list:
        if w.title.strip() == TAB_TEXT_IDX:
            return w
    ws = api_call_with_retry(sh.add_worksheet, title=TAB_TEXT_IDX, rows=600, cols=len(TEXT_IDX_COLS) + 2)
    safe_ws_update(ws, [TEXT_IDX_COLS])
    return ws


def _pack_pages_to_sheet_row(file_id: str, name: str, folder_path: str, indexed_at: str, pages_text: List[str]) -> List[str]:
    raw = json.dumps(pages_text, ensure_ascii=False).encode("utf-8")
    b64 = base64.b64encode(zlib.compress(raw, level=6)).decode("ascii")
    chunk_sz = 45000
    chunks = [b64[i:i + chunk_sz] for i in range(0, len(b64), chunk_sz)][:6]
    padded = chunks + [""] * max(0, 6 - len(chunks))
    return [file_id, name, folder_path, indexed_at] + padded


def _unpack_sheet_row_to_entry(row: List[str]):
    if len(row) < 5 or not str(row[0]).strip():
        return None, None
    fid = str(row[0]).strip()
    if fid == "파일 ID":
        return None, None
    b64_joined = "".join(str(c).strip() for c in row[4:] if c and str(c).strip())
    if not b64_joined:
        return None, None
    try:
        pages = json.loads(zlib.decompress(base64.b64decode(b64_joined)).decode("utf-8"))
        return fid, {
            "name": str(row[1]) if len(row) > 1 else "",
            "folder_path": str(row[2]) if len(row) > 2 else "",
            "indexed_at": str(row[3]) if len(row) > 3 else "",
            "pages": pages,
        }
    except Exception:
        return None, None


def load_persistent_search_index(force: bool = False) -> Dict[str, Any]:
    now_ts = time.time()
    if not force and _MEM_CACHE["search_index"] is not None and (now_ts - _MEM_CACHE["search_index_ts"] < 900.0):
        return _MEM_CACHE["search_index"]

    docs_map: Dict[str, Any] = {}
    latest_ts_str = ""
    try:
        sh = open_master_spreadsheet()
        ws_ti = _get_or_create_text_index_ws(sh)
        raw_rows = api_call_with_retry(ws_ti.get_all_values)
        for r in raw_rows[1:]:
            fid, entry = _unpack_sheet_row_to_entry(r)
            if fid and entry:
                docs_map[fid] = entry
                if entry.get("indexed_at", "") > latest_ts_str:
                    latest_ts_str = entry["indexed_at"]
    except Exception:
        pass

    idx_result = {"updated_at": latest_ts_str, "docs": docs_map}
    _MEM_CACHE["search_index"] = idx_result
    _MEM_CACHE["search_index_ts"] = now_ts
    return idx_result


def save_persistent_search_index(index_data: Dict[str, Any]):
    index_data["updated_at"] = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    _MEM_CACHE["search_index"] = index_data
    _MEM_CACHE["search_index_ts"] = time.time()


def upsert_single_doc_to_search_index(file_id: str, name: str, folder_path: str, pages_text: List[str]):
    if not pages_text or is_excluded_from_ai_corpus(name):
        return
    ts_str = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    idx_obj = load_persistent_search_index(force=False)
    idx_obj.setdefault("docs", {})[file_id] = {
        "name": name,
        "folder_path": folder_path,
        "pages": pages_text,
        "indexed_at": ts_str,
    }
    idx_obj["updated_at"] = ts_str
    _MEM_CACHE["search_index"] = idx_obj
    _MEM_CACHE["search_index_ts"] = time.time()

    row_to_save = _pack_pages_to_sheet_row(file_id, name, folder_path, ts_str, pages_text)
    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        ws_ti = _get_or_create_text_index_ws(sh)
        api_call_with_retry(ws_ti.append_row, row_to_save, value_input_option="RAW")


# ==============================================================================
# 6. Gemini REST 엔진 (gemini-3.8-flash 기본 · UTF-8 SSE 무결성 · 12시간 캐시)
# ==============================================================================
def _clean_gemini_api_key() -> str:
    raw_k = os.environ.get("GEMINI_API_KEY", "").strip().strip('"').strip("'")
    if "=" in raw_k and not raw_k.startswith("AIza"):
        raw_k = raw_k.split("=", 1)[1].strip().strip('"').strip("'")
    return re.sub(r"\s+", "", raw_k)


def _resolve_gemini_model(api_key: str, preferred_slug: str = "") -> str:
    slug = (preferred_slug or GEMINI_DEFAULT_MODEL or "gemini-3.8-flash").replace("models/", "").strip().lower()
    cached = _MEM_CACHE["resolved_models"].get(slug)
    if cached:
        return cached

    try:
        r = requests.get(f"https://generativelanguage.googleapis.com/v1beta/models?key={api_key}", timeout=10)
        if r.status_code == 200:
            avail = []
            for m in (r.json() or {}).get("models") or []:
                methods = m.get("supportedGenerationMethods") or []
                nm = str(m.get("name") or "").replace("models/", "").strip()
                if nm.startswith(("gemini-1.", "gemini-2.0", "gemini-2.5")):
                    continue
                if "generateContent" in methods and nm.startswith("gemini") and not any(x in nm for x in ("tts", "image", "embedding", "veo", "imagen", "aqa", "cyber")):
                    avail.append(nm)
            if slug in avail:
                _MEM_CACHE["resolved_models"][slug] = slug
                return slug
            for cand in ("gemini-3.8-flash", "gemini-3.7-flash", "gemini-3.5-flash", "gemini-3.5-flash-lite"):
                if cand in avail:
                    _MEM_CACHE["resolved_models"][slug] = cand
                    return cand
            if avail:
                _MEM_CACHE["resolved_models"][slug] = sorted(avail, reverse=True)[0]
                return _MEM_CACHE["resolved_models"][slug]
    except Exception:
        pass
    return "gemini-3.8-flash"


def _upload_temp_file_to_gemini(api_key: str, raw_b: bytes, mime_type: str, display_name: str = "audit_doc") -> Tuple[str, str]:
    start_resp = requests.post(
        f"https://generativelanguage.googleapis.com/upload/v1beta/files?key={api_key}",
        headers={
            "X-Goog-Upload-Protocol": "resumable",
            "X-Goog-Upload-Command": "start",
            "X-Goog-Upload-Header-Content-Length": str(len(raw_b)),
            "X-Goog-Upload-Header-Content-Type": mime_type,
            "Content-Type": "application/json",
        },
        json={"file": {"display_name": display_name[:60]}},
        timeout=15,
    )
    if start_resp.status_code not in (200, 201):
        raise RuntimeError(f"Gemini File API 세션 시작 실패 (HTTP {start_resp.status_code})")
    up_url = (start_resp.headers.get("X-Goog-Upload-URL") or "").strip()
    fin_resp = requests.post(
        up_url,
        headers={"Content-Length": str(len(raw_b)), "X-Goog-Upload-Offset": "0", "X-Goog-Upload-Command": "upload, finalize"},
        data=raw_b,
        timeout=40,
    )
    if fin_resp.status_code not in (200, 201):
        raise RuntimeError(f"Gemini File API 업로드 실패 (HTTP {fin_resp.status_code})")
    f_info = (fin_resp.json() or {}).get("file") or {}
    f_name = str(f_info.get("name") or "").strip()
    f_uri = str(f_info.get("uri") or "").strip()
    state = str(f_info.get("state") or "").upper()
    for _ in range(8):
        if state != "PROCESSING" or not f_name:
            break
        time.sleep(1.5)
        chk = requests.get(f"https://generativelanguage.googleapis.com/v1beta/{f_name}?key={api_key}", timeout=8)
        if chk.status_code == 200:
            cj = chk.json() or {}
            state = str(cj.get("state") or "").upper()
            f_uri = str(cj.get("uri") or f_uri).strip()
    return f_name, f_uri


def _delete_temp_file_from_gemini(api_key: str, g_name: str):
    if not g_name:
        return
    try:
        requests.delete(f"https://generativelanguage.googleapis.com/v1beta/{g_name}?key={api_key}", timeout=6)
    except Exception:
        pass


def gemini_generate_json_or_text(
    parts: List[Dict[str, Any]],
    json_mode: bool = False,
    cached_content_name: str = "",
    temperature: float = 0.1,
    timeout_sec: int = 48,
) -> str:
    api_key = _clean_gemini_api_key()
    if not api_key:
        raise RuntimeError("GEMINI_API_KEY 환경변수가 설정되지 않았습니다.")
    model_slug = _resolve_gemini_model(api_key)
    gen_cfg: Dict[str, Any] = {}
    if not any(model_slug.startswith(p) for p in ("gemini-3.6", "gemini-3.7", "gemini-3.8", "gemini-4")):
        gen_cfg["temperature"] = temperature
    if json_mode:
        gen_cfg["responseMimeType"] = "application/json"

    payload: Dict[str, Any] = {"contents": [{"role": "user", "parts": parts}]}
    if gen_cfg:
        payload["generationConfig"] = gen_cfg
    if cached_content_name:
        payload["cachedContent"] = cached_content_name

    r = requests.post(
        f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:generateContent?key={api_key}",
        json=payload,
        timeout=timeout_sec,
    )
    if r.status_code != 200 and cached_content_name:
        payload.pop("cachedContent", None)
        r = requests.post(
            f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:generateContent?key={api_key}",
            json=payload,
            timeout=timeout_sec,
        )
    r.encoding = "utf-8"
    if r.status_code != 200:
        raise RuntimeError(f"Gemini 호출 실패 (HTTP {r.status_code}): {r.text[:220]}")
    cands = (r.json() or {}).get("candidates") or []
    if not cands:
        return ""
    return "".join(str(p.get("text") or "") for p in (cands[0].get("content", {}).get("parts") or []))


def scan_document_metadata_with_ai(raw_bytes: bytes, mime_type: str, file_name: str, folder_path: str = "") -> Dict[str, str]:
    api_key = _clean_gemini_api_key()
    eff_mime = mime_type or ("application/pdf" if file_name.lower().endswith(".pdf") else "image/jpeg")
    if file_name.lower().endswith((".xlsx", ".xls")) or folder_path.startswith(("기준서", "선행요건", "FSSC22000")):
        dt_t = parse_doc_date_tuple(file_name)
        return {
            "키워드": "매뉴얼",
            "문서_실제제목": file_name,
            "발급일": format_iso_from_tuple(dt_t),
            "만료일": "영구",
            "개정번호": f"Rev.{parse_rev_number(file_name)}" if parse_rev_number(file_name) else "-",
            "분류근거": "사내 기준서/규정 문서 직접 등록",
        }

    temp_gname = ""
    try:
        parts: List[Dict[str, Any]] = [{"text": MASTER_SCAN_PROMPT}]
        if len(raw_bytes) <= 10 * 1024 * 1024:
            parts.append({"inline_data": {"mime_type": eff_mime, "data": base64.b64encode(raw_bytes).decode("ascii")}})
        else:
            temp_gname, g_uri = _upload_temp_file_to_gemini(api_key, raw_bytes, eff_mime, file_name)
            parts.append({"file_data": {"mime_type": eff_mime, "file_uri": g_uri}})

        res_txt = gemini_generate_json_or_text(parts, json_mode=True, temperature=0.05)
        m = re.search(r"\{.*\}", res_txt.strip(), re.DOTALL)
        parsed = json.loads(m.group(0)) if m else {}
    except Exception as exc:
        dt_t = parse_doc_date_tuple(file_name)
        parsed = {
            "키워드": "기타",
            "문서_실제제목": file_name,
            "발급일": format_iso_from_tuple(dt_t),
            "만료일": "확인 필요",
            "개정번호": "-",
            "분류근거": f"자동 판독 보류 ({str(exc)[:80]})",
        }
    finally:
        if temp_gname:
            _delete_temp_file_from_gemini(api_key, temp_gname)

    root_cat = folder_path.split(">")[0].strip() if folder_path else ""
    canon_kw = infer_canonical_keyword({"name": file_name, "folder_path": folder_path, "root_cat": root_cat}, parsed)
    parsed["키워드"] = canon_kw
    return parsed


def get_active_gemini_cache_name() -> str:
    now_ts = time.time()
    if _MEM_CACHE["gemini_cache_name"] and now_ts < _MEM_CACHE["gemini_cache_exp"]:
        return _MEM_CACHE["gemini_cache_name"]
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        rows = rows_to_records(api_call_with_retry(tabs["state"].get_all_values))
        hit = next((r for r in rows if r.get("설정키") == "GEMINI_MASTER_CACHE"), None)
        if hit and hit.get("설정값"):
            val = json.loads(hit["설정값"])
            if float(val.get("exp_ts", 0)) > now_ts:
                _MEM_CACHE["gemini_cache_name"] = val["name"]
                _MEM_CACHE["gemini_cache_exp"] = float(val["exp_ts"])
                return val["name"]
    except Exception:
        pass
    return ""


# ==============================================================================
# 7. 통합 본문 검색 · 법정 기한 대시보드 계산(실물 기반) · 전 유형 RAG 검색 엔진
# ==============================================================================
EXTRA_AUDIT_SYNONYM_GROUPS: List[List[str]] = [
    ["보존연한", "보존년한", "보관연한", "보관년한", "보존기간", "보관기간"],
    ["문서관리번호", "문서번호", "표준번호", "양식번호", "문서관리"],
]


def expand_related_title_terms(keyword: str) -> List[str]:
    kw_comp = keyword.replace(" ", "").lower()
    tokens = [t.lower() for t in re.split(r"\s+", keyword) if len(t) >= 2]
    related = set()
    for grp in list(DEEP_SEARCH_SYNONYM_GROUPS) + EXTRA_AUDIT_SYNONYM_GROUPS:
        grp_low = [g.lower() for g in grp]
        if any(g in kw_comp or kw_comp in g for g in grp_low) or any(tk in g for tk in tokens for g in grp_low):
            for g in grp_low:
                if g != kw_comp:
                    related.add(g)
    return list(related)


def _escape_with_korean_variants(token: str) -> str:
    t_clean = re.sub(r"[\sㆍ·•._\-,/]+", "", str(token or "").strip())
    if len(t_clean) >= 2:
        sep = r"[\sㆍ·•.,/\-]*"
        chars_pat = sep.join(re.escape(ch) for ch in t_clean)
        chars_pat = chars_pat.replace(f"연{sep}한", f"[연년]{sep}한").replace(f"년{sep}한", f"[연년]{sep}한")
        return chars_pat
    esc_tk = re.escape(token)
    return esc_tk.replace("연한", "[연년]한").replace("년한", "[연년]한")


def search_pages_in_index_entry(pages: List[str], keyword: str) -> Tuple[List[int], str]:
    if not pages or not keyword:
        return [], ""
    tokens = [t for t in re.split(r"\s+", keyword.strip()) if t]
    if not tokens:
        return [], ""
    compact_pat = re.compile(r"\s*".join([_escape_with_korean_variants(t) for t in tokens]), re.IGNORECASE)
    prox_pat = re.compile(_escape_with_korean_variants(tokens[0]) + r".{0,35}" + _escape_with_korean_variants(tokens[1]), re.IGNORECASE) if len(tokens) >= 2 else None

    matched_pages: List[int] = []
    snippets: List[str] = []
    for idx, text in enumerate(pages):
        if not text:
            continue
        m = compact_pat.search(text)
        if not m and prox_pat:
            m = prox_pat.search(text)
        if m:
            matched_pages.append(idx + 1)
            if len(snippets) < 3:
                s_i = max(0, m.start() - 55)
                e_i = min(len(text), m.end() + 100)
                snippets.append(f"[p.{idx + 1}] ...{text[s_i:e_i]}...")
    return matched_pages, " / ".join(snippets)


ALERT_TARGET_EMAIL = "rhkrwjdgur@yonseidairy.com"


def classify_deadline_major_group(code: str) -> str:
    """법정 기한 대시보드 4대 대분류: cert(인증서) / edu(교육·보건증) / insp(정기검사·사후관리) / lic(인허가·시설)"""
    c = str(code or "").strip()
    if c.startswith(("HACCP_", "FDA_")) or c in ("CHINA_HACCP", "FSSC22000", "K-MILK", "무항생제", "유기가공식품"):
        return "cert"
    if c.startswith(("법정위생교육_", "HACCP정기교육", "HACCP팀장", "보건증_")):
        return "edu"
    if c.startswith(("수질검사_", "방충방서_")) or c in ("저수조청소", "책임보험", "모의회수"):
        return "insp"
    return "lic"


def classify_exclusive_deadline_bucket(status_code: str, d_num: int) -> str:
    """30일(0~30) / 31~90일 / 91~180일 구간이 절대 중복 집계되지 않도록 상호 배타적 버킷 부여"""
    if status_code in ("EXPIRED", "MISSING", "CHECK"):
        return "expired_missing"
    if status_code == "PERMANENT":
        return "permanent"
    if 0 <= d_num <= 30:
        return "within_30"
    if 31 <= d_num <= 90:
        return "within_90"
    if 91 <= d_num <= 180:
        return "within_180"
    return "valid_over_180"


def build_legal_deadline_dashboard() -> Dict[str, Any]:
    all_files, _, _ = load_entire_drive_workspace(force=False)
    today = now_kst().date()
    latest_dash: Dict[str, Dict[str, Any]] = {}

    for f in all_files:
        fn = f.get("name", "")
        fp = f.get("folder_path", "")
        kw = str(f.get("kw", "")).strip()
        if not kw or kw in ("PASS", "기타", "매뉴얼", "일반수료증", "방역업체증빙") or is_blacklisted(fn):
            continue
        if kw == "사업자등록" and "생활건강" in fn.replace(" ", "") and any(x.get("kw") == "사업자등록" and "연세유업" in x.get("name", "").replace(" ", "") for x in all_files):
            continue
        if kw.startswith("HACCP_") and ("영문" in fn or "영문인증서" in fp):
            continue

        dt_t = parse_doc_date_tuple(fn, f.get("issue_date", ""), f.get("modifiedTime") or f.get("createdTime", ""))
        score_t = (dt_t[0], dt_t[1], dt_t[2], str(f.get("modifiedTime", "")))

        exp_str = f.get("expire_date", "")
        if not exp_str:
            m_rng = re.search(r"(?:20)?[12]\d[.\-/]?\d{1,2}[.\-/]?\d{1,2}\s*[~\-]\s*(?:20)?([23]\d)[.\-/]?(\d{2})[.\-/]?(\d{2})", fn.replace(" ", ""))
            if m_rng:
                exp_str = f"20{m_rng.group(1)}-{m_rng.group(2)}-{m_rng.group(3)}"
            elif kw.startswith("가설건축물_"):
                m_exp8 = re.search(r"(20[23]\d)(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])", fn.replace(" ", ""))
                exp_str = f"{m_exp8.group(1)}-{m_exp8.group(2)}-{m_exp8.group(3)}" if m_exp8 else "영구"

        disp_title = f.get("rtitle") or fn
        iss_for_dash = f.get("issue_date") or format_iso_from_tuple(dt_t)
        if kw.startswith(("법정위생교육_", "HACCP정기교육", "HACCP팀장")):
            _, edu_disp, _ = normalize_education_key(fn, f.get("rtitle", ""), f.get("reason", ""))
            if edu_disp:
                disp_title = edu_disp
        elif kw.startswith("가설건축물_"):
            dong_lbl = kw.split("_", 1)[1]
            disp_title = f"가설건축물 축조·연장 증빙 ({dong_lbl})"
            if not f.get("issue_date") or f.get("issue_date") == exp_str or iss_for_dash == exp_str:
                iss_for_dash = "-"

        entry = {
            "키워드": kw,
            "파일명": fn,
            "문서_실제제목": disp_title,
            "발급일": iss_for_dash,
            "만료일": exp_str,
            "파일 ID": f["id"],
            "뷰어 링크": f["webViewLink"],
            "_disp_title": disp_title,
            "_dt_tuple": dt_t,
        }
        if kw not in latest_dash or score_t >= latest_dash[kw]["score"]:
            latest_dash[kw] = {"entry": entry, "score": score_t}

    db_dict = {k: v["entry"] for k, v in latest_dash.items()}

    def _calc_status(doc: Dict[str, Any], cyc_m: int, is_edu: bool = False):
        iss_raw = str(doc.get("발급일", "")).strip()
        exp_raw = str(doc.get("만료일", "")).strip()
        dt_t = doc.get("_dt_tuple") or parse_doc_date_tuple(doc.get("파일명", ""), iss_raw)
        iss_clean = iss_raw if (iss_raw == "-" or re.match(r"^\d{4}-\d{2}-\d{2}$", iss_raw)) else format_iso_from_tuple(dt_t)

        if int(cyc_m) == 0 or exp_raw == "영구":
            return iss_clean, "영구", "-", "PERMANENT", "✅ 영구보존 (갱신불필요)", 99999

        exp_dt: Optional[datetime.date] = None
        if exp_raw and exp_raw not in ("미상", "일자 미기재", "없음", "해당없음", "-", "확인 필요"):
            m_d = re.search(r"(20\d\d)[.\-/](\d{1,2})[.\-/](\d{1,2})", exp_raw)
            if m_d:
                try:
                    exp_dt = datetime.date(int(m_d.group(1)), int(m_d.group(2)), int(m_d.group(3)))
                except Exception:
                    exp_dt = None

        if is_edu and dt_t[0] > 1900:
            yr_end = datetime.date(dt_t[0] + 1, 12, 31)
            if exp_dt is None or yr_end > exp_dt:
                exp_dt = yr_end
        elif exp_dt is None and dt_t[0] > 1900 and int(cyc_m) > 0:
            exp_dt = add_months_minus_one_day(datetime.date(dt_t[0], dt_t[1], dt_t[2]), int(cyc_m))

        if exp_dt is None:
            return iss_clean, "확인 필요", "-", "CHECK", "⚠️ 일자 확인 필요", -50000

        d_day = (exp_dt - today).days
        if d_day < 0:
            return iss_clean, exp_dt.strftime("%Y-%m-%d"), f"D+{abs(d_day)}", "EXPIRED", "🚨 기한 경과 (갱신 요망)", d_day
        if d_day <= 30:
            return iss_clean, exp_dt.strftime("%Y-%m-%d"), f"D-{d_day}", "SOON_30", "🔴 30일 이내 임박", d_day
        if d_day <= 90:
            return iss_clean, exp_dt.strftime("%Y-%m-%d"), f"D-{d_day}", "SOON_90", "🟠 31~90일 도래", d_day
        if d_day <= 180:
            return iss_clean, exp_dt.strftime("%Y-%m-%d"), f"D-{d_day}", "SOON_180", "🟡 91~180일 도래", d_day
        return iss_clean, exp_dt.strftime("%Y-%m-%d"), f"D-{d_day}", "VALID", "🟢 적격 (유효)", d_day

    rows_out: List[Dict[str, Any]] = []
    processed = set()

    def _append_row(code_k: str, label_s: str, cyc_i: int, fn_s: str, fid_s: str, iss_s: str, exp_s: str, dd_s: str, st_c: str, st_t: str, v_url: str, d_n: int):
        m_grp = classify_deadline_major_group(code_k)
        bkt = classify_exclusive_deadline_bucket(st_c, d_n)
        if st_c == "EXPIRED":
            sort_rank = (0, d_n)
        elif st_c == "MISSING":
            sort_rank = (1, 0)
        elif st_c == "CHECK":
            sort_rank = (2, 0)
        elif 0 <= d_n < 90000:
            sort_rank = (3, d_n)
        elif exp_s == "월간점검":
            sort_rank = (4, 0)
        else:
            sort_rank = (5, 0)

        rows_out.append({
            "code": code_k,
            "major_group": m_grp,
            "bucket": bkt,
            "is_health_card": code_k.startswith("보건증_"),
            "label": label_s,
            "cycle": cyc_i,
            "file_name": fn_s,
            "file_id": fid_s,
            "issue_date": iss_s,
            "expire_date": exp_s,
            "d_day": dd_s,
            "status_code": st_c,
            "status_text": st_t,
            "view_url": v_url,
            "d_num": d_n,
            "_sort_rank": sort_rank,
        })

    for key, meta in MASTER_DOC_REQUIREMENTS.items():
        processed.add(key)
        cyc = int(meta["주기"])
        gw_form = meta.get("gw", "")
        if gw_form and key not in db_dict:
            gw_st = "title" if gw_form in ("방역", "위생교육", "모의회수") else "formName"
            gw_link = f"https://gw.yonseidairy.com/app/approval/doclist/viewer/all?searchtype={gw_st}&keyword={urllib.parse.quote(gw_form)}"
            _append_row(
                key, meta["표시명"], cyc, f"[그룹웨어 전자결재] {gw_form}", "",
                "상시결재", "월간점검", "-", "VALID", "🟢 적격 (그룹웨어 관리)", gw_link, 95000,
            )
            continue

        if key in db_dict:
            doc = db_dict[key]
            iss_c, exp_c, d_s, st_c, st_t, d_n = _calc_status(doc, cyc, False)
            _append_row(
                key, meta["표시명"], cyc, doc.get("파일명") or doc.get("문서_실제제목", ""), doc.get("파일 ID", ""),
                iss_c, exp_c, d_s, st_c, st_t, doc.get("뷰어 링크", ""), d_n,
            )
        else:
            _append_row(
                key, meta["표시명"], cyc, "-", "", "-", "-", "-",
                "MISSING", "🚨 미비 (문서 미등록)", "", -99999,
            )

    allowed_dyn = ("가설건축물_", "보건증_", "법정위생교육_", "HACCP정기교육", "HACCP팀장및경영자교육")
    for key, doc in sorted(db_dict.items()):
        if key not in processed and key.startswith(allowed_dyn):
            is_edu = key.startswith("법정위생교육_") or key == "HACCP정기교육"
            cyc = 0 if key == "HACCP팀장및경영자교육" else 12
            if key.startswith("가설건축물_"):
                cyc = 36 if str(doc.get("만료일", "")) not in ("", "영구", "미상") else 0
            iss_c, exp_c, d_s, st_c, st_t, d_n = _calc_status(doc, cyc, is_edu)
            _append_row(
                key, doc.get("_disp_title") or doc.get("문서_실제제목", key), cyc,
                doc.get("파일명", ""), doc.get("파일 ID", ""),
                iss_c, exp_c, d_s, st_c, st_t, doc.get("뷰어 링크", ""), d_n,
            )

    rows_out.sort(key=lambda r: (r["_sort_rank"][0], r["_sort_rank"][1], r["label"]))
    for r in rows_out:
        r.pop("_sort_rank", None)

    summary = {
        "total": len(rows_out),
        "expired_missing": sum(1 for r in rows_out if r["bucket"] == "expired_missing"),
        "within_30": sum(1 for r in rows_out if r["bucket"] == "within_30"),
        "within_90": sum(1 for r in rows_out if r["bucket"] == "within_90"),
        "within_180": sum(1 for r in rows_out if r["bucket"] == "within_180"),
        "valid_perm": sum(1 for r in rows_out if r["bucket"] in ("valid_over_180", "permanent")),
    }
    group_stats: Dict[str, Dict[str, int]] = {}
    for gk in ("all", "cert", "edu", "insp", "lic"):
        sub_r = rows_out if gk == "all" else [r for r in rows_out if r["major_group"] == gk]
        group_stats[gk] = {
            "total": len(sub_r),
            "urgent": sum(1 for r in sub_r if r["bucket"] in ("expired_missing", "within_30")),
            "soon": sum(1 for r in sub_r if r["bucket"] in ("within_90", "within_180")),
        }

    return {"summary": summary, "group_stats": group_stats, "items": rows_out}


def dispatch_deadline_stage_email_alerts(force_test: bool = False) -> Dict[str, Any]:
    """
    180일(91~180) / 90일(31~90) / 30일(0~30) 도래 구간 진입 시에만 rhkrwjdgur@yonseidairy.com 으로 단계별 딱 1회 메일 발송
    (경과 건은 발송 제외, 마스터 시트 [시스템캐시] DEADLINE_EMAIL_SENT_LOG 에 발송 이력 영구 기록)
    """
    webhook_url = os.environ.get("ALERT_WEBHOOK_URL", "").strip()
    webhook_secret = os.environ.get("ALERT_WEBHOOK_SECRET", "").strip()
    dash = build_legal_deadline_dashboard()
    items = dash.get("items") or []

    sent_state = _get_sys_state_value("DEADLINE_EMAIL_SENT_LOG") or {"records": {}, "last_sent_at": ""}
    sent_records: Dict[str, List[int]] = sent_state.get("records") or {}

    stage_map = {"within_30": 30, "within_90": 90, "within_180": 180}
    group_kr = {"cert": "🥇 인증서", "edu": "🎓 교육·보건증", "insp": "💧 정기검사·사후관리", "lic": "🏢 인허가·시설"}

    to_notify: List[Dict[str, Any]] = []
    for r in items:
        bkt = r.get("bucket", "")
        if bkt not in stage_map:
            continue
        stage_num = stage_map[bkt]
        rec_key = f"{r['code']}::{r.get('expire_date', '')}"
        already_stages = sent_records.get(rec_key) or []
        if force_test or (stage_num not in already_stages):
            to_notify.append({**r, "stage_num": stage_num, "rec_key": rec_key, "group_label": group_kr.get(r["major_group"], "기타")})

    if not to_notify:
        return {
            "ok": True,
            "sent": False,
            "count": 0,
            "webhook_configured": bool(webhook_url),
            "message": "현재 새로 진입한 180 / 90 / 30일 도래 알림 대상이 없습니다.",
        }

    if not webhook_url:
        return {
            "ok": True,
            "sent": False,
            "count": len(to_notify),
            "webhook_configured": False,
            "message": f"현재 180/90/30일 도래 대상 {len(to_notify)}건이 확인되었습니다. 마스터 시트 Apps Script 웹앱 주소를 Vercel 환경변수 ALERT_WEBHOOK_URL 에 등록하면 {ALERT_TARGET_EMAIL} 으로 자동 발송됩니다.",
        }

    to_notify.sort(key=lambda x: (x["stage_num"], x["d_num"]))
    today_str = now_kst().strftime("%Y-%m-%d")
    subject = f"[연세유업 아산공장] 법정 서류·인증 갱신 도래 알림 ({len(to_notify)}건 — 30/90/180일 점검)"

    tr_html = "".join([
        f"<tr>"
        f"<td style='padding:8px 10px;border:1px solid #CBD5E1;font-weight:bold;color:#002659;'>{x['stage_num']}일 도래 ({x['d_day']})</td>"
        f"<td style='padding:8px 10px;border:1px solid #CBD5E1;'>{x['group_label']}</td>"
        f"<td style='padding:8px 10px;border:1px solid #CBD5E1;font-weight:bold;'>{x['label']}</td>"
        f"<td style='padding:8px 10px;border:1px solid #CBD5E1;'>{x['file_name']}</td>"
        f"<td style='padding:8px 10px;border:1px solid #CBD5E1;color:#B91C1C;font-weight:bold;'>{x['expire_date']}</td>"
        f"</tr>"
        for x in to_notify
    ])
    html_body = (
        f"<div style='font-family:Malgun Gothic,sans-serif;font-size:13.5px;color:#0F172A;line-height:1.6;'>"
        f"<h3 style='color:#002659;margin-bottom:6px;'>🛡️ 연세유업 아산공장 식품안전 · HACCP 법정 기한 도래 알림 ({today_str})</h3>"
        f"<p style='margin-top:0;color:#334155;'>만료 <b>180일 / 90일 / 30일</b> 구간에 진입한 서류 현황입니다. 갱신 일정 및 성적서 등록을 확인해 주십시오.</p>"
        f"<table style='border-collapse:collapse;width:100%;max-width:860px;font-size:12.8px;'>"
        f"<thead><tr style='background:#002659;color:#FFFFFF;'>"
        f"<th style='padding:8px 10px;border:1px solid #002659;text-align:left;'>알림단계 (D-Day)</th>"
        f"<th style='padding:8px 10px;border:1px solid #002659;text-align:left;'>대분류</th>"
        f"<th style='padding:8px 10px;border:1px solid #002659;text-align:left;'>관리 항목명</th>"
        f"<th style='padding:8px 10px;border:1px solid #002659;text-align:left;'>현재 등록 파일명</th>"
        f"<th style='padding:8px 10px;border:1px solid #002659;text-align:left;'>유효만료일</th>"
        f"</tr></thead><tbody>{tr_html}</tbody></table></div>"
    )
    plain_body = "\n".join([f"[{x['stage_num']}일 도래 | {x['d_day']}] ({x['group_label']}) {x['label']} - 만료일: {x['expire_date']}" for x in to_notify])

    resp = requests.post(
        webhook_url,
        json={
            "to": ALERT_TARGET_EMAIL,
            "subject": subject,
            "html_body": html_body,
            "plain_body": plain_body,
            "secret": webhook_secret,
        },
        allow_redirects=True,
        timeout=25,
    )
    if resp.status_code not in (200, 201, 302):
        raise RuntimeError(f"알림 웹훅 호출 실패 (HTTP {resp.status_code}): {resp.text[:180]}")
    try:
        rj = resp.json()
        if isinstance(rj, dict) and rj.get("ok") is False:
            raise RuntimeError(f"Apps Script 발송 오류: {rj.get('error', '알 수 없는 오류')}")
    except ValueError:
        pass

    if not force_test:
        for x in to_notify:
            rk = x["rec_key"]
            cur_l = list(sent_records.get(rk) or [])
            if x["stage_num"] not in cur_l:
                cur_l.append(x["stage_num"])
            sent_records[rk] = cur_l
        sent_state = {"records": sent_records, "last_sent_at": now_kst().strftime("%Y-%m-%d %H:%M:%S"), "last_count": len(to_notify)}
        _upsert_sys_state_value("DEADLINE_EMAIL_SENT_LOG", sent_state)

    return {
        "ok": True,
        "sent": True,
        "to": ALERT_TARGET_EMAIL,
        "count": len(to_notify),
        "webhook_configured": True,
        "message": f"{ALERT_TARGET_EMAIL} 으로 도래 알림 {len(to_notify)}건 발송이 완료되었습니다.",
    }


def _derive_doc_group_info(doc_item: Dict[str, Any]) -> Tuple[str, str]:
    fp = str(doc_item.get("folder_path", "")).strip()
    nm = str(doc_item.get("name", "")).strip()
    parts = [p.strip() for p in fp.split(">") if p.strip()]
    root_cat = parts[0] if parts else "기타"
    if root_cat == "기준서":
        if len(parts) >= 2:
            return ("유형별 HACCP 기준서", parts[1])
        clean_nm = re.sub(r"^\d+\.\s*\([^)]*\)\s*|\([^)]*\)|\.pdf$", "", nm, flags=re.IGNORECASE).strip()
        return ("유형별 HACCP 기준서", clean_nm.split("_")[0].replace("HACCP", "").replace("기준서", "").strip() or nm)
    if root_cat == "선행요건":
        clean_prp = re.sub(r"^\d+\.\s*\([^)]*\)\s*|\.pdf$", "", nm, flags=re.IGNORECASE).split("_")[0].split("-")[0].strip()
        return ("선행요건 관리기준서", clean_prp or nm)
    if root_cat == "FSSC22000":
        m_code = re.search(r"(YS-[가-힣A-Za-z]+-[MPI]-\d+)", nm, re.IGNORECASE)
        return ("FSSC 22000 전사 규정", m_code.group(1).upper() if m_code else re.sub(r"_rev.*|\.pdf$", "", nm, flags=re.IGNORECASE).strip())
    if root_cat == "인증서":
        return ("국내외 인증서", re.sub(r"\.pdf$", "", nm, flags=re.IGNORECASE))
    return (root_cat, re.sub(r"\.pdf$", "", nm, flags=re.IGNORECASE))


def _extract_korean_stems(tokens: List[str]) -> List[str]:
    suffixes = ("에서는", "에서", "으로", "로써", "로서", "에게", "부터", "까지", "이랑", "하고", "인지", "인가", "인데", "에도", "에는", "은", "는", "이", "가", "을", "를", "의", "에", "로", "와", "과", "도", "만")
    out = []
    for tk in tokens:
        cleaned = tk
        for sf in suffixes:
            if len(cleaned) > len(sf) + 1 and cleaned.endswith(sf):
                cleaned = cleaned[:-len(sf)]
                break
        if len(cleaned) >= 2 and cleaned not in out:
            out.append(cleaned)
    return out


def universal_rag_search_from_index(user_q: str, history_context: str = "", max_excerpts: int = 30) -> Tuple[str, str, List[Dict[str, Any]], Dict[str, Dict[str, Any]]]:
    """영구 텍스트 인덱스에서 최신 현행본만 대상으로 고속 전수 탐색 (제품설명서·원재료위해요소분석 원천 제외)"""
    all_files, _, _ = load_entire_drive_workspace(force=False)
    target_pool = [
        f for f in all_files
        if any(str(f.get("folder_path", "")).startswith(k) for k in ("FSSC22000", "선행요건", "기준서", "인증서", "인허가 서류", "수질검사", "물탱크청소", "모의회수"))
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_ai_corpus(f.get("name", ""))
    ]
    latest_only_docs = select_active_and_upcoming_docs(target_pool, infer_general_doc_slot)
    file_by_name_map = {d["name"]: d for d in latest_only_docs}
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    stop_words = {
        "현재", "현행", "우리", "회사", "공장", "아산공장", "연세유업", "내용", "있는지", "있나요", "있어", "없어",
        "알려줘", "설명", "검토", "확인", "대해", "관련", "어떻게", "무엇", "뭐야", "따로", "정리", "정리한게",
        "해당", "기준", "기준서", "선행요건", "규정", "절차", "여부", "얼마", "언제", "어디", "모두", "전체",
        "거기", "그럼", "해서", "하려고", "하는데", "받아야", "부여해서", "부여", "관리", "하나", "되나", "할까", "haccp", "fssc"
    }
    combined_q = f"{user_q} {history_context}".strip() if len(user_q.strip()) < 14 else user_q
    raw_tokens = [t.strip("?.!,\"'()[]") for t in re.split(r"[\s,./()·~\-]+", combined_q) if len(t.strip("?.!,\"'()[]")) >= 2]
    stemmed = _extract_korean_stems(raw_tokens)
    base_core = [t for t in stemmed if t.lower() not in stop_words] or stemmed[:4] or raw_tokens[:4]

    compound_parts = ("문서관리", "문서번호", "관리번호", "양식번호", "표준번호", "보존연한", "보존년한", "과산화수소", "금속검출", "미생물", "살균", "멸균", "여과", "냉각", "배양", "온도", "시간", "농도", "주기", "문서", "번호", "조도", "용수", "저수조", "알러겐", "회수")
    core_kws: List[str] = []
    for tk in base_core:
        if tk not in core_kws:
            core_kws.append(tk)
        if len(tk) >= 4:
            for cp in compound_parts:
                if cp in tk and cp != tk and cp not in core_kws and cp not in stop_words:
                    core_kws.append(cp)
            if "문서" in tk and "번호" in tk:
                for extra_no in ("문서번호", "표준번호", "양식번호"):
                    if extra_no not in core_kws:
                        core_kws.append(extra_no)

    expanded_kws = list(dict.fromkeys(core_kws))
    for kw in core_kws:
        for syn in expand_related_title_terms(kw):
            if syn not in expanded_kws:
                expanded_kws.append(syn)

    q_nospace = combined_q.replace(" ", "").lower()
    known_haccp_groups = set()
    for d in latest_only_docs:
        st_t, g_nm = _derive_doc_group_info(d)
        if st_t == "유형별 HACCP 기준서" and len(g_nm) >= 2:
            known_haccp_groups.add(g_nm)

    explicitly_named_groups = set()
    q_rem_grp = q_nospace
    if "가공두유" in q_rem_grp and "두유" in known_haccp_groups:
        explicitly_named_groups.add("두유")
        q_rem_grp = q_rem_grp.replace("가공두유", " ")
    for g in sorted(known_haccp_groups, key=lambda s: len(s.replace(" ", "")), reverse=True):
        g_clean = g.replace(" ", "").lower()
        if g_clean and g_clean in q_rem_grp:
            explicitly_named_groups.add(g)
            q_rem_grp = q_rem_grp.replace(g_clean, " ")

    unindexed_candidates = []
    for d in latest_only_docs:
        m_low = str(d.get("mimeType", "")).lower()
        fn_low = d["name"].lower()
        is_idx_fmt = ("pdf" in m_low or fn_low.endswith(".pdf") or fn_low.endswith(".xlsx") or "spreadsheet" in m_low)
        if d["id"] not in idx_store and is_idx_fmt and int(d.get("size", 0)) < 15 * 1024 * 1024:
            nm_low = fn_low.replace(" ", "")
            t_sc = sum(10 for k in core_kws if k.lower() in nm_low) + sum(3 for k in expanded_kws if k.lower() in nm_low)
            if t_sc > 0:
                unindexed_candidates.append((t_sc, d))
    unindexed_candidates.sort(key=lambda x: x[0], reverse=True)
    for _, d_cand in unindexed_candidates[:4]:
        raw_b, _ = download_drive_file_bytes(d_cand["id"])
        if raw_b:
            p_txts = (
                extract_xlsx_sheets_as_pages(raw_b)
                if d_cand["name"].lower().endswith(".xlsx")
                else extract_pdf_pages_text_from_bytes(raw_b)
            )
            if p_txts:
                upsert_single_doc_to_search_index(d_cand["id"], d_cand["name"], d_cand.get("folder_path", ""), p_txts)
                idx_store[d_cand["id"]] = {"name": d_cand["name"], "folder_path": d_cand.get("folder_path", ""), "pages": p_txts}

    doc_best_hits = []
    group_coverage: Dict[str, Dict[str, Any]] = {}

    for d in latest_only_docs:
        sys_type, grp_name = _derive_doc_group_info(d)
        if explicitly_named_groups and sys_type == "유형별 HACCP 기준서" and grp_name not in explicitly_named_groups:
            continue

        entry = idx_store.get(d["id"])
        pages_txt = entry.get("pages", []) if entry else []
        if not pages_txt:
            continue

        nm_low = d["name"].replace(" ", "").lower()
        title_bonus = sum(14 for k in core_kws if k.lower() in nm_low) + sum(4 for k in expanded_kws if k.lower() in nm_low)
        total_p = len(pages_txt)

        scored_pages = []
        for p_idx, p_txt in enumerate(pages_txt):
            if not p_txt:
                continue
            p_low = p_txt.lower()
            p_nospace = p_low.replace(" ", "")
            core_hits = [k for k in core_kws if k.lower() in p_low or k.lower() in p_nospace]
            exp_hits = [k for k in expanded_kws[:16] if k.lower() in p_low or k.lower() in p_nospace]
            if not core_hits and not exp_hits:
                continue

            is_toc = ("목 차" in p_txt or "목차" in p_txt) and (p_txt.count("·") >= 10 or p_txt.count("..") >= 5)
            if is_toc and total_p > 2:
                continue

            is_rev_only = (len(exp_hits) == 1 and "개정이력" in p_nospace and total_p > 2)
            p_score = len(set(core_hits)) * 18 + len(set(exp_hits)) * 6 + title_bonus
            if re.search(r"\b\d+\.\d+", p_txt):
                p_score += 5
            if is_rev_only:
                p_score -= 15

            if p_score > 0:
                anchor = core_hits[0] if core_hits else exp_hits[0]
                m_pos = max(0, p_low.find(anchor.lower()))
                scored_pages.append({
                    "p_score": p_score,
                    "page": p_idx + 1,
                    "text": p_txt,
                    "pos": m_pos,
                    "anchor": anchor,
                })

        if not scored_pages:
            continue
        scored_pages.sort(key=lambda x: (x["p_score"], x["page"]), reverse=True)
        best_p = scored_pages[0]
        doc_best_hits.append({
            "doc": d,
            "sys_type": sys_type,
            "grp_name": grp_name,
            "top_score": best_p["p_score"],
            "title_bonus": title_bonus,
            "pages": scored_pages,
        })

        min_grp_threshold = 28 if explicitly_named_groups else 18
        if best_p["p_score"] >= min_grp_threshold:
            prev_g = group_coverage.setdefault(sys_type, {}).get(grp_name)
            if prev_g is None or best_p["p_score"] > prev_g["score"]:
                s_i = max(0, best_p["pos"] - 80)
                e_i = min(len(best_p["text"]), best_p["pos"] + 180)
                group_coverage[sys_type][grp_name] = {
                    "score": best_p["p_score"],
                    "doc": d,
                    "sys_type": sys_type,
                    "grp_name": grp_name,
                    "page": best_p["page"],
                    "anchor": best_p["anchor"],
                    "preview": best_p["text"][s_i:e_i],
                }

    doc_best_hits.sort(key=lambda x: x["top_score"], reverse=True)

    excerpts: List[str] = []
    used_dp = set()
    for item in doc_best_hits[:20]:
        d = item["doc"]
        per_limit = 5 if item["title_bonus"] >= 14 else 2
        for pg in sorted(item["pages"][:per_limit], key=lambda x: x["page"]):
            if len(excerpts) >= max_excerpts:
                break
            dp_k = (d["id"], pg["page"])
            if dp_k in used_dp:
                continue
            used_dp.add(dp_k)
            full_p_txt = pg["text"]
            if len(full_p_txt) <= 2400:
                page_slice = full_p_txt
            else:
                s_p = max(0, pg["pos"] - 600)
                e_p = min(len(full_p_txt), s_p + 2400)
                page_slice = full_p_txt[s_p:e_p]
            eff_tag = f" | ⚠️시행예정일:{d['effective_date_iso']}(오늘 기준 미시행)" if d.get("is_future_effective") else " | 효력:현행시행중"
            excerpts.append(
                f"- [체계: {item['sys_type']} ({item['grp_name']}) | 파일명: {d['name']}{eff_tag} | p.{pg['page']}] {page_slice}"
            )

    coverage_lines: List[str] = []
    related_group_docs: List[Dict[str, Any]] = []
    for sys_t in ("FSSC 22000 전사 규정", "유형별 HACCP 기준서", "선행요건 관리기준서", "국내외 인증서"):
        if sys_t not in group_coverage:
            continue
        if explicitly_named_groups and sys_t in ("FSSC 22000 전사 규정", "선행요건 관리기준서"):
            continue
        g_map = group_coverage[sys_t]
        sorted_g = sorted(g_map.values(), key=lambda x: x["score"], reverse=True)[:12]
        g_names = [x["grp_name"] for x in sorted_g]
        if sys_t == "유형별 HACCP 기준서" and not explicitly_named_groups:
            coverage_lines.append(
                f"• {sys_t}: 사내 보유 총 {len(known_haccp_groups)}개 유형 중 {len(g_names)}개 유형({', '.join(g_names)}) 최신 현행본에서 관련 조항 직접 검출됨"
            )
        else:
            coverage_lines.append(
                f"• {sys_t}: 총 {len(g_names)}개 문서 그룹({', '.join(g_names)}) 최신 현행본에서 관련 조항 직접 검출됨"
            )
        for inf in sorted_g:
            g_nm = inf["grp_name"]
            coverage_lines.append(f"  - [{g_nm}] {inf['doc']['name']} (p.{inf['page']}) ➔ {inf['preview']}")
            related_group_docs.append({
                "sys_type": sys_t,
                "group_name": g_nm,
                "file_id": inf["doc"]["id"],
                "file_name": inf["doc"]["name"],
                "view_url": inf["doc"]["webViewLink"],
                "mime_type": inf["doc"].get("mimeType", "application/pdf"),
                "page": inf["page"],
                "highlight_kw": inf["anchor"],
                "reason": f"[{sys_t} — {g_nm}] 동일 주제 조항 수록 페이지 (p.{inf['page']})",
                "history_versions": inf["doc"].get("history_versions", []),
            })

    return "\n".join(excerpts), "\n".join(coverage_lines), related_group_docs, file_by_name_map


def _parse_citations_from_full_text(full_acc: str) -> Tuple[str, List[Dict[str, Any]]]:
    m_cit = re.search(
        r"<\s*CITATIONS\s*>\s*(?:```(?:json)?\s*)?(\[.*?\])\s*(?:```\s*)?(?:<\s*/\s*CITATIONS\s*>|$)",
        full_acc,
        re.IGNORECASE | re.DOTALL,
    )
    if m_cit:
        clean_body = full_acc[:m_cit.start()].strip()
        try:
            return clean_body, json.loads(m_cit.group(1))
        except Exception:
            return clean_body, []

    m_raw_arr = re.search(
        r"(?:```(?:json)?\s*)?(\[\s*\{\s*\"번호\"\s*:.*?\}\s*\])\s*(?:```\s*)?$",
        full_acc,
        re.DOTALL,
    )
    if m_raw_arr:
        clean_body = full_acc[:m_raw_arr.start()].strip()
        try:
            return clean_body, json.loads(m_raw_arr.group(1))
        except Exception:
            return clean_body, []

    clean_body = re.split(r"<\s*CITATIONS\s*>", full_acc, flags=re.IGNORECASE)[0].strip()
    return clean_body, []


def resolve_citation_item_to_doc(cit: Dict[str, Any], latest_pool: List[Dict[str, Any]]) -> Dict[str, Any]:
    doc_title = str(cit.get("문서명", "")).strip()
    quote_kw = str(cit.get("핵심구절", "")).strip()
    reason_txt = str(cit.get("도출사유", "")).strip()
    try:
        cited_page = max(1, int(re.sub(r"[^0-9]", "", str(cit.get("페이지", 1))) or 1))
    except Exception:
        cited_page = 1

    target_clean = _clean_match_str(re.sub(r"\.pdf$", "", doc_title, flags=re.IGNORECASE))
    m_ys = re.search(r"(ys-[가-힣a-z]+-[mpi]-\d+)", doc_title.replace(" ", ""), re.IGNORECASE)
    ys_code = _clean_match_str(m_ys.group(1)) if m_ys else ""
    tokens = [t.lower() for t in re.split(r"[\s_(),/\-]+", re.sub(r"\.pdf$", "", doc_title, flags=re.IGNORECASE)) if len(t) >= 2]

    scored = []
    for f in latest_pool:
        fn = f.get("name", "")
        fn_comp = _clean_match_str(re.sub(r"\.pdf$", "", fn, flags=re.IGNORECASE))
        full_comp = _clean_match_str(f"{f.get('folder_path', '')} {fn}")
        sc = 0
        if target_clean and target_clean == fn_comp:
            sc += 180
        elif target_clean and (target_clean in fn_comp or fn_comp in target_clean):
            sc += 100
        if ys_code and ys_code in fn_comp:
            sc += 135
        for tk in tokens:
            if _clean_match_str(tk) in full_comp:
                sc += 12
        if sc > 0:
            scored.append((sc, parse_doc_date_tuple(fn, f.get("issue_date", ""), f.get("modifiedTime", "")), f))

    if not scored:
        return {
            "no": cit.get("번호", 1),
            "file_id": "",
            "file_name": doc_title,
            "page": cited_page,
            "highlight_kw": quote_kw,
            "reason": reason_txt,
            "view_url": "",
            "history_versions": [],
        }

    scored.sort(key=lambda x: (x[0], x[1]), reverse=True)
    best_f = scored[0][2]

    idx_store = load_persistent_search_index(force=False).get("docs", {})
    entry = idx_store.get(best_f["id"])
    pages_txt = entry.get("pages", []) if entry else []
    matched_pages: List[int] = []
    if pages_txt and quote_kw:
        matched_pages, _ = search_pages_in_index_entry(pages_txt, quote_kw)
        if not matched_pages:
            q_norm = _clean_match_str(quote_kw)
            if len(q_norm) >= 3:
                for p_i, p_t in enumerate(pages_txt):
                    if q_norm in _clean_match_str(p_t):
                        matched_pages.append(p_i + 1)

    final_page = cited_page if (not matched_pages or cited_page in matched_pages) else matched_pages[0]
    return {
        "no": cit.get("번호", 1),
        "file_id": best_f["id"],
        "file_name": best_f["name"],
        "folder_path": best_f.get("folder_path", ""),
        "mime_type": best_f.get("mimeType", "application/pdf"),
        "page": final_page,
        "matched_pages": matched_pages or [final_page],
        "highlight_kw": quote_kw,
        "reason": reason_txt,
        "view_url": best_f.get("webViewLink", f"https://drive.google.com/file/d/{best_f['id']}/view"),
        "history_versions": best_f.get("history_versions", []),
    }


# ==============================================================================
# 8. FastAPI 요청 모델 & 엔드포인트
# ==============================================================================
class LoginPayload(BaseModel):
    emp_id: str
    password: str


class ChangePwPayload(BaseModel):
    current_password: str
    new_password: str


class AdminUserManagePayload(BaseModel):
    action: str
    emp_id: str
    name: Optional[str] = ""
    title: Optional[str] = ""
    dept: Optional[str] = "식품안전팀"
    role: Optional[str] = "STAFF"


class QuickMatchPayload(BaseModel):
    btn_id: str


class DeepSearchPayload(BaseModel):
    query: str


class BriefingPayload(BaseModel):
    file_id: str
    file_name: str
    mime_type: str = "application/pdf"
    context_label: str = ""
    raw_text_override: str = ""


class CreateSubfolderPayload(BaseModel):
    parent_id: str
    folder_name: str


class DirectUploadPayload(BaseModel):
    folder_id: str
    folder_path: str = ""
    file_name: str
    mime_type: str
    base64_data: str


class ResumableInitPayload(BaseModel):
    folder_id: str
    file_name: str
    mime_type: str = "application/pdf"
    file_size: int = 0


class ResumableFinalizePayload(BaseModel):
    file_id: str
    folder_id: str
    folder_path: str = ""
    file_name: str
    mime_type: str = "application/pdf"


class IndexSingleFilePayload(BaseModel):
    file_id: str
    file_name: str
    mime_type: str = "application/pdf"
    folder_path: str = ""
    web_view_link: str = ""
    run_ai_db_scan: bool = True


class ChatStreamPayload(BaseModel):
    message: str
    history: List[Dict[str, str]] = []


@app.post("/api/auth/login")
def api_login(body: LoginPayload):
    emp_in = body.emp_id.strip()
    pw_in = body.password.strip()
    if not emp_in or not pw_in:
        raise HTTPException(status_code=400, detail="사번과 비밀번호를 모두 입력해 주세요.")

    users = load_users_from_sheet(force=False)
    hit = next((u for u in users if u.get("사번", "").strip() == emp_in and u.get("상태", "ACTIVE") != "DISABLED"), None)
    if not hit:
        raise HTTPException(status_code=401, detail="등록되지 않은 사번입니다. 식품안전팀 관리자에게 문의해 주세요.")

    expected_hash = hit.get("비밀번호해시", "").strip()
    if hash_password(emp_in, pw_in) != expected_hash:
        raise HTTPException(status_code=401, detail="비밀번호가 일치하지 않습니다. (초기 비밀번호: 000)")

    user_info = {
        "emp_id": emp_in,
        "name": hit.get("성명", ""),
        "title": hit.get("직급", ""),
        "dept": hit.get("부서", ""),
        "role": hit.get("권한", "STAFF"),
    }
    token = create_session_token(user_info)

    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_u = api_call_with_retry(tabs["users"].get_all_values)
        u_recs = rows_to_records(raw_u)
        for r in u_recs:
            if r.get("사번") == emp_in:
                r["최근접속일시"] = now_kst().strftime("%Y-%m-%d %H:%M:%S")
        safe_ws_update(tabs["users"], [USER_COLS] + [[r.get(c, "") for c in USER_COLS] for r in u_recs])
        _MEM_CACHE["users"] = u_recs
    except Exception:
        pass

    return {"ok": True, "token": token, "user": user_info}


@app.post("/api/auth/change-password")
def api_change_password(body: ChangePwPayload, user: Dict[str, Any] = Depends(require_user)):
    if not body.new_password or len(body.new_password.strip()) < 2:
        raise HTTPException(status_code=400, detail="새 비밀번호는 2자리 이상 입력해 주세요.")
    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        u_recs = rows_to_records(api_call_with_retry(tabs["users"].get_all_values))
        target = next((r for r in u_recs if r.get("사번") == user["emp_id"]), None)
        if not target:
            raise HTTPException(status_code=404, detail="계정 정보를 찾을 수 없습니다.")
        if target.get("비밀번호해시") != hash_password(user["emp_id"], body.current_password):
            raise HTTPException(status_code=400, detail="현재 비밀번호가 일치하지 않습니다.")
        target["비밀번호해시"] = hash_password(user["emp_id"], body.new_password)
        safe_ws_update(tabs["users"], [USER_COLS] + [[r.get(c, "") for c in USER_COLS] for r in u_recs])
        _MEM_CACHE["users"] = u_recs
    return {"ok": True, "message": "비밀번호가 변경되었습니다."}


@app.get("/api/admin/users")
def api_admin_list_users(_adm: Dict[str, Any] = Depends(require_admin)):
    users = load_users_from_sheet(force=True)
    safe_list = [
        {
            "emp_id": u.get("사번", ""),
            "name": u.get("성명", ""),
            "title": u.get("직급", ""),
            "dept": u.get("부서", ""),
            "role": u.get("권한", "STAFF"),
            "last_login": u.get("최근접속일시", ""),
            "is_default_pw": u.get("비밀번호해시") == hash_password(u.get("사번", ""), "000"),
        }
        for u in users
    ]
    return {"ok": True, "users": safe_list}


@app.post("/api/admin/users/manage")
def api_admin_manage_user(body: AdminUserManagePayload, _adm: Dict[str, Any] = Depends(require_admin)):
    emp_id = body.emp_id.strip()
    if not emp_id:
        raise HTTPException(status_code=400, detail="사번을 입력해 주세요.")
    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_u = api_call_with_retry(tabs["users"].get_all_values)
        u_recs = rows_to_records(raw_u)

        act = body.action.upper()
        if act == "ADD":
            if any(r.get("사번") == emp_id for r in u_recs):
                raise HTTPException(status_code=400, detail="이미 등록된 사번입니다.")
            u_recs.append({
                "사번": emp_id,
                "성명": (body.name or "").strip(),
                "직급": (body.title or "").strip(),
                "부서": (body.dept or "식품안전팀").strip(),
                "권한": "ADMIN" if body.role == "ADMIN" else "STAFF",
                "비밀번호해시": hash_password(emp_id, "000"),
                "최근접속일시": "",
                "상태": "ACTIVE",
            })
            msg = f"[{body.name}({emp_id})] 계정이 초기 비밀번호(000)로 등록되었습니다."
        elif act == "RESET_PW":
            hit = next((r for r in u_recs if r.get("사번") == emp_id), None)
            if not hit:
                raise HTTPException(status_code=404, detail="사번을 찾을 수 없습니다.")
            hit["비밀번호해시"] = hash_password(emp_id, "000")
            msg = f"[{hit.get('성명')}({emp_id})] 비밀번호가 '000'으로 초기화되었습니다."
        elif act == "DELETE":
            u_recs = [r for r in u_recs if r.get("사번") != emp_id]
            msg = f"사번 [{emp_id}] 계정이 삭제되었습니다."
        else:
            raise HTTPException(status_code=400, detail="지원하지 않는 작업입니다.")

        pad_cnt = max(0, len(raw_u) - (len(u_recs) + 1))
        matrix = [USER_COLS] + [[r.get(c, "") for c in USER_COLS] for r in u_recs] + [[""] * len(USER_COLS) for _ in range(pad_cnt)]
        safe_ws_update(tabs["users"], matrix)
        _MEM_CACHE["users"] = u_recs
        _MEM_CACHE["users_ts"] = time.time()
    return {"ok": True, "message": msg}


@app.get("/api/bootstrap")
def api_bootstrap(refresh: bool = False, user: Dict[str, Any] = Depends(require_user)):
    all_files, subfolders_map, _ = load_entire_drive_workspace(force=refresh)
    idx_data = load_persistent_search_index(force=refresh)
    cache_nm = get_active_gemini_cache_name()
    instant_docs = build_instant_launcher_catalog(all_files, idx_data.get("docs", {}))

    return {
        "ok": True,
        "version": SYSTEM_VERSION,
        "user": user,
        "quick_audit_groups": QUICK_AUDIT_GROUPS,
        "archive_categories": ARCHIVE_CATEGORIES,
        "gw_doc_list": GW_DOC_LIST,
        "gw_subtopic_aliases": GW_FORM_SUBTOPIC_ALIASES,
        "instant_docs": instant_docs,
        "total_drive_files": len(all_files),
        "indexed_pdf_count": len(idx_data.get("docs", {})),
        "index_updated_at": idx_data.get("updated_at", ""),
        "gemini_cache_active": bool(cache_nm),
        "subfolders_by_cat": subfolders_map,
    }


@app.post("/api/audit/quick-match")
def api_quick_match(body: QuickMatchPayload, _user: Dict[str, Any] = Depends(require_user)):
    btn_cfg = None
    for grp in QUICK_AUDIT_GROUPS:
        for b in grp["buttons"]:
            if b["btn_id"] == body.btn_id:
                btn_cfg = b
                break
    if not btn_cfg:
        raise HTTPException(status_code=404, detail="조회 버튼 설정을 찾을 수 없습니다.")

    display_kw = btn_cfg["category_key"]
    folders = btn_cfg.get("folders") or []
    gw_list = btn_cfg.get("gw_keywords") or []
    prio_kws = btn_cfg.get("priority_keywords") or []
    filter_folder = bool(btn_cfg.get("filter_folder_files"))

    all_files, _, _ = load_entire_drive_workspace(force=False)

    matched_files: List[Dict[str, Any]] = []
    aux_files: List[Dict[str, Any]] = []

    for f in all_files:
        fp = f.get("folder_path", "")
        root_cat = f.get("root_cat", "")
        nm = f.get("name", "")
        kw = str(f.get("kw", ""))

        if not (root_cat in folders or any(fp.startswith(fk) for fk in folders)):
            continue
        if is_blacklisted(nm, display_kw):
            continue
        if display_kw in ("책임보험", "인허가", "보건증/교육") and (kw == "방역업체증빙" or is_pest_vendor_doc(f)):
            continue

        if display_kw == "특수 인증":
            if kw not in ("K-MILK", "무항생제", "유기가공식품"):
                continue
        elif display_kw == "인증서":
            if kw in ("K-MILK", "무항생제", "유기가공식품", "기타"):
                continue
        elif display_kw == "수질검사":
            if kw == "기타":
                aux_files.append(dict(f))
                continue

        if filter_folder and prio_kws:
            target_c = _clean_match_str(f"{nm} {f.get('rtitle', '')}")
            if not any(_clean_match_str(rk) in target_c for rk in prio_kws):
                continue
        elif display_kw == "설비이력" and root_cat in ("선행요건", "FSSC22000"):
            target_c = _clean_match_str(f"{nm} {f.get('rtitle', '')}")
            eq_std_kws = ["제조시설관리기준서", "생산설비관리규정", "부대시설관리규정"]
            if not any(_clean_match_str(rk) in target_c for rk in eq_std_kws):
                continue
        elif display_kw == "모의회수" and root_cat in ("선행요건", "FSSC22000") and prio_kws:
            target_c = _clean_match_str(f"{nm} {f.get('rtitle', '')}")
            if not any(_clean_match_str(rk) in target_c for rk in prio_kws):
                continue

        matched_files.append(dict(f))

    subtabs = get_subtabs_for_category(display_kw, matched_files)
    non_empty_subtabs = {k: v for k, v in subtabs.items() if v} or subtabs
    gw_links = [
        {
            "label": g_kw,
            "search_type": "title" if g_kw in ("방역", "위생교육", "모의회수") else "formName",
            "url": f"https://gw.yonseidairy.com/app/approval/doclist/viewer/all?searchtype={'title' if g_kw in ('방역', '위생교육', '모의회수') else 'formName'}&keyword={urllib.parse.quote(g_kw)}",
        }
        for g_kw in gw_list
    ]
    aux_sorted = sorted(aux_files, key=lambda x: parse_doc_date_tuple(x["name"], x.get("issue_date", ""), x.get("modifiedTime", "")), reverse=True)

    return {
        "ok": True,
        "title": btn_cfg["label"],
        "category_key": display_kw,
        "gw_links": gw_links,
        "subtabs": non_empty_subtabs,
        "aux_files": aux_sorted,
    }


def _match_gw_forms_for_keyword(keyword: str, related_terms: List[str]) -> List[Dict[str, str]]:
    kw_c = _clean_match_str(keyword)
    if not kw_c:
        return []
    rel_c = [_clean_match_str(r) for r in (related_terms or []) if len(_clean_match_str(r)) >= 2]
    scored_gw: List[Tuple[int, str, str, str]] = []
    for gw_nm in (GW_DOC_LIST or []):
        gn_c = _clean_match_str(gw_nm)
        sub_list = (GW_FORM_SUBTOPIC_ALIASES or {}).get(gw_nm, [])
        sub_c_map = [(al, _clean_match_str(al)) for al in sub_list]

        sc = 0
        matched_tag = ""
        if kw_c in gn_c:
            sc = 100
        else:
            hit_al = next((orig_al for orig_al, ac in sub_c_map if kw_c in ac or (len(ac) >= 2 and ac in kw_c)), "")
            if hit_al:
                sc = 85
                matched_tag = hit_al
            else:
                hit_rel = next((r for r in rel_c if r in gn_c), "")
                if hit_rel:
                    sc = 65
                    matched_tag = hit_rel

        if sc > 0:
            st = "title" if gw_nm in ("방역", "위생교육", "모의회수") else "formName"
            url = f"https://gw.yonseidairy.com/app/approval/doclist/viewer/all?searchtype={st}&keyword={urllib.parse.quote(gw_nm)}"
            scored_gw.append((sc, gw_nm, matched_tag, url))

    scored_gw.sort(key=lambda x: (-x[0], x[1]))
    return [
        {"label": item[1], "matched_subtopic": item[2], "url": item[3]}
        for item in scored_gw[:8]
    ]


@app.post("/api/audit/deep-search")
def api_deep_search(body: DeepSearchPayload, _user: Dict[str, Any] = Depends(require_user)):
    keyword = body.query.strip()
    if not keyword:
        raise HTTPException(status_code=400, detail="검색어를 입력해 주세요.")

    tokens = [t.lower() for t in re.split(r"\s+", keyword) if t]
    compact_kw = _clean_match_str(keyword)
    related_terms = expand_related_title_terms(keyword)

    all_files, _, _ = load_entire_drive_workspace(force=False)
    latest_files = group_latest_with_history([f for f in all_files if not is_blacklisted(f["name"])], infer_general_doc_slot)
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    results: List[Dict[str, Any]] = []
    for f in latest_files:
        fid = f["id"]
        nm = f["name"]
        title_comp = _clean_match_str(f"{nm} {f.get('rtitle', '')}")
        meta_comp = _clean_match_str(f"{f.get('kw', '')} {f.get('reason', '')}")

        direct_t = (compact_kw in title_comp) or (tokens and all(_clean_match_str(tk) in title_comp for tk in tokens))

        entry = idx_store.get(fid)
        pages = entry.get("pages", []) if entry else []
        direct_body_pages, direct_snip = search_pages_in_index_entry(pages, keyword) if pages else ([], "")

        dt_rank = parse_doc_date_tuple(nm, f.get("issue_date", ""), f.get("modifiedTime", ""))

        if direct_body_pages:
            results.append({
                **f,
                "match_tier": "direct",
                "matched_pages": direct_body_pages,
                "snippet": direct_snip,
                "highlight_term": keyword,
                "_rank": (3 if direct_t else 2, len(direct_body_pages), dt_rank),
            })
            continue

        if direct_t:
            snip = f"[문서명 일치] {f.get('rtitle', nm)} | 기준일: {f.get('doc_date', '-')} | 만료일: {f.get('expire_date') or '-'}"
            results.append({
                **f,
                "match_tier": "direct",
                "matched_pages": [1],
                "snippet": snip,
                "highlight_term": keyword,
                "_rank": (3, 1, dt_rank),
            })
            continue

        related_t, matched_syn = False, ""
        for rt in related_terms:
            rt_c = _clean_match_str(rt)
            if rt_c and (rt_c in title_comp or (f.get("kw") not in ("", "매뉴얼", "기타") and rt_c in meta_comp)):
                related_t, matched_syn = True, rt
                break

        rel_pages, rel_snip = ([], "")
        if pages:
            if related_t and matched_syn:
                rel_pages, rel_snip = search_pages_in_index_entry(pages, matched_syn)
            if not rel_pages and related_terms:
                for rt in related_terms[:10]:
                    cand_p, cand_s = search_pages_in_index_entry(pages, rt)
                    if cand_p:
                        related_t, matched_syn, rel_pages, rel_snip = True, rt, cand_p, cand_s
                        break

        if related_t:
            snip = (
                f"[연관 항목 '{matched_syn}' 포함] {rel_snip}"
                if rel_snip else f"[연관 증빙 ('{matched_syn}')] {f.get('rtitle', nm)}"
            )
            results.append({
                **f,
                "match_tier": "related",
                "matched_pages": rel_pages or [1],
                "snippet": snip,
                "highlight_term": matched_syn or keyword,
                "_rank": (1, len(rel_pages), dt_rank),
            })

    results.sort(key=lambda x: x["_rank"], reverse=True)
    for r in results:
        r.pop("_rank", None)

    direct_cnt = sum(1 for x in results if x["match_tier"] == "direct")
    gw_matches = _match_gw_forms_for_keyword(keyword, related_terms)

    return {
        "ok": True,
        "keyword": keyword,
        "total": len(results),
        "direct_count": direct_cnt,
        "related_count": len(results) - direct_cnt,
        "gw_matches": gw_matches,
        "items": results[:50],
    }


@app.get("/api/doc/stream/{file_id}")
def api_stream_drive_document(file_id: str, auth_token: str = "", x_auth_token: Optional[str] = Header(default=None)):
    require_user(x_auth_token=x_auth_token, auth_token=auth_token)
    token = get_drive_bearer_token()
    r = requests.get(
        f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media&supportsAllDrives=true",
        headers={"Authorization": f"Bearer {token}"},
        stream=True,
        timeout=35,
    )
    if r.status_code != 200:
        raise HTTPException(status_code=r.status_code, detail="구글 드라이브 원문을 불러오지 못했습니다.")
    media_t = (r.headers.get("Content-Type") or "application/pdf").split(";")[0].strip()

    def _iter_chunks():
        for chunk in r.iter_content(chunk_size=131072):
            if chunk:
                yield chunk

    return StreamingResponse(
        _iter_chunks(),
        media_type=media_t,
        headers={"Cache-Control": "private, max-age=600"},
    )


@app.post("/api/doc/briefing")
def api_generate_doc_briefing(body: BriefingPayload, _user: Dict[str, Any] = Depends(require_user)):
    if body.file_id in _MEM_CACHE["briefings"]:
        return {"ok": True, "briefing": _MEM_CACHE["briefings"][body.file_id]}

    idx_store = load_persistent_search_index(force=False).get("docs", {})
    entry = idx_store.get(body.file_id)
    q_label = body.context_label or body.file_name
    prompt = (
        f"다음 조회 항목에 대하여 외부 심사원 및 경영진 보고에 적합한 격식 있고 정중한 비즈니스 경어체(~합니다, ~입니다)로 브리핑을 작성하십시오: {q_label}\n"
        f"1. 📋 [문서 적합성 확인]: 현재 열람 중인 문서({body.file_name})가 '{q_label}' 관련 증빙 서류에 부합하는지 문서 제목, 발급 기관 및 본문 내용을 대조하여 1문장으로 명확히 기술하십시오.\n"
        f"2. 💡 [사내 기준 및 법령 연계 요약]: 본 문서와 연계된 사내 HACCP/선행요건 관리 기준 및 법적 요구사항을 요약하십시오.\n"
        f"3. 📄 [문서 핵심 정보 요약]: 발급일, 유효기간(만료일), 개정 상태(Rev) 및 주요 핵심 내용을 간결하게 정리하십시오."
    )

    cache_nm = get_active_gemini_cache_name()
    kb_str = json.dumps(KNOWLEDGE_BASE, ensure_ascii=False)

    if body.raw_text_override and body.raw_text_override.strip():
        parts = [{"text": f"{prompt}\n\n[그룹웨어 전자결재 승인 원문 추출 텍스트]\n{body.raw_text_override.strip()[:28000]}\n\n[사내 지식베이스]\n{kb_str if not cache_nm else ''}"}]
        brief_txt = gemini_generate_json_or_text(parts, cached_content_name=cache_nm)
    elif entry and entry.get("pages"):
        joined_txt = "\n".join([f"[p.{i+1}] {t}" for i, t in enumerate(entry["pages"][:25]) if t])
        parts = [{"text": f"{prompt}\n\n[문서 원문 추출 텍스트]\n{joined_txt[:28000]}\n\n[사내 지식베이스]\n{kb_str if not cache_nm else ''}"}]
        brief_txt = gemini_generate_json_or_text(parts, cached_content_name=cache_nm)
    else:
        raw_b, ct = download_drive_file_bytes(body.file_id)
        if not raw_b:
            raise HTTPException(status_code=400, detail="대용량 또는 비표준 파일로 원문 다운로드가 제한됩니다. 별도 창으로 열람해 주세요.")
        fn_low = body.file_name.lower()
        eff_ct = (ct or body.mime_type or "").lower()
        is_excel_or_csv = fn_low.endswith((".xlsx", ".xls", ".csv")) or any(k in eff_ct for k in ("spreadsheet", "excel", "csv"))
        if is_excel_or_csv:
            if fn_low.endswith(".csv") or "csv" in eff_ct:
                sheet_txt = raw_b.decode("utf-8", errors="replace")[:25000]
            else:
                sheet_txt = extract_xlsx_text_from_bytes(raw_b, max_chars=25000)
            data_block = sheet_txt if sheet_txt else f"(바이너리 스프레드시트 문서 — 파일명: {body.file_name})"
            parts = [{"text": f"{prompt}\n\n[스프레드시트 원문 추출 데이터]\n{data_block}\n\n[사내 지식베이스]\n{kb_str if not cache_nm else ''}"}]
            brief_txt = gemini_generate_json_or_text(parts, cached_content_name=cache_nm)
        else:
            api_key = _clean_gemini_api_key()
            temp_gn = ""
            try:
                parts = [{"text": f"{prompt}\n\n[사내 지식베이스]\n{kb_str if not cache_nm else ''}"}]
                if len(raw_b) <= 10 * 1024 * 1024:
                    parts.append({"inline_data": {"mime_type": ct or body.mime_type, "data": base64.b64encode(raw_b).decode("ascii")}})
                else:
                    temp_gn, g_uri = _upload_temp_file_to_gemini(api_key, raw_b, ct or body.mime_type, body.file_name)
                    parts.append({"file_data": {"mime_type": ct or body.mime_type, "file_uri": g_uri}})
                brief_txt = gemini_generate_json_or_text(parts, cached_content_name=cache_nm)
            finally:
                if temp_gn:
                    _delete_temp_file_from_gemini(api_key, temp_gn)

    _MEM_CACHE["briefings"][body.file_id] = brief_txt
    return {"ok": True, "briefing": brief_txt}


@app.get("/api/archive/list")
def api_archive_list_category(category: str, refresh: bool = False, _user: Dict[str, Any] = Depends(require_user)):
    all_files, subfolders_map, _ = load_entire_drive_workspace(force=refresh)
    subfolders = subfolders_map.get(category, [])
    cat_files = [dict(f) for f in all_files if f.get("root_cat") == category]
    cat_files.sort(key=lambda x: parse_doc_date_tuple(x.get("name", ""), x.get("issue_date", ""), x.get("modifiedTime", "")), reverse=True)

    slot_groups: Dict[str, List[Dict[str, Any]]] = {}
    for f in cat_files:
        sl = infer_general_doc_slot(f)
        slot_groups.setdefault(sl, []).append(f)
    for sl, grp in slot_groups.items():
        grp.sort(key=lambda x: (parse_doc_date_tuple(x["name"], x.get("issue_date", ""), x.get("modifiedTime", "")), parse_rev_number(x["name"])), reverse=True)
        for i, item in enumerate(grp):
            item["is_latest_in_slot"] = (i == 0)
            item["slot_version_total"] = len(grp)

    return {
        "ok": True,
        "category": category,
        "subfolders": subfolders,
        "files": cat_files,
    }


@app.post("/api/archive/create-subfolder")
def api_archive_create_subfolder(body: CreateSubfolderPayload, _user: Dict[str, Any] = Depends(require_user)):
    if not body.parent_id or not body.folder_name.strip():
        raise HTTPException(status_code=400, detail="상위 폴더와 새 하위 폴더명을 확인해 주세요.")
    created = create_drive_subfolder_api(body.parent_id, body.folder_name)
    return {"ok": True, "folder_id": created.get("id", ""), "folder_name": created.get("name", "")}


def _register_uploaded_file_to_db_and_index(
    file_id: str,
    file_name: str,
    mime_type: str,
    folder_path: str,
    view_url: str,
    raw_bytes: Optional[bytes],
) -> Dict[str, Any]:
    if raw_bytes is None:
        raw_bytes, dl_mime = download_drive_file_bytes(file_id)
        if dl_mime and dl_mime != "OVERSIZE":
            mime_type = dl_mime

    pages_txt: List[str] = []
    if raw_bytes and not is_excluded_from_ai_corpus(file_name):
        if "pdf" in mime_type.lower() or file_name.lower().endswith(".pdf"):
            pages_txt = extract_pdf_pages_text_from_bytes(raw_bytes)
        elif file_name.lower().endswith(".xlsx") or "spreadsheet" in mime_type.lower():
            pages_txt = extract_xlsx_sheets_as_pages(raw_bytes)
        if pages_txt:
            upsert_single_doc_to_search_index(file_id, file_name, folder_path, pages_txt)

    if raw_bytes and not is_excluded_from_ai_corpus(file_name):
        parsed = scan_document_metadata_with_ai(raw_bytes, mime_type, file_name, folder_path=folder_path)
    else:
        dt_t = parse_doc_date_tuple(file_name)
        parsed = {
            "키워드": infer_canonical_keyword({"name": file_name, "folder_path": folder_path, "root_cat": folder_path.split(">")[0].strip()}),
            "문서_실제제목": file_name,
            "발급일": format_iso_from_tuple(dt_t),
            "만료일": "영구",
            "개정번호": "-",
            "분류근거": "문서 보관함 직접 등록",
        }

    kw = parsed.get("키워드", "기타")
    cycle = str(MASTER_DOC_REQUIREMENTS.get(kw, {}).get("주기", 0))
    if kw.startswith("법정위생교육_") or kw == "HACCP정기교육":
        cycle = "12"

    new_row = [
        kw,
        file_name,
        parsed.get("문서_실제제목", file_name),
        parsed.get("발급일", "미상"),
        parsed.get("만료일", "영구"),
        cycle,
        parsed.get("개정번호", "-"),
        parsed.get("분류근거", "문서 보관함 등록"),
        file_id,
        view_url,
    ]

    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        api_call_with_retry(tabs["db"].append_row, new_row, value_input_option="RAW")
        api_call_with_retry(tabs["scanned"].append_row, [file_id, file_name], value_input_option="RAW")

    invalidate_doc_caches(clear_index=False)
    return {
        "file_id": file_id,
        "file_name": file_name,
        "view_url": view_url,
        "keyword": kw,
        "issue_date": parsed.get("발급일", "-"),
        "expire_date": parsed.get("만료일", "-"),
        "rev": parsed.get("개정번호", "-"),
        "indexed_pages": len(pages_txt),
    }


@app.post("/api/archive/upload-direct")
def api_archive_upload_direct(body: DirectUploadPayload, _user: Dict[str, Any] = Depends(require_user)):
    clean_b64 = body.base64_data.split(",", 1)[1] if "," in body.base64_data[:80] else body.base64_data
    raw_bytes = base64.b64decode(clean_b64)
    up = upload_bytes_to_drive(raw_bytes, body.mime_type, body.file_name, body.folder_id)
    meta = _register_uploaded_file_to_db_and_index(
        file_id=up["file_id"],
        file_name=body.file_name,
        mime_type=body.mime_type,
        folder_path=body.folder_path,
        view_url=up["view_url"],
        raw_bytes=raw_bytes,
    )
    return {"ok": True, "meta": meta}


@app.post("/api/archive/init-resumable")
def api_archive_init_resumable(body: ResumableInitPayload, req: FastAPIRequest, _user: Dict[str, Any] = Depends(require_user)):
    origin = (req.headers.get("origin") or "").strip()
    upload_url = create_drive_resumable_session(
        file_name=body.file_name,
        mime_type=body.mime_type,
        folder_id=body.folder_id,
        origin_url=origin,
        file_size=body.file_size,
    )
    return {"ok": True, "upload_url": upload_url}


@app.post("/api/archive/finalize-resumable")
def api_archive_finalize_resumable(body: ResumableFinalizePayload, _user: Dict[str, Any] = Depends(require_user)):
    fid = body.file_id.strip()
    if not fid:
        found = _drive_list_query(
            f"'{body.folder_id}' in parents and name='{body.file_name.replace(chr(39), '')}' and trashed=false",
            fields="nextPageToken, files(id, webViewLink, createdTime)",
        )
        if not found:
            raise HTTPException(status_code=404, detail="업로드된 드라이브 파일을 확인할 수 없습니다.")
        found.sort(key=lambda x: x.get("createdTime", ""), reverse=True)
        fid = found[0]["id"]

    view_url = f"https://drive.google.com/file/d/{fid}/view"
    meta = _register_uploaded_file_to_db_and_index(
        file_id=fid,
        file_name=body.file_name,
        mime_type=body.mime_type,
        folder_path=body.folder_path,
        view_url=view_url,
        raw_bytes=None,
    )
    return {"ok": True, "meta": meta}


class DeadlineAlertTriggerPayload(BaseModel):
    force_test: bool = True


@app.get("/api/dashboard/deadlines")
def api_dashboard_deadlines(_user: Dict[str, Any] = Depends(require_user)):
    data = build_legal_deadline_dashboard()
    sent_log = _get_sys_state_value("DEADLINE_EMAIL_SENT_LOG") or {}
    return {
        "ok": True,
        "alert_email": ALERT_TARGET_EMAIL,
        "webhook_configured": bool(os.environ.get("ALERT_WEBHOOK_URL", "").strip()),
        "last_email_sent_at": sent_log.get("last_sent_at", ""),
        **data,
    }


@app.post("/api/dashboard/send-deadline-alert")
def api_send_deadline_alert(body: DeadlineAlertTriggerPayload, _user: Dict[str, Any] = Depends(require_user)):
    return dispatch_deadline_stage_email_alerts(force_test=body.force_test)


@app.get("/api/cron/deadline-alerts")
def api_cron_deadline_alerts():
    return dispatch_deadline_stage_email_alerts(force_test=False)


@app.get("/api/sync/pending-files")
def api_sync_pending_files(_user: Dict[str, Any] = Depends(require_user)):
    clean_stats = reconcile_and_clean_master_db_sheet()
    all_files, _, _ = load_entire_drive_workspace(force=True)
    sh = open_master_spreadsheet()
    tabs = ensure_master_tabs(sh)

    sc_vals = api_call_with_retry(tabs["scanned"].col_values, 1)
    scanned_ids = set(sc_vals[1:]) if len(sc_vals) > 1 else set()

    db_recs = load_auto_db_records(force=True)
    for r in db_recs:
        fid_db = str(r.get("파일 ID", "")).strip()
        if fid_db:
            scanned_ids.add(fid_db)

    idx_docs = load_persistent_search_index(force=True).get("docs", {})

    valid_pool = [
        f for f in all_files
        if not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_ai_corpus(f.get("name", ""))
    ]
    latest_active_files = select_active_and_upcoming_docs(valid_pool, infer_general_doc_slot)

    pending_db: List[Dict[str, Any]] = []
    pending_idx: List[Dict[str, Any]] = []

    for f in latest_active_files:
        mime_low = str(f.get("mimeType", "")).lower()
        fn_low = str(f.get("name", "")).lower()
        fp = str(f.get("folder_path", ""))
        is_manual_folder = fp.startswith(("기준서", "선행요건", "FSSC22000"))
        is_xlsx = fn_low.endswith(".xlsx") or "spreadsheet" in mime_low

        if not ("pdf" in mime_low or "image" in mime_low or is_xlsx):
            continue

        if f["id"] not in scanned_ids and not is_manual_folder and not is_xlsx:
            pending_db.append(f)
        elif ("pdf" in mime_low or is_xlsx) and f["id"] not in idx_docs and int(f.get("size", 0)) < 25 * 1024 * 1024:
            pending_idx.append(f)

    return {
        "ok": True,
        "total_files": len(all_files),
        "clean_stats": clean_stats,
        "pending_db_scan": pending_db,
        "pending_text_index": pending_idx,
    }


@app.post("/api/sync/process-one")
def api_sync_process_one(body: IndexSingleFilePayload, _user: Dict[str, Any] = Depends(require_user)):
    if is_excluded_from_ai_corpus(body.file_name):
        return {"ok": True, "mode": "SKIPPED_EXCLUDED", "indexed_pages": 0}

    if body.run_ai_db_scan:
        meta = _register_uploaded_file_to_db_and_index(
            file_id=body.file_id,
            file_name=body.file_name,
            mime_type=body.mime_type,
            folder_path=body.folder_path,
            view_url=body.web_view_link or f"https://drive.google.com/file/d/{body.file_id}/view",
            raw_bytes=None,
        )
        return {"ok": True, "mode": "DB_AND_INDEX", "result": meta}

    raw_b, _ = download_drive_file_bytes(body.file_id)
    if not raw_b:
        pages = []
    elif body.file_name.lower().endswith(".xlsx"):
        pages = extract_xlsx_sheets_as_pages(raw_b)
    else:
        pages = extract_pdf_pages_text_from_bytes(raw_b)
    if pages:
        upsert_single_doc_to_search_index(body.file_id, body.file_name, body.folder_path, pages)
    return {"ok": True, "mode": "INDEX_ONLY", "indexed_pages": len(pages)}


@app.post("/api/ai/warm-cache")
def api_warm_gemini_master_cache(_user: Dict[str, Any] = Depends(require_user)):
    api_key = _clean_gemini_api_key()
    if not api_key:
        raise HTTPException(status_code=500, detail="GEMINI_API_KEY 가 설정되지 않았습니다.")

    all_files, _, _ = load_entire_drive_workspace(force=False)
    core_pool = [
        f for f in all_files
        if any(str(f.get("folder_path", "")).startswith(k) for k in ("선행요건", "기준서", "FSSC22000", "인증서"))
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_ai_corpus(f.get("name", ""))
    ]
    latest_core = select_active_and_upcoming_docs(core_pool, infer_general_doc_slot)
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    meta_lines = []
    for f in all_files:
        if not is_blacklisted(f.get("name", "")) and not is_excluded_from_ai_corpus(f.get("name", "")):
            if f.get("kw") and f.get("kw") not in ("매뉴얼", "기타"):
                meta_lines.append(
                    f"- [{f.get('kw')}] 파일명: {f.get('name')} | 실제제목: {f.get('rtitle', '')} | 발급·기준일: {f.get('issue_date') or f.get('doc_date', '-')} | 만료일: {f.get('expire_date') or '-'}"
                )
    corpus_blocks: List[str] = [
        f"[연세유업 아산공장 식품안전 마스터 지식베이스]\n{json.dumps(KNOWLEDGE_BASE, ensure_ascii=False)}",
        "[사내 인허가·인증·법정검사 등록 메타데이터 현황]\n" + "\n".join(meta_lines[:250]),
    ]
    included_docs = 0
    for d in latest_core:
        if is_excluded_from_ai_corpus(d.get("name", "")):
            continue
        entry = idx_store.get(d["id"])
        if entry and entry.get("pages"):
            pages_joined = "\n".join([f"(p.{i+1}) {p}" for i, p in enumerate(entry["pages"]) if p])
            if pages_joined:
                included_docs += 1
                eff_hdr = f" | 시행예정일: {d['effective_date_iso']} (제정·시행 예정 문서)" if d.get("is_future_effective") else ""
                corpus_blocks.append(f"\n=== [문서명: {d['name']} | 경로: {d.get('folder_path', '')}{eff_hdr}] ===\n{pages_joined}")

    full_corpus = "\n".join(corpus_blocks)
    if len(full_corpus) < 16000:
        full_corpus = full_corpus + ("\n" + json.dumps(MASTER_DOC_REQUIREMENTS, ensure_ascii=False)) * 4

    model_slug = _resolve_gemini_model(api_key)
    payload = {
        "model": f"models/{model_slug}",
        "displayName": "yonsei_haccp_master_cache",
        "systemInstruction": {
            "parts": [{
                "text": (
                    "당신은 연세유업 아산공장의 식품안전 및 HACCP/FSSC22000 규정을 총괄 검증하는 전문 AI 파트너입니다. "
                    "오직 사내 등록 기준서 최신 현행본 원문과 지식베이스에 명시된 팩트만을 근거로 정중하고 명확하게 답변하십시오."
                )
            }]
        },
        "contents": [{"role": "user", "parts": [{"text": full_corpus}]}],
        "ttl": "43200s",
    }
    r = requests.post(
        f"https://generativelanguage.googleapis.com/v1beta/cachedContents?key={api_key}",
        json=payload,
        timeout=50,
    )
    if r.status_code not in (200, 201):
        raise HTTPException(status_code=500, detail=f"Gemini 컨텍스트 캐시 생성 실패: {r.text[:240]}")

    cname = (r.json() or {}).get("name", "")
    exp_ts = time.time() + 11.5 * 3600
    _MEM_CACHE["gemini_cache_name"] = cname
    _MEM_CACHE["gemini_cache_exp"] = exp_ts

    try:
        _upsert_sys_state_value("GEMINI_MASTER_CACHE", {"name": cname, "exp_ts": exp_ts})
    except Exception:
        pass

    return {"ok": True, "cache_name": cname, "included_docs": included_docs}


@app.post("/api/chat/stream")
def api_chat_stream(body: ChatStreamPayload, _user: Dict[str, Any] = Depends(require_user)):
    user_q = body.message.strip()
    if not user_q:
        raise HTTPException(status_code=400, detail="질문을 입력해 주세요.")

    api_key = _clean_gemini_api_key()
    if not api_key:
        raise HTTPException(status_code=500, detail="GEMINI_API_KEY 가 설정되지 않았습니다.")

    prev_user_turns = [h.get("content", "") for h in (body.history or [])[-4:] if h.get("role") == "user"]
    history_ctx = " ".join(prev_user_turns[-2:])

    all_files, _, _ = load_entire_drive_workspace(force=False)
    latest_catalog_pool = select_active_and_upcoming_docs(
        [
            f for f in all_files
            if any(str(f.get("folder_path", "")).startswith(k) for k in ("FSSC22000", "선행요건", "기준서", "인증서", "인허가 서류", "가설건축물", "수질검사", "물탱크청소", "모의회수"))
            and not is_blacklisted(f.get("name", ""))
            and not is_excluded_from_ai_corpus(f.get("name", ""))
        ],
        infer_general_doc_slot,
    )
    today_iso_str = now_kst().strftime("%Y-%m-%d")

    def _fmt_cat_line(f: Dict[str, Any]) -> str:
        meta_bits = []
        if f.get("is_future_effective") and f.get("effective_date_iso"):
            meta_bits.append(f"⚠️시행예정일:{f['effective_date_iso']}[오늘 {today_iso_str} 기준 미시행]")
        elif f.get("doc_date") and f.get("doc_date") != "일자 미기재":
            meta_bits.append(f"기준일:{f['doc_date']}")
        if f.get("expire_date"):
            meta_bits.append(f"만료일:{f['expire_date']}")
        meta_sfx = f" ({', '.join(meta_bits)})" if meta_bits else ""
        return f"- [{f.get('folder_path', '')}] {f['name']}{meta_sfx}"

    docs_catalog = "\n".join([_fmt_cat_line(f) for f in latest_catalog_pool[:300]])

    excerpts, coverage_summary, group_docs, _ = universal_rag_search_from_index(user_q, history_context=history_ctx, max_excerpts=30)
    cache_nm = get_active_gemini_cache_name()
    kb_block = "" if cache_nm else f"\n[보조 마스터 지식베이스]:\n{json.dumps(KNOWLEDGE_BASE, ensure_ascii=False)}\n"

    contents_payload: List[Dict[str, Any]] = []
    for h in (body.history or [])[-6:]:
        role = "model" if h.get("role") == "assistant" else "user"
        txt = str(h.get("content") or "").strip()
        if txt and "안녕하십니까" not in txt[:20]:
            contents_payload.append({"role": role, "parts": [{"text": txt}]})

    master_prompt = f"""[오늘 검증 기준일자]: {today_iso_str} (한국 표준시)
[사용자 현재 질문]: {user_q}

[사내 문서 체계별 최신 현행본 실제 검출 현황 (전수 스캔 결과)]:
{coverage_summary if coverage_summary else "직접 키워드 검출 그룹 없음 (적재된 캐시 원문 및 지식베이스를 정밀 탐색하십시오)"}

[사내 최신 현행 PDF 원문에서 직접 발췌된 조항 텍스트]:
{excerpts if excerpts else "직접 발췌문 없음"}

[현재 사내 드라이브 최신 현행 문서 목록]:
{docs_catalog}
{kb_block}
[검증 및 답변 절대 원칙 - 추정·환각·축약 금지]:
1. **대화 맥락 연계 및 두괄식 결론**: 이전 대화의 후속 꼬리질문(예: "거기 여과망은?", "이탈하면?")이면 직전 품목·규정 맥락을 자연스럽게 이어받고, 불필요한 공문서 머리말 없이 첫 문단에서 핵심 결론을 바로 명확히 답변하십시오.
2. **전사·공통 질문 시 전체 유형 반영 현황 제시**: 특정 품목을 한정하지 않은 공통 기준 질문이면 1개 품목만 단편적으로 예시 들지 말고, 위 검출 현황을 바탕으로 전사 규정(FSSC), 선행요건(PRP), 유형별 HACCP 기준서 전반에 총 몇 개 유형/문서에 반영되어 있는지와 품목별 세부 수치(보존연한·온도·주기 등) 차이를 명확히 구분해 설명하십시오.
3. **원문 미기재 사항 창작 절대 금지**: 원문에 없는 결재선, 보존연한, 현장 실행 완료 여부("빈틈없이 구비", "100% 달성" 등)를 절대 추정하거나 과장하지 마십시오. 기준(Standard)과 별도 현장 기록(Record) 확인 필요 사항을 구분하십시오.
4. **깨지지 않는 마크다운 표**: 표(Table) 작성 시 셀 내부에 절대 줄바꿈(Enter)이나 불릿(`-`)을 넣지 말고 슬래시(`/`)나 `<br>`만 사용하십시오. 숫자 범위는 취소선 방지를 위해 물결표 대신 하이픈(`-`)이나 `~` 주변 공백 없이 표기하십시오.
5. **본문 각주(`[1]`, `[2]`)와 `<CITATIONS>` 파일명 1:1 절대 일치**:
   - 근거 문장 끝에 `[1]`, `[2]` 등 각주 번호(최대 6개)를 표기하고, 답변 맨 마지막 줄 뒤에 반드시 `<CITATIONS>` JSON 블록을 첨부하십시오.
   - `"문서명"`에는 위 최신 현행 문서 목록에 있는 **실제 파일명 그대로**, `"핵심구절"`에는 뷰어에서 형광펜 음영을 칠할 수 있도록 **해당 PDF 페이지에 그대로 적혀 있는 실제 원문 구절(8~26자 내외)**을 정확히 기재하십시오.
6. **오늘 기준일자({today_iso_str}) 대비 시행일(효력 발효 시점) 엄격 구분**: 파일명·표지 제정일자·부칙 시행일이 오늘 기준일자({today_iso_str})보다 미래인 문서(예: 2027년 1월 1일 시행 기준서 등)는 아직 효력이 발효되지 않은 '시행 예정 문서'이므로 절대 현재 이미 현장에서 시행·운영 중인 사실로 단정하지 마십시오. 반드시 ① 오늘 기준 현행 운영 상태와 ② 향후 시행 예정 기준(시행일 명시)을 명확히 구분하여 답변하십시오.
7. **3대 문서 체계(FSSC 22000 전사 규정 / 공통 선행요건 기준서 / 품목별 HACCP 기준서) 경계 준수**: FSSC 22000 규정(`YS-부서-P-번호`)에만 있는 제도(예: 표준번호·양식번호 칸 등)나 특정 문서의 기준을 품목별 HACCP 관리기준서 또는 현장 HACCP 일지에 동일하게 적용 중인 것으로 임의 일반화하지 마십시오. 질문이 특정 체계를 묻거나 체계 간 운영 방식이 다를 경우 각 문서 원문 표·조항을 그대로 대조하여 차이를 명확히 설명하십시오.
8. **원문 미기재(부재) 사실의 정직한 답변 및 과장 어구 추가 금지**: 원문 표나 조항에 해당 항목·관리번호·규정이 기재되어 있지 않으면 "현행 기준서 원문에는 해당 내용이 별도로 기재되어 있지 않습니다"라고 사실 그대로 답변하고, 원문에 없는 금지·처벌·통제 표현(예: "엄격히 금지됩니다" 등)을 임의로 덧붙이지 마십시오.

<CITATIONS>
[
  {{"번호": 1, "문서명": "본문 [1]에서 인용한 실제 등록 파일명.pdf", "페이지": 1, "도출사유": "이 조항을 근거로 판단한 사유 1줄 요약", "핵심구절": "PDF 본문에 실제로 적혀 있는 정확한 원문 구절"}}
]
</CITATIONS>"""

    contents_payload.append({"role": "user", "parts": [{"text": master_prompt}]})
    model_slug = _resolve_gemini_model(api_key)

    def _sse_generator() -> Generator[str, None, None]:
        yield f"data: {json.dumps({'type': 'status', 'text': '사내 최신 기준서 원문 대조 완료 — 답변 작성 중...'}, ensure_ascii=False)}\n\n"

        req_body: Dict[str, Any] = {"contents": contents_payload}
        if cache_nm:
            req_body["cachedContent"] = cache_nm

        stream_url = f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:streamGenerateContent?alt=sse&key={api_key}"
        r = requests.post(stream_url, json=req_body, stream=True, timeout=55)
        if r.status_code != 200 and cache_nm:
            req_body.pop("cachedContent", None)
            r = requests.post(stream_url, json=req_body, stream=True, timeout=55)

        if r.status_code != 200:
            r.encoding = "utf-8"
            err_t = f"AI 응답 생성 오류 (HTTP {r.status_code})"
            yield f"data: {json.dumps({'type': 'error', 'message': err_t}, ensure_ascii=False)}\n\n"
            return

        full_acc = ""
        sent_len = 0

        # requests 기본 ISO-8859-1 인코딩으로 인한 한글 깨짐 방지를 위해 UTF-8 바이트 직접 디코딩
        for raw_bytes in r.iter_lines(decode_unicode=False):
            if not raw_bytes:
                continue
            raw_line = raw_bytes.decode("utf-8", errors="replace").strip()
            if not raw_line.startswith("data:"):
                continue
            data_str = raw_line[5:].strip()
            if not data_str or data_str == "[DONE]":
                continue
            try:
                chunk_j = json.loads(data_str)
                cands = chunk_j.get("candidates") or []
                if not cands:
                    continue
                delta = "".join(str(p.get("text") or "") for p in (cands[0].get("content", {}).get("parts") or []))
            except Exception:
                continue

            if not delta:
                continue
            full_acc += delta

            m_tag = re.search(r"<\s*CITATIONS|\[\s*\{\s*\"번호\"", full_acc, re.IGNORECASE)
            if m_tag:
                safe_end = m_tag.start()
            else:
                safe_end = max(sent_len, len(full_acc) - 24)

            if safe_end > sent_len:
                out_piece = full_acc[sent_len:safe_end]
                sent_len = safe_end
                yield f"data: {json.dumps({'type': 'delta', 'text': out_piece}, ensure_ascii=False)}\n\n"

        clean_body, raw_cits = _parse_citations_from_full_text(full_acc)
        if len(clean_body) > sent_len:
            yield f"data: {json.dumps({'type': 'delta', 'text': clean_body[sent_len:]}, ensure_ascii=False)}\n\n"

        resolved_cits = [resolve_citation_item_to_doc(c, latest_catalog_pool) for c in raw_cits]
        cited_fids = {c.get("file_id") for c in resolved_cits if c.get("file_id")}
        extra_groups = [
            gd for gd in group_docs
            if len(group_docs) >= 2 and (gd["sys_type"] == "유형별 HACCP 기준서" or gd["file_id"] not in cited_fids)
        ]

        yield f"data: {json.dumps({'type': 'done', 'clean_answer': clean_body, 'citations': resolved_cits, 'group_docs': extra_groups}, ensure_ascii=False)}\n\n"

    return StreamingResponse(_sse_generator(), media_type="text/event-stream; charset=utf-8")



# ==============================================================================
# 9. [탭 5] 🛠️ 기준서 제·개정 관리 · 월간 고시 자동스캔 · 6열 공정도/표준표 조판 · AI 교차 품질검증
# ==============================================================================
FONT_KR_VEC = "HYGothic-Medium"

PRODUCT_DOC_CODE_MAP: Dict[str, str] = {
    "원액두유": "YS-HACCP(원액두유)",
    "두유": "YS-HACCP(두)",
    "가공두유": "YS-HACCP(두)",
    "우유": "YS-HACCP(우)",
    "멸균유": "YS-HACCP(멸)",
    "발효유": "YS-HACCP(발)",
    "음료": "YS-HACCP(음료)",
    "환자식": "YS-HACCP(환.식)",
    "집유장": "YS-HACCP(집유)",
    "선행요건": "YS-HACCP(선행요건)",
    "FSSC22000": "YS-품질-P-100",
}


def _get_sys_state_value(key_name: str) -> Optional[Dict[str, Any]]:
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        rows = rows_to_records(api_call_with_retry(tabs["state"].get_all_values))
        hit = next((r for r in rows if r.get("설정키") == key_name), None)
        if hit and hit.get("설정값"):
            return json.loads(hit["설정값"])
    except Exception:
        pass
    return None


def _upsert_sys_state_value(key_name: str, val_obj: Dict[str, Any]):
    ts_now = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    val_json = json.dumps(val_obj, ensure_ascii=False)
    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_rows = api_call_with_retry(tabs["state"].get_all_values)
        recs = rows_to_records(raw_rows)
        updated = False
        for r in recs:
            if r.get("설정키") == key_name:
                r["설정값"] = val_json
                r["갱신일시"] = ts_now
                updated = True
                break
        if not updated:
            recs.append({"설정키": key_name, "설정값": val_json, "갱신일시": ts_now})
        pad_n = max(0, len(raw_rows) - (len(recs) + 1))
        matrix = [SYS_STATE_COLS] + [[r.get(c, "") for c in SYS_STATE_COLS] for r in recs] + [[""] * len(SYS_STATE_COLS) for _ in range(pad_n)]
        safe_ws_update(tabs["state"], matrix)


def _invalidate_gemini_master_cache():
    """기준서 제·개정 적용 즉시 구버전 12시간 AI 캐시를 무효화하여 대화창이 개정 신버전을 즉시 참조하도록 보장"""
    _MEM_CACHE["gemini_cache_name"] = ""
    _MEM_CACHE["gemini_cache_exp"] = 0.0
    try:
        _upsert_sys_state_value("GEMINI_MASTER_CACHE", {"name": "", "exp_ts": 0})
    except Exception:
        pass


def _fmt_kr_header_date(iso_str: str) -> str:
    m = re.match(r"^(\d{4})[.\-/](\d{1,2})[.\-/](\d{1,2})$", str(iso_str or "").strip())
    if not m:
        return str(iso_str or "-")
    return f"{int(m.group(1)):4d}년  {int(m.group(2)):2d}월  {int(m.group(3)):2d}일"


def _fmt_short_file_date(iso_str: str) -> str:
    m = re.match(r"^20(\d{2})[.\-/](\d{1,2})[.\-/](\d{1,2})$", str(iso_str or "").strip())
    if not m:
        d_now = now_kst()
        return f"{str(d_now.year)[2:]}.{d_now.month}.{d_now.day}"
    return f"{int(m.group(1)):02d}.{int(m.group(2))}.{int(m.group(3))}"


def _fmt_full_dot_date(iso_str: str) -> str:
    m = re.match(r"^(\d{4})[.\-/](\d{1,2})[.\-/](\d{1,2})$", str(iso_str or "").strip())
    if not m:
        d_now = now_kst()
        return f"{d_now.year:04d}.{d_now.month:02d}.{d_now.day:02d}"
    return f"{int(m.group(1)):04d}.{int(m.group(2)):02d}.{int(m.group(3)):02d}"


def _build_revised_filename(orig_name: str, eff_date_iso: str, next_rev: str = "") -> str:
    """
    사내 전 문서 체계(품목 HACCP / 선행요건 / FSSC YS-규정 / QC공정도.xlsx)의
    기존 슬롯(infer_general_doc_slot)을 100% 유지하면서 최신 날짜·Rev가 정확히 우선 인식되도록 파일명 생성
    """
    nm = str(orig_name or "개정기준서.pdf").strip()
    ext_m = re.search(r"(\.(?:pdf|xlsx))$", nm, re.IGNORECASE)
    ext = ext_m.group(1) if ext_m else ".pdf"
    stem = nm[:-len(ext)] if ext_m else nm
    short_d = _fmt_short_file_date(eff_date_iso)
    full_dot_d = _fmt_full_dot_date(eff_date_iso)

    # 1) FSSC 22000 표준 규정 (YS-부서-P-번호): 앞·뒤 구버전 날짜 괄호 및 구 _rev 꼬리표를 모두 정리하고 표준화
    if re.search(r"YS-[가-힣A-Za-z]+-[MPI]-\d+", stem, re.IGNORECASE):
        s_clean = re.sub(r"^\s*\(\s*(?:20)?[12]\d[.\-/]\s*\d{1,2}[.\-/]\s*\d{1,2}\s*\)\s*", "", stem)
        s_clean = re.sub(r"\(\s*(?:20)?[12]\d(?:[.\-/]\s*\d{1,2}[.\-/]\s*\d{1,2}|\d{4}|)\s*\)", "", s_clean)
        s_clean = re.sub(r"[_\-\s]*rev\.?\s*\d+.*$", "", s_clean, flags=re.IGNORECASE).strip()
        rev_num = re.sub(r"[^0-9]", "", str(next_rev or ""))
        if not rev_num:
            old_rev = parse_rev_number(nm)
            if old_rev > 0:
                rev_num = str(old_rev + 1)
        rev_tag = f"_rev{rev_num}" if rev_num else ""
        return f"{s_clean}{rev_tag} ({full_dot_d}){ext}"

    # 2) 기존 파일명에 (YY.M.D) 또는 (YYYY.MM.DD) 날짜 괄호가 들어 있는 경우 해당 괄호를 새 날짜로 치환
    date_paren_pat = r"\(\s*(?:20)?[12]\d\.\s*\d{1,2}\.\s*\d{1,2}\s*\)"
    if re.search(date_paren_pat, stem):
        replaced = re.sub(date_paren_pat, f"({short_d})", stem, count=1)
        return f"{replaced}{ext}"

    # 3) 연도만 괄호로 적힌 문서 (예: 두유류_QC공정도(2025).xlsx) -> 구 연도 괄호 제거 후 새 날짜 부여
    stem_no_yr = re.sub(r"\(\s*20[12]\d\s*\)", "", stem).strip()

    # 4) 번호로 시작하는 기준서 (예: 1. 작업장기준서.pdf)
    m_lead = re.match(r"^(\d+\.?\s*)(.*)$", stem_no_yr)
    if m_lead:
        prefix_num = m_lead.group(1).strip()
        if not prefix_num.endswith("."):
            prefix_num += "."
        return f"{prefix_num} ({short_d}){m_lead.group(2).strip()}{ext}"

    return f"({short_d}){stem_no_yr}{ext}"


def _normalize_doc_plan_structure(dp: Dict[str, Any], idx: int, eff_date: str, default_code: str, author: str) -> Dict[str, Any]:
    """AI 또는 웹 편집기에서 넘어온 doc_plan 데이터 구조를 방어적으로 정규화하여 PDF/XLSX 조판 오류 원천 차단"""
    dp.setdefault("plan_id", f"DOC-{idx}")
    dp["include"] = bool(dp.get("include", dp.get("track", "DIRECT") == "DIRECT"))
    dp["track"] = str(dp.get("track") or "DIRECT").upper()
    dp["doc_code"] = str(dp.get("doc_code") or default_code).strip()
    dp["rev_date"] = str(dp.get("rev_date") or eff_date).strip()

    # 개정이력표 정규화 (5열: 개정일자, 개정번호, 사유, 작성자, 승인자)
    raw_rev_rows = dp.get("rev_history_rows")
    norm_rev_rows: List[List[str]] = []
    if isinstance(raw_rev_rows, list):
        for r in raw_rev_rows:
            if isinstance(r, list) and any(str(x).strip() for x in r):
                cells = [str(x or "").strip() for x in r[:5]]
                cells += [""] * max(0, 5 - len(cells))
                norm_rev_rows.append(cells)
    if not norm_rev_rows:
        norm_rev_rows = [[dp["rev_date"], str(dp.get("next_rev") or "개정"), str(dp.get("change_highlight") or "기준서 개정"), author, "이양규"]]
    dp["rev_history_rows"] = norm_rev_rows

    # 공정도 스펙 정규화
    fspec = dp.get("flowchart_spec")
    if not isinstance(fspec, dict):
        fspec = {}
    ccp_box = fspec.get("ccp_summary_box")
    if isinstance(ccp_box, str):
        fspec["ccp_summary_box"] = [ln.strip() for ln in ccp_box.splitlines()]
    elif isinstance(ccp_box, list):
        fspec["ccp_summary_box"] = [str(x or "") for x in ccp_box]
    else:
        fspec["ccp_summary_box"] = []

    raw_nodes = fspec.get("nodes") if isinstance(fspec.get("nodes"), list) else []
    norm_nodes = []
    for n_i, nd in enumerate(raw_nodes, 1):
        if not isinstance(nd, dict):
            continue
        norm_nodes.append({
            "id": str(nd.get("id") or f"n{n_i}"),
            "step_no": str(nd.get("step_no") or f"#{n_i}"),
            "name": str(nd.get("name") or ""),
            "sub": str(nd.get("sub") or nd.get("ccp_tag") or ""),
            "col": float(nd.get("col") or 1),
            "row": float(nd.get("row") or n_i),
            "dx": float(nd.get("dx") or 0),
            "dy": float(nd.get("dy") or 0),
            "is_ccp": bool(nd.get("is_ccp")),
        })
    fspec["nodes"] = norm_nodes
    raw_edges = fspec.get("edges") if isinstance(fspec.get("edges"), list) else []
    fspec["edges"] = [
        {"from": str(ed.get("from", "")), "to": str(ed.get("to", "")), "mid_offset": float(ed.get("mid_offset") or 0)}
        for ed in raw_edges if isinstance(ed, dict) and ed.get("from") and ed.get("to")
    ]
    dp["flowchart_spec"] = fspec

    # 본문 섹션 & 표 열 개수 정합성 정규화
    raw_secs = dp.get("sections") if isinstance(dp.get("sections"), list) else []
    norm_secs = []
    for sec in raw_secs:
        if not isinstance(sec, dict):
            continue
        hdrs = [str(h or "").strip() for h in (sec.get("table_headers") or []) if isinstance(sec.get("table_headers"), list)]
        t_rows = []
        if hdrs and isinstance(sec.get("table_rows"), list):
            ncols = len(hdrs)
            for r in sec.get("table_rows"):
                if isinstance(r, list):
                    c_list = [str(c if c is not None else "").strip() for c in r[:ncols]]
                    c_list += [""] * max(0, ncols - len(c_list))
                    t_rows.append(c_list)
        norm_secs.append({
            "section_title": str(sec.get("section_title") or ""),
            "old_text": str(sec.get("old_text") or ""),
            "body_text": str(sec.get("body_text") or sec.get("new_text") or ""),
            "table_headers": hdrs,
            "table_rows": t_rows,
        })
    dp["sections"] = norm_secs
    return dp


def _parse_page_spec_indices(spec_str: str, total_pages: int) -> List[int]:
    """'1-2, 7-15' 형태의 유지 페이지 지정을 0-based 페이지 인덱스 배열로 변환"""
    if not spec_str or total_pages <= 0:
        return []
    s = str(spec_str).strip().upper()
    if s in ("NONE", "0", "-", "없음"):
        return []
    if s == "ALL":
        return list(range(total_pages))
    out: List[int] = []
    for part in re.split(r"[,;\s]+", s):
        if not part:
            continue
        if "-" in part or "~" in part:
            ab = re.split(r"[\-~]", part, maxsplit=1)
            try:
                a_i = max(1, int(ab[0]))
                b_i = min(total_pages, int(ab[1]))
                for p in range(a_i, b_i + 1):
                    if (p - 1) not in out:
                        out.append(p - 1)
            except Exception:
                continue
        else:
            try:
                p = int(part)
                if 1 <= p <= total_pages and (p - 1) not in out:
                    out.append(p - 1)
            except Exception:
                continue
    return out


def _wrap_rl_text(c_obj, text: str, font_name: str, font_size: float, max_w: float) -> List[str]:
    out: List[str] = []
    for raw_ln in str(text or "").split("\n"):
        s = raw_ln.strip()
        if not s:
            out.append("")
            continue
        cur = ""
        for ch in s:
            cand = cur + ch
            if c_obj.stringWidth(cand, font_name, font_size) <= max_w or not cur:
                cur = cand
            else:
                out.append(cur)
                cur = ch
        if cur:
            out.append(cur)
    return out or [""]


def _draw_yonsei_header_box(c_obj, header_meta: Dict[str, str]) -> float:
    """연세유업 아산공장 표준 4분할 상단 머리글 박스 작도"""
    w, h = RL_A4
    x0, x3 = 36.0, w - 36.0
    y_top = h - 30.0
    row_h = 19.5
    y_bot = y_top - row_h * 3

    x1 = x0 + 148.0
    x2 = x3 - 196.0
    x2_sub = x2 + 62.0

    corp_nm = header_meta.get("corp_name") or "연세대학교 연세유업"
    doc_sec = header_meta.get("doc_section") or "HACCP 관리기준서"
    dept_sc = header_meta.get("dept_scope") or "전 체"
    m_top = header_meta.get("main_title_top") or "HACCP"
    m_bot = header_meta.get("main_title_bot") or "관리기준서"
    doc_cd = header_meta.get("doc_code") or "YS-HACCP(공통)"
    est_d = header_meta.get("est_date") or "2015-05-01"
    rev_d = header_meta.get("rev_date") or now_kst().strftime("%Y-%m-%d")

    c_obj.setStrokeColorRGB(0.08, 0.08, 0.08)
    c_obj.setLineWidth(1.1)
    c_obj.rect(x0, y_bot, x3 - x0, row_h * 3, stroke=1, fill=0)

    c_obj.setLineWidth(0.6)
    c_obj.line(x1, y_bot, x1, y_top)
    c_obj.line(x2, y_bot, x2, y_top)
    c_obj.line(x2_sub, y_bot, x2_sub, y_top - row_h)
    for r_i in (1, 2):
        yy = y_top - row_h * r_i
        c_obj.line(x0, yy, x1, yy)
        c_obj.line(x2, yy, x3, yy)

    c_obj.setFillColorRGB(0.03, 0.03, 0.03)
    c_obj.setFont(FONT_KR_VEC, 9.3)
    c_obj.drawCentredString((x0 + x1) / 2, y_top - row_h * 1 + 5.8, str(corp_nm)[:20])
    c_obj.drawCentredString((x0 + x1) / 2, y_top - row_h * 2 + 5.8, str(doc_sec)[:20])
    c_obj.drawCentredString((x0 + x1) / 2, y_top - row_h * 3 + 5.8, str(dept_sc)[:18])

    c_obj.setFont(FONT_KR_VEC, 14.0)
    c_obj.drawCentredString((x1 + x2) / 2, y_top - 24.0, str(m_top)[:16])
    c_obj.drawCentredString((x1 + x2) / 2, y_top - 45.5, str(m_bot)[:16])

    c_obj.setFont(FONT_KR_VEC, 9.8)
    c_obj.drawCentredString((x2 + x3) / 2, y_top - row_h * 1 + 5.8, str(doc_cd)[:24])
    c_obj.setFont(FONT_KR_VEC, 9.0)
    c_obj.drawCentredString((x2 + x2_sub) / 2, y_top - row_h * 2 + 5.8, "제정일자")
    c_obj.drawCentredString((x2_sub + x3) / 2, y_top - row_h * 2 + 5.8, _fmt_kr_header_date(est_d))
    c_obj.drawCentredString((x2 + x2_sub) / 2, y_top - row_h * 3 + 5.8, "개정일자")
    c_obj.drawCentredString((x2_sub + x3) / 2, y_top - row_h * 3 + 5.8, _fmt_kr_header_date(rev_d))
    return y_bot


def _draw_6col_flowchart_vector_page(c_obj, header_meta: Dict[str, str], flow_spec: Dict[str, Any]):
    """아산공장 한글 표준 6열 제조공정도(박스·#번호·교차화살표·우하단 CCP 요약상자) 벡터 작도"""
    y_hdr_bot = _draw_yonsei_header_box(c_obj, header_meta)
    w, _ = RL_A4
    x_left, x_right = 36.0, w - 36.0

    sec_title = str(flow_spec.get("section_title") or "3-1. 제조공정도")
    prod_cap = str(flow_spec.get("product_caption") or "")

    c_obj.setFillColorRGB(0.05, 0.05, 0.05)
    c_obj.setFont(FONT_KR_VEC, 10.3)
    c_obj.drawString(x_left + 4.0, y_hdr_bot - 17.5, sec_title[:70])
    if prod_cap:
        c_obj.setFont(FONT_KR_VEC, 8.6)
        c_obj.drawString(x_left + 14.0, y_hdr_bot - 32.5, prod_cap[:88])
        frame_top = y_hdr_bot - 42.0
    else:
        frame_top = y_hdr_bot - 27.0

    frame_bot = 34.0
    frame_h = frame_top - frame_bot
    frame_w = x_right - x_left

    c_obj.setStrokeColorRGB(0.08, 0.08, 0.08)
    c_obj.setLineWidth(1.0)
    c_obj.rect(x_left, frame_bot, frame_w, frame_h, stroke=1, fill=0)

    nodes = flow_spec.get("nodes") or []
    edges = flow_spec.get("edges") or []
    ccp_lines = flow_spec.get("ccp_summary_box") or []

    max_row = max([float(n.get("row", 1)) for n in nodes] + [10.0])
    rows_span = max(10.0, min(16.0, max_row))
    pad_top, pad_bot = 22.0, 20.0
    step_y = (frame_h - pad_top - pad_bot) / rows_span
    col_w = frame_w / 6.15
    box_w = min(64.0, col_w - 19.5)
    box_h = min(33.5, step_y * 0.72)

    node_geom: Dict[str, Dict[str, Any]] = {}
    for n in nodes:
        nid = str(n.get("id", "")).strip()
        if not nid:
            continue
        col_f = max(0.7, min(6.3, float(n.get("col", 1))))
        row_f = max(0.7, min(rows_span + 0.5, float(n.get("row", 1))))
        dx_pt = float(n.get("dx", 0)) * 0.62
        dy_pt = -float(n.get("dy", 0)) * 0.62

        cx = x_left + 16.0 + (col_f - 0.5) * col_w + dx_pt
        cy = frame_top - pad_top - (row_f - 0.5) * step_y + dy_pt
        node_geom[nid] = {
            "cx": cx, "cy": cy,
            "bx": cx - box_w / 2, "by": cy - box_h / 2,
            "bw": box_w, "bh": box_h,
            "col": col_f, "row": row_f, "raw": n,
        }

    def _arrow_tip(tx: float, ty: float, direction: str):
        sz = 3.4
        p = c_obj.beginPath()
        p.moveTo(tx, ty)
        if direction == "down":
            p.lineTo(tx - sz, ty + sz * 1.45)
            p.lineTo(tx + sz, ty + sz * 1.45)
        elif direction == "up":
            p.lineTo(tx - sz, ty - sz * 1.45)
            p.lineTo(tx + sz, ty - sz * 1.45)
        elif direction == "right":
            p.lineTo(tx - sz * 1.45, ty + sz)
            p.lineTo(tx - sz * 1.45, ty - sz)
        elif direction == "left":
            p.lineTo(tx + sz * 1.45, ty + sz)
            p.lineTo(tx + sz * 1.45, ty - sz)
        p.close()
        c_obj.setFillColorRGB(0.08, 0.08, 0.08)
        c_obj.drawPath(p, stroke=0, fill=1)

    c_obj.setStrokeColorRGB(0.1, 0.1, 0.1)
    c_obj.setLineWidth(0.85)
    for ed in edges:
        g1 = node_geom.get(str(ed.get("from", "")))
        g2 = node_geom.get(str(ed.get("to", "")))
        if not g1 or not g2:
            continue
        x1, y1 = g1["cx"], g1["cy"]
        x2, y2 = g2["cx"], g2["cy"]
        bw, bh = g1["bw"], g1["bh"]
        mid_off = float(ed.get("mid_offset", 0)) * 0.62

        if abs(x1 - x2) < 6.0:
            if y1 > y2:
                c_obj.line(x1, g1["by"], x2, g2["by"] + bh)
                _arrow_tip(x2, g2["by"] + bh, "down")
            else:
                c_obj.line(x1, g1["by"] + bh, x2, g2["by"])
                _arrow_tip(x2, g2["by"], "up")
        elif abs(y1 - y2) < 8.0:
            if x2 > x1:
                c_obj.line(g1["bx"] + bw, y1, g2["bx"], y2)
                _arrow_tip(g2["bx"], y2, "right")
            else:
                c_obj.line(g1["bx"], y1, g2["bx"] + bw, y2)
                _arrow_tip(g2["bx"] + bw, y2, "left")
        elif g2["col"] == g1["col"] + 1 and g1["row"] >= rows_span - 1.5 and g2["row"] <= 2.0:
            gutter_x = (g1["bx"] + bw + g2["bx"]) / 2 + mid_off
            bot_y = max(frame_bot + 6.0, g1["by"] - 7.5)
            c_obj.line(x1, g1["by"], x1, bot_y)
            c_obj.line(x1, bot_y, gutter_x, bot_y)
            c_obj.line(gutter_x, bot_y, gutter_x, y2)
            c_obj.line(gutter_x, y2, g2["bx"], y2)
            _arrow_tip(g2["bx"], y2, "right")
        else:
            if x2 < x1:
                target_stem_y = g2["by"] + bh + min(8.0, (step_y - bh) * 0.42) + mid_off
                # 목표 지점이 출발 박스보다 상단이면 출발 박스 윗면(by + bh)에서 출발해 자기 박스 관통 방지
                sy = (g1["by"] + bh) if target_stem_y > g1["cy"] else g1["by"]
                c_obj.line(x1, sy, x1, target_stem_y)
                c_obj.line(x1, target_stem_y, x2, target_stem_y)
                _arrow_tip(x2, target_stem_y, "left")
            else:
                going_up = y2 > g1["cy"]
                sy = (g1["by"] + bh) if going_up else g1["by"]
                stem_y = (sy + min(7.0, (step_y - bh) * 0.4) if going_up else sy - min(7.0, (step_y - bh) * 0.4)) + mid_off
                c_obj.line(x1, sy, x1, stem_y)
                c_obj.line(x1, stem_y, g2["bx"] - 7.5, stem_y)
                c_obj.line(g2["bx"] - 7.5, stem_y, g2["bx"] - 7.5, y2)
                c_obj.line(g2["bx"] - 7.5, y2, g2["bx"], y2)
                _arrow_tip(g2["bx"], y2, "right")

    for _, g in node_geom.items():
        n = g["raw"]
        bx, by, bw, bh = g["bx"], g["by"], g["bw"], g["bh"]
        sub_txt = str(n.get("sub") or n.get("ccp_tag") or "").strip()
        is_ccp = bool(n.get("is_ccp")) or ("CCP" in sub_txt.upper()) or ("CCP" in str(n.get("name", "")).upper())

        if is_ccp:
            c_obj.setFillColorRGB(0.94, 0.97, 1.0)
            c_obj.setStrokeColorRGB(0.0, 0.2, 0.48)
            c_obj.setLineWidth(1.25)
        else:
            c_obj.setFillColorRGB(1.0, 1.0, 1.0)
            c_obj.setStrokeColorRGB(0.1, 0.1, 0.1)
            c_obj.setLineWidth(0.8)
        c_obj.rect(bx, by, bw, bh, stroke=1, fill=1)

        step_no = str(n.get("step_no", "")).strip()
        if step_no:
            c_obj.setFillColorRGB(0.18, 0.18, 0.18)
            c_obj.setFont(FONT_KR_VEC, 6.1)
            c_obj.drawRightString(bx - 2.0, by + bh - 8.2, step_no[:7])

        lines_in: List[Tuple[str, float]] = []
        for lp in _wrap_rl_text(c_obj, str(n.get("name", "")), FONT_KR_VEC, 7.1, bw - 5.0):
            if lp:
                lines_in.append((lp, 7.1))
        if sub_txt:
            for sp in _wrap_rl_text(c_obj, sub_txt, FONT_KR_VEC, 6.0, bw - 4.0):
                if sp:
                    lines_in.append((sp, 6.0))
        lines_in = lines_in[:3] or [("", 7.0)]
        tot_lh = sum(fs + 1.8 for _, fs in lines_in)
        cur_ty = g["cy"] + tot_lh / 2 - lines_in[0][1] + 1.5
        if is_ccp:
            c_obj.setFillColorRGB(0.0, 0.14, 0.38)
        else:
            c_obj.setFillColorRGB(0.05, 0.05, 0.05)
        for txt_l, fs in lines_in:
            c_obj.setFont(FONT_KR_VEC, fs)
            c_obj.drawCentredString(g["cx"], cur_ty, txt_l)
            cur_ty -= (fs + 1.8)

    if ccp_lines:
        ccp_x = x_left + 16.0 + 3.16 * col_w
        ccp_y = frame_top - pad_top - 4.45 * step_y
        c_obj.setFillColorRGB(0.05, 0.05, 0.05)
        for line_s in ccp_lines[:16]:
            s_clean = str(line_s or "").strip()
            if not s_clean:
                ccp_y -= 5.0
                continue
            fs_c = 7.7 if s_clean.upper().startswith("CCP-") else 7.0
            c_obj.setFont(FONT_KR_VEC, fs_c)
            for w_ln in _wrap_rl_text(c_obj, s_clean, FONT_KR_VEC, fs_c, col_w * 2.2):
                if ccp_y < frame_bot + 14.0:
                    break
                c_obj.drawString(ccp_x, ccp_y, w_ln)
                ccp_y -= 9.8


def _render_standard_tables_to_pdf_bytes(
    header_meta: Dict[str, str],
    rev_history_rows: List[List[str]],
    sections: List[Dict[str, Any]],
    flowchart_spec: Optional[Dict[str, Any]] = None,
    approval_box: Optional[Dict[str, str]] = None,
) -> bytes:
    """개정이력표 + 6열 제조공정도(선택) + 표준 기준서 표/조항 섹션을 다중 페이지 벡터 PDF로 조판"""
    if not REPORTLAB_INSTALLED:
        raise RuntimeError("서버에 reportlab 패키지가 설치되어 있지 않습니다. requirements.txt 에 reportlab 을 추가해 주세요.")

    global FONT_KR_VEC
    FONT_KR_VEC = ensure_embedded_korean_pdf_font()

    buf = io.BytesIO()
    c_obj = rl_canvas.Canvas(buf, pagesize=RL_A4)
    w, _ = RL_A4
    x_left, x_right = 36.0, w - 36.0
    usable_w = x_right - x_left
    y_min = 42.0

    cur_y = _draw_yonsei_header_box(c_obj, header_meta) - 16.0

    def _new_page(sec_label: str = ""):
        nonlocal cur_y
        c_obj.showPage()
        h_copy = dict(header_meta)
        if sec_label:
            h_copy["doc_section"] = sec_label[:20]
        cur_y = _draw_yonsei_header_box(c_obj, h_copy) - 18.0

    def _draw_grid_table(headers: List[str], rows: List[List[str]], col_weights: Optional[List[float]] = None, sec_lbl: str = ""):
        nonlocal cur_y
        ncols = max(1, len(headers))
        if not col_weights or len(col_weights) != ncols:
            weights = [1.0] * ncols
            if ncols >= 3 and headers[0] in ("No", "No.", "번호", "개정번호", "구분"):
                weights[0] = 0.48
        else:
            weights = col_weights
        w_sum = sum(weights) or 1.0
        col_ws = [(wt / w_sum) * usable_w for wt in weights]

        def _paint_row(cells: List[str], is_hdr: bool = False):
            nonlocal cur_y
            fs = 8.4 if is_hdr else 8.0
            padded_cells = [str(x or "") for x in cells[:ncols]] + [""] * max(0, ncols - len(cells))
            wrapped_cols = [
                _wrap_rl_text(c_obj, padded_cells[i], FONT_KR_VEC, fs, max(24.0, col_ws[i] - 8.0))
                for i in range(ncols)
            ]
            max_lines = max(len(lines_c) for lines_c in wrapped_cols)
            row_h = max(18.0, max_lines * (fs + 3.0) + 7.0)

            if cur_y - row_h < y_min:
                _new_page(sec_lbl)
                if not is_hdr:
                    _paint_row(headers, is_hdr=True)

            if is_hdr:
                c_obj.setFillColorRGB(0.92, 0.95, 0.99)
                c_obj.rect(x_left, cur_y - row_h, usable_w, row_h, stroke=0, fill=1)

            c_obj.setStrokeColorRGB(0.18, 0.22, 0.28)
            c_obj.setLineWidth(0.65 if is_hdr else 0.5)
            cx = x_left
            for i in range(ncols):
                cw = col_ws[i]
                c_obj.rect(cx, cur_y - row_h, cw, row_h, stroke=1, fill=0)
                c_obj.setFillColorRGB(0.0, 0.12, 0.32) if is_hdr else c_obj.setFillColorRGB(0.05, 0.05, 0.05)
                c_obj.setFont(FONT_KR_VEC, fs)
                ty = cur_y - fs - 4.0
                for ln_s in wrapped_cols[i]:
                    if is_hdr or (ncols <= 2 and i == 0):
                        c_obj.drawCentredString(cx + cw / 2, ty, ln_s)
                    else:
                        c_obj.drawString(cx + 4.0, ty, ln_s)
                    ty -= (fs + 3.0)
                cx += cw
            cur_y -= row_h

        _paint_row(headers, is_hdr=True)
        for r in rows:
            _paint_row(r, is_hdr=False)
        cur_y -= 10.0

    # 1. 결재선 및 개정이력표 (제·개정 근거 명확화)
    if approval_box:
        appr_headers = ["작성부서 / 작성자", "검토자", "승인자", "시행일자"]
        appr_row = [[
            f"{approval_box.get('dept', '식품안전팀')} {approval_box.get('author', '곽정혁')}",
            approval_box.get("reviewer", "김상원 / 오재필"),
            approval_box.get("approver", "생산본부장 이양규"),
            approval_box.get("effective_date", header_meta.get("rev_date", "")),
        ]]
        c_obj.setFillColorRGB(0.0, 0.15, 0.38)
        c_obj.setFont(FONT_KR_VEC, 9.6)
        c_obj.drawString(x_left, cur_y, "■ 문서 승인 및 제·개정 결재 현황")
        cur_y -= 6.0
        _draw_grid_table(appr_headers, appr_row, [1.1, 1.1, 1.1, 0.9])

    if rev_history_rows:
        c_obj.setFillColorRGB(0.0, 0.15, 0.38)
        c_obj.setFont(FONT_KR_VEC, 9.6)
        c_obj.drawString(x_left, cur_y, "■ 제·개정 이력 (Revision History)")
        cur_y -= 6.0
        _draw_grid_table(
            ["개정일자", "개정번호", "제·개정 사유 및 주요 변경 내용", "작성자", "승인자"],
            rev_history_rows,
            [0.85, 0.55, 2.3, 0.65, 0.85],
        )

    non_empty_sections = [
        s for s in (sections or [])
        if str(s.get("section_title") or "").strip()
        or str(s.get("body_text") or s.get("new_text") or "").strip()
        or (s.get("table_headers") and s.get("table_rows"))
    ]

    # 2. 6열 제조공정도 도형 페이지 (포함된 경우 전용 A4 1면 배정, 후속 섹션이 있을 때만 새 페이지 추가)
    if flowchart_spec and (flowchart_spec.get("nodes") or []):
        c_obj.showPage()
        flow_hdr = dict(header_meta)
        flow_hdr["doc_section"] = str(flowchart_spec.get("header_section") or header_meta.get("doc_section") or "제조공정설명서")
        _draw_6col_flowchart_vector_page(c_obj, flow_hdr, flowchart_spec)
        if non_empty_sections:
            _new_page(header_meta.get("doc_section", ""))

    # 3. 본문 개정 섹션 및 표준 표
    for sec in non_empty_sections:
        stitle = str(sec.get("section_title") or "").strip()
        sbody = str(sec.get("body_text") or sec.get("new_text") or "").strip()
        t_hdrs = sec.get("table_headers") or []
        t_rows = sec.get("table_rows") or []

        if cur_y < y_min + 65.0:
            _new_page(stitle)

        if stitle:
            c_obj.setFillColorRGB(0.0, 0.15, 0.38)
            c_obj.setFont(FONT_KR_VEC, 10.2)
            c_obj.drawString(x_left, cur_y, stitle[:76])
            cur_y -= 14.5

        if sbody:
            c_obj.setFillColorRGB(0.06, 0.06, 0.06)
            c_obj.setFont(FONT_KR_VEC, 8.6)
            for p_ln in _wrap_rl_text(c_obj, sbody, FONT_KR_VEC, 8.6, usable_w - 6.0):
                if cur_y < y_min + 14.0:
                    _new_page(stitle)
                    c_obj.setFont(FONT_KR_VEC, 8.6)
                c_obj.drawString(x_left + 3.0, cur_y, p_ln)
                cur_y -= 12.2
            cur_y -= 5.0

        if t_hdrs and t_rows:
            _draw_grid_table([str(h) for h in t_hdrs], [[str(c) for c in r] for r in t_rows], sec_lbl=stitle)

    c_obj.showPage()
    c_obj.save()
    return buf.getvalue()


def compile_revision_target_artifact(doc_plan: Dict[str, Any], common_meta: Dict[str, str]) -> Tuple[bytes, str, List[str]]:
    """
    단일 개정 대상 문서(PDF 또는 QC공정도 .xlsx)를 최종 바이너리로 조립하고 추출 페이지 텍스트를 함께 반환:
    - PDF: 보존 지정된 기존 원본 PDF 페이지(평면도·용수공정도 등) 무손실 추출 + 신규 벡터 조판 페이지 정밀 병합
    - XLSX: 표준 OpenXML 엑셀 시트 생성
    """
    eff_date = str(doc_plan.get("rev_date") or common_meta.get("effective_date") or now_kst().strftime("%Y-%m-%d")).strip()
    def_code = str(common_meta.get("default_doc_code") or "YS-HACCP(공통)").strip()
    author_nm = str(common_meta.get("author") or "곽정혁").strip()
    dp = _normalize_doc_plan_structure(dict(doc_plan), 1, eff_date, def_code, author_nm)

    target_name = str(dp.get("new_file_name") or dp.get("orig_file_name") or "개정기준서.pdf").strip()
    is_xlsx = target_name.lower().endswith(".xlsx") or str(dp.get("output_format", "")).lower() == "xlsx"

    if is_xlsx:
        sheets_to_build: List[Tuple[str, List[List[str]]]] = []
        for idx, sec in enumerate(dp.get("sections") or [], 1):
            sh_title = str(sec.get("section_title") or f"QC공정도_{idx}")[:31]
            hdrs = [str(x) for x in (sec.get("table_headers") or ["공정번호", "공정명", "관리항목", "관리기준", "점검주기", "담당"])]
            rows = [[str(c) for c in r] for r in (sec.get("table_rows") or [])]
            sheets_to_build.append((sh_title, [hdrs] + rows))
        if not sheets_to_build:
            sheets_to_build.append(("QC공정도", [["개정일자", "개정사유"], [eff_date, common_meta.get("reason_summary", "")]]))
        raw_xlsx = build_pure_xlsx_bytes(sheets_to_build)
        pages_txt = extract_xlsx_sheets_as_pages(raw_xlsx)
        return raw_xlsx, "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet", pages_txt

    doc_cd = str(dp.get("doc_code") or def_code)
    is_fssc_reg = doc_cd.upper().startswith("YS-") and "HACCP" not in doc_cd.upper()
    header_meta = {
        "corp_name": dp.get("corp_name") or "연세대학교 연세유업",
        "doc_section": dp.get("doc_section") or ("표준규정" if is_fssc_reg else "HACCP 관리기준서"),
        "dept_scope": dp.get("dept_scope") or "전 체",
        "main_title_top": dp.get("main_title_top") or ("FSSC 22000" if is_fssc_reg else "HACCP"),
        "main_title_bot": dp.get("main_title_bot") or ("표준규정" if is_fssc_reg else "관리기준서"),
        "doc_code": doc_cd,
        "est_date": dp.get("est_date") or "2015-05-01",
        "rev_date": eff_date,
    }
    rev_rows = dp.get("rev_history_rows") or [[
        eff_date,
        str(dp.get("next_rev") or "개정"),
        common_meta.get("reason_summary") or "공정·인증 변경 사항 반영",
        author_nm,
        common_meta.get("approver") or "이양규",
    ]]
    appr_box = {
        "dept": common_meta.get("dept") or "식품안전팀",
        "author": author_nm,
        "reviewer": common_meta.get("reviewer") or "김상원 / 오재필",
        "approver": common_meta.get("approver") or "생산본부장 이양규",
        "effective_date": eff_date,
    }

    gen_pdf_bytes = _render_standard_tables_to_pdf_bytes(
        header_meta=header_meta,
        rev_history_rows=rev_rows,
        sections=dp.get("sections") or [],
        flowchart_spec=dp.get("flowchart_spec") if dp.get("has_flowchart") else None,
        approval_box=appr_box,
    )

    orig_fid = str(dp.get("orig_file_id") or "").strip()
    keep_before_spec = str(dp.get("keep_pages_before") or "").strip()
    keep_after_spec = str(dp.get("keep_pages_after") or "").strip()

    if PYPDF_INSTALLED and PdfWriter is not None and orig_fid and (keep_before_spec or keep_after_spec):
        orig_bytes, _ = download_drive_file_bytes(orig_fid)
        if orig_bytes and orig_bytes[:4] == b"%PDF":
            try:
                orig_reader = PdfReader(io.BytesIO(orig_bytes))
                gen_reader = PdfReader(io.BytesIO(gen_pdf_bytes))
                tot_orig = len(orig_reader.pages)
                writer = PdfWriter()

                before_idxs = _parse_page_spec_indices(keep_before_spec, tot_orig)
                after_idxs = [i for i in _parse_page_spec_indices(keep_after_spec, tot_orig) if i not in before_idxs]

                for p_i in before_idxs:
                    writer.add_page(orig_reader.pages[p_i])
                for gp in gen_reader.pages:
                    writer.add_page(gp)
                for p_i in after_idxs:
                    writer.add_page(orig_reader.pages[p_i])

                out_b = io.BytesIO()
                writer.write(out_b)
                merged_bytes = out_b.getvalue()
                return merged_bytes, "application/pdf", extract_pdf_pages_text_from_bytes(merged_bytes)
            except Exception:
                pass

    return gen_pdf_bytes, "application/pdf", extract_pdf_pages_text_from_bytes(gen_pdf_bytes)


def _xml_esc_cell(val: Any) -> str:
    s = re.sub(r"[\x00-\x08\x0B\x0C\x0E-\x1F]", "", str(val if val is not None else ""))
    return (
        s.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
        .replace("'", "&apos;")
    )


def _xlsx_col_letter(col_idx_1based: int) -> str:
    res = ""
    n = col_idx_1based
    while n > 0:
        n, rem = divmod(n - 1, 26)
        res = chr(65 + rem) + res
    return res


def build_pure_xlsx_bytes(sheets: List[Tuple[str, List[List[Any]]]]) -> bytes:
    """외부 패키지 의존성 없는 표준 OpenXML(.xlsx) 생성기 (마스터 문서관리대장·개정이력대장 및 QC공정도용)"""
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        ct_lines = [
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
            '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">',
            '  <Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>',
            '  <Default Extension="xml" ContentType="application/xml"/>',
            '  <Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>',
            '  <Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>',
        ]
        for i in range(1, len(sheets) + 1):
            ct_lines.append(
                f'  <Override PartName="/xl/worksheets/sheet{i}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
            )
        ct_lines.append("</Types>")
        zf.writestr("[Content_Types].xml", "\n".join(ct_lines))

        zf.writestr(
            "_rels/.rels",
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">\n'
            '  <Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>\n'
            '</Relationships>',
        )

        zf.writestr(
            "xl/styles.xml",
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">\n'
            '  <fonts count="2">\n'
            '    <font><sz val="10"/><name val="맑은 고딕"/></font>\n'
            '    <font><b/><sz val="10.5"/><color rgb="FFFFFFFF"/><name val="맑은 고딕"/></font>\n'
            '  </fonts>\n'
            '  <fills count="3">\n'
            '    <fill><patternFill patternType="none"/></fill>\n'
            '    <fill><patternFill patternType="gray125"/></fill>\n'
            '    <fill><patternFill patternType="solid"><fgColor rgb="FF002659"/></patternFill></fill>\n'
            '  </fills>\n'
            '  <borders count="2">\n'
            '    <border><left/><right/><top/><bottom/><diagonal/></border>\n'
            '    <border><left style="thin"/><right style="thin"/><top style="thin"/><bottom style="thin"/><diagonal/></border>\n'
            '  </borders>\n'
            '  <cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>\n'
            '  <cellXfs count="3">\n'
            '    <xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>\n'
            '    <xf numFmtId="0" fontId="1" fillId="2" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment vertical="center" wrapText="1"/></xf>\n'
            '    <xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1"><alignment vertical="center" wrapText="1"/></xf>\n'
            '  </cellXfs>\n'
            '</styleSheet>',
        )

        wb_sheets: List[str] = []
        wb_rels = [
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">',
            '  <Relationship Id="rIdStyles" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>',
        ]

        for idx, (raw_title, matrix) in enumerate(sheets, 1):
            clean_t = re.sub(r'[:\\/?*\[\]]', "_", str(raw_title or f"Sheet{idx}"))[:31] or f"Sheet{idx}"
            wb_sheets.append(f'    <sheet name="{_xml_esc_cell(clean_t)}" sheetId="{idx}" r:id="rId{idx}"/>')
            wb_rels.append(
                f'  <Relationship Id="rId{idx}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{idx}.xml"/>'
            )

            max_cols = max([len(r) for r in matrix] + [1])
            cols_xml = ["  <cols>"]
            for c_i in range(1, max_cols + 1):
                w_est = 14
                for r in matrix[:80]:
                    if c_i - 1 < len(r):
                        w_est = max(w_est, min(54, len(str(r[c_i - 1] or "")) * 2 + 4))
                cols_xml.append(f'    <col min="{c_i}" max="{c_i}" width="{w_est}" customWidth="1"/>')
            cols_xml.append("  </cols>")

            rows_xml = ["  <sheetData>"]
            for r_i, row in enumerate(matrix, 1):
                st_id = "1" if r_i == 1 else "2"
                cells = [
                    f'<c r="{_xlsx_col_letter(c_i)}{r_i}" s="{st_id}" t="inlineStr"><is><t>{_xml_esc_cell(val)}</t></is></c>'
                    for c_i, val in enumerate(row, 1)
                ]
                rows_xml.append(f'    <row r="{r_i}">{"".join(cells)}</row>')
            rows_xml.append("  </sheetData>")

            zf.writestr(
                f"xl/worksheets/sheet{idx}.xml",
                '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
                '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">\n'
                + "\n".join(cols_xml) + "\n" + "\n".join(rows_xml) + "\n</worksheet>",
            )

        wb_rels.append("</Relationships>")
        zf.writestr("xl/_rels/workbook.xml.rels", "\n".join(wb_rels))
        zf.writestr(
            "xl/workbook.xml",
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
            'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">\n'
            '  <sheets>\n' + "\n".join(wb_sheets) + "\n  </sheets>\n</workbook>",
        )
    return buf.getvalue()


def _build_plant_compliance_baseline_digest() -> Tuple[str, List[Dict[str, Any]]]:
    """사내 [DB] 보유 인허가·인증, [텍스트인덱스] 현행 기준서 본문 발췌, [개정이력대장] 최근 개정 내역을 요약하여 고시 대조 기준선 생성"""
    all_files, _, _ = load_entire_drive_workspace(force=False)
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    lic_certs = sorted({
        f"{f.get('kw')}: {f.get('rtitle') or f.get('name')}"
        for f in all_files
        if f.get("root_cat") in ("인허가 서류", "인증서") and f.get("kw") not in ("", "기타", "매뉴얼")
    })

    std_pool = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_ai_corpus(f.get("name", ""))
    ]
    latest_stds = select_active_and_upcoming_docs(std_pool, infer_general_doc_slot)

    std_lines: List[str] = []
    for d in latest_stds[:65]:
        ent = idx_store.get(d["id"])
        pages = (ent or {}).get("pages") or []
        head_txt = " ".join(pages[:3])[:420] if pages else ""
        eff_note = f" [시행예정:{d['effective_date_iso']}]" if d.get("is_future_effective") else ""
        std_lines.append(f"- 파일ID:{d['id']} | 경로:{d.get('folder_path')} | 파일명:{d['name']}{eff_note} | 본문요약:{head_txt}")

    rev_lines: List[str] = []
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        rv_recs = list(reversed(rows_to_records(api_call_with_retry(tabs["rev_history"].get_all_values))))[:15]
        for r in rv_recs:
            rev_lines.append(f"- [{r.get('개정시행일')}] {r.get('적용품목_체계')} / {r.get('신버전파일명')}: {r.get('개정사유요약')}")
    except Exception:
        pass

    digest = (
        "[아산공장 보유 인허가·인증 실물 현황]\n" + "\n".join(lic_certs[:40]) + "\n\n"
        f"[아산공장 공장인증범위 및 핵심기준 요약]\n{KNOWLEDGE_BASE.get('공장현재인증현황', '')}\n\n"
        "[최근 기준서 제·개정 완료 이력]\n" + ("\n".join(rev_lines) if rev_lines else "- 최근 자동개정 이력 없음") + "\n\n"
        "[현행 사내 기준서·선행요건·FSSC 규정 목록 및 본문 요약]\n" + "\n".join(std_lines)
    )
    return digest, latest_stds


def execute_monthly_regulatory_scan(custom_notice_text: str = "") -> Dict[str, Any]:
    """
    월 1회 정기(또는 수동/붙여넣기) 식약처 법령·고시 스캔 + 아산공장 현행 기준서([텍스트인덱스])·개정이력 자동 대조:
    - applicability_code: ACTION_NEEDED(개정 필요) | ALREADY_APPLIED(기반영 완료) | NOT_APPLICABLE(해당 없음)
    """
    api_key = _clean_gemini_api_key()
    if not api_key:
        raise RuntimeError("GEMINI_API_KEY 가 설정되지 않았습니다.")

    today_s = now_kst().strftime("%Y-%m-%d")
    prev_state = _get_sys_state_value("REGULATORY_MONITOR_STATE") or {}
    dismissed_map: Dict[str, str] = prev_state.get("dismissed_map") or {}

    plant_digest, latest_stds = _build_plant_compliance_baseline_digest()
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    scraped_snippets: List[str] = []
    if custom_notice_text.strip():
        scraped_snippets.append(f"[담당자 직접 입력 고시·공문 원문]\n{custom_notice_text.strip()[:8000]}")
    else:
        mfds_urls = [
            "https://www.mfds.go.kr/brd/m_207/list.do",
            "https://www.mfds.go.kr/brd/m_211/list.do",
        ]
        for u in mfds_urls:
            try:
                r_w = requests.get(u, headers={"User-Agent": "Mozilla/5.0"}, timeout=6)
                if r_w.status_code == 200 and r_w.text:
                    titles = re.findall(r'title="([^"]{8,120})"', r_w.text)
                    food_hits = [
                        t for t in dict.fromkeys(titles)
                        if any(k in t for k in ("식품", "축산", "안전관리인증", "HACCP", "표시", "유가공", "우유", "알레르기", "기준", "규격"))
                    ][:12]
                    if food_hits:
                        scraped_snippets.append(f"[{u} 최근 게시 제목]\n" + "\n".join(f"- {x}" for x in food_hits))
            except Exception:
                pass

    model_slug = _resolve_gemini_model(api_key)
    prompt = f"""오늘 날짜는 {today_s} 입니다.
연세유업 아산공장 식품안전팀을 위해 최근 식약처(MFDS) 주요 법령·고시 개정·행정예고(식품의 기준 및 규격[식품공전], 식품 및 축산물 안전관리인증기준[HACCP 고시], 식품등의 표시기준 등) 2~4건을 도출하되,
무조건 개정하라고 권고하지 말고 반드시 아래 **[아산공장 실물 인허가·현행 기준서·개정이력 현황]**과 대조하여 우리 공장에 실제 적용 대상인지, 이미 현행 기준서에 반영되어 있는지를 엄격히 판정하십시오.

{chr(10).join(scraped_snippets) if scraped_snippets else "(웹 검색 지식을 활용하여 최근 식약처 주요 고시·행정예고 개정 사항을 도출하십시오.)"}

{plant_digest[:18000]}

[3단계 적합성 판정 규칙]
- "ACTION_NEEDED": 아산공장 보유 인허가/생산품목에 해당하며 현행 기준서에 미반영되었거나 기준 수치가 달라 개정이 필요한 경우
- "ALREADY_APPLIED": 아산공장 현행 기준서(또는 시행예정본/최근 개정이력)에 이미 동일하거나 더 엄격한 기준으로 수록되어 추가 개정이 불필요한 경우
- "NOT_APPLICABLE": 아산공장이 생산하지 않는 식품유형/업종이거나 보유 설비·공정과 무관하여 적용 대상이 아닌 경우

반드시 아래 JSON 형식으로만 응답하십시오:
{{
  "checked_date": "{today_s}",
  "overall_note": "이번 달 법령·고시 점검 및 아산공장 현행 기준서 대조 총평 1줄",
  "alerts": [
    {{
      "id": "REG-01",
      "law_name": "고시·법령명 (예: 식품 및 축산물 안전관리인증기준 고시)",
      "status_badge": "행정예고 또는 개정고시",
      "effective_date": "시행(예정)일 (예: 2027-01-01 또는 확인 필요)",
      "summary": "고시 핵심 개정 내용 1~2문장 요약",
      "applicability_code": "ACTION_NEEDED 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE",
      "applicability_reason": "아산공장 인허가·품목 및 현행 기준서와 대조한 구체적 판정 근거 (1~2문장)",
      "matched_internal_file": "대조한 사내 현행 기준서 실제 파일명 (없으면 빈문자열)",
      "matched_internal_quote": "해당 사내 기준서에 적힌 관련 원문 핵심어 4~15자 (형광펜 탐색용, 없으면 빈문자열)",
      "impacted_targets": ["선행요건", "우유", "원액두유"],
      "suggested_scope": "선행요건",
      "suggested_reason": "개정 필요 시 제·개정 입력창에 바로 넘길 구체적 개정 반영 지시문"
    }}
  ]
}}"""

    parsed_res: Dict[str, Any] = {}
    for use_search_tool in (True, False):
        try:
            payload: Dict[str, Any] = {
                "contents": [{"role": "user", "parts": [{"text": prompt}]}],
            }
            if use_search_tool and not custom_notice_text.strip():
                payload["tools"] = [{"google_search": {}}]
            else:
                payload["generationConfig"] = {"responseMimeType": "application/json"}

            r = requests.post(
                f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:generateContent?key={api_key}",
                json=payload,
                timeout=42,
            )
            r.encoding = "utf-8"
            if r.status_code != 200:
                continue
            cands = (r.json() or {}).get("candidates") or []
            if not cands:
                continue
            txt = "".join(str(p.get("text") or "") for p in (cands[0].get("content", {}).get("parts") or []))
            m_j = re.search(r"\{.*\}", txt.strip(), re.DOTALL)
            if m_j:
                parsed_res = json.loads(m_j.group(0))
                if parsed_res.get("alerts"):
                    break
        except Exception:
            continue

    enriched_alerts: List[Dict[str, Any]] = []
    for i, al in enumerate(parsed_res.get("alerts") or [], 1):
        al_id = str(al.get("id") or f"REG-{i:02d}")
        sig_key = _clean_match_str(f"{al.get('law_name', '')}_{al.get('effective_date', '')}")[:40] or al_id
        m_fname = str(al.get("matched_internal_file") or "").strip()
        m_quote = str(al.get("matched_internal_quote") or "").strip()

        matched_fid, matched_real_nm, matched_vurl, matched_page = "", "", "", 1
        if m_fname:
            mf_c = _clean_match_str(re.sub(r"\.(?:pdf|xlsx)$", "", m_fname, flags=re.IGNORECASE))
            hit_doc = next((d for d in latest_stds if mf_c and (mf_c in _clean_match_str(d["name"]) or _clean_match_str(re.sub(r"\.(?:pdf|xlsx)$", "", d["name"], flags=re.IGNORECASE)) in mf_c)), None)
            if hit_doc:
                matched_fid = hit_doc["id"]
                matched_real_nm = hit_doc["name"]
                matched_vurl = hit_doc.get("webViewLink", "")
                pages_l = (idx_store.get(matched_fid) or {}).get("pages") or []
                if pages_l and m_quote:
                    mp_list, _ = search_pages_in_index_entry(pages_l, m_quote)
                    if mp_list:
                        matched_page = mp_list[0]

        app_code = str(al.get("applicability_code") or "ACTION_NEEDED").upper()
        if app_code not in ("ACTION_NEEDED", "ALREADY_APPLIED", "NOT_APPLICABLE"):
            app_code = "ACTION_NEEDED"

        al.update({
            "id": al_id,
            "sig_key": sig_key,
            "applicability_code": app_code,
            "matched_file_id": matched_fid,
            "matched_internal_file": matched_real_nm or m_fname,
            "matched_view_url": matched_vurl,
            "matched_page": matched_page,
            "staff_decision": dismissed_map.get(sig_key, ""),
        })
        enriched_alerts.append(al)

    order_rank = {"ACTION_NEEDED": 0, "ALREADY_APPLIED": 1, "NOT_APPLICABLE": 2}
    enriched_alerts.sort(key=lambda x: (1 if x.get("staff_decision") else 0, order_rank.get(x.get("applicability_code"), 0)))

    state_obj = {
        "last_checked_at": now_kst().strftime("%Y-%m-%d %H:%M:%S"),
        "last_checked_ts": time.time(),
        "overall_note": parsed_res.get("overall_note") or f"{today_s} 기준 식약처 고시 및 아산공장 현행 기준서 대조 완료",
        "alerts": enriched_alerts,
        "dismissed_map": dismissed_map,
    }
    _upsert_sys_state_value("REGULATORY_MONITOR_STATE", state_obj)
    return state_obj


def run_deterministic_and_ai_quality_gate(
    common_meta: Dict[str, str],
    doc_plans: List[Dict[str, Any]],
) -> Dict[str, Any]:
    """
    [Step 4] 최종 적용 전 5대 교차 품질검증 게이트:
    1) 공정도 #번호·공정명 <-> 가공방법표 / 위해요소분석표 1:1 일치 검증
    2) CCP 한계기준(온도·시간·메쉬·과산화수소) 다중 문서·요약상자 일치 검증
    3) 신규/변경 모니터링 일보 <-> 10·11장 기록유지 보관목록 등재 검증
    4) 전 문서 머리글 품목코드(YS-HACCP(...)) · 개정일자 · 개정이력표(작성자: 곽정혁) 통일성 검증
    5) 6열 공정도 도형 좌표 겹침 및 연결 끊김(고립 박스) 정밀 검사 + AI 심사원 최종 문맥 점검
    """
    expected_code = str(common_meta.get("default_doc_code") or "").strip()
    expected_date = str(common_meta.get("effective_date") or "").strip()
    expected_author = str(common_meta.get("author") or "곽정혁").strip()

    norm_plans = [
        _normalize_doc_plan_structure(dict(d), i + 1, expected_date, expected_code, expected_author)
        for i, d in enumerate(doc_plans or [])
    ]
    active_docs = [d for d in norm_plans if d.get("include", True) and d.get("track", "DIRECT") == "DIRECT"]

    checks: List[Dict[str, Any]] = []

    # 검증 4: 전 문서 머리글 코드 · 개정일자 · 개정이력표 작성자 통일성
    hdr_mismatches = []
    for d in active_docs:
        fn = str(d.get("new_file_name") or d.get("orig_file_name") or "")
        if fn.lower().endswith(".xlsx"):
            continue
        dc = str(d.get("doc_code") or "").strip()
        rd = str(d.get("rev_date") or expected_date).strip()
        is_haccp_prod = str(d.get("folder_path", "")).startswith("기준서")
        if is_haccp_prod and expected_code and dc != expected_code:
            hdr_mismatches.append(f"{fn}: 머리글 코드 '{dc}' ≠ 기준 '{expected_code}'")
        if expected_date and rd != expected_date:
            hdr_mismatches.append(f"{fn}: 머리글 개정일자 '{rd}' ≠ 시행일 '{expected_date}'")
        rev_rows = d.get("rev_history_rows") or []
        if not rev_rows or not any(expected_author in " ".join(str(c) for c in r) for r in rev_rows):
            hdr_mismatches.append(f"{fn}: 개정이력표 내 작성자('{expected_author}') 또는 개정행 누락")

    checks.append({
        "check_id": "CHK_HEADER_REV",
        "title": "전 문서 머리글 코드 · 개정일자 · 개정이력표 통일성",
        "status": "FAIL" if hdr_mismatches else "PASS",
        "detail": " / ".join(hdr_mismatches) if hdr_mismatches else f"전체 개정 문서 머리글({expected_code or '표준코드'})·개정일자({expected_date}) 및 개정이력(작성: {expected_author}) 일치 확인",
        "auto_fixable": bool(hdr_mismatches),
    })

    # 검증 1 & 5: 6열 제조공정도 도형 연결성·겹침 및 가공방법표 #번호 정합성
    flow_issues = []
    step_sync_issues = []
    flow_doc = next((d for d in active_docs if d.get("has_flowchart") and (d.get("flowchart_spec") or {}).get("nodes")), None)
    if flow_doc:
        fspec = flow_doc.get("flowchart_spec") or {}
        nodes = fspec.get("nodes") or []
        edges = fspec.get("edges") or []
        n_ids = {str(n.get("id", "")) for n in nodes if n.get("id")}
        connected = set()
        for ed in edges:
            u, v = str(ed.get("from", "")), str(ed.get("to", ""))
            if u in n_ids and v in n_ids:
                connected.add(u)
                connected.add(v)
        isolated = [f"{n.get('step_no', '')} {n.get('name', '')}".strip() for n in nodes if len(nodes) > 1 and str(n.get("id", "")) not in connected]
        if isolated:
            flow_issues.append(f"화살표 미연결 박스: {', '.join(isolated[:4])}")

        seen_slots: Dict[Tuple[int, int], Tuple[str, float, float]] = {}
        for n in nodes:
            slot_rc = (round(float(n.get("col", 1)) * 2), round(float(n.get("row", 1)) * 2))
            lbl_n = f"{n.get('step_no', '')} {n.get('name', '')}".strip()
            cur_dx, cur_dy = float(n.get("dx", 0)), float(n.get("dy", 0))
            if slot_rc in seen_slots:
                prev_lbl, prev_dx, prev_dy = seen_slots[slot_rc]
                if abs(cur_dx - prev_dx) < 12 and abs(cur_dy - prev_dy) < 12:
                    flow_issues.append(f"박스 좌표 중첩: [{prev_lbl}] ↔ [{lbl_n}]")
            seen_slots[slot_rc] = (lbl_n, cur_dx, cur_dy)

        flow_step_nos = [str(n.get("step_no", "")).strip() for n in nodes if str(n.get("step_no", "")).strip().startswith("#")]
        all_sec_text = " ".join(json.dumps(d.get("sections") or [], ensure_ascii=False) for d in active_docs)
        missing_steps = [sn for sn in flow_step_nos if sn not in all_sec_text]
        if missing_steps and len(missing_steps) <= len(flow_step_nos):
            step_sync_issues.append(f"공정도 공정번호 중 하위 가공방법/위해분석 표 미반영: {', '.join(missing_steps[:6])}")

    checks.append({
        "check_id": "CHK_FLOW_GEOM",
        "title": "6열 제조공정도 도형 좌표 중첩 및 화살표 연결 무결성",
        "status": "FAIL" if flow_issues else "PASS",
        "detail": " / ".join(flow_issues) if flow_issues else ("제조공정도 전 박스 화살표 연결 및 격자 간격 정상" if flow_doc else "해당 개정 건 내 공정도 도형 변경 없음 (기존 도면 유지)"),
        "auto_fixable": bool(flow_issues),
    })

    checks.append({
        "check_id": "CHK_STEP_SYNC",
        "title": "공정도(#번호) ↔ 공정별 가공방법 · 위해요소분석 표 1:1 정합성",
        "status": "WARN" if step_sync_issues else "PASS",
        "detail": " / ".join(step_sync_issues) if step_sync_issues else "공정도 단계 번호와 본문 가공방법·위해분석 표 항목 정합성 양호",
        "auto_fixable": bool(step_sync_issues),
    })

    # 검증 2: CCP 한계기준 다중 표기 수치 정합성
    ccp_issues = []
    if flow_doc:
        ccp_box_txt = " ".join(str(x) for x in ((flow_doc.get("flowchart_spec") or {}).get("ccp_summary_box") or []))
        plan_docs = [d for d in active_docs if "HACCP" in str(d.get("orig_file_name", "")).upper() or "PLAN" in str(d.get("orig_file_name", "")).upper()]
        if ccp_box_txt and plan_docs:
            plan_txt = " ".join(json.dumps(d.get("sections") or [], ensure_ascii=False) for d in plan_docs)
            temps_in_flow = set(re.findall(r"\d{2,3}\s*[~\-]\s*\d{2,3}\s*℃", ccp_box_txt.replace(" ", "")))
            for tp in temps_in_flow:
                if tp not in plan_txt.replace(" ", ""):
                    ccp_issues.append(f"공정도 요약상자 온도 기준('{tp}')이 HACCP PLAN 본문 표에서 확인되지 않음")

    checks.append({
        "check_id": "CHK_CCP_LIMITS",
        "title": "중요관리점(CCP) 한계기준 다중 문서·요약상자 수치 일치성",
        "status": "FAIL" if ccp_issues else "PASS",
        "detail": " / ".join(ccp_issues) if ccp_issues else "공정도 CCP 요약상자 및 HACCP PLAN 한계기준·모니터링 수치 일치 확인",
        "auto_fixable": bool(ccp_issues),
    })

    # 검증 3: 신규 모니터링·검증 일보 <-> 10·11장 기록유지 보관목록 연쇄 등재 확인
    rec_issues = []
    full_draft_str = " ".join(json.dumps(d.get("sections") or [], ensure_ascii=False) for d in active_docs)
    mentioned_logs = set(re.findall(r"[가-힣A-Za-z0-9\s]{2,18}(?:일보|점검표|성적서|보고서)", full_draft_str))
    mentioned_logs = {re.sub(r"\s+", " ", x).strip() for x in mentioned_logs if len(x.strip()) >= 4}
    rec_sec_str = ""
    for d in active_docs:
        for sec in (d.get("sections") or []):
            if any(k in str(sec.get("section_title", "")) for k in ("기록", "보관", "보존")):
                rec_sec_str += " " + json.dumps(sec, ensure_ascii=False)
    if rec_sec_str and mentioned_logs:
        unlisted = [lg for lg in list(mentioned_logs)[:8] if lg.replace(" ", "") not in rec_sec_str.replace(" ", "") and "일보" in lg]
        if unlisted:
            rec_issues.append(f"본문 언급 일보 중 기록유지(보관기간) 표 미등재 의심: {', '.join(unlisted[:4])}")

    checks.append({
        "check_id": "CHK_RECORD_SYNC",
        "title": "신규·변경 일보 명칭의 기록유지(보관기간) 목록표 연쇄 등재",
        "status": "WARN" if rec_issues else "PASS",
        "detail": " / ".join(rec_issues) if rec_issues else "본문 모니터링 일보 및 기록유지 보관기간 목록 정합성 확인",
        "auto_fixable": bool(rec_issues),
    })

    # AI 심사원 종합 문맥·법규 모의심사 코멘트
    ai_review_note = "규칙 기반 5대 정합성 스캔 완료."
    try:
        draft_digest = json.dumps(
            [
                {
                    "file": d.get("new_file_name"),
                    "doc_code": d.get("doc_code"),
                    "rev_date": d.get("rev_date"),
                    "sections": d.get("sections"),
                    "ccp_summary": (d.get("flowchart_spec") or {}).get("ccp_summary_box") if d.get("has_flowchart") else None,
                }
                for d in active_docs
            ],
            ensure_ascii=False,
        )[:16000]
        ai_p = (
            f"당신은 식약처 HACCP 및 FSSC 22000 선임심사원입니다. 연세유업 아산공장의 다음 기준서 개정 초안을 최종 배포하기 전, "
            f"문서 간 모순·누락·법적 기준 충돌이 없는지 3문장 이내로 핵심 심사 총평만 간결하게 작성하십시오.\n"
            f"[개정 사유]: {common_meta.get('reason_summary', '')}\n[초안 요약]:\n{draft_digest}"
        )
        ai_review_note = gemini_generate_json_or_text([{"text": ai_p}], temperature=0.05, timeout_sec=28) or ai_review_note
    except Exception:
        pass

    fail_cnt = sum(1 for c in checks if c["status"] == "FAIL")
    warn_cnt = sum(1 for c in checks if c["status"] == "WARN")
    return {
        "passed": (fail_cnt == 0),
        "fail_count": fail_cnt,
        "warn_count": warn_cnt,
        "checked_at": now_kst().strftime("%Y-%m-%d %H:%M:%S"),
        "checks": checks,
        "ai_auditor_comment": ai_review_note,
    }


# --- 탭 5 FastAPI 요청 모델 & 엔드포인트 ---
class RevParseCertPayload(BaseModel):
    file_name: str
    mime_type: str = "application/pdf"
    base64_data: str


class RevRegScanPayload(BaseModel):
    custom_notice_text: str = ""


class RevGeneratePlanPayload(BaseModel):
    target_scope: str
    donor_scope: str = "두유"
    revision_type: str = "공정·인증 변경"
    effective_date: str
    author: str = "곽정혁"
    dept: str = "식품안전팀"
    reviewer: str = "김상원 / 오재필"
    approver: str = "생산본부장 이양규"
    reason_text: str


class RevPreviewDocPayload(BaseModel):
    common_meta: Dict[str, str]
    doc_plan: Dict[str, Any]


class RevQualityVerifyPayload(BaseModel):
    common_meta: Dict[str, str]
    doc_plans: List[Dict[str, Any]]


class RevSimulateQaPayload(BaseModel):
    question: str
    common_meta: Dict[str, str]
    doc_plans: List[Dict[str, Any]]


class RevApplyPayload(BaseModel):
    common_meta: Dict[str, str]
    doc_plans: List[Dict[str, Any]]
    quality_summary: str = "PASS"
    staff_confirmed: bool = False


@app.get("/api/cron/monthly-regulatory")
def api_cron_monthly_regulatory():
    state = execute_monthly_regulatory_scan("")
    return {"ok": True, "state": state}


@app.get("/api/revision/overview")
def api_revision_overview(auto_scan_if_due: bool = False, _user: Dict[str, Any] = Depends(require_user)):
    all_files, subfolders_map, _ = load_entire_drive_workspace(force=False)
    std_files = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_ai_corpus(f.get("name", ""))
    ]
    latest_stds = group_latest_with_history(std_files, infer_general_doc_slot)

    haccp_products = sorted({
        f["folder_path"].split(">")[1].strip()
        for f in latest_stds
        if f.get("root_cat") == "기준서" and ">" in f.get("folder_path", "")
    }) or ["원액두유", "두유", "우유", "멸균유", "발효유", "음료", "환자식", "집유장"]

    reg_state = _get_sys_state_value("REGULATORY_MONITOR_STATE") or {}
    last_ts = float(reg_state.get("last_checked_ts") or 0.0)
    is_due = (time.time() - last_ts) > (30 * 86400)
    if auto_scan_if_due and is_due:
        try:
            reg_state = execute_monthly_regulatory_scan("")
            is_due = False
        except Exception:
            pass

    history_rows: List[Dict[str, str]] = []
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        history_rows = list(reversed(rows_to_records(api_call_with_retry(tabs["rev_history"].get_all_values))))[:100]
    except Exception:
        pass

    return {
        "ok": True,
        "today_iso": now_kst().strftime("%Y-%m-%d"),
        "default_author": "곽정혁",
        "haccp_products": haccp_products,
        "regulatory_state": reg_state,
        "regulatory_scan_due": is_due,
        "revision_history": history_rows,
        "subfolders_by_cat": subfolders_map,
        "reportlab_ready": REPORTLAB_INSTALLED,
    }


class RevRegDecisionPayload(BaseModel):
    sig_key: str
    decision: str = "검토완료(현행유지)"


@app.post("/api/revision/regulatory-scan")
def api_revision_regulatory_scan(body: RevRegScanPayload, _user: Dict[str, Any] = Depends(require_user)):
    state = execute_monthly_regulatory_scan(body.custom_notice_text)
    return {"ok": True, "regulatory_state": state}


@app.post("/api/revision/regulatory-decision")
def api_revision_regulatory_decision(body: RevRegDecisionPayload, user: Dict[str, Any] = Depends(require_user)):
    st = _get_sys_state_value("REGULATORY_MONITOR_STATE") or {"alerts": [], "dismissed_map": {}}
    d_map = st.get("dismissed_map") or {}
    if body.decision and body.decision.strip():
        d_map[body.sig_key] = f"{body.decision.strip()} ({user.get('name', '')} · {now_kst().strftime('%m-%d')})"
    else:
        d_map.pop(body.sig_key, None)
    st["dismissed_map"] = d_map
    for al in (st.get("alerts") or []):
        if al.get("sig_key") == body.sig_key:
            al["staff_decision"] = d_map.get(body.sig_key, "")
    order_rank = {"ACTION_NEEDED": 0, "ALREADY_APPLIED": 1, "NOT_APPLICABLE": 2}
    st["alerts"] = sorted(
        st.get("alerts") or [],
        key=lambda x: (1 if x.get("staff_decision") else 0, order_rank.get(x.get("applicability_code"), 0)),
    )
    _upsert_sys_state_value("REGULATORY_MONITOR_STATE", st)
    return {"ok": True, "regulatory_state": st}


@app.post("/api/revision/parse-cert")
def api_revision_parse_cert(body: RevParseCertPayload, _user: Dict[str, Any] = Depends(require_user)):
    clean_b64 = body.base64_data.split(",", 1)[1] if "," in body.base64_data[:80] else body.base64_data
    raw_b = base64.b64decode(clean_b64)
    prompt = (
        "업로드된 식품안전/HACCP/FSSC 인증서(또는 변경승인서)에서 기준서 개정에 필요한 핵심 변경 정보를 추출하여 JSON으로만 답하십시오.\n"
        '{"detected_scope": "원액두유/두유/우유/멸균유/발효유/음료/환자식 중 가장 가까운 품목명", '
        '"cert_title": "인증서 제목", "effective_date": "YYYY-MM-DD", '
        '"draft_reason": "기준서 개정이력 및 AI 분석창에 바로 넣을 구체적 변경·인증 내역 요약 (인증품목, 유형, 추가 공정 등)"}'
    )
    eff_mime = body.mime_type or ("application/pdf" if body.file_name.lower().endswith(".pdf") else "image/jpeg")
    parts: List[Dict[str, Any]] = [
        {"text": prompt},
        {"inline_data": {"mime_type": eff_mime, "data": base64.b64encode(raw_b).decode("ascii")}},
    ]
    res_txt = gemini_generate_json_or_text(parts, json_mode=True, temperature=0.05)
    m = re.search(r"\{.*\}", res_txt.strip(), re.DOTALL)
    parsed = json.loads(m.group(0)) if m else {}
    return {"ok": True, "parsed": parsed}


@app.post("/api/revision/generate-plan")
def api_revision_generate_plan(body: RevGeneratePlanPayload, _user: Dict[str, Any] = Depends(require_user)):
    if not body.reason_text.strip():
        raise HTTPException(status_code=400, detail="개정 사유 또는 추가된 공정·인증 내용을 입력해 주세요.")

    all_files, subfolders_map, _ = load_entire_drive_workspace(force=False)
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    valid_stds = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_ai_corpus(f.get("name", ""))
    ]
    latest_stds = group_latest_with_history(valid_stds, infer_general_doc_slot)

    scope = body.target_scope.strip()
    donor = body.donor_scope.strip()
    default_code = PRODUCT_DOC_CODE_MAP.get(scope, f"YS-HACCP({scope[:4]})")

    target_candidates: List[Dict[str, Any]] = []
    donor_excerpts: List[str] = []
    prp_fssc_candidates: List[Dict[str, Any]] = []

    for f in latest_stds:
        fp = str(f.get("folder_path", ""))
        rc = str(f.get("root_cat", ""))
        nm = str(f.get("name", ""))
        if scope == "선행요건" and rc == "선행요건":
            target_candidates.append(f)
        elif scope == "FSSC22000" and rc == "FSSC22000":
            target_candidates.append(f)
        elif rc == "기준서" and f"> {scope}" in fp:
            target_candidates.append(f)
        elif rc in ("선행요건", "FSSC22000"):
            prp_fssc_candidates.append(f)

        if donor and donor != scope and rc == "기준서" and f"> {donor}" in fp:
            ent = idx_store.get(f["id"])
            if ent and ent.get("pages"):
                joined_d = " ".join(ent["pages"][:10])[:2600]
                donor_excerpts.append(f"[기검증 참조 품목({donor}) — {nm}]\n{joined_d}")

    target_context_blocks: List[str] = []
    for tf in sorted(target_candidates, key=lambda x: extract_leading_num(x["name"]))[:10]:
        ent = idx_store.get(tf["id"])
        p_cnt = len(ent["pages"]) if (ent and ent.get("pages")) else 1
        p_sample = "\n".join([f"(p.{i+1}) {t[:500]}" for i, t in enumerate((ent or {}).get("pages", [])[:8]) if t])
        folder_id = (tf.get("parents") or [""])[0]
        target_context_blocks.append(
            f"- 파일ID: {tf['id']} | 폴더ID: {folder_id} | 경로: {tf['folder_path']} | 총페이지: {p_cnt}p | 파일명: {tf['name']}\n  발췌:\n{p_sample[:2200]}"
        )

    related_context_blocks: List[str] = []
    for rf in prp_fssc_candidates[:45]:
        folder_id = (rf.get("parents") or [""])[0]
        related_context_blocks.append(f"- 파일ID: {rf['id']} | 폴더ID: {folder_id} | 경로: {rf['folder_path']} | 파일명: {rf['name']}")

    fallback_folder_id = ""
    fallback_folder_path = f"기준서 > {scope}"
    for sf in subfolders_map.get("기준서", []):
        if sf.get("name") == scope:
            fallback_folder_id = sf["id"]
            fallback_folder_path = sf["path"]
            break
    if not fallback_folder_id and subfolders_map.get("선행요건"):
        fallback_folder_id = subfolders_map["선행요건"][0]["id"]

    prompt = f"""당신은 연세유업 아산공장 식품안전팀(담당자: {body.author})의 HACCP · 선행요건 · FSSC 22000 통합 기준서 제·개정 설계 엔진입니다.
아래 개정 요청에 따라 3층위(품목별 HACCP 기준서 · 공통 선행요건 · FSSC 22000/QC공정도) 연쇄 개정안과 6열 제조공정도 벡터 작도 스펙을 JSON으로 생성하십시오.

[개정 기본 정보]
- 적용 대상 체계/품목: {scope} (표준 머리글 코드: {default_code})
- 동일 설비 기검증 문구 참조 품목: {donor or '없음'}
- 개정 구분: {body.revision_type}
- 개정 시행일자: {body.effective_date}
- 작성자 / 검토자 / 승인자: {body.dept} {body.author} / {body.reviewer} / {body.approver}
- 개정 사유 및 변경 내용: {body.reason_text}

[현행 대상 품목/체계 등록 문서 현황 (제품설명서·원재료위해요소분석은 원천 제외)]
{chr(10).join(target_context_blocks) if target_context_blocks else "(현행 폴더 문서 없음 — 신규 표준 문서 세트로 구성)"}

[기검증 타 품목({donor}) 실제 사내 문구·한계기준 참조 원문]
{chr(10).join(donor_excerpts[:4]) if donor_excerpts else "(참조 품목 발췌 없음)"}

[연계 검토 가능한 사내 선행요건 · FSSC 22000 · QC공정도 목록]
{chr(10).join(related_context_blocks)}

[설계 절대 원칙]
1. **사내 기검증 문구 이식**: 임의의 어색한 문장을 창작하지 말고, 위 현행 문서 및 참조 품목({donor})의 실제 용어·설비명·호기별 한계기준·일보 명칭을 그대로 이식하여 품목 코드(`{default_code}`)와 개정일자(`{body.effective_date}`)를 일괄 통일하십시오.
2. **2트랙 분리**:
   - `track: "DIRECT"`: 품질안전/HACCP 소관 직접 개정 문서(품목 기준서 `1. 팀의구성`, `3. 제조공정설명서`, `5. 제조공정 위해요소분석`, `6. HACCP PLAN`, 직접 연관된 `선행요건 기준서`, 해당 품목 `QC공정도.xlsx`, `YS-품질-...` 규정 중 실제 수정이 필요한 문서 2~5건).
   - `track: "ADVISORY"`: 타 부서 주관 FSSC 규정(`YS-생관-...`, `YS-지원-...`, `YS-관리-...`, `YS-원유-...` 등) 중 연쇄 개정이 필요하거나 기존 오기재 정정이 필요한 항목은 협조 요청 초안으로 분류하십시오.
3. **기존 도면·원본 페이지 보존(`keep_pages_after`)**: 원본 PDF 뒤쪽에 변경 없는 참고 도면(예: 용수처리 공정도, 평면도 등)이 있는 문서는 `keep_pages_after`에 페이지 범위(예: `"13-15"` 또는 없으면 `""`)를 지정하십시오.
4. **6열 제조공정도(`has_flowchart: true`)**: `3. 제조공정설명서`(공정 변경 시)에는 아산공장 표준 6열 격자(`col`: 1=원료/전처리, 2=살균·멸균·충전·포장 주공정, 3=부원료/폐기분기, 4=정제수/용수, 5=내포장재 입고~포장지멸균, 6=외포장재 입고~보관, `row`: 1~11) 노드(`nodes`), 화살표(`edges`), 우하단 `ccp_summary_box` 문자열 배열을 정확히 구성하십시오. 공정도 `#번호`는 동일 문서의 `공정별 가공방법` 표 및 `5. 위해요소분석` 표와 1:1 일치해야 하며, `6. HACCP PLAN`에 추가된 일보는 반드시 `10. 기록유지(보관기간)` 표에도 함께 등재하십시오.

반드시 아래 JSON 스키마로만 응답하십시오:
{{
  "impact_summary": "이번 변경으로 인한 3층위 연쇄 개정 핵심 요약 (2문장)",
  "follow_up_notes": [
    "현장 후속 조치 참고 알림 1 (예: 스마트 일보 서식 추가 안내)",
    "현장 후속 조치 참고 알림 2 (예: 작업자 변경 교육 및 현장 게시물 교체, 변경인증 여부)"
  ],
  "doc_plans": [
    {{
      "plan_id": "DOC-1",
      "include": true,
      "track": "DIRECT",
      "output_format": "pdf",
      "orig_file_id": "위 목록의 실제 파일ID (신규면 빈문자열)",
      "orig_file_name": "기존 실제 파일명",
      "folder_id": "위 목록의 실제 폴더ID",
      "folder_path": "실제 폴더 경로",
      "doc_code": "{default_code}",
      "doc_section": "머리글 좌측 중단 표기명 (예: 제조공정설명서 ( 1 ) / HACCP PLAN)",
      "dept_scope": "전 체",
      "est_date": "2015-05-01",
      "rev_date": "{body.effective_date}",
      "next_rev": "개정번호 (예: 개정 또는 Rev.8)",
      "keep_pages_before": "",
      "keep_pages_after": "",
      "change_highlight": "이 문서에서 바뀌는 핵심 요약 1줄",
      "old_excerpt": "변경 전 기존 기준 요약",
      "new_excerpt": "변경 후 반영 기준 요약",
      "rev_history_rows": [
        ["{body.effective_date}", "개정", "구체적 개정 조항 및 사유", "{body.author}", "이양규"]
      ],
      "has_flowchart": false,
      "flowchart_spec": {{
        "section_title": "3-1. 제조공정도",
        "product_caption": "<해당 품목 대표 제품명>",
        "nodes": [
          {{"id": "n1", "step_no": "#1", "name": "공정명", "sub": "", "col": 1, "row": 1, "dx": 0, "dy": 0, "is_ccp": false}}
        ],
        "edges": [
          {{"from": "n1", "to": "n2", "mid_offset": 0}}
        ],
        "ccp_summary_box": [
          "CCP-1B 유액멸균",
          "135~150℃, 30~45초"
        ]
      }},
      "sections": [
        {{
          "section_title": "장/절 제목 (예: 3-2. 공정별 가공방법 / 6. HACCP PLAN / 10. 기록유지 및 보관기간)",
          "old_text": "기존 내용 요약",
          "body_text": "개정 본문 설명 문구",
          "table_headers": ["컬럼1", "컬럼2", "컬럼3"],
          "table_rows": [
            ["값1", "값2", "값3"]
          ]
        }}
      ]
    }}
  ],
  "advisory_requests": [
    {{
      "target_dept": "타 주관부서명",
      "doc_name": "관련 YS-... 규정명",
      "reason": "연쇄 개정 협조 또는 기존 오기재 정정 요청 사유"
    }}
  ]
}}"""

    res_txt = gemini_generate_json_or_text([{"text": prompt}], json_mode=True, temperature=0.05, timeout_sec=55)
    m = re.search(r"\{.*\}", res_txt.strip(), re.DOTALL)
    plan_data = json.loads(m.group(0)) if m else {}

    file_by_id = {f["id"]: f for f in all_files}
    norm_list: List[Dict[str, Any]] = []
    for idx, raw_dp in enumerate(plan_data.get("doc_plans") or [], 1):
        dp = _normalize_doc_plan_structure(dict(raw_dp), idx, body.effective_date, default_code, body.author.strip() or "곽정혁")
        orig_id = str(dp.get("orig_file_id") or "").strip()
        if orig_id in file_by_id:
            real_f = file_by_id[orig_id]
            dp["orig_file_name"] = real_f["name"]
            dp["folder_path"] = real_f.get("folder_path", dp.get("folder_path", fallback_folder_path))
            dp["folder_id"] = (real_f.get("parents") or [fallback_folder_id])[0]
            dp["orig_view_url"] = real_f.get("webViewLink", f"https://drive.google.com/file/d/{orig_id}/view")
        else:
            dp["orig_file_id"] = ""
            dp["folder_id"] = dp.get("folder_id") or fallback_folder_id
            dp["folder_path"] = dp.get("folder_path") or fallback_folder_path
            dp["orig_view_url"] = ""

        base_nm = dp.get("orig_file_name") or f"{idx}. {scope} 개정기준서.pdf"
        dp["new_file_name"] = _build_revised_filename(base_nm, body.effective_date, str(dp.get("next_rev") or ""))
        dp["rev_date"] = body.effective_date
        norm_list.append(dp)
    plan_data["doc_plans"] = norm_list

    common_meta = {
        "target_scope": scope,
        "donor_scope": donor,
        "revision_type": body.revision_type,
        "effective_date": body.effective_date,
        "author": body.author.strip() or "곽정혁",
        "dept": body.dept.strip() or "식품안전팀",
        "reviewer": body.reviewer.strip() or "김상원 / 오재필",
        "approver": body.approver.strip() or "생산본부장 이양규",
        "reason_summary": body.reason_text.strip(),
        "default_doc_code": default_code,
    }
    return {"ok": True, "common_meta": common_meta, "plan": plan_data}


@app.post("/api/revision/preview-file")
def api_revision_preview_file(body: RevPreviewDocPayload, _user: Dict[str, Any] = Depends(require_user)):
    raw_bytes, mime_t, pages_txt = compile_revision_target_artifact(body.doc_plan, body.common_meta)
    return {
        "ok": True,
        "file_name": body.doc_plan.get("new_file_name") or "미리보기.pdf",
        "mime_type": mime_t,
        "page_count": max(1, len(pages_txt)),
        "base64_data": base64.b64encode(raw_bytes).decode("ascii"),
    }


@app.post("/api/revision/verify-quality")
def api_revision_verify_quality(body: RevQualityVerifyPayload, _user: Dict[str, Any] = Depends(require_user)):
    report = run_deterministic_and_ai_quality_gate(body.common_meta, body.doc_plans)
    return {"ok": True, "report": report}


@app.post("/api/revision/simulate-qa")
def api_revision_simulate_qa(body: RevSimulateQaPayload, _user: Dict[str, Any] = Depends(require_user)):
    q = body.question.strip()
    if not q:
        raise HTTPException(status_code=400, detail="사전 테스트할 질문을 입력해 주세요.")
    active_docs = [d for d in body.doc_plans if d.get("include", True)]
    draft_context = json.dumps(active_docs, ensure_ascii=False)[:22000]
    prompt = (
        f"다음은 곧 현행본으로 배포될 연세유업 아산공장 기준서 개정 초안입니다. "
        f"이 개정 초안이 적용되었다고 가정하고 아래 질문에 정확하고 간결하게 답변하십시오.\n"
        f"[질문]: {q}\n[개정 시행일]: {body.common_meta.get('effective_date', '')}\n[개정 초안 데이터]:\n{draft_context}"
    )
    ans = gemini_generate_json_or_text([{"text": prompt}], temperature=0.05, timeout_sec=32)
    return {"ok": True, "answer": ans}


@app.post("/api/revision/apply")
def api_revision_apply(body: RevApplyPayload, admin_user: Dict[str, Any] = Depends(require_admin)):
    if not body.staff_confirmed:
        raise HTTPException(status_code=400, detail="담당자 최종 검토 확인 체크박스를 먼저 선택해 주세요.")

    target_docs = [d for d in body.doc_plans if d.get("include", True)]
    if not target_docs:
        raise HTTPException(status_code=400, detail="적용할 개정 대상 문서가 선택되지 않았습니다.")

    # 최종 적용 직전 서버 측 교차 품질검증 게이트 재확인 (FAIL 잔존 시 차단)
    qa_gate = run_deterministic_and_ai_quality_gate(body.common_meta, target_docs)
    if not qa_gate["passed"]:
        raise HTTPException(
            status_code=400,
            detail=f"품질검증 필수 항목 불일치({qa_gate['fail_count']}건)가 해소되지 않았습니다. 4단계 원클릭 교정 후 다시 적용해 주세요.",
        )

    rev_batch_id = f"REV-{now_kst().strftime('%Y%m%d-%H%M%S')}"
    approved_at = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    approver_emp = str(admin_user.get("emp_id", ""))
    approver_nm = f"{admin_user.get('name', '')} {admin_user.get('title', '')}".strip()

    applied_results: List[Dict[str, Any]] = []
    db_rows_batch: List[List[str]] = []
    scanned_rows_batch: List[List[str]] = []
    text_idx_rows_batch: List[List[str]] = []
    ledger_rows_batch: List[List[str]] = []

    idx_obj = load_persistent_search_index(force=False)

    for dp in target_docs:
        folder_id = str(dp.get("folder_id") or "").strip()
        if not folder_id:
            roots = resolve_category_root_folders(force=False)
            folder_id = roots.get("기준서") or roots.get("선행요건") or ""
        if not folder_id:
            raise HTTPException(status_code=400, detail=f"{dp.get('new_file_name')}: 업로드 대상 드라이브 폴더를 찾을 수 없습니다.")

        raw_bytes, mime_t, pages_txt = compile_revision_target_artifact(dp, body.common_meta)
        new_fname = str(dp.get("new_file_name") or "개정기준서.pdf").strip()
        folder_path = str(dp.get("folder_path") or "기준서").strip()
        eff_dt_doc = str(dp.get("rev_date") or body.common_meta.get("effective_date") or now_kst().strftime("%Y-%m-%d"))

        # 구버전 원본 보존: existing_file_id 를 넘기지 않고 동일 폴더에 새 버전 파일로 업로드
        up_res = upload_bytes_to_drive(raw_bytes, mime_t, new_fname, folder_id)
        new_fid = up_res["file_id"]
        new_url = up_res["view_url"]

        if pages_txt and not is_excluded_from_ai_corpus(new_fname):
            idx_obj.setdefault("docs", {})[new_fid] = {
                "name": new_fname,
                "folder_path": folder_path,
                "pages": pages_txt,
                "indexed_at": approved_at,
            }
            text_idx_rows_batch.append(_pack_pages_to_sheet_row(new_fid, new_fname, folder_path, approved_at, pages_txt))

        db_rows_batch.append([
            "매뉴얼",
            new_fname,
            str(dp.get("doc_section") or new_fname),
            eff_dt_doc,
            "영구",
            "0",
            str(dp.get("next_rev") or "개정"),
            f"[{rev_batch_id}] {body.common_meta.get('reason_summary', '')[:90]}",
            new_fid,
            new_url,
        ])
        scanned_rows_batch.append([new_fid, new_fname])
        ledger_rows_batch.append([
            rev_batch_id,
            approved_at,
            approver_emp,
            approver_nm,
            str(body.common_meta.get("target_scope") or ""),
            str(body.common_meta.get("revision_type") or "개정"),
            eff_dt_doc,
            str(body.common_meta.get("reason_summary") or ""),
            str(dp.get("doc_section") or new_fname),
            folder_path,
            str(dp.get("orig_file_name") or "(신규제정)"),
            str(dp.get("orig_view_url") or "-"),
            new_fid,
            new_fname,
            new_url,
            f"[전] {str(dp.get('old_excerpt') or '-')[:120]} ➔ [후] {str(dp.get('new_excerpt') or dp.get('change_highlight') or '-')[:160]}",
            f"PASS (경고 {qa_gate['warn_count']}건)",
        ])
        applied_results.append({
            "rev_id": rev_batch_id,
            "file_id": new_fid,
            "file_name": new_fname,
            "view_url": new_url,
            "folder_path": folder_path,
            "pages": len(pages_txt),
        })

    # 단일 시트 세션에서 DB + SCANNED + 텍스트인덱스 + 개정이력대장 일괄 원자적 반영 (API 쿼터 및 타임아웃 방지)
    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        if db_rows_batch:
            api_call_with_retry(tabs["db"].append_rows, db_rows_batch, value_input_option="RAW")
        if scanned_rows_batch:
            api_call_with_retry(tabs["scanned"].append_rows, scanned_rows_batch, value_input_option="RAW")
        if text_idx_rows_batch:
            api_call_with_retry(tabs["text_idx"].append_rows, text_idx_rows_batch, value_input_option="RAW")
        if ledger_rows_batch:
            api_call_with_retry(tabs["rev_history"].append_rows, ledger_rows_batch, value_input_option="RAW")

    idx_obj["updated_at"] = approved_at
    _MEM_CACHE["search_index"] = idx_obj
    _MEM_CACHE["search_index_ts"] = time.time()
    _invalidate_gemini_master_cache()
    invalidate_doc_caches(clear_index=False)

    return {
        "ok": True,
        "rev_id": rev_batch_id,
        "applied_count": len(applied_results),
        "applied_files": applied_results,
    }


@app.get("/api/revision/export-ledger")
def api_revision_export_ledger(auth_token: str = "", x_auth_token: Optional[str] = Header(default=None)):
    require_user(x_auth_token=x_auth_token, auth_token=auth_token)
    all_files, _, _ = load_entire_drive_workspace(force=False)
    std_pool = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
    ]
    latest_stds = group_latest_with_history(std_pool, infer_general_doc_slot)
    latest_stds.sort(key=lambda x: (x.get("root_cat", ""), x.get("folder_path", ""), extract_leading_num(x.get("name", ""))))

    master_matrix: List[List[str]] = [[
        "No.", "문서체계", "보관경로", "현행 최신 문서명", "기준·개정일자", "보존구버전수", "효력상태", "드라이브 뷰어 링크"
    ]]
    for idx, f in enumerate(latest_stds, 1):
        is_fut, eff_iso = inspect_effective_date_status(f.get("name", ""), f.get("folder_path", ""), f.get("issue_date", ""), f.get("modifiedTime", ""))
        st_lbl = f"시행예정 ({eff_iso})" if is_fut else "현행 시행중"
        master_matrix.append([
            str(idx),
            str(f.get("root_cat", "")),
            str(f.get("folder_path", "")),
            str(f.get("name", "")),
            str(f.get("doc_date", "")),
            f"{f.get('older_count', 0)}건",
            st_lbl,
            str(f.get("webViewLink", "")),
        ])

    rev_matrix: List[List[str]] = [REV_HISTORY_COLS]
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_rv = api_call_with_retry(tabs["rev_history"].get_all_values)
        if len(raw_rv) > 1:
            rev_matrix.extend(list(reversed(raw_rv[1:])))
    except Exception:
        pass

    xlsx_bytes = build_pure_xlsx_bytes([
        ("전사 기준서·규정 관리대장", master_matrix),
        ("기준서 제·개정이력대장", rev_matrix),
    ])
    fname_dl = f"연세유업_아산공장_기준서관리대장_개정이력_{now_kst().strftime('%Y%m%d')}.xlsx"
    encoded_fn = urllib.parse.quote(fname_dl)
    return StreamingResponse(
        io.BytesIO(xlsx_bytes),
        media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
        headers={"Content-Disposition": f"attachment; filename*=UTF-8''{encoded_fn}"},
    )


@app.get("/{full_path:path}")
def serve_spa_frontend(full_path: str):
    if full_path.startswith("api/"):
        raise HTTPException(status_code=404, detail=f"API endpoint not found: /{full_path}")
    base_dir = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    for cand in (
        os.path.join(base_dir, "public", "index.html"),
        os.path.join(os.getcwd(), "public", "index.html"),
    ):
        if os.path.isfile(cand):
            return FileResponse(cand, media_type="text/html")
    return HTMLResponse("<h3>public/index.html 파일을 배치해 주세요.</h3>", status_code=404)
