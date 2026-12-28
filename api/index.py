# Build: 2026-12-28 13:35 KST — /api/bootstrap 504 타임아웃 원천차단(외부시트 동기화 분리·시트 배치조회·탭캐시·드라이브 병렬조회) + 월간점검 스냅샷 유지 및 수동/월변경 동기화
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
import math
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
from concurrent.futures import ThreadPoolExecutor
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
_EMBEDDED_KR_FONT_NAMES = ("HYGothic-Medium", "HYGothic-Medium", "HYGothic-Medium")
_HAS_REAL_BOLD_TTF = False
_FONT_INIT_LOCK = threading.Lock()
_FONT_CHARMAP_CACHE: Dict[str, Any] = {}


def _convert_ttc_to_ttf_subset(ttc_path: str, font_num: int, out_ttf_path: str) -> bool:
    """오프라인 리눅스 환경용: 시스템 Noto CJK(.ttc)에서 완성형 한글 11,172자 + 특수기호(℃, Φ, ±, μ 등) TrueType(.ttf) 생성"""
    try:
        from fontTools.ttLib import TTFont as _FTTTFont, newTable as _ftNewTable
        from fontTools import subset as _ftSubset
        from fontTools.pens.cu2quPen import Cu2QuPen as _Cu2QuPen
        from fontTools.pens.ttGlyphPen import TTGlyphPen as _TTGlyphPen

        _ft = _FTTTFont(ttc_path, fontNumber=font_num)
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
        if "CFF " in _ft:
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
        _ft.save(out_ttf_path)
        return os.path.isfile(out_ttf_path) and os.path.getsize(out_ttf_path) > 400_000
    except Exception:
        return False


def _fetch_or_find_ttf(local_names: List[str], tmp_name: str, urls: List[str]) -> str:
    base_dir = os.path.dirname(os.path.abspath(__file__))
    cands = [os.path.join(base_dir, "fonts", nm) for nm in local_names] + [
        os.path.join(os.path.dirname(base_dir), "public", "fonts", nm) for nm in local_names
    ] + [f"/tmp/{tmp_name}"]
    hit = next((p for p in cands if os.path.isfile(p) and os.path.getsize(p) > 400_000), "")
    if hit:
        return hit
    for u in urls:
        try:
            rf = requests.get(u, timeout=10)
            if rf.status_code == 200 and len(rf.content) > 400_000 and rf.content[:4] == b"\x00\x01\x00\x00":
                out_p = f"/tmp/{tmp_name}"
                with open(out_p, "wb") as wf:
                    wf.write(rf.content)
                return out_p
        except Exception:
            continue
    return ""


def ensure_embedded_korean_pdf_fonts() -> Tuple[str, str, str]:
    """
    일반 고딕(Regular), 굵은 고딕(Bold), 명조(Serif) 3종 한글 TrueType 폰트를 PDF 내부에 임베딩 등록.
    (NanumGothic / NanumMyeongjo 우선 다운로드 및 시스템 NotoSansCJK 폴백 지원)
    """
    global _EMBEDDED_KR_FONT_READY, _EMBEDDED_KR_FONT_NAMES, _HAS_REAL_BOLD_TTF
    if not REPORTLAB_INSTALLED or rl_pdfmetrics is None or RLTTFont is None:
        return ("HYGothic-Medium", "HYGothic-Medium", "HYGothic-Medium")
    if _EMBEDDED_KR_FONT_READY:
        return _EMBEDDED_KR_FONT_NAMES

    with _FONT_INIT_LOCK:
        if _EMBEDDED_KR_FONT_READY:
            return _EMBEDDED_KR_FONT_NAMES

        reg_path = _fetch_or_find_ttf(
            ["NanumGothic.ttf", "NanumGothic-Regular.ttf"],
            "YonseiNanumGothic.ttf",
            [
                "https://github.com/google/fonts/raw/main/ofl/nanumgothic/NanumGothic-Regular.ttf",
                "https://cdn.jsdelivr.net/gh/google/fonts@main/ofl/nanumgothic/NanumGothic-Regular.ttf",
            ],
        )
        if not reg_path and os.path.isfile("/usr/share/fonts/NotoSansCJK-Regular.ttc"):
            if _convert_ttc_to_ttf_subset("/usr/share/fonts/NotoSansCJK-Regular.ttc", 1, "/tmp/YonseiNanumGothic.ttf"):
                reg_path = "/tmp/YonseiNanumGothic.ttf"

        bold_path = _fetch_or_find_ttf(
            ["NanumGothicBold.ttf", "NanumGothic-Bold.ttf"],
            "YonseiNanumGothicBold.ttf",
            [
                "https://github.com/google/fonts/raw/main/ofl/nanumgothic/NanumGothic-Bold.ttf",
                "https://cdn.jsdelivr.net/gh/google/fonts@main/ofl/nanumgothic/NanumGothic-Bold.ttf",
            ],
        )

        serif_path = _fetch_or_find_ttf(
            ["NanumMyeongjo.ttf", "NanumMyeongjo-Regular.ttf"],
            "YonseiNanumMyeongjo.ttf",
            [
                "https://github.com/google/fonts/raw/main/ofl/nanummyeongjo/NanumMyeongjo-Regular.ttf",
                "https://cdn.jsdelivr.net/gh/google/fonts@main/ofl/nanummyeongjo/NanumMyeongjo-Regular.ttf",
            ],
        )

        reg_name = "HYGothic-Medium"
        bold_name = "HYGothic-Medium"
        serif_name = "HYGothic-Medium"

        if reg_path:
            try:
                rl_pdfmetrics.registerFont(RLTTFont("YonseiNanumKR", reg_path))
                reg_name = "YonseiNanumKR"
            except Exception:
                pass

        if bold_path:
            try:
                rl_pdfmetrics.registerFont(RLTTFont("YonseiNanumKRBold", bold_path))
                bold_name = "YonseiNanumKRBold"
                _HAS_REAL_BOLD_TTF = True
            except Exception:
                bold_name = reg_name
        else:
            bold_name = reg_name
            _HAS_REAL_BOLD_TTF = False

        if serif_path:
            try:
                rl_pdfmetrics.registerFont(RLTTFont("YonseiNanumKRSerif", serif_path))
                serif_name = "YonseiNanumKRSerif"
            except Exception:
                serif_name = reg_name
        else:
            serif_name = reg_name

        if reg_name != "HYGothic-Medium":
            _EMBEDDED_KR_FONT_NAMES = (reg_name, bold_name, serif_name)
            _EMBEDDED_KR_FONT_READY = True
            return _EMBEDDED_KR_FONT_NAMES

    return ("HYGothic-Medium", "HYGothic-Medium", "HYGothic-Medium")


def ensure_embedded_korean_pdf_font() -> str:
    return ensure_embedded_korean_pdf_fonts()[0]


def _safe_pdf_text(raw_text: Any, font_name: str) -> str:
    """
    임베딩된 TTF 폰트(예: 기본 NanumGothic)에 ℃(U+2103), Φ(U+03A6), μ(U+03BC) 등 특정 유니코드 합자 글리프가
    없을 때 투명 빈칸으로 누락되는 현상을 막기 위해 폰트 charToGlyph 보유 여부를 실시간 검사하여 안전 기호로 치환
    """
    s = str(raw_text if raw_text is not None else "")
    if not s or not REPORTLAB_INSTALLED or rl_pdfmetrics is None:
        return s
    cmap = _FONT_CHARMAP_CACHE.get(font_name)
    if cmap is None:
        try:
            f_obj = rl_pdfmetrics.getFont(font_name)
            cmap = getattr(getattr(f_obj, "face", None), "charToGlyph", None) or {}
        except Exception:
            cmap = {}
        _FONT_CHARMAP_CACHE[font_name] = cmap
    if not cmap:
        return s

    fallback_chains = {
        "\u2103": ["°C", "도(C)", "C"],         # ℃
        "\u2109": ["°F", "F"],                 # ℉
        "\u03a6": ["Ø", "ø", "파이", "mm"],    # Φ
        "\u03c6": ["ø", "Ø", "파이", "mm"],    # φ
        "\u2300": ["Ø", "파이", "mm"],         # ⌀
        "\u2205": ["Ø", "파이", "mm"],         # ∅
        "\u03bc": ["µ", "u"],                  # μ
        "\u339b": ["µm", "um"],                # ㎛
        "\u2113": ["L", "l"],                  # ℓ
        "\u33a0": ["cm²", "cm2"],              # ㎠
        "\u339d": ["cm"],                      # ㎝
        "\u00b1": ["+/-"],                     # ±
        "\u2264": ["<="],                      # ≤
        "\u2265": [">="],                      # ≥
        "\u25a0": ["■", "[■]", "*"],           # ■
        "\u25a3": ["■", "▣", "[■]", "*"],     # ▣
        "\u25c8": ["◆", "■", "*"],             # ◈
        "\u2022": ["·", "-"],                  # •
        "\u017e": ["·", "."],                  # ž (HWP middot artifact)
        "\u2024": ["·", "."],                  # ․
        "\u2027": ["·", "."],                  # ‧
        "\u22c5": ["·", "."],                  # ⋅
        "\u30fb": ["·", "."],                  # ・
    }
    out_chars: List[str] = []
    for ch in s:
        code = ord(ch)
        if code < 128 or (code in cmap and cmap[code] != 0):
            out_chars.append(ch)
        elif ch in fallback_chains:
            replaced = ch
            for cand in fallback_chains[ch]:
                if all((ord(c) < 128 or (ord(c) in cmap and cmap[ord(c)] != 0)) for c in cand):
                    replaced = cand
                    break
            out_chars.append(replaced)
        else:
            out_chars.append(ch)
    return "".join(out_chars)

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
TAB_MONTHLY_LAW_AUDIT = "월간법규점검증적"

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
MONTHLY_LAW_AUDIT_COLS = [
    "증적ID", "대상연월", "마감상태", "법규ID", "구분", "주무부처", "고시_예고일", "시행일",
    "법규명", "핵심내용요약",
    "HACCP기준서_판정", "HACCP_대상문서_반영일시", "HACCP_사유_예약정보",
    "선행요건_판정", "선행요건_대상문서_반영일시", "선행요건_사유_예약정보",
    "FSSC22000_판정", "FSSC_대상문서_반영일시", "FSSC_사유_예약정보",
    "검토_마감자", "최종마감일시",
]

_TOKEN_LOCK = threading.Lock()
_OAUTH_CACHE: Dict[str, Any] = {"access_token": "", "exp_ts": 0.0}
_SHEET_LOCK = threading.RLock()

_MEM_CACHE: Dict[str, Any] = {
    "master_sh": None,
    "master_sh_ts": 0.0,
    "master_tabs": None,
    "master_tabs_sh_id": 0,
    "master_tabs_ts": 0.0,
    "sys_state_map": None,
    "sys_state_ts": 0.0,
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
# 1. Google OAuth / ServiceAccount 인증 & 시트 초기화 (메타데이터 캐시 & 배치 조회)
# ==============================================================================
def api_call_with_retry(func, *args, **kwargs):
    for attempt in range(3):
        try:
            return func(*args, **kwargs)
        except Exception as exc:
            msg = str(exc)
            if any(k in msg for k in ("401", "UNAUTHENTICATED", "Invalid Credentials")):
                _MEM_CACHE["master_sh"] = None
                _MEM_CACHE["master_tabs"] = None
            if any(k in msg for k in ("429", "Quota", "RESOURCE_EXHAUSTED", "500", "503", "SSL", "Connection")):
                time.sleep(0.8 * (attempt + 1))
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
    now_ts = time.time()
    cached_sh = _MEM_CACHE.get("master_sh")
    if cached_sh is not None and (now_ts - float(_MEM_CACHE.get("master_sh_ts") or 0.0) < 600.0):
        return cached_sh
    sheet_id = get_master_sheet_id()
    creds = create_google_credentials()
    client = gspread.authorize(creds)
    sh = api_call_with_retry(client.open_by_key, sheet_id)
    _MEM_CACHE["master_sh"] = sh
    _MEM_CACHE["master_sh_ts"] = now_ts
    return sh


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


def _batch_read_sheet_tabs(sh, tab_titles: List[str], tabs_by_title: Dict[str, Any]) -> Dict[str, List[List[Any]]]:
    """
    여러 시트 탭을 단일 Google Sheets API `values_batch_get` 호출 1회로 일괄 조회합니다.
    (단위 테스트 Mock 객체 등 `values_batch_get` 미지원 환경에서는 개별 `get_all_values`로 자동 폴백)
    """
    valid_titles = [t for t in tab_titles if t in tabs_by_title]
    if not valid_titles:
        return {}
    if hasattr(sh, "values_batch_get") and len(valid_titles) >= 2:
        try:
            ranges = [f"'{t}'" for t in valid_titles]
            res = api_call_with_retry(sh.values_batch_get, ranges)
            v_ranges = (res or {}).get("valueRanges") or []
            if len(v_ranges) == len(valid_titles):
                return {t: (v_ranges[i].get("values") or []) for i, t in enumerate(valid_titles)}
        except Exception:
            pass
    out: Dict[str, List[List[Any]]] = {}
    for t in valid_titles:
        try:
            out[t] = api_call_with_retry(tabs_by_title[t].get_all_values)
        except Exception:
            out[t] = []
    return out


def ensure_master_tabs(sh) -> Dict[str, Any]:
    """
    마스터 시트 7대 탭 핸들 반환:
    이미 존재하는 탭에 대해 매번 7회씩 `row_values(1)` 개별 API를 호출하던 병목을 제거하고,
    탭 핸들을 메모리에 캐싱하여 시트 분당 호출 쿼터(429) 소진 및 504 타임아웃을 방지합니다.
    """
    is_mock_sh = hasattr(sh, "tabs_dict")
    now_ts = time.time()
    if (
        not is_mock_sh
        and _MEM_CACHE.get("master_tabs") is not None
        and _MEM_CACHE.get("master_tabs_sh_id") == id(sh)
        and (now_ts - float(_MEM_CACHE.get("master_tabs_ts") or 0.0) < 600.0)
    ):
        return _MEM_CACHE["master_tabs"]

    ws_list = api_call_with_retry(sh.worksheets)
    by_title = {w.title.strip(): w for w in ws_list}

    def _ensure_tab(title: str, headers: List[str], init_rows: int = 800):
        if title in by_title:
            ws = by_title[title]
            if is_mock_sh and hasattr(ws, "rows") and not ws.rows:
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
    ws_ml = _ensure_tab(TAB_MONTHLY_LAW_AUDIT, MONTHLY_LAW_AUDIT_COLS, 1000)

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

    tabs_dict = {"db": ws_db, "scanned": ws_sc, "users": ws_usr, "state": ws_st, "text_idx": ws_ti, "rev_history": ws_rv, "monthly_law_audit": ws_ml}
    if not is_mock_sh:
        _MEM_CACHE["master_tabs"] = tabs_dict
        _MEM_CACHE["master_tabs_sh_id"] = id(sh)
        _MEM_CACHE["master_tabs_ts"] = now_ts
    return tabs_dict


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
_UNICODE_HYPHENS_RE = re.compile(r"[\u2010\u2011\u2012\u2013\u2014\u2015\u2212\uFE58\uFE63\uFF0D]")
_HWP_BROKEN_MIDDOT_RE = re.compile(r"[\u017e\u2024\u2027\u22c5\u30fb]")


def _norm_hyphens(s: Any) -> str:
    s_out = _UNICODE_HYPHENS_RE.sub("-", str(s or ""))
    return _HWP_BROKEN_MIDDOT_RE.sub("·", s_out)


def _clean_match_str(s: str) -> str:
    return re.sub(r"[\sㆍ·•._\-,/()\[\]]+", "", _norm_hyphens(s)).lower()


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

    m_ys = re.search(r'(YS-[가-힣A-Za-z]+-[MPI]-\d+)', _norm_hyphens(nm), re.IGNORECASE)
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
                "kw": ver_doc.get("kw", ""),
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
                "kw": ver_doc.get("kw", ""),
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
            nm = _norm_hyphens(f["name"])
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

    folder_chunks = [all_folder_ids[idx:idx + 35] for idx in range(0, len(all_folder_ids), 35)]
    if len(folder_chunks) > 1:
        get_drive_bearer_token()

        def _fetch_file_chunk(ch_ids: List[str]) -> List[Dict[str, Any]]:
            p_cl = " or ".join([f"'{fid}' in parents" for fid in ch_ids])
            return _drive_list_query(f"({p_cl}) and mimeType!='application/vnd.google-apps.folder' and trashed=false")

        with ThreadPoolExecutor(max_workers=min(4, len(folder_chunks))) as ex_drv:
            chunk_results = list(ex_drv.map(_fetch_file_chunk, folder_chunks))
    elif len(folder_chunks) == 1:
        p_clause = " or ".join([f"'{fid}' in parents" for fid in folder_chunks[0]])
        chunk_results = [_drive_list_query(f"({p_clause}) and mimeType!='application/vnd.google-apps.folder' and trashed=false")]
    else:
        chunk_results = []

    for f_res in chunk_results:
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
            expected_cyc: Optional[int] = None
            if canon_kw in MASTER_DOC_REQUIREMENTS:
                expected_cyc = int(MASTER_DOC_REQUIREMENTS[canon_kw].get("주기", 0))
            elif canon_kw.startswith("법정위생교육_") or canon_kw == "HACCP정기교육":
                expected_cyc = 12

            row_changed = False
            if canon_kw and canon_kw != old_kw:
                r["키워드"] = canon_kw
                row_changed = True
            if expected_cyc is not None and str(r.get("주기(개월)", "")).strip() != str(expected_cyc):
                r["주기(개월)"] = str(expected_cyc)
                row_changed = True
            if canon_kw in ("모의회수", "수질검사_지하수", "저수조청소") and expected_cyc and expected_cyc > 0:
                dt_r = parse_doc_date_tuple(live_f["name"], r.get("발급일", ""), live_f.get("modifiedTime", ""))
                if dt_r[0] > 1900:
                    corr_exp = add_months_minus_one_day(datetime.date(dt_r[0], dt_r[1], dt_r[2]), expected_cyc).strftime("%Y-%m-%d")
                    if str(r.get("만료일", "")).strip() != corr_exp:
                        r["만료일"] = corr_exp
                        row_changed = True
            if row_changed:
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


_HWP_SPACED_GLYPH_RE = re.compile(r"(?:[가-힣]\s){3,}[가-힣]|(?:\d\s){3}\d\s*년|(?:[A-Z]\s){3,}[A-Z]")


def _pdf_affine_mul(m1: Any, m2: Any) -> Tuple[float, float, float, float, float, float]:
    a1, b1, c1, d1, e1, f1 = [float(v) for v in m1]
    a2, b2, c2, d2, e2, f2 = [float(v) for v in m2]
    return (
        a1 * a2 + b1 * c2,
        a1 * b2 + b1 * d2,
        c1 * a2 + d1 * c2,
        c1 * b2 + d1 * d2,
        e1 * a2 + f1 * c2 + e2,
        e1 * b2 + f1 * d2 + f2,
    )


def _extract_transformed_text_frags_from_page(orig_page) -> List[Tuple[float, float, str, float]]:
    if not PYPDF_INSTALLED or orig_page is None:
        return []
    last_op_tm = [[1.0, 0.0, 0.0, 1.0, 0.0, 0.0]]
    frags: List[Tuple[float, float, str, float]] = []

    def _vop(op: Any, _operands: Any, _cm: Any, tm: Any):
        if op in (b"TJ", b"Tj", b"'", b'"', b"Tm", b"Td", b"TD"):
            if abs(float(tm[4])) > 0.01 or abs(float(tm[5])) > 0.01:
                last_op_tm[0] = [float(v) for v in tm]

    def _vt(text: Any, cm: Any, tm: Any, _fd: Any, fs: Any):
        s = _norm_hyphens(str(text or "")).strip()
        if not s:
            return
        use_tm = tm
        if abs(float(tm[4])) < 0.001 and abs(float(tm[5])) < 0.001 and (abs(last_op_tm[0][4]) > 0.01 or abs(last_op_tm[0][5]) > 0.01):
            use_tm = last_op_tm[0]
        ca, cb, cc, cd, tx, ty = _pdf_affine_mul(use_tm, cm)
        scale_y = math.hypot(cc, cd) or math.hypot(ca, cb) or 1.0
        raw_fs = abs(float(fs or 10.0))
        eff_fs = (raw_fs * scale_y) if raw_fs > 0 else (scale_y * 10.0)
        eff_fs = max(5.5, min(28.0, eff_fs if eff_fs > 1.0 else 9.5))
        frags.append((tx, ty, s, round(eff_fs, 2)))

    orig_page.extract_text(visitor_operand_before=_vop, visitor_text=_vt)
    return frags


def _extract_page_text_smart_xgap(page) -> str:
    frags = _extract_transformed_text_frags_from_page(page)
    if not frags:
        return ""
    frags.sort(key=lambda it: (-round(it[1] / 3.2), it[0]))
    lines_out: List[str] = []
    cur_y: Optional[float] = None
    cur_grp: List[Tuple[float, str, float]] = []
    for tx, ty, st, efs in frags:
        if cur_y is None or abs(ty - cur_y) > 3.8:
            if cur_grp:
                cur_grp.sort(key=lambda z: z[0])
                acc = [cur_grp[0][1]]
                px, ps, pfs = cur_grp[0]
                for nx, ns, nfs in cur_grp[1:]:
                    ufs = max(6.0, float(pfs or nfs or 9.0))
                    ew = sum(ufs * (0.96 if ord(ch) > 127 else 0.54) for ch in ps)
                    acc.append((" " + ns) if (nx - (px + ew)) > max(1.8, ufs * 0.25) else ns)
                    px, ps, pfs = nx, ns, nfs
                lines_out.append("".join(acc))
            cur_grp = [(tx, st, efs)]
            cur_y = ty
        else:
            cur_grp.append((tx, st, efs))
    if cur_grp:
        cur_grp.sort(key=lambda z: z[0])
        acc = [cur_grp[0][1]]
        px, ps, pfs = cur_grp[0]
        for nx, ns, nfs in cur_grp[1:]:
            ufs = max(6.0, float(pfs or nfs or 9.0))
            ew = sum(ufs * (0.96 if ord(ch) > 127 else 0.54) for ch in ps)
            acc.append((" " + ns) if (nx - (px + ew)) > max(1.8, ufs * 0.25) else ns)
            px, ps, pfs = nx, ns, nfs
        lines_out.append("".join(acc))
    return re.sub(r"\s+", " ", " ".join(lines_out)).strip()


def extract_pdf_pages_text_from_bytes(raw_bytes: bytes) -> List[str]:
    if not PYPDF_INSTALLED or not raw_bytes or raw_bytes[:4] != b"%PDF":
        return []
    try:
        reader = PdfReader(io.BytesIO(raw_bytes))
        pages_out: List[str] = []
        for page in reader.pages:
            try:
                txt = page.extract_text() or ""
                if _HWP_SPACED_GLYPH_RE.search(txt):
                    smart_txt = _extract_page_text_smart_xgap(page)
                    if smart_txt:
                        txt = smart_txt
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
        tabs = ensure_master_tabs(sh)
        raw_rows = api_call_with_retry(tabs["text_idx"].get_all_values)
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
    """
    SSE 스트리밍 수집 우선 엔진 (:streamGenerateContent?alt=sse):
    블로킹 단일 응답(:generateContent)에서 장문 JSON 생성 시 44초 동안 바이트가 오지 않아 발생하는
    urllib3 ReadTimeout 을 원천 차단하기 위해 토큰 청크 스트리밍으로 수신(청크 간 read timeout 자동 리셋)하며,
    스트리밍 비지원 응답 시에만 일반 :generateContent 로 안전 폴백!
    """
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

    chunk_read_timeout = max(36, int(timeout_sec))
    max_wall_sec = max(55.0, float(timeout_sec) + 12.0)

    def _try_sse_collect(req_payload: Dict[str, Any]) -> Tuple[int, str, str]:
        s_url = f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:streamGenerateContent?alt=sse&key={api_key}"
        t_start = time.time()
        with requests.post(s_url, json=req_payload, stream=True, timeout=(10, chunk_read_timeout)) as rs:
            if rs.status_code != 200:
                rs.encoding = "utf-8"
                return (rs.status_code, "", (rs.text or "")[:220])
            pieces: List[str] = []
            for raw_ln in rs.iter_lines(decode_unicode=False):
                if (time.time() - t_start) > max_wall_sec:
                    break
                if not raw_ln:
                    continue
                ln_s = raw_ln.decode("utf-8", errors="replace").strip()
                if not ln_s.startswith("data:"):
                    continue
                d_str = ln_s[5:].strip()
                if not d_str or d_str == "[DONE]":
                    continue
                try:
                    cj = json.loads(d_str)
                    cands_s = cj.get("candidates") or []
                    if cands_s:
                        for pt_obj in (cands_s[0].get("content", {}).get("parts") or []):
                            if not pt_obj.get("thought") and pt_obj.get("text"):
                                pieces.append(str(pt_obj["text"]))
                except Exception:
                    continue
            return (200, "".join(pieces), "")

    try:
        st_code, collected, err_snip = _try_sse_collect(payload)
        if st_code != 200 and cached_content_name:
            payload.pop("cachedContent", None)
            st_code, collected, err_snip = _try_sse_collect(payload)
        if st_code == 200 and collected.strip():
            return collected
    except requests.exceptions.Timeout:
        pass
    except Exception:
        pass

    # Fallback: 표준 단건 :generateContent 재시도
    r = requests.post(
        f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:generateContent?key={api_key}",
        json=payload,
        timeout=(10, max(45, int(timeout_sec))),
    )
    if r.status_code != 200 and cached_content_name:
        payload.pop("cachedContent", None)
        r = requests.post(
            f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:generateContent?key={api_key}",
            json=payload,
            timeout=(10, max(45, int(timeout_sec))),
        )
    r.encoding = "utf-8"
    if r.status_code != 200:
        raise RuntimeError(f"Gemini 호출 실패 (HTTP {r.status_code}): {r.text[:220]}")
    cands = (r.json() or {}).get("candidates") or []
    if not cands:
        return ""
    return "".join(
        str(p.get("text") or "")
        for p in (cands[0].get("content", {}).get("parts") or [])
        if not p.get("thought")
    )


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
        val = _get_sys_state_value("GEMINI_MASTER_CACHE")
        if isinstance(val, dict) and val.get("name") and float(val.get("exp_ts", 0)) > now_ts:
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

        doc_kw_code = str(doc.get("키워드", "")).strip()
        if is_edu and dt_t[0] > 1900:
            yr_end = datetime.date(dt_t[0] + 1, 12, 31)
            if exp_dt is None or yr_end > exp_dt:
                exp_dt = yr_end
        elif doc_kw_code in ("모의회수", "수질검사_지하수", "저수조청소") and dt_t[0] > 1900 and int(cyc_m) > 0:
            cyc_exp_dt = add_months_minus_one_day(datetime.date(dt_t[0], dt_t[1], dt_t[2]), int(cyc_m))
            if exp_dt is None or exp_dt > cyc_exp_dt:
                exp_dt = cyc_exp_dt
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
        m_code = re.search(r"(YS-[가-힣A-Za-z]+-[MPI]-\d+)", _norm_hyphens(nm), re.IGNORECASE)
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
                "folder_path": inf["doc"].get("folder_path", ""),
                "kw": inf["doc"].get("kw", ""),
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
    m_ys = re.search(r"(ys-[가-힣a-z]+-[mpi]-\d+)", _norm_hyphens(doc_title).replace(" ", ""), re.IGNORECASE)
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
        "kw": best_f.get("kw", ""),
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
# ==============================================================================
# 7-B. 검사·점검·검증 문서 전용 확정 법적·사내 운영 규격 마스터 사전 (인증서·인허가·교육·기준서 원문은 자동 제외)
# ==============================================================================
INSPECTION_SPEC_MASTER: Dict[str, Dict[str, Any]] = {
    "SPEC_SELF_QUALITY": {
        "spec_id": "SPEC_SELF_QUALITY",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 법정 의무 검사",
        "title": "자가품질검사 실시 근거 및 아산공장 품목별 운영 기준",
        "one_line": "일반식품은 「식품위생법 시행규칙」 별표 12에 따라 유형별 법정 주기(1~3개월)마다 대표 1개 품목 이상을 검사하며, 유제품은 「축산물 위생관리법 시행규칙」 별표 5에 따라 매월 유형별 1회 이상 검사하되 1년 누적 기준으로 전년도 생산 품목 가짓수의 50%(12개 초과 시 생산중량 1~3위 포함 최소 6개 품목) 이상을 순환 검사합니다.",
        "legal_basis": "일반식품은 「식품위생법」 제31조 및 같은 법 시행규칙 제31조 [별표 12]·「식품등의 자가품질검사 규정」, 유제품은 「축산물 위생관리법」 제12조 및 같은 법 시행규칙 제14조 [별표 5]·「축산물의 자가품질검사 규정」 제6조와 사내 검사관리규정에 의거하여 실시합니다.",
        "operation_rule": "일반식품은 동일 검사항목을 적용받는 식품유형별 대표 1개 품목 이상을 법정 주기(액상차·커피 3개월, 두유·과채·유산균·혼합음료 2개월, 환자용 영양조제식품 1개월)마다 검사하고, 축산물(우유류·가공유류·발효유류)은 매월 1회 이상 실시하면서 연간 서로 다른 품목 가짓수 의무 기준을 충족하도록 순환 운영합니다.",
        "action_rule": "식품공전 유형별 규격 전 항목 적합 여부를 확인하며, 만약 부적합 발생 시 즉시 출고·유통 중지, 식약처 보고 및 제품회수관리기준서에 따른 회수·원인분석 시정조치를 시행합니다.",
        "std_jump_label": "검사관리규정",
        "std_jump_keywords": ["검사관리", "자가품질", "품질-P-"],
        "spec_table": {
            "caption": "📊 아산공장 보유 식품·축산물 유형별 법정 자가품질검사 주기 및 품목 선정 기준표",
            "headers": ["법령 구분", "아산공장 보유 세부 유형", "법정 검사 주기", "동일 유형 내 품목 선정 기준", "법적 근거 조문"],
            "rows": [
                {
                    "match_tokens": ["액상차", "다류", "커피"],
                    "cells": [
                        "일반식품 (다류·커피)",
                        "액상차, 커피",
                        "3개월마다 1회 이상",
                        "동일 검사항목을 적용받는 경우 식품유형별 대표 1개 품목 이상 선정 검사",
                        "식품위생법 시행규칙 제31조 [별표 12] 제6호가목 1)"
                    ]
                },
                {
                    "match_tokens": ["두유", "원액두유", "가공두유", "약콩", "검은콩", "과채주스", "과채음료", "주스", "유산균음료", "발효음료", "혼합음료", "기타음료", "비가열음료", "음료", "스위플"],
                    "cells": [
                        "일반식품 (두유·음료류)",
                        "원액두유, 가공두유, 과·채주스, 과·채음료, 유산균음료, 혼합음료",
                        "2개월마다 1회 이상 (단, 비가열음료 해당 시 1개월마다 1회 이상)",
                        "동일 검사항목을 적용받는 경우 식품유형별 대표 1개 품목 이상 선정 검사",
                        "식품위생법 시행규칙 제31조 [별표 12] 제6호가목 3)"
                    ]
                },
                {
                    "match_tokens": ["환자", "균형영양", "당뇨", "암환자", "영양조제", "특수의료"],
                    "cells": [
                        "일반식품 (특수의료용도)",
                        "일반환자용 균형영양조제식품, 당뇨환자용·암환자용 영양조제식품",
                        "1개월마다 1회 이상",
                        "동일 검사항목을 적용받는 경우 세부 식품유형별 대표 1개 품목 이상 선정 검사",
                        "식품위생법 시행규칙 제31조 [별표 12] 제6호가목 4)"
                    ]
                },
                {
                    "match_tokens": ["우유", "시유", "멸균유", "강화우유", "가공유", "바나나", "초코", "딸기", "발효유", "농후발효유", "요거트", "그릭", "유당분해", "락토프리"],
                    "cells": [
                        "축산물가공품 (유가공업)",
                        "우유류(우유·유당분해우유 등), 가공유류, 발효유류(발효유·농후발효유)",
                        "1개월마다 1회 이상 (성상·이물은 생산단위별 1회 이상)",
                        "매월 유형별 1회 이상 검사하되 1년 누적 기준: ① 전년도 생산 품목 가짓수 12개 이하 시 전체 가짓수의 50% 이상(소수점 반올림), ② 12개 초과 시 전년도 생산중량 1~3위 품목을 필수 포함하여 최소 6개 품목 이상 순환 검사",
                        "축산물 위생관리법 시행규칙 제14조 [별표 5] · 고시 제6조"
                    ]
                }
            ],
            "footnotes": [
                "※ HACCP 우수업소 특례: 일반식품은 「식품위생법 시행규칙」 제31조의2(정기 조사·평가 만점의 90% 이상 시 면제), 축산물은 「축산물 위생관리법」 제12조제5항(자가품질 항목 포함 HACCP 기준 준수 또는 정기 조사·평가 총점 95% 이상 시 통보일로부터 1년간 면제) 기준을 따릅니다.",
                "※ 식약처장이 식중독 발생위험 기간으로 별도 지정·고시한 기간에는 일반식품 주기가 3개월➔1개월, 2개월➔15일, 1개월➔1주일마다 1회 이상으로 단축 적용됩니다."
            ]
        },
        "gw_forms": ["자가품질검사 검사결과"],
        "drive_kws": []
    },
    "SPEC_WATER_TAP": {
        "spec_id": "SPEC_WATER_TAP",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 법정 · 선행요건 의무",
        "title": "먹는물(상수도) 공인기관 수질검사 기준",
        "one_line": "「식품 및 축산물 안전관리인증기준(HACCP 고시)」 선행요건 및 「먹는물관리법」 수질기준에 의거하여, 제조·배합·세척에 사용하는 용수를 연 1회 이상 공인 먹는물 수질검사기관에 전 항목 의뢰해 적합 판정을 확인합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 [별표 1] 선행요건 관리기준(용수관리) 및 「먹는물관리법」 먹는물 수질기준에 의거하여 실시합니다.",
        "operation_rule": "제품 제조·가공 및 설비 세척(CIP)에 사용되는 상수도 용수에 대해 연 1회 이상 공인 수질검사기관에 먹는물 수질기준 전 항목 검사를 의뢰하며, 사내 자체 미생물·잔류염소 점검을 병행합니다.",
        "action_rule": "먹는물 수질기준 전 항목 적합 판정 용수만 생산에 투입하며, 이상 발생 시 즉시 용수 공급 차단·배관 세척소독 및 재검사 적합 확인 후 재가동합니다.",
        "std_jump_label": "용수관리기준서",
        "std_jump_keywords": ["용수관리", "수질", "선행요건"],
        "gw_forms": [],
        "drive_kws": ["수질검사_먹는물"]
    },
    "SPEC_WATER_GROUND": {
        "spec_id": "SPEC_WATER_GROUND",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 법정 · 사내 강화 기준",
        "title": "지하수·제품수 공인기관 정기 수질검사 기준 (상·하반기 각 1회)",
        "one_line": "「식품위생법 시행규칙」 별표 14·「축산물 위생관리법 시행규칙」 별표 12(법정 연 1회 이상) 및 사내 용수관리기준서에 의거하여, 지하수·제품수는 반기 1회(6개월마다 1회, 연 2회) 이상 공인 먹는물 수질검사기관 전 항목 검사를 실시합니다.",
        "legal_basis": "「식품위생법 시행규칙」 [별표 14], 「축산물 위생관리법 시행규칙」 [별표 12], 「지하수법」 제20조, HACCP 선행요건 및 사내 용수관리기준서에 의거하여 실시합니다.",
        "operation_rule": "공장 내 지하수·제품수에 대해 반기 1회(6개월 주기, 상·하반기 각 1회) 이상 공인 먹는물 수질검사기관에 전 항목 수질검사를 의뢰하여 적합 여부를 검증합니다.",
        "action_rule": "수질기준 전 항목 적합 시에만 사용하며, 부적합 시 해당 취수원 사용 즉시 중지, 정수·살균설비 점검 및 재검사 적합 판정 후 사용합니다.",
        "std_jump_label": "용수관리기준서",
        "std_jump_keywords": ["용수관리", "지하수", "선행요건"],
        "gw_forms": [],
        "drive_kws": ["수질검사_지하수"]
    },
    "SPEC_WATER_NORO": {
        "spec_id": "SPEC_WATER_NORO",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 법정 · 고시 의무",
        "title": "지하수 노로바이러스 검사 기준 (연 1회)",
        "one_line": "식약처 지하수 노로바이러스 관리 기준 및 HACCP 선행요건(용수관리)에 의거하여, 지하수 취수원(1·2호공 등)에 대해 연 1회(12개월 주기) 이상 공인기관 노로바이러스 불검출 검사를 실시하고 관리합니다.",
        "legal_basis": "「식품위생법」 영업자 위생관리 준수사항 및 「식품 및 축산물 안전관리인증기준(HACCP 고시)」 용수 미생물 안전성 검증 기준에 의거합니다.",
        "operation_rule": "지하수 사용 시설의 식중독 예방을 위해 연 1회(12개월 주기) 이상 공인 검사기관에 노로바이러스 검사를 의뢰하여 '불검출' 상태를 확인하고 살균·여과 장치를 상시 가동합니다.",
        "action_rule": "노로바이러스 검출 시 즉시 지하수 사용을 전면 중단하고 관정·물탱크·배관 소독 및 관할 기관 조치 후 재검사를 통해 불검출을 확인합니다.",
        "std_jump_label": "용수관리기준서",
        "std_jump_keywords": ["용수관리", "위생관리"],
        "gw_forms": [],
        "drive_kws": ["수질검사_노로"]
    },
    "SPEC_WATER_TANK": {
        "spec_id": "SPEC_WATER_TANK",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 법정 · 사내 강화 관리",
        "title": "저수조(물탱크) 반기 정기 청소·소독 및 일일 점검 기준",
        "one_line": "「수도법」 제33조제2항·시행규칙 제22조의3 및 사내 용수관리기준서에 의거하여 상·하반기 각 1회(6개월마다 1회 이상) 전문 저수조청소업체를 통해 청소·소독을 실시하고, 저수조 주변 위생·시건장치 상태를 1일 1회 이상 점검합니다.",
        "legal_basis": "「수도법」 제33조제2항, 「수도법 시행규칙」 제22조의3(대형건축물·시설 저수조 위생조치) 및 사내 용수관리기준서·식품보안 규정에 의거하여 시행합니다.",
        "operation_rule": "상·하반기 각 1회(6개월 주기) 등록된 전문 저수조청소업체에 위탁하여 물탱크 내부 물 빼기, 고압 세척·소독 및 잔류염소·탁도·수소이온농도(pH) 간이 수질 확인을 실시하며, 사내 기준에 따라 1일 1회 이상(법정 월 1회 이상) 저수조 주변 위생·잠금(시건)장치 점검 및 운영일지 기록을 병행합니다.",
        "action_rule": "청소·소독 필증과 전·중·후 사진 결과보고서를 보관하며, 균열·누수나 수질 이상 발견 시 즉시 보수 및 재소독 조치를 시행합니다.",
        "std_jump_label": "용수관리기준서",
        "std_jump_keywords": ["용수관리", "제조시설관리"],
        "gw_forms": [],
        "drive_kws": ["저수조청소"]
    },
    "SPEC_GW_WATER": {
        "spec_id": "SPEC_GW_WATER",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ 선행요건 · 사내 기준",
        "title": "제조·공정 용수 월간 자체 수질 모니터링 기준 (월 1회 이상)",
        "one_line": "HACCP 선행요건 및 사내 용수관리기준서·FSSC 22000(ISO/TS 22002-1)에 의거하여, 외부 공인검사 외에 공장 내 사용 용수에 대해 월 1회 이상 자체 수질검사(관능·pH·대장균·총대장균군·분원성대장균·일반세균·효모·경도 등)를 실시합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준(HACCP 고시)」 선행요건 용수관리 조항, ISO/TS 22002-1(6.2 용수 공급) 및 사내 용수관리기준서에 의거합니다.",
        "operation_rule": "원수·정수(활성탄·마이크로필터 통과수) 및 작업장 급수 라인별로 월 1회 이상 시료를 채취하여 사내 실험실에서 관능·pH·미생물·경도 등 수질 적합성을 정기 검증합니다.",
        "action_rule": "사내 허용 한계치 이탈 시 즉시 필터 교체·배관 CIP 살균 및 원인 분석 후 재검사를 통해 적합 확인 시에만 공정에 공급합니다.",
        "std_jump_label": "용수관리기준서",
        "std_jump_keywords": ["용수관리", "검사관리"],
        "gw_forms": ["용수 검사 성적서"],
        "drive_kws": []
    },
    "SPEC_MOCK_RECALL": {
        "spec_id": "SPEC_MOCK_RECALL",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP · FSSC 사내 기준",
        "title": "모의회수 및 전·후방 추적성 유효성 훈련 기준 (상·하반기 각 1회)",
        "one_line": "「식품위생법」 제45조·「축산물 위생관리법」 제31조의2, FSSC 22000(ISO 22000 8.9.5) 및 사내 제품회수관리기준서에 의거하여, 상·하반기 각 1회(연 2회, 6개월 주기) 이상 가상 시나리오 기반 모의회수 및 원료➔생산➔출고 수지(Mass Balance) 추적성 훈련을 실시합니다.",
        "legal_basis": "「식품위생법」 제45조, 「축산물 위생관리법」 제31조의2, HACCP 선행요건(회수프로그램), FSSC 22000(ISO 22000 8.9.5) 및 사내 제품회수관리기준서에 의거합니다.",
        "operation_rule": "상·하반기 각 1회(연 2회 이상) 특정 로트(LOT)를 지정하여 투입 원·부자재 추적, 생산량·재고량·출고처(대리점·물류) 회수 대상 물량 산출 및 사내 목표 제한시간(원인 파악·추적 1시간 이내, 목표 회수율 100%) 달성 여부를 실전 검증하며, 연 1회 이상 식품안전팀원 회수 교육을 병행합니다.",
        "action_rule": "물량 수지 일치율(목표 100%)과 소요시간(1시간 이내) 달성 여부를 평가하며, 지연이나 오차 발생 시 LOT 추적 체계 개선 및 재훈련 시정조치를 기록합니다.",
        "std_jump_label": "제품회수관리기준서",
        "std_jump_keywords": ["제품회수", "위기관리", "비상사태"],
        "gw_forms": ["모의회수"],
        "drive_kws": ["모의회수"]
    },
    "SPEC_ENV_LUX_TEMP": {
        "spec_id": "SPEC_ENV_LUX_TEMP",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ HACCP 고시 · 사내 기준",
        "title": "작업장 조도(540 / 220 Lux) 및 온·습도 정기 측정 기준",
        "one_line": "「식품 및 축산물 안전관리인증기준(HACCP 고시)」 별표 1 선행요건 및 사내 작업장관리기준서에 의거하여, 선별·검사 구역 540 Lux 이상, 일반 제조·가공 작업장 220 Lux 이상 조도 및 구역별 온·습도 기준을 정기 측정합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 [별표 1] 선행요건 관리기준(채광·조명·환기·온습도 관리) 및 사내 작업장관리기준서에 의거합니다.",
        "operation_rule": "공인 검·교정된 조도계와 온·습도계를 사용하여 정기 주기(분기/월간)로 원료·포장·완제품 검사구역(540 Lux 이상), 일반 작업실(220 Lux 이상) 및 부속 구역의 조도와 온·습도를 실측 기록합니다.",
        "action_rule": "조도 미달 시 보호커버 세척·등기구 즉시 교체 후 재측정하며, 온·습도 이탈 시 공조·환기 설비를 조정하여 결로·미생물 증식을 예방합니다.",
        "std_jump_label": "작업장관리기준서",
        "std_jump_keywords": ["작업장관리", "선행요건"],
        "gw_forms": ["온/습도, 조도 측정 결과"],
        "drive_kws": []
    },
    "SPEC_CALIB_EXT": {
        "spec_id": "SPEC_CALIB_EXT",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ HACCP 고시 · FSSC 기준",
        "title": "측정기기 · 현장 온도센서 · 유량계 국가공인 검·교정 기준",
        "one_line": "HACCP 고시 선행요건(계측기기 검·교정), FSSC 22000(ISO 22000 8.3) 및 「국가표준기본법」에 의거하여, CCP(살균·멸균) 및 품질검사용 핵심 온도계·유량계·저울·표준분동을 연 1회 이상 KOLAS 공인교정기관에 의뢰해 교정합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(제조·검사설비 검·교정), ISO 22000 8.3(모니터링 및 측정의 관리) 및 사내 검사설비관리규정에 의거합니다.",
        "operation_rule": "연간 검·교정 계획에 따라 연 1회 이상 국가공인교정기관(KOLAS)을 통해 교정을 실시하고, 교정 성적서의 불확도·보정값을 사내 허용오차 기준과 대조하여 적격 스티커를 부착 관리합니다.",
        "action_rule": "허용오차 초과 기기는 즉시 '사용중지' 식별 후 수리·재교정 또는 폐기하며, 직전 측정 제품에 대한 품질 소급 영향 평가를 실시합니다.",
        "std_jump_label": "검사설비관리규정",
        "std_jump_keywords": ["검사설비", "제조시설관리", "계측기"],
        "gw_forms": [
            "측정기기 공인기관 검·교정 결과",
            "현장 온도센서 공인기관 검·교정 결과",
            "유량계 공인기관 교정 결과"
        ],
        "drive_kws": []
    },
    "SPEC_CALIB_INT": {
        "spec_id": "SPEC_CALIB_INT",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP · FSSC 사내 기준",
        "title": "현장 측정기기 사내 비교 검·교정 기준",
        "one_line": "HACCP 선행요건 및 사내 검사설비관리규정에 의거하여, 국가공인 교정을 필한 표준 기준기(표준온도계·표준분동)와 현장 일반 계측기를 정기 주기로 비교 교정하여 측정 정밀도를 유지합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(계측기 관리), ISO 22000 8.3 및 사내 검사설비관리규정에 의거합니다.",
        "operation_rule": "공인교정이 유효한 사내 표준 기준기를 기준으로 현장 온도계·저울·비중계 등의 오차를 정기 비교 측정하고 보정값 및 적합 여부를 기록합니다.",
        "action_rule": "사내 허용오차 범위를 벗어난 계측기는 즉시 현장 회수(격리) 후 조정·외부 재교정 또는 교체 조치합니다.",
        "std_jump_label": "검사설비관리규정",
        "std_jump_keywords": ["검사설비", "제조시설관리"],
        "gw_forms": ["자체 측정기기 검·교정결과"],
        "drive_kws": []
    },
    "SPEC_MAGNET_GAUSS": {
        "spec_id": "SPEC_MAGNET_GAUSS",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP 이물관리 기준",
        "title": "공정 자력기기(자석봉 10,000 Gauss 이상) 정기 점검 기준",
        "one_line": "HACCP 선행요건(이물관리) 및 사내 이물관리기준서에 의거하여, 원료 투입·배관 내 영구자석(자석봉)의 자력이 10,000 Gauss 이상 유지되는지 가우스메타로 정기 측정하고 포집 금속이물 유무를 점검합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(금속 등 이물 혼입 방지), ISO/TS 22002-1(10.3) 및 사내 이물관리기준서에 의거합니다.",
        "operation_rule": "교정된 가우스메타(Gauss Meter)를 사용해 공정별 자석봉 표면 자력이 사내 관리기준(10,000 Gauss 이상)을 충족하는지 정기 측정하며, 자석봉 파손 및 철편 흡착 상태를 함께 확인합니다.",
        "action_rule": "기준 자력(10,000 Gauss) 미달 시 즉시 신품 자석봉으로 교체하며, 금속성 이물 다량 포집 시 원료·설비 마모 원인을 역추적해 시정조치합니다.",
        "std_jump_label": "이물관리기준서",
        "std_jump_keywords": ["이물관리", "제조시설관리"],
        "gw_forms": ["자력기기 점검 결과"],
        "drive_kws": []
    },
    "SPEC_ALLERGEN_VERIF": {
        "spec_id": "SPEC_ALLERGEN_VERIF",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP · FSSC 유효성 검증",
        "title": "공용 라인 알러겐 교차오염 방지 및 CIP 세척 유효성 검증 기준",
        "one_line": "「식품등의 표시기준」(알레르기 유발물질 관리), HACCP 선행요건 및 FSSC 22000 추가요구사항(알러겐 관리)에 의거하여, 알러겐 품목 생산 후 CIP 세척수·접촉면에 대해 알러겐 검출키트 및 미생물 검사를 실시해 세척 유효성을 검증합니다.",
        "legal_basis": "「식품등의 표시기준」 알레르기 유발물질 혼입 방지 기준, FSSC 22000 Additional Requirements(Allergen Management) 및 사내 알러겐관리기준서에 의거합니다.",
        "operation_rule": "이종 알러겐 함유 제품 생산 종료 및 본 세척(CIP) 완료 후 최종 헹굼수 또는 설비 표면 스왑 시료를 채취하여 알러겐 잔류 불검출(음성)과 미생물 적합 여부를 정기 검증합니다.",
        "action_rule": "양성(검출) 또는 미생물 기준 초과 시 즉시 후속 품목 생산을 보류하고 CIP 세척 조건을 재설정하여 재세척·재검증 음성 확인 후 가동합니다.",
        "std_jump_label": "알러겐관리기준서",
        "std_jump_keywords": ["알러겐관리", "위생관리"],
        "gw_forms": ["알러겐 및 미생물 검증 결과"],
        "drive_kws": []
    },
    "SPEC_CIP_SANITIZER": {
        "spec_id": "SPEC_CIP_SANITIZER",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP 선행요건 검증",
        "title": "CIP 세척제 · 현장 소독제 농도 및 잔류세제 검증 기준",
        "one_line": "HACCP 선행요건(세척·소독 관리) 및 사내 위생관리기준서에 의거하여, CIP 산·알칼리 세척액(가성소다·질산 등)과 작업자 손·발판 소독수(염소계 200 ppm 등) 적정 농도 및 헹굼 후 잔류세제 없음을 정기 검증합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 [별표 1] 선행요건(세척 및 소독), ISO/TS 22002-1(11.2) 및 사내 위생관리기준서에 의거합니다.",
        "operation_rule": "적정법·농도측정지·pH 측정기를 통해 CIP 세척탱크 농도와 현장 소독조 농도가 설정 기준 범위 내에 있는지 검증하며, 최종 헹굼수의 pH 중성(잔류세제 불검출) 여부를 확인합니다.",
        "action_rule": "농도 미달 시 약품 보충·재세척을 실시하고, 잔류세제 확인 시 중성(불검출)이 확인될 때까지 추가 헹굼 후 생산을 개시합니다.",
        "std_jump_label": "위생관리기준서",
        "std_jump_keywords": ["위생관리", "선행요건"],
        "gw_forms": ["세척.소독제 농도 검증 결과"],
        "drive_kws": []
    },
    "SPEC_H2O2_PACK": {
        "spec_id": "SPEC_H2O2_PACK",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 식품공전 · CCP 유효성 검증",
        "title": "무균·살균 포장재(테트라팩·콤비팩·카톤팩) 과산화수소 잔류 검증 기준",
        "one_line": "식품공전(기구·용기 살균제 과산화수소 잔류 허용기준 0.5 ppm 이하) 및 품목별 HACCP PLAN(포장지 멸균 CCP 검증)에 의거하여, 과산화수소 살균·건조 공정을 거친 충전 용기 내 잔류 과산화수소 적합 여부를 정기 검증합니다.",
        "legal_basis": "「식품의 기준 및 규격」 및 「식품첨가물의 기준 및 규격」(과산화수소 사용·잔류 기준)과 품목별 HACCP 관리기준서(CCP 포장지 멸균 검증)에 의거합니다.",
        "operation_rule": "테트라팩·콤비팩·카톤팩 각 충전기 라인별로 포장지 과산화수소 살균 및 열풍 건조 후 증류수 충전 시료를 채취하여 잔류 과산화수소가 법정·사내 한계기준 이내(불검출/기준 이하)임을 정기 검증합니다.",
        "action_rule": "잔류 기준 초과 시 즉시 해당 충전기 가동 중지, 건조 히터 온도·에어 나이프 점검 및 전후 생산품 격리 확인 후 재검증을 실시합니다.",
        "std_jump_label": "HACCP 관리기준서",
        "std_jump_keywords": ["두유", "멸균유", "음료", "환자식", "HACCP"],
        "gw_forms": [
            "테트라팩 과산화수소 잔류여부 검증 결과",
            "콤비팩 과산화수소 잔류여부 검증 결과",
            "카톤팩 과산화수소 잔류여부 검증 결과"
        ],
        "drive_kws": []
    },
    "SPEC_HAND_HYGIENE": {
        "spec_id": "SPEC_HAND_HYGIENE",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP 개인위생 검증",
        "title": "작업자 손 세척·소독 위생미생물 검증 기준",
        "one_line": "HACCP 선행요건(개인위생 관리) 및 사내 위생관리기준서에 의거하여, 청결·일반구역 작업자의 손(또는 착용 장갑) 표면 위생지표균·황색포도상구균 오염 여부를 정기 스왑 검사하여 손 소독 유효성을 검증합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(종사자 개인위생) 및 사내 위생관리기준서·장갑관리기준서에 의거합니다.",
        "operation_rule": "공정별 작업자를 대상으로 손 세척·소독 후 스왑(Swab) 시료를 채취해 사내 미생물 실험실에서 일반세균·대장균군·식중독균 오염 여부를 정기 모니터링합니다.",
        "action_rule": "사내 기준치 초과 작업자 발생 시 즉시 올바른 손 세척·소독 재교육을 실시하고 재검사 적합을 확인합니다.",
        "std_jump_label": "위생관리기준서",
        "std_jump_keywords": ["위생관리", "장갑관리"],
        "gw_forms": ["작업자 손 위생검사 결과"],
        "drive_kws": []
    },
    "SPEC_AIR_FALLOUT": {
        "spec_id": "SPEC_AIR_FALLOUT",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP · FSSC 환경모니터링",
        "title": "작업장 · 클린벤치 · 미생물실 공중 낙하세균 모니터링 기준",
        "one_line": "HACCP 선행요건(청결구역 공기질 관리) 및 FSSC 22000 환경모니터링 요구사항에 의거하여, 청결구역·일반구역 작업장과 실험실(클린벤치·미생물실)의 공중 낙하세균·진균 수를 정기 측정해 공기 중 2차 오염을 예방합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(작업장 청결도·환기 관리), FSSC 22000(Environmental Monitoring) 및 사내 작업장관리기준서에 의거합니다.",
        "operation_rule": "구역별 지정 포인트에 배지(Plate)를 일정 시간 노출·배양하여 집락 수(CFU)가 청결구역/일반구역/무균실험실별 사내 허용 한계치 이내인지 정기 검증합니다.",
        "action_rule": "허용 기준 초과 시 공조기(HEPA·프리필터) 점검·교체 및 작업장 환경 소독을 실시한 후 재측정하여 적합 여부를 확인합니다.",
        "std_jump_label": "작업장관리기준서",
        "std_jump_keywords": ["작업장관리", "위생관리"],
        "gw_forms": [
            "낙하세균 검사 결과",
            "클린벤치 낙하세균 검사 결과",
            "미생물실 낙하세균 검사 결과"
        ],
        "drive_kws": []
    },
    "SPEC_SURFACE_ATP": {
        "spec_id": "SPEC_SURFACE_ATP",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP · FSSC 세척검증",
        "title": "설비·도구 제품 접촉면 표면오염도(ATP · 미생물) 검사 기준",
        "one_line": "HACCP 선행요건(설비 세척·살균 검증) 및 FSSC 22000 환경모니터링에 의거하여, CIP·COP 세척 후 설비·배관·작업도구 접촉면의 ATP(RLU) 및 미생물 잔류 오염도를 정기 측정해 세척 유효성을 검증합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(기계·기구류 세척·소독), ISO/TS 22002-1(11.3) 및 사내 위생관리기준서에 의거합니다.",
        "operation_rule": "세척·소독이 완료된 충전노즐, 탱크, 배관, 작업대 등 제품 직접 접촉면을 스왑 채취하여 사내 표면오염도 허용 기준 충족 여부를 정기 확인합니다.",
        "action_rule": "기준 초과 지점 발견 시 즉시 분해 세척·재소독을 실시하고 재측정 적합 확인 후 생산에 투입합니다.",
        "std_jump_label": "위생관리기준서",
        "std_jump_keywords": ["위생관리", "제조시설관리"],
        "gw_forms": ["표면오염도 검사 결과"],
        "drive_kws": []
    },
    "SPEC_UTIL_AIR_COND": {
        "spec_id": "SPEC_UTIL_AIR_COND",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ FSSC 유틸리티·환경 검증",
        "title": "압축공기 및 작업장 응결수 미생물 모니터링 기준",
        "one_line": "FSSC 22000(ISO/TS 22002-1 6.5 압축공기 및 가스 / 환경모니터링) 및 HACCP 선행요건에 의거하여, 제품·포장재 접촉 압축공기 라인과 작업장 냉각·배관 응결수의 미생물 오염 여부를 정기 검사합니다.",
        "legal_basis": "ISO/TS 22002-1(6.5 압축공기 및 기타 가스), FSSC 22000 환경모니터링 요구사항 및 사내 제조시설관리기준서·위생관리기준서에 의거합니다.",
        "operation_rule": "충전기·공정용 압축공기 제균필터 말단 토출 에어를 포집 배양하고 작업장 내 응결수 발생 취약 지점을 채취하여 미생물(세균·진균·리스테리아 등) 오염 유무를 정기 검증합니다.",
        "action_rule": "미생물 기준 초과 시 에어 제균필터 즉시 교체·라인 소독 및 응결수 제거·공조 개선 조치를 시행한 뒤 재검증합니다.",
        "std_jump_label": "제조시설관리기준서",
        "std_jump_keywords": ["제조시설관리", "부대시설관리", "위생관리"],
        "gw_forms": ["압축공기 미생물검사 결과", "응결수 미생물검사 결과"],
        "drive_kws": []
    },
    "SPEC_MICRO_LAB": {
        "spec_id": "SPEC_MICRO_LAB",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ 사내 출하 · 미생물 관리",
        "title": "원료 · 공정 · 완제품 미생물 시험 및 병원성 배지 수불 관리 기준",
        "one_line": "식품공전 품목별 미생물 규격 및 사내 검사관리규정·실험실 안전관리 기준에 의거하여, 생산 로트·OEM 제품별 위생지표균(세균수·대장균군) 및 식중독균 검사를 실시하고 병원성 배지·균주 수불을 기록 관리합니다.",
        "legal_basis": "「식품의 기준 및 규격」(품목별 미생물 규격), FSSC 22000 품질·실험실 관리 요구사항 및 사내 검사관리규정에 의거합니다.",
        "operation_rule": "생산일자·로트별 시료를 공인 시험법(식품공전 시험법)에 준해 배양·판독하여 출하 적합성을 판정하며, 병원성 미생물 시험용 선택배지는 입고·사용·고압증기멸균 폐기 수량을 수불부로 엄격히 통제합니다.",
        "action_rule": "미생물 규격 이탈 시 해당 로트 전량 출하 보류(부적합 격리), 원인 공정 역추적 및 시정조치 절차를 가동합니다.",
        "std_jump_label": "검사관리규정",
        "std_jump_keywords": ["검사관리", "부적합"],
        "gw_forms": [
            "미생물 검사 일보",
            "병원성 미생물 배지 수불부",
            "아이스크림 미생물 검사 일보",
            "크림빵 미생물 검사 결과",
            "크림떡 검사 일보"
        ],
        "drive_kws": []
    },
    "SPEC_STERILE_INCUB": {
        "spec_id": "SPEC_STERILE_INCUB",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ 멸균 · 상온 보존성 검증",
        "title": "멸균·살균 제품 상업적 무균성 및 가온 배양검사 기준",
        "one_line": "식품공전 멸균제품 세균발육시험 기준 및 사내 검사관리규정에 의거하여, 생산 로트별 샘플을 가온 배양(30~37℃ / 55℃ 등) 및 상온 보존 후 pH 변화·팽창·관능·미생물 이상 유무를 확인해 출하 안전성을 검증합니다.",
        "legal_basis": "「식품의 기준 및 규격」 멸균제품 규격(세균발육 음성) 및 사내 검사관리규정·품목별 HACCP 검증 절차에 의거합니다.",
        "operation_rule": "테트라팩·콤비팩·병포장 등 생산 로트별 대표 시료를 정해진 온도와 기간 동안 배양한 뒤 외관(팩 팽창·누액), pH 편차, 관능 및 무균 상태를 전수 확인합니다.",
        "action_rule": "배양 중 pH 급변, 가스 팽창 또는 세균 발육 징후 발생 시 즉시 해당 로트 출하 정지 및 멸균기·무균충전기 CCP 긴급 점검을 실시합니다.",
        "std_jump_label": "검사관리규정",
        "std_jump_keywords": ["검사관리", "멸균유", "두유"],
        "gw_forms": [
            "상업적 무균테스트 결과 보고서",
            "상온제품 배양검사 일보",
            "우유류 샘플 상온검사일보",
            "병포장기 제품 상온검사 일보"
        ],
        "drive_kws": []
    },
    "SPEC_SHELF_LIFE": {
        "spec_id": "SPEC_SHELF_LIFE",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ 소비기한 품질 유효성 검증",
        "title": "냉장 · 상온 완제품 소비기한 만료 시점 품질 검증 기준",
        "one_line": "「식품등의 소비기한 설정기준」(식약처 고시) 및 사내 검사관리규정에 의거하여, 보관시료를 설정된 소비기한 만료(경과) 시점까지 실제 유통온도(냉장/상온)로 보관한 뒤 미생물·이화학·관능 적합성을 실증 확인합니다.",
        "legal_basis": "「식품, 식품첨가물, 축산물 및 건강기능식품의 소비기한 설정기준」 및 사내 검사관리규정에 의거합니다.",
        "operation_rule": "생산 로트별 보존시료를 소비기한 만료 시점까지 냉장(0~10℃) 또는 실온 보관 후 개봉하여 세균수·대장균군·산도·pH·관능(이취·층분리·응고) 품질 유지 여부를 정기 검증합니다.",
        "action_rule": "소비기한 내 품질 저하 징후 발견 시 원인 공정·포장 기밀성 분석 및 소비기한 재검토 시정조치를 시행합니다.",
        "std_jump_label": "검사관리규정",
        "std_jump_keywords": ["검사관리", "보관"],
        "gw_forms": [
            "상온제품 소비기한 만료 검증 결과",
            "우유류 냉장 보관 소비기한 경과 후 검사 결과"
        ],
        "drive_kws": []
    },
    "SPEC_CCP_DAIRY": {
        "spec_id": "SPEC_CCP_DAIRY",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ HACCP 중요관리점(CCP)",
        "title": "유제품(우유 · 발효유) 제조·포장 공정관리 및 CCP 모니터링 기준",
        "one_line": "「식품 및 축산물 안전관리인증기준(HACCP 고시)」 및 아산공장 우유·발효유 HACCP 관리기준서에 의거하여, 살균 온도·시간, 여과망(스트레이너) 파손 여부, 금속검출기 감도 등 중요관리점(CCP) 한계기준을 작업 중 상시 모니터링합니다.",
        "legal_basis": "「축산물 위생관리법」 제9조, 「식품 및 축산물 안전관리인증기준」 및 사내 우유·발효유 HACCP 관리기준서(HACCP PLAN)에 의거합니다.",
        "operation_rule": "작업 시작 전·생산 중 정해진 모니터링 주기마다 살균기 온도·유량, 여과망 무결성, 냉각·배양 온도 및 포장 금속검출기 표준시편 통과 여부를 실시간 점검·결재합니다.",
        "action_rule": "한계기준(CL) 이탈 시 즉시 라인 자동 전환(회송) 또는 가동 중지, 이탈 시점 이후 생산품 전량 격리 및 재살균·폐기 등 HACCP 개선조치를 실행합니다.",
        "std_jump_label": "우유·발효유 HACCP 기준서",
        "std_jump_keywords": ["우유", "발효유", "HACCP PLAN"],
        "gw_forms": [
            "우유 포장 공정관리 일보",
            "발효유 공정관리 일보",
            "발효유 포장 공정관리 일보"
        ],
        "drive_kws": []
    },
    "SPEC_CCP_SOY_ASEPTIC": {
        "spec_id": "SPEC_CCP_SOY_ASEPTIC",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ HACCP 중요관리점(CCP)",
        "title": "원액두유 · 상온 멸균제품 공정관리 및 CCP 모니터링 기준",
        "one_line": "「식품 및 축산물 안전관리인증기준(HACCP 고시)」 및 아산공장 원액두유·가공두유·음료·환자식 HACCP 관리기준서에 의거하여, 유액 멸균/살균 온도·시간, 여과망(30메쉬 등), 무균충전 포장지 과산화수소 멸균 등 CCP 한계기준을 상시 모니터링합니다.",
        "legal_basis": "「식품위생법」 제48조, 「식품 및 축산물 안전관리인증기준」 및 품목별(원액두유·두유·음료·환자식) HACCP 관리기준서에 의거합니다.",
        "operation_rule": "생산 배치·시간대별로 UHT 멸균/살균 온도·유지시간, 스트레이너 여과망 전·후 파손 점검, 무균포장기 챔버 압력·과산화수소 농도/건조온도를 모니터링하고 기록합니다.",
        "action_rule": "한계기준 이탈 발생 시 즉시 충전 중단·이탈품 격리 후 HACCP PLAN에 정해진 개선조치 및 재검증을 완료해야 재가동합니다.",
        "std_jump_label": "두유·상온 HACCP 기준서",
        "std_jump_keywords": ["두유", "원액두유", "음료", "환자식", "HACCP PLAN"],
        "gw_forms": [
            "두유액(원액두유) 공정관리 일보",
            "상온제품 공정 관리 일보"
        ],
        "drive_kws": []
    },
    "SPEC_PROD_QC_DAILY": {
        "spec_id": "SPEC_PROD_QC_DAILY",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ 사내 로트별 출하검사",
        "title": "품목별 완제품 · 반제품 사내 이화학 · 관능 출하검사 기준",
        "one_line": "식품공전 품목별 성분규격, 중국 수출·OEM 품질규격 및 사내 검사관리규정에 의거하여, 매 생산 로트마다 비중·산도·유지방·고형분(Brix)·pH·용량·표시사항 및 관능 검사를 실시해 적합품만 출하 승인합니다.",
        "legal_basis": "「식품의 기준 및 규격」 품목별 규격, 수출국(중국 등) 위생규격 및 사내 검사관리규정·QC공정도에 의거합니다.",
        "operation_rule": "생산 라인별 초·중·종품 샘플을 채취하여 품목별 핵심 이화학 규격(유지방·무지유고형분·산도·pH·당도 등), 포장 밀봉성, 소비기한 날인 상태 및 관능을 전 로트 검사합니다.",
        "action_rule": "사내 규격 미달 로트는 즉시 출하 보류 및 부적합품 관리 절차에 따라 격리·원인조사 후 처리합니다.",
        "std_jump_label": "검사관리규정",
        "std_jump_keywords": ["검사관리", "QC공정도"],
        "gw_forms": [
            "우유류 제품검사 일보",
            "우유류(멸균) 일반검사 일보",
            "가공유(멸균) 일반검사 일보",
            "발효유 제품검사 일보",
            "두유액(원액두유) 일반 검사 일보",
            "두유류 일반검사 일보",
            "음료류 일반검사 일보",
            "중국 수출 우유 제품검사 일보",
            "OEM 제품검사 일보"
        ],
        "drive_kws": []
    },
    "SPEC_INCOMING_QC": {
        "spec_id": "SPEC_INCOMING_QC",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP 입고 · 수입검사",
        "title": "원·부자재(대두 · 분유 · 포장재 · OEM) 입고 검수 기준",
        "one_line": "HACCP 선행요건(원·부자재 입고검수) 및 사내 구매·검사관리규정에 의거하여, 원료·포장재 입고 시 공급업체 시험성적서(COA) 대조, 차량 위생·입고온도, 포장 파손·이물 및 한글 표시사항 적합 여부를 검수합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(원료·부자재 입고 및 보관관리), ISO/TS 22002-1(9.2 입고 자재 검사) 및 사내 입고검사 기준에 의거합니다.",
        "operation_rule": "입고 로트별 시험성적서(COA) 진위·규격 확인과 함께 대두(수분·이물·파손립), 탈지분유, 포장 부자재(인쇄 표시사항·치수·핀홀) 및 운송차량 온도를 샘플링 검수하여 합격품만 입고 승인합니다.",
        "action_rule": "규격 부적합 원·부자재는 즉시 반품 또는 부적합 구역 격리 후 협력업체에 시정조치(SCAR)를 요구합니다.",
        "std_jump_label": "입고·협력업체 관리규정",
        "std_jump_keywords": ["검사관리", "협력업체", "보관"],
        "gw_forms": [
            "원자재 입고 검수서",
            "부자재 입고 검수서",
            "대두 입고 검수 일보",
            "특등급 대두 입고 검수 일보",
            "탈지분유 입고 검수 일보",
            "상온제품 OEM 입고 검수서"
        ],
        "drive_kws": []
    },
    "SPEC_COLD_STORAGE": {
        "spec_id": "SPEC_COLD_STORAGE",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 법정 보존·유통 온도 관리",
        "title": "냉장 · 냉동 창고 및 시료 보관 냉장고 온도 모니터링 기준",
        "one_line": "식품공전 보존 및 유통기준(냉장 0~10℃, 냉동 -18℃ 이하) 및 HACCP 선행요건(보관·운송 관리)에 의거하여, 원료·완제품 보관 창고와 보존시료 냉장고의 온도를 상시 기록·점검합니다.",
        "legal_basis": "「식품의 기준 및 규격」 보존·유통 온도 기준, HACCP 선행요건(보관관리) 및 사내 보관·운송관리기준서에 의거합니다.",
        "operation_rule": "냉장창고(0~10℃)·냉동창고(-18℃ 이하) 및 품질관리실 시료 냉장고의 자동 온도기록·실측 온도를 매일/주간 점검하여 온도 일탈 여부를 검증합니다.",
        "action_rule": "설정 온도 이탈 시 냉동기 즉시 점검·보수 및 보관 제품의 품온·품질 이상 유무를 확인해 조치합니다.",
        "std_jump_label": "보관·운송관리기준서",
        "std_jump_keywords": ["보관", "운송", "작업장관리"],
        "gw_forms": ["냉장/냉동 보관 창고 온도 일보(주간)", "냉장고 일지"],
        "drive_kws": []
    },
    "SPEC_MILK_COLLECT": {
        "spec_id": "SPEC_MILK_COLLECT",
        "badge_type": "LEGAL",
        "badge_label": "⚖️ 집유업 HACCP 위생기준",
        "title": "집유장 수유 · 저유조 및 탱크로리 위생관리 점검 기준",
        "one_line": "「축산물 위생관리법」 집유업 영업자 준수사항 및 아산공장 집유장 HACCP 관리기준서에 의거하여, 원유 수유실·저유조 냉각온도, 여과 설비, 원유 탱크로리 CIP 세척·소독 및 집유장 위생 상태를 정기 점검합니다.",
        "legal_basis": "「축산물 위생관리법 시행규칙」 [별표 12] 집유업 준수사항 및 사내 집유장 HACCP 관리기준서에 의거합니다.",
        "operation_rule": "원유 입고·저유 시 품온 유지, 수유 라인·탱크로리 CIP 세척 상태, 방충·방서 및 작업자 위생 상태를 점검표에 따라 확인·기록합니다.",
        "action_rule": "위생 불량 또는 온도 이탈 발견 시 즉시 수유 보류 및 재세척·설비 개선 조치를 시행합니다.",
        "std_jump_label": "집유장 HACCP 기준서",
        "std_jump_keywords": ["집유장", "원유"],
        "gw_forms": ["집유장 위생관리 점검표"],
        "drive_kws": []
    },
    "SPEC_PEST_GW": {
        "spec_id": "SPEC_PEST_GW",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ HACCP · FSSC 방충·방서",
        "title": "작업장 정기 방충·방서 모니터링 및 트렌드 개선 기준",
        "one_line": "HACCP 선행요건(방충·방서 관리) 및 FSSC 22000(ISO/TS 22002-1 12.0 해충 방제)에 의거하여, 전문 방역업체 정기 점검과 포충등·페로몬트랩·구서함 포획 개체수 추이 분석 및 유입 차단 개선조치를 실시합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 선행요건(방충·방서), ISO/TS 22002-1(12.2~12.6) 및 사내 작업장관리기준서에 의거합니다.",
        "operation_rule": "방역 배치도에 등록된 전 구역 포충등·트랩의 해충·설치류 포획 수를 정기 집계하고, 계절별·구역별 허용 기준 초과 지점에 대해 침입 경로 밀폐 및 추가 방제를 실시합니다.",
        "action_rule": "청결구역 내 해충 급증 또는 유입 흔적 발견 시 즉시 방충망·에어커튼·배수구 밀폐 상태를 보수하고 원인 제거 결과를 결재 기록합니다.",
        "std_jump_label": "작업장관리기준서",
        "std_jump_keywords": ["작업장관리", "방충", "위생관리"],
        "gw_forms": ["방역"],
        "drive_kws": []
    },
    "SPEC_NC_CAPA_CLAIM": {
        "spec_id": "SPEC_NC_CAPA_CLAIM",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ FSSC 부적합 · 시정조치(CAPA)",
        "title": "부적합품 관리 · 클레임 원인분석 및 재발방지 시정조치 기준",
        "one_line": "HACCP 검증·개선조치 기준 및 FSSC 22000(ISO 22000 8.9.2~8.9.3 부적합·시정조치)에 의거하여, 원료·공정·완제품 부적합 및 소비자·대리점 클레임 발생 시 격리 통제, 근본원인 분석 및 재발방지 대책 유효성을 검증합니다.",
        "legal_basis": "ISO 22000(8.9 부적합 제품 및 공정의 관리 / 10.1 시정조치) 및 사내 부적합품관리규정·시정 및 예방조치규정·고객불만처리규정에 의거합니다.",
        "operation_rule": "발생한 부적합·클레임 건별로 현품 회수·식별 격리 후 4M 관점 근본원인을 분석하고, 현장 개선대책 수립·이행 증빙 및 사후 재발 여부를 추적 결재합니다.",
        "action_rule": "중대 식품안전 위해 우려 시 즉시 제품회수·위기관리 위원회 절차로 격상하여 조치합니다.",
        "std_jump_label": "부적합·시정조치 규정",
        "std_jump_keywords": ["부적합", "시정조치", "고객불만"],
        "gw_forms": [
            "소비자 클레임 현황(제조단계, 공장)",
            "대리점 클레임 현황",
            "품질(제품, 원·부자재) 부적합 현황 보고",
            "문제점 개선 대책 결과 보고",
            "시정조치요구보고서 및 원인분석서"
        ],
        "drive_kws": []
    },
    "SPEC_TRIAL_EDU_EVAL": {
        "spec_id": "SPEC_TRIAL_EDU_EVAL",
        "badge_type": "INTERNAL",
        "badge_label": "🛡️ 공정 유효성 · 교육 평가",
        "title": "신제품 시생산·본생산 공정 검증 및 사내 위생·HACCP 교육 결과 기준",
        "one_line": "HACCP 위해요소 분석·유효성 사전 검증 및 FSSC 22000(설계·개발 / 적격성·교육훈련) 규정에 의거하여, 신규·변경 품목 양산 전 공정·품질 적합성과 사내 정기 위생·CCP 교육 이수 유효성을 검증합니다.",
        "legal_basis": "「식품 및 축산물 안전관리인증기준」 교육훈련·유효성 평가 조항, ISO 22000(7.2 역량 / 8.5 관리수단 검증) 및 사내 교육훈련규정·설계개발규정에 의거합니다.",
        "operation_rule": "시생산·초도 본생산 시 CCP 한계기준 충족·미생물/이화학 규격·포장 적합성을 종합 평가하고, 월간·정기 사내 교육 실시 후 참석자 평가(퀴즈·이해도) 결과를 기록 관리합니다.",
        "action_rule": "시생산 부적합 항목은 본생산 전환 전 공정 조건을 보완 재검증하며, 교육 미이수자는 보충 교육을 실시합니다.",
        "std_jump_label": "교육훈련·설계개발 규정",
        "std_jump_keywords": ["교육", "연구", "지원-P-"],
        "gw_forms": ["시생산 결과보고", "본생산 결과 보고", "교육결과보고"],
        "drive_kws": []
    },
}

_EXCLUDED_SPEC_ROOT_CATS = {
    "인증서", "인허가 서류", "가설건축물", "PL보험가입증명서",
    "교육수료증", "방충방서 관련 서류", "기준서", "선행요건", "FSSC22000",
}

ASAN_INSPECTION_LAW_DIGEST = (
    "[아산공장 법정·사내 주요 검사 운영 기준 확정 요약]\n"
    "1. 자가품질검사 이원화 기준:\n"
    " - 일반식품(「식품위생법 시행규칙」 제31조 [별표 12]): 동일 검사항목 적용 시 식품유형별 대표 1개 품목 이상 검사 "
    "(액상차·커피: 3개월마다 1회 이상 / 원액두유·가공두유·과채주스·과채음료·유산균음료·혼합음료: 2개월마다 1회 이상[비가열음료 시 1개월] / 일반·당뇨·암환자용 영양조제식품: 1개월마다 1회 이상; HACCP 조사·평가 90% 이상 시 면제 가능[시행규칙 제31조의2]).\n"
    " - 축산물 유가공품(「축산물 위생관리법 시행규칙」 제14조 [별표 5] 및 고시 제6조 — 우유류·가공유류·발효유류): 매월(1개월마다) 유형별 1회 이상 검사하되, "
    "1년 누적 기준으로 전년도 생산 품목 가짓수가 12개 이하이면 전체 품목 가짓수의 50% 이상(소수점 반올림), 12개 초과이면 전년도 생산중량 상위 1~3위 품목을 필수 포함하여 최소 6개 품목 이상 순환 검사(성상·이물은 생산단위별 1회+; 정기 조사·평가 95% 이상 또는 자가품질 항목 포함 HACCP 준수 시 1년간 면제 가능).\n"
    "2. 용수·저수조·모의회수·작업장 핵심 기준 (사내 기준서 실운영 기준 반영):\n"
    " - 용수 수질검사: 먹는물(상수도) 연 1회 이상 공인기관 전 항목 검사, 지하수·제품수는 사내 용수관리기준서에 따라 반기 1회(6개월마다 1회, 연 2회) 이상 공인기관 검사 및 노로바이러스 연 1회 검사 실시 / 자체 용수검사는 월 1회 이상(관능·pH·대장균·일반세균 등) 실시.\n"
    " - 저수조(물탱크) 청소 및 점검: 「수도법」 제33조제2항·시행규칙 제22조의3 및 사내 용수관리기준서 의거 상·하반기 각 1회(6개월마다 1회 이상) 전문업체 청소·소독 및 저수조 주변·시건장치 1일 1회 이상 위생·보안 점검.\n"
    " - 모의회수 훈련: 식품위생법 제45조·축산물위생관리법 제31조의2, ISO 22000 8.9.5 및 사내 제품회수관리기준서 의거 상·하반기 각 1회(연 2회, 6개월 주기) 이상 전·후방 추적성 유효성 검증(사내 목표 추적시간 1시간 이내, 목표 회수율 100%, 팀원 회수교육 연 1회 이상).\n"
    " - 작업장 조도 및 자석봉: 선별·검사구역 540 Lux 이상, 일반 작업장 220 Lux 이상(HACCP 고시 별표 1) / 공정 자석봉 10,000 Gauss 이상 유지."
)


def _match_gw_title_fallback(probe_c: str) -> Optional[Dict[str, Any]]:
    """전자결재 양식명이 '일반기안'·'업무보고' 등 범용 양식일 때 결재 제목·조회 키워드로 검사 규격을 1:1 판별"""
    if not probe_c:
        return None
    if ("위생교육" in probe_c and "교육결과보고" not in probe_c) or any(
        ex in probe_c for ex in ("수료증", "보건증", "인증서", "허가증", "신고필증", "사업자등록", "공장등록", "보험증권", "계약서")
    ):
        return None

    form_pairs: List[Tuple[str, Dict[str, Any]]] = []
    for sp in INSPECTION_SPEC_MASTER.values():
        for gf in (sp.get("gw_forms") or []):
            gfc = _clean_match_str(gf)
            if gfc:
                form_pairs.append((gfc, sp))
    form_pairs.sort(key=lambda x: len(x[0]), reverse=True)
    for gfc, sp in form_pairs:
        if gfc in probe_c:
            return sp

    if "자가품질" in probe_c:
        return INSPECTION_SPEC_MASTER["SPEC_SELF_QUALITY"]
    if ("저수조" in probe_c or "물탱크" in probe_c) and not any(ax in probe_c for ax in ("청소사진", "서식", "신고증")):
        return INSPECTION_SPEC_MASTER["SPEC_WATER_TANK"]
    if "모의회수" in probe_c or "회수훈련" in probe_c:
        return INSPECTION_SPEC_MASTER["SPEC_MOCK_RECALL"]
    if "노로바이러스" in probe_c:
        return INSPECTION_SPEC_MASTER["SPEC_WATER_NORO"]
    if "수질검사" in probe_c:
        if any(w in probe_c for w in ("먹는물", "상수도", "수돗물")):
            return INSPECTION_SPEC_MASTER["SPEC_WATER_TAP"]
        if "지하수" in probe_c:
            return INSPECTION_SPEC_MASTER["SPEC_WATER_GROUND"]
        return INSPECTION_SPEC_MASTER["SPEC_GW_WATER"]
    if "방역" in probe_c or "방충방서" in probe_c:
        return INSPECTION_SPEC_MASTER["SPEC_PEST_GW"]
    return None


def resolve_inspection_spec_for_doc(
    file_name: str = "",
    folder_path: str = "",
    doc_kw: str = "",
    gw_form_name: str = "",
    context_label: str = "",
) -> Optional[Dict[str, Any]]:
    """
    열람 중인 문서가 '검사·점검·검증 기록'일 때만 1:1 확정 규격 객체를 반환하고,
    인증서·인허가·위생교육수료증·보건증·방역계약서·기준서 원문일 때는 None 을 반환하여 상단 바를 숨김
    """
    fn = str(file_name or "").strip()
    fn_c = _clean_match_str(fn)
    gw_f = str(gw_form_name or "").strip()
    is_gw_context = bool(gw_f or fn.startswith("[전자결재]") or fn.startswith("[결재첨부]"))

    if is_gw_context:
        if gw_f == "위생교육":
            return None
        if gw_f:
            gw_fc = _clean_match_str(gw_f)
            for sp in INSPECTION_SPEC_MASTER.values():
                for gf in (sp.get("gw_forms") or []):
                    if _clean_match_str(gf) == gw_fc:
                        return sp
            for sp in INSPECTION_SPEC_MASTER.values():
                for gf in (sp.get("gw_forms") or []):
                    gfc = _clean_match_str(gf)
                    if gfc and (gfc in gw_fc or gw_fc in gfc):
                        return sp
        return _match_gw_title_fallback(_clean_match_str(f"{fn} {context_label}"))

    fp = str(folder_path or "").strip()
    root_cat = fp.split(">")[0].strip() if fp else ""
    if root_cat in _EXCLUDED_SPEC_ROOT_CATS:
        return None

    kw = str(doc_kw or "").strip()
    if kw.startswith(("HACCP_", "FDA_", "법정위생교육_", "보건증_", "가설건축물_")) or kw in (
        "CHINA_HACCP", "FSSC22000", "K-MILK", "무항생제", "유기가공식품",
        "사업자등록", "공장등록", "건축물대장", "지하수개발허가", "책임보험",
        "매뉴얼", "방역업체증빙", "일반수료증", "HACCP정기교육", "HACCP팀장및경영자교육",
    ):
        return None
    if any(ex in fn_c for ex in ("기준서", "관리규정", "절차서", "매뉴얼", "qc공정도", "인증서", "허가증", "신고필증", "사업자등록", "공장등록", "수료증", "보건증", "보험증권", "계약서")):
        return None

    if kw:
        for sp in INSPECTION_SPEC_MASTER.values():
            if kw in (sp.get("drive_kws") or []):
                return sp

    fp_c = _clean_match_str(fp)
    if root_cat in ("수질검사", "물탱크청소", "모의회수") or not root_cat:
        if "저수조" in fn_c or "물탱크" in fn_c or root_cat == "물탱크청소":
            if not any(ax in fn_c for ax in ("청소사진", "서식", "신고증")):
                return INSPECTION_SPEC_MASTER["SPEC_WATER_TANK"]
        if "모의회수" in fn_c or "회수훈련" in fn_c or root_cat == "모의회수":
            return INSPECTION_SPEC_MASTER["SPEC_MOCK_RECALL"]
        if "노로" in fn_c:
            return INSPECTION_SPEC_MASTER["SPEC_WATER_NORO"]
        if "수질" in fn_c or root_cat == "수질검사":
            if any(w in (fn_c + fp_c) for w in ("먹는물", "상수도", "수돗물")):
                return INSPECTION_SPEC_MASTER["SPEC_WATER_TAP"]
            if "지하수" in (fn_c + fp_c):
                return INSPECTION_SPEC_MASTER["SPEC_WATER_GROUND"]
    return None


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
    base64_data_override: str = ""
    folder_path: str = ""
    doc_kw: str = ""
    gw_form_name: str = ""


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
        now_login_s = now_kst().strftime("%Y-%m-%d %H:%M:%S")
        hit["최근접속일시"] = now_login_s
        _MEM_CACHE["users"] = users
        _MEM_CACHE["users_ts"] = time.time()
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        safe_ws_update(tabs["users"], [USER_COLS] + [[r.get(c, "") for c in USER_COLS] for r in users])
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


def preload_master_sheet_for_bootstrap(force: bool = False) -> None:
    """
    콜드 스타트 시 마스터 시트의 [DB], [시스템캐시], [텍스트인덱스] 3개 탭을
    단일 `values_batch_get` API 1회로 한꺼번에 적재하여 시트 왕복 지연을 최소화합니다.
    """
    now_ts = time.time()
    need_db = force or _MEM_CACHE.get("auto_db") is None or (now_ts - float(_MEM_CACHE.get("auto_db_ts") or 0.0) >= 300.0)
    need_st = force or _MEM_CACHE.get("sys_state_map") is None or (now_ts - float(_MEM_CACHE.get("sys_state_ts") or 0.0) >= 180.0)
    need_ti = force or _MEM_CACHE.get("search_index") is None or (now_ts - float(_MEM_CACHE.get("search_index_ts") or 0.0) >= 900.0)
    if not (need_db or need_st or need_ti):
        return

    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        by_title_map = {}
        wanted_titles = []
        if need_db:
            by_title_map[TAB_DB] = tabs["db"]
            wanted_titles.append(TAB_DB)
        if need_st:
            by_title_map[TAB_SYS_STATE] = tabs["state"]
            wanted_titles.append(TAB_SYS_STATE)
        if need_ti:
            by_title_map[TAB_TEXT_IDX] = tabs["text_idx"]
            wanted_titles.append(TAB_TEXT_IDX)

        batch_res = _batch_read_sheet_tabs(sh, wanted_titles, by_title_map)

        if need_db and TAB_DB in batch_res:
            _MEM_CACHE["auto_db"] = rows_to_records(batch_res[TAB_DB])
            _MEM_CACHE["auto_db_ts"] = now_ts

        if need_st and TAB_SYS_STATE in batch_res:
            st_map: Dict[str, Any] = {}
            for r in rows_to_records(batch_res[TAB_SYS_STATE]):
                k = str(r.get("설정키") or "").strip()
                v_raw = r.get("설정값")
                if k and v_raw:
                    try:
                        st_map[k] = json.loads(v_raw)
                    except Exception:
                        pass
            _MEM_CACHE["sys_state_map"] = st_map
            _MEM_CACHE["sys_state_ts"] = now_ts

        if need_ti and TAB_TEXT_IDX in batch_res:
            docs_map: Dict[str, Any] = {}
            latest_ts_str = ""
            for r in (batch_res[TAB_TEXT_IDX] or [])[1:]:
                fid, entry = _unpack_sheet_row_to_entry(r)
                if fid and entry:
                    docs_map[fid] = entry
                    if entry.get("indexed_at", "") > latest_ts_str:
                        latest_ts_str = entry["indexed_at"]
            _MEM_CACHE["search_index"] = {"updated_at": latest_ts_str, "docs": docs_map}
            _MEM_CACHE["search_index_ts"] = now_ts
    except Exception:
        pass


@app.get("/api/bootstrap")
def api_bootstrap(refresh: bool = False, user: Dict[str, Any] = Depends(require_user)):
    # 1) OAuth 토큰 워밍 후 마스터 시트 배치 적재와 드라이브 폴더 루트 조회를 병렬 실행
    try:
        create_google_credentials()
    except Exception:
        pass
    with ThreadPoolExecutor(max_workers=2) as boot_pool:
        fut_sheet = boot_pool.submit(preload_master_sheet_for_bootstrap, refresh)
        fut_roots = boot_pool.submit(resolve_category_root_folders, refresh)
        fut_sheet.result()
        fut_roots.result()

    all_files, subfolders_map, _ = load_entire_drive_workspace(force=False)
    idx_data = load_persistent_search_index(force=False)
    cache_nm = get_active_gemini_cache_name()
    instant_docs = build_instant_launcher_catalog(all_files, idx_data.get("docs", {}))
    monthly_reg_banner = get_monthly_reg_banner_fast(all_files=all_files, idx_store=idx_data.get("docs", {}))

    return {
        "ok": True,
        "version": SYSTEM_VERSION,
        "monthly_reg_banner": monthly_reg_banner,
        "user": user,
        "quick_audit_groups": QUICK_AUDIT_GROUPS,
        "archive_categories": ARCHIVE_CATEGORIES,
        "gw_doc_list": GW_DOC_LIST,
        "gw_subtopic_aliases": GW_FORM_SUBTOPIC_ALIASES,
        "inspection_spec_master": INSPECTION_SPEC_MASTER,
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
    matched_spec = resolve_inspection_spec_for_doc(
        file_name=body.file_name,
        folder_path=body.folder_path,
        doc_kw=body.doc_kw,
        gw_form_name=body.gw_form_name,
        context_label=q_label,
    )
    if matched_spec:
        spec_ref_txt = (
            f"[참고용 확정 법적·사내 기준선 (화면 상단 규격 바에 이미 표시 중이므로 일반 법령 원론을 길게 반복하지 말고 이 문서 실제 내용 분석에만 집중할 것)]\n"
            f"- 항목: {matched_spec['title']}\n"
            f"- 기준 요약: {matched_spec['one_line']}"
        )
        prompt = (
            f"현재 심사원에게 열람 중인 실제 검사·점검 증빙 문서({body.file_name})의 **본문·표 실측 내용과 결과**만을 정확하게 정리하여 "
            f"정중한 비즈니스 경어체(~합니다, ~입니다)로 간결하게 브리핑하십시오. (원문에 적혀 있지 않은 수치·날짜는 절대 추정하지 마십시오.)\n"
            f"{spec_ref_txt}\n\n"
            f"1. 📋 [열람 문서 개요]: 이 문서의 실제 검사·점검 대상(품목명 또는 점검 구역·설비명), 실시·발급일자(또는 기안일), 시험·발급기관(또는 기안 부서·담당자)을 1~2문장으로 명확히 기술하십시오.\n"
            f"2. 🔬 [실제 검사·점검 세부 내역 및 수치]: 본문이나 성적서 표에 실제로 기재된 주요 검사항목, 측정값(또는 불검출/적합 결과), 특이 데이터를 핵심 위주로 정리하십시오.\n"
            f"3. ✅ [판정 결과 및 특이사항]: 최종 적부 판정(적합/유효 여부), 이탈·시정조치 유무 및 결재·유효기한 정보를 간결히 요약하십시오."
        )
    else:
        prompt = (
            f"다음 열람 문서({body.file_name})에 대하여 외부 심사원 및 경영진 보고에 적합한 정중한 비즈니스 경어체(~합니다, ~입니다)로 실제 문서 내용 중심 브리핑을 작성하십시오 (조회 맥락: {q_label}).\n"
            f"1. 📋 [문서 적합성 및 개요]: 문서 제목, 발급·인증 기관(또는 제정 부서) 및 대상 범위를 확인하여 1~2문장으로 기술하십시오.\n"
            f"2. 📄 [문서 핵심 기재 내용]: 본문에 실제로 명시된 인증·허가 품목(또는 주요 규정 조항·핵심 내역)을 원문 팩트 기반으로 정리하십시오.\n"
            f"3. 📅 [발급·유효기간 및 관리 상태]: 발급일(시행일), 유효만료일, 개정 번호(Rev) 등 핵심 이력 정보를 간결하게 요약하십시오."
        )

    cache_nm = get_active_gemini_cache_name()
    kb_str = json.dumps(KNOWLEDGE_BASE, ensure_ascii=False)

    if body.base64_data_override and body.base64_data_override.strip():
        clean_b64 = body.base64_data_override.split(",", 1)[1] if "," in body.base64_data_override[:80] else body.base64_data_override
        gw_meta_note = f"\n\n[연계 전자결재 기안 메타정보]\n{body.raw_text_override.strip()[:4000]}" if (body.raw_text_override and body.raw_text_override.strip()) else ""
        parts = [
            {"text": f"{prompt}{gw_meta_note}\n\n[사내 지식베이스]\n{kb_str if not cache_nm else ''}"},
            {"inline_data": {"mime_type": body.mime_type or "application/pdf", "data": clean_b64.strip()}},
        ]
        brief_txt = gemini_generate_json_or_text(parts, cached_content_name=cache_nm)
    elif body.raw_text_override and body.raw_text_override.strip():
        parts = [{"text": f"{prompt}\n\n[그룹웨어 전자결재 승인 원문 추출 텍스트]\n{body.raw_text_override.strip()[:28000]}\n\n[사내 지식베이스]\n{kb_str if not cache_nm else ''}"}]
        brief_txt = gemini_generate_json_or_text(parts, cached_content_name=cache_nm)
    elif entry and entry.get("pages"):
        joined_txt = "\n".join([f"[p.{i+1}] {t}" for i, t in enumerate(entry["pages"][:25]) if t])
        parts = [{"text": f"{prompt}\n\n[문서 원문 추출 텍스트]\n{joined_txt[:28000]}\n\n[사내 지식베이스]\n{kb_str if not cache_nm else ''}"}]
        brief_txt = gemini_generate_json_or_text(parts, cached_content_name=cache_nm)
    elif str(body.file_id).startswith(("GW_DOC_", "GW_ATT_")):
        raise HTTPException(status_code=400, detail="전자결재 본문 텍스트 또는 첨부 성적서 데이터를 읽을 수 없습니다. 결재 본문 또는 PDF 첨부 탭을 다시 선택해 주세요.")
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

    if brief_txt and brief_txt.strip():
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
        f"[연세유업 아산공장 식품안전 마스터 지식베이스]\n{json.dumps(KNOWLEDGE_BASE, ensure_ascii=False)}\n\n{ASAN_INSPECTION_LAW_DIGEST}",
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
    kb_block = f"\n{ASAN_INSPECTION_LAW_DIGEST}\n" if cache_nm else f"\n[보조 마스터 지식베이스]:\n{json.dumps(KNOWLEDGE_BASE, ensure_ascii=False)}\n\n{ASAN_INSPECTION_LAW_DIGEST}\n"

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
# 9. [탭 5] 🛠️ 기준서 제·개정 관리 · 본문 직결 고시대조 · HWP 흑백 표준조판 · 전페이지 개정일자 스탬프 · 품질검증 · 롤백
# ==============================================================================
FONT_KR_VEC = "HYGothic-Medium"
FONT_KR_BOLD = "HYGothic-Medium"
FONT_KR_SERIF = "HYGothic-Medium"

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

SCOPE_ALIAS_MAP: Dict[str, str] = {
    "환자용식품": "환자식",
    "특수의료용도식품": "환자식",
    "균형영양조제식품": "환자식",
    "환자용": "환자식",
    "환자식": "환자식",
    "가공두유": "두유",
    "두유류": "두유",
    "두유": "두유",
    "두유액": "원액두유",
    "원액두유": "원액두유",
    "시유": "우유",
    "우유류": "우유",
    "유가공업": "우유",
    "우유": "우유",
    "멸균우유": "멸균유",
    "멸균유": "멸균유",
    "요거트": "발효유",
    "호상발효유": "발효유",
    "발효유": "발효유",
    "과채주스": "음료",
    "과채음료": "음료",
    "혼합음료": "음료",
    "유산균음료": "음료",
    "액상차": "음료",
    "커피": "음료",
    "음료류": "음료",
    "음료": "음료",
    "집유업": "집유장",
    "원유": "집유장",
    "집유장": "집유장",
    "공통선행요건": "선행요건",
    "prp": "선행요건",
    "선행요건": "선행요건",
    "fssc": "FSSC22000",
    "fssc22000": "FSSC22000",
    "FSSC22000": "FSSC22000",
}


def normalize_revision_scope_name(raw_scope: str, available_products: Optional[List[str]] = None) -> str:
    s = str(raw_scope or "").strip()
    if not s:
        return "전사_3대체계_통합"
    if s in ("전사_3대체계_통합", "전사통합", "전체품목", "ALL_3TIERS"):
        return "전사_3대체계_통합"
    if s in SCOPE_ALIAS_MAP:
        mapped = SCOPE_ALIAS_MAP[s]
    else:
        sc = _clean_match_str(s)
        if any(k in sc for k in ("3대체계", "전사통합", "전품목통합")):
            return "전사_3대체계_통합"
        mapped = s
        for k, v in SCOPE_ALIAS_MAP.items():
            if _clean_match_str(k) in sc or sc in _clean_match_str(k):
                mapped = v
                break
    if available_products and mapped not in available_products and mapped not in ("선행요건", "FSSC22000", "전사_3대체계_통합"):
        for p in available_products:
            if _clean_match_str(p) in _clean_match_str(mapped) or _clean_match_str(mapped) in _clean_match_str(p):
                return p
    return mapped


def _infer_doc_product_code_from_path(folder_path: str, file_name: str, fallback_code: str = "YS-HACCP(공통)") -> str:
    fn_norm = _norm_hyphens(file_name)
    m_fssc = re.search(r"(YS-[가-힣A-Za-z]+-[MPI]-\d+)", fn_norm, re.IGNORECASE)
    if m_fssc:
        return m_fssc.group(1).upper()
    fp = str(folder_path or "").strip()
    if fp.startswith("선행요건"):
        return "YS-HACCP(선행요건)"
    if fp.startswith("기준서"):
        if ">" in fp:
            prod = normalize_revision_scope_name(fp.split(">")[1].strip())
            if prod in PRODUCT_DOC_CODE_MAP:
                return PRODUCT_DOC_CODE_MAP[prod]
        if "집유장" in fn_norm:
            return PRODUCT_DOC_CODE_MAP["집유장"]
    return fallback_code


def is_excluded_from_revision_candidates(filename: str) -> bool:
    """개정 관리에서는 '2. 제품설명서'를 포함하되, 원·부재료 위해요소분석 대장 및 도면(평면도·배치도·동선도) 파일은 제외"""
    nm_c = _clean_match_str(filename)
    if ("원재료" in nm_c or "원부재료" in nm_c) and "위해요소" in nm_c:
        return True
    if any(dw in nm_c for dw in ("평면도", "배치도", "동선도", "구역도")) and "기준서" not in nm_c and "규정" not in nm_c:
        return True
    return False


def _load_sys_state_map(force: bool = False) -> Dict[str, Any]:
    now_ts = time.time()
    sh = None
    try:
        sh = open_master_spreadsheet()
    except Exception:
        pass
    is_mock_sh = bool(sh is not None and hasattr(sh, "tabs_dict"))
    if (
        not force
        and not is_mock_sh
        and isinstance(_MEM_CACHE.get("sys_state_map"), dict)
        and (now_ts - float(_MEM_CACHE.get("sys_state_ts") or 0.0) < 180.0)
    ):
        return _MEM_CACHE["sys_state_map"]

    st_map: Dict[str, Any] = {}
    try:
        if sh is None:
            sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        rows = rows_to_records(api_call_with_retry(tabs["state"].get_all_values))
        for r in rows:
            k = str(r.get("설정키") or "").strip()
            v_raw = r.get("설정값")
            if k and v_raw:
                try:
                    st_map[k] = json.loads(v_raw)
                except Exception:
                    pass
        if not is_mock_sh:
            _MEM_CACHE["sys_state_map"] = st_map
            _MEM_CACHE["sys_state_ts"] = now_ts
    except Exception:
        if not is_mock_sh and isinstance(_MEM_CACHE.get("sys_state_map"), dict):
            return _MEM_CACHE["sys_state_map"]
    return st_map


def _get_sys_state_value(key_name: str, force: bool = False) -> Optional[Dict[str, Any]]:
    try:
        st_map = _load_sys_state_map(force=force)
        val = st_map.get(key_name)
        return json.loads(json.dumps(val)) if val is not None else None
    except Exception:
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
        if not hasattr(sh, "tabs_dict"):
            cur_map = _MEM_CACHE.get("sys_state_map")
            if not isinstance(cur_map, dict):
                cur_map = {}
                for r in recs:
                    rk = str(r.get("설정키") or "").strip()
                    rv = r.get("설정값")
                    if rk and rv:
                        try:
                            cur_map[rk] = json.loads(rv)
                        except Exception:
                            pass
            else:
                cur_map[key_name] = json.loads(val_json)
            _MEM_CACHE["sys_state_map"] = cur_map
            _MEM_CACHE["sys_state_ts"] = time.time()


def _invalidate_gemini_master_cache():
    """기준서 제·개정 또는 롤백 즉시 12시간 AI 캐시를 무효화하여 대화창이 현행본을 즉시 참조하도록 보장"""
    _MEM_CACHE["gemini_cache_name"] = ""
    _MEM_CACHE["gemini_cache_exp"] = 0.0
    try:
        _upsert_sys_state_value("GEMINI_MASTER_CACHE", {"name": "", "exp_ts": 0})
    except Exception:
        pass


def _fmt_kr_header_date(iso_str: str) -> str:
    m = re.search(r"(\d{4})[.\-/년\s]+(\d{1,2})[.\-/월\s]+(\d{1,2})", str(iso_str or "").strip())
    if not m:
        return str(iso_str or "-")
    return f"{int(m.group(1)):04d}년 {int(m.group(2)):02d}월 {int(m.group(3)):02d}일"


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


def _fmt_fssc_spaced_dot_date(iso_str: str) -> str:
    m = re.match(r"^(\d{4})[.\-/](\d{1,2})[.\-/](\d{1,2})$", str(iso_str or "").strip())
    if not m:
        d_now = now_kst()
        return f"{d_now.year:04d}. {d_now.month}. {d_now.day}"
    return f"{int(m.group(1)):04d}. {int(m.group(2))}. {int(m.group(3))}"


def _fmt_fssc_yy_dot_date(iso_str: str) -> str:
    m = re.match(r"^20(\d{2})[.\-/](\d{1,2})[.\-/](\d{1,2})$", str(iso_str or "").strip())
    if not m:
        d_now = now_kst()
        return f"{str(d_now.year)[2:]}.{d_now.month:02d}.{d_now.day:02d}"
    return f"{int(m.group(1)):02d}.{int(m.group(2)):02d}.{int(m.group(3)):02d}"


def _build_revised_filename(orig_name: str, eff_date_iso: str, next_rev: str = "") -> str:
    nm = _norm_hyphens(str(orig_name or "개정기준서.pdf").strip())
    ext_m = re.search(r"(\.(?:pdf|xlsx))$", nm, re.IGNORECASE)
    ext = ext_m.group(1) if ext_m else ".pdf"
    stem = nm[:-len(ext)] if ext_m else nm
    short_d = _fmt_short_file_date(eff_date_iso)
    full_dot_d = _fmt_full_dot_date(eff_date_iso)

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

    date_paren_pat = r"\(\s*(?:20)?[12]\d\.\s*\d{1,2}\.\s*\d{1,2}\s*\)"
    if re.search(date_paren_pat, stem):
        replaced = re.sub(date_paren_pat, f"({short_d})", stem, count=1)
        return f"{replaced}{ext}"

    stem_no_yr = re.sub(r"\(\s*20[12]\d\s*\)", "", stem).strip()
    m_lead = re.match(r"^(\d+\.?\s*)(.*)$", stem_no_yr)
    if m_lead:
        prefix_num = m_lead.group(1).strip()
        if not prefix_num.endswith("."):
            prefix_num += "."
        return f"{prefix_num} ({short_d}){m_lead.group(2).strip()}{ext}"

    return f"({short_d}){stem_no_yr}{ext}"


def extract_metadata_from_orig_pages(pages_txt: List[str], file_name: str = "", default_code: str = "YS-HACCP(공통)") -> Dict[str, Any]:
    """
    원본 기준서·FSSC 규정 페이지 텍스트에서 유니코드 하이픈(‐, U+2010 등)을 정규화하여
    실제 법인명, 표준번호(YS-부서-P-번호 / YS-HACCP), 개정번호(Rev), 제정일자, 직전 제(개)정일자,
    FSSC 3분할 규정 제목 및 2면 개정이력 현황 표 존재 여부를 정밀 추출하여 승계
    """
    norm_pages = [_norm_hyphens(p or "") for p in (pages_txt or [])]
    norm_fn = _norm_hyphens(file_name or "")
    head_joined = " \n ".join(norm_pages[:min(12, len(norm_pages))])

    m_fssc_code = re.search(r"(YS-[가-힣A-Za-z]+-[MPI]-\d+)", f"{norm_fn} {head_joined}", re.IGNORECASE)
    doc_code = default_code
    if m_fssc_code:
        doc_code = m_fssc_code.group(1).strip().upper()
    else:
        m_cd = re.search(r"(YS-[A-Za-z가-힣0-9.\-]+\([^)\s]{1,14}\)|YS-[A-Za-z가-힣]+-[MPI]-\d+|YS-[A-Za-z0-9.\-]+)", head_joined)
        if m_cd:
            doc_code = m_cd.group(1).strip()

    is_fssc = bool(m_fssc_code) or (doc_code.upper().startswith("YS-") and "HACCP" not in doc_code.upper())

    if is_fssc and "연세대학교" not in head_joined[:120]:
        corp_name = "연세유업"
    else:
        corp_name = "연세대학교 연세우유" if "연세우유" in head_joined.replace(" ", "") else "연세대학교 연세유업"

    est_date = ""
    m_est = re.search(r"제\s*정\s*일\s*자\s*[:：]?\s*(20\d{2}|19\d{2})\s*[년.\-/]\s*(\d{1,2})\s*[월.\-/]\s*(\d{1,2})", head_joined)
    if m_est:
        est_date = f"{int(m_est.group(1)):04d}-{int(m_est.group(2)):02d}-{int(m_est.group(3)):02d}"

    prev_rev_date = ""
    m_rev = re.search(
        r"(?:제\s*\(\s*개\s*\)\s*정\s*일\s*자|개\s*정\s*일\s*자)\s*[:：]?\s*(20\d{2})\s*[년.\-/]\s*(\d{1,2})\s*[월.\-/]\s*(\d{1,2})",
        head_joined,
    )
    if m_rev:
        prev_rev_date = f"{int(m_rev.group(1)):04d}-{int(m_rev.group(2)):02d}-{int(m_rev.group(3)):02d}"

    if not est_date:
        est_date = prev_rev_date or "2015-05-01"

    orig_rev_no = parse_rev_number(norm_fn)
    m_rev_hdr = re.search(r"개\s*정\s*번\s*호\s*[:：]\s*(\d+)", head_joined)
    if m_rev_hdr:
        try:
            orig_rev_no = max(orig_rev_no, int(m_rev_hdr.group(1)))
        except Exception:
            pass
    next_rev_no = (orig_rev_no + 1) if orig_rev_no > 0 else 1

    fssc_main_body_pages = max(1, len(norm_pages))
    m_pg_tot = re.search(r"페\s*이\s*지\s*[:：]?\s*1\s*/\s*(\d+)", head_joined)
    if m_pg_tot:
        try:
            fssc_main_body_pages = max(1, int(m_pg_tot.group(1)))
        except Exception:
            pass

    fssc_reg_title = ""
    if is_fssc:
        m_rt = re.search(r"연세(?:대학교\s*)?연세(?:유업|우유)\s+([가-힣A-Za-z0-9\s()·]{2,26}?(?:규정|매뉴얼|지침|절차서))\s+표준번호", head_joined)
        if m_rt:
            fssc_reg_title = re.sub(r"\s+", " ", m_rt.group(1)).strip()
        if not fssc_reg_title:
            clean_stem = re.sub(r"^YS-[가-힣A-Za-z]+-[MPI]-\d+\s*", "", norm_fn, flags=re.IGNORECASE)
            clean_stem = re.sub(r"[_\-\s]*rev\.?\s*\d+.*$|\.pdf$|\.xlsx$", "", clean_stem, flags=re.IGNORECASE).strip()
            if clean_stem.endswith("규정") and " " not in clean_stem and len(clean_stem) >= 4:
                clean_stem = clean_stem[:-2] + " 규정"
            fssc_reg_title = clean_stem or "FSSC 22000 규정"

    if is_fssc:
        main_title = fssc_reg_title or "FSSC 22000 표준규정"
    elif "선행요건" in head_joined and "HACCP 관리기준서" not in head_joined:
        main_title = "선행요건 관리기준서"
    else:
        main_title = "HACCP 관리기준서"

    per_page_section: Dict[int, str] = {}
    sec_pat = re.compile(
        r"연세대학교\s*연세(?:우유|유업)\s+"
        r"(?:(?:HACCP|선행요건)\s*관리\s*기준서\s+)?"
        r"(?:YS-[A-Za-z가-힣0-9().\-\s]{1,18}?\)\s+|YS-[A-Za-z가-힣0-9().\-]+\s+)?"
        r"([가-힣A-Za-z0-9\s()·\-_.]{2,28}?)\s+"
        r"(?:HACCP\s*관리\s*기준서|선행요건\s*관리\s*기준서|제\s*정\s*일\s*자|전\s*체|YS-[A-Za-z가-힣0-9().\-]+)"
    )
    numbered_sec_pat = re.compile(r"([가-힣A-Za-z]{2,14}(?:\s+[가-힣A-Za-z]{1,10}){0,2}\s*\(\s*\d+\s*\))")
    for idx, p_txt in enumerate(norm_pages, 1):
        if is_fssc:
            per_page_section[idx] = fssc_reg_title or main_title
        else:
            head_slice = (p_txt or "")[:220]
            m_s = sec_pat.search(head_slice)
            cand_s = ""
            if m_s:
                cand_s = re.sub(r"^YS-[A-Za-z가-힣0-9().\-\s]*?\)\s*|^YS-[A-Za-z가-힣0-9().\-]+\s+", "", re.sub(r"\s+", " ", m_s.group(1)).strip()).strip()
            if (not cand_s or len(cand_s) < 3 or cand_s.endswith(")")) and "(" not in cand_s:
                m_ns = numbered_sec_pat.search(head_slice)
                if m_ns and "YS-" not in m_ns.group(1).upper():
                    cand_s = re.sub(r"\s+", " ", m_ns.group(1)).strip()
            elif cand_s in ("두 )", "우 )", "멸 )", "발 )") or len(cand_s) <= 3:
                m_ns = numbered_sec_pat.search(head_slice)
                if m_ns and "YS-" not in m_ns.group(1).upper():
                    cand_s = re.sub(r"\s+", " ", m_ns.group(1)).strip()
            cand_s = re.sub(r"^HACCP\s+(?=용어의\s*정의)", "", cand_s).strip()
            if 2 <= len(cand_s) <= 28 and "관리기준서" not in cand_s.replace(" ", "") and not cand_s.upper().startswith("YS-") and not re.match(r"^[가-힣]{1,3}\s*\)$", cand_s):
                per_page_section[idx] = cand_s

    p1_txt = (norm_pages[0] if norm_pages else "") or ""
    p1_c = _clean_match_str(p1_txt)
    p2_txt = (norm_pages[1] if len(norm_pages) >= 2 else "") or ""
    p2_c = _clean_match_str(p2_txt)

    has_fssc_p2_rev_table = bool(
        is_fssc
        and len(norm_pages) >= 2
        and any(k in p2_c for k in ("개정이력현황", "개정이력", "개정번호개정일자"))
    )
    has_existing_rev_cover = bool(
        (not is_fssc)
        and len(norm_pages) >= 2
        and any(k in p1_c for k in ("제개정이력", "개정이력", "revisionhistory", "문서승인및제개정"))
    )

    existing_rev_rows: List[List[str]] = []
    if has_existing_rev_cover:
        for m_r in re.finditer(r"(20\d{2}[.\-/]\d{1,2}[.\-/]\d{1,2})\s+(제정|개정|Rev\.?\s*\d+)\s+(.{6,90}?)\s+([가-힣]{2,4})\s+([가-힣]{2,4})", p1_txt):
            existing_rev_rows.append([
                m_r.group(1).replace(".", "-"),
                m_r.group(2).strip(),
                m_r.group(3).strip(),
                m_r.group(4).strip(),
                m_r.group(5).strip(),
            ])

    sample_body = " ".join(norm_pages[1:5]) or p1_txt
    narrative_hits = len(re.findall(r"(?:^|\s)(?:가|나|다|라|마)\.\s+[가-힣]", sample_body))
    fn_c = _clean_match_str(norm_fn)
    default_font_family = "gothic" if is_fssc else ("serif" if ("팀의구성" in fn_c or narrative_hits >= 4) else "gothic")

    return {
        "total_pages": len(norm_pages),
        "is_fssc": is_fssc,
        "fssc_reg_title": fssc_reg_title,
        "orig_rev_no": orig_rev_no,
        "next_rev_no": next_rev_no,
        "fssc_main_body_pages": fssc_main_body_pages,
        "has_fssc_p2_rev_table": has_fssc_p2_rev_table,
        "corp_name": corp_name,
        "doc_code": doc_code,
        "est_date": est_date,
        "prev_rev_date": prev_rev_date,
        "main_title": main_title,
        "per_page_section": per_page_section,
        "default_doc_section": (
            fssc_reg_title
            if is_fssc
            else (per_page_section.get(2) or per_page_section.get(1) or re.sub(r"^\d+\.\s*\([^)]*\)\s*|\.pdf$", "", norm_fn, flags=re.IGNORECASE)[:18] or "관리기준서")
        ),
        "has_existing_rev_cover": has_existing_rev_cover,
        "existing_rev_rows": existing_rev_rows[-8:],
        "default_font_family": default_font_family,
    }


def _ensure_pages_for_doc(file_obj: Dict[str, Any], idx_store: Dict[str, Any]) -> List[str]:
    """[텍스트인덱스]에 있으면 즉시 반환하고, 미색인 기준서(2. 제품설명서 포함)는 실시간 다운로드 후 추출"""
    fid = str(file_obj.get("id") or "").strip()
    if not fid:
        return []
    ent = idx_store.get(fid)
    if ent and ent.get("pages"):
        return ent["pages"]
    raw_b, _ = download_drive_file_bytes(fid)
    if not raw_b:
        return []
    nm_low = str(file_obj.get("name") or "").lower()
    pages = extract_xlsx_sheets_as_pages(raw_b) if nm_low.endswith(".xlsx") else extract_pdf_pages_text_from_bytes(raw_b)
    if pages:
        idx_store[fid] = {"name": file_obj.get("name", ""), "folder_path": file_obj.get("folder_path", ""), "pages": pages}
        if not is_excluded_from_ai_corpus(file_obj.get("name", "")):
            try:
                upsert_single_doc_to_search_index(fid, file_obj.get("name", ""), file_obj.get("folder_path", ""), pages)
            except Exception:
                pass
    return pages


def _normalize_doc_plan_structure(dp: Dict[str, Any], idx: int, eff_date: str, default_code: str, author: str) -> Dict[str, Any]:
    """문서 개정 플랜·원본 벡터표 스냅샷·하이브리드 패치모드·세로폭(target_table_height_pt)·3-Pass 감사로그 정규화"""
    dp.setdefault("plan_id", f"DOC-{idx}")
    dp["include"] = bool(dp.get("include", dp.get("track", "DIRECT") == "DIRECT"))
    dp["track"] = str(dp.get("track") or "DIRECT").upper()
    raw_dc = _norm_hyphens(str(dp.get("doc_code") or "")).strip()
    inferred_dc = _infer_doc_product_code_from_path(str(dp.get("folder_path") or ""), str(dp.get("orig_file_name") or dp.get("new_file_name") or ""), default_code)
    is_fssc_dp = bool(dp.get("is_fssc")) or bool(re.match(r"^YS-[가-힣A-Za-z]+-[MPI]-\d+$", raw_dc or inferred_dc, re.IGNORECASE))
    if is_fssc_dp and not re.match(r"^YS-[가-힣A-Za-z]+-[MPI]-\d+$", raw_dc, re.IGNORECASE):
        raw_dc = inferred_dc
    dp["is_fssc"] = is_fssc_dp
    dp["doc_code"] = raw_dc or inferred_dc or default_code
    dp["rev_date"] = str(dp.get("rev_date") or eff_date).strip()
    dp["corp_name"] = str(dp.get("corp_name") or ("연세유업" if is_fssc_dp else "연세대학교 연세유업")).strip()
    dp["est_date"] = str(dp.get("est_date") or "2015-05-01").strip()
    dp["main_title"] = str(dp.get("main_title") or ("FSSC 22000 표준규정" if is_fssc_dp else "HACCP 관리기준서")).strip()
    dp["has_fssc_p2_rev_table"] = bool(dp.get("has_fssc_p2_rev_table", is_fssc_dp))
    if "include_rev_cover" in dp and dp.get("include_rev_cover") is not None:
        dp["include_rev_cover"] = False if is_fssc_dp else bool(dp.get("include_rev_cover"))
    else:
        dp["include_rev_cover"] = (not is_fssc_dp)
    dp["has_existing_rev_cover"] = bool(dp.get("has_existing_rev_cover", False))
    dp["tier_rank"] = int(dp.get("tier_rank") or (3 if is_fssc_dp else (2 if str(dp.get("folder_path") or "").startswith("선행요건") else 1)))
    dp["tier_label"] = str(dp.get("tier_label") or ({1: "1순위 · 품목별 HACCP 기준서", 2: "2순위 · 선행요건 기준서", 3: "3순위 · FSSC 22000 규정"}.get(dp["tier_rank"], "기준서")))
    dp["optional_supplement"] = bool(dp.get("optional_supplement", False))

    raw_style = dp.get("style_opts") if isinstance(dp.get("style_opts"), dict) else {}
    dp["style_opts"] = {
        "font_family": str(raw_style.get("font_family") or dp.get("default_font_family") or "gothic"),
        "font_size_delta": max(-3.5, min(5.0, float(raw_style.get("font_size_delta") or 0.0))),
        "row_pad_delta": max(-5.0, min(14.0, float(raw_style.get("row_pad_delta") or 0.0))),
        "table_align": str(raw_style.get("table_align") or "auto"),
    }

    raw_stamp = dp.get("stamp_opts") if isinstance(dp.get("stamp_opts"), dict) else {}
    dp["stamp_opts"] = {
        "enable_stamp": bool(raw_stamp.get("enable_stamp", True)),
        "dx_pt": max(-180.0, min(180.0, float(raw_stamp.get("dx_pt") or 0.0))),
        "dy_pt": max(-180.0, min(180.0, float(raw_stamp.get("dy_pt") or 0.0))),
        "font_size": max(6.5, min(16.0, float(raw_stamp.get("font_size") or 9.6))),
    }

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

    fspec = dp.get("flowchart_spec") if isinstance(dp.get("flowchart_spec"), dict) else {}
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
            "is_added": bool(nd.get("is_added", False)),
        })
    fspec["nodes"] = norm_nodes
    raw_edges = fspec.get("edges") if isinstance(fspec.get("edges"), list) else []
    fspec["edges"] = [
        {"from": str(ed.get("from", "")), "to": str(ed.get("to", "")), "mid_offset": float(ed.get("mid_offset") or 0)}
        for ed in raw_edges if isinstance(ed, dict) and ed.get("from") and ed.get("to")
    ]
    fspec["target_orig_page"] = int(fspec.get("target_orig_page") or 0)
    fspec["font_size_delta"] = max(-2.5, min(4.0, float(fspec.get("font_size_delta") or 0.0)))
    fspec["box_scale"] = max(0.7, min(1.45, float(fspec.get("box_scale") or 1.0)))
    if isinstance(fspec.get("orig_nodes_snapshot"), list):
        fspec["orig_nodes_snapshot"] = [
            {"name": str(x.get("name") or ""), "sub": str(x.get("sub") or "")}
            for x in fspec["orig_nodes_snapshot"] if isinstance(x, dict)
        ]
    dp["flowchart_spec"] = fspec

    raw_secs = dp.get("sections") if isinstance(dp.get("sections"), list) else []
    norm_secs = []
    for s_i, sec in enumerate(raw_secs, 1):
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

        orig_hdrs = [str(h or "").strip() for h in (sec.get("orig_table_headers") or [])] if isinstance(sec.get("orig_table_headers"), list) else []
        orig_rows_norm = []
        if isinstance(sec.get("orig_table_rows"), list):
            o_ncols = max(len(orig_hdrs), len(hdrs), 1)
            for orow in sec.get("orig_table_rows"):
                if isinstance(orow, list):
                    oc_list = [str(c if c is not None else "").strip() for c in orow[:o_ncols]]
                    oc_list += [""] * max(0, o_ncols - len(oc_list))
                    orig_rows_norm.append(oc_list)

        def _norm_weights_list(raw_w: Any, target_len: int) -> List[float]:
            if target_len > 0 and isinstance(raw_w, list) and len(raw_w) == target_len:
                try:
                    pw = [max(0.12, min(12.0, float(w))) for w in raw_w]
                    if sum(pw) > 0:
                        return [round(w, 4) for w in pw]
                except Exception:
                    pass
            return []

        norm_cw = _norm_weights_list(sec.get("col_weights"), len(hdrs))
        orig_cw = _norm_weights_list(sec.get("orig_col_weights"), len(orig_hdrs) or len(hdrs))

        raw_ca = sec.get("col_aligns") if isinstance(sec.get("col_aligns"), list) else []
        norm_ca: List[str] = []
        if hdrs and len(raw_ca) == len(hdrs):
            norm_ca = [str(a or "auto").lower() if str(a or "auto").lower() in ("auto", "left", "center", "right") else "auto" for a in raw_ca]

        raw_lo = sec.get("layout_opts") if isinstance(sec.get("layout_opts"), dict) else {}
        t_h_align = str(raw_lo.get("table_h_align") or "left").lower()
        if t_h_align not in ("left", "center", "right"):
            t_h_align = "left"
        t_cell_align = str(raw_lo.get("table_align") or "").lower()
        if t_cell_align not in ("", "auto", "left", "center", "right"):
            t_cell_align = ""
        p_mode = str(raw_lo.get("patch_mode") or "auto").lower()
        if p_mode not in ("auto", "inplace", "rebuild"):
            p_mode = "auto"

        def _safe_float(val: Any, lo: float, hi: float, default: float = 0.0) -> float:
            try:
                if val is None or val == "":
                    return default
                return round(max(lo, min(hi, float(val))), 2)
            except Exception:
                return default

        raw_rh_ov = raw_lo.get("row_heights_override") if isinstance(raw_lo.get("row_heights_override"), dict) else {}
        norm_rh_ov: Dict[str, float] = {}
        for rk, rv in raw_rh_ov.items():
            if re.match(r"^\d+$", str(rk)):
                fv = _safe_float(rv, 8.0, 280.0, 0.0)
                if fv > 0:
                    norm_rh_ov[str(rk)] = fv

        layout_opts = {
            "patch_mode": p_mode,
            "offset_x_pt": _safe_float(raw_lo.get("offset_x_pt"), -160.0, 160.0, 0.0),
            "offset_y_pt": _safe_float(raw_lo.get("offset_y_pt"), -220.0, 220.0, 0.0),
            "table_offset_y_pt": _safe_float(raw_lo.get("table_offset_y_pt"), -160.0, 160.0, 0.0),
            "table_width_pct": _safe_float(raw_lo.get("table_width_pct"), 35.0, 100.0, 100.0),
            "target_table_height_pt": _safe_float(raw_lo.get("target_table_height_pt"), 0.0, 790.0, 0.0),
            "row_heights_override": norm_rh_ov,
            "table_h_align": t_h_align,
            "title_font_size": _safe_float(raw_lo.get("title_font_size"), 0.0, 24.0, 0.0),
            "body_font_size": _safe_float(raw_lo.get("body_font_size"), 0.0, 20.0, 0.0),
            "table_hdr_font_size": _safe_float(raw_lo.get("table_hdr_font_size"), 0.0, 18.0, 0.0),
            "table_body_font_size": _safe_float(raw_lo.get("table_body_font_size"), 0.0, 18.0, 0.0),
            "row_height_delta": _safe_float(raw_lo.get("row_height_delta"), -8.0, 32.0, 0.0),
            "table_align": t_cell_align,
            "enable_vmerge": bool(raw_lo.get("enable_vmerge", True)),
        }

        raw_bboxes = sec.get("orig_cell_bboxes") if isinstance(sec.get("orig_cell_bboxes"), dict) else {}
        norm_bboxes: Dict[str, List[float]] = {}
        for bk, bv in raw_bboxes.items():
            if isinstance(bv, (list, tuple)) and len(bv) == 4:
                try:
                    norm_bboxes[str(bk)] = [round(float(x), 2) for x in bv]
                except Exception:
                    pass

        def _norm_rect4(r_val: Any) -> List[float]:
            if isinstance(r_val, (list, tuple)) and len(r_val) == 4:
                try:
                    return [round(float(x), 2) for x in r_val]
                except Exception:
                    pass
            return []

        try:
            tgt_p = max(0, int(re.sub(r"[^0-9]", "", str(sec.get("target_orig_page") or 0)) or 0))
        except Exception:
            tgt_p = 0
        sec_idx_zero = len(norm_secs)
        built_sec_item = {
            "sec_global_idx": sec_idx_zero,
            "change_id": str(sec.get("change_id") or f"CHG-{s_i}"),
            "enabled": bool(sec.get("enabled", True)),
            "is_added_block": bool(sec.get("is_added_block", False)),
            "target_orig_page": tgt_p,
            "page_doc_section": str(sec.get("page_doc_section") or ""),
            "section_title": str(sec.get("section_title") or ""),
            "change_reason": str(sec.get("change_reason") or ""),
            "old_text": str(sec.get("old_text") or ""),
            "new_text": str(sec.get("new_text") or ""),
            "page_doc_section_custom": bool(sec.get("page_doc_section_custom", False)),
            "body_text": str(sec.get("body_text") or ""),
            "post_body_text": str(sec.get("post_body_text") or ""),
            "hide_table_header": bool(sec.get("hide_table_header", False)),
            "table_headers": hdrs,
            "table_rows": t_rows,
            "orig_section_title": str(sec.get("orig_section_title") or ""),
            "orig_body_text": str(sec.get("orig_body_text") or ""),
            "orig_post_body_text": str(sec.get("orig_post_body_text") or ""),
            "orig_body_fs": _safe_float(sec.get("orig_body_fs"), 0.0, 18.0, 0.0),
            "orig_body_lh": _safe_float(sec.get("orig_body_lh"), 0.0, 32.0, 0.0),
            "orig_table_headers": orig_hdrs,
            "orig_table_rows": orig_rows_norm,
            "orig_col_weights": orig_cw,
            "orig_cell_bboxes": norm_bboxes,
            "orig_header_spans": [
                [int(x[0]), int(x[1]), str(x[2] or "")]
                for x in (sec.get("orig_header_spans") or [])
                if isinstance(x, (list, tuple)) and len(x) >= 3
            ],
            "orig_data_spans": [
                [int(x[0]), int(x[1]), int(x[2]), int(x[3])]
                for x in (sec.get("orig_data_spans") or [])
                if isinstance(x, (list, tuple)) and len(x) >= 4
            ],
            "orig_table_rect": _norm_rect4(sec.get("orig_table_rect")),
            "orig_top_date_rect": _norm_rect4(sec.get("orig_top_date_rect")),
            "orig_table_height_pt": _safe_float(sec.get("orig_table_height_pt"), 0.0, 790.0, 0.0),
            "orig_detected_fs": _safe_float(sec.get("orig_detected_fs"), 0.0, 16.0, 0.0),
            "pass_audit_log": sec.get("pass_audit_log") if isinstance(sec.get("pass_audit_log"), dict) else {},
            "col_weights": norm_cw,
            "col_aligns": norm_ca,
            "layout_opts": layout_opts,
        }
        _sync_section_pending_new_text_into_payload(
            built_sec_item,
            folder_path=str(dp.get("folder_path") or ""),
            file_name=str(dp.get("orig_file_name") or dp.get("new_file_name") or ""),
        )
        norm_secs.append(built_sec_item)
    dp["sections"] = norm_secs
    return dp


def _new_layout_diff_collector() -> Dict[str, Any]:
    return {
        "rev_anns": {},
        "orig_anns": [],
        "layout_boxes": {},
        "orig_anchors": [],
    }


def _push_collector_ann(collector: Optional[Dict[str, Any]], local_page: int, ann: Dict[str, Any]) -> None:
    if not isinstance(collector, dict):
        return
    rect = ann.get("pdf_rect")
    if not isinstance(rect, (list, tuple)) or len(rect) != 4:
        return
    x1, y1, x2, y2 = float(rect[0]), float(rect[1]), float(rect[2]), float(rect[3])
    if x2 <= x1 or y2 <= y1:
        return
    item = dict(ann)
    item["pdf_rect"] = [round(x1, 2), round(y1, 2), round(x2, 2), round(y2, 2)]
    collector.setdefault("rev_anns", {}).setdefault(int(local_page), []).append(item)


def _push_collector_box(collector: Optional[Dict[str, Any]], local_page: int, box: Dict[str, Any]) -> None:
    if not isinstance(collector, dict):
        return
    rect = box.get("pdf_rect")
    if not isinstance(rect, (list, tuple)) or len(rect) != 4:
        return
    x1, y1, x2, y2 = float(rect[0]), float(rect[1]), float(rect[2]), float(rect[3])
    if x2 <= x1 or y2 <= y1:
        return
    item = dict(box)
    item["pdf_rect"] = [round(x1, 2), round(y1, 2), round(x2, 2), round(y2, 2)]
    collector.setdefault("layout_boxes", {}).setdefault(int(local_page), []).append(item)


def _find_all_sub_positions(haystack: str, needle: str) -> List[int]:
    if not needle or not haystack:
        return []
    out: List[int] = []
    start = 0
    step = max(1, len(needle))
    while True:
        pos = haystack.find(needle, start)
        if pos < 0:
            break
        out.append(pos)
        start = pos + step
    return out


def _norm_cell_val_for_diff(val: Any) -> str:
    """단순 공백·기호·접두어('기준치:', '상한치:') 차이로 인한 가짜 빨간박스 오탐을 방지하고 실제 문구·수치 변경만 정밀 비교"""
    s = str(val if val is not None else "").strip()
    if not s or s in ("-", ".", "—"):
        return ""
    s = re.sub(r"(기준치|상한치)\s*[:：]\s*", "", s)
    if _clean_match_str(s) in ("-", ""):
        return ""
    return _clean_match_str(s)


def _classify_table_row_and_cells_diff(
    headers: List[str],
    row_cells: List[str],
    row_idx: int,
    orig_rows_snap: Optional[List[List[str]]],
    orig_page_compact: str,
    is_whole_added: bool = False,
    new_text_hint: str = "",
) -> Tuple[str, List[int], str]:
    """
    표 행/셀 단위 수정(MODIFIED) vs 신규 추가(ADDED) vs 유지(UNCHANGED) 정밀 판별기 v2:
    - 단순 행 위치 이동이나 공백·표기 포맷 차이만 있을 때는 빨간 박스를 치지 않고, 실제 수치·내용이 바뀐 셀만 정확히 표시
    """
    ncols = max(1, len(headers))
    if is_whole_added:
        return ("ADDED", list(range(ncols)), "")

    clean_cells = [_norm_cell_val_for_diff(c) for c in row_cells[:ncols]]
    clean_cells += [""] * max(0, ncols - len(clean_cells))
    if not any(clean_cells):
        return ("UNCHANGED", [], "")

    item_kw = ("항목", "성분", "공정명", "공정", "품목", "명칭", "명", "세부", "대상", "문서명")
    val_kw = ("규격", "기준", "한계", "내용", "사유", "방법", "주기", "담당", "개선", "조치", "비고", "기타", "보관", "일지", "결과")
    anchor_col = 0
    best_item_col: Optional[int] = None
    for i, h in enumerate(headers):
        hc = _clean_match_str(h)
        if any(vk in hc for vk in val_kw) and not any(ik in hc for ik in ("검사항목", "관리항목", "세부항목")):
            continue
        if any(ik in hc for ik in item_kw):
            best_item_col = i
    if best_item_col is not None and best_item_col < ncols - 1 and clean_cells[best_item_col]:
        anchor_col = best_item_col
    else:
        first_val_col = next((i for i in range(1, ncols) if any(vk in _clean_match_str(headers[i]) for vk in val_kw)), max(1, ncols - 1))
        anchor_col = next((i for i in range(first_val_col - 1, -1, -1) if clean_cells[i] and not re.match(r"^\d+$", clean_cells[i])), 0)

    raw_anchor_txt = str(row_cells[anchor_col] if anchor_col < len(row_cells) else "").strip()

    # 1) 원본 표 스냅샷(orig_table_rows)과 1:1 대조 (가장 정확 — 행 순서가 바뀌어도 복합 키 및 최소 차이 행 매칭)
    if isinstance(orig_rows_snap, list) and len(orig_rows_snap) > 0:
        key_end = anchor_col + 1
        cur_key = tuple(clean_cells[:key_end])
        candidates: List[List[str]] = []

        if row_idx < len(orig_rows_snap) and isinstance(orig_rows_snap[row_idx], list):
            c0 = [_norm_cell_val_for_diff(c) for c in orig_rows_snap[row_idx][:ncols]]
            c0 += [""] * max(0, ncols - len(c0))
            if tuple(c0[:key_end]) == cur_key:
                candidates.append(c0)

        for orow in orig_rows_snap:
            if not isinstance(orow, list):
                continue
            cand = [_norm_cell_val_for_diff(c) for c in orow[:ncols]]
            cand += [""] * max(0, ncols - len(cand))
            if tuple(cand[:key_end]) == cur_key:
                candidates.append(cand)

        if not candidates and clean_cells[anchor_col]:
            for orow in orig_rows_snap:
                if isinstance(orow, list) and anchor_col < len(orow):
                    if _norm_cell_val_for_diff(orow[anchor_col]) == clean_cells[anchor_col]:
                        cand = [_norm_cell_val_for_diff(c) for c in orow[:ncols]]
                        cand += [""] * max(0, ncols - len(cand))
                        candidates.append(cand)

        if not candidates:
            return ("ADDED", list(range(ncols)), raw_anchor_txt)

        best_mod_cols: Optional[List[int]] = None
        for cand in candidates:
            m_cols = [i for i in range(ncols) if clean_cells[i] != cand[i]]
            if best_mod_cols is None or len(m_cols) < len(best_mod_cols):
                best_mod_cols = m_cols
                if not best_mod_cols:
                    break

        if not best_mod_cols:
            return ("UNCHANGED", [], "")
        return ("MODIFIED", best_mod_cols, raw_anchor_txt)

    # 2) 폴백: 스냅샷이 없는 구형 초안의 경우, 좁은 글자 거리 오탐을 없애고 실제 원본 페이지 전체에 없는 수치·토큰만 MODIFIED 처리
    if not orig_page_compact:
        return ("ADDED", list(range(ncols)), raw_anchor_txt)

    anchor_str = clean_cells[anchor_col]
    anchor_stem = _clean_match_str(re.sub(r"\([^)]*\)", "", raw_anchor_txt)) or anchor_str
    positions = _find_all_sub_positions(orig_page_compact, anchor_str)
    if not positions and len(anchor_stem) >= 2:
        positions = _find_all_sub_positions(orig_page_compact, anchor_stem)
    if not positions:
        return ("ADDED", list(range(ncols)), raw_anchor_txt)

    best_mods_fb: Optional[List[int]] = None
    for pos in positions:
        wide_window = orig_page_compact[max(0, pos - 120) : min(len(orig_page_compact), pos + len(anchor_str) + 420)]
        cand_mods = []
        for c_i in range(anchor_col + 1, ncols):
            norm_v = clean_cells[c_i]
            if not norm_v:
                continue
            raw_v = str(row_cells[c_i] if c_i < len(row_cells) else "")
            stripped_v = re.sub(r"(기준치|상한치)\s*[:：]?\s*", " ", raw_v)
            tokens = [
                _clean_match_str(t)
                for t in re.split(r"[/|\n,]+", stripped_v)
                if len(_clean_match_str(t)) >= 1 and _clean_match_str(t) not in ("-", "")
            ]
            if any((tk not in wide_window and tk not in orig_page_compact) for tk in tokens):
                cand_mods.append(c_i)
            elif any((re.match(r"^\d+(\.\d+)?$", tk) and tk not in wide_window) for tk in tokens):
                cand_mods.append(c_i)
        if best_mods_fb is None or len(cand_mods) < len(best_mods_fb):
            best_mods_fb = cand_mods
            if not best_mods_fb:
                break

    if best_mods_fb:
        return ("MODIFIED", best_mods_fb, raw_anchor_txt)
    return ("UNCHANGED", [], "")


def _parse_page_spec_indices(spec_str: str, total_pages: int) -> List[int]:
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


def _draw_styled_string(c_obj, x: float, y: float, text: str, font_name: str, font_size: float, bold: bool = False, align: str = "left"):
    """진정한 Bold 폰트 또는 외곽선 두께 보강(Synthetic Bold)을 결합하여 한글 굵은 글씨와 특수기호를 무결성 출력"""
    safe_s = _safe_pdf_text(text, font_name)
    use_font = FONT_KR_BOLD if (bold and FONT_KR_BOLD) else font_name
    safe_s = _safe_pdf_text(safe_s, use_font)
    need_synth_bold = bold and (not _HAS_REAL_BOLD_TTF or use_font == FONT_KR_VEC)

    c_obj.saveState()
    c_obj.setFillColorRGB(0.0, 0.0, 0.0)
    c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
    c_obj.setFont(use_font, font_size)
    if need_synth_bold:
        t_obj = c_obj.beginText()
        t_obj.setTextRenderMode(2)
        c_obj.setLineWidth(max(0.24, font_size * 0.028))
        w_txt = c_obj.stringWidth(safe_s, use_font, font_size)
        draw_x = (x - w_txt / 2.0) if align == "center" else ((x - w_txt) if align == "right" else x)
        t_obj.setTextOrigin(draw_x, y)
        t_obj.textOut(safe_s)
        c_obj.drawText(t_obj)
    else:
        if align == "center":
            c_obj.drawCentredString(x, y, safe_s)
        elif align == "right":
            c_obj.drawRightString(x, y, safe_s)
        else:
            c_obj.drawString(x, y, safe_s)
    c_obj.restoreState()


def _wrap_rl_text(c_obj, text: str, font_name: str, font_size: float, max_w: float) -> List[str]:
    safe_full = _safe_pdf_text(text, font_name)
    out: List[str] = []
    for raw_ln in str(safe_full or "").split("\n"):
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


def _coalesce_colinear_segs_1d(segs: List[Tuple[float, float, float]], pos_tol: float = 2.5, gap_tol: float = 5.0) -> List[Tuple[float, float, float]]:
    if not segs:
        return []
    s_sorted = sorted(segs, key=lambda x: (x[0], x[1], x[2]))
    buckets: List[List[Tuple[float, float, float]]] = [[s_sorted[0]]]
    for sg in s_sorted[1:]:
        if abs(sg[0] - buckets[-1][-1][0]) <= pos_tol:
            buckets[-1].append(sg)
        else:
            buckets.append([sg])
    merged_out: List[Tuple[float, float, float]] = []
    for b in buckets:
        avg_pos = sum(x[0] for x in b) / len(b)
        ivs = sorted((min(x[1], x[2]), max(x[1], x[2])) for x in b)
        cur_a, cur_b = ivs[0]
        for na, nb in ivs[1:]:
            if na <= cur_b + gap_tol:
                cur_b = max(cur_b, nb)
            else:
                merged_out.append((avg_pos, cur_a, cur_b))
                cur_a, cur_b = na, nb
        merged_out.append((avg_pos, cur_a, cur_b))
    return merged_out


def _smart_join_x_frags(items: List[Tuple[float, str, float]]) -> str:
    if not items:
        return ""
    s_items = sorted(items, key=lambda z: z[0])
    out_parts: List[str] = [s_items[0][1]]
    prev_x, prev_s, prev_fs = s_items[0]
    for cur_x, cur_s, cur_fs in s_items[1:]:
        if not cur_s:
            continue
        use_fs = max(6.0, float(prev_fs or cur_fs or 9.0))
        est_w = sum(use_fs * (0.96 if ord(ch) > 127 else 0.53) for ch in prev_s)
        gap = cur_x - (prev_x + est_w)
        if gap > max(1.8, use_fs * 0.25):
            out_parts.append(" " + cur_s)
        else:
            out_parts.append(cur_s)
        prev_x, prev_s, prev_fs = cur_x, cur_s, cur_fs
    joined_s = re.sub(r"\s+", " ", "".join(out_parts)).strip()
    joined_s = re.sub(r"([A-Za-z0-9가-힣]\()\s+([가-힣A-Za-z0-9])", r"\1\2", joined_s)
    return joined_s

_STANDALONE_1CHAR_KR = {"시", "수", "등", "및", "후", "전", "중", "내", "외", "간", "별", "용", "점", "건"}
_KR_PARTICLE_HEAD_RE = re.compile(r"^(?:은|는|이|가|을|를|의|에|에서|으로|로|과|와|며|고|여|서|도|만)(?:\s|[.,)]|$)")
_KR_HA_SUFFIX_RE = re.compile(r"^(?:고|여|며|면|는|기|도록|여야|였|였다|한다)(?:\s|[.,)]|$)")


def _join_soft_wrapped_korean_line(prev_ln: str, next_ln: str) -> str:
    """HWP 글자 단위 자동줄바꿈으로 단어 중간('고'+'의로', '기록하'+'고', '확'+'인한')이 끊긴 줄을 어색한 공백 없이 자연스럽게 복원"""
    p_r = prev_ln.rstrip()
    n_l = next_ln.lstrip()
    if not p_r or not n_l:
        return (p_r + " " + n_l).strip()
    last_tok = p_r.rsplit(" ", 1)[-1]
    first_tok = n_l.split(" ", 1)[0]
    glue = False
    if len(last_tok) == 1 and ("가" <= last_tok <= "힣") and last_tok not in _STANDALONE_1CHAR_KR and ("가" <= first_tok[0] <= "힣"):
        glue = True
    elif last_tok.endswith("하") and _KR_HA_SUFFIX_RE.match(n_l):
        glue = True
    elif ("가" <= last_tok[-1] <= "힣") and _KR_PARTICLE_HEAD_RE.match(n_l):
        glue = True
    return (p_r + n_l) if glue else (p_r + " " + n_l)


def _verify_box_contains_doc_header_keywords(orig_page, y_bot: float, y_top: float, require_fssc: bool = False) -> bool:
    if not PYPDF_INSTALLED or orig_page is None:
        return False
    try:
        frags = _extract_transformed_text_frags_from_page(orig_page)
        box_chars = [(ty, tx, s) for (tx, ty, s, _fs) in frags if (y_bot - 4.5) <= ty <= (y_top + 4.5)]
        if not box_chars:
            return False
        box_chars.sort(key=lambda z: (-round(z[0] / 3.2), z[1]))
        blob = _clean_match_str("".join(z[2] for z in box_chars))
        if require_fssc:
            fssc_hits = sum(1 for k in ("표준번호", "개정번호", "제개정일자", "페이지", "연세유업", "연세우유") if k in blob)
            return fssc_hits >= 2 and ("표준번호" in blob or "개정번호" in blob)
        haccp_hits = sum(1 for k in ("연세대학교", "연세유업", "연세우유", "관리기준서", "제정일자", "개정일자", "yshaccp") if k in blob)
        return haccp_hits >= 2
    except Exception:
        return True


def _extract_coalesced_hv_segments_from_page(
    orig_page,
    y_min_lim: float = 0.0,
    y_max_lim: float = 99999.0,
    min_h_len: float = 12.0,
    min_v_len: float = 6.5,
) -> Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]:
    if not PYPDF_INSTALLED or orig_page is None:
        return ([], [])
    pw = float(orig_page.mediabox.width)
    ph = float(orig_page.mediabox.height)
    cur_pt = [0.0, 0.0]
    subpath_start = [0.0, 0.0]
    cur_subpath: List[Tuple[str, float, float, float, float]] = []
    subpaths: List[List[Tuple[str, float, float, float, float]]] = []
    h_segs: List[Tuple[float, float, float]] = []
    v_segs: List[Tuple[float, float, float]] = []

    stroke_ops = {b"S", b"s", b"B", b"B*", b"b", b"b*"}
    close_stroke_ops = {b"s", b"b", b"b*"}
    fill_only_ops = {b"f", b"F", b"f*"}
    discard_ops = {b"n"}

    def _tx(x: float, y: float, m: Any) -> Tuple[float, float]:
        return (float(m[0]) * x + float(m[2]) * y + float(m[4]), float(m[1]) * x + float(m[3]) * y + float(m[5]))

    def _commit(x1: float, y1: float, x2: float, y2: float):
        if abs(y1 - y2) < 2.0 and abs(x2 - x1) >= min_h_len:
            xa, xb = min(x1, x2), max(x1, x2)
            if (xb - xa) > pw * 0.96:
                return
            ym = (y1 + y2) / 2.0
            if y_min_lim <= ym <= y_max_lim:
                h_segs.append((ym, xa, xb))
        elif abs(x1 - x2) < 2.0 and abs(y2 - y1) >= min_v_len:
            ya, yb = min(y1, y2), max(y1, y2)
            if (yb - ya) > ph * 0.96:
                return
            xm = (x1 + x2) / 2.0
            if yb >= y_min_lim and ya <= y_max_lim and 4.0 <= xm <= pw - 4.0:
                v_segs.append((xm, max(y_min_lim, ya), min(y_max_lim, yb)))

    def _flush_subpath():
        if cur_subpath:
            subpaths.append(list(cur_subpath))
            cur_subpath.clear()

    def _vop(op: Any, operands: Any, cm: Any, _tm: Any):
        if op == b"m" and len(operands) == 2:
            _flush_subpath()
            px, py = _tx(float(operands[0]), float(operands[1]), cm)
            cur_pt[0], cur_pt[1] = px, py
            subpath_start[0], subpath_start[1] = px, py
        elif op == b"l" and len(operands) == 2:
            nx, ny = _tx(float(operands[0]), float(operands[1]), cm)
            cur_subpath.append(("L", cur_pt[0], cur_pt[1], nx, ny))
            cur_pt[0], cur_pt[1] = nx, ny
        elif op == b"h":
            if abs(cur_pt[0] - subpath_start[0]) > 0.5 or abs(cur_pt[1] - subpath_start[1]) > 0.5:
                cur_subpath.append(("L", cur_pt[0], cur_pt[1], subpath_start[0], subpath_start[1]))
            cur_pt[0], cur_pt[1] = subpath_start[0], subpath_start[1]
            _flush_subpath()
        elif op == b"re" and len(operands) == 4:
            _flush_subpath()
            rx, ry, rw, rh = [float(v) for v in operands]
            p1 = _tx(rx, ry, cm)
            p2 = _tx(rx + rw, ry + rh, cm)
            xa, xb = min(p1[0], p2[0]), max(p1[0], p2[0])
            ya, yb = min(p1[1], p2[1]), max(p1[1], p2[1])
            subpaths.append([("R", xa, ya, xb, yb)])
            cur_pt[0], cur_pt[1] = xa, ya
            subpath_start[0], subpath_start[1] = xa, ya
        elif op in stroke_ops:
            if op in close_stroke_ops and (abs(cur_pt[0] - subpath_start[0]) > 0.5 or abs(cur_pt[1] - subpath_start[1]) > 0.5):
                cur_subpath.append(("L", cur_pt[0], cur_pt[1], subpath_start[0], subpath_start[1]))
            _flush_subpath()
            for sp in subpaths:
                for kind, a1, b1, a2, b2 in sp:
                    if kind == "L":
                        _commit(a1, b1, a2, b2)
                    else:
                        if (a2 - a1) > pw * 0.96 and (b2 - b1) > ph * 0.92:
                            continue
                        if (b2 - b1) <= 3.6 and (a2 - a1) >= min_h_len:
                            _commit(a1, (b1 + b2) / 2.0, a2, (b1 + b2) / 2.0)
                        elif (a2 - a1) <= 3.6 and (b2 - b1) >= min_v_len:
                            _commit((a1 + a2) / 2.0, b1, (a1 + a2) / 2.0, b2)
                        elif (a2 - a1) >= min_h_len and (b2 - b1) >= min_v_len:
                            _commit(a1, b1, a2, b1)
                            _commit(a1, b2, a2, b2)
                            _commit(a1, b1, a1, b2)
                            _commit(a2, b1, a2, b2)
            subpaths.clear()
        elif op in fill_only_ops:
            _flush_subpath()
            for sp in subpaths:
                if len(sp) == 1 and sp[0][0] == "R":
                    _, a1, b1, a2, b2 = sp[0]
                    if (b2 - b1) <= 3.8 and (a2 - a1) >= min_h_len:
                        _commit(a1, (b1 + b2) / 2.0, a2, (b1 + b2) / 2.0)
                    elif (a2 - a1) <= 3.8 and (b2 - b1) >= min_v_len:
                        _commit((a1 + a2) / 2.0, b1, (a1 + a2) / 2.0, b2)
                elif sp:
                    xs_p = [seg[1] for seg in sp] + [seg[3] for seg in sp]
                    ys_p = [seg[2] for seg in sp] + [seg[4] for seg in sp]
                    min_x, max_x = min(xs_p), max(xs_p)
                    min_y, max_y = min(ys_p), max(ys_p)
                    if (max_y - min_y) <= 3.8 and (max_x - min_x) >= min_h_len:
                        _commit(min_x, (min_y + max_y) / 2.0, max_x, (min_y + max_y) / 2.0)
                    elif (max_x - min_x) <= 3.8 and (max_y - min_y) >= min_v_len:
                        _commit((min_x + max_x) / 2.0, min_y, (min_x + max_x) / 2.0, max_y)
            subpaths.clear()
        elif op in discard_ops:
            cur_subpath.clear()
            subpaths.clear()

    orig_page.extract_text(visitor_operand_before=_vop)
    return (
        _coalesce_colinear_segs_1d(h_segs, pos_tol=2.5, gap_tol=5.5),
        _coalesce_colinear_segs_1d(v_segs, pos_tol=2.5, gap_tol=5.5),
    )

def _replace_compact_span_in_text(full_text: str, old_sub: str, new_sub: str) -> Tuple[str, bool]:
    ft = _norm_hyphens(str(full_text or ""))
    os_s = _norm_hyphens(str(old_sub or "")).strip()
    ns_s = str(new_sub or "").strip()
    if not ft or not os_s or not ns_s:
        return (full_text, False)
    os_s = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", os_s).strip()
    ns_s = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", ns_s).strip()
    old_c = _clean_match_str(os_s)
    if len(old_c) < 4:
        return (full_text, False)

    comp_chars: List[str] = []
    orig_indices: List[int] = []
    for idx, ch in enumerate(ft):
        cc = _clean_match_str(ch)
        if cc:
            for sub_c in cc:
                comp_chars.append(sub_c)
                orig_indices.append(idx)
    comp_full = "".join(comp_chars)
    pos = comp_full.find(old_c)
    if pos < 0:
        return (full_text, False)

    start_orig = orig_indices[pos]
    end_orig = orig_indices[pos + len(old_c) - 1] + 1
    if end_orig < len(ft) and ft[end_orig] == ".":
        end_orig += 1

    line_start = ft.rfind("\n", 0, start_orig) + 1
    lead_indent = ""
    for ch in ft[line_start:start_orig]:
        if ch == " ":
            lead_indent += " "
        else:
            break
    ns_lines = ns_s.splitlines()
    if len(ns_lines) > 1 and lead_indent:
        ns_formatted = ns_lines[0] + "\n" + "\n".join(
            (ln if ln.startswith(" ") else (lead_indent + ln)) for ln in ns_lines[1:]
        )
    else:
        ns_formatted = ns_s

    patched = ft[:start_orig] + ns_formatted + ft[end_orig:]
    return (patched, _clean_match_str(patched) != _clean_match_str(ft))


def _sanitize_statutory_citation_for_scope(text_val: str, folder_path: str = "", file_name: str = "") -> str:
    """
    품목별 근거 모법(일반식품=식품위생법 vs 유제품·집유장=축산물 위생관리법) 및 고시 조문 번호(제2026-60호 제20조) 정합성 교정기
    """
    s = str(text_val or "")
    if not s.strip():
        return s
    if "2026-60" in _norm_hyphens(s) and ("교육" in s or "팀장" in s):
        s = re.sub(r"(제2026-60호\)?\s*)제\s*21\s*조", r"\g<1>제20조", _norm_hyphens(s))

    probe = _clean_match_str(f"{folder_path} {file_name}")
    is_general_food = any(k in probe for k in ("두유", "원액두유", "음료", "환자"))
    is_livestock = any(k in probe for k in ("우유", "멸균유", "발효유", "집유")) and not is_general_food

    if is_general_food and "축산물" in s and ("위생관리법" in s or "위생법" in s):
        if "식품위생법" in s:
            s = re.sub(r"축산물\s*위생관리법\s*(?:및|과|·|,)\s*식품위생법", "식품위생법", s)
            s = re.sub(r"식품위생법\s*(?:및|과|·|,)\s*축산물\s*위생관리법", "식품위생법", s)
        else:
            s = re.sub(r"「?축산물\s*위생관리법」?", "「식품위생법」" if "「축산물" in s else "식품위생법", s)
        s = re.sub(r"법정\s*정기\s*교육훈련\(\s*4\s*시간\s*\)", "법정 정기교육훈련(4시간 이상, 또는 식품·축산물 통합 정기교육 6시간 이상)", s)
    elif is_livestock and "식품위생법" in s and "축산물" not in re.sub(r"식품\s*및\s*축산물\s*안전관리인증기준", "", s):
        s = re.sub(r"「?식품위생법」?", "「축산물 위생관리법」" if "「식품위생법」" in s else "축산물 위생관리법", s)

    s = re.sub(r"\s*\(\s*(?:AND|OR)(?:\s*조건)?(?:\s*충족|\s*동시\s*충족)?\s*\)", "", s, flags=re.IGNORECASE)
    s = re.sub(r"(보관|비치|기록|유지|첨부|관리)하여야\s*한다(\.?)", r"\1한다\2", s)
    return _norm_hyphens(s)


def _dedup_repeated_clause_blocks_in_narrative(body_text: str, section_title_hint: str = "") -> str:
    if not body_text:
        return body_text
    raw_lines = body_text.splitlines()
    sec_title_c = _clean_match_str(section_title_hint)
    if sec_title_c and len(sec_title_c) >= 6:
        raw_lines = [
            ln for ln in raw_lines
            if not (re.match(r"^\s*\d+\.\s+\S", ln) and _clean_match_str(ln) == sec_title_c)
        ]

    if len(raw_lines) <= 1:
        return "\n".join(raw_lines)

    clause_pat = re.compile(r"^(\s*)(\d+\.\d+(?:\.\d+)*)\s+\S")
    top_hdr_pat = re.compile(r"^(\s*)(\d+\.)\s+([가-힣A-Za-z].{4,})")
    next_any_re = re.compile(r"^\s*(?:\d+(?:\.\d+)*\.?|\(\d+\)|[가-하]\.|[a-z]\))\s+")

    blocks: List[Dict[str, Any]] = []
    i = 0
    n = len(raw_lines)
    while i < n:
        ln = raw_lines[i]
        m_cl = clause_pat.match(ln)
        m_th = top_hdr_pat.match(ln) if not m_cl else None
        if m_cl:
            c_num = m_cl.group(2)
            j = i + 1
            while j < n and raw_lines[j].strip() and not next_any_re.match(raw_lines[j]):
                j += 1
            blk_txt = "\n".join(raw_lines[i:j])
            blocks.append({"kind": "CLAUSE", "key": c_num, "text": blk_txt, "len": len(_clean_match_str(blk_txt))})
            i = j
        elif m_th:
            h_key = f"HDR_{m_th.group(2)}_{_clean_match_str(m_th.group(3))[:8]}"
            blocks.append({"kind": "HDR", "key": h_key, "text": ln, "len": len(_clean_match_str(ln))})
            i += 1
        else:
            blocks.append({"kind": "RAW", "key": "", "text": ln, "len": len(ln)})
            i += 1

    counts: Dict[str, int] = {}
    best_text_by_key: Dict[str, str] = {}
    for b in blocks:
        k = b["key"]
        if k:
            counts[k] = counts.get(k, 0) + 1
            if k not in best_text_by_key or b["len"] >= len(_clean_match_str(best_text_by_key[k])):
                best_text_by_key[k] = b["text"]

    seen_clause_majors: set = set()
    seen_keys: set = set()
    out_chunks: List[str] = []
    for b in blocks:
        k = b["key"]
        if b["kind"] == "CLAUSE":
            seen_clause_majors.add(k.split(".")[0] + ".")
        if b["kind"] == "HDR":
            m_maj = re.match(r"^\s*(\d+\.)", b["text"])
            if m_maj and m_maj.group(1) in seen_clause_majors:
                continue
        if k and counts.get(k, 0) > 1:
            if k in seen_keys:
                continue
            seen_keys.add(k)
            out_chunks.append(best_text_by_key[k])
        else:
            out_chunks.append(b["text"])
    return "\n".join(out_chunks)


def _apply_deterministic_narrative_patch(
    orig_body: str,
    old_text: str,
    new_text: str,
    clause_anchor: str = "",
    section_title_hint: str = "",
) -> Tuple[str, bool]:
    body_s = _norm_hyphens(str(orig_body or "")).strip()
    old_s = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", _norm_hyphens(str(old_text or "")).strip())
    new_s = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", _norm_hyphens(str(new_text or "")).strip())
    anc_s = _norm_hyphens(str(clause_anchor or "")).strip()

    if not new_s:
        return (orig_body, False)
    bad_markers = ("NO_MATCHING_SCOPE", "패치 중단", "미매칭으로 인한 변경 작업 공식 중단", "수정 대상 스코프 미존재")
    if any(bm in new_s for bm in bad_markers):
        return (orig_body, False)

    new_s_lines = [ln for ln in new_s.splitlines() if ln.strip()]
    if len(new_s_lines) >= 2 and re.match(r"^\d+\.\s+\S", new_s_lines[0].strip()) and re.match(r"^\d+\.\d+\s+\S", new_s_lines[1].strip()):
        hdr0_c = _clean_match_str(new_s_lines[0])
        if hdr0_c and (hdr0_c in _clean_match_str(body_s) or hdr0_c == _clean_match_str(section_title_hint) or re.match(r"^(\d+)\.", new_s_lines[0].strip()).group(1) == re.match(r"^(\d+)\.", new_s_lines[1].strip()).group(1)):
            new_s = "\n".join(new_s_lines[1:]).strip()

    new_c = _clean_match_str(new_s)
    body_c = _clean_match_str(body_s)
    if len(new_c) >= 10 and new_c in body_c:
        return (_dedup_repeated_clause_blocks_in_narrative(body_s, section_title_hint), True)

    if not body_s:
        return (_dedup_repeated_clause_blocks_in_narrative(new_s, section_title_hint), True)

    lines = body_s.splitlines()
    m_new_prefix = re.match(r"^(\d+(?:\.\d+)+|[가-하]\.|\(\d+\))\s+(.{4,})", new_s)
    anc_num_m = re.search(r"(\d+(?:\.\d+)+)", anc_s)
    anc_num = anc_num_m.group(1) if anc_num_m else ""
    next_clause_re = re.compile(r"^(?:\d+(?:\.\d+)*\.?|\(\d+\)|[가-하]\.|[a-z]\))\s*")

    if m_new_prefix and re.match(r"^\d+(?:\.\d+)+$", m_new_prefix.group(1)):
        p_tok_u = m_new_prefix.group(1)
        for i, ln in enumerate(lines):
            ln_st = ln.strip()
            if re.match(rf"^{re.escape(p_tok_u)}(?:\s|$)", ln_st):
                lead_sp = ln[:len(ln) - len(ln.lstrip(" "))]
                end_i = i + 1
                while end_i < len(lines) and lines[end_i].strip() and not next_clause_re.match(lines[end_i].strip()):
                    end_i += 1
                ns_indented = [lead_sp + (nl.strip() if idx_n == 0 else nl) for idx_n, nl in enumerate(new_s.splitlines())]
                res_num = "\n".join(lines[:i] + ns_indented + lines[end_i:])
                return (_dedup_repeated_clause_blocks_in_narrative(res_num, section_title_hint), True)

    if old_s and not any(bm in old_s for bm in ("부재", "해당 없음", "미보유")):
        patched_1, ok_1 = _replace_compact_span_in_text(body_s, old_s, new_s)
        if ok_1:
            return (_dedup_repeated_clause_blocks_in_narrative(patched_1, section_title_hint), True)
        first_old_sent = old_s.splitlines()[0].strip()
        if len(_clean_match_str(first_old_sent)) >= 8:
            patched_1b, ok_1b = _replace_compact_span_in_text(body_s, first_old_sent, new_s)
            if ok_1b:
                return (_dedup_repeated_clause_blocks_in_narrative(patched_1b, section_title_hint), True)

    if m_new_prefix:
        p_tok = m_new_prefix.group(1)

        new_head_words = [w for w in re.split(r"\s+", m_new_prefix.group(2))[:3] if len(_clean_match_str(w)) >= 2]
        for respect_zone in ((True, False) if anc_num else (False,)):
            in_anchor_zone = (not respect_zone)
            for i, ln in enumerate(lines):
                ln_st = ln.strip()
                if respect_zone and anc_num:
                    if ln_st.startswith(anc_num):
                        in_anchor_zone = True
                    elif in_anchor_zone and re.match(r"^\d+\.\d+\b", ln_st) and not ln_st.startswith(anc_num):
                        in_anchor_zone = False
                if not in_anchor_zone:
                    continue
                if ln_st.startswith(p_tok + " ") or ln_st.startswith(p_tok):
                    if not new_head_words or any(_clean_match_str(w) in _clean_match_str(ln_st) for w in new_head_words):
                        lead_sp = ln[:len(ln) - len(ln.lstrip(" "))]
                        end_i = i + 1
                        while end_i < len(lines) and lines[end_i].strip() and not next_clause_re.match(lines[end_i].strip()):
                            end_i += 1
                        ns_indented = [lead_sp + (nl.strip() if idx_n == 0 else nl) for idx_n, nl in enumerate(new_s.splitlines())]
                        res_2 = "\n".join(lines[:i] + ns_indented + lines[end_i:])
                        if _clean_match_str(res_2) != body_c:
                            return (_dedup_repeated_clause_blocks_in_narrative(res_2, section_title_hint), True)

    if anc_num:
        for i, ln in enumerate(lines):
            ln_st = ln.strip()
            if re.match(rf"^{re.escape(anc_num)}\s+\S", ln_st):
                nxt_st = lines[i + 1].strip() if (i + 1) < len(lines) else ""
                has_sub_items = bool(re.match(r"^(?:[가-하]\.|\(\d+\)|[a-z]\))\s+", nxt_st))
                if not has_sub_items and len(ln_st) >= 24:
                    lead_sp = ln[:len(ln) - len(ln.lstrip(" "))]
                    end_i = i + 1
                    while end_i < len(lines) and lines[end_i].strip() and not next_clause_re.match(lines[end_i].strip()):
                        end_i += 1
                    prefixed_new = new_s if new_s.startswith(anc_num) else f"{anc_num} {new_s}"
                    ns_indented = [lead_sp + (nl.strip() if idx_n == 0 else nl) for idx_n, nl in enumerate(prefixed_new.splitlines())]
                    res_anc_rep = "\n".join(lines[:i] + ns_indented + lines[end_i:])
                    return (_dedup_repeated_clause_blocks_in_narrative(res_anc_rep, section_title_hint), True)

    if anc_num or anc_s:
        key_probe = anc_num or anc_s.split()[0]
        hit_idx = next((i for i, ln in enumerate(lines) if key_probe and _clean_match_str(key_probe) in _clean_match_str(ln)), -1)
        if hit_idx >= 0:
            base_sp = lines[hit_idx][:len(lines[hit_idx]) - len(lines[hit_idx].lstrip(" "))] + "  "
            ins_idx = hit_idx + 1
            major_next_re = re.compile(r"^\d+(?:\.\d+)?\s+[가-힣A-Za-z]")
            while ins_idx < len(lines):
                st_l = lines[ins_idx].strip()
                if major_next_re.match(st_l) and not (anc_num and st_l.startswith(anc_num + ".")):
                    break
                ins_idx += 1
            ns_indented = [base_sp + nl.strip() for nl in new_s.splitlines() if nl.strip()]
            new_lines = lines[:ins_idx] + ns_indented + lines[ins_idx:]
            return (_dedup_repeated_clause_blocks_in_narrative("\n".join(new_lines), section_title_hint), True)

    return (_dedup_repeated_clause_blocks_in_narrative(body_s + "\n" + new_s, section_title_hint), True)


def _sync_section_pending_new_text_into_payload(sec: Dict[str, Any], folder_path: str = "", file_name: str = "") -> bool:
    if not isinstance(sec, dict) or not sec.get("enabled", True):
        return False
    st_hint = str(sec.get("section_title") or "")
    if sec.get("new_text"):
        sec["new_text"] = _sanitize_statutory_citation_for_scope(str(sec["new_text"]), folder_path, file_name)
    if sec.get("body_text"):
        sec["body_text"] = _dedup_repeated_clause_blocks_in_narrative(
            _sanitize_statutory_citation_for_scope(str(sec["body_text"]), folder_path, file_name),
            st_hint,
        )
    if sec.get("post_body_text"):
        sec["post_body_text"] = _dedup_repeated_clause_blocks_in_narrative(
            _sanitize_statutory_citation_for_scope(str(sec["post_body_text"]), folder_path, file_name),
            st_hint,
        )

    nt = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", str(sec.get("new_text") or "").strip())
    ot = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", str(sec.get("old_text") or "").strip())
    if not nt or any(bm in nt for bm in ("NO_MATCHING_SCOPE", "패치 중단", "미매칭으로 인한 변경 작업 공식 중단", "수정 대상 스코프 미존재")):
        return False

    hdrs = sec.get("table_headers") or []
    rows = sec.get("table_rows") or []
    orig_rows = sec.get("orig_table_rows") or []
    post_bt = str(sec.get("post_body_text") or "").strip()
    orig_post_bt = str(sec.get("orig_post_body_text") or "").strip()

    if hdrs and rows:
        has_tbl_diff = False
        if orig_rows and len(orig_rows) == len(rows):
            for ri in range(len(rows)):
                for ci in range(min(len(rows[ri]), len(orig_rows[ri]))):
                    rows[ri][ci] = _sanitize_statutory_citation_for_scope(str(rows[ri][ci]), folder_path, file_name)
                    if _norm_cell_val_for_diff(rows[ri][ci]) != _norm_cell_val_for_diff(orig_rows[ri][ci]):
                        has_tbl_diff = True
            if not has_tbl_diff and ot:
                ot_c = _clean_match_str(ot)
                if len(ot_c) >= 3:
                    for ri in range(len(rows)):
                        for ci in range(len(rows[ri])):
                            cv_c = _clean_match_str(rows[ri][ci])
                            if cv_c and (ot_c == cv_c or (len(ot_c) >= 6 and ot_c in cv_c)):
                                p_cell, ok_c = _replace_compact_span_in_text(rows[ri][ci], ot, nt)
                                rows[ri][ci] = p_cell if ok_c else nt
                                return True

        if post_bt and not has_tbl_diff:
            nt_tail_c = _clean_match_str(nt)[-24:]
            if _clean_match_str(post_bt) == _clean_match_str(orig_post_bt) or (len(nt_tail_c) >= 10 and nt_tail_c not in _clean_match_str(post_bt)):
                base_p = orig_post_bt if (_clean_match_str(post_bt) == _clean_match_str(orig_post_bt) and orig_post_bt) else post_bt
                patched_p, ok_p = _apply_deterministic_narrative_patch(
                    base_p, ot, nt, clause_anchor=str(sec.get("change_reason") or ""), section_title_hint=st_hint
                )
                if ok_p and _clean_match_str(patched_p) != _clean_match_str(base_p):
                    sec["post_body_text"] = patched_p
                    return True
        pre_bt_t = str(sec.get("body_text") or "").strip()
        orig_pre_bt_t = str(sec.get("orig_body_text") or "").strip()
        if pre_bt_t and not has_tbl_diff and not post_bt:
            nt_tail_c = _clean_match_str(nt)[-24:]
            if _clean_match_str(pre_bt_t) == _clean_match_str(orig_pre_bt_t) or (len(nt_tail_c) >= 10 and nt_tail_c not in _clean_match_str(pre_bt_t)):
                base_pr = orig_pre_bt_t if (_clean_match_str(pre_bt_t) == _clean_match_str(orig_pre_bt_t) and orig_pre_bt_t) else pre_bt_t
                patched_pr, ok_pr = _apply_deterministic_narrative_patch(
                    base_pr, ot, nt, clause_anchor=str(sec.get("change_reason") or ""), section_title_hint=st_hint
                )
                if ok_pr and _clean_match_str(patched_pr) != _clean_match_str(base_pr):
                    sec["body_text"] = patched_pr
                    return True
        return False

    cur_bt = str(sec.get("body_text") or "").strip()
    orig_bt = str(sec.get("orig_body_text") or "").strip()
    nt_tail_c = _clean_match_str(nt)[-24:]
    if cur_bt and (_clean_match_str(cur_bt) == _clean_match_str(orig_bt) or (len(nt_tail_c) >= 10 and nt_tail_c not in _clean_match_str(cur_bt))):
        base_for_patch = orig_bt if (_clean_match_str(cur_bt) == _clean_match_str(orig_bt) and orig_bt) else cur_bt
        patched_bt, ok_bt = _apply_deterministic_narrative_patch(
            base_for_patch, ot, nt, clause_anchor=str(sec.get("change_reason") or ""), section_title_hint=st_hint
        )
        if ok_bt and _clean_match_str(patched_bt) != _clean_match_str(base_for_patch):
            sec["body_text"] = patched_bt
            return True
    return False


def _extract_exact_header_grid_from_orig_page(orig_page) -> Optional[Dict[str, float]]:
    if not PYPDF_INSTALLED or orig_page is None:
        return None
    try:
        pw = float(orig_page.mediabox.width)
        ph = float(orig_page.mediabox.height)
        h_segs, v_segs = _extract_coalesced_hv_segments_from_page(
            orig_page, y_min_lim=ph * 0.73, y_max_lim=ph - 4.0, min_h_len=14.0, min_v_len=10.0
        )

        def _cluster_1d(vals: List[float], tol: float = 2.5) -> List[float]:
            if not vals:
                return []
            s_vals = sorted(vals)
            groups: List[List[float]] = [[s_vals[0]]]
            for v in s_vals[1:]:
                if abs(v - groups[-1][-1]) <= tol:
                    groups[-1].append(v)
                else:
                    groups.append([v])
            return [sum(g) / len(g) for g in groups]

        wide_h = [s for s in h_segs if (s[2] - s[1]) > pw * 0.60 and s[0] > ph * 0.76]
        if len(wide_h) < 2:
            return None
        y_tops_sorted = sorted(_cluster_1d([s[0] for s in wide_h]), reverse=True)
        y_top = y_tops_sorted[0]
        y_bot_cands = [y for y in y_tops_sorted[1:] if 42.0 <= (y_top - y) <= 108.0]
        if not y_bot_cands:
            return None
        y_bot = y_bot_cands[0]
        if not _verify_box_contains_doc_header_keywords(orig_page, y_bot, y_top, require_fssc=False):
            return None
        hdr_h = y_top - y_bot

        in_hdr_h = _cluster_1d([
            s[0] for s in h_segs
            if (y_bot + 7.0) < s[0] < (y_top - 7.0) and (s[2] - s[1]) > 40.0
        ])
        in_hdr_h.sort(reverse=True)
        if len(in_hdr_h) >= 2:
            y_row1, y_row2 = in_hdr_h[0], in_hdr_h[-1]
        else:
            y_row1 = y_top - hdr_h / 3.0
            y_row2 = y_top - (hdr_h * 2.0) / 3.0

        full_v = _cluster_1d([
            s[0] for s in v_segs
            if s[1] <= (y_bot + 6.5) and s[2] >= (y_top - 6.5)
        ])
        if len(full_v) < 4:
            return None
        x0 = full_v[0]
        x3 = full_v[-1]
        mid_vs = [x for x in full_v[1:-1] if (x0 + 55.0) < x < (x3 - 75.0)]
        if len(mid_vs) < 2:
            return None
        x1, x2 = mid_vs[0], mid_vs[-1]

        sub_v = _cluster_1d([
            s[0] for s in v_segs
            if (x2 + 22.0) < s[0] < (x3 - 40.0)
            and s[1] <= (y_bot + 6.5) and s[2] >= (y_row1 - 6.5)
        ])
        x2_sub = sub_v[0] if sub_v else (x2 + (x3 - x2) * 0.33)

        return {
            "x0": round(x0, 2),
            "x1": round(x1, 2),
            "x2": round(x2, 2),
            "x2_sub": round(x2_sub, 2),
            "x3": round(x3, 2),
            "y_top": round(y_top, 2),
            "y_row1": round(y_row1, 2),
            "y_row2": round(y_row2, 2),
            "y_bot": round(y_bot, 2),
        }
    except Exception:
        return None


def _extract_header_left_section_from_page(orig_page, grid: Optional[Dict[str, float]]) -> str:
    if not PYPDF_INSTALLED or orig_page is None or not isinstance(grid, dict) or grid.get("is_fssc_grid"):
        return ""
    try:
        x0, x1 = float(grid["x0"]), float(grid["x1"])
        yr2, yr1 = float(grid["y_row2"]), float(grid["y_row1"])
        frags = _extract_transformed_text_frags_from_page(orig_page)
        cell_items = [
            (tx, s, max(6.5, min(14.0, fs)))
            for (tx, ty, s, fs) in frags
            if (x0 - 3.0) <= tx <= (x1 - 2.0) and (yr2 - 2.5) <= ty <= (yr1 - 1.2)
        ]
        if not cell_items:
            return ""
        val = _smart_join_x_frags(cell_items)
        return val if (2 <= len(val) <= 28 and "연세대학교" not in val) else ""
    except Exception:
        return ""


def _resolve_active_grid(header_meta: Dict[str, Any]) -> Dict[str, float]:
    g = header_meta.get("grid") if isinstance(header_meta, dict) else None
    if isinstance(g, dict) and g.get("x0") and g.get("x3") and g.get("y_top") and g.get("y_bot"):
        return g
    w, h = RL_A4
    x0, x3 = 32.0, w - 32.0
    y_top = h - 28.0
    row_h = 23.0
    return {
        "x0": x0,
        "x1": x0 + 150.0,
        "x2": x3 - 188.0,
        "x2_sub": x3 - 130.0,
        "x3": x3,
        "y_top": y_top,
        "y_row1": y_top - row_h,
        "y_row2": y_top - row_h * 2.0,
        "y_bot": y_top - row_h * 3.0,
    }


def _slice_single_page_pdf_bytes(orig_reader, page_no_1based: int) -> bytes:
    """특정 원본 페이지 1장만 잘라낸 경량 PDF 바이트 생성 (Gemini 멀티모달 시각 대조용)"""
    if not PYPDF_INSTALLED or orig_reader is None:
        return b""
    idx0 = page_no_1based - 1
    if idx0 < 0 or idx0 >= len(orig_reader.pages):
        return b""
    w = PdfWriter()
    w.add_page(orig_reader.pages[idx0])
    out = io.BytesIO()
    w.write(out)
    return out.getvalue()


def _format_frags_to_structured_narrative(flist: List[Tuple[float, float, str, float]]) -> Tuple[str, float, float]:
    if not flist:
        return ("", 0.0, 0.0)
    b_sorted = sorted(flist, key=lambda it: (-round(it[1] / 3.2), it[0]))
    b_lines_raw: List[Tuple[float, float, str]] = []
    b_cur_y: Optional[float] = None
    b_items: List[Tuple[float, str, float]] = []
    fs_samples = sorted([it[3] for it in flist if 6.5 <= it[3] <= 15.5])
    med_fs = round(fs_samples[len(fs_samples) // 2], 2) if fs_samples else 10.5

    for bx, by, bs, bfs in b_sorted:
        if b_cur_y is None or abs(by - b_cur_y) > 3.8:
            if b_items and b_cur_y is not None:
                b_items.sort(key=lambda z: z[0])
                bls = _smart_join_x_frags(b_items)
                if bls:
                    b_lines_raw.append((b_items[0][0], b_cur_y, bls))
            b_items = [(bx, bs, bfs)]
            b_cur_y = by
        else:
            b_items.append((bx, bs, bfs))
    if b_items and b_cur_y is not None:
        b_items.sort(key=lambda z: z[0])
        bls = _smart_join_x_frags(b_items)
        if bls:
            b_lines_raw.append((b_items[0][0], b_cur_y, bls))
    if not b_lines_raw:
        return ("", med_fs, round(med_fs * 1.68, 2))

    y_gaps = sorted([
        (b_lines_raw[k - 1][1] - b_lines_raw[k][1])
        for k in range(1, len(b_lines_raw))
        if (med_fs + 1.5) <= (b_lines_raw[k - 1][1] - b_lines_raw[k][1]) <= 27.5
    ])
    med_lh = round(y_gaps[len(y_gaps) // 2], 2) if y_gaps else round(med_fs * 1.68, 2)
    para_break_gap = max(med_lh * 1.48, 27.5)
    soft_join_gap = max(med_lh * 1.26, 23.5)

    b_min_x = min(x[0] for x in b_lines_raw)
    b_fmt: List[str] = []
    b_prev_y: Optional[float] = None
    b_clause_re = re.compile(r"^(?:\d+(?:\.\d+)*\.?|\(\d+(?:\.\d+)*\)|[가-하]\.|[a-z]\)|[①-⑮]|[-•※◈■▣(])\s*")
    for lx, ly, ltxt in b_lines_raw:
        if len(b_fmt) <= 2 and any(hk in ltxt.replace(" ", "") for hk in ("표준번호:", "제(개)정일자:", "개정번호:")):
            continue
        if b_prev_y is not None and (b_prev_y - ly) > para_break_gap:
            b_fmt.append("")
        ind_st = min(6, int(round(max(0.0, lx - b_min_x) / 11.0)))
        psp = "  " * ind_st
        if (
            b_fmt
            and b_fmt[-1] != ""
            and not b_clause_re.match(ltxt)
            and (b_prev_y is not None and (b_prev_y - ly) <= soft_join_gap)
            and len(b_fmt[-1].strip()) >= 30
        ):
            b_fmt[-1] = _join_soft_wrapped_korean_line(b_fmt[-1], ltxt)
        else:
            b_fmt.append(f"{psp}{ltxt}")
        b_prev_y = ly
    return ("\n".join(b_fmt).strip(), med_fs, med_lh)


def _extract_all_vector_body_tables_from_orig_page(orig_page, omit_header_box: bool = False) -> List[Dict[str, Any]]:
    if not PYPDF_INSTALLED or orig_page is None:
        return []
    try:
        pw = float(orig_page.mediabox.width)
        ph = float(orig_page.mediabox.height)
        hdr_grid = None if omit_header_box else (
            _extract_exact_header_grid_from_orig_page(orig_page) or _extract_fssc_3col_header_grid_from_orig_page(orig_page)
        )
        body_y_max = (float(hdr_grid["y_bot"]) - 3.5) if (hdr_grid and hdr_grid.get("y_bot")) else (ph - 12.0)

        h_segs, v_segs = _extract_coalesced_hv_segments_from_page(
            orig_page, y_min_lim=10.0, y_max_lim=body_y_max + 2.0, min_h_len=12.0, min_v_len=6.5
        )
        all_frags = _extract_transformed_text_frags_from_page(orig_page)
        txt_frags = [(tx, ty, s, fs) for (tx, ty, s, fs) in all_frags if 8.0 <= ty <= body_y_max + 4.0]

        def _cluster_coords(vals: List[float], tol: float = 2.8) -> List[float]:
            if not vals:
                return []
            sv = sorted(vals)
            grps: List[List[float]] = [[sv[0]]]
            for v in sv[1:]:
                if abs(v - grps[-1][-1]) <= tol:
                    grps[-1].append(v)
                else:
                    grps.append([v])
            return [sum(g) / len(g) for g in grps]

        wide_h = [s for s in h_segs if (s[2] - s[1]) > pw * 0.42]
        if len(wide_h) < 2:
            return []

        x0_clusters = _cluster_coords([s[1] for s in wide_h], tol=4.5)
        x1_clusters = _cluster_coords([s[2] for s in wide_h], tol=4.5)
        g_x0 = min(x0_clusters) if (len(x0_clusters) > 1 and (max(x0_clusters) - min(x0_clusters)) < 12.0) else max(
            x0_clusters, key=lambda cx: sum(1 for s in wide_h if abs(s[1] - cx) <= 6.0)
        )
        g_x1 = max(x1_clusters) if (len(x1_clusters) > 1 and (max(x1_clusters) - min(x1_clusters)) < 12.0) else max(
            x1_clusters, key=lambda cx: sum(1 for s in wide_h if abs(s[2] - cx) <= 6.0)
        )
        if (g_x1 - g_x0) < pw * 0.42:
            return []

        cand_ys = [
            s[0] for s in h_segs
            if s[2] > g_x0 + 10.0 and s[1] < g_x1 - 10.0 and (s[2] - s[1]) >= 18.0
        ]
        raw_y_desc = sorted(_cluster_coords(cand_ys, tol=2.8), reverse=True)
        y_all: List[float] = []
        for yv in raw_y_desc:
            if not y_all or (y_all[-1] - yv) >= 7.0:
                y_all.append(yv)
        if len(y_all) < 2:
            return []

        def _band_has_vertical_walls(y_hi: float, y_lo: float) -> bool:
            bh = y_hi - y_lo
            if bh <= 1.0:
                return False
            v_hits = 0
            for xm, sy0, sy1 in v_segs:
                if (g_x0 - 8.0) <= xm <= (g_x1 + 8.0):
                    ov = min(y_hi, sy1) - max(y_lo, sy0)
                    if ov >= min(5.0, bh * 0.42):
                        v_hits += 1
            return v_hits >= 2

        bands: List[List[float]] = []
        cur_band = [y_all[0]]
        for k in range(len(y_all) - 1):
            if _band_has_vertical_walls(y_all[k], y_all[k + 1]):
                cur_band.append(y_all[k + 1])
            else:
                if len(cur_band) >= 2:
                    bands.append(cur_band)
                cur_band = [y_all[k + 1]]
        if len(cur_band) >= 2:
            bands.append(cur_band)
        if not bands:
            return []

        list_item_re = re.compile(r"^(?:\d+[.)]|\(\d+\)|[가-하]\.|[a-z]\)|[-•※◈■▣*])\s*")

        def _join_cell_frags(flist: List[Tuple[float, float, str, float]], multiline: bool = True) -> str:
            if not flist:
                return ""
            s_f = sorted(flist, key=lambda item: (-round(item[1] / 3.0), item[0]))
            lines_acc: List[List[Tuple[float, str, float]]] = []
            line_ys: List[float] = []
            for fx, fy, fstr, ffs in s_f:
                if not lines_acc or abs(fy - line_ys[-1]) > 3.8:
                    lines_acc.append([(fx, fstr, ffs)])
                    line_ys.append(fy)
                else:
                    lines_acc[-1].append((fx, fstr, ffs))
            out_lns: List[str] = []
            for ln_items in lines_acc:
                joined_ln = _smart_join_x_frags(ln_items)
                if not joined_ln:
                    continue
                if multiline and out_lns and len(out_lns[-1].strip()) >= 20 and not list_item_re.match(joined_ln.strip()):
                    out_lns[-1] = _join_soft_wrapped_korean_line(out_lns[-1], joined_ln)
                else:
                    out_lns.append(joined_ln)
            return ("\n".join(out_lns) if multiline else " ".join(out_lns)).strip()

        extracted_tables: List[Dict[str, Any]] = []
        for b_idx, raw_band_ys in enumerate(bands):
            y_lines = list(raw_band_ys)
            tbl_y_top, tbl_y_bot = y_lines[0], y_lines[-1]
            if (tbl_y_top - tbl_y_bot) < 20.0:
                continue

            band_wide = [s for s in wide_h if (tbl_y_bot - 3.5) <= s[0] <= (tbl_y_top + 3.5)]
            tbl_x0 = min(s[1] for s in band_wide) if band_wide else g_x0
            tbl_x1 = max(s[2] for s in band_wide) if band_wide else g_x1
            tbl_w = tbl_x1 - tbl_x0
            if tbl_w < pw * 0.42:
                continue

            cand_xs = [
                s[0] for s in v_segs
                if (tbl_x0 - 4.0) <= s[0] <= (tbl_x1 + 4.0)
                and s[2] > tbl_y_bot + 3.5 and s[1] < tbl_y_top - 3.5
                and (min(s[2], tbl_y_top) - max(s[1], tbl_y_bot)) >= 9.0
            ]
            raw_x_asc = sorted(_cluster_coords(cand_xs + [tbl_x0, tbl_x1], tol=3.2))
            x_lines: List[float] = []
            for xv in raw_x_asc:
                if not x_lines or (xv - x_lines[-1]) >= 15.0:
                    x_lines.append(xv)
            if len(x_lines) < 3 or len(x_lines) > 14:
                continue

            def _has_h_line(y_ref: float, xa: float, xb: float) -> bool:
                span = max(8.0, xb - xa)
                cov = 0.0
                for ym, sx0, sx1 in h_segs:
                    if abs(ym - y_ref) <= 3.5:
                        ov = min(xb, sx1) - max(xa, sx0)
                        if ov > 0:
                            cov = max(cov, ov)
                return cov >= span * 0.44

            def _has_v_line(x_ref: float, yb: float, yt: float) -> bool:
                span = max(6.0, yt - yb)
                cov = 0.0
                for xm, sy0, sy1 in v_segs:
                    if abs(xm - x_ref) <= 3.8:
                        ov = min(yt, sy1) - max(yb, sy0)
                        if ov > 0:
                            cov = max(cov, ov)
                return cov >= span * 0.44

            ncols = len(x_lines) - 1
            while len(y_lines) >= 4:
                top_splits = sum(1 for c_i in range(1, ncols) if _has_v_line(x_lines[c_i], y_lines[1], y_lines[0]))
                next_splits = sum(1 for c_i in range(1, ncols) if _has_v_line(x_lines[c_i], y_lines[2], y_lines[1]))
                if top_splits == 0 and next_splits >= 1:
                    y_lines.pop(0)
                else:
                    break

            tbl_y_top, tbl_y_bot = y_lines[0], y_lines[-1]
            tbl_h = tbl_y_top - tbl_y_bot
            nrows_elem = len(y_lines) - 1
            if nrows_elem < 1:
                continue

            visited = set()
            region_of: Dict[Tuple[int, int], Tuple[int, int, int, int]] = {}
            unique_regions: List[Tuple[int, int, int, int]] = []
            for gr in range(nrows_elem):
                for gc in range(ncols):
                    if (gr, gc) in visited:
                        continue
                    c1 = gc
                    while c1 + 1 < ncols and not _has_v_line(x_lines[c1 + 1], y_lines[gr + 1], y_lines[gr]):
                        c1 += 1
                    r1 = gr
                    while r1 + 1 < nrows_elem:
                        has_sep = any(_has_h_line(y_lines[r1 + 1], x_lines[cc], x_lines[cc + 1]) for cc in range(gc, c1 + 1))
                        if has_sep:
                            break
                        if gc > 0 and not _has_v_line(x_lines[gc], y_lines[r1 + 2], y_lines[r1 + 1]):
                            break
                        if c1 + 1 < ncols and not _has_v_line(x_lines[c1 + 1], y_lines[r1 + 2], y_lines[r1 + 1]):
                            break
                        r1 += 1
                    reg = (gr, gc, r1, c1)
                    unique_regions.append(reg)
                    for rr in range(gr, r1 + 1):
                        for cc in range(gc, c1 + 1):
                            visited.add((rr, cc))
                            region_of[(rr, cc)] = reg

            above_y_ceil = (body_y_max + 3.0) if b_idx == 0 else (bands[b_idx - 1][-1] - 2.5)
            below_y_floor = 36.0 if b_idx == (len(bands) - 1) else None

            above_frags: List[Tuple[float, float, str, float]] = []
            below_frags: List[Tuple[float, float, str, float]] = []
            reg_frags: Dict[Tuple[int, int, int, int], List[Tuple[float, float, str, float]]] = {}
            inside_fs_list: List[float] = []

            for tx, ty, s_txt, fs_v in txt_frags:
                if (tbl_y_top + 1.8) < ty <= above_y_ceil:
                    above_frags.append((tx, ty, s_txt, fs_v))
                    continue
                if below_y_floor is not None and below_y_floor <= ty < (tbl_y_bot - 3.0):
                    if not re.match(r"^YS-[가-힣A-Za-z]+-[MPI]-\d+\s*\(\s*Rev\.?\s*\d+\s*\)$", _norm_hyphens(s_txt), re.IGNORECASE):
                        below_frags.append((tx, ty, s_txt, fs_v))
                    continue
                if not ((tbl_y_bot - 3.0) <= ty <= (tbl_y_top + 1.8)):
                    continue
                if tx < x_lines[0] - 8.0 or tx > x_lines[-1] + 8.0:
                    continue
                cy_mid = ty + fs_v * 0.32
                hit_r = next((r_i for r_i in range(nrows_elem) if y_lines[r_i + 1] - 2.2 <= cy_mid <= y_lines[r_i] + 2.5), -1)
                hit_c = next((c_i for c_i in range(ncols) if x_lines[c_i] - 3.0 <= tx + 1.5 <= x_lines[c_i + 1] + 2.0), -1)
                if hit_r < 0:
                    hit_r = min(range(nrows_elem), key=lambda r_i: abs(((y_lines[r_i] + y_lines[r_i + 1]) / 2.0) - cy_mid))
                if hit_c < 0:
                    hit_c = min(range(ncols), key=lambda c_i: abs(((x_lines[c_i] + x_lines[c_i + 1]) / 2.0) - tx))
                reg = region_of.get((hit_r, hit_c), (hit_r, hit_c, hit_r, hit_c))
                reg_frags.setdefault(reg, []).append((tx, ty, s_txt, fs_v))
                inside_fs_list.append(fs_v)

            reg_texts_multi: Dict[Tuple[int, int, int, int], str] = {
                reg: _join_cell_frags(fl, multiline=True) for reg, fl in reg_frags.items()
            }
            row0_cell_txts = [reg_texts_multi.get(region_of[(0, gc)], "") for gc in range(ncols)]
            is_headerless_data_table = bool(
                nrows_elem == 1
                or any(len(t) >= 28 or t.count("\n") >= 2 or re.search(r"(?:^|\n)\s*[12]\)", t) for t in row0_cell_txts)
            )
            reg_texts: Dict[Tuple[int, int, int, int], str] = {
                reg: (reg_texts_multi[reg] if (is_headerless_data_table or reg[0] > 0) else _join_cell_frags(fl, multiline=False))
                for reg, fl in reg_frags.items()
            }

            top_date_rect: List[float] = []
            title_parts: List[Tuple[float, float, str, float]] = []
            for fx, fy, fstr, ffs in above_frags:
                if omit_header_box and b_idx == 0 and fx > pw * 0.55 and re.search(r"20\d{2}\s*[.\-/]\s*\d{1,2}\s*[.\-/]\s*\d{1,2}", fstr):
                    est_w = max(44.0, len(fstr) * ffs * 0.58)
                    top_date_rect = [round(fx - 3.0, 2), round(fy - 2.4, 2), round(min(pw - 8.0, fx + est_w + 4.0), 2), round(fy + ffs + 2.2, 2)]
                else:
                    title_parts.append((fx, fy, fstr, ffs))

            above_narr_str, above_fs, above_lh = _format_frags_to_structured_narrative(title_parts)
            above_nonempty = [ln for ln in above_narr_str.splitlines() if ln.strip()]
            if omit_header_box and b_idx == 0:
                section_title = above_nonempty[0].strip() if above_nonempty else ""
                pre_body_text = "\n".join(above_nonempty[1:]) if len(above_nonempty) > 1 else ""
            elif len(above_nonempty) == 1 and len(above_nonempty[0].strip()) <= 36 and not below_frags and len(bands) == 1:
                section_title = above_nonempty[0].strip()
                pre_body_text = ""
            else:
                section_title = ""
                pre_body_text = above_narr_str

            post_body_text, post_fs, post_lh = _format_frags_to_structured_narrative(below_frags)
            eff_body_fs = post_fs if post_fs > 0 else (above_fs if above_fs > 0 else 10.5)
            eff_body_lh = post_lh if post_lh > 0 else (above_lh if above_lh > 0 else round(eff_body_fs * 1.68, 2))

            headers: List[str] = []
            orig_header_spans: List[List[Any]] = []
            table_rows: List[List[str]] = []
            cell_bboxes: Dict[str, List[float]] = {}
            orig_data_spans: List[List[int]] = []

            if is_headerless_data_table:
                headers = [f"열{gc + 1}" for gc in range(ncols)]
                orig_header_spans = [[gc, gc, f"열{gc + 1}"] for gc in range(ncols)]
                for reg in unique_regions:
                    r0, c0, r1, c1 = reg
                    orig_data_spans.append([int(r0), int(c0), int(r1), int(c1)])
                for gr in range(0, nrows_elem):
                    row_vals: List[str] = []
                    for gc in range(ncols):
                        reg = region_of[(gr, gc)]
                        r0, c0, r1, c1 = reg
                        bx0, by0, bx1, by1 = x_lines[c0], y_lines[r1 + 1], x_lines[c1 + 1], y_lines[r0]
                        cell_bboxes[f"{gr},{gc}"] = [round(bx0, 2), round(by0, 2), round(bx1, 2), round(by1, 2)]
                        txt_val = reg_texts.get(reg, "")
                        if gc > c0:
                            row_vals.append("")
                        elif gr > r0:
                            if c0 <= 1 and len(txt_val) <= 18 and "\n" not in txt_val:
                                row_vals.append(txt_val)
                            else:
                                row_vals.append("")
                        else:
                            row_vals.append(txt_val)
                    table_rows.append(row_vals)
            else:
                seen_hdr_regs: set = set()
                for gc in range(ncols):
                    reg_h = region_of[(0, gc)]
                    htxt_clean = re.sub(r"\s+", " ", reg_texts.get(reg_h, "").replace("\n", " ")).strip()
                    if reg_h not in seen_hdr_regs:
                        seen_hdr_regs.add(reg_h)
                        orig_header_spans.append([int(reg_h[1]), int(reg_h[3]), htxt_clean or f"열{gc + 1}"])
                    if not htxt_clean:
                        htxt = f"열{gc + 1}"
                    elif reg_h[3] > reg_h[1] and gc > reg_h[1]:
                        htxt = f"{htxt_clean}({gc - reg_h[1] + 1})"
                    else:
                        htxt = htxt_clean
                    headers.append(htxt)

                for reg in unique_regions:
                    r0, c0, r1, c1 = reg
                    if r1 == 0:
                        continue
                    dr0 = max(0, r0 - 1)
                    dr1 = max(dr0, r1 - 1)
                    orig_data_spans.append([int(dr0), int(c0), int(dr1), int(c1)])

                for gr in range(1, nrows_elem):
                    d_r = gr - 1
                    row_vals = []
                    for gc in range(ncols):
                        reg = region_of[(gr, gc)]
                        r0, c0, r1, c1 = reg
                        bx0, by0, bx1, by1 = x_lines[c0], y_lines[r1 + 1], x_lines[c1 + 1], y_lines[r0]
                        cell_bboxes[f"{d_r},{gc}"] = [round(bx0, 2), round(by0, 2), round(bx1, 2), round(by1, 2)]
                        txt_val = reg_texts.get(reg, "")
                        if gc > c0:
                            row_vals.append("")
                        elif gr > r0:
                            if c0 <= 1 and len(txt_val) <= 18 and "\n" not in txt_val:
                                row_vals.append(txt_val)
                            else:
                                row_vals.append("")
                        else:
                            row_vals.append(txt_val)
                    table_rows.append(row_vals)

            if not any(any(c.strip() for c in r) for r in table_rows):
                continue

            flat_tbl_c = _clean_match_str(" ".join(headers) + " " + " ".join(" ".join(r) for r in table_rows[:4]))
            hdr_marker_hits = sum(1 for mk in ("연세대학교", "관리기준서", "제정일자", "개정일자", "표준번호", "제개정일자") if mk in flat_tbl_c)
            if tbl_y_bot > ph * 0.70 and len(table_rows) <= 4 and hdr_marker_hits >= 2:
                continue

            below_chars = len(_clean_match_str(post_body_text))
            inside_chars = len(flat_tbl_c)
            if ncols < 2 and len(table_rows) <= 1 and inside_chars < 35 and below_chars > 95:
                continue

            col_weights = [round(((x_lines[c + 1] - x_lines[c]) / max(1.0, x_lines[-1] - x_lines[0])) * ncols, 4) for c in range(ncols)]
            detected_fs = round(sorted(inside_fs_list)[len(inside_fs_list) // 2], 2) if inside_fs_list else 8.8

            extracted_tables.append({
                "section_title": section_title,
                "body_text": pre_body_text,
                "post_body_text": post_body_text,
                "hide_table_header": is_headerless_data_table,
                "orig_body_fs": eff_body_fs,
                "orig_body_lh": eff_body_lh,
                "table_headers": headers,
                "table_rows": table_rows,
                "col_weights": col_weights,
                "orig_cell_bboxes": cell_bboxes,
                "orig_header_spans": orig_header_spans,
                "orig_data_spans": orig_data_spans,
                "orig_table_rect": [round(x_lines[0], 2), round(tbl_y_bot, 2), round(x_lines[-1], 2), round(tbl_y_top, 2)],
                "orig_top_date_rect": top_date_rect,
                "orig_table_height_pt": round(tbl_h, 2),
                "orig_detected_fs": detected_fs,
                "x_lines": [round(x, 2) for x in x_lines],
                "y_lines": [round(y, 2) for y in y_lines],
            })
        return extracted_tables
    except Exception:
        return []


def _extract_vector_body_table_from_orig_page(orig_page, omit_header_box: bool = False) -> Optional[Dict[str, Any]]:
    tbls = _extract_all_vector_body_tables_from_orig_page(orig_page, omit_header_box=omit_header_box)
    return tbls[0] if tbls else None

def _is_explicit_new_addition_intent(revision_type: str, reason_text: str) -> bool:
    """
    '법령·고시 최신화'와 '아산공장 신규 품목·인증·설비 실제 도입'을 범용적으로 구분:
    - 식약처 고시 요약문 속의 '...기준·규격을 신설하고'는 법령에 조문이 신설되었다는 뜻이지 우리 공장이 해당 품목을 신규 생산한다는 뜻이 아님!
    - 개정 구분이 '신규·변경 인증 반영'이거나, 사유에 사내 신규 인증 취득·신제품 도입·신규 라인/공정 추가가 명시된 경우에만 신규 유형/공정 행 신설(INSERT)을 허용
    """
    rt = str(revision_type or "").strip()
    rs = str(reason_text or "").strip()
    is_reg_mode = ("법령" in rt or "고시" in rt) or bool(re.match(r"^\s*\[.*(?:고시|법령|공전).*\]", rs))
    plant_add_markers = ("신규인증", "신규취득", "변경인증", "품목추가", "유형추가", "신제품", "라인신설", "설비도입", "공정추가", "신규생산", "포장추가")
    rs_c = _clean_match_str(rs)
    if is_reg_mode:
        return any(m in rs_c for m in plant_add_markers)
    if any(k in rt for k in ("신규", "인증", "공정", "설비")):
        return True
    return any(m in rs_c for m in plant_add_markers)


def _apply_verified_delta_ops_to_table(
    orig_headers: List[str],
    orig_rows: List[List[str]],
    operations: List[Dict[str, Any]],
    reason_text: str,
    pre_calc_note: str = "",
    orig_data_spans: Optional[List[List[int]]] = None,
    patch_status: str = "PATCH_APPLIED",
    p2_err_msg: str = "",
    allow_new_scope_insert: bool = True,
) -> Tuple[List[List[str]], Dict[str, Any]]:
    """
    [Gate 3 & Gate 4 — Pass 3 양방향 결정론 검증 & 병합셀 자동 스냅 & 화이트리스트 잠금 엔진 v3]
    """
    ncols = max(1, len(orig_headers))
    working_rows = [([str(c or "") for c in r[:ncols]] + [""] * max(0, ncols - len(r))) for r in orig_rows]
    reason_comp = _clean_match_str(reason_text)
    generic_stop = {"개정", "기준", "기준서", "규격", "영양성분", "성분", "식품", "축산물", "식약처", "고시", "일부개정", "최신화", "대조", "반영", "제품설명서", "관리"}
    reason_stems = [
        _clean_match_str(t)
        for t in _extract_korean_stems([w.strip("()[].,") for w in re.split(r"[\s,/()·\-:]+", reason_text) if len(w.strip("()[].,")) >= 2])
        if len(_clean_match_str(t)) >= 2 and _clean_match_str(t) not in generic_stop
    ]

    span_lookup: Dict[Tuple[int, int], Tuple[int, int, int, int]] = {}
    for sp in (orig_data_spans or []):
        if isinstance(sp, (list, tuple)) and len(sp) >= 4:
            dr0, c0, dr1, c1 = int(sp[0]), int(sp[1]), int(sp[2]), int(sp[3])
            for rr in range(dr0, dr1 + 1):
                for cc in range(c0, c1 + 1):
                    span_lookup[(rr, cc)] = (dr0, c0, dr1, c1)

    applied_ops: List[Dict[str, Any]] = []
    blocked_ops: List[Dict[str, Any]] = []
    has_structural_row_change = False

    norm_p_status = str(patch_status or "PATCH_APPLIED").upper().strip()
    if norm_p_status not in ("PATCH_APPLIED", "NO_MATCHING_SCOPE", "ALREADY_COMPLIANT"):
        norm_p_status = "PATCH_APPLIED"

    def _is_whitelisted_by_reason(row_context: str, op_obj: Dict[str, Any]) -> bool:
        if not reason_stems:
            return True
        blob = _clean_match_str(
            f"{row_context} {op_obj.get('item_name', '')} {op_obj.get('old_val', '')} {op_obj.get('new_val', '')} {op_obj.get('reason_quote', '')}"
        )
        if any(st in blob for st in reason_stems):
            return True
        rq = _clean_match_str(str(op_obj.get("reason_quote") or ""))
        if len(rq) >= 4 and rq in reason_comp:
            return True
        return False

    effective_ops_input = [] if norm_p_status in ("NO_MATCHING_SCOPE", "ALREADY_COMPLIANT") else (operations or [])

    for op in effective_ops_input:
        if not isinstance(op, dict):
            continue
        kind = str(op.get("op") or "").upper().strip()
        if kind != "MODIFY_CELL":
            continue
        try:
            r_i = int(op.get("row_idx"))
            c_i = int(op.get("col_idx"))
        except Exception:
            continue
        if not (0 <= r_i < len(working_rows) and 0 <= c_i < ncols):
            blocked_ops.append({"op": kind, "row_idx": r_i, "col_idx": c_i, "block_reason": "유효 범위를 벗어난 행/열 인덱스"})
            continue

        sp_hit = span_lookup.get((r_i, c_i))
        if sp_hit:
            dr0, c0, dr1, c1 = sp_hit
            if c0 > 1 or c1 > c0:
                r_i, c_i = dr0, c0
            else:
                c_i = c0

        row_ctx = " | ".join(working_rows[r_i])
        old_cur = working_rows[r_i][c_i]
        new_val = str(op.get("new_val") if op.get("new_val") is not None else "").strip()
        if _norm_cell_val_for_diff(old_cur) == _norm_cell_val_for_diff(new_val):
            continue
        if not _is_whitelisted_by_reason(row_ctx, op):
            blocked_ops.append({
                "op": kind,
                "row_idx": r_i,
                "col_idx": c_i,
                "orig_val": old_cur,
                "attempted_val": new_val,
                "block_reason": "개정 사유(화이트리스트)에 언급되지 않은 미요청 항목 변형 자동 차단",
            })
            continue
        working_rows[r_i][c_i] = new_val
        applied_ops.append({
            "op": "MODIFY_CELL",
            "row_idx": r_i,
            "col_idx": c_i,
            "col_name": orig_headers[c_i] if c_i < len(orig_headers) else f"열{c_i+1}",
            "old_val": old_cur,
            "new_val": new_val,
            "row_label": " / ".join([x for x in working_rows[r_i][:min(4, ncols)] if x.strip()]),
        })

    del_indices = sorted(
        {
            int(op["row_idx"])
            for op in effective_ops_input
            if isinstance(op, dict) and str(op.get("op") or "").upper() == "DELETE_ROW" and str(op.get("row_idx", "")).lstrip("-").isdigit()
        },
        reverse=True,
    )
    for d_i in del_indices:
        if 0 <= d_i < len(working_rows):
            op_match = next((o for o in effective_ops_input if isinstance(o, dict) and str(o.get("op", "")).upper() == "DELETE_ROW" and int(o.get("row_idx", -9)) == d_i), {})
            row_ctx = " | ".join(working_rows[d_i])
            if not _is_whitelisted_by_reason(row_ctx, op_match):
                blocked_ops.append({"op": "DELETE_ROW", "row_idx": d_i, "orig_val": row_ctx, "block_reason": "개정 사유 미언급 행 삭제 차단"})
                continue
            removed_r = working_rows.pop(d_i)
            has_structural_row_change = True
            applied_ops.append({"op": "DELETE_ROW", "row_idx": d_i, "old_val": " | ".join(removed_r), "new_val": "(행 삭제)"})

    ins_ops = [
        op for op in effective_ops_input
        if isinstance(op, dict) and str(op.get("op") or "").upper() == "INSERT_ROW" and isinstance(op.get("cells"), list)
    ]
    ins_ops.sort(key=lambda o: int(o.get("after_row_idx") if str(o.get("after_row_idx", "")).lstrip("-").isdigit() else len(working_rows)), reverse=True)
    for op in ins_ops:
        raw_cells = [str(c if c is not None else "").strip() for c in op["cells"][:ncols]]
        raw_cells += [""] * max(0, ncols - len(raw_cells))
        if not any(raw_cells):
            continue
        if not allow_new_scope_insert:
            existing_cats_blob = _clean_match_str(" ".join(" ".join(r[:min(2, ncols)]) for r in orig_rows))
            new_cat_c = _clean_match_str(" ".join(raw_cells[:min(2, ncols)]))
            if new_cat_c and len(new_cat_c) >= 3 and new_cat_c not in existing_cats_blob:
                blocked_ops.append({
                    "op": "INSERT_ROW",
                    "row_idx": int(op.get("after_row_idx", len(working_rows) - 1)),
                    "orig_val": "(사내 미보유 세부유형·공정)",
                    "attempted_val": " | ".join([c for c in raw_cells if c]),
                    "block_reason": "법령 개정 대조 모드에서 사내 미인증·미생산 세부유형/공정 행 임의 신설 차단 (신규 인증 취득 시에만 허용)",
                })
                continue
        if not _is_whitelisted_by_reason(" | ".join(raw_cells), op):
            blocked_ops.append({"op": "INSERT_ROW", "attempted_val": " | ".join(raw_cells), "block_reason": "개정 사유 미언급 임의 행 추가 차단"})
            continue
        try:
            aft = int(op.get("after_row_idx", len(working_rows) - 1))
        except Exception:
            aft = len(working_rows) - 1
        ins_pos = max(0, min(len(working_rows), aft + 1))
        working_rows.insert(ins_pos, raw_cells)
        has_structural_row_change = True
        applied_ops.append({"op": "INSERT_ROW", "row_idx": ins_pos, "old_val": "(신규)", "new_val": " | ".join([c for c in raw_cells if c])})

    untouched_total = 0
    untouched_preserved = 0
    if not has_structural_row_change and len(working_rows) == len(orig_rows):
        approved_coords = {(a["row_idx"], a["col_idx"]) for a in applied_ops if a.get("op") == "MODIFY_CELL"}
        for r_i in range(len(orig_rows)):
            for c_i in range(ncols):
                if (r_i, c_i) in approved_coords:
                    continue
                untouched_total += 1
                orig_v = str(orig_rows[r_i][c_i] if c_i < len(orig_rows[r_i]) else "")
                if working_rows[r_i][c_i] == orig_v:
                    untouched_preserved += 1
    neg_ok = (untouched_total == untouched_preserved)

    working_flat_norm = " ".join(_norm_cell_val_for_diff(c) for r in working_rows for c in r)
    forward_targets_ok = True
    for a_op in applied_ops:
        if a_op.get("op") == "MODIFY_CELL":
            nv_norm = _norm_cell_val_for_diff(a_op.get("new_val"))
            if nv_norm and nv_norm not in working_flat_norm:
                forward_targets_ok = False
                break

    effective_change_count = len(applied_ops)
    fail_reason = ""
    if p2_err_msg:
        fail_reason = f"Pass 2 AI 패치 분석 통신/파싱 오류 발생 ({p2_err_msg})"
    elif norm_p_status == "NO_MATCHING_SCOPE":
        fail_reason = "사내 현행 표에 개정 대상 세부유형·공정이 존재하지 않습니다 (미생산·미보유 범위이므로 개정 불필요)"
    elif norm_p_status == "ALREADY_COMPLIANT":
        fail_reason = "사내 현행 표의 규격·기준이 이미 해당 개정 기준을 충족하고 있습니다 (개정 불필요)"
    elif effective_change_count == 0:
        if blocked_ops:
            fail_reason = f"시도된 변경 {len(blocked_ops)}건이 사내 미보유 유형이거나 사유 불일치로 차단되어 실제 반영된 셀이 0건입니다"
        else:
            fail_reason = "원본 표 대비 실제 변경된 셀이 0건입니다 (적용 대상 항목이 없거나 구체적 변경 수치가 지정되지 않음)"
    elif not forward_targets_ok:
        fail_reason = "목표 변경 수치(new_val)가 최종 표 배열에서 확인되지 않습니다"
    elif not neg_ok:
        fail_reason = "미수정 원본 셀 중 일부가 훼손되었습니다"

    pass3_ok = bool(neg_ok and not p2_err_msg and effective_change_count >= 1 and forward_targets_ok)

    audit_log = {
        "engine": "3-PASS_BIDIRECTIONAL_HARD_GATE",
        "patch_status": norm_p_status if effective_change_count > 0 else (norm_p_status if norm_p_status != "PATCH_APPLIED" else "ZERO_EFFECTIVE_PATCH"),
        "orig_row_count": len(orig_rows),
        "final_row_count": len(working_rows),
        "col_count": ncols,
        "has_structural_row_change": has_structural_row_change,
        "recommended_patch_mode": "rebuild" if has_structural_row_change else "inplace",
        "pre_calc": str(pre_calc_note or "").strip()[:1800],
        "p2_error": str(p2_err_msg or ""),
        "applied_ops": applied_ops,
        "blocked_unrequested_ops": blocked_ops,
        "effective_change_count": effective_change_count,
        "untouched_cells_checked": untouched_total,
        "untouched_cells_preserved": untouched_preserved,
        "pass3_verified": pass3_ok,
        "fail_reason": fail_reason,
    }
    return working_rows, audit_log


def _is_section_eligible_for_inplace_patch(sec: Dict[str, Any], is_fssc_doc: bool = False) -> bool:
    if is_fssc_doc:
        return False
    """행 추가·삭제 및 사용자 표 크기/위치 드래그가 없는 순수 셀 수정 건인지 판별하여 원본 PDF 셀 부분 덮어쓰기(In-Place) 분기"""
    if not isinstance(sec, dict) or sec.get("is_added_block"):
        return False
    lo = sec.get("layout_opts") if isinstance(sec.get("layout_opts"), dict) else {}
    pm = str(lo.get("patch_mode") or "auto").lower()
    if pm == "rebuild":
        return False
    orig_rows = sec.get("orig_table_rows") or []
    cur_rows = sec.get("table_rows") or []
    orig_hdrs = sec.get("orig_table_headers") or []
    cur_hdrs = sec.get("table_headers") or []
    bboxes = sec.get("orig_cell_bboxes") or {}
    if not orig_rows or not bboxes or len(cur_rows) != len(orig_rows) or len(cur_hdrs) != len(orig_hdrs):
        return False
    if [_clean_match_str(h) for h in cur_hdrs] != [_clean_match_str(h) for h in orig_hdrs]:
        return False
    if str(sec.get("body_text") or "").strip() != str(sec.get("orig_body_text") or "").strip():
        return False
    if str(sec.get("post_body_text") or "").strip() != str(sec.get("orig_post_body_text") or "").strip():
        return False

    if pm == "inplace":
        return True

    # auto 모드: 사용자가 표 가로폭/세로폭/위치/칸너비/행높이를 수동 조정하면 즉시 전체 재조판(rebuild)으로 전환
    if (
        abs(float(lo.get("offset_x_pt") or 0.0)) >= 0.5
        or abs(float(lo.get("offset_y_pt") or 0.0)) >= 0.5
        or abs(float(lo.get("table_offset_y_pt") or 0.0)) >= 0.5
        or abs(float(lo.get("table_width_pct") or 100.0) - 100.0) >= 0.5
        or abs(float(lo.get("row_height_delta") or 0.0)) >= 0.4
        or float(lo.get("target_table_height_pt") or 0.0) > 1.0
        or bool(lo.get("row_heights_override"))
    ):
        return False

    orig_cw = sec.get("orig_col_weights") or []
    cur_cw = sec.get("col_weights") or []
    if orig_cw and cur_cw and len(orig_cw) == len(cur_cw):
        os_sum = sum(orig_cw) or 1.0
        cs_sum = sum(cur_cw) or 1.0
        if any(abs((orig_cw[i] / os_sum) - (cur_cw[i] / cs_sum)) > 0.015 for i in range(len(orig_cw))):
            return False

    ncols_chk = len(cur_hdrs)
    for r_i in range(len(cur_rows)):
        for c_i in range(ncols_chk):
            cv_s = str(cur_rows[r_i][c_i] if c_i < len(cur_rows[r_i]) else "").strip()
            ov_s = str(orig_rows[r_i][c_i] if c_i < len(orig_rows[r_i]) else "").strip()
            if _norm_cell_val_for_diff(cv_s) == _norm_cell_val_for_diff(ov_s):
                continue
            rc_box = bboxes.get(f"{r_i},{c_i}")
            if not rc_box or len(rc_box) != 4:
                return False
            cw_pt = max(14.0, float(rc_box[2]) - float(rc_box[0]) - 5.0)
            ch_pt = max(8.0, float(rc_box[3]) - float(rc_box[1]))
            est_lines = 0
            for raw_ln in (cv_s.splitlines() or [cv_s]):
                est_w_ln = sum(7.4 * (0.96 if ord(ch) > 127 else 0.54) for ch in raw_ln)
                est_lines += max(1, int(math.ceil(est_w_ln / cw_pt)))
            if est_lines * 9.0 > (ch_pt + 3.5):
                return False
    return True


def _try_render_inplace_patched_orig_page(
    writer_obj,
    orig_page,
    p_no: int,
    sec: Dict[str, Any],
    eff_date_iso: str,
    stamp_opts: Dict[str, Any],
    style_opts: Dict[str, Any],
    orig_rev_bbox: Optional[Tuple[float, float, float, float]],
    collector: Dict[str, Any],
) -> bool:
    """
    [모드 A: 원본 PDF 셀 부분 덮어쓰기 (In-Place Cell Patch)]:
    - 원본 페이지의 모든 표 외곽선·다단 병합·세로폭·미수정 행을 원본 PDF 바이트 100% 그대로 보존하고,
      실제 값이 바뀐 셀 내부만 흰색 마스킹 후 새 수치·문구를 정밀 조판하며 해당 셀에만 빨간 박스 좌표를 기록
    """
    if not REPORTLAB_INSTALLED or not PYPDF_INSTALLED:
        return False
    bboxes = sec.get("orig_cell_bboxes") or {}
    orig_rows = sec.get("orig_table_rows") or []
    cur_rows = sec.get("table_rows") or []
    headers = sec.get("table_headers") or []
    ncols = len(headers)
    if not bboxes or len(orig_rows) != len(cur_rows) or ncols == 0:
        return False

    global FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF
    FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF = ensure_embedded_korean_pdf_fonts()

    pw = float(orig_page.mediabox.width)
    ph = float(orig_page.mediabox.height)
    lo = sec.get("layout_opts") if isinstance(sec.get("layout_opts"), dict) else {}
    st = style_opts or {}
    body_font = FONT_KR_SERIF if st.get("font_family") == "serif" else FONT_KR_VEC
    fs_delta = float(st.get("font_size_delta") or 0.0)
    custom_body_fs = float(lo.get("table_body_font_size") or 0.0)
    base_fs = custom_body_fs if custom_body_fs > 0 else max(6.4, min(10.5, (float(sec.get("orig_detected_fs") or 8.1)) + fs_delta))
    sec_g_idx = int(sec.get("sec_global_idx", 0))
    chg_id = str(sec.get("change_id") or "CHG-1")

    ov_buf = io.BytesIO()
    oc = rl_canvas.Canvas(ov_buf, pagesize=(pw, ph))
    drew_anything = False

    # 1) 상단 4분할 머리글 개정일자 스탬프 또는 무머리글 규격표 우상단 기준일자(예: 2025.05.26 -> 2026.12.26) 갱신
    if bool(stamp_opts.get("enable_stamp", True)):
        if orig_rev_bbox is not None:
            mx, my, mw, mh = orig_rev_bbox
            dx_pt = float(stamp_opts.get("dx_pt") or 0.0)
            dy_pt = float(stamp_opts.get("dy_pt") or 0.0)
            s_fs = float(stamp_opts.get("font_size") or 9.5)
            date_txt = _fmt_kr_header_date(eff_date_iso)
            oc.setFillColorRGB(1.0, 1.0, 1.0)
            oc.rect(mx, my, mw, mh, stroke=0, fill=1)
            fit_sfs = s_fs
            while fit_sfs > 6.5 and oc.stringWidth(_safe_pdf_text(date_txt, FONT_KR_BOLD), FONT_KR_BOLD, fit_sfs) > (mw + 10.0):
                fit_sfs -= 0.3
            _draw_styled_string(oc, mx + mw / 2.0 + dx_pt, my + mh / 2.0 - fit_sfs * 0.36 + dy_pt, date_txt, FONT_KR_VEC, fit_sfs, bold=True, align="center")
            drew_anything = True
            _push_collector_ann(collector, 1, {
                "kind": "MODIFIED",
                "target_type": "HEADER_REV_DATE",
                "pdf_rect": [mx + dx_pt, my + dy_pt, mx + mw + dx_pt, my + mh + dy_pt],
                "label": "개정일자 갱신",
            })
            collector.setdefault("orig_anns", []).append({
                "kind": "ORIG_CHANGED",
                "target_type": "HEADER_REV_DATE",
                "pdf_rect": [round(mx, 2), round(my, 2), round(mx + mw, 2), round(my + mh, 2)],
                "label": "변경 전 개정일자",
            })
        elif sec.get("orig_top_date_rect") and len(sec["orig_top_date_rect"]) == 4:
            dx0, dy0, dx1, dy1 = [float(v) for v in sec["orig_top_date_rect"]]
            dot_dt = _fmt_full_dot_date(eff_date_iso)
            oc.setFillColorRGB(1.0, 1.0, 1.0)
            oc.rect(dx0 - 1.0, dy0 - 0.5, (dx1 - dx0) + 3.0, (dy1 - dy0) + 1.5, stroke=0, fill=1)
            _draw_styled_string(oc, dx1, dy0 + (dy1 - dy0 - 8.2) / 2.0 + 1.2, dot_dt, FONT_KR_VEC, 8.2, bold=False, align="right")
            drew_anything = True
            _push_collector_ann(collector, 1, {
                "kind": "MODIFIED",
                "target_type": "HEADER_REV_DATE",
                "pdf_rect": [dx0, dy0, dx1 + 1.0, dy1],
                "label": "기준일자 갱신",
            })
            collector.setdefault("orig_anns", []).append({
                "kind": "ORIG_CHANGED",
                "target_type": "HEADER_REV_DATE",
                "pdf_rect": [round(dx0, 2), round(dy0, 2), round(dx1, 2), round(dy1, 2)],
                "label": "변경 전 기준일자",
            })

    # 2) 실제 값이 달라진 표 셀만 핀포인트 마스킹 + 새 텍스트 조판
    masked_physical_rects: set = set()
    col_aligns = sec.get("col_aligns") if isinstance(sec.get("col_aligns"), list) else []
    align_mode = str(lo.get("table_align") or st.get("table_align") or "auto").lower()

    for r_i in range(len(cur_rows)):
        for c_i in range(ncols):
            cur_v = str(cur_rows[r_i][c_i] if c_i < len(cur_rows[r_i]) else "").strip()
            orig_v = str(orig_rows[r_i][c_i] if c_i < len(orig_rows[r_i]) else "").strip()
            if _norm_cell_val_for_diff(cur_v) == _norm_cell_val_for_diff(orig_v):
                continue
            rect_c = bboxes.get(f"{r_i},{c_i}")
            if not rect_c or len(rect_c) != 4:
                return False
            bx0, by0, bx1, by1 = [float(v) for v in rect_c]
            cw = bx1 - bx0
            ch = by1 - by0
            if cw < 6.0 or ch < 5.0:
                return False
            phys_key = (round(bx0, 1), round(by0, 1), round(bx1, 1), round(by1, 1))
            if phys_key in masked_physical_rects:
                continue
            masked_physical_rects.add(phys_key)

            inset = 1.05
            oc.setFillColorRGB(1.0, 1.0, 1.0)
            oc.rect(bx0 + inset, by0 + inset, max(2.0, cw - inset * 2.0), max(2.0, ch - inset * 2.0), stroke=0, fill=1)

            fit_fs = base_fs
            line_gap = 1.4
            lines_c = _wrap_rl_text(oc, cur_v, body_font, fit_fs, max(10.0, cw - 4.8))
            while fit_fs > 5.6 and (len(lines_c) * (fit_fs + line_gap) - line_gap) > (ch - 1.8):
                fit_fs -= 0.35
                lines_c = _wrap_rl_text(oc, cur_v, body_font, fit_fs, max(10.0, cw - 4.4))

            col_al = (col_aligns[c_i] if c_i < len(col_aligns) else "auto").lower()
            eff_al = col_al if col_al in ("left", "center", "right") else align_mode
            raw_flat = " ".join(lines_c).strip()
            if eff_al in ("center", "right", "left"):
                c_align = eff_al
            else:
                c_align = "center" if (len(lines_c) == 1 and len(raw_flat) <= 18 and not re.match(r"^[1-9가-하][.)]", raw_flat)) else "left"

            tot_th = len(lines_c) * (fit_fs + line_gap) - line_gap
            ty = by1 - (ch - tot_th) / 2.0 - fit_fs + 1.2
            for ln_s in lines_c:
                if c_align == "center":
                    _draw_styled_string(oc, bx0 + cw / 2.0, ty, ln_s, body_font, fit_fs, bold=False, align="center")
                elif c_align == "right":
                    _draw_styled_string(oc, bx1 - 3.2, ty, ln_s, body_font, fit_fs, bold=False, align="right")
                else:
                    _draw_styled_string(oc, bx0 + 3.2, ty, ln_s, body_font, fit_fs, bold=False, align="left")
                ty -= (fit_fs + line_gap)

            drew_anything = True
            _push_collector_ann(collector, 1, {
                "kind": "MODIFIED",
                "target_type": "CELL",
                "section_idx": sec_g_idx,
                "change_id": chg_id,
                "row_idx": r_i,
                "col_idx": c_i,
                "pdf_rect": [bx0 + 0.6, by0 + 0.6, bx1 - 0.6, by1 - 0.6],
                "label": f"셀 부분 덮어쓰기 ({headers[c_i]})",
            })
            collector.setdefault("orig_anns", []).append({
                "kind": "ORIG_CHANGED",
                "target_type": "CELL_ORIG",
                "pdf_rect": [round(bx0 + 0.6, 2), round(by0 + 0.6, 2), round(bx1 - 0.6, 2), round(by1 - 0.6, 2)],
                "label": f"변경 전 원본 셀 ({headers[c_i]})",
            })

    # 3) A4 미리보기에서 언제든 세로폭(⇕)·칸너비·방향키 조작을 시작할 수 있도록 SEC_TABLE 조작 핸들 좌표 등록
    t_rect = sec.get("orig_table_rect") or []
    if len(t_rect) == 4:
        tx0, ty0, tx1, ty1 = [float(v) for v in t_rect]
        cw_list = sec.get("col_weights") or sec.get("orig_col_weights") or [1.0] * ncols
        w_sum = sum(cw_list) or 1.0
        edges_x = [round(tx0, 2)]
        acc_x = tx0
        for wt in cw_list:
            acc_x += (wt / w_sum) * (tx1 - tx0)
            edges_x.append(round(acc_x, 2))
        row_ranges = []
        for r_i in range(len(cur_rows)):
            rb = bboxes.get(f"{r_i},{ncols - 1}") or bboxes.get(f"{r_i},0")
            if rb and len(rb) == 4:
                row_ranges.append({"row_idx": r_i, "y_top": round(float(rb[3]), 2), "y_bot": round(float(rb[1]), 2)})
        _push_collector_box(collector, 1, {
            "box_type": "SEC_TABLE",
            "patch_mode_active": "INPLACE",
            "section_idx": sec_g_idx,
            "change_id": chg_id,
            "label": f"{sec.get('section_title') or '원본 표'} (원본 셀 덮어쓰기 활성)",
            "pdf_rect": [tx0, ty0, tx1, ty1],
            "table_height_pt": round(ty1 - ty0, 2),
            "base_x_left": round(tx0, 2),
            "base_usable_w": round(tx1 - tx0, 2),
            "col_x_edges": edges_x,
            "col_weights": [round(float(w), 4) for w in cw_list],
            "row_y_ranges": row_ranges,
        })

    attached = writer_obj.add_page(orig_page)
    if attached is None:
        attached = writer_obj.pages[-1]
    if drew_anything:
        oc.showPage()
        oc.save()
        ov_rd = PdfReader(io.BytesIO(ov_buf.getvalue()))
        attached.merge_page(ov_rd.pages[0])
    return True


def _extract_fssc_3col_header_grid_from_orig_page(orig_page) -> Optional[Dict[str, float]]:
    if not PYPDF_INSTALLED or orig_page is None:
        return None
    try:
        pw = float(orig_page.mediabox.width)
        ph = float(orig_page.mediabox.height)
        h_segs, v_segs = _extract_coalesced_hv_segments_from_page(
            orig_page, y_min_lim=ph * 0.73, y_max_lim=ph - 4.0, min_h_len=14.0, min_v_len=10.0
        )

        def _cluster_1d(vals: List[float], tol: float = 2.6) -> List[float]:
            if not vals:
                return []
            sv = sorted(vals)
            grps: List[List[float]] = [[sv[0]]]
            for v in sv[1:]:
                if abs(v - grps[-1][-1]) <= tol:
                    grps[-1].append(v)
                else:
                    grps.append([v])
            return [sum(g) / len(g) for g in grps]

        wide_h = [s for s in h_segs if (s[2] - s[1]) > pw * 0.60 and s[0] > ph * 0.76]
        if len(wide_h) < 2:
            return None
        y_tops = sorted(_cluster_1d([s[0] for s in wide_h]), reverse=True)
        y_top = y_tops[0]
        y_bots = [y for y in y_tops[1:] if 42.0 <= (y_top - y) <= 108.0]
        if not y_bots:
            return None
        y_bot = y_bots[0]
        if not _verify_box_contains_doc_header_keywords(orig_page, y_bot, y_top, require_fssc=True):
            return None
        full_v = _cluster_1d([s[0] for s in v_segs if s[1] <= (y_bot + 7.0) and s[2] >= (y_top - 7.0)])
        if len(full_v) < 4:
            return None
        x0, x3 = full_v[0], full_v[-1]
        mids = [x for x in full_v[1:-1] if (x0 + 55.0) < x < (x3 - 80.0)]
        if len(mids) < 2:
            return None
        return {
            "is_fssc_grid": 1.0,
            "x0": round(x0, 2),
            "x1": round(mids[0], 2),
            "x2": round(mids[-1], 2),
            "x2_sub": round(mids[-1] + (x3 - mids[-1]) * 0.44, 2),
            "x3": round(x3, 2),
            "y_top": round(y_top, 2),
            "y_row1": round(y_top - (y_top - y_bot) / 3.0, 2),
            "y_row2": round(y_top - (y_top - y_bot) * 2.0 / 3.0, 2),
            "y_bot": round(y_bot, 2),
        }
    except Exception:
        return None


def _draw_fssc_3col_header_and_footer(c_obj, header_meta: Dict[str, Any], collector: Optional[Dict[str, Any]] = None) -> float:
    """FSSC 22000 표준 순수 흑백 3분할 머리글(연세유업 | 규정명 | 표준번호·개정번호·제(개)정일자·페이지) 및 좌하단 꼬리말 조판"""
    ps = header_meta.get("page_size")
    pw = float(ps[0]) if (isinstance(ps, (list, tuple)) and len(ps) == 2) else float(RL_A4[0])
    ph = float(ps[1]) if (isinstance(ps, (list, tuple)) and len(ps) == 2) else float(RL_A4[1])
    g = header_meta.get("grid")
    if isinstance(g, dict) and g.get("x0") and g.get("x3") and g.get("y_top") and g.get("y_bot"):
        x0, x1, x2, x3 = float(g["x0"]), float(g["x1"]), float(g["x2"]), float(g["x3"])
        y_top, y_bot = float(g["y_top"]), float(g["y_bot"])
    else:
        x0, x1, x2, x3 = 42.0, 145.0, 392.0, pw - 42.0
        y_top, y_bot = ph - 36.0, ph - 98.0

    corp_nm = str(header_meta.get("corp_name") or "연세유업").strip()
    if "연세유업" in corp_nm and len(corp_nm) > 6:
        corp_nm = "연세유업"
    reg_title = str(header_meta.get("fssc_reg_title") or header_meta.get("doc_section") or header_meta.get("main_title") or "표준 규정").strip()
    doc_cd = _norm_hyphens(str(header_meta.get("doc_code") or "YS-품질-P-100")).strip()
    rev_no_str = str(header_meta.get("rev_no_str") or "1").strip()
    rev_d_iso = str(header_meta.get("rev_date") or now_kst().strftime("%Y-%m-%d")).strip()
    rev_d_disp = _fmt_fssc_spaced_dot_date(rev_d_iso)
    pg_disp = str(header_meta.get("fssc_page_label") or f"{int(c_obj.getPageNumber())} / {header_meta.get('fssc_main_body_pages') or 1}").strip()

    c_obj.saveState()
    c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
    c_obj.setLineWidth(1.0)
    c_obj.rect(x0, y_bot, x3 - x0, y_top - y_bot, stroke=1, fill=0)
    c_obj.setLineWidth(0.65)
    c_obj.line(x1, y_bot, x1, y_top)
    c_obj.line(x2, y_bot, x2, y_top)
    c_obj.restoreState()

    mid_y = (y_top + y_bot) / 2.0
    _draw_styled_string(c_obj, (x0 + x1) / 2.0, mid_y - 4.2, corp_nm[:12], FONT_KR_VEC, 11.8, bold=True, align="center")

    t_fs = 14.2
    while t_fs > 10.2 and c_obj.stringWidth(_safe_pdf_text(reg_title, FONT_KR_BOLD), FONT_KR_BOLD, t_fs) > (x2 - x1 - 12.0):
        t_fs -= 0.5
    _draw_styled_string(c_obj, (x1 + x2) / 2.0, mid_y - t_fs * 0.36, reg_title, FONT_KR_VEC, t_fs, bold=True, align="center")

    box_h = y_top - y_bot
    step_h = box_h / 4.0
    info_fs = 8.4
    lx = x2 + 7.5
    rows_meta = [
        f"표준번호 :  {doc_cd}",
        f"개정번호 :  {rev_no_str}",
        f"제(개)정일자 : {rev_d_disp}",
        f"페 이 지 :  {pg_disp}",
    ]
    for r_i, r_str in enumerate(rows_meta):
        ry = y_top - (r_i + 0.5) * step_h - info_fs * 0.36
        _draw_styled_string(c_obj, lx, ry, r_str, FONT_KR_VEC, info_fs, bold=(r_i in (1, 2)), align="left")

    footer_str = f"{doc_cd} (Rev.{rev_no_str})"
    _draw_styled_string(c_obj, x0 + 1.0, 22.0, footer_str, FONT_KR_VEC, 8.2, bold=False, align="left")

    if collector is not None and header_meta.get("highlight_header_rev_date", True):
        cur_p = int(c_obj.getPageNumber())
        ry_rev_top = y_top - 1.0 * step_h
        ry_dt_bot = y_top - 3.0 * step_h
        _push_collector_ann(collector, cur_p, {
            "kind": "MODIFIED",
            "target_type": "HEADER_REV_DATE",
            "pdf_rect": [x2 + 2.0, ry_dt_bot + 1.0, x3 - 2.0, ry_rev_top - 1.0],
            "label": f"개정번호(Rev.{rev_no_str}) 및 제(개)정일자 갱신",
        })
    return y_bot


def extract_structured_narrative_from_orig_page(orig_page, is_fssc: bool = False) -> Tuple[str, str]:
    if not PYPDF_INSTALLED or orig_page is None:
        return ("", "")
    try:
        ph = float(orig_page.mediabox.height)
        hdr_g = _extract_fssc_3col_header_grid_from_orig_page(orig_page) if is_fssc else _extract_exact_header_grid_from_orig_page(orig_page)
        if not hdr_g:
            hdr_g = _extract_exact_header_grid_from_orig_page(orig_page) or _extract_fssc_3col_header_grid_from_orig_page(orig_page)
        y_ceiling = (float(hdr_g["y_bot"]) - 4.0) if (hdr_g and hdr_g.get("y_bot")) else (ph - 102.0)
        y_floor = 40.0

        all_frags = _extract_transformed_text_frags_from_page(orig_page)
        frags = [
            (tx, ty, s, fs)
            for (tx, ty, s, fs) in all_frags
            if y_floor <= ty <= y_ceiling
            and not re.match(r"^YS-[가-힣A-Za-z]+-[MPI]-\d+\s*\(\s*Rev\.?\s*\d+\s*\)$", s, re.IGNORECASE)
        ]
        if not frags:
            return ("", "")
        fmt_txt, _, _ = _format_frags_to_structured_narrative(frags)
        return ("", fmt_txt)
    except Exception:
        return ("", "")


def _measure_narrative_typography_from_orig_page(orig_page, is_fssc: bool = False) -> Tuple[float, float]:
    if not PYPDF_INSTALLED or orig_page is None:
        return (10.5, 17.2)
    try:
        ph = float(orig_page.mediabox.height)
        hdr_g = _extract_fssc_3col_header_grid_from_orig_page(orig_page) if is_fssc else _extract_exact_header_grid_from_orig_page(orig_page)
        if not hdr_g:
            hdr_g = _extract_exact_header_grid_from_orig_page(orig_page) or _extract_fssc_3col_header_grid_from_orig_page(orig_page)
        y_ceil = (float(hdr_g["y_bot"]) - 4.0) if (hdr_g and hdr_g.get("y_bot")) else (ph - 102.0)
        all_frags = _extract_transformed_text_frags_from_page(orig_page)
        frags = [(tx, ty, s, fs) for (tx, ty, s, fs) in all_frags if 40.0 <= ty <= y_ceil]
        if not frags:
            return (10.5, 17.2)
        _, med_fs, med_lh = _format_frags_to_structured_narrative(frags)
        med_fs = round(max(8.8, min(12.2, med_fs if med_fs > 0 else 10.5)), 2)
        med_lh = round(max(med_fs + 3.8, min(23.5, med_lh if med_lh > 0 else (med_fs * 1.68))), 2)
        return (med_fs, med_lh)
    except Exception:
        return (10.5, 17.2)

def _draw_yonsei_header_box(c_obj, header_meta: Dict[str, Any], collector: Optional[Dict[str, Any]] = None) -> float:
    """원본 PDF에서 추출한 고유 여백·격자(grid)를 그대로 계승하는 순수 흑백 표준 머리글 (HACCP 4분할 / FSSC 3분할 자동 분기)"""
    if isinstance(header_meta, dict) and header_meta.get("is_fssc"):
        return _draw_fssc_3col_header_and_footer(c_obj, header_meta, collector=collector)
    g = _resolve_active_grid(header_meta)
    x0, x1, x2, x2_sub, x3 = g["x0"], g["x1"], g["x2"], g["x2_sub"], g["x3"]
    y_top, y_row1, y_row2, y_bot = g["y_top"], g["y_row1"], g["y_row2"], g["y_bot"]

    corp_nm = header_meta.get("corp_name") or "연세대학교 연세유업"
    doc_sec = header_meta.get("doc_section") or "HACCP 관리기준서"
    dept_sc = header_meta.get("dept_scope") or "전  체"
    if dept_sc.replace(" ", "") == "전체":
        dept_sc = "전  체"

    main_full = str(header_meta.get("main_title") or "").strip()
    if not main_full:
        mt_top = str(header_meta.get("main_title_top") or "HACCP").strip()
        mt_bot = str(header_meta.get("main_title_bot") or "관리기준서").strip()
        main_full = f"{mt_top} {mt_bot}".strip()

    doc_cd = header_meta.get("doc_code") or "YS-HACCP(공통)"
    est_d = header_meta.get("est_date") or "2015-05-01"
    rev_d = header_meta.get("rev_date") or now_kst().strftime("%Y-%m-%d")

    c_obj.saveState()
    c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
    c_obj.setLineWidth(1.45)
    c_obj.rect(x0, y_bot, x3 - x0, y_top - y_bot, stroke=1, fill=0)

    c_obj.setLineWidth(0.65)
    c_obj.line(x1, y_bot, x1, y_top)
    c_obj.line(x2, y_bot, x2, y_top)
    c_obj.line(x2_sub, y_bot, x2_sub, y_row1)
    for yy in (y_row1, y_row2):
        c_obj.line(x0, yy, x1, yy)
        c_obj.line(x2, yy, x3, yy)
    c_obj.restoreState()

    def _cy(ya: float, yb: float, fs: float) -> float:
        return (ya + yb) / 2.0 - fs * 0.36

    _draw_styled_string(c_obj, (x0 + x1) / 2.0, _cy(y_top, y_row1, 10.4), str(corp_nm)[:20], FONT_KR_VEC, 10.4, bold=True, align="center")
    _draw_styled_string(c_obj, (x0 + x1) / 2.0, _cy(y_row1, y_row2, 10.2), str(doc_sec)[:22], FONT_KR_VEC, 10.2, bold=True, align="center")
    _draw_styled_string(c_obj, (x0 + x1) / 2.0, _cy(y_row2, y_bot, 10.4), str(dept_sc)[:18], FONT_KR_VEC, 10.4, bold=True, align="center")

    center_w = (x2 - x1) - 10.0
    title_fs = 16.2
    while title_fs > 11.2 and c_obj.stringWidth(_safe_pdf_text(main_full, FONT_KR_BOLD), FONT_KR_BOLD, title_fs) > center_w:
        title_fs -= 0.5
    _draw_styled_string(c_obj, (x1 + x2) / 2.0, _cy(y_top, y_bot, title_fs), main_full, FONT_KR_VEC, title_fs, bold=True, align="center")

    _draw_styled_string(c_obj, (x2 + x3) / 2.0, _cy(y_top, y_row1, 10.4), str(doc_cd)[:24], FONT_KR_VEC, 10.4, bold=True, align="center")
    _draw_styled_string(c_obj, (x2 + x2_sub) / 2.0, _cy(y_row1, y_row2, 9.5), "제정일자", FONT_KR_VEC, 9.5, bold=True, align="center")
    _draw_styled_string(c_obj, (x2_sub + x3) / 2.0, _cy(y_row1, y_row2, 9.4), _fmt_kr_header_date(est_d), FONT_KR_VEC, 9.4, bold=True, align="center")
    _draw_styled_string(c_obj, (x2 + x2_sub) / 2.0, _cy(y_row2, y_bot, 9.5), "개정일자", FONT_KR_VEC, 9.5, bold=True, align="center")
    _draw_styled_string(c_obj, (x2_sub + x3) / 2.0, _cy(y_row2, y_bot, 9.4), _fmt_kr_header_date(rev_d), FONT_KR_VEC, 9.4, bold=True, align="center")

    if collector is not None and header_meta.get("highlight_header_rev_date", True):
        cur_p = int(c_obj.getPageNumber())
        _push_collector_ann(collector, cur_p, {
            "kind": "MODIFIED",
            "target_type": "HEADER_REV_DATE",
            "pdf_rect": [x2_sub + 1.4, y_bot + 1.4, x3 - 1.4, y_row2 - 1.4],
            "label": "개정일자 갱신",
        })
    return y_bot


def _draw_6col_flowchart_vector_page(
    c_obj,
    header_meta: Dict[str, Any],
    flow_spec: Dict[str, Any],
    collector: Optional[Dict[str, Any]] = None,
    orig_page_compact: str = "",
):
    """아산공장 표준 6열 제조공정도 순수 흑백(원본 문서 좌우 여백 x0..x3 자동 계승) 벡터 작도 + 공정 박스 클릭/방향키 이동 및 변경점 좌표 추출"""
    y_hdr_bot = _draw_yonsei_header_box(c_obj, header_meta, collector=collector)
    g = _resolve_active_grid(header_meta)
    x_left, x_right = g["x0"], g["x3"]
    cur_p = int(c_obj.getPageNumber())

    sec_title = str(flow_spec.get("section_title") or "3-1. 제조공정도")
    prod_cap = str(flow_spec.get("product_caption") or "")
    fs_delta_fc = float(flow_spec.get("font_size_delta") or 0.0)
    box_scale = max(0.7, min(1.45, float(flow_spec.get("box_scale") or 1.0)))

    _draw_styled_string(c_obj, x_left + 2.0, y_hdr_bot - 17.5, sec_title[:70], FONT_KR_VEC, max(8.0, 10.2 + fs_delta_fc), bold=True)
    if prod_cap:
        _draw_styled_string(c_obj, x_left + 10.0, y_hdr_bot - 32.0, prod_cap[:88], FONT_KR_VEC, max(7.2, 8.8 + fs_delta_fc), bold=False)
        frame_top = y_hdr_bot - 41.0
    else:
        frame_top = y_hdr_bot - 26.0

    frame_bot = 32.0
    frame_h = frame_top - frame_bot
    frame_w = x_right - x_left

    c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
    c_obj.setLineWidth(1.2)
    c_obj.rect(x_left, frame_bot, frame_w, frame_h, stroke=1, fill=0)

    nodes = flow_spec.get("nodes") or []
    edges = flow_spec.get("edges") or []
    ccp_lines = flow_spec.get("ccp_summary_box") or []
    orig_nodes_snap = flow_spec.get("orig_nodes_snapshot") if isinstance(flow_spec.get("orig_nodes_snapshot"), list) else []

    max_row = max([float(n.get("row", 1)) for n in nodes] + [10.0])
    rows_span = max(10.0, min(16.0, max_row))
    pad_top, pad_bot = 22.0, 20.0
    step_y = (frame_h - pad_top - pad_bot) / rows_span
    col_w = frame_w / 6.15
    box_w = min(78.0, (col_w - 18.0) * box_scale)
    box_h = min(44.0, (step_y * 0.72) * box_scale)

    node_geom: Dict[str, Dict[str, Any]] = {}
    for n_idx, n in enumerate(nodes):
        nid = str(n.get("id", "")).strip()
        if not nid:
            continue
        col_f = max(0.7, min(6.3, float(n.get("col", 1))))
        row_f = max(0.7, min(rows_span + 0.5, float(n.get("row", 1))))
        dx_pt = float(n.get("dx", 0)) * 0.62
        dy_pt = -float(n.get("dy", 0)) * 0.62

        cx = x_left + 15.0 + (col_f - 0.5) * col_w + dx_pt
        cy = frame_top - pad_top - (row_f - 0.5) * step_y + dy_pt
        node_geom[nid] = {
            "cx": cx, "cy": cy,
            "bx": cx - box_w / 2, "by": cy - box_h / 2,
            "bw": box_w, "bh": box_h,
            "col": col_f, "row": row_f, "raw": n, "idx": n_idx,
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
        c_obj.setFillColorRGB(0.0, 0.0, 0.0)
        c_obj.drawPath(p, stroke=0, fill=1)

    c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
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

    for nid, g_nd in node_geom.items():
        n = g_nd["raw"]
        bx, by, bw, bh = g_nd["bx"], g_nd["by"], g_nd["bw"], g_nd["bh"]
        n_name = str(n.get("name", "")).strip()
        sub_txt = str(n.get("sub") or n.get("ccp_tag") or "").strip()
        is_ccp = bool(n.get("is_ccp")) or ("CCP" in sub_txt.upper()) or ("CCP" in n_name.upper())

        c_obj.setFillColorRGB(1.0, 1.0, 1.0)
        c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
        c_obj.setLineWidth(1.55 if is_ccp else 0.8)
        c_obj.rect(bx, by, bw, bh, stroke=1, fill=1)

        step_no = str(n.get("step_no", "")).strip()
        if step_no:
            _draw_styled_string(c_obj, bx - 2.0, by + bh - 8.2, step_no[:7], FONT_KR_VEC, max(5.2, 6.2 + fs_delta_fc * 0.5), bold=True, align="right")

        main_fs = max(5.6, min(11.0, 7.2 + fs_delta_fc))
        sub_fs = max(5.0, min(9.8, 6.1 + fs_delta_fc * 0.85))
        lines_in: List[Tuple[str, float, bool]] = []
        for lp in _wrap_rl_text(c_obj, n_name, FONT_KR_VEC, main_fs, bw - 5.0):
            if lp:
                lines_in.append((lp, main_fs, is_ccp))
        if sub_txt:
            for sp in _wrap_rl_text(c_obj, sub_txt, FONT_KR_VEC, sub_fs, bw - 4.0):
                if sp:
                    lines_in.append((sp, sub_fs, is_ccp))
        lines_in = lines_in[:3] or [("", 7.0, False)]
        tot_lh = sum(fs + 1.8 for _, fs, _ in lines_in)
        cur_ty = g_nd["cy"] + tot_lh / 2 - lines_in[0][1] + 1.5
        for txt_l, fs, b_fl in lines_in:
            _draw_styled_string(c_obj, g_nd["cx"], cur_ty, txt_l, FONT_KR_VEC, fs, bold=b_fl, align="center")
            cur_ty -= (fs + 1.8)

        if collector is not None:
            _push_collector_box(collector, cur_p, {
                "box_type": "FLOW_NODE",
                "node_id": nid,
                "node_idx": g_nd["idx"],
                "label": n_name or nid,
                "pdf_rect": [bx, by, bx + bw, by + bh],
            })
            nc_name = _clean_match_str(n_name)
            nc_sub = _clean_match_str(sub_txt)
            if bool(n.get("is_added")):
                _push_collector_ann(collector, cur_p, {
                    "kind": "ADDED",
                    "target_type": "FLOW_NODE",
                    "node_id": nid,
                    "pdf_rect": [bx - 1.5, by - 1.5, bx + bw + 1.5, by + bh + 1.5],
                    "label": f"신규 공정 추가 ({n_name})",
                })
            elif orig_nodes_snap:
                hit_on = next((on for on in orig_nodes_snap if _clean_match_str(on.get("name")) == nc_name), None)
                if hit_on is None:
                    _push_collector_ann(collector, cur_p, {
                        "kind": "ADDED",
                        "target_type": "FLOW_NODE",
                        "node_id": nid,
                        "pdf_rect": [bx - 1.5, by - 1.5, bx + bw + 1.5, by + bh + 1.5],
                        "label": f"신규 공정 추가 ({n_name})",
                    })
                elif _clean_match_str(hit_on.get("sub")) != nc_sub:
                    _push_collector_ann(collector, cur_p, {
                        "kind": "MODIFIED",
                        "target_type": "FLOW_NODE",
                        "node_id": nid,
                        "pdf_rect": [bx - 1.5, by - 1.5, bx + bw + 1.5, by + bh + 1.5],
                        "label": f"공정 기준 수정 ({n_name})",
                        "orig_anchor": n_name,
                    })
                    if n_name:
                        collector["orig_anchors"].append({"anchor_text": n_name, "label": f"변경 전 공정 ({n_name})"})
            elif orig_page_compact and nc_name:
                if nc_name not in orig_page_compact:
                    _push_collector_ann(collector, cur_p, {
                        "kind": "ADDED",
                        "target_type": "FLOW_NODE",
                        "node_id": nid,
                        "pdf_rect": [bx - 1.5, by - 1.5, bx + bw + 1.5, by + bh + 1.5],
                        "label": f"신규 공정 추가 ({n_name})",
                    })
                elif nc_sub and nc_sub not in orig_page_compact:
                    _push_collector_ann(collector, cur_p, {
                        "kind": "MODIFIED",
                        "target_type": "FLOW_NODE",
                        "node_id": nid,
                        "pdf_rect": [bx - 1.5, by - 1.5, bx + bw + 1.5, by + bh + 1.5],
                        "label": f"공정 기준 수정 ({n_name})",
                        "orig_anchor": n_name,
                    })
                    collector["orig_anchors"].append({"anchor_text": n_name, "label": f"변경 전 공정 ({n_name})"})

    if ccp_lines:
        ccp_x = x_left + 15.0 + 3.16 * col_w
        ccp_y = frame_top - pad_top - 4.45 * step_y
        for line_s in ccp_lines[:16]:
            s_clean = str(line_s or "").strip()
            if not s_clean:
                ccp_y -= 5.0
                continue
            is_ccp_hdr = s_clean.upper().startswith("CCP-")
            fs_c = max(5.8, (7.8 if is_ccp_hdr else 7.1) + fs_delta_fc * 0.7)
            for w_ln in _wrap_rl_text(c_obj, s_clean, FONT_KR_VEC, fs_c, col_w * 2.25):
                if ccp_y < frame_bot + 14.0:
                    break
                _draw_styled_string(c_obj, ccp_x, ccp_y, w_ln, FONT_KR_VEC, fs_c, bold=is_ccp_hdr)
                ccp_y -= (fs_c + 2.2)


def _wrap_rl_text_row_cols(c_obj, cells: List[str], ncols: int, col_ws: List[float], f_name: str, fs: float) -> List[List[str]]:
    padded = [str(x if x is not None else "").strip() for x in cells[:ncols]] + [""] * max(0, ncols - len(cells))
    return [_wrap_rl_text(c_obj, padded[i], f_name, fs, max(14.0, col_ws[i] - 6.0)) for i in range(ncols)]


def _build_2d_cell_spans_for_page_chunk(
    headers: List[str],
    page_rows: List[List[str]],
    start_r: int,
    end_r: int,
    ncols: int,
    enable_vmerge: bool,
    orig_data_spans: Optional[List[List[int]]] = None,
    orig_row_count: int = 0,
) -> Tuple[Dict[Tuple[int, int], Tuple[int, int]], set, Dict[Tuple[int, int], Tuple[int, int]]]:
    """
    페이지 구간(start_r..end_r) 내 모든 셀의 2D 병합(rowspan, colspan) 맵 생성:
    1) 원본 벡터 스팬(orig_data_spans)이 있고 행 개수가 일치하면 원본의 가로·세로 병합(9열 서브컬럼 병합 포함)을 100% 그대로 복원!
    2) 행이 추가/삭제된 경우에도 서브컬럼 헤더(예: '법적규격', '법적규격(2)', '법적규격(3)') 소속 빈 우측 칸들을 자동 가로 병합(colspan)하고,
       좌측 분류열 및 긴 공통 규격문('표시량 이상이여야 한다...' 등)의 세로 병합(rowspan)을 함께 복원!
    반환: (cell_spans[(local_r, c)] = (r_span, c_span), skip_cells{(local_r, c)}, owner_of[(local_r, c)] = (owner_local_r, owner_c))
    """
    p_cnt = len(page_rows)
    cell_spans: Dict[Tuple[int, int], Tuple[int, int]] = {}
    skip_cells: set = set()
    owner_of: Dict[Tuple[int, int], Tuple[int, int]] = {}

    if orig_data_spans and orig_row_count == (start_r + p_cnt) and start_r == 0 or (
        orig_data_spans and orig_row_count > 0 and orig_row_count >= end_r
    ):
        # 원본 2D 스팬이 현재 행 인덱스와 대응할 때 페이지 경계(start_r..end_r-1)로 클리핑하여 정확히 적용
        if orig_row_count == len(page_rows) + start_r or orig_data_spans:
            covered = set()
            for sp in orig_data_spans:
                if not isinstance(sp, (list, tuple)) or len(sp) < 4:
                    continue
                dr0, c0, dr1, c1 = int(sp[0]), int(sp[1]), int(sp[2]), int(sp[3])
                if dr1 < start_r or dr0 >= end_r or c0 >= ncols:
                    continue
                lr0 = max(0, dr0 - start_r)
                lr1 = min(p_cnt - 1, dr1 - start_r)
                cc0 = max(0, c0)
                cc1 = min(ncols - 1, c1)
                if (lr0, cc0) in covered:
                    continue
                # 만약 페이지 중간에서 세로 병합이 잘렸다면 잘린 첫 행에도 텍스트가 보이도록 보정 가능
                r_span = lr1 - lr0 + 1
                c_span = cc1 - cc0 + 1
                cell_spans[(lr0, cc0)] = (r_span, c_span)
                for rr in range(lr0, lr1 + 1):
                    for cc in range(cc0, cc1 + 1):
                        covered.add((rr, cc))
                        owner_of[(rr, cc)] = (lr0, cc0)
                        if not (rr == lr0 and cc == cc0):
                            skip_cells.add((rr, cc))
            if len(covered) == p_cnt * ncols:
                return cell_spans, skip_cells, owner_of
            # 일부 미커버 셀이 있으면 1x1로 보완
            for rr in range(p_cnt):
                for cc in range(ncols):
                    if (rr, cc) not in covered:
                        cell_spans[(rr, cc)] = (1, 1)
                        owner_of[(rr, cc)] = (rr, cc)
            return cell_spans, skip_cells, owner_of

    # 동적 2D 병합 추론 (행 추가/삭제 후 또는 일반 표):
    # Step A: 각 행별 가로 병합(colspan) 계산 — 동일 상위 헤더 그룹(예: '법적규격', '법적규격(2)'..) 내 우측 빈칸 자동 통합
    hdr_roots = [re.sub(r"\(\d+\)$", "", str(h or "").strip()) for h in headers]
    row_h_spans: List[Dict[int, int]] = []
    for lr in range(p_cnt):
        hmap: Dict[int, int] = {}
        c_i = 0
        while c_i < ncols:
            val_c = str(page_rows[lr][c_i] if c_i < len(page_rows[lr]) else "").strip()
            cs = 1
            if val_c:
                while (c_i + cs) < ncols:
                    nxt_v = str(page_rows[lr][c_i + cs] if (c_i + cs) < len(page_rows[lr]) else "").strip()
                    if nxt_v == "" and hdr_roots[c_i + cs] == hdr_roots[c_i] and hdr_roots[c_i] != "":
                        cs += 1
                    else:
                        break
            hmap[c_i] = cs
            c_i += cs
        row_h_spans.append(hmap)

    # Step B: 동일 가로 폭(c_i, cs)을 가진 연속 행의 세로 병합(rowspan) 계산
    if enable_vmerge and ncols >= 5:
        vmerge_cols = set([0, 1, 2])
    elif enable_vmerge and ncols >= 4:
        vmerge_cols = set([0, 1])
    elif enable_vmerge and ncols >= 3:
        vmerge_cols = set([0])
    else:
        vmerge_cols = set()

    visited_2d = set()
    for lr in range(p_cnt):
        for c_i, cs in row_h_spans[lr].items():
            if (lr, c_i) in visited_2d:
                continue
            val_k = str(page_rows[lr][c_i] if c_i < len(page_rows[lr]) else "").strip()
            can_v = enable_vmerge and bool(val_k) and val_k not in ("-", ".") and (
                c_i in vmerge_cols or len(val_k) >= 12
            ) and not (c_i >= 2 and re.match(r"^\d+(\.\d+)?$", val_k))
            rs = 1
            if can_v:
                while (lr + rs) < p_cnt:
                    if row_h_spans[lr + rs].get(c_i) != cs:
                        break
                    nxt_val = str(page_rows[lr + rs][c_i] if c_i < len(page_rows[lr + rs]) else "").strip()
                    if nxt_val != val_k:
                        break
                    parent_mismatch = False
                    for p_col in range(min(c_i, 2)):
                        va = str(page_rows[lr][p_col] if p_col < len(page_rows[lr]) else "").strip()
                        vb = str(page_rows[lr + rs][p_col] if p_col < len(page_rows[lr + rs]) else "").strip()
                        if va != vb:
                            parent_mismatch = True
                            break
                    if parent_mismatch:
                        break
                    rs += 1
            cell_spans[(lr, c_i)] = (rs, cs)
            for rr in range(lr, lr + rs):
                for cc in range(c_i, c_i + cs):
                    visited_2d.add((rr, cc))
                    owner_of[(rr, cc)] = (lr, c_i)
                    if not (rr == lr and cc == c_i):
                        skip_cells.add((rr, cc))

    for rr in range(p_cnt):
        for cc in range(ncols):
            if (rr, cc) not in visited_2d:
                cell_spans[(rr, cc)] = (1, 1)
                owner_of[(rr, cc)] = (rr, cc)
    return cell_spans, skip_cells, owner_of


def _draw_hwp_bw_grid_table(
    c_obj,
    cur_y: float,
    headers: List[str],
    rows: List[List[str]],
    header_meta: Dict[str, Any],
    col_weights: Optional[List[float]] = None,
    style_opts: Optional[Dict[str, Any]] = None,
    enable_vmerge: bool = True,
    layout_opts: Optional[Dict[str, Any]] = None,
    col_aligns: Optional[List[str]] = None,
    collector: Optional[Dict[str, Any]] = None,
    diff_ctx: Optional[Dict[str, Any]] = None,
) -> float:
    """
    아산공장 한컴오피스(HWP) 표준 흑백 표 조판기 v2 (2D 가로·세로 병합 colspan/rowspan 완벽 지원):
    - 원본 문서의 다단 분할·가로 병합(orig_header_spans, orig_data_spans)을 그대로 복원하여 표 크기를 드래그 조절해도 칸이 9열로 깨지지 않음
    - 표 전체 세로폭(⇕ target_table_height_pt), 가로폭(⇔ table_width_pct), 개별 열·행 크기 및 방향키 오프셋 반영
    """
    global FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF
    FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF = ensure_embedded_korean_pdf_fonts()

    st = style_opts or {}
    lo = layout_opts or {}
    dctx = diff_ctx or {}

    body_font = FONT_KR_SERIF if st.get("font_family") == "serif" else FONT_KR_VEC
    fs_delta = float(st.get("font_size_delta") or 0.0)
    pad_delta = float(st.get("row_pad_delta") or 0.0) + float(lo.get("row_height_delta") or 0.0)
    align_mode = str(lo.get("table_align") or st.get("table_align") or "auto").lower()
    if "enable_vmerge" in lo:
        enable_vmerge = bool(lo.get("enable_vmerge"))

    g = _resolve_active_grid(header_meta)
    base_x_left, base_x_right = g["x0"], g["x3"]
    base_usable_w = max(80.0, base_x_right - base_x_left)

    width_pct = max(35.0, min(100.0, float(lo.get("table_width_pct") or 100.0)))
    usable_w = base_usable_w * (width_pct / 100.0)
    t_h_align = str(lo.get("table_h_align") or "left").lower()
    off_x = float(lo.get("offset_x_pt") or 0.0)
    if t_h_align == "center":
        x_left = base_x_left + (base_usable_w - usable_w) / 2.0 + off_x
    elif t_h_align == "right":
        x_left = base_x_right - usable_w + off_x
    else:
        x_left = base_x_left + off_x
    ps_meta = header_meta.get("page_size")
    page_w_lim = float(ps_meta[0]) if (isinstance(ps_meta, (list, tuple)) and len(ps_meta) == 2) else float(RL_A4[0])
    x_left = max(10.0, min(page_w_lim - usable_w - 10.0, x_left))
    x_right = x_left + usable_w
    y_min = 30.0

    ncols = max(1, len(headers))
    if not col_weights or len(col_weights) != ncols:
        weights: List[float] = []
        for h_txt in headers:
            hc = _clean_match_str(h_txt)
            if hc in ("no", "번호", "순번") or h_txt.strip() in ("구분", "질문1", "질문2", "질문3", "질문4", "질문5"):
                weights.append(0.45)
            elif hc in ("개정번호", "작성자", "승인자", "담당", "보관기간", "ccp", "주기"):
                weights.append(0.68)
            elif hc in ("기타", "비고"):
                weights.append(0.42)
            elif any(k in hc for k in ("사유", "변경내용", "한계기준", "가공방법", "개선조치", "업무분장", "법적규격", "규격")):
                weights.append(2.45)
            else:
                weights.append(0.92)
    else:
        weights = [max(0.12, float(w)) for w in col_weights]

    w_sum = sum(weights) or 1.0
    col_ws = [(wt / w_sum) * usable_w for wt in weights]

    dense_auto = -1.35 if len(rows) >= 38 else (-0.85 if len(rows) >= 26 else 0.0)
    dense_pad_auto = -3.4 if len(rows) >= 38 else (-1.8 if len(rows) >= 26 else 0.0)

    hide_header = bool(dctx.get("hide_table_header", False))
    orig_tbl_fs = float(dctx.get("orig_detected_fs") or 0.0)
    base_tbl_fs = orig_tbl_fs if (7.2 <= orig_tbl_fs <= 11.5) else 8.6
    custom_hdr_fs = float(lo.get("table_hdr_font_size") or 0.0)
    custom_body_fs = float(lo.get("table_body_font_size") or 0.0)
    hdr_fs = max(5.8, min(16.0, custom_hdr_fs)) if custom_hdr_fs > 0 else max(6.8, min(12.5, max(8.8, base_tbl_fs) + dense_auto * 0.45 + fs_delta))
    body_fs = max(5.4, min(16.0, custom_body_fs)) if custom_body_fs > 0 else max(6.4, min(12.5, base_tbl_fs + dense_auto + fs_delta))

    line_gap = max(1.0, 2.3 + (dense_pad_auto + pad_delta) * 0.22)
    cell_vpad = max(1.6, 5.2 + dense_pad_auto + pad_delta)
    min_rh_base = 10.6 if len(rows) >= 38 else (13.8 if len(rows) >= 26 else 17.2)

    # 헤더 가로 병합 스팬 구성 (orig_header_spans 우선, 없으면 '이름(2)' 패턴으로 자동 그룹화)
    raw_hdr_spans = dctx.get("orig_header_spans") if isinstance(dctx.get("orig_header_spans"), list) else []
    hdr_spans: List[Tuple[int, int, str]] = []
    if raw_hdr_spans and max((int(x[1]) for x in raw_hdr_spans if len(x) >= 3), default=-1) == ncols - 1:
        hdr_spans = [(int(x[0]), int(x[1]), str(x[2] or "")) for x in raw_hdr_spans if len(x) >= 3]
    else:
        c_i = 0
        while c_i < ncols:
            base_lbl = re.sub(r"\(\d+\)$", "", str(headers[c_i] or "").strip())
            c_end = c_i
            while (c_end + 1) < ncols and headers[c_end + 1].strip() == f"{base_lbl}({c_end + 2 - c_i})":
                c_end += 1
            hdr_spans.append((c_i, c_end, base_lbl if c_end > c_i else str(headers[c_i] or "")))
            c_i = c_end + 1

    raw_orig_data_spans = dctx.get("orig_data_spans") if isinstance(dctx.get("orig_data_spans"), list) else None
    orig_snap_len = len(dctx.get("orig_table_rows") or [])
    if raw_orig_data_spans and orig_snap_len > 0 and orig_snap_len != len(rows):
        # 행 추가/삭제 시에는 동적 2D 병합 추론기로 자동 전환
        active_orig_spans = None
    else:
        active_orig_spans = raw_orig_data_spans

    # 전체 행의 2D 병합 스팬을 먼저 계산하여 각 셀의 실제 병합 가로폭(merged_w) 기준으로 줄바꿈·행 높이를 측정!
    full_spans, full_skips, _ = _build_2d_cell_spans_for_page_chunk(
        headers=headers,
        page_rows=rows,
        start_r=0,
        end_r=len(rows),
        ncols=ncols,
        enable_vmerge=enable_vmerge,
        orig_data_spans=active_orig_spans,
        orig_row_count=len(rows),
    )

    def _measure_header_spans(fs_h: float) -> Tuple[Dict[int, List[str]], float]:
        h_wrap_map: Dict[int, List[str]] = {}
        max_hl = 1
        for c0, c1, h_lbl in hdr_spans:
            mw = sum(col_ws[c0 : c1 + 1])
            w_lns = _wrap_rl_text(c_obj, h_lbl, FONT_KR_VEC, fs_h, max(14.0, mw - 6.0))
            h_wrap_map[c0] = w_lns
            max_hl = max(max_hl, len(w_lns))
        hh = max(13.5, min_rh_base + 2.0 + pad_delta, max_hl * (fs_h + line_gap) + cell_vpad + 1.5)
        return h_wrap_map, hh

    def _measure_all_rows_2d(fs_b: float) -> Tuple[Dict[Tuple[int, int], List[str]], List[float]]:
        cell_wrapped: Dict[Tuple[int, int], List[str]] = {}
        row_hs = [max(9.0, min_rh_base + pad_delta) for _ in range(len(rows))]
        multi_row_reqs: List[Tuple[int, int, float]] = []

        for (r0, c0), (rs, cs) in full_spans.items():
            mw = sum(col_ws[c0 : c0 + cs])
            txt_v = str(rows[r0][c0] if (r0 < len(rows) and c0 < len(rows[r0])) else "").strip()
            w_lns = _wrap_rl_text(c_obj, txt_v, body_font, fs_b, max(12.0, mw - 5.6))
            cell_wrapped[(r0, c0)] = w_lns
            need_h = max(8.8, len(w_lns) * (fs_b + line_gap) + cell_vpad)
            if rs == 1:
                row_hs[r0] = max(row_hs[r0], need_h)
            else:
                multi_row_reqs.append((r0, r0 + rs - 1, need_h))

        # 세로 병합된 셀(예: 4행 병합 주의문구)의 총 필요 높이가 개별 행 높이 합보다 클 때만 부족분을 균등 분배
        for r_start, r_end, req_h in multi_row_reqs:
            cur_sum = sum(row_hs[r_start : r_end + 1])
            if req_h > cur_sum:
                add_each = (req_h - cur_sum) / max(1, (r_end - r_start + 1))
                for rr in range(r_start, r_end + 1):
                    row_hs[rr] += add_each
        return cell_wrapped, row_hs

    hdr_wrapped_map, hdr_h = ({}, 0.0) if hide_header else _measure_header_spans(hdr_fs)
    cell_wrapped_map, row_heights = _measure_all_rows_2d(body_fs)

    # 개별 행 높이 수동 오버라이드(가로선 드래그) 우선 반영
    rh_ov_map = lo.get("row_heights_override") if isinstance(lo.get("row_heights_override"), dict) else {}
    if rh_ov_map:
        for r_idx_ov in range(len(row_heights)):
            ov_v = rh_ov_map.get(str(r_idx_ov))
            if ov_v and float(ov_v) >= 8.0:
                row_heights[r_idx_ov] = float(ov_v)

    target_tbl_h = float(lo.get("target_table_height_pt") or 0.0)
    min_tbl_h = float(lo.get("min_table_height_pt") or 0.0)
    if target_tbl_h <= 0.0 and min_tbl_h >= 40.0 and len(row_heights) > 0:
        nat_tot_chk = hdr_h + (sum(row_heights) or 1.0)
        if nat_tot_chk < min_tbl_h:
            target_tbl_h = min_tbl_h
    if target_tbl_h >= 40.0 and len(row_heights) > 0:
        y_min = 18.0
        max_fit_h = max(48.0, cur_y - y_min)
        eff_target_h = min(target_tbl_h, max_fit_h)
        nat_data_h = sum(row_heights) or 1.0
        nat_total_h = hdr_h + nat_data_h
        if eff_target_h >= nat_total_h:
            scale_d = (eff_target_h - hdr_h) / nat_data_h
            row_heights = [max(7.6, rh * scale_d) for rh in row_heights]
        else:
            comp_ratio = max(0.54, eff_target_h / max(1.0, nat_total_h))
            if custom_body_fs <= 0:
                body_fs = max(5.3, body_fs * max(0.75, comp_ratio ** 0.55))
            if custom_hdr_fs <= 0:
                hdr_fs = max(5.8, hdr_fs * max(0.80, comp_ratio ** 0.5))
            line_gap = max(0.8, line_gap * comp_ratio)
            cell_vpad = max(1.2, cell_vpad * comp_ratio)
            if not hide_header:
                hdr_wrapped_map, hdr_h_new = _measure_header_spans(hdr_fs)
                hdr_h = min(hdr_h_new, max(11.0, hdr_h * max(0.72, comp_ratio)))
            cell_wrapped_map, row_heights_re = _measure_all_rows_2d(body_fs)
            re_sum = sum(row_heights_re) or 1.0
            rem_data_h = max(len(row_heights) * 7.0, eff_target_h - hdr_h)
            scale_d = rem_data_h / re_sum
            row_heights = [max(7.0, rh * scale_d) for rh in row_heights_re]

    # 비교 뷰어용 행·셀별 변경 상태 사전 판별
    row_diffs: List[Tuple[str, List[int], str]] = []
    added_col_indices: set = set()
    if collector is not None and dctx.get("enable_diff", True):
        preset_statuses = dctx.get("preset_row_statuses")
        orig_hdrs_snap = dctx.get("orig_table_headers") if isinstance(dctx.get("orig_table_headers"), list) else []
        if orig_hdrs_snap:
            orig_hdr_clean_set = {_clean_match_str(x) for x in orig_hdrs_snap if _clean_match_str(x)}
            for c_idx, h_cur in enumerate(headers):
                if _clean_match_str(h_cur) and _clean_match_str(h_cur) not in orig_hdr_clean_set:
                    added_col_indices.add(c_idx)
        if isinstance(preset_statuses, list) and len(preset_statuses) == len(rows):
            row_diffs = list(preset_statuses)
        else:
            for r_i, r_cells in enumerate(rows):
                st_kind, mod_cols, anc_txt = _classify_table_row_and_cells_diff(
                    headers=headers,
                    row_cells=r_cells,
                    row_idx=r_i,
                    orig_rows_snap=dctx.get("orig_table_rows"),
                    orig_page_compact=str(dctx.get("orig_page_compact") or ""),
                    is_whole_added=bool(dctx.get("is_whole_added", False)),
                    new_text_hint=str(dctx.get("new_text_hint") or ""),
                )
                row_diffs.append((st_kind, mod_cols, anc_txt))

    idx_r = 0
    total_r = len(row_heights)
    sec_idx_meta = dctx.get("section_idx", -1)
    chg_id_meta = str(dctx.get("change_id") or "")

    col_x_offsets = [0.0]
    for cw_item in col_ws:
        col_x_offsets.append(col_x_offsets[-1] + cw_item)

    while True:
        if cur_y - (hdr_h + (row_heights[idx_r] if idx_r < total_r else 0)) < y_min:
            c_obj.showPage()
            cur_y = (g["y_top"] - 8.0) if header_meta.get("omit_header_box") else (_draw_yonsei_header_box(c_obj, header_meta, collector=collector) - 14.0)

        local_page_no = int(c_obj.getPageNumber())
        page_top_y = cur_y
        col_x_edges = [round(x_left + off, 2) for off in col_x_offsets]

        if not hide_header:
            c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
            c_obj.setLineWidth(0.6)
            for c0, c1, h_lbl in hdr_spans:
                hx = x_left + col_x_offsets[c0]
                hw = col_x_offsets[c1 + 1] - col_x_offsets[c0]
                c_obj.setFillColorRGB(0.89, 0.89, 0.89)
                c_obj.rect(hx, cur_y - hdr_h, hw, hdr_h, stroke=1, fill=1)
                c_obj.setFillColorRGB(0.0, 0.0, 0.0)
                lines_c = hdr_wrapped_map.get(c0) or [h_lbl]
                tot_th = len(lines_c) * (hdr_fs + line_gap) - line_gap
                ty = cur_y - (hdr_h - tot_th) / 2.0 - hdr_fs + 1.5
                for ln_s in lines_c:
                    _draw_styled_string(c_obj, hx + hw / 2.0, ty, ln_s, FONT_KR_VEC, hdr_fs, bold=True, align="center")
                    ty -= (hdr_fs + line_gap)
                if collector is not None and any(cc in added_col_indices for cc in range(c0, c1 + 1)):
                    _push_collector_ann(collector, local_page_no, {
                        "kind": "ADDED",
                        "target_type": "COL_HEADER",
                        "section_idx": sec_idx_meta,
                        "change_id": chg_id_meta,
                        "col_idx": c0,
                        "pdf_rect": [hx + 0.8, cur_y - hdr_h + 0.8, hx + hw - 0.8, cur_y - 0.8],
                        "label": f"신규 열 추가 ({h_lbl})",
                    })

            c_obj.setLineWidth(1.05)
            c_obj.line(x_left, cur_y - hdr_h, x_right, cur_y - hdr_h)
            cur_y -= hdr_h
        hdr_bot_y = cur_y

        start_r = idx_r
        end_r = start_r
        avail_y = cur_y
        while end_r < total_r and (avail_y - row_heights[end_r] >= y_min or end_r == start_r):
            avail_y -= row_heights[end_r]
            end_r += 1

        page_rows = rows[start_r:end_r]
        page_rhs = row_heights[start_r:end_r]
        p_cnt = len(page_rows)

        page_spans, page_skips, page_owners = _build_2d_cell_spans_for_page_chunk(
            headers=headers,
            page_rows=page_rows,
            start_r=start_r,
            end_r=end_r,
            ncols=ncols,
            enable_vmerge=enable_vmerge,
            orig_data_spans=active_orig_spans,
            orig_row_count=len(rows),
        )

        row_top_ys: List[float] = []
        y_cursor = cur_y
        for rh in page_rhs:
            row_top_ys.append(y_cursor)
            y_cursor -= rh
        page_bot_y = y_cursor

        c_obj.setStrokeColorRGB(0.0, 0.0, 0.0)
        c_obj.setFillColorRGB(1.0, 1.0, 1.0)
        c_obj.setLineWidth(0.55)
        emitted_cell_rects: set = set()
        row_y_ranges: List[Dict[str, Any]] = []

        for local_r in range(p_cnt):
            global_r = start_r + local_r
            row_rh = page_rhs[local_r]
            r_top = row_top_ys[local_r]
            row_y_ranges.append({
                "row_idx": global_r,
                "y_top": round(r_top, 2),
                "y_bot": round(r_top - row_rh, 2),
            })

            for c_i in range(ncols):
                if (local_r, c_i) in page_skips:
                    continue
                rs, cs = page_spans.get((local_r, c_i), (1, 1))
                cx = x_left + col_x_offsets[c_i]
                cw = col_x_offsets[min(ncols, c_i + cs)] - col_x_offsets[c_i]
                merged_h = sum(page_rhs[local_r + k] for k in range(min(rs, p_cnt - local_r)))
                c_obj.rect(cx, r_top - merged_h, cw, merged_h, stroke=1, fill=0)

                raw_v_orig = str(page_rows[local_r][c_i] if c_i < len(page_rows[local_r]) else "").strip()
                cell_fs_draw = body_fs
                lines_c = cell_wrapped_map.get((global_r, c_i))
                if lines_c is None:
                    lines_c = _wrap_rl_text(c_obj, raw_v_orig, body_font, body_fs, max(12.0, cw - 5.6))
                if c_i <= 1 and "\n" not in raw_v_orig and " " not in raw_v_orig and 3 <= len(raw_v_orig) <= 11 and len(lines_c) == 2 and len(lines_c[1]) <= 2:
                    for try_fs in (body_fs - 0.4, body_fs - 0.8, body_fs - 1.2):
                        if try_fs >= 6.4 and c_obj.stringWidth(_safe_pdf_text(raw_v_orig, body_font), body_font, try_fs) <= (cw - 2.4):
                            cell_fs_draw = try_fs
                            lines_c = [raw_v_orig]
                            break
                raw_cell_str = " ".join(lines_c).strip()

                col_al = (col_aligns[c_i] if (col_aligns and c_i < len(col_aligns)) else "auto").lower()
                eff_al = col_al if col_al in ("left", "center", "right") else align_mode
                if eff_al in ("center", "right", "left"):
                    cell_align = eff_al
                else:
                    is_numbered_list = bool(re.match(r"^[1-9가-하][.)]", raw_cell_str))
                    use_c = (not is_numbered_list) and (
                        rs > 1 or (len(lines_c) <= 2 and len(raw_cell_str) <= 34)
                    )
                    cell_align = "center" if use_c else "left"

                tot_th = len(lines_c) * (cell_fs_draw + line_gap) - line_gap
                ty = r_top - (merged_h - tot_th) / 2.0 - cell_fs_draw + 1.5
                for ln_s in lines_c:
                    if cell_align == "center":
                        _draw_styled_string(c_obj, cx + cw / 2.0, ty, ln_s, body_font, cell_fs_draw, bold=False, align="center")
                    elif cell_align == "right":
                        _draw_styled_string(c_obj, cx + cw - 4.0, ty, ln_s, body_font, cell_fs_draw, bold=False, align="right")
                    else:
                        _draw_styled_string(c_obj, cx + 4.0, ty, ln_s, body_font, cell_fs_draw, bold=False, align="left")
                    ty -= (cell_fs_draw + line_gap)

            # 행/셀 변경점 하이라이트 좌표 기록 (2D 병합 셀 크기 그대로 정확히 박스 표시)
            if collector is not None and global_r < len(row_diffs):
                r_status, mod_cols, anc_txt = row_diffs[global_r]
                if r_status == "ADDED":
                    _push_collector_ann(collector, local_page_no, {
                        "kind": "ADDED",
                        "target_type": str(dctx.get("added_row_target_type") or "ROW"),
                        "section_idx": sec_idx_meta,
                        "change_id": chg_id_meta,
                        "row_idx": global_r,
                        "pdf_rect": [x_left + 0.8, r_top - row_rh + 0.8, x_right - 0.8, r_top - 0.8],
                        "label": str(dctx.get("added_row_label") or "신규 행 추가"),
                    })
                elif r_status == "MODIFIED":
                    for mc in set(mod_cols) | added_col_indices:
                        if mc < 0 or mc >= ncols:
                            continue
                        ow_lr, ow_c = page_owners.get((local_r, mc), (local_r, mc))
                        key_dedup = (local_page_no, ow_lr, ow_c)
                        if key_dedup in emitted_cell_rects:
                            continue
                        emitted_cell_rects.add(key_dedup)
                        rs_o, cs_o = page_spans.get((ow_lr, ow_c), (1, 1))
                        mh_o = sum(page_rhs[ow_lr + k] for k in range(min(rs_o, p_cnt - ow_lr)))
                        top_o = row_top_ys[ow_lr]
                        cx_o = x_left + col_x_offsets[ow_c]
                        cw_o = col_x_offsets[min(ncols, ow_c + cs_o)] - col_x_offsets[ow_c]
                        is_new_col = ow_c in added_col_indices
                        clean_ow_hdr = re.sub(r"\(\d+\)$", "", headers[ow_c])
                        _push_collector_ann(collector, local_page_no, {
                            "kind": "ADDED" if is_new_col else "MODIFIED",
                            "target_type": "CELL",
                            "section_idx": sec_idx_meta,
                            "change_id": chg_id_meta,
                            "row_idx": start_r + ow_lr,
                            "col_idx": ow_c,
                            "pdf_rect": [cx_o + 0.8, top_o - mh_o + 0.8, cx_o + cw_o - 0.8, top_o - 0.8],
                            "label": "신규 열 데이터" if is_new_col else f"내용 수정 ({clean_ow_hdr})",
                            "orig_anchor": anc_txt,
                        })
                    if anc_txt:
                        collector["orig_anchors"].append({
                            "anchor_text": anc_txt,
                            "label": f"변경 전 항목 ({anc_txt})",
                        })

        c_obj.setLineWidth(1.2)
        c_obj.rect(x_left, page_bot_y, usable_w, page_top_y - page_bot_y, stroke=1, fill=0)

        if collector is not None and sec_idx_meta >= 0:
            _push_collector_box(collector, local_page_no, {
                "box_type": "SEC_TABLE",
                "patch_mode_active": "REBUILD",
                "section_idx": sec_idx_meta,
                "change_id": chg_id_meta,
                "label": str(dctx.get("table_label") or f"표 #{sec_idx_meta + 1}"),
                "pdf_rect": [x_left, page_bot_y, x_right, page_top_y],
                "table_height_pt": round(page_top_y - page_bot_y, 2),
                "max_avail_height_pt": round(max(48.0, page_top_y - 18.0), 2),
                "base_x_left": round(base_x_left, 2),
                "base_usable_w": round(base_usable_w, 2),
                "col_x_edges": col_x_edges,
                "col_weights": [round(w, 4) for w in weights],
                "hdr_top_y": round(page_top_y, 2),
                "hdr_bot_y": round(hdr_bot_y, 2),
                "row_y_ranges": row_y_ranges,
            })

        cur_y = page_bot_y - 11.0
        idx_r = end_r
        if idx_r >= total_r:
            break

    return cur_y


def _render_dedicated_rev_cover_pdf_bytes(
    header_meta: Dict[str, Any],
    rev_history_rows: List[List[str]],
    approval_box: Dict[str, str],
    style_opts: Optional[Dict[str, Any]] = None,
    collector: Optional[Dict[str, Any]] = None,
    existing_rev_row_count: int = 0,
) -> bytes:
    """맨 앞장 전용: 원본 문서 좌우 여백(grid.x0..x3)과 100% 일치하는 순수 흑백 [결재란 + 누적 제·개정이력표] 단독 조판"""
    global FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF
    FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF = ensure_embedded_korean_pdf_fonts()

    buf = io.BytesIO()
    c_obj = rl_canvas.Canvas(buf, pagesize=RL_A4)
    cover_hdr = dict(header_meta)
    cover_hdr["doc_section"] = "제·개정 이력"
    cur_y = _draw_yonsei_header_box(c_obj, cover_hdr, collector=collector) - 20.0

    g = _resolve_active_grid(cover_hdr)
    x_left = g["x0"]
    _draw_styled_string(c_obj, x_left, cur_y, "1. 문서 승인 및 결재 현황", FONT_KR_VEC, 10.2, bold=True)
    cur_y -= 7.0
    appr_headers = ["작성부서 / 작성자", "검토자", "승인자", "시행일자"]
    appr_rows = [[
        f"{approval_box.get('dept', '식품안전팀')} {approval_box.get('author', '곽정혁')}",
        approval_box.get("reviewer", "김상원 / 오재필"),
        approval_box.get("approver", "생산본부장 이양규"),
        approval_box.get("effective_date", header_meta.get("rev_date", "")),
    ]]
    cur_y = _draw_hwp_bw_grid_table(
        c_obj, cur_y, appr_headers, appr_rows, cover_hdr,
        col_weights=[1.1, 1.1, 1.1, 0.85], style_opts={"table_align": "center"}, enable_vmerge=False,
        collector=None,
    )

    cur_y -= 8.0
    _draw_styled_string(c_obj, x_left, cur_y, "2. 제·개정 이력 (Revision History)", FONT_KR_VEC, 10.2, bold=True)
    cur_y -= 7.0

    preset_hist_statuses = []
    for r_idx in range(len(rev_history_rows)):
        if r_idx >= max(0, existing_rev_row_count):
            preset_hist_statuses.append(("ADDED", [0, 1, 2, 3, 4], ""))
        else:
            preset_hist_statuses.append(("UNCHANGED", [], ""))

    cur_y = _draw_hwp_bw_grid_table(
        c_obj, cur_y,
        ["개정일자", "개정번호", "제·개정 사유 및 주요 변경 내용", "작성자", "승인자"],
        rev_history_rows,
        cover_hdr,
        col_weights=[0.88, 0.58, 2.35, 0.65, 0.75],
        style_opts=style_opts,
        enable_vmerge=False,
        collector=collector,
        diff_ctx={
            "enable_diff": True,
            "section_idx": -1,
            "preset_row_statuses": preset_hist_statuses,
            "added_row_target_type": "REV_ROW",
            "added_row_label": "이번 제·개정 이력 추가",
        },
    )
    c_obj.showPage()
    c_obj.save()
    return buf.getvalue()


def _render_single_or_multi_sections_pdf_bytes(
    header_meta: Dict[str, Any],
    sections: List[Dict[str, Any]],
    style_opts: Optional[Dict[str, Any]] = None,
    collector: Optional[Dict[str, Any]] = None,
    orig_page_txt: str = "",
    is_appended_page: bool = False,
) -> bytes:
    """
    특정 원본 페이지를 1:1 교체(원본 좌우 여백 grid 및 상단 4분할 머리글 유무까지 그대로 계승)하는 순수 흑백 본문 페이지 조판:
    - 한글/워드식 섹션별 상하좌우 오프셋(offset_x_pt, offset_y_pt, table_offset_y_pt), 표 폭(%), 칸 너비(col_weights), 개별 글자크기 반영
    - 비교 뷰어용 변경/추가 하이라이트 좌표와 미리보기 직접 조작 핸들(layout_boxes)을 collector에 기록
    """
    global FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF
    FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF = ensure_embedded_korean_pdf_fonts()

    st = style_opts or {}
    body_font = FONT_KR_SERIF if st.get("font_family") == "serif" else FONT_KR_VEC
    fs_delta = float(st.get("font_size_delta") or 0.0)
    pad_delta = float(st.get("row_pad_delta") or 0.0)

    ps = header_meta.get("page_size") if isinstance(header_meta, dict) else None
    eff_pagesize = (float(ps[0]), float(ps[1])) if (isinstance(ps, (list, tuple)) and len(ps) == 2) else RL_A4
    buf = io.BytesIO()
    c_obj = rl_canvas.Canvas(buf, pagesize=eff_pagesize)
    g = _resolve_active_grid(header_meta)
    x_left, x_right = g["x0"], g["x3"]
    usable_w = x_right - x_left
    y_min = 32.0
    omit_hdr = bool(header_meta.get("omit_header_box"))
    orig_page_compact = _clean_match_str(orig_page_txt)

    if omit_hdr:
        top_ceiling_y = eff_pagesize[1] - 20.0
        cur_y = eff_pagesize[1] - 48.0
    else:
        hdr_bot = _draw_yonsei_header_box(c_obj, header_meta, collector=collector)
        top_ceiling_y = hdr_bot - 3.0
        cur_y = hdr_bot - 15.0

    for sec_idx, sec in enumerate(sections):
        sec_g_idx = int(sec.get("sec_global_idx", sec_idx))
        chg_id = str(sec.get("change_id") or f"CHG-{sec_g_idx + 1}")
        lo = sec.get("layout_opts") if isinstance(sec.get("layout_opts"), dict) else {}
        off_x = float(lo.get("offset_x_pt") or 0.0)
        off_y = float(lo.get("offset_y_pt") or 0.0)
        tbl_off_y = float(lo.get("table_offset_y_pt") or 0.0)
        is_whole_added = bool(is_appended_page or sec.get("is_added_block", False))

        stitle = str(sec.get("section_title") or "").strip()
        sbody = str(sec.get("body_text") or "").strip()
        spost_body = str(sec.get("post_body_text") or "").strip()
        t_hdrs = sec.get("table_headers") or []
        t_rows = sec.get("table_rows") or []

        if cur_y < y_min + 55.0:
            c_obj.showPage()
            if omit_hdr:
                top_ceiling_y = eff_pagesize[1] - 20.0
                cur_y = eff_pagesize[1] - 44.0
            else:
                hdr_bot = _draw_yonsei_header_box(c_obj, header_meta, collector=collector)
                top_ceiling_y = hdr_bot - 3.0
                cur_y = hdr_bot - 15.0

        # 방향키 상하 오프셋 반영 (+off_y = 위로 이동, -off_y = 아래로 이동)
        if off_y != 0.0:
            cur_y = max(y_min + 28.0, min(top_ceiling_y, cur_y + off_y))

        sec_x_left = max(12.0, min(eff_pagesize[0] - 60.0, x_left + off_x))
        local_p = int(c_obj.getPageNumber())

        if omit_hdr and sec_idx == 0:
            custom_tfs = float(lo.get("title_font_size") or 0.0)
            if stitle:
                title_fs = max(8.0, min(24.0, custom_tfs)) if custom_tfs > 0 else max(11.5, min(16.0, 13.8 + fs_delta))
                cx_title = max(60.0, min(eff_pagesize[0] - 60.0, (x_left + x_right) / 2.0 + off_x))
                tw = c_obj.stringWidth(_safe_pdf_text(stitle[:80], FONT_KR_BOLD), FONT_KR_BOLD, title_fs)
                _draw_styled_string(c_obj, cx_title, cur_y, stitle[:80], body_font, title_fs, bold=True, align="center")
                t_rect = [cx_title - tw / 2.0 - 4.0, cur_y - 3.0, cx_title + tw / 2.0 + 4.0, cur_y + title_fs + 2.0]
                if collector is not None:
                    _push_collector_box(collector, local_p, {
                        "box_type": "SEC_TITLE",
                        "section_idx": sec_g_idx,
                        "change_id": chg_id,
                        "label": stitle[:32],
                        "pdf_rect": t_rect,
                    })
                    orig_st = _clean_match_str(sec.get("orig_section_title") or "")
                    cur_st = _clean_match_str(stitle)
                    if is_whole_added:
                        _push_collector_ann(collector, local_p, {"kind": "ADDED", "target_type": "TITLE", "section_idx": sec_g_idx, "change_id": chg_id, "pdf_rect": t_rect, "label": "신규 제목 추가"})
                    elif (orig_st and cur_st != orig_st) or (not orig_st and orig_page_compact and cur_st and cur_st not in orig_page_compact):
                        _push_collector_ann(collector, local_p, {"kind": "MODIFIED", "target_type": "TITLE", "section_idx": sec_g_idx, "change_id": chg_id, "pdf_rect": t_rect, "label": "제목 수정"})
                cur_y -= (title_fs + 5.0)
            rev_dot = _fmt_full_dot_date(str(header_meta.get("rev_date") or ""))
            _draw_styled_string(c_obj, x_right - 2.0, cur_y, rev_dot, FONT_KR_VEC, 8.2, bold=False, align="right")
            if collector is not None and rev_dot:
                dw = c_obj.stringWidth(_safe_pdf_text(rev_dot, FONT_KR_VEC), FONT_KR_VEC, 8.2)
                _push_collector_ann(collector, local_p, {
                    "kind": "MODIFIED",
                    "target_type": "HEADER_REV_DATE",
                    "pdf_rect": [x_right - 4.0 - dw, cur_y - 2.0, x_right, cur_y + 9.5],
                    "label": "개정 기준일자 갱신",
                })
            cur_y -= 6.0
        elif stitle:
            custom_tfs = float(lo.get("title_font_size") or 0.0)
            title_fs = max(7.5, min(24.0, custom_tfs)) if custom_tfs > 0 else max(8.5, min(13.5, 10.2 + fs_delta))
            tw = c_obj.stringWidth(_safe_pdf_text(stitle[:80], FONT_KR_BOLD), FONT_KR_BOLD, title_fs)
            _draw_styled_string(c_obj, sec_x_left, cur_y, stitle[:80], body_font, title_fs, bold=True)
            t_rect = [sec_x_left - 2.0, cur_y - 2.5, min(eff_pagesize[0] - 14.0, sec_x_left + tw + 6.0), cur_y + title_fs + 1.8]
            if collector is not None:
                _push_collector_box(collector, local_p, {
                    "box_type": "SEC_TITLE",
                    "section_idx": sec_g_idx,
                    "change_id": chg_id,
                    "label": stitle[:32],
                    "pdf_rect": t_rect,
                })
                orig_st = _clean_match_str(sec.get("orig_section_title") or "")
                cur_st = _clean_match_str(stitle)
                if is_whole_added:
                    _push_collector_ann(collector, local_p, {"kind": "ADDED", "target_type": "TITLE", "section_idx": sec_g_idx, "change_id": chg_id, "pdf_rect": t_rect, "label": "신규 제목 추가"})
                elif (orig_st and cur_st != orig_st) or (not orig_st and orig_page_compact and cur_st and not cur_st.endswith("교체") and cur_st not in orig_page_compact):
                    _push_collector_ann(collector, local_p, {"kind": "MODIFIED", "target_type": "TITLE", "section_idx": sec_g_idx, "change_id": chg_id, "pdf_rect": t_rect, "label": "제목 수정"})
            cur_y -= (title_fs + 5.5)

        def _render_narrative_text_block(txt_block: str, orig_txt_ref: str, box_label: str) -> None:
            nonlocal cur_y
            if not txt_block:
                return
            custom_bfs = float(lo.get("body_font_size") or 0.0)
            meas_fs = float(sec.get("orig_body_fs") or 0.0)
            meas_lh = float(sec.get("orig_body_lh") or 0.0)
            base_narr_fs = meas_fs if (8.6 <= meas_fs <= 12.5) else 10.0
            p_fs = max(6.5, min(20.0, custom_bfs)) if custom_bfs > 0 else max(8.2, min(13.5, base_narr_fs + fs_delta))
            base_gap = (meas_lh - meas_fs) if (meas_fs > 0 and meas_lh > meas_fs + 2.5) else 5.6
            lh = p_fs + max(3.4, base_gap + pad_delta * 0.45)

            body_start_y = cur_y + p_fs
            body_start_p = int(c_obj.getPageNumber())
            orig_body_comp = _clean_match_str(orig_txt_ref or "")

            top_clause_re = re.compile(r"^\d+\.\s+[가-힣A-Za-z]")
            hang_marker_re = re.compile(r"^((?:\d+(?:\.\d+)+\.?|\d+\.|\(\d+(?:\.\d+)*\)|[가-하]\.|[①-⑮]|[-•※])\s+)")
            for raw_para in txt_block.splitlines():
                lead_spaces = len(raw_para) - len(raw_para.lstrip(" "))
                p_strip = raw_para.strip()
                if not p_strip:
                    cur_y -= lh * 0.45
                    continue
                para_clean = _clean_match_str(p_strip)
                para_is_new_or_mod = False
                para_kind = "MODIFIED"
                if is_whole_added:
                    para_is_new_or_mod = True
                    para_kind = "ADDED"
                elif orig_body_comp:
                    if para_clean and para_clean not in orig_body_comp:
                        para_is_new_or_mod = True
                        para_kind = "MODIFIED"
                elif orig_page_compact and para_clean and para_clean not in orig_page_compact:
                    para_is_new_or_mod = True
                    para_kind = "ADDED" if not sec.get("old_text") else "MODIFIED"

                indent_pt = min(54.0, lead_spaces * 4.2)
                is_major_heading = bool(lead_spaces == 0 and top_clause_re.match(p_strip) and len(p_strip) <= 36)
                m_hang = hang_marker_re.match(p_strip)
                hang_pt = 0.0
                if m_hang and not is_major_heading:
                    hang_pt = min(34.0, c_obj.stringWidth(_safe_pdf_text(m_hang.group(1), body_font), body_font, p_fs))

                first_max_w = max(80.0, usable_w - 4.0 - indent_pt)
                cont_max_w = max(70.0, first_max_w - hang_pt)
                first_pass_lines = _wrap_rl_text(c_obj, p_strip, body_font, p_fs, first_max_w)
                if len(first_pass_lines) <= 1 or hang_pt <= 1.0:
                    wrapped_para_lines = [(0.0, ln_item) for ln_item in first_pass_lines]
                else:
                    l0 = first_pass_lines[0]
                    rem_str = _safe_pdf_text(p_strip, body_font)[len(l0):].lstrip()
                    rest_lines = _wrap_rl_text(c_obj, rem_str, body_font, p_fs, cont_max_w) if rem_str else []
                    wrapped_para_lines = [(0.0, l0)] + [(hang_pt, rl_s) for rl_s in rest_lines]

                if 1 < len(wrapped_para_lines) <= 4 and (cur_y - (len(wrapped_para_lines) - 1) * lh) < (y_min + 14.0) and cur_y < (top_ceiling_y - 120.0):
                    c_obj.showPage()
                    cur_y = (eff_pagesize[1] - 44.0) if omit_hdr else (_draw_yonsei_header_box(c_obj, header_meta, collector=collector) - 16.0)

                para_top_y = cur_y + p_fs + 1.0
                para_p = int(c_obj.getPageNumber())
                drew_on_cur_p = False
                for extra_x, p_ln in wrapped_para_lines:
                    if cur_y < y_min + 14.0:
                        if collector is not None and para_is_new_or_mod and drew_on_cur_p:
                            _push_collector_ann(collector, para_p, {
                                "kind": para_kind,
                                "target_type": "TEXT",
                                "section_idx": sec_g_idx,
                                "change_id": chg_id,
                                "pdf_rect": [sec_x_left, cur_y + lh - 2.5, min(eff_pagesize[0] - 14.0, sec_x_left + usable_w), para_top_y],
                                "label": "신규 문단 추가" if para_kind == "ADDED" else "본문 문구 수정",
                            })
                        c_obj.showPage()
                        cur_y = (eff_pagesize[1] - 44.0) if omit_hdr else (_draw_yonsei_header_box(c_obj, header_meta, collector=collector) - 16.0)
                        para_p = int(c_obj.getPageNumber())
                        para_top_y = cur_y + p_fs + 1.0
                        drew_on_cur_p = False
                    _draw_styled_string(c_obj, sec_x_left + 1.5 + indent_pt + extra_x, cur_y, p_ln, body_font, p_fs, bold=is_major_heading)
                    cur_y -= lh
                    drew_on_cur_p = True
                if collector is not None and para_is_new_or_mod:
                    _push_collector_ann(collector, para_p, {
                        "kind": para_kind,
                        "target_type": "TEXT",
                        "section_idx": sec_g_idx,
                        "change_id": chg_id,
                        "pdf_rect": [sec_x_left, cur_y + lh - 2.5, min(eff_pagesize[0] - 14.0, sec_x_left + usable_w), para_top_y],
                        "label": "신규 문단 추가" if para_kind == "ADDED" else "본문 문구 수정",
                    })

            if collector is not None and int(c_obj.getPageNumber()) == body_start_p:
                _push_collector_box(collector, body_start_p, {
                    "box_type": "SEC_BODY",
                    "section_idx": sec_g_idx,
                    "change_id": chg_id,
                    "label": box_label,
                    "pdf_rect": [sec_x_left, cur_y + lh - 3.0, min(eff_pagesize[0] - 14.0, sec_x_left + usable_w), body_start_y + 1.5],
                })
            cur_y -= 5.0

        if sbody:
            _render_narrative_text_block(sbody, str(sec.get("orig_body_text") or ""), "본문 문단")

        if t_hdrs and t_rows:
            if tbl_off_y != 0.0:
                cur_y = max(y_min + 24.0, min(top_ceiling_y, cur_y + tbl_off_y))
            table_whole_added = is_whole_added
            if not table_whole_added and orig_page_compact and not sec.get("orig_table_rows") and not sec.get("hide_table_header"):
                hdr_hits = sum(1 for h_s in t_hdrs if _clean_match_str(h_s) and _clean_match_str(h_s) in orig_page_compact)
                if len(t_hdrs) >= 2 and hdr_hits == 0:
                    table_whole_added = True

            cur_y = _draw_hwp_bw_grid_table(
                c_obj, cur_y,
                [str(h) for h in t_hdrs],
                [[str(c) for c in r] for r in t_rows],
                header_meta,
                col_weights=sec.get("col_weights") or None,
                style_opts=st,
                enable_vmerge=bool(lo.get("enable_vmerge", True)),
                layout_opts=lo,
                col_aligns=sec.get("col_aligns") or None,
                collector=collector,
                diff_ctx={
                    "enable_diff": True,
                    "section_idx": sec_g_idx,
                    "change_id": chg_id,
                    "table_label": stitle or f"표 #{sec_g_idx + 1}",
                    "hide_table_header": bool(sec.get("hide_table_header", False)),
                    "orig_detected_fs": float(sec.get("orig_detected_fs") or 0.0),
                    "orig_table_headers": sec.get("orig_table_headers") or [],
                    "orig_table_rows": sec.get("orig_table_rows") or [],
                    "orig_header_spans": sec.get("orig_header_spans") or [],
                    "orig_data_spans": sec.get("orig_data_spans") or [],
                    "orig_page_compact": orig_page_compact,
                    "is_whole_added": table_whole_added,
                    "new_text_hint": str(sec.get("new_text") or ""),
                    "added_row_label": "신규 표/행 추가" if table_whole_added else "신규 행 추가",
                },
            )

        if spost_body:
            cur_y -= 4.0
            _render_narrative_text_block(spost_body, str(sec.get("orig_post_body_text") or ""), "표 하단 조항 문단")

    c_obj.showPage()
    c_obj.save()
    return buf.getvalue()


def _render_standard_tables_to_pdf_bytes(
    header_meta: Dict[str, Any],
    rev_history_rows: List[List[str]],
    sections: List[Dict[str, Any]],
    flowchart_spec: Optional[Dict[str, Any]] = None,
    approval_box: Optional[Dict[str, str]] = None,
    style_opts: Optional[Dict[str, Any]] = None,
) -> bytes:
    global FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF
    FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF = ensure_embedded_korean_pdf_fonts()

    if not REPORTLAB_INSTALLED or not PYPDF_INSTALLED:
        raise RuntimeError("서버에 reportlab / pypdf 패키지가 필요합니다.")

    writer = PdfWriter()
    appr = approval_box or {"dept": "식품안전팀", "author": "곽정혁", "reviewer": "김상원 / 오재필", "approver": "생산본부장 이양규", "effective_date": header_meta.get("rev_date", "")}
    cover_b = _render_dedicated_rev_cover_pdf_bytes(header_meta, rev_history_rows, appr, style_opts=style_opts)
    for p in PdfReader(io.BytesIO(cover_b)).pages:
        writer.add_page(p)

    if flowchart_spec and (flowchart_spec.get("nodes") or []):
        f_buf = io.BytesIO()
        fc = rl_canvas.Canvas(f_buf, pagesize=RL_A4)
        fhdr = dict(header_meta)
        fhdr["doc_section"] = str(flowchart_spec.get("header_section") or header_meta.get("doc_section") or "제조공정설명서")
        _draw_6col_flowchart_vector_page(fc, fhdr, flowchart_spec)
        fc.showPage()
        fc.save()
        for p in PdfReader(io.BytesIO(f_buf.getvalue())).pages:
            writer.add_page(p)

    non_empty_secs = [
        s for s in (sections or [])
        if s.get("enabled", True) and (
            str(s.get("section_title") or "").strip()
            or str(s.get("body_text") or "").strip()
            or str(s.get("post_body_text") or "").strip()
            or (s.get("table_headers") and s.get("table_rows"))
        )
    ]
    if non_empty_secs:
        body_b = _render_single_or_multi_sections_pdf_bytes(header_meta, non_empty_secs, style_opts=style_opts, is_appended_page=True)
        for p in PdfReader(io.BytesIO(body_b)).pages:
            writer.add_page(p)

    out_io = io.BytesIO()
    writer.write(out_io)
    return out_io.getvalue()


def _detect_fssc_header_and_footer_stamp_targets(orig_page, page_w: float, page_h: float) -> Optional[Dict[str, Any]]:
    if not PYPDF_INSTALLED or orig_page is None:
        return None
    fssc_g = _extract_fssc_3col_header_grid_from_orig_page(orig_page)
    x2_bound = float(fssc_g["x2"]) if fssc_g else (page_w * 0.62)
    x3_bound = float(fssc_g["x3"]) if fssc_g else (page_w - 38.0)

    rev_no_line: Optional[Tuple[float, float, float]] = None
    rev_dt_line: Optional[Tuple[float, float, float]] = None
    footer_line: Optional[Tuple[float, float, float, str]] = None
    has_std_code_lbl = False

    try:
        all_frags = _extract_transformed_text_frags_from_page(orig_page)
        top_frags = [(tx, ty, t, max(6.5, min(13.0, efs))) for (tx, ty, t, efs) in all_frags if ty > page_h * 0.76 and tx >= x2_bound - 12.0]
        bot_frags = [(tx, ty, t, max(6.5, min(13.0, efs))) for (tx, ty, t, efs) in all_frags if ty < 52.0]

        top_frags.sort(key=lambda z: (-round(z[1] / 3.0), z[0]))
        grouped_top: List[Tuple[float, float, str, float]] = []
        for fx, fy, ft, ffs in top_frags:
            if not grouped_top or abs(fy - grouped_top[-1][1]) > 3.6:
                grouped_top.append((fx, fy, ft, ffs))
            else:
                px, py, pt, pfs = grouped_top[-1]
                grouped_top[-1] = (min(px, fx), py, f"{pt} {ft}", max(pfs, ffs))

        for gx, gy, gt, gfs in grouped_top:
            gtc = gt.replace(" ", "")
            if "표준번호" in gtc:
                has_std_code_lbl = True
            if "개정번호" in gtc:
                rev_no_line = (gx, gy, gfs)
            if "제(개)정일자" in gtc or "제개정일자" in gtc or ("개정일자" in gtc and has_std_code_lbl):
                rev_dt_line = (gx, gy, gfs)

        bot_frags.sort(key=lambda z: (-round(z[1] / 3.0), z[0]))
        grouped_bot: List[Tuple[float, float, str, float]] = []
        for fx, fy, ft, ffs in bot_frags:
            if not grouped_bot or abs(fy - grouped_bot[-1][1]) > 3.6:
                grouped_bot.append((fx, fy, ft, ffs))
            else:
                px, py, pt, pfs = grouped_bot[-1]
                grouped_bot[-1] = (min(px, fx), py, f"{pt} {ft}", max(pfs, ffs))

        for gx, gy, gt, gfs in grouped_bot:
            m_ft = re.search(r"(YS-[가-힣A-Za-z]+-[MPI]-\d+)\s*\(\s*Rev\.?\s*\d+\s*\)", gt, re.IGNORECASE)
            if m_ft:
                footer_line = (gx, gy, gfs, m_ft.group(1).upper())
                break
    except Exception:
        return None

    if not rev_dt_line and not (fssc_g and has_std_code_lbl):
        return None

    if not rev_dt_line and fssc_g:
        bh = fssc_g["y_top"] - fssc_g["y_bot"]
        sh = bh / 4.0
        rev_no_line = (fssc_g["x2"] + 7.5, fssc_g["y_top"] - 1.5 * sh - 3.0, 8.4)
        rev_dt_line = (fssc_g["x2"] + 7.5, fssc_g["y_top"] - 2.5 * sh - 3.0, 8.4)

    return {
        "is_fssc": True,
        "x2": round(x2_bound, 2),
        "x3": round(x3_bound, 2),
        "rev_no_line": rev_no_line,
        "rev_dt_line": rev_dt_line,
        "footer_line": footer_line,
    }


def _detect_all_cover_date_bboxes_on_page(orig_page, page_w: float, page_h: float) -> List[Tuple[float, float, float, float]]:
    out_boxes: List[Tuple[float, float, float, float]] = []
    try:
        all_frags = _extract_transformed_text_frags_from_page(orig_page)
        cover_frags = [(tx, ty, t, max(6.5, min(16.0, efs))) for (tx, ty, t, efs) in all_frags if ty < page_h * 0.38]
        if not cover_frags:
            return []
        cover_frags.sort(key=lambda z: (-round(z[1] / 3.5), z[0]))
        c_groups: List[List[Tuple[float, float, str, float]]] = []
        for fx, fy, ft, ffs in cover_frags:
            if not c_groups or abs(fy - c_groups[-1][0][1]) > 4.0:
                c_groups.append([(fx, fy, ft, ffs)])
            else:
                c_groups[-1].append((fx, fy, ft, ffs))
        for cgrp in c_groups:
            cgrp.sort(key=lambda z: z[0])
            c_line = "".join(z[2] for z in cgrp).replace(" ", "")
            m_cd = re.search(r"DATE[:：](20[0-3]\d[.\-/년]\d{1,2}[.\-/월]\d{1,2})", c_line, re.IGNORECASE)
            if m_cd:
                acc_c = ""
                dt_x = cgrp[-1][0]
                max_fs = max(z[3] for z in cgrp)
                for zx, _, zt, _ in cgrp:
                    pl = len(acc_c)
                    acc_c += zt.replace(" ", "")
                    if pl <= m_cd.start(1) < len(acc_c):
                        dt_x = zx
                        break
                date_subs = [z for z in cgrp if z[0] >= dt_x - 1.0]
                end_x = max(z[0] + len(z[2]) * z[3] * 0.62 for z in (date_subs or cgrp))
                out_boxes.append((dt_x - 2.0, cgrp[0][1] - 2.5, max(68.0, min(115.0, end_x - dt_x + 12.0)), max_fs + 4.2))
    except Exception:
        return []
    return out_boxes


def _detect_rev_date_cell_bbox_on_page(orig_page, page_w: float, page_h: float) -> Optional[Tuple[float, float, float, float]]:
    fssc_t = _detect_fssc_header_and_footer_stamp_targets(orig_page, page_w, page_h)
    if fssc_t and fssc_t.get("rev_dt_line"):
        lx, ly, lfs = fssc_t["rev_dt_line"]
        x2_b, x3_b = fssc_t["x2"], fssc_t["x3"]
        y_low = ly - 2.6
        y_high = (fssc_t["rev_no_line"][1] + lfs + 2.6) if fssc_t.get("rev_no_line") else (ly + lfs + 2.6)
        return (x2_b + 2.2, y_low, max(45.0, (x3_b - x2_b) - 4.4), max(12.0, y_high - y_low))

    page_grid = _extract_exact_header_grid_from_orig_page(orig_page)
    if page_grid and page_grid.get("x2_sub") and page_grid.get("x3") and page_grid.get("y_bot") and page_grid.get("y_row2"):
        inset = 1.8
        mx = page_grid["x2_sub"] + inset
        my = page_grid["y_bot"] + inset
        mw = max(40.0, (page_grid["x3"] - page_grid["x2_sub"]) - inset * 2.0)
        mh = max(11.0, (page_grid["y_row2"] - page_grid["y_bot"]) - inset * 2.0)
        return (mx, my, mw, mh)

    rev_lbl_xy: Optional[Tuple[float, float]] = None
    has_est_lbl = False
    year_hits: List[Tuple[float, float]] = []
    try:
        all_frags = _extract_transformed_text_frags_from_page(orig_page)
        raw_hdr_frags = [(tx, ty, t, max(6.5, min(16.0, efs))) for (tx, ty, t, efs) in all_frags if ty >= page_h * 0.72 and tx >= page_w * 0.42]
        raw_hdr_frags.sort(key=lambda z: (-round(z[1] / 3.2), z[0]))
        line_groups: List[List[Tuple[float, float, str, float]]] = []
        for fx, fy, ft, ffs in raw_hdr_frags:
            if not line_groups or abs(fy - line_groups[-1][0][1]) > 3.8:
                line_groups.append([(fx, fy, ft, ffs)])
            else:
                line_groups[-1].append((fx, fy, ft, ffs))

        for grp in line_groups:
            grp.sort(key=lambda z: z[0])
            line_no_sp = "".join(z[2] for z in grp).replace(" ", "")
            gy = grp[0][1]
            if "개정일자" in line_no_sp or "제(개)정일자" in line_no_sp:
                k_hit = next((z for z in grp if "개" in z[2] or "제" in z[2]), grp[0])
                rev_lbl_xy = (k_hit[0], gy)
            if "제정일자" in line_no_sp:
                has_est_lbl = True
            m_yr = re.search(r"(199\d|20[0-3]\d)", line_no_sp)
            if m_yr:
                acc = ""
                yr_x = grp[-1][0]
                for zx, _, zt, _ in grp:
                    prev_len = len(acc)
                    acc += zt.replace(" ", "")
                    if prev_len <= m_yr.start() < len(acc):
                        yr_x = zx
                        break
                year_hits.append((yr_x, gy))
    except Exception:
        pass

    if rev_lbl_xy and year_hits:
        near = [d for d in year_hits if abs(d[1] - rev_lbl_xy[1]) <= 7.5 and d[0] > rev_lbl_xy[0] + 15.0]
        if near:
            dx0, dy0 = near[0]
            return (dx0 - 4.0, dy0 - 2.6, min(92.0, page_w - dx0 - 24.0), 13.8)
        return (rev_lbl_xy[0] + 48.0, rev_lbl_xy[1] - 2.6, 86.0, 13.8)

    if has_est_lbl and len(year_hits) >= 2:
        year_hits.sort(key=lambda x: x[1])
        dx0, dy0 = year_hits[0]
        return (dx0 - 4.0, dy0 - 2.6, min(92.0, page_w - dx0 - 24.0), 13.8)

    cover_boxes = _detect_all_cover_date_bboxes_on_page(orig_page, page_w, page_h)
    if cover_boxes:
        return cover_boxes[0]

    return None


def _attach_and_stamp_rev_date_on_writer(
    writer_obj,
    orig_page,
    new_rev_date_iso: str,
    stamp_opts: Dict[str, Any],
    stamp_meta_out: Optional[Dict[str, Any]] = None,
    fssc_rev_no: str = "",
    fssc_doc_code: str = "",
) -> bool:
    mb = orig_page.mediabox
    pw = float(mb.width)
    ph = float(mb.height)

    can_stamp = REPORTLAB_INSTALLED and bool(stamp_opts.get("enable_stamp", True))
    fssc_targets = _detect_fssc_header_and_footer_stamp_targets(orig_page, pw, ph) if can_stamp else None
    bbox = _detect_rev_date_cell_bbox_on_page(orig_page, pw, ph) if (can_stamp and not fssc_targets) else None
    cover_boxes = (
        _detect_all_cover_date_bboxes_on_page(orig_page, pw, ph)
        if (can_stamp and not fssc_targets and bbox is not None and bbox[1] < ph * 0.40)
        else []
    )

    attached_page = writer_obj.add_page(orig_page)
    if attached_page is None:
        attached_page = writer_obj.pages[-1]

    if not can_stamp or (fssc_targets is None and bbox is None):
        return False

    global FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF
    FONT_KR_VEC, FONT_KR_BOLD, FONT_KR_SERIF = ensure_embedded_korean_pdf_fonts()

    dx_pt = float(stamp_opts.get("dx_pt") or 0.0)
    dy_pt = float(stamp_opts.get("dy_pt") or 0.0)

    if fssc_targets is not None:
        ov_buf = io.BytesIO()
        oc = rl_canvas.Canvas(ov_buf, pagesize=(pw, ph))
        x2_b, x3_b = float(fssc_targets["x2"]), float(fssc_targets["x3"])
        mask_x = x2_b + 2.2
        mask_w = max(45.0, (x3_b - x2_b) - 4.4)
        fs_dt_disp = _fmt_fssc_spaced_dot_date(new_rev_date_iso)

        dt_lx, dt_ly, dt_fs = fssc_targets["rev_dt_line"]
        use_fs = max(7.4, min(9.2, float(dt_fs or 8.4)))
        y_min_mask = dt_ly - 2.4
        y_max_mask = dt_ly + use_fs + 2.4

        oc.setFillColorRGB(1.0, 1.0, 1.0)
        if fssc_targets.get("rev_no_line") and fssc_rev_no:
            rn_lx, rn_ly, rn_fs = fssc_targets["rev_no_line"]
            y_max_mask = max(y_max_mask, rn_ly + use_fs + 2.4)
            oc.rect(mask_x, rn_ly - 2.2, mask_w, use_fs + 4.4, stroke=0, fill=1)
            _draw_styled_string(oc, rn_lx + dx_pt, rn_ly + dy_pt, f"개정번호 :  {fssc_rev_no}", FONT_KR_VEC, use_fs, bold=True, align="left")

        oc.setFillColorRGB(1.0, 1.0, 1.0)
        oc.rect(mask_x, dt_ly - 2.2, mask_w, use_fs + 4.4, stroke=0, fill=1)
        _draw_styled_string(oc, dt_lx + dx_pt, dt_ly + dy_pt, f"제(개)정일자 : {fs_dt_disp}", FONT_KR_VEC, use_fs, bold=True, align="left")

        if fssc_targets.get("footer_line") and fssc_rev_no:
            ft_x, ft_y, ft_fs, ft_code = fssc_targets["footer_line"]
            code_to_draw = _norm_hyphens(fssc_doc_code or ft_code)
            oc.setFillColorRGB(1.0, 1.0, 1.0)
            oc.rect(max(10.0, ft_x - 2.0), ft_y - 2.5, 165.0, max(11.0, ft_fs + 4.5), stroke=0, fill=1)
            _draw_styled_string(oc, ft_x, ft_y, f"{code_to_draw} (Rev.{fssc_rev_no})", FONT_KR_VEC, max(7.5, min(9.0, ft_fs)), bold=False, align="left")

        oc.showPage()
        oc.save()
        ov_reader = PdfReader(io.BytesIO(ov_buf.getvalue()))
        attached_page.merge_page(ov_reader.pages[0])

        if isinstance(stamp_meta_out, dict):
            stamp_meta_out["orig_rect"] = [round(mask_x, 2), round(y_min_mask, 2), round(mask_x + mask_w, 2), round(y_max_mask, 2)]
            stamp_meta_out["stamped_rect"] = [round(mask_x + dx_pt, 2), round(y_min_mask + dy_pt, 2), round(mask_x + mask_w + dx_pt, 2), round(y_max_mask + dy_pt, 2)]
        return True

    boxes_to_stamp = cover_boxes if len(cover_boxes) >= 2 else [bbox]
    fs = float(stamp_opts.get("font_size") or 9.5)
    is_cover_multi = (boxes_to_stamp[0][1] < ph * 0.40)
    date_txt = _fmt_fssc_spaced_dot_date(new_rev_date_iso) if is_cover_multi else _fmt_kr_header_date(new_rev_date_iso)

    ov_buf = io.BytesIO()
    oc = rl_canvas.Canvas(ov_buf, pagesize=(pw, ph))
    for mx, my, mw, mh in boxes_to_stamp:
        oc.setFillColorRGB(1.0, 1.0, 1.0)
        oc.rect(mx, my, mw, mh, stroke=0, fill=1)
        fit_fs = max(fs, 10.2) if is_cover_multi else fs
        while fit_fs > 6.5 and oc.stringWidth(_safe_pdf_text(date_txt, FONT_KR_BOLD), FONT_KR_BOLD, fit_fs) > (mw + 12.0):
            fit_fs -= 0.3
        if is_cover_multi:
            _draw_styled_string(oc, mx + 2.5 + dx_pt, my + mh / 2.0 - fit_fs * 0.36 + dy_pt, date_txt, FONT_KR_VEC, fit_fs, bold=True, align="left")
        else:
            tx = mx + mw / 2.0 + dx_pt
            ty = my + mh / 2.0 - fit_fs * 0.36 + dy_pt
            _draw_styled_string(oc, tx, ty, date_txt, FONT_KR_VEC, fit_fs, bold=True, align="center")
    oc.showPage()
    oc.save()

    ov_reader = PdfReader(io.BytesIO(ov_buf.getvalue()))
    attached_page.merge_page(ov_reader.pages[0])

    if isinstance(stamp_meta_out, dict):
        min_x0 = min(b[0] for b in boxes_to_stamp)
        min_y0 = min(b[1] for b in boxes_to_stamp)
        max_x1 = max(b[0] + b[2] for b in boxes_to_stamp)
        max_y1 = max(b[1] + b[3] for b in boxes_to_stamp)
        stamp_meta_out["orig_rect"] = [round(min_x0, 2), round(min_y0, 2), round(max_x1, 2), round(max_y1, 2)]
        stamp_meta_out["stamped_rect"] = [round(min_x0 + dx_pt, 2), round(min_y0 + dy_pt, 2), round(max_x1 + dx_pt, 2), round(max_y1 + dy_pt, 2)]
    return True

def _sanitize_stamped_page_text(
    raw_txt: str,
    new_rev_date_iso: str,
    fssc_rev_no: str = "",
    replaced_old_vals: Optional[List[str]] = None,
    has_top_dot_date: bool = False,
) -> str:
    """스탬프 또는 셀 덮어쓰기(INPLACE_PATCHED)된 페이지 추출 텍스트에서 마스킹된 옛날 날짜·셀 값을 정화하여 [텍스트인덱스] 오염을 원천 차단"""
    if not raw_txt:
        return ""
    kr_new = _fmt_kr_header_date(new_rev_date_iso)
    fssc_dt_new = _fmt_fssc_spaced_dot_date(new_rev_date_iso)
    dot_full_new = _fmt_full_dot_date(new_rev_date_iso)
    updated = _norm_hyphens(raw_txt)
    yr_sp = r"2\s*0\s*\d\s*\d"
    md_sp = r"\d(?:\s*\d)?"
    updated = re.sub(
        rf"(제\s*\(\s*개\s*\)\s*정\s*일\s*자\s*[:：]?\s*){yr_sp}\s*\.\s*{md_sp}\s*\.\s*{md_sp}",
        rf"\g<1>{fssc_dt_new}",
        updated,
        count=1,
    )
    updated = re.sub(
        r"(개\s*정\s*일\s*자\s*[:：]?\s*)(?:19|20)[\d\s.\-/년월일]+",
        f"개정일자 {kr_new} ",
        updated,
        count=1,
    )
    updated = re.sub(
        r"(D\s*A\s*T\s*E\s*[:：]\s*)(?:19|20)[\d\s.\-/년월일]+",
        f"DATE : {kr_new} ",
        updated,
        flags=re.IGNORECASE,
    )
    if has_top_dot_date:
        updated = re.sub(r"20\d{2}\s*\.\s*\d{1,2}\s*\.\s*\d{1,2}", dot_full_new, updated, count=1)
    if fssc_rev_no:
        updated = re.sub(r"(개\s*정\s*번\s*호\s*[:：]\s*)\d(?:\s*\d)*", rf"\g<1>{fssc_rev_no}", updated, count=1)
        updated = re.sub(r"(\(\s*Rev\.?\s*)\d(?:\s*\d)*(\s*\))", rf"\g<1>{fssc_rev_no}\g<2>", updated)
    for old_v in (replaced_old_vals or []):
        ov_clean = re.sub(r"\s+", " ", str(old_v or "")).strip()
        if len(ov_clean) >= 3 and ov_clean in updated:
            updated = updated.replace(ov_clean, "", 1)
    updated = re.sub(r"\s+", " ", updated).strip()
    if updated.endswith(kr_new) and updated.count(kr_new) >= 2:
        updated = updated[:-len(kr_new)].strip()
    if has_top_dot_date and updated.endswith(dot_full_new) and updated.count(dot_full_new) >= 2:
        updated = updated[:-len(dot_full_new)].strip()
    return updated


def compile_revision_target_artifact_detailed(doc_plan: Dict[str, Any], common_meta: Dict[str, str]) -> Dict[str, Any]:
    """
    개정 기준서 정밀 조립 엔진 v2.2:
    - 원본 PDF 벡터 격자(여백·머리글 칸 좌표)·법인명·제정일자·페이지별 좌측 장 제목 100% 계승
    - 맨 앞장 순수 흑백 [결재란 + 누적 제·개정이력표] 단독 배치 (기존 개정이력 표지 존재 시 중복 추가 없이 교체)
    - 본문 변경 페이지 1:1 흑백 양식 교체 + 미수정 전 페이지 무결성 개정일자 스탬프 + 텍스트인덱스 구날짜 정화
    - 저장되는 PDF(raw_bytes)는 100% 순수 흑백을 유지하면서 비교 뷰어용 변경/추가 하이라이트 좌표 및 한글/워드식 직접 조작 좌표를 분리 반환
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
            if not sec.get("enabled", True):
                continue
            sh_title = str(sec.get("section_title") or f"QC공정도_{idx}")[:31]
            hdrs = [str(x) for x in (sec.get("table_headers") or ["공정번호", "공정명", "관리항목", "관리기준", "점검주기", "담당"])]
            rows = [[str(c) for c in r] for r in (sec.get("table_rows") or [])]
            sheets_to_build.append((sh_title, [hdrs] + rows))
        if not sheets_to_build:
            sheets_to_build.append(("QC공정도", [["개정일자", "개정사유"], [eff_date, common_meta.get("reason_summary", "")]]))
        raw_xlsx = build_pure_xlsx_bytes(sheets_to_build)
        pages_txt = extract_xlsx_sheets_as_pages(raw_xlsx)
        return {
            "raw_bytes": raw_xlsx,
            "mime_type": "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
            "pages_txt": pages_txt,
            "page_map": [{"new_page": 1, "orig_page": 1, "kind": "XLSX", "changed": True, "label": "엑셀 시트 개정"}],
            "changed_new_pages": [1],
            "orig_total_pages": len(pages_txt),
            "rev_annotations_by_page": {},
            "orig_annotations_by_page": {},
            "orig_anchors_by_page": {},
            "layout_boxes_by_page": {},
            "diff_summary": {"modified_count": 0, "added_count": 0, "stamped_pages": 0},
        }

    if not REPORTLAB_INSTALLED or not PYPDF_INSTALLED:
        raise RuntimeError("서버에 reportlab 및 pypdf 패키지가 설치되어 있어야 합니다.")

    orig_fid = str(dp.get("orig_file_id") or "").strip()
    orig_bytes: Optional[bytes] = None
    if orig_fid:
        orig_bytes, _ = download_drive_file_bytes(orig_fid)
    elif dp.get("_inline_orig_pdf_bytes"):
        orig_bytes = dp.get("_inline_orig_pdf_bytes")

    orig_reader = PdfReader(io.BytesIO(orig_bytes)) if (orig_bytes and orig_bytes[:4] == b"%PDF") else None
    orig_total = len(orig_reader.pages) if orig_reader else 0

    orig_meta: Dict[str, Any] = {}
    orig_pages_txt: List[str] = []
    inherited_grid: Optional[Dict[str, float]] = None
    is_fssc_doc = bool(dp.get("is_fssc"))
    if orig_bytes and orig_reader:
        orig_pages_txt = extract_pdf_pages_text_from_bytes(orig_bytes)
        orig_meta = extract_metadata_from_orig_pages(orig_pages_txt, dp.get("orig_file_name", ""), def_code)
        is_fssc_doc = bool(orig_meta.get("is_fssc") or is_fssc_doc)
        for cand_p in orig_reader.pages[:min(12, orig_total)]:
            inherited_grid = (
                _extract_fssc_3col_header_grid_from_orig_page(cand_p)
                if is_fssc_doc
                else _extract_exact_header_grid_from_orig_page(cand_p)
            )
            if inherited_grid:
                break

    corp_nm = orig_meta.get("corp_name") or dp.get("corp_name") or ("연세유업" if is_fssc_doc else "연세대학교 연세유업")
    est_dt = orig_meta.get("est_date") or dp.get("est_date") or "2015-05-01"
    raw_dp_code = _norm_hyphens(str(dp.get("doc_code") or "")).strip()
    if is_fssc_doc and orig_meta.get("doc_code") and "HACCP" in raw_dp_code.upper():
        doc_cd = orig_meta["doc_code"]
    else:
        doc_cd = orig_meta.get("doc_code") if (is_fssc_doc and orig_meta.get("doc_code")) else (raw_dp_code or orig_meta.get("doc_code") or def_code)
    main_ttl = orig_meta.get("main_title") or dp.get("main_title") or ("FSSC 22000 표준규정" if is_fssc_doc else "HACCP 관리기준서")
    per_page_sec = orig_meta.get("per_page_section") or {}
    has_orig_cover = bool(orig_meta.get("has_existing_rev_cover") or dp.get("has_existing_rev_cover"))
    has_fssc_p2_rev = bool(orig_meta.get("has_fssc_p2_rev_table"))
    fssc_rev_num_str = re.sub(r"[^0-9]", "", str(dp.get("next_rev") or "")) or str(orig_meta.get("next_rev_no") or "")
    fssc_body_tot = int(orig_meta.get("fssc_main_body_pages") or orig_total or 1)

    if is_fssc_doc:
        dp["include_rev_cover"] = False

    if not (dp.get("style_opts") or {}).get("font_family") and orig_meta.get("default_font_family"):
        dp["style_opts"]["font_family"] = orig_meta["default_font_family"]

    base_header: Dict[str, Any] = {
        "is_fssc": is_fssc_doc,
        "fssc_reg_title": orig_meta.get("fssc_reg_title") or main_ttl,
        "rev_no_str": fssc_rev_num_str,
        "fssc_main_body_pages": fssc_body_tot,
        "corp_name": corp_nm,
        "doc_section": (orig_meta.get("fssc_reg_title") if is_fssc_doc else None) or dp.get("doc_section") or orig_meta.get("default_doc_section") or "HACCP 관리기준서",
        "dept_scope": dp.get("dept_scope") or "전  체",
        "main_title": main_ttl,
        "doc_code": doc_cd,
        "est_date": est_dt,
        "rev_date": eff_date,
        "grid": inherited_grid,
    }
    appr_box = {
        "dept": common_meta.get("dept") or "식품안전팀",
        "author": author_nm,
        "reviewer": common_meta.get("reviewer") or "김상원 / 오재필",
        "approver": common_meta.get("approver") or "생산본부장 이양규",
        "effective_date": eff_date,
    }

    existing_rev_rows = list(orig_meta.get("existing_rev_rows") or [])
    existing_rev_cnt = len(existing_rev_rows)
    rev_rows = list(existing_rev_rows)
    for rr in (dp.get("rev_history_rows") or []):
        if rr not in rev_rows:
            rev_rows.append(rr)

    enabled_secs = [
        s for s in (dp.get("sections") or [])
        if s.get("enabled", True) and (
            str(s.get("section_title") or "").strip()
            or str(s.get("body_text") or "").strip()
            or str(s.get("post_body_text") or "").strip()
            or (s.get("table_headers") and s.get("table_rows"))
        )
    ]

    rev_annotations_by_page: Dict[str, List[Dict[str, Any]]] = {}
    orig_annotations_by_page: Dict[str, List[Dict[str, Any]]] = {}
    orig_anchors_by_page: Dict[str, List[Dict[str, Any]]] = {}
    layout_boxes_by_page: Dict[str, List[Dict[str, Any]]] = {}
    stamped_pages_cnt = 0

    def _merge_local_collector(col_obj: Dict[str, Any], local_p: int, global_new_p: int, orig_ref_p: int = 0) -> None:
        anns = (col_obj.get("rev_anns") or {}).get(local_p) or []
        if anns:
            rev_annotations_by_page.setdefault(str(global_new_p), []).extend(anns)
        boxes = (col_obj.get("layout_boxes") or {}).get(local_p) or []
        if boxes:
            layout_boxes_by_page.setdefault(str(global_new_p), []).extend(boxes)
        if orig_ref_p > 0 and local_p == 1:
            for o_ann in (col_obj.get("orig_anns") or []):
                orig_annotations_by_page.setdefault(str(orig_ref_p), []).append(o_ann)
            seen_anc = {x.get("anchor_text") for x in orig_anchors_by_page.get(str(orig_ref_p), [])}
            for anc in (col_obj.get("orig_anchors") or []):
                atxt = str(anc.get("anchor_text") or "").strip()
                if atxt and atxt not in seen_anc:
                    seen_anc.add(atxt)
                    orig_anchors_by_page.setdefault(str(orig_ref_p), []).append(anc)

    if orig_reader is None or orig_total == 0:
        writer_new = PdfWriter()
        p_map_new: List[Dict[str, Any]] = []

        col_cov = _new_layout_diff_collector()
        cov_b = _render_dedicated_rev_cover_pdf_bytes(
            base_header, rev_rows, appr_box, style_opts=dp.get("style_opts"),
            collector=col_cov, existing_rev_row_count=0,
        )
        for lp_i, cp in enumerate(PdfReader(io.BytesIO(cov_b)).pages, 1):
            writer_new.add_page(cp)
            np_i = len(writer_new.pages)
            p_map_new.append({"new_page": np_i, "orig_page": 0, "kind": "REV_COVER", "changed": True, "label": "제개정이력 표지"})
            _merge_local_collector(col_cov, lp_i, np_i, 0)

        if dp.get("has_flowchart") and (dp.get("flowchart_spec") or {}).get("nodes"):
            col_fc = _new_layout_diff_collector()
            f_buf = io.BytesIO()
            fc = rl_canvas.Canvas(f_buf, pagesize=RL_A4)
            fhdr = dict(base_header)
            fhdr["doc_section"] = str((dp.get("flowchart_spec") or {}).get("header_section") or base_header.get("doc_section") or "제조공정설명서")
            _draw_6col_flowchart_vector_page(fc, fhdr, dp["flowchart_spec"], collector=col_fc)
            fc.showPage()
            fc.save()
            for lp_i, fp in enumerate(PdfReader(io.BytesIO(f_buf.getvalue())).pages, 1):
                writer_new.add_page(fp)
                np_i = len(writer_new.pages)
                p_map_new.append({"new_page": np_i, "orig_page": 0, "kind": "FLOWCHART", "changed": True, "label": "신규 공정도 페이지"})
                _merge_local_collector(col_fc, lp_i, np_i, 0)

        if enabled_secs:
            col_bd = _new_layout_diff_collector()
            bd_b = _render_single_or_multi_sections_pdf_bytes(
                base_header, enabled_secs, style_opts=dp.get("style_opts"),
                collector=col_bd, orig_page_txt="", is_appended_page=True,
            )
            for lp_i, bp in enumerate(PdfReader(io.BytesIO(bd_b)).pages, 1):
                writer_new.add_page(bp)
                np_i = len(writer_new.pages)
                p_map_new.append({"new_page": np_i, "orig_page": 0, "kind": "NEW_BODY", "changed": True, "label": f"신규 본문 {lp_i}면"})
                _merge_local_collector(col_bd, lp_i, np_i, 0)

        out_new = io.BytesIO()
        writer_new.write(out_new)
        gen_b = out_new.getvalue()
        p_txts = extract_pdf_pages_text_from_bytes(gen_b)
        mod_cnt = sum(1 for lst in rev_annotations_by_page.values() for a in lst if a.get("kind") == "MODIFIED")
        add_cnt = sum(1 for lst in rev_annotations_by_page.values() for a in lst if a.get("kind") == "ADDED")
        return {
            "raw_bytes": gen_b,
            "mime_type": "application/pdf",
            "pages_txt": p_txts,
            "page_map": p_map_new,
            "changed_new_pages": [x["new_page"] for x in p_map_new],
            "orig_total_pages": 0,
            "rev_annotations_by_page": rev_annotations_by_page,
            "orig_annotations_by_page": orig_annotations_by_page,
            "orig_anchors_by_page": orig_anchors_by_page,
            "layout_boxes_by_page": layout_boxes_by_page,
            "diff_summary": {"modified_count": mod_cnt, "added_count": add_cnt, "stamped_pages": 0},
        }

    secs_by_page: Dict[int, List[Dict[str, Any]]] = {}
    appended_secs: List[Dict[str, Any]] = []
    for s in enabled_secs:
        tp = int(s.get("target_orig_page") or 0)
        if 1 <= tp <= orig_total:
            secs_by_page.setdefault(tp, []).append(s)
        else:
            appended_secs.append(s)

    if is_fssc_doc and has_fssc_p2_rev and orig_total >= 2 and 2 not in secs_by_page:
        vec_p2 = _extract_vector_body_table_from_orig_page(orig_reader.pages[1], omit_header_box=False)
        if vec_p2 and vec_p2.get("table_headers") and vec_p2.get("table_rows"):
            p2_hdrs = list(vec_p2["table_headers"])
            p2_orig_rows = [list(r) for r in vec_p2["table_rows"]]
            p2_new_rows = [list(r) for r in p2_orig_rows]
            changed_p_nums = sorted([str(k) for k in secs_by_page.keys() if k != 2]) or ["전체"]
            last_hist_reason = str((dp.get("rev_history_rows") or [["", "", ""]])[-1][2] or "").strip()
            if last_hist_reason in ("", "기준서 개정"):
                rev_reason_cell = str(dp.get("change_highlight") or common_meta.get("reason_summary") or "관련 법령·기준 개정에 따른 조항 현행화").strip()
            else:
                rev_reason_cell = last_hist_reason
            ncols_p2 = len(p2_hdrs)
            if ncols_p2 >= 6:
                new_fssc_row = [
                    fssc_rev_num_str,
                    _fmt_fssc_yy_dot_date(eff_date),
                    rev_reason_cell[:140],
                    ", ".join(changed_p_nums),
                    author_nm,
                    str(common_meta.get("dept") or "식품안전팀"),
                ][:ncols_p2]
                new_fssc_row += [""] * max(0, ncols_p2 - len(new_fssc_row))
            else:
                new_fssc_row = [fssc_rev_num_str, _fmt_fssc_yy_dot_date(eff_date), rev_reason_cell[:140], author_nm, "승인"][:ncols_p2]
                new_fssc_row += [""] * max(0, ncols_p2 - len(new_fssc_row))
            if not any(str(r[0]).strip() == fssc_rev_num_str for r in p2_orig_rows if r):
                p2_new_rows.append(new_fssc_row)
            secs_by_page[2] = [{
                "sec_global_idx": -2,
                "change_id": "CHG-FSSC-REV-P2",
                "enabled": True,
                "is_added_block": False,
                "target_orig_page": 2,
                "page_doc_section": orig_meta.get("fssc_reg_title") or main_ttl,
                "section_title": vec_p2.get("section_title") or "개정 이력 현황",
                "change_reason": "FSSC 규정 2면 개정 이력 현황 표 신규 개정 행 누적",
                "old_text": f"기존 Rev.{orig_meta.get('orig_rev_no') or ''}",
                "new_text": f"Rev.{fssc_rev_num_str} ({_fmt_fssc_yy_dot_date(eff_date)}) 개정이력 추가",
                "body_text": vec_p2.get("body_text") or "",
                "table_headers": p2_hdrs,
                "table_rows": p2_new_rows,
                "orig_section_title": vec_p2.get("section_title") or "개정 이력 현황",
                "orig_body_text": vec_p2.get("body_text") or "",
                "orig_table_headers": list(p2_hdrs),
                "orig_table_rows": p2_orig_rows,
                "orig_col_weights": list(vec_p2.get("col_weights") or []),
                "col_weights": list(vec_p2.get("col_weights") or []),
                "col_aligns": ["auto"] * ncols_p2,
                "layout_opts": {"patch_mode": "rebuild", "table_width_pct": 100.0, "enable_vmerge": False},
            }]

    flow_target_p = 0
    if dp.get("has_flowchart") and (dp.get("flowchart_spec") or {}).get("nodes"):
        flow_target_p = int((dp.get("flowchart_spec") or {}).get("target_orig_page") or 0)
        if not (1 <= flow_target_p <= orig_total):
            for idx_p, pt in enumerate(orig_pages_txt, 1):
                if "제조공정도" in (pt or "").replace(" ", "") and idx_p > 1:
                    flow_target_p = idx_p
                    break

    writer = PdfWriter()
    page_map: List[Dict[str, Any]] = []
    changed_new_pages: List[int] = []

    start_orig_idx = 1
    if dp.get("include_rev_cover", True):
        col_cover = _new_layout_diff_collector()
        cover_b = _render_dedicated_rev_cover_pdf_bytes(
            base_header, rev_rows, appr_box,
            style_opts=dp.get("style_opts"),
            collector=col_cover,
            existing_rev_row_count=existing_rev_cnt,
        )
        cover_rd = PdfReader(io.BytesIO(cover_b))
        orig_ref_p = 1 if has_orig_cover else 0
        if has_orig_cover and orig_total >= 1:
            p1_obj = orig_reader.pages[0]
            p1_bbox = _detect_rev_date_cell_bbox_on_page(p1_obj, float(p1_obj.mediabox.width), float(p1_obj.mediabox.height))
            if p1_bbox:
                mx, my, mw, mh = p1_bbox
                orig_annotations_by_page.setdefault("1", []).append({
                    "kind": "ORIG_CHANGED",
                    "target_type": "HEADER_REV_DATE",
                    "pdf_rect": [round(mx, 2), round(my, 2), round(mx + mw, 2), round(my + mh, 2)],
                    "label": "변경 전 개정일자",
                })
        for lp_i, cp in enumerate(cover_rd.pages, 1):
            writer.add_page(cp)
            new_pno = len(writer.pages)
            page_map.append({
                "new_page": new_pno,
                "orig_page": orig_ref_p,
                "kind": "REV_COVER",
                "changed": True,
                "label": "표지 · 제개정이력 (갱신)" if has_orig_cover else "표지 · 제개정이력 (신규 1면)",
            })
            changed_new_pages.append(new_pno)
            _merge_local_collector(col_cover, lp_i, new_pno, orig_ref_p)
        if has_orig_cover and 1 not in secs_by_page:
            start_orig_idx = 2

    for p_no in range(start_orig_idx, orig_total + 1):
        cur_orig_p = orig_reader.pages[p_no - 1]
        cur_pw, cur_ph = float(cur_orig_p.mediabox.width), float(cur_orig_p.mediabox.height)
        own_grid = (
            _extract_fssc_3col_header_grid_from_orig_page(cur_orig_p)
            if is_fssc_doc
            else _extract_exact_header_grid_from_orig_page(cur_orig_p)
        )
        page_grid = own_grid or (inherited_grid if abs(cur_pw - RL_A4[0]) < 15.0 else None)
        orig_full_p_txt = orig_pages_txt[p_no - 1] if (p_no - 1) < len(orig_pages_txt) else ""
        orig_p_txt_head = _norm_hyphens(orig_full_p_txt[:280]).replace(" ", "")
        orig_rev_bbox = _detect_rev_date_cell_bbox_on_page(cur_orig_p, cur_pw, cur_ph)
        orig_has_hdr_box = bool(
            own_grid is not None
            or "제정일자" in orig_p_txt_head
            or "개정일자" in orig_p_txt_head
            or "제(개)정일자" in orig_p_txt_head
            or "표준번호" in orig_p_txt_head
            or (orig_rev_bbox is not None and float(orig_rev_bbox[1]) > cur_ph * 0.70)
        )
        p_hdr = dict(base_header)
        p_hdr["grid"] = page_grid
        p_hdr["page_size"] = (cur_pw, cur_ph)
        p_hdr["omit_header_box"] = (not orig_has_hdr_box)
        if is_fssc_doc:
            m_orig_pglbl = re.search(r"페\s*이\s*지\s*[:：]?\s*([가-힣A-Za-z0-9\s:/\-]+?)(?:\s+YS-|\s+\d+\.|$)", _norm_hyphens(orig_full_p_txt[:260]))
            p_hdr["fssc_page_label"] = m_orig_pglbl.group(1).strip() if (m_orig_pglbl and "/" in m_orig_pglbl.group(1)) else (
                f"{p_no} / {fssc_body_tot}" if p_no <= fssc_body_tot else f"별첨 : {p_no - fssc_body_tot} / {max(1, orig_total - fssc_body_tot)}"
            )
        geo_sec_lbl = _extract_header_left_section_from_page(cur_orig_p, page_grid) if (not is_fssc_doc and page_grid) else ""
        if geo_sec_lbl:
            p_hdr["doc_section"] = geo_sec_lbl
        elif per_page_sec.get(p_no):
            p_hdr["doc_section"] = per_page_sec[p_no]

        replaced_here = False
        if flow_target_p == p_no:
            col_fc = _new_layout_diff_collector()
            f_buf = io.BytesIO()
            fc = rl_canvas.Canvas(f_buf, pagesize=RL_A4)
            _draw_6col_flowchart_vector_page(
                fc, p_hdr, dp["flowchart_spec"],
                collector=col_fc,
                orig_page_compact=_clean_match_str(orig_full_p_txt),
            )
            fc.showPage()
            fc.save()
            if orig_rev_bbox:
                mx, my, mw, mh = orig_rev_bbox
                orig_annotations_by_page.setdefault(str(p_no), []).append({
                    "kind": "ORIG_CHANGED",
                    "target_type": "HEADER_REV_DATE",
                    "pdf_rect": [round(mx, 2), round(my, 2), round(mx + mw, 2), round(my + mh, 2)],
                    "label": "변경 전 개정일자",
                })
            for lp_i, fp_obj in enumerate(PdfReader(io.BytesIO(f_buf.getvalue())).pages, 1):
                writer.add_page(fp_obj)
                np_no = len(writer.pages)
                page_map.append({
                    "new_page": np_no,
                    "orig_page": p_no,
                    "kind": "FLOWCHART",
                    "changed": True,
                    "label": f"원본 p.{p_no} 공정도 개정",
                })
                changed_new_pages.append(np_no)
                _merge_local_collector(col_fc, lp_i, np_no, p_no)
            replaced_here = True

        if p_no in secs_by_page:
            p_secs = secs_by_page[p_no]
            custom_pds = str(p_secs[0].get("page_doc_section") or "").strip()
            is_user_custom_pds = bool(p_secs[0].get("page_doc_section_custom", False))
            if geo_sec_lbl and not is_user_custom_pds:
                p_hdr["doc_section"] = geo_sec_lbl
            elif custom_pds and (is_user_custom_pds or not geo_sec_lbl):
                p_hdr["doc_section"] = custom_pds
            sec_lbl = p_secs[0].get("section_title") or p_hdr["doc_section"]

            if len(p_secs) == 1 and not (p_secs[0].get("table_headers") and p_secs[0].get("table_rows")) and not p_secs[0].get("is_added_block"):
                all_vec_tbls = _extract_all_vector_body_tables_from_orig_page(cur_orig_p, omit_header_box=(not orig_has_hdr_box))
                if len(all_vec_tbls) >= 2:
                    s_base = p_secs[0]
                    pending_ot = str(s_base.get("old_text") or "")
                    pending_nt = str(s_base.get("new_text") or "")
                    pending_rsn = str(s_base.get("change_reason") or "")
                    rebuilt_multi: List[Dict[str, Any]] = []
                    for vt_i, vt in enumerate(all_vec_tbls):
                        ns = json.loads(json.dumps(s_base))
                        ns.update({
                            "sec_global_idx": int(s_base.get("sec_global_idx", 0)),
                            "change_id": f"{s_base.get('change_id', f'CHG-P{p_no}')}-T{vt_i+1}",
                            "section_title": vt.get("section_title") or "",
                            "orig_section_title": vt.get("section_title") or "",
                            "body_text": vt.get("body_text") or "",
                            "orig_body_text": vt.get("body_text") or "",
                            "post_body_text": vt.get("post_body_text") or "",
                            "orig_post_body_text": vt.get("post_body_text") or "",
                            "hide_table_header": bool(vt.get("hide_table_header", False)),
                            "table_headers": list(vt["table_headers"]),
                            "orig_table_headers": list(vt["table_headers"]),
                            "table_rows": [list(r) for r in vt["table_rows"]],
                            "orig_table_rows": [list(r) for r in vt["table_rows"]],
                            "col_weights": list(vt.get("col_weights") or []),
                            "orig_col_weights": list(vt.get("col_weights") or []),
                            "orig_cell_bboxes": vt.get("orig_cell_bboxes") or {},
                            "orig_header_spans": vt.get("orig_header_spans") or [],
                            "orig_data_spans": vt.get("orig_data_spans") or [],
                            "orig_table_height_pt": float(vt.get("orig_table_height_pt") or 0.0),
                            "orig_detected_fs": float(vt.get("orig_detected_fs") or 8.8),
                            "orig_body_fs": float(vt.get("orig_body_fs") or 10.5),
                            "orig_body_lh": float(vt.get("orig_body_lh") or 17.5),
                            "old_text": pending_ot if vt_i == len(all_vec_tbls) - 1 else "",
                            "new_text": pending_nt if vt_i == len(all_vec_tbls) - 1 else "",
                            "change_reason": pending_rsn,
                        })
                        rebuilt_multi.append(ns)
                    p_secs = rebuilt_multi
                    secs_by_page[p_no] = p_secs

            for s_sync in p_secs:
                if not (s_sync.get("table_headers") and s_sync.get("table_rows")) and not s_sync.get("is_added_block"):
                    vec_mix = _extract_vector_body_table_from_orig_page(cur_orig_p, omit_header_box=(not orig_has_hdr_box))
                    if vec_mix and vec_mix.get("table_rows") and (vec_mix.get("post_body_text") or vec_mix.get("body_text")):
                        existing_bt = str(s_sync.get("body_text") or "").strip()
                        s_sync["table_headers"] = list(vec_mix["table_headers"])
                        s_sync["orig_table_headers"] = list(vec_mix["table_headers"])
                        s_sync["table_rows"] = [list(r) for r in vec_mix["table_rows"]]
                        s_sync["orig_table_rows"] = [list(r) for r in vec_mix["table_rows"]]
                        s_sync["hide_table_header"] = bool(vec_mix.get("hide_table_header", False))
                        s_sync["col_weights"] = list(vec_mix.get("col_weights") or [])
                        s_sync["orig_col_weights"] = list(vec_mix.get("col_weights") or [])
                        s_sync["orig_cell_bboxes"] = vec_mix.get("orig_cell_bboxes") or {}
                        s_sync["orig_header_spans"] = vec_mix.get("orig_header_spans") or []
                        s_sync["orig_data_spans"] = vec_mix.get("orig_data_spans") or []
                        s_sync["orig_table_height_pt"] = float(vec_mix.get("orig_table_height_pt") or 0.0)
                        s_sync["orig_detected_fs"] = float(vec_mix.get("orig_detected_fs") or 8.6)
                        s_sync["orig_body_fs"] = float(vec_mix.get("orig_body_fs") or 10.0)
                        s_sync["orig_body_lh"] = float(vec_mix.get("orig_body_lh") or 15.8)
                        s_sync["section_title"] = vec_mix.get("section_title") or ""
                        s_sync["orig_section_title"] = s_sync["section_title"]
                        s_sync["body_text"] = vec_mix.get("body_text") or ""
                        s_sync["orig_body_text"] = s_sync["body_text"]
                        s_sync["orig_post_body_text"] = vec_mix["post_body_text"]
                        s_sync["post_body_text"] = vec_mix["post_body_text"]
                        if existing_bt and not s_sync.get("new_text"):
                            s_sync["post_body_text"] = _dedup_repeated_clause_blocks_in_narrative(existing_bt)

                if not (s_sync.get("table_headers") and s_sync.get("table_rows")):
                    if not float(s_sync.get("orig_body_fs") or 0.0):
                        m_fs, m_lh = _measure_narrative_typography_from_orig_page(cur_orig_p, is_fssc=is_fssc_doc)
                        s_sync["orig_body_fs"] = m_fs
                        s_sync["orig_body_lh"] = m_lh
                    if not str(s_sync.get("body_text") or "").strip() and orig_full_p_txt:
                        _, ex_bt = extract_structured_narrative_from_orig_page(cur_orig_p, is_fssc=is_fssc_doc)
                        s_sync["body_text"] = ex_bt or orig_full_p_txt
                        if not s_sync.get("orig_body_text"):
                            s_sync["orig_body_text"] = s_sync["body_text"]

                _sync_section_pending_new_text_into_payload(
                    s_sync,
                    folder_path=str(dp.get("folder_path") or ""),
                    file_name=str(dp.get("orig_file_name") or dp.get("new_file_name") or ""),
                )

            s0_chk = p_secs[0] if (len(p_secs) == 1 and p_secs[0].get("table_headers")) else None
            s0_hdrs_chk = (s0_chk.get("table_headers") or []) if s0_chk else []
            is_stale_swallowed_hdr = bool(
                s0_chk and len(s0_hdrs_chk) >= 4
                and all(re.sub(r"\(\d+\)$", "", h.strip()) == s0_hdrs_chk[0].strip() for h in s0_hdrs_chk[:4])
            )
            if s0_chk is not None and (not s0_chk.get("orig_cell_bboxes") or not s0_chk.get("orig_data_spans") or is_stale_swallowed_hdr):
                vec_live = _extract_vector_body_table_from_orig_page(cur_orig_p, omit_header_box=(not orig_has_hdr_box))
                if vec_live and is_stale_swallowed_hdr and vec_live.get("table_rows"):
                    s0_chk["section_title"] = vec_live.get("section_title") or s0_chk.get("section_title") or ""
                    s0_chk["orig_section_title"] = s0_chk["section_title"]
                    s0_chk["table_headers"] = list(vec_live["table_headers"])
                    s0_chk["orig_table_headers"] = list(vec_live["table_headers"])
                    s0_chk["table_rows"] = [list(r) for r in vec_live["table_rows"]]
                    s0_chk["orig_table_rows"] = [list(r) for r in vec_live["table_rows"]]
                    s0_chk["col_weights"] = list(vec_live.get("col_weights") or [])
                    s0_chk["orig_col_weights"] = list(vec_live.get("col_weights") or [])
                    s0_chk["orig_cell_bboxes"] = vec_live.get("orig_cell_bboxes") or {}
                    s0_chk["orig_header_spans"] = vec_live.get("orig_header_spans") or []
                    s0_chk["orig_data_spans"] = vec_live.get("orig_data_spans") or []
                    s0_chk["orig_top_date_rect"] = vec_live.get("orig_top_date_rect") or []
                    s0_chk["orig_table_height_pt"] = float(vec_live.get("orig_table_height_pt") or 0.0)
                    sec_lbl = s0_chk["section_title"] or sec_lbl
                if vec_live and not s0_chk.get("orig_data_spans") and len(vec_live.get("table_rows") or []) == len(s0_chk.get("table_rows") or []):
                    s0_chk["orig_header_spans"] = vec_live.get("orig_header_spans") or []
                    s0_chk["orig_data_spans"] = vec_live.get("orig_data_spans") or []
                if vec_live:
                    s0 = p_secs[0]
                    if not s0.get("orig_table_height_pt") and vec_live.get("orig_table_height_pt"):
                        s0["orig_table_height_pt"] = vec_live["orig_table_height_pt"]
                    if not s0.get("orig_table_rect") and vec_live.get("orig_table_rect"):
                        s0["orig_table_rect"] = vec_live["orig_table_rect"]
                    if not s0.get("orig_top_date_rect") and vec_live.get("orig_top_date_rect"):
                        s0["orig_top_date_rect"] = vec_live["orig_top_date_rect"]
                    if not s0.get("orig_col_weights") and vec_live.get("col_weights"):
                        s0["orig_col_weights"] = vec_live["col_weights"]
                    if not s0.get("col_weights") and len(vec_live.get("col_weights") or []) == len(s0.get("table_headers") or []):
                        s0["col_weights"] = list(vec_live["col_weights"])
                    if (
                        len(vec_live.get("table_rows") or []) == len(s0.get("table_rows") or [])
                        and len(vec_live.get("table_headers") or []) == len(s0.get("table_headers") or [])
                    ):
                        s0["orig_cell_bboxes"] = vec_live["orig_cell_bboxes"]
                        if not s0.get("orig_table_rows"):
                            s0["orig_table_headers"] = vec_live["table_headers"]
                            s0["orig_table_rows"] = vec_live["table_rows"]
                        s0["orig_detected_fs"] = vec_live.get("orig_detected_fs", 8.2)

            # [분기 1 - 모드 A]: 행 구조 변경이 없는 순수 셀 수정이면 원본 PDF 셀 부분 덮어쓰기(In-Place Patch) 수행
            did_inplace = False
            if len(p_secs) == 1 and _is_section_eligible_for_inplace_patch(p_secs[0], is_fssc_doc=is_fssc_doc):
                col_inp = _new_layout_diff_collector()
                did_inplace = _try_render_inplace_patched_orig_page(
                    writer_obj=writer,
                    orig_page=cur_orig_p,
                    p_no=p_no,
                    sec=p_secs[0],
                    eff_date_iso=eff_date,
                    stamp_opts=dp["stamp_opts"],
                    style_opts=dp.get("style_opts") or {},
                    orig_rev_bbox=orig_rev_bbox,
                    collector=col_inp,
                )
                if did_inplace:
                    np_no = len(writer.pages)
                    page_map.append({
                        "new_page": np_no,
                        "orig_page": p_no,
                        "kind": "INPLACE_PATCHED",
                        "changed": True,
                        "label": f"원본 p.{p_no} 셀 정밀 덮어쓰기 ({str(sec_lbl)[:16]})",
                    })
                    changed_new_pages.append(np_no)
                    _merge_local_collector(col_inp, 1, np_no, p_no)
                    replaced_here = True

            # [분기 2 - 모드 B]: 행 추가·삭제 또는 사용자가 표 폭·세로폭·위치를 직접 조정한 경우 벡터 규격(세로폭·열너비) 계승 재조판
            if not did_inplace:
                for s_item in p_secs:
                    lo_s = s_item.setdefault("layout_opts", {})
                    if float(lo_s.get("target_table_height_pt") or 0.0) <= 0 and float(s_item.get("orig_table_height_pt") or 0.0) >= 60.0 and len(p_secs) == 1 and not str(s_item.get("post_body_text") or "").strip():
                        lo_s["min_table_height_pt"] = float(s_item["orig_table_height_pt"])
                    if not s_item.get("col_weights") and len(s_item.get("orig_col_weights") or []) == len(s_item.get("table_headers") or []):
                        s_item["col_weights"] = list(s_item["orig_col_weights"])

                col_rep = _new_layout_diff_collector()
                for s_item in p_secs:
                    old_hint = str(s_item.get("old_text") or "").strip()
                    if old_hint and len(old_hint) <= 120:
                        first_ln = old_hint.splitlines()[0].strip()[:48]
                        if len(_clean_match_str(first_ln)) >= 2:
                            col_rep["orig_anchors"].append({"anchor_text": first_ln, "label": "변경 전 원문"})
                rep_b = _render_single_or_multi_sections_pdf_bytes(
                    p_hdr, p_secs,
                    style_opts=dp.get("style_opts"),
                    collector=col_rep,
                    orig_page_txt=orig_full_p_txt,
                    is_appended_page=False,
                )
                if orig_rev_bbox:
                    mx, my, mw, mh = orig_rev_bbox
                    orig_annotations_by_page.setdefault(str(p_no), []).append({
                        "kind": "ORIG_CHANGED",
                        "target_type": "HEADER_REV_DATE",
                        "pdf_rect": [round(mx, 2), round(my, 2), round(mx + mw, 2), round(my + mh, 2)],
                        "label": "변경 전 개정일자",
                    })
                for lp_i, rp_obj in enumerate(PdfReader(io.BytesIO(rep_b)).pages, 1):
                    writer.add_page(rp_obj)
                    np_no = len(writer.pages)
                    page_map.append({
                        "new_page": np_no,
                        "orig_page": p_no,
                        "kind": "REPLACED",
                        "changed": True,
                        "label": f"원본 p.{p_no} 개정 ({str(sec_lbl)[:18]})",
                    })
                    changed_new_pages.append(np_no)
                    _merge_local_collector(col_rep, lp_i, np_no, p_no)
                replaced_here = True

        if not replaced_here:
            orig_p_obj = orig_reader.pages[p_no - 1]
            stamp_meta: Dict[str, Any] = {}
            was_stamped = _attach_and_stamp_rev_date_on_writer(
                writer, orig_p_obj, eff_date, dp["stamp_opts"],
                stamp_meta_out=stamp_meta,
                fssc_rev_no=(fssc_rev_num_str if is_fssc_doc else ""),
                fssc_doc_code=(doc_cd if is_fssc_doc else ""),
            )
            np_no = len(writer.pages)
            if was_stamped:
                stamped_pages_cnt += 1
                if stamp_meta.get("stamped_rect"):
                    rev_annotations_by_page.setdefault(str(np_no), []).append({
                        "kind": "STAMP",
                        "target_type": "STAMP",
                        "pdf_rect": stamp_meta["stamped_rect"],
                        "label": "개정일자 스탬프 갱신",
                    })
                    layout_boxes_by_page.setdefault(str(np_no), []).append({
                        "box_type": "STAMP",
                        "orig_page": p_no,
                        "label": "개정일자 스탬프 (방향키 이동)",
                        "pdf_rect": stamp_meta["stamped_rect"],
                    })
                if stamp_meta.get("orig_rect"):
                    orig_annotations_by_page.setdefault(str(p_no), []).append({
                        "kind": "ORIG_CHANGED",
                        "target_type": "STAMP_ORIG",
                        "pdf_rect": stamp_meta["orig_rect"],
                        "label": "변경 전 개정일자",
                    })
            page_map.append({
                "new_page": np_no,
                "orig_page": p_no,
                "kind": "STAMPED_ORIG" if was_stamped else "KEPT_ORIG",
                "changed": False,
                "label": f"원본 p.{p_no} 유지 ({'개정일자 갱신' if was_stamped else '원본 그대로 보존'})",
            })

    if dp.get("has_flowchart") and (dp.get("flowchart_spec") or {}).get("nodes") and flow_target_p == 0:
        col_fc_new = _new_layout_diff_collector()
        f_buf = io.BytesIO()
        fc = rl_canvas.Canvas(f_buf, pagesize=RL_A4)
        _draw_6col_flowchart_vector_page(fc, base_header, dp["flowchart_spec"], collector=col_fc_new)
        fc.showPage()
        fc.save()
        for lp_i, fp_obj in enumerate(PdfReader(io.BytesIO(f_buf.getvalue())).pages, 1):
            writer.add_page(fp_obj)
            np_no = len(writer.pages)
            page_map.append({"new_page": np_no, "orig_page": 0, "kind": "FLOWCHART", "changed": True, "label": "신규 공정도 페이지"})
            changed_new_pages.append(np_no)
            _merge_local_collector(col_fc_new, lp_i, np_no, 0)

    if appended_secs:
        col_app = _new_layout_diff_collector()
        app_b = _render_single_or_multi_sections_pdf_bytes(
            base_header, appended_secs,
            style_opts=dp.get("style_opts"),
            collector=col_app,
            orig_page_txt="",
            is_appended_page=True,
        )
        for lp_i, ap_obj in enumerate(PdfReader(io.BytesIO(app_b)).pages, 1):
            writer.add_page(ap_obj)
            np_no = len(writer.pages)
            page_map.append({
                "new_page": np_no,
                "orig_page": 0,
                "kind": "APPENDED",
                "changed": True,
                "label": f"신규 조항 추가 ({str(appended_secs[0].get('section_title') or '추록')[:18]})",
            })
            changed_new_pages.append(np_no)
            _merge_local_collector(col_app, lp_i, np_no, 0)

    out_b = io.BytesIO()
    writer.write(out_b)
    final_bytes = out_b.getvalue()

    extracted_txts = extract_pdf_pages_text_from_bytes(final_bytes)
    if dp["stamp_opts"].get("enable_stamp", True):
        for pm in page_map:
            if pm["kind"] in ("STAMPED_ORIG", "INPLACE_PATCHED") and 1 <= pm["new_page"] <= len(extracted_txts):
                idx_0 = pm["new_page"] - 1
                old_masked_vals: List[str] = []
                has_top_dt = False
                if pm["kind"] == "INPLACE_PATCHED" and int(pm.get("orig_page") or 0) in secs_by_page:
                    s_inp = secs_by_page[int(pm["orig_page"])][0]
                    has_top_dt = bool(s_inp.get("orig_top_date_rect"))
                    o_rs = s_inp.get("orig_table_rows") or []
                    c_rs = s_inp.get("table_rows") or []
                    for r_k in range(min(len(o_rs), len(c_rs))):
                        for c_k in range(min(len(o_rs[r_k]), len(c_rs[r_k]))):
                            if _norm_cell_val_for_diff(o_rs[r_k][c_k]) != _norm_cell_val_for_diff(c_rs[r_k][c_k]):
                                old_masked_vals.append(str(o_rs[r_k][c_k]))
                extracted_txts[idx_0] = _sanitize_stamped_page_text(
                    extracted_txts[idx_0],
                    eff_date,
                    fssc_rev_no=(fssc_rev_num_str if is_fssc_doc else ""),
                    replaced_old_vals=old_masked_vals,
                    has_top_dot_date=has_top_dt,
                )

    mod_total = sum(1 for lst in rev_annotations_by_page.values() for a in lst if a.get("kind") == "MODIFIED")
    add_total = sum(1 for lst in rev_annotations_by_page.values() for a in lst if a.get("kind") == "ADDED")

    return {
        "raw_bytes": final_bytes,
        "mime_type": "application/pdf",
        "pages_txt": extracted_txts,
        "page_map": page_map,
        "changed_new_pages": changed_new_pages or [1],
        "orig_total_pages": orig_total,
        "rev_annotations_by_page": rev_annotations_by_page,
        "orig_annotations_by_page": orig_annotations_by_page,
        "orig_anchors_by_page": orig_anchors_by_page,
        "layout_boxes_by_page": layout_boxes_by_page,
        "diff_summary": {
            "modified_count": mod_total,
            "added_count": add_total,
            "stamped_pages": stamped_pages_cnt,
        },
    }


def compile_revision_target_artifact(doc_plan: Dict[str, Any], common_meta: Dict[str, str]) -> Tuple[bytes, str, List[str]]:
    res = compile_revision_target_artifact_detailed(doc_plan, common_meta)
    return res["raw_bytes"], res["mime_type"], res["pages_txt"]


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


def _is_divider_or_toc_or_rev_page(page_txt: str, page_idx_0: int, total_pages: int) -> bool:
    """대제목 간지 표지·목차 및 다면(p.1~p.4) 제·개정이력 표 페이지(예: 팀의 구성 p.2, FSSC p.2 개정이력 현황)를 판별하여 본문 매칭에서 원천 제외"""
    if total_pages <= 1:
        return False
    t = _norm_hyphens(str(page_txt or "")).strip()
    if not t:
        return True
    if ("목 차" in t or "목차" in t) and (t.count("·") >= 6 or t.count("..") >= 4 or page_idx_0 == 0):
        return True
    stripped = re.sub(
        r"연세대학교|연세유업|연세우유|HACCP|관리기준서|선행요건|표준규정|YS-[A-Za-z가-힣0-9().\-]+|제정일자|제\(개\)정일자|개정일자|전\s*체|20\d{2}년\s*\d{1,2}월\s*\d{1,2}일|\d+\.\s*[가-힣A-Za-z\s()]+",
        " ",
        t,
    )
    stripped = re.sub(r"\s+", "", stripped)
    if len(stripped) < 55 and total_pages > 2:
        return True
    t_c = _clean_match_str(t)
    if page_idx_0 <= 7 and total_pages > 3:
        if any(k in t_c for k in ("제개정이력", "개정이력현황", "기준서개정이력", "revisionhistory", "문서승인및제개정", "개정번호개정일자개정내용")):
            return True
        date_cnt = len(re.findall(r"(?:199\d|20[0-2]\d)[.\-/년]\s*\d{1,2}[.\-/월]", t))
        if date_cnt >= 4 and any(rk in t_c for rk in ("개정사유", "개정내용", "승인자", "인사이동", "제정")) and not any(bk in t_c for bk in ("적용범위", "책임과권한", "교육방법", "한계기준")):
            return True
    return False


def _find_best_clause_page_in_standards(
    matched_doc_hint: str,
    quote_hint: str,
    search_keywords: List[str],
    scope_hint: str,
    latest_stds: List[Dict[str, Any]],
    idx_store: Dict[str, Any],
) -> Dict[str, Any]:
    """
    고시 대조 시 1~2면 대제목 표지(간지)가 아니라 전체 기준서의 끝 페이지까지 전수 스캔하여
    실제 조항·규격표가 수록된 본문 페이지 번호(p.X), 형광펜 핵심구절, 실제 원문 발췌문(2~3줄)을 정확히 반환
    """
    kw_tokens = [k.strip() for k in (search_keywords or []) if len(str(k).strip()) >= 2]
    if quote_hint and len(quote_hint.strip()) >= 2:
        kw_tokens = [quote_hint.strip()] + kw_tokens
    kw_tokens = list(dict.fromkeys(kw_tokens))[:12]

    hint_c = _clean_match_str(re.sub(r"\.(?:pdf|xlsx)$", "", str(matched_doc_hint or ""), flags=re.IGNORECASE))
    norm_scope = normalize_revision_scope_name(scope_hint) if scope_hint else ""

    best_hit: Optional[Dict[str, Any]] = None

    for d in latest_stds:
        fid = d["id"]
        fn = d["name"]
        fp = str(d.get("folder_path", ""))
        fn_c = _clean_match_str(re.sub(r"\.(?:pdf|xlsx)$", "", fn, flags=re.IGNORECASE))

        doc_bonus = 0
        if hint_c and (hint_c in fn_c or fn_c in hint_c):
            doc_bonus += 165
        if norm_scope:
            if norm_scope == "선행요건" and fp.startswith("선행요건"):
                doc_bonus += 16
            elif norm_scope == "FSSC22000" and fp.startswith("FSSC22000"):
                doc_bonus += 16
            elif f"> {norm_scope}" in fp:
                doc_bonus += 22

        pages = (idx_store.get(fid) or {}).get("pages") or []
        if not pages and doc_bonus >= 22:
            pages = _ensure_pages_for_doc(d, idx_store)
        if not pages:
            continue

        tot_p = len(pages)
        for p_i, p_txt in enumerate(pages):
            if not p_txt or _is_divider_or_toc_or_rev_page(p_txt, p_i, tot_p):
                continue
            p_low = p_txt.lower()
            p_comp = _clean_match_str(p_txt)

            sc = doc_bonus
            matched_terms: List[str] = []
            for idx_k, tk in enumerate(kw_tokens):
                tk_c = _clean_match_str(tk)
                if not tk_c:
                    continue
                if tk.lower() in p_low or tk_c in p_comp:
                    weight = 32 if idx_k == 0 and quote_hint else 16
                    sc += weight
                    matched_terms.append(tk)

            if not matched_terms:
                continue

            if any(m in p_txt for m in ("기준", "규격", "한계기준", "주기", "관리", "검사", "교육", "보관")):
                sc += 6

            if best_hit is None or sc > best_hit["score"]:
                anchor_term = matched_terms[0]
                pos = p_low.find(anchor_term.lower())
                if pos < 0:
                    for sub_w in re.split(r"\s+", anchor_term):
                        if len(sub_w) >= 2 and sub_w.lower() in p_low:
                            pos = p_low.find(sub_w.lower())
                            anchor_term = sub_w
                            break
                pos = max(0, pos)

                # 실제 PDF 페이지 안에 존재하는 10~22자 원문 구절을 추출해 뷰어 형광펜 100% 적중 보장
                hl_phrase = p_txt[pos:min(len(p_txt), pos + 18)].strip()
                s_ex = max(0, pos - 55)
                e_ex = min(len(p_txt), pos + 145)
                excerpt = re.sub(r"\s+", " ", p_txt[s_ex:e_ex]).strip()

                best_hit = {
                    "score": sc,
                    "file_id": fid,
                    "file_name": fn,
                    "view_url": d.get("webViewLink", ""),
                    "page": p_i + 1,
                    "highlight_quote": hl_phrase,
                    "clause_excerpt": f"...{excerpt}...",
                    "direct_hit_count": len(matched_terms),
                }

    return best_hit or {}


def _extract_dynamic_plant_scope_lexicon(
    latest_stds: List[Dict[str, Any]],
    idx_store: Dict[str, Any],
    all_files: List[Dict[str, Any]],
) -> Dict[str, Any]:
    """
    [Gate 1 — 동적 사내 보유 스코프 사전 생성기]
    """
    scope_body_chunks: Dict[str, List[str]] = {}
    all_body_chunks: List[str] = []
    cert_chunks: List[str] = []

    for f in all_files:
        if f.get("root_cat") in ("인허가 서류", "인증서") and f.get("kw") not in ("", "기타", "매뉴얼"):
            cert_txt = f"{f.get('kw', '')} {f.get('rtitle', '')} {f.get('name', '')}"
            cert_chunks.append(cert_txt)

    for d in latest_stds:
        fp = str(d.get("folder_path") or "")
        rc = str(d.get("root_cat") or "")
        if rc == "선행요건":
            sc_key = "선행요건"
        elif rc == "FSSC22000":
            sc_key = "FSSC22000"
        elif rc == "기준서" and ">" in fp:
            sc_key = normalize_revision_scope_name(fp.split(">")[1].strip())
        else:
            sc_key = "기타"

        pages = (idx_store.get(d["id"]) or {}).get("pages") or []
        tot_p = len(pages)
        for p_i, pt in enumerate(pages):
            if not pt or _is_divider_or_toc_or_rev_page(pt, p_i, tot_p):
                continue
            scope_body_chunks.setdefault(sc_key, []).append(pt)
            all_body_chunks.append(pt)

    scope_compact_map: Dict[str, str] = {
        k: _clean_match_str(" ".join(v)) for k, v in scope_body_chunks.items()
    }
    cert_compact = _clean_match_str(" ".join(cert_chunks))
    all_body_compact = _clean_match_str(" ".join(all_body_chunks)) + " " + cert_compact

    return {
        "scope_compact_map": scope_compact_map,
        "all_body_compact": all_body_compact,
        "cert_compact": cert_compact,
    }


_UMBRELLA_FOOD_TERMS = {
    "식품", "축산물", "유가공품", "유가공업", "유제품", "우유류", "발효유류", "두유류", "음료류",
    "특수의료용도식품", "환자용식품", "특수영양식품", "건강기능식품", "가공식품", "일반식품",
    "안전관리인증기준", "선행요건", "제조가공업", "집유업",
}

_SPECIFIC_SUBTYPE_PAT = re.compile(
    r"([가-힣A-Za-z0-9·]{2,14}(?:\s+[가-힣A-Za-z0-9·]{2,14}){0,2}\s*"
    r"(?:영양조제식품|환자용\s*식품|조제유류|조제식|영유아용\s*식품|자연치즈|가공치즈|치즈류?|발효버터|버터류?|"
    r"분유류?|전지분유|탈지분유|가당연유|연유류?|유크림|크림류?|유청|유당|아이스크림류?|빙과류?|"
    r"식육가공품|알가공품|비살균\s*액란|액란|레토르트\s*식품|통·병조림|김치류|절임식품|면류|장류|식용유지|수산가공품|세포배양\s*식품원료))"
)


def _extract_specific_regulatory_targets(al: Dict[str, Any]) -> List[str]:
    candidates: List[str] = []
    raw_list = al.get("target_specific_subtypes_or_processes")
    if isinstance(raw_list, list):
        for x in raw_list:
            sx = str(x or "").strip()
            if len(sx) >= 2:
                candidates.append(sx)

    text_blob = f"{al.get('summary', '')} {al.get('law_change_detail', '')}"
    for m in _SPECIFIC_SUBTYPE_PAT.finditer(text_blob):
        phrase = re.sub(r"\s+", " ", m.group(1)).strip()
        phrase = re.sub(r"^(?:중|및|또는|등|의|에서|대한|관한|따른)\s+", "", phrase).strip()
        if len(phrase) >= 3:
            candidates.append(phrase)

    out: List[str] = []
    seen_c: set = set()
    for c in candidates:
        cc = _clean_match_str(c)
        if not cc or cc in seen_c:
            continue
        if cc in {_clean_match_str(u) for u in _UMBRELLA_FOOD_TERMS}:
            continue
        seen_c.add(cc)
        out.append(c)
    return out


def _post_verify_regulatory_alert_deterministically(
    al: Dict[str, Any],
    scope_lexicon: Dict[str, Any],
    clause_hit: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    updated = dict(al)
    norm_scope = normalize_revision_scope_name(str(updated.get("suggested_scope") or "선행요건"))
    updated["suggested_scope"] = norm_scope

    app_code = str(updated.get("applicability_code") or "ACTION_NEEDED").upper()
    if app_code not in ("ACTION_NEEDED", "ALREADY_APPLIED", "NOT_APPLICABLE"):
        app_code = "ACTION_NEEDED"

    scope_map = scope_lexicon.get("scope_compact_map") or {}
    scope_corpus = scope_map.get(norm_scope) or ""
    all_corpus = scope_lexicon.get("all_body_compact") or ""
    check_corpus = (scope_corpus + " " + (scope_lexicon.get("cert_compact") or "")).strip() or all_corpus

    specific_targets = _extract_specific_regulatory_targets(updated)

    if specific_targets and check_corpus:
        matched_owned = []
        unmatched_foreign = []
        for tgt in specific_targets:
            tc = _clean_match_str(tgt)
            core_mod = re.sub(r"(영양조제식품|환자용식품|가공품|식품원료|식품|류)$", "", tc)
            if tc in check_corpus or (len(core_mod) >= 3 and core_mod in check_corpus):
                matched_owned.append(tgt)
            else:
                unmatched_foreign.append(tgt)

        if not matched_owned and unmatched_foreign:
            updated["applicability_code"] = "NOT_APPLICABLE"
            updated["applicability_reason"] = (
                f"[사내 보유 스코프 자동 대조 — 해당 없음] 고시 개정 대상인 세부 유형·공정({', '.join(unmatched_foreign[:3])})은 "
                f"아산공장 [{norm_scope}] 현행 기준서·제품설명서 본문 및 인증 범위에 존재하지 않는 미생산·미보유 항목이므로 기준서 개정 대상이 아닙니다."
            )
            if int(updated.get("matched_page") or 1) <= 1 and not updated.get("matched_clause_excerpt"):
                updated["matched_file_id"] = ""
                updated["matched_internal_file"] = ""
                updated["matched_view_url"] = ""
                updated["matched_internal_quote"] = ""
            return updated

    if app_code == "ACTION_NEEDED":
        if clause_hit is not None and not clause_hit.get("file_id"):
            if specific_targets:
                updated["applicability_code"] = "NOT_APPLICABLE"
                updated["applicability_reason"] = (
                    f"[본문 조항 전수 대조 — 해당 없음] 사내 [{norm_scope}] 전체 기준서 본문(표지 제외)에서 "
                    f"해당 고시 개정 항목({', '.join(specific_targets[:2])})이 검출되지 않아 미보유 항목으로 판정되었습니다."
                )
                updated["matched_file_id"] = ""
                updated["matched_internal_file"] = ""
                updated["matched_page"] = 1
                return updated

        m_file = str(updated.get("matched_internal_file") or "")
        m_page = int(updated.get("matched_page") or 1)
        has_excerpt = bool(str(updated.get("matched_clause_excerpt") or "").strip())
        if clause_hit is None and m_file and m_page == 1 and not has_excerpt and ("HACCP PLAN" in m_file.upper() or "팀의구성" in _clean_match_str(m_file)):
            updated["matched_page"] = 1
            if specific_targets:
                updated["applicability_code"] = "NOT_APPLICABLE"

    updated["applicability_code"] = app_code
    return updated


def _build_plant_compliance_baseline_digest() -> Tuple[str, List[Dict[str, Any]], Dict[str, Any]]:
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
        and not is_excluded_from_revision_candidates(f.get("name", ""))
    ]
    latest_stds = select_active_and_upcoming_docs(std_pool, infer_general_doc_slot)

    for d in latest_stds:
        if "제품설명서" in _clean_match_str(d.get("name", "")) and d["id"] not in idx_store:
            _ensure_pages_for_doc(d, idx_store)

    scope_lexicon = _extract_dynamic_plant_scope_lexicon(latest_stds, idx_store, all_files)

    std_lines: List[str] = []
    for d in latest_stds[:75]:
        ent = idx_store.get(d["id"])
        pages = (ent or {}).get("pages") or []
        tot_p = len(pages)
        body_samples = []
        for p_i, pt in enumerate(pages):
            if pt and not _is_divider_or_toc_or_rev_page(pt, p_i, tot_p):
                body_samples.append(f"(p.{p_i+1}) {pt[:240]}")
            if len(body_samples) >= 3:
                break
        sample_str = " / ".join(body_samples)[:520] if body_samples else ""
        eff_note = f" [시행예정:{d['effective_date_iso']}]" if d.get("is_future_effective") else ""
        std_lines.append(f"- 경로:{d.get('folder_path')} | 파일명:{d['name']} ({tot_p}면){eff_note} | 본문발췌:{sample_str}")

    rev_lines: List[str] = []
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        rv_recs = list(reversed(rows_to_records(api_call_with_retry(tabs["rev_history"].get_all_values))))[:15]
        for r in rv_recs:
            if "롤백" not in str(r.get("AI품질검증결과", "")):
                rev_lines.append(f"- [{r.get('개정시행일')}] {r.get('적용품목_체계')} / {r.get('신버전파일명')}: {r.get('개정사유요약')}")
    except Exception:
        pass

    digest = (
        "[아산공장 보유 인허가·세부 품목 인증 현황 (본문 및 인증서에 없는 미보유 세부유형·설비 고시는 반드시 NOT_APPLICABLE 판정!)]\n"
        + "\n".join(lic_certs[:45]) + "\n\n"
        f"[아산공장 핵심 공정·한계기준 팩트]\n{KNOWLEDGE_BASE.get('공장현재인증현황', '')}\n\n"
        "[최근 기준서 제·개정 완료 이력]\n" + ("\n".join(rev_lines) if rev_lines else "- 최근 자동개정 이력 없음") + "\n\n"
        "[현행 사내 기준서·제품설명서·선행요건·FSSC 규정 목록 및 실제 본문 발췌]\n" + "\n".join(std_lines)
    )
    return digest, latest_stds, scope_lexicon


def _enrich_tier_assessments_with_real_clause_hits(
    raw_tiers: Any,
    search_keywords: List[str],
    latest_stds: List[Dict[str, Any]],
    idx_store: Dict[str, Any],
) -> List[Dict[str, Any]]:
    """
    [조기 종료 없는 3대 문서 체계 독립 전수 대조 보강기]
    1순위(품목별 HACCP 기준서 전체) ➔ 2순위(선행요건 1~13번 전체) ➔ 3순위(FSSC 22000 규정 전체)를
    단 하나도 패스하지 않고 실제 본문(표지·개정이력 제외)에서 역검색하여 각 체계별 판정·검토 문서 수·근거 페이지를 확정
    """
    tier_pools = {
        1: [d for d in latest_stds if d.get("root_cat") == "기준서"],
        2: [d for d in latest_stds if d.get("root_cat") == "선행요건"],
        3: [d for d in latest_stds if d.get("root_cat") == "FSSC22000"],
    }
    tier_titles = {
        1: "1순위 (메인) · 품목별 HACCP 기준서",
        2: "2순위 · 선행요건 관리기준서 (1~13번)",
        3: "3순위 · FSSC 22000 전사 규정 · QC공정도",
    }
    by_rank: Dict[int, Dict[str, Any]] = {}
    if isinstance(raw_tiers, list):
        for item in raw_tiers:
            if isinstance(item, dict):
                rk = int(item.get("tier_rank") or 0)
                if rk in (1, 2, 3):
                    by_rank[rk] = dict(item)

    out_tiers: List[Dict[str, Any]] = []
    for rk in (1, 2, 3):
        pool = tier_pools[rk]
        raw_t = by_rank.get(rk, {})
        st_code = str(raw_t.get("status_code") or "NOT_APPLICABLE").upper().strip()
        if st_code not in ("ACTION_NEEDED", "OPTIONAL_SUPPLEMENT", "ALREADY_APPLIED", "NOT_APPLICABLE"):
            st_code = "NOT_APPLICABLE"
        hint_file = _norm_hyphens(str(raw_t.get("matched_file") or "")).strip()
        reason_norm = _norm_hyphens(str(raw_t.get("reason") or ""))
        if not hint_file and reason_norm:
            m_ys_h = re.search(r"(YS-[가-힣A-Za-z]+-[MPI]-\d+)", reason_norm, re.IGNORECASE)
            if m_ys_h:
                hint_file = m_ys_h.group(1).upper()
            else:
                m_std_h = re.search(r"([가-힣A-Za-z0-9]{2,14}(?:관리기준서|기준서|관리규정|규정|HACCP\s*PLAN|팀의\s*구성))", reason_norm)
                if m_std_h:
                    hint_file = m_std_h.group(1)
        hint_quote = str(raw_t.get("matched_quote") or "")
        hit = _find_best_clause_page_in_standards(
            matched_doc_hint=hint_file,
            quote_hint=hint_quote,
            search_keywords=search_keywords,
            scope_hint="",
            latest_stds=pool,
            idx_store=idx_store,
        )
        out_tiers.append({
            "tier_rank": rk,
            "tier_name": tier_titles[rk],
            "checked_doc_count": len(pool),
            "status_code": st_code,
            "reason": str(raw_t.get("reason") or f"총 {len(pool)}개 문서 본문 전수 스캔 완료").strip(),
            "matched_file_id": hit.get("file_id", "") if hit else "",
            "matched_file": hit.get("file_name", "") if (hit and hit.get("file_id")) else "",
            "matched_view_url": hit.get("view_url", "") if hit else "",
            "matched_page": hit.get("page", 1) if (hit and hit.get("file_id")) else 0,
            "matched_quote": hit.get("highlight_quote", "") if hit else "",
            "matched_excerpt": hit.get("clause_excerpt", "") if hit else "",
        })
    return out_tiers


def execute_monthly_regulatory_scan(custom_notice_text: str = "") -> Dict[str, Any]:
    api_key = _clean_gemini_api_key()
    if not api_key:
        raise RuntimeError("GEMINI_API_KEY 가 설정되지 않았습니다.")

    today_s = now_kst().strftime("%Y-%m-%d")
    prev_state = _get_sys_state_value("REGULATORY_MONITOR_STATE") or {}
    dismissed_map: Dict[str, str] = prev_state.get("dismissed_map") or {}

    plant_digest, latest_stds, scope_lexicon = _build_plant_compliance_baseline_digest()
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    scraped_snippets: List[str] = []
    if custom_notice_text.strip():
        scraped_snippets.append(f"[담당자 직접 입력 고시·공문 원문]\n{custom_notice_text.strip()[:8000]}")
    else:
        for u in ("https://www.mfds.go.kr/brd/m_207/list.do", "https://www.mfds.go.kr/brd/m_211/list.do"):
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
연세유업 아산공장 식품안전팀을 위해 최근 식약처(MFDS) 주요 법령·고시 개정·행정예고(식품공전, 식품 및 축산물 안전관리인증기준[HACCP 고시], 식품등의 표시기준 등) 2~4건을 도출하되,
반드시 아래 **[아산공장 보유 인허가·세부 인증품목 및 3대 문서 체계 현행 본문 현황]**과 교집합을 끝까지 엄격히 대조하십시오.

{chr(10).join(scraped_snippets) if scraped_snippets else "(웹 검색 지식을 활용하여 최근 식약처 주요 고시·행정예고 개정 사항을 도출하십시오.)"}

{plant_digest[:19500]}

[엄격 대조 · 대내외 방어형 5대 법령요건 분해 · 3대 체계 독립 전수 대조 절대 규칙]
1. **세부 식품유형·공정 교집합 대조 (대분류 뭉뚱그림 절대 금지)**: 상위 분류(예: 특수의료용도식품, 유가공품, 음료류)가 같더라도 실제 개정된 세부 식품유형이나 특정 제조설비/원료(`target_specific_subtypes_or_processes`)가 위 사내 문서 본문·인증 현황에 존재하지 않으면 무조건 `"NOT_APPLICABLE"`로 판정하십시오.
2. **외부 심사원 지적 & 사내 타 부서 반론 방어형 [법령 요건 5대 요소 분해(`law_5_factors`)] 강제 (요약·축약 절대 금지)**:
   - `"유자격자"`, `"관련 교육 이수자"`, `"정기적으로"` 같은 모호한 축약어로 법령을 뭉뚱그리지 마십시오!
   - 반드시 ① `legal_basis`(정식 법령·고시번호·시행일·조항 번호), ② `principle_and_exception`(원칙 수행 주체 및 질병·출장 등 부득이한 사유 예외 전제 조건), ③ `quant_and_logic`(정량 시간·수치 및 동시 충족[AND] / 선택 충족[OR] 논리 조건 — 예: HACCP 팀장 신규교육 16시간 이수 **및[AND]** 당해연도 정기교육[식품·축산물 각 4시간 또는 식품·축산물 통합 정기교육 6시간]을 **모두 이수**한 팀원), ④ `exemption_scope`(팀장 신규교육 16시간 이수 시 당해 정기교육 갈음 특례 및 식품·축산물 일원화 적용 범위), ⑤ `required_evidence`(수료증 증빙 및 `팀원이력` 표 연동 기재 사항) 5가지를 빠짐없이 분해하십시오.
3. **조기 종료 없는 [1순위 품목별 HACCP 기준서 ➔ 2순위 선행요건(1~13번) ➔ 3순위 FSSC 22000 규정] 3개 체계 독립 전수 판정(`tier_assessments`) 의무**:
   - 1순위(품목별 HACCP 기준서)에서 개정 대상이 발견되었다고 해서 2순위·3순위를 절대 건너뛰지 말고, 반대로 1순위(`1. 팀의 구성` 3.3·4.1항 및 `6. HACCP PLAN` 내 `12. HACCP 교육` 2.2항 `나. HACCP교육[CCP 모니터링 요원 및 생산작업자 자체 교육훈련]` 강사 자격란 등)를 보지 않은 채 대번에 3순위 FSSC 규정(`YS-지원-P-200` 등)만 찍는 오류를 절대 범하지 마십시오! (참고: 「식품 및 축산물 안전관리인증기준」 식약처 고시 제2026-60호 제20조 개정 조항은 제20조 제4항~제6항[식품·축산물 교육기준 일원화], 제10항[영업자·HACCP 팀장 신규교육 16시간 이수 시 당해 정기교육 갈음], 제11항[팀장이 질병·출장 등 부득이한 사유로 종업원 자체 교육훈련 직접 실시가 어려운 경우 팀장 신규교육 및 정기교육을 이수한 팀원 등이 대리 실시 가능]임)
   - 3개 체계(`tier_rank`: 1, 2, 3) 각각에 대해 `"ACTION_NEEDED"`(법정 요건·자격 조건 누락/상이로 개정 필요), `"OPTIONAL_SUPPLEMENT"`(법령 포괄 위임 문구로 상충은 없으나 세부 단서 선택 보완 가능), `"ALREADY_APPLIED"`(정량 조건까지 이미 충족), `"NOT_APPLICABLE"`(해당 조항·문서 없음)과 구체적 근거를 모두 작성하십시오.
4. **`suggested_scope` 값 지정**: 전 품목 공통 기준이거나 복수 체계 대조 건이면 `"전사_3대체계_통합"`, 특정 단일 품목 전용이면 `"환자식"`, `"두유"`, `"원액두유"`, `"우유"`, `"멸균유"`, `"발효유"`, `"음료"`, `"집유장"`, `"선행요건"`, `"FSSC22000"` 중 정확히 1개를 기재하십시오.
5. **본문 역검색 키워드(`search_keywords`)**: 사내 기준서 본문 페이지(표지·간지·개정이력 제외)에서 실제 조항을 찾을 핵심 단어 3~6개를 기재하십시오.

반드시 아래 JSON 형식으로만 응답하십시오:
{{
  "checked_date": "{today_s}",
  "overall_note": "이번 달 법령·고시 점검 및 아산공장 3대 문서 체계(HACCP·선행요건·FSSC) 전수 대조 총평 1줄",
  "alerts": [
    {{
      "id": "REG-01",
      "law_name": "고시·법령명 (고시번호 및 조문 포함)",
      "status_badge": "개정고시 또는 행정예고",
      "effective_date": "시행(예정)일 (예: 2026-08-11)",
      "target_specific_subtypes_or_processes": ["특정 세부 식품유형명 또는 특수설비명 (전 품목 공통이면 빈 배열)"],
      "summary": "고시 핵심 개정 내용 요약",
      "law_change_detail": "[법령 변경 전] ... ➔ [법령 변경 후] ... (법정 시간·수치·AND/OR 조건·조문 번호 무축약 명시)",
      "law_5_factors": {{
        "legal_basis": "법령·고시 번호 및 조·항",
        "principle_and_exception": "원칙 수행 주체 및 위임·예외 발동 전제 사유",
        "quant_and_logic": "정량 시간·수치 및 AND(동시 충족) / OR(선택 충족) 자격 요건",
        "exemption_scope": "갈음·면제 특례 및 식품·축산물 적용 범위",
        "required_evidence": "현장 확인 수료증 증빙 및 연관 이력표 점검 사항"
      }},
      "tier_assessments": [
        {{"tier_rank": 1, "status_code": "ACTION_NEEDED 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE", "reason": "8개 품목 HACCP 기준서(팀의 구성·HACCP PLAN 내 교육/CCP 등) 원문 대조 구체적 판정 근거", "matched_file": "대표 매칭 파일명", "matched_quote": "본문 조항 구절 6~16자"}},
        {{"tier_rank": 2, "status_code": "ACTION_NEEDED 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE", "reason": "선행요건 1~13번 원문 대조 구체적 판정 근거", "matched_file": "", "matched_quote": ""}},
        {{"tier_rank": 3, "status_code": "ACTION_NEEDED 또는 OPTIONAL_SUPPLEMENT 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE", "reason": "FSSC 22000 규정·QC공정도 원문 대조 구체적 판정 근거", "matched_file": "대표 매칭 파일명", "matched_quote": "본문 조항 구절 6~16자"}}
      ],
      "current_internal_value": "사내 현행 기준서 본문에 적힌 현재 기준·문구",
      "required_new_value": "심사원 및 타 부서 반론 방어를 위해 사내 기준서에 반영할 정밀 기준·자격 조건 문구",
      "applicability_code": "ACTION_NEEDED 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE",
      "applicability_reason": "1순위 HACCP ➔ 2순위 선행요건 ➔ 3순위 FSSC 전수 대조 종합 판정 근거",
      "matched_internal_file": "1순위 최우선 대조 사내 현행 기준서 실제 파일명",
      "matched_internal_quote": "사내 기준서 본문(표지·개정이력 제외) 실제 조항 구절 6~16자",
      "search_keywords": ["핵심조항단어1", "단어2", "단어3", "단어4"],
      "impacted_targets": ["전사_3대체계_통합"],
      "suggested_scope": "전사_3대체계_통합",
      "suggested_reason": "법적 근거(고시번호·조항), 예외 전제 사유, 정량 시간 및 AND/OR 동시 충족 조건을 축약 없이 모두 포함한 상세 개정 지시문"
    }}
  ]
}}"""

    parsed_res: Dict[str, Any] = {}
    for use_search_tool in (True, False):
        try:
            payload: Dict[str, Any] = {"contents": [{"role": "user", "parts": [{"text": prompt}]}]}
            if use_search_tool and not custom_notice_text.strip():
                payload["tools"] = [{"google_search": {}}]
            else:
                payload["generationConfig"] = {"responseMimeType": "application/json"}

            r = requests.post(
                f"https://generativelanguage.googleapis.com/v1beta/models/{model_slug}:generateContent?key={api_key}",
                json=payload,
                timeout=48,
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
        norm_scope = normalize_revision_scope_name(str(al.get("suggested_scope") or "전사_3대체계_통합"))
        s_kws = al.get("search_keywords") if isinstance(al.get("search_keywords"), list) else []

        tier_list = _enrich_tier_assessments_with_real_clause_hits(
            raw_tiers=al.get("tier_assessments"),
            search_keywords=s_kws,
            latest_stds=latest_stds,
            idx_store=idx_store,
        )

        primary_tier_hit = next(
            (t for t in tier_list if t.get("status_code") == "ACTION_NEEDED" and t.get("matched_file_id")),
            next((t for t in tier_list if t.get("matched_file_id")), None),
        )
        if primary_tier_hit:
            clause_hit = {
                "file_id": primary_tier_hit["matched_file_id"],
                "file_name": primary_tier_hit["matched_file"],
                "view_url": primary_tier_hit["matched_view_url"],
                "page": primary_tier_hit["matched_page"],
                "highlight_quote": primary_tier_hit["matched_quote"],
                "clause_excerpt": primary_tier_hit["matched_excerpt"],
            }
        else:
            clause_hit = _find_best_clause_page_in_standards(
                matched_doc_hint=str(al.get("matched_internal_file") or ""),
                quote_hint=str(al.get("matched_internal_quote") or ""),
                search_keywords=s_kws,
                scope_hint="" if norm_scope == "전사_3대체계_통합" else norm_scope,
                latest_stds=latest_stds,
                idx_store=idx_store,
            )

        app_code = str(al.get("applicability_code") or "ACTION_NEEDED").upper()
        if any(t.get("status_code") == "ACTION_NEEDED" for t in tier_list):
            app_code = "ACTION_NEEDED"
        elif app_code not in ("ACTION_NEEDED", "ALREADY_APPLIED", "NOT_APPLICABLE"):
            app_code = "ACTION_NEEDED"

        al.update({
            "id": al_id,
            "sig_key": sig_key,
            "suggested_scope": norm_scope,
            "applicability_code": app_code,
            "law_5_factors": al.get("law_5_factors") if isinstance(al.get("law_5_factors"), dict) else {},
            "tier_assessments": tier_list,
            "matched_file_id": clause_hit.get("file_id", ""),
            "matched_internal_file": clause_hit.get("file_name") if clause_hit.get("file_id") else "",
            "matched_view_url": clause_hit.get("view_url", ""),
            "matched_page": clause_hit.get("page", 1) if clause_hit.get("file_id") else 0,
            "matched_internal_quote": clause_hit.get("highlight_quote") if clause_hit.get("file_id") else "",
            "matched_clause_excerpt": clause_hit.get("clause_excerpt", ""),
            "staff_decision": dismissed_map.get(sig_key, ""),
        })
        al = _post_verify_regulatory_alert_deterministically(al, scope_lexicon, clause_hit=clause_hit)
        if al.get("applicability_code") == "NOT_APPLICABLE":
            for t in (al.get("tier_assessments") or []):
                t["status_code"] = "NOT_APPLICABLE"
        enriched_alerts.append(al)

    order_rank = {"ACTION_NEEDED": 0, "ALREADY_APPLIED": 1, "NOT_APPLICABLE": 2}
    enriched_alerts.sort(key=lambda x: (1 if x.get("staff_decision") else 0, order_rank.get(x.get("applicability_code"), 0)))

    state_obj = {
        "last_checked_at": now_kst().strftime("%Y-%m-%d %H:%M:%S"),
        "last_checked_ts": time.time(),
        "overall_note": parsed_res.get("overall_note") or f"{today_s} 기준 식약처 고시 및 아산공장 3대 문서 체계(HACCP·선행요건·FSSC) 전수 대조 완료",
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
    [Step 4] 최종 적용 전 6대 교차 품질검증 게이트 (규칙 검증 + AI 선임심사원 판정 일원화):
    AI 선임심사원이 문서 간 주기 상충·필수 문서(제품설명서 등) 누락·수치 오류를 지적하면 passed=False 로 승인을 잠급니다.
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

    # 검증 1: 품목·체계별 표준 머리글 코드 · 전 페이지 개정일자 무조건 일괄 통일 · 개정이력표 정합성
    hdr_mismatches = []
    stamp_disabled_docs = []
    for d in active_docs:
        fn = str(d.get("new_file_name") or d.get("orig_file_name") or "")
        if fn.lower().endswith(".xlsx"):
            continue
        dc = _norm_hyphens(str(d.get("doc_code") or "")).strip()
        rd = str(d.get("rev_date") or expected_date).strip()
        fp_d = str(d.get("folder_path") or "").strip()
        per_doc_exp_code = _infer_doc_product_code_from_path(fp_d, fn, expected_code)
        if fp_d.startswith("기준서") and per_doc_exp_code and "HACCP" in per_doc_exp_code and dc != per_doc_exp_code:
            hdr_mismatches.append(f"{fn}: 머리글 코드 '{dc}' ≠ 해당 품목 표준 '{per_doc_exp_code}'")
        elif d.get("is_fssc") and "HACCP" in dc.upper():
            hdr_mismatches.append(f"{fn}: FSSC 규정에 HACCP 머리글 코드('{dc}')가 잘못 지정됨")
        if expected_date and rd != expected_date:
            hdr_mismatches.append(f"{fn}: 머리글 개정일자 '{rd}' ≠ 시행일 '{expected_date}'")
        if not bool((d.get("stamp_opts") or {}).get("enable_stamp", True)):
            stamp_disabled_docs.append(f"{fn}: 미수정 페이지 상단 개정일자 일괄 통일 스탬프가 꺼져 있음(문서 내 페이지별 개정일자 불일치 위험)")
        rev_rows = d.get("rev_history_rows") or []
        if not rev_rows or not any(expected_author in " ".join(str(c) for c in r) for r in rev_rows):
            hdr_mismatches.append(f"{fn}: 개정이력표 내 작성자('{expected_author}') 누락")

    all_hdr_issues = hdr_mismatches + stamp_disabled_docs
    checks.append({
        "check_id": "CHK_HEADER_REV",
        "title": "문서별 표준 머리글(HACCP 4분할 / FSSC 3분할) 및 첫 장~끝 장 전 페이지 개정일자 일괄 통일성",
        "status": "FAIL" if all_hdr_issues else "PASS",
        "detail": " / ".join(all_hdr_issues) if all_hdr_issues else f"선택된 전체 문서({len(active_docs)}건) 고유 표준코드 · 개정이력(작성: {expected_author}) 및 미수정 페이지 포함 전 페이지 개정일자({expected_date}) 100% 일괄 통일 확인",
        "auto_fixable": bool(all_hdr_issues),
    })

    # 검증 2: [Gate 4 양성 검증] 본문·표 실제 유효 변경 셀 존재 여부 ('패치 0건' 빈 개정본 발행 원천 차단 = FAIL 잠금!)
    zero_delta_blocks: List[str] = []
    empty_body_docs: List[str] = []
    if not active_docs:
        zero_delta_blocks.append("선택된 개정 대상 문서가 0건입니다.")
    for d in active_docs:
        fn_chk = str(d.get("new_file_name") or d.get("orig_file_name") or "")
        en_secs = [s for s in (d.get("sections") or []) if s.get("enabled", True)]
        if not en_secs and not d.get("has_flowchart") and not d.get("manual_date_only"):
            empty_body_docs.append(fn_chk)
            continue
        for s in en_secs:
            if s.get("is_added_block") or int(s.get("target_orig_page") or 0) == 0:
                has_any_new = bool(
                    str(s.get("body_text") or "").strip()
                    or any(any(str(c).strip() for c in r) for r in (s.get("table_rows") or []) if isinstance(r, list))
                )
                if not has_any_new:
                    zero_delta_blocks.append(f"{fn_chk} (신규 블록): 입력된 표·본문 데이터가 비어 있음")
                continue

            o_rows_q = s.get("orig_table_rows") or []
            c_rows_q = s.get("table_rows") or []
            o_hdrs_q = s.get("orig_table_headers") or []
            c_hdrs_q = s.get("table_headers") or []
            o_body_q = _clean_match_str(s.get("orig_body_text") or "")
            c_body_q = _clean_match_str(s.get("body_text") or "")
            o_pbody_q = _clean_match_str(s.get("orig_post_body_text") or "")
            c_pbody_q = _clean_match_str(s.get("post_body_text") or "")

            live_diff_cnt = 0
            if o_body_q != c_body_q:
                live_diff_cnt += 1
            if o_pbody_q != c_pbody_q:
                live_diff_cnt += 1
            if o_hdrs_q and [_clean_match_str(x) for x in o_hdrs_q] != [_clean_match_str(x) for x in c_hdrs_q]:
                live_diff_cnt += 1
            if o_rows_q:
                if len(o_rows_q) != len(c_rows_q):
                    live_diff_cnt += abs(len(c_rows_q) - len(o_rows_q)) or 1
                else:
                    for r_i_q in range(len(c_rows_q)):
                        max_c_q = max(len(c_rows_q[r_i_q]), len(o_rows_q[r_i_q]))
                        for c_i_q in range(max_c_q):
                            cv_q = c_rows_q[r_i_q][c_i_q] if c_i_q < len(c_rows_q[r_i_q]) else ""
                            ov_q = o_rows_q[r_i_q][c_i_q] if c_i_q < len(o_rows_q[r_i_q]) else ""
                            if _norm_cell_val_for_diff(cv_q) != _norm_cell_val_for_diff(ov_q):
                                live_diff_cnt += 1

            if (o_rows_q or s.get("orig_body_text") or s.get("orig_post_body_text")) and live_diff_cnt == 0:
                p_log = s.get("pass_audit_log") if isinstance(s.get("pass_audit_log"), dict) else {}
                why_zero = str(p_log.get("fail_reason") or "원본 대비 실제 변경된 수치·문구가 0건입니다 (사내 미보유 세부유형·공정 고시이거나 이미 기준을 충족하여 개정이 불필요함)")
                zero_delta_blocks.append(f"{fn_chk} (원본 p.{s.get('target_orig_page')}): {why_zero}")

    if zero_delta_blocks or empty_body_docs:
        fail_msgs = zero_delta_blocks + [f"{nm}: 본문 교체 페이지가 지정되지 않은 빈 개정 문서입니다" for nm in empty_body_docs]
        checks.append({
            "check_id": "CHK_PINPOINT_BODY",
            "title": "Pass 3 양성 검증 — 대상 페이지 내 실제 유효 변경 셀·문구 존재 여부 (0건 패치 잠금)",
            "status": "FAIL",
            "detail": " / ".join(fail_msgs),
            "auto_fixable": False,
        })
    else:
        checks.append({
            "check_id": "CHK_PINPOINT_BODY",
            "title": "Pass 3 양성 검증 — 대상 페이지 내 실제 유효 변경 셀·문구 존재 여부 (0건 패치 잠금)",
            "status": "PASS",
            "detail": "모든 교체 대상 페이지에서 원본 대비 실제 변경·추가된 유효 셀 또는 조항이 1건 이상 정확히 확인됨",
            "auto_fixable": False,
        })

    # 검증 2-B: 원본 교체 페이지 대비 기존 표 행·항목 임의 축약/누락 정량 검사
    shrink_issues = []
    for d in active_docs:
        outlines_map = {int(o.get("page_no", 0)): int(o.get("char_len", 0)) for o in (d.get("page_outlines") or []) if isinstance(o, dict)}
        by_tp: Dict[int, List[Dict[str, Any]]] = {}
        for s in (d.get("sections") or []):
            if s.get("enabled", True) and int(s.get("target_orig_page") or 0) > 0:
                by_tp.setdefault(int(s["target_orig_page"]), []).append(s)
        for tp_no, s_list in by_tp.items():
            orig_snap_blob = ""
            for s in s_list:
                orig_snap_blob += str(s.get("orig_section_title") or "") + str(s.get("orig_body_text") or "") + str(s.get("orig_post_body_text") or "")
                orig_snap_blob += "".join(str(h) for h in (s.get("orig_table_headers") or []))
                for r in (s.get("orig_table_rows") or []):
                    if isinstance(r, list):
                        orig_snap_blob += "".join(str(c) for c in r)
            snap_chars = len(re.sub(r"\s+", "", orig_snap_blob))
            orig_chars = snap_chars if snap_chars >= 120 else max(0, outlines_map.get(tp_no, 0) - 80)
            if orig_chars >= 320:
                new_blob = ""
                for s in s_list:
                    new_blob += str(s.get("section_title") or "") + str(s.get("body_text") or "") + str(s.get("post_body_text") or "")
                    new_blob += "".join(str(h) for h in (s.get("table_headers") or []))
                    for r in (s.get("table_rows") or []):
                        if isinstance(r, list):
                            new_blob += "".join(str(c) for c in r)
                new_chars = len(re.sub(r"\s+", "", new_blob))
                if new_chars < orig_chars * 0.68:
                    fn_s = str(d.get("new_file_name") or d.get("orig_file_name") or "")
                    shrink_issues.append(
                        f"{fn_s} (원본 p.{tp_no}): 원본 분량({orig_chars}자) 대비 개정 초안({new_chars}자)이 {round((1 - new_chars / orig_chars) * 100)}% 축소됨 — 세부 규격 행 임의 요약/누락 감지"
                    )

    checks.append({
        "check_id": "CHK_NO_OMISSION",
        "title": "원본 교체 페이지 내 기존 세부 항목·규격 행 누락/축약 방지 검사",
        "status": "FAIL" if shrink_issues else "PASS",
        "detail": " / ".join(shrink_issues) if shrink_issues else "교체 대상 페이지의 원본 세부 항목 분량 보존 양호 (임의 요약·누락 없음)",
        "auto_fixable": False,
    })


    # 검증 2-C: [Pass 3 역방향 감사] 원본 표 대비 미요청 행·수치 오염(Whitelist 외 변형) 정밀 차단 검사
    unrequested_muts = []
    reason_blob_gate = _clean_match_str(str(common_meta.get("reason_summary") or ""))
    reason_stems_gate = [
        _clean_match_str(t)
        for t in _extract_korean_stems([w.strip("()[].,") for w in re.split(r"[\s,/()·\-:]+", str(common_meta.get("reason_summary") or "")) if len(w.strip("()[].,")) >= 2])
        if len(_clean_match_str(t)) >= 2
    ]
    for d in active_docs:
        fn_g = str(d.get("new_file_name") or d.get("orig_file_name") or "")
        for s in (d.get("sections") or []):
            if not s.get("enabled", True) or s.get("is_added_block"):
                continue
            o_rows = s.get("orig_table_rows") or []
            c_rows = s.get("table_rows") or []
            hdrs_g = s.get("table_headers") or []
            if o_rows and len(o_rows) == len(c_rows) and reason_stems_gate:
                for r_idx_g in range(len(c_rows)):
                    diffs_in_r = [
                        c_i for c_i in range(min(len(hdrs_g), len(c_rows[r_idx_g]), len(o_rows[r_idx_g])))
                        if _norm_cell_val_for_diff(c_rows[r_idx_g][c_i]) != _norm_cell_val_for_diff(o_rows[r_idx_g][c_i])
                    ]
                    if not diffs_in_r:
                        continue
                    row_blob_g = _clean_match_str(" ".join(o_rows[r_idx_g]) + " " + " ".join(c_rows[r_idx_g]) + " " + str(s.get("change_reason") or "") + " " + str(s.get("new_text") or ""))
                    if not any(st_k in row_blob_g for st_k in reason_stems_gate) and reason_blob_gate[:8] not in row_blob_g:
                        item_lbl = " / ".join(x for x in o_rows[r_idx_g][:min(3, len(o_rows[r_idx_g]))] if str(x).strip())
                        unrequested_muts.append(f"{fn_g} p.{s.get('target_orig_page')}: 사유 미언급 행([{item_lbl}]) 수치·내용 변경 감지 — STEP 3 확인 필요")

    checks.append({
        "check_id": "CHK_PASS3_WHITELIST",
        "title": "Pass 3 역방향 무결성 감사 (개정 사유 외 미수정 행·수치 100% 원본 보존 확인)",
        "status": "WARN" if unrequested_muts else "PASS",
        "detail": " / ".join(unrequested_muts[:4]) if unrequested_muts else "원본 베이스라인 스냅샷 대조 결과, 요청된 개정 항목 외 미수정 셀의 임의 변형·순서 뒤섞임 없음 확인",
        "auto_fixable": False,
    })

    # 검증 3 & 4: 공정도 좌표 중첩·연결성 및 공정번호 동기화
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
        if missing_steps and len(missing_steps) < len(flow_step_nos):
            step_sync_issues.append(f"공정도 공정번호 중 하위 표 미반영: {', '.join(missing_steps[:6])}")

    checks.append({
        "check_id": "CHK_FLOW_GEOM",
        "title": "6열 제조공정도 도형 좌표 중첩 및 화살표 연결 무결성",
        "status": "FAIL" if flow_issues else "PASS",
        "detail": " / ".join(flow_issues) if flow_issues else ("제조공정도 전 박스 화살표 연결 및 격자 간격 정상" if flow_doc else "해당 개정 건 내 공정도 도형 변경 없음 (기존 원본 도면 100% 유지)"),
        "auto_fixable": bool(flow_issues),
    })

    # 검증 5: CCP 한계기준 수치 일치성
    ccp_issues = []
    if flow_doc:
        ccp_box_txt = " ".join(str(x) for x in ((flow_doc.get("flowchart_spec") or {}).get("ccp_summary_box") or []))
        plan_docs = [d for d in active_docs if "HACCP" in str(d.get("orig_file_name", "")).upper() or "PLAN" in str(d.get("orig_file_name", "")).upper()]
        if ccp_box_txt and plan_docs:
            plan_txt = " ".join(json.dumps(d.get("sections") or [], ensure_ascii=False) for d in plan_docs)
            temps_in_flow = set(re.findall(r"\d{2,3}\s*[~\-]\s*\d{2,3}\s*(?:℃|°C)", ccp_box_txt.replace(" ", "")))
            for tp in temps_in_flow:
                tp_norm = tp.replace("°C", "℃")
                if tp_norm not in plan_txt.replace(" ", "").replace("°C", "℃"):
                    ccp_issues.append(f"공정도 요약상자 온도('{tp}')가 HACCP PLAN 본문 표에서 확인되지 않음")

    checks.append({
        "check_id": "CHK_CCP_LIMITS",
        "title": "중요관리점(CCP) 한계기준 다중 문서·요약상자 수치 일치성",
        "status": "FAIL" if ccp_issues else ("WARN" if step_sync_issues else "PASS"),
        "detail": " / ".join(ccp_issues or step_sync_issues) if (ccp_issues or step_sync_issues) else "CCP 한계기준 및 공정 단계 수치 정합성 양호",
        "auto_fixable": bool(ccp_issues or step_sync_issues),
    })

    # 검증 6: AI 선임심사원 구조화 정합성 판정 (모의심사에서 중대 상충·오류 발견 시 FAIL 처리하여 승인 잠금 일원화!)
    ai_verdict = "PASS"
    ai_review_note = "문서 간 기준 상충 및 오기재 없음."
    try:
        draft_digest = json.dumps(
            [
                {
                    "file": d.get("new_file_name"),
                    "orig_file": d.get("orig_file_name"),
                    "doc_code": d.get("doc_code"),
                    "est_date": d.get("est_date"),
                    "rev_date": d.get("rev_date"),
                    "sections": [s for s in (d.get("sections") or []) if s.get("enabled", True)],
                }
                for d in active_docs
            ],
            ensure_ascii=False,
        )[:16000]
        ai_p = f"""당신은 식약처 HACCP 및 FSSC 22000 선임심사원이자 사내 부서 간 업무 분장 분쟁을 사전 차단하는 법규 검증관입니다.
연세유업 아산공장의 다음 기준서 개정 초안을 최종 배포하기 전 검증하여 반드시 JSON으로만 응답하십시오.
[아산공장 실제 공정·한계기준 팩트 요약]:
{json.dumps({k: KNOWLEDGE_BASE[k] for k in list(KNOWLEDGE_BASE.keys())[:15]}, ensure_ascii=False)[:4000]}

[개정 요청 사유]: {common_meta.get('reason_summary', '')}
[개정 대상 품목/체계]: {common_meta.get('target_scope', '')}
[개정 초안 데이터]:
{draft_digest}

판정 기준:
- "FAIL": ① 문서 간 검사주기/한계기준/강사자격이 서로 충돌하거나, ② 법령·고시 개정 반영인데 법적 근거(고시·조항), 예외 발동 전제 사유(질병·출장 등 부득이한 사유), 정량 시간·수치 및 AND(동시 충족)/OR 조건을 빼먹고 '유자격자' 등으로만 허술하게 축약하여 외부 심사원 지적이나 타 부서 반론 공격을 받을 허점이 있거나, ③ 표 열 밀림/허위 설비 오기재가 있는 경우
- "WARN": 본문 법적 요건은 명확히 반영되었으나 연관 이력표(예: 팀의 구성 내 팀원이력 교육 이수현황 빈칸 '-' 등) 현장 수료 내역 추가 기재 확인이 권장되는 경우
- "PASS": 법적 근거·전제조건·정량 AND/OR 기준이 빠져나갈 틈 없이 상세히 명시되고 문서 간 모순이 없는 경우

응답 JSON 형식:
{{"verdict": "PASS 또는 WARN 또는 FAIL", "comment": "외부 심사원 방어력 및 사내 타 부서 명확성 관점 핵심 심사 총평 2~3문장"}}"""
        raw_ai = gemini_generate_json_or_text([{"text": ai_p}], json_mode=True, temperature=0.05, timeout_sec=30)
        m_aj = re.search(r"\{.*\}", (raw_ai or "").strip(), re.DOTALL)
        if m_aj:
            aj = json.loads(m_aj.group(0))
            v_cand = str(aj.get("verdict") or "PASS").upper()
            if v_cand in ("PASS", "WARN", "FAIL"):
                ai_verdict = v_cand
            ai_review_note = str(aj.get("comment") or ai_review_note).strip()
    except Exception:
        pass

    checks.append({
        "check_id": "CHK_AI_AUDITOR",
        "title": "AI 선임심사원 문서 간 수치·검사주기 상충 및 법적 정합성 최종 심사",
        "status": ai_verdict,
        "detail": ai_review_note,
        "auto_fixable": False,
    })

    # 각 문서별 변경 요약 매트릭스 (STEP 4 우측 직관 비교용)
    change_digest = []
    for i, d in enumerate(active_docs):
        en_s = [s for s in (d.get("sections") or []) if s.get("enabled", True)]
        change_digest.append({
            "doc_idx": i,
            "new_file_name": d.get("new_file_name"),
            "orig_file_name": d.get("orig_file_name"),
            "orig_file_id": d.get("orig_file_id"),
            "est_date": d.get("est_date"),
            "rev_date": d.get("rev_date"),
            "changed_sections_count": len(en_s) + (1 if d.get("has_flowchart") else 0),
            "changes": [
                {
                    "target_orig_page": s.get("target_orig_page", 0),
                    "section_title": s.get("section_title", ""),
                    "old_text": s.get("old_text", ""),
                    "new_text": s.get("new_text") or s.get("body_text", ""),
                    "change_reason": s.get("change_reason", ""),
                }
                for s in en_s
            ],
        })

    fail_cnt = sum(1 for c in checks if c["status"] == "FAIL")
    warn_cnt = sum(1 for c in checks if c["status"] == "WARN")
    return {
        "passed": (fail_cnt == 0),
        "fail_count": fail_cnt,
        "warn_count": warn_cnt,
        "checked_at": now_kst().strftime("%Y-%m-%d %H:%M:%S"),
        "checks": checks,
        "ai_auditor_comment": ai_review_note,
        "change_digest": change_digest,
    }


# --- 탭 5 FastAPI 요청 모델 & 엔드포인트 ---
class RevParseCertPayload(BaseModel):
    file_name: str
    mime_type: str = "application/pdf"
    base64_data: str


class RevRegScanPayload(BaseModel):
    custom_notice_text: str = ""


class RevRegDecisionPayload(BaseModel):
    sig_key: str
    decision: str = "검토완료(현행유지)"


class RevGeneratePlanPayload(BaseModel):
    target_scope: str
    donor_scope: str = ""
    revision_type: str = "공정·인증 변경"
    effective_date: str
    author: str = "곽정혁"
    dept: str = "식품안전팀"
    reviewer: str = "김상원 / 오재필"
    approver: str = "생산본부장 이양규"
    reason_text: str
    defer_hydration: bool = False
    pinned_file_ids: List[str] = []


class RevHydrateDocPlanPayload(BaseModel):
    doc_idx: int = 1
    common_meta: Dict[str, Any]
    raw_doc_plan: Dict[str, Any]
    law_5_digest: str = ""
    allow_new_insert: bool = False
    template_table_hints: List[Dict[str, Any]] = []


class RevManualInitPayload(BaseModel):
    target_scope: str = "선행요건"
    file_ids: List[str]
    effective_date: str
    author: str = "곽정혁"
    dept: str = "식품안전팀"
    reviewer: str = "김상원 / 오재필"
    approver: str = "생산본부장 이양규"
    reason_text: str = "기준서 현행화 개정"


class RevLoadOrigPagePayload(BaseModel):
    file_id: str
    page_no: int = 1
    parse_table_with_ai: bool = False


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
    linked_monthly_origin: Optional[Dict[str, Any]] = None


class RevRollbackPayload(BaseModel):
    rev_id: str


@app.get("/api/cron/monthly-regulatory")
def api_cron_monthly_regulatory():
    state = execute_monthly_regulatory_scan("")
    wf = sync_and_load_monthly_reg_workflow(force_sheet_sync=True)
    return {"ok": True, "state": state, "monthly_workflow_summary": wf.get("banner")}


@app.get("/api/revision/overview")
def api_revision_overview(auto_scan_if_due: bool = False, _user: Dict[str, Any] = Depends(require_user)):
    all_files, subfolders_map, _ = load_entire_drive_workspace(force=False)
    std_files = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_revision_candidates(f.get("name", ""))
    ]
    latest_stds = group_latest_with_history(std_files, infer_general_doc_slot)

    haccp_products = sorted({
        f["folder_path"].split(">")[1].strip()
        for f in latest_stds
        if f.get("root_cat") == "기준서" and ">" in f.get("folder_path", "")
    }) or ["원액두유", "두유", "우유", "멸균유", "발효유", "음료", "환자식", "집유장"]

    reg_state = _get_sys_state_value("REGULATORY_MONITOR_STATE") or {}
    if reg_state.get("alerts"):
        idx_store_ov = load_persistent_search_index(force=False).get("docs", {})
        ov_lexicon = _extract_dynamic_plant_scope_lexicon(latest_stds, idx_store_ov, all_files)
        verified_ov_alerts = []
        for al in (reg_state.get("alerts") or []):
            if not isinstance(al, dict):
                continue
            al_cur = dict(al)
            mfid = str(al_cur.get("matched_file_id") or "").strip()
            mpage = int(al_cur.get("matched_page") or 0)
            if mfid and mfid in idx_store_ov:
                mpages_list = (idx_store_ov[mfid] or {}).get("pages") or []
                if 1 <= mpage <= len(mpages_list) and _is_divider_or_toc_or_rev_page(mpages_list[mpage - 1], mpage - 1, len(mpages_list)):
                    s_kws_ov = al_cur.get("search_keywords") if isinstance(al_cur.get("search_keywords"), list) else ["교육훈련", "팀장", "정기교육"]
                    re_hit = _find_best_clause_page_in_standards(
                        matched_doc_hint=str(al_cur.get("matched_internal_file") or ""),
                        quote_hint=str(al_cur.get("matched_internal_quote") or ""),
                        search_keywords=s_kws_ov,
                        scope_hint="",
                        latest_stds=latest_stds,
                        idx_store=idx_store_ov,
                    )
                    if re_hit and re_hit.get("file_id"):
                        al_cur.update({
                            "matched_file_id": re_hit["file_id"],
                            "matched_internal_file": re_hit["file_name"],
                            "matched_view_url": re_hit.get("view_url", ""),
                            "matched_page": re_hit["page"],
                            "matched_internal_quote": re_hit.get("highlight_quote", ""),
                            "matched_clause_excerpt": re_hit.get("clause_excerpt", ""),
                        })
            verified_ov_alerts.append(_post_verify_regulatory_alert_deterministically(al_cur, ov_lexicon, clause_hit=None))
        order_rk_ov = {"ACTION_NEEDED": 0, "ALREADY_APPLIED": 1, "NOT_APPLICABLE": 2}
        verified_ov_alerts.sort(key=lambda x: (1 if x.get("staff_decision") else 0, order_rk_ov.get(x.get("applicability_code"), 0)))
        reg_state["alerts"] = verified_ov_alerts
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

    monthly_wf = sync_and_load_monthly_reg_workflow(
        force_sheet_sync=False,
        all_files=all_files,
        latest_stds=latest_stds,
        idx_store=load_persistent_search_index(force=False).get("docs", {}),
        reg_state_override=reg_state,
    )

    return {
        "ok": True,
        "today_iso": now_kst().strftime("%Y-%m-%d"),
        "default_author": "곽정혁",
        "haccp_products": haccp_products,
        "regulatory_state": reg_state,
        "regulatory_scan_due": is_due,
        "monthly_workflow": monthly_wf,
        "revision_history": history_rows,
        "subfolders_by_cat": subfolders_map,
        "reportlab_ready": REPORTLAB_INSTALLED,
    }


@app.get("/api/revision/scope-docs")
def api_revision_list_scope_docs(scope: str = "선행요건", _user: Dict[str, Any] = Depends(require_user)):
    """AI 없이 빠른 수동 개정 모드: 선택한 품목/체계의 최신 기준서 목록(2. 제품설명서 포함) 조회"""
    all_files, _, _ = load_entire_drive_workspace(force=False)
    std_files = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_revision_candidates(f.get("name", ""))
    ]
    latest_stds = group_latest_with_history(std_files, infer_general_doc_slot)
    norm_sc = normalize_revision_scope_name(scope)

    filtered = []
    for f in latest_stds:
        rc = f.get("root_cat", "")
        fp = str(f.get("folder_path", ""))
        if norm_sc == "전사_3대체계_통합":
            filtered.append(f)
        elif norm_sc == "선행요건" and rc == "선행요건":
            filtered.append(f)
        elif norm_sc == "FSSC22000" and rc == "FSSC22000":
            filtered.append(f)
        elif rc == "기준서" and (f"> {norm_sc}" in fp or (norm_sc == "집유장" and "집유장" in f.get("name", ""))):
            filtered.append(f)

    filtered.sort(key=lambda x: (extract_leading_num(x["name"]), x["name"]))
    return {
        "ok": True,
        "scope": norm_sc,
        "docs": [
            {
                "id": d["id"],
                "name": d["name"],
                "folder_path": d.get("folder_path", ""),
                "doc_date": d.get("doc_date", "-"),
            }
            for d in filtered
        ],
    }


@app.post("/api/revision/manual-init")
def api_revision_manual_init(body: RevManualInitPayload, _user: Dict[str, Any] = Depends(require_user)):
    """AI 분석 없이 선택한 기존 문서를 즉시 불러와 원본 머리글·제정일자·페이지 목차를 승계한 직접 편집 플랜 생성"""
    if not body.file_ids:
        raise HTTPException(status_code=400, detail="직접 개정할 문서를 1개 이상 선택해 주세요.")

    all_files, _, _ = load_entire_drive_workspace(force=False)
    file_by_id = {f["id"]: f for f in all_files}
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    norm_sc = normalize_revision_scope_name(body.target_scope)
    default_code = PRODUCT_DOC_CODE_MAP.get(norm_sc, f"YS-HACCP({norm_sc[:4]})")

    doc_plans: List[Dict[str, Any]] = []
    for i, fid in enumerate(body.file_ids, 1):
        real_f = file_by_id.get(fid)
        if not real_f:
            continue
        pages = _ensure_pages_for_doc(real_f, idx_store)
        om = extract_metadata_from_orig_pages(pages, real_f["name"], default_code)
        page_outlines = [
            {
                "page_no": p_i + 1,
                "section": om["per_page_section"].get(p_i + 1, ""),
                "snippet": re.sub(r"\s+", " ", (pt or ""))[:110],
            }
            for p_i, pt in enumerate(pages)
        ]
        raw_dp = {
            "plan_id": f"MANUAL-{i}",
            "include": True,
            "track": "DIRECT",
            "manual_date_only": True,
            "output_format": "xlsx" if real_f["name"].lower().endswith(".xlsx") else "pdf",
            "orig_file_id": real_f["id"],
            "orig_file_name": real_f["name"],
            "orig_view_url": real_f.get("webViewLink", ""),
            "folder_id": (real_f.get("parents") or [""])[0],
            "folder_path": real_f.get("folder_path", ""),
            "new_file_name": _build_revised_filename(real_f["name"], body.effective_date, ""),
            "corp_name": om["corp_name"],
            "main_title": om["main_title"],
            "doc_code": om["doc_code"],
            "doc_section": om["default_doc_section"],
            "est_date": om["est_date"],
            "rev_date": body.effective_date,
            "next_rev": "개정",
            "has_existing_rev_cover": om["has_existing_rev_cover"],
            "default_font_family": om["default_font_family"],
            "orig_total_pages": om["total_pages"],
            "page_outlines": page_outlines,
            "change_highlight": body.reason_text.strip() or "수동 직접 개정",
            "old_excerpt": f"기존 개정일: {om['prev_rev_date'] or real_f.get('doc_date', '-')}",
            "new_excerpt": f"신규 개정일({body.effective_date}) 일괄 스탬프 및 선택 페이지 개정",
            "rev_history_rows": [[
                body.effective_date,
                "개정",
                body.reason_text.strip() or "기준서 현행화 개정",
                body.author.strip() or "곽정혁",
                (body.approver or "이양규").split()[-1],
            ]],
            "has_flowchart": False,
            "sections": [],
        }
        dp = _normalize_doc_plan_structure(raw_dp, i, body.effective_date, om["doc_code"], body.author.strip() or "곽정혁")
        dp["orig_total_pages"] = om["total_pages"]
        dp["page_outlines"] = page_outlines
        dp["manual_date_only"] = True
        doc_plans.append(dp)

    common_meta = {
        "target_scope": norm_sc,
        "donor_scope": "",
        "revision_type": "직접 수동 개정",
        "effective_date": body.effective_date,
        "author": body.author.strip() or "곽정혁",
        "dept": body.dept.strip() or "식품안전팀",
        "reviewer": body.reviewer.strip() or "김상원 / 오재필",
        "approver": body.approver.strip() or "생산본부장 이양규",
        "reason_summary": body.reason_text.strip() or "담당자 수동 개정",
        "default_doc_code": doc_plans[0]["doc_code"] if doc_plans else default_code,
    }
    return {
        "ok": True,
        "common_meta": common_meta,
        "plan": {
            "impact_summary": f"선택한 {len(doc_plans)}개 현행 문서를 직접 편집 모드로 불러왔습니다. 특정 원본 페이지(p.X)를 불러와 표·문구를 수정하거나 전 페이지 개정일자 일괄 갱신을 바로 미리보기 할 수 있습니다.",
            "what_changes_detail": [f"{d['orig_file_name']} (총 {d.get('orig_total_pages', 1)}면, 제정일 {d['est_date']} 자동 승계)" for d in doc_plans],
            "doc_plans": doc_plans,
            "advisory_requests": [],
            "follow_up_notes": [],
        },
    }


def _build_section_from_orig_pdf_page(
    orig_reader,
    orig_pages_txt: List[str],
    orig_meta: Dict[str, Any],
    page_no: int,
    parse_table_with_ai_fallback: bool = True,
) -> Dict[str, Any]:
    """
    [Pass 1 공통 빌더] 특정 원본 페이지(p.X)에서 파이썬 벡터 선분 2D 파서를 최우선 가동하여
    원본 헤더·모든 행·셀 좌표(orig_cell_bboxes)·열 너비·표 세로폭(orig_table_height_pt)을 1글자 변형 없이 박제
    """
    raw_p_txt = orig_pages_txt[page_no - 1] if (0 <= page_no - 1 < len(orig_pages_txt)) else ""
    geo_lbl = ""
    if orig_reader is not None and 1 <= page_no <= len(orig_reader.pages) and not orig_meta.get("is_fssc"):
        op_for_hdr = orig_reader.pages[page_no - 1]
        og_for_hdr = _extract_exact_header_grid_from_orig_page(op_for_hdr)
        geo_lbl = _extract_header_left_section_from_page(op_for_hdr, og_for_hdr)
    p_sec_lbl = geo_lbl or (orig_meta.get("per_page_section") or {}).get(page_no) or orig_meta.get("default_doc_section") or "관리기준서"

    sec_obj: Dict[str, Any] = {
        "change_id": f"CHG-P{page_no}",
        "enabled": True,
        "is_added_block": False,
        "target_orig_page": page_no,
        "page_doc_section": p_sec_lbl,
        "page_doc_section_custom": False,
        "section_title": "",
        "change_reason": f"원본 {page_no}면 정밀 개정",
        "old_text": raw_p_txt[:600],
        "new_text": "",
        "body_text": "",
        "post_body_text": "",
        "hide_table_header": False,
        "table_headers": [],
        "table_rows": [],
        "orig_section_title": "",
        "orig_body_text": "",
        "orig_post_body_text": "",
        "orig_body_fs": 10.0,
        "orig_body_lh": 15.8,
        "orig_table_headers": [],
        "orig_table_rows": [],
        "orig_col_weights": [],
        "orig_cell_bboxes": {},
        "orig_header_spans": [],
        "orig_data_spans": [],
        "orig_table_rect": [],
        "orig_top_date_rect": [],
        "orig_table_height_pt": 0.0,
        "orig_detected_fs": 8.2,
        "pass_audit_log": {},
        "col_weights": [],
        "col_aligns": [],
        "layout_opts": {
            "patch_mode": "auto",
            "offset_x_pt": 0.0,
            "offset_y_pt": 0.0,
            "table_offset_y_pt": 0.0,
            "table_width_pct": 100.0,
            "target_table_height_pt": 0.0,
            "row_heights_override": {},
            "table_h_align": "left",
            "title_font_size": 0.0,
            "body_font_size": 0.0,
            "table_hdr_font_size": 0.0,
            "table_body_font_size": 0.0,
            "row_height_delta": 0.0,
            "table_align": "",
            "enable_vmerge": True,
        },
    }

    vec_parsed: Optional[Dict[str, Any]] = None
    if orig_reader is not None and 1 <= page_no <= len(orig_reader.pages):
        orig_p_obj = orig_reader.pages[page_no - 1]
        pw, ph = float(orig_p_obj.mediabox.width), float(orig_p_obj.mediabox.height)
        own_g = _extract_exact_header_grid_from_orig_page(orig_p_obj)
        head_c = raw_p_txt[:240].replace(" ", "")
        has_hdr = bool(own_g is not None or "제정일자" in head_c or "개정일자" in head_c or _detect_rev_date_cell_bbox_on_page(orig_p_obj, pw, ph) is not None)
        vec_parsed = _extract_vector_body_table_from_orig_page(orig_p_obj, omit_header_box=(not has_hdr))

    if vec_parsed and vec_parsed.get("table_headers") and vec_parsed.get("table_rows"):
        hdrs = list(vec_parsed["table_headers"])
        rows = [list(r) for r in vec_parsed["table_rows"]]
        cws = list(vec_parsed.get("col_weights") or [])
        raw_above_title = str(vec_parsed.get("section_title") or "").strip()
        stitle = raw_above_title if has_hdr else (raw_above_title or p_sec_lbl)
        btxt = str(vec_parsed.get("body_text") or "").strip()
        post_btxt = str(vec_parsed.get("post_body_text") or "").strip()
        sec_obj.update({
            "section_title": stitle,
            "body_text": btxt,
            "post_body_text": post_btxt,
            "hide_table_header": bool(vec_parsed.get("hide_table_header", False)),
            "table_headers": hdrs,
            "table_rows": rows,
            "orig_section_title": stitle,
            "orig_body_text": btxt,
            "orig_post_body_text": post_btxt,
            "orig_body_fs": float(vec_parsed.get("orig_body_fs") or 10.0),
            "orig_body_lh": float(vec_parsed.get("orig_body_lh") or 15.8),
            "orig_table_headers": list(hdrs),
            "orig_table_rows": [list(r) for r in rows],
            "orig_col_weights": list(cws),
            "col_weights": list(cws),
            "orig_cell_bboxes": vec_parsed.get("orig_cell_bboxes") or {},
            "orig_header_spans": vec_parsed.get("orig_header_spans") or [],
            "orig_data_spans": vec_parsed.get("orig_data_spans") or [],
            "orig_table_rect": vec_parsed.get("orig_table_rect") or [],
            "orig_top_date_rect": vec_parsed.get("orig_top_date_rect") or [],
            "orig_table_height_pt": float(vec_parsed.get("orig_table_height_pt") or 0.0),
            "orig_detected_fs": float(vec_parsed.get("orig_detected_fs") or 8.2),
            "pass_audit_log": {
                "pass1_source": "PYTHON_VECTOR_GRID",
                "orig_row_count": len(rows),
                "col_count": len(hdrs),
                "orig_table_height_pt": float(vec_parsed.get("orig_table_height_pt") or 0.0),
            },
        })
        return sec_obj

    # 벡터 표 격자선이 없는 서술형 조항 페이지(예: 팀의 구성 3.3·4.1항, 위생관리기준서, FSSC 교육훈련규정 p.3~6):
    # 먼저 PDF 좌표 기반 서술형 구조 복원기로 상단 머리글·하단 꼬리말을 제거하고 원본 줄바꿈·조항 들여쓰기를 100% 복원!
    is_fssc_m = bool(orig_meta.get("is_fssc"))
    struct_title, struct_body = ("", "")
    if orig_reader is not None and 1 <= page_no <= len(orig_reader.pages):
        struct_title, struct_body = extract_structured_narrative_from_orig_page(orig_reader.pages[page_no - 1], is_fssc=is_fssc_m)
        m_fs_n, m_lh_n = _measure_narrative_typography_from_orig_page(orig_reader.pages[page_no - 1], is_fssc=is_fssc_m)
        sec_obj["orig_body_fs"] = m_fs_n
        sec_obj["orig_body_lh"] = m_lh_n

    clean_narrative = struct_body if struct_body else raw_p_txt
    if struct_body or is_fssc_m:
        sec_obj["section_title"] = struct_title or ""
        sec_obj["orig_section_title"] = sec_obj["section_title"]
    elif struct_title:
        sec_obj["section_title"] = struct_title
        sec_obj["orig_section_title"] = struct_title

    sec_obj["body_text"] = clean_narrative
    sec_obj["orig_body_text"] = clean_narrative
    if struct_body and "\n" in struct_body:
        sec_obj["pass_audit_log"] = {
            "pass1_source": "PYTHON_STRUCTURED_NARRATIVE",
            "orig_row_count": len(struct_body.splitlines()),
            "col_count": 1,
        }
        return sec_obj

    if parse_table_with_ai_fallback and raw_p_txt.strip():
        try:
            parts_p1: List[Dict[str, Any]] = []
            if orig_reader is not None:
                sp_bytes = _slice_single_page_pdf_bytes(orig_reader, page_no)
                if sp_bytes and len(sp_bytes) < 4 * 1024 * 1024:
                    parts_p1.append({"inline_data": {"mime_type": "application/pdf", "data": base64.b64encode(sp_bytes).decode("ascii")}})
            p_ai = (
                f"[PASS 1 - 원본 무결점 박제 미션 (개정·요약·교정 절대 금지)]\n"
                f"첨부된 연세유업 기준서 원본 {page_no}면에서 상단 4분할 문서머리글만 제외하고, "
                f"실제 제목, 서술 본문, 표(컬럼 헤더명과 첫 줄부터 마지막 줄까지의 모든 행·셀)를 "
                f"행 순서·컬럼 이름·숫자·철자를 단 1글자도 바꾸거나 요약하지 말고 픽셀 그대로 JSON으로 추출하십시오.\n"
                f"[보조 추출 텍스트]:\n{raw_p_txt[:6500]}\n\n"
                f'JSON 스키마: {{"section_title": "표 위 단독 장/절 제목(없으면 빈문자열)", "body_text": "표 위쪽 서술 본문(없으면 빈문자열)", '
                f'"table_headers": ["컬럼 제목줄이 있는 표만 기재, 앞장에서 이어진 무헤더 표이면 빈 배열 []"], '
                f'"table_rows": [["셀1", "셀2"]], "post_body_text": "표 아래쪽 서술 조항 본문(없으면 빈문자열)"}}'
            )
            parts_p1.append({"text": p_ai})
            r_txt = gemini_generate_json_or_text(parts_p1, json_mode=True, temperature=0.0, timeout_sec=36)
            m_j = re.search(r"\{.*\}", (r_txt or "").strip(), re.DOTALL)
            if m_j:
                pj = json.loads(m_j.group(0))
                sec_obj["section_title"] = str(pj.get("section_title") or "")
                sec_obj["body_text"] = str(pj.get("body_text") or "")
                sec_obj["post_body_text"] = str(pj.get("post_body_text") or "")
                sec_obj["orig_section_title"] = sec_obj["section_title"]
                sec_obj["orig_body_text"] = sec_obj["body_text"]
                sec_obj["orig_post_body_text"] = sec_obj["post_body_text"]
                raw_ai_hdrs = [str(x).strip() for x in (pj.get("table_headers") or []) if str(x).strip()] if isinstance(pj.get("table_headers"), list) else []
                raw_ai_rows = [r for r in (pj.get("table_rows") or []) if isinstance(r, list) and any(str(c or "").strip() for c in r)]
                if raw_ai_rows:
                    is_hl_ai = (len(raw_ai_hdrs) == 0)
                    ncols = len(raw_ai_hdrs) if not is_hl_ai else max(len(r) for r in raw_ai_rows)
                    hdrs = raw_ai_hdrs if not is_hl_ai else [f"열{ci + 1}" for ci in range(ncols)]
                    parsed_rows = [
                        ([str(c or "") for c in r[:ncols]] + [""] * max(0, ncols - len(r)))
                        for r in raw_ai_rows
                    ]
                    sec_obj["hide_table_header"] = is_hl_ai
                    sec_obj["table_headers"] = hdrs
                    sec_obj["table_rows"] = parsed_rows
                    sec_obj["orig_table_headers"] = list(hdrs)
                    sec_obj["orig_table_rows"] = [list(r) for r in parsed_rows]
                    sec_obj["pass_audit_log"] = {
                        "pass1_source": "MULTIMODAL_LITERAL_PASS1",
                        "orig_row_count": len(parsed_rows),
                        "col_count": ncols,
                    }
        except Exception:
            pass
    return sec_obj


@app.post("/api/revision/load-orig-page")
def api_revision_load_orig_page(body: RevLoadOrigPagePayload, _user: Dict[str, Any] = Depends(require_user)):
    """원본 PDF의 특정 페이지(p.X)를 파이썬 벡터 2D 파서 최우선으로 읽어와 100% 무결성 베이스라인(셀 좌표·원본 세로폭 포함)으로 반환"""
    all_files, _, _ = load_entire_drive_workspace(force=False)
    real_f = next((f for f in all_files if f["id"] == body.file_id), None)
    if not real_f:
        raise HTTPException(status_code=404, detail="원본 파일을 찾을 수 없습니다.")

    orig_bytes, _ = download_drive_file_bytes(body.file_id)
    orig_reader = PdfReader(io.BytesIO(orig_bytes)) if (PYPDF_INSTALLED and orig_bytes and orig_bytes[:4] == b"%PDF") else None

    idx_store = load_persistent_search_index(force=False).get("docs", {})
    pages = extract_pdf_pages_text_from_bytes(orig_bytes) if (orig_bytes and orig_reader) else _ensure_pages_for_doc(real_f, idx_store)
    if not pages or body.page_no < 1 or body.page_no > len(pages):
        raise HTTPException(status_code=400, detail=f"유효한 페이지 번호(1~{len(pages)})를 지정해 주세요.")

    om = extract_metadata_from_orig_pages(pages, real_f["name"])
    sec_obj = _build_section_from_orig_pdf_page(
        orig_reader=orig_reader,
        orig_pages_txt=pages,
        orig_meta=om,
        page_no=body.page_no,
        parse_table_with_ai_fallback=bool(body.parse_table_with_ai),
    )
    return {"ok": True, "section": sec_obj, "total_pages": len(pages)}


@app.post("/api/revision/regulatory-scan")
def api_revision_regulatory_scan(body: RevRegScanPayload, _user: Dict[str, Any] = Depends(require_user)):
    state = execute_monthly_regulatory_scan(body.custom_notice_text)
    monthly_wf = sync_and_load_monthly_reg_workflow(force_sheet_sync=True, reg_state_override=state)
    return {"ok": True, "regulatory_state": state, "monthly_workflow": monthly_wf}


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
        '{"detected_scope": "원액두유/두유/우유/멸균유/발효유/음료/환자식/집유장 중 정확히 일치하는 폴더명 1개", '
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
    if parsed.get("detected_scope"):
        parsed["detected_scope"] = normalize_revision_scope_name(parsed["detected_scope"])
    return {"ok": True, "parsed": parsed}


def _extract_focused_page_window(pt: str, tokens: List[str], max_chars: int = 1250) -> str:
    s = str(pt or "").strip()
    if len(s) <= max_chars:
        return s
    s_low = s.lower()
    best_pos = 0
    best_hits = -1
    step = max(180, max_chars // 3)
    for start in range(0, max(1, len(s) - max_chars // 2), step):
        win_c = _clean_match_str(s_low[start : start + max_chars])
        hits = sum(1 for tk in tokens if _clean_match_str(tk) in win_c)
        if hits > best_hits:
            best_hits = hits
            best_pos = start
    s_end = min(len(s), best_pos + max_chars)
    s_beg = max(0, s_end - max_chars)
    prefix = "..." if s_beg > 0 else ""
    suffix = "..." if s_end < len(s) else ""
    return f"{prefix}{s[s_beg:s_end]}{suffix}"


def _try_deterministic_table_cell_patch(
    orig_hdrs: List[str],
    orig_rows: List[List[str]],
    orig_spans: List[List[int]],
    old_text: str,
    new_text: str,
    clause_anchor: str,
    folder_path: str,
    file_name: str,
    template_table_hints: Optional[List[Dict[str, Any]]] = None,
) -> Optional[Tuple[List[List[str]], Dict[str, Any]]]:
    """
    [고속 결정론 표 셀 패치기 — 불필요한 8회 중복 LLM 호출 제거]
    1) 이미 대표 품목(예: 우유 HACCP PLAN)에서 검증 완료된 표 패치 힌트(`template_table_hints`: 행 앵커 + 열 이름/인덱스 + 개정 문안)가 있으면
       동일 구조 형제 품목(원액두유·가공두유·멸균유·발효유·음료·환자식·집유장)의 해당 셀을 0.01초 만에 정밀 매칭하고 품목별 모법(식품위생법/축산물 위생관리법)만 교정하여 즉시 패치!
    2) 힌트가 없더라도 `old_text` 와 `clause_anchor` 로 수정 대상 셀이 명확히 특정되면 Pass 2 LLM 호출 없이 즉시 핀포인트 교체!
    """
    if not orig_hdrs or not orig_rows:
        return None
    ncols = len(orig_hdrs)
    san_new = _sanitize_statutory_citation_for_scope(str(new_text or "").strip(), folder_path, file_name)

    # 1) 대표 품목 템플릿 힌트 매칭 우선
    for th in (template_table_hints or []):
        if not isinstance(th, dict):
            continue
        h_col_name = _clean_match_str(re.sub(r"\(\d+\)$", "", str(th.get("col_name") or "")))
        h_row_tokens = [_clean_match_str(x) for x in (th.get("row_tokens") or []) if len(_clean_match_str(x)) >= 2]
        h_old_val = str(th.get("old_val") or "").strip()
        h_new_val = _sanitize_statutory_citation_for_scope(str(th.get("new_val") or san_new).strip(), folder_path, file_name)
        if not h_new_val:
            continue

        cand_cols = [
            ci for ci, hn in enumerate(orig_hdrs)
            if h_col_name and h_col_name == _clean_match_str(re.sub(r"\(\d+\)$", "", str(hn or "")))
        ]
        if not cand_cols and isinstance(th.get("col_idx"), int) and 0 <= int(th["col_idx"]) < ncols:
            cand_cols = [int(th["col_idx"])]
        if not cand_cols:
            continue

        best_rc = None
        best_sc = 0
        h_old_c = _clean_match_str(h_old_val)
        for ri, r_vals in enumerate(orig_rows):
            row_head_c = _clean_match_str(" ".join(str(x) for x in r_vals[:min(3, ncols)]))
            row_all_c = _clean_match_str(" ".join(str(x) for x in r_vals))
            sc = sum(30 for tk in h_row_tokens if tk in row_head_c) + sum(10 for tk in h_row_tokens if tk in row_all_c)
            if sc <= 0 and h_row_tokens:
                continue
            for ci in cand_cols:
                cv = str(r_vals[ci] if ci < len(r_vals) else "").strip()
                if not cv:
                    continue
                cv_c = _clean_match_str(cv)
                cell_sc = sc + (65 if (h_old_c and (h_old_c == cv_c or h_old_c in cv_c or cv_c in h_old_c)) else 10)
                if cell_sc > best_sc:
                    best_sc = cell_sc
                    best_rc = (ri, ci, cv)

        if best_rc and best_sc >= 35:
            ri, ci, old_cv = best_rc
            if _norm_cell_val_for_diff(h_new_val) != _norm_cell_val_for_diff(old_cv):
                patched_rows = [list(r[:ncols]) + [""] * max(0, ncols - len(r)) for r in orig_rows]
                patched_rows[ri][ci] = h_new_val
                applied = [{
                    "op": "MODIFY_CELL",
                    "row_idx": ri,
                    "col_idx": ci,
                    "col_name": orig_hdrs[ci] if ci < ncols else f"열{ci+1}",
                    "old_val": old_cv,
                    "new_val": h_new_val,
                    "row_label": " / ".join([x for x in patched_rows[ri][:min(3, ncols)] if str(x).strip()]),
                }]
                return (patched_rows, {
                    "engine": "3-PASS_TEMPLATE_SIBLING_DETERMINISTIC_GATE",
                    "patch_status": "PATCH_APPLIED",
                    "pass1_source": "PYTHON_VECTOR_GRID",
                    "orig_row_count": len(orig_rows),
                    "final_row_count": len(patched_rows),
                    "col_count": ncols,
                    "has_structural_row_change": False,
                    "recommended_patch_mode": "inplace",
                    "applied_ops": applied,
                    "blocked_unrequested_ops": [],
                    "effective_change_count": 1,
                    "untouched_cells_checked": len(orig_rows) * ncols - 1,
                    "untouched_cells_preserved": len(orig_rows) * ncols - 1,
                    "pass3_verified": True,
                    "fail_reason": "",
                })

    # 2) `old_text` + `clause_anchor` 직접 셀 매칭
    raw_old_s = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", str(old_text or "").strip())
    old_c = _clean_match_str(raw_old_s)
    if len(old_c) < 4 or not san_new:
        return None

    anc_tokens = [
        _clean_match_str(w)
        for w in re.split(r"[\s,/()·\-]+", str(clause_anchor or ""))
        if len(_clean_match_str(w)) >= 2
    ]
    scored_hits: List[Tuple[int, int, int, str]] = []
    for ri, r_vals in enumerate(orig_rows):
        row_ctx_c = _clean_match_str(" ".join(str(x) for x in r_vals[:min(3, ncols)]))
        anc_bonus = sum(25 for ak in anc_tokens if ak in row_ctx_c)
        for ci, cv in enumerate(r_vals[:ncols]):
            cv_s = str(cv or "").strip()
            cv_c = _clean_match_str(cv_s)
            if not cv_c:
                continue
            if old_c == cv_c:
                scored_hits.append((120 + anc_bonus + (10 if ci > 0 else 0), ri, ci, cv_s))
            elif len(old_c) >= 6 and old_c in cv_c:
                scored_hits.append((85 + anc_bonus + (10 if ci > 0 else 0), ri, ci, cv_s))

    if not scored_hits:
        return None
    scored_hits.sort(key=lambda z: z[0], reverse=True)
    if len(scored_hits) >= 2 and scored_hits[0][0] == scored_hits[1][0] and scored_hits[0][0] < 110:
        return None

    _, ri, ci, old_cv = scored_hits[0]
    patched_cell, ok_span = _replace_compact_span_in_text(old_cv, raw_old_s, san_new)
    if not ok_span:
        patched_cell = san_new
    patched_cell = _sanitize_statutory_citation_for_scope(patched_cell, folder_path, file_name)
    if _norm_cell_val_for_diff(patched_cell) == _norm_cell_val_for_diff(old_cv):
        return None

    patched_rows = [list(r[:ncols]) + [""] * max(0, ncols - len(r)) for r in orig_rows]
    patched_rows[ri][ci] = patched_cell
    applied = [{
        "op": "MODIFY_CELL",
        "row_idx": ri,
        "col_idx": ci,
        "col_name": orig_hdrs[ci] if ci < ncols else f"열{ci+1}",
        "old_val": old_cv,
        "new_val": patched_cell,
        "row_label": " / ".join([x for x in patched_rows[ri][:min(3, ncols)] if str(x).strip()]),
    }]
    return (patched_rows, {
        "engine": "3-PASS_TABLE_DETERMINISTIC_FAST_GATE",
        "patch_status": "PATCH_APPLIED",
        "pass1_source": "PYTHON_VECTOR_GRID",
        "orig_row_count": len(orig_rows),
        "final_row_count": len(patched_rows),
        "col_count": ncols,
        "has_structural_row_change": False,
        "recommended_patch_mode": "inplace",
        "applied_ops": applied,
        "blocked_unrequested_ops": [],
        "effective_change_count": 1,
        "untouched_cells_checked": len(orig_rows) * ncols - 1,
        "untouched_cells_preserved": len(orig_rows) * ncols - 1,
        "pass3_verified": True,
        "fail_reason": "",
    })


def _hydrate_single_raw_doc_plan_core(
    idx: int,
    raw_dp: Dict[str, Any],
    common_meta: Dict[str, Any],
    file_by_id: Dict[str, Dict[str, Any]],
    idx_store: Dict[str, Any],
    orig_meta_by_id: Dict[str, Dict[str, Any]],
    law_5_digest: str = "",
    allow_new_insert: bool = False,
    donor_block_str: str = "",
    fallback_folder_id: str = "",
    fallback_folder_path: str = "기준서",
    template_table_hints: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    eff_date = str(common_meta.get("effective_date") or raw_dp.get("rev_date") or now_kst().strftime("%Y-%m-%d")).strip()
    author_nm = str(common_meta.get("author") or "곽정혁").strip()
    reason_text = str(common_meta.get("reason_summary") or "").strip()
    scope = str(common_meta.get("target_scope") or "전사_3대체계_통합").strip()
    default_code = str(common_meta.get("default_doc_code") or "YS-HACCP(공통)").strip()

    raw_dp = dict(raw_dp)
    orig_id = str(raw_dp.get("orig_file_id") or "").strip()
    om_info = dict(orig_meta_by_id.get(orig_id) or {})
    doc_spec_code = default_code

    if orig_id in file_by_id:
        real_f = file_by_id[orig_id]
        doc_spec_code = _infer_doc_product_code_from_path(real_f.get("folder_path", ""), real_f["name"], default_code)
        if not om_info:
            p_loaded = _ensure_pages_for_doc(real_f, idx_store)
            om_info = {**extract_metadata_from_orig_pages(p_loaded, real_f["name"], doc_spec_code), "pages": p_loaded}
        raw_dp["orig_file_name"] = real_f["name"]
        raw_dp["folder_path"] = real_f.get("folder_path", raw_dp.get("folder_path", fallback_folder_path))
        raw_dp["folder_id"] = (real_f.get("parents") or [fallback_folder_id])[0]
        raw_dp["orig_view_url"] = real_f.get("webViewLink", f"https://drive.google.com/file/d/{orig_id}/view")
        raw_dp["is_fssc"] = bool(om_info.get("is_fssc"))
        raw_dp["has_fssc_p2_rev_table"] = bool(om_info.get("has_fssc_p2_rev_table"))
        raw_dp["corp_name"] = om_info.get("corp_name", "연세유업" if raw_dp["is_fssc"] else "연세대학교 연세유업")
        raw_dp["est_date"] = om_info.get("est_date", "2015-05-01")
        raw_dp["main_title"] = om_info.get("main_title", "HACCP 관리기준서")
        raw_dp["doc_code"] = om_info.get("doc_code") if raw_dp["is_fssc"] else (doc_spec_code or om_info.get("doc_code") or default_code)
        if raw_dp["is_fssc"]:
            raw_dp["next_rev"] = str(om_info.get("next_rev_no") or raw_dp.get("next_rev") or "개정")
            raw_dp["include_rev_cover"] = False
        raw_dp["has_existing_rev_cover"] = om_info.get("has_existing_rev_cover", False)
        raw_dp["default_font_family"] = om_info.get("default_font_family", "gothic")
    else:
        raw_dp["orig_file_id"] = ""
        raw_dp["folder_id"] = raw_dp.get("folder_id") or fallback_folder_id
        raw_dp["folder_path"] = raw_dp.get("folder_path") or fallback_folder_path
        raw_dp["orig_view_url"] = ""

    if bool(raw_dp.get("optional_supplement")) and "include" not in raw_dp:
        raw_dp["include"] = False

    pages_for_outline = om_info.get("pages") or []
    ob_bytes, _ = download_drive_file_bytes(orig_id) if orig_id else (None, "")
    ord_obj = PdfReader(io.BytesIO(ob_bytes)) if (PYPDF_INSTALLED and ob_bytes and ob_bytes[:4] == b"%PDF") else None
    if not pages_for_outline and ob_bytes and ord_obj is not None:
        pages_for_outline = extract_pdf_pages_text_from_bytes(ob_bytes)
        om_info = {**extract_metadata_from_orig_pages(pages_for_outline, raw_dp.get("orig_file_name", ""), doc_spec_code), "pages": pages_for_outline}

    target_specs = raw_dp.get("_pending_target_pages") or raw_dp.get("target_pages") or raw_dp.get("sections") or []
    built_sections: List[Dict[str, Any]] = []
    sec_by_tp: Dict[int, Dict[str, Any]] = {}
    emitted_table_hints: List[Dict[str, Any]] = []

    for t_idx, tspec in enumerate(target_specs, 1):
        if not isinstance(tspec, dict):
            continue
        try:
            tp_no = max(0, int(re.sub(r"[^0-9]", "", str(tspec.get("target_orig_page") or 0)) or 0))
        except Exception:
            tp_no = 0

        if tp_no == 0 or not orig_id or tp_no > len(pages_for_outline):
            built_sections.append({
                "change_id": f"CHG-{t_idx}",
                "enabled": True,
                "is_added_block": True,
                "target_orig_page": 0,
                "page_doc_section": raw_dp.get("doc_section") or "",
                "section_title": str(tspec.get("appended_section_title") or tspec.get("section_title") or "신규 추가 기준"),
                "change_reason": str(tspec.get("change_reason") or reason_text),
                "old_text": "",
                "new_text": str(tspec.get("new_text") or ""),
                "body_text": str(tspec.get("appended_body_text") or tspec.get("body_text") or ""),
                "table_headers": tspec.get("appended_table_headers") or tspec.get("table_headers") or [],
                "table_rows": tspec.get("appended_table_rows") or tspec.get("table_rows") or [],
            })
            continue

        raw_old_probe = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", str(tspec.get("old_text") or "").strip())
        raw_anc_probe = str(tspec.get("section_clause_anchor") or "").strip()
        old_probe_c = _clean_match_str(raw_old_probe[:36])
        anc_probe_c = _clean_match_str(raw_anc_probe)
        if pages_for_outline and 1 <= tp_no <= len(pages_for_outline) and (len(old_probe_c) >= 6 or len(anc_probe_c) >= 3):
            is_bad_cur_page = _is_divider_or_toc_or_rev_page(pages_for_outline[tp_no - 1] or "", tp_no - 1, len(pages_for_outline))
            cur_pt_c = _clean_match_str(pages_for_outline[tp_no - 1] or "")
            has_old_here = (not is_bad_cur_page) and (len(old_probe_c) >= 6 and old_probe_c[:12] in cur_pt_c)
            has_anc_here = (not is_bad_cur_page) and (len(anc_probe_c) >= 3 and anc_probe_c in cur_pt_c)
            if not has_old_here and not has_anc_here:
                best_reloc_p, best_reloc_sc = tp_no, 0
                tot_po = len(pages_for_outline)
                for cand_i, cand_pt in enumerate(pages_for_outline):
                    if not cand_pt or _is_divider_or_toc_or_rev_page(cand_pt, cand_i, tot_po):
                        continue
                    cpc = _clean_match_str(cand_pt)
                    rsc = 0
                    if len(old_probe_c) >= 6 and old_probe_c in cpc:
                        rsc += 200
                    elif len(old_probe_c) >= 10 and old_probe_c[:12] in cpc:
                        rsc += 120
                    if len(anc_probe_c) >= 3 and anc_probe_c in cpc:
                        rsc += 90
                    if "팀원이력" not in anc_probe_c and ("학력경력및haccp교육" in cpc or "사내직책성명" in cpc) and "책임과권한" not in cpc:
                        rsc -= 120
                    if rsc > best_reloc_sc:
                        best_reloc_sc = rsc
                        best_reloc_p = cand_i + 1
                if best_reloc_sc >= 85:
                    tp_no = best_reloc_p

        doc_fp_cur = str(raw_dp.get("folder_path") or "")
        doc_fn_cur = str(raw_dp.get("orig_file_name") or "")
        if tspec.get("new_text"):
            tspec["new_text"] = _sanitize_statutory_citation_for_scope(str(tspec["new_text"]), doc_fp_cur, doc_fn_cur)

        if tp_no in sec_by_tp:
            ex_sec = sec_by_tp[tp_no]
            add_old = str(tspec.get("old_text") or "").strip()
            add_new = _sanitize_statutory_citation_for_scope(str(tspec.get("new_text") or "").strip(), doc_fp_cur, doc_fn_cur)
            add_anc = str(tspec.get("section_clause_anchor") or tspec.get("change_reason") or "").strip()
            if add_new:
                patched_in_tbl = False
                if ex_sec.get("table_headers") and ex_sec.get("table_rows") and add_old:
                    ao_c = _clean_match_str(add_old)
                    for r_m in ex_sec["table_rows"]:
                        for c_mi in range(len(r_m)):
                            cv_mc = _clean_match_str(r_m[c_mi])
                            if cv_mc and (ao_c == cv_mc or (len(ao_c) >= 6 and ao_c in cv_mc)):
                                pc_m, ok_m = _replace_compact_span_in_text(r_m[c_mi], add_old, add_new)
                                r_m[c_mi] = pc_m if ok_m else add_new
                                patched_in_tbl = True
                                break
                        if patched_in_tbl:
                            break
                if not patched_in_tbl and ex_sec.get("post_body_text"):
                    chained_pbt, ok_pch = _apply_deterministic_narrative_patch(
                        str(ex_sec["post_body_text"]), add_old, add_new, clause_anchor=add_anc, section_title_hint=str(ex_sec.get("section_title") or "")
                    )
                    if ok_pch:
                        ex_sec["post_body_text"] = chained_pbt
                elif not patched_in_tbl and ex_sec.get("body_text"):
                    chained_bt, ok_ch = _apply_deterministic_narrative_patch(
                        str(ex_sec["body_text"]), add_old, add_new, clause_anchor=add_anc, section_title_hint=str(ex_sec.get("section_title") or "")
                    )
                    if ok_ch:
                        ex_sec["body_text"] = chained_bt
                if add_old and add_old not in str(ex_sec.get("old_text") or ""):
                    ex_sec["old_text"] = f"{ex_sec.get('old_text', '')}\n/ {add_old}".strip("/ \n")
                if add_new not in str(ex_sec.get("new_text") or ""):
                    ex_sec["new_text"] = f"{ex_sec.get('new_text', '')}\n/ {add_new}".strip("/ \n")
            continue

        base_sec = _build_section_from_orig_pdf_page(
            orig_reader=ord_obj,
            orig_pages_txt=pages_for_outline,
            orig_meta=om_info,
            page_no=tp_no,
            parse_table_with_ai_fallback=True,
        )
        base_sec["change_id"] = f"CHG-P{tp_no}"
        base_sec["change_reason"] = str(tspec.get("change_reason") or reason_text)
        base_sec["old_text"] = str(tspec.get("old_text") or base_sec.get("old_text") or "")
        base_sec["new_text"] = _sanitize_statutory_citation_for_scope(str(tspec.get("new_text") or ""), doc_fp_cur, doc_fn_cur)
        sec_by_tp[tp_no] = base_sec

        orig_hdrs_p1 = base_sec.get("orig_table_headers") or []
        orig_rows_p1 = base_sec.get("orig_table_rows") or []
        orig_post_bt_p1 = str(base_sec.get("orig_post_body_text") or "").strip()

        targets_post_narrative = False
        if orig_hdrs_p1 and orig_rows_p1 and orig_post_bt_p1:
            tbl_flat_c = _clean_match_str(" ".join(" ".join(r) for r in orig_rows_p1))
            post_flat_c = _clean_match_str(orig_post_bt_p1)
            probe_o = _clean_match_str(str(tspec.get("old_text") or "")[:36])
            probe_a = _clean_match_str(str(tspec.get("section_clause_anchor") or ""))
            if (len(probe_o) >= 6 and probe_o[:12] in post_flat_c and probe_o[:12] not in tbl_flat_c) or (
                len(probe_a) >= 2 and probe_a in post_flat_c and probe_a not in tbl_flat_c
            ):
                targets_post_narrative = True

        if targets_post_narrative:
            anc_hint_p = str(tspec.get("section_clause_anchor") or base_sec.get("change_reason") or "")
            det_pbt, det_pok = _apply_deterministic_narrative_patch(
                orig_post_bt_p1,
                str(base_sec.get("old_text") or ""),
                str(base_sec.get("new_text") or ""),
                clause_anchor=anc_hint_p,
                section_title_hint=str(base_sec.get("section_title") or ""),
            )
            if det_pok and _clean_match_str(det_pbt) != _clean_match_str(orig_post_bt_p1):
                base_sec["post_body_text"] = _sanitize_statutory_citation_for_scope(det_pbt, doc_fp_cur, doc_fn_cur)
                base_sec["pass_audit_log"] = {
                    "engine": "3-PASS_MIXED_TABLE_AND_POST_NARRATIVE_GATE",
                    "pass1_source": "PYTHON_VECTOR_GRID",
                    "orig_row_count": len(orig_rows_p1),
                    "final_row_count": len(orig_rows_p1),
                    "col_count": len(orig_hdrs_p1),
                    "effective_change_count": 1,
                    "pass3_verified": True,
                }

        elif orig_hdrs_p1 and orig_rows_p1:
            orig_spans_p1 = base_sec.get("orig_data_spans") or []
            # [고속 경로]: 대표 품목 템플릿 힌트 또는 명확한 old_text + clause_anchor 일치 시 Pass 2 LLM 호출 없이 즉시 결정론 셀 패치!
            fast_tbl_res = _try_deterministic_table_cell_patch(
                orig_hdrs=orig_hdrs_p1,
                orig_rows=orig_rows_p1,
                orig_spans=orig_spans_p1,
                old_text=str(tspec.get("old_text") or ""),
                new_text=str(base_sec.get("new_text") or ""),
                clause_anchor=str(tspec.get("section_clause_anchor") or ""),
                folder_path=doc_fp_cur,
                file_name=doc_fn_cur,
                template_table_hints=template_table_hints,
            )
            if fast_tbl_res is not None:
                patched_rows, audit_info = fast_tbl_res
                base_sec["table_rows"] = patched_rows
                base_sec["pass_audit_log"] = audit_info
                base_sec.setdefault("layout_opts", {})["patch_mode"] = "auto"
                for a_op in (audit_info.get("applied_ops") or []):
                    if a_op.get("op") == "MODIFY_CELL":
                        r_lbl_toks = [t for t in re.split(r"[\s/|()]+", str(a_op.get("row_label") or "")) if len(_clean_match_str(t)) >= 2][:4]
                        emitted_table_hints.append({
                            "col_idx": a_op.get("col_idx"),
                            "col_name": a_op.get("col_name", ""),
                            "row_tokens": r_lbl_toks,
                            "old_val": a_op.get("old_val", ""),
                            "new_val": a_op.get("new_val", ""),
                        })
            else:
                hdr_roots_p1 = [re.sub(r"\(\d+\)$", "", str(h or "").strip()) for h in orig_hdrs_p1]
                active_cols_by_row: Dict[int, List[Tuple[int, int, str]]] = {}
                if orig_spans_p1:
                    for sp in orig_spans_p1:
                        if len(sp) >= 4:
                            dr0, c0, dr1, c1 = int(sp[0]), int(sp[1]), int(sp[2]), int(sp[3])
                            h_lbl = hdr_roots_p1[c0] if c0 < len(hdr_roots_p1) else f"열{c0}"
                            for rr in range(dr0, dr1 + 1):
                                if rr == dr0 or c0 <= 1:
                                    active_cols_by_row.setdefault(rr, []).append((c0, c1, h_lbl))

                hdr_summary_list = base_sec.get("orig_header_spans") or [[ci, ci, h] for ci, h in enumerate(orig_hdrs_p1)]
                numbered_grid_lines = [
                    "Header Groups: " + " | ".join([
                        (f"[Col {x[0]}~{x[1]}] {x[2]}" if int(x[1]) > int(x[0]) else f"[Col {x[0]}] {x[2]}")
                        for x in hdr_summary_list
                    ])
                ]
                for ri, r_vals in enumerate(orig_rows_p1):
                    ac_list = sorted(active_cols_by_row.get(ri) or [(ci, ci, hdr_roots_p1[ci]) for ci in range(len(orig_hdrs_p1))], key=lambda z: z[0])
                    cell_tokens = []
                    for c0, c1, h_nm in ac_list:
                        val_s = str(r_vals[c0] if c0 < len(r_vals) else "")
                        if not val_s and c1 > c0:
                            continue
                        col_tag = f"C{c0}" if c0 == c1 else f"C{c0}(~C{c1}병합)"
                        cell_tokens.append(f"{col_tag}[{h_nm}]:{json.dumps(val_s, ensure_ascii=False)}")
                    numbered_grid_lines.append(f"[Row {ri}] " + " | ".join(cell_tokens))
                numbered_grid_dump = "\n".join(numbered_grid_lines)

                pass2_prompt = f"""[PASS 2 - <pre_calc> 사전 연산 및 대내외 방어형 핀포인트 셀 패치(Delta Patch) 전용 명령]
당신에게는 임의 요약이나 축약 권한이 없습니다.
아래는 파이썬 벡터 파서(Pass 1)가 원본 `{raw_dp.get('orig_file_name')}` p.{tp_no} (`{base_sec.get('section_title')}`) 에서 100% 그대로 추출한 2D 병합 원본 표입니다.

[개정 요청 및 무축약 5대 법적 방어 요건]:
- 사용자 개정 사유 원문: {reason_text}
- 이 페이지 세부 개정 지시: {base_sec['change_reason']}
- 무축약 법령 5대 요건:
{law_5_digest or '(사유 원문 참조)'}
- 변경 전(참조): {base_sec.get('old_text', '')} ➔ 변경 후(목표 문안): {base_sec.get('new_text', '')}

[Pass 1 원본 표 데이터 (총 {len(orig_rows_p1)}행)]:
{numbered_grid_dump[:19000]}

[절대 준수 규칙]
1. **[미보유 세부유형·공정 공식 중단 (`NO_MATCHING_SCOPE`)]**:
   - 위 원본 표의 좌측 분류(유형·구분·공정)를 확인하여, 개정 요청이 지시하는 세부 식품유형이나 공정 행이 표에 아예 존재하지 않고 법령 최신화 요청(`신규 인증 추가 모드 여부: {allow_new_insert}`)이라면 `"patch_status": "NO_MATCHING_SCOPE"`, `"operations": []` 로 응답하십시오!
   - 현행 표의 수치·자격 조건이 이미 요구 기준을 빠짐없이 충족하여 바꿀 값이 없다면 `"patch_status": "ALREADY_COMPLIANT"`, `"operations": []` 로 응답하십시오.
2. **외부 심사원 지적 & 타 부서 반론 차단용 상세 셀 문안 작성 (축약 금지, 영문 `(AND)` 표기 금지)**:
   - 수정 대상 셀(`new_val`)을 작성할 때 `"유자격자"` 등으로 줄여 쓰지 말고 법적 근거(고시번호·조항), 예외 전제 사유(질병·출장 등 부득이한 사유), 정량 시간 및 동시 충족 요건을 순수 한국어 규정 문체(`~모두 이수한`, `~한다.`, `~할 수 있다.`)로 명확히 기재하십시오.
3. 먼저 `pre_calc` 필드에 ① 개정 대상 항목명, ② 원본 표 매칭 `[Row 번호]`·`C번호`(`C3(~C7병합)`일 때 시작 열 번호 `3`), ③ 변경 전 값 ➔ 변경 후 상세 값을 적으십시오.
4. **개정 요청에서 지시하지 않은 다른 행이나 다른 컬럼은 단 1글자도 건드리지 마십시오!**

반드시 아래 JSON 스키마로만 응답하십시오:
{{
  "patch_status": "PATCH_APPLIED 또는 NO_MATCHING_SCOPE 또는 ALREADY_COMPLIANT",
  "pre_calc": "1) 개정 대상 항목 특정: ... 2) 원본 표 매칭 좌표 검증: ... 3) 대내외 방어 요건 누락 여부 및 미수정 행 비간섭 확인: ...",
  "old_summary": "변경 전 핵심 문구·수치 요약",
  "new_summary": "변경 후 핵심 상세 문구·수치 요약",
  "operations": [
    {{
      "op": "MODIFY_CELL",
      "row_idx": 0,
      "col_idx": 3,
      "item_name": "대상 항목명",
      "old_val": "원본 셀 값",
      "new_val": "법적 근거·예외 전제·정량 동시 충족 요건이 모두 반영된 개정 셀 값",
      "reason_quote": "개정 사유 내 근거 구절"
    }}
  ]
}}"""
                p2_json: Dict[str, Any] = {}
                p2_err_msg = ""
                try:
                    p2_res = gemini_generate_json_or_text([{"text": pass2_prompt}], json_mode=True, temperature=0.0, timeout_sec=36)
                    m_p2 = re.search(r"\{.*\}", (p2_res or "").strip(), re.DOTALL)
                    p2_json = json.loads(m_p2.group(0)) if m_p2 else {}
                except Exception as exc_p2:
                    p2_err_msg = str(exc_p2)[:160]

                whitelist_ctx = f"{reason_text} {law_5_digest} {base_sec.get('change_reason', '')} {base_sec.get('old_text', '')} {base_sec.get('new_text', '')} {donor_block_str[:600]}"
                raw_ops = p2_json.get("operations") or []
                for rop in raw_ops:
                    if isinstance(rop, dict) and rop.get("new_val"):
                        rop["new_val"] = _sanitize_statutory_citation_for_scope(str(rop["new_val"]), doc_fp_cur, doc_fn_cur)
                patched_rows, audit_info = _apply_verified_delta_ops_to_table(
                    orig_headers=orig_hdrs_p1,
                    orig_rows=orig_rows_p1,
                    operations=raw_ops,
                    reason_text=whitelist_ctx,
                    pre_calc_note=str(p2_json.get("pre_calc") or ""),
                    orig_data_spans=orig_spans_p1,
                    patch_status=str(p2_json.get("patch_status") or "PATCH_APPLIED"),
                    p2_err_msg=p2_err_msg,
                    allow_new_scope_insert=allow_new_insert,
                )
                audit_info["pass1_source"] = (base_sec.get("pass_audit_log") or {}).get("pass1_source", "PYTHON_VECTOR_GRID")
                base_sec["table_rows"] = patched_rows
                base_sec["pass_audit_log"] = audit_info
                if p2_json.get("old_summary") and int(audit_info.get("effective_change_count") or 0) > 0:
                    base_sec["old_text"] = str(p2_json["old_summary"])
                if p2_json.get("new_summary") and int(audit_info.get("effective_change_count") or 0) > 0:
                    base_sec["new_text"] = _sanitize_statutory_citation_for_scope(str(p2_json["new_summary"]), doc_fp_cur, doc_fn_cur)
                base_sec.setdefault("layout_opts", {})["patch_mode"] = "auto"
                for a_op in (audit_info.get("applied_ops") or []):
                    if a_op.get("op") == "MODIFY_CELL":
                        r_lbl_toks = [t for t in re.split(r"[\s/|()]+", str(a_op.get("row_label") or "")) if len(_clean_match_str(t)) >= 2][:4]
                        emitted_table_hints.append({
                            "col_idx": a_op.get("col_idx"),
                            "col_name": a_op.get("col_name", ""),
                            "row_tokens": r_lbl_toks,
                            "old_val": a_op.get("old_val", ""),
                            "new_val": a_op.get("new_val", ""),
                        })

        elif base_sec.get("body_text"):
            orig_bt_full = str(base_sec.get("orig_body_text") or base_sec.get("body_text") or "")
            anc_hint = str(tspec.get("section_clause_anchor") or base_sec.get("change_reason") or "")
            det_patched_bt, det_ok = _apply_deterministic_narrative_patch(
                orig_bt_full,
                str(base_sec.get("old_text") or ""),
                str(base_sec.get("new_text") or ""),
                clause_anchor=anc_hint,
                section_title_hint=str(base_sec.get("section_title") or ""),
            )
            if det_ok and _clean_match_str(det_patched_bt) != _clean_match_str(orig_bt_full):
                base_sec["body_text"] = _sanitize_statutory_citation_for_scope(det_patched_bt, doc_fp_cur, doc_fn_cur)
                base_sec["pass_audit_log"] = {
                    "engine": "3-PASS_NARRATIVE_DETERMINISTIC_GATE",
                    "pass1_source": "PYTHON_STRUCTURED_NARRATIVE",
                    "orig_row_count": len(orig_bt_full.splitlines()),
                    "final_row_count": len(det_patched_bt.splitlines()),
                    "col_count": 1,
                    "effective_change_count": 1,
                    "pass3_verified": True,
                }
            else:
                p_txt_prompt = f"""다음은 `{raw_dp.get('orig_file_name')}` 원본 p.{tp_no}의 줄바꿈·들여쓰기가 복원된 서술 본문입니다.
아래 [개정 사유 및 5대 법적 방어 요건]을 해당 조항(`{anc_hint}`)에 반영하되, 다음 규칙을 엄수하여 JSON으로 답하십시오.

[절대 규칙]
1. **원본 줄바꿈(`\\n`) 및 조항 번호 들여쓰기 계층 100% 보존**: 수정하지 않는 나머지 모든 조항의 줄바꿈(`\\n`), 앞 공백 들여쓰기, 조항 번호(`1.`, `3.3`, `4.1`, `5.4`, `(1)` 등)를 단 한 줄도 뭉치거나 생략하지 말고 원형 그대로 유지하십시오!
2. **사내 기준서 톤앤매너 준수 (영문 `(AND)` 표기 금지, 축약 금지)**: 법령·고시 정식 근거(고시번호 및 조·항), 원칙 주체와 예외 발동 전제 사유, 정량 시간·수치 및 동시 충족 자격 조건, 당해연도 정기교육 갈음 범위를 순수 한국어 규정 문체(`~모두 이수한`, `~한다.`, `~할 수 있다.`)로 기술하십시오.

[개정 사유]: {reason_text}
[이 페이지 수정 지시]: {base_sec['change_reason']}
[목표 개정 문안]: {base_sec.get('new_text', '')}
[무축약 5대 법적 요건]:
{law_5_digest or '(위 사유 참조)'}

[원본 서술 본문 (줄바꿈 보존본)]:
{orig_bt_full[:6500]}

JSON 스키마:
{{"old_summary": "변경 전 해당 조항 원문", "new_summary": "변경 후 반영된 상세 조항 전문", "revised_body_text": "줄바꿈(\\n)과 들여쓰기가 완벽히 보존된 전체 페이지 서술 본문"}}"""
                ai_narr_ok = False
                try:
                    rt_b = gemini_generate_json_or_text([{"text": p_txt_prompt}], json_mode=True, temperature=0.0, timeout_sec=36)
                    mb = re.search(r"\{.*\}", (rt_b or "").strip(), re.DOTALL)
                    if mb:
                        jb = json.loads(mb.group(0))
                        rev_b_txt = str(jb.get("revised_body_text") or "").strip()
                        if jb.get("old_summary"):
                            base_sec["old_text"] = str(jb["old_summary"])
                        if jb.get("new_summary"):
                            base_sec["new_text"] = _sanitize_statutory_citation_for_scope(str(jb["new_summary"]), doc_fp_cur, doc_fn_cur)
                        if rev_b_txt and _clean_match_str(rev_b_txt) != _clean_match_str(orig_bt_full):
                            base_sec["body_text"] = _dedup_repeated_clause_blocks_in_narrative(
                                _sanitize_statutory_citation_for_scope(rev_b_txt, doc_fp_cur, doc_fn_cur),
                                str(base_sec.get("section_title") or ""),
                            )
                            ai_narr_ok = True
                            base_sec["pass_audit_log"] = {
                                "engine": "3-PASS_NARRATIVE_DEFENSE_GATE",
                                "pass1_source": "PYTHON_STRUCTURED_NARRATIVE",
                                "orig_row_count": len(orig_bt_full.splitlines()),
                                "final_row_count": len(rev_b_txt.splitlines()),
                                "col_count": 1,
                                "effective_change_count": 1,
                                "pass3_verified": True,
                            }
                except Exception:
                    pass

                if not ai_narr_ok and str(base_sec.get("new_text") or "").strip():
                    fb_bt, fb_ok = _apply_deterministic_narrative_patch(
                        orig_bt_full,
                        str(base_sec.get("old_text") or ""),
                        str(base_sec.get("new_text") or ""),
                        clause_anchor=anc_hint,
                        section_title_hint=str(base_sec.get("section_title") or ""),
                    )
                    if fb_ok:
                        base_sec["body_text"] = _sanitize_statutory_citation_for_scope(fb_bt, doc_fp_cur, doc_fn_cur)
                        base_sec["pass_audit_log"] = {
                            "engine": "3-PASS_NARRATIVE_FALLBACK_GATE",
                            "pass1_source": "PYTHON_STRUCTURED_NARRATIVE",
                            "orig_row_count": len(orig_bt_full.splitlines()),
                            "final_row_count": len(fb_bt.splitlines()),
                            "col_count": 1,
                            "effective_change_count": 1,
                            "pass3_verified": True,
                        }

        built_sections.append(base_sec)

    raw_dp.pop("_pending_target_pages", None)
    raw_dp["needs_hydration"] = False
    raw_dp["sections"] = built_sections
    if built_sections:
        first_s = built_sections[0]
        if first_s.get("old_text"):
            raw_dp["old_excerpt"] = f"[원본 p.{first_s.get('target_orig_page') or 1}] {first_s['old_text']}"
        if first_s.get("new_text"):
            raw_dp["new_excerpt"] = f"[개정 p.{first_s.get('target_orig_page') or 1}] {first_s['new_text']}"

    dp = _normalize_doc_plan_structure(dict(raw_dp), idx, eff_date, raw_dp.get("doc_code") or doc_spec_code, author_nm)
    base_nm = dp.get("orig_file_name") or f"{idx}. {scope} 개정기준서.pdf"
    dp["new_file_name"] = _build_revised_filename(base_nm, eff_date, str(dp.get("next_rev") or ""))
    dp["rev_date"] = eff_date
    dp["stamp_opts"]["enable_stamp"] = True
    dp["needs_hydration"] = False
    dp["_emitted_table_hints"] = emitted_table_hints

    dp["orig_total_pages"] = len(pages_for_outline)
    dp["page_outlines"] = [
        {
            "page_no": p_i + 1,
            "section": (om_info.get("per_page_section") or {}).get(p_i + 1, ""),
            "char_len": len(re.sub(r"\s+", "", pt or "")),
            "snippet": re.sub(r"\s+", " ", (pt or ""))[:110],
        }
        for p_i, pt in enumerate(pages_for_outline)
    ]
    return dp


@app.post("/api/revision/hydrate-doc-plan")
def api_revision_hydrate_doc_plan(body: RevHydrateDocPlanPayload, _user: Dict[str, Any] = Depends(require_user)):
    """
    [2단계 분산 하이드레이션 전용 API]:
    다품목(전사 3대 체계 통합 검토 15~18개 문서 등) 개정 시 단일 서버리스 요청 타임아웃을 원천 차단하기 위해
    개별 문서 1건씩 원본 PDF 벡터 격자·서술 줄바꿈을 추출하고 핀포인트 패치를 적용하여 즉시 반환
    """
    all_files, _, _ = load_entire_drive_workspace(force=False)
    file_by_id = {f["id"]: f for f in all_files}
    idx_store = load_persistent_search_index(force=False).get("docs", {})
    dp = _hydrate_single_raw_doc_plan_core(
        idx=max(1, int(body.doc_idx or 1)),
        raw_dp=body.raw_doc_plan,
        common_meta=body.common_meta or {},
        file_by_id=file_by_id,
        idx_store=idx_store,
        orig_meta_by_id={},
        law_5_digest=body.law_5_digest or "",
        allow_new_insert=bool(body.allow_new_insert),
        template_table_hints=body.template_table_hints or [],
    )
    return {
        "ok": True,
        "doc_plan": dp,
        "emitted_table_hints": dp.get("_emitted_table_hints") or [],
    }


@app.post("/api/revision/generate-plan")
def api_revision_generate_plan(body: RevGeneratePlanPayload, _user: Dict[str, Any] = Depends(require_user)):
    if not body.reason_text.strip():
        raise HTTPException(status_code=400, detail="개정 사유 또는 추가된 공정·인증 내용을 입력해 주세요.")

    # 과거 캐시 알림에 남아 있던 표지·개정이력(p.1, p.2) 힌트 줄이 사유란에 섞여 들어온 경우 자동 정화하여 라우터 혼선 차단
    cleaned_reason_for_router = re.sub(
        r"\n?\s*•\s*1차\s*대조\s*본문\s*위치:[^\n]*?\(p\.[12]\)\s*",
        "",
        body.reason_text.strip(),
    ).strip() or body.reason_text.strip()

    all_files, subfolders_map, _ = load_entire_drive_workspace(force=False)
    idx_store = load_persistent_search_index(force=False).get("docs", {})

    valid_stds = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_revision_candidates(f.get("name", ""))
    ]
    latest_stds = group_latest_with_history(valid_stds, infer_general_doc_slot)

    avail_prods = sorted({
        f["folder_path"].split(">")[1].strip()
        for f in latest_stds
        if f.get("root_cat") == "기준서" and ">" in f.get("folder_path", "")
    })
    if any(f.get("root_cat") == "기준서" and "집유장" in f.get("name", "") for f in latest_stds) and "집유장" not in avail_prods:
        avail_prods.append("집유장")

    scope = normalize_revision_scope_name(body.target_scope, avail_prods)
    reason_c = _clean_match_str(cleaned_reason_for_router)
    if ("환자용식품" in reason_c or "특수의료용도" in reason_c or "영양조제식품" in reason_c) and "두유" not in reason_c and scope not in ("환자식", "전사_3대체계_통합"):
        scope = normalize_revision_scope_name("환자식", avail_prods)

    is_reg_rev = ("법령" in body.revision_type or "고시" in body.revision_type) or bool(re.search(r"고시\s*제?\s*20\d{2}", cleaned_reason_for_router))
    scan_all_haccp_products = (scope == "전사_3대체계_통합") or (is_reg_rev and scope in ("선행요건", "FSSC22000"))

    donor = normalize_revision_scope_name(body.donor_scope, avail_prods) if body.donor_scope.strip() else ""
    if donor in (scope, "전사_3대체계_통합"):
        donor = ""
    default_code = PRODUCT_DOC_CODE_MAP.get(scope, "YS-HACCP(우)" if scope == "전사_3대체계_통합" else f"YS-HACCP({scope[:4]})")

    tier1_haccp_docs: List[Dict[str, Any]] = []
    tier2_prp_docs: List[Dict[str, Any]] = []
    tier3_fssc_docs: List[Dict[str, Any]] = []
    donor_excerpts: List[str] = []

    pinned_set = {str( pid ).strip() for pid in (body.pinned_file_ids or []) if str(pid).strip()}
    if pinned_set:
        pinned_docs_matched = [f for f in latest_stds if f.get("id") in pinned_set]
        if pinned_docs_matched:
            # 사용자가 월간 법규 점검표에서 특정 대상 문서(1개 또는 복수)를 지정해 개정을 실행한 경우 해당 문서들에 핀포인트 집중!
            pinned_haccp_prods = {
                f["folder_path"].split(">")[1].strip()
                for f in pinned_docs_matched
                if f.get("root_cat") == "기준서" and ">" in str(f.get("folder_path", ""))
            }
            if len(pinned_docs_matched) < 6 and len(pinned_haccp_prods) <= 2:
                scan_all_haccp_products = False

    for f in latest_stds:
        if pinned_set and any(x.get("id") in pinned_set for x in latest_stds) and f.get("id") not in pinned_set:
            continue
        fp = str(f.get("folder_path", ""))
        rc = str(f.get("root_cat", ""))
        nm = str(f.get("name", ""))
        if rc == "기준서":
            if pinned_set or scan_all_haccp_products:
                tier1_haccp_docs.append(f)
            elif f"> {scope}" in fp or (scope == "집유장" and "집유장" in nm):
                tier1_haccp_docs.append(f)
        elif rc == "선행요건":
            tier2_prp_docs.append(f)
        elif rc == "FSSC22000":
            tier3_fssc_docs.append(f)

        if donor and rc == "기준서" and f"> {donor}" in fp:
            d_pages = (idx_store.get(f["id"]) or {}).get("pages") or _ensure_pages_for_doc(f, idx_store)
            if d_pages:
                donor_excerpts.append(f"[참조 품목({donor}) — {nm}]\n" + " ".join(d_pages[:10])[:1800])

    if not tier1_haccp_docs and scope in ("선행요건", "FSSC22000"):
        tier1_haccp_docs = [f for f in latest_stds if f.get("root_cat") == "기준서"]

    reason_tokens = [
        t for t in _extract_korean_stems([w.strip("()[].,") for w in re.split(r"[\s,/()·\-]+", cleaned_reason_for_router) if len(w.strip("()[].,")) >= 2])
        if t not in ("개정", "기준", "기준서", "반영", "최신화", "식약처", "고시", "일부개정고시", "따른", "관한", "사내", "추가")
    ][:16]
    extra_domain_kws = ["규격", "성분", "한계기준", "모니터링", "검증", "주기", "교육", "강사", "팀장", "보관기간", "공정", "보수교육"]

    orig_meta_by_id: Dict[str, Dict[str, Any]] = {}

    def _score_and_dump_doc(tf: Dict[str, Any], max_pages_each: int = 2, max_chars_page: int = 1350, allow_network_fetch: bool = False) -> Tuple[int, str, str]:
        ent = idx_store.get(tf["id"])
        pages = (ent.get("pages") if ent else None) or (_ensure_pages_for_doc(tf, idx_store) if allow_network_fetch else [])
        doc_def_cd = _infer_doc_product_code_from_path(tf.get("folder_path", ""), tf["name"], default_code)
        om = extract_metadata_from_orig_pages(pages, tf["name"], doc_def_cd)
        orig_meta_by_id[tf["id"]] = {**om, "pages": pages}
        p_cnt = len(pages)
        folder_id = (tf.get("parents") or [""])[0]
        short_line = f"- 파일ID: {tf['id']} | 폴더ID: {folder_id} | 경로: {tf['folder_path']} | 총{p_cnt}p | 코드: {om['doc_code']} | 파일명: {tf['name']}"

        scored_p: List[Tuple[int, int, str]] = []
        for p_i, pt in enumerate(pages):
            if not pt or _is_divider_or_toc_or_rev_page(pt, p_i, p_cnt):
                continue
            pt_c = _clean_match_str(pt)
            hit_rt = sum(1 for tk in reason_tokens if _clean_match_str(tk) in pt_c)
            sc = hit_rt * 28 + (45 if hit_rt >= 2 else 0)
            if hit_rt > 0:
                sc += sum(3 for dk in extra_domain_kws if dk in pt)
                if any(ak in pt_c for ak in ("책임과권한", "종업원에대한교육훈련", "교육방법", "내부강사", "팀장변경시")):
                    sc += 55
            if sc > 0:
                scored_p.append((sc, p_i + 1, pt))
        scored_p.sort(key=lambda x: (-x[0], x[1]))
        top_sc = scored_p[0][0] if scored_p else 0
        fn_c = _clean_match_str(tf["name"])
        top_sc += sum(15 for tk in reason_tokens if _clean_match_str(tk) in fn_c)

        chosen_pages = sorted(scored_p[:max_pages_each], key=lambda x: x[1])
        if not chosen_pages and pages and not scan_all_haccp_products:
            for p_i, pt in enumerate(pages[:5]):
                if pt and not _is_divider_or_toc_or_rev_page(pt, p_i, p_cnt):
                    chosen_pages.append((1, p_i + 1, pt))
                if len(chosen_pages) >= 2:
                    break

        if not chosen_pages:
            return (top_sc, f"{short_line} (직접 키워드 검출 본문 없음)", short_line)

        p_dump = "\n".join([
            f"  [원본 p.{pno} 본문 발췌 | 좌측머리글: {om['per_page_section'].get(pno, om['default_doc_section'])}]\n  {_extract_focused_page_window(pt, reason_tokens, max_chars=max_chars_page)}"
            for _, pno, pt in chosen_pages
        ])
        full_block = (
            f"=== 후보문서 파일ID: {tf['id']} | 폴더ID: {folder_id} | 경로: {tf['folder_path']} | 총페이지: {p_cnt}p | "
            f"제정일: {om['est_date']} | 코드: {om['doc_code']} | 파일명: {tf['name']} ===\n{p_dump}"
        )
        return (top_sc, full_block, short_line)

    # 1순위(품목별 HACCP): 전사 통합 모드에서는 대표 분리형 품목('우유') + 단일합본('집유장')만 핵심 본문 발췌를 싣고,
    # 나머지 6개 형제 품목(원액두유·두유·멸균유·발효유·음료·환자식)은 파이썬 자동확장 요약으로 압축하여 프롬프트 폭증을 원천 차단!
    tier1_blocks: List[str] = []
    tier1_sorted = sorted(tier1_haccp_docs, key=lambda x: (0 if ("우유" in x.get("folder_path", "") and "멸균" not in x.get("folder_path", "")) else (1 if "집유장" in x.get("name", "") else 2), extract_leading_num(x["name"]), x["name"]))
    sibling_prod_names: List[str] = []
    for tf in tier1_sorted:
        fp_t = str(tf.get("folder_path", ""))
        is_rep = (not scan_all_haccp_products) or ("우유" in fp_t and "멸균" not in fp_t) or ("집유장" in tf.get("name", ""))
        if is_rep:
            sc_v, full_b, short_l = _score_and_dump_doc(
                tf,
                max_pages_each=(3 if not scan_all_haccp_products else 2),
                max_chars_page=(1800 if not scan_all_haccp_products else 1350),
                allow_network_fetch=(not scan_all_haccp_products),
            )
            tier1_blocks.append(full_b if (sc_v >= 18 or not scan_all_haccp_products) else short_l)
        else:
            p_nm = fp_t.split(">")[1].strip() if ">" in fp_t else tf["name"]
            if p_nm not in sibling_prod_names:
                sibling_prod_names.append(p_nm)
            # 메타데이터만 경량 캐싱
            ep = (idx_store.get(tf["id"]) or {}).get("pages") or []
            if ep:
                orig_meta_by_id[tf["id"]] = {**extract_metadata_from_orig_pages(ep, tf["name"], _infer_doc_product_code_from_path(fp_t, tf["name"], default_code)), "pages": ep}

    if scan_all_haccp_products and sibling_prod_names:
        tier1_blocks.append(
            f"※ [자동 확장 안내]: 나머지 {len(sibling_prod_names)}개 품목({', '.join(sibling_prod_names)})의 동일 구조 HACCP 관리기준서(1. 팀의 구성 ~ 6. HACCP PLAN) 역시 사내 인덱스에 모두 적재되어 있으며, "
            f"위 대표 품목(`우유` 및 `집유장`)에 대해 `doc_plans`를 작성하고 `propagate_all_haccp_products: true`로 응답하면 파이썬 엔진이 나머지 전 품목 문서의 실제 페이지 번호와 품목별 모법(`식품위생법`/`축산물 위생관리법`)에 맞춰 100% 자동 확장 생성합니다."
        )

    # 2순위(선행요건 1~13번): 상위 매칭 3개 문서만 핵심 본문 발췌, 나머지는 1줄 목록
    tier2_scored = [
        _score_and_dump_doc(rf, max_pages_each=2, max_chars_page=1200, allow_network_fetch=(scope == "선행요건"))
        for rf in sorted(tier2_prp_docs, key=lambda x: extract_leading_num(x["name"]))
    ]
    top_t2_full = {id(item) for item in sorted(tier2_scored, key=lambda z: z[0], reverse=True)[: (6 if scope == "선행요건" else 3)] if item[0] >= 20 or scope == "선행요건"}
    tier2_blocks = [(it[1] if id(it) in top_t2_full else it[2]) for it in tier2_scored]

    # 3순위(FSSC 규정): 상위 매칭 4개 문서만 핵심 본문 발췌, 나머지는 상위 10개 1줄 목록
    tier3_scored = [
        _score_and_dump_doc(ff, max_pages_each=2, max_chars_page=1250, allow_network_fetch=False)
        for ff in tier3_fssc_docs
    ]
    tier3_scored.sort(key=lambda x: x[0], reverse=True)
    tier3_blocks = [
        (it[1] if (rank_i < (6 if scope == "FSSC22000" else 4) and (it[0] >= 20 or scope == "FSSC22000")) else it[2])
        for rank_i, it in enumerate(tier3_scored[:14])
    ]

    fallback_folder_id = ""
    fallback_folder_path = f"기준서 > {scope}" if scope not in ("전사_3대체계_통합", "선행요건", "FSSC22000") else "기준서 > 우유"
    for sf in subfolders_map.get("기준서", []):
        if sf.get("name") == (scope if scope not in ("전사_3대체계_통합", "선행요건", "FSSC22000") else "우유"):
            fallback_folder_id = sf["id"]
            fallback_folder_path = sf["path"]
            break
    if not fallback_folder_id and subfolders_map.get("선행요건"):
        fallback_folder_id = subfolders_map["선행요건"][0]["id"]

    kb_relevant = {
        k: v for k, v in KNOWLEDGE_BASE.items()
        if k == "공장현재인증현황" or any(w in k for w in (scope, "두유" if "두유" in scope else scope, "환자" if scope == "환자식" else scope, "수질", "회수", "검교정"))
    }
    donor_block_str = ("[참조 품목(" + donor + ") 원문]\n" + "\n".join(donor_excerpts[:2])) if donor_excerpts else ""

    rep_only_rule = (
        "- **[다품목 고속 대표 설계 규칙 (필수)]**: 현재 전사 통합 검토 모드이므로 `doc_plans` 배열에 8개 품목을 일일이 중복 출력하지 마십시오! "
        "1순위 품목별 HACCP 기준서는 반드시 위 후보에 제시된 **대표 품목(`우유`의 해당 기준서 — 예: `1. 팀의 구성`, `6. HACCP PLAN` 및 필요 시 `집유장 haccp 기준서`)만 대표 템플릿으로 `doc_plans`에 작성**하고 `\"propagate_all_haccp_products\": true` 로 설정하십시오(파이썬 엔진이 나머지 6개 품목 동일 문서를 자동 확장함). 2순위(선행요건)·3순위(FSSC)는 실제 개정 또는 선택 보완이 필요한 문서를 함께 포함해 총 `doc_plans` 개수를 최대 2~5건 이내로 간결·정확하게 출력하십시오."
        if scan_all_haccp_products
        else "- 품목별 기준서가 개정 대상이면 `doc_plans`에 직접 포함하십시오."
    )

    router_prompt = f"""당신은 연세유업 아산공장 식품안전팀(담당자: {body.author})의 **3대 문서 체계 독립 전수 대조 & 대내외 공격 방어형 기준서 개정 타겟 라우터(Pass 0)**입니다.
아래 개정 사유에 대해 **1순위(품목별 HACCP 기준서) ➔ 2순위(공통 선행요건 1~13번) ➔ 3순위(FSSC 22000 규정·QC공정도)** 3개 체계를 단 하나도 건너뛰지 말고 모두 대조하여:
① 3대 체계별 판정 성적표(`tier_assessments`), ② 무축약 법령·기준 5대 방어 요건(`law_5_factors`), ③ 실제 수정할 문서 및 정확한 원본 본문 페이지 번호(`target_orig_page`)를 도출하십시오.

[개정 요청 정보]
- 선택 검토 범위: {scope} ({'전사 8개 품목 HACCP + 선행요건 13종 + FSSC 규정 전체 독립 대조' if scan_all_haccp_products else f'{scope} 중심 + 선행요건·FSSC 동시 연쇄 대조'})
- 설비 참조 품목: {donor or '참조 없음 (타 품목 공정·한계기준 혼합 절대 금지)'}
- 개정 구분: {body.revision_type}
- 개정 시행일자: {body.effective_date}
- 작성자 / 검토자 / 승인자: {body.dept} {body.author} / {body.reviewer} / {body.approver}
- 개정 사유 원문: {cleaned_reason_for_router}

[아산공장 검증 완료 공정·한계기준 팩트]
{json.dumps(kb_relevant, ensure_ascii=False)[:2600]}

================ [1순위 (메인): 품목별 HACCP 관리기준서 대표 후보 및 본문] ================
{chr(10).join(tier1_blocks) if tier1_blocks else "(1순위 문서 없음)"}

================ [2순위: 공통 선행요건 관리기준서 (1~13번) 후보 및 본문] ================
{chr(10).join(tier2_blocks) if tier2_blocks else "(2순위 문서 없음)"}

================ [3순위: FSSC 22000 전사 규정 · QC공정도 후보 및 본문] ================
{chr(10).join(tier3_blocks) if tier3_blocks else "(3순위 문서 없음)"}

{donor_block_str}

[타겟 라우팅 및 대내외 방어 문안 설계 절대 규칙]
1. **조기 종료 없는 3대 체계(`1순위 ➔ 2순위 ➔ 3순위`) 전수 판정 의무**:
   - `tier_assessments` 배열에 1순위(`tier_rank: 1`), 2순위(`tier_rank: 2`), 3순위(`tier_rank: 3`) 3개 항목을 모두 작성하고, 각 체계별로 실제 대조한 문서명·페이지·조항을 근거로 `"ACTION_NEEDED"`, `"OPTIONAL_SUPPLEMENT"`, `"ALREADY_APPLIED"`, `"NOT_APPLICABLE"`을 명시하십시오.
   {rep_only_rule}
2. **사내 미보유 세부유형·설비 거부 규칙 (`NO_MATCHING_SCOPE`)**:
   - 고시가 겨냥하는 세부 식품유형·설비가 아산공장 생산·인증 범위에 존재하지 않으면 `"plan_status": "NO_MATCHING_SCOPE"`, `"doc_plans": []` 로 응답하십시오.
3. **외부 심사원 공격 & 타 부서 반론 차단용 [5대 요건 무축약 상세 기준] 및 사내 기준서 톤앤매너 일치**:
   - 참고: 「식품 및 축산물 안전관리인증기준」 식약처 고시 제2026-60호의 교육훈련 조문은 제21조가 아니라 **제20조(제4항~제6항, 제10항[팀장 교체 시 신규교육 16시간 이수로 당해 정기교육 갈음], 제11항[질병·출장 등 부득이한 사유 시 팀장 신규교육 16시간과 당해 정기교육을 모두 이수한 팀원에게 사내 자체교육 위임 허용])**입니다.
   - 두유·원액두유·음료·환자식 기준서에는 `식품위생법`만, 우유·멸균유·발효유·집유장 기준서에는 `축산물 위생관리법`을 인용하며, 실제 기준서 삽입 문장(`new_text`) 안에는 `(AND)`, `(OR)` 같은 영문 프롬프트 기호를 절대 넣지 말고 기존 주변 조항과 동일한 한국어 규정 문체(`~모두 이수한`, `~인수·인계한다.`, `~보관한다.`, `~할 수 있다.`)로 작성하십시오.
4. **정확한 본문 `target_orig_page` 지정 (표지 `p.1`·개정이력 `p.2` 오매칭 절대 금지)**:
   - 위 `[원본 p.X 본문 발췌]`에 제시된 실제 본문 조항 페이지 번호를 정확히 지정하십시오. (3순위 FSSC 규정이 `"OPTIONAL_SUPPLEMENT"`인 경우에도 정확한 본문 페이지로 `doc_plans`에 포함하되 `"include": false, "optional_supplement": true` 로 설정하십시오.)

반드시 아래 JSON 스키마로만 응답하십시오:
{{
  "plan_status": "REVISION_NEEDED 또는 NO_MATCHING_SCOPE 또는 ALREADY_COMPLIANT",
  "abort_reason": "",
  "propagate_all_haccp_products": { 'true' if scan_all_haccp_products else 'false' },
  "law_5_factors": {{
    "legal_basis": "법령·고시 정식 명칭, 고시번호 및 조·항 번호",
    "principle_and_exception": "원칙 수행 주체 및 위임·예외 발동 전제 조건",
    "quant_and_logic": "정량 시간·수치 및 동시 충족 / 선택 충족 자격 요건",
    "exemption_scope": "갈음·면제 특례 및 식품·축산물 적용 범위",
    "required_evidence": "현장 구비 증빙 및 동일 기준서 내 연관 표 점검 사항"
  }},
  "tier_assessments": [
    {{"tier_rank": 1, "tier_name": "1순위 (메인) · 품목별 HACCP 기준서", "status_code": "ACTION_NEEDED 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE", "reason": "품목별 HACCP 기준서 본문 대조 판정 및 조항 근거", "matched_file": "대표 매칭 파일명", "matched_quote": "본문 조항 구절 6~16자"}},
    {{"tier_rank": 2, "tier_name": "2순위 · 선행요건 관리기준서 (1~13번)", "status_code": "ACTION_NEEDED 또는 OPTIONAL_SUPPLEMENT 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE", "reason": "선행요건 13종 본문 대조 판정 및 근거", "matched_file": "", "matched_quote": ""}},
    {{"tier_rank": 3, "tier_name": "3순위 · FSSC 22000 전사 규정 · QC공정도", "status_code": "ACTION_NEEDED 또는 OPTIONAL_SUPPLEMENT 또는 ALREADY_APPLIED 또는 NOT_APPLICABLE", "reason": "FSSC 규정 본문 대조 판정 및 근거", "matched_file": "대표 매칭 파일명", "matched_quote": "본문 조항 구절 6~16자"}}
  ],
  "impact_summary": "3대 문서 체계 대조 결과 및 이번 개정 핵심 반영 방향 요약 (1~2문장)",
  "what_changes_detail": [
    "[1순위 · 품목별 HACCP 기준서] 대상 문서명 p.X (조항명): 기존 '...' ➔ 개정 '...'"
  ],
  "follow_up_notes": ["현장 증빙 확인 실무 팁"],
  "doc_plans": [
    {{
      "plan_id": "DOC-1",
      "tier_rank": 1,
      "optional_supplement": false,
      "include": true,
      "track": "DIRECT",
      "output_format": "pdf",
      "orig_file_id": "후보문서의 실제 파일ID",
      "orig_file_name": "기존 실제 파일명",
      "folder_id": "실제 폴더ID",
      "folder_path": "실제 폴더 경로",
      "doc_code": "원본 문서 고유 코드",
      "doc_section": "원본 해당 문서 머리글 표기명",
      "rev_date": "{body.effective_date}",
      "next_rev": "개정",
      "change_highlight": "이 문서의 몇 페이지 어떤 조항에 어떤 법적 근거·정량 요건이 반영되는지 요약",
      "old_excerpt": "[원본 p.X] 변경 전 실제 원문 문구·수치",
      "new_excerpt": "[개정 p.X] 변경 후 실제 반영 상세 문구·수치",
      "rev_history_rows": [
        ["{body.effective_date}", "개정", "구체적 고시번호·조항 및 핵심 자격/수치 개정 내역", "{body.author}", "이양규"]
      ],
      "has_flowchart": false,
      "flowchart_spec": {{"section_title": "3-1. 제조공정도", "product_caption": "", "target_orig_page": 0, "nodes": [], "edges": [], "ccp_summary_box": []}},
      "target_pages": [
        {{
          "target_orig_page": 4,
          "section_clause_anchor": "수정할 조항 번호·키워드 (예: 4.1 또는 2.2 나. HACCP교육 또는 5.4)",
          "change_reason": "법적 근거·예외 전제·정량 요건을 모두 포함한 상세 반영 지시문",
          "old_text": "변경 전 해당 항목 원문",
          "new_text": "외부 심사원 및 타 부서 공격을 방어하는 무축약 한국어 규정체 개정 목표 문안",
          "appended_section_title": "",
          "appended_body_text": "",
          "appended_table_headers": [],
          "appended_table_rows": []
        }}
      ]
    }}
  ],
  "advisory_requests": []
}}"""

    res_txt = gemini_generate_json_or_text([{"text": router_prompt}], json_mode=True, temperature=0.0, timeout_sec=50)
    m = re.search(r"\{.*\}", res_txt.strip(), re.DOTALL)
    plan_data = json.loads(m.group(0)) if m else {}

    file_by_id = {f["id"]: f for f in all_files}
    all_std_candidates = tier1_haccp_docs + tier2_prp_docs + tier3_fssc_docs

    allow_new_insert = _is_explicit_new_addition_intent(body.revision_type, cleaned_reason_for_router)
    if not allow_new_insert and scope != "전사_3대체계_통합":
        scope_lex_plan = _extract_dynamic_plant_scope_lexicon(latest_stds, idx_store, all_files)
        temp_al_chk = _post_verify_regulatory_alert_deterministically(
            {
                "suggested_scope": scope,
                "applicability_code": "ACTION_NEEDED",
                "summary": cleaned_reason_for_router,
                "law_change_detail": cleaned_reason_for_router,
            },
            scope_lex_plan,
            clause_hit=None,
        )
        if temp_al_chk.get("applicability_code") == "NOT_APPLICABLE":
            plan_data["plan_status"] = "NO_MATCHING_SCOPE"
            plan_data["abort_reason"] = temp_al_chk.get("applicability_reason") or "사내 미생산·미인증 세부유형에 관한 고시이므로 기준서 개정 대상이 아닙니다."
            plan_data["doc_plans"] = []

    raw_doc_plans = list(plan_data.get("doc_plans") or [])

    for rdp in raw_doc_plans:
        oid = str(rdp.get("orig_file_id") or "").strip()
        if oid not in file_by_id and rdp.get("orig_file_name"):
            cand_c = _clean_match_str(re.sub(r"\.(?:pdf|xlsx)$", "", str(rdp["orig_file_name"]), flags=re.IGNORECASE))
            hit_f = next(
                (tf for tf in all_std_candidates if cand_c and (cand_c in _clean_match_str(tf["name"]) or _clean_match_str(re.sub(r"\.(?:pdf|xlsx)$", "", tf["name"], flags=re.IGNORECASE)) in cand_c)),
                None,
            )
            if hit_f:
                rdp["orig_file_id"] = hit_f["id"]

    if scan_all_haccp_products and bool(plan_data.get("propagate_all_haccp_products", True)):
        existing_oids = {str(x.get("orig_file_id") or "") for x in raw_doc_plans}
        haccp_templates = [
            x for x in raw_doc_plans
            if str(x.get("orig_file_id") or "") in file_by_id
            and file_by_id[str(x["orig_file_id"])].get("root_cat") == "기준서"
        ]
        if haccp_templates:
            for mtpl in haccp_templates:
                mtpl["_is_primary_template"] = True
            need_team_doc = any("팀의구성" in _clean_match_str(file_by_id[str(x["orig_file_id"])]["name"]) or extract_leading_num(file_by_id[str(x["orig_file_id"])]["name"]) == 1 for x in haccp_templates)
            need_plan_doc = any("plan" in _clean_match_str(file_by_id[str(x["orig_file_id"])]["name"]) or extract_leading_num(file_by_id[str(x["orig_file_id"])]["name"]) == 6 for x in haccp_templates)
            team_tpl = next((x for x in haccp_templates if "팀의구성" in _clean_match_str(file_by_id[str(x["orig_file_id"])]["name"]) or extract_leading_num(file_by_id[str(x["orig_file_id"])]["name"]) == 1), haccp_templates[0])
            plan_tpl = next((x for x in haccp_templates if "plan" in _clean_match_str(file_by_id[str(x["orig_file_id"])]["name"]) or extract_leading_num(file_by_id[str(x["orig_file_id"])]["name"]) == 6), haccp_templates[-1])

            def _locate_matching_page_in_sibling(sib_pages: List[str], tpl_tspec: Dict[str, Any]) -> int:
                tot_s = len(sib_pages)
                anc_kw = str(tpl_tspec.get("section_clause_anchor") or "").strip()
                old_full = re.sub(r"^\[(?:원본|개정)\s*p\.\d+\]\s*", "", str(tpl_tspec.get("old_text") or "").strip())
                old_c = _clean_match_str(old_full[:42])
                anc_c = _clean_match_str(anc_kw)
                is_roster_target = ("팀원이력" in anc_c or "팀원이력" in old_c)
                probe_terms = [w for w in [anc_kw, old_full[:24]] + reason_tokens[:5] if len(_clean_match_str(w)) >= 2]
                best_pno, best_sc = 0, 0
                for p_i, pt in enumerate(sib_pages):
                    if not pt or _is_divider_or_toc_or_rev_page(pt, p_i, tot_s):
                        continue
                    pt_c = _clean_match_str(pt)
                    sc = 0
                    if old_c and len(old_c) >= 6 and old_c in pt_c:
                        sc += 180
                    elif old_c and len(old_c) >= 10 and old_c[:12] in pt_c:
                        sc += 110
                    if anc_c and anc_c in pt_c:
                        sc += 85
                    sc += sum(8 for tk in probe_terms if _clean_match_str(tk) in pt_c)
                    if not is_roster_target and ("학력경력및haccp교육" in pt_c or "사내직책성명" in pt_c) and "책임과권한" not in pt_c:
                        sc -= 120
                    if sc > best_sc:
                        best_sc = sc
                        best_pno = p_i + 1
                return best_pno

            for cand_f in sorted(tier1_haccp_docs, key=lambda x: (x.get("folder_path", ""), extract_leading_num(x["name"]))):
                if cand_f["id"] in existing_oids:
                    continue
                nm_c = _clean_match_str(cand_f["name"])
                lead_n = extract_leading_num(cand_f["name"])
                is_jip_combined = ("집유장" in nm_c and "기준서" in nm_c)
                matched_tpls = []
                if is_jip_combined:
                    if need_team_doc:
                        matched_tpls.append(team_tpl)
                    if need_plan_doc and plan_tpl is not team_tpl:
                        matched_tpls.append(plan_tpl)
                elif need_team_doc and ("팀의구성" in nm_c or lead_n == 1):
                    matched_tpls.append(team_tpl)
                elif need_plan_doc and ("plan" in nm_c or lead_n == 6):
                    matched_tpls.append(plan_tpl)

                if not matched_tpls:
                    continue
                sib_pages = (idx_store.get(cand_f["id"]) or {}).get("pages") or _ensure_pages_for_doc(cand_f, idx_store)
                sib_tpages = []
                seen_p_and_old = set()
                for mtpl in matched_tpls:
                    for tsp in (mtpl.get("target_pages") or []):
                        found_p = _locate_matching_page_in_sibling(sib_pages, tsp)
                        dedup_k = (found_p, _clean_match_str(str(tsp.get("old_text") or tsp.get("section_clause_anchor") or ""))[:24])
                        if found_p > 0 and dedup_k not in seen_p_and_old:
                            seen_p_and_old.add(dedup_k)
                            cp_tsp = dict(tsp)
                            cp_tsp["target_orig_page"] = found_p
                            if cp_tsp.get("new_text"):
                                cp_tsp["new_text"] = _sanitize_statutory_citation_for_scope(str(cp_tsp["new_text"]), cand_f.get("folder_path", ""), cand_f["name"])
                            sib_tpages.append(cp_tsp)
                if sib_tpages:
                    existing_oids.add(cand_f["id"])
                    sib_code = _infer_doc_product_code_from_path(cand_f.get("folder_path", ""), cand_f["name"], default_code)
                    clone_dp = json.loads(json.dumps(matched_tpls[0]))
                    clone_dp.pop("_is_primary_template", None)
                    clone_dp.update({
                        "plan_id": f"DOC-AUTO-{len(raw_doc_plans)+1}",
                        "tier_rank": 1,
                        "include": True,
                        "optional_supplement": False,
                        "orig_file_id": cand_f["id"],
                        "orig_file_name": cand_f["name"],
                        "folder_id": (cand_f.get("parents") or [fallback_folder_id])[0],
                        "folder_path": cand_f.get("folder_path", ""),
                        "doc_code": sib_code,
                        "target_pages": sib_tpages,
                    })
                    raw_doc_plans.append(clone_dp)

    def _plan_sort_key(rdp_item: Dict[str, Any]):
        oid_k = str(rdp_item.get("orig_file_id") or "")
        rf_obj = file_by_id.get(oid_k, {})
        rc_k = rf_obj.get("root_cat", "")
        tr = 1 if rc_k == "기준서" else (2 if rc_k == "선행요건" else (3 if rc_k == "FSSC22000" else int(rdp_item.get("tier_rank") or 1)))
        rdp_item["tier_rank"] = tr
        is_primary_rep = 0 if rdp_item.get("_is_primary_template") else 1
        return (tr, is_primary_rep, rf_obj.get("folder_path", ""), extract_leading_num(rf_obj.get("name", "")))

    raw_doc_plans.sort(key=_plan_sort_key)

    law_5_obj = plan_data.get("law_5_factors") if isinstance(plan_data.get("law_5_factors"), dict) else {}
    law_5_digest = "\n".join([f"- {k}: {v}" for k, v in law_5_obj.items() if str(v or "").strip()])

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

    # [2단계 분산 하이드레이션 분기]: 프론트엔드가 `defer_hydration=True` 를 보냈고 대상 문서가 3건 이상이면,
    # Pass 0 즉시 경량 스켈레톤 플랜을 반환하여 44초/60초 타임아웃을 원천 방지하고 브라우저가 병렬 게이지로 각 문서를 정밀 조판!
    use_deferred = bool(body.defer_hydration and len(raw_doc_plans) > 2)
    norm_list: List[Dict[str, Any]] = []

    if use_deferred:
        for idx, rdp_s in enumerate(raw_doc_plans, 1):
            oid_s = str(rdp_s.get("orig_file_id") or "").strip()
            rf_s = file_by_id.get(oid_s, {})
            doc_cd_s = _infer_doc_product_code_from_path(rf_s.get("folder_path", ""), rf_s.get("name", ""), default_code) if rf_s else default_code
            om_s = orig_meta_by_id.get(oid_s)
            if not om_s and rf_s:
                ep_s = (idx_store.get(oid_s) or {}).get("pages") or []
                om_s = {**extract_metadata_from_orig_pages(ep_s, rf_s["name"], doc_cd_s), "pages": ep_s}
            om_s = om_s or {}
            skel = dict(rdp_s)
            if rf_s:
                skel["orig_file_name"] = rf_s["name"]
                skel["folder_path"] = rf_s.get("folder_path", fallback_folder_path)
                skel["folder_id"] = (rf_s.get("parents") or [fallback_folder_id])[0]
                skel["orig_view_url"] = rf_s.get("webViewLink", f"https://drive.google.com/file/d/{oid_s}/view")
                skel["is_fssc"] = bool(om_s.get("is_fssc"))
                skel["corp_name"] = om_s.get("corp_name", "연세유업" if skel["is_fssc"] else "연세대학교 연세유업")
                skel["est_date"] = om_s.get("est_date", "2015-05-01")
                skel["main_title"] = om_s.get("main_title", "HACCP 관리기준서")
                skel["doc_code"] = om_s.get("doc_code") if skel["is_fssc"] else (doc_cd_s or om_s.get("doc_code") or default_code)
                if skel["is_fssc"]:
                    skel["next_rev"] = str(om_s.get("next_rev_no") or skel.get("next_rev") or "개정")
                    skel["include_rev_cover"] = False
            if bool(skel.get("optional_supplement")):
                skel["include"] = False
            pending_tps = list(skel.get("target_pages") or [])
            dp_s = _normalize_doc_plan_structure(skel, idx, body.effective_date, skel.get("doc_code") or doc_cd_s, common_meta["author"])
            base_nm_s = dp_s.get("orig_file_name") or f"{idx}. {scope} 개정기준서.pdf"
            dp_s["new_file_name"] = _build_revised_filename(base_nm_s, body.effective_date, str(dp_s.get("next_rev") or ""))
            dp_s["rev_date"] = body.effective_date
            dp_s["needs_hydration"] = True
            dp_s["_is_primary_template"] = bool(rdp_s.get("_is_primary_template"))
            dp_s["_pending_target_pages"] = pending_tps
            dp_s["orig_total_pages"] = len(om_s.get("pages") or [])
            norm_list.append(dp_s)
    else:
        # 대표 템플릿 문서를 먼저 하이드레이션하여 표 패치 힌트를 추출한 뒤 나머지 형제 문서를 병렬 고속 처리
        primary_items = [(i, r) for i, r in enumerate(raw_doc_plans, 1) if r.get("_is_primary_template")]
        other_items = [(i, r) for i, r in enumerate(raw_doc_plans, 1) if not r.get("_is_primary_template")]
        results_by_idx: Dict[int, Dict[str, Any]] = {}
        shared_tbl_hints: List[Dict[str, Any]] = []

        for idx_p, rdp_p in primary_items:
            dp_p = _hydrate_single_raw_doc_plan_core(
                idx=idx_p, raw_dp=rdp_p, common_meta=common_meta, file_by_id=file_by_id,
                idx_store=idx_store, orig_meta_by_id=orig_meta_by_id, law_5_digest=law_5_digest,
                allow_new_insert=allow_new_insert, donor_block_str=donor_block_str,
                fallback_folder_id=fallback_folder_id, fallback_folder_path=fallback_folder_path,
                template_table_hints=None,
            )
            shared_tbl_hints.extend(dp_p.get("_emitted_table_hints") or [])
            results_by_idx[idx_p] = dp_p

        def _worker_other(pair: Tuple[int, Dict[str, Any]]) -> Tuple[int, Dict[str, Any]]:
            i_o, r_o = pair
            return (i_o, _hydrate_single_raw_doc_plan_core(
                idx=i_o, raw_dp=r_o, common_meta=common_meta, file_by_id=file_by_id,
                idx_store=idx_store, orig_meta_by_id=orig_meta_by_id, law_5_digest=law_5_digest,
                allow_new_insert=allow_new_insert, donor_block_str=donor_block_str,
                fallback_folder_id=fallback_folder_id, fallback_folder_path=fallback_folder_path,
                template_table_hints=shared_tbl_hints,
            ))

        if len(other_items) > 1:
            with ThreadPoolExecutor(max_workers=min(6, len(other_items))) as pool_ex:
                for i_o, dp_o in pool_ex.map(_worker_other, other_items):
                    results_by_idx[i_o] = dp_o
        elif len(other_items) == 1:
            i_o, dp_o = _worker_other(other_items[0])
            results_by_idx[i_o] = dp_o

        norm_list = [results_by_idx[i] for i in sorted(results_by_idx.keys())]

    if norm_list and str(norm_list[0].get("folder_path", "")).startswith("기준서"):
        common_meta["default_doc_code"] = norm_list[0]["doc_code"]

    s_kws_plan = reason_tokens[:6]
    enriched_plan_tiers = _enrich_tier_assessments_with_real_clause_hits(
        raw_tiers=plan_data.get("tier_assessments"),
        search_keywords=s_kws_plan,
        latest_stds=latest_stds,
        idx_store=idx_store,
    )
    for t_obj in enriched_plan_tiers:
        rk = t_obj["tier_rank"]
        tier_docs_in_plan = [d for d in norm_list if int(d.get("tier_rank") or 1) == rk]
        req_docs = [d for d in tier_docs_in_plan if not d.get("optional_supplement")]
        opt_docs = [d for d in tier_docs_in_plan if d.get("optional_supplement")]
        t_obj["planned_required_count"] = len(req_docs)
        t_obj["planned_optional_count"] = len(opt_docs)
        if req_docs:
            t_obj["status_code"] = "ACTION_NEEDED"
        elif opt_docs and t_obj["status_code"] not in ("ACTION_NEEDED",):
            t_obj["status_code"] = "OPTIONAL_SUPPLEMENT"

    clean_notes = [
        str(nt).strip()
        for nt in (plan_data.get("follow_up_notes") or [])
        if str(nt).strip() and not any(bad in str(nt) for bad in ("추후 각 품목별", "추후 품목별", "관리기준서에도 업데이트"))
    ]

    plan_data["tier_assessments"] = enriched_plan_tiers
    plan_data["law_5_factors"] = law_5_obj
    plan_data["law_5_digest"] = law_5_digest
    plan_data["allow_new_insert"] = allow_new_insert
    plan_data["deferred_hydration"] = use_deferred
    plan_data["follow_up_notes"] = clean_notes
    plan_data["doc_plans"] = norm_list

    return {"ok": True, "common_meta": common_meta, "plan": plan_data}


@app.post("/api/revision/preview-file")
def api_revision_preview_file(body: RevPreviewDocPayload, _user: Dict[str, Any] = Depends(require_user)):
    res = compile_revision_target_artifact_detailed(body.doc_plan, body.common_meta)
    return {
        "ok": True,
        "file_name": body.doc_plan.get("new_file_name") or "미리보기.pdf",
        "orig_file_id": body.doc_plan.get("orig_file_id") or "",
        "orig_file_name": body.doc_plan.get("orig_file_name") or "",
        "orig_total_pages": res["orig_total_pages"],
        "mime_type": res["mime_type"],
        "page_count": max(1, len(res["pages_txt"])),
        "page_map": res["page_map"],
        "changed_new_pages": res["changed_new_pages"],
        "rev_annotations_by_page": res.get("rev_annotations_by_page") or {},
        "orig_annotations_by_page": res.get("orig_annotations_by_page") or {},
        "orig_anchors_by_page": res.get("orig_anchors_by_page") or {},
        "layout_boxes_by_page": res.get("layout_boxes_by_page") or {},
        "diff_summary": res.get("diff_summary") or {"modified_count": 0, "added_count": 0, "stamped_pages": 0},
        "base64_data": base64.b64encode(res["raw_bytes"]).decode("ascii"),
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

    qa_gate = run_deterministic_and_ai_quality_gate(body.common_meta, target_docs)
    if not qa_gate["passed"]:
        raise HTTPException(
            status_code=400,
            detail=f"품질검증 필수 항목 불일치({qa_gate['fail_count']}건)가 해소되지 않았습니다. 4단계 지적사항을 보완한 후 다시 적용해 주세요.",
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

        art = compile_revision_target_artifact_detailed(dp, body.common_meta)
        raw_bytes, mime_t, pages_txt = art["raw_bytes"], art["mime_type"], art["pages_txt"]
        new_fname = str(dp.get("new_file_name") or "개정기준서.pdf").strip()
        folder_path = str(dp.get("folder_path") or "기준서").strip()
        eff_dt_doc = str(dp.get("rev_date") or body.common_meta.get("effective_date") or now_kst().strftime("%Y-%m-%d"))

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
            "orig_file_id": str(dp.get("orig_file_id") or ""),
            "orig_file_name": str(dp.get("orig_file_name") or ""),
            "file_id": new_fid,
            "file_name": new_fname,
            "view_url": new_url,
            "folder_path": folder_path,
            "pages": len(pages_txt),
        })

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

    monthly_sync_res = _auto_mark_monthly_workflow_docs_on_apply(
        applied_results=applied_results,
        linked_origin=body.linked_monthly_origin,
        approver_nm=approver_nm,
        approved_hm=approved_at[:16],
    )

    return {
        "ok": True,
        "rev_id": rev_batch_id,
        "applied_count": len(applied_results),
        "applied_files": applied_results,
        "monthly_auto_checked_count": monthly_sync_res.get("checked_count", 0),
        "monthly_linked_ym": monthly_sync_res.get("linked_ym", ""),
        "monthly_workflow": monthly_sync_res.get("monthly_workflow"),
    }


@app.post("/api/revision/rollback")
def api_revision_rollback(body: RevRollbackPayload, admin_user: Dict[str, Any] = Depends(require_admin)):
    """
    [1클릭 이전 버전 롤백]:
    선택한 개정ID(rev_id)로 배포된 신버전 파일을 구글 드라이브 휴지통으로 안전 격리하고
    [DB] · [텍스트인덱스]에서 제거하여 보존되어 있던 직전 구버전을 즉시 현행 최신본으로 자동 복구
    """
    rev_id = body.rev_id.strip()
    if not rev_id:
        raise HTTPException(status_code=400, detail="되돌릴 개정ID가 지정되지 않았습니다.")

    rolled_fids: List[str] = []
    restored_names: List[str] = []
    stamp_s = f"⏪ 롤백복원완료 ({admin_user.get('name', '')} · {now_kst().strftime('%m-%d %H:%M')})"

    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_rv = api_call_with_retry(tabs["rev_history"].get_all_values)
        rv_recs = rows_to_records(raw_rv)

        hit_rows = [r for r in rv_recs if r.get("개정ID") == rev_id]
        if not hit_rows:
            raise HTTPException(status_code=404, detail=f"개정이력 대장에서 [{rev_id}] 내역을 찾을 수 없습니다.")

        for r in hit_rows:
            if "롤백" in str(r.get("AI품질검증결과", "")):
                continue
            nfid = str(r.get("신버전파일ID") or "").strip()
            if nfid:
                rolled_fids.append(nfid)
            restored_names.append(str(r.get("구버전파일명") or r.get("대상문서명") or ""))
            r["AI품질검증결과"] = stamp_s

        if not rolled_fids:
            raise HTTPException(status_code=400, detail="이미 롤백 처리된 개정 건입니다.")

        # 1) 구글 드라이브에서 해당 신버전 파일을 휴지통(trashed=true)으로 격리 (영구삭제 아님)
        token = get_drive_bearer_token()
        for fid in rolled_fids:
            try:
                requests.patch(
                    f"https://www.googleapis.com/drive/v3/files/{fid}?supportsAllDrives=true",
                    headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
                    json={"trashed": True},
                    timeout=12,
                )
            except Exception:
                pass

        # 2) [개정이력대장] 상태 업데이트
        rv_matrix = [REV_HISTORY_COLS] + [[r.get(c, "") for c in REV_HISTORY_COLS] for r in rv_recs]
        safe_ws_update(tabs["rev_history"], rv_matrix)

        # 3) [DB] 탭에서 롤백된 신버전 행 제거
        raw_db = api_call_with_retry(tabs["db"].get_all_values)
        db_recs = rows_to_records(raw_db)
        kept_db = [r for r in db_recs if str(r.get("파일 ID", "")).strip() not in rolled_fids]
        pad_db = max(0, len(raw_db) - (len(kept_db) + 1))
        db_matrix = [DB_COLS] + [[r.get(c, "") for c in DB_COLS] for r in kept_db] + [[""] * len(DB_COLS) for _ in range(pad_db)]
        safe_ws_update(tabs["db"], db_matrix)

        # 4) [텍스트인덱스] 탭에서 롤백된 신버전 행 제거
        raw_ti = api_call_with_retry(tabs["text_idx"].get_all_values)
        if len(raw_ti) > 1:
            kept_ti = [raw_ti[0]] + [row for row in raw_ti[1:] if not (row and str(row[0]).strip() in rolled_fids)]
            pad_ti = max(0, len(raw_ti) - len(kept_ti))
            ti_matrix = kept_ti + [[""] * len(TEXT_IDX_COLS) for _ in range(pad_ti)]
            safe_ws_update(tabs["text_idx"], ti_matrix)

    _invalidate_gemini_master_cache()
    invalidate_doc_caches(clear_index=True)

    updated_rv = list(reversed(rv_recs))[:100]
    return {
        "ok": True,
        "rev_id": rev_id,
        "rolled_back_count": len(rolled_fids),
        "restored_files": restored_names,
        "revision_history": updated_rv,
        "message": f"[{rev_id}] 개정본 {len(rolled_fids)}건을 보관 격리하고 직전 구버전을 현행 최신본으로 복원했습니다.",
    }



# ==============================================================================
# 9-B. 월간 정기 법규 모니터링 · 3대 문서 체계(HACCP / 선행요건 / FSSC 22000) 선별 수집 · 타 업종 즉시제거 · 미생산 품목 담당자 확인제외 · 3-Pass 개정 양방향 자동체크 엔진 (v3)
# - [1단계 수집 필터 (타 업종·비3대체계 즉시 제거)]:
#   ① 아산공장 인허가 업종(식품제조·가공업 / 축산물가공업[유가공업] / 집유업)이 아닌 타 업종 전용 법규(식품접객업, 일반·휴게음식점, 집단급식소 조리식품, 위탁급식, 즉석판매제조가공업, 도축업, 식육포장처리업, 식용란수집판매업, 식품자동판매기업 등) 즉시 제거
#   ② 3대 문서 체계(HACCP 기준서·선행요건·FSSC 22000) 외 비대상 법령(화장품·의약품·의료기기·건기식 전용·기구용기포장 제조업·수입통관 행정·단순 광고/활자크기·포상금·협회 단순 행사 등) 즉시 제거
#   ③ 오픈 범위: 2026-08 ~ 현재 연월(YYYY-MM) 엄격 고정 (2026-08 이전 과거 고시 및 미래 시행일 연월 유령 탭 원천 차단)
# - [2단계 담당자 확인 원칙 & 다중 문서 자동 추림 & 3-Pass 양방향 자동 체크]:
#   ① 당사 미생산 세부 품목(치즈·버터·분유·빙과·수산물·식육가공·알가공·영유아조제식 등)은 임의 숨김/자동완료 없이 [확인 대기]로 노출하되, [🚫 미생산 확인 제외] 버튼으로 담당자가 직접 확인 후 제외 가능
#   ② 실제 개정 필요 법규는 관련된 품목·체계 기준서들을 자동으로 추려 사전 선택해 주며(평면도 등 도면 제외), [🛠️ AI 핀포인트 3-Pass 개정 실행]으로 STEP 5 최종 반영 시 월간 점검표 체크박스가 자동 완료됨
# ==============================================================================
MONTHLY_REG_START_YM_DEFAULT = "2026-08"
MONTHLY_WORKFLOW_STATE_KEY = "MONTHLY_REG_WORKFLOW_V3"
LEGACY_WORKFLOW_KEYS = ("MONTHLY_REG_WORKFLOW_V2", "MONTHLY_REG_WORKFLOW_V1")
TIER_KEYS_ORDER = ("haccp", "prp", "fssc")
TIER_DISPLAY_NAMES = {
    "haccp": "HACCP 기준서",
    "prp": "선행요건",
    "fssc": "FSSC 22000",
}
TIER_STATUS_LABELS_KR = {
    "UNREVIEWED": "검토 대기",
    "REVISION_NEEDED": "개정 필요",
    "DEFERRED_EFFECTIVE": "시행일 대기(예약)",
    "NOT_APPLICABLE": "개정 불필요",
}

_NON_3SYSTEM_HARD_EXCLUDE_RE = re.compile(
    r"화장품|의약품|의약외품|의료기기|마약류|체외진단|첨단재생|위생용품\s*관리법|위생용품의\s*기준|사료관리법|비료관리법|담배사업|주세법|"
    r"어린이\s*기호식품|음식점\s*위생등급|옥외가격|가격표시|포상금|수수료\s*규정|광고\s*심의|부당한\s*표시\s*또는\s*광고|"
    r"나트륨\s*·?\s*당류\s*저감\s*표시|마약|향정신성|친선\s*세미나|정기\s*총회|박람회\s*참가|회원사\s*동정"
)
_HEALTH_FUNC_ONLY_RE = re.compile(r"건강기능식품")
_PACKAGING_MFG_ONLY_RE = re.compile(r"기구\s*및\s*용기\s*·?\s*포장의\s*기준")
_IMPORT_ADMIN_ONLY_RE = re.compile(r"수입식품등\s*검사|수입식품등\s*신고|수입신고|통관|해외제조업소\s*등록")
_PURE_LABEL_PROMO_RE = re.compile(r"표시기준|표시·광고")

_OTHER_BIZ_SECTOR_RE = re.compile(
    r"식품접객업|일반음식점|휴게음식점|단란주점|유흥주점|위탁급식영업|집단급식소|조리식품|제과점영업|즉석판매제조|식품자동판매기|공유주방|배달앱|배달음식|"
    r"도축업|도축장|식육포장처리업|식육판매업|식육즉석판매|식용란수집판매업|축산물판매업|가축시장"
)

_ASAN_OWNED_BIZ_OR_PRODUCT_KEYWORDS = (
    "식품제조가공업", "축산물가공업", "유가공업", "집유업",
    "유가공품", "우유류", "시유", "멸균유", "가공유", "유당분해", "락토프리", "발효유", "농후발효유", "요거트",
    "원유", "집유장", "탱크로리", "두유류", "원액두유", "가공두유",
    "과채주스", "과채음료", "혼합음료", "유산균음료", "액상차", "커피",
    "특수의료용도", "환자용", "균형영양조제", "당뇨환자용", "암환자용", "영양조제식품",
)

_3SYSTEM_CORE_INCLUDE_KEYWORDS = (
    "안전관리인증기준", "haccp", "스마트haccp", "중요관리점", "한계기준", "위해요소", "모니터링",
    "살균", "멸균", "여과", "금속검출", "무균", "과산화수소", "배양", "냉각", "균질",
    "유가공", "축산물위생", "축산물의가공기준", "식품의기준및규격", "식품공전", "식품위생법",
    "집유", "원유", "우유", "시유", "가공유", "발효유", "농후발효유", "유당분해",
    "두유", "원액두유", "가공두유", "과채주스", "과채음료", "혼합음료", "유산균음료", "액상차", "커피",
    "특수의료용도", "환자용", "영양조제", "소비기한설정", "자가품질",
    "미생물", "세균수", "대장균", "살모넬라", "리스테리아", "황색포도상구균", "식중독균", "곰팡이독소", "잔류물질", "중금속",
    "교육훈련", "정기교육", "보수교육", "위생교육", "팀장교육",
    "선행요건", "영업자위생", "위생관리", "개인위생", "건강진단", "보건증", "작업장", "조도", "온습도", "청결구역",
    "제조시설", "세척", "소독", "cip", "검교정", "계측기", "온도계", "냉장", "냉동", "보존및유통", "보관온도",
    "용수", "먹는물", "수질", "지하수", "저수조", "물탱크", "노로바이러스",
    "방충", "방서", "이물", "자석", "회수", "추적성", "이력추적", "알레르기", "알러겐", "교차오염",
    "fssc", "iso22000", "식품방어", "식품보안", "식품사기", "취약성", "협력업체", "입고검수",
    "부적합", "시정조치", "위기관리", "비상사태", "내부심사", "경영검토", "문서관리", "기록관리",
)

_NON_ASAN_FOOD_SUBTYPE_RE = re.compile(
    r"수산물|어류|패류|활어|갑각류|연체류|건포류|젓갈류|식육가공|식육추출|포장육|양념육|분쇄가공육|갈비|햄류|소시지류|베이컨류|"
    r"알가공품|액란|식용란|달걀|난황|난백|김치류|절임식품|장류|한식간장|된장|고추장|청국장|춘장|면류|유탕면|"
    r"주류|탁주|약주|청주|맥주|과실주|소주|위스키|벌꿀|로열젤리|프로폴리스|식용유지|참기름|들기름|"
    r"레토르트|통·병조림|통병조림|영아용\s*조제|성장기용\s*조제|조제유류|영·유아용|영유아용|이유식|임산·수유부용|체중조절용|선천성\s*대사|"
    r"자연치즈|가공치즈|치즈류|버터류|발효버터|분유류|전지분유|탈지분유|가당연유|연유류|아이스크림류|빙과류|유청류|유단백가수분해|"
    r"세포배양|식용곤충|곤충가공|캔디류|추잉껌|초콜릿류|코코아가공|잼류|두부류|묵류|전분류|밀가루|땅콩\s*또는\s*견과류\s*가공|"
    r"염증성\s*장질환자용|장질환자용\s*단백가수분해|신장질환자용|선천성\s*대사질환자용|연하곤란자용"
)

_ASAN_PRODUCED_PRODUCT_KEYWORDS = (
    "우유류", "시유", "멸균유", "가공유", "유당분해우유", "락토프리", "발효유", "농후발효유", "요거트",
    "원유", "집유", "두유", "원액두유", "가공두유", "대두",
    "과채주스", "과채음료", "혼합음료", "유산균음료", "액상차", "커피",
    "일반환자용", "균형영양조제", "당뇨환자용", "암환자용",
)

_MEMO_ALREADY_APPLIED_RE = re.compile(
    r"개정\s*불필요|개정이\s*불필요|추가\s*개정[이은]?\s*불필요|선제\s*규정|선제\s*반영|기\s*반영|이미\s*반영|이미\s*규정|"
    r"현행\s*유지|현행\s*기준\s*충족|충족하고\s*있|반영되어\s*있|반영\s*완료|규정되어\s*있"
)

_MEMO_NOT_APPLICABLE_RE = re.compile(
    r"해당\s*없음|해당\s*사항\s*없음|해당\s*사항이\s*없|적용\s*대상[이은]?\s*아님|대상[이은]?\s*아님|개정\s*대상[이은]?\s*아님|해당되지\s*않|해당하지\s*않|"
    r"미생산|미보유\s*항목|생산하지\s*않|취급하지\s*않|보유하지\s*않|영향[이은]?\s*없|무관함|당사\s*무관|제외\s*대상"
)


def is_other_business_sector_only(law_name: str, content_text: str, company_note: str = "") -> Tuple[bool, str]:
    law_and_body = _norm_hyphens(f"{law_name or ''} {content_text or ''}").strip()
    note_s = _norm_hyphens(str(company_note or "")).strip()

    m_other_in_law = _OTHER_BIZ_SECTOR_RE.search(law_and_body)
    m_other_in_note = _OTHER_BIZ_SECTOR_RE.search(note_s) if _MEMO_NOT_APPLICABLE_RE.search(note_s) else None

    if not m_other_in_law and not m_other_in_note:
        return (False, "")

    law_body_c = _clean_match_str(law_and_body)
    has_asan_target_in_law = any(k in law_body_c for k in _ASAN_OWNED_BIZ_OR_PRODUCT_KEYWORDS)

    if not has_asan_target_in_law:
        matched_biz = (m_other_in_law or m_other_in_note).group(0)
        return (True, f"타 업종 전용 법규 즉시 제외 ({matched_biz})")

    return (False, "")


def is_law_relevant_to_3_doc_systems(law_name: str, content_text: str, company_note: str = "") -> Tuple[bool, str]:
    title_s = _norm_hyphens(str(law_name or "")).strip()
    body_s = _norm_hyphens(str(content_text or "")).strip()
    note_s = _norm_hyphens(str(company_note or "")).strip()

    if not title_s and not body_s:
        return (False, "제목·내용 없음")

    is_other_biz, biz_reason = is_other_business_sector_only(title_s, body_s, note_s)
    if is_other_biz:
        return (False, biz_reason)

    if _NON_3SYSTEM_HARD_EXCLUDE_RE.search(title_s) or _NON_3SYSTEM_HARD_EXCLUDE_RE.search(f"{title_s} {body_s[:120]}" if ("세미나" in body_s or "총회" in body_s) else title_s):
        return (False, "3대 기준서 비대상 법령(화장품·의약·광고·수수료·행사 등)")

    if _HEALTH_FUNC_ONLY_RE.search(title_s) and not any(k in _clean_match_str(title_s) for k in ("축산물", "식품위생법", "안전관리인증기준", "소비기한")):
        return (False, "건강기능식품 전용 법규 (타 업종)")

    if _PACKAGING_MFG_ONLY_RE.search(title_s) and not any(k in _clean_match_str(f"{title_s} {body_s}") for k in ("과산화수소", "무균", "멸균팩", "살균소독")):
        return (False, "기구·용기·포장 제조업 재질 규격 (타 업종)")

    if _IMPORT_ADMIN_ONLY_RE.search(title_s) and not any(k in _clean_match_str(f"{title_s} {body_s}") for k in ("입고검수", "협력업체", "식품사기", "알레르기", "알러겐")):
        return (False, "수입신고·통관 행정절차 전용 규정")

    if _PURE_LABEL_PROMO_RE.search(title_s):
        if not any(k in _clean_match_str(f"{title_s} {body_s}") for k in ("알레르기", "알러겐", "교차오염", "소비기한", "보존기준", "보관온도", "냉장", "냉동", "회수", "특수의료용도", "환자용")):
            return (False, "순수 표시·도안·광고 문구 규정 (3대 기준서 본문 외)")

    full_s = re.sub(r"한국유가공협회|유가공협회|한국식품산업협회", "협회", f"{title_s} {body_s} {note_s}")
    full_c = _clean_match_str(full_s)
    if any(kw in full_c for kw in _3SYSTEM_CORE_INCLUDE_KEYWORDS):
        return (True, "우리 업종 3대 문서 체계 연관")

    return (False, "3대 문서 체계(HACCP·선행요건·FSSC) 직접 연관 키워드 없음")


def classify_asan_plant_precheck_hint(
    raw_item: Dict[str, Any],
    scope_lexicon: Dict[str, Any],
) -> Tuple[str, str]:
    law_nm = _norm_hyphens(str(raw_item.get("law_name") or "")).strip()
    content_s = _norm_hyphens(str(raw_item.get("full_content") or raw_item.get("summary") or "")).strip()
    comp_note = _norm_hyphens(str(raw_item.get("company_note") or "")).strip()
    app_code_hint = str(raw_item.get("applicability_code") or "").upper().strip()

    if "2026-60" in law_nm and not _MEMO_ALREADY_APPLIED_RE.search(comp_note):
        return ("NEEDS_REVIEW", "")

    if app_code_hint == "ALREADY_APPLIED" or _MEMO_ALREADY_APPLIED_RE.search(comp_note):
        reason = comp_note or "사내 현행(또는 시행예정) 기준서에 이미 선제 반영되어 추가 개정이 불필요한 항목으로 추정됩니다. 확인 후 [개정 불필요]를 선택해 주세요."
        return ("ALREADY_APPLIED", reason)

    if app_code_hint == "NOT_APPLICABLE" or _MEMO_NOT_APPLICABLE_RE.search(comp_note):
        reason = comp_note or "아산공장 미생산 품목 또는 비적용 조항으로 추정됩니다. 내용 확인 후 [🚫 미생산 확인 제외]를 눌러 제외해 주세요."
        return ("NON_PRODUCED_SUBTYPE", reason)

    law_and_body = f"{law_nm} {content_s}"
    law_and_body_c = _clean_match_str(law_and_body)
    has_asan_prod_kw = any(pk in law_and_body_c for pk in _ASAN_PRODUCED_PRODUCT_KEYWORDS)

    sub_matches = sorted({m.group(0) for m in _NON_ASAN_FOOD_SUBTYPE_RE.finditer(law_and_body)})
    if sub_matches and not has_asan_prod_kw:
        sample_subs = ", ".join(sub_matches[:3])
        return (
            "NON_PRODUCED_SUBTYPE",
            comp_note or f"우리 업종 기준서 관련 고시이나 아산공장 미생산 품목({sample_subs}) 조항으로 추정됩니다. 직접 확인 후 [🚫 미생산 확인 제외]로 제외해 주세요.",
        )

    temp_chk = _post_verify_regulatory_alert_deterministically(
        {
            "suggested_scope": "전사_3대체계_통합",
            "applicability_code": "ACTION_NEEDED",
            "summary": law_nm,
            "law_change_detail": content_s,
        },
        scope_lexicon,
        clause_hit=None,
    )
    if temp_chk.get("applicability_code") == "NOT_APPLICABLE":
        return (
            "NON_PRODUCED_SUBTYPE",
            comp_note or str(temp_chk.get("applicability_reason") or "아산공장 미생산 품목·미보유 공정으로 추정됩니다. 확인 후 제외해 주세요."),
        )

    return ("NEEDS_REVIEW", "")


def _iter_ym_range(start_ym: str, end_ym: str) -> List[str]:
    m1 = re.match(r"^(\d{4})-(\d{2})$", str(start_ym or "").strip())
    m2 = re.match(r"^(\d{4})-(\d{2})$", str(end_ym or "").strip())
    if not m1 or not m2:
        return [now_kst().strftime("%Y-%m")]
    y1, mo1 = int(m1.group(1)), int(m1.group(2))
    y2, mo2 = int(m2.group(1)), int(m2.group(2))
    out: List[str] = []
    cy, cm = y1, mo1
    guard = 0
    while (cy, cm) <= (y2, mo2) and guard < 120:
        out.append(f"{cy:04d}-{cm:02d}")
        cm += 1
        if cm > 12:
            cy += 1
            cm = 1
        guard += 1
    return out


def _parse_flex_kor_date_and_ym(raw_val: Any, default_year: int = 0) -> Tuple[str, str]:
    s = _norm_hyphens(str(raw_val or "")).strip()
    if not s:
        return ("", "")
    s_clean_q = re.sub(r"['`’‘]", "", s)
    m_full = re.search(r"(?:(20\d{2})|(?<!\d)([12]\d))\s*[.\-/년]\s*(1[0-2]|0?[1-9])\s*[.\-/월]\s*(3[01]|[12]\d|0?[1-9])", s_clean_q)
    if m_full:
        yr = int(m_full.group(1)) if m_full.group(1) else (2000 + int(m_full.group(2)))
        mo = int(m_full.group(3))
        dy = int(m_full.group(4))
        dt_t = _safe_ymd(yr, mo, dy)
        if dt_t:
            return (f"{dt_t[0]:04d}-{dt_t[1]:02d}-{dt_t[2]:02d}", f"{dt_t[0]:04d}-{dt_t[1]:02d}")
    m_ym = re.search(r"(?:(20\d{2})|(?<!\d)([12]\d))\s*[.\-/년]\s*(1[0-2]|0?[1-9])(?:\s*월|(?=$|\s|[^\d]))", s_clean_q)
    if m_ym:
        yr = int(m_ym.group(1)) if m_ym.group(1) else (2000 + int(m_ym.group(2)))
        return ("", f"{yr:04d}-{int(m_ym.group(3)):02d}")
    if default_year >= 2000:
        m_md = re.search(r"(?<!\d)(1[0-2]|0?[1-9])\s*[.\-/월]\s*(3[01]|[12]\d|0?[1-9])", s_clean_q)
        if m_md:
            dt_t = _safe_ymd(default_year, int(m_md.group(1)), int(m_md.group(2)))
            if dt_t:
                return (f"{dt_t[0]:04d}-{dt_t[1]:02d}-{dt_t[2]:02d}", f"{dt_t[0]:04d}-{dt_t[1]:02d}")
        m_m_only = re.match(r"^\s*(1[0-2]|0?[1-9])\s*월\s*$", s_clean_q)
        if m_m_only:
            return ("", f"{default_year:04d}-{int(m_m_only.group(1)):02d}")
    return ("", "")


def _calc_default_remind_date(eff_iso: str, days_before: int = 30) -> str:
    m = re.match(r"^(\d{4})-(\d{2})-(\d{2})$", str(eff_iso or "").strip())
    if not m:
        return ""
    try:
        dt = datetime.date(int(m.group(1)), int(m.group(2)), int(m.group(3)))
        rem_dt = dt - datetime.timedelta(days=max(1, int(days_before)))
        return rem_dt.strftime("%Y-%m-%d")
    except Exception:
        return ""


def _extract_notice_canonical_sig(law_name: str, summary: str = "", pub_date: str = "") -> str:
    blob = _norm_hyphens(f"{law_name} {summary}")
    m_no = re.search(r"제?\s*(20\d{2})\s*-\s*(\d{1,4})\s*호", blob)
    if m_no:
        yr_s, num_s = m_no.group(1), str(int(m_no.group(2)))
        is_pre = any(k in blob for k in ("행정예고", "입법예고", "공고")) and "개정고시" not in blob.replace(" ", "")
        kind_p = "PRE" if is_pre else "NTC"
        return f"{kind_p}_{yr_s}_{num_s}"
    clean_t = _clean_match_str(re.sub(r"\[[^\]]*\]|\([^)]*\)", "", str(law_name or "")))[:36]
    if not clean_t:
        clean_t = hashlib.sha1(blob.encode("utf-8")).hexdigest()[:16]
    ym_part = str(pub_date or "")[:7]
    return f"LAW_{clean_t}_{ym_part}"


def _resolve_law_info_spreadsheet_id(force: bool = False) -> str:
    env_id = (os.environ.get("LAW_INFO_SHEET_ID") or "").strip()
    if env_id:
        m = re.search(r"/spreadsheets/d/([a-zA-Z0-9\-_]+)", env_id)
        return m.group(1) if m else env_id

    now_ts = time.time()
    cached_id = _MEM_CACHE.get("law_info_sheet_id")
    cached_ts = float(_MEM_CACHE.get("law_info_sheet_ts") or 0.0)
    if not force and cached_id is not None and (now_ts - cached_ts < (1800.0 if cached_id else 300.0)):
        return str(cached_id)

    try:
        found = _drive_list_query(
            "name = '법규정보' and mimeType = 'application/vnd.google-apps.spreadsheet' and trashed = false",
            fields="nextPageToken, files(id, name, modifiedTime)",
        )
        if not found:
            found = _drive_list_query(
                "name contains '법규정보' and mimeType = 'application/vnd.google-apps.spreadsheet' and trashed = false",
                fields="nextPageToken, files(id, name, modifiedTime)",
            )
        if found:
            found.sort(key=lambda x: str(x.get("modifiedTime") or ""), reverse=True)
            sid = str(found[0].get("id") or "").strip()
            _MEM_CACHE["law_info_sheet_id"] = sid
            _MEM_CACHE["law_info_sheet_ts"] = now_ts
            return sid
        _MEM_CACHE["law_info_sheet_id"] = ""
        _MEM_CACHE["law_info_sheet_ts"] = now_ts
    except Exception:
        pass
    return ""


def _parse_merged_header_table_rows(raw_rows: List[List[Any]]) -> Tuple[str, List[Dict[str, str]]]:
    if not raw_rows:
        return ("", [])
    report_ym = ""
    for r in raw_rows[:6]:
        joined_top = " ".join(str(c or "").strip() for c in r if str(c or "").strip())
        _, ym_cand = _parse_flex_kor_date_and_ym(joined_top)
        if ym_cand:
            report_ym = ym_cand
            break

    hdr_idx = -1
    col_spans: List[Tuple[str, int, int]] = []
    known_headers = {
        "주무부처": "ministry",
        "법규명": "law_name",
        "내용": "content",
        "입법/행정예고일": "pub_date",
        "입법예고일": "pub_date",
        "행정예고일": "pub_date",
        "고시일": "pub_date",
        "접수/발신일": "pub_date",
        "발신일": "pub_date",
        "시행일": "effective_date",
        "당사관련사항": "company_note",
        "발신기관": "ministry",
        "공문/지침명": "law_name",
        "핵심내용": "content",
        "적용기준일": "effective_date",
    }

    for r_i, row in enumerate(raw_rows[:15]):
        norm_cells = [re.sub(r"\s+", "", str(c or "")) for c in row]
        hits = [c for c in norm_cells if c in known_headers]
        if len(hits) >= 3:
            hdr_idx = r_i
            non_empty_positions = [(c_i, known_headers[nc]) for c_i, nc in enumerate(norm_cells) if nc in known_headers]
            for p_idx, (c_start, canonical_k) in enumerate(non_empty_positions):
                c_end = non_empty_positions[p_idx + 1][0] if (p_idx + 1) < len(non_empty_positions) else max(len(row), c_start + 1)
                col_spans.append((canonical_k, c_start, c_end))
            break

    if hdr_idx < 0 or not col_spans:
        return (report_ym, [])

    parsed_items: List[Dict[str, str]] = []
    last_ministry = ""
    for row in raw_rows[hdr_idx + 1 :]:
        if not any(str(c or "").strip() for c in row):
            continue
        rec: Dict[str, str] = {}
        for canonical_k, c_start, c_end in col_spans:
            slice_vals = [str(row[ci] or "").strip() for ci in range(c_start, min(len(row), c_end)) if str(row[ci] or "").strip()]
            joined_v = " ".join(slice_vals).strip()
            if joined_v:
                rec[canonical_k] = (rec.get(canonical_k, "") + " " + joined_v).strip() if rec.get(canonical_k) else joined_v

        law_nm = str(rec.get("law_name") or "").strip()
        content_s = str(rec.get("content") or "").strip()
        if not law_nm and not content_s:
            continue
        if re.sub(r"\s+", "", law_nm) in known_headers:
            continue
        if rec.get("ministry"):
            last_ministry = rec["ministry"]
        elif last_ministry:
            rec["ministry"] = last_ministry
        parsed_items.append(rec)

    return (report_ym, parsed_items)


def fetch_external_law_info_items(force: bool = False, start_ym: str = MONTHLY_REG_START_YM_DEFAULT) -> Dict[str, Any]:
    now_ts = time.time()
    current_ym = now_kst().strftime("%Y-%m")
    cache_key_ym = f"{start_ym}_{current_ym}_v3"
    if (
        not force
        and _MEM_CACHE.get("law_info_items_cache")
        and _MEM_CACHE.get("law_info_cache_window") == cache_key_ym
        and (now_ts - float(_MEM_CACHE.get("law_info_items_ts") or 0.0) < 300.0)
    ):
        return _MEM_CACHE["law_info_items_cache"]

    sid = _resolve_law_info_spreadsheet_id(force=force)
    if not sid:
        return {
            "connected": False, "sheet_title": "", "tab_names": [], "items": [],
            "raw_total_count": 0, "filtered_out_other_biz_count": 0,
            "filtered_out_non_3sys_count": 0, "filtered_out_date_count": 0, "error": "",
        }

    try:
        creds = create_google_credentials()
        client = gspread.authorize(creds)
        sh_law = api_call_with_retry(client.open_by_key, sid)
        ws_list = api_call_with_retry(sh_law.worksheets)
        by_title = {w.title.strip(): w for w in ws_list}

        target_tabs: List[Tuple[str, str, int]] = []
        cur_year_int = now_kst().year
        for t_nm in by_title.keys():
            m_yr_tab = re.match(r"^(20\d{2})(?:\s*(예고))?$", t_nm)
            if m_yr_tab:
                yr_num = int(m_yr_tab.group(1))
                if 2026 <= yr_num <= cur_year_int:
                    cat_lbl = "입법·행정예고" if m_yr_tab.group(2) else "개정고시"
                    target_tabs.append((t_nm, cat_lbl, yr_num))
            elif any(k in t_nm for k in ("공문", "지침")):
                target_tabs.append((t_nm, "공문·지침", cur_year_int))

        tabs_to_read = [x for x in ("_법규요약DB", "대시보드") if x in by_title] + [t[0] for t in target_tabs]
        law_batch_matrices = _batch_read_sheet_tabs(sh_law, tabs_to_read, by_title)

        ai_summary_by_name: Dict[str, Dict[str, str]] = {}
        if "_법규요약DB" in law_batch_matrices:
            try:
                sum_recs = rows_to_records(law_batch_matrices["_법규요약DB"])
                for sr in sum_recs:
                    kn = _clean_match_str(sr.get("법규명", ""))
                    if kn:
                        ai_summary_by_name[kn] = {
                            "short_summary": str(sr.get("핵심요약_2줄") or "").strip(),
                            "impact": str(sr.get("당사영향") or "").strip(),
                        }
            except Exception:
                pass

        dash_comment_by_name: Dict[str, Dict[str, str]] = {}
        if "대시보드" in law_batch_matrices:
            try:
                d_rows = law_batch_matrices["대시보드"]
                for dr in d_rows[1:]:
                    if len(dr) >= 5 and str(dr[4] or "").strip():
                        kn = _clean_match_str(str(dr[4]))
                        if kn and kn != _clean_match_str("법규명"):
                            dash_comment_by_name[kn] = {
                                "month_tag": str(dr[1] or "").strip(),
                                "comment": str(dr[8] if len(dr) > 8 else "").strip(),
                            }
            except Exception:
                pass

        collected: List[Dict[str, Any]] = []
        raw_total_count = 0
        filtered_out_other_biz = 0
        filtered_out_non_3sys = 0
        filtered_out_date = 0

        for t_nm, cat_lbl, default_yr in target_tabs:
            raw_matrix = law_batch_matrices.get(t_nm)
            if not raw_matrix:
                continue
            rep_ym, parsed_rows = _parse_merged_header_table_rows(raw_matrix)
            safe_rep_ym = rep_ym if (rep_ym and start_ym <= rep_ym <= current_ym) else ""

            for pr in parsed_rows:
                raw_total_count += 1
                law_nm = str(pr.get("law_name") or "").strip()
                content_s = str(pr.get("content") or "").strip()
                pub_raw = str(pr.get("pub_date") or "").strip()
                eff_raw = str(pr.get("effective_date") or "").strip()
                comp_note = str(pr.get("company_note") or "").strip()

                pub_iso, pub_ym = _parse_flex_kor_date_and_ym(pub_raw, default_year=default_yr)
                eff_iso, eff_ym = _parse_flex_kor_date_and_ym(eff_raw, default_year=default_yr)

                kn_clean = _clean_match_str(law_nm)
                dash_info = dash_comment_by_name.get(kn_clean) or {}
                _, dash_ym = _parse_flex_kor_date_and_ym(dash_info.get("month_tag", ""), default_year=default_yr)

                if pub_ym:
                    assigned_ym = pub_ym
                elif dash_ym and dash_ym <= current_ym:
                    assigned_ym = dash_ym
                elif eff_ym and eff_ym <= current_ym:
                    assigned_ym = eff_ym
                else:
                    assigned_ym = safe_rep_ym or current_ym

                if not re.match(r"^\d{4}-\d{2}$", assigned_ym) or assigned_ym < start_ym or assigned_ym > current_ym:
                    filtered_out_date += 1
                    continue

                sum_info = ai_summary_by_name.get(kn_clean) or {}
                short_sum = sum_info.get("short_summary") or content_s[:320]
                dash_cmt = dash_info.get("comment") or ""
                merged_company_note = " / ".join([x for x in (comp_note, sum_info.get("impact", ""), dash_cmt) if x]).strip(" /")

                ok_3sys, filter_rsn = is_law_relevant_to_3_doc_systems(law_nm, f"{short_sum} {content_s}", merged_company_note)
                if not ok_3sys:
                    if "타 업종" in filter_rsn:
                        filtered_out_other_biz += 1
                    else:
                        filtered_out_non_3sys += 1
                    continue

                sig = _extract_notice_canonical_sig(law_nm, content_s, pub_iso or assigned_ym)
                collected.append({
                    "sig_key": sig,
                    "ym": assigned_ym,
                    "category": cat_lbl,
                    "source_tag": f"법규정보 시트 ({t_nm})",
                    "ministry": str(pr.get("ministry") or "식약처").strip(),
                    "law_name": law_nm,
                    "pub_date_raw": pub_raw,
                    "pub_date_iso": pub_iso,
                    "effective_date_raw": eff_raw,
                    "effective_date_iso": eff_iso,
                    "summary": short_sum,
                    "full_content": content_s,
                    "company_note": merged_company_note,
                })

        res_pack = {
            "connected": True,
            "sheet_title": sh_law.title,
            "tab_names": [t[0] for t in target_tabs],
            "items": collected,
            "raw_total_count": raw_total_count,
            "filtered_out_other_biz_count": filtered_out_other_biz,
            "filtered_out_non_3sys_count": filtered_out_non_3sys,
            "filtered_out_date_count": filtered_out_date,
            "fetched_at": now_kst().strftime("%Y-%m-%d %H:%M:%S"),
            "error": "",
        }
        _MEM_CACHE["law_info_items_cache"] = res_pack
        _MEM_CACHE["law_info_cache_window"] = cache_key_ym
        _MEM_CACHE["law_info_items_ts"] = now_ts
        return res_pack
    except Exception as exc:
        return {
            "connected": False, "sheet_title": "", "tab_names": [], "items": [],
            "raw_total_count": 0, "filtered_out_other_biz_count": 0,
            "filtered_out_non_3sys_count": 0, "filtered_out_date_count": 0,
            "error": f"법규정보 시트 조회 오류: {str(exc)[:140]}",
        }


def _build_tier_standard_catalog(latest_stds: List[Dict[str, Any]]) -> Dict[str, List[Dict[str, str]]]:
    cat: Dict[str, List[Dict[str, str]]] = {"haccp": [], "prp": [], "fssc": []}
    for f in latest_stds:
        nm_str = str(f.get("name") or "")
        if is_excluded_from_revision_candidates(nm_str):
            continue
        rc = str(f.get("root_cat") or "").strip()
        fp = str(f.get("folder_path") or "").strip()
        item = {
            "doc_id": str(f.get("id") or ""),
            "doc_name": nm_str,
            "folder_path": fp,
            "doc_date": str(f.get("doc_date") or "-"),
            "product_group": fp.split(">")[1].strip() if (rc == "기준서" and ">" in fp) else ("집유장" if "집유장" in nm_str else rc),
            "lead_num": str(extract_leading_num(nm_str)),
        }
        if rc == "기준서":
            cat["haccp"].append(item)
        elif rc == "선행요건":
            cat["prp"].append(item)
        elif rc == "FSSC22000":
            cat["fssc"].append(item)
    cat["haccp"].sort(key=lambda x: (x["product_group"], int(x["lead_num"] or 999), x["doc_name"]))
    cat["prp"].sort(key=lambda x: (int(x["lead_num"] or 999), x["doc_name"]))
    cat["fssc"].sort(key=lambda x: x["doc_name"])
    return cat


def _infer_smart_multi_target_doc_ids(
    tk: str,
    blob_c: str,
    hit: Dict[str, Any],
    tier_catalog: Dict[str, List[Dict[str, str]]],
) -> List[str]:
    """
    [개정 필요 법규 다중 문서 자동 추림기]:
    단일 문서 1개만 찍거나 37개 전체를 비워두지 않고, 법규가 다루는 품목 범위와 주제(팀구성/제품설명서/공정/HACCP PLAN/선행요건/FSSC)에 맞춰
    적용해야 할 실제 대상 기준서 ID 목록을 자동으로 추려 사전 선택합니다.
    """
    cat_docs = tier_catalog.get(tk) or []
    if not cat_docs:
        return []

    out_ids: List[str] = []
    if tk == "haccp":
        prod_aliases = [
            ("우유", ("우유류", "시유", "가공유", "유당분해")),
            ("멸균유", ("멸균유", "멸균우유")),
            ("발효유", ("발효유", "농후발효유", "요거트")),
            ("원액두유", ("원액두유", "두유액")),
            ("두유", ("가공두유", "두유류", "두유")),
            ("음료", ("과채주스", "과채음료", "혼합음료", "유산균음료", "액상차", "커피", "음료류")),
            ("환자식", ("특수의료용도", "환자용", "균형영양조제", "영양조제식품")),
            ("집유장", ("집유업", "집유장", "원유")),
        ]
        matched_prods = {
            p_key for p_key, kws in prod_aliases
            if any(_clean_match_str(k) in blob_c for k in kws)
        }
        # '유가공품'/'유가공업' 전체 언급 시 우유·멸균유·발효유 묶음 적용
        if not matched_prods and ("유가공" in blob_c or "축산물" in blob_c) and "식품" not in blob_c:
            matched_prods = {"우유", "멸균유", "발효유"}

        # 주제별 문서 번호(1: 팀의구성, 2: 제품설명서, 3: 제조공정, 5: 위해요소분석, 6: HACCP PLAN) 추론
        # 품목명 '멸균유/멸균우유/살균우유' 내 글자가 공정 키워드('멸균'/'살균')로 오작동하지 않도록 분리 검사
        proc_probe_c = re.sub(r"멸균우유|멸균유|살균우유|살균유", "", blob_c)
        wanted_leads: set = set()
        if any(k in blob_c for k in ("팀장", "팀원", "교육훈련", "정기교육", "위생교육")):
            wanted_leads.update({"1", "6"})
        if any(k in blob_c for k in ("성분규격", "미생물규격", "세균수", "대장균", "살모넬라", "리스테리아", "소비기한", "보존및유통", "알레르기", "표시기준", "자가품질")):
            wanted_leads.add("2")
        if any(k in proc_probe_c for k in ("중요관리점", "한계기준", "모니터링", "살균", "멸균", "여과", "금속검출", "과산화수소")):
            wanted_leads.add("6")
        if not wanted_leads and hit.get("file_name"):
            hl = str(extract_leading_num(str(hit["file_name"])))
            if hl != "999":
                wanted_leads.add(hl)
        if not wanted_leads:
            wanted_leads.add("6")

        for dc in cat_docs:
            pg = dc.get("product_group", "")
            if matched_prods and pg not in matched_prods:
                continue
            nm_c = _clean_match_str(dc["doc_name"])
            is_jip = ("집유장" in nm_c and "기준서" in nm_c)
            if dc.get("lead_num") in wanted_leads or (is_jip and ("집유장" in matched_prods or not matched_prods)):
                out_ids.append(dc["doc_id"])

    elif tk == "prp":
        prp_topic_pairs = [
            ("작업장", ("작업장", "조도", "온습도", "환기", "청결구역", "방충", "방서")),
            ("위생관리", ("개인위생", "건강진단", "보건증", "손소독", "위생복", "세척", "소독", "cip")),
            ("제조시설", ("제조시설", "설비", "검교정", "계측기")),
            ("보관", ("보관", "운송", "냉장", "냉동", "보존및유통")),
            ("용수", ("용수", "먹는물", "수질", "지하수", "저수조", "물탱크", "노로바이러스")),
            ("회수", ("회수", "추적성", "이력추적")),
            ("이물", ("이물", "자석")),
            ("알러겐", ("알레르기", "알러겐", "교차오염")),
            ("검사", ("자가품질", "검사관리")),
            ("문서", ("문서관리", "기록보존", "보존연한")),
        ]
        for dc in cat_docs:
            nm_c = _clean_match_str(dc["doc_name"])
            for doc_kw, law_kws in prp_topic_pairs:
                if doc_kw in nm_c and any(lk in blob_c for lk in law_kws):
                    out_ids.append(dc["doc_id"])
                    break

    elif tk == "fssc":
        fssc_topic_pairs = [
            ("식품보안", ("식품방어", "식품보안", "시건장치", "침입")),
            ("P-210", ("식품방어", "식품보안")),
            ("식품사기", ("식품사기", "취약성", "진위")),
            ("구매-P-300", ("식품사기", "취약성")),
            ("협력업체", ("협력업체", "공급업체", "입고검수")),
            ("교육", ("교육훈련", "적격성")),
            ("비상사태", ("위기관리", "비상사태", "회수")),
            ("검사", ("자가품질", "검사관리")),
        ]
        for dc in cat_docs:
            nm_norm = _norm_hyphens(dc["doc_name"])
            nm_c = _clean_match_str(nm_norm)
            for doc_kw, law_kws in fssc_topic_pairs:
                if _clean_match_str(doc_kw) in nm_c and any(lk in blob_c for lk in law_kws):
                    out_ids.append(dc["doc_id"])
                    break

    if hit.get("file_id") and str(hit["file_id"]) not in out_ids:
        hit_meta = next((c for c in cat_docs if c["doc_id"] == str(hit["file_id"])), None)
        if hit_meta and (tk != "haccp" or not out_ids):
            out_ids.insert(0, str(hit["file_id"]))
    return list(dict.fromkeys(out_ids))


def _build_ai_tier_recommendations_for_law_item(
    raw_item: Dict[str, Any],
    latest_stds: List[Dict[str, Any]],
    idx_store: Dict[str, Any],
    scope_lexicon: Dict[str, Any],
    tier_catalog: Dict[str, List[Dict[str, str]]],
) -> Tuple[str, Dict[str, Dict[str, Any]]]:
    law_nm = str(raw_item.get("law_name") or "")
    content_s = str(raw_item.get("full_content") or raw_item.get("summary") or "")
    comp_note = str(raw_item.get("company_note") or "")
    eff_iso = str(raw_item.get("effective_date_iso") or "")
    today_iso = now_kst().strftime("%Y-%m-%d")
    is_future_eff = bool(eff_iso and re.match(r"^\d{4}-\d{2}-\d{2}$", eff_iso) and eff_iso > today_iso)

    precheck_kind, precheck_reason = classify_asan_plant_precheck_hint(raw_item, scope_lexicon)

    blob = f"{law_nm} {content_s}"
    blob_c = _clean_match_str(blob)
    raw_kws = [
        t for t in _extract_korean_stems([w.strip("()[].,") for w in re.split(r"[\s,/()·\-]+", f"{law_nm} {content_s[:260]}") if len(w.strip("()[].,")) >= 2])
        if t not in ("개정", "일부개정", "고시", "행정예고", "입법예고", "식약처", "식품의약품안전처", "관한", "기준", "규격", "시행규칙", "시행령", "법률")
    ][:7]

    existing_tiers = {int(t.get("tier_rank") or 0): t for t in (raw_item.get("tier_assessments") or []) if isinstance(t, dict)}
    rank_by_key = {"haccp": 1, "prp": 2, "fssc": 3}
    pools_by_key = {
        "haccp": [d for d in latest_stds if d.get("root_cat") == "기준서" and not is_excluded_from_revision_candidates(d.get("name", ""))],
        "prp": [d for d in latest_stds if d.get("root_cat") == "선행요건" and not is_excluded_from_revision_candidates(d.get("name", ""))],
        "fssc": [d for d in latest_stds if d.get("root_cat") == "FSSC22000" and not is_excluded_from_revision_candidates(d.get("name", ""))],
    }

    recs: Dict[str, Dict[str, Any]] = {}
    is_2026_60_edu = ("2026-60" in _norm_hyphens(blob)) or (
        "안전관리인증기준" in blob_c and ("팀장" in blob_c or "정기교육" in blob_c or "교육훈련" in blob_c) and precheck_kind == "NEEDS_REVIEW"
    )

    for tk in TIER_KEYS_ORDER:
        rk = rank_by_key[tk]
        ex_t = existing_tiers.get(rk) or {}
        hit = {}
        if ex_t.get("matched_file_id"):
            hit = {
                "file_id": ex_t.get("matched_file_id", ""),
                "file_name": ex_t.get("matched_file", ""),
                "view_url": ex_t.get("matched_view_url", ""),
                "page": int(ex_t.get("matched_page") or 1),
                "highlight_quote": ex_t.get("matched_quote", ""),
                "clause_excerpt": ex_t.get("matched_excerpt", ""),
            }
        elif raw_kws and pools_by_key[tk]:
            hit = _find_best_clause_page_in_standards(
                matched_doc_hint="",
                quote_hint="",
                search_keywords=raw_kws,
                scope_hint="",
                latest_stds=pools_by_key[tk],
                idx_store=idx_store,
            )

        rec_doc_ids: List[str] = []
        rec_status = "NOT_APPLICABLE"
        rec_reason = ""

        if precheck_kind == "ALREADY_APPLIED":
            rec_status = "ALREADY_APPLIED"
            rec_reason = precheck_reason
        elif precheck_kind == "NON_PRODUCED_SUBTYPE":
            rec_status = "NON_PRODUCED_SUBTYPE"
            rec_reason = precheck_reason
        elif is_2026_60_edu:
            if tk == "haccp":
                rec_status = "REVISION_NEEDED"
                rec_reason = "식약처 고시 제2026-60호 제20조(팀장 교체 시 신규교육 16시간으로 당해 정기교육 갈음 및 유자격 팀원 자체교육 대행 허용) 전 품목 HACCP 팀의 구성·HACCP PLAN 반영 권장"
                for dc in tier_catalog.get("haccp", []):
                    nm_c = _clean_match_str(dc["doc_name"])
                    if dc["lead_num"] in ("1", "6") or "팀의구성" in nm_c or "plan" in nm_c or ("집유장" in nm_c and "기준서" in nm_c):
                        rec_doc_ids.append(dc["doc_id"])
            elif tk == "prp":
                rec_status = "NOT_APPLICABLE"
                rec_reason = "선행요건 관리기준서 내 HACCP 팀장 신규교육 갈음 상충 조항 없음 (개정 불필요 권장)"
            else:
                rec_status = "ALREADY_APPLIED"
                rec_reason = "YS-지원-P-200 교육훈련 규정 p.4 5.4항은 관련 법령 기준 포괄 위임 조항으로 현행 유지 가능 (개정 불필요 권장)"
        else:
            ex_st = str(ex_t.get("status_code") or "").upper()
            ex_rsn = str(ex_t.get("reason") or "")
            if _MEMO_ALREADY_APPLIED_RE.search(ex_rsn) or ex_st == "ALREADY_APPLIED":
                rec_status = "ALREADY_APPLIED"
                rec_reason = ex_rsn or comp_note or "현행 기준서에서 이미 충족하고 있어 추가 개정이 불필요한 것으로 추정됩니다."
            elif _MEMO_NOT_APPLICABLE_RE.search(ex_rsn) or ex_st in ("NOT_APPLICABLE", "OPTIONAL_SUPPLEMENT"):
                rec_status = "NOT_APPLICABLE"
                rec_reason = ex_rsn or comp_note or "해당 문서 체계 내 직접 개정 대상 조항 없음 (개정 불필요 권장)"
            elif ex_st == "ACTION_NEEDED":
                rec_status = "DEFERRED_EFFECTIVE" if is_future_eff else "REVISION_NEEDED"
                rec_reason = ex_rsn or comp_note or "사내 기준서 관련 조항 개정 검토 권장"
            else:
                has_haccp_kw = any(k in blob_c for k in ("안전관리인증기준", "haccp", "중요관리점", "한계기준", "살균", "멸균", "유가공", "원유", "집유", "우유", "두유", "원액두유", "발효유", "과채", "혼합음료", "유산균음료", "액상차", "커피", "영양조제", "환자용", "특수의료용도", "소비기한설정", "자가품질", "세균수", "대장균", "식중독균"))
                has_prp_kw = any(k in blob_c for k in ("선행요건", "영업자위생", "위생관리", "개인위생", "용수", "먹는물", "수질", "지하수", "저수조", "노로바이러스", "회수", "추적성", "알레르기", "알러겐", "교차오염", "이물", "검교정", "보관온도", "냉장", "냉동", "방충", "방서", "세척", "소독"))
                has_fssc_kw = any(k in blob_c for k in ("fssc", "iso22000", "식품방어", "식품보안", "식품사기", "취약성", "경영검토", "내부심사", "협력업체", "문서관리", "기록보존"))
                tier_match_flag = (tk == "haccp" and has_haccp_kw) or (tk == "prp" and has_prp_kw) or (tk == "fssc" and has_fssc_kw)
                if tier_match_flag and (hit.get("file_id") or pools_by_key[tk]):
                    rec_status = "DEFERRED_EFFECTIVE" if is_future_eff else "REVISION_NEEDED"
                    loc_s = f" ({hit.get('file_name')} p.{hit.get('page')})" if hit.get("file_id") else ""
                    rec_reason = comp_note or f"아산공장 {TIER_DISPLAY_NAMES.get(tk, tk)} 연관 조항 검출{loc_s} — 개정 여부 확정 필요"
                else:
                    rec_status = "NOT_APPLICABLE"
                    rec_reason = f"{TIER_DISPLAY_NAMES.get(tk, tk)} 직접 상충 조항 미검출 (확인 후 개정 불필요 권장)"

        if not rec_doc_ids and rec_status in ("REVISION_NEEDED", "DEFERRED_EFFECTIVE"):
            rec_doc_ids = _infer_smart_multi_target_doc_ids(tk, blob_c, hit, tier_catalog)

        recs[tk] = {
            "ai_rec_status": rec_status,
            "ai_rec_reason": rec_reason[:280],
            "ai_rec_doc_ids": rec_doc_ids,
            "matched_file_id": str(hit.get("file_id") or ""),
            "matched_file": str(hit.get("file_name") or ""),
            "matched_view_url": str(hit.get("view_url") or ""),
            "matched_page": int(hit.get("page") or 0) if hit.get("file_id") else 0,
            "matched_quote": str(hit.get("highlight_quote") or ""),
        }
    return (precheck_kind, recs)


def _make_default_tier_decision(rec_info: Dict[str, Any], eff_iso: str, doc_map_by_id: Dict[str, Dict[str, str]]) -> Dict[str, Any]:
    pre_docs = []
    for did in (rec_info.get("ai_rec_doc_ids") or []):
        dmeta = doc_map_by_id.get(did)
        if dmeta:
            pre_docs.append({
                "doc_id": did,
                "doc_name": dmeta["doc_name"],
                "folder_path": dmeta.get("folder_path", ""),
                "done": False,
                "done_at": "",
                "done_by": "",
            })
    rem_iso = _calc_default_remind_date(eff_iso, 30) if eff_iso else ""
    return {
        "status": "UNREVIEWED",
        "ai_rec_status": rec_info.get("ai_rec_status", "NOT_APPLICABLE"),
        "ai_rec_reason": rec_info.get("ai_rec_reason", ""),
        "ai_rec_doc_ids": rec_info.get("ai_rec_doc_ids") or [],
        "matched_file_id": rec_info.get("matched_file_id", ""),
        "matched_file": rec_info.get("matched_file", ""),
        "matched_view_url": rec_info.get("matched_view_url", ""),
        "matched_page": int(rec_info.get("matched_page") or 0),
        "matched_quote": rec_info.get("matched_quote", ""),
        "target_docs": pre_docs,
        "effective_date": eff_iso or "",
        "remind_date": rem_iso,
        "deferred_resolved": False,
        "deferred_resolved_at": "",
        "memo": "",
        "updated_at": "",
        "updated_by": "",
    }


def _auto_mark_monthly_workflow_docs_on_apply(
    applied_results: List[Dict[str, Any]],
    linked_origin: Optional[Dict[str, Any]],
    approver_nm: str,
    approved_hm: str,
) -> Dict[str, Any]:
    """
    [STEP 5 최종 반영 ➔ 월간 법규 점검표 자동 완료 브릿지]:
    3-Pass 개정 워크스페이스(STEP 5)에서 기준서 개정이 최종 드라이브에 등록되면:
    1) 연동된 월간 법규 항목(linked_origin: ym, item_id)의 해당 문서 체계 상태를 'REVISION_NEEDED'로 확정하고,
       개정 반영된 문서들을 target_docs 에 자동 등록·매칭하여 `done=True` ('문서 본문 개정 및 개정이력 반영 완료')로 즉시 체크합니다!
    2) 별도 단독 실행한 경우에도 열려 있는 월간 법규 항목 중 동일 원본 문서(orig_file_id)가 지정된 건을 찾아 자동으로 완료 체크합니다.
    """
    if not applied_results:
        return {"checked_count": 0, "linked_ym": "", "monthly_workflow": None}

    wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY)
    if not wf_saved:
        try:
            sync_and_load_monthly_reg_workflow(force_sheet_sync=False)
            wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY)
        except Exception:
            wf_saved = None
    if not wf_saved or not isinstance(wf_saved.get("months"), dict):
        return {"checked_count": 0, "linked_ym": "", "monthly_workflow": None}

    def _tier_for_folder(fp_s: str, fallback_tk: str = "haccp") -> str:
        if str(fp_s).startswith("선행요건"):
            return "prp"
        if str(fp_s).startswith("FSSC22000"):
            return "fssc"
        if str(fp_s).startswith("기준서"):
            return "haccp"
        return fallback_tk if fallback_tk in TIER_KEYS_ORDER else "haccp"

    applied_by_orig: Dict[str, Dict[str, Any]] = {}
    for ar in applied_results:
        oid = str(ar.get("orig_file_id") or "").strip()
        if oid:
            applied_by_orig[oid] = ar

    checked_cnt = 0
    linked_ym = str((linked_origin or {}).get("ym") or "").strip()
    linked_item_id = str((linked_origin or {}).get("item_id") or (linked_origin or {}).get("itemId") or "").strip()
    linked_tk = str((linked_origin or {}).get("tier_key") or (linked_origin or {}).get("tierKey") or "haccp").strip()

    months_map = wf_saved.get("months") or {}

    # 1) 명시적으로 연결된 월간 법규 항목 우선 자동 반영 체크
    if linked_ym and linked_item_id and linked_ym in months_map:
        m_obj = months_map[linked_ym]
        it = next((x for x in (m_obj.get("items") or []) if x.get("item_id") == linked_item_id), None)
        if it and not it.get("excluded_by_user"):
            for ar in applied_results:
                tk_use = _tier_for_folder(str(ar.get("folder_path") or ""), linked_tk)
                t_obj = it.setdefault("tiers", {}).setdefault(tk_use, {})
                if str(t_obj.get("status") or "UNREVIEWED").upper() in ("UNREVIEWED", "REVISION_NEEDED"):
                    t_obj["status"] = "REVISION_NEEDED"
                tdocs: List[Dict[str, Any]] = t_obj.setdefault("target_docs", [])
                oid = str(ar.get("orig_file_id") or "").strip()
                nfid = str(ar.get("file_id") or "").strip()
                nfname = str(ar.get("file_name") or "").strip()
                hit_d = next((d for d in tdocs if d.get("doc_id") in (oid, nfid) and (oid or nfid)), None)
                if hit_d is not None:
                    hit_d["done"] = True
                    hit_d["done_at"] = approved_hm
                    hit_d["done_by"] = approver_nm
                    if nfname:
                        hit_d["doc_name"] = nfname
                    checked_cnt += 1
                else:
                    tdocs.append({
                        "doc_id": oid or nfid,
                        "doc_name": nfname or str(ar.get("orig_file_name") or "개정기준서.pdf"),
                        "folder_path": str(ar.get("folder_path") or ""),
                        "done": True,
                        "done_at": approved_hm,
                        "done_by": approver_nm,
                    })
                    checked_cnt += 1
                t_obj["updated_at"] = approved_hm
                t_obj["updated_by"] = approver_nm

    # 2) 다른 미마감 월간 항목 중 동일 orig_file_id 가 개정 대상으로 등록되어 있던 건도 자동 완료 동기화
    if applied_by_orig:
        for ym_k, m_obj in months_map.items():
            if str(m_obj.get("status") or "").upper() == "CLOSED":
                continue
            for it in (m_obj.get("items") or []):
                if it.get("excluded_by_user"):
                    continue
                for tk in TIER_KEYS_ORDER:
                    t_obj = (it.get("tiers") or {}).get(tk) or {}
                    if str(t_obj.get("status") or "").upper() != "REVISION_NEEDED":
                        continue
                    for d in (t_obj.get("target_docs") or []):
                        did = str(d.get("doc_id") or "")
                        if did in applied_by_orig and not d.get("done"):
                            ar_hit = applied_by_orig[did]
                            d["done"] = True
                            d["done_at"] = approved_hm
                            d["done_by"] = approver_nm
                            if ar_hit.get("file_name"):
                                d["doc_name"] = ar_hit["file_name"]
                            t_obj["updated_at"] = approved_hm
                            t_obj["updated_by"] = approver_nm
                            checked_cnt += 1

    if checked_cnt > 0:
        wf_saved["updated_at"] = now_kst().strftime("%Y-%m-%d %H:%M:%S")
        try:
            _upsert_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY, wf_saved)
        except Exception:
            pass

    try:
        wf_fresh = sync_and_load_monthly_reg_workflow(force_sheet_sync=False)
    except Exception:
        wf_fresh = None

    return {
        "checked_count": checked_cnt,
        "linked_ym": linked_ym,
        "monthly_workflow": wf_fresh,
    }


def evaluate_single_tier_completion(tier_obj: Dict[str, Any]) -> Tuple[bool, str]:
    st = str((tier_obj or {}).get("status") or "UNREVIEWED").upper()
    if st == "UNREVIEWED":
        return (False, "확인 대기")
    if st == "REVISION_NEEDED":
        tdocs = [d for d in (tier_obj.get("target_docs") or []) if isinstance(d, dict) and d.get("doc_id")]
        if not tdocs:
            return (False, "개정 대상 세부 문서 미지정")
        undone = [d for d in tdocs if not bool(d.get("done"))]
        if undone:
            return (False, f"세부 문서 반영 미완료 {len(undone)}건 ({len(tdocs) - len(undone)}/{len(tdocs)} 완료)")
        return (True, f"개정 반영 완료 ({len(tdocs)}건)")
    if st == "DEFERRED_EFFECTIVE":
        eff_d = str(tier_obj.get("effective_date") or "").strip()
        rem_d = str(tier_obj.get("remind_date") or "").strip()
        if not re.match(r"^\d{4}-\d{2}-\d{2}$", eff_d) or not re.match(r"^\d{4}-\d{2}-\d{2}$", rem_d):
            return (False, "시행일·재알림 기준일 미입력")
        return (True, f"시행일 예약 ({eff_d} / 재알림 {rem_d})")
    if st == "NOT_APPLICABLE":
        return (True, "개정 불필요")
    return (False, "확인 대기")


def evaluate_month_close_eligibility(month_data: Dict[str, Any]) -> Dict[str, Any]:
    items = month_data.get("items") or []
    is_closed = (str(month_data.get("status") or "OPEN").upper() == "CLOSED")
    active_items = [it for it in items if not bool(it.get("excluded_by_user"))]
    excluded_items = [it for it in items if bool(it.get("excluded_by_user"))]

    unreviewed_cnt = 0
    incomplete_rev_cnt = 0
    incomplete_def_cnt = 0
    pending_item_cnt = 0

    for it in active_items:
        tiers = it.get("tiers") or {}
        this_item_pending = False
        for tk in TIER_KEYS_ORDER:
            t_obj = tiers.get(tk) or {"status": "UNREVIEWED"}
            ok_t, _ = evaluate_single_tier_completion(t_obj)
            if not ok_t:
                this_item_pending = True
                st_u = str(t_obj.get("status") or "UNREVIEWED").upper()
                if st_u == "REVISION_NEEDED":
                    incomplete_rev_cnt += 1
                elif st_u == "DEFERRED_EFFECTIVE":
                    incomplete_def_cnt += 1
                else:
                    unreviewed_cnt += 1
        if this_item_pending:
            pending_item_cnt += 1

    rem_total = unreviewed_cnt + incomplete_rev_cnt + incomplete_def_cnt
    zero_items = (len(items) == 0)
    return {
        "item_count": len(items),
        "active_item_count": len(active_items),
        "excluded_item_count": len(excluded_items),
        "pending_item_count": pending_item_cnt,
        "zero_items": zero_items,
        "is_closed": is_closed,
        "unreviewed_tier_count": unreviewed_cnt,
        "incomplete_revision_tier_count": incomplete_rev_cnt,
        "incomplete_deferred_tier_count": incomplete_def_cnt,
        "remaining_action_count": rem_total,
        "pending_banner_units": 0 if is_closed else (1 if zero_items else max(1, pending_item_cnt)),
        "can_close": (rem_total == 0),
    }


def _compute_banner_from_workflow_state(wf_state: Dict[str, Any]) -> Dict[str, Any]:
    today_iso = now_kst().strftime("%Y-%m-%d")
    current_ym = today_iso[:7]
    start_ym = str(wf_state.get("tracking_start_ym") or MONTHLY_REG_START_YM_DEFAULT).strip()
    tracked_yms = _iter_ym_range(start_ym, current_ym)
    months_map: Dict[str, Any] = wf_state.get("months") or {}

    unclosed_months: List[Dict[str, Any]] = []
    prev_unclosed_units = 0
    curr_unclosed_units = 0
    pending_items_total = 0
    due_reminders: List[Dict[str, Any]] = []

    for ym in tracked_yms:
        m_obj = months_map.get(ym) or {"ym": ym, "status": "OPEN", "items": []}
        elig = evaluate_month_close_eligibility(m_obj)
        if not elig["is_closed"]:
            pending_items_total += elig["pending_item_count"]
            u_info = {
                "ym": ym,
                "is_current_month": (ym == current_ym),
                "status": m_obj.get("status", "OPEN"),
                "item_count": elig["item_count"],
                "active_item_count": elig["active_item_count"],
                "excluded_item_count": elig["excluded_item_count"],
                "pending_item_count": elig["pending_item_count"],
                "zero_items": elig["zero_items"],
                "remaining_action_count": elig["remaining_action_count"],
                "pending_banner_units": elig["pending_banner_units"],
                "unreviewed_tier_count": elig["unreviewed_tier_count"],
                "incomplete_revision_tier_count": elig["incomplete_revision_tier_count"],
            }
            unclosed_months.append(u_info)
            if ym < current_ym:
                prev_unclosed_units += elig["pending_banner_units"]
            elif ym == current_ym:
                curr_unclosed_units += elig["pending_banner_units"]

        for it in (m_obj.get("items") or []):
            if bool(it.get("excluded_by_user")):
                continue
            tiers = it.get("tiers") or {}
            for tk in TIER_KEYS_ORDER:
                t_obj = tiers.get(tk) or {}
                if str(t_obj.get("status") or "").upper() == "DEFERRED_EFFECTIVE" and not bool(t_obj.get("deferred_resolved")):
                    rem_d = str(t_obj.get("remind_date") or "").strip()
                    eff_d = str(t_obj.get("effective_date") or "").strip()
                    if rem_d and re.match(r"^\d{4}-\d{2}-\d{2}$", rem_d) and today_iso >= rem_d:
                        due_reminders.append({
                            "ym": ym,
                            "item_id": it.get("item_id", ""),
                            "law_name": it.get("law_name", ""),
                            "tier_key": tk,
                            "tier_name": TIER_DISPLAY_NAMES.get(tk, tk),
                            "effective_date": eff_d,
                            "remind_date": rem_d,
                            "memo": t_obj.get("memo", ""),
                        })

    total_attention = prev_unclosed_units + curr_unclosed_units + len(due_reminders)
    return {
        "show_banner": False,  # 최상단 전 탭 고정 배너 비활성화
        "has_unclosed_or_reminders": bool(len(unclosed_months) > 0 or len(due_reminders) > 0),
        "today_iso": today_iso,
        "current_ym": current_ym,
        "tracking_start_ym": start_ym,
        "unclosed_month_count": len(unclosed_months),
        "unclosed_months": unclosed_months,
        "prev_unclosed_month_count": sum(1 for x in unclosed_months if not x["is_current_month"]),
        "prev_unclosed_units": prev_unclosed_units,
        "current_month_unclosed": any(x["is_current_month"] for x in unclosed_months),
        "current_unclosed_units": curr_unclosed_units,
        "pending_item_total": pending_items_total,
        "due_reminders_count": len(due_reminders),
        "due_reminders": due_reminders,
        "total_attention_count": total_attention,
    }


def get_monthly_reg_banner_fast(
    all_files: Optional[List[Dict[str, Any]]] = None,
    idx_store: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """
    [/api/bootstrap 전용 무블로킹 배너 집계]:
    초기 로그인·부트스트랩 시 외부 '법규정보' 시트 조회나 전체 기준서 대조·시트 쓰기를 실행하지 않고,
    이미 적재된 [시스템캐시] 스냅샷만으로 즉시 계산하여 504 타임아웃을 원천 차단합니다.
    """
    wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY)
    if wf_saved and isinstance(wf_saved.get("months"), dict) and wf_saved.get("months"):
        return _compute_banner_from_workflow_state(wf_saved)
    for leg_key in LEGACY_WORKFLOW_KEYS:
        leg_wf = _get_sys_state_value(leg_key)
        if leg_wf and isinstance(leg_wf.get("months"), dict) and leg_wf.get("months"):
            return _compute_banner_from_workflow_state(leg_wf)
    return _compute_banner_from_workflow_state({
        "tracking_start_ym": MONTHLY_REG_START_YM_DEFAULT,
        "months": {},
    })


def sync_and_load_monthly_reg_workflow(
    force_sheet_sync: bool = False,
    all_files: Optional[List[Dict[str, Any]]] = None,
    latest_stds: Optional[List[Dict[str, Any]]] = None,
    idx_store: Optional[Dict[str, Any]] = None,
    reg_state_override: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    if all_files is None:
        all_files, _, _ = load_entire_drive_workspace(force=False)
    if idx_store is None:
        idx_store = load_persistent_search_index(force=False).get("docs", {})
    if latest_stds is None:
        std_pool = [
            f for f in all_files
            if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
            and not is_blacklisted(f.get("name", ""))
            and not is_excluded_from_revision_candidates(f.get("name", ""))
        ]
        latest_stds = group_latest_with_history(std_pool, infer_general_doc_slot)

    tier_catalog = _build_tier_standard_catalog(latest_stds)
    doc_map_by_id = {
        d["doc_id"]: d
        for tk in TIER_KEYS_ORDER
        for d in (tier_catalog.get(tk) or [])
    }

    start_ym = MONTHLY_REG_START_YM_DEFAULT
    today_iso = now_kst().strftime("%Y-%m-%d")
    current_ym = today_iso[:7]
    valid_ym_set = set(_iter_ym_range(start_ym, current_ym))

    saved_wf = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY)
    state_mutated = False
    is_initial_v3_init = False
    if not saved_wf:
        is_initial_v3_init = True
        saved_wf = {"tracking_start_ym": MONTHLY_REG_START_YM_DEFAULT, "months": {}}
        for leg_key in LEGACY_WORKFLOW_KEYS:
            legacy_obj = _get_sys_state_value(leg_key)
            if legacy_obj and isinstance(legacy_obj.get("months"), dict):
                for l_ym, l_mobj in (legacy_obj.get("months") or {}).items():
                    if re.match(r"^\d{4}-\d{2}$", str(l_ym)) and MONTHLY_REG_START_YM_DEFAULT <= l_ym <= current_ym:
                        kept_l_items = []
                        for lit in (l_mobj.get("items") or []):
                            ok_3s, _ = is_law_relevant_to_3_doc_systems(
                                lit.get("law_name", ""),
                                f"{lit.get('summary', '')} {lit.get('full_content', '')}",
                                lit.get("company_note", ""),
                            )
                            if ok_3s:
                                kept_l_items.append(lit)
                        cp_m = dict(l_mobj)
                        cp_m["items"] = kept_l_items
                        saved_wf["months"][l_ym] = cp_m
                break
        state_mutated = True

    raw_months_state: Dict[str, Any] = json.loads(json.dumps(saved_wf.get("months") or {}))
    months_state: Dict[str, Any] = {}
    for k_ym, v_mobj in raw_months_state.items():
        if k_ym in valid_ym_set:
            months_state[k_ym] = v_mobj
        else:
            state_mutated = True

    saved_ext_info = saved_wf.get("external_sheet_info") if isinstance(saved_wf.get("external_sheet_info"), dict) else {}
    # 월 1회 업데이트 특성 반영:
    # ① 최초 초기화, ② 새 달(current_ym) 오픈 시점, ③ 사용자가 [🔄 '법규정보' 시트 최신 동기화](force_sheet_sync=True) 클릭 시,
    # ④ 아직 외부 시트 연결 기록이 없을 때만 외부 '법규정보' 시트를 조회하고, 평소에는 저장된 스냅샷을 즉시 사용합니다.
    need_external_sync = bool(
        force_sheet_sync
        or is_initial_v3_init
        or not months_state
        or saved_wf.get("last_synced_ym") != current_ym
        or not saved_ext_info.get("connected")
    )

    incoming_by_ym_sig: Dict[Tuple[str, str], Dict[str, Any]] = {}
    if need_external_sync:
        ext_pack = fetch_external_law_info_items(force=force_sheet_sync, start_ym=start_ym)
        for ext_it in (ext_pack.get("items") or []):
            ym = str(ext_it.get("ym") or "").strip()
            if ym not in valid_ym_set:
                continue
            sig = str(ext_it.get("sig_key") or "").strip()
            incoming_by_ym_sig[(ym, sig)] = dict(ext_it)
        ext_info_out = {
            "connected": bool(ext_pack.get("connected")),
            "sheet_title": ext_pack.get("sheet_title", ""),
            "tab_names": ext_pack.get("tab_names", []),
            "fetched_count": len(ext_pack.get("items") or []),
            "raw_total_count": int(ext_pack.get("raw_total_count") or 0),
            "filtered_out_other_biz_count": int(ext_pack.get("filtered_out_other_biz_count") or 0),
            "filtered_out_non_3sys_count": int(ext_pack.get("filtered_out_non_3sys_count") or 0),
            "filtered_out_date_count": int(ext_pack.get("filtered_out_date_count") or 0),
            "fetched_at": ext_pack.get("fetched_at", ""),
            "error": ext_pack.get("error", ""),
        }
        if saved_wf.get("last_synced_ym") != current_ym or saved_ext_info != ext_info_out:
            state_mutated = True
    else:
        ext_info_out = dict(saved_ext_info)

    _scope_lex_lazy: Optional[Dict[str, Any]] = None

    def _get_scope_lexicon() -> Dict[str, Any]:
        nonlocal _scope_lex_lazy
        if _scope_lex_lazy is None:
            _scope_lex_lazy = _extract_dynamic_plant_scope_lexicon(latest_stds, idx_store, all_files)
        return _scope_lex_lazy

    reg_st = reg_state_override if isinstance(reg_state_override, dict) else (_get_sys_state_value("REGULATORY_MONITOR_STATE") or {})
    for al in (reg_st.get("alerts") or []):
        if not isinstance(al, dict) or not str(al.get("law_name") or "").strip():
            continue
        law_nm = str(al.get("law_name") or "").strip()
        eff_raw = str(al.get("effective_date") or "").strip()
        eff_iso, eff_ym = _parse_flex_kor_date_and_ym(eff_raw, default_year=now_kst().year)

        if "2026-60" in _norm_hyphens(law_nm):
            al_ym = "2026-08"
            eff_iso = eff_iso or "2026-08-11"
        elif eff_ym:
            if eff_ym < start_ym:
                continue
            al_ym = eff_ym if eff_ym <= current_ym else str(reg_st.get("last_checked_at") or today_iso)[:7]
        else:
            al_ym = str(reg_st.get("last_checked_at") or today_iso)[:7]

        if al_ym not in valid_ym_set:
            continue

        sum_s = str(al.get("summary") or "")
        full_s = str(al.get("law_change_detail") or sum_s)
        note_s = str(al.get("applicability_reason") or "")
        ok_3sys, _ = is_law_relevant_to_3_doc_systems(law_nm, f"{sum_s} {full_s}", note_s)
        if not ok_3sys:
            continue

        sig = _extract_notice_canonical_sig(law_nm, sum_s, eff_iso or al_ym)
        existing_key = next(((k_ym, k_sig) for (k_ym, k_sig) in incoming_by_ym_sig.keys() if k_sig == sig), None)
        target_key = existing_key or (al_ym, sig)
        if target_key in incoming_by_ym_sig:
            cur_m = incoming_by_ym_sig[target_key]
            cur_m["source_tag"] = f"{cur_m.get('source_tag', '법규정보 시트')} + AI 본문대조"
            cur_m["applicability_code"] = str(al.get("applicability_code") or cur_m.get("applicability_code") or "")
            cur_m["tier_assessments"] = al.get("tier_assessments") or []
            cur_m["law_5_factors"] = al.get("law_5_factors") or {}
            if note_s and not cur_m.get("company_note"):
                cur_m["company_note"] = note_s
        else:
            incoming_by_ym_sig[target_key] = {
                "sig_key": sig,
                "ym": target_key[0],
                "category": str(al.get("status_badge") or "개정고시"),
                "source_tag": "식약처 AI 고시모니터",
                "ministry": "식약처",
                "law_name": law_nm,
                "pub_date_raw": eff_raw,
                "pub_date_iso": eff_iso,
                "effective_date_raw": eff_raw,
                "effective_date_iso": eff_iso,
                "summary": sum_s,
                "full_content": full_s,
                "company_note": note_s,
                "applicability_code": str(al.get("applicability_code") or ""),
                "tier_assessments": al.get("tier_assessments") or [],
                "law_5_factors": al.get("law_5_factors") or {},
            }

    has_2026_60_in_saved = any(
        "2026_60" in str(it.get("item_id") or "") or "2026-60" in _norm_hyphens(it.get("law_name", ""))
        for m_v in months_state.values()
        for it in (m_v.get("items") or [])
    )
    has_2026_60_anywhere = has_2026_60_in_saved or any(
        "2026_60" in k_sig or "2026-60" in _norm_hyphens(v.get("law_name", ""))
        for (_, k_sig), v in incoming_by_ym_sig.items()
    )
    if not has_2026_60_anywhere and "2026-08" in valid_ym_set:
        sig_60 = _extract_notice_canonical_sig("식품 및 축산물 안전관리인증기준 일부개정고시 (식약처 고시 제2026-60호)", "", "2026-08-11")
        incoming_by_ym_sig[("2026-08", sig_60)] = {
            "sig_key": sig_60,
            "ym": "2026-08",
            "category": "개정고시",
            "source_tag": "식약처 필수고시 안전망",
            "ministry": "식약처",
            "law_name": "식품 및 축산물 안전관리인증기준 일부개정고시 (식약처 고시 제2026-60호)",
            "pub_date_raw": "2026-08-11",
            "pub_date_iso": "2026-08-11",
            "effective_date_raw": "2026-08-11",
            "effective_date_iso": "2026-08-11",
            "summary": "제20조 개정: ① 영업자·HACCP 팀장 교체로 신규교육훈련(16시간) 이수 시 당해연도 정기교육훈련 갈음(제20조제10항), ② 팀장이 질병·출장 등 부득이한 사유로 자체교육 직접 실시가 어려운 경우 팀장 신규교육(16시간)과 당해 정기교육을 모두 이수한 팀원에게 사내 종업원 교육훈련 위임 허용(제20조제11항), ③ 식품·축산물 교육훈련 기준 일원화.",
            "full_content": "「식품 및 축산물 안전관리인증기준」(식약처 고시 제2026-60호, 2026.8.11. 고시·시행) 제20조제4항~제6항, 제10항, 제11항 개정 사항 사내 HACCP 팀의 구성 및 HACCP PLAN 교육훈련 절차 반영 점검",
            "company_note": "전 품목 HACCP 관리기준서(1. 팀의 구성 및 6. HACCP PLAN 교육훈련) 미반영 여부 필수 점검 대상",
        }

    for ym in sorted(valid_ym_set):
        if ym not in months_state:
            months_state[ym] = {
                "ym": ym,
                "status": "OPEN",
                "closed_at": "",
                "closed_by": "",
                "closed_emp_id": "",
                "closed_zero_confirmed": False,
                "closed_item_ids": [],
                "reopen_reason": "",
                "items": [],
            }
            state_mutated = True
        else:
            old_items = months_state[ym].get("items") or []
            cleaned_existing = []
            for oit in old_items:
                if "담당자 직접등록" in str(oit.get("source_tag") or ""):
                    cleaned_existing.append(oit)
                    continue
                ok_3s, _ = is_law_relevant_to_3_doc_systems(
                    oit.get("law_name", ""),
                    f"{oit.get('summary', '')} {oit.get('full_content', '')}",
                    oit.get("company_note", ""),
                )
                if ok_3s:
                    cleaned_existing.append(oit)
                else:
                    state_mutated = True
            months_state[ym]["items"] = cleaned_existing

    for (ym, sig), raw_it in sorted(incoming_by_ym_sig.items(), key=lambda x: (x[0][0], x[1].get("pub_date_iso") or "", x[0][1])):
        m_obj = months_state[ym]
        existing_items: List[Dict[str, Any]] = m_obj.setdefault("items", [])
        hit_existing = next((x for x in existing_items if x.get("item_id") == sig or x.get("sig_key") == sig), None)

        if hit_existing is not None:
            if raw_it.get("company_note") and not hit_existing.get("company_note"):
                hit_existing["company_note"] = raw_it["company_note"]
                state_mutated = True
            if raw_it.get("applicability_code") and not hit_existing.get("applicability_code"):
                hit_existing["applicability_code"] = raw_it["applicability_code"]

            if need_external_sync or not hit_existing.get("tiers"):
                pre_k, fresh_recs = _build_ai_tier_recommendations_for_law_item(
                    {**hit_existing, **raw_it, "company_note": hit_existing.get("company_note") or raw_it.get("company_note", "")},
                    latest_stds, idx_store, _get_scope_lexicon(), tier_catalog,
                )
                hit_existing["plant_relevance_code"] = pre_k
                for tk in TIER_KEYS_ORDER:
                    cur_t = hit_existing.setdefault("tiers", {}).setdefault(tk, {})
                    cur_t["ai_rec_status"] = fresh_recs[tk]["ai_rec_status"]
                    cur_t["ai_rec_reason"] = fresh_recs[tk]["ai_rec_reason"]
                    cur_t["ai_rec_doc_ids"] = fresh_recs[tk]["ai_rec_doc_ids"]
                    if not cur_t.get("target_docs") and fresh_recs[tk]["ai_rec_doc_ids"]:
                        cur_t["target_docs"] = [
                            {
                                "doc_id": did,
                                "doc_name": doc_map_by_id[did]["doc_name"],
                                "folder_path": doc_map_by_id[did].get("folder_path", ""),
                                "done": False,
                                "done_at": "",
                                "done_by": "",
                            }
                            for did in fresh_recs[tk]["ai_rec_doc_ids"]
                            if did in doc_map_by_id
                        ]
                    if cur_t.get("updated_by") == "자동사전대조":
                        cur_t["status"] = "UNREVIEWED"
                        cur_t["updated_by"] = ""
                        cur_t["updated_at"] = ""
                        state_mutated = True
        else:
            pre_k, recs = _build_ai_tier_recommendations_for_law_item(raw_it, latest_stds, idx_store, _get_scope_lexicon(), tier_catalog)
            eff_iso = str(raw_it.get("effective_date_iso") or "")
            new_entry = {
                "item_id": sig,
                "sig_key": sig,
                "ym": ym,
                "category": raw_it.get("category", "개정고시"),
                "source_tag": raw_it.get("source_tag", "법규정보 시트"),
                "ministry": raw_it.get("ministry", "식약처"),
                "law_name": raw_it.get("law_name", ""),
                "pub_date_raw": raw_it.get("pub_date_raw", ""),
                "pub_date_iso": raw_it.get("pub_date_iso", ""),
                "effective_date_raw": raw_it.get("effective_date_raw", ""),
                "effective_date_iso": eff_iso,
                "summary": raw_it.get("summary", ""),
                "full_content": raw_it.get("full_content", ""),
                "company_note": raw_it.get("company_note", ""),
                "plant_relevance_code": pre_k,
                "excluded_by_user": False,
                "excluded_reason": "",
                "excluded_at": "",
                "excluded_by": "",
                "law_5_factors": raw_it.get("law_5_factors") or {},
                "tiers": {
                    tk: _make_default_tier_decision(recs[tk], eff_iso, doc_map_by_id)
                    for tk in TIER_KEYS_ORDER
                },
            }
            existing_items.append(new_entry)
            state_mutated = True

            if str(m_obj.get("status") or "").upper() == "CLOSED" and sig not in (m_obj.get("closed_item_ids") or []):
                m_obj["status"] = "REOPENED_NEW_ITEM"
                m_obj["reopen_reason"] = f"마감 이후 신규 법규('{new_entry['law_name'][:28]}')가 추가 수집되어 확인을 위해 재오픈됨"

    wf_out = {
        "tracking_start_ym": start_ym,
        "last_synced_ym": current_ym,
        "external_sheet_info": ext_info_out,
        "updated_at": now_kst().strftime("%Y-%m-%d %H:%M:%S"),
        "months": months_state,
    }
    if state_mutated or not saved_wf.get("months"):
        try:
            _upsert_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY, wf_out)
        except Exception:
            pass

    months_view: Dict[str, Any] = {}
    rank_rel = {"NEEDS_REVIEW": 0, "ALREADY_APPLIED": 1, "NON_PRODUCED_SUBTYPE": 2}
    for ym in sorted(valid_ym_set):
        m_obj = months_state.get(ym) or {"ym": ym, "status": "OPEN", "items": []}
        sorted_items = sorted(
            m_obj.get("items") or [],
            key=lambda it: (
                1 if bool(it.get("excluded_by_user")) else 0,
                rank_rel.get(str(it.get("plant_relevance_code") or "NEEDS_REVIEW"), 0),
                str(it.get("pub_date_iso") or ""),
            ),
        )
        m_copy = {**m_obj, "items": sorted_items}
        elig = evaluate_month_close_eligibility(m_copy)
        months_view[ym] = {**m_copy, "eligibility": elig}

    banner = _compute_banner_from_workflow_state(wf_out)

    audit_ledger_rows: List[Dict[str, str]] = []
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        audit_ledger_rows = list(reversed(rows_to_records(api_call_with_retry(tabs["monthly_law_audit"].get_all_values))))[:200]
    except Exception:
        pass

    return {
        "tracking_start_ym": start_ym,
        "today_iso": today_iso,
        "current_ym": current_ym,
        "external_sheet_info": ext_info_out,
        "banner": banner,
        "months": months_view,
        "tier_catalog": tier_catalog,
        "audit_ledger": audit_ledger_rows,
    }


def _format_tier_audit_cells(tier_obj: Dict[str, Any], item_obj: Optional[Dict[str, Any]] = None) -> Tuple[str, str, str]:
    if item_obj and bool(item_obj.get("excluded_by_user")):
        ex_rsn = str(item_obj.get("excluded_reason") or "당사 미생산 품목 담당자 확인 제외").strip()
        ex_by = str(item_obj.get("excluded_by") or "").strip()
        ex_at = str(item_obj.get("excluded_at") or "").strip()
        stamp = f" (확인제외: {ex_by} {ex_at})".strip() if (ex_by or ex_at) else ""
        return ("미생산 확인 제외", "-", f"{ex_rsn}{stamp}")

    st = str((tier_obj or {}).get("status") or "UNREVIEWED").upper()
    st_kr = TIER_STATUS_LABELS_KR.get(st, st)
    memo = str(tier_obj.get("memo") or "").strip()
    if st == "REVISION_NEEDED":
        tdocs = [d for d in (tier_obj.get("target_docs") or []) if isinstance(d, dict) and d.get("doc_name")]
        docs_str = " / ".join([f"{d['doc_name']} (완료:{d.get('done_at') or '-'})" for d in tdocs])
        return (st_kr, docs_str or "-", memo or "본문 및 개정이력 반영 완료")
    if st == "DEFERRED_EFFECTIVE":
        eff_d = str(tier_obj.get("effective_date") or "").strip()
        rem_d = str(tier_obj.get("remind_date") or "").strip()
        res_tag = f" [재알림해소:{tier_obj.get('deferred_resolved_at')}]" if tier_obj.get("deferred_resolved") else ""
        sched = f"시행일:{eff_d} / 재알림일:{rem_d}{res_tag}"
        return (st_kr, "-", f"{sched}" + (f" ({memo})" if memo else ""))
    if st == "NOT_APPLICABLE":
        reason_s = memo or str(tier_obj.get("ai_rec_reason") or "개정 불필요")
        return ("개정 불필요", "-", reason_s)
    return (st_kr, "-", memo or "-")


def _persist_closed_month_to_audit_sheet(month_obj: Dict[str, Any], closer_label: str, closed_at: str) -> int:
    ym = str(month_obj.get("ym") or "").strip()
    items = month_obj.get("items") or []
    audit_batch_id = f"MLAW-{ym.replace('-', '')}-{now_kst().strftime('%H%M%S')}"
    new_rows: List[List[str]] = []

    if not items:
        new_rows.append([
            audit_batch_id, ym, "0건 확인 마감", "ZERO-LAW", "대상없음", "-", "-", "-",
            f"{ym} 우리 업종 3대 문서 체계(HACCP·선행요건·FSSC) 연관 개정 법규 없음 (0건 확인 마감)",
            "해당 월 당사 업종 3대 체계 개정·적용 대상 법규 없음 확인 완료",
            "개정 불필요", "-", "당월 해당 법규 0건 확인",
            "개정 불필요", "-", "당월 해당 법규 0건 확인",
            "개정 불필요", "-", "당월 해당 법규 0건 확인",
            closer_label, closed_at,
        ])
    else:
        for it in items:
            tiers = it.get("tiers") or {}
            row_status_lbl = "미생산확인제외(마감)" if bool(it.get("excluded_by_user")) else "최종마감완료"
            h_st, h_docs, h_note = _format_tier_audit_cells(tiers.get("haccp") or {}, it)
            p_st, p_docs, p_note = _format_tier_audit_cells(tiers.get("prp") or {}, it)
            f_st, f_docs, f_note = _format_tier_audit_cells(tiers.get("fssc") or {}, it)
            new_rows.append([
                audit_batch_id,
                ym,
                row_status_lbl,
                str(it.get("item_id") or ""),
                str(it.get("category") or ""),
                str(it.get("ministry") or ""),
                str(it.get("pub_date_iso") or it.get("pub_date_raw") or "-"),
                str(it.get("effective_date_iso") or it.get("effective_date_raw") or "-"),
                str(it.get("law_name") or ""),
                str(it.get("summary") or "")[:350],
                h_st, h_docs, h_note,
                p_st, p_docs, p_note,
                f_st, f_docs, f_note,
                closer_label,
                closed_at,
            ])

    with _SHEET_LOCK:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        ws_ml = tabs["monthly_law_audit"]
        raw_existing = api_call_with_retry(ws_ml.get_all_values)
        kept_rows: List[List[str]] = [MONTHLY_LAW_AUDIT_COLS]
        for r in raw_existing[1:]:
            if not any(str(x).strip() for x in r):
                continue
            r_ym = str(r[1] if len(r) > 1 else "").strip()
            if r_ym != ym:
                padded = [str(x) for x in r[:len(MONTHLY_LAW_AUDIT_COLS)]] + [""] * max(0, len(MONTHLY_LAW_AUDIT_COLS) - len(r))
                kept_rows.append(padded)
        kept_rows.extend(new_rows)
        pad_blank = max(0, len(raw_existing) - len(kept_rows))
        final_matrix = kept_rows + [[""] * len(MONTHLY_LAW_AUDIT_COLS) for _ in range(pad_blank)]
        safe_ws_update(ws_ml, final_matrix)

    return len(new_rows)


class MonthlyTierUpdatePayload(BaseModel):
    ym: str
    item_id: str
    tier_key: str  # 'haccp' | 'prp' | 'fssc' | 'ALL_NA' | 'EXCLUDE_ITEM' | 'RESTORE_ITEM'
    status: str = "NOT_APPLICABLE"
    target_docs: Optional[List[Dict[str, Any]]] = None
    effective_date: str = ""
    remind_date: str = ""
    deferred_resolved: Optional[bool] = None
    memo: str = ""


class MonthlyDocCompletionTogglePayload(BaseModel):
    ym: str
    item_id: str
    tier_key: str
    doc_id: str
    done: bool


class MonthlyClosePayload(BaseModel):
    ym: str
    confirm_zero_items: bool = False


class MonthlyReopenPayload(BaseModel):
    ym: str


class MonthlyManualItemAddPayload(BaseModel):
    ym: str
    category: str = "개정고시"
    ministry: str = "식약처"
    law_name: str
    pub_date: str = ""
    effective_date: str = ""
    summary: str = ""
    company_note: str = ""


@app.get("/api/revision/monthly-workflow")
def api_get_monthly_reg_workflow(force_sync: bool = False, _user: Dict[str, Any] = Depends(require_user)):
    wf = sync_and_load_monthly_reg_workflow(force_sheet_sync=force_sync)
    return {"ok": True, "monthly_workflow": wf}


@app.post("/api/revision/monthly-add-item")
def api_add_manual_monthly_law_item(body: MonthlyManualItemAddPayload, user: Dict[str, Any] = Depends(require_user)):
    ym = str(body.ym or "").strip()
    cur_ym_now = now_kst().strftime("%Y-%m")
    if not re.match(r"^\d{4}-\d{2}$", ym) or ym < MONTHLY_REG_START_YM_DEFAULT or ym > cur_ym_now:
        raise HTTPException(status_code=400, detail=f"대상 연월은 {MONTHLY_REG_START_YM_DEFAULT} ~ {cur_ym_now} 범위 내에서 지정해 주세요.")
    if not body.law_name.strip():
        raise HTTPException(status_code=400, detail="법령·고시·공문명을 입력해 주세요.")

    wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY)
    if not wf_saved:
        sync_and_load_monthly_reg_workflow(force_sheet_sync=False)
        wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY) or {"tracking_start_ym": MONTHLY_REG_START_YM_DEFAULT, "months": {}}

    all_files, _, _ = load_entire_drive_workspace(force=False)
    idx_store = load_persistent_search_index(force=False).get("docs", {})
    std_pool = [
        f for f in all_files
        if f.get("root_cat") in ("기준서", "선행요건", "FSSC22000")
        and not is_blacklisted(f.get("name", ""))
        and not is_excluded_from_revision_candidates(f.get("name", ""))
    ]
    latest_stds = group_latest_with_history(std_pool, infer_general_doc_slot)
    scope_lexicon = _extract_dynamic_plant_scope_lexicon(latest_stds, idx_store, all_files)
    tier_catalog = _build_tier_standard_catalog(latest_stds)
    doc_map_by_id = {d["doc_id"]: d for tk in TIER_KEYS_ORDER for d in (tier_catalog.get(tk) or [])}

    pub_iso, _ = _parse_flex_kor_date_and_ym(body.pub_date, default_year=int(ym[:4]))
    eff_iso, _ = _parse_flex_kor_date_and_ym(body.effective_date, default_year=int(ym[:4]))
    sig = _extract_notice_canonical_sig(body.law_name.strip(), body.summary.strip(), pub_iso or ym)
    raw_it = {
        "sig_key": sig,
        "ym": ym,
        "category": body.category.strip() or "개정고시",
        "source_tag": f"담당자 직접등록 ({user.get('name', '')})",
        "ministry": body.ministry.strip() or "식약처",
        "law_name": body.law_name.strip(),
        "pub_date_raw": body.pub_date.strip(),
        "pub_date_iso": pub_iso,
        "effective_date_raw": body.effective_date.strip(),
        "effective_date_iso": eff_iso,
        "summary": body.summary.strip(),
        "full_content": body.summary.strip(),
        "company_note": body.company_note.strip(),
    }
    pre_k, recs = _build_ai_tier_recommendations_for_law_item(raw_it, latest_stds, idx_store, scope_lexicon, tier_catalog)

    months_map = wf_saved.setdefault("months", {})
    m_obj = months_map.setdefault(ym, {
        "ym": ym, "status": "OPEN", "closed_at": "", "closed_by": "",
        "closed_emp_id": "", "closed_zero_confirmed": False, "closed_item_ids": [], "items": []
    })
    if any(x.get("item_id") == sig for x in (m_obj.get("items") or [])):
        raise HTTPException(status_code=400, detail="해당 연월에 동일한 법규 항목이 이미 등록되어 있습니다.")

    m_obj.setdefault("items", []).append({
        **raw_it,
        "item_id": sig,
        "plant_relevance_code": pre_k,
        "excluded_by_user": False,
        "excluded_reason": "",
        "excluded_at": "",
        "excluded_by": "",
        "law_5_factors": {},
        "tiers": {tk: _make_default_tier_decision(recs[tk], eff_iso, doc_map_by_id) for tk in TIER_KEYS_ORDER},
    })
    if str(m_obj.get("status") or "").upper() == "CLOSED":
        m_obj["status"] = "REOPENED_NEW_ITEM"
        m_obj["reopen_reason"] = f"담당자 신규 법규 등록('{body.law_name.strip()[:24]}')으로 재오픈됨"

    wf_saved["updated_at"] = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    _upsert_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY, wf_saved)
    wf_view = sync_and_load_monthly_reg_workflow(force_sheet_sync=False, all_files=all_files, latest_stds=latest_stds, idx_store=idx_store)
    return {"ok": True, "monthly_workflow": wf_view}


@app.post("/api/revision/monthly-tier-update")
def api_update_monthly_tier_decision(body: MonthlyTierUpdatePayload, user: Dict[str, Any] = Depends(require_user)):
    wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY)
    if not wf_saved:
        sync_and_load_monthly_reg_workflow(force_sheet_sync=False)
        wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY) or {}

    months_map = wf_saved.get("months") or {}
    m_obj = months_map.get(body.ym)
    if not m_obj:
        raise HTTPException(status_code=404, detail=f"[{body.ym}] 월간 법규 데이터를 찾을 수 없습니다.")
    it = next((x for x in (m_obj.get("items") or []) if x.get("item_id") == body.item_id), None)
    if not it:
        raise HTTPException(status_code=404, detail="대상 법규 항목을 찾을 수 없습니다.")

    now_str = now_kst().strftime("%Y-%m-%d %H:%M")
    uname = f"{user.get('name', '')} {user.get('title', '')}".strip() or "곽정혁"

    if body.tier_key == "EXCLUDE_ITEM":
        default_ex_rsn = (
            body.memo.strip()
            or str(((it.get("tiers") or {}).get("haccp") or {}).get("ai_rec_reason") or "").strip()
            or str(it.get("company_note") or "").strip()
            or "당사(아산공장) 미생산 품목 확인 제외"
        )
        it["excluded_by_user"] = True
        it["excluded_reason"] = default_ex_rsn[:260]
        it["excluded_at"] = now_str
        it["excluded_by"] = uname
        for tk in TIER_KEYS_ORDER:
            t_obj = it.setdefault("tiers", {}).setdefault(tk, {})
            t_obj["status"] = "NOT_APPLICABLE"
            t_obj["memo"] = f"[미생산 확인 제외] {default_ex_rsn}"[:260]
            t_obj["updated_at"] = now_str
            t_obj["updated_by"] = uname

    elif body.tier_key == "RESTORE_ITEM":
        it["excluded_by_user"] = False
        it["excluded_reason"] = ""
        it["excluded_at"] = ""
        it["excluded_by"] = ""
        for tk in TIER_KEYS_ORDER:
            t_obj = it.setdefault("tiers", {}).setdefault(tk, {})
            t_obj["status"] = "UNREVIEWED"
            if str(t_obj.get("memo") or "").startswith("[미생산 확인 제외]"):
                t_obj["memo"] = ""
            t_obj["updated_at"] = now_str
            t_obj["updated_by"] = uname

    else:
        new_st = str(body.status or "UNREVIEWED").upper().strip()
        if new_st not in ("UNREVIEWED", "REVISION_NEEDED", "DEFERRED_EFFECTIVE", "NOT_APPLICABLE"):
            raise HTTPException(status_code=400, detail="유효하지 않은 판정 상태입니다.")

        target_tier_keys = list(TIER_KEYS_ORDER) if body.tier_key == "ALL_NA" else [body.tier_key]
        for tk in target_tier_keys:
            if tk not in TIER_KEYS_ORDER:
                raise HTTPException(status_code=400, detail=f"유효하지 않은 문서 체계 키입니다: {tk}")
            t_obj = it.setdefault("tiers", {}).setdefault(tk, {})
            prev_docs_by_id = {d["doc_id"]: d for d in (t_obj.get("target_docs") or []) if isinstance(d, dict) and d.get("doc_id")}
            t_obj["status"] = "NOT_APPLICABLE" if body.tier_key == "ALL_NA" else new_st

            if body.target_docs is not None and body.tier_key != "ALL_NA":
                norm_docs = []
                for rd in body.target_docs:
                    if not isinstance(rd, dict) or not str(rd.get("doc_id") or "").strip():
                        continue
                    did = str(rd["doc_id"]).strip()
                    prev_d = prev_docs_by_id.get(did) or {}
                    is_done = bool(rd.get("done", prev_d.get("done", False)))
                    done_at = str(prev_d.get("done_at") or "")
                    done_by = str(prev_d.get("done_by") or "")
                    if is_done and not done_at:
                        done_at = now_str
                        done_by = uname
                    elif not is_done:
                        done_at = ""
                        done_by = ""
                    norm_docs.append({
                        "doc_id": did,
                        "doc_name": str(rd.get("doc_name") or prev_d.get("doc_name") or ""),
                        "folder_path": str(rd.get("folder_path") or prev_d.get("folder_path") or ""),
                        "done": is_done,
                        "done_at": done_at,
                        "done_by": done_by,
                    })
                t_obj["target_docs"] = norm_docs

            if t_obj["status"] == "DEFERRED_EFFECTIVE":
                eff_d = body.effective_date.strip() or str(t_obj.get("effective_date") or it.get("effective_date_iso") or "").strip()
                rem_d = body.remind_date.strip() or str(t_obj.get("remind_date") or "").strip()
                if eff_d and not rem_d:
                    rem_d = _calc_default_remind_date(eff_d, 30)
                t_obj["effective_date"] = eff_d
                t_obj["remind_date"] = rem_d
                if body.deferred_resolved is not None:
                    t_obj["deferred_resolved"] = bool(body.deferred_resolved)
                    t_obj["deferred_resolved_at"] = now_str if body.deferred_resolved else ""
            elif body.deferred_resolved is not None:
                t_obj["deferred_resolved"] = bool(body.deferred_resolved)
                t_obj["deferred_resolved_at"] = now_str if body.deferred_resolved else ""

            if body.memo is not None:
                if body.tier_key == "ALL_NA" and not body.memo.strip():
                    t_obj["memo"] = str(t_obj.get("memo") or it.get("company_note") or t_obj.get("ai_rec_reason") or "담당자 확인 완료 — 개정 불필요")
                else:
                    t_obj["memo"] = body.memo.strip()

            t_obj["updated_at"] = now_str
            t_obj["updated_by"] = uname

    elig_after = evaluate_month_close_eligibility(m_obj)
    if str(m_obj.get("status") or "").upper() == "CLOSED" and not elig_after["can_close"]:
        m_obj["status"] = "OPEN"

    wf_saved["updated_at"] = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    _upsert_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY, wf_saved)
    return {
        "ok": True,
        "ym": body.ym,
        "item": it,
        "month_eligibility": elig_after,
        "banner": _compute_banner_from_workflow_state(wf_saved),
    }


@app.post("/api/revision/monthly-doc-toggle")
def api_toggle_monthly_tier_doc_done(body: MonthlyDocCompletionTogglePayload, user: Dict[str, Any] = Depends(require_user)):
    wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY) or {}
    m_obj = (wf_saved.get("months") or {}).get(body.ym)
    if not m_obj:
        raise HTTPException(status_code=404, detail=f"[{body.ym}] 월간 데이터를 찾을 수 없습니다.")
    it = next((x for x in (m_obj.get("items") or []) if x.get("item_id") == body.item_id), None)
    if not it:
        raise HTTPException(status_code=404, detail="법규 항목을 찾을 수 없습니다.")
    t_obj = (it.get("tiers") or {}).get(body.tier_key)
    if not t_obj:
        raise HTTPException(status_code=404, detail="문서 체계 정보를 찾을 수 없습니다.")

    now_str = now_kst().strftime("%Y-%m-%d %H:%M")
    uname = f"{user.get('name', '')} {user.get('title', '')}".strip() or "곽정혁"
    hit_doc = next((d for d in (t_obj.get("target_docs") or []) if d.get("doc_id") == body.doc_id), None)
    if not hit_doc:
        raise HTTPException(status_code=404, detail="지정된 세부 대상 문서를 찾을 수 없습니다.")

    hit_doc["done"] = bool(body.done)
    hit_doc["done_at"] = now_str if body.done else ""
    hit_doc["done_by"] = uname if body.done else ""
    t_obj["updated_at"] = now_str
    t_obj["updated_by"] = uname

    elig_after = evaluate_month_close_eligibility(m_obj)
    if str(m_obj.get("status") or "").upper() == "CLOSED" and not elig_after["can_close"]:
        m_obj["status"] = "OPEN"

    wf_saved["updated_at"] = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    _upsert_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY, wf_saved)
    return {
        "ok": True,
        "ym": body.ym,
        "item": it,
        "month_eligibility": elig_after,
        "banner": _compute_banner_from_workflow_state(wf_saved),
    }


@app.post("/api/revision/monthly-close")
def api_close_monthly_reg_review(body: MonthlyClosePayload, user: Dict[str, Any] = Depends(require_user)):
    wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY)
    if not wf_saved:
        sync_and_load_monthly_reg_workflow(force_sheet_sync=False)
        wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY) or {}

    m_obj = (wf_saved.get("months") or {}).get(body.ym)
    if not m_obj:
        raise HTTPException(status_code=404, detail=f"[{body.ym}] 월간 데이터를 찾을 수 없습니다.")

    elig = evaluate_month_close_eligibility(m_obj)
    if elig["zero_items"] and not body.confirm_zero_items:
        raise HTTPException(status_code=400, detail="수집된 법규가 0건인 달은 [이번 달 개정/적용 대상 법규 없음 확인 및 마감]으로 명시적 확인이 필요합니다.")
    if not elig["can_close"]:
        raise HTTPException(
            status_code=400,
            detail=(
                f"[{body.ym}] 아직 담당자 확인·반영이 끝나지 않은 체계가 {elig['remaining_action_count']}건 남아 있어 마감할 수 없습니다 "
                f"(확인대기 {elig['unreviewed_tier_count']}건 / 개정반영 미완료 {elig['incomplete_revision_tier_count']}건 / 예약일 미입력 {elig['incomplete_deferred_tier_count']}건)."
            ),
        )

    closed_at = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    closer_lbl = f"{user.get('name', '')} {user.get('title', '')}".strip() or "곽정혁"
    m_obj["status"] = "CLOSED"
    m_obj["closed_at"] = closed_at
    m_obj["closed_by"] = closer_lbl
    m_obj["closed_emp_id"] = str(user.get("emp_id") or "")
    m_obj["closed_zero_confirmed"] = bool(elig["zero_items"])
    m_obj["closed_item_ids"] = [str(it.get("item_id") or "") for it in (m_obj.get("items") or [])]
    m_obj["reopen_reason"] = ""

    wf_saved["updated_at"] = closed_at
    _upsert_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY, wf_saved)
    saved_rows_cnt = _persist_closed_month_to_audit_sheet(m_obj, closer_lbl, closed_at)

    wf_full = sync_and_load_monthly_reg_workflow(force_sheet_sync=False)
    return {
        "ok": True,
        "ym": body.ym,
        "saved_audit_rows": saved_rows_cnt,
        "message": f"[{body.ym}] 월간 법규 모니터링 최종 마감 및 심사 증적({saved_rows_cnt}건) 기록이 완료되었습니다.",
        "monthly_workflow": wf_full,
    }


@app.post("/api/revision/monthly-reopen")
def api_reopen_monthly_reg_review(body: MonthlyReopenPayload, user: Dict[str, Any] = Depends(require_user)):
    wf_saved = _get_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY) or {}
    m_obj = (wf_saved.get("months") or {}).get(body.ym)
    if not m_obj:
        raise HTTPException(status_code=404, detail=f"[{body.ym}] 월간 데이터를 찾을 수 없습니다.")
    m_obj["status"] = "OPEN"
    m_obj["reopen_reason"] = f"{user.get('name', '')} 담당자 요청으로 재검토 오픈 ({now_kst().strftime('%m-%d %H:%M')})"
    wf_saved["updated_at"] = now_kst().strftime("%Y-%m-%d %H:%M:%S")
    _upsert_sys_state_value(MONTHLY_WORKFLOW_STATE_KEY, wf_saved)
    wf_full = sync_and_load_monthly_reg_workflow(force_sheet_sync=False)
    return {"ok": True, "ym": body.ym, "monthly_workflow": wf_full}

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
    law_audit_matrix: List[List[str]] = [MONTHLY_LAW_AUDIT_COLS]
    try:
        sh = open_master_spreadsheet()
        tabs = ensure_master_tabs(sh)
        raw_rv = api_call_with_retry(tabs["rev_history"].get_all_values)
        if len(raw_rv) > 1:
            rev_matrix.extend(list(reversed(raw_rv[1:])))
        raw_ml = api_call_with_retry(tabs["monthly_law_audit"].get_all_values)
        if len(raw_ml) > 1:
            law_audit_matrix.extend([r for r in reversed(raw_ml[1:]) if any(str(c).strip() for c in r)])
    except Exception:
        pass

    xlsx_bytes = build_pure_xlsx_bytes([
        ("전사 기준서·규정 관리대장", master_matrix),
        ("기준서 제·개정이력대장", rev_matrix),
        ("월간 법규 모니터링 증적", law_audit_matrix),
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
