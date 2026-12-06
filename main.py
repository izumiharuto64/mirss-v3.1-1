"""
================================================================================
MiRSS - Misskey MiAuth連携 RSSリーダー (API サーバー実装)
================================================================================
SQLite データベース、RSS/Atom 取得、MiAuth 認証、Misskey ノート投稿、
および状態同期のための REST API を提供します。

実行方法:
  pip install fastapi uvicorn httpx
  python main.py
================================================================================
"""

from __future__ import annotations

import asyncio
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import hashlib
import html
import os
import re
import sqlite3
import threading
from typing import Any, Dict, List, Optional
from urllib.parse import quote, urlparse
import uuid
import xml.etree.ElementTree as ET

from fastapi import FastAPI, HTTPException, Query, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import JSONResponse
import httpx
from pydantic import BaseModel, Field
import uvicorn

# ==============================================================================
# 設定・定数
# ==============================================================================
APP_HOST = os.getenv("MIRSS_HOST", "127.0.0.1")
APP_PORT = int(os.getenv("MIRSS_PORT", "8000"))
BASE_URL = os.getenv("MIRSS_BASE_URL", f"http://{APP_HOST}:{APP_PORT}")
DB_PATH = os.getenv("MIRSS_DB_PATH", "mirss.db")
HTTP_TIMEOUT_SECONDS = float(os.getenv("MIRSS_HTTP_TIMEOUT", "12.0"))
CORS_ORIGINS = [
    origin.strip()
    for origin in os.getenv("MIRSS_CORS_ORIGINS", "*").split(",")
    if origin.strip()
]

# 任意の事前APIキー／固定トークン指定用スロット（環境変数 MIRSS_MIAUTH_API_KEY で設定可能）
MIAUTH_API_KEY = os.getenv("MIRSS_MIAUTH_API_KEY", "").strip()

# GDPR / UK GDPR 適用地域（EU加盟国 + イギリス）の国コード一覧
BLOCKED_COUNTRY_CODES = {
    "AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR",
    "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU", "MT", "NL",
    "PL", "PT", "RO", "SK", "SI", "ES", "SE",
    "GB", "UK",
}
COUNTRY_CODE_HEADERS = (
    "cf-ipcountry",
    "x-country-code",
    "x-geo-country",
    "cloudfront-viewer-country",
    "x-vercel-ip-country",
)

# データベース排他制御用ロック
DB_LOCK = threading.Lock()
# フィードURL単位の同時取得防止用ロック
FETCH_LOCKS_GUARD = threading.Lock()
FEED_FETCH_LOCKS: Dict[str, asyncio.Lock] = {}


def _get_feed_fetch_lock(feed_url: str) -> asyncio.Lock:
    with FETCH_LOCKS_GUARD:
        lock = FEED_FETCH_LOCKS.get(feed_url)
        if lock is None:
            lock = asyncio.Lock()
            FEED_FETCH_LOCKS[feed_url] = lock
        return lock


# ==============================================================================
# Pydantic リクエストモデル定義
# ==============================================================================
class MiAuthStartRequest(BaseModel):
    host: str = Field(default="misskey.io", min_length=1, max_length=255, description="Misskeyインスタンスのホスト名")
    api_key: str = Field(default="", max_length=512, description="任意のMiAuth APIキー / トークン")
    callback_url: str = Field(default="", max_length=2048, description="認証完了後のリダイレクト先URL")


class MiAuthCallbackRequest(BaseModel):
    session_id: str = Field(..., min_length=1)


class DemoLoginRequest(BaseModel):
    host: str = Field(default="misskey.io", max_length=255)


class FeedCreateRequest(BaseModel):
    user_key: str = Field(..., min_length=1)
    url: str = Field(..., min_length=1, max_length=2048)


class ArticleStateRequest(BaseModel):
    user_key: str = Field(..., min_length=1)
    article_id: str = Field(..., min_length=1)
    is_read: Optional[bool] = None
    is_starred: Optional[bool] = None


class MarkAllReadRequest(BaseModel):
    user_key: str = Field(..., min_length=1)
    filter_type: str = Field(default="all")


class ShareNoteRequest(BaseModel):
    user_key: str = Field(..., min_length=1)
    article_id: str = Field(..., min_length=1)
    comment: str = Field(default="", max_length=1000)


class SyncArticlePatch(BaseModel):
    article_id: str = Field(..., min_length=1)
    is_read: Optional[bool] = None
    is_starred: Optional[bool] = None


class AccountSyncRequest(BaseModel):
    user_key: str = Field(..., min_length=1)
    refresh_feeds: bool = Field(default=False)
    article_patches: List[SyncArticlePatch] = Field(default_factory=list)
    mark_all_read_filter: Optional[str] = Field(default=None)


# ==============================================================================
# データベース管理クラス（SQLite）
# ==============================================================================
class DatabaseManager:
    """SQLiteを用いた永続化ストレージ層。"""

    def __init__(self, db_path: str) -> None:
        self.db_path = db_path
        self._init_db()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(self.db_path, check_same_thread=False)
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA foreign_keys = ON;")
        return conn

    def _init_db(self) -> None:
        """必要なテーブルが存在しない場合に作成し、既存スキーマの不足列を補完する。"""
        with DB_LOCK:
            with self._connect() as conn:
                conn.executescript(
                    """
                    CREATE TABLE IF NOT EXISTS users (
                        user_key TEXT PRIMARY KEY,
                        misskey_user_id TEXT NOT NULL,
                        username TEXT NOT NULL,
                        display_name TEXT NOT NULL,
                        host TEXT NOT NULL,
                        avatar_url TEXT NOT NULL,
                        access_token TEXT NOT NULL,
                        is_demo INTEGER NOT NULL DEFAULT 0,
                        last_synced_at TEXT,
                        created_at TEXT NOT NULL,
                        updated_at TEXT NOT NULL
                    );

                    CREATE TABLE IF NOT EXISTS miauth_sessions (
                        session_id TEXT PRIMARY KEY,
                        host TEXT NOT NULL,
                        status TEXT NOT NULL DEFAULT 'pending',
                        user_key TEXT,
                        created_at TEXT NOT NULL
                    );

                    CREATE TABLE IF NOT EXISTS feeds (
                        id TEXT PRIMARY KEY,
                        user_key TEXT NOT NULL,
                        title TEXT NOT NULL,
                        url TEXT NOT NULL,
                        last_fetched_at TEXT,
                        created_at TEXT NOT NULL,
                        UNIQUE(user_key, url),
                        FOREIGN KEY(user_key) REFERENCES users(user_key) ON DELETE CASCADE
                    );

                    CREATE TABLE IF NOT EXISTS articles (
                        id TEXT PRIMARY KEY,
                        user_key TEXT NOT NULL,
                        feed_id TEXT NOT NULL,
                        title TEXT NOT NULL,
                        link TEXT NOT NULL,
                        description TEXT NOT NULL,
                        pub_date TEXT NOT NULL,
                        is_read INTEGER NOT NULL DEFAULT 0,
                        is_starred INTEGER NOT NULL DEFAULT 0,
                        FOREIGN KEY(user_key) REFERENCES users(user_key) ON DELETE CASCADE,
                        FOREIGN KEY(feed_id) REFERENCES feeds(id) ON DELETE CASCADE
                    );
                    """
                )
                self._ensure_columns(conn)

    def _ensure_columns(self, conn: sqlite3.Connection) -> None:
        """既存DBファイルから起動された場合でも同期用カラムが存在することを保証する。"""
        user_cols = {row["name"] for row in conn.execute("PRAGMA table_info(users)").fetchall()}
        if "last_synced_at" not in user_cols:
            conn.execute("ALTER TABLE users ADD COLUMN last_synced_at TEXT")

        feed_cols = {row["name"] for row in conn.execute("PRAGMA table_info(feeds)").fetchall()}
        if "last_fetched_at" not in feed_cols:
            conn.execute("ALTER TABLE feeds ADD COLUMN last_fetched_at TEXT")

    def create_miauth_session(self, session_id: str, host: str) -> None:
        now = datetime.now(timezone.utc).isoformat()
        with DB_LOCK:
            with self._connect() as conn:
                conn.execute(
                    """
                    INSERT INTO miauth_sessions (session_id, host, status, created_at)
                    VALUES (?, ?, 'pending', ?)
                    """,
                    (session_id, host, now),
                )

    def get_miauth_session(self, session_id: str) -> Optional[Dict[str, Any]]:
        with DB_LOCK:
            with self._connect() as conn:
                row = conn.execute(
                    "SELECT * FROM miauth_sessions WHERE session_id = ?",
                    (session_id,),
                ).fetchone()
                return dict(row) if row else None

    def complete_miauth_session(self, session_id: str, user_key: str) -> None:
        with DB_LOCK:
            with self._connect() as conn:
                conn.execute(
                    """
                    UPDATE miauth_sessions
                    SET status = 'completed', user_key = ?
                    WHERE session_id = ?
                    """,
                    (user_key, session_id),
                )

    def upsert_user(
        self,
        *,
        misskey_user_id: str,
        username: str,
        display_name: str,
        host: str,
        avatar_url: str,
        access_token: str,
        is_demo: bool = False,
    ) -> Dict[str, Any]:
        """ユーザー情報を登録または更新し、アプリ内部の user_key を返す。"""
        user_key = f"{username}@{host}"
        now = datetime.now(timezone.utc).isoformat()
        demo_flag = 1 if is_demo else 0

        with DB_LOCK:
            with self._connect() as conn:
                existing = conn.execute(
                    "SELECT created_at, last_synced_at FROM users WHERE user_key = ?",
                    (user_key,),
                ).fetchone()

                if existing:
                    conn.execute(
                        """
                        UPDATE users
                        SET misskey_user_id = ?, username = ?, display_name = ?,
                            host = ?, avatar_url = ?, access_token = ?,
                            is_demo = ?, updated_at = ?
                        WHERE user_key = ?
                        """,
                        (
                            misskey_user_id,
                            username,
                            display_name,
                            host,
                            avatar_url,
                            access_token,
                            demo_flag,
                            now,
                            user_key,
                        ),
                    )
                else:
                    conn.execute(
                        """
                        INSERT INTO users (
                            user_key, misskey_user_id, username, display_name,
                            host, avatar_url, access_token, is_demo,
                            last_synced_at, created_at, updated_at
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            user_key,
                            misskey_user_id,
                            username,
                            display_name,
                            host,
                            avatar_url,
                            access_token,
                            demo_flag,
                            now,
                            now,
                            now,
                        ),
                    )

        user = self.get_user(user_key)
        if not user:
            raise RuntimeError("ユーザー情報の保存後に取得できませんでした")

        if not self.get_feeds(user_key):
            self._seed_initial_data(user_key)

        return user

    def get_user(self, user_key: str) -> Optional[Dict[str, Any]]:
        with DB_LOCK:
            with self._connect() as conn:
                row = conn.execute(
                    "SELECT * FROM users WHERE user_key = ?",
                    (user_key,),
                ).fetchone()
                if not row:
                    return None
                data = dict(row)
                data["is_demo"] = bool(data["is_demo"])
                return data

    def mark_user_synced(self, user_key: str) -> Optional[str]:
        """アカウントの最終同期日時を更新して返す。"""
        now = datetime.now(timezone.utc).isoformat()
        with DB_LOCK:
            with self._connect() as conn:
                cur = conn.execute(
                    "UPDATE users SET last_synced_at = ?, updated_at = ? WHERE user_key = ?",
                    (now, now, user_key),
                )
                if cur.rowcount == 0:
                    return None
        return now

    def _seed_initial_data(self, user_key: str) -> None:
        """初回ログイン・登録ユーザー向けの初期フィードと記事を作成。"""
        now_ts = datetime.now(timezone.utc).timestamp()
        sample_feeds = [
            ("feed_zenn", "Zenn トレンド", "https://zenn.dev/feed"),
            ("feed_misskey", "Misskey Hub お知らせ", "https://misskey-hub.net/feed.xml"),
        ]
        sample_articles = [
            (
                "art_welcome_1",
                "feed_misskey",
                "MiRSS（API版）へようこそ！サーバー側でRSSを取得・管理します",
                "https://misskey-hub.net/",
                "Python APIサーバーがRSS/Atomフィードを取得してSQLiteに保存します。MiAuthで連携したMisskeyアカウントからノート投稿も可能です。",
                datetime.fromtimestamp(now_ts - 1800, tz=timezone.utc).isoformat(),
                0,
                1,
            ),
            (
                "art_welcome_2",
                "feed_zenn",
                "Python (FastAPI + SQLite) と Misskey MiAuth によるバックエンド構築",
                "https://zenn.dev/",
                "MiAuthのセッション生成からコールバック検証、アクセストークンを使った /api/notes/create 呼び出しまでをPythonバックエンドで一貫して処理します。",
                datetime.fromtimestamp(now_ts - 7200, tz=timezone.utc).isoformat(),
                0,
                0,
            ),
        ]

        now_iso = datetime.now(timezone.utc).isoformat()
        with DB_LOCK:
            with self._connect() as conn:
                for fid, title, url in sample_feeds:
                    conn.execute(
                        """
                        INSERT OR IGNORE INTO feeds (id, user_key, title, url, last_fetched_at, created_at)
                        VALUES (?, ?, ?, ?, ?, ?)
                        """,
                        (f"{user_key}:{fid}", user_key, title, url, now_iso, now_iso),
                    )
                for aid, fid, title, link, desc, pub_date, is_read, is_starred in sample_articles:
                    conn.execute(
                        """
                        INSERT OR IGNORE INTO articles (
                            id, user_key, feed_id, title, link, description,
                            pub_date, is_read, is_starred
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            f"{user_key}:{aid}",
                            user_key,
                            f"{user_key}:{fid}",
                            title,
                            link,
                            desc,
                            pub_date,
                            is_read,
                            is_starred,
                        ),
                    )

    def get_feeds(self, user_key: str) -> List[Dict[str, Any]]:
        with DB_LOCK:
            with self._connect() as conn:
                rows = conn.execute(
                    """
                    SELECT id, title, url, last_fetched_at, created_at
                    FROM feeds
                    WHERE user_key = ?
                    ORDER BY created_at ASC
                    """,
                    (user_key,),
                ).fetchall()
                return [dict(r) for r in rows]

    def add_feed(self, user_key: str, title: str, url: str) -> Dict[str, Any]:
        feed_id = f"{user_key}:feed_{uuid.uuid4().hex[:12]}"
        now = datetime.now(timezone.utc).isoformat()
        with DB_LOCK:
            with self._connect() as conn:
                existing = conn.execute(
                    "SELECT id, title, url, last_fetched_at, created_at FROM feeds WHERE user_key = ? AND url = ?",
                    (user_key, url),
                ).fetchone()
                if existing:
                    raise ValueError("このフィードURLはすでに登録されています。")

                conn.execute(
                    """
                    INSERT INTO feeds (id, user_key, title, url, last_fetched_at, created_at)
                    VALUES (?, ?, ?, ?, ?, ?)
                    """,
                    (feed_id, user_key, title, url, now, now),
                )
                row = conn.execute(
                    "SELECT id, title, url, last_fetched_at, created_at FROM feeds WHERE id = ?",
                    (feed_id,),
                ).fetchone()
                return dict(row)

    def update_feed_fetched_at(self, user_key: str, feed_id: str, fetched_at: Optional[str] = None) -> None:
        ts = fetched_at or datetime.now(timezone.utc).isoformat()
        with DB_LOCK:
            with self._connect() as conn:
                conn.execute(
                    "UPDATE feeds SET last_fetched_at = ? WHERE user_key = ? AND id = ?",
                    (ts, user_key, feed_id),
                )

    def delete_feed(self, user_key: str, feed_id: str) -> bool:
        with DB_LOCK:
            with self._connect() as conn:
                cur = conn.execute(
                    "DELETE FROM feeds WHERE user_key = ? AND id = ?",
                    (user_key, feed_id),
                )
                return cur.rowcount > 0

    def upsert_articles(self, user_key: str, feed_id: str, parsed_items: List[Dict[str, str]]) -> int:
        """新規記事のみを挿入し、追加件数を返す。"""
        added_count = 0
        with DB_LOCK:
            with self._connect() as conn:
                for item in parsed_items:
                    raw_uid = item.get("guid") or item.get("link") or item.get("title") or uuid.uuid4().hex
                    digest = hashlib.sha256(f"{feed_id}:{raw_uid}".encode("utf-8")).hexdigest()[:24]
                    article_id = f"{user_key}:art_{digest}"

                    exists = conn.execute(
                        "SELECT 1 FROM articles WHERE id = ?",
                        (article_id,),
                    ).fetchone()

                    if not exists:
                        conn.execute(
                            """
                            INSERT INTO articles (
                                id, user_key, feed_id, title, link, description,
                                pub_date, is_read, is_starred
                            ) VALUES (?, ?, ?, ?, ?, ?, ?, 0, 0)
                            """,
                            (
                                article_id,
                                user_key,
                                feed_id,
                                item.get("title", "無題の記事"),
                                item.get("link", ""),
                                item.get("description", ""),
                                item.get("pub_date", datetime.now(timezone.utc).isoformat()),
                            ),
                        )
                        added_count += 1
        return added_count

    def get_articles(self, user_key: str) -> List[Dict[str, Any]]:
        with DB_LOCK:
            with self._connect() as conn:
                rows = conn.execute(
                    """
                    SELECT id, feed_id, title, link, description, pub_date, is_read, is_starred
                    FROM articles
                    WHERE user_key = ?
                    ORDER BY pub_date DESC
                    """,
                    (user_key,),
                ).fetchall()
                result = []
                for r in rows:
                    d = dict(r)
                    d["is_read"] = bool(d["is_read"])
                    d["is_starred"] = bool(d["is_starred"])
                    result.append(d)
                return result

    def get_article(self, user_key: str, article_id: str) -> Optional[Dict[str, Any]]:
        with DB_LOCK:
            with self._connect() as conn:
                row = conn.execute(
                    """
                    SELECT id, feed_id, title, link, description, pub_date, is_read, is_starred
                    FROM articles
                    WHERE user_key = ? AND id = ?
                    """,
                    (user_key, article_id),
                ).fetchone()
                if not row:
                    return None
                d = dict(row)
                d["is_read"] = bool(d["is_read"])
                d["is_starred"] = bool(d["is_starred"])
                return d

    def update_article_flags(
        self,
        user_key: str,
        article_id: str,
        *,
        is_read: Optional[bool] = None,
        is_starred: Optional[bool] = None,
    ) -> Optional[Dict[str, Any]]:
        current = self.get_article(user_key, article_id)
        if not current:
            return None

        next_read = 1 if (is_read if is_read is not None else current["is_read"]) else 0
        next_starred = 1 if (is_starred if is_starred is not None else current["is_starred"]) else 0

        with DB_LOCK:
            with self._connect() as conn:
                conn.execute(
                    """
                    UPDATE articles
                    SET is_read = ?, is_starred = ?
                    WHERE user_key = ? AND id = ?
                    """,
                    (next_read, next_starred, user_key, article_id),
                )
        return self.get_article(user_key, article_id)

    def mark_all_as_read(self, user_key: str, filter_type: str = "all") -> int:
        with DB_LOCK:
            with self._connect() as conn:
                if filter_type in ("all", "unread"):
                    cur = conn.execute(
                        "UPDATE articles SET is_read = 1 WHERE user_key = ? AND is_read = 0",
                        (user_key,),
                    )
                elif filter_type == "starred":
                    cur = conn.execute(
                        "UPDATE articles SET is_read = 1 WHERE user_key = ? AND is_starred = 1 AND is_read = 0",
                        (user_key,),
                    )
                else:
                    cur = conn.execute(
                        "UPDATE articles SET is_read = 1 WHERE user_key = ? AND feed_id = ? AND is_read = 0",
                        (user_key, filter_type),
                    )
                return cur.rowcount


db = DatabaseManager(DB_PATH)


# ==============================================================================
# RSS / Atom フィード取得・パース処理（リクエスト単位）
# ==============================================================================
def _clean_html_text(raw_html: str) -> str:
    """HTMLタグと余分な空白を除去してプレーンテキストにする。"""
    if not raw_html:
        return ""
    no_tags = re.sub(r"<[^>]+>", " ", raw_html)
    unescaped = html.unescape(no_tags)
    return re.sub(r"\s+", " ", unescaped).strip()


def _parse_iso_date(date_str: Optional[str]) -> str:
    """RSS/Atom の日付文字列を ISO 8601 (UTC) に正規化する。"""
    if not date_str:
        return datetime.now(timezone.utc).isoformat()
    cleaned = date_str.strip()
    try:
        dt = datetime.fromisoformat(cleaned.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc).isoformat()
    except ValueError:
        pass

    try:
        dt = parsedate_to_datetime(cleaned)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc).isoformat()
    except Exception:
        return datetime.now(timezone.utc).isoformat()


def _local_name(tag: str) -> str:
    """XML名前空間 `{namespace}tag` からローカルタグ名を抽出する。"""
    return tag.split("}", 1)[-1].lower() if "}" in tag else tag.lower()


def _find_child_text(element: ET.Element, candidate_names: List[str]) -> str:
    """子要素から候補タグ名（名前空間無視）に一致するテキストを取得する。"""
    target_set = {n.lower() for n in candidate_names}
    for child in element:
        if _local_name(child.tag) in target_set:
            text = "".join(child.itertext()).strip()
            if text:
                return text
    return ""


async def fetch_and_parse_feed(feed_url: str) -> Dict[str, Any]:
    """HTTPでRSS/Atomフィードを取得し、フィード名と記事リストを返す。"""
    parsed_url = urlparse(feed_url)
    if parsed_url.scheme not in ("http", "https") or not parsed_url.netloc:
        raise ValueError("有効な http:// または https:// のURLを指定してください。")

    headers = {
        "User-Agent": "MiRSS-Python-FeedReader/1.1 (+https://github.com/misskey-dev/misskey)",
        "Accept": "application/rss+xml, application/atom+xml, application/xml, text/xml, */*",
    }

    async with _get_feed_fetch_lock(feed_url):
        async with httpx.AsyncClient(timeout=HTTP_TIMEOUT_SECONDS, follow_redirects=True) as client:
            resp = await client.get(feed_url, headers=headers)
            resp.raise_for_status()
            xml_bytes = resp.content

    try:
        root = ET.fromstring(xml_bytes)
    except ET.ParseError as exc:
        raise ValueError("RSS / Atom XML の解析に失敗しました。") from exc

    root_tag = _local_name(root.tag)
    items: List[Dict[str, str]] = []
    feed_title = ""

    if root_tag == "feed":
        feed_title = _find_child_text(root, ["title"]) or feed_url
        for entry in root:
            if _local_name(entry.tag) != "entry" or len(items) >= 20:
                continue
            title = _find_child_text(entry, ["title"]) or "無題の記事"
            link = ""
            for child in entry:
                if _local_name(child.tag) == "link":
                    rel = child.attrib.get("rel", "alternate")
                    href = child.attrib.get("href", "").strip()
                    if href and (rel == "alternate" or not link):
                        link = href
            summary_raw = _find_child_text(entry, ["summary", "content"])
            updated_raw = _find_child_text(entry, ["updated", "published"])
            guid = _find_child_text(entry, ["id"]) or link or title

            desc_clean = _clean_html_text(summary_raw)
            if len(desc_clean) > 450:
                desc_clean = desc_clean[:450] + "..."

            items.append(
                {
                    "guid": guid,
                    "title": title,
                    "link": link,
                    "description": desc_clean,
                    "pub_date": _parse_iso_date(updated_raw),
                }
            )
    else:
        channel = None
        if root_tag in ("rss", "rdf"):
            for child in root:
                if _local_name(child.tag) == "channel":
                    channel = child
                    break

        container = channel if channel is not None else root
        feed_title = _find_child_text(container, ["title"]) or feed_url

        item_elements: List[ET.Element] = []
        for elem in root.iter():
            if _local_name(elem.tag) == "item":
                item_elements.append(elem)
                if len(item_elements) >= 20:
                    break

        for item_el in item_elements:
            title = _find_child_text(item_el, ["title"]) or "無題の記事"
            link = _find_child_text(item_el, ["link"])
            desc_raw = _find_child_text(item_el, ["encoded", "description", "summary"])
            pub_raw = _find_child_text(item_el, ["pubDate", "date"])
            guid = _find_child_text(item_el, ["guid"]) or link or title

            desc_clean = _clean_html_text(desc_raw)
            if len(desc_clean) > 450:
                desc_clean = desc_clean[:450] + "..."

            items.append(
                {
                    "guid": guid,
                    "title": title,
                    "link": link,
                    "description": desc_clean,
                    "pub_date": _parse_iso_date(pub_raw),
                }
            )

    return {"title": feed_title, "items": items}


async def refresh_user_feeds(user_key: str) -> Dict[str, Any]:
    """指定ユーザーの購読フィードを取得し、新着記事をDBへ反映する。"""
    feeds = db.get_feeds(user_key)
    total_added = 0
    errors: List[str] = []
    fetched_at = datetime.now(timezone.utc).isoformat()

    for feed in feeds:
        try:
            parsed = await fetch_and_parse_feed(feed["url"])
            added = db.upsert_articles(
                user_key=user_key,
                feed_id=feed["id"],
                parsed_items=parsed["items"],
            )
            db.update_feed_fetched_at(user_key=user_key, feed_id=feed["id"], fetched_at=fetched_at)
            total_added += added
        except Exception as exc:
            errors.append(f"{feed['title']}: {exc}")

    return {
        "added_articles": total_added,
        "errors": errors,
        "fetched_at": fetched_at,
    }


# ==============================================================================
# Misskey MiAuth & API クライアント
# ==============================================================================
def normalize_misskey_host(raw_host: str) -> str:
    cleaned = raw_host.strip().lower()
    cleaned = re.sub(r"^https?://", "", cleaned)
    cleaned = cleaned.split("/", 1)[0].strip()
    if not cleaned or not re.match(r"^[a-z0-9.-]+(:\d+)?$", cleaned):
        raise ValueError("有効なMisskeyインスタンスのホスト名を入力してください。")
    return cleaned


def normalize_callback_url(raw_callback: str, session_id: str) -> str:
    candidate = raw_callback.strip()
    if candidate:
        parsed = urlparse(candidate)
        if parsed.scheme in ("http", "https") and parsed.netloc:
            sep = "&" if parsed.query else "?"
            return f"{candidate}{sep}session={quote(session_id)}"
    return f"{BASE_URL}/?session={quote(session_id)}"


async def verify_miauth_session(host: str, session_id: str) -> Dict[str, Any]:
    """POST https://{host}/api/miauth/{session}/check を呼び出して認証結果を検証する。"""
    url = f"https://{host}/api/miauth/{quote(session_id)}/check"
    async with httpx.AsyncClient(timeout=HTTP_TIMEOUT_SECONDS) as client:
        resp = await client.post(url, json={})
        resp.raise_for_status()
        data = resp.json()

    if not isinstance(data, dict) or not data.get("ok") or not data.get("user") or not data.get("token"):
        raise ValueError("MiAuthの認証が完了していないか、拒否されました。")

    user_obj = data["user"]
    username = user_obj.get("username") or "user"
    display_name = user_obj.get("name") or username
    avatar_url = (
        user_obj.get("avatarUrl")
        or f"https://placehold.co/80x80/86b300/ffffff?text={quote(username[0].upper())}"
    )

    return db.upsert_user(
        misskey_user_id=str(user_obj.get("id", username)),
        username=str(username),
        display_name=str(display_name),
        host=host,
        avatar_url=str(avatar_url),
        access_token=str(data["token"]),
        is_demo=False,
    )


async def create_misskey_note(user: Dict[str, Any], text: str) -> Dict[str, Any]:
    """Misskey API `/api/notes/create` を使ってノートを投稿する。"""
    if user.get("is_demo"):
        return {"ok": True, "demo": True, "createdNote": {"text": text}}

    url = f"https://{user['host']}/api/notes/create"
    payload = {
        "i": user["access_token"],
        "text": text,
    }
    async with httpx.AsyncClient(timeout=HTTP_TIMEOUT_SECONDS) as client:
        resp = await client.post(url, json=payload)
        resp.raise_for_status()
        return resp.json()


def build_user_snapshot(user_key: str) -> Dict[str, Any]:
    """ユーザー情報・購読フィード・記事一覧のスナップショットを生成する。"""
    user = db.get_user(user_key)
    if not user:
        raise HTTPException(status_code=404, detail="ユーザーが見つかりません。")

    safe_user = {k: v for k, v in user.items() if k != "access_token"}
    feeds = db.get_feeds(user_key)
    articles = db.get_articles(user_key)
    return {
        "user": safe_user,
        "feeds": feeds,
        "articles": articles,
        "synced_at": safe_user.get("last_synced_at"),
    }


# ==============================================================================
# FastAPI アプリケーション・エンドポイント定義
# ==============================================================================
app = FastAPI(title="MiRSS Python API", version="1.1.0")

app.add_middleware(
    CORSMiddleware,
    allow_origins=CORS_ORIGINS,
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)


def _extract_request_country_code(request: Request) -> str:
    """リバースプロキシやCDNが付与する国コードヘッダーから国コードを抽出する。"""
    for header_name in COUNTRY_CODE_HEADERS:
        raw_val = request.headers.get(header_name, "").strip().upper()
        if raw_val:
            return raw_val
    return ""


@app.middleware("http")
async def block_eu_and_uk_access(request: Request, call_next):
    """EU諸国およびイギリス（GDPR / UK GDPR適用地域）からのアクセスを拒否する。"""
    country_code = _extract_request_country_code(request)
    if country_code in BLOCKED_COUNTRY_CODES:
        return JSONResponse(
            status_code=451,
            content={
                "error": "Unavailable For Legal Reasons",
                "detail": "Access from EU member states and the United Kingdom (GDPR / UK GDPR) is unavailable for legal reasons.",
                "country": country_code,
            },
        )
    return await call_next(request)


@app.get("/health")
async def health_check() -> Dict[str, Any]:
    return {
        "status": "ok",
        "db": DB_PATH,
    }


@app.post("/api/miauth/start")
async def miauth_start(req: MiAuthStartRequest) -> JSONResponse:
    """MiAuth セッションを発行し、Misskey 認可画面URLを返す。"""
    try:
        host = normalize_misskey_host(req.host)
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc

    configured_api_key = req.api_key.strip() or MIAUTH_API_KEY

    session_id = str(uuid.uuid4())
    db.create_miauth_session(session_id=session_id, host=host)

    callback_url = quote(normalize_callback_url(req.callback_url, session_id), safe="")
    app_name = quote("MiRSS (RSS Reader)", safe="")
    permissions = quote("read:account,write:notes", safe="")
    auth_url = (
        f"https://{host}/miauth/{session_id}"
        f"?name={app_name}&callback={callback_url}&permission={permissions}"
    )

    return JSONResponse(
        {
            "session_id": session_id,
            "host": host,
            "auth_url": auth_url,
            "has_api_key": bool(configured_api_key),
        }
    )


@app.post("/api/miauth/callback")
async def miauth_callback(req: MiAuthCallbackRequest) -> JSONResponse:
    """MiAuth コールバック後のセッションを検証し、ユーザーを登録・ログインさせる。"""
    session_row = db.get_miauth_session(req.session_id)
    if not session_row:
        raise HTTPException(status_code=404, detail="該当するMiAuthセッションが見つかりません。")

    host = session_row["host"]
    try:
        user = await verify_miauth_session(host=host, session_id=req.session_id)
        db.complete_miauth_session(session_id=req.session_id, user_key=user["user_key"])
        safe_user = {k: v for k, v in user.items() if k != "access_token"}
        return JSONResponse({"ok": True, "user": safe_user})
    except httpx.HTTPError as exc:
        raise HTTPException(status_code=502, detail=f"Misskeyインスタンスとの通信に失敗しました: {exc}") from exc
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc


@app.post("/api/auth/demo")
async def auth_demo(req: DemoLoginRequest) -> JSONResponse:
    """デモアカウントによるログイン／初期データ作成。"""
    try:
        host = normalize_misskey_host(req.host)
    except ValueError:
        host = "misskey.io"

    user = db.upsert_user(
        misskey_user_id="demo_py_001",
        username="misskey_cat",
        display_name="みすきーにゃんこ (Demo)",
        host=host,
        avatar_url="https://placehold.co/80x80/86b300/ffffff?text=Cat",
        access_token="demo_token_py",
        is_demo=True,
    )
    safe_user = {k: v for k, v in user.items() if k != "access_token"}
    return JSONResponse({"ok": True, "user": safe_user})


@app.get("/api/state")
async def get_state(user_key: str = Query(..., min_length=1)) -> JSONResponse:
    """ログイン中ユーザーのプロフィール・購読フィード・記事一覧を取得する。"""
    return JSONResponse(build_user_snapshot(user_key))


@app.get("/api/sync")
async def get_account_sync(user_key: str = Query(..., min_length=1)) -> JSONResponse:
    """アカウントに紐づく最新状態（プロフィール・購読フィード・記事状態・同期時刻）を取得する。"""
    db.mark_user_synced(user_key)
    snapshot = build_user_snapshot(user_key)
    return JSONResponse({"ok": True, **snapshot})


@app.post("/api/sync")
async def post_account_sync(req: AccountSyncRequest) -> JSONResponse:
    """クライアント側の記事状態変更・一括既読・フィード再取得をアカウント単位で同期する。"""
    if not db.get_user(req.user_key):
        raise HTTPException(status_code=404, detail="ユーザーが見つかりません。")

    for patch in req.article_patches:
        db.update_article_flags(
            req.user_key,
            patch.article_id,
            is_read=patch.is_read,
            is_starred=patch.is_starred,
        )

    if req.mark_all_read_filter:
        db.mark_all_as_read(req.user_key, filter_type=req.mark_all_read_filter)

    refresh_result: Optional[Dict[str, Any]] = None
    if req.refresh_feeds:
        refresh_result = await refresh_user_feeds(req.user_key)

    db.mark_user_synced(req.user_key)
    snapshot = build_user_snapshot(req.user_key)
    return JSONResponse({"ok": True, "refresh": refresh_result, **snapshot})


@app.post("/api/feeds")
async def create_feed(req: FeedCreateRequest) -> JSONResponse:
    """RSS/Atom フィードを取得・検証し、DBへ追加する。"""
    user = db.get_user(req.user_key)
    if not user:
        raise HTTPException(status_code=404, detail="ユーザーが見つかりません。")

    try:
        parsed = await fetch_and_parse_feed(req.url.strip())
        feed = db.add_feed(user_key=req.user_key, title=parsed["title"], url=req.url.strip())
        added_count = db.upsert_articles(
            user_key=req.user_key,
            feed_id=feed["id"],
            parsed_items=parsed["items"],
        )
        db.mark_user_synced(req.user_key)
        return JSONResponse({"ok": True, "feed": feed, "added_articles": added_count})
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc)) from exc
    except httpx.HTTPError as exc:
        raise HTTPException(status_code=502, detail=f"フィードURLへの接続に失敗しました: {exc}") from exc


@app.post("/api/feeds/refresh")
async def refresh_feeds(payload: Dict[str, str]) -> JSONResponse:
    """登録済みすべてのフィードを再取得する。"""
    user_key = payload.get("user_key", "")
    user = db.get_user(user_key)
    if not user:
        raise HTTPException(status_code=404, detail="ユーザーが見つかりません。")

    result = await refresh_user_feeds(user_key)
    db.mark_user_synced(user_key)
    return JSONResponse(
        {
            "ok": True,
            "added_articles": result["added_articles"],
            "errors": result["errors"],
            "synced_at": result["fetched_at"],
        }
    )


@app.delete("/api/feeds/{feed_id}")
async def remove_feed(feed_id: str, user_key: str = Query(..., min_length=1)) -> JSONResponse:
    deleted = db.delete_feed(user_key=user_key, feed_id=feed_id)
    if not deleted:
        raise HTTPException(status_code=404, detail="フィードが見つかりません。")
    db.mark_user_synced(user_key)
    return JSONResponse({"ok": True})


@app.patch("/api/articles/state")
async def patch_article_state(req: ArticleStateRequest) -> JSONResponse:
    article = db.update_article_flags(
        user_key=req.user_key,
        article_id=req.article_id,
        is_read=req.is_read,
        is_starred=req.is_starred,
    )
    if not article:
        raise HTTPException(status_code=404, detail="記事が見つかりません。")
    synced_at = db.mark_user_synced(req.user_key)
    return JSONResponse({"ok": True, "article": article, "synced_at": synced_at})


@app.post("/api/articles/mark-all-read")
async def mark_all_read_endpoint(req: MarkAllReadRequest) -> JSONResponse:
    updated = db.mark_all_as_read(user_key=req.user_key, filter_type=req.filter_type)
    synced_at = db.mark_user_synced(req.user_key)
    return JSONResponse({"ok": True, "updated_count": updated, "synced_at": synced_at})


@app.post("/api/misskey/note")
async def share_article_note(req: ShareNoteRequest) -> JSONResponse:
    """対象記事の情報とコメントを Misskey にノート投稿する。"""
    user = db.get_user(req.user_key)
    if not user:
        raise HTTPException(status_code=404, detail="ユーザーが見つかりません。")

    article = db.get_article(req.user_key, req.article_id)
    if not article:
        raise HTTPException(status_code=404, detail="記事が見つかりません。")

    parts = []
    if req.comment.strip():
        parts.append(req.comment.strip())
    parts.append(article["title"])
    if article["link"]:
        parts.append(article["link"])
    note_text = "\n\n".join(parts)

    try:
        result = await create_misskey_note(user=user, text=note_text)
        return JSONResponse({"ok": True, "demo": bool(user.get("is_demo")), "result": result})
    except httpx.HTTPError as exc:
        raise HTTPException(status_code=502, detail=f"Misskey APIへの投稿に失敗しました: {exc}") from exc


if __name__ == "__main__":
    print(f"MiRSS Python API starting on {BASE_URL} (DB: {DB_PATH})")
    uvicorn.run(app, host=APP_HOST, port=APP_PORT)
