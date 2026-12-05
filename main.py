import sys




if __name__ == "__main__" and sys.platform == "win32":
    try:
        import truststore
    except ImportError as exc:
        raise SystemExit(
            'Для запуску встановіть truststore в оточення Python бота: python -m pip install truststore'
        ) from exc
    truststore.inject_into_ssl()

import discord
import os
import psutil
import asyncio
import time
import re
import aiohttp
import json
import html
import shutil
import glob
import subprocess
from discord import app_commands
from discord.ext import commands, tasks
from discord.ui import View, Button
from dotenv import load_dotenv
from PIL import Image
from db_commands import save_user_stat as _save_user_stat, SAVE_INTERVAL_MINUTES

from collections import Counter
from contextlib import ExitStack, suppress
from contextvars import ContextVar
from functools import wraps
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode
import hashlib
import logging
from logging.handlers import RotatingFileHandler
import math
import shlex
import signal
import stat
import threading
import tempfile
import uuid
import weakref



track_cache_lock = asyncio.Lock()


print(f"УВАГА! Бот працює на Python версії: {sys.version}")

load_dotenv("2token.env")


if os.name == 'nt':
    try:
        p = psutil.Process(os.getpid())
        p.nice(psutil.HIGH_PRIORITY_CLASS)
    except Exception as e:
        print(f"Не вдалося встановити пріоритет: {e}")

DB_FILE = "users_db.json"

intents = discord.Intents.default()
intents.messages = True
intents.guilds = True
intents.message_content = True
intents.voice_states = True
intents.members = True

# =================================================================

# =================================================================
log = logging.getLogger("avilonmusic")
QUEUE_LIMIT = 10
MAX_PENDING_LINKS = 30
MAX_REQUESTS = 16
MAX_MEDIA_PROCESSES = 2
MAX_CACHE_TOTAL_MB = 512
MAX_CACHE_ENTRIES = 1000
YOUTUBE_ACCESS_FILTER = 'availability~="^(public|unlisted)$"'
MAX_COVER_BYTES = 8 * 1024 * 1024
MAX_COVER_PIXELS = 16_000_000
EXTRACT_TIMEOUT = 90
DOWNLOAD_TIMEOUT = 180
STREAM_REFRESH_SECONDS = 180

YOUTUBE_LOCAL_SECONDS = 600
MAX_AUDIO_ATTACHMENTS = 5
VOICE_RECOVERY_SECONDS = 300
VOICE_RECOVERY_GRACE = 6
_recoveries = {}
_panel_tasks = {}
_music_context = {}
_youtube_local_until = 0.0

# =================================================================

# =================================================================
VOTE_SKIP_TIMEOUT_SECONDS = 60
VOTE_SKIP_MIN_LISTENERS = 3
VOTE_SKIP_PERCENT = 60
# =================================================================


ENABLE_TRACK_CACHE = True
MAX_CACHE_FILE_SIZE_MB = 10
TRACK_CACHE_DIR = "track_cache_audio"
TRACK_CACHE_FILE = "track_cache.json"


TEMP_COVER_DIR = "temp_covers"
TEMP_AUDIO_DIR = "temp_audio"

for folder in [TEMP_COVER_DIR, TEMP_AUDIO_DIR, TRACK_CACHE_DIR]:
    if not os.path.exists(folder):
        os.makedirs(folder)



ENABLE_AUTO_PLAY_CHANNEL = True
AUTO_PLAY_CHANNEL_ID = 876830662718554163
MAX_VIDEO_DURATION_HOURS = 2
link_processing_queue = asyncio.Queue(maxsize=MAX_PENDING_LINKS)
last_queue_warning_time = {}
# ------------------------------------------


DISCONNECT_TIMEOUT_MINUTES = 30
DEFAULT_VOLUME = 0.09
TRIM_END_SILENCE = False
SILENCE_DURATION = "1.5"
SILENCE_THRESHOLD = "-45dB"
MIN_AUDIO_DURATION_SECONDS = 10
MAX_AUDIO_FILE_SIZE_MB = 50
# ------------------------------------------

queues = {}
active_players = {}
active_tracks = {}
disconnect_timers = {}
alone_timers = {}


af_filters = []
if DEFAULT_VOLUME != 1.0:
    af_filters.append(f"volume={DEFAULT_VOLUME}")

if TRIM_END_SILENCE:

    af_filters.append(f"silenceremove=stop_periods=-1:stop_duration={SILENCE_DURATION}:stop_threshold={SILENCE_THRESHOLD}")


filter_string = f'-filter:a "{",".join(af_filters)}"' if af_filters else ""

FFMPEG_OPTIONS = {
    "before_options": "-nostdin -rw_timeout 15000000 -reconnect 1 -reconnect_streamed 1 -reconnect_delay_max 5",
    "options": f"-vn -b:a 192k {filter_string}".strip()
}



ffmpeg_executable = shutil.which("ffmpeg") or "ffmpeg"



yt_dlp_opts = {}


COLOR_SPOTIFY = 0x1DB954
COLOR_YTMUSIC = 0xe84c52
COLOR_YOUTUBE = 0xFF0000
COLOR_SOUNDCLOUD = 0xFF5500
COLOR_ERROR = 0xFF0000
COLOR_WARNING = 0xF1C40F
COLOR_ATTACHMENT = 0x808080

STATIC_COVER_PATH = "assets/attach_file.png"


EMOJI_YOUTUBE_ID = 1510098627866001428
EMOJI_YTMUSIC_ID = 1510098381853294683
EMOJI_SPOTIFY_ID = 1510098102458257528
EMOJI_SOUNDCLOUD_ID = 1508924492750262383
EMOJI_ATTACHMENT_ID = 1565160977370972160

# =================================================================

# =================================================================
_background_tasks = set()
_processes = set()
_request_tasks = set()
_play_tasks = {}
_player_views = {}
_skip_votes = {}
_sessions = {}
_locks = weakref.WeakValueDictionary()
_request_session = ContextVar("request_session", default=None)
_media_slots = asyncio.Semaphore(MAX_MEDIA_PROCESSES)
_cache_slots = asyncio.Semaphore(1)
_cover_slots = asyncio.Semaphore(2)
_pending_by_guild = Counter()
_cache_jobs = set()
_busy_paths = set()
_http_session = None
_closing = False


class MediaConsoleFilter(logging.Filter):
    def filter(self, record):
        if getattr(record, 'media_detail', False):
            return False

        return not (record.name == 'discord.player' and record.levelno < logging.WARNING
                    and record.getMessage().startswith('ffmpeg process '))


class SafeLogFormatter(logging.Formatter):
    def format(self, record):
        return re.sub(r'https?://[^\s]+', '[URL]', super().format(record))


def configure_logging():
    root = logging.getLogger()
    root.setLevel(logging.INFO)
    formatter = SafeLogFormatter('%(asctime)s %(levelname)s %(name)s: %(message)s')
    console = logging.StreamHandler()
    console.addFilter(MediaConsoleFilter())
    console.setFormatter(formatter)
    root.addHandler(console)
    try:
        os.makedirs('logs', exist_ok=True)

        detail = RotatingFileHandler('logs/avilonmusic.log', maxBytes=2*1024*1024,
                                     backupCount=3, encoding='utf-8')
        detail.setFormatter(formatter)
        root.addHandler(detail)
    except OSError as error:
        console.removeFilter(console.filters[0])
        log.warning('Не вдалося відкрити журнал: %s', error)
4

PLAYER_EMOJIS = {
    'play': (1565160567080095825, '▶️'),
    'pause': (1565160699033026681, '⏸️'),
    'stop': (1565160776572993626, '⛔'),
    'skip': (1565160906424451123, '⏭️'),
    'repeat': (1565160977370972160, '🔁'),
    'queue': (1565161055645081670, '📜'),
    'vote_skip': (1565183259912966205, '🗳️'),
    'vote_yes': (1105126033562275966, '✅'),
    'status': (1502459800305402007, '🎵'),
}


def player_emoji(name, guild_id, *, fallback=False):
    emoji_id, default = PLAYER_EMOJIS[name]
    emoji = bot.get_emoji(emoji_id)
    if fallback or emoji is None or not emoji.is_usable():
        return default
    guild = bot.get_guild(guild_id)
    if guild and emoji.guild.id != guild_id:
        if not guild.me or not guild.me.guild_permissions.external_emojis:
            return default
    return emoji


def player_heading(guild_id, paused=False, *, fallback=False):

    fallback = fallback or getattr(_player_views.get(guild_id), 'force_fallback', False)
    if paused:
        return f"## {player_emoji('pause', guild_id, fallback=fallback)} НА ПАУЗІ"
    icon = player_emoji('status', guild_id, fallback=fallback)
    return f"## {icon} Зараз грає {icon}"


def set_player_heading(embed, guild_id, paused=False, *, fallback=False):
    body = embed.description or ''
    if body.startswith('## '):
        body = body.partition('\n')[2].lstrip('\n')
    embed.title = None
    embed.description = player_heading(guild_id, paused, fallback=fallback) + '\n\n' + body


async def player_api(callback, **kwargs):
    """Повторне надсилання з Unicode, якщо емодзі видалено під час запиту."""
    view = kwargs.get('view')

    original = kwargs.get('file')
    original_attachments = kwargs.get('attachments', [])
    files = [original] if original else []
    files += [a for a in original_attachments if isinstance(a, discord.File)]
    paths = [(f, getattr(f.fp, 'name', None), f.filename) for f in files]
    try:
        return await callback(**kwargs)
    except discord.HTTPException as error:
        if (not isinstance(view, PlayerView) or view.force_fallback
                or error.status != 400 or 'emoji' not in str(error).lower()):
            raise
        view.force_fallback = True
        view.refresh_emojis()
        embed = kwargs.get('embed')
        if embed:
            set_player_heading(embed, view.guild_id, view.paused, fallback=True)
        reopened = {}
        try:
            for f, path, name in paths:
                if not isinstance(path, str) or not os.path.isfile(path):
                    raise error
                reopened[id(f)] = discord.File(path, filename=name)
            if original:
                kwargs['file'] = reopened[id(original)]
            if 'attachments' in kwargs:
                kwargs['attachments'] = [reopened.get(id(a), a) for a in original_attachments]
            return await callback(**kwargs)
        finally:
            for f in reopened.values():
                f.close()


def attachment_display_name(attachment):


    title = getattr(attachment, 'title', None)
    return title if isinstance(title, str) and title.strip() else attachment.filename


def audio_attachments(message):
    """Зберігає порядок вкладень і залишає одну копію файла під час пересилання чи відповіді."""
    attachments = list(getattr(message, 'attachments', []))
    for snapshot in getattr(message, 'message_snapshots', []):
        attachments.extend(getattr(snapshot, 'attachments', []))
    valid = lambda a: a.filename.lower().rsplit('.', 1)[-1] in ('wav', 'mp3', 'flac', 'm4a')

    if not any(valid(a) for a in attachments):
        resolved = getattr(getattr(message, 'reference', None), 'resolved', None)
        if isinstance(resolved, discord.Message):
            attachments.extend(resolved.attachments)
    seen, result = set(), []
    for att in attachments:
        if valid(att) and att.id not in seen:
            seen.add(att.id)
            result.append(att)
    return result


async def save_user_stat(guild_id, user_id):
    try:
        async with asyncio.timeout(10):
            await _save_user_stat(guild_id, user_id)
    except Exception:
        log.exception('Помилка збереження статистики')


def guild_lock(guild_id, kind="request"):
    key = (guild_id, kind)
    lock = _locks.get(key)
    if lock is None:
        lock = asyncio.Lock()
        _locks[key] = lock
    return lock


def spawn(coro, *, name=None):
    """Фонові завдання мають власника й журнал результатів."""
    if _closing:
        coro.close()
        return None
    task = asyncio.create_task(coro, name=name)
    _background_tasks.add(task)
    def done(finished):
        _background_tasks.discard(finished)
        if not finished.cancelled():
            error = finished.exception()
            if error:
                log.error("Фонове завдання %s: %s", finished.get_name(), error)
    task.add_done_callback(done)
    return task


def cancel_timer(mapping, guild_id):
    task = mapping.pop(guild_id, None)
    if task and task is not asyncio.current_task() and not task.done():
        task.cancel()


def platform_of(query):
    """Перевіряє ім’я вузла URL."""
    try:
        parsed = urlsplit(query.strip().strip("<>"))
        host = (parsed.hostname or "").lower().rstrip(".")
        if (parsed.scheme not in ("http", "https") or parsed.username
                or parsed.password or parsed.port not in (None, 80, 443)):
            return None
    except ValueError:
        return None
    if host in {"youtube.com", "www.youtube.com", "m.youtube.com", "music.youtube.com", "youtu.be", "www.youtu.be"}:
        return "ytm" if host == "music.youtube.com" else "yt"
    if host in {"open.spotify.com", "spotify.link", "www.spotify.link"}:
        return "sp"
    if host in {"soundcloud.com", "www.soundcloud.com", "m.soundcloud.com", "on.soundcloud.com"}:
        return "sc"
    return None


def normalize_query(query):
    query = query.strip().strip("<>")
    platform = platform_of(query)
    if not platform:
        raise ValueError("Дозволено лише посилання на Spotify, SoundCloud, YouTube та YouTube Music")
    parsed = urlsplit(query)
    params = [(k, v) for k, v in parse_qsl(parsed.query, keep_blank_values=True)
              if k != "list" and not (k == "si" and platform != "sc")]
    return urlunsplit((parsed.scheme, parsed.netloc, parsed.path, urlencode(params), ""))


def duration_of(info):
    try:
        value = float(info.get("duration") or 0)
        return int(value) if math.isfinite(value) and value > 0 else 0
    except (TypeError, ValueError, OverflowError):
        return 0


def first_entry(info):
    if not isinstance(info, dict):
        raise ValueError("Requested format is not available")
    if "entries" in info:
        info = next((entry for entry in info["entries"] or [] if entry), None)
    if not info or not info.get("url"):
        raise ValueError("Requested format is not available")
    return info


def guard_request(func):
    """Обмежує очікування, обробляє запити сервера послідовно й враховує зупинку."""
    @wraps(func)
    async def wrapped(source, *args, **kwargs):
        guild = source.guild
        if not guild or _closing:
            return
        interaction = isinstance(source, discord.Interaction)
        if len(_request_tasks) >= MAX_REQUESTS:
            embed = create_error_embed("Дочекайтеся завершення попередньої дії.")
            if interaction:
                await send_reply(source, embed=embed, ephemeral=True)
            else:
                await source.channel.send(embed=embed, delete_after=10)
            return

        if interaction:
            query = (args[0] if args else kwargs.get('query', '')).strip().strip('<>')
            error = validate_link(query)
            if error:
                return await send_reply(source, embed=create_error_embed(error), ephemeral=True)
            if not getattr(source.user, 'voice', None):
                return await send_reply(source, embed=create_error_embed("Для виконання команди приєднайтеся до голосового каналу"), ephemeral=True)

        if interaction and not source.response.is_done():
            try:

                async with asyncio.timeout(2.5):
                    await source.response.defer(thinking=True)
            except (aiohttp.ClientConnectionError, OSError, TimeoutError, discord.HTTPException) as error:
                log.warning('Не вдалося підтвердити /play у Discord: %s', error)
                return
        task = asyncio.current_task()
        _request_tasks.add(task)
        session = _sessions.setdefault(guild.id, object())
        token = _request_session.set(session)
        lock = guild_lock(guild.id)
        try:
            async with asyncio.timeout(240):
                async with lock:
                    if _sessions.get(guild.id) is not session:
                        return
                    return await func(source, *args, **kwargs)
        except TimeoutError:
            log.warning("Перевищено час обробки запиту сервера %s", guild.id)
            embed = create_error_embed("YouTube або Spotify не відповіли вчасно. Надішліть посилання ще раз.")
            if interaction:
                await send_reply(source, embed=embed, ephemeral=True)
            else:
                await source.channel.send(embed=embed, delete_after=10)
        finally:
            _request_tasks.discard(task)
            _request_session.reset(token)
            if (not queues.get(guild.id) and guild.id not in active_tracks
                    and not guild.voice_client and not _pending_by_guild.get(guild.id)):
                if _sessions.get(guild.id) is session:
                    _sessions.pop(guild.id, None)
    return wrapped


def request_is_current(guild_id):
    return not _closing and _sessions.get(guild_id) is _request_session.get()


def validate_link(query):
    if not query.startswith(('http://', 'https://')):
        return "Дозволено лише прямі посилання на треки"
    platform = platform_of(query)
    if not platform:
        return "Дозволено лише посилання на Spotify, SoundCloud, YouTube та YouTube Music"
    path = urlsplit(query).path
    if platform == 'sp' and any(x in path for x in ('/playlist/', '/album/', '/show/', '/episode/', '/user/', '/artist/')):
        return "Для Spotify дозволено лише посилання на окремі треки"
    if platform in ('yt', 'ytm'):
        if path == '/playlist':
            return "Для YouTube та YouTube Music дозволено лише посилання на окремі треки"
        if '/shorts/' in path:
            return "YouTube Shorts не підтримуються"
    if platform == 'sc' and '/sets/' in path:
        return "Для SoundCloud дозволено лише посилання на окремі треки"
    return None


def claim_track(guild_id, vc, track):
    """Між перевіркою ліміту та резервуванням позиції немає await."""
    if not request_is_current(guild_id) or not vc.is_connected():
        return None
    queue = queues.setdefault(guild_id, [])
    busy = vc.is_playing() or vc.is_paused() or guild_id in active_tracks
    if busy:
        if len(queue) >= QUEUE_LIMIT:
            raise ValueError(f"Черга заповнена. Максимум {QUEUE_LIMIT} треків")
        queue.append(track)
    else:
        active_tracks[guild_id] = track
    return busy


async def safe_delete(message):
    if message:
        with suppress(discord.HTTPException):
            await message.delete()


def retire_view(guild_id):
    vote = _skip_votes.get(guild_id)
    if vote:
        vote.close_vote()
    view = _player_views.pop(guild_id, None)
    if view:

        View.stop(view)


def path_key(path):
    return str(Path(path).resolve()) if path else ""


def owned_path(path, folder):
    if not path:
        return False
    try:
        candidate = Path(path)
        return not candidate.is_symlink() and candidate.resolve().parent == Path(folder).resolve()
    except (OSError, ValueError):
        return False


def protected_paths():
    result = set(_busy_paths)
    tracks = list(active_tracks.values()) + [t for q in queues.values() for t in q]
    for track in tracks:
        for key in ("url", "cover_path"):
            path = track.get(key)
            if path and not str(path).startswith(("http://", "https://")):
                result.add(path_key(path))
    return result


async def release_track_files(track):

    await asyncio.sleep(1)
    keep = protected_paths()
    for key, folder in (("url", TEMP_AUDIO_DIR), ("cover_path", TEMP_COVER_DIR)):
        path = track.get(key)
        if owned_path(path, folder) and path_key(path) not in keep:
            with suppress(OSError):
                Path(path).unlink()


async def http_session():
    global _http_session
    if _http_session is None or _http_session.closed:
        _http_session = aiohttp.ClientSession(
            timeout=aiohttp.ClientTimeout(total=25, connect=10),
            connector=aiohttp.TCPConnector(limit=16, limit_per_host=4),
            headers={"User-Agent": "Mozilla/5.0"},
        )
    return _http_session


async def read_limited(response, limit):
    response.raise_for_status()
    if response.content_length and response.content_length > limit:
        raise ValueError("Відповідь сервера перевищує допустимий розмір")
    data = bytearray()
    async for chunk in response.content.iter_chunked(64 * 1024):
        data.extend(chunk)
        if len(data) > limit:
            raise ValueError("Відповідь сервера перевищує допустимий розмір")
    return bytes(data)


async def download_attachment(url, path):
    """Завантажує блоками по 64 КБ, щоб не тримати весь файл у RAM."""
    session = await http_session()
    limit = MAX_AUDIO_FILE_SIZE_MB * 1024 * 1024
    async with session.get(url) as response:
        response.raise_for_status()
        if response.content_length and response.content_length > limit:
            raise ValueError(f"Файл завеликий! Максимальний розмір: {MAX_AUDIO_FILE_SIZE_MB} МБ")
        total = 0
        with open(path, 'wb') as out:
            async for chunk in response.content.iter_chunked(64 * 1024):
                total += len(chunk)
                if total > limit:
                    raise ValueError(f"Файл завеликий! Максимальний розмір: {MAX_AUDIO_FILE_SIZE_MB} МБ")
                writer = asyncio.create_task(asyncio.to_thread(out.write, chunk))
                try:
                    await asyncio.shield(writer)
                except asyncio.CancelledError:
                    await writer
                    raise


async def bounded_pipe(stream, limit, tail=False):
    data = bytearray()
    while chunk := await stream.read(64 * 1024):
        data.extend(chunk)
        if len(data) > limit:
            if tail:
                del data[:-limit]
            else:
                raise ValueError("Вивід медіапроцесу перевищує ліміт")
    return bytes(data)


async def kill_process_tree(proc):
    if os.name == "nt":

        with suppress(psutil.Error):
            parent = psutil.Process(proc.pid)
            for child in parent.children(recursive=True):
                with suppress(psutil.Error):
                    child.kill()
            parent.kill()
    else:
        with suppress(ProcessLookupError):
            os.killpg(proc.pid, signal.SIGKILL)
    if proc.returncode is None:
        with suppress(ProcessLookupError):
            proc.kill()
    with suppress(ProcessLookupError):
        await proc.wait()


async def run_process(args, *, timeout, limit=16 * 1024 * 1024):
    """Скасування або тайм-аут завершують процес та його дочірні процеси."""
    kwargs = {"start_new_session": True} if os.name != "nt" else {"creationflags": subprocess.CREATE_NO_WINDOW}
    proc = await asyncio.create_subprocess_exec(
        *args, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE, **kwargs)
    _processes.add(proc)
    readers = [asyncio.create_task(bounded_pipe(proc.stdout, limit)),
               asyncio.create_task(bounded_pipe(proc.stderr, 64 * 1024, tail=True))]
    try:
        async with asyncio.timeout(timeout):
            out, err = await asyncio.gather(*readers)
            await proc.wait()
        partial_search = False
        if '--dump-single-json' in args and args[-1].startswith('ytsearch'):
            with suppress(ValueError, TypeError, AttributeError):
                data = json.loads(out)
                partial_search = any(isinstance(e, dict) and e.get('url')
                                     for e in data.get('entries', []))
        if proc.returncode == 101 and '--break-match-filters' in args:
            raise RestrictedSourceError()
        if proc.returncode and not partial_search:
            raise RuntimeError(err.decode("utf-8", "replace")[-3000:] or f"Медіапроцес завершився з кодом {proc.returncode}")
        if (not partial_search and '--dump-single-json' in args
                and args[-1].startswith('ytsearch') and b'ERROR:' in err):
            raise RuntimeError(err.decode('utf-8', 'replace')[-3000:])
        if err:
            log.info("Медіапроцес (діагностика): %s", "\n".join(dict.fromkeys(err.decode("utf-8", "replace").splitlines()))[-3000:], extra={'media_detail': True})
            log.info('Медіапроцес завершився з попередженнями, результат придатний')
        return out
    finally:

        await kill_process_tree(proc)
        for reader in readers:
            if not reader.done():
                reader.cancel()
        await asyncio.gather(*readers, return_exceptions=True)
        _processes.discard(proc)


def ytdlp_command(*, use_cookies=False):
    args = [sys.executable, "-m", "yt_dlp", "--ignore-config", "--no-playlist",
            "--no-progress", "--no-colors", "--socket-timeout", "15",
            "--retries", "2", "--extractor-retries", "2", "--fragment-retries", "2",
            "--concurrent-fragments", "1", "--format", "bestaudio/best",
            "--playlist-end", "5", "--no-cache-dir"]
    runtime = os.getenv("YTDLP_JS_RUNTIME", "").strip()
    if runtime:
        args += ["--js-runtimes", runtime]
    elif shutil.which("deno"):
        args += ["--js-runtimes", "deno"]
    elif shutil.which("node"):
        args += ["--js-runtimes", "node"]
    cookiefile = os.getenv("YTDLP_COOKIES", "cookies.txt")
    if use_cookies and cookiefile and os.path.isfile(cookiefile):
        args += ["--cookies", cookiefile]
    if ffmpeg_executable:
        args += ["--ffmpeg-location", ffmpeg_executable]
    return args


def terminal_media_error(error):
    """Остання помилка завантажувача має пріоритет над попередженням."""
    text = str(error)
    errors = [line for line in text.splitlines() if line.strip().startswith('ERROR:')]
    return errors[-1] if errors else text


class RestrictedSourceError(RuntimeError):
    def __init__(self):
        super().__init__('YouTube не підтвердив відкритий доступ до цього запису.')


def permanent_media_error(error):
    """Розпізнає остаточну відмову джерела. Мережеві помилки допускають повтор."""
    seen = set()
    while error is not None and id(error) not in seen:
        seen.add(id(error))
        if isinstance(error, MissingAudioFileError):
            return 'Локальний аудіофайл відсутній і його неможливо відновити.'
        if isinstance(error, RestrictedSourceError):
            return str(error)
        text = terminal_media_error(error).lower()
        if any(marker in text for marker in (
            'video unavailable', 'video has been removed', 'private video',
            'this video is not available', 'copyright infringement', 'copyright claim',
            'not available in your country', 'country restriction',
            'unsupported url', 'this track was not found', 'track has been removed',
            'members-only', 'join this channel', 'premium members only',
        )):
            return 'Джерело видалено, закрито або воно недоступне для відтворення.'
        error = error.__cause__ or error.__context__
    return None


async def notify_skipped_track(channel, track, reason):
    with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
        async with asyncio.timeout(5):
            title = discord.utils.escape_markdown(str(track.get('title', 'Трек'))[:150])
            await channel.send(embed=create_warning_embed(f'Пропущено трек **{title}**. {reason}'), delete_after=15)


def needs_youtube_login(error):
    text = terminal_media_error(error).lower().replace('’', "'")
    if any(x in text for x in ('not available in your country', 'country restriction',
                              'getaddrinfo failed', 'failed to resolve', 'timed out',
                              '429', 'requested format is not available', 'private video',
                              'members-only', 'join this channel', 'premium members only',
                              'sign in to confirm your age')):
        return False
    return any(x in text for x in ("confirm you're not a bot", 'confirm you are not a bot'))


async def run_ytdlp(extra, *, timeout, limit=16 * 1024 * 1024):



    async with asyncio.timeout(timeout):
        try:
            return await run_process(ytdlp_command() + extra, timeout=timeout, limit=limit)
        except RuntimeError as error:
            target = str(extra[-1]) if extra else ''
            youtube = target.startswith('ytsearch') or platform_of(target) in ('yt', 'ytm')
            cookies = os.getenv('YTDLP_COOKIES', 'cookies.txt')
            if not (youtube and needs_youtube_login(error) and cookies and os.path.isfile(cookies)):
                raise
            log.info('YouTube вимагає входу: ще одна спроба з cookies')
        with tempfile.TemporaryDirectory(prefix='avilon-ydl-') as temp_dir:
            args = ytdlp_command(use_cookies=True)
            if '--cookies' not in args:
                raise RuntimeError('YouTube: sign in to access this content')
            index = args.index('--cookies') + 1
            copy_path = os.path.join(temp_dir, 'cookies.txt')
            shutil.copyfile(args[index], copy_path)
            if os.name != 'nt': os.chmod(copy_path, 0o600)
            args[index] = copy_path
            # yt-dlp застосовує цю перевірку окремо від фільтра тривалості й розміру.
            # Зі спільного облікового запису можна відтворювати відкриті записи та записи з доступом за посиланням.
            option = '--match-filter' if target.startswith('ytsearch') else '--break-match-filters'
            args += [option, YOUTUBE_ACCESS_FILTER]
            result = await run_process(args + extra, timeout=timeout, limit=limit)
            if '--dump-single-json' in extra:
                info = json.loads(result)
                def accessible(entry):
                    return isinstance(entry, dict) and entry.get('availability') in ('public', 'unlisted')
                if isinstance(info, dict) and 'entries' in info:
                    info['entries'] = [e for e in info['entries'] or [] if accessible(e)]
                    if info['entries']:
                        return json.dumps(info).encode('utf-8')
                elif accessible(info):
                    return result
                raise RestrictedSourceError()
            return result


def compact_info(info):
    """Не зберігає в RAM повні списки форматів і мініатюр з відповідей yt-dlp."""
    if not isinstance(info, dict):
        return None
    keys = ("id", "url", "webpage_url", "title", "duration", "thumbnail", "http_headers", "is_live", "live_status")
    result = {key: info[key] for key in keys if key in info}
    if result.get('title'): result['title'] = str(result['title'])[:500]
    if "entries" in info:
        result["entries"] = [compact_info(entry) for entry in (info["entries"] or [])[:5] if entry]
    return result


def schedule_cache(query, source_url, track, duration):

    if not ENABLE_TRACK_CACHE or query in track_cache or query in _cache_jobs or len(_cache_jobs) >= 2:
        return
    _cache_jobs.add(query)
    metadata = cache_metadata(track)
    async def job():
        try:
            async with _cache_slots:
                await download_and_cache_background(query, source_url, metadata, duration)
        finally:
            _cache_jobs.discard(query)
    task = spawn(job(), name="audio-cache")
    if task is None:
        _cache_jobs.discard(query)
    else:
        task.add_done_callback(lambda _: _cache_jobs.discard(query))


def cache_metadata(track):
    keys = ("url", "source_url", "webpage_url", "title", "duration_str", "raw_thumbnail_url",
            "color", "track_id", "is_local_cover", "is_local_file")
    return {key: track[key] for key in keys if key in track}


def prune_cache():
    """Обмежує дисковий кеш та індекс JSON і захищає активні файли."""
    keep = protected_paths()
    files = {}
    for path in Path(TRACK_CACHE_DIR).glob("*"):
        if path.is_file() and not path.is_symlink():
            with suppress(OSError):
                stat = path.stat()
                files[path_key(path)] = (path, stat.st_size, stat.st_mtime)
    total = sum(item[1] for item in files.values())
    for key, (path, size, modified) in sorted(files.items(), key=lambda item: item[1][2]):
        if key in keep or (active_downloads and path.name.startswith('pending_')):
            continue
        oversized = size > MAX_CACHE_FILE_SIZE_MB * 1024 * 1024
        if oversized or total > MAX_CACHE_TOTAL_MB * 1024 * 1024:
            try:
                path.unlink()
                total -= size
            except OSError:
                continue
    for query, entry in list(track_cache.items()):
        if (not isinstance(entry, dict) or not owned_path(entry.get("local_path"), TRACK_CACHE_DIR)
                or not Path(entry["local_path"]).is_file() or not isinstance(entry.get("data"), dict)):
            track_cache.pop(query, None)
    if len(track_cache) > MAX_CACHE_ENTRIES:
        ordered = sorted(track_cache, key=lambda key: track_cache[key].get("cached_at", 0))
        for key in ordered[:len(track_cache) - MAX_CACHE_ENTRIES]:
            track_cache.pop(key, None)


class MusicBot(commands.Bot):
    async def setup_hook(self):

        failed = []
        for extension in ("commands", "db_commands", "integration"):
            try:
                await self.load_extension(extension)
            except Exception:
                log.exception("Помилка завантаження розширення %s", extension)
                failed.append(extension)
        if failed:

            raise RuntimeError('Розширення не завантажено: ' + ', '.join(failed))
        try:
            await self.tree.sync()
            print("Модулі й слеш-команди завантажено!")
        except Exception as e:
            print(f"Помилка завантаження команд: {e}")
        cleanup_temp_covers.start()
        link_processing_worker.start()
        auto_save_track_cache.start()
        music_connection_watchdog.start()

    async def close(self):
        global _closing, _http_session
        if _closing:
            return
        _closing = True
        music_connection_watchdog.cancel()
        vote_messages = [vote.message for vote in list(_skip_votes.values()) if vote.message]
        for vote in list(_skip_votes.values()):
            vote.close_vote()
        if vote_messages:
            await asyncio.gather(*(delete_vote_message(msg) for msg in vote_messages), return_exceptions=True)
        for loop in (cleanup_temp_covers, link_processing_worker, auto_save_track_cache):
            loop.cancel()
        for gid in set(queues) | set(active_tracks) | set(_sessions):
            cleanup_guild_data(gid)
        for vc in list(self.voice_clients):
            with suppress(Exception):
                await vc.disconnect(force=True)
        current = asyncio.current_task()
        pending = (_background_tasks | _request_tasks) - {current}
        for task in pending:
            task.cancel()
        await asyncio.gather(*pending, return_exceptions=True)
        loop_tasks = [loop.get_task() for loop in (cleanup_temp_covers, link_processing_worker, auto_save_track_cache, music_connection_watchdog)]
        await asyncio.gather(*(t for t in loop_tasks if t and t is not current), return_exceptions=True)
        for proc in list(_processes):
            await kill_process_tree(proc)
        while not link_processing_queue.empty():
            link_processing_queue.get_nowait()
            link_processing_queue.task_done()
        _pending_by_guild.clear()
        if _http_session and not _http_session.closed:
            await _http_session.close()
        await force_save_track_cache()
        await super().close()


bot = MusicBot(command_prefix=".", intents=intents, max_messages=100)

def get_platform_icon(color):
    """Повертає власну іконку або кольорове коло, якщо іконку видалено."""
    if color == COLOR_SPOTIFY:
        emoji = bot.get_emoji(EMOJI_SPOTIFY_ID)
        return str(emoji) if emoji else "🟢"
    elif color == COLOR_YTMUSIC:
        emoji = bot.get_emoji(EMOJI_YTMUSIC_ID)
        return str(emoji) if emoji else "🔴"
    elif color == COLOR_SOUNDCLOUD:
        emoji = bot.get_emoji(EMOJI_SOUNDCLOUD_ID)
        return str(emoji) if emoji else "🟠"
    elif color == COLOR_ATTACHMENT:
        emoji = bot.get_emoji(EMOJI_ATTACHMENT_ID)
        return str(emoji) if emoji and emoji.is_usable() else "🖇️"
    else:
        emoji = bot.get_emoji(EMOJI_YOUTUBE_ID)
        return str(emoji) if emoji else "🔴"

def create_error_embed(message: str) -> discord.Embed:
    return discord.Embed(description=message, color=COLOR_ERROR)


def create_warning_embed(message: str) -> discord.Embed:
    return discord.Embed(description=message, color=COLOR_WARNING)

# =================================================================

# =================================================================
def load_track_cache():
    try:
        with open(TRACK_CACHE_FILE, "r", encoding="utf-8") as f:
            entries = json.load(f)
    except (OSError, ValueError):
        return {}
    if not isinstance(entries, dict):
        return {}

    result = {}
    for key, entry in entries.items():
        if (isinstance(entry, dict) and entry.get('access_policy') == 'public-v1'
                and isinstance(entry.get('data'), dict)):
            entry['data'] = cache_metadata(entry['data'])
            result[key] = entry
    return result


track_cache = load_track_cache()
active_downloads = set()
prune_cache()
_last_saved_cache = None


def get_from_cache(query: str):
    """Знаходить трек і видаляє запис із кешу, якщо файла немає."""
    if not ENABLE_TRACK_CACHE:
        return None
    entry = track_cache.get(query)
    if not isinstance(entry, dict):
        return None
    local_path = entry.get('local_path')
    if owned_path(local_path, TRACK_CACHE_DIR) and os.path.isfile(local_path) and isinstance(entry.get('data'), dict):
        with suppress(OSError): os.utime(local_path, None)
        result = cache_metadata(entry['data'])
        result['url'] = local_path
        return result
    track_cache.pop(query, None)
    return None

async def force_save_track_cache():
    """Атомарний запис захищає індекс JSON від часткового збереження."""
    global _last_saved_cache
    if not ENABLE_TRACK_CACHE:
        return
    async with track_cache_lock:
        prune_cache()
        snapshot = json.dumps(track_cache, indent=4, ensure_ascii=False)
        if snapshot == _last_saved_cache and os.path.isfile(TRACK_CACHE_FILE):
            return
        def write():
            temp = TRACK_CACHE_FILE + '.tmp'
            with open(temp, 'w', encoding='utf-8') as f:
                f.write(snapshot)
                f.flush()
                os.fsync(f.fileno())
            os.replace(temp, TRACK_CACHE_FILE)
        writer = asyncio.create_task(asyncio.to_thread(write))
        try:
            await asyncio.shield(writer)
            _last_saved_cache = snapshot
        except asyncio.CancelledError:
            await writer
            raise
        except Exception as e:
            print(f"Помилка примусового збереження кешу: {e}")




async def download_and_cache_background(original_query: str, youtube_url: str, track_data: dict, duration: int):
    """Кеш обмежує розмір і використовує унікальний тимчасовий шлях та процес, який можна скасувати."""
    if not ENABLE_TRACK_CACHE or track_data.get('is_local_file') or original_query in track_cache:
        return

    if not duration or duration * 192000 / 8 > MAX_CACHE_FILE_SIZE_MB * 1024 * 1024:
        return
    key = hashlib.sha256(youtube_url.encode()).hexdigest()[:24]
    if key in active_downloads:
        return
    active_downloads.add(key)
    stem = os.path.join(TRACK_CACHE_DIR, 'pending_' + uuid.uuid4().hex)
    final_path = os.path.join(TRACK_CACHE_DIR, f'public_v1_{key}.mp3')
    _busy_paths.add(path_key(final_path))
    try:
        async with _media_slots:
            if not os.path.isfile(final_path):
                args = ['--max-filesize', str(MAX_CACHE_FILE_SIZE_MB * 1024 * 1024),
                    '--match-filter', f'duration <= {int(MAX_CACHE_FILE_SIZE_MB * 1024 * 1024 * 8 / 192000)} & !is_live',
                    '--extract-audio', '--audio-format', 'mp3', '--audio-quality', '192K',
                    '--output', stem + '.%(ext)s', '--', youtube_url]
                await run_ytdlp(args, timeout=DOWNLOAD_TIMEOUT, limit=1024 * 1024)
                completed = stem + '.mp3'
                if not os.path.isfile(completed) or os.path.getsize(completed) > MAX_CACHE_FILE_SIZE_MB * 1024 * 1024:
                    return
                os.replace(completed, final_path)
            safe_data = cache_metadata(track_data)
            safe_data['url'] = final_path
            safe_data['is_local_file'] = False
            track_cache[original_query] = {'local_path': final_path, 'cached_at': time.time(),
                                           'access_policy': 'public-v1', 'data': safe_data}
        await force_save_track_cache()
    except Exception as e:
        print(f"Помилка завантаження кешу: {e}")
    finally:
        for path in glob.glob(stem + '.*'):
            with suppress(OSError):
                os.remove(path)
        _busy_paths.discard(path_key(final_path))
        active_downloads.discard(key)







# =================================================================



def youtube_access_error(error):
    """Вважає cookies простроченими лише за явним повідомленням завантажувача."""
    if isinstance(error, RestrictedSourceError):
        return str(error)
    text = str(error).lower().replace('’', "'")
    terminal = terminal_media_error(error).lower()
    if 'not available in your country' in terminal or 'country restriction' in terminal:
        return "Відео заблоковано в країні, де працює сервер бота."
    if '403' in terminal and ('forbidden' in terminal or 'http error' in terminal):
        return "Аудіосервер відхилив завантаження (HTTP 403). Не вдалося відтворити трек."
    if 'getaddrinfo failed' in terminal or 'failed to resolve' in terminal:
        return "Не вдалося визначити адресу сервера (помилка DNS). Спробуйте пізніше."

    if 'ERROR:' in str(error) and not needs_youtube_login(error):
        text = terminal
    if ('cookie' in text and any(marker in text for marker in
            ('expired', 'no longer valid', 'invalid cookies', 'cookies are invalid', 'rotated'))):
        return "Cookies YouTube застаріли або недійсні. Власник бота має оновити cookies.txt."
    if "confirm you're not a bot" in text or 'confirm you are not a bot' in text:
        return "YouTube просить підтвердити, що ви людина. Власник бота має перевірити або оновити cookies.txt."
    if 'please sign in' in text or 'please log in' in text:
        return "Для доступу до треку YouTube вимагає входу. Запис недоступний боту."
    if 'http error 429' in text or '429: too many requests' in text:
        return "YouTube тимчасово обмежив запити. Спробуйте пізніше."
    return None


async def send_youtube_access_error(error, *, interaction=None, channel=None):
    message = youtube_access_error(error)
    if message is None:
        return False
    log.warning('Помилка доступу до YouTube: %s', message)
    log.info('Діагностика доступу: %s', error, extra={'media_detail': True})
    embed = create_error_embed(message)
    if interaction is not None:
        reply = await send_reply(interaction, embed=embed, ephemeral=True)
        if reply is not None:
            async def expire():
                await asyncio.sleep(10)
                await safe_delete(reply)
            spawn(expire(), name='delete-youtube-error')
    else:
        await channel.send(embed=embed, delete_after=10)
    return True


async def send_reply(interaction: discord.Interaction, embed=None, view=None, file=None, ephemeral=False):
    kwargs = {}
    if embed is not None: kwargs['embed'] = embed
    if view is not None: kwargs['view'] = view
    if file is not None: kwargs['file'] = file
    kwargs['ephemeral'] = ephemeral
    file_path = getattr(getattr(file, 'fp', None), 'name', None)
    filename = getattr(file, 'filename', None)
    try:
        if interaction.response.is_done():
            if view:
                return await player_api(interaction.followup.send, **kwargs, wait=True)
            return await interaction.followup.send(**kwargs, wait=True)
        if view:
            await player_api(interaction.response.send_message, **kwargs)
        else:
            await interaction.response.send_message(**kwargs)
        return await interaction.original_response()
    except (aiohttp.ClientConnectionError, OSError, TimeoutError) as error:
        log.warning('Не вдалося надіслати відповідь у Discord: %s', error)
        return None
    except discord.NotFound:


        if ephemeral or not interaction.channel:
            return None
        kwargs.pop('ephemeral', None)
        kwargs.pop('file', None)
        replacement = None
        try:
            if isinstance(file_path, str) and os.path.isfile(file_path):
                replacement = discord.File(file_path, filename=filename)
                kwargs['file'] = replacement
            if view:
                return await player_api(interaction.channel.send, **kwargs)
            return await interaction.channel.send(**kwargs)
        finally:
            if replacement: replacement.close()
    finally:
        if file: file.close()






def process_cover_image(image_path, output_path):
    try:
        with Image.open(image_path) as original:
            if original.width * original.height > MAX_COVER_PIXELS:
                return False

            from PIL import ImageOps
            with ImageOps.fit(original.convert('RGB'), (512, 512)) as cropped:
                cropped.save(output_path, 'JPEG', quality=90)
        return True
    except Exception as e:
        print(f"Помилка Pillow: {e}")
        return False

async def get_and_process_cover(cover_url, track_id, guild_id):
    if not cover_url:
        return None
    suffix = uuid.uuid4().hex
    input_path = os.path.join(TEMP_COVER_DIR, f'raw_{guild_id}_{suffix}.img')
    output_path = os.path.join(TEMP_COVER_DIR, f'processed_{guild_id}_{suffix}.jpg')
    paths = {path_key(input_path), path_key(output_path)}
    _busy_paths.update(paths)
    try:
        async with _cover_slots:
            session = await http_session()
            async with session.get(cover_url) as response:
                content = await read_limited(response, MAX_COVER_BYTES)
            def process():
                with open(input_path, 'wb') as f:
                    f.write(content)
                return process_cover_image(input_path, output_path)
            job = asyncio.create_task(asyncio.to_thread(process))
            try:
                success = await asyncio.shield(job)
            except asyncio.CancelledError:
                await job
                with suppress(OSError): os.remove(output_path)
                raise
            if success and os.path.isfile(output_path):
                return output_path
        with suppress(OSError): os.remove(output_path)
        return None
    except Exception as e:
        print(f"Помилка завантаження обкладинки: {e}")
        return None
    finally:
        with suppress(OSError): os.remove(input_path)
        _busy_paths.difference_update(paths)






# =================================================================

# =================================================================
@tasks.loop(hours=5)
async def cleanup_temp_covers():
    print("Початок планового очищення тимчасових файлів...")
    keep = protected_paths()
    cutoff = time.time() - 3600
    for folder in (TEMP_COVER_DIR, TEMP_AUDIO_DIR):
        for path in Path(folder).glob('*'):
            try:
                if path.is_file() and not path.is_symlink() and path_key(path) not in keep and path.stat().st_mtime < cutoff:
                    path.unlink()
            except OSError as e:
                log.debug("Видалення тимчасового файла: %s", e)

    for directory in Path(TEMP_AUDIO_DIR).glob('playback-*'):
        try:
            if (not owned_path(directory, TEMP_AUDIO_DIR) or not directory.is_dir()
                    or path_key(directory) in keep):
                continue
            info = directory.lstat()
            if (getattr(info, 'st_file_attributes', 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
                    or info.st_mtime >= cutoff):
                continue
            parts = list(directory.iterdir())
            if any(not part.name.startswith('audio.') or not owned_path(part, directory)
                   or not part.is_file() or part.stat().st_mtime >= cutoff for part in parts):
                continue
            for part in parts:
                part.unlink()
            directory.rmdir()
        except OSError as error:
            log.debug('Очищення каталогу резервного завантаження: %s', error)

    if not active_downloads:
        for path in Path(TRACK_CACHE_DIR).glob('*'):
            if path.name.startswith('pending_') or path.suffix in ('.part', '.ytdl'):
                with suppress(OSError):
                    if path.is_file() and path.stat().st_mtime < cutoff:
                        path.unlink()
    await force_save_track_cache()










# =================================================================

# =================================================================
@tasks.loop(minutes=SAVE_INTERVAL_MINUTES)
async def auto_save_track_cache():
    await force_save_track_cache()





@auto_save_track_cache.before_loop
async def before_auto_save_track_cache():
    await bot.wait_until_ready()
# =================================================================

async def fetch_spotify_meta(url: str):
    """Spotify надає метадані, а аудіо шукається на YouTube."""
    session = await http_session()

    for _ in range(5):
        if platform_of(url) != 'sp':
            raise ValueError('Для Spotify дозволено лише посилання на окремі треки')
        async with session.get(url, allow_redirects=False) as resp:
            if resp.status in (301, 302, 303, 307, 308):
                from urllib.parse import urljoin
                url = urljoin(url, resp.headers.get('Location', ''))
                continue
            html_text = (await read_limited(resp, 2 * 1024 * 1024)).decode('utf-8', 'replace')
            break
    else:
        raise ValueError('Не вдалося знайти відповідник треку на YouTube.')
    match = re.search(r'/(?:intl-[a-z-]+/)?track/([a-zA-Z0-9]+)', urlsplit(url).path)
    if not match:
        raise ValueError('Для Spotify дозволено лише посилання на окремі треки')
    class MetaParser(HTMLParser):
        def __init__(self):
            super().__init__()
            self.meta = {}
            self.scripts = []
            self.capture = False
        def handle_starttag(self, tag, attrs):
            attrs = dict(attrs)
            if tag == 'meta':
                self.meta[attrs.get('property') or attrs.get('name')] = attrs.get('content', '')
            if tag == 'script' and (attrs.get('id') == '__NEXT_DATA__' or attrs.get('type') == 'application/ld+json'):
                self.capture = True
        def handle_endtag(self, tag):
            if tag == 'script': self.capture = False
        def handle_data(self, data):
            if self.capture: self.scripts.append(data)
    parser = MetaParser()
    parser.feed(html_text)
    title = parser.meta.get('og:title', '').strip()
    description = parser.meta.get('og:description', '')
    artist = description.split(' · ')[0].strip() if ' · ' in description else ''
    cover_url = parser.meta.get('og:image')
    duration = duration_of({'duration': parser.meta.get('music:duration')})

    try:
        async with session.get(f'https://open.spotify.com/embed/track/{match.group(1)}') as resp:
            embedded = (await read_limited(resp, 2 * 1024 * 1024)).decode('utf-8', 'replace')
        extra = MetaParser()
        extra.feed(embedded)
        parser.scripts.extend(extra.scripts)
    except (aiohttp.ClientError, TimeoutError, ValueError):
        pass
    def entities(value):
        if isinstance(value, dict):
            yield value
            for child in value.values():
                yield from entities(child)
        elif isinstance(value, list):
            for child in value:
                yield from entities(child)
    for script in parser.scripts:
        try:
            data = json.loads(script)
        except (ValueError, RecursionError):
            continue
        for entity in entities(data):
            artists = entity.get('artists') or entity.get('byArtist')
            if artists and (entity.get('name') or entity.get('title')):
                title = entity.get('name') or entity.get('title')
                artists = artists if isinstance(artists, list) else [artists]
                names = [a.get('name', '') for a in artists if isinstance(a, dict)]
                artist = ', '.join(n for n in names if n) or artist
                if entity.get('duration') and isinstance(entity['duration'], (int, float)):
                    duration = int(entity['duration'] / 1000)
                if entity.get('duration_ms'):
                    duration = int(entity['duration_ms'] / 1000)
                break
    if not title or not artist:

        async with session.get('https://open.spotify.com/oembed', params={'url': f'https://open.spotify.com/track/{match.group(1)}'}) as resp:
            metadata = json.loads(await read_limited(resp, 256 * 1024))
        title = title or metadata.get('title', '')
        artist = artist or metadata.get('author_name', '')
        cover_url = cover_url or metadata.get('thumbnail_url')
    if not title or not artist:
        raise ValueError('Не вдалося знайти відповідник треку на YouTube.')
    return html.unescape(title), html.unescape(artist), cover_url, duration





async def extract_info(url: str, search=False):
    if search and not url.startswith('ytsearch'):
        url = 'ytsearch5:' + url
    args = ['--dump-single-json', '--skip-download']
    if url.startswith('ytsearch'):
        args += ['--ignore-errors']
    async with _media_slots:
        output = await run_ytdlp(args + ['--', url], timeout=EXTRACT_TIMEOUT)
    result = compact_info(json.loads(output))
    if url.startswith('ytsearch') and result:
        result['entries'] = [e for e in result.get('entries', []) if e and e.get('url') and not e.get('is_live')]
    return result







async def get_audio_metadata(url: str, original_filename: str):
    """ffprobe отримує локальний файл і працює з обмеженням за часом."""
    try:
        args = [shutil.which('ffprobe') or 'ffprobe', '-v', 'error', '-print_format', 'json',
                '-show_format', '-show_streams', '-protocol_whitelist', 'file,pipe',
                '-format_whitelist', 'mp3,wav,flac,mov', '-i', url]
        async with _media_slots:
            stdout = await run_process(args, timeout=20, limit=1024 * 1024)
        data = json.loads(stdout)
        duration = float(data.get('format', {}).get('duration') or 0)
        if not math.isfinite(duration) or duration <= 0 or not any(stream.get('codec_type') == 'audio' for stream in data.get('streams', [])):
            return 0.0, original_filename.rsplit('.', 1)[0]
        tags = data.get('format', {}).get('tags', {})
        title = next((v for k, v in tags.items() if k.lower() == 'title'), '')
        artist = next((v for k, v in tags.items() if k.lower() == 'artist'), '')
        if title and artist:
            display_name = f"{artist} - {title}"
        elif title:
            display_name = title
        else:
            display_name = original_filename.rsplit('.', 1)[0]
            display_name = display_name.replace('_', ' ').strip()
            if not display_name or display_name == '-':
                display_name = 'Невідомий трек'
        return duration, display_name
    except Exception as e:
        print(f"Критична помилка ffprobe: {e}")
        return 0.0, original_filename.rsplit('.', 1)[0]









def manage_disconnect_timer(guild_id, vc, text_channel):
    cancel_timer(disconnect_timers, guild_id)
    async def disconnect_task():
        try:
            await asyncio.sleep(DISCONNECT_TIMEOUT_MINUTES * 60)
            if vc and vc.is_connected() and not vc.is_playing() and not vc.is_paused() and guild_id not in active_tracks:
                msg = active_players.get(guild_id)
                cleanup_guild_data(guild_id)
                await vc.disconnect(force=True)
                await safe_delete(msg)
                embed = discord.Embed(
                    description="Бот від’єднався від голосового каналу через бездіяльність.",
                    color=discord.Color.dark_grey())
                with suppress(discord.HTTPException):
                    await text_channel.send(embed=embed)
        finally:
            if disconnect_timers.get(guild_id) is asyncio.current_task():
                disconnect_timers.pop(guild_id, None)
    disconnect_timers[guild_id] = spawn(disconnect_task(), name='idle-disconnect')







def cleanup_guild_data(guild_id):
    cancel_timer(_recoveries, guild_id)
    cancel_timer(_panel_tasks, guild_id)
    _music_context.pop(guild_id, None)

    abandoned = queues.pop(guild_id, [])
    current = active_tracks.pop(guild_id, None)
    if current: abandoned.append(current)
    active_players.pop(guild_id, None)
    _sessions.pop(guild_id, None)
    last_queue_warning_time.pop(guild_id, None)
    retire_view(guild_id)
    cancel_timer(disconnect_timers, guild_id)
    cancel_timer(alone_timers, guild_id)
    task = _play_tasks.pop(guild_id, None)
    if task and task is not asyncio.current_task() and task not in _request_tasks:
        task.cancel()

    for track in abandoned:
        spawn(release_track_files(track), name='release-track')





async def update_player_ui(guild_id, vc, is_paused=False):
    msg = active_players.get(guild_id)
    track = active_tracks.get(guild_id)
    if not msg or not msg.embeds or not track:
        return
    embed = msg.embeds[0].copy()
    set_player_heading(embed, guild_id, is_paused)


    file = None
    kwargs = {'embed': embed}
    view = _player_views.get(guild_id)
    if view:
        view.refresh_emojis(is_paused)
        kwargs['view'] = view
    cover_path = track.get('cover_path')
    if cover_path and os.path.isfile(cover_path) and not msg.attachments:
        filename = os.path.basename(cover_path)
        file = discord.File(cover_path, filename=filename)
        embed.set_thumbnail(url=f'attachment://{filename}')
        kwargs['attachments'] = [file]
    try:
        updated = await player_api(msg.edit, **kwargs)
        if active_tracks.get(guild_id) is track and active_players.get(guild_id) is msg:
            active_players[guild_id] = updated
    except discord.NotFound as error:
        if error.code == 10008:
            forget_deleted_messages(guild_id, (msg.id,))
    except discord.HTTPException:
        pass
    finally:
        if file: file.close()

def track_position(track):
    source = track.get('_audio_source')
    return float(track.get('_played_offset', 0)) + getattr(source, 'frames', 0) * 0.02


def track_duration(track):
    try:
        minutes, seconds = map(int, track['duration_str'].split(':'))
        return max(0, minutes * 60 + seconds)
    except (ValueError, KeyError, TypeError):
        return 0


def track_finished(track):
    duration = track_duration(track)
    if not duration:
        return False
    position = track_position(track)
    if position >= duration:
        return True
    source = track.get('_audio_source')
    return (getattr(source, 'eof', False) is True
            and getattr(source, 'frames', 0) > 0
            and duration - position <= 5)


def track_ended_early(track):
    if '_audio_source' not in track:
        return False
    try:
        minutes, seconds = map(int, track['duration_str'].split(':'))
        return minutes * 60 + seconds - track_position(track) > 5
    except (ValueError, KeyError, TypeError):
        return False


def request_music_recovery(guild, vc=None, text_channel=None, *, reason='подія голосового з’єднання'):
    if _closing or guild.id not in active_tracks:
        return None
    existing = _recoveries.get(guild.id)
    if existing and not existing.done():
        return existing
    context = _music_context.get(guild.id)
    if context is None and vc and vc.channel and text_channel:
        context = (vc.channel, text_channel)
        _music_context[guild.id] = context
    if context is None:
        return None
    track = active_tracks[guild.id]
    log.info('Запитано відновлення на сервері %s: причина=%s; позиція=%.2f; тривалість=%s; EOF=%s',
             guild.id, reason, track_position(track), track_duration(track),
             getattr(track.get('_audio_source'), 'eof', False))
    task = spawn(recover_music(guild, context), name='recover-music')
    if task:
        _recoveries[guild.id] = task
    return task


async def recover_music(guild, context):
    gid = guild.id
    track = active_tracks.get(gid)
    if track is None:
        return
    voice_channel, text_channel = context
    deadline = time.monotonic() + VOICE_RECOVERY_SECONDS
    try:

        vc = guild.voice_client
        if not vc or not vc.is_connected():
            await asyncio.sleep(VOICE_RECOVERY_GRACE)
        else:
            await asyncio.sleep(0)
        attempt = 0
        while not _closing and active_tracks.get(gid) is track:
            vc = guild.voice_client
            if (not vc or not (vc.is_playing() or vc.is_paused())) and track_finished(track):

                if _recoveries.get(gid) is asyncio.current_task():
                    _recoveries.pop(gid, None)
                await play_next(None, guild, vc, text_channel, expected=track)
                return
            if time.monotonic() >= deadline:
                log.warning('Відновлення голосового з’єднання %s відкладено; трек і чергу збережено', gid)
                track['_recovery_waiting'] = True
                if not track.get('_recovery_notice_sent'):
                    with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                        async with asyncio.timeout(5):
                            await text_channel.send(embed=create_warning_embed(
                                'Не вдалося відновити відтворення за відведений час. '
                                'Можлива помилка з’єднання або джерела аудіо. Чергу збережено. '
                                'Введіть /play для нової спроби.'))
                        track['_recovery_notice_sent'] = True
                return
            if not bot.is_ready() or guild.unavailable:
                await asyncio.sleep(2)
                continue
            try:
                async with asyncio.timeout(min(90, max(1, deadline - time.monotonic()))), guild_lock(gid, 'connect'):
                    if active_tracks.get(gid) is not track:
                        return

                    voice_channel, text_channel = _music_context.get(gid, context)
                    vc = guild.voice_client
                    if vc and vc.is_connected() and (vc.is_playing() or vc.is_paused()):
                        track.pop('_recovery_waiting', None)
                        track.pop('_recovery_notice_sent', None)
                        return

                    track['_play_token'] = object()
                    track['_played_offset'] = track_position(track)
                    log.info('Перезапуск аудіо на сервері %s: позиція=%.2f; тривалість=%s',
                             gid, track['_played_offset'], track_duration(track))
                    track.pop('_audio_source', None)
                    if vc:
                        vc.stop()
                    previous = _play_tasks.get(gid)
                    if previous and previous is not asyncio.current_task() and not previous.done():
                        previous.cancel()
                        await asyncio.gather(previous, return_exceptions=True)
                    if not vc or not vc.is_connected():
                        voice_channel, text_channel = _music_context.get(gid, context)
                        vc = await connect_voice_with_retry(voice_channel)
                    if active_tracks.get(gid) is not track or _closing:
                        return

                    cancel_timer(_panel_tasks, gid)
                    track.pop('_restart_requested', None)
                    await play_source(guild, vc, text_channel, track)
                    if active_tracks.get(gid) is not track:
                        return
                    if vc.is_playing() or vc.is_paused():
                        track.pop('_recovery_waiting', None)
                        track.pop('_recovery_notice_sent', None)
                        log.info('Відтворення на сервері %s відновлено з %.1f секунди', gid, track.get('_played_offset', 0))
                        return
            except asyncio.CancelledError:
                raise
            except Exception as error:
                if permanent_media_error(error):

                    if _recoveries.get(gid) is asyncio.current_task():
                        _recoveries.pop(gid, None)
                    await play_next(error, guild, guild.voice_client, text_channel, expected=track)
                    return
                log.exception('Не вдалося відновити голосове з’єднання %s', gid)
            attempt += 1
            await asyncio.sleep(min(15, 2 ** min(attempt, 4)))
    finally:
        if _recoveries.get(gid) is asyncio.current_task():
            _recoveries.pop(gid, None)


# Контроль голосового з’єднання та переходу між треками.
@tasks.loop(seconds=2)
async def music_connection_watchdog():
    if not bot.is_ready():
        return
    for gid, track in list(active_tracks.items()):
        if gid in _recoveries or track.get('_recovery_waiting'):
            continue
        task = _play_tasks.get(gid)
        if task and not task.done():
            continue
        guild = bot.get_guild(gid)
        if guild is None or guild.unavailable:
            continue
        vc = guild.voice_client
        if not vc or not vc.is_connected() or not (vc.is_playing() or vc.is_paused()):
            context = _music_context.get(gid)
            if (context and (track.get('_skip_requested') or track_finished(track))
                    and not (vc and (vc.is_playing() or vc.is_paused()))):
                await play_next(None, guild, vc, context[1], expected=track)
            else:
                request_music_recovery(guild, vc, reason='watchdog: голосове з’єднання або аудіо зупинилося')
        elif not active_players.get(gid) or gid not in _player_views:
            context = _music_context.get(gid)
            if context:
                request_player_ui(guild, vc, track.get('_panel_channel') or context[1], track)


@music_connection_watchdog.before_loop
async def before_music_connection_watchdog():
    await bot.wait_until_ready()


async def play_next(error, guild, vc, text_channel, expected=None, play_token=None):

    current = active_tracks.get(guild.id)
    if current is None or (expected is not None and current is not expected):
        return
    if play_token is not None and current.get('_play_token') is not play_token:
        return
    reason = permanent_media_error(error) if error else None
    if reason:
        current['_skip_requested'] = True
        spawn(notify_skipped_track(text_channel, current, reason), name='notify-skipped-track')
    if track_finished(current):
        log.info('Трек на сервері %s завершився: позиція=%.2f; тривалість=%s; помилка=%s',
                 guild.id, track_position(current), track_duration(current), error)
        current['_skip_requested'] = True
    if not current.pop('_skip_requested', False):
        if (error or not vc or not vc.is_connected()
                or current.pop('_restart_requested', False) or track_ended_early(current)):
            request_music_recovery(guild, vc, text_channel, reason=f'after: {error or "передчасне завершення потоку або розрив з’єднання"}')
            return
    if error: print(f"Помилка відтворення: {error}")
    cancel_timer(_recoveries, guild.id)
    previous_task = _play_tasks.pop(guild.id, None)
    if (previous_task and previous_task is not asyncio.current_task()
            and previous_task not in _request_tasks):
        previous_task.cancel()
    old_msg = active_players.pop(guild.id, None)
    cancel_timer(_panel_tasks, guild.id)
    retire_view(guild.id)
    active_tracks.pop(guild.id, None)
    spawn(safe_delete(old_msg), name='delete-player')
    spawn(release_track_files(current), name='release-track')
    queue = queues.get(guild.id)
    if queue:
        next_track = queue.pop(0)
        active_tracks[guild.id] = next_track
        if not vc or not vc.is_connected():
            request_music_recovery(guild, vc, text_channel)
            return
        start_track(guild, vc, text_channel, next_track)
    else:
        queues.pop(guild.id, None)
        if vc and vc.is_connected():
            manage_disconnect_timer(guild.id, vc, text_channel)
        else:
            cleanup_guild_data(guild.id)







    # -----------------------------------------------------





class AudioStartupError(RuntimeError):
    pass


class MissingAudioFileError(RuntimeError):
    pass


async def refresh_missing_audio(track):
    path = str(track.get('url') or '')
    if path.startswith(('http://', 'https://')) or os.path.isfile(path):
        return
    source = track.get('source_url') or track.get('webpage_url', '')
    if track.get('is_local_file') or platform_of(source) not in ('yt', 'ytm', 'sc'):
        raise MissingAudioFileError('Локальний аудіофайл відсутній')
    info = first_entry(await extract_info(source))
    track['url'] = info['url']
    track['http_headers'] = info.get('http_headers', {})
    track['_resolved_at'] = time.monotonic()


class FFmpegDiagnostics:
    """Безперервно читає stderr і зберігає лише останні 16 КБ."""
    def __init__(self):
        read_fd, write_fd = os.pipe()
        self.reader = os.fdopen(read_fd, 'rb', buffering=0)
        self.writer = os.fdopen(write_fd, 'wb', buffering=0)
        self.tail = bytearray()
        self.lock = threading.Lock()
        self.thread = threading.Thread(target=self._drain, daemon=True, name='ffmpeg-diagnostics')
        self.thread.start()

    def _drain(self):
        try:
            while chunk := self.reader.read(4096):
                with self.lock:
                    self.tail.extend(chunk)
                    del self.tail[:-16384]
        except OSError:
            pass
        finally:
            self.reader.close()

    def detach_writer(self):

        self.writer.close()

    def finish(self):
        self.detach_writer()
        self.thread.join(timeout=2)
        with self.lock:
            text = bytes(self.tail).decode('utf-8', 'replace')

        return re.sub(r'https?://[^\s]+', '[URL]', text)[-4000:]


class PrimedAudio(discord.AudioSource):
    """Перевіряє перший пакет PCM і зберігає його для голосового з’єднання."""
    def __init__(self, source, packet):
        self.source = source
        self.packet = packet
        self.frames = 0
        self.eof = False

    @property
    def _current_error(self):
        return getattr(self.source, "_current_error", None)

    def read(self):
        if self.packet is not None:
            packet, self.packet = self.packet, None
            self.frames += 1
            return packet
        packet = self.source.read()
        if packet:
            self.frames += 1
        else:
            self.eof = True
            proc = getattr(self.source, '_process', None)
            code = proc.poll() if proc is not None else None
            if isinstance(code, int) and code != 0:
                log.warning('Аудіопотік перервався після %.2f с; FFmpeg exit=%s', self.frames * 0.02, code)
            log.info('Аудіопотік завершено: отримано %.2f с PCM; FFmpeg exit=%s',
                     self.frames * 0.02, code)
        return packet

    def is_opus(self):
        return False

    def cleanup(self):
        source, self.source = getattr(self, 'source', None), None
        if source is not None:
            try:
                source.cleanup()
            finally:
                diagnostic = getattr(source, '_diagnostic', None)
                if isinstance(diagnostic, FFmpegDiagnostics):
                    detail = diagnostic.finish()
                    if detail:
                        log.info('FFmpeg stderr: %s', detail, extra={'media_detail': True})
                        if 'Will reconnect' in detail:
                            log.info('FFmpeg відновлював з’єднання під час відтворення. Діагностику збережено в журналі.')


async def prime_audio(source, timeout=25):


    read = asyncio.create_task(asyncio.to_thread(source.read))
    try:
        packet = await asyncio.wait_for(asyncio.shield(read), timeout)
        if not isinstance(packet, bytes) or len(packet) != 3840:
            proc = getattr(source, '_process', None)
            code = proc.poll() if proc is not None else None
            raise RuntimeError(f'FFmpeg не надав перший аудіопакет; exit={code}')
        return PrimedAudio(source, packet)
    except BaseException as error:
        source.cleanup()
        await asyncio.gather(read, return_exceptions=True)
        diagnostic = getattr(source, '_diagnostic', None)
        if isinstance(diagnostic, FFmpegDiagnostics):
            detail = await asyncio.to_thread(diagnostic.finish)
            if detail:
                log.info('FFmpeg не почав відтворення: %s', detail, extra={'media_detail': True})
        if isinstance(error, (asyncio.CancelledError, TimeoutError)):
            raise
        failure = AudioStartupError(str(error))
        failure.diagnostic = detail if isinstance(diagnostic, FFmpegDiagnostics) else str(error)
        failure.http_forbidden = isinstance(diagnostic, FFmpegDiagnostics) and '403' in detail and 'Forbidden' in detail
        raise failure from error


async def download_playback_fallback(source_url):
    """Одне резервне завантаження через yt-dlp з лімітом після помилки FFmpeg 403."""
    limit = MAX_AUDIO_FILE_SIZE_MB * 1024 * 1024
    async with _media_slots:
        with tempfile.TemporaryDirectory(prefix='playback-', dir=TEMP_AUDIO_DIR) as directory, ExitStack() as cleanup:
            root = Path(directory)
            key = path_key(root)
            _busy_paths.add(key)
            cleanup.callback(_busy_paths.discard, key)
            args = ['--format', 'bestaudio/best', '--downloader', 'native',
                    '--max-filesize', str(limit), '--no-keep-fragments', '--abort-on-unavailable-fragments',
                    '--match-filter', f'duration <= {MAX_VIDEO_DURATION_HOURS * 3600} & !is_live',
                    '--fixup', 'never', '--output', str(root / 'audio.%(ext)s'), '--', source_url]
            async def disk_guard():
                while True:
                    total = 0
                    for path in root.rglob('*'):
                        with suppress(FileNotFoundError):
                            if path.is_file():
                                total += path.stat().st_size
                    if total > limit:
                        raise AudioStartupError('Резервне завантаження перевищило ліміт розміру')
                    await asyncio.sleep(0.25)
            job = asyncio.create_task(run_ytdlp(args, timeout=DOWNLOAD_TIMEOUT, limit=1024 * 1024))
            guard = asyncio.create_task(disk_guard())
            try:
                done, _ = await asyncio.wait((job, guard), return_when=asyncio.FIRST_COMPLETED)
                if guard in done:
                    await guard
                await job
                files = [p for p in root.iterdir() if p.is_file() and p.suffix.lower() in
                         ('.webm', '.m4a', '.mp4', '.mp3', '.ogg', '.opus', '.aac', '.wav', '.flac')]
                if len(files) != 1 or not 0 < files[0].stat().st_size <= limit:
                    raise AudioStartupError('Резервний аудіофайл відсутній або перевищує ліміт')
                destination = Path(TEMP_AUDIO_DIR) / ('audio_fallback_' + uuid.uuid4().hex + files[0].suffix)
            finally:

                for task in (job, guard):
                    if not task.done():
                        task.cancel()
                await asyncio.gather(job, guard, return_exceptions=True)

            os.replace(files[0], destination)
            return str(destination)


async def prepare_track_cover(guild_id, track):
    if track.get('cover_path') and os.path.isfile(track['cover_path']):
        return track['cover_path']
    if track.get('is_local_cover'):
        return STATIC_COVER_PATH
    try:
        async with asyncio.timeout(5):
            return await get_and_process_cover(track.get('raw_thumbnail_url'), track['track_id'], guild_id)
    except TimeoutError:
        return None


async def ensure_player_ui(guild, vc, text_channel, track):
    async with guild_lock(guild.id, 'panel'):
        if active_tracks.get(guild.id) is not track or not vc.is_connected():
            return None
        old_message = active_players.get(guild.id)
        if old_message and guild.id in _player_views:
            return old_message
        async with asyncio.timeout(10):
            message = await publish_player_ui(guild, vc, text_channel, track)
        if old_message and old_message is not message:
            spawn(safe_delete(old_message), name='delete-replaced-player')
        return message


async def publish_player_ui(guild, vc, text_channel, track):
    cover_path = track.get('cover_path')
    player_file = view = player_msg = None
    try:

        embed = discord.Embed(color=track['color'])

        icon = get_platform_icon(track['color'])

        display_title = discord.utils.escape_markdown(track['title']) if track.get('is_local_file') else track['title']
        embed.description = f"{icon} **[{display_title}]({track['webpage_url']})** - `{track['duration_str']}`\n\n`Підключено:` {vc.channel.mention}"

        set_player_heading(embed, guild.id, vc.is_paused())
        embed.set_footer(text=f"✚ Замовив: {track['requester'].name}", icon_url=track['requester'].display_avatar.url)

        player_file = None
        if cover_path and os.path.exists(cover_path):
            filename = os.path.basename(cover_path)
            player_file = discord.File(cover_path, filename=filename)
            embed.set_thumbnail(url=f"attachment://{filename}")
        elif track.get('raw_thumbnail_url'):
            embed.set_thumbnail(url=track['raw_thumbnail_url'])

        view = PlayerView(guild.id)

        if track.get('interaction'):
            player_msg = await send_reply(track['interaction'], embed=embed, view=view, file=player_file)
        else:
            kwargs = {'embed': embed, 'view': view}
            if player_file: kwargs['file'] = player_file

            if track.get('reply_message'):
                try:
                    player_msg = await player_api(track['reply_message'].reply, **kwargs)
                except discord.NotFound:

                    if player_file and os.path.exists(cover_path):
                        player_file.close()
                        player_file = discord.File(cover_path, filename=filename)
                        kwargs['file'] = player_file
                    player_msg = await player_api(text_channel.send, **kwargs)
            else:
                player_msg = await player_api(text_channel.send, **kwargs)


        if player_msg is None:
            raise OSError('Discord не повернув повідомлення плеєра')
        if active_tracks.get(guild.id) is track:
            active_players[guild.id] = player_msg
            _player_views[guild.id] = view
            track['_panel_channel'] = getattr(player_msg, 'channel', text_channel)
        else:
            View.stop(view)
            await safe_delete(player_msg)
        return player_msg
    finally:
        if player_file:
            player_file.close()
        if view and (player_msg is None or active_tracks.get(guild.id) is not track):
            View.stop(view)
            if _player_views.get(guild.id) is view:
                _player_views.pop(guild.id, None)


def request_player_ui(guild, vc, text_channel, track):
    if guild.id in _panel_tasks or time.monotonic() < track.get('_panel_retry_at', 0):
        return
    async def repair():
        try:
            await ensure_player_ui(guild, vc, text_channel, track)
        except (discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
            track['_panel_retry_at'] = time.monotonic() + 10
            log.warning('Не вдалося відновити панель сервера %s; повторимо пізніше', guild.id)
        finally:
            if _panel_tasks.get(guild.id) is asyncio.current_task():
                _panel_tasks.pop(guild.id, None)
    task = spawn(repair(), name='repair-player-ui')
    if task:
        _panel_tasks[guild.id] = task


def start_track(guild, vc, text_channel, track):

    _play_tasks[guild.id] = spawn(play_source(guild, vc, text_channel, track), name='play-track')


async def play_source(guild, vc, text_channel, track):
    global _youtube_local_until
    audio_source = None
    started = False
    cover_task = None
    player_msg = None
    play_token = object()
    track['_play_token'] = play_token
    if vc.channel:
        _music_context[guild.id] = (vc.channel, text_channel)
    _play_tasks[guild.id] = asyncio.current_task()
    try:
        cancel_timer(disconnect_timers, guild.id)
        if active_tracks.get(guild.id) is not track or not vc.is_connected():
            return
        if track_finished(track):
            await play_next(None, guild, vc, text_channel, expected=track, play_token=play_token)
            return
        await refresh_missing_audio(track)
        cover_task = asyncio.create_task(prepare_track_cover(guild.id, track), name='prepare-cover')
        remote_source = track.get('source_url') or track.get('webpage_url', '')
        youtube_source = platform_of(remote_source) in ('yt', 'ytm')
        downloaded_fallback = False
        if (youtube_source and time.monotonic() < _youtube_local_until
                and str(track.get('url', '')).startswith(('http://', 'https://'))):
            log.info('YouTube: після відмови прямого потоку тимчасово використовуємо yt-dlp')
            downloaded = await download_playback_fallback(remote_source)
            if active_tracks.get(guild.id) is not track or not vc.is_connected():
                with suppress(OSError): Path(downloaded).unlink()
                return
            track['url'], track['http_headers'] = downloaded, {}
            track.pop('_cache_request', None)

        if str(track.get('url', '')).startswith(('http://', 'https://')):
            if time.monotonic() - track.get('_resolved_at', 0) > STREAM_REFRESH_SECONDS:
                info = first_entry(await extract_info(track.get('source_url') or track['webpage_url']))
                track['url'] = info['url']
                track['http_headers'] = info.get('http_headers', {})
                track['_resolved_at'] = time.monotonic()
        if active_tracks.get(guild.id) is not track or not vc.is_connected():
            return
        remote_source = track.get('source_url') or track.get('webpage_url', '')
        can_refresh = (str(track['url']).startswith(('http://', 'https://'))
                       and platform_of(remote_source) in ('yt', 'ytm', 'sc'))
        for attempt in range(3 if can_refresh else 1):
            ffmpeg_opts = FFMPEG_OPTIONS.copy()
            if not str(track['url']).startswith(('http://', 'https://')):
                ffmpeg_opts['before_options'] = '-nostdin -protocol_whitelist file,pipe -format_whitelist mp3,wav,flac,mov,matroska,webm,ogg,aac'
            else:
                headers = track.get('http_headers') or {}
                safe_headers = ''.join(f'{k}: {v}\r\n' for k, v in headers.items()
                    if k.lower() not in ('accept-encoding', 'connection') and '\r' not in str(k) + str(v) and '\n' not in str(k) + str(v))
                if safe_headers:
                    ffmpeg_opts['before_options'] = '-headers ' + shlex.quote(safe_headers) + ' ' + ffmpeg_opts['before_options']
            diagnostic = FFmpegDiagnostics()
            offset = float(track.get('_played_offset', 0))
            if offset > 0:
                ffmpeg_opts['before_options'] += f' -ss {offset:.3f}'
            raw_source = None
            try:
                raw_source = discord.FFmpegPCMAudio(track['url'], executable=ffmpeg_executable,
                                                   stderr=diagnostic.writer, **ffmpeg_opts)
                raw_source._diagnostic = diagnostic
                diagnostic.detach_writer()
                audio_source = await prime_audio(raw_source)
                break
            except (AudioStartupError, TimeoutError) as error:
                if not can_refresh or attempt >= 2:
                    raise AudioStartupError('Аудіопотік не запустився після перевірки') from error
                if attempt == 1:
                    if not getattr(error, 'http_forbidden', False):
                        raise AudioStartupError('Аудіопотік не запустився після перевірки') from error
                    log.info('Прямий потік недоступний (403); завантажуємо аудіо через yt-dlp')
                    downloaded = await download_playback_fallback(remote_source)
                    if active_tracks.get(guild.id) is not track or not vc.is_connected():
                        with suppress(OSError):
                            Path(downloaded).unlink()
                        return
                    downloaded_fallback = True
                    track['url'] = downloaded
                    track['http_headers'] = {}
                    track.pop('_cache_request', None)

                    continue
                log.info('Оновлюємо посилання на аудіо після відмови прямого потоку')
                if active_tracks.get(guild.id) is not track or not vc.is_connected():
                    return
                info = first_entry(await extract_info(remote_source))
                if active_tracks.get(guild.id) is not track or not vc.is_connected():
                    return
                track['url'] = info['url']
                track['http_headers'] = info.get('http_headers', {})
                track['_resolved_at'] = time.monotonic()
            finally:
                if audio_source is None:
                    if raw_source is not None:
                        raw_source.cleanup()
                    await asyncio.to_thread(diagnostic.finish)
        if active_tracks.get(guild.id) is not track or not vc.is_connected():
            audio_source.cleanup()
            return
        loop = asyncio.get_running_loop()
        def after_playing(error):

            def schedule():
                if not _closing:
                    spawn(play_next(error, guild, vc, text_channel, expected=track, play_token=play_token), name='next-track')
            with suppress(RuntimeError):
                loop.call_soon_threadsafe(schedule)

        vc.play(audio_source, after=after_playing)
        track['_audio_source'] = audio_source
        if track.get('_paused', False):
            vc.pause()
        started = True
        if guild.id in active_players:
            retire_view(guild.id)
        if downloaded_fallback and youtube_source:
            _youtube_local_until = time.monotonic() + YOUTUBE_LOCAL_SECONDS
            log.info('Відтворення відновлено; прямі потоки YouTube відкладено на 10 хвилин')
        cache_request = track.pop('_cache_request', None)
        if cache_request:
            schedule_cache(cache_request[0], cache_request[1], track, cache_request[2])
        cover_path = await cover_task
        track['cover_path'] = cover_path
        notice = track.pop('_batch_notice', None)
        if notice is not None:


            track['reply_message'] = await asyncio.shield(notice)
        if active_tracks.get(guild.id) is not track:
            spawn(release_track_files(track), name='release-stale-cover')
            return
        player_msg = await ensure_player_ui(guild, vc, text_channel, track)
    except asyncio.CancelledError:
        if not started and audio_source:
            audio_source.cleanup()
        if not _closing and guild.id not in _recoveries and active_tracks.get(guild.id) is track:
            if started:
                vc.stop()
            else:
                await play_next(None, guild, vc, text_channel, expected=track, play_token=play_token)
        raise
    except Exception as e:
        path = str(track.get('url') or '')
        if track.get('is_local_file') and not path.startswith(('http://', 'https://')) and not os.path.isfile(path):
            e = MissingAudioFileError('Локальний аудіофайл зник до початку відтворення')
        cause = e.__cause__ or e
        log.warning('Збій FFmpeg або надсилання панелі плеєра: %s', e)
        log.info('Діагностика остаточного збою: %s', getattr(cause, 'diagnostic', str(cause)), extra={'media_detail': True})
        if not started:
            if audio_source: audio_source.cleanup()
            if guild.id in _recoveries:
                raise e
            if permanent_media_error(e):
                await play_next(e, guild, vc, text_channel, expected=track, play_token=play_token)
                return
            if active_tracks.get(guild.id) is track:

                if isinstance(e, (AudioStartupError, TimeoutError)):
                    error_text = "Не вдалося запустити аудіопотік. Спробуйте пізніше."
                elif 'Requested format is not available' in str(e):
                    error_text = "Не вдалося отримати аудіодоріжку з відео (помилка формату)"
                else:
                    error_text = "Не вдалося підготувати трек до відтворення. Спробуйте пізніше."
                embed = create_error_embed(error_text)
                try:
                    interaction = track.get('interaction')
                    if await send_youtube_access_error(e, interaction=interaction, channel=text_channel):
                        pass
                    elif interaction:
                        await send_reply(interaction, embed=embed)
                    else:
                        await text_channel.send(embed=embed, delete_after=10)
                        log.warning('Повідомлення про помилку запуску надіслано в канал %s; видалення за 10 секунд', getattr(text_channel, 'id', 'unknown'))
                except Exception:
                    log.exception('Не вдалося надіслати повідомлення про помилку запуску аудіо')
            await play_next(e, guild, vc, text_channel, expected=track, play_token=play_token)

    finally:
        if cover_task is not None:
            if not cover_task.done():
                cover_task.cancel()
            result = (await asyncio.gather(cover_task, return_exceptions=True))[0]
            if isinstance(result, str):
                track['cover_path'] = result
                if active_tracks.get(guild.id) is not track:
                    spawn(release_track_files(track), name='release-unused-cover')

        interaction = track.get('interaction')
        if started and player_msg is None and active_tracks.get(guild.id) is not track and interaction:
            with suppress(discord.HTTPException):
                await interaction.delete_original_response()
        track.pop('interaction', None)
        track.pop('reply_message', None)
        if _play_tasks.get(guild.id) is asyncio.current_task():
            _play_tasks.pop(guild.id, None)










async def connect_voice_with_retry(channel):
    """Викликається під наявним блокуванням connect для сервера."""
    async def cleanup():
        stale = channel.guild.voice_client
        if stale is not None:
            try:
                async with asyncio.timeout(5):
                    await stale.disconnect(force=True)
            except Exception:
                log.exception('Не вдалося завершити очищення голосового з’єднання; повтор скасовано')
                raise


    for attempt in range(2):
        await cleanup()
        try:
            async with asyncio.timeout(25):
                return await channel.connect(self_deaf=False, timeout=20.0, reconnect=True)
        except asyncio.CancelledError:
            await cleanup()
            raise
        except Exception as error:
            await cleanup()
            transient = isinstance(error, (aiohttp.ClientConnectionError, OSError, TimeoutError))
            if not transient or attempt == 1:
                raise
            log.warning('Тимчасовий збій голосового з’єднання (%s); повтор за 2 секунди', type(error).__name__)
            await asyncio.sleep(2)


async def get_or_connect_vc(interaction: discord.Interaction):
    if not interaction.guild or not getattr(interaction.user, 'voice', None):
        await send_reply(interaction, embed=create_error_embed("Для виконання команди приєднайтеся до голосового каналу"), ephemeral=True)
        return None
    gid = interaction.guild.id
    current_vc = interaction.guild.voice_client
    if gid in active_tracks and (not current_vc or not current_vc.is_connected()):
        request_music_recovery(interaction.guild, current_vc, interaction.channel)
        await send_reply(interaction, embed=create_warning_embed('Відновлюю з’єднання. Чергу збережено. Повторіть додавання після підключення.'), ephemeral=True)
        return None
    if gid in active_tracks and active_tracks[gid].pop('_recovery_waiting', False):
        request_music_recovery(interaction.guild, current_vc, interaction.channel)
    lock = guild_lock(interaction.guild.id, 'connect')
    async with lock:
        user_vc = interaction.user.voice.channel
        bot_vc = interaction.guild.voice_client
        if bot_vc and bot_vc.is_connected():
            if bot_vc.channel.id != user_vc.id:
                await send_reply(interaction, embed=create_error_embed("Бот уже відтворює музику в іншому каналі"), ephemeral=True)
                return None
            _music_context[gid] = (user_vc, interaction.channel)
            return bot_vc
        try:
            vc = await connect_voice_with_retry(user_vc)
            if not request_is_current(interaction.guild.id):
                await vc.disconnect(force=True)
                return None
            manage_disconnect_timer(interaction.guild.id, vc, interaction.channel)
            _music_context[gid] = (user_vc, interaction.channel)
            return vc
        except Exception:
            log.exception('Підключення до голосового каналу')
            await send_reply(interaction, embed=create_error_embed("Помилка підключення до каналу"), ephemeral=True)
            return None


# =================================================================

# =================================================================
@tasks.loop()
async def link_processing_worker():
    message, session = await link_processing_queue.get()
    gid = message.guild.id
    try:
        if _sessions.get(gid) is session:
            await process_auto_link(message)
    except Exception as e:
        print(f"Помилка фонової обробки посилання: {e}")
    finally:
        _pending_by_guild[gid] -= 1
        if _pending_by_guild[gid] <= 0:
            _pending_by_guild.pop(gid, None)
        link_processing_queue.task_done()

@link_processing_worker.before_loop
async def before_link_processing_worker():
    await bot.wait_until_ready()

async def prepare_audio_attachment(message, att):
    """Застосовує однакові ліміти до файла та пакета. Скасування видаляє неповний файл."""
    if att.size > MAX_AUDIO_FILE_SIZE_MB * 1024 * 1024:
        raise ValueError(f"Файл завеликий! Максимальний розмір: {MAX_AUDIO_FILE_SIZE_MB} МБ")
    safe_ext = re.sub(r'[^a-zA-Z0-9]', '', att.filename.rsplit('.', 1)[-1])
    local_path = os.path.join(TEMP_AUDIO_DIR, f"audio_{message.guild.id}_{att.id}_{uuid.uuid4().hex}.{safe_ext}")
    _busy_paths.add(path_key(local_path))
    try:
        await download_attachment(att.url, local_path)
        duration_seconds, beautiful_title = await get_audio_metadata(local_path, att.filename)
        if duration_seconds == 0.0:
            raise ValueError("Файл пошкоджений, порожній або не читається")
        if duration_seconds < MIN_AUDIO_DURATION_SECONDS:
            raise ValueError(f"Файл закороткий! Мінімум {MIN_AUDIO_DURATION_SECONDS} секунд")
        if duration_seconds > MAX_VIDEO_DURATION_HOURS * 3600:
            raise ValueError(f"Файл перевищує ліміт у {MAX_VIDEO_DURATION_HOURS} годин!")
        minutes, seconds = divmod(int(duration_seconds), 60)
        return {

            'url': local_path, 'webpage_url': att.url, 'title': attachment_display_name(att),
            'duration_str': f'{minutes:02}:{seconds:02}', 'requester': message.author,
            'raw_thumbnail_url': None, 'color': COLOR_ATTACHMENT, 'http_headers': {},
            'reply_message': None, 'interaction': None, 'track_id': f'att_{att.id}',
            'is_local_cover': True, 'is_local_file': True,
        }
    except BaseException:
        _busy_paths.discard(path_key(local_path))
        with suppress(OSError): os.remove(local_path)
        raise













async def process_audio_batch(message, vc, attachments):
    gid = message.guild.id
    prepared = []
    notice = None
    try:
        busy = vc.is_playing() or vc.is_paused() or gid in active_tracks
        if len(attachments) > QUEUE_LIMIT - len(queues.get(gid, [])) + (0 if busy else 1):
            await message.channel.send(embed=create_error_embed(
                f"Черга заповнена! Максимум {QUEUE_LIMIT} треків"), delete_after=10)
            return
        for att in attachments:
            if not request_is_current(gid) or not vc.is_connected():
                return
            try:
                prepared.append(await prepare_audio_attachment(message, att))
            except (ValueError, RuntimeError, aiohttp.ClientError, OSError, TimeoutError) as error:
                text = str(error) if isinstance(error, ValueError) else 'Не вдалося завантажити або обробити аудіофайл. Спробуйте пізніше.'
                try:
                    await message.channel.send(embed=create_error_embed(
                        f'{discord.utils.escape_markdown(attachment_display_name(att)[:150])}: {text}'), delete_after=10)
                except (discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                    log.warning('Не вдалося надіслати попередження про відхилення файла %s', att.id)
                log.info('Файл %s відхилено: %s', att.id, error, extra={'media_detail': True})
        if not prepared or not request_is_current(gid) or not vc.is_connected():
            return
        busy = vc.is_playing() or vc.is_paused() or gid in active_tracks
        queue = queues.setdefault(gid, [])
        available = QUEUE_LIMIT - len(queue) + (0 if busy else 1)
        if len(prepared) > available:
            await message.channel.send(embed=create_error_embed(
                f"Черга заповнена! Максимум {QUEUE_LIMIT} треків"), delete_after=10)
            return

        notice = asyncio.get_running_loop().create_future()
        for track in prepared:
            track['_batch_notice'] = notice
            claim_track(gid, vc, track)


        if not busy:
            start_track(message.guild, vc, message.channel, prepared[0])
        await safe_delete(message)
        icon = get_platform_icon(COLOR_ATTACHMENT)
        embed = discord.Embed(title=f'{icon} Додано треків: {len(prepared)}', color=COLOR_ATTACHMENT)
        embed.description = '\n'.join(
            f"{i}. {discord.utils.escape_markdown(t['title'][:500])} - `{t['duration_str']}`"
            for i, t in enumerate(prepared, 1))
        embed.set_footer(text=f"✚ Замовив: {message.author.name}", icon_url=message.author.display_avatar.url)
        try:
            async with asyncio.timeout(15):
                reply = await message.channel.send(embed=embed)
            notice.set_result(reply)
        except (discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
            log.warning('Не вдалося надіслати сповіщення про додавання пакета файлів')
        finally:
            if not notice.done():
                notice.set_result(None)
        for track in prepared:
            await save_user_stat(gid, message.author.id)
    finally:

        if notice is not None and not notice.done():
            notice.set_result(None)

        for track in prepared:
            path = track['url']
            _busy_paths.discard(path_key(path))
            if path_key(path) not in protected_paths():
                with suppress(OSError): os.remove(path)


@guard_request
async def process_auto_link(message: discord.Message):
    guild_id = message.guild.id
    query = message.content.strip().strip('<>')
    attachments = audio_attachments(message)
    if len(attachments) > MAX_AUDIO_ATTACHMENTS:
        await message.channel.send(embed=create_error_embed(
            f"В одному повідомленні дозволено максимум {MAX_AUDIO_ATTACHMENTS} аудіофайлів"), delete_after=10)
        return

    if guild_id not in queues:
        queues[guild_id] = []

    QUEUE_LIMIT = 10
    if len(queues[guild_id]) >= QUEUE_LIMIT:
        now = time.monotonic()
        if now - last_queue_warning_time.get(guild_id, 0) > 15:
            embed = create_error_embed(f"Черга заповнена! Максимум {QUEUE_LIMIT} треків")
            await message.channel.send(embed=embed, delete_after=10)
            last_queue_warning_time[guild_id] = now
        return


    voice = getattr(message.author, 'voice', None)
    if not voice or not voice.channel:
        await message.channel.send(embed=create_error_embed("Щоб додати трек, приєднайтеся до голосового каналу!"), delete_after=10)
        return
    user_vc = voice.channel
    if guild_id in active_tracks and (not message.guild.voice_client or not message.guild.voice_client.is_connected()):
        request_music_recovery(message.guild, message.guild.voice_client, message.channel)
        await message.channel.send(embed=create_warning_embed('Відновлюю з’єднання. Чергу збережено. Повторіть додавання після підключення.'), delete_after=10)
        return
    if guild_id in active_tracks and active_tracks[guild_id].pop('_recovery_waiting', False):
        request_music_recovery(message.guild, message.guild.voice_client, message.channel)
    connect_lock = guild_lock(guild_id, 'connect')
    async with connect_lock:
        bot_vc = message.guild.voice_client
        if bot_vc and bot_vc.is_connected():
            if bot_vc.channel.id != user_vc.id:
                await message.channel.send(embed=create_error_embed("Бот уже відтворює музику в іншому голосовому каналі!"), delete_after=10)
                return
            vc = bot_vc
        else:
            try:
                vc = await connect_voice_with_retry(user_vc)
                if not request_is_current(guild_id):
                    await vc.disconnect(force=True)
                    return
                manage_disconnect_timer(guild_id, vc, message.channel)
            except Exception:
                log.exception("Підключення до голосового каналу за посиланням із чату")
                embed_err = create_error_embed("Не вдалося підключитися до вашого голосового каналу!")
                await message.channel.send(embed=embed_err, delete_after=10)
                return

    _music_context[guild_id] = (user_vc, message.channel)
    if len(attachments) > 1:
        await process_audio_batch(message, vc, attachments)
        return


    if platform_of(query): query = normalize_query(query)

    track_data = {}
    local_path = None
    try:

        audio_att = attachments[0] if attachments else None

        if audio_att:
            track_data = await prepare_audio_attachment(message, audio_att)
            local_path = track_data['url']
            await safe_delete(message)


        else:
            cached_data = get_from_cache(query)
            if cached_data:

                track_data = cached_data.copy()
                track_data["requester"] = message.author
                track_data["interaction"] = None
                track_data["reply_message"] = None
            else:

                if platform_of(query) == 'sp':
                    title, artist, thumbnail, spotify_dur = await fetch_spotify_meta(query)
                    search_query = f"{artist} - {title}"
                    info = await extract_info(f"ytsearch5:{search_query}", search=False)

                    if not info or 'entries' not in info or not info['entries']:
                        embed_err = create_error_embed("Не вдалося знайти відповідник цього треку на YouTube.")
                        await message.channel.send(embed=embed_err, delete_after=10)
                        return

                    best_entry = info['entries'][0]
                    if spotify_dur > 0:
                        min_diff = float('inf')
                        for ent in info['entries']:
                            yt_dur = duration_of(ent)
                            if abs(yt_dur - spotify_dur) < min_diff:
                                min_diff = abs(yt_dur - spotify_dur)
                                best_entry = ent
                    entry = best_entry

                    if entry.get('is_live'):
                        embed_err = create_error_embed("Прямі трансляції не підтримуються")
                        await message.channel.send(embed=embed_err, delete_after=10)
                        return

                    duration_seconds = duration_of(entry)
                    if duration_seconds > (MAX_VIDEO_DURATION_HOURS * 3600):
                        embed_err = create_error_embed(f"Відео перевищує ліміт у {MAX_VIDEO_DURATION_HOURS} годин, тому його не додано.")
                        await message.channel.send(embed=embed_err, delete_after=10)
                        return

                    minutes, seconds = divmod(duration_seconds, 60)
                    track_data = {
                        "url": entry.get('url'), "webpage_url": query,
                    "source_url": entry.get("webpage_url") or f"https://www.youtube.com/watch?v={entry['id']}",
                    "_resolved_at": time.monotonic(),
                        "title": f"{artist} - {title}", "duration_str": f"{minutes:02}:{seconds:02}",
                        "requester": message.author, "raw_thumbnail_url": thumbnail or entry.get('thumbnail'),
                        "color": COLOR_SPOTIFY, "http_headers": entry.get("http_headers", {}), "reply_message": None, "interaction": None,
                        "track_id": f"sp_{entry.get('id', 'unk')}"
                    }

                    yt_url = f"https://www.youtube.com/watch?v={entry.get('id')}"
                    track_data["_cache_request"] = (query, yt_url, duration_seconds)


                else:
                    is_ytm = platform_of(query) == 'ytm'
                    is_sc = platform_of(query) == 'sc'

                    info = await extract_info(query, search=False)
                    info = first_entry(info)

                    duration_seconds = duration_of(info)
                    if duration_seconds > (MAX_VIDEO_DURATION_HOURS * 3600):
                        embed_err = create_error_embed(f"Трек перевищує ліміт у {MAX_VIDEO_DURATION_HOURS} годин, тому його не додано.")
                        await message.channel.send(embed=embed_err, delete_after=10)
                        return

                    if info.get('is_live'):
                        embed_err = create_error_embed("Прямі трансляції не підтримуються")
                        await message.channel.send(embed=embed_err, delete_after=10)
                        return

                    minutes, seconds = divmod(duration_seconds, 60)
                    color = COLOR_SOUNDCLOUD if is_sc else (COLOR_YTMUSIC if is_ytm else COLOR_YOUTUBE)
                    prefix = "sc_" if is_sc else ("ytm_" if is_ytm else "yt_")

                    track_data = {
                        "url": info.get('url'), "webpage_url": info.get('webpage_url', query),
                        "source_url": info.get("webpage_url") or query, "_resolved_at": time.monotonic(),
                        "title": info.get('title', 'Без назви'), "duration_str": f"{minutes:02}:{seconds:02}",
                        "requester": message.author, "raw_thumbnail_url": info.get('thumbnail'),
                        "color": color, "http_headers": info.get('http_headers', {}),
                        "reply_message": None, "interaction": None, "track_id": f"{prefix}{info.get('id', 'unk')}"
                    }

                    if not is_sc:
                        track_data['_cache_request'] = (query, track_data['source_url'], duration_seconds)


        is_busy = claim_track(guild_id, vc, track_data)
        if is_busy is None:
            await release_track_files(track_data)
            return

        if is_busy:
            icon = get_platform_icon(track_data['color'])
            embed_add = discord.Embed(
                title=f"{icon} Трек додано",
                color=track_data['color']
            )


            if track_data.get('is_local_file'):
                embed_add.description = f"{discord.utils.escape_markdown(track_data['title'])} - `{track_data['duration_str']}`"
            else:
                embed_add.description = f"**[{track_data['title']}]({track_data['webpage_url']})** - `{track_data['duration_str']}`"


            embed_add.set_footer(text=f"✚ Замовив: {message.author.name}", icon_url=message.author.display_avatar.url)


            try:
                reply_msg = await message.channel.send(embed=embed_add)
                if any(t is track_data for t in queues.get(guild_id, [])):
                    track_data['reply_message'] = reply_msg
            except discord.HTTPException:
                log.exception('Не вдалося надіслати сповіщення про додавання')
            await save_user_stat(guild_id, message.author.id)
        else:

            active_tracks[guild_id] = track_data
            start_track(message.guild, vc, message.channel, track_data)
            await save_user_stat(guild_id, message.author.id)

    except Exception as e:
        if await send_youtube_access_error(e, channel=message.channel):
            return
        error_msg = terminal_media_error(e)


        if audio_att and isinstance(e, ValueError):
            friendly_text = str(e)
        elif "Sign in to confirm your age" in error_msg:
            friendly_text = "YouTube заблокував цей трек через вікові обмеження (18+)"
        elif "Video unavailable" in error_msg:
            friendly_text = "Відео недоступне. Можливо, його видалено або приховано."
        elif "copyright infringement" in error_msg or "Copyright claim" in error_msg:
            friendly_text = "Відео заблоковано через порушення авторських прав"
        elif "Private video" in error_msg:
            friendly_text = "Це приватне відео. Автор обмежив доступ."
        elif "not available in your country" in error_msg or "country restriction" in error_msg.lower():
            friendly_text = "Відео заблоковано в країні, де працює сервер бота."
        elif "members-only" in error_msg.lower() or "Join this channel" in error_msg:
            friendly_text = "Відео доступне лише платним спонсорам каналу"
        elif "Premium members only" in error_msg:
            friendly_text = "Відео доступне лише підписникам YouTube Premium"
        elif "Account has been terminated" in error_msg:
            friendly_text = "Канал автора відео видалено або заблоковано назавжди"
        elif "HTTP Error 404" in error_msg or "Not Found" in error_msg:
            friendly_text = "Сторінку не знайдено (помилка 404). Перевірте, чи посилання веде на окремий трек."
        elif "Unable to download webpage" in error_msg or "timed out" in error_msg.lower() or "Connection reset" in error_msg:
            friendly_text = "YouTube або Spotify не відповіли вчасно. Надішліть посилання ще раз."
        elif "Requested format is not available" in error_msg:
            friendly_text = "Не вдалося отримати аудіодоріжку з відео (помилка формату)"
        else:

            friendly_text = f"Помилка обробки посилання:\n`{error_msg[:500]}`"

        embed_err = create_error_embed(friendly_text)
        await message.channel.send(embed=embed_err, delete_after=10)
        print(f"Помилка автоматичного розбору посилання: {e}")
    finally:
        if local_path:
            _busy_paths.discard(path_key(local_path))
            if path_key(local_path) not in protected_paths():
                with suppress(OSError): os.remove(local_path)


# =================================================================

# =================================================================
@bot.event
async def on_message(message: discord.Message):

    if not message.guild or message.author.bot or not ENABLE_AUTO_PLAY_CHANNEL:
        await bot.process_commands(message)
        return


    if message.channel.id == AUTO_PLAY_CHANNEL_ID:
        query = message.content.strip().strip('<>')





        attachments = audio_attachments(message)
        is_audio_file = bool(attachments)
        if len(attachments) > MAX_AUDIO_ATTACHMENTS:
            await message.channel.send(embed=create_error_embed(
                f"В одному повідомленні дозволено максимум {MAX_AUDIO_ATTACHMENTS} аудіофайлів"), delete_after=10)
            return

        valid_patterns = ['youtube.com', 'youtu.be', 'music.youtube.com', 'soundcloud.com', 'open.spotify.com', 'spotify.link']
        is_link = (query.startswith('http://') or query.startswith('https://'))
        is_supported_platform = platform_of(query) is not None


        if not is_audio_file and not (is_link and is_supported_platform):
            await bot.process_commands(message)
            return

        if is_audio_file or (is_link and is_supported_platform):
            error_text = None


            if is_link:
                if platform_of(query) == 'sp':
                    if any(x in query for x in ['/playlist/', '/album/', '/show/', '/episode/', '/user/', '/artist/']):
                        error_text = "Для Spotify дозволено лише посилання на окремі треки"
                elif platform_of(query) in ('yt', 'ytm'):
                    if 'youtube.com/playlist' in query:
                        error_text = "Для YouTube та YouTube Music дозволено лише посилання на окремі треки"
                    elif '/shorts/' in query:
                        error_text = "YouTube Shorts не підтримуються"
                elif platform_of(query) == 'sc':
                    if '/sets/' in query:
                        error_text = "Для SoundCloud дозволено лише посилання на окремі треки"





            if error_text:
                embed_err = create_error_embed(error_text)
                try:
                    err_msg = await message.reply(embed=embed_err)
                    await err_msg.delete(delay=10)
                    await message.delete(delay=10)
                except discord.HTTPException: pass
                return



            user_vc = message.author.voice
            bot_vc = message.guild.voice_client

            if not user_vc:
                embed = create_error_embed("Щоб додати трек, приєднайтеся до голосового каналу!")
                try:
                    err_msg = await message.reply(embed=embed)
                    await err_msg.delete(delay=10)
                    await message.delete(delay=10)
                except discord.HTTPException: pass
                return

            if bot_vc and bot_vc.channel and bot_vc.channel.id != user_vc.channel.id:
                embed = create_error_embed("Бот уже відтворює музику в іншому голосовому каналі!")
                try:
                    err_msg = await message.reply(embed=embed)
                    await err_msg.delete(delay=10)
                    await message.delete(delay=10)
                except discord.HTTPException: pass
                return



            if link_processing_queue.full() or _pending_by_guild[message.guild.id] + len(queues.get(message.guild.id, [])) >= QUEUE_LIMIT:
                now = time.monotonic()
                if now - last_queue_warning_time.get(message.guild.id, 0) > 15:
                    await message.channel.send(embed=create_error_embed(f"Черга заповнена! Максимум {QUEUE_LIMIT} треків"), delete_after=10)
                    last_queue_warning_time[message.guild.id] = now
                return
            session = _sessions.setdefault(message.guild.id, object())

            link_processing_queue.put_nowait((message, session))
            _pending_by_guild[message.guild.id] += 1
            if not is_audio_file:
                with suppress(discord.HTTPException): await message.delete()
            return


    await bot.process_commands(message)


def generate_queue_embed(guild_id: int, user_display_name: str = None) -> discord.Embed:
    if guild_id not in queues or not queues[guild_id]:
        return discord.Embed(description="Черга порожня", color=discord.Color.blue())

    queue_len = len(queues[guild_id])
    total_seconds = 0
    lines = []

    for i, track in enumerate(queues[guild_id], 1):

        m, s = map(int, track['duration_str'].split(':'))
        total_seconds += m * 60 + s


        icon = get_platform_icon(track['color'])
        if track.get('is_local_file'):
            lines.append(f"**[{i}]** - {icon} **{discord.utils.escape_markdown(track['title'])}** ( `{track['duration_str']}` )")
        else:
            lines.append(f"**[{i}]** - {icon} [{track['title']}]({track['webpage_url']}) ( `{track['duration_str']}` )")


    hours = total_seconds // 3600
    minutes = (total_seconds % 3600) // 60
    seconds = total_seconds % 60


    if hours > 0:
        total_time_str = f"{hours}год {minutes}хв {seconds}с"
    elif minutes > 0:
        total_time_str = f"{minutes}хв {seconds}с"
    else:
        total_time_str = f"{seconds}с"


    header = f"**Загальна тривалість:** `{total_time_str}`\n\n"
    description = header + "\n".join(lines)


    if len(description) > 4000:
        description = description[:4000] + "\n... (решта треків не помістилася)"

    embed = discord.Embed(
        title=f"Зараз {queue_len} треків у черзі",
        description=description,
        color=discord.Color.blue()
    )

    if user_display_name:
        embed.set_footer(text=f"Запитав: {user_display_name}")

    return embed



VOTE_NETWORK_ERRORS = (discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError)


def vote_required(count):
    return max(1, math.ceil(count * min(100, max(1, VOTE_SKIP_PERCENT)) / 100))


async def vote_notice(interaction, text, *, warning=True):

    try:
        async with asyncio.timeout(3):
            args = () if warning else (text,)
            kwargs = {'embed': create_warning_embed(text)} if warning else {}
            if interaction.response.is_done():
                await interaction.followup.send(*args, **kwargs, ephemeral=True,
                                                allowed_mentions=discord.AllowedMentions.none())
            else:
                await interaction.response.send_message(*args, **kwargs, ephemeral=True,
                                                       allowed_mentions=discord.AllowedMentions.none())
    except VOTE_NETWORK_ERRORS:
        pass


async def vote_ack(interaction):
    try:
        async with asyncio.timeout(2.5):

            await interaction.response.defer()
        return True
    except VOTE_NETWORK_ERRORS:
        return False


async def delete_vote_message(message):
    if message is None:
        return
    try:
        async with asyncio.timeout(5):
            await message.delete()
    except discord.NotFound:
        pass
    except VOTE_NETWORK_ERRORS as error:

        log.warning('Не вдалося видалити повідомлення голосування: %s', error)
        with suppress(*VOTE_NETWORK_ERRORS):
            async with asyncio.timeout(3):
                await message.edit(view=None)


class SkipVoteView(View):
    def __init__(self, player, vc, initiator, player_message):

        super().__init__(timeout=None)
        self.guild_id = player.guild_id
        self.player = player
        self.track = player.track
        self.vc = vc
        self.channel_id = vc.channel.id
        self.initiator_name = initiator.name
        self.initiator_avatar = str(initiator.display_avatar.url)
        self.player_message_id = player_message.id
        self.voters = {initiator.id: None}
        self.voted_ids = {initiator.id}
        self.message = None
        self.closed = False
        self.force_fallback = False
        self.lock = asyncio.Lock()
        self.timer = None
        self.deadline = time.monotonic() + max(1, VOTE_SKIP_TIMEOUT_SECONDS)
        self.refresh_emojis()

    def refresh_emojis(self):
        self.yes.emoji = player_emoji('vote_yes', self.guild_id, fallback=self.force_fallback)

    def to_components(self):
        self.refresh_emojis()
        return super().to_components()

    def listeners(self):
        if not self.vc.channel or self.vc.channel.id != self.channel_id:
            return set()
        return {m.id for m in self.vc.channel.members if not m.bot}

    def is_current(self):
        return (not self.closed and not _closing
                and _skip_votes.get(self.guild_id) is self
                and time.monotonic() < self.deadline
                and active_tracks.get(self.guild_id) is self.track
                and _player_views.get(self.guild_id) is self.player
                and self.vc.is_connected() and self.vc.channel
                and self.vc.channel.id == self.channel_id
                and (self.vc.is_playing() or self.vc.is_paused()))

    def close_vote(self):

        if self.closed:
            return
        self.closed = True
        if _skip_votes.get(self.guild_id) is self:
            _skip_votes.pop(self.guild_id, None)
        View.stop(self)
        self.voters.clear()
        self.voted_ids.clear()
        if self.timer and self.timer is not asyncio.current_task():
            self.timer.cancel()
        message, self.message = self.message, None
        if message:
            spawn(delete_vote_message(message), name='delete-skip-vote')

    async def expire(self):
        try:
            await asyncio.sleep(max(0, self.deadline - time.monotonic()))
        finally:
            self.close_vote()

    def embed(self, listeners):

        mentions, used = [], 0
        for uid in self.voters:
            mention = f'<@{uid}>'
            if used + len(mention) > 3400:
                mentions.append(f' … і ще {len(self.voters) - len(mentions)}')
                break
            mentions.append(mention)
            used += len(mention) + 2
        embed = discord.Embed(
            title='Розпочато голосування за пропуск треку!',
            description=(f'📊 **Голосів за пропуск:** {len(self.voters)} / {vote_required(len(listeners))}\n\n'
                         f'👥 **Проголосували:** {", ".join(mentions) or "—"}'),
            color=discord.Color.blue())
        embed.set_footer(text=f'✚ Замовив: {self.initiator_name}', icon_url=self.initiator_avatar)
        return embed

    async def message_api(self, callback, **kwargs):

        try:
            return await callback(**kwargs)
        except discord.HTTPException as error:
            if self.force_fallback or error.status != 400 or 'emoji' not in str(error).lower():
                raise
            self.force_fallback = True
            self.refresh_emojis()
            return await callback(**kwargs)

    async def publish(self, player_message):
        try:
            async with self.lock:
                if not self.is_current() or len(self.listeners()) < VOTE_SKIP_MIN_LISTENERS:
                    self.close_vote()
                    return False
                async with asyncio.timeout(8):
                    message = await self.message_api(
                        player_message.reply, embed=self.embed(self.listeners()), view=self,
                        allowed_mentions=discord.AllowedMentions.none(), mention_author=False)

                if not self.is_current() or len(self.listeners()) < VOTE_SKIP_MIN_LISTENERS:
                    self.close_vote()
                    await delete_vote_message(message)
                    return False
                self.message = message
                return True
        except BaseException:
            self.close_vote()
            raise

    async def refresh(self):
        async with self.lock:
            listeners = self.listeners()
            if not self.is_current() or len(listeners) < VOTE_SKIP_MIN_LISTENERS:
                self.close_vote()
                return
            self.voters = {uid: None for uid in self.voters if uid in listeners}
            if self.message:
                try:
                    async with asyncio.timeout(5):
                        await self.message_api(self.message.edit, embed=self.embed(listeners), view=self,
                                               allowed_mentions=discord.AllowedMentions.none())
                except VOTE_NETWORK_ERRORS:
                    self.close_vote()


    @discord.ui.button(emoji='✅', style=discord.ButtonStyle.success, custom_id='btn_vote_yes')
    async def yes(self, interaction: discord.Interaction, button: Button):
        if not await vote_ack(interaction):
            return
        warning = True
        async with self.lock:
            listeners = self.listeners()
            if not self.is_current():
                self.close_vote()
                text = 'Це голосування вже завершено.'
            elif (not interaction.guild or interaction.guild.id != self.guild_id
                  or interaction.user.bot or interaction.user.id not in listeners
                  or not interaction.user.voice or interaction.user.voice.channel is None
                  or interaction.user.voice.channel.id != self.channel_id):
                text = 'Потрібно бути в одному голосовому каналі з ботом'
            elif len(listeners) < VOTE_SKIP_MIN_LISTENERS:
                self.close_vote()
                text = f'Для голосування потрібно щонайменше {VOTE_SKIP_MIN_LISTENERS} учасники в голосовому каналі (без ботів).'
            elif interaction.user.id in self.voted_ids:
                text = 'Ви вже голосували за пропуск цього треку.'
            else:
                self.voters = {uid: None for uid in self.voters if uid in listeners}
                self.voters[interaction.user.id] = None
                self.voted_ids.add(interaction.user.id)
                text = '☑️ Ваш голос за пропуск треку враховано.'
                warning = False
                if len(self.voters) >= vote_required(len(listeners)):

                    self.close_vote()
                    self.track['_skip_requested'] = True
                    self.vc.stop()
                elif self.message:
                    try:
                        async with asyncio.timeout(5):
                            await self.message_api(self.message.edit, embed=self.embed(listeners), view=self,
                                                   allowed_mentions=discord.AllowedMentions.none())
                    except VOTE_NETWORK_ERRORS:
                        self.close_vote()
                        text = 'Не вдалося оновити голосування. Його закрито. Спробуйте знову.'
                        warning = True
        await vote_notice(interaction, text, warning=warning)


async def start_skip_vote(player, interaction):
    if not await vote_ack(interaction):
        return
    vc = interaction.guild.voice_client if interaction.guild else None
    if (not vc or interaction.guild.id != player.guild_id or not vc.channel
            or interaction.user.bot or not interaction.user.voice
            or not interaction.user.voice.channel or interaction.user.voice.channel.id != vc.channel.id):
        return await vote_notice(interaction, 'Потрібно бути в одному голосовому каналі з ботом')
    if (active_tracks.get(player.guild_id) is not player.track
            or _player_views.get(player.guild_id) is not player
            or not (vc.is_playing() or vc.is_paused())):
        return await vote_notice(interaction, 'Цей трек уже завершився.')
    listeners = {m.id for m in vc.channel.members if not m.bot}
    if interaction.user.id not in listeners:
        return await vote_notice(interaction, 'Потрібно бути в одному голосовому каналі з ботом')
    if len(listeners) < VOTE_SKIP_MIN_LISTENERS:
        return await vote_notice(interaction, f'Для голосування потрібно щонайменше {VOTE_SKIP_MIN_LISTENERS} учасники в голосовому каналі.')
    existing = _skip_votes.get(player.guild_id)
    if existing and existing.is_current():
        return await vote_notice(interaction, 'Голосування вже триває. Натисніть зелену кнопку під ним.')
    if existing:
        existing.close_vote()

    vote = SkipVoteView(player, vc, interaction.user, interaction.message)
    _skip_votes[player.guild_id] = vote
    vote.timer = spawn(vote.expire(), name='skip-vote-timeout')
    try:
        if not await vote.publish(interaction.message):
            return await vote_notice(interaction, 'Цей трек або голосування вже завершилися.')

        if vote.is_current() and len(vote.voters) >= vote_required(len(vote.listeners())):
            vote.close_vote()
            vote.track['_skip_requested'] = True
            vc.stop()
    except VOTE_NETWORK_ERRORS as error:
        vote.close_vote()
        log.warning('Не вдалося надіслати голосування за пропуск: %s', error)
        await vote_notice(interaction, 'Не вдалося надіслати голосування у відповідь на панель. Перевірте дозволи бота і спробуйте ще раз.')



class PlayerView(View):
    def __init__(self, guild_id):
        super().__init__(timeout=None)
        self.guild_id = guild_id
        self.track = active_tracks.get(guild_id)
        self.is_processing = False
        self.paused = bool(self.track and self.track.get('_paused'))
        self.force_fallback = False
        self.refresh_emojis()

    def refresh_emojis(self, paused=None):
        if paused is not None:
            self.paused = paused
        names = {'btn_pause': 'play' if self.paused else 'pause', 'btn_skip': 'skip',
                 'btn_stop': 'stop', 'btn_add_queue': 'repeat', 'btn_queue': 'queue',
                 'btn_vote_skip': 'vote_skip'}
        for button in self.children:
            if button.custom_id in names:
                button.emoji = player_emoji(names[button.custom_id], self.guild_id, fallback=self.force_fallback)
                if button.custom_id == 'btn_pause':
                    button.label = 'Продовжити?' if self.paused else None
                    button.style = discord.ButtonStyle.success if self.paused else discord.ButtonStyle.primary

    def to_components(self):
        self.refresh_emojis()
        return super().to_components()

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if not interaction.guild or active_tracks.get(self.guild_id) is not self.track or _player_views.get(self.guild_id) is not self:
            with suppress(discord.HTTPException): await interaction.response.defer()
            return False
        vc = interaction.guild.voice_client
        context = _music_context.get(self.guild_id)
        channel = vc.channel if vc and vc.channel else (context[0] if context else None)
        if not channel or not interaction.user.voice or not interaction.user.voice.channel or interaction.user.voice.channel.id != channel.id:
            await interaction.response.send_message(
                embed=create_warning_embed("Потрібно бути в одному голосовому каналі з ботом"),
                ephemeral=True
            )
            return False
        return True

    async def _check_lock(self, interaction: discord.Interaction) -> bool:
        if active_tracks.get(self.guild_id) is not self.track:
            with suppress(discord.HTTPException): await interaction.response.defer()
            return False
        if self.is_processing:
            try:
                await interaction.response.send_message(
                    embed=create_warning_embed("Дочекайтеся завершення попередньої дії."),
                    ephemeral=True
                )
            except discord.HTTPException: pass
            return False
        self.is_processing = True
        return True

    async def _check_track_owner(self, interaction: discord.Interaction) -> bool:


        if not await self.interaction_check(interaction):
            return False
        requester_id = getattr(self.track.get('requester'), 'id', None)
        member = interaction.user
        perms = member.guild_permissions

        moderator = any(getattr(perms, name, False) for name in (
            'administrator', 'manage_guild', 'manage_roles', 'kick_members',
            'ban_members', 'moderate_members', 'move_members'))
        if member.id == requester_id or member.id == interaction.guild.owner_id or moderator:
            return True
        await vote_notice(interaction,
            'Пропустити трек або зупинити бота може лише замовник поточного треку, '
            'модератор або власник сервера. Ви можете розпочати голосування за пропуск.')
        return False

    @discord.ui.button(emoji="⏸️", style=discord.ButtonStyle.primary, custom_id="btn_pause")
    async def pause_resume(self, interaction: discord.Interaction, button: Button):
        if not await self._check_lock(interaction): return
        try:
            vc = interaction.guild.voice_client
            if not vc:
                try: await interaction.response.defer()
                except discord.HTTPException: pass
                return

            if vc.is_playing():
                vc.pause()
                self.track['_paused'] = True
                self.track['_paused_at'] = time.monotonic()
                cancel_timer(disconnect_timers, self.guild_id)

                self.refresh_emojis(True)
                button.label = "Продовжити?"
                button.style = discord.ButtonStyle.success
                with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                    async with asyncio.timeout(3):
                        await player_api(interaction.response.edit_message, view=self)


                with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                    async with asyncio.timeout(3):
                        await update_player_ui(self.guild_id, vc, is_paused=True)


                if self.guild_id in disconnect_timers:
                    disconnect_timers[self.guild_id].cancel()

            elif vc.is_paused():
                self.track['_paused'] = False
                cancel_timer(disconnect_timers, self.guild_id)
                if (time.monotonic() - self.track.get('_paused_at', time.monotonic()) > STREAM_REFRESH_SECONDS
                        and str(self.track.get('url', '')).startswith(('http://', 'https://'))):

                    self.track['_restart_requested'] = True
                    self.track['_resolved_at'] = 0
                    vc.stop()
                    request_music_recovery(interaction.guild, vc, interaction.channel)
                    with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                        async with asyncio.timeout(3):
                            await interaction.response.defer()
                    return
                vc.resume()

                self.refresh_emojis(False)
                button.label = None
                button.style = discord.ButtonStyle.primary
                with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                    async with asyncio.timeout(3):
                        await player_api(interaction.response.edit_message, view=self)


                with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                    async with asyncio.timeout(3):
                        await update_player_ui(self.guild_id, vc, is_paused=False)

                if self.guild_id in disconnect_timers:
                    disconnect_timers[self.guild_id].cancel()
            else:
                try: await interaction.response.defer()
                except discord.HTTPException: pass
        finally:
            self.is_processing = False


    @discord.ui.button(emoji="⏭️", style=discord.ButtonStyle.primary, custom_id="btn_skip")
    async def skip(self, interaction: discord.Interaction, button: Button):
        if not await self._check_track_owner(interaction): return
        if not await self._check_lock(interaction): return
        try:

            vc = interaction.guild.voice_client
            self.track['_skip_requested'] = True
            if vc and (vc.is_playing() or vc.is_paused()):
                vc.stop()
            await play_next(None, interaction.guild, vc, interaction.channel, expected=self.track)


            try: await interaction.response.defer()
            except (discord.HTTPException, aiohttp.ClientConnectionError, OSError, TimeoutError) as error:
                log.warning('Не вдалося підтвердити натискання кнопки пропуску: %s', error)
        finally:
            self.is_processing = False

    @discord.ui.button(emoji="🔁", style=discord.ButtonStyle.primary, custom_id="btn_add_queue")
    async def add_to_queue(self, interaction: discord.Interaction, button: Button):
        if not await self._check_lock(interaction): return
        try:
            guild_id = self.guild_id
            if guild_id not in queues: queues[guild_id] = []

            QUEUE_LIMIT = 10
            if len(queues[guild_id]) >= QUEUE_LIMIT:
                await send_reply(interaction, embed=create_warning_embed(f"Черга заповнена. Максимум {QUEUE_LIMIT} треків."), ephemeral=True)
                return

            current_track = active_tracks.get(guild_id)
            if not current_track:
                await send_reply(interaction, embed=create_warning_embed("Відтворення зараз зупинено."), ephemeral=True)
                return

            new_track = {k: v for k, v in current_track.items() if k != 'cover_path' and not k.startswith('_')}
            new_track['requester'] = interaction.user
            new_track['interaction'] = None
            new_track['reply_message'] = None
            queues[guild_id].append(new_track)

            icon = get_platform_icon(new_track['color'])
            embed_add = discord.Embed(
                title=f"{icon} Трек додано повторно [✚]",
                color=new_track['color']
            )

            if new_track.get('is_local_file'):
                embed_add.description = f"{discord.utils.escape_markdown(new_track['title'])} - `{new_track['duration_str']}`"
            else:
                embed_add.description = f"**[{new_track['title']}]({new_track['webpage_url']})** - `{new_track['duration_str']}`"

            embed_add.set_footer(text=f"✚ Замовив: {interaction.user.name}", icon_url=interaction.user.display_avatar.url)


            if not interaction.response.is_done(): await interaction.response.defer()
            await save_user_stat(interaction.guild.id, interaction.user.id)


            reply_msg = await send_reply(interaction, embed=embed_add)
            if any(t is new_track for t in queues.get(guild_id, [])):
                new_track['reply_message'] = reply_msg

        finally:
            self.is_processing = False


    @discord.ui.button(emoji="📜", style=discord.ButtonStyle.secondary, custom_id="btn_queue", row=0)
    async def show_queue(self, interaction: discord.Interaction, button: Button):
        if not await self._check_lock(interaction): return
        try:

            embed = generate_queue_embed(self.guild_id, None)
            await send_reply(interaction, embed=embed, ephemeral=True)
        finally:
            self.is_processing = False


    @discord.ui.button(emoji="🗳️", style=discord.ButtonStyle.secondary, custom_id="btn_vote_skip", row=0)
    async def vote_skip(self, interaction: discord.Interaction, button: Button):
        await start_skip_vote(self, interaction)

    @discord.ui.button(emoji="⛔", style=discord.ButtonStyle.danger, custom_id="btn_stop", row=1)
    async def stop(self, interaction: discord.Interaction, button: Button):
        if not await self._check_track_owner(interaction): return
        if not await self._check_lock(interaction): return
        try:
            vc = interaction.guild.voice_client
            if vc or self.guild_id in active_tracks:

                if vc and (vc.is_playing() or vc.is_paused()):
                    vc.stop()


                cleanup_guild_data(self.guild_id)


                try: await interaction.response.defer()
                except discord.HTTPException: pass


                if vc:
                    with suppress(discord.HTTPException, aiohttp.ClientError, OSError, TimeoutError):
                        async with asyncio.timeout(5):
                            await vc.disconnect(force=True)


                try: await interaction.message.delete()
                except discord.HTTPException: pass

                embed = discord.Embed(
                    title="🛑 Відтворення завершено",
                    color=discord.Color.blue()
                )

                embed.set_footer(text=f"✚ Замовив: {interaction.user.name}", icon_url=interaction.user.display_avatar.url)


                await interaction.channel.send(embed=embed)

            else:
                try: await interaction.response.defer()
                except discord.HTTPException: pass
        finally:
            self.is_processing = False



@bot.event
async def on_guild_emojis_update(guild, before, after):

    relevant = {value[0] for value in PLAYER_EMOJIS.values()}
    if not relevant.intersection({e.id for e in before} | {e.id for e in after}):
        return
    for gid in list(_player_views):
        server = bot.get_guild(gid)
        vc = server.voice_client if server else None
        if vc and vc.is_connected():
            await update_player_ui(gid, vc, vc.is_paused())
    for vote in list(_skip_votes.values()):
        await vote.refresh()


def forget_deleted_messages(guild_id, message_ids):
    panel = active_players.get(guild_id)
    if panel and panel.id in message_ids:
        active_players.pop(guild_id)
        retire_view(guild_id)

    vote = _skip_votes.get(guild_id)
    if vote and (vote.player_message_id in message_ids
                 or (vote.message and vote.message.id in message_ids)):
        vote.close_vote()


@bot.event
async def on_raw_message_delete(payload):
    forget_deleted_messages(payload.guild_id, (payload.message_id,))


@bot.event
async def on_raw_bulk_message_delete(payload):
    forget_deleted_messages(payload.guild_id, payload.message_ids)


@bot.event
async def on_voice_state_update(member, before, after):
    if bot.user and member.id == bot.user.id and after.channel is not None:
        gid = member.guild.id
        context = _music_context.get(gid)
        if context:
            _music_context[gid] = (after.channel, context[1])
        if before.channel is not None and before.channel.id != after.channel.id:

            cancel_timer(alone_timers, gid)
            if gid in _recoveries:
                cancel_timer(_recoveries, gid)
                request_music_recovery(member.guild, member.guild.voice_client)
    vote = _skip_votes.get(member.guild.id)
    if vote and before.channel != after.channel:
        if bot.user and member.id == bot.user.id:
            vote.close_vote()
        elif not member.bot and any(c and c.id == vote.channel_id for c in (before.channel, after.channel)):

            if before.channel and before.channel.id == vote.channel_id:
                vote.voters.pop(member.id, None)
            await vote.refresh()

    if bot.user and member.id == bot.user.id and before.channel is not None and after.channel is None:
        guild_id = member.guild.id
        current_vc = member.guild.voice_client
        if current_vc and current_vc.is_connected() and current_vc.channel:
            return
        if guild_id in active_tracks and not _closing:
            request_music_recovery(member.guild, current_vc)
            return
        message = active_players.get(guild_id)
        cleanup_guild_data(guild_id)
        await safe_delete(message)
        await force_save_track_cache()
        return


    vc = member.guild.voice_client if member.guild else None
    if vc and vc.channel:

        humans = [m for m in vc.channel.members if not m.bot]
        guild_id = member.guild.id

        if len(humans) == 0:

            if guild_id not in alone_timers:
                async def alone_disconnect():

                    try:
                        await asyncio.sleep(DISCONNECT_TIMEOUT_MINUTES * 60)
                        if vc and vc.is_connected() and vc.channel and not any(not m.bot for m in vc.channel.members):

                            message = active_players.get(guild_id)
                            cleanup_guild_data(guild_id)
                            await vc.disconnect(force=True)
                            await safe_delete(message)
                    finally:
                        if alone_timers.get(guild_id) is asyncio.current_task():
                            alone_timers.pop(guild_id, None)

                alone_timers[guild_id] = spawn(alone_disconnect(), name='alone-disconnect')
        else:

            if guild_id in alone_timers:
                alone_timers[guild_id].cancel()
                del alone_timers[guild_id]


@bot.tree.command(name="play", description="Увімкнути музику (YouTube, YouTube Music, Spotify, SoundCloud)")
@app_commands.describe(query="Пряме посилання на трек або відео")
@app_commands.guild_only()
@guard_request
async def play(interaction: discord.Interaction, query: str):
    query = query.strip().strip('<>')

    if not query.startswith('http://') and not query.startswith('https://'):
        return await send_reply(interaction, embed=create_error_embed("Дозволено лише прямі посилання на треки"), ephemeral=True)

    if not platform_of(query):
        return await send_reply(interaction, embed=create_error_embed("Дозволено лише посилання на Spotify, SoundCloud, YouTube та YouTube Music"), ephemeral=True)

    if platform_of(query) == 'sp':
        if any(x in query for x in ['/playlist/', '/album/', '/show/', '/episode/', '/user/', '/artist/']):
            return await send_reply(interaction, embed=create_error_embed("Для Spotify дозволено лише посилання на окремі треки"), ephemeral=True)
    elif platform_of(query) in ('yt', 'ytm'):
        if 'youtube.com/playlist' in query:
            return await send_reply(interaction, embed=create_error_embed("Для YouTube та YouTube Music дозволено лише посилання на окремі треки"), ephemeral=True)
        if '/shorts/' in query:
            return await send_reply(interaction, embed=create_error_embed("YouTube Shorts не підтримуються"), ephemeral=True)
    elif platform_of(query) == 'sc':
        if '/sets/' in query:
            return await send_reply(interaction, embed=create_error_embed("Для SoundCloud дозволено лише посилання на окремі треки"), ephemeral=True)
    else:
        return await send_reply(interaction, embed=create_error_embed("Дозволено лише посилання на Spotify, SoundCloud, YouTube та YouTube Music"), ephemeral=True)


    vc = await get_or_connect_vc(interaction)
    if not vc: return


    guild_id = interaction.guild.id
    if guild_id not in queues:
        queues[guild_id] = []

    QUEUE_LIMIT = 10
    if len(queues[guild_id]) >= QUEUE_LIMIT:
        return await send_reply(interaction, embed=create_error_embed(f"Черга заповнена. Максимум {QUEUE_LIMIT} треків"), ephemeral=True)


    if not interaction.response.is_done():
        await interaction.response.defer(ephemeral=False)


    query = normalize_query(query)

    track_data = {}

    try:
        cached_data = get_from_cache(query)
        if cached_data:

            track_data = cached_data.copy()
            track_data["requester"] = interaction.user
            track_data["interaction"] = interaction
            track_data["reply_message"] = None
        else:
            if platform_of(query) == 'sp':
                title, artist, thumbnail, spotify_dur = await fetch_spotify_meta(query)
                search_query = f"{artist} - {title}"
                info = await extract_info(f"ytsearch5:{search_query}", search=False)

                if not info or 'entries' not in info or not info['entries']:
                    raise Exception("Не вдалося знайти відповідник треку на YouTube.")

                best_entry = info['entries'][0]
                if spotify_dur > 0:
                    min_diff = float('inf')
                    for ent in info['entries']:
                        yt_dur = duration_of(ent)
                        if abs(yt_dur - spotify_dur) < min_diff:
                            min_diff = abs(yt_dur - spotify_dur)
                            best_entry = ent
                entry = best_entry

                if entry.get('is_live'):
                    return await send_reply(interaction, embed=create_error_embed("Прямі трансляції не підтримуються"))

                if duration_of(entry) > MAX_VIDEO_DURATION_HOURS * 3600:
                    return await send_reply(interaction, embed=create_error_embed(f"Відео задовге! Максимальна тривалість: {MAX_VIDEO_DURATION_HOURS} годин"), ephemeral=True)
                minutes, seconds = divmod(duration_of(entry), 60)

                track_data = {
                    "url": entry.get('url'), "webpage_url": query,
                    "source_url": entry.get("webpage_url") or f"https://www.youtube.com/watch?v={entry['id']}",
                    "_resolved_at": time.monotonic(),
                    "title": f"{artist} - {title}", "duration_str": f"{minutes:02}:{seconds:02}",
                    "requester": interaction.user, "raw_thumbnail_url": thumbnail or entry.get('thumbnail'),
                    "color": COLOR_SPOTIFY, "http_headers": entry.get('http_headers', {}),
                    "reply_message": None, "interaction": None, "track_id": f"sp_{entry.get('id', 'unk')}"
                }

                yt_url = f"https://www.youtube.com/watch?v={entry.get('id')}"
                track_data["_cache_request"] = (query, yt_url, duration_of(entry))
            else:
                is_url = query.startswith('http')
                is_ytm = platform_of(query) == 'ytm'
                is_sc = platform_of(query) == 'sc'

                info = await extract_info(query, search=not is_url)
                info = first_entry(info)

                duration_seconds = duration_of(info)
                if duration_seconds > (MAX_VIDEO_DURATION_HOURS * 3600):
                    embed_err = create_error_embed(f"Відео задовге! Максимальна тривалість: {MAX_VIDEO_DURATION_HOURS} годин")
                    return await send_reply(interaction, embed=embed_err, ephemeral=True)

                if info.get('is_live'):
                    return await send_reply(interaction, embed=create_error_embed("Прямі трансляції не підтримуються"))

                minutes, seconds = divmod(duration_seconds, 60)
                color = COLOR_SOUNDCLOUD if is_sc else (COLOR_YTMUSIC if is_ytm else COLOR_YOUTUBE)
                prefix = "sc_" if is_sc else ("ytm_" if is_ytm else "yt_")

                track_data = {
                    "url": info.get('url'), "webpage_url": info.get('webpage_url', query),
                        "source_url": info.get("webpage_url") or query, "_resolved_at": time.monotonic(),
                    "title": info.get('title', 'Без назви'), "duration_str": f"{minutes:02}:{seconds:02}",
                    "requester": interaction.user, "raw_thumbnail_url": info.get('thumbnail'),
                    "color": color, "http_headers": info.get('http_headers', {}),
                    "reply_message": None, "interaction": None, "track_id": f"{prefix}{info.get('id', 'unk')}"
                }

                if not is_sc:
                    track_data['_cache_request'] = (query, track_data['source_url'], duration_seconds)


        is_busy = claim_track(guild_id, vc, track_data)
        if is_busy is None:
            await release_track_files(track_data)
            return

        if is_busy:
            icon = get_platform_icon(track_data['color'])
            embed_add = discord.Embed(
                title=f"{icon} Трек додано",
                color=track_data['color']
            )

            embed_add.description = f"**[{track_data['title']}]({track_data['webpage_url']})** - `{track_data['duration_str']}`"
            embed_add.set_footer(text=f"✚ Замовив: {interaction.user.name}", icon_url=interaction.user.display_avatar.url)

            try:
                reply_msg = await send_reply(interaction, embed=embed_add)
                if any(t is track_data for t in queues.get(guild_id, [])):
                    track_data['reply_message'] = reply_msg
            except discord.HTTPException:
                log.exception('Не вдалося надіслати сповіщення про додавання')
            await save_user_stat(interaction.guild.id, interaction.user.id)
        else:
            track_data['interaction'] = interaction

            active_tracks[guild_id] = track_data
            start_track(interaction.guild, vc, interaction.channel, track_data)
            await save_user_stat(interaction.guild.id, interaction.user.id)

    except Exception as e:
        if await send_youtube_access_error(e, interaction=interaction):
            return
        error_msg = terminal_media_error(e)


        if "Sign in to confirm your age" in error_msg:
            friendly_text = "YouTube заблокував цей трек через вікові обмеження (18+)"
        elif "Video unavailable" in error_msg:
            friendly_text = "Відео недоступне. Можливо, його видалено або приховано."
        elif "copyright infringement" in error_msg or "Copyright claim" in error_msg:
            friendly_text = "Відео заблоковано через порушення авторських прав"
        elif "Private video" in error_msg:
            friendly_text = "Це приватне відео. Автор обмежив доступ."
        elif "not available in your country" in error_msg or "country restriction" in error_msg.lower():
            friendly_text = "Відео заблоковано в країні, де працює сервер бота."
        elif "members-only" in error_msg.lower() or "Join this channel" in error_msg:
            friendly_text = "Відео доступне лише платним спонсорам каналу"
        elif "Premium members only" in error_msg:
            friendly_text = "Відео доступне лише підписникам YouTube Premium"
        elif "Account has been terminated" in error_msg:
            friendly_text = "Канал автора відео видалено або заблоковано назавжди"
        elif "HTTP Error 404" in error_msg or "Not Found" in error_msg:
            friendly_text = "Сторінку не знайдено (помилка 404). Перевірте, чи посилання веде на окремий трек."
        elif "Unable to download webpage" in error_msg or "timed out" in error_msg.lower() or "Connection reset" in error_msg:
            friendly_text = "YouTube або Spotify не відповіли вчасно. Надішліть посилання ще раз."
        elif "Requested format is not available" in error_msg:
            friendly_text = "Не вдалося отримати аудіодоріжку з відео (помилка формату)"
        else:
            friendly_text = f"Помилка під час обробки посилання:\n`{error_msg[:500]}`"

        await send_reply(interaction, embed=create_error_embed(friendly_text), ephemeral=True)
        print(f"Помилка завантаження: {e}")

@bot.tree.command(name="playlist", description="Показати поточну чергу треків")
@app_commands.guild_only()
async def show_playlist(interaction: discord.Interaction):
    try: await interaction.response.defer(ephemeral=False)
    except discord.HTTPException: pass

    embed = generate_queue_embed(interaction.guild.id, interaction.user.display_name)
    await send_reply(interaction, embed=embed)

@bot.event
async def on_ready():
    print(f"Бот {bot.user} готовий до роботи!")
    for gid in list(active_tracks):
        guild = bot.get_guild(gid)
        if guild and (not guild.voice_client or not guild.voice_client.is_connected()
                      or not (guild.voice_client.is_playing() or guild.voice_client.is_paused())):
            active_tracks[gid].pop('_recovery_waiting', None)
            request_music_recovery(guild, guild.voice_client)






@bot.event
async def on_resumed():

    for gid in list(active_tracks):
        guild = bot.get_guild(gid)
        if guild and active_tracks[gid].pop('_recovery_waiting', False):
            request_music_recovery(guild, guild.voice_client)


@bot.event
async def on_guild_remove(guild):
    cleanup_guild_data(guild.id)

if __name__ == "__main__":
    configure_logging()
    token = os.getenv('DISCORD_TOKEN')
    if not token:
        raise SystemExit('DISCORD_TOKEN відсутній у 2token.env')
    if not shutil.which('ffmpeg') or not shutil.which('ffprobe'):
        raise SystemExit('Встановіть FFmpeg і ffprobe та додайте їх до PATH')
    if not (os.getenv('YTDLP_JS_RUNTIME') or shutil.which('deno') or shutil.which('node')):
        log.warning('Для YouTube потрібен Deno >= 2.3 або Node >= 22 і yt-dlp[default] із EJS')
    bot.run(token, log_handler=None)
# =================================================================







