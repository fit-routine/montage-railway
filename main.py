import os
import re
import json
from datetime import datetime, timezone
import math
import tempfile
import subprocess
import unicodedata
from pathlib import Path
from typing import List, Optional

import io
import time
import shutil
import zipfile
import urllib.request
import urllib.error
import threading

import boto3
from fastapi import FastAPI, Header, HTTPException, BackgroundTasks
from pydantic import BaseModel

app = FastAPI()

API_KEY = os.environ.get("API_KEY", "")
AWS_REGION = os.environ.get("AWS_DEFAULT_REGION", "")
S3_BUCKET_ENV = os.environ.get("S3_BUCKET", "")

# --- Rangement Drive (ajout 29/11/2026) ---
# rclone lit sa config dans les variables d'environnement Railway :
#   RCLONE_CONFIG_GDRIVE_TYPE=drive  RCLONE_CONFIG_GDRIVE_SCOPE=drive  RCLONE_CONFIG_GDRIVE_TOKEN={...}
# (+ RCLONE_CONFIG_GDRIVE_CLIENT_ID / _CLIENT_SECRET si présents dans le rclone.conf du Mac)
RCLONE_REMOTE = os.environ.get("RCLONE_REMOTE", "gdrive")
DRIVE_FALLBACK_FOLDER_ID = os.environ.get("DRIVE_FALLBACK_FOLDER_ID", "")  # « Séances de test a ranger »
AIRTABLE_TOKEN = os.environ.get("AIRTABLE_TOKEN", "")
AIRTABLE_SEANCES_BASE = os.environ.get("AIRTABLE_SEANCES_BASE", "appC1INLXP3qyhIxj")
AIRTABLE_SEANCES_TABLE = os.environ.get("AIRTABLE_SEANCES_TABLE", "tbll15ehbzjCXUbwr")
RCLONE_DOWNLOAD_URL = "https://downloads.rclone.org/rclone-current-linux-amd64.zip"
RCLONE_DOWNLOAD_URL_FALLBACK = "https://beta.rclone.org/rclone-beta-latest-linux-amd64.zip"
# Mieux : installer rclone au build via RAILPACK_DEPLOY_APT_PACKAGES="ffmpeg rclone" (alors aucun téléchargement).

# Un seul gros travail ffmpeg à la fois (conversion OU montage) : deux séances lourdes en parallèle
# saturent la mémoire / le disque du conteneur Railway. Les suivantes attendent leur tour.
HEAVY_JOB_LOCK = threading.Lock()
# Séances dont la conversion est déjà en file ou en cours (évite les doublons quand n8n relance l'appel).
_PROCESS_IN_FLIGHT = set()
_PROCESS_IN_FLIGHT_LOCK = threading.Lock()

def _allocated_cpus() -> int:
    """Nombre de vCPU réellement alloués au conteneur (quota cgroup), sinon os.cpu_count()."""
    try:
        quota, period = Path("/sys/fs/cgroup/cpu.max").read_text().split()[:2]
        if quota != "max":
            return max(1, int(int(quota) / int(period)))
    except Exception:
        pass
    return max(1, os.cpu_count() or 2)


# Threads ffmpeg : avant, fixé à 2. Un seul gros travail tourne à la fois → on lui donne toute la machine.
FFMPEG_THREADS = os.environ.get("FFMPEG_THREADS") or str(min(_allocated_cpus(), 16))
# Morceaux de montage plus courts que ça (ex. 0,005 s entre deux reconnexions) : ignorés, invisibles à l'œil.
MIN_SEGMENT_SECONDS = 0.5
# Optionnel : URL (webhook n8n) appelée en POST si une conversion ou un montage échoue en arrière-plan.
ALERT_WEBHOOK_URL = os.environ.get("ALERT_WEBHOOK_URL", "")
_FINAL_IN_FLIGHT = set()

MIN_VIDEO_BYTES = 50000
MIN_AUDIO_BYTES = 10000
MIN_OVERLAP_SECONDS = 3.0
SEGMENT_MAX_DURATION_SECONDS = 120.0  # 2 minutes pour rester stable sur Railway

# Garde-fou de fin : seuil (en secondes de contenu monté) au-delà duquel
# une déconnexion non rattrapée met fin au montage. En dessous, on est patient
# (on garde tout et on traverse les reconnexions). Au-dessus, une vraie coupure
# (>= MIN_OVERLAP_SECONDS) termine proprement. Les séances qui dépassent 60 min
# SANS déconnexion sont gardées entièrement.
DEFAULT_GUARD_SECONDS = 3600.0

MONTHS_FR = {
    "01": "janvier", "02": "février", "03": "mars", "04": "avril",
    "05": "mai", "06": "juin", "07": "juillet", "08": "août",
    "09": "septembre", "10": "octobre", "11": "novembre", "12": "décembre",
}


# =========================
# MODELS
# =========================
class FileItem(BaseModel):
    bucket: str
    key: str
    finalName: str
    participantName: Optional[str] = None
    role: Optional[str] = None
    typeLabel: Optional[str] = None
    extension: Optional[str] = None


class ProcessSessionPayload(BaseModel):
    meetingId: str
    room: Optional[str] = None
    date: Optional[str] = None
    coachName: Optional[str] = None
    clienteName: Optional[str] = None
    fileCount: int
    files: List[FileItem]


class BuildFinalVideoPayload(BaseModel):
    meetingId: str
    room: Optional[str] = None
    date: Optional[str] = None
    coachName: Optional[str] = None
    clienteName: Optional[str] = None

    # Sortie toujours horizontale 1920x1080 (cliente en base, coach en PiP haut-droite).
    outputWidth: Optional[int] = 1920
    outputHeight: Optional[int] = 1080
    coachWidth: Optional[int] = 360
    videoCrf: Optional[int] = 18
    # Garde-fou de fin, en minutes de contenu monté (défaut 60).
    safetyMinutes: Optional[int] = 60

    # Rangement Drive (envoyés par n8n 2_TEST, tous optionnels) :
    sessionType: Optional[str] = None        # "Test de niveau" | "Bilan S12" | "Bilan trimestriel"
    driveFolderId: Optional[str] = None      # ID du dossier Drive perso de la cliente (CRM « Lien GDRIVE perso »)
    airtableRecordId: Optional[str] = None   # ID de la ligne Séances à cocher « Seance dans le drive »

    # Extrait « séance sport » d'un bilan (12/12/2026) — tous optionnels :
    sportStartIso: Optional[str] = None      # Airtable « Début séance sport » (bouton), ISO 8601
    sportEndIso: Optional[str] = None        # Airtable « Fin séance sport » (bouton), ISO 8601
    sportExtract: Optional[bool] = None      # forcer / interdire l'extrait (défaut : oui si sessionType commence par Bilan)


class BuildSportExtractPayload(BaseModel):
    """Extrait « séance sport » (caméra coach seule) à partir des pistes S3 d'une séance déjà montée, avec des timecodes
    donnés à la main DANS LA VIDÉO MONTÉE (rattrapage quand les boutons / les phrases ont manqué)."""
    date: str                               # YYYY-MM-DD (date de la séance, retrouve le manifest processed/)
    coachName: str = "Nico"
    clienteName: str = "Cliente"
    startSec: Optional[float] = None        # position dans la vidéo finale montée, en secondes
    endSec: Optional[float] = None          # None = jusqu'à la fin de la caméra coach
    segments: Optional[list] = None         # ou plusieurs intervalles [[startSec, endSec|null], …] collés bout à bout
    driveFolderId: Optional[str] = None     # dossier Drive perso de la cliente (sinon dossier de repli)
    airtableRecordId: Optional[str] = None
    source: str = "manuel"                  # valeur écrite dans « Marqueur séance sport »


class DeliverRecordingPayload(BaseModel):
    """Enregistrement Daily « déjà monté » (un seul fichier, quelqu'un a cliqué Enregistrer dans Daily) :
    on le dépose tel quel dans le Drive de la cliente, sans conversion ni montage."""
    bucket: str
    key: str
    meetingId: Optional[str] = None
    room: Optional[str] = None
    date: Optional[str] = None
    coachName: Optional[str] = None
    clienteName: Optional[str] = None
    sessionType: Optional[str] = None
    driveFolderId: Optional[str] = None
    airtableRecordId: Optional[str] = None


# =========================
# UTILS
# =========================
def safe_filename(name: str) -> str:
    name = name.replace("/", "-").replace("\\", "-")
    name = re.sub(r"\s+", " ", name).strip()
    return name


def replace_extension(filename: str, new_ext: str) -> str:
    p = Path(filename)
    return f"{p.stem}{new_ext}"


def detect_role(file_name: str) -> str:
    return "coach" if "coach" in file_name.lower() else "cliente"


def normalize_spaces(value: str) -> str:
    return re.sub(r"\s+", " ", value).strip()


def capitalize_first(value: str) -> str:
    if not value:
        return value
    return value[0].upper() + value[1:]


def strip_accents(value: str) -> str:
    return "".join(
        c for c in unicodedata.normalize("NFD", value)
        if unicodedata.category(c) != "Mn"
    )


def normalize_name_token(value: Optional[str]) -> str:
    if not value:
        return ""
    value = normalize_spaces(value.replace("-", " "))
    value = strip_accents(value).lower().strip()
    return value


def first_name_token(display_name: Optional[str], role: str) -> str:
    if not display_name:
        return "coach" if role == "coach" else "cliente"

    cleaned = normalize_spaces(display_name.replace("-", " "))
    parts = cleaned.split()

    if role == "coach":
        blacklist = {
            "coach", "sportif", "sportive", "privé", "prive", "privée", "de", "la", "le", "du"
        }
        filtered = [p for p in parts if p.lower() not in blacklist]
        if filtered:
            return filtered[0]

    if parts:
        return parts[0]

    return display_name


def same_client_name(a: Optional[str], b: Optional[str]) -> bool:
    return normalize_name_token(first_name_token(a, "cliente")) == normalize_name_token(first_name_token(b, "cliente"))


def format_date_fr(date_value: Optional[str]) -> str:
    if not date_value:
        return "date inconnue"

    match = re.match(r"^(\d{4})-(\d{2})-(\d{2})$", date_value)
    if not match:
        return date_value

    year, month, day = match.groups()
    month_fr = MONTHS_FR.get(month, month)
    day_clean = str(int(day))
    return f"{day_clean} {month_fr} {year}"


def extract_first_name(display_name: Optional[str], role: str) -> str:
    if not display_name:
        return "Coach" if role == "coach" else "Cliente"

    token = first_name_token(display_name, role)
    return capitalize_first(token)


def build_session_label(date_value: Optional[str], coach_name: Optional[str], cliente_name: Optional[str]) -> str:
    coach_first = extract_first_name(coach_name, "coach")
    cliente_first = extract_first_name(cliente_name, "cliente")
    date_fr = format_date_fr(date_value)
    return strip_accents(f"Seance test de {cliente_first} avec {coach_first} du {date_fr}")


def build_processed_prefix(date_value: Optional[str], coach_name: Optional[str], cliente_name: Optional[str]) -> str:
    folder_name = safe_filename(build_session_label(date_value, coach_name, cliente_name))
    return f"processed/{folder_name}"


def build_manifest_key(date_value: Optional[str], coach_name: Optional[str], cliente_name: Optional[str]) -> str:
    prefix = build_processed_prefix(date_value, coach_name, cliente_name)
    return f"{prefix}/_session_manifest.json"


def is_bilan(session_type: Optional[str]) -> bool:
    return str(session_type or "").strip().lower().startswith("bilan")


def build_final_label(date_value: Optional[str], coach_name: Optional[str], cliente_name: Optional[str],
                      session_type: Optional[str] = None) -> str:
    # Nom du fichier final : « Seance test de … » pour un test de niveau, « Seance BILAN de … » pour un bilan
    # (S12 ou trimestriel). Les dossiers processed/ gardent le libellé « test » (produits avant de connaître le type).
    coach_first = extract_first_name(coach_name, "coach")
    cliente_first = extract_first_name(cliente_name, "cliente")
    date_fr = format_date_fr(date_value)
    kind = "BILAN" if is_bilan(session_type) else "test"
    return strip_accents(f"Seance {kind} de {cliente_first} avec {coach_first} du {date_fr}")


def build_final_filename(date_value: Optional[str], coach_name: Optional[str], cliente_name: Optional[str],
                         session_type: Optional[str] = None) -> str:
    return f"{build_final_label(date_value, coach_name, cliente_name, session_type)}.mp4"


def build_final_key(date_value: Optional[str], coach_name: Optional[str], cliente_name: Optional[str],
                    session_type: Optional[str] = None) -> str:
    # Copie de secours S3 (utilisée seulement si le dépôt Drive échoue).
    label = safe_filename(build_final_label(date_value, coach_name, cliente_name, session_type))
    return f"final/{label}/{label}.mp4"


# =========================
# DRIVE (rclone) + AIRTABLE
# =========================
_RCLONE_BIN: Optional[str] = None


def get_rclone() -> str:
    """Retourne le chemin de rclone ; le télécharge (binaire statique) s'il n'est pas installé."""
    global _RCLONE_BIN
    if _RCLONE_BIN and Path(_RCLONE_BIN).exists():
        return _RCLONE_BIN
    found = shutil.which("rclone")
    if found:
        _RCLONE_BIN = found
        return found
    target_dir = Path(tempfile.gettempdir()) / "rclone-bin"
    target = target_dir / "rclone"
    if not target.exists():
        target_dir.mkdir(parents=True, exist_ok=True)
        data = None
        last_err = None
        for url in (RCLONE_DOWNLOAD_URL, RCLONE_DOWNLOAD_URL_FALLBACK):
            try:
                print(f"[DRIVE] rclone absent, téléchargement depuis {url}", flush=True)
                # downloads.rclone.org renvoie 403 sans User-Agent de navigateur.
                req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (fit-routine montage)"})
                with urllib.request.urlopen(req, timeout=180) as r:
                    data = r.read()
                break
            except Exception as e:
                last_err = e
                print(f"[DRIVE] échec depuis {url} : {e}", flush=True)
        if data is None:
            raise RuntimeError(f"téléchargement rclone impossible : {last_err}")
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            member = next(n for n in z.namelist() if n.endswith("/rclone"))
            target.write_bytes(z.read(member))
        target.chmod(0o755)
    _RCLONE_BIN = str(target)
    return _RCLONE_BIN


def rclone_drive_configured() -> bool:
    return bool(os.environ.get(f"RCLONE_CONFIG_{RCLONE_REMOTE.upper()}_TOKEN"))


def upload_to_drive(local_path: Path, folder_id: str, file_name: str) -> dict:
    """Dépose local_path dans le dossier Drive folder_id sous le nom file_name, vérifie la taille,
    renvoie {id, size, url}. Lève une exception si quoi que ce soit cloche."""
    rclone = get_rclone()
    dest = f"{RCLONE_REMOTE}:{file_name}"
    base = [rclone, "--drive-root-folder-id", folder_id, "--retries", "5", "--low-level-retries", "20",
            "--drive-chunk-size", "64M"]
    print(f"[DRIVE] upload {local_path.name} -> dossier {folder_id} / « {file_name} »", flush=True)
    r = subprocess.run(base + ["copyto", str(local_path), dest], capture_output=True, text=True, timeout=3600)
    if r.returncode != 0:
        raise RuntimeError(f"rclone copyto a échoué ({r.returncode}): {r.stderr[-800:]}")
    r = subprocess.run(base + ["lsjson", "--files-only", f"{RCLONE_REMOTE}:"], capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise RuntimeError(f"rclone lsjson a échoué: {r.stderr[-500:]}")
    entries = [e for e in json.loads(r.stdout or "[]") if e.get("Name") == file_name]
    if not entries:
        raise RuntimeError("fichier introuvable sur Drive après copie")
    entry = entries[0]
    local_size = local_path.stat().st_size
    if int(entry.get("Size") or -1) != local_size:
        raise RuntimeError(f"taille différente sur Drive ({entry.get('Size')} ≠ {local_size})")
    file_id = entry.get("ID") or ""
    return {"id": file_id, "size": local_size,
            "url": f"https://drive.google.com/file/d/{file_id}/view" if file_id else ""}


def airtable_mark_in_drive(record_id: str, video_url: str = "") -> None:
    """Coche « Seance dans le drive » (+ URL de la vidéo) sur la ligne Séances."""
    if not (AIRTABLE_TOKEN and record_id):
        print("[AIRTABLE] token ou record_id absent, pas de mise à jour", flush=True)
        return
    fields = {"Seance dans le drive": True}
    if video_url:
        fields["Vidéo séance (Drive)"] = video_url
    body = json.dumps({"fields": fields}).encode("utf-8")
    url = f"https://api.airtable.com/v0/{AIRTABLE_SEANCES_BASE}/{AIRTABLE_SEANCES_TABLE}/{record_id}"
    req = urllib.request.Request(url, data=body, method="PATCH", headers={
        "Authorization": f"Bearer {AIRTABLE_TOKEN}", "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            print(f"[AIRTABLE] ligne {record_id} mise à jour (HTTP {r.status})", flush=True)
    except urllib.error.HTTPError as e:
        detail = e.read().decode("utf-8", "ignore")[:300]
        if "UNKNOWN_FIELD_NAME" in detail and "Vidéo séance (Drive)" in fields:
            # Champ URL pas (encore) créé dans Airtable : on coche au moins la case.
            fields.pop("Vidéo séance (Drive)", None)
            req = urllib.request.Request(url, data=json.dumps({"fields": fields}).encode("utf-8"), method="PATCH",
                                         headers={"Authorization": f"Bearer {AIRTABLE_TOKEN}",
                                                  "Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=30) as r:
                print(f"[AIRTABLE] ligne {record_id} cochée sans URL (HTTP {r.status})", flush=True)
        else:
            raise RuntimeError(f"Airtable PATCH {e.code}: {detail}")


def extract_key_metadata(key: str) -> dict:
    match = re.search(r"(\d{13})-([a-f0-9-]{36})-cam-(audio|video)-(\d{13})$", key, re.I)
    if not match:
        return {"sessionStartMs": None, "participantId": None, "mediaKind": None, "segmentStartMs": None}

    session_start_ms, participant_id, media_kind, segment_start_ms = match.groups()
    return {
        "sessionStartMs": int(session_start_ms),
        "participantId": participant_id,
        "mediaKind": media_kind,
        "segmentStartMs": int(segment_start_ms),
    }


def build_unique_processed_filename(converted_name: str, source_key: str) -> str:
    p = Path(converted_name)
    meta = extract_key_metadata(source_key)
    suffix = meta["segmentStartMs"] or "segment"
    return f"{p.stem}__{suffix}{p.suffix}"


def build_processed_key(stored_filename: str, date_value, coach_name, cliente_name) -> str:
    prefix = build_processed_prefix(date_value, coach_name, cliente_name)
    return f"{prefix}/{safe_filename(stored_filename)}"


def get_s3():
    if not AWS_REGION:
        raise HTTPException(status_code=500, detail="missing AWS_DEFAULT_REGION")
    if not S3_BUCKET_ENV:
        raise HTTPException(status_code=500, detail="missing S3_BUCKET")
    return boto3.client("s3", region_name=AWS_REGION)


def run_ffmpeg(command: list) -> None:
    print(f"[FFMPEG] {' '.join(command)}", flush=True)
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != 0:
        print(f"[FFMPEG][ERROR]\n{result.stderr[-5000:]}", flush=True)
        raise RuntimeError(f"ffmpeg failed with code {result.returncode}")
    stderr = result.stderr or ""
    progress_lines = [l for l in stderr.splitlines() if "frame=" in l or "time=" in l or "bitrate=" in l]
    if progress_lines:
        print(f"[FFMPEG][DONE] {progress_lines[-1]}", flush=True)
    else:
        print("[FFMPEG][DONE] completed", flush=True)


def ffprobe_duration_seconds(path: str) -> float:
    cmd = ["ffprobe", "-v", "error", "-show_entries", "format=duration",
           "-of", "default=noprint_wrappers=1:nokey=1", path]
    result = subprocess.run(cmd, capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f"ffprobe failed for {path}: {result.stderr}")
    try:
        return float(result.stdout.strip())
    except Exception:
        raise RuntimeError(f"unable to parse ffprobe duration for {path}: {result.stdout}")


def find_active_track(tracks: list, start_ms: int, end_ms: int):
    """Renvoie la piste qui couvre entièrement [start_ms, end_ms] (ou None)."""
    for track in tracks:
        if track["startMs"] <= start_ms and track["endMs"] >= end_ms:
            return track
    return None


def escape_concat_path(path: Path) -> str:
    return str(path.resolve()).replace("'", r"'\''")


# =========================
# NOUVELLE LOGIQUE TIMELINE
# =========================
def build_timeline(cliente_videos, cliente_audios, coach_videos, coach_audios, guard_seconds):
    """
    Construit la timeline du montage :
      - démarre au 1er instant où coach ET cliente (vidéo) sont présents ENSEMBLE
      - ensuite : base = cliente plein écran (sinon coach si la cliente est absente)
                  overlay coach quand présent ; audio = mix de tout ce qui est présent
      - traverse les reconnexions (on ne jette plus les trous)
      - garde-fou : après guard_seconds de contenu monté, une vraie coupure
                    (>= MIN_OVERLAP_SECONDS sans base, ou une déconnexion) termine le montage
    """
    points = set()
    for lst in (cliente_videos, cliente_audios, coach_videos, coach_audios):
        for t in lst:
            points.add(t["startMs"])
            points.add(t["endMs"])

    ordered = sorted(points)
    if len(ordered) < 2:
        return []

    intervals = []
    started = False
    accumulated = 0.0

    for i in range(len(ordered) - 1):
        a = ordered[i]
        b = ordered[i + 1]
        if b <= a:
            continue
        dur = (b - a) / 1000.0

        cv = find_active_track(cliente_videos, a, b)
        ca = find_active_track(cliente_audios, a, b)
        kv = find_active_track(coach_videos, a, b)
        ka = find_active_track(coach_audios, a, b)

        both_video = cv is not None and kv is not None

        # On attend la 1re co-présence pour démarrer
        if not started:
            if both_video:
                started = True
            else:
                continue

        # Base vidéo : cliente prioritaire, sinon coach
        if cv is not None:
            base_role, base_track = "cliente", cv
        elif kv is not None:
            base_role, base_track = "coach", kv
        else:
            base_role, base_track = None, None

        disconnection = not both_video

        # Trou total (aucune vidéo)
        if base_track is None:
            if accumulated >= guard_seconds and dur >= MIN_OVERLAP_SECONDS:
                break  # fin du montage
            continue  # avant le seuil : on enjambe le trou

        # Après le seuil, une vraie déconnexion (un seul présent, segment non négligeable) = fin
        if disconnection and accumulated >= guard_seconds and dur >= MIN_OVERLAP_SECONDS:
            break

        seg = {
            "startMs": a,
            "endMs": b,
            "durationSeconds": dur,
            "baseRole": base_role,
            "baseKey": base_track["key"],
            "baseOffset": (a - base_track["startMs"]) / 1000.0,
            # overlay coach uniquement si la base est la cliente
            "coachVideoKey": kv["key"] if (kv is not None and base_role == "cliente") else None,
            "coachVideoOffset": (a - kv["startMs"]) / 1000.0 if (kv is not None and base_role == "cliente") else None,
            "clienteAudioKey": ca["key"] if ca is not None else None,
            "clienteAudioOffset": (a - ca["startMs"]) / 1000.0 if ca is not None else None,
            "coachAudioKey": ka["key"] if ka is not None else None,
            "coachAudioOffset": (a - ka["startMs"]) / 1000.0 if ka is not None else None,
        }
        intervals.append(seg)
        accumulated += dur

    return merge_and_split(intervals)


def merge_and_split(intervals):
    if not intervals:
        return []

    # fusion des intervalles contigus aux mêmes sources
    merged = [intervals[0]]
    for seg in intervals[1:]:
        prev = merged[-1]
        same_sources = (
            prev["baseKey"] == seg["baseKey"]
            and prev["coachVideoKey"] == seg["coachVideoKey"]
            and prev["clienteAudioKey"] == seg["clienteAudioKey"]
            and prev["coachAudioKey"] == seg["coachAudioKey"]
        )
        contiguous = prev["endMs"] == seg["startMs"]
        if same_sources and contiguous:
            prev["endMs"] = seg["endMs"]
            prev["durationSeconds"] = (prev["endMs"] - prev["startMs"]) / 1000.0
        else:
            merged.append(seg)

    # découpe des longs segments pour la stabilité Railway
    final_segments = []
    for seg in merged:
        duration = seg["durationSeconds"]
        if duration <= SEGMENT_MAX_DURATION_SECONDS:
            final_segments.append(seg)
            continue
        chunk_count = math.ceil(duration / SEGMENT_MAX_DURATION_SECONDS)
        for c in range(chunk_count):
            offset = c * SEGMENT_MAX_DURATION_SECONDS
            chunk_dur = min(SEGMENT_MAX_DURATION_SECONDS, duration - offset)
            chunk = dict(seg)
            chunk["durationSeconds"] = chunk_dur
            # 12/12/2026 : startMs/endMs du morceau (sinon la conversion instant absolu ↔ position vidéo est fausse)
            chunk["startMs"] = int(seg["startMs"] + offset * 1000)
            chunk["endMs"] = int(chunk["startMs"] + chunk_dur * 1000)
            chunk["baseOffset"] = seg["baseOffset"] + offset
            if seg["coachVideoKey"] is not None:
                chunk["coachVideoOffset"] = seg["coachVideoOffset"] + offset
            if seg["clienteAudioKey"] is not None:
                chunk["clienteAudioOffset"] = seg["clienteAudioOffset"] + offset
            if seg["coachAudioKey"] is not None:
                chunk["coachAudioOffset"] = seg["coachAudioOffset"] + offset
            final_segments.append(chunk)

    return final_segments


def build_segment_command(seg, out_path, local_files_by_key, output_width, output_height, coach_width, video_crf):
    """Construit la commande ffmpeg d'un segment (entrées dynamiques + filtre)."""
    # AVANT : trim=start=XXXX dans le filtre → ffmpeg décodait tout le fichier depuis 0 jusqu'au point de
    # découpe, pour chaque morceau (le morceau de la minute 60 relisait 60 min de vidéo).
    # MAINTENANT : -ss/-t placés AVANT -i → ffmpeg saute directement au bon endroit (précis à l'image près
    # quand on réencode) et ne lit que la durée utile.
    inputs = []
    dur = seg["durationSeconds"]

    def add_input(path, offset):
        idx = len(inputs)
        inputs.append((str(path), max(0.0, float(offset or 0))))
        return idx
    filters = []

    # --- base vidéo (scale+pad : plus de déformation) ---
    bidx = add_input(local_files_by_key[seg["baseKey"]], seg["baseOffset"])
    filters.append(
        f"[{bidx}:v]setpts=PTS-STARTPTS,fps=30,"
        f"scale={output_width}:{output_height}:force_original_aspect_ratio=decrease,"
        f"pad={output_width}:{output_height}:(ow-iw)/2:(oh-ih)/2:color=black,setsar=1[base]"
    )

    # --- overlay coach (haut-droite) si présent ---
    if seg.get("coachVideoKey"):
        cidx = add_input(local_files_by_key[seg["coachVideoKey"]], seg["coachVideoOffset"])
        filters.append(
            f"[{cidx}:v]setpts=PTS-STARTPTS,fps=30,"
            f"scale={coach_width}:-2:flags=lanczos,setsar=1[coach]"
        )
        filters.append("[base][coach]overlay=W-w-40:40[v]")
    else:
        filters.append("[base]copy[v]")

    # --- audio : mix cliente + coach (ce qui est présent) ---
    audio_labels = []
    if seg.get("clienteAudioKey"):
        aidx = add_input(local_files_by_key[seg["clienteAudioKey"]], seg["clienteAudioOffset"])
        filters.append(
            f"[{aidx}:a]asetpts=PTS-STARTPTS[ca]"
        )
        audio_labels.append("[ca]")
    if seg.get("coachAudioKey"):
        aidx = add_input(local_files_by_key[seg["coachAudioKey"]], seg["coachAudioOffset"])
        filters.append(
            f"[{aidx}:a]asetpts=PTS-STARTPTS[ka]"
        )
        audio_labels.append("[ka]")

    if len(audio_labels) == 2:
        filters.append(f"{audio_labels[0]}{audio_labels[1]}amix=inputs=2:duration=longest:normalize=0[araw]")
    elif len(audio_labels) == 1:
        filters.append(f"{audio_labels[0]}aresample=48000[araw]")
    else:
        filters.append(f"anullsrc=channel_layout=stereo:sample_rate=48000,atrim=duration={dur}[araw]")

    filters.append("[araw]aformat=sample_fmts=fltp:sample_rates=48000:channel_layouts=stereo[a]")

    filter_complex = ";".join(filters)

    cmd = ["ffmpeg", "-y", "-threads", FFMPEG_THREADS]
    for p, offset in inputs:
        cmd += ["-ss", f"{offset:.3f}", "-t", f"{dur:.3f}", "-i", p]
    cmd += [
        "-filter_complex", filter_complex,
        "-map", "[v]", "-map", "[a]", "-t", f"{dur:.3f}",
        "-c:v", "libx264", "-preset", "veryfast", "-crf", str(video_crf),
        "-pix_fmt", "yuv420p", "-r", "30",
        "-c:a", "aac", "-b:a", "160k", "-ar", "48000", "-ac", "2",
        str(out_path),
    ]
    return cmd




def deliver_final_file(final_output: Path, final_output_name: str, payload) -> dict:
    """Dépose la vidéo finie dans le Drive de la cliente (ou le dossier de repli), coche la fiche Airtable ;
    en cas d'échec Drive : copie de secours dans S3 final/. Sert au montage ET aux enregistrements Daily déjà montés."""
    s3 = get_s3()
    # --- Dépôt Drive (dossier perso de la cliente, sinon dossier de repli) ---
    folder_id = (payload.driveFolderId or "").strip() or DRIVE_FALLBACK_FOLDER_ID
    drive_result = None
    if folder_id and rclone_drive_configured():
        try:
            drive_result = upload_to_drive(final_output, folder_id, final_output_name)
            print(f"[DRIVE] OK -> {drive_result.get('url') or drive_result.get('id')}", flush=True)
        except Exception as e:
            print(f"[DRIVE][ERREUR] {e}", flush=True)
    else:
        print("[DRIVE] pas de dossier cible ou rclone non configuré, copie S3 uniquement", flush=True)

    if drive_result:
        try:
            airtable_mark_in_drive(payload.airtableRecordId or "", drive_result.get("url", ""))
        except Exception as e:
            print(f"[AIRTABLE][ERREUR] {e}", flush=True)
        return {"status": "finalized", "finalName": final_output_name, "drive": drive_result}

    # --- Repli : copie S3 final/ (comme avant), à ranger à la main ou avec ranger_seances_test.sh ---
    final_key = build_final_key(payload.date, payload.coachName, payload.clienteName, payload.sessionType)
    print(f"[FINAL] repli : upload -> s3://{S3_BUCKET_ENV}/{final_key}", flush=True)
    s3.upload_file(str(final_output), S3_BUCKET_ENV, final_key)
    return {"status": "finalized_s3_only", "finalName": final_output_name,
            "finalVideo": {"bucket": S3_BUCKET_ENV, "key": final_key, "sizeBytes": final_output.stat().st_size}}


# =========================
# EXTRAIT « SÉANCE SPORT » D'UN BILAN (12/12/2026)
# =========================
# Un bilan contient une séance de sport faite par Nicolas que l'on veut aussi en vidéo séparée.
# Ordre des sources pour le point de coupe :
#   1. boutons (Airtable « Début séance sport » / « Fin séance sport », envoyés par n8n en ISO) ;
#   2. phrases dites par le coach, retrouvées par transcription de SA piste audio (Whisper, CPU) :
#        début : « début de ton record du monde »   fin : « félicitations, je suis extrêmement fier de toi »
#   3. rien → pas d'extrait, le mail n8n le dira.
SPORT_START_PHRASES = ["debut de ton record du monde", "debut de ton record"]
SPORT_END_PHRASES = ["felicitations je suis extremement fier de toi", "je suis extremement fier de toi",
                     "extremement fier de toi"]
WHISPER_MODEL = os.environ.get("WHISPER_MODEL", "small")      # tiny/base/small : small = bon compromis FR sur CPU
SPORT_MIN_SECONDS = 180                                       # en dessous, on considère le marqueur faux


def build_sport_filename(date_value, coach_name, cliente_name) -> str:
    coach_first = extract_first_name(coach_name, "coach")
    cliente_first = extract_first_name(cliente_name, "cliente")
    date_fr = format_date_fr(date_value)
    return safe_filename(strip_accents(f"Entrainement BILAN de {cliente_first} avec {coach_first} du {date_fr}") + ".mp4")


def _norm_text(s: str) -> str:
    s = strip_accents(s or "").lower()
    s = re.sub(r"[^a-z0-9 ]+", " ", s)
    return re.sub(r"\s+", " ", s).strip()


def _iso_to_ms(value: Optional[str]) -> Optional[int]:
    if not value:
        return None
    try:
        v = value.strip().replace("Z", "+00:00")
        dt = datetime.fromisoformat(v)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp() * 1000)
    except Exception as e:
        print(f"[SPORT] date de marqueur illisible « {value} » : {e}", flush=True)
        return None


def timeline_offset_for_abs_ms(timeline: list, abs_ms: int) -> Optional[float]:
    """Convertit un instant absolu (ms Unix, comme streamStartMs) en position (s) dans la vidéo montée.
    La vidéo montée = concaténation des segments [startMs, endMs] ; les trous entre segments n'y existent pas."""
    pos = 0.0
    for seg in timeline:
        a, b = int(seg["startMs"]), int(seg["endMs"])
        if abs_ms < a:
            return pos                      # tombe dans un trou → on prend le début du segment suivant
        if a <= abs_ms <= b:
            return pos + (abs_ms - a) / 1000.0
        pos += float(seg["durationSeconds"])
    return None                             # après la fin


def abs_ms_for_timeline_offset(timeline: list, offset_s: float) -> Optional[int]:
    """Inverse de timeline_offset_for_abs_ms : position (s) dans la vidéo montée → instant absolu (ms Unix)."""
    pos = 0.0
    for seg in timeline:
        d = float(seg["durationSeconds"])
        if offset_s <= pos + d:
            return int(seg["startMs"]) + int(round((offset_s - pos) * 1000))
        pos += d
    return None


def fetch_raw_daily_track(s3, room: str, track: dict, tmp: Path) -> Path:
    """Repli quand la piste convertie processed/ a été nettoyée : retrouve l'enregistrement brut Daily
    (fit-routine/<room>/<start>-<participantId>-cam-video|audio-<ts>) et le rend utilisable (audio → mp3)."""
    prefix = f"fit-routine/{room}/"
    kind = "cam-video" if track["type"] == "video" else "cam-audio"
    needle = f"-{track.get('participantId') or ''}-{kind}-"
    resp = s3.list_objects_v2(Bucket=S3_BUCKET_ENV, Prefix=prefix)
    cands = [o["Key"] for o in resp.get("Contents", []) if track.get("participantId") and needle in o["Key"]]
    if not cands:
        raise RuntimeError(f"piste convertie absente et aucun enregistrement brut {kind} pour le participant "
                           f"{track.get('participantId')} sous {prefix}")
    key = sorted(cands)[0]
    raw = tmp / ("raw_" + safe_filename(key.split("/")[-1]) + (".webm" if kind == "cam-video" else ".weba"))
    print(f"[SPORT] repli brut : download s3://{S3_BUCKET_ENV}/{key}", flush=True)
    s3.download_file(S3_BUCKET_ENV, key, str(raw))
    if kind == "cam-audio":
        mp3 = raw.with_suffix(".mp3")
        run_ffmpeg(["ffmpeg", "-y", "-i", str(raw), "-vn", "-af", "aresample=async=1:first_pts=0",
                    "-acodec", "libmp3lame", "-q:a", "4", str(mp3)])
        return mp3
    return raw


def render_coach_only_extract(start_abs: int, end_abs: Optional[int], coach_videos: list, coach_audios: list,
                              local_files_by_key: dict, tmp: Path, s3, out_path: Path, room: str = "",
                              windows: Optional[list] = None) -> float:
    """Rend l'extrait « séance sport » avec UNIQUEMENT la caméra et le micro du coach, plein écran,
    entre deux instants absolus (ms Unix) — ou sur plusieurs fenêtres `windows=[(start_abs, end_abs|None), …]`
    collées bout à bout (les blancs entre deux fenêtres sont coupés). Traverse les reconnexions du coach
    (un morceau par piste vidéo et par fenêtre). Renvoie la durée rendue (s)."""
    coach_videos = sorted(coach_videos, key=lambda t: t["startMs"])
    if not coach_videos:
        raise RuntimeError("aucune piste vidéo coach")
    coach_end = max(t["endMs"] for t in coach_videos)
    if not windows:
        windows = [(start_abs, end_abs)]
    windows = [(int(a), int(b) if (b is not None and b > a) else coach_end) for a, b in windows]

    def local(track):
        path = local_files_by_key.get(track["key"])
        if path is None:
            path = tmp / safe_filename(track["storedFinalName"])
            print(f"[SPORT] download s3://{S3_BUCKET_ENV}/{track['key']}", flush=True)
            try:
                s3.download_file(S3_BUCKET_ENV, track["key"], str(path))
            except Exception as e:
                if "404" not in str(e) and "Not Found" not in str(e):
                    raise
                print(f"[SPORT] piste convertie absente ({track['key']}) → enregistrement brut Daily", flush=True)
                path = fetch_raw_daily_track(s3, room, track, tmp)
            local_files_by_key[track["key"]] = path
        return path

    pieces, total, idx = [], 0.0, 0
    for (w_start, w_end), cv in [(w, cv) for w in windows for cv in coach_videos]:
        idx += 1
        a, b = max(w_start, cv["startMs"]), min(w_end, cv["endMs"])
        if b - a < 2000:
            continue
        dur = (b - a) / 1000.0
        # piste audio coach qui couvre le mieux [a, b]
        best, best_cov = None, 0
        for ca in coach_audios:
            cov = min(b, ca["endMs"]) - max(a, ca["startMs"])
            if cov > best_cov:
                best, best_cov = ca, cov
        piece = tmp / f"sport_piece_{idx:03d}.mp4"
        cmd = ["ffmpeg", "-y", "-ss", f"{(a - cv['startMs']) / 1000.0:.3f}", "-t", f"{dur:.3f}", "-i", str(local(cv))]
        if best is not None:
            cmd += ["-ss", f"{max(0.0, (a - best['startMs']) / 1000.0):.3f}", "-t", f"{dur:.3f}", "-i", str(local(best))]
        else:
            cmd += ["-f", "lavfi", "-t", f"{dur:.3f}", "-i", "anullsrc=r=48000:cl=stereo"]
        cmd += ["-map", "0:v:0", "-map", "1:a:0",
                # même cadrage que les pistes converties (1080p, proportions conservées, bandes noires)
                "-vf", "fps=30,scale=1920:1080:force_original_aspect_ratio=decrease:flags=lanczos,"
                       "pad=1920:1080:(ow-iw)/2:(oh-ih)/2:color=black,setsar=1,format=yuv420p",
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "20",
                "-c:a", "aac", "-b:a", "160k", "-ar", "48000", "-ac", "2", "-shortest", "-movflags", "+faststart", str(piece)]
        print(f"[SPORT][PIECE {idx}] {round(dur)} s depuis {cv['storedFinalName']} (audio {'coach' if best else 'silence'})", flush=True)
        run_ffmpeg(cmd)
        if piece.exists() and piece.stat().st_size > 0:
            pieces.append(piece)
            total += dur
    if not pieces:
        raise RuntimeError("aucun morceau de caméra coach dans la fenêtre demandée")
    if len(pieces) == 1:
        shutil.move(str(pieces[0]), str(out_path))
    else:
        lst = tmp / "sport_concat.txt"
        lst.write_text("\n".join(f"file '{escape_concat_path(p)}'" for p in pieces) + "\n", encoding="utf-8")
        run_ffmpeg(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(lst), "-c", "copy", "-movflags", "+faststart", str(out_path)])
    return total


def transcribe_coach_audio(audio_paths: list) -> list:
    """Transcrit les pistes audio du coach (MP3 processed/). Retourne [{start, end, text, fileStartMs}]
    en s relatives à chaque fichier. Import paresseux : faster-whisper n'est chargé que si besoin."""
    try:
        from faster_whisper import WhisperModel
    except Exception as e:
        print(f"[SPORT] faster-whisper indisponible : {e}", flush=True)
        return []
    model = WhisperModel(WHISPER_MODEL, device="cpu", compute_type="int8")
    out = []
    for path, file_start_ms in audio_paths:
        print(f"[SPORT] transcription {Path(path).name} (modèle {WHISPER_MODEL})", flush=True)
        segments, _ = model.transcribe(str(path), language="fr", vad_filter=True, beam_size=1)
        for s in segments:
            out.append({"start": float(s.start), "end": float(s.end), "text": s.text, "fileStartMs": file_start_ms})
    return out


def find_phrase_abs_ms(transcript: list, phrases: list, pick: str) -> Optional[int]:
    """Cherche une des phrases (normalisées) dans la transcription ; renvoie l'instant absolu (ms).
    pick='first' → premier match (début), pick='last' → dernier match (fin)."""
    hits = []
    window = ""
    buf = []
    for seg in transcript:
        buf.append(seg)
        buf = buf[-3:]                                   # fenêtre glissante de 3 segments (phrase coupée en deux)
        window = _norm_text(" ".join(x["text"] for x in buf))
        for ph in phrases:
            if ph in window:
                hit = buf[0] if ph in _norm_text(buf[0]["text"]) else seg
                abs_ms = int(hit["fileStartMs"] + hit["start"] * 1000)
                hits.append(abs_ms)
                break
    if not hits:
        return None
    return hits[0] if pick == "first" else hits[-1]


def extract_sport_video(final_output: Path, start_s: float, end_s: Optional[float], out_path: Path) -> None:
    """(Plus utilisée depuis le 12/12/2026 : l'extrait est rendu caméra coach seule, voir render_coach_only_extract.)"""
    cmd = ["ffmpeg", "-y", "-ss", f"{max(0.0, start_s):.3f}"]
    if end_s is not None and end_s > start_s:
        cmd += ["-to", f"{end_s:.3f}"]
    # -ss avant -i + copy : coupe sur l'image clé précédente (≤ 2 s d'avance), pas de réencodage → quelques secondes
    cmd += ["-i", str(final_output), "-c", "copy", "-movflags", "+faststart", str(out_path)]
    run_ffmpeg(cmd)


def airtable_set_sport_marker(record_id: str, text: str) -> None:
    if not (AIRTABLE_TOKEN and record_id):
        return
    url = f"https://api.airtable.com/v0/{AIRTABLE_SEANCES_BASE}/{AIRTABLE_SEANCES_TABLE}/{record_id}"
    req = urllib.request.Request(url, data=json.dumps({"fields": {"Marqueur séance sport": text}}).encode("utf-8"), method="PATCH",
                                 headers={"Authorization": f"Bearer {AIRTABLE_TOKEN}", "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as r:
        print(f"[SPORT][AIRTABLE] marqueur écrit (HTTP {r.status})", flush=True)


def airtable_set_sport_video(record_id: str, video_url: str, source: str) -> None:
    if not (AIRTABLE_TOKEN and record_id and video_url):
        return
    fields = {"Vidéo séance sport (Drive)": video_url, "Marqueur séance sport": source}
    url = f"https://api.airtable.com/v0/{AIRTABLE_SEANCES_BASE}/{AIRTABLE_SEANCES_TABLE}/{record_id}"
    for attempt in (fields, {"Vidéo séance sport (Drive)": video_url}):
        req = urllib.request.Request(url, data=json.dumps({"fields": attempt}).encode("utf-8"), method="PATCH",
                                     headers={"Authorization": f"Bearer {AIRTABLE_TOKEN}", "Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                print(f"[SPORT][AIRTABLE] ligne {record_id} : URL extrait écrite (HTTP {r.status})", flush=True)
                return
        except urllib.error.HTTPError as e:
            detail = e.read().decode("utf-8", "ignore")[:300]
            if "UNKNOWN_FIELD_NAME" in detail and attempt is fields:
                continue                                  # champ « Marqueur » pas créé : on réessaie sans
            print(f"[SPORT][AIRTABLE][ERREUR] {e.code}: {detail}", flush=True)
            return


def produce_sport_extract(payload, final_output: Path, timeline: list, tracks: list, local_files_by_key: dict,
                          tmp: Path, s3) -> dict:
    """Produit et dépose l'extrait « séance sport ». Ne lève jamais : renvoie un dict {status, ...} pour le mail."""
    wants = payload.sportExtract if payload.sportExtract is not None else is_bilan(payload.sessionType)
    if not wants:
        return {"status": "skipped", "reason": "pas un bilan"}

    source = None
    start_abs = _iso_to_ms(payload.sportStartIso)
    end_abs = _iso_to_ms(payload.sportEndIso)
    if start_abs:
        source = "bouton"
    else:
        # Repli : transcription de la piste audio du coach
        coach_audio = []
        for t in tracks:
            if t["role"] == "coach" and t["type"] == "audio":
                local = local_files_by_key.get(t["key"])
                if local is None:
                    local = tmp / safe_filename(t["storedFinalName"])
                    s3.download_file(S3_BUCKET_ENV, t["key"], str(local))
                coach_audio.append((local, int(t["startMs"])))
        coach_audio.sort(key=lambda x: x[1])
        if not coach_audio:
            return {"status": "none", "reason": "aucun marqueur bouton et pas de piste audio coach"}
        transcript = transcribe_coach_audio(coach_audio)
        if not transcript:
            return {"status": "none", "reason": "aucun marqueur bouton et transcription impossible"}
        start_abs = find_phrase_abs_ms(transcript, SPORT_START_PHRASES, "first")
        end_abs = find_phrase_abs_ms(transcript, SPORT_END_PHRASES, "last")
        if not start_abs:
            return {"status": "none", "reason": "aucun marqueur bouton, phrase de début non entendue"}
        source = "voix"

    coach_videos = [t for t in tracks if t["role"] == "coach" and t["type"] == "video"]
    coach_audios = [t for t in tracks if t["role"] == "coach" and t["type"] == "audio"]
    if not coach_videos:
        return {"status": "none", "reason": "pas de piste vidéo coach"}
    coach_end = max(t["endMs"] for t in coach_videos)
    if start_abs >= coach_end:
        return {"status": "none", "reason": f"marqueur de début ({source}) après la fin de la caméra coach"}
    if not end_abs or end_abs <= start_abs:
        end_abs = coach_end                               # jusqu'à la fin
    if (end_abs - start_abs) / 1000.0 < SPORT_MIN_SECONDS:
        return {"status": "none", "reason": f"extrait trop court ({round((end_abs - start_abs) / 1000)} s), marqueur {source} douteux"}

    out_name = build_sport_filename(payload.date, payload.coachName, payload.clienteName)
    out_path = tmp / out_name
    start_s, end_s = timeline_offset_for_abs_ms(timeline, start_abs), timeline_offset_for_abs_ms(timeline, end_abs)
    print(f"[SPORT] extrait {source} (caméra coach seule) : {round(start_s or 0)} s → {round(end_s) if end_s else 'fin'} s "
          f"de la vidéo montée → {out_name}", flush=True)
    rendered = render_coach_only_extract(start_abs, end_abs, coach_videos, coach_audios, local_files_by_key, tmp, s3, out_path,
                                         room=payload.room or "")
    start_s, end_s = start_s or 0.0, start_s and (start_s + rendered)
    if not out_path.exists() or out_path.stat().st_size == 0:
        return {"status": "error", "reason": "extrait vide après ffmpeg"}

    folder_id = (payload.driveFolderId or "").strip() or DRIVE_FALLBACK_FOLDER_ID
    if folder_id and rclone_drive_configured():
        try:
            res = upload_to_drive(out_path, folder_id, out_name)
            url = res.get("url") or ""
            print(f"[SPORT][DRIVE] OK -> {url or res.get('id')}", flush=True)
            airtable_set_sport_video(payload.airtableRecordId or "", url, source)
            return {"status": "ok", "source": source, "startS": round(start_s), "endS": round(end_s) if end_s else None,
                    "fileName": out_name, "url": url}
        except Exception as e:
            print(f"[SPORT][DRIVE][ERREUR] {e}", flush=True)
    key = f"final/{safe_filename(out_name[:-4])}/{out_name}"
    s3.upload_file(str(out_path), S3_BUCKET_ENV, key)
    return {"status": "s3_only", "source": source, "startS": round(start_s), "endS": round(end_s) if end_s else None,
            "fileName": out_name, "s3Key": key}


# =========================
# ROUTES
# =========================
@app.on_event("startup")
def _warm_rclone():
    # Télécharge rclone au démarrage (et pas au milieu d'un montage). Non bloquant si ça échoue.
    try:
        if rclone_drive_configured():
            print(f"[DRIVE] rclone prêt : {get_rclone()}", flush=True)
        else:
            print("[DRIVE] RCLONE_CONFIG_*_TOKEN absent : dépôt Drive désactivé, copie S3 final/ uniquement", flush=True)
    except Exception as e:
        print(f"[DRIVE] préchauffage rclone impossible : {e}", flush=True)


@app.get("/")
def health():
    return {"status": "ok", "drive": rclone_drive_configured(), "airtable": bool(AIRTABLE_TOKEN),
            "fallbackFolder": bool(DRIVE_FALLBACK_FOLDER_ID)}


@app.post("/process-session", status_code=202)
def process_session(payload: ProcessSessionPayload, background: BackgroundTasks, x_api_key: str = Header(default="")):
    """Lance la conversion EN TÂCHE DE FOND et répond tout de suite.
    Avant (08/12/2026) : la conversion se faisait pendant l'appel ; sur une grosse séance (~2 Go de webm)
    le proxy Railway coupait à 5 min → 502 côté n8n, et la relance n8n lançait une 2e conversion en parallèle.
    n8n n'utilise pas cette réponse : il surveille S3 processed/ toutes les 15 min (manifest + mp4/mp3)."""
    if x_api_key != API_KEY:
        raise HTTPException(status_code=401, detail="invalid api key")

    manifest_key = build_manifest_key(payload.date, payload.coachName, payload.clienteName)
    with _PROCESS_IN_FLIGHT_LOCK:
        already = manifest_key in _PROCESS_IN_FLIGHT
        if not already:
            _PROCESS_IN_FLIGHT.add(manifest_key)
    if already:
        print(f"[PROCESS] déjà en file ou en cours, appel ignoré : {manifest_key}", flush=True)
        return {"status": "already_running", "meetingId": payload.meetingId, "room": payload.room,
                "manifestKey": manifest_key}

    # Un manifest laissé par un ancien essai raté ferait croire que la séance est prête : on l'efface.
    # Il est réécrit à la toute fin de la nouvelle conversion.
    try:
        get_s3().delete_object(Bucket=S3_BUCKET_ENV, Key=manifest_key)
    except Exception as e:
        print(f"[PROCESS] suppression ancien manifest impossible : {e}", flush=True)

    background.add_task(_process_session_job, payload, manifest_key)
    return {"status": "accepted", "meetingId": payload.meetingId, "room": payload.room, "date": payload.date,
            "coachName": payload.coachName, "clienteName": payload.clienteName,
            "fileCount": payload.fileCount, "manifestKey": manifest_key}


def send_alert(stage: str, room: Optional[str], error: str) -> None:
    """Prévient n8n (qui envoie le mail) quand un travail de fond échoue. Silencieux si non configuré."""
    print(f"[ALERTE] {stage} {room} : {error}", flush=True)
    if not ALERT_WEBHOOK_URL:
        return
    body = json.dumps({"stage": stage, "room": room, "error": str(error)[-1500:]}).encode("utf-8")
    req = urllib.request.Request(ALERT_WEBHOOK_URL, data=body, method="POST",
                                 headers={"Content-Type": "application/json"})
    try:
        urllib.request.urlopen(req, timeout=30).read()
    except Exception as e:
        print(f"[ALERTE] webhook injoignable : {e}", flush=True)


def _process_session_job(payload: ProcessSessionPayload, manifest_key: str):
    started = time.time()
    try:
        with HEAVY_JOB_LOCK:
            print(f"[PROCESS] début conversion {payload.room} ({manifest_key})", flush=True)
            result = _process_session_impl(payload)
        print(f"[PROCESS] terminé {payload.room} en {round(time.time() - started)} s : "
              f"{result.get('uploadedProcessedCount')} fichiers convertis, {result.get('skippedCount')} ignorés", flush=True)
    except Exception as e:
        print(f"[PROCESS][ERREUR] {payload.room} : {e}", flush=True)
        send_alert("conversion", payload.room, e)
    finally:
        with _PROCESS_IN_FLIGHT_LOCK:
            _PROCESS_IN_FLIGHT.discard(manifest_key)


def _process_session_impl(payload: ProcessSessionPayload):
    s3 = get_s3()

    downloaded_files = []
    converted_files = []
    processed_files = []
    skipped_files = []

    print(f"[PROCESS] received {len(payload.files)} files", flush=True)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)

        for i, file in enumerate(payload.files, start=1):
            role = file.role or detect_role(file.finalName)
            participant_name = file.participantName or file.finalName.split(" - ")[0].strip()

            if role == "cliente" and payload.clienteName and not same_client_name(participant_name, payload.clienteName):
                skipped_files.append({
                    "bucket": file.bucket, "key": file.key, "finalName": file.finalName,
                    "reason": f"other client participant: {participant_name}"
                })
                continue

            local_input = tmp / f"{i:02d} - {safe_filename(file.finalName)}"
            print(f"[PROCESS] download s3://{file.bucket}/{file.key} -> {local_input}", flush=True)
            s3.download_file(file.bucket, file.key, str(local_input))

            size_bytes = local_input.stat().st_size
            lower = file.finalName.lower()

            key_meta = extract_key_metadata(file.key)
            stream_start_ms = key_meta["segmentStartMs"]
            participant_id = key_meta["participantId"]

            if lower.endswith(".webm") and size_bytes < MIN_VIDEO_BYTES:
                skipped_files.append({"bucket": file.bucket, "key": file.key, "finalName": file.finalName,
                                      "sizeBytes": size_bytes, "reason": "video too small"})
                continue

            if lower.endswith(".weba") and size_bytes < MIN_AUDIO_BYTES:
                skipped_files.append({"bucket": file.bucket, "key": file.key, "finalName": file.finalName,
                                      "sizeBytes": size_bytes, "reason": "audio too small"})
                continue

            downloaded_files.append({
                "bucket": file.bucket, "key": file.key, "finalName": file.finalName,
                "localPath": str(local_input), "sizeBytes": size_bytes, "participantName": participant_name
            })

            if lower.endswith(".weba"):
                local_output = tmp / replace_extension(local_input.name, ".mp3")
                display_name = replace_extension(file.finalName, ".mp3")
                stored_name = build_unique_processed_filename(display_name, file.key)

                run_ffmpeg([
                    "ffmpeg", "-y", "-i", str(local_input),
                    # aresample=async=1 : quand la cliente se déconnecte puis revient, le fichier audio Daily
                    # contient un TROU dans ses horodatages. Sans ce filtre, ffmpeg recolle les morceaux et
                    # tout l'audio après la coupure arrive trop tôt (décalage voix/image). Avec : le trou est
                    # rempli de silence, l'audio reste calé sur la vidéo (qui, elle, garde le trou via fps=30).
                    "-vn", "-af", "aresample=async=1:first_pts=0", "-acodec", "libmp3lame", "-q:a", "4",
                    str(local_output)
                ])

                duration_seconds = ffprobe_duration_seconds(str(local_output))
                converted_files.append({
                    "sourceFinalName": file.finalName, "sourceKey": file.key,
                    "participantName": participant_name, "participantId": participant_id,
                    "displayFinalName": display_name, "storedFinalName": stored_name,
                    "convertedPath": str(local_output), "convertedSizeBytes": local_output.stat().st_size,
                    "type": "audio", "role": role,
                    "streamStartMs": stream_start_ms, "durationSeconds": duration_seconds
                })

            elif lower.endswith(".webm"):
                local_output = tmp / replace_extension(local_input.name, ".mp4")
                display_name = replace_extension(file.finalName, ".mp4")
                stored_name = build_unique_processed_filename(display_name, file.key)

                # CORRECTION DÉFORMATION : scale + pad (proportions conservées),
                # au lieu de l'ancien scale=1920:1080 qui étirait l'image.
                run_ffmpeg([
                    "ffmpeg", "-y", "-threads", FFMPEG_THREADS, "-i", str(local_input),
                    "-c:v", "libx264", "-preset", "veryfast", "-crf", "20",
                    "-c:a", "aac", "-b:a", "128k",
                    "-vf",
                    "fps=30,"
                    "scale=1920:1080:force_original_aspect_ratio=decrease:flags=lanczos,"
                    "pad=1920:1080:(ow-iw)/2:(oh-ih)/2:color=black,setsar=1",
                    str(local_output)
                ])

                duration_seconds = ffprobe_duration_seconds(str(local_output))
                converted_files.append({
                    "sourceFinalName": file.finalName, "sourceKey": file.key,
                    "participantName": participant_name, "participantId": participant_id,
                    "displayFinalName": display_name, "storedFinalName": stored_name,
                    "convertedPath": str(local_output), "convertedSizeBytes": local_output.stat().st_size,
                    "type": "video", "role": role,
                    "streamStartMs": stream_start_ms, "durationSeconds": duration_seconds
                })

        print(f"[PROCESS] kept {len(converted_files)} converted files after filtering", flush=True)

        for item in converted_files:
            processed_key = build_processed_key(item["storedFinalName"], payload.date, payload.coachName, payload.clienteName)
            print(f"[PROCESS] upload {item['convertedPath']} -> s3://{S3_BUCKET_ENV}/{processed_key}", flush=True)
            s3.upload_file(item["convertedPath"], S3_BUCKET_ENV, processed_key)
            processed_files.append({
                "bucket": S3_BUCKET_ENV, "key": processed_key,
                "participantName": item["participantName"], "participantId": item["participantId"],
                "displayFinalName": item["displayFinalName"], "storedFinalName": item["storedFinalName"],
                "sizeBytes": item["convertedSizeBytes"], "type": item["type"], "role": item["role"],
                "streamStartMs": item["streamStartMs"], "durationSeconds": item["durationSeconds"]
            })

        manifest = {
            "meetingId": payload.meetingId, "room": payload.room, "date": payload.date,
            "coachName": payload.coachName, "clienteName": payload.clienteName,
            "label": build_session_label(payload.date, payload.coachName, payload.clienteName),
            "processedFiles": processed_files,
        }
        manifest_path = tmp / "_session_manifest.json"
        manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8")
        manifest_key = build_manifest_key(payload.date, payload.coachName, payload.clienteName)
        print(f"[PROCESS] upload manifest -> s3://{S3_BUCKET_ENV}/{manifest_key}", flush=True)
        s3.upload_file(str(manifest_path), S3_BUCKET_ENV, manifest_key)

    return {
        "status": "processed", "meetingId": payload.meetingId, "room": payload.room, "date": payload.date,
        "coachName": payload.coachName, "clienteName": payload.clienteName, "fileCount": payload.fileCount,
        "downloadedCount": len(downloaded_files), "convertedCount": len(converted_files),
        "uploadedProcessedCount": len(processed_files), "skippedCount": len(skipped_files),
        "files": downloaded_files, "convertedFiles": converted_files, "processedFiles": processed_files,
        "manifestKey": build_manifest_key(payload.date, payload.coachName, payload.clienteName),
        "skippedFiles": skipped_files
    }


@app.post("/build-final-video")
def build_final_video(payload: BuildFinalVideoPayload, background: BackgroundTasks, x_api_key: str = Header(default="")):
    """Lance le montage final EN TÂCHE DE FOND et répond tout de suite (le proxy Railway coupait à 5 min → 502).
    À la fin : dépôt du MP4 dans le dossier Drive de la cliente (ou le dossier de repli), case Airtable cochée,
    et copie de secours sur S3 final/ seulement si le dépôt Drive a échoué."""
    if x_api_key != API_KEY:
        raise HTTPException(status_code=401, detail="invalid api key")

    # Vérifie que le manifest existe avant d'accepter (erreur immédiate et visible côté n8n).
    manifest_key = build_manifest_key(payload.date, payload.coachName, payload.clienteName)
    try:
        get_s3().head_object(Bucket=S3_BUCKET_ENV, Key=manifest_key)
    except Exception as e:
        raise HTTPException(status_code=404, detail=f"manifest not found for this session: {str(e)}")

    label = build_final_label(payload.date, payload.coachName, payload.clienteName, payload.sessionType)
    folder_id = (payload.driveFolderId or "").strip() or DRIVE_FALLBACK_FOLDER_ID
    destination = ("dossier perso" if (payload.driveFolderId or "").strip()
                   else ("dossier de repli" if DRIVE_FALLBACK_FOLDER_ID else "S3 final/ (Drive non configuré)"))
    with _PROCESS_IN_FLIGHT_LOCK:
        if manifest_key in _PROCESS_IN_FLIGHT:
            raise HTTPException(status_code=409, detail="conversion still running for this session")
        if manifest_key in _FINAL_IN_FLIGHT:
            return {"status": "already_running", "meetingId": payload.meetingId, "room": payload.room}
        _FINAL_IN_FLIGHT.add(manifest_key)
    background.add_task(_build_final_video_job, payload, manifest_key)
    return {"status": "accepted", "meetingId": payload.meetingId, "room": payload.room,
            "finalName": f"{label}.mp4", "sessionType": payload.sessionType or "Test de niveau",
            "driveDestination": destination, "driveFolderId": folder_id or None,
            "airtableRecordId": payload.airtableRecordId}


def load_session_tracks(date_value, coach_name, cliente_name, tmp: Path, s3):
    """Relit le manifest processed/ d'une séance et renvoie (tracks, timeline) comme dans le montage final."""
    manifest_key = build_manifest_key(date_value, coach_name, cliente_name)
    local_manifest = tmp / "_session_manifest.json"
    s3.download_file(S3_BUCKET_ENV, manifest_key, str(local_manifest))
    manifest = json.loads(local_manifest.read_text(encoding="utf-8"))
    tracks = []
    for f in manifest.get("processedFiles", []):
        if f.get("role") == "cliente" and cliente_name and not same_client_name(f.get("participantName") or "", cliente_name):
            continue
        start_ms, duration_s = f.get("streamStartMs"), float(f.get("durationSeconds") or 0)
        if start_ms is None or duration_s <= 0:
            continue
        tracks.append({"key": f["key"], "role": f["role"], "type": f["type"],
                       "participantName": f.get("participantName"), "participantId": f.get("participantId"),
                       "storedFinalName": f.get("storedFinalName") or f["key"].split("/")[-1],
                       "startMs": int(start_ms), "endMs": int(start_ms + duration_s * 1000), "durationSeconds": duration_s})
    pick = lambda role, typ: [t for t in tracks if t["role"] == role and t["type"] == typ]
    timeline = build_timeline(pick("cliente", "video"), pick("cliente", "audio"), pick("coach", "video"), pick("coach", "audio"), 3600.0)
    timeline = [s for s in timeline if float(s["durationSeconds"]) >= MIN_SEGMENT_SECONDS]
    return tracks, timeline, manifest


_SPORT_IN_FLIGHT: set = set()


def _build_sport_extract_job(payload: BuildSportExtractPayload, out_name: str) -> None:
    tmp = Path(tempfile.mkdtemp(prefix="sport-"))
    try:
        s3 = get_s3()
        tracks, timeline, manifest = load_session_tracks(payload.date, payload.coachName, payload.clienteName, tmp, s3)
        if not timeline:
            raise RuntimeError("timeline vide (manifest sans co-présence coach + cliente)")
        segs = payload.segments or [[payload.startSec, payload.endSec]]
        total_s = round(sum(float(x["durationSeconds"]) for x in timeline))
        windows = []
        for seg in segs:
            st, en = (list(seg) + [None, None])[:2]
            if st is None:
                raise RuntimeError("segment sans début")
            a = abs_ms_for_timeline_offset(timeline, float(st))
            if a is None:
                raise RuntimeError(f"startSec {st} au-delà de la vidéo montée ({total_s} s)")
            b = abs_ms_for_timeline_offset(timeline, float(en)) if (en is not None and float(en) > float(st)) else None
            windows.append((a, b))
        coach_videos = [t for t in tracks if t["role"] == "coach" and t["type"] == "video"]
        coach_audios = [t for t in tracks if t["role"] == "coach" and t["type"] == "audio"]
        out_path = tmp / out_name
        print(f"[SPORT] extrait manuel (caméra coach seule) : {segs} → {out_name}", flush=True)
        rendered = render_coach_only_extract(windows[0][0], windows[0][1], coach_videos, coach_audios, {}, tmp, s3, out_path,
                                             room=manifest.get("room") or "", windows=windows)
        folder_id = (payload.driveFolderId or "").strip() or DRIVE_FALLBACK_FOLDER_ID
        if not (folder_id and rclone_drive_configured()):
            raise RuntimeError("pas de dossier Drive cible / rclone non configuré")
        res = upload_to_drive(out_path, folder_id, out_name)
        url = res.get("url") or ""
        print(f"[SPORT][DRIVE] OK -> {url or res.get('id')} ({round(rendered)} s)", flush=True)
        airtable_set_sport_video(payload.airtableRecordId or "", url, payload.source)
    except Exception as e:
        import traceback
        print(f"[SPORT][ERREUR] {e}\n{traceback.format_exc()[-2000:]}", flush=True)
        send_alert("extrait séance sport (manuel)", f"{payload.clienteName} {payload.date}", str(e))
        # Trace lisible dans Airtable (le webhook d'alerte n'est pas toujours configuré)
        try:
            airtable_set_sport_marker(payload.airtableRecordId or "", f"ERREUR {payload.source} : {str(e)[:200]}")
        except Exception:
            pass
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
        with _PROCESS_IN_FLIGHT_LOCK:
            _SPORT_IN_FLIGHT.discard(out_name)


@app.post("/build-sport-extract", status_code=202)
def build_sport_extract(payload: BuildSportExtractPayload, background: BackgroundTasks, x_api_key: str = Header(default="")):
    """Découpe l'extrait « Entrainement BILAN de … » dans une vidéo finale déjà sur Drive, avec des timecodes donnés
    à la main. Tâche de fond ; dépôt dans le même dossier Drive ; URL écrite dans Airtable."""
    if x_api_key != API_KEY:
        raise HTTPException(status_code=401, detail="invalid api key")
    if not rclone_drive_configured():
        raise HTTPException(status_code=503, detail="rclone Drive non configuré")
    try:
        get_s3().head_object(Bucket=S3_BUCKET_ENV, Key=build_manifest_key(payload.date, payload.coachName, payload.clienteName))
    except Exception as e:
        raise HTTPException(status_code=404, detail=f"manifest not found for this session: {str(e)}")
    out_name = build_sport_filename(payload.date, payload.coachName, payload.clienteName)
    with _PROCESS_IN_FLIGHT_LOCK:
        if out_name in _SPORT_IN_FLIGHT:
            return {"status": "already_running", "fileName": out_name}
        _SPORT_IN_FLIGHT.add(out_name)
    background.add_task(_build_sport_extract_job, payload, out_name)
    if payload.startSec is None and not payload.segments:
        raise HTTPException(status_code=422, detail="startSec ou segments requis")
    return {"status": "accepted", "fileName": out_name, "driveFolderId": payload.driveFolderId or DRIVE_FALLBACK_FOLDER_ID,
            "startSec": payload.startSec, "endSec": payload.endSec, "segments": payload.segments,
            "airtableRecordId": payload.airtableRecordId,
            "rendu": "caméra coach seule, plein écran"}


@app.post("/deliver-recording", status_code=202)
def deliver_recording(payload: DeliverRecordingPayload, background: BackgroundTasks, x_api_key: str = Header(default="")):
    if x_api_key != API_KEY:
        raise HTTPException(status_code=401, detail="invalid api key")
    try:
        get_s3().head_object(Bucket=payload.bucket, Key=payload.key)
    except Exception as e:
        raise HTTPException(status_code=404, detail=f"recording not found: {str(e)}")
    job_key = f"deliver:{payload.bucket}/{payload.key}"
    with _PROCESS_IN_FLIGHT_LOCK:
        if job_key in _FINAL_IN_FLIGHT:
            return {"status": "already_running", "room": payload.room}
        _FINAL_IN_FLIGHT.add(job_key)
    background.add_task(_deliver_recording_job, payload, job_key)
    label = build_final_label(payload.date, payload.coachName, payload.clienteName, payload.sessionType)
    return {"status": "accepted", "room": payload.room, "finalName": f"{label}.mp4",
            "airtableRecordId": payload.airtableRecordId}


def _deliver_recording_job(payload: DeliverRecordingPayload, job_key: str):
    started = time.time()
    try:
        with HEAVY_JOB_LOCK:
            result = _deliver_recording_impl(payload)
        print(f"[DAILY] fin {payload.room} en {round(time.time() - started)} s : {result.get('status')}", flush=True)
        if result.get("status") == "finalized_s3_only":
            send_alert("dépôt Drive", payload.room, "enregistrement Daily pas déposé sur Drive : copie dans S3 final/")
    except Exception as e:
        print(f"[DAILY][ERREUR] {payload.room} : {e}", flush=True)
        send_alert("enregistrement Daily", payload.room, e)
    finally:
        with _PROCESS_IN_FLIGHT_LOCK:
            _FINAL_IN_FLIGHT.discard(job_key)


def _deliver_recording_impl(payload: DeliverRecordingPayload) -> dict:
    s3 = get_s3()
    final_name = safe_filename(build_final_filename(payload.date, payload.coachName, payload.clienteName,
                                                    payload.sessionType))
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        source = tmp / "daily_recording"
        print(f"[DAILY] download s3://{payload.bucket}/{payload.key}", flush=True)
        s3.download_file(payload.bucket, payload.key, str(source))
        probe = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=format_name",
                                "-of", "default=noprint_wrappers=1:nokey=1", str(source)],
                               capture_output=True, text=True)
        fmt = (probe.stdout or "").strip()
        print(f"[DAILY] format détecté : {fmt or 'inconnu'}", flush=True)
        final_output = tmp / final_name
        if "mp4" in fmt:
            source.rename(final_output)            # déjà du MP4 : on dépose tel quel
        elif "webm" in fmt or "matroska" in fmt:     # VP8/VP9/Opus : interdits en MP4 → réencodage direct
            run_ffmpeg(["ffmpeg", "-y", "-threads", FFMPEG_THREADS, "-i", str(source),
                        "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                        "-c:a", "aac", "-b:a", "160k", "-movflags", "+faststart", str(final_output)])
        else:
            try:                                    # autre conteneur : réemballage sans réencodage
                run_ffmpeg(["ffmpeg", "-y", "-i", str(source), "-c", "copy", "-movflags", "+faststart",
                            str(final_output)])
            except Exception:                       # codecs incompatibles MP4 : réencodage
                run_ffmpeg(["ffmpeg", "-y", "-threads", FFMPEG_THREADS, "-i", str(source),
                            "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                            "-c:a", "aac", "-b:a", "160k", "-movflags", "+faststart", str(final_output)])
        return deliver_final_file(final_output, final_name, payload)


def _build_final_video_job(payload: BuildFinalVideoPayload, manifest_key: str = ""):
    started = time.time()
    try:
        with HEAVY_JOB_LOCK:
            print(f"[FINAL] début montage {payload.room} (threads ffmpeg={FFMPEG_THREADS})", flush=True)
            result = _build_final_video_impl(payload)
        print(f"[FINAL] fin {payload.room} en {round((time.time() - started) / 60)} min : "
              f"{(result or {}).get('status')}", flush=True)
        if (result or {}).get("status") == "finalized_s3_only":
            send_alert("dépôt Drive", payload.room, "vidéo montée mais pas déposée sur Drive : copie dans S3 final/")
    except Exception as e:
        detail = getattr(e, "detail", None) or str(e)
        print(f"[FINAL][ERREUR] {payload.room} : {detail}", flush=True)
        send_alert("montage", payload.room, detail)
    finally:
        with _PROCESS_IN_FLIGHT_LOCK:
            _FINAL_IN_FLIGHT.discard(manifest_key)


def _build_final_video_impl(payload: BuildFinalVideoPayload):
    s3 = get_s3()
    manifest_key = build_manifest_key(payload.date, payload.coachName, payload.clienteName)
    print(f"[FINAL] download manifest s3://{S3_BUCKET_ENV}/{manifest_key}", flush=True)

    output_width = int(payload.outputWidth or 1920)
    output_height = int(payload.outputHeight or 1080)
    coach_width = int(payload.coachWidth or 360)
    video_crf = str(payload.videoCrf or 18)
    guard_seconds = float((payload.safetyMinutes or 60) * 60)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        local_manifest = tmp / "_session_manifest.json"

        try:
            s3.download_file(S3_BUCKET_ENV, manifest_key, str(local_manifest))
        except Exception as e:
            raise HTTPException(status_code=404, detail=f"manifest not found for this session: {str(e)}")

        manifest = json.loads(local_manifest.read_text(encoding="utf-8"))
        processed_files = manifest.get("processedFiles", [])
        if not processed_files:
            raise HTTPException(status_code=404, detail="no processed files found in manifest")

        # filtre cliente ciblée
        filtered_processed = []
        for f in processed_files:
            participant_name = f.get("participantName") or ""
            role = f.get("role")
            if role == "cliente" and payload.clienteName and not same_client_name(participant_name, payload.clienteName):
                continue
            filtered_processed.append(f)

        print(f"[FINAL] processed_files total={len(processed_files)} filtered={len(filtered_processed)}", flush=True)
        if not filtered_processed:
            raise HTTPException(status_code=404, detail="no processed files left after client filtering")

        tracks = []
        for f in filtered_processed:
            start_ms = f.get("streamStartMs")
            duration_s = float(f.get("durationSeconds") or 0)
            if start_ms is None or duration_s <= 0:
                continue
            tracks.append({
                "key": f["key"], "role": f["role"], "type": f["type"],
                "participantName": f.get("participantName"), "participantId": f.get("participantId"),
                "storedFinalName": f.get("storedFinalName") or f["key"].split("/")[-1],
                "startMs": int(start_ms), "endMs": int(start_ms + duration_s * 1000),
                "durationSeconds": duration_s,
            })

        cliente_videos = [t for t in tracks if t["role"] == "cliente" and t["type"] == "video"]
        cliente_audios = [t for t in tracks if t["role"] == "cliente" and t["type"] == "audio"]
        coach_videos = [t for t in tracks if t["role"] == "coach" and t["type"] == "video"]
        coach_audios = [t for t in tracks if t["role"] == "coach" and t["type"] == "audio"]

        print(f"[FINAL] cliente_videos={len(cliente_videos)} cliente_audios={len(cliente_audios)} "
              f"coach_videos={len(coach_videos)} coach_audios={len(coach_audios)}", flush=True)

        if not cliente_videos:
            raise HTTPException(status_code=400, detail="missing cliente video tracks")
        if not coach_videos:
            raise HTTPException(status_code=400, detail="missing coach video tracks")

        timeline = build_timeline(cliente_videos, cliente_audios, coach_videos, coach_audios, guard_seconds)
        print(f"[FINAL] timeline_segments={len(timeline)}", flush=True)
        if not timeline:
            raise HTTPException(status_code=400, detail="no co-presence segment found (coach + cliente never together)")

        # téléchargement des pistes nécessaires
        needed_keys = set()
        for seg in timeline:
            needed_keys.add(seg["baseKey"])
            for k in ("coachVideoKey", "clienteAudioKey", "coachAudioKey"):
                if seg.get(k):
                    needed_keys.add(seg[k])

        name_by_key = {t["key"]: t["storedFinalName"] for t in tracks}
        local_files_by_key = {}
        for key in needed_keys:
            local_path = tmp / safe_filename(name_by_key[key])
            print(f"[FINAL] download track s3://{S3_BUCKET_ENV}/{key} -> {local_path}", flush=True)
            s3.download_file(S3_BUCKET_ENV, key, str(local_path))
            local_files_by_key[key] = local_path

        skipped_tiny = [s for s in timeline if float(s["durationSeconds"]) < MIN_SEGMENT_SECONDS]
        if skipped_tiny:
            print(f"[FINAL] {len(skipped_tiny)} morceau(x) < {MIN_SEGMENT_SECONDS}s ignoré(s)", flush=True)
            timeline = [s for s in timeline if float(s["durationSeconds"]) >= MIN_SEGMENT_SECONDS]

        rendered_segments = []
        for idx, seg in enumerate(timeline, start=1):
            segment_output = tmp / f"segment_{idx:03d}.mp4"
            print(
                f"[FINAL][SEGMENT {idx}] base={seg['baseRole']} duration={round(seg['durationSeconds'],3)}s "
                f"coachOverlay={'yes' if seg.get('coachVideoKey') else 'no'} "
                f"audio={'+'.join([x for x in (['cliente'] if seg.get('clienteAudioKey') else []) + (['coach'] if seg.get('coachAudioKey') else [])]) or 'none'}",
                flush=True
            )
            cmd = build_segment_command(seg, segment_output, local_files_by_key,
                                        output_width, output_height, coach_width, video_crf)
            run_ffmpeg(cmd)
            if not segment_output.exists() or segment_output.stat().st_size == 0:
                raise HTTPException(status_code=500, detail=f"rendered segment is empty: {segment_output.name}")
            rendered_segments.append(segment_output)

        if not rendered_segments:
            raise HTTPException(status_code=500, detail="no rendered segments produced")

        concat_list = tmp / "concat_list.txt"
        concat_content = "\n".join(f"file '{escape_concat_path(s)}'" for s in rendered_segments) + "\n"
        concat_list.write_text(concat_content, encoding="utf-8")
        print(f"[FINAL] concat_list content:\n{concat_content}", flush=True)

        final_output_name = safe_filename(build_final_filename(payload.date, payload.coachName, payload.clienteName,
                                                                payload.sessionType))
        final_output = tmp / final_output_name

        print("[FINAL] concatenating segments", flush=True)
        run_ffmpeg(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(concat_list), "-c", "copy", str(final_output)])

        if not final_output.exists() or final_output.stat().st_size == 0:
            raise HTTPException(status_code=500, detail="final output is empty after concat")

        total_duration = sum(float(seg["durationSeconds"]) for seg in timeline)
        print(f"[FINAL] montage terminé : {final_output_name} ({final_output.stat().st_size} octets, "
              f"{round(total_duration)} s)", flush=True)

        result = deliver_final_file(final_output, final_output_name, payload)
        # --- Extrait « séance sport » (bilans) : jamais bloquant pour la vidéo principale ---
        try:
            sport = produce_sport_extract(payload, final_output, timeline, tracks, local_files_by_key, tmp, s3)
        except Exception as e:
            import traceback
            print(f"[SPORT][ERREUR] {traceback.format_exc()[-2000:]}", flush=True)
            sport = {"status": "error", "reason": str(e)[:300]}
        if sport.get("status") in ("none", "error") and is_bilan(payload.sessionType):
            try:
                airtable_set_sport_marker(payload.airtableRecordId or "", f"PAS D'EXTRAIT : {sport.get('reason', '')[:200]}")
            except Exception:
                pass
        print(f"[SPORT] résultat : {sport}", flush=True)
        if sport.get("status") in ("none", "error", "s3_only") and is_bilan(payload.sessionType):
            send_alert("extrait séance sport", payload.room, f"{sport.get('status')} — {sport.get('reason') or sport.get('fileName')}")
        result["sport"] = sport
        return result


# =========================
# REPLAY DES LIVES COLLECTIFS (12/12/2026)
# =========================
# Problème corrigé : quand la connexion du coach saute, Daily coupe sa piste micro et en démarre une
# NOUVELLE dans S3 (nouveau fichier cam-audio, parfois nouveau participant_id). Les workflows n8n ne
# prenaient qu'UN fichier audio → replay muet après la coupure (12/12 : 8h à ~10 min, 8h30 à 22:18).
# Ici on prend TOUTES les pistes : chaque morceau vidéo du coach est remis à sa place dans le temps
# (trou = écran noir), et TOUS les morceaux audio (coach + participantes) sont posés à leur heure réelle
# puis mixés → le replay contient la conversation complète (questions des clientes comprises).
# L'heure de début de chaque morceau est dans le nom du fichier Daily : <session>-<participant>-cam-<type>-<début ms>.

class LiveReplayPayload(BaseModel):
    bucket: str = "records-clientes"
    room: Optional[str] = None
    keys: List[str]                          # toutes les pistes brutes Daily de la séance (audio + vidéo)
    coachParticipantIds: List[str]           # participant_id du coach (plusieurs s'il s'est reconnecté)
    finalName: str                           # ex. « S6 12 décembre.mp4 »
    driveFolderId: str                       # dossier Drive des replays
    includeParticipantsAudio: bool = True    # mixer aussi le micro des participantes (questions)
    deleteAfter: bool = True                 # supprimer de S3 les pistes utilisées une fois le replay SUR Drive
    speakerView: bool = True                 # 22/12/2026 : montrer la cliente qui parle (plein écran, coach en vignette)
    minSpeechSeconds: float = 3.0            # durée minimale d'une prise de parole pour basculer l'image
    deleteKeys: List[str] = []               # vidéos clientes DÉJÀ copiées sur Drive par n8n : supprimées de S3 après le replay
    debugPlan: bool = False                  # dépose un <finalName>.plan.json (qui est à l'écran et quand) à côté du replay
    debugThumbsOnly: bool = False            # DEBUG : ne rend pas le replay, dépose juste 1 vignette par plan (vérif caméra)
    debugLabels: dict = {}                    # DEBUG : pid -> prénom, pour nommer les vignettes


def ffprobe_start_seconds(path: str) -> float:
    """Horodatage du 1er élément du fichier (0 si inconnu)."""
    r = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=start_time",
                        "-of", "default=noprint_wrappers=1:nokey=1", path], capture_output=True, text=True)
    try:
        return max(0.0, float((r.stdout or "").strip()))
    except Exception:
        return 0.0

# ---------- Vue « qui parle » (22/12/2026) ----------
# Quand une cliente parle au moins minSpeechSeconds, l'image passe sur sa caméra en plein écran, le coach reste
# visible en vignette en bas à droite. Détection : niveau de SON de son micro, comparé à SON propre bruit de fond.
SV_FPS = 30
SV_WIN = 0.1            # fenêtre d'analyse (s)
SV_GAP_FILL = 0.8       # silences courts (respiration) ignorés dans une prise de parole
SV_PAD_BEFORE = 0.3
SV_PAD_AFTER = 0.8
SV_MIN_SHOT = 2.0       # après découpage des chevauchements, on ne garde pas un plan plus court
SV_NOISY_RATIO = 0.35   # micro « actif » plus de 35 % du temps → micro bruyant (télé, écho) → ignoré


def _speech_segments(wav: Path, min_s: float):
    """Prises de parole [(début s, fin s)] relatives au début du fichier, + statistiques."""
    import numpy as np
    proc = subprocess.run(["ffmpeg", "-v", "error", "-i", str(wav), "-ac", "1", "-ar", "8000",
                           "-f", "s16le", "-"], capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(f"lecture audio impossible : {proc.stderr[-300:]}")
    x = np.frombuffer(proc.stdout, dtype=np.int16).astype(np.float32)
    w = int(8000 * SV_WIN)
    n = len(x) // w
    if n < 50:
        return [], {"reason": "trop court"}
    rms = np.sqrt(np.mean(x[: n * w].reshape(n, w) ** 2, axis=1))
    db = 20 * np.log10(rms / 32768.0 + 1e-9)
    audible = db > -85                                   # micro coupé = silence numérique
    if audible.sum() < 50:
        return [], {"reason": "micro coupé"}
    floor = float(np.percentile(db[audible], 20))
    thr = max(floor + 18.0, -42.0)
    active = db > thr
    # combler les petits silences
    gap = int(SV_GAP_FILL / SV_WIN)
    idx = np.flatnonzero(active)
    segs = []
    if len(idx):
        start = prev = int(idx[0])
        for i in idx[1:]:
            i = int(i)
            if i - prev > gap + 1:
                segs.append((start, prev + 1))
                start = i
            prev = i
        segs.append((start, prev + 1))
    out = []
    for a, b in segs:
        dur = (b - a) * SV_WIN
        if dur < min_s:
            continue
        if active[a:b].mean() < 0.5:                     # pas assez dense pour être de la parole
            continue
        out.append((max(0.0, a * SV_WIN - SV_PAD_BEFORE), b * SV_WIN + SV_PAD_AFTER))
    ratio = float(active[audible].mean())
    stats = {"floorDb": round(floor, 1), "thrDb": round(thr, 1), "activeRatio": round(ratio, 3),
             "audibleSeconds": round(float(audible.sum()) * SV_WIN)}
    if ratio > SV_NOISY_RATIO and audible.sum() * SV_WIN > 300:
        stats["reason"] = "micro bruyant ignoré"
        return [], stats
    return out, stats


def _sv_encode_args():
    return ["-an", "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
            "-r", str(SV_FPS), "-video_track_timescale", "15360"]


def _sv_mmss(ms):
    total = max(0, int(round(ms)))
    s = total // 1000
    return f"{s // 60:02d}:{s % 60:02d}"


def _speaker_view(tmp: Path, s3, bucket: str, audios: list, client_videos: list,
                  coach_video: Path, t0: int, t1: int, min_s: float, debug_thumbs: bool = False):
    """Renvoie (chemin vidéo avec vue « qui parle » ou None, infos)."""
    # 1. prises de parole des participantes (heure absolue ms)
    shots = []
    stats_by_pid = {}
    for a in audios:
        if a["coach"] or not a.get("path"):
            continue
        segs, st = _speech_segments(a["path"], min_s)
        pid = a["participantId"].lower()
        stats_by_pid.setdefault(pid, []).append({**st, "segments": len(segs)})
        for s0, s1 in segs:
            shots.append({"pid": pid, "s": a["startMs"] + int(s0 * 1000), "e": a["startMs"] + int(s1 * 1000)})
    for pid, st in stats_by_pid.items():
        print(f"[LIVE][VUE QUI PARLE] participante {pid[:8]} : {st}", flush=True)
    if not shots:
        return None, {"enabled": True, "shots": 0, "reason": "aucune prise de parole détectée"}

    # 2. une seule personne à l'écran à la fois. À un passage de parole, la NOUVELLE intervenante
    #    prend l'écran dès son attaque : on COUPE la précédente à cet instant (en lui laissant au moins
    #    SV_MIN_SHOT pour éviter le clignotement). Ancien bug : la 1re arrivée gardait la fenêtre jusqu'à
    #    SA propre fin, donc on voyait encore l'intervenante précédente quand la suivante parlait déjà.
    shots.sort(key=lambda x: x["s"])
    min_ms = int(SV_MIN_SHOT * 1000)
    clean = []
    for sh in shots:
        s = max(sh["s"], t0)
        e = min(sh["e"], t1)
        if e - s <= 0:
            continue
        if clean and sh["pid"] == clean[-1]["pid"] and s - clean[-1]["e"] < 2000:
            clean[-1]["e"] = max(clean[-1]["e"], e)          # même intervenante : on prolonge
            continue
        if clean and s < clean[-1]["e"]:                     # chevauchement avec une AUTRE intervenante
            prev = clean[-1]
            onset = max(s, prev["s"] + min_ms)               # la précédente garde au moins SV_MIN_SHOT
            prev["e"] = min(prev["e"], onset)
            s = onset                                        # la nouvelle démarre à la prise de relais
        if e - s >= min_ms:
            clean.append({**sh, "s": s, "e": e})
    if not clean:
        return None, {"enabled": True, "shots": 0, "reason": "prises de parole trop courtes"}

    # 3. caméras des clientes qui ont parlé (seulement celles-là sont téléchargées)
    needed = {sh["pid"] for sh in clean}
    cams = {}
    for n, cv in enumerate(client_videos, start=1):
        if cv["participantId"] not in needed:
            continue
        raw = tmp / f"cam_{n:03d}.webm"
        s3.download_file(bucket, cv["key"], str(raw))
        if raw.stat().st_size < MIN_VIDEO_BYTES:
            raw.unlink()
            continue
        lead = ffprobe_start_seconds(str(raw))
        start = cv["startMs"] + (int(round(lead * 1000)) if 0 < lead < 300 else 0)
        cams.setdefault(cv["participantId"], []).append({"path": raw, "startMs": start})

    # 4. un petit clip plein écran par prise de parole, calé sur la grille d'images du replay
    total_frames = int(round((t1 - t0) / 1000.0 * SV_FPS))
    vf = (f"fps={SV_FPS},scale=1920:1080:force_original_aspect_ratio=decrease:flags=lanczos,"
          "pad=1920:1080:(ow-iw)/2:(oh-ih)/2:color=black,setsar=1,format=yuv420p")
    placed = []
    for k, sh in enumerate(clean, start=1):
        pieces = sorted(cams.get(sh["pid"], []), key=lambda c: c["startMs"])
        cam = None
        for c in pieces:
            if c["startMs"] <= sh["s"] + 500:
                cam = c
        if cam is None:
            later = [c for c in pieces if sh["s"] < c["startMs"] < sh["e"] - SV_MIN_SHOT * 1000]
            if not later:
                continue                                     # caméra coupée : on reste sur le coach
            cam = later[0]
            sh = {**sh, "s": cam["startMs"]}
        fs = int(round((sh["s"] - t0) / 1000.0 * SV_FPS))
        fe = min(int(round((sh["e"] - t0) / 1000.0 * SV_FPS)), total_frames)
        if placed and fs < placed[-1]["fe"]:
            fs = placed[-1]["fe"]
        if fe - fs < SV_MIN_SHOT * SV_FPS:
            continue
        offset = max(0.0, (t0 + fs * 1000.0 / SV_FPS - cam["startMs"]) / 1000.0)
        clip = tmp / f"shot_{k:03d}.mp4"
        try:
            run_ffmpeg(["ffmpeg", "-y", "-threads", FFMPEG_THREADS, "-ss", f"{offset:.3f}", "-i", str(cam["path"]),
                        "-frames:v", str(fe - fs), "-vf", vf] + _sv_encode_args() + [str(clip)])
            got = int(round(ffprobe_duration_seconds(str(clip)) * SV_FPS))
        except Exception as e:
            print(f"[LIVE][VUE QUI PARLE] plan {k} ignoré : {e}", flush=True)
            continue
        if got < fe - fs:                                    # la caméra s'arrête avant la fin de la prise de parole
            fe = fs + got
        if fe - fs < SV_MIN_SHOT * SV_FPS:
            continue
        placed.append({"fs": fs, "fe": fe, "clip": clip, "pid": sh["pid"]})
    for lst in cams.values():
        for c in lst:
            try:
                c["path"].unlink()
            except Exception:
                pass
    if not placed:
        return None, {"enabled": True, "shots": 0, "reason": "pas de caméra pendant les prises de parole"}

    # DEBUG : une vignette (1 image) par plan extrait, pour vérifier visuellement quelle caméra
    # sort pour chaque pid, sans payer le rendu complet.
    if debug_thumbs:
        thumbs = []
        for i, pl in enumerate(placed, start=1):
            jpg = tmp / f"thumb_{i:03d}.jpg"
            try:
                run_ffmpeg(["ffmpeg", "-y", "-i", str(pl["clip"]), "-frames:v", "1", "-q:v", "3", str(jpg)])
            except Exception as e:
                print(f"[LIVE][THUMB] plan {i} : {e}", flush=True)
                continue
            thumbs.append({"i": i, "pid": pl["pid"], "file": str(jpg),
                           "start": _sv_mmss(pl["fs"] * 1000.0 / SV_FPS),
                           "end": _sv_mmss(pl["fe"] * 1000.0 / SV_FPS)})
        plan = [{"pid": pl["pid"], "start": _sv_mmss(pl["fs"] * 1000.0 / SV_FPS),
                 "end": _sv_mmss(pl["fe"] * 1000.0 / SV_FPS)} for pl in placed]
        return None, {"enabled": True, "debugThumbs": thumbs, "plan": plan, "statsByPid": stats_by_pid}

    # 5. piste « clientes » : chaque plan posé à sa position RÉELLE (images mesurées) -> zéro dérive.
    # Avant (bug) : le curseur avançait de la durée THÉORIQUE du plan (pl["fe"]), mais le clip réel
    # pouvait faire quelques images de moins/plus (reconnexion, caméra courte, arrondi d'encodage).
    # Le collage -c copy accumulait alors l'écart -> l'incrustation glissait sur la mauvaise personne.
    # Désormais on mesure les images réellement écrites (cursor) et on bâtit l'enable sur ces positions.
    parts, cursor, windows = [], 0, []
    for m, pl in enumerate(placed, start=1):
        start = pl["fs"] if pl["fs"] > cursor else cursor
        if start > cursor:
            blk = tmp / f"sv_black_{m:03d}.mp4"
            run_ffmpeg(["ffmpeg", "-y", "-f", "lavfi", "-i", f"color=c=black:s=1920x1080:r={SV_FPS}",
                        "-frames:v", str(start - cursor)] + _sv_encode_args() + [str(blk)])
            parts.append(blk)
            cursor = start
        have = int(round(ffprobe_duration_seconds(str(pl["clip"])) * SV_FPS))
        n = min(pl["fe"] - start, have)
        if n < int(round(SV_MIN_SHOT * SV_FPS)):
            continue
        if n != have:
            cut = tmp / f"shot_cut_{m:03d}.mp4"
            run_ffmpeg(["ffmpeg", "-y", "-i", str(pl["clip"]), "-frames:v", str(n)]
                       + _sv_encode_args() + [str(cut)])
            pl["clip"] = cut
        parts.append(pl["clip"])
        windows.append((cursor, cursor + n))
        cursor += n
    if not windows:
        return None, {"enabled": True, "shots": 0, "reason": "plans trop courts apres recalage"}
    if total_frames > cursor:
        blk = tmp / "sv_black_end.mp4"
        run_ffmpeg(["ffmpeg", "-y", "-f", "lavfi", "-i", f"color=c=black:s=1920x1080:r={SV_FPS}",
                    "-frames:v", str(total_frames - cursor)] + _sv_encode_args() + [str(blk)])
        parts.append(blk)
    lst = tmp / "sv_concat.txt"
    lst.write_text("".join(f"file '{escape_concat_path(p)}'\n" for p in parts), encoding="utf-8")
    track = tmp / "sv_clientes.mp4"
    run_ffmpeg(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(lst), "-c", "copy", str(track)])

    enable = "+".join(f"between(t,{a / SV_FPS:.4f},{(b - 0.5) / SV_FPS:.4f})" for a, b in windows)
    graph = (f"[0:v]setpts=PTS-STARTPTS,split=2[main][p];"
             f"[p]scale=448:252,pad=456:260:4:4:color=white[pip];"
             f"[1:v]setpts=PTS-STARTPTS[cl];"
             f"[main][cl]overlay=0:0:eof_action=pass:enable='{enable}'[m2];"
             f"[m2][pip]overlay=W-w-32:H-h-32:eof_action=pass:enable='{enable}'[v]")
    script = tmp / "sv_filter.txt"
    script.write_text(graph, encoding="utf-8")
    out = tmp / "video_qui_parle.mp4"
    run_ffmpeg(["ffmpeg", "-y", "-threads", FFMPEG_THREADS, "-i", str(coach_video), "-i", str(track),
                "-filter_complex_script", str(script), "-map", "[v]"] + _sv_encode_args() + [str(out)])
    secs = round(sum(b - a for a, b in windows) / SV_FPS)
    print(f"[LIVE][VUE QUI PARLE] {len(windows)} plan(s) sur des clientes, {secs} s au total", flush=True)
    plan = [{"pid": pl["pid"],
             "start": _sv_mmss(pl["fs"] * 1000.0 / SV_FPS),
             "end": _sv_mmss(pl["fe"] * 1000.0 / SV_FPS)} for pl in placed]
    return out, {"enabled": True, "shots": len(windows), "seconds": secs,
                 "participants": len({pl['pid'] for pl in placed}),
                 "plan": plan, "statsByPid": stats_by_pid}


def _live_replay_impl(payload: LiveReplayPayload) -> dict:
    s3 = get_s3()
    coach_ids = {p.strip().lower() for p in payload.coachParticipantIds if p and p.strip()}
    if not coach_ids:
        raise RuntimeError("aucun participant_id coach fourni")

    tracks, client_videos = [], []
    for key in dict.fromkeys(payload.keys):            # dédoublonné, ordre conservé
        meta = extract_key_metadata(key)
        if not meta["participantId"] or meta["segmentStartMs"] is None:
            print(f"[LIVE] clé ignorée (format Daily inconnu) : {key}", flush=True)
            continue
        is_coach = meta["participantId"].lower() in coach_ids
        if meta["mediaKind"] == "video" and not is_coach:
            # vidéos des clientes : rangées par n8n dans leurs dossiers ; ici seulement pour la vue « qui parle »
            client_videos.append({"key": key, "participantId": meta["participantId"].lower(),
                                  "startMs": meta["segmentStartMs"]})
            continue
        if meta["mediaKind"] == "audio" and not is_coach and not payload.includeParticipantsAudio:
            continue
        tracks.append({"key": key, "kind": meta["mediaKind"], "coach": is_coach,
                       "participantId": meta["participantId"], "startMs": meta["segmentStartMs"]})

    coach_videos = [t for t in tracks if t["kind"] == "video"]
    audios = [t for t in tracks if t["kind"] == "audio"]
    print(f"[LIVE] {payload.room} : {len(coach_videos)} morceau(x) vidéo coach, "
          f"{sum(1 for a in audios if a['coach'])} morceau(x) audio coach, "
          f"{sum(1 for a in audios if not a['coach'])} audio(s) participantes", flush=True)
    if not coach_videos:
        raise RuntimeError("aucune piste vidéo du coach parmi les clés reçues")

    used_keys, tiny_keys = [], []
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)

        # --- 1. téléchargement + normalisation (durée fiable) ---
        for i, t in enumerate(tracks, start=1):
            raw = tmp / f"raw_{i:03d}.{'webm' if t['kind'] == 'video' else 'weba'}"
            s3.download_file(payload.bucket, t["key"], str(raw))
            size = raw.stat().st_size
            if size < (MIN_VIDEO_BYTES if t["kind"] == "video" else MIN_AUDIO_BYTES):
                print(f"[LIVE] morceau trop petit ignoré ({size} o) : {t['key']}", flush=True)
                t["skip"] = True
                tiny_keys.append(t["key"])
                raw.unlink()
                continue
            # 12/12/2026 (test live) : après une reconnexion, le 1er élément du fichier arrive souvent APRÈS
            # l'heure du nom de fichier (l'image attend une image-clé). ffmpeg remet ce début à 0 en convertissant
            # → le morceau était posé trop tôt (image en avance sur le son). On ajoute ce retard à l'heure de début.
            lead = ffprobe_start_seconds(str(raw))
            if 0 < lead < 300:
                t["startMs"] += int(round(lead * 1000))
            print(f"[LIVE] {t['kind']} {'coach' if t['coach'] else 'participante'} {t['participantId'][:8]} "
                  f"début {t['startMs']} (retard 1er élément {round(lead, 3)} s)", flush=True)
            if t["kind"] == "video":
                out = tmp / f"v_{i:03d}.mp4"
                run_ffmpeg(["ffmpeg", "-y", "-threads", FFMPEG_THREADS, "-i", str(raw), "-an",
                            "-vf", "fps=30,scale=1920:1080:force_original_aspect_ratio=decrease:flags=lanczos,"
                                   "pad=1920:1080:(ow-iw)/2:(oh-ih)/2:color=black,setsar=1,format=yuv420p",
                            "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-r", "30", str(out)])
            else:
                out = tmp / f"a_{i:03d}.wav"
                # aresample=async : un trou dans les horodatages d'un morceau est rempli de silence (reste calé)
                run_ffmpeg(["ffmpeg", "-y", "-i", str(raw), "-vn", "-af", "aresample=async=1:first_pts=0",
                            "-ar", "48000", "-ac", "2", str(out)])
            raw.unlink()
            t["path"] = out
            t["endMs"] = t["startMs"] + int(ffprobe_duration_seconds(str(out)) * 1000)
            used_keys.append(t["key"])

        coach_videos = sorted([t for t in coach_videos if not t.get("skip")], key=lambda t: t["startMs"])
        audios = [t for t in audios if not t.get("skip")]
        if not coach_videos:
            raise RuntimeError("toutes les pistes vidéo du coach sont vides")
        t0 = coach_videos[0]["startMs"]
        t1 = max(t["endMs"] for t in coach_videos)
        total = (t1 - t0) / 1000.0

        # --- DEBUG vignettes : on saute le rendu complet, on dépose 1 image par plan pour vérifier la caméra ---
        if payload.debugThumbsOnly:
            _, info = _speaker_view(tmp, s3, payload.bucket, audios, client_videos,
                                    None, t0, t1, payload.minSpeechSeconds, debug_thumbs=True)
            labels = payload.debugLabels or {}
            uploaded = []
            for th in info.get("debugThumbs", []):
                lbl = labels.get(th["pid"], th["pid"][:8])
                name = safe_filename(f"VIGNETTE {th['i']:02d} {th['start'].replace(':', 'h')} {lbl}.jpg")
                try:
                    upload_to_drive(Path(th["file"]), payload.driveFolderId, name)
                    uploaded.append(name)
                except Exception as e:
                    print(f"[LIVE][THUMB] dépôt {name} impossible : {e}", flush=True)
            return {"status": "thumbs", "count": len(uploaded), "uploaded": uploaded, "plan": info.get("plan")}

        # --- 2. vidéo : morceaux du coach remis bout à bout, trou = écran noir ---
        pieces, cursor = [], t0
        for n, v in enumerate(coach_videos, start=1):
            if v["endMs"] <= cursor:
                continue                                   # morceau entièrement recouvert par le précédent
            gap = (v["startMs"] - cursor) / 1000.0
            if gap >= 0.05:                                 # même un petit trou : sinon l'image prend de l'avance sur le son
                black = tmp / f"black_{n:03d}.mp4"
                run_ffmpeg(["ffmpeg", "-y", "-f", "lavfi", "-i", f"color=c=black:s=1920x1080:r=30:d={gap:.3f}",
                            "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                            "-r", "30", str(black)])
                pieces.append(black)
                print(f"[LIVE] trou vidéo coach de {round(gap, 1)} s → écran noir", flush=True)
            if v["startMs"] < cursor:                       # chevauchement : on coupe le début
                cut = tmp / f"cut_{n:03d}.mp4"
                run_ffmpeg(["ffmpeg", "-y", "-ss", f"{(cursor - v['startMs']) / 1000.0:.3f}", "-i", str(v["path"]),
                            "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                            "-r", "30", str(cut)])
                pieces.append(cut)
            else:
                pieces.append(v["path"])
            cursor = v["endMs"]
        video_out = tmp / "video.mp4"
        if len(pieces) == 1:
            video_out = pieces[0]
        else:
            lst = tmp / "video_concat.txt"
            lst.write_text("".join(f"file '{escape_concat_path(p)}'\n" for p in pieces), encoding="utf-8")
            run_ffmpeg(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(lst), "-c", "copy", str(video_out)])

        # --- 2 bis. vue « qui parle » (option) : en cas de souci, on garde la vidéo du coach seule ---
        speaker_info = {"enabled": bool(payload.speakerView), "shots": 0}
        if payload.speakerView and client_videos:
            try:
                sv_out, speaker_info = _speaker_view(tmp, s3, payload.bucket, audios, client_videos,
                                                     video_out, t0, t1, payload.minSpeechSeconds)
                if sv_out is not None:
                    video_out = sv_out
            except Exception as e:
                import traceback
                print(f"[LIVE][VUE QUI PARLE] échec, replay normal (coach seul) : {e}\n"
                      f"{traceback.format_exc()[-2000:]}", flush=True)
                speaker_info = {"enabled": True, "shots": 0, "error": str(e)[:300]}

        # --- 3. audio : chaque morceau posé à son heure réelle, puis mixage ---
        cmd, chains, labels = ["ffmpeg", "-y"], [], []
        for a in audios:
            if a["endMs"] <= t0 or a["startMs"] >= t1:
                continue                                   # hors de la fenêtre vidéo
            idx = len(labels)
            cmd += ["-i", str(a["path"])]
            delay = a["startMs"] - t0
            if delay >= 0:
                chains.append(f"[{idx}:a]adelay={delay}:all=1[a{idx}]")
            else:
                chains.append(f"[{idx}:a]atrim=start={-delay / 1000.0:.3f},asetpts=PTS-STARTPTS[a{idx}]")
            labels.append(f"[a{idx}]")
        if labels:
            if len(labels) > 1:
                chains.append("".join(labels) + f"amix=inputs={len(labels)}:duration=longest:"
                                                  "dropout_transition=0:normalize=0[mix]")
            else:
                chains.append(f"{labels[0]}anull[mix]")
            chains.append(f"[mix]alimiter=limit=0.95,apad,atrim=0:{total:.3f}[aout]")
        else:
            cmd += ["-f", "lavfi", "-i", "anullsrc=r=48000:cl=stereo"]
            chains.append(f"[0:a]atrim=0:{total:.3f}[aout]")
        script = tmp / "audio_filter.txt"
        script.write_text(";".join(chains), encoding="utf-8")
        audio_out = tmp / "audio.m4a"
        cmd += ["-filter_complex_script", str(script), "-map", "[aout]",
                "-c:a", "aac", "-b:a", "160k", "-ar", "48000", "-ac", "2", str(audio_out)]
        print(f"[LIVE] mixage de {len(labels)} morceau(x) audio sur {round(total)} s", flush=True)
        run_ffmpeg(cmd)

        # --- 4. assemblage + dépôt Drive ---
        final_name = safe_filename(payload.finalName)
        final_output = tmp / final_name
        run_ffmpeg(["ffmpeg", "-y", "-i", str(video_out), "-i", str(audio_out), "-map", "0:v:0", "-map", "1:a:0",
                    "-c", "copy", "-t", f"{total:.3f}", "-movflags", "+faststart", str(final_output)])
        print(f"[LIVE] replay prêt : {final_name} ({final_output.stat().st_size} o, {round(total)} s)", flush=True)

        try:
            drive = upload_to_drive(final_output, payload.driveFolderId, final_name)
        except Exception as e:
            backup_key = f"final/{final_name}"
            s3.upload_file(str(final_output), S3_BUCKET_ENV, backup_key)
            raise RuntimeError(f"dépôt Drive impossible ({e}) : replay copié dans s3://{S3_BUCKET_ENV}/{backup_key}, "
                               f"pistes brutes CONSERVÉES sur S3")

        # contrôle (option) : qui est à l'écran et quand, déposé à côté du replay pour vérification
        if payload.debugPlan and isinstance(speaker_info, dict) and speaker_info.get("plan") is not None:
            import json as _json
            plan_path = tmp / "plan.json"
            plan_path.write_text(_json.dumps({"t0": t0, "t1": t1, "durationSeconds": round(total),
                                              "plan": speaker_info.get("plan"),
                                              "statsByPid": speaker_info.get("statsByPid")},
                                             ensure_ascii=False, indent=2), encoding="utf-8")
            try:
                upload_to_drive(plan_path, payload.driveFolderId, final_name + ".plan.json")
            except Exception as e:
                print(f"[LIVE][PLAN] dépôt plan impossible : {e}", flush=True)

    # --- 5. nettoyage S3 : seulement une fois le replay vérifié sur Drive ---
    deleted = 0
    if payload.deleteAfter:
        # vidéos clientes : seulement celles que n8n a confirmées sur Drive (deleteKeys)
        for key in dict.fromkeys(used_keys + tiny_keys + list(payload.deleteKeys or [])):
            try:
                s3.delete_object(Bucket=payload.bucket, Key=key)
                deleted += 1
            except Exception as e:
                print(f"[LIVE] suppression S3 impossible {key} : {e}", flush=True)
    return {"status": "delivered", "drive": drive, "durationSeconds": round(total),
            "coachVideoPieces": len(coach_videos), "audioPiecesMixed": len(labels), "deletedFromS3": deleted,
            "speakerView": speaker_info}


def _live_replay_job(payload: LiveReplayPayload, job_key: str):
    started = time.time()
    try:
        with HEAVY_JOB_LOCK:
            result = _live_replay_impl(payload)
        print(f"[LIVE] terminé {payload.room} en {round(time.time() - started)} s : {result}", flush=True)
    except Exception as e:
        import traceback
        print(f"[LIVE][ERREUR] {traceback.format_exc()[-3000:]}", flush=True)
        send_alert("replay live", payload.room, e)
    finally:
        with _PROCESS_IN_FLIGHT_LOCK:
            _FINAL_IN_FLIGHT.discard(job_key)


@app.post("/build-live-replay", status_code=202)
def build_live_replay(payload: LiveReplayPayload, background: BackgroundTasks, x_api_key: str = Header(default="")):
    """Replay d'un live collectif (salles fit-routine-live / fit-routine-eternelle) en tâche de fond."""
    if x_api_key != API_KEY:
        raise HTTPException(status_code=401, detail="invalid api key")
    if not payload.keys:
        raise HTTPException(status_code=400, detail="aucune clé S3 reçue")
    if not payload.driveFolderId:
        raise HTTPException(status_code=400, detail="driveFolderId manquant")
    job_key = f"live:{payload.room}:{payload.finalName}"
    with _PROCESS_IN_FLIGHT_LOCK:
        if job_key in _FINAL_IN_FLIGHT:
            return {"status": "already_running", "room": payload.room, "finalName": payload.finalName}
        _FINAL_IN_FLIGHT.add(job_key)
    background.add_task(_live_replay_job, payload, job_key)
    return {"status": "accepted", "room": payload.room, "finalName": payload.finalName,
            "keyCount": len(payload.keys), "coachParticipantIds": payload.coachParticipantIds}
