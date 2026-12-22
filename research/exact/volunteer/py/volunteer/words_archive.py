"""Archive of the surviving words of the chunks in one epoch.

A word is a string over ``ewnsud`` of length N.  It is packed at 3 bits per letter, so a word takes
ceil(3 N / 8) bytes (18 for N = 48).  The archive is, before compression,

    MAGIC, then per chunk: one line of canonical JSON {"n", "count", "words_sha256"}, then the
    packed words.

and is compressed with the ``zstd`` command line tool.  ``words_sha256`` is the hash u2rs prints:
SHA-256 of the sorted words, each followed by a newline.  Decoding checks it, so an archive cannot
lose, add or change a word of a chunk without being noticed.
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import zipfile
from pathlib import Path
from typing import Iterable, List, Sequence, Tuple

LETTERS = "ewnsud"
MAGIC = b"PDMW1\n"


def words_sha256(words: Sequence[str]) -> str:
    return hashlib.sha256("".join(w + "\n" for w in sorted(words)).encode("ascii")).hexdigest()


def words_sum256(words: Sequence[str]) -> str:
    """The sum mod 2^256 of the SHA-256 of each word, as u2rs prints it on its RANGE line."""
    return "%064x" % (sum(int.from_bytes(hashlib.sha256(w.encode("ascii")).digest(), "big") for w in words) % (1 << 256))


# Words files travel in zip files that a fork made: only plain members named <words_sha256>.txt are
# read, each is kept only if its bytes hash to its name, and the sizes are bounded.
MEMBER_RE = re.compile(r"([0-9a-f]{64})\.txt\Z")
MAX_FILE_BYTES = 512 * 1024 * 1024
MAX_TOTAL_BYTES = 4 * 1024 * 1024 * 1024


def _members(path: Path):
    """(sha, bytes) of the members of a zip file that are named after their own hash."""
    total = 0
    with zipfile.ZipFile(path) as z:
        for info in z.infolist():
            m = MEMBER_RE.match(info.filename)
            if not m or info.file_size > MAX_FILE_BYTES:
                continue
            total += info.file_size
            if total > MAX_TOTAL_BYTES:
                raise ValueError("words zip is too large")
            data = z.read(info)
            if hashlib.sha256(data).hexdigest() == m.group(1):
                yield m.group(1), data


def unpack_zip(path: Path, out: Path) -> int:
    out.mkdir(parents=True, exist_ok=True)
    n = 0
    for sha, data in _members(path):
        (out / f"{sha}.txt").write_bytes(data)
        n += 1
    return n


def pack_dir(src: Path, out: Path) -> int:
    files = sorted(p for p in src.glob("*.txt") if MEMBER_RE.match(p.name))
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p, p.name)
    return len(files)


def member_hashes(path: Path) -> set:
    with zipfile.ZipFile(path) as z:
        return {m.group(1) for m in map(MEMBER_RE.match, z.namelist()) if m}


def collect_words(ranges: Sequence[dict], zip_path: Path | None, out: Path) -> Tuple[int, int]:
    """(kept, missing) chunks.  A file is kept when it is the preimage of a chunk's words_sha256 and
    has that chunk's words_count and words_sum256 (when the chunk states them)."""
    out.mkdir(parents=True, exist_ok=True)
    wanted: dict = {}
    for r in ranges:
        wanted.setdefault(str(r.get("words_sha256") or ""), []).append(r)
    kept = set()
    if zip_path is not None and zip_path.is_file():
        for sha, data in _members(zip_path):
            try:
                words = data.decode("ascii").split()
            except UnicodeDecodeError:
                continue
            if sha in wanted and words_sha256(words) == sha and all(
                    r.get("words_count") in (None, len(words))
                    and r.get("words_sum256") in (None, "", words_sum256(words)) for r in wanted[sha]):
                (out / f"{sha}.txt").write_bytes(data)
                kept.add(sha)
    return len(kept), len(set(wanted) - kept)


def _word_bytes(n: int) -> int:
    return (3 * n + 7) // 8


def pack_word(word: str) -> bytes:
    v = 0
    for i, c in enumerate(word):
        d = LETTERS.find(c)
        if d < 0:
            raise ValueError(f"not a lattice letter: {c!r}")
        v |= d << (3 * i)
    return v.to_bytes(_word_bytes(len(word)), "little")


def unpack_word(blob: bytes, n: int) -> str:
    v = int.from_bytes(blob, "little")
    if len(blob) != _word_bytes(n) or v >> (3 * n):
        raise ValueError("malformed packed word")
    out = []
    for i in range(n):
        d = (v >> (3 * i)) & 7
        if d >= len(LETTERS):
            raise ValueError("malformed packed word")
        out.append(LETTERS[d])
    return "".join(out)


def _zstd(data: bytes, *args: str) -> bytes:
    return subprocess.run(["zstd", "-q", "-c", *args], input=data, stdout=subprocess.PIPE, check=True).stdout


def encode(chunks: Iterable[Sequence[str]], level: int = 19) -> bytes:
    """One compressed archive from the word lists of the chunks."""
    out = bytearray(MAGIC)
    for words in chunks:
        ws = sorted(words)
        n = len(ws[0]) if ws else 0
        if any(len(w) != n for w in ws):
            raise ValueError("words of one chunk differ in length")
        head = {"n": n, "count": len(ws), "words_sha256": words_sha256(ws)}
        out += json.dumps(head, sort_keys=True, separators=(",", ":")).encode("ascii") + b"\n"
        for w in ws:
            out += pack_word(w)
    return _zstd(bytes(out), f"-{level}")


def decode(blob: bytes) -> List[Tuple[str, List[str]]]:
    """[(words_sha256, words)] of an archive; raises ValueError if anything does not match."""
    try:
        data = _zstd(blob, "-d")
    except subprocess.CalledProcessError as e:
        raise ValueError("not a zstd stream") from e
    if not data.startswith(MAGIC):
        raise ValueError("not a words archive")
    pos = len(MAGIC)
    res: List[Tuple[str, List[str]]] = []
    while pos < len(data):
        end = data.index(b"\n", pos)
        head = json.loads(data[pos:end])
        pos = end + 1
        n, count = int(head["n"]), int(head["count"])
        size = _word_bytes(n)
        if count < 0 or n < 0 or pos + count * size > len(data):
            raise ValueError("truncated archive")
        words = [unpack_word(data[pos + i * size : pos + (i + 1) * size], n) for i in range(count)]
        pos += count * size
        if words_sha256(words) != head["words_sha256"]:
            raise ValueError("words_sha256 mismatch")
        res.append((head["words_sha256"], words))
    return res
