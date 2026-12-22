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
import subprocess
from typing import Iterable, List, Sequence, Tuple

LETTERS = "ewnsud"
MAGIC = b"PDMW1\n"


def words_sha256(words: Sequence[str]) -> str:
    return hashlib.sha256("".join(w + "\n" for w in sorted(words)).encode("ascii")).hexdigest()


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
