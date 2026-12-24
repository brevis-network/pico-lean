#!/usr/bin/env python3
"""Expected bytes for tests/split_bytes.rs, computed without the crate.

The leaf and the aggregator share their encoders, so a field missing from one of them is missing
from both, and every test that only compares the two still passes. This script writes the same
values from the layouts as they are documented, with hashlib alone; split_bytes.rs holds its
output as constants. Run it and compare: python3 expected_bytes.py
"""
import hashlib
import struct


def sha(*parts):
    h = hashlib.sha256()
    for p in parts:
        h.update(p)
    return h.digest()


def u32(n):
    return struct.pack("<I", n)


def u64(n):
    return struct.pack("<Q", n)


def name_key(*components):
    """The structured key of a name: per component, 1, a big-endian u32 length and the bytes
    of a string, or 2 and a big-endian u64 for a number."""
    out = b""
    for c in components:
        if isinstance(c, int):
            out += b"\x02" + struct.pack(">Q", c)
        else:
            b = c.encode()
            out += b"\x01" + struct.pack(">I", len(b)) + b
    return out


def list_digest(tag, entries):
    body = tag + u64(len(entries))
    for key, digest in entries:
        body += u64(len(key)) + key + digest
    return sha(body)


ASSUMED = b"pico-lean/split-assumed/v1\0"
ESTABLISHED = b"pico-lean/split-established/v1\0"


def context(checker_id, root, whitelist_digest):
    return sha(b"pico-lean/split-context/v1\0", checker_id, root, whitelist_digest)


def record(ctx, assumed, established, target, salt):
    out = b"PLLF" + u32(1) + ctx + assumed + established
    if target is None:
        out += b"\0" + u32(0) + bytes(32)
    else:
        out += b"\x01" + u32(target[0]) + target[1]
    return out + salt


def string(s):
    return u32(len(s.encode())) + s.encode()


def agg_list(entries):
    out = u32(len(entries))
    for key, digest in entries:
        out += u32(len(key)) + key + digest
    return out


def agg_request(checker, target, root, whitelist_digest, leaves):
    out = b"PLA\x01" + bytes([checker]) + string(target) + root + whitelist_digest + u32(len(leaves))
    for assumed, established, report, salt in leaves:
        out += agg_list(assumed) + agg_list(established)
        if report is None:
            out += b"\0" + u32(0) + bytes(32)
        else:
            out += b"\x01" + u32(report[0]) + report[1]
        out += salt
    return out


def statement(checker_id, target, statement_digest, root, whitelist_digest):
    return u32(2) + checker_id + string("3.1.0") + string(target) + statement_digest + root + whitelist_digest


def show(name, b):
    print(f"{name} = {b.hex()}")


a = (name_key("Priv", "α", 7), bytes([0x11]) * 32)
b = (name_key("Priv", "double"), bytes([0x22]) * 32)
ctx = context(bytes([0xA1]) * 32, bytes([0xC3]) * 32, bytes([0xD4]) * 32)
da, de = list_digest(ASSUMED, [a]), list_digest(ESTABLISHED, [a, b])
report = (1, bytes([0xB2]) * 32)
salt = bytes([0x5A]) * 32
r_with, r_without = record(ctx, da, de, report, salt), record(ctx, da, de, None, salt)

show("EMPTY_ASSUMED", list_digest(ASSUMED, []))
show("EMPTY_ESTABLISHED", list_digest(ESTABLISHED, []))
show("KEY_A", a[0])
show("KEY_B", b[0])
show("TWO_ASSUMED", list_digest(ASSUMED, [a, b]))
show("TWO_ESTABLISHED", de)
show("CONTEXT", ctx)
show("RECORD_WITH_TARGET", r_with)
show("RECORD_WITHOUT_TARGET", r_without)
show("RECORD_DIGEST", sha(r_with))
show(
    "AGG_REQUEST",
    agg_request(
        0,
        "Priv.double",
        bytes([0xC3]) * 32,
        bytes([0xD4]) * 32,
        [([], [a], None, bytes([0x01]) * 32), ([a], [a, b], report, salt)],
    ),
)
show(
    "STATEMENT",
    statement(bytes([0xA1]) * 32, "Priv.double", bytes([0xB2]) * 32, bytes([0xC3]) * 32, bytes([0xD4]) * 32),
)
