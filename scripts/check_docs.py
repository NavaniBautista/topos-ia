#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""The Lean statements quoted in the documentation are the current ones (S4 of PLAN_SEMINARIO.md).

Every block of Lean code in the living documents (`README.md`, `docs/*.md`, `Seminario/**/*.md`) is
scanned for `theorem NAME …` and `lemma NAME …`. Each one must reproduce, up to whitespace, the
statement of a theorem of that name in `ToposIA/` (from the keyword to its `:=`). A document may
qualify the name (`XorNet.nonvacuous`) and may stop at `:=` or omit it. Other code (examples,
`#check`, exercises) is not checked here. Static and instant.

Together with `check_names.py` (every cited name exists), this keeps the notes from drifting away
from the library: a quoted statement that no longer exists fails the verification.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:protected[ \t]+)?(theorem|lemma)[ \t]+(\S+)", re.M)
OPEN, CLOSE = "([{⟨", ")]}⟩"


def statement(text, start):
    """The text from `start` up to the first `:=` outside brackets (or the end)."""
    depth, i = 0, start
    while i < len(text):
        c = text[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[start:i]
        i += 1
    return text[start:]


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def short(name):
    return name.split(".")[-1]


def main():
    source = {}
    for path in glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True):
        text = open(path, encoding="utf-8").read()
        for m in DECL.finditer(text):
            st = norm(statement(text, m.start(1)))
            # the statement without its keyword and name, so that a qualified name can match
            body = st.split(None, 2)[2] if len(st.split(None, 2)) == 3 else ""
            source.setdefault(short(m.group(2)), []).append(body)
    docs = ([os.path.join(ROOT, "README.md")] + glob.glob(os.path.join(ROOT, "docs", "*.md"))
            + glob.glob(os.path.join(ROOT, "Seminario", "**", "*.md"), recursive=True))
    bad, n = [], 0
    for path in sorted(p for p in docs if os.path.exists(p)):
        text = open(path, encoding="utf-8").read()
        for block in re.findall(r"```lean\n(.*?)```", text, re.S):
            for m in DECL.finditer(block):
                n += 1
                st = norm(statement(block, m.start(1)))
                parts = st.split(None, 2)
                body = parts[2] if len(parts) == 3 else ""
                if body not in source.get(short(m.group(2)), []):
                    bad.append((os.path.relpath(path, ROOT), m.group(2), st))
    for path, name, st in bad:
        print(f"STALE STATEMENT in {path}: {name}\n    quoted: {st[:300]}")
    print(f"docs: {n} quoted statements checked, {len(bad)} not in the library")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
