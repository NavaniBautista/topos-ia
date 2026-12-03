#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""The Lean declarations quoted in the documentation are the current ones
(S4 of docs/historia/PLAN_SEMINARIO.md).

Every block of Lean code in the living documents (`README.md`, `docs/*.md`, `docs/bb/*.md`,
`Seminario/**/*.md`) is scanned for `theorem`, `lemma`, `def`, `abbrev`, `structure` and
`inductive`. Each one must reproduce, up to whitespace and comments, the header of a declaration of
that name in `ToposIA/`, in `BB/` or in the seminar kit `Seminario/`:

* a theorem: its statement, from the keyword to `:=`;
* a definition: its signature, up to `:=`, `where` or its first pattern-matching alternative; if
  the quote goes on past `:=`, the whole definition, body included;
* a structure or an inductive type: the whole declaration, fields or constructors included.

A document may qualify the name (`XorNet.nonvacuous`). A quote ends where the declaration does, at a
blank line or at the end of the block, so it may stop at `:=` or omit it. Other code (`example`,
`#check`, exercises) is not checked here. Static and instant.

Together with `check_names.py` (every cited name exists), this keeps the notes from drifting away
from the library: a quoted statement that no longer exists fails the verification.

    python3 scripts/check_docs.py              # check the documents
    python3 scripts/check_docs.py NAME …       # print the current header of each NAME
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODS = r"(?:(?:noncomputable|protected|private|nonrec|partial|unsafe)[ \t]+)*"
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?" + MODS
                  + r"(theorem|lemma|def|abbrev|structure|inductive)[ \t]+([^\s(:{\[⦃]+)", re.M)
OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
END = re.compile(r"\n[ \t]*\n|\n(?=\S)")  # a blank line, or a line that starts at column 0


def mask(s):
    """Comments overwritten with NUL characters: positions and whitespace are kept, so that a
    commented field is not a blank line and nothing inside a comment is read as code."""
    out = list(s)
    for m in re.finditer(r"/-.*?-/|--[^\n]*", s, re.S):
        for i in range(m.start(), m.end()):
            if not out[i].isspace():
                out[i] = "\0"
    return "".join(out)


def header(text, m):
    """(header, whole declaration, whether the header stops at `:=`) for the declaration found by
    `m`: see the module docstring."""
    start, end = m.start(1), len(text)
    e = END.search(text, m.end())
    if e:
        end = e.start()
    whole = text[start:end]
    if m.group(1) in ("structure", "inductive"):
        return whole, whole, False
    depth, i = 0, start
    while i < end:
        c = text[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0:
            line_start = text.rfind("\n", 0, i) + 1
            if text.startswith(":=", i):
                return text[start:i], whole, True
            if ((text.startswith("| ", i) and not text[line_start:i].strip())
                    or (re.match(r"where\b", text[i:]) and text[i - 1] in " \n")):
                return text[start:i], whole, False
        i += 1
    return whole, whole, False


def norm(s):
    return re.sub(r"[\s\0]+", " ", s).strip()


def short(name):
    return name.split(".")[-1]


def strip_name(s):
    """A normalized declaration without its keyword and its name."""
    rest = norm(s).split(None, 2)
    return rest[2] if len(rest) == 3 else ""


def parts(text, m):
    """(short name, header, whole declaration, whether the header stops at `:=`), the last two
    without keyword and name."""
    head, whole, at_assign = header(text, m)
    return short(m.group(2)), strip_name(head), strip_name(whole), at_assign


def library():
    """The declarations of the libraries and of the seminar kit (its demos state lemmas of their own)."""
    source = {}
    for path in sorted(glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True)
                       + glob.glob(os.path.join(ROOT, "BB", "*.lean"))
                       + glob.glob(os.path.join(ROOT, "Seminario", "**", "*.lean"), recursive=True)):
        text = mask(open(path, encoding="utf-8").read())
        for m in DECL.finditer(text):
            name, head, whole, _ = parts(text, m)
            source.setdefault(name, []).append((os.path.relpath(path, ROOT), m.group(1), head, whole))
    return source


def main():
    source = library()
    if len(sys.argv) > 1:
        for name in sys.argv[1:]:
            for path, kind, head, whole in source.get(short(name), []):
                print(f"-- {path}\n{kind} {name} {whole if kind in ('def', 'abbrev') else head}\n")
        return
    docs = ([os.path.join(ROOT, "README.md")] + glob.glob(os.path.join(ROOT, "docs", "*.md"))
            + glob.glob(os.path.join(ROOT, "docs", "bb", "*.md"))
            + glob.glob(os.path.join(ROOT, "Seminario", "**", "*.md"), recursive=True))
    bad, n = [], 0
    for path in sorted(p for p in docs if os.path.exists(p)):
        text = open(path, encoding="utf-8").read()
        for block in re.findall(r"```lean\n(.*?)```", text, re.S):
            block = mask(block)
            for m in DECL.finditer(block):
                n += 1
                name, head, whole, at_assign = parts(block, m)
                # a definition quoted with its body is compared whole; anything else by its header
                body_shown = at_assign and m.group(1) in ("def", "abbrev") and whole != head
                ok = [(w if body_shown else h) for _, _, h, w in source.get(name, [])]
                if (whole if body_shown else head) not in ok:
                    bad.append((os.path.relpath(path, ROOT), m.group(2), norm(header(block, m)[1])))
    for path, name, st in bad:
        print(f"STALE QUOTE in {path}: {name}\n    quoted: {st[:300]}")
    print(f"docs: {n} quoted declarations checked, {len(bad)} not in the library")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
