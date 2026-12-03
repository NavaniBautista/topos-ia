#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""Stale local imports (verification for S3.1 of docs/historia/PLAN_SEMINARIO.md).

For every module `M` of the libraries `ToposIA` and `BB` and every local import `ToposIA.X` or `BB.X`
of `M`, check that the code of `M` (comments and docstrings removed) mentions at least one
declaration of `X`. An import that
contributes nothing is stale: it hides the real dependency graph and slows the build. A file can
keep an import on purpose with the comment `-- import-check: keep` on the import line.

Static and instant (no compilation). Usage: `python3 scripts/check_imports.py`.
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s:({\[]+)",
                  re.M)
IMPORT = re.compile(r"^import ((?:ToposIA|BB)\.[\w.]+)(.*)$", re.M)
ROOTS = {"ToposIA": "ToposIA.lean", "BB": "BB.lean"}  # each library and the file that imports all of it


def code(text):
    """The text without block comments (incl. docstrings) and line comments."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if not depth:
            if text.startswith("--", i):
                j = text.find("\n", i)
                i = len(text) if j < 0 else j
                continue
            out.append(text[i])
        i += 1
    return "".join(out)


def module_name(path):
    rel = os.path.relpath(path, ROOT)[:-len(".lean")]
    return rel.replace(os.sep, ".")


def main():
    files = sorted(glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True)
                   + glob.glob(os.path.join(ROOT, "BB", "*.lean")))
    decls, src = {}, {}
    for p in files:
        t = open(p, encoding="utf-8").read()
        m = module_name(p)
        src[m] = t
        names = set()
        for n in DECL.findall(t):
            names.add(n.split(".")[-1])
        decls[m] = names
    stale = []
    for m, t in src.items():
        body = code(t)
        words = set(re.findall(r"[\w'₀-₉★]+", body))
        for imp, rest in IMPORT.findall(t):
            if "import-check: keep" in rest or imp not in decls:
                continue
            if not (decls[imp] & words):
                stale.append((m, imp))
    for m, imp in stale:
        print(f"STALE IMPORT: {m} imports {imp} but uses none of its declarations")
    # each root file must import every module of its library, so that the build, V1 and the audits
    # see all of them
    missing = []
    for lib, path in ROOTS.items():
        root = {imp for imp, _ in IMPORT.findall(open(os.path.join(ROOT, path), encoding="utf-8").read())}
        for m in sorted(m for m in src if m.split(".")[0] == lib and m not in root):
            missing.append(m)
            print(f"MISSING FROM {path}: {m}")
    n = sum(len(IMPORT.findall(t)) for t in src.values())
    print(f"imports: {n} local imports checked, {len(stale)} stale, {len(missing)} modules missing from the root")
    sys.exit(1 if stale or missing else 0)


if __name__ == "__main__":
    main()
