#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""Automatic proof golf with a safety net (docs/historia/PLAN_REVISION.md, B5).

For every theorem whose tactic proof has at least 3 lines, try to replace the whole proof by one
tactic (`grind`, `simp_all`, `aesop`, `tauto`). A replacement is kept only if the file still
elaborates. Statements are not touched; scripts/verify.sh (V1) must stay green afterwards.
Writes the accepted replacements in place and prints a before/after table.
"""
import concurrent.futures as cf
import glob
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin:") + os.environ["PATH"])
CANDS = ["grind", "simp_all", "aesop", "tauto"]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|lemma)\s+(\S+)")


def proofs(lines):
    for i, l in enumerate(lines):
        m = DECL.match(l)
        if not m:
            continue
        j = i
        while j < len(lines) and ":= by" not in lines[j] and not lines[j].rstrip().endswith(":="):
            j += 1
        if j >= len(lines) or not lines[j].rstrip().endswith(":= by"):
            continue
        k = j + 1
        while k < len(lines) and (lines[k].startswith(" ") or lines[k] == ""):
            k += 1
        while k > j + 1 and lines[k - 1] == "":
            k -= 1
        n = len([x for x in lines[j + 1:k] if x.strip()])
        if n >= 3:
            yield m.group(2), j, k, n


def elaborates(text):
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False, encoding="utf-8") as t:
        t.write(text)
    try:
        r = subprocess.run(["lake", "env", "lean", t.name], cwd=ROOT, capture_output=True, text=True,
                           env=ENV, timeout=300)
        return r.returncode == 0 and "error" not in r.stdout
    except subprocess.TimeoutExpired:
        return False
    finally:
        os.unlink(t.name)


IDENT = re.compile(r"[A-Za-z_][\w.'₀-₉]*")
KNOWN = None


def hints(block):
    """Constants used by the original proof (declarations of the library or dotted Mathlib names)."""
    global KNOWN
    if KNOWN is None:
        snap = open(os.path.join(ROOT, "snapshot", "statements.txt"), encoding="utf-8").read()
        KNOWN = {n.split(".")[-1] for n in re.findall(r"^\w+ (\S+) :", snap, re.M)}
    ids = []
    for t in IDENT.findall(" ".join(block)):
        if (t in KNOWN or ("." in t and t[0].isupper())) and t not in ids and not t.endswith("."):
            ids.append(t)
    return ids[:12]


def try_one(path, lines, name, j, k):
    hs = hints(lines[j + 1:k])
    cands = list(CANDS)
    if hs:
        lst = ", ".join(hs)
        cands += [f"simp_all [{lst}]", f"grind [{lst}]"]
    for c in cands:
        new = lines[:j + 1] + ["  " + c] + lines[k:]
        if elaborates("\n".join(new)):
            return name, j, k, c
    return name, j, k, None


def main():
    files = sys.argv[1:] or sorted(glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True))
    total_before = total_after = 0
    for path in files:
        lines = open(path, encoding="utf-8").read().split("\n")
        jobs = list(proofs(lines))
        if not jobs:
            continue
        with cf.ThreadPoolExecutor(max_workers=8) as ex:
            res = list(ex.map(lambda a: try_one(path, lines, a[0], a[1], a[2]), jobs))
        wins = [(n, j, k, c) for n, j, k, c in res if c]
        for n, j, k, c in sorted(wins, key=lambda r: -r[1]):
            lines[j + 1:k] = ["  " + c]
        if wins and elaborates("\n".join(lines)):
            open(path, "w", encoding="utf-8").write("\n".join(lines))
            saved = sum(nl for nm, _, _, nl in jobs if nm in {w[0] for w in wins}) - len(wins)
            print(f"{os.path.basename(path)}: {len(wins)}/{len(jobs)} proofs shortened, -{saved} lines: "
                  + ", ".join(f"{n}→{c}" for n, _, _, c in wins))
            total_before += sum(nl for nm, _, _, nl in jobs if nm in {w[0] for w in wins})
            total_after += len(wins)
        elif wins:
            print(f"{os.path.basename(path)}: combined replacement failed, file left unchanged")
    print(f"TOTAL: {total_before} → {total_after} tactic lines")


if __name__ == "__main__":
    main()
