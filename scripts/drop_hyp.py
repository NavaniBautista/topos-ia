#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""V5: minimality of hypotheses (docs/historia/PLAN_REVISION.md).

Unused hypotheses are already errors (Mathlib linters, `lake build --wfail`). This script looks for
hypotheses that are *used* but *derivable* from the rest of the statement: for every explicit
binder `(h… : T)` of a theorem it removes the binder and opens the proof with

    have h : T := by first | simp_all | grind | aesop | omega

If the file (truncated after the theorem) still elaborates, the hypothesis is redundant and is
reported. Nothing is written; usage: `python3 scripts/drop_hyp.py [files…]` (4 parallel jobs).
"""
import concurrent.futures as cf
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from golf import DECL, ROOT, elaborates  # noqa: E402

BINDER = re.compile(r"\((h[\w'₀-₉]*) : ((?:[^()]|\((?:[^()]|\([^()]*\))*\))*)\)")
AUTO = "by first | simp_all | grind | aesop | omega"


def theorems(lines):
    for i, l in enumerate(lines):
        m = DECL.match(l)
        if not m:
            continue
        j = i
        while j < len(lines) and not re.search(r":=( by.*)?$", lines[j].rstrip()):
            j += 1
        if j >= len(lines):
            continue
        k = j + 1
        while k < len(lines) and (lines[k].startswith(" ") or lines[k] == ""):
            k += 1
        yield m.group(2), i, j, k


def variant(lines, i, j, k, b):
    sig = "\n".join(lines[i:j + 1])
    name, ty = b.group(1), b.group(2)
    sig = sig[:b.start()] + sig[b.end():]
    sig = re.sub(r" +\n", "\n", re.sub(r"  +", " ", sig))
    head = re.sub(r":=( by.*)?$", "", sig.rstrip())
    tail = re.search(r":=( by(.*))?$", lines[j].rstrip())
    body = lines[j + 1:k]
    ty1 = " ".join(ty.split())
    have = [f"  have {name} : {ty1} := {AUTO}"]
    if tail.group(1):  # tactic proof
        rest = tail.group(2).strip()
        body = ([f"  {rest}"] if rest else []) + body
        proof = [head + ":= by"] + have + body
    else:  # term proof: `exact` with the term indented two more columns
        term = [("  " + x if x.strip() else x) for x in body]
        term[0] = "  exact" + term[0][3:] if term[0].startswith("    ") else "  exact " + term[0].strip()
        proof = [head + ":= by"] + have + term
    return "\n".join(lines[:i] + proof.copy() + [""]), name, ty1


def check(path, lines, thm, i, j, k):
    sig = "\n".join(lines[i:j + 1])
    out = []
    for b in BINDER.finditer(sig):
        text, name, ty = variant(lines, i, j, k, b)
        if elaborates(text):
            out.append((os.path.basename(path), thm, name, ty))
    return out


def main():
    files = sys.argv[1:] or sorted(glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True))
    jobs = []
    for path in files:
        lines = open(path, encoding="utf-8").read().split("\n")
        jobs += [(path, lines) + t for t in theorems(lines)]
    nh = sum(len(list(BINDER.finditer("\n".join(ls[i:j + 1])))) for _, ls, _, i, j, _ in jobs)
    print(f"V5: {len(jobs)} theorems, {nh} explicit hypotheses")
    found = []
    with cf.ThreadPoolExecutor(max_workers=4) as ex:
        for r in ex.map(lambda a: check(*a), jobs):
            found += r
    for f, t, n, ty in found:
        print(f"REDUNDANT {f}: {t} ({n} : {ty[:100]})")
    print(f"V5: {len(found)} redundant hypotheses")


if __name__ == "__main__":
    main()
