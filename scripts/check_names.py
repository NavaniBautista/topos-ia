#!/usr/bin/env python3
"""Check that every Lean identifier cited in the documentation exists.

Collects the backticked identifiers (containing `_` or `.`) from the Markdown files and from the
docstrings of `ToposIA/**/*.lean`, and runs `#check` on each. Mathematical notation (`S_X`, `D_P`, …)
is listed in `IGNORE`. Exit code 1 if some identifier is unknown.
"""
import glob
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IGNORE = {"C_X", "D_P", "M_P", "S_X", "S_Y", "W_b", "X_b", "f_b", "w_a", "native_decide",
          # notation of the notes (docs/NOTACION.md), not Lean names
          "E_b", "U_P", "obs_y",
          "weak.linter.mathlibStandardSet", "snake_case", "axioms_all",
          # tactics
          "fun_prop", "simp_all", "native_decide",
          # fields of a local network `N : Net G Ω`, not global names
          "N.E", "N.W", "N.f", "N.w", "N.ε"}
FILE_SUFFIXES = (".md", ".py", ".sh", ".lean", ".txt")
OPENS = ("CategoryTheory Γ Γ.XorNet Γ.TipNet Entropy VigneauxSite Graded QLL DoubleNeg Generation NetGeneration "
         "Invariance")

names = set()
# the living documents (not docs/historia/, which keeps old names on purpose) and the docstrings
DOCS = (glob.glob(os.path.join(ROOT, "*.md")) + glob.glob(os.path.join(ROOT, "docs", "*.md"))
        + glob.glob(os.path.join(ROOT, "Seminario", "**", "*.md"), recursive=True))
for f in DOCS + glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True):
    s = open(f, encoding="utf-8").read()
    if f.endswith(".lean"):
        s = " ".join(re.findall(r"/-[!-]?(.*?)-/", s, re.S))
    for m in re.findall(r"`([A-Za-z_][\w.₀-₉']*)`", s):
        if ("_" in m or "." in m) and not m.startswith("ToposIA") and not m.endswith(FILE_SUFFIXES):
            if m not in IGNORE:
                names.add(m)

with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as t:
    t.write(f"import ToposIA\nopen {OPENS}\n")
    for n in sorted(names):
        t.write(f"#check @{n}\n")
r = subprocess.run(["lake", "env", "lean", t.name], cwd=ROOT, capture_output=True, text=True)
os.unlink(t.name)
bad = sorted(set(re.findall(r"Unknown identifier `([^`]*)`", r.stdout + r.stderr)))
print(f"{len(names)} cited identifiers, {len(bad)} unknown")
for b in bad:
    print("  unknown:", b)
sys.exit(1 if bad or r.returncode not in (0, 1) else 0)
