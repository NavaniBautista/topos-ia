#!/usr/bin/env python3
"""Check that every Lean identifier cited in the documentation exists.

Collects the backticked identifiers (containing `_` or `.`) from the living Markdown documents
(`*.md`, `docs/*.md`; not `docs/historia/`, which keeps old names on purpose) and from the docstrings
of `ToposIA/**/*.lean`, and runs `#check` on each. Mathematical notation (`S_X`, `D_P`, …) is listed
in `IGNORE`. Exit code 1 if some identifier is unknown.

The notes of the seminar (`Seminario/**/*.md`) also cite the lemmas of the kit, which is built
after this check; `check_seminar.py` checks them with the same functions.

The library `BB` (the rest of Belfiore–Bennequin) is checked apart, with `BB` imported and its
namespaces open: the docstrings of `BB/*.lean` and the text that reads BB with it, `docs/bb/*.md`.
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
          # notation of BB (§2.3: the quotient and the map of a semantic functioning)
          "D_U", "S_U",
          "weak.linter.mathlibStandardSet", "snake_case", "axioms_all",
          # tactics
          "fun_prop", "simp_all", "native_decide",
          # fields of a local network `N : Net G Ω`, not global names
          "N.E", "N.W", "N.f", "N.w", "N.ε"}
# notation of BB in the docstrings of `BB/` (objects of the paper and local variables), not Lean names
IGNORE_BB = {"A_P", "D_n", "F_U", "F_r", "F_α", "I_A", "Id_A", "P_out", "Set_Ω", "X_Ω", "dF_a", "p_y",
             "q_y", "s_x", "J'.rlp", "g.β", "P_λ"}
FILE_SUFFIXES = (".md", ".py", ".sh", ".lean", ".txt", ".cff", ".toml", ".yml", ".json")
OPENS = ("CategoryTheory Γ Γ.XorNet Γ.TipNet Entropy VigneauxSite Graded QLL DoubleNeg Generation NetGeneration "
         "Invariance")
CITE = re.compile(r"`([A-Za-z_][\w.₀-₉']*)`")
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"])


def cited(files, ignore=frozenset()):
    """The identifiers cited in `files` (Markdown, or the docstrings of Lean files), except `IGNORE`
    and `ignore`."""
    names = set()
    for f in files:
        s = open(f, encoding="utf-8").read()
        if f.endswith(".lean"):
            s = " ".join(re.findall(r"/-[!-]?(.*?)-/", s, re.S))
        for m in CITE.findall(s):
            if (("_" in m or "." in m) and not m.startswith(("ToposIA", "Seminario"))
                    and not m.endswith(FILE_SUFFIXES) and m not in IGNORE and m not in ignore):
                names.add(m)
    return names


def unknown(names, imports=("ToposIA",), opens=OPENS):
    """The names that Lean does not know, after importing `imports` and opening `opens`."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as t:
        t.write("".join(f"import {i}\n" for i in imports) + f"open {opens}\n")
        for n in sorted(names):
            t.write(f"#check @{n}\n")
    r = subprocess.run(["lake", "env", "lean", t.name], cwd=ROOT, capture_output=True, text=True, env=ENV)
    os.unlink(t.name)
    bad = sorted(set(re.findall(r"Unknown identifier `([^`]*)`", r.stdout + r.stderr)))
    return bad, r.returncode


def bb_namespaces():
    """The namespaces that the modules of `BB/` declare outside any other namespace."""
    out = set()
    for f in glob.glob(os.path.join(ROOT, "BB", "*.lean")):
        stack = []
        for line in open(f, encoding="utf-8"):
            m = re.match(r"(namespace|(?:noncomputable\s+)?section|end)\b\s*(\S*)", line)
            if not m:
                continue
            if m.group(1) == "namespace":
                if "namespace" not in stack:
                    out.add(m.group(2))
                stack.append("namespace")
            elif m.group(1) == "end":
                if stack:
                    stack.pop()
            else:
                stack.append("section")
    return sorted(out)


def main():
    docs = glob.glob(os.path.join(ROOT, "*.md")) + glob.glob(os.path.join(ROOT, "docs", "*.md"))
    names = cited(docs + glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True))
    bad, rc = unknown(names, imports=("ToposIA", "BB"))  # the notes may cite `BB` by qualified names
    print(f"{len(names)} cited identifiers, {len(bad)} unknown")
    for b in bad:
        print("  unknown:", b)
    bb_names = cited(glob.glob(os.path.join(ROOT, "docs", "bb", "*.md"))
                     + glob.glob(os.path.join(ROOT, "BB", "*.lean")), IGNORE_BB)
    bad_bb, rc_bb = unknown(bb_names, imports=("ToposIA", "BB"),
                            opens=OPENS + " " + " ".join(n for n in bb_namespaces() if n not in OPENS.split()))
    print(f"BB: {len(bb_names)} cited identifiers, {len(bad_bb)} unknown")
    for b in bad_bb:
        print("  unknown:", b)
    sys.exit(1 if bad or bad_bb or rc not in (0, 1) or rc_bb not in (0, 1) else 0)


if __name__ == "__main__":
    main()
