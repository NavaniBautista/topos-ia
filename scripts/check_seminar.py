#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""The seminar kit builds and agrees with itself (S5 of docs/historia/PLAN_SEMINARIO.md).

For every session folder `Seminario/SesionNN/`:

* `Ejercicios.lean` and `Soluciones.lean` state the same theorems, with the same names and in the
  same order (compared up to whitespace and comments, as in `check_docs.py`);
* every exercise is exactly `:= by sorry`, and no solution uses `sorry`;
* the demos and the solutions build with no warning (`lake build Seminario --wfail`), and each
  exercise file builds with no warning other than one `sorry` per exercise;
* the Python lab, if there is one, agrees with the Lean theorems it illustrates (`--check`).

Every name cited in the notes (`Seminario/**/*.md`) exists, with the library and the kit imported
(the functions of `check_names.py`).
"""
import glob
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_docs import DECL, header, mask, norm  # noqa: E402
from check_names import OPENS, cited, unknown  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"])


def theorems(path):
    """(name, statement, proof) of each theorem of the file, in order."""
    raw = open(path, encoding="utf-8").read()
    text = mask(raw)
    out = []
    for m in DECL.finditer(text):
        if m.group(1) in ("theorem", "lemma"):
            head, whole, _ = header(text, m)
            out.append((m.group(2), norm(head).split(None, 2)[2],
                        raw[m.start(1) + len(head):m.start(1) + len(whole)]))
    return out


def lake(*args):
    r = subprocess.run(["lake", "build", *args], cwd=ROOT, env=ENV, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def main():
    bad, n_ex, n_lab = [], 0, 0
    sessions = sorted(glob.glob(os.path.join(ROOT, "Seminario", "Sesion*")))
    for folder in sessions:
        name = os.path.basename(folder)
        ex, sol = os.path.join(folder, "Ejercicios.lean"), os.path.join(folder, "Soluciones.lean")
        if os.path.exists(ex) != os.path.exists(sol):
            bad.append(f"{name}: Ejercicios.lean and Soluciones.lean must come together")
            continue
        if os.path.exists(ex):
            te, ts = theorems(ex), theorems(sol)
            if [(a, b) for a, b, _ in te] != [(a, b) for a, b, _ in ts]:
                bad.append(f"{name}: the exercises and the solutions do not state the same theorems")
            for a, _, proof in te:
                if not re.fullmatch(r"\s*:=\s*by\s+sorry\s*", proof):
                    bad.append(f"{name}: exercise {a} is not `:= by sorry`")
            if re.search(r"\bsorry\b", mask(open(sol, encoding="utf-8").read())):
                bad.append(f"{name}: a solution uses sorry")
            n_ex += len(te)
            rc, out = lake(f"+Seminario.{name}.Ejercicios")
            warns = [line for line in out.splitlines() if line.startswith("warning:")]
            sorries = [w for w in warns if re.search(r"declaration uses .sorry.", w)]
            if rc or len(warns) != len(sorries) or len(sorries) != len(te):
                bad.append(f"{name}: the exercises build with rc={rc}, {len(warns)} warnings, "
                           f"{len(sorries)} sorries for {len(te)} exercises")
        lab = os.path.join(folder, "laboratorio.py")
        if os.path.exists(lab):
            n_lab += 1
            r = subprocess.run([sys.executable, lab, "--check"], capture_output=True, text=True)
            if r.returncode:
                bad.append(f"{name}: the lab disagrees with Lean\n{r.stdout}{r.stderr}")
    rc, out = lake("Seminario", "--wfail")
    if rc:
        bad.append("the demos and the solutions do not build cleanly:\n" + out[-2000:])
    notes = glob.glob(os.path.join(ROOT, "Seminario", "**", "*.md"), recursive=True)
    names = cited(notes)
    if names and not rc:
        sessions_ns = " ".join(f"Seminario.{os.path.basename(s)}" for s in sessions
                               if os.path.exists(os.path.join(s, "Demo.lean")))
        missing, _ = unknown(names, ("ToposIA", "Seminario"), f"{OPENS} Seminario {sessions_ns}")
        bad += [f"unknown name cited in the notes: {m}" for m in missing]
    for b in bad:
        print("SEMINAR:", b)
    print(f"seminar: {len(sessions)} sessions, {n_ex} exercises matching their solutions, "
          f"{n_lab} labs agreeing with Lean, {len(names)} names cited in the notes, "
          f"{len(bad)} problems")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
