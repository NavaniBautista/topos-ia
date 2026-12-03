#!/usr/bin/env bash
# Savage verification (docs/historia/PLAN_REVISION.md, V1–V10; docs, figures and imports added in
# docs/historia/PLAN_SEMINARIO.md; the library BB of PLAN_CIERRE F5). `MUTATION=1 scripts/verify.sh` also runs
# the mutants. Each Lean step runs alone: the BB steps import all of Mathlib (about 7 GB of memory).
set -euo pipefail
cd "$(dirname "$0")/.."; export PATH="$HOME/.elan/bin:$PATH"
echo "== build.sh (Mathlib linters, axioms of the cited results, leanchecker, cited names)"
./build.sh > build.log 2>&1 || { tail -20 build.log; exit 1; }
tail -1 build.log
echo "== imports: no stale local import, every module in ToposIA.lean or BB.lean"
python3 scripts/check_imports.py
echo "== V1/V2: frozen statements, axioms of ALL declarations"
lake env lean scripts/Freeze.lean
if ! diff -q snapshot/statements.txt snapshot/statements.new.txt >/dev/null; then
  diff snapshot/statements.txt snapshot/statements.new.txt | cut -c1-200
  echo "STATEMENTS CHANGED: register them in docs/historia/CAMBIOS_DE_ENUNCIADOS.md, then"
  echo "  mv snapshot/statements.new.txt snapshot/statements.txt"
  exit 1
fi
echo "statements unchanged"
echo "== V1/V2 for BB: frozen statements, axioms of ALL declarations"
lake env lean scripts/FreezeBB.lean
if ! diff -q snapshot/statements_bb.txt snapshot/statements_bb.new.txt >/dev/null; then
  diff snapshot/statements_bb.txt snapshot/statements_bb.new.txt | cut -c1-200
  echo "BB STATEMENTS CHANGED: register them in docs/historia/CAMBIOS_DE_ENUNCIADOS.md, then"
  echo "  cp snapshot/statements_bb.new.txt snapshot/statements_bb.txt"
  exit 1
fi
echo "BB statements unchanged"
echo "== V4: #lint (Batteries environment linters)"
lake env lean scripts/Lint.lean
lake env lean scripts/LintBB.lean
echo "== V7: non-vacuity witnesses"
lake env lean scripts/Sanity.lean
echo "witnesses OK"
echo "== V8: independent Python oracle"
python3 scripts/oracle.py 400
echo "== figures and documentation: drawn by the code, quoting the current statements"
python3 scripts/figuras.py --check
python3 scripts/check_docs.py
echo "== the seminar kit: demos and solutions build, exercises match their solutions, labs agree"
python3 scripts/check_seminar.py
if [ "${MUTATION:-0}" = 1 ]; then echo "== V6: mutation"; python3 scripts/mutation.py; fi
echo "VERIFY: ALL GREEN"
