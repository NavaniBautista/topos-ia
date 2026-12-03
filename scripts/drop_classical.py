#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""B9: remove every `open scoped Classical in` that is not needed (docs/historia/PLAN_REVISION.md).

Each occurrence is removed on its own; it is dropped for good if the file still elaborates.
Statements may change (an instance argument instead of `Classical.propDecidable`): V1 tells.
"""
import glob
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from golf import ROOT, elaborates  # noqa: E402

LINE = "open scoped Classical in"
for path in sys.argv[1:] or sorted(glob.glob(os.path.join(ROOT, "ToposIA", "**", "*.lean"), recursive=True)):
    lines = open(path, encoding="utf-8").read().split("\n")
    idx = [i for i, l in enumerate(lines) if l.strip() == LINE]
    dropped = 0
    for i in reversed(idx):
        trial = lines[:i] + lines[i + 1:]
        if elaborates("\n".join(trial)):
            lines = trial
            dropped += 1
    if idx:
        open(path, "w", encoding="utf-8").write("\n".join(lines))
        print(f"{os.path.basename(path)}: {dropped}/{len(idx)} dropped")
