#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""The modules of the `BB` library in dependency order, one per line.

`build.sh` builds them one at a time: each one imports all of Mathlib (about 7 GB of memory), and
`lake build BB` would compile the independent ones in parallel. Usage: `python3 scripts/bb_order.py`.
"""
import glob
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def order():
    deps = {}
    for f in glob.glob(os.path.join(ROOT, "BB", "*.lean")):
        m = "BB." + os.path.basename(f)[:-len(".lean")]
        deps[m] = re.findall(r"^import (BB\.\w+)", open(f, encoding="utf-8").read(), re.M)
    out, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            visit(d)
        out.append(m)

    for m in sorted(deps):
        visit(m)
    return out


if __name__ == "__main__":
    print("\n".join(order()))
