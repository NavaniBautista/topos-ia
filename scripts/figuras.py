#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""Figures of the seminar (task S4.4 of docs/historia/PLAN_SEMINARIO.md), generated from
`scripts/fork.py`.

Nothing is drawn by hand: the graph Γ of each example network, its fork graph Γ̄ (BB §1.3) and the
Hasse diagram of the poset `X` are computed by the same code that the oracle checks against the Lean
library. For `xn` the points of `X` are also coloured by what they decide.

    python3 scripts/figuras.py           # writes docs/figuras/*.svg and *.dot
    python3 scripts/figuras.py --check   # fails if a figure on disk is not what the code draws

SVG for the notes (light card; a dark variant through `prefers-color-scheme`), and Graphviz `.dot`
files for whoever prefers to lay them out with `dot`. Standard library only.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fork import Net, decided  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "docs", "figuras")
SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

# The three networks of the library: `res` (ToposIA/Errata.lean), `xn` (ToposIA/Examples/XorNet.lean)
# and `tn` (ToposIA/Examples/TipNet.lean). `roles` are the captions under the layers.
NETS = {
    "res": dict(n=4, edges=[(0, 1), (1, 2), (2, 3), (1, 3)], roles={},
                title="res: bloque residual 0 → 1 → 2 → 3 con el atajo 1 → 3"),
    "xn": dict(n=4, edges=[(0, 2), (1, 2), (0, 3)],
               roles={0: "dato d", 1: "ruido n", 2: "d xor n", 3: "copia de d"},
               title="xn: dato y ruido; la capa 2 los fusiona"),
    "tn": dict(n=4, edges=[(0, 1), (0, 2), (1, 2), (2, 3), (0, 3)],
               roles={1: "copia de 0", 2: "0 ∧ 1"},
               title="tn: la capa 2 es a la vez fusión y punta de 3"),
}

CSS = """
  .surface { fill: #ffffff; }
  .text { fill: #191919; font: 14px system-ui, -apple-system, 'Segoe UI', sans-serif; }
  .caption { fill: #666666; font: 12px system-ui, -apple-system, 'Segoe UI', sans-serif;
             paint-order: stroke; stroke: #ffffff; stroke-width: 4px; stroke-linejoin: round; }
  .title { fill: #191919; font: 600 14px system-ui, -apple-system, 'Segoe UI', sans-serif; }
  .edge { stroke: #8a8a8a; stroke-width: 1.5; fill: none; }
  .head { fill: #8a8a8a; }
  .node { fill: #ffffff; stroke: #666666; stroke-width: 1.5; }
  .yes { fill: #257de0; stroke: #257de0; stroke-width: 1.5; }
  .ontext { fill: #ffffff; font: 600 14px system-ui, -apple-system, 'Segoe UI', sans-serif; }
  @media (prefers-color-scheme: dark) {
    .surface { fill: #191919; }
    .text, .title { fill: #efefef; }
    .caption { fill: #9c9c9c; stroke: #191919; }
    .edge { stroke: #9c9c9c; }
    .head { fill: #9c9c9c; }
    .node { fill: #191919; stroke: #9c9c9c; }
    .yes { fill: #338ced; stroke: #338ced; }
  }
"""


def label(u):
    kind, a = u
    return {"o": str(a), "s": "A★" + str(a).translate(SUB), "t": "A" + str(a).translate(SUB)}[kind]


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def ranks(nodes, edges):
    """Longest-path layering of a DAG given by `edges` (u, v): an edge goes one row down at least."""
    r = {u: 0 for u in nodes}
    for _ in nodes:
        for u, v in edges:
            r[v] = max(r[v], r[u] + 1)
    return r


def order_rows(nodes, edges, r, key):
    """Rows of the layering, ordered by key and then by the barycentre of the row above."""
    rows = {}
    for u in sorted(nodes, key=key):
        rows.setdefault(r[u], []).append(u)
    pos = {}
    for k in sorted(rows):
        if k > 0:
            def bary(u):
                ps = [pos[p] for p, q in edges if q == u and p in pos]
                return (sum(ps) / len(ps) if ps else 1e9, key(u))
            rows[k].sort(key=bary)
        for i, u in enumerate(rows[k]):
            pos[u] = i - (len(rows[k]) - 1) / 2
    return rows, pos


def shape(u, x, y, cls):
    kind = u[0]
    if kind == "o":
        return f'<circle class="{cls}" cx="{x:.1f}" cy="{y:.1f}" r="19"/>'
    if kind == "s":
        d = 23
        return (f'<path class="{cls}" d="M{x:.1f},{y - d:.1f} L{x + d:.1f},{y:.1f} L{x:.1f},{y + d:.1f} '
                f'L{x - d:.1f},{y:.1f} Z"/>')
    return f'<rect class="{cls}" x="{x - 19:.1f}" y="{y - 19:.1f}" width="38" height="38" rx="7"/>'


def unit(dx, dy):
    n = (dx * dx + dy * dy) ** 0.5
    return dx / n, dy / n


def control_point(p1, p2, obstacles, side=1):
    """None if the segment p1–p2 keeps clear of the other nodes; else the control point of a
    quadratic curve that does (the first offset, alternating sides, whose samples keep clear)."""
    def clear(pts):
        return all((x - ox) ** 2 + (y - oy) ** 2 > 27 ** 2 for x, y in pts for ox, oy in obstacles)

    ts = [i / 20 for i in range(1, 20)]
    if clear([(p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])) for t in ts]):
        return None
    ux, uy = unit(p2[0] - p1[0], p2[1] - p1[1])
    mx, my = (p1[0] + p2[0]) / 2, (p1[1] + p2[1]) / 2
    for off in (45, -45, 70, -70, 95, -95, 125, -125):
        off *= side
        c = (mx - uy * off, my + ux * off)
        pts = [((1 - t) ** 2 * p1[0] + 2 * t * (1 - t) * c[0] + t * t * p2[0],
                (1 - t) ** 2 * p1[1] + 2 * t * (1 - t) * c[1] + t * t * p2[1]) for t in ts]
        if clear(pts):
            return c
    return (mx - uy * 45 * side, my + ux * 45 * side)


def arrow(x1, y1, x2, y2, r1=21, r2=23, c=None):
    """An arrow between two nodes, straight or (with control point `c`) a quadratic curve."""
    ax, ay = (x2, y2) if c is None else c
    bx, by = (x1, y1) if c is None else c
    sux, suy = unit(ax - x1, ay - y1)
    eux, euy = unit(x2 - bx, y2 - by)
    sx, sy = x1 + sux * r1, y1 + suy * r1
    ex, ey = x2 - eux * r2, y2 - euy * r2
    # arrowhead: a triangle at the end of the line
    hx, hy = ex - eux * 9, ey - euy * 9
    px, py = -euy * 4.5, eux * 4.5
    if c is None:
        line = f'<line class="edge" x1="{sx:.1f}" y1="{sy:.1f}" x2="{hx:.1f}" y2="{hy:.1f}"/>'
    else:
        line = f'<path class="edge" d="M{sx:.1f},{sy:.1f} Q{c[0]:.1f},{c[1]:.1f} {hx:.1f},{hy:.1f}"/>'
    return (line + f'<path class="head" d="M{ex:.1f},{ey:.1f} L{hx + px:.1f},{hy + py:.1f} '
            f'L{hx - px:.1f},{hy - py:.1f} Z"/>')


def svg(width, height, title, body):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width:.0f}" height="{height:.0f}" '
            f'viewBox="0 0 {width:.0f} {height:.0f}" role="img">\n<title>{esc(title)}</title>\n'
            f'<style>{CSS}</style>\n<rect class="surface" width="100%" height="100%" rx="8"/>\n'
            + body + '\n</svg>\n')


def panel(net, nodes, edges, x0, y0, roles, colour=None, horizontal=False):
    """Draw a layered graph; returns (svg fragment, width, height)."""
    r = ranks(nodes, edges)
    key = (lambda u: ({"t": 0, "s": 1, "o": 2}[u[0]], u[1])) if not horizontal else (lambda u: u[1])
    rows, pos = order_rows(nodes, edges, r, key)
    nrow, ncol = len(rows), max(len(v) for v in rows.values())
    gap_r, gap_c = (125, 95) if horizontal else (95, 120)
    xy = {}
    for k, row in rows.items():
        for u in row:
            if horizontal:
                xy[u] = (x0 + 40 + k * gap_r, y0 + 40 + (pos[u] + (ncol - 1) / 2) * gap_c)
            else:
                xy[u] = (x0 + 50 + (pos[u] + (ncol - 1) / 2) * gap_c, y0 + 40 + k * gap_r)
    out = []
    for u, v in sorted(edges):
        others = [xy[z] for z in nodes if z not in (u, v)]
        c = control_point(xy[u], xy[v], others, -1 if horizontal else 1)  # bend away from captions
        out.append(arrow(*xy[u], *xy[v], 21, 23 if v[0] == "s" else 21, c))
    for u in sorted(nodes):
        x, y = xy[u]
        yes = colour is not None and colour(u)
        out.append(shape(u, x, y, "yes" if yes else "node"))
        txt = label(u) + ("" if colour is None else (" ✓" if yes else ""))
        cls = "ontext" if yes else "text"
        out.append(f'<text class="{cls}" x="{x:.1f}" y="{y + 5:.1f}" text-anchor="middle">{esc(txt)}</text>')
        if u[0] == "o" and u[1] in roles:
            if horizontal:  # edges leave to the right: caption below
                out.append(f'<text class="caption" x="{x:.1f}" y="{y + 33:.1f}" text-anchor="middle">'
                           f'{esc(roles[u[1]])}</text>')
            else:  # edges leave downwards: caption to the right
                out.append(f'<text class="caption" x="{x + 25:.1f}" y="{y + 4:.1f}">'
                           f'{esc(roles[u[1]])}</text>')
    if horizontal:
        w, h = 80 + (nrow - 1) * gap_r, 80 + (ncol - 1) * gap_c + 20
    else:
        w, h = 100 + (ncol - 1) * gap_c + (75 if roles else 0), 80 + (nrow - 1) * gap_r + 20
    return "\n".join(out), w, h


def hasse(net):
    """The points of X and its covering relation, as edges from the bigger point down."""
    X = net.X
    lt = {(x, y) for x in X for y in X if x != y and net.le(x, y)}
    cover = {(y, x) for (x, y) in lt if not any((x, z) in lt and (z, y) in lt for z in X)}
    return X, cover


def legend_kinds(x, y):
    items = [("o", "capa"), ("s", "estrella A★ (sólo en Γ̄)"), ("t", "tang A")]
    out, cx = [], x
    for kind, txt in items:
        u = (kind, 0)
        out.append(shape(u, cx + 12, y, "node").replace('r="19"', 'r="9"')
                   .replace("d=", "data-k=").replace("width=\"38\"", "width=\"18\"")
                   .replace("height=\"38\"", "height=\"18\""))
        out.append(f'<text class="caption" x="{cx + 28:.1f}" y="{y + 4:.1f}">{esc(txt)}</text>')
        cx += 46 + 7 * len(txt)
    return out


def small_shape(kind, x, y, cls):
    if kind == "o":
        return f'<circle class="{cls}" cx="{x:.1f}" cy="{y:.1f}" r="8"/>'
    if kind == "s":
        d = 10
        return (f'<path class="{cls}" d="M{x:.1f},{y - d:.1f} L{x + d:.1f},{y:.1f} L{x:.1f},{y + d:.1f} '
                f'L{x - d:.1f},{y:.1f} Z"/>')
    return f'<rect class="{cls}" x="{x - 8:.1f}" y="{y - 8:.1f}" width="16" height="16" rx="3"/>'


def legend(x, y, items):
    """items: (kind, cls, text). Returns svg fragments, laid out on one row."""
    out, cx = [], x
    for kind, cls, txt in items:
        out.append(small_shape(kind, cx + 8, y, cls))
        out.append(f'<text class="caption" x="{cx + 22:.1f}" y="{y + 4:.1f}">{esc(txt)}</text>')
        cx += 34 + 6.6 * len(txt)
    return out


def figures():
    figs = {}
    for name, spec in NETS.items():
        net = Net(spec["n"], spec["edges"])
        roles = spec["roles"]
        # 1. the network Γ, left to right
        body, w, h = panel(net, [("o", b) for b in range(net.n)],
                           [(("o", a), ("o", b)) for a, b in sorted(net.edges)], 0, 50, roles,
                           horizontal=True)
        W = max(w, 40 + 8.2 * len("Γ — " + spec["title"]))
        figs[f"{name}_red.svg"] = svg(W, h + 50, f"La red Γ ({name})",
                                      f'<text class="title" x="16" y="24">Γ — {esc(spec["title"])}</text>\n'
                                      + body)
        # 2. the fork graph Γ̄, top (bigger) to bottom
        body, w, h = panel(net, net.nodes, sorted(net.E), 0, 30, roles)
        leg = legend(16, h + 38, [("o", "node", "capa"), ("s", "node", "estrella A★"),
                                  ("t", "node", "tang A")])
        W = max(w, 360)
        figs[f"{name}_fork.svg"] = svg(W, h + 60, f"El grafo Γ̄ de {name}",
                                       f'<text class="title" x="16" y="24">Γ̄ de {name}: una flecha baja '
                                       f'en el orden</text>\n' + body + "\n" + "\n".join(leg))
        # 3. the poset X (Hasse diagram); for xn, coloured by what each point decides
        X, cover = hasse(net)
        if name != "xn":
            body, w, h = panel(net, X, sorted(cover), 0, 30, roles)
            W = max(w, 330)
            figs[f"{name}_X.svg"] = svg(W, h + 30, f"El poset X de {name}",
                                        f'<text class="title" x="16" y="24">X de {name}: arriba sabe '
                                        f'más</text>\n' + body)
        else:
            import itertools
            Om = list(itertools.product([False, True], repeat=2))
            fx = {2: lambda a: a[0] != a[1], 3: lambda a: a[0]}
            runs = [net.run(fx, {0: d, 1: n}) for d, n in Om]
            ob = {y: [net.obs(y, v) for v in runs] for y in X}
            props = [("P = «el dato d es verdadero»", [d for d, n in Om]),
                     ("Q = «d xor n es verdadero»", [d != n for d, n in Om])]
            parts, x0, H = [], 0, 0
            for title, P in props:
                body, w, h = panel(net, X, sorted(cover), x0, 54, roles,
                                   colour=lambda y, P=P: decided(ob[y], P))
                parts.append(f'<text class="title" x="{x0 + 16}" y="48">{esc(title)}</text>\n' + body)
                x0 += max(w, 300) + 30
                H = max(H, h)
            leg = legend(16, H + 62, [("o", "yes", "decide (✓)"), ("o", "node", "no decide"),
                                      ("t", "node", "tang A")])
            figs["xn_X.svg"] = svg(x0, H + 84, "El poset X de xn: qué decide cada punto",
                                   '<text class="title" x="16" y="24">X de xn: qué decide cada punto '
                                   '(cuatro muestras (d, n))</text>\n' + "\n".join(parts) + "\n"
                                   + "\n".join(leg))
        # Graphviz versions of Γ̄ and of X
        def dot(gname, nodes, edges):
            shp = {"o": "circle", "s": "diamond", "t": "box"}
            lines = [f'digraph "{gname}" {{', "  rankdir=TB;"]
            for u in sorted(nodes):
                lines.append(f'  "{label(u)}" [shape={shp[u[0]]}];')
            for u, v in sorted(edges):
                lines.append(f'  "{label(u)}" -> "{label(v)}";')
            return "\n".join(lines) + "\n}\n"
        figs[f"{name}_fork.dot"] = dot(f"{name}: Γ̄", net.nodes, net.E)
        figs[f"{name}_X.dot"] = dot(f"{name}: X", X, cover)
    return figs


def main():
    check = "--check" in sys.argv
    figs = figures()
    stale = []
    if not check:
        os.makedirs(OUT, exist_ok=True)
    for fname, content in sorted(figs.items()):
        path = os.path.join(OUT, fname)
        if check:
            if not os.path.exists(path) or open(path, encoding="utf-8").read() != content:
                stale.append(fname)
        else:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(content)
    if check:
        for f in stale:
            print(f"STALE FIGURE: docs/figuras/{f} (run python3 scripts/figuras.py)")
        print(f"figures: {len(figs)} checked, {len(stale)} stale")
        sys.exit(1 if stale else 0)
    print(f"figures: {len(figs)} written to docs/figuras")


if __name__ == "__main__":
    main()
