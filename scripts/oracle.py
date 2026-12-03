#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""Independent oracle (verification V8).

A from-scratch Python implementation of the fork construction of the library (Γ̄, the order of `X`, local forward
passes `Loc`, observables, states, deciding, entropy). It checks:

1. the numbers of the concrete examples (`XorNet`, `TipNet`);
2. the general theorems, on hundreds of random networks with Boolean activities and random datasets
   (property-based testing).

It shares no code with the Lean development, so an agreement is evidence that the Lean definitions model what
the documentation says.
"""
import itertools
import math
import random
import sys
from collections import defaultdict


class Net:
    def __init__(self, n, edges):
        self.n, self.edges = n, set(edges)
        self.preds = {b: sorted(a for a, c in self.edges if c == b) for b in range(n)}
        self.conv = {b for b in range(n) if len(self.preds[b]) > 1}
        self.inputs = [b for b in range(n) if not self.preds[b]]
        # Γ̄ (BB §1.3): edges into a convergent layer are replaced by its fork
        nodes = [('o', b) for b in range(n)] + [(k, a) for a in self.conv for k in ('s', 't')]
        E = set()
        for a, c in self.edges:
            if c not in self.conv:
                E.add((('o', a), ('o', c)))
        for a in self.conv:
            for x in self.preds[a]:
                E.add((('s', a), ('o', x)))
            E.add((('t', a), ('s', a)))
            E.add((('t', a), ('o', a)))
        # reach[u] = set of v with a path u ⇝ v ;  v ≤ u  iff  v ∈ reach[u]
        self.reach = {}
        for u in nodes:
            seen, stack = {u}, [u]
            while stack:
                w = stack.pop()
                for (p, q) in E:
                    if p == w and q not in seen:
                        seen.add(q)
                        stack.append(q)
            self.reach[u] = seen
        self.X = [u for u in nodes if u[0] != 's']

    def le(self, u, v):
        return u in self.reach[v]

    def lay(self, y):
        return [b for b in range(self.n) if self.le(('o', b), y)]

    def inner(self, y, b):
        return bool(self.preds[b]) and all(self.le(('o', p), y) for p in self.preds[b])

    def run(self, f, inp):
        val = {}
        for b in range(self.n):  # vertices are numbered in topological order
            val[b] = inp[b] if b in self.inputs else f[b](tuple(val[p] for p in self.preds[b]))
        return val

    def obs(self, y, val):
        return tuple(val[b] for b in self.lay(y))

    def loc(self, y, f):
        """All local forward passes at y (Boolean activities)."""
        L = self.lay(y)
        res = []
        for vals in itertools.product([False, True], repeat=len(L)):
            v = dict(zip(L, vals))
            if all(v[b] == f[b](tuple(v[p] for p in self.preds[b])) for b in L if self.inner(y, b)):
                res.append(v)
        return res


def partition(keys):
    blocks = defaultdict(list)
    for i, k in enumerate(keys):
        blocks[k].append(i)
    return list(blocks.values())


def H(p, blocks):
    return -sum(m * math.log(m) for m in (sum(p[i] for i in B) for B in blocks) if m > 0)


def condH(p, L, blocks):
    """H(L | r) for the partition `blocks` of r and the labels L."""
    tot = 0.0
    for B in blocks:
        m = sum(p[i] for i in B)
        if m > 0:
            q = {i: p[i] / m for i in B}
            sub = partition([L[i] for i in B])
            tot += m * H([q[B[j]] for j in range(len(B))], sub)
    return tot


def qll_atoms(keys, P):
    """Learning.atoms: mixing count of each state minus 1/2."""
    return [sum(P[i] for i in B) * sum(not P[i] for i in B) - 0.5 for B in partition(keys)]


def lse(beta, xs):
    """Flat log-sum-exp (QLL.semP_andAll)."""
    m = max(xs)
    return m + math.log(sum(math.exp(beta * (a - m)) for a in xs)) / beta


def nested(beta, xs):
    """Right-nested binary conjunction capP (QLL.semP of andList), independent of `lse`."""
    v = xs[-1]
    for a in reversed(xs[:-1]):
        m = max(a, v)
        v = m + math.log(math.exp(beta * (a - m)) + math.exp(beta * (v - m))) / beta
    return v


def decided(keys, P):
    return all(not (P[i] != P[j] and keys[i] == keys[j]) for i in range(len(keys)) for j in range(len(keys)))


fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


# ---------------------------------------------------------------- 1. the examples
xn = Net(4, [(0, 2), (1, 2), (0, 3)])
fx = {2: lambda a: a[0] != a[1], 3: lambda a: a[0]}
Om = list(itertools.product([False, True], repeat=2))
runs = [xn.run(fx, {0: d, 1: n}) for d, n in Om]
p = [0.25] * 4
P = [d for d, n in Om]
Q = [d != n for d, n in Om]
ob = {y: [xn.obs(y, v) for v in runs] for y in xn.X}
o0, o1, o2, t2 = ('o', 0), ('o', 1), ('o', 2), ('t', 2)
check(decided(ob[o0], P) and not decided(ob[o2], P) and decided(ob[t2], P), "XorNet.nonvacuous")
check(all(decided(ob[t2], [bool(m >> i & 1) for i in range(4)]) for m in range(16)),
      "XorNet.decided_tang (every Q)")
check(not decided(ob[o0], Q) and not decided(ob[o1], Q) and decided(ob[t2], Q), "XorNet.synergy")
I = {y: H(p, partition(P)) - condH(p, P, partition(ob[y])) for y in (o0, o2, t2)}
check(abs(I[o0] - math.log(2)) < 1e-12 and abs(I[o2]) < 1e-12 and abs(I[t2] - math.log(2)) < 1e-12,
      f"XorNet.merge_destroys_information {I}")
lt, lm = lse(10.0, qll_atoms(ob[t2], P)), lse(10.0, qll_atoms(ob[o2], P))
check(lt < 0 and abs(lt - (math.log(4) / 10 - 0.5)) < 1e-12 and lm >= 0.5
      and abs(lm - (0.5 + math.log(2) / 10)) < 1e-12, f"XorNet.loss_tang_merge {lt} {lm}")
U = {y for y in xn.X if not decided(ob[y], P)}
check(t2 not in U and any(xn.le(x, t2) and x in U for x in xn.X), "XorNet.excluded_middle_fails")

tn = Net(4, [(0, 1), (0, 2), (1, 2), (2, 3), (0, 3)])
ft = {1: lambda a: a[0], 2: lambda a: a[0] and a[1], 3: lambda a: False}
T = ('t', 3)
locT = tn.loc(T, ft)
fam = [(a, b) for a in tn.loc(('o', 2), ft) for b in tn.loc(('o', 0), ft)
       if all(a[c] == b[c] for c in set(a) & set(b))]
restr = {(tuple(sorted((c, v[c]) for c in tn.lay(('o', 2)))), tuple(sorted((c, v[c]) for c in tn.lay(('o', 0)))))
         for v in locT}
famset = {(tuple(sorted(a.items())), tuple(sorted(b.items()))) for a, b in fam}
check(len(restr) == len(locT), "TipNet: tang → tips injective")
check(restr < famset, f"TipNet.tang_not_limit ({len(restr)} of {len(famset)} families)")
check(((((2, True),),), ((0, False), (1, False))) not in restr if False else
      (((2, True),), ((0, False), (1, False))) not in restr, "TipNet: the family (true, false) is not glued")


# ---------------------------------------------------------------- 2. random networks
def random_net(rng):
    n = rng.randint(2, 7)
    edges = [(a, b) for b in range(1, n) for a in range(b) if rng.random() < 0.45]
    for b in range(1, n):  # avoid isolated layers most of the time
        if not any(e[1] == b for e in edges) and rng.random() < 0.6:
            edges.append((rng.randrange(b), b))
    return Net(n, edges)


rng = random.Random(20261202)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
for trial in range(N):
    net = random_net(rng)
    tables = {b: {k: rng.random() < 0.5 for k in itertools.product([False, True], repeat=len(net.preds[b]))}
              for b in range(net.n) if net.preds[b]}
    f = {b: (lambda t: (lambda a: t[a]))(tables[b]) for b in tables}
    ins = list(itertools.product([False, True], repeat=len(net.inputs)))
    data = [dict(zip(net.inputs, rng.choice(ins))) for _ in range(rng.randint(1, 8))]
    runs = [net.run(f, d) for d in data]
    w = [rng.random() + 0.05 for _ in data]
    s = sum(w)
    p = [x / s for x in w]
    ob = {y: [net.obs(y, v) for v in runs] for y in net.X}
    P = [rng.random() < 0.5 for _ in data]
    L = [rng.randrange(3) for _ in data]
    tag = f"trial {trial} n={net.n} edges={sorted(net.edges)}"
    for y in net.X:
        # global sections ↔ forward passes: each run restricted to ↓y is a local pass at y
        locs = net.loc(y, f)
        check(all({b: v[b] for b in net.lay(y)} in locs for v in runs), f"{tag}: run is a local pass at {y}")
        # state of a layer = its activity
        if y[0] == 'o':
            b = y[1]
            check(partition(ob[y]) == partition([v[b] for v in runs]), f"{tag}: states_layer {y}")
        for x in net.X:
            if net.le(x, y):
                # states coarsen down; decided propagates up; H and I grow up
                check(all(not (ob[y][i] == ob[y][j]) or ob[x][i] == ob[x][j]
                          for i in range(len(data)) for j in range(len(data))), f"{tag}: states_mono {x}≤{y}")
                check(not decided(ob[x], P) or decided(ob[y], P), f"{tag}: decided_mono")
                check(H(p, partition(ob[x])) <= H(p, partition(ob[y])) + 1e-12, f"{tag}: entropy_monotone")
                Ix = H(p, partition(L)) - condH(p, L, partition(ob[x]))
                Iy = H(p, partition(L)) - condH(p, L, partition(ob[y]))
                check(Ix <= Iy + 1e-12, f"{tag}: mutualInfo_monotone")
        # deciding ⟺ full information (full-support law)
        IP = H(p, partition(P)) - condH(p, P, partition(ob[y]))
        check(decided(ob[y], P) == (abs(IP - H(p, partition(P))) < 1e-9), f"{tag}: decided_iff_mutualInfo {y}")
        # QLL (Learning): shifted atoms, flat log-sum-exp, sign theorem
        at = qll_atoms(ob[y], P)
        k, dec = len(at), decided(ob[y], P)
        check(all(a == -0.5 or a >= 0.5 for a in at), f"{tag}: atoms_eq_or_le {y}")
        check(dec == all(a <= 0 for a in at), f"{tag}: decided_iff_semB {y}")
        for beta in (2 * math.log(len(data)) + 1e-3, 2 * math.log(len(data)) + 1, 25.0):
            loss = lse(beta, at)
            shuffled = random.Random(trial).sample(at, k)
            check(abs(loss - nested(beta, shuffled)) < 1e-9, f"{tag}: semP_andAll {y}")
            check((loss < 0) == dec, f"{tag}: decidedLoss_neg_iff_of_card {y} beta={beta}")
            if dec:
                check(abs(loss - (math.log(k) / beta - 0.5)) < 1e-9, f"{tag}: decidedLoss_of_decided {y}")
            else:
                check(loss >= 0.5 - 1e-12, f"{tag}: half_le_decidedLoss {y}")
            check(abs(loss - max(at)) <= math.log(k) / beta + 1e-12, f"{tag}: decided_loss_approx {y}")
    # structure of the site (Site: lpt_le_tang, tip_le_tang, isMax_cases, isMin_cases)
    for a in net.conv:
        check(net.le(('o', a), ('t', a)), f"{tag}: lpt_le_tang {a}")
        check(all(net.le(('o', x), ('t', a)) for x in net.preds[a]), f"{tag}: tip_le_tang {a}")
    tips_all = {x for a in net.conv for x in net.preds[a]}
    for m in net.X:
        below = [x for x in net.X if x != m and net.le(x, m)]
        above = [x for x in net.X if x != m and net.le(m, x)]
        if not above:
            check(m[0] == 't' or (m[0] == 'o' and m[1] in net.inputs), f"{tag}: isMax_cases {m}")
        if not below:
            check(m[0] == 'o' and (not any(e[0] == m[1] for e in net.edges) or m[1] in tips_all),
                  f"{tag}: isMin_cases {m}")
    for a in net.conv:
        t = ('t', a)
        tips = net.preds[a]
        # gluing: states of the tang = meet of the states of its tips
        joint = [tuple(ob[('o', x)][i] for x in tips) for i in range(len(data))]
        check(partition(ob[t]) == partition(joint), f"{tag}: states_tang {a}")
        # tang → tips injective on local passes
        locT = net.loc(t, f)
        imgs = {tuple(tuple(sorted((c, v[c]) for c in net.lay(('o', x)))) for x in tips) for v in locT}
        check(len(imgs) == len(locT), f"{tag}: Loc.ext_tang {a}")

print(f"oracle: examples + {N} random networks; {len(fails)} failures")
for m in fails[:20]:
    print("  FAIL", m)
sys.exit(1 if fails else 0)
