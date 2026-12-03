#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""Independent oracle (verification V8).

A from-scratch Python implementation of the fork construction of the library (`scripts/fork.py`: Γ̄,
the order of `X`, local forward passes `Loc`, observables, states, deciding, entropy). It checks:

1. the numbers of the concrete examples (`XorNet`, `TipNet`);
2. the general theorems, on hundreds of random networks with Boolean activities and random datasets
   (property-based testing);
3. the part of Belfiore–Bennequin with data (`ToposIA/SemanticFunctioning.lean`) on the same networks:
   theories, crude information, Carnap–Bar-Hillel and Shannon, the travel of propositions.

It shares no code with the Lean development, so an agreement is evidence that the Lean definitions model what
the documentation says.
"""
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fork import H, Net, condH, decided, lse, nested, partition, qll_atoms  # noqa: E402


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


def semantic(net, ob, p, rng, tag):
    """`ToposIA/SemanticFunctioning.lean` on one network. Propositions are sets of sample indices."""
    n = len(p)
    every = [frozenset(i for i in range(n) if m >> i & 1) for m in range(2 ** n)]
    full = frozenset(range(n))

    def state(y, i):
        return frozenset(j for j in range(n) if ob[y][j] == ob[y][i])

    def dec(y, P):
        return all(state(y, i) <= P or not (state(y, i) & P) for i in range(n))

    def theory(y, i):
        return {P for P in every if dec(y, P) and i in P}

    def predicts(y, i, P):
        return state(y, i) <= P or not (state(y, i) & P)

    def mass(S):
        return sum(p[i] for i in S)

    def truth(y, P):  # graded truth, the law has mass 1
        return 1 - sum(p[i] for i in range(n) if not predicts(y, i, P))

    def crude(y, D):
        return sum(p[i] * sum(predicts(y, i, P) for P in D) / len(D) for i in range(n))

    def sat(y, P):
        return frozenset(i for i in range(n) if any(ob[y][i] == ob[y][j] for j in P))

    def cond(T, Q):  # Q ⇒ T in the Boolean case: ¬Q ∪ T
        return (full - Q) | T

    D = rng.sample(every, min(len(every), rng.randint(1, 5)))
    pairs = [(x, y) for x in net.X for y in net.X if net.le(x, y)]
    for x, y in rng.sample(pairs, min(len(pairs), 4)):
        for i in range(n):
            check(theory(x, i) == {P for P in theory(y, i) if dec(x, P)}, f"{tag}: theory_coherent {x}≤{y}")
            check(state(y, i) <= state(x, i), f"{tag}: state_anti")
        check(crude(x, D) <= crude(y, D) + 1e-12, f"{tag}: crudeInfo_monotone {x}≤{y}")
        # a proposition travels from y down to x without loss iff x decides it
        Lx, Ly = net.lay(x), net.lay(y)
        res = [Ly.index(b) for b in Lx]
        for P in rng.sample(every, min(len(every), 8)):
            image = {tuple(ob[y][j][k] for k in res) for j in P}
            back = frozenset(i for i in range(n) if ob[x][i] in image)
            check((back == P) == dec(x, P), f"{tag}: travels_iff {x}≤{y}")
    for y in net.X:
        check(abs(crude(y, D) - sum(truth(y, P) for P in D) / len(D)) < 1e-12, f"{tag}: crudeInfo_eq {y}")
        check((abs(crude(y, D) - 1) < 1e-12) == all(dec(y, P) for P in D), f"{tag}: crudeInfo_eq_one_iff {y}")
        # Carnap–Bar-Hillel information of what y expresses, averaged over the data = Shannon entropy
        mean = sum(p[i] * -math.log(mass(state(y, i))) for i in range(n))
        check(abs(mean - H(p, partition(ob[y]))) < 1e-12, f"{tag}: mean_info_eq_entropy {y}")
        for P in rng.sample(every, min(len(every), 4)):
            check(({i for i in range(n) if P in theory(y, i)} == P) == dec(y, P), f"{tag}: agreement_iff {y}")
        # conditioning commutes with the saturation for every decided T iff Q is decided
        decided_sets = [T for T in every if dec(y, T)]
        for Q in rng.sample(every, min(len(every), 3)):
            natural = all(cond(T, sat(y, Q)) == sat(y, cond(T, Q)) for T in decided_sets)
            check(natural == dec(y, Q), f"{tag}: cond_natural_iff {y}")
            if dec(y, Q):
                check(all(sat(y, cond(T, Q)) == cond(sat(y, T), Q) for T in every), f"{tag}: sat_cond {y}")
    # (3.62): the double difference of the content, and of the logarithm of the measure
    for _ in range(6):
        Q, T, extra = rng.choice(every), rng.choice(every), rng.choice(every)
        T2 = T | extra

        def dd(psi):
            return psi(cond(T, Q)) - psi(T) - psi(cond(T2, Q)) + psi(T2)

        check(abs(dd(lambda S: -mass(full - S)) - mass((full - Q) & (T2 - T))) < 1e-12, f"{tag}: dd_content")
        if mass(T) > 0:
            check(dd(lambda S: math.log(mass(S))) >= -1e-12, f"{tag}: dd_log_nonneg")
        if (full - Q) <= T:
            check(abs(dd(lambda S: math.log(mass(S)) if mass(S) > 0 else 0.0)) < 1e-12,
                  f"{tag}: dd_of_compl_subset")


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

    # ------------------------------------------------------------ 3. BB with data
    semantic(net, ob, p, rng=random.Random(7919 * trial + 3), tag=tag)

print(f"oracle: examples + {N} random networks; {len(fails)} failures")
for m in fails[:20]:
    print("  FAIL", m)
sys.exit(1 if fails else 0)
