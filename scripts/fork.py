#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""The fork construction, written from scratch in Python (no code shared with the Lean library).

Used by the oracle (`scripts/oracle.py`, verification V8), by the figures (`scripts/figuras.py`) and by
the Python lab of the seminar. Activities are Booleans; a dataset is a list of input assignments.

* `Net(n, edges)`: a network on the layers `0, …, n-1` (numbered in topological order). It builds Γ̄
  (BB §1.3: the edges into a convergent layer `a` are replaced by its fork `a' → A★ ← A → a`, written
  here with Γ̄'s arrows `A★ → a'`, `A → A★`, `A → a`), the order of `X` (`le`), the layers below a
  point (`lay`), the run of the network on an input (`run`), the observable of a point (`obs`) and the
  local forward passes (`loc`). Points are `('o', b)` (layer `b`), `('s', a)` (the star `A★`) and
  `('t', a)` (the tang `A`); `X` omits the stars.
* `partition`, `H`, `condH`: states as a partition of the samples, entropy, conditional entropy.
* `decided`: a proposition (a list of Booleans, one per sample) is decided by a partition when no
  state contains samples of both `P` and `¬P`.
* `qll_atoms`, `lse`, `nested`: the atoms and the loss of `ToposIA.Learning`.
"""
import itertools
import math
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
        self.nodes, self.E = nodes, E  # the vertices and edges of Γ̄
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
