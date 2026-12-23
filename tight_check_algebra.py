"""tight_check_algebra.py: library of the second decision of tight designs with k = 6 (Theorem C):
designs as lists of signed lines, exact decision by a Groebner basis in the chart q_1 = (1,0), q_2 = (0,1)
with the non-degeneracy condition imposed by an extra variable, canonical forms, restriction to a set of
indices."""
import itertools, sys
import sympy as sp


def decode(mask, m):
    return tuple(sorted((p % m, p // m) for p in range(2 * m) if mask >> p & 1))


def read_masks(fn, m):
    out = []
    for ln in open(fn):
        f = ln.split()
        if f:
            out.append([decode(int(x), m) for x in f])
    return out


def restrict(design, I):
    I = sorted(I); pos = {i: k for k, i in enumerate(I)}
    out = []
    for L in design:
        c = tuple(sorted((pos[i], s) for i, s in L if i in pos))
        if len(c) >= 3:
            out.append(c)
    return out


_groups = {}


def group(m):
    if m not in _groups:
        _groups[m] = [(p, sw) for p in itertools.permutations(range(m)) for sw in (0, 1)]
    return _groups[m]


def canon(design, m):
    best = None
    for p, sw in group(m):
        img = tuple(sorted(tuple(sorted((p[i], s ^ sw) for i, s in L)) for L in design))
        if best is None or img < best:
            best = img
    return best


def decide(design, m, want_detail=False):
    """True if EMPTY (no realization with all D_ij != 0 and mu not in {0,1}) over C."""
    mu, z = sp.symbols('mu z')
    xs = [None, None] + list(sp.symbols(f'x2:{m}')); ys = [None, None] + list(sp.symbols(f'y2:{m}'))

    def q(i):
        if i == 0: return (sp.Integer(1), sp.Integer(0))
        if i == 1: return (sp.Integer(0), sp.Integer(1))
        return (xs[i], ys[i])

    def D(i, j):
        a, b = q(i), q(j); return sp.expand(a[0] * b[1] - a[1] * b[0])

    def tt(s): return mu if s == 1 else sp.Integer(1)
    eqs = []
    for L in design:
        for (i, si), (j, sj), (k, sk) in itertools.combinations(sorted(L), 3):
            e = sp.expand(tt(si) * D(j, k) + tt(sk) * D(i, j) + tt(sj) * D(k, i))
            if e != 0:
                eqs.append(e)
    prodD = sp.Integer(1)
    for i, j in itertools.combinations(range(m), 2):
        prodD *= D(i, j)
    sat = sp.expand(1 - z * mu * (mu - 1) * prodD)
    gens = [z] + xs[2:] + ys[2:] + [mu]
    G = sp.groebner(eqs + [sat], *gens, order='grevlex')
    empty = list(G.exprs) == [1]
    if want_detail:
        return empty, G
    return empty


def desc(design):
    return ' '.join(''.join('ab'[s] + str(i) for i, s in L) for L in design)
