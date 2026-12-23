"""design_excess.py: the ten equations of T_F (Table 1, Lemma 4.2) in the Pluecker coordinates D_ij, linear with
coefficients in {0, +-1, +-mu} (Section 4.2, after Proposition 4.5): the rank of the coefficient matrix over
Q(mu) and at sample values of mu; at mu = 3 and mu = -5/7 the points of the solution space P^3 on Gr(2,5)
(five each) and the number of D_ij = 0 at each.
Usage: python design_excess.py"""
import sympy as sp
from itertools import combinations
mu = sp.symbols('mu')
def tidy(e):
    """sympy's nsimplify works through floats: the result is accepted only after an exact comparison"""
    e = sp.simplify(e); v = sp.nsimplify(e); assert sp.simplify(v - e) == 0
    return v
idx = list(combinations(range(1, 6), 2))
Dv = {p: sp.Symbol(f'D{p[0]}{p[1]}') for p in idx}
def D(i, j):
    return Dv[(i, j)] if i < j else -Dv[(j, i)]
lines = ['a1 a2 b3', 'a1 a4 b5', 'a1 b2 b4', 'a2 a5 b4', 'a2 b1 b5', 'a3 a4 b2', 'a3 a5 b1', 'a4 b1 b3', 'a5 b2 b3', 'a3 b4 b5']
eqs = []
for L in lines:
    (si, i), (sj, j), (sk, k) = [(n[0], int(n[1])) for n in L.split()]
    tt = {i: 1 if si == 'a' else mu, j: 1 if sj == 'a' else mu, k: 1 if sk == 'a' else mu}
    eqs.append(tt[k]*D(i, j) + tt[i]*D(j, k) + tt[j]*D(k, i))
M = sp.Matrix([[sp.diff(e, Dv[p]) for p in idx] for e in eqs])
print('generic rank', M.rank(simplify=True))
for val in [1, 2, 3, -1, sp.Rational(-5, 7), -2, sp.Rational(1, 2)]:
    print(' rank at mu=', val, M.subs(mu, val).rank())
pl = [D(i, j)*D(k, l) - D(i, k)*D(j, l) + D(i, l)*D(j, k) for i, j, k, l in combinations(range(1, 6), 4)]
for val in [3, sp.Rational(-5, 7)]:
    Ms = M.subs(mu, val)
    ns = Ms.nullspace()
    c = sp.symbols('c0:%d' % len(ns))
    vec = sum((ci*n for ci, n in zip(c, ns)), sp.zeros(10, 1))
    sub = {Dv[p]: vec[r] for r, p in enumerate(idx)}
    pls = [sp.expand(e.subs(sub)) for e in pl]
    sols = []
    # projective: dehomogenize each chart
    found = set()
    for ch in range(len(c)):
        eqs2 = [e.subs(c[ch], 1) for e in pls]
        S = sp.solve(eqs2, [x for x in c if x != c[ch]], dict=True)
        for s in S:
            full = {x: s.get(x, x) for x in c}; full[c[ch]] = 1
            v = [tidy(vec[r].subs(full)) for r in range(10)]
            # normalize
            nz = next(x for x in v if x != 0)
            key = tuple(sp.simplify(x/nz) for x in v)
            found.add(key)
    print('mu=', val, 'points:', len(found))
    for k in found:
        print('   zero D count', sum(1 for x in k if x == 0), 'free symbols', set().union(*[x.free_symbols for x in k]))
