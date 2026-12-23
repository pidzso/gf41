"""tight6_solve.py: exact decision of a design (signed lines encoded as bit masks) by a Groebner basis in the
chart q_1 = (1,0), q_2 = (0,1) with the non-degeneracy condition imposed by an extra variable; library of
tight6_solve_linear.py (Theorem C, k = 6)."""
import sys, json, itertools, time, os, multiprocessing as mp


def decode(m, mask):
    return [(p % m, p // m) for p in range(2 * m) if mask >> p & 1]


def desc(m, ds):
    return ' '.join(''.join('ab'[s] + str(i) for i, s in sorted(decode(m, L))) for L in ds)


def solve(m, ds, want_lex=True, cls=None, extra=()):
    """cls: optional class id per index (q's of one class parallel). Then D_kl = 0 is imposed for same-class pairs
    and only cross-class D_ij are saturated (coincidences inside a class are not saturated: an EMPTY verdict is
    still a proof, a non-empty one must be checked). Requires cls[0] != cls[1]."""
    import sympy as sp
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
    for L in ds:
        for (i, si), (j, sj), (k, sk) in itertools.combinations(sorted(decode(m, L)), 3):
            e = sp.expand(tt(si) * D(j, k) + tt(sk) * D(i, j) + tt(sj) * D(k, i))
            if e != 0: eqs.append(e)
    eqs += [sp.expand(e) for e in extra]
    prodD = sp.Integer(1)
    for i, j in itertools.combinations(range(m), 2):
        if cls is not None and cls[i] == cls[j]:
            assert (i, j) != (0, 1)
            eqs.append(D(i, j))
        else:
            prodD *= D(i, j)
    sat = sp.expand(1 - z * mu * (mu - 1) * prodD)
    gens = [z] + xs[2:] + ys[2:] + [mu]
    G = sp.groebner(eqs + [sat], *gens, order='grevlex')
    if list(G.exprs) == [1]:
        return dict(empty=True)
    lms = [sp.Poly(g, *gens).monoms(order='grevlex')[0] for g in G.exprs]
    dim = 0
    for r in range(len(gens), 0, -1):
        for S in itertools.combinations(range(len(gens)), r):
            if all(any(lm[v] > 0 for v in range(len(gens)) if v not in S) for lm in lms):
                dim = r; break
        if dim: break
    res = dict(empty=False, dim=dim, grevlex=[str(g) for g in G.exprs])
    if want_lex:
        Gl = sp.groebner(G.exprs, *gens, order='lex')
        res['mupolys'] = [str(sp.factor(g)) for g in Gl.exprs if g.free_symbols <= {mu}]
        res['lex'] = [str(g) for g in Gl.exprs]
    return res


def worker(args):
    m, idx, ds, cls = args
    t0 = time.time()
    r = solve(m, ds, cls=cls)
    r.update(idx=idx, design=desc(m, ds), t=round(time.time() - t0, 2))
    return r


def selftest():
    # S7 design (m=3) must be nonempty at mu=-2; F design (m=5) nonempty dim 1; F + a0a1a2 empty
    def enc(m, s):
        mask = 0
        for k in range(0, len(s), 2):
            mask |= 1 << (int(s[k + 1]) + m * (s[k] == 'b'))
        return mask
    r = solve(3, [enc(3, x) for x in ["a0a1b2", "a1a2b0", "a2a0b1"]]); print("selftest S7:", r['empty'], r.get('mupolys'))
    F = ["a0a1b4", "a0a2b3", "a0b1b2", "b0a1b3", "a1b2a3", "b0a2b4", "b0a3a4", "b1a2a4", "b1a3b4", "b2b3a4"]
    r = solve(5, [enc(5, x) for x in F]); print("selftest F:", r['empty'], r.get('dim'), r.get('mupolys'))
    r = solve(5, [enc(5, x) for x in F + ["a0a1a2"]]); print("selftest F+a0a1a2 (must be EMPTY):", r['empty'])

