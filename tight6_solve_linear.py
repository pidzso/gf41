"""tight6_solve_linear.py: the linear-first solver for the four classes of minimal tight designs with k = 6
that no restriction to four or five indices excludes (Theorem C, Section 4.4): eliminates the unknowns
that enter linearly over Q(mu) and over Q[mu]/(f) for every pivot factor f, then a Groebner basis in the
kernel coordinates; prints one JSON line per class with "empty": true when it has no solution over C.
Usage: python tight6_solve_linear.py k designsfile [index ...]"""
import sys, itertools, time, os, json, importlib.util
import sympy as sp
_d = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location("tightsolve6", os.path.join(_d, "tight6_solve.py")); S = importlib.util.module_from_spec(_s); _s.loader.exec_module(S)
mu, z = sp.symbols('mu z')


def solve2(m, ds, verbose=False, extras=(), cls=None):
    """extras: parallelism conditions, each ("par", p1, p2, p3, p4): segment p1p2 parallel to p3p4, or
    ("rad", p1, p2, l): p1p2 parallel to q_l; a point p = (index, sign), sign 0 = a = q, 1 = b = lam q.
    Equations (multiplied by the product of the t's): t_j t_l D_ik - t_j t_k D_il - t_i t_l D_jk + t_i t_k D_jl = 0
    and t_j D_il - t_i D_jl = 0, with t = 1 for a and mu for b; linear in D like the collinearities."""
    t0 = time.time()
    xs = {k: sp.Symbol(f'x{k}') for k in range(2, m)}; ys = {k: sp.Symbol(f'y{k}') for k in range(2, m)}
    Ps = {(k, l): sp.Symbol(f'P{k}_{l}') for k in range(2, m) for l in range(k + 1, m)}
    V = [xs[k] for k in range(2, m)] + [ys[k] for k in range(2, m)] + [Ps[kl] for kl in sorted(Ps)]

    def D(i, j):
        if i == j: return sp.Integer(0)
        if i > j: return -D(j, i)
        if (i, j) == (0, 1): return sp.Integer(1)
        if i == 0: return ys[j]
        if i == 1: return -xs[j]
        return Ps[(i, j)]

    def tt(s): return mu if s == 1 else sp.Integer(1)
    rows = []
    for L in ds:
        for (i, si), (j, sj), (k, sk) in itertools.combinations(sorted(S.decode(m, L)), 3):
            e = sp.expand(tt(si) * D(j, k) + tt(sk) * D(i, j) + tt(sj) * D(k, i))
            if e != 0:
                rows.append([sp.Poly(e, *V).coeff_monomial(v) for v in V] + [-e.subs({v: 0 for v in V})])
    if cls is not None:  # parallel classes: D_kl = 0 inside a class (linear rows); requires cls[0] != cls[1]
        assert cls[0] != cls[1]
        for k_, l_ in itertools.combinations(range(m), 2):
            if cls[k_] == cls[l_]:
                e = sp.expand(D(k_, l_))
                rows.append([sp.Poly(e, *V).coeff_monomial(v) for v in V] + [-e.subs({v: 0 for v in V})])
    for ex in extras:
        if ex[0] == "par":
            (i, si), (j, sj), (k, sk), (l, sl) = ex[1:]
            ti, tj, tk, tl = tt(si), tt(sj), tt(sk), tt(sl)
            e = sp.expand(tj * tl * D(i, k) - tj * tk * D(i, l) - ti * tl * D(j, k) + ti * tk * D(j, l))
        else:
            (i, si), (j, sj), l = ex[1:]
            e = sp.expand(tt(sj) * D(i, l) - tt(si) * D(j, l))
        if e != 0:
            rows.append([sp.Poly(e, *V).coeff_monomial(v) for v in V] + [-e.subs({v: 0 for v in V})])
    nV = len(V)

    def red(x, fmod):
        x = sp.cancel(sp.sympify(x))
        if fmod is None or x == 0: return x
        num, den = sp.fraction(x)
        r = sp.rem(sp.expand(num * sp.invert(den, fmod, mu)), fmod, mu)
        return sp.expand(r)

    def part(fmod):
        """elimination over Q(mu) (fmod None) or over the field Q[mu]/(fmod); returns (empty?, basis, delta)."""
        A = [[red(x, fmod) for x in r] for r in rows]
        piv_cols = []; delta_factors = []
        r0 = 0
        for c in range(nV):
            p = next((r for r in range(r0, len(A)) if A[r][c] != 0), None)
            if p is None: continue
            A[r0], A[p] = A[p], A[r0]
            pv = A[r0][c]
            if fmod is None:
                num, den = sp.fraction(sp.factor(pv)); delta_factors += [num, den]
            A[r0] = [red(x / pv, fmod) for x in A[r0]]
            for r in range(len(A)):
                if r != r0 and A[r][c] != 0:
                    f = A[r][c]
                    A[r] = [red(A[r][k] - f * A[r0][k], fmod) for k in range(nV + 1)]
            piv_cols.append(c); r0 += 1
        gs = []
        for r in range(r0, len(A)):
            g = A[r][nV]
            if g != 0:
                num, den = sp.fraction(sp.factor(g)); gs.append(num); delta_factors.append(den)
        free = [c for c in range(nV) if c not in piv_cols]
        cs = [sp.Symbol(f'c{n}') for n in range(len(free))]
        sol = {}
        for n, c in enumerate(free): sol[V[c]] = cs[n]
        for r, c in enumerate(piv_cols):
            sol[V[c]] = A[r][nV] - sum(A[r][free[n]] * cs[n] for n in range(len(free)))
        delta = sp.Integer(1)
        for f in delta_factors:
            for fac, e in sp.factor_list(f)[1]:
                if fac.free_symbols: delta *= fac
        delta = sp.expand(delta)
        eqs = list(gs) + ([fmod] if fmod is not None else [])
        for (k, l), P in Ps.items():
            e = sp.together(sol[P] - (sol[xs[k]] * sol[ys[l]] - sol[xs[l]] * sol[ys[k]]))
            eqs.append(sp.expand(sp.fraction(e)[0]))
        prodD = sp.Integer(1)
        for i, j in itertools.combinations(range(m), 2):
            if cls is not None and cls[i] == cls[j]: continue
            e = sp.together(D(i, j).subs(sol) if D(i, j).free_symbols else D(i, j))
            prodD *= sp.fraction(e)[0]
        sat = sp.expand(1 - z * mu * (mu - 1) * delta * prodD)
        eqs = [e for e in eqs if e != 0]
        gens = [z] + cs + [mu]
        G = sp.groebner(eqs + [sat], *gens, order='grevlex')
        return list(G.exprs) == [1], G.exprs, delta, len(piv_cols), len(free)

    generic_empty, Gb, delta, rank, nfree = part(None)
    out = dict(nfree=nfree, rank=rank, generic_empty=generic_empty, t_generic=round(time.time() - t0, 1))
    if not generic_empty:
        out['generic_basis'] = [str(g) for g in Gb]
    special = []
    for fac in sp.factor_list(delta)[1] if delta != 1 else []:
        f = fac[0]
        if sp.degree(f, mu) < 1: continue
        if sp.expand(f - mu) == 0 or sp.expand(f - mu + 1) == 0 or sp.expand(f + mu) == 0 or sp.expand(f + mu - 1) == 0: continue
        e2, G2, _, rk2, nf2 = part(f)
        special.append(dict(f=str(f), empty=e2, rank=rk2, nfree=nf2, basis=None if e2 else [str(g) for g in G2]))
    out['special'] = special
    out['empty'] = generic_empty and all(s['empty'] for s in special)
    out['t'] = round(time.time() - t0, 1)
    return out


if __name__ == "__main__":
    m = int(sys.argv[1]); cl = [[int(x) for x in ln.split()] for ln in open(sys.argv[2]) if ln.strip()]
    idxs = [int(x) for x in sys.argv[3:]] or range(len(cl))
    for i in idxs:
        r = solve2(m, cl[i])
        r.update(idx=i, design=S.desc(m, cl[i]))
        print(json.dumps(r), flush=True)
