"""second_multiparameter.py: the second computation at n = 11 (Section 9.1, Theorem A): exact decision over
Q(t0, t1, ...) of the types that realize_second lists as M (two or more parameters in every frame).
A type is rejected only when two class directions, or the direction of a pair and that of another class,
are identically parallel, when an equation is a product of factors of non-degeneracy polynomials, or when
a Groebner basis of the equations with these factors removed is {1}.  Reads types/second-11.txt.
Usage: python second_multiparameter.py indexfile out.txt [timeout_s]"""
import sys, time, importlib.util, multiprocessing as mpc
from itertools import combinations

def work(line):
    import importlib.util
    spec = importlib.util.spec_from_file_location("r", "exact_realizer.py"); r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
    from sympy import groebner, factor_list, Poly, real_roots, sympify
    n, H, C, m = r.parse(line)
    best = None
    for L in H:
        Lp = r.pts(L, n)
        for a, b in [(Lp[0], Lp[1]), (Lp[1], Lp[0])]:
            for c in range(n):
                if c in Lp:
                    continue
                res = r.build(n, H, C, a, b, c)
                if res is None:
                    return ("no", "forced coincidence of two class directions (identically, over Q)")
                if best is None or res[3] < best[3]:
                    best = res
    P, D, cls, np_ = best
    gens = r.SYMS[:np_]
    nond = []
    for k, l in combinations(range(len(C)), 2):
        f = r.cross(D[k], D[l])
        if f == 0:
            return ("no", "two classes identically parallel")
        nond += [f.numer, f.denom]
    eqs = []
    for (i, j), k in cls.items():
        if i > j:
            continue
        v = (P[j][0] - P[i][0], P[j][1] - P[i][1])
        e = r.cross(v, D[k])
        if e != 0:
            eqs.append(e.numer); nond.append(e.denom)
        l = 0 if k != 0 else 1
        f = r.cross(v, D[l])
        if f == 0:
            return ("no", "pair identically parallel to another class")
        nond += [f.numer, f.denom]
    for x, y in P.values():
        nond += [x.denom, y.denom]
    if np_ == 0:
        return ("no", "rigid, equation nonzero") if eqs else ("yes0", "rigid")
    facs = set()
    for f in nond:
        fe = f.as_expr()
        if fe.is_number:
            continue
        for g, _ in factor_list(fe, *gens)[1]:
            facs.add(Poly(g, *gens, domain="QQ").monic().as_expr())
    red = []
    for e in eqs:
        cof = 1
        for g, mult in factor_list(e.as_expr(), *gens)[1]:
            if Poly(g, *gens, domain="QQ").monic().as_expr() not in facs:
                cof *= g ** mult
        if cof == 1:
            return ("no", "an equation is a product of non-degeneracy factors")
        red.append(cof)
    G = groebner(red, *gens, order="lex")
    if G.exprs == [1]:
        return ("no", "GB=1 after removing non-degeneracy factors")
    if not G.is_zero_dimensional:
        return ("posdim", "params %d GB %s" % (np_, [str(g) for g in G.exprs]))
    last = gens[-1]
    uni = [g for g in G.exprs if g.free_symbols <= {last}]
    out = []
    for f, _ in factor_list(uni[0], last)[1]:
        G2 = groebner(list(G.exprs) + [f], *gens, order="lex")
        if G2.exprs == [1]:
            continue
        degen = any(G2.reduce(g)[1] == 0 for g in facs)
        nreal = len(real_roots(Poly(f, last, domain="QQ")))
        out.append((str(f), "degenerate" if degen else "nondegenerate", "real roots %d" % nreal, [str(g) for g in G2.exprs]))
    good = [o for o in out if o[1] == "nondegenerate" and o[2] != "real roots 0"]
    return ("yes" if good else "no", out)

if __name__ == "__main__":
    want = {}
    for l in open(sys.argv[1]):
        f = l.split()
        if f and f[0].isdigit():
            want[int(f[0])] = f[1] if len(f) > 1 else ""
    tmo = float(sys.argv[3]) if len(sys.argv) > 3 else 120
    lines = {}
    with open("types/second-11.txt") as fh:
        for i, l in enumerate(fh):
            if i in want:
                lines[i] = l
    out = open(sys.argv[2], "a")
    with mpc.Pool(2) as pool:
        jobs = {i: pool.apply_async(work, (lines[i],)) for i in sorted(want)}
        for i in sorted(want):
            t0 = time.time()
            try:
                res = jobs[i].get(timeout=tmo)
            except mpc.TimeoutError:
                res = ("timeout", "")
            except Exception as e:
                res = ("error", repr(e))
            out.write("%d %s %s | %s\n" % (i, want[i], res[0], str(res[1])[:3000]))
            out.flush()
