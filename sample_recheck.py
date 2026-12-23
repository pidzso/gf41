"""sample_recheck.py: exact re-decision over Q, with sympy, of a seeded uniform random sample of the types at
n = 11 that the realizers reject (Section 9.1, "In addition, 20000 types drawn at random ..."); the pool
is every type of types/second-11.txt except the 68 listed in types/sample_excluded.txt.
Usage: python sample_recheck.py seed size nproc out.txt time_limit_s   (time_limit_s caps the whole run; an existing out.txt is continued)"""
import sys, time, random, importlib.util, multiprocessing as mpc
from itertools import combinations

def plan(n, C, a, b, c):
    lines_of = []
    for g in C:
        lines_of.append([[i for i in range(n) if m >> i & 1] for m in g])
    N = len(C)
    have = {a, b, c}; hasD = set(); np_ = 0
    while True:
        ch = True
        while ch:
            ch = False
            for k in range(N):
                if k not in hasD and any(sum(p in have for p in L) >= 2 for L in lines_of[k]):
                    hasD.add(k); ch = True
            for q in range(n):
                if q in have:
                    continue
                cons = 0
                for k in range(N):
                    if k in hasD:
                        for L in lines_of[k]:
                            if q in L and any(p in have for p in L):
                                cons += 1
                if cons >= 2:
                    have.add(q); ch = True
        if len(have) == n:
            return np_
        done = False
        for q in range(n):
            if q in have or done:
                continue
            for k in range(N):
                if k in hasD and any(q in L and any(p in have for p in L) for L in lines_of[k]):
                    have.add(q); np_ += 1; done = True; break
        if done:
            continue
        for k in range(N):
            if k not in hasD and any(p in have for L in lines_of[k] for p in L):
                hasD.add(k); np_ += 1; done = True; break
        if done:
            continue
        have.add(min(set(range(n)) - have)); np_ += 2

def work(line):
    spec = importlib.util.spec_from_file_location("r", "exact_realizer.py"); r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
    from sympy import groebner, factor_list, Poly
    try:
        n, H, C, m = r.parse(line)
        best = None
        for L in H:
            Lp = r.pts(L, n)
            for a, b in [(Lp[0], Lp[1]), (Lp[1], Lp[0])]:
                for c in range(n):
                    if c not in Lp:
                        k = plan(n, C, a, b, c)
                        if best is None or k < best[0]:
                            best = (k, a, b, c)
        k, a, b, c = best
        res = r.build(n, H, C, a, b, c)
        if res is None:
            return "no:forced-coincidence"
        P, D, cls, np_ = res
        gens = r.SYMS[:np_]
        nond = []
        for k1, l1 in combinations(range(len(C)), 2):
            f = r.cross(D[k1], D[l1])
            if f == 0:
                return "no:classes-parallel"
            nond += [f.numer, f.denom]
        eqs = []
        for (i, j), kk in cls.items():
            v = (P[j][0] - P[i][0], P[j][1] - P[i][1])
            e = r.cross(v, D[kk])
            if e != 0:
                eqs.append(e.numer); nond.append(e.denom)
            l = 0 if kk != 0 else 1
            f = r.cross(v, D[l])
            if f == 0:
                return "no:pair-parallel-other-class"
            nond += [f.numer, f.denom]
        for x, y in P.values():
            nond += [x.denom, y.denom]
        if np_ == 0:
            return "no:rigid-eq-nonzero" if eqs else "YES:rigid"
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
                return "no:eq-is-nondeg-product"
            red.append(cof)
        G = groebner(red, *gens, order="grevlex")
        if G.exprs == [1]:
            return "no:GB1"
        return "OPEN:np=%d GB=%s" % (np_, [str(g) for g in G.exprs][:4])
    except Exception as e:
        return "ERR:" + repr(e)[:200]

if __name__ == "__main__":
    seed, size, nproc, outfn, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], float(sys.argv[5])
    # the 68 types listed in types/sample_excluded.txt are excluded
    excl = set(int(l.split()[0]) for l in open("types/sample_excluded.txt"))
    total = 2171104
    rng = random.Random(seed)
    pool_idx = [i for i in range(total) if i not in excl]
    sample = sorted(rng.sample(pool_idx, size))
    want = set(sample)
    lines = {}
    with open("types/second-11.txt") as fh:
        for i, l in enumerate(fh):
            if i in want:
                lines[i] = l
    t0 = time.time()
    done = set()
    try:
        for l in open(outfn):
            done.add(int(l.split()[0]))
    except FileNotFoundError:
        pass
    todo = [i for i in sample if i not in done]
    out = open(outfn, "a")
    with mpc.Pool(nproc) as pool:
        for i, res in zip(todo, pool.imap(work, [lines[i] for i in todo], chunksize=4)):
            out.write("%d %s\n" % (i, res)); out.flush()
            if time.time() - t0 > tl:
                pool.terminate()
                break
