"""exact_realizer.py: exact realization test of combinatorial types (Section 9.1, Theorem A).
Used (1) on the types of rich_systems (n <= 8, the third enumeration: 6 types at n = 7, of which only
S_7 is realizable, and 79 at n = 8, none realizable), and (2) on the types of enum_second_small at
n = 10 (the second exact realizer: all 2423 types decided, exactly one realizable).  It is also the
construction library of second_multiparameter.py, second_identify.py and sample_recheck.py.
A type is a line in the format "n|lines|classes|flag"; a frame of three points is placed at (0,0), (1,0),
(0,1), the other points by construction over Q(t0, t1, ...), and the remaining conditions are decided by
Groebner bases and the irreducible factors of their numerators.  Verdicts: no, yes1 (realizable with
one parameter, factors printed), maybe.
Usage: python exact_realizer.py typesfile [maxtypes [start]]"""
import sys, re, time
from itertools import combinations
from sympy import QQ, groebner, symbols, factor_list, Poly, real_roots, nroots
from sympy.polys.fields import field
from sympy.polys.rings import ring

NP = 24
K, *T = field(",".join("t%d" % i for i in range(NP)), QQ)
SYMS = symbols(",".join("t%d" % i for i in range(NP)))
Z = symbols("z_rab")

def parse(line):
    n, H, C, m = line.strip().split("|")
    n = int(n)
    H = [int(x) for x in re.findall(r"\d+", H)]
    C = [[int(x) for x in re.findall(r"\d+", g)] for g in re.findall(r"\[([\d ]*)\]", C[1:-1])]
    return n, H, C, m == "true"

def pts(mask, n):
    return [i for i in range(n) if mask >> i & 1]

def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]

def build(n, H, C, a, b, c):
    """construct coordinates in field K; returns (P, D, nparams)."""
    cls = {}  # pair -> class
    lines_of = []  # per class: list of point-lists
    for k, g in enumerate(C):
        lines_of.append([pts(m, n) for m in g])
        for m in g:
            for i, j in combinations(pts(m, n), 2):
                cls[(i, j)] = k
    P = {a: (K(0), K(0)), b: (K(1), K(0)), c: (K(0), K(1))}
    D = {}
    kac = cls[tuple(sorted((a, c)))]
    np_ = 0
    while True:
        # directions from known pairs
        changed = True
        while changed:
            changed = False
            for (i, j), k in cls.items():
                if k not in D and i in P and j in P:
                    D[k] = (P[j][0] - P[i][0], P[j][1] - P[i][1]); changed = True
            for q in range(n):
                if q in P:
                    continue
                cons = []
                for k, Ls in enumerate(lines_of):
                    if k not in D:
                        continue
                    for L in Ls:
                        if q in L:
                            kn = [p for p in L if p in P]
                            if kn:
                                cons.append((P[kn[0]], D[k]))
                if len(cons) >= 2:
                    (p1, d1), (p2, d2) = cons[0], cons[1]
                    det = cross(d1, d2)
                    if det == 0:
                        return None  # forced parallel directions coincide: degenerate
                    s = cross((p2[0] - p1[0], p2[1] - p1[1]), d2) / det
                    P[q] = (p1[0] + s * d1[0], p1[1] + s * d1[1]); changed = True
        if len(P) == n:
            break
        # one-constraint point -> parameter along line
        done = False
        for q in range(n):
            if q in P:
                continue
            for k, Ls in enumerate(lines_of):
                if k in D:
                    for L in Ls:
                        if q in L:
                            kn = [p for p in L if p in P]
                            if kn:
                                t = T[np_]; np_ += 1
                                p1, d1 = P[kn[0]], D[k]
                                P[q] = (p1[0] + t * d1[0], p1[1] + t * d1[1]); done = True
                                break
                    if done: break
            if done: break
        if done:
            continue
        # unknown direction of a class touching a known point -> slope parameter
        for k, Ls in enumerate(lines_of):
            if k in D:
                continue
            if any(p in P for L in Ls for p in L):
                t = T[np_]; np_ += 1
                D[k] = (K(1), t) if k != kac else (K(0), K(1))
                done = True
                break
        if done:
            continue
        q = min(set(range(n)) - set(P))
        P[q] = (T[np_], T[np_ + 1]); np_ += 2
    for k in range(len(C)):
        if k not in D:
            t = T[np_]; np_ += 1
            D[k] = (K(1), t)
    return P, D, cls, np_

def decide(n, H, C):
    """returns ('no', reason) or ('yes'/'maybe', info)"""
    best = None
    pairs_sorted = None
    # choose frame giving fewest parameters
    for L in H:
        Lp = pts(L, n)
        for a, b in [(Lp[0], Lp[1])]:
            for c in range(n):
                if c in Lp:
                    continue
                r = build(n, H, C, a, b, c)
                if r is None:
                    return ("no", "forced coincidence of directions in construction")
                if best is None or r[3] < best[3]:
                    best = r
            if best[3] <= 1:
                break
        if best is not None and best[3] <= 1:
            break
    P, D, cls, np_ = best
    eqs, nondeg = [], []
    def num_den(e):
        return e.numer, e.denom
    for (i, j), k in cls.items():
        v = (P[j][0] - P[i][0], P[j][1] - P[i][1])
        e = cross(v, D[k])
        if e != 0:
            nu, de = num_den(e)
            eqs.append(nu); nondeg.append(de)
        # nondegeneracy: pair not parallel to direction of some other class
        l = 0 if k != 0 else 1
        f = cross(v, D[l])
        if f == 0:
            return ("no", "pair forced parallel to another class")
        nu, de = num_den(f)
        nondeg += [nu, de]
    for k, l in combinations(range(len(C)), 2):
        f = cross(D[k], D[l])
        if f == 0:
            return ("no", "two classes forced same direction")
        nu, de = num_den(f)
        nondeg += [nu, de]
    for x, y in P.values():
        nondeg += [x.denom, y.denom]
    gens = SYMS[:np_]
    if np_ == 0:
        if eqs:
            return ("no", "rigid, equation fails")
        return ("yes", (P, D, []))
    ex = [e.as_expr() for e in eqs]
    # irreducible factors of nondeg
    facs = set()
    for f in nondeg:
        fe = f.as_expr()
        if fe.is_number:
            continue
        for g, _ in factor_list(fe)[1]:
            facs.add(g)
    if np_ == 1 and ex:
        from sympy import gcd, Poly, real_roots
        g = Poly(ex[0], gens[0])
        for e in ex[1:]:
            g = g.gcd(Poly(e, gens[0]))
        if g.degree() <= 0:
            return ("no", "univariate gcd constant")
        facpolys = [Poly(f, gens[0]).monic() for f in facs]
        good = []
        for f, _ in g.factor_list()[1]:
            fm = f.monic()
            if any(fm == h for h in facpolys):
                continue
            if len(real_roots(fm)) > 0:
                good.append(fm.as_expr())
        if not good:
            return ("no", "univariate: only degenerate or non-real roots")
        return ("yes1", (P, D, good))
    if ex:
        G = groebner(ex, *gens, order="grevlex")
        if G.exprs == [1]:
            return ("no", "GB=1")
    prod = 1
    for g in facs:
        prod *= g
    G2 = groebner(ex + [Z * prod - 1], *gens, Z, order="grevlex")
    if G2.exprs == [1]:
        return ("no", "GB=1 after saturation")
    return ("maybe", (P, D, ex, gens, facs, G2))

if __name__ == "__main__":
    fn = sys.argv[1]
    lines = open(fn).read().splitlines()
    mx = int(sys.argv[2]) if len(sys.argv) > 2 else len(lines)
    stats = {}
    t0 = time.time()
    st = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    for idx, line in enumerate(lines[st:mx], start=st):
        n, H, C, m = parse(line)
        res = decide(n, H, C)
        stats[res[0]] = stats.get(res[0], 0) + 1
        if res[0] != "no":
            print("TYPE", idx, res[0], "H=", [pts(L, n) for L in H], "N=", len(C), "melchior", m)
            if res[0] == "yes1":
                print("   factors", res[1][2])
            elif res[0] == "maybe":
                P, D, ex, gens, facs, G2 = res[1]
                print("   params", gens, " eqs GB(rab):", G2.exprs[:6])
            else:
                print("   P=", res[1][0])
        sys.stdout.flush()
    print("stats", stats, "time %.1f" % (time.time() - t0))
