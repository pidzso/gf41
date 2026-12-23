"""construct_first.py: the first program for the constructions of Theorem D (Section 6.2, Lemma 6.1, Table 2).
For a named rigid set with its type: a search over frames (three points sent to (0,0), (1,0), (0,1)) and one
parameter t (a point p = q + t(v - u) on a known line, or the slope of a class), every other point the
intersection of two lines through placed points with known, distinct classes; then a symbolic run in Q(t):
the unused conditions give numerators, the closing polynomial is their gcd, factored, with its real roots.
NAME is one of S7 E9 E10 S11 C11 E12 X12 X13 Y14.
Usage: python construct_first.py NAME [maxseq]"""
import importlib.util, os, sys, time, itertools
from fractions import Fraction as Fr
import sympy as sp
from sympy import QQ
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lib", os.path.join(here, "construct_lib.py")); L = importlib.util.module_from_spec(spec); spec.loader.exec_module(L)

def type_of(P):
    st = L.structure(P); n = len(P)
    cls = {}; ci = 0; lines_by_class = []
    for k, ls in st["dirs"].items():
        for S in ls:
            for i, j in itertools.combinations(sorted(S), 2): cls[(i, j)] = ci
        lines_by_class.append([sorted(S) for S in ls]); ci += 1
    rich = [sorted(S) for S in st["rich"]]
    return n, cls, rich, lines_by_class

def C(cls, i, j): return cls[(i, j)] if i < j else cls[(j, i)]

def comb_search(n, cls, rich, P):
    """yield sequences: (frame, param, steps) with one parameter"""
    def known_classes(S):
        return {C(cls, i, j) for i, j in itertools.combinations(S, 2)}
    def close(S, kc, extra_class=None):
        S = list(S); kc = set(kc); steps = []
        if extra_class is not None: kc.add(extra_class)
        changed = True
        while changed and len(S) < n:
            changed = False
            for p in range(n):
                if p in S: continue
                cons = {}
                for q in S:
                    c = C(cls, p, q)
                    if c in kc and c not in cons: cons[c] = q
                if len(cons) >= 2:
                    # prefer rich-line (join) constraints
                    def isjoin(c, q): return any(p in Lr and q in Lr and sum(1 for z in Lr if z in S) >= 2 for Lr in rich)
                    items = sorted(cons.items(), key=lambda cq: (not isjoin(*cq), cq[0]))
                    (c1, q1), (c2, q2) = items[0], items[1]
                    steps.append(("meet", p, q1, c1, q2, c2)); S.append(p)
                    kc |= {C(cls, p, q) for q in S if q != p}
                    changed = True; break
        return S, kc, steps
    for fr in itertools.combinations(range(n), 3):
        if L.det(L.sub(P[fr[1]], P[fr[0]]), L.sub(P[fr[2]], P[fr[0]])).iszero(): continue
        S0, kc0, st0 = close(fr, known_classes(fr))
        if len(S0) == n: yield (fr, None, st0); continue
        # parameter option A: point with exactly one constraint
        for p in range(n):
            if p in S0: continue
            cons = {}
            for q in S0:
                c = C(cls, p, q)
                if c in kc0 and c not in cons: cons[c] = q
            if len(cons) == 1:
                (c, q), = cons.items()
                S1 = S0 + [p]; kc1 = kc0 | {C(cls, p, z) for z in S0}
                S2, kc2, st2 = close(S1, kc1)
                if len(S2) == n: yield (fr, ("on", p, q, c), st0 + [("param_on", p, q, c)] + st2)
        # option B: slope parameter for an unknown class
        allc = set(cls.values())
        for c in sorted(allc - kc0):
            S2, kc2, st2 = close(S0, kc0, extra_class=c)
            if len(S2) == n: yield (fr, ("slope", c), st0 + [("param_slope", c)] + st2)

USED = []; PARAM = []
def symbolic(n, cls, rich, lbc, P, seq):
    del PARAM[:]
    R, t = sp.field("t", QQ)
    fr, par, steps = seq
    pts = {fr[0]: (R(0), R(0)), fr[1]: (R(1), R(0)), fr[2]: (R(0), R(1))}
    classdir = {}
    slope_class = None
    def cdir(c):
        if c == slope_class: return (R(1), t)
        for i, j in itertools.combinations(sorted(pts), 2):
            if C(cls, i, j) == c:
                USED.append((c, i, j)); return (pts[j][0] - pts[i][0], pts[j][1] - pts[i][1])
        raise KeyError(c)
    for stp in steps:
        if stp[0] == "param_on":
            _, p, q, c = stp; d = cdir(c); PARAM.append((p, q, USED[-1][1], USED[-1][2])); pts[p] = (pts[q][0] + t * d[0], pts[q][1] + t * d[1])
        elif stp[0] == "param_slope":
            slope_class = stp[1]
        else:
            _, p, q1, c1, q2, c2 = stp
            d1, d2 = cdir(c1), cdir(c2); a, b = pts[q1], pts[q2]
            D = d1[0] * d2[1] - d1[1] * d2[0]
            if D == 0: return None
            s = ((b[0] - a[0]) * d2[1] - (b[1] - a[1]) * d2[0]) / D
            pts[p] = (a[0] + s * d1[0], a[1] + s * d1[1])
    def dt(u, v): return u[0] * v[1] - u[1] * v[0]
    def sb(u, v): return (u[0] - v[0], u[1] - v[1])
    nums = []
    for Lr in rich:
        for k in Lr[2:]:
            e = dt(sb(pts[Lr[1]], pts[Lr[0]]), sb(pts[k], pts[Lr[0]]))
            if e != 0: nums.append(e.numer)
    for ls in lbc:
        d0 = sb(pts[ls[0][1]], pts[ls[0][0]])
        for S in ls[1:]:
            e = dt(d0, sb(pts[S[1]], pts[S[0]]))
            if e != 0: nums.append(e.numer)
    if slope_class is not None:
        ls = lbc[slope_class]
        for S in ls:
            e = dt((R(1), t), sb(pts[S[1]], pts[S[0]]))
            if e != 0: nums.append(e.numer)
    if not nums: return pts, None, 0
    g = nums[0]
    for e in nums[1:]: g = g.gcd(e)
    return pts, g, len(nums)

def tofr(c): return Fr(int(c.numerator), int(c.denominator))

def test_factor(pts, f, P, n, cls, rich):
    """exact test in Q[x]/(f) of the configuration given by rational functions pts."""
    fl = sp.Poly(f, sp.Symbol("t")); lc = fl.LC(); co = [tofr(c / lc) for c in reversed(fl.all_coeffs())]
    K = L.NF(co, "Q[x]/(f)")
    x = K.gen() if K.d > 1 else K(-co[0])
    def ev(pe):
        r = K(0)
        dd = pe.degree() if pe != 0 else 0
        cs = dict(pe.terms())
        for k in range(dd, -1, -1):
            r = r * x + K(tofr(cs.get((k,), 0)))
        return r
    Q = []
    for i in range(n):
        xy = []
        for comp in pts[i]:
            den = ev(comp.denom)
            if den.iszero(): return "pole"
            xy.append(ev(comp.numer) / den)
        Q.append(tuple(xy))
    if len(set(Q)) < n: return "coincident points"
    n2, cls2, rich2, _ = type_of(Q)
    st = L.structure(Q)
    same = (cls2 == cls) or None
    sametype = sorted(map(tuple, rich2)) == sorted(map(tuple, rich)) and len(set(cls2.values())) == len(set(cls.values()))
    res = f"property={st['ok']} dirs={len(st['dirs'])} rich={sorted(len(S) for S in st['rich'])} same_type={sametype}"
    if K.d == P[0][0].K.d and K.d <= 3:
        # affine equivalence with P: compare numerically first (float embedding not known for K) -> skip; report degree match
        res += " (same degree as P's field)"
    return res

def describe(seq, cls, rich, lbc):
    fr, par, steps = seq
    def cname(c):
        ls = lbc[c]; big = [S for S in ls if len(S) >= 3]
        return f"dir{c}[{'/'.join(''.join(chr(97 + z) for z in S) for S in ls)}]"
    out = [f"frame {chr(97+fr[0])}=(0,0) {chr(97+fr[1])}=(1,0) {chr(97+fr[2])}=(0,1)"]
    for s in steps:
        if s[0] == "param_on": out.append(f"{chr(97+s[1])} = {chr(97+s[2])} + t*{cname(s[3])}  [parameter]")
        elif s[0] == "param_slope": out.append(f"slope of {cname(s[1])} = t  [parameter]")
        else:
            _, p, q1, c1, q2, c2 = s
            out.append(f"{chr(97+p)} = (line {chr(97+q1)}+{cname(c1)}) meet (line {chr(97+q2)}+{cname(c2)})")
    return out

if __name__ == "__main__":
    name = sys.argv[1]; maxseq = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    t0 = time.time()
    P = L.examples()[name]
    n, cls, rich, lbc = type_of(P)
    print(f"{name}: n={n} classes={len(lbc)} rich lines={len(rich)} (points labelled a,b,c,...)")
    for c, ls in enumerate(lbc): print(f"  dir{c}: " + " / ".join(''.join(chr(97 + z) for z in S) for S in ls))
    seqs = []
    for s in comb_search(n, cls, rich, P):
        seqs.append(s)
        if len(seqs) >= 4000: break
    print("one-parameter sequences found (capped 4000):", len(seqs), " zero-parameter:", sum(1 for s in seqs if s[1] is None))
    # prefer param_on sequences with rich-line meets; evaluate up to maxseq distinct ones
    best = None; tried = 0
    import random; random.seed(1)
    order = sorted(range(len(seqs)), key=lambda i: (seqs[i][1] is None or seqs[i][1][0] != "on", i))
    pick = order[:maxseq // 2] + random.sample(order, min(len(order), maxseq - maxseq // 2))
    seen = set()
    for i in pick:
        if i in seen: continue
        seen.add(i)
        r = symbolic(n, cls, rich, lbc, P, seqs[i]); tried += 1
        if r is None or r[1] is None: continue
        pts, g, nn = r
        deg = g.degree()
        if best is None or deg < best[0]: best = (deg, i, pts, g, nn)
    print(f"symbolic runs: {tried}; best closing gcd degree {best[0]} (sequence {best[1]}, {best[4]} closing equations)")
    deg, i, pts, g, nn = best
    symbolic(n, cls, rich, lbc, P, seqs[i])
    for line in describe(seqs[i], cls, rich, lbc): print("   ", line)
    if PARAM:
        p, q, u, v = PARAM[0]
        print(f"    parameter meaning: {chr(97+p)} - {chr(97+q)} = t*({chr(97+v)} - {chr(97+u)})")
    T = sp.Symbol("t")
    ge = sp.Poly(g.as_expr() if hasattr(g, "as_expr") else sp.sympify(str(g)), T) if False else sp.Poly(sp.sympify(str(g).replace("^", "**")), T)
    print("closing polynomial (gcd of the remaining conditions):", sp.factor(ge.as_expr()))
    for f, mult in sp.factor_list(ge.as_expr())[1]:
        fp = sp.Poly(f, T)
        rr = sp.real_roots(fp)
        print(f"  factor {f}  (degree {fp.degree()}, multiplicity {mult}, disc {sp.discriminant(fp) if fp.degree() > 1 else '-'}), real roots: {[sp.N(z, 12) for z in rr]}")
        print("     exact test:", test_factor(pts, f, P, n, cls, rich))
    # sanity: the actual example must satisfy one factor; check the frame point images numerically
    print(f"time {time.time() - t0:.1f}s")
