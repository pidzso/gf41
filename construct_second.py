"""construct_second.py: the second program for the constructions of Theorem D (Section 6.2, Lemma 6.1): for each
named set a one-parameter ruler-and-parallels construction from its type, the closing polynomial as the gcd
of the numerators of all conditions of the type, exact in Q(t) with sympy (the type is read off at 60
digits, everything after that is exact); then an exact check in Q[t]/(f) at every root of each factor f that
the constructed configuration realizes the type (same parallel classes, distinct classes not parallel, no
coincidences, denominators nonzero).  Prints, among others, 3t^2-6t+2 for X12 and (t^3+2t^2+3t+1)(t-1) for C11.
Usage: python construct_second.py NAME [NAME ...]"""
import sys, os, itertools, time, importlib.util
import mpmath as mp
import sympy as sp
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("cyclotomiclib", os.path.join(here, "cyclotomic_lib.py")); L = importlib.util.module_from_spec(spec); spec.loader.exec_module(L)
L.low_priority()
mp.mp.dps = 60
Fr = sp.Rational

def ex_points():
    r2, r5, r3 = mp.sqrt(2), mp.sqrt(5), mp.sqrt(3)
    E = {}
    E['S7'] = [(0, 0), (1, 0), (0, 1), (Fr(1, 2), 0), (0, Fr(1, 2)), (Fr(1, 2), Fr(1, 2)), (Fr(1, 3), Fr(1, 3))]
    E['E10'] = [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (r2 / 2, 1), (1, 1 + r2), (-1 - r2, -1 - r2), (r2 - 1, 1 - r2), (3 - 2 * r2, r2 - 1)]
    q2 = lambda a, b: mp.mpf(sp.Rational(a)) + mp.mpf(sp.Rational(b)) * r2 if True else None
    def Q2(a, b): return mp.mpf(sp.Rational(a).p) / sp.Rational(a).q + mp.mpf(sp.Rational(b).p) / sp.Rational(b).q * r2
    Y = [(("1", "0"), ("0", "0")), (("-1", "0"), ("0", "1")), (("-1", "0"), ("0", "0")), (("1", "-1"), ("1", "0")),
         (("1", "-1"), ("2", "-1")), (("0", "-1/2"), ("0", "1/2")), (("-1", "0"), ("1", "0")), (("0", "-1/2"), ("1", "0")),
         (("-1", "1/2"), ("0", "1/2")), (("-3/7", "-1/7"), ("2/7", "3/7")), (("-1/7", "-2/7"), ("4/7", "1/7")),
         (("1", "-1"), ("-2", "2")), (("-5", "3"), ("-2", "2")), (("-1/2", "0"), ("0", "1/2"))]
    E['Y14'] = [(Q2(*a), Q2(*b)) for a, b in Y]
    def Q5(a, b): a, b = sp.Rational(a), sp.Rational(b); return mp.mpf(a.p) / a.q + mp.mpf(b.p) / b.q * r5
    sc = [((1, 0), (0, 0)), ((0, 0), (1, 0)), (("-3/2", "1/2"), (0, 0)), ((0, 0), ("-3/2", "1/2")), (("3/2", "-1/2"), (2, -1)), ((-2, 1), (-2, 1)), ((2, -1), ("3/2", "-1/2")), ((0, 0), (0, 0)), (("-3/4", "1/4"), ("-3/4", "1/4")), (("-7/2", "3/2"), ("-11/2", "5/2")), (("7/4", "-3/4"), ("7/4", "-3/4")), (("-11/2", "5/2"), ("-7/2", "3/2"))]
    E['E12'] = [(Q5(*a), Q5(*b)) for a, b in sc]
    # pentagon family (numeric)
    V = [(mp.cos(2 * mp.pi * j / 5), mp.sin(2 * mp.pi * j / 5)) for j in range(5)]
    def meet(p1, p2, p3, p4):
        d1 = (p2[0] - p1[0], p2[1] - p1[1]); d2 = (p4[0] - p3[0], p4[1] - p3[1])
        den = d1[0] * d2[1] - d1[1] * d2[0]
        t = ((p3[0] - p1[0]) * d2[1] - (p3[1] - p1[1]) * d2[0]) / den
        return (p1[0] + t * d1[0], p1[1] + t * d1[1])
    inner = [meet(V[j], V[(j + 2) % 5], V[(j + 1) % 5], V[(j + 4) % 5]) for j in range(5)]
    E['S11'] = V + inner + [(0, 0)]
    part = [p for p in inner if abs(p[0] * V[0][1] - p[1] * V[0][0]) < mp.mpf(10) ** -40]
    E['E9'] = [p for p in E['S11'] if p is not V[0] and p is not part[0]]
    # X13 (barycentric on 0,(1,0),(0,1))
    s = 1 / r3
    trip = set()
    for t in [(1 - 2 * s, s, s), (2 * s - 1, 1 - s, 1 - s), ((1 - s) / 2, (1 - s) / 2, s), (1, 0, 0), (mp.mpf(1) / 3, mp.mpf(1) / 3, mp.mpf(1) / 3)]:
        for pm in itertools.permutations(t): trip.add(tuple(mp.nstr(v, 50) for v in pm))
    X13 = [(mp.mpf(b[1]), mp.mpf(b[2])) for b in trip]
    E['X13'] = X13
    E['X12'] = [p for p in X13 if abs(p[0] - mp.mpf(1) / 3) + abs(p[1] - mp.mpf(1) / 3) > 1e-30]
    # C11: a real root of a^3 + 2a^2 + 3a + 1
    a = mp.findroot(lambda z: z ** 3 + 2 * z ** 2 + 3 * z + 1, -0.43)
    q = a * a + 2 * a + 2; r = 2 * a * a + 3 * a + 4
    E['C11'] = [(0, 0), (1, 0), (0, 1), (a, 0), (0, a), (-1, -q), (-q, -1), (q + 1, r), (r, q + 1), (-a, 1 + a), (1 + a, -a)]
    return {k: [(mp.mpf(sp.Rational(x)) if not isinstance(x, mp.mpf) else x, mp.mpf(sp.Rational(y)) if not isinstance(y, mp.mpf) else y) for x, y in v] for k, v in E.items()}

TOL = mp.mpf(10) ** -35
def ncross(u, v): return u[0] * v[1] - u[1] * v[0]
def nsub(a, b): return (a[0] - b[0], a[1] - b[1])

def numtype(P):
    n = len(P)
    cls = {}   # pair -> class id
    reps = []  # representative vector per class
    for i, j in itertools.combinations(range(n), 2):
        v = nsub(P[j], P[i])
        for c, w in enumerate(reps):
            if abs(ncross(v, w)) < TOL * (1 + abs(v[0]) + abs(v[1])) * (1 + abs(w[0]) + abs(w[1])):
                cls[(i, j)] = c; break
        else:
            cls[(i, j)] = len(reps); reps.append(v)
    return cls, len(reps)

def C(cls, i, j): return cls[(min(i, j), max(i, j))]

def plan(P, cls, maxtry=None):
    n = len(P)
    def closure(S, steps):
        S = list(S); changed = True
        while changed:
            changed = False
            known = {C(cls, a, b) for a, b in itertools.combinations(S, 2)}
            for p in range(n):
                if p in S: continue
                opts = [(q1, q2) for q1, q2 in itertools.combinations(S, 2) if C(cls, p, q1) in known and C(cls, p, q2) in known and C(cls, p, q1) != C(cls, p, q2)]
                if opts:
                    steps.append(('meet', p, opts[0])); S.append(p); changed = True
                    known = {C(cls, a, b) for a, b in itertools.combinations(S, 2)}
        return S
    for fr in itertools.permutations(range(n), 3):
        if abs(ncross(nsub(P[fr[1]], P[fr[0]]), nsub(P[fr[2]], P[fr[0]]))) < TOL: continue
        steps = []
        S = closure(fr, steps)
        if len(S) == n: return fr, None, steps
        known = {C(cls, a, b) for a, b in itertools.combinations(S, 2)}
        for p in range(n):
            if p in S: continue
            for q in S:
                if C(cls, p, q) in known:
                    st2 = list(steps)
                    S2 = closure(S + [p], st2)
                    if len(S2) == n:
                        return fr, (p, q, S), st2
    return None

def construct(name, P):
    t0 = time.time()
    n = len(P); cls, nc = numtype(P)
    pl = plan(P, cls)
    if pl is None:
        print(name, 'no one-parameter plan'); return
    fr, par, steps = pl
    t = sp.symbols('t')
    X = {fr[0]: (sp.Integer(0), sp.Integer(0)), fr[1]: (sp.Integer(1), sp.Integer(0)), fr[2]: (sp.Integer(0), sp.Integer(1))}
    def rep_vec(c):
        for (a, b), cc in cls.items():
            if cc == c and a in X and b in X:
                return (X[b][0] - X[a][0], X[b][1] - X[a][1])
        raise KeyError
    # numeric affine map of P onto frame, to read t of the example
    A0, A1, A2 = P[fr[0]], P[fr[1]], P[fr[2]]
    u, w = nsub(A1, A0), nsub(A2, A0); den = ncross(u, w)
    toF = lambda Z: (ncross(nsub(Z, A0), w) / den, ncross(u, nsub(Z, A0)) / den)
    PF = [toF(Z) for Z in P]
    tval = None
    # replay: meets before the parameter step are those whose points are in S (closure of the frame)
    order = steps
    if par is not None:
        p, q, Sbefore = par
        pre = [s for s in steps if s[1] in Sbefore]
        post = [s for s in steps if s[1] not in Sbefore]
    else:
        pre, post = steps, []
    def do_meet(s):
        _, p_, (q1, q2) = s
        d1 = rep_vec(C(cls, p_, q1)); d2 = rep_vec(C(cls, p_, q2))
        a, b = X[q1], X[q2]
        dd = sp.cancel(d1[0] * d2[1] - d1[1] * d2[0])
        lam = sp.cancel(((b[0] - a[0]) * d2[1] - (b[1] - a[1]) * d2[0]) / dd)
        X[p_] = (sp.cancel(a[0] + lam * d1[0]), sp.cancel(a[1] + lam * d1[1]))
    for s in pre: do_meet(s)
    if par is not None:
        p, q, _ = par
        dv = rep_vec(C(cls, p, q))
        X[p] = (sp.cancel(X[q][0] + t * dv[0]), sp.cancel(X[q][1] + t * dv[1]))
        # example's t: PF[p] - PF[q] = t * dv (dv numeric at frame coords: dv contains no t here)
        dvn = (mp.mpf(sp.N(dv[0], 70)) if dv[0] != 0 else 0, mp.mpf(sp.N(dv[1], 70)) if dv[1] != 0 else 0)
        k = 0 if abs(dvn[0]) > abs(dvn[1]) else 1
        tval = (PF[p][k] - PF[q][k]) / dvn[k]
        for s in post: do_meet(s)
    assert len(X) == n
    # all conditions
    reps = {}
    for (a, b), c in sorted(cls.items()):
        reps.setdefault(c, (a, b))
    nums = []
    for (a, b), c in cls.items():
        a2, b2 = reps[c]
        if (a, b) == (a2, b2): continue
        v1 = (X[b][0] - X[a][0], X[b][1] - X[a][1]); v2 = (X[b2][0] - X[a2][0], X[b2][1] - X[a2][1])
        e = sp.cancel(sp.together(v1[0] * v2[1] - v1[1] * v2[0]))
        nu = sp.numer(e)
        if nu != 0: nums.append(sp.Poly(nu, t))
    if par is None:
        print(f"{name}: n={n} classes={nc} frame={fr} no parameter; nonzero conditions={len(nums)} (must be 0)"); return
    g = nums[0]
    for f in nums[1:]: g = sp.gcd(g, f)
    fac = sp.factor_list(g.as_expr())
    print(f"{name}: n={n} classes={nc} frame={fr} param point {par[0]} from {par[1]}; conditions={len(nums)}; gcd={sp.factor(g.as_expr())}; t(example)={mp.nstr(tval, 20)}")
    for f, e in fac[1]:
        fp = sp.Poly(f, t)
        val = fp.eval(sp.Float(mp.nstr(tval, 50), 50))
        rr = [r for r in sp.Poly(f, t).nroots(n=30) if abs(sp.im(r)) < 1e-25]
        print(f"   factor {f} (deg {fp.degree()}) value at example t: {sp.N(val, 5)}; disc={sp.discriminant(fp) if fp.degree() > 0 else '-'}; real roots {[sp.N(r, 12) for r in rr]}")
        # exact check at the factor's roots: does each nondegenerate real root realise the type exactly?
        if fp.degree() >= 1 and abs(val) < 1e-20:
            # exact, Galois-uniform check in Q[t]/(f) (f irreducible): every denominator nonzero mod f; for every two
            # pairs, cross product zero mod f iff same class (so all points distinct and the type is exactly realised
            # at every root of f, real or not).
            ok = True; bad = None
            dens = [sp.Poly(sp.denom(sp.together(c)), t) for v in X.values() for c in v]
            if any(d.rem(fp).is_zero for d in dens): ok = False; bad = 'denominator'
            nm = {k: (sp.Poly(sp.numer(sp.together(v[0])), t), sp.Poly(sp.denom(sp.together(v[0])), t), sp.Poly(sp.numer(sp.together(v[1])), t), sp.Poly(sp.denom(sp.together(v[1])), t)) for k, v in X.items()}
            # reduce coordinates into Q[t]/(f): x = num * inv(den) mod f
            red = {}
            for k, (xn, xd, yn, yd) in nm.items():
                red[k] = ((xn * sp.Poly(sp.invert(xd.as_expr(), f, t), t)).rem(fp), (yn * sp.Poly(sp.invert(yd.as_expr(), f, t), t)).rem(fp))
            pairs = list(cls)
            vec = {(a, b): ((red[b][0] - red[a][0]), (red[b][1] - red[a][1])) for a, b in pairs}
            for P1, P2 in itertools.combinations(pairs, 2):
                v1, v2 = vec[P1], vec[P2]
                z = (v1[0] * v2[1] - v1[1] * v2[0]).rem(fp).is_zero
                if z != (cls[P1] == cls[P2]): ok = False; bad = (P1, P2); break
            if ok:
                for P1 in pairs:
                    if vec[P1][0].is_zero and vec[P1][1].is_zero: ok = False; bad = ('coincide', P1); break
            print(f"      exact check in Q[t]/(f): type realised exactly at every root: {'OK' if ok else 'FAIL ' + str(bad)}")
    print(f"   time {time.time() - t0:.1f}s", flush=True)

E = ex_points()
for name in sys.argv[1:]:
    construct(name, E[name])
