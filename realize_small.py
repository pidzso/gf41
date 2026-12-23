"""realize_small.py: the first realizer for n <= 10 (Section 9.1, Theorem A), exact over Q(s).
For each type written by types_small.py: an affine frame on three points in no common block, the other
points by construction (intersection of known lines, otherwise one or two parameters), then a type is
rejected when two classes or two lines through a point are forced parallel identically, when an equation
without parameter is a nonzero constant, or when a Groebner basis of the equations is {1}; otherwise the
solutions of the basis are computed with sympy's solve, and a solution is a realization when it is real
and no denominator or non-degeneracy polynomial vanishes at it.  Also the library of first_two_parameter.py for the two-parameter types at n = 11.
Usage: python realize_small.py types.pkl"""
import sys, itertools, pickle, time, random
import sympy as sp

def realize(cfg, n, verbose=False):
    classes = [[tuple(b) for b in cls] for cls in cfg]
    blocks = [(k, b) for k, cls in enumerate(classes) for b in cls]
    blk_of_pair = {}
    for k, b in blocks:
        for i, j in itertools.combinations(b, 2): blk_of_pair[frozenset((i, j))] = (k, b)
    assert len(blk_of_pair) == n * (n - 1) // 2
    best = None
    for frame in itertools.permutations(range(n), 3):
        a, b_, c = frame
        if blk_of_pair[frozenset((a, b_))][1] == blk_of_pair[frozenset((a, c))][1]: continue
        plan = construct_plan(classes, blocks, frame, n)
        if best is None or plan[0] < best[0]: best = plan
        if best[0] == 0: break
    npar, frame, order = best
    return solve_plan(classes, blocks, frame, order, n, verbose)

def construct_plan(classes, blocks, frame, n):
    known = set(frame); order = []; npar = 0
    while len(known) < n:
        def knownlines(p):
            c = 0
            for k, b in blocks:
                if p in b:
                    kp = [q for q in b if q in known]
                    dirknown = any(sum(1 for q in bb if q in known) >= 2 for bb in classes[k])
                    if len(kp) >= 2 or (len(kp) >= 1 and dirknown): c += 1
            return c
        p = max((q for q in range(n) if q not in known), key=knownlines)
        kl = knownlines(p); npar += max(0, 2 - kl); order.append(p); known.add(p)
    return (npar, frame, order)

KF, *SYM = sp.field(",".join("s%d" % i for i in range(12)), sp.QQ)

def solve_plan(classes, blocks, frame, order, n, verbose):
    X = {}
    a, b_, c = frame
    z, o = KF(0), KF(1)
    X[a] = (z, z); X[b_] = (o, z); X[c] = (z, o)
    params = []
    def cls_dir(k):
        for bb in classes[k]:
            kp = [q for q in bb if q in X]
            if len(kp) >= 2: return (X[kp[1]][0] - X[kp[0]][0], X[kp[1]][1] - X[kp[0]][1])
        return None
    for p in order:
        lines = []
        for k, b in blocks:
            if p in b:
                kp = [q for q in b if q in X]
                d = None
                if len(kp) >= 2: d = (X[kp[1]][0] - X[kp[0]][0], X[kp[1]][1] - X[kp[0]][1])
                elif len(kp) == 1: d = cls_dir(k)
                if d is not None and kp: lines.append((X[kp[0]], d))
        if len(lines) >= 2:
            (P1, d1), (P2, d2) = lines[0], lines[1]
            den = d1[0] * d2[1] - d1[1] * d2[0]
            if den == 0: return ("none", "two blocks through point %d forced parallel or a direction forced zero" % p)
            t = ((P2[0] - P1[0]) * d2[1] - (P2[1] - P1[1]) * d2[0]) / den
            X[p] = (P1[0] + t * d1[0], P1[1] + t * d1[1])
        elif len(lines) == 1:
            s = SYM[len(params)]; params.append(s)
            (P1, d1) = lines[0]; X[p] = (P1[0] + s * d1[0], P1[1] + s * d1[1])
        else:
            s1 = SYM[len(params)]; params.append(s1); s2 = SYM[len(params)]; params.append(s2)
            X[p] = (s1, s2)
    def cr(u, v): return u[0] * v[1] - u[1] * v[0]
    def vec(i, j): return (X[j][0] - X[i][0], X[j][1] - X[i][1])
    eqs = []
    for k, b in blocks:
        for q in b[2:]: eqs.append(cr(vec(b[0], b[1]), vec(b[0], q)))
    for cls in classes:
        for bb in cls[1:]: eqs.append(cr(vec(cls[0][0], cls[0][1]), vec(bb[0], bb[1])))
    neq = [cr(vec(c1[0][0], c1[0][1]), vec(c2[0][0], c2[0][1])) for c1, c2 in itertools.combinations(classes, 2)]
    for e in neq:
        if e == 0: return ("none", "two direction classes forced parallel")
    nums = []; dens = []
    for e in eqs:
        if e != 0: nums.append(e.numer.as_expr())
        dens.append(e.denom.as_expr())
    for p in X:
        for co in X[p]: dens.append(co.denom.as_expr())
    neq = [e.as_expr() for e in neq]
    psy = [sp.Symbol(str(s.as_expr())) for s in params]
    nums = list({sp.factor(u) for u in nums})
    if verbose: print("  params", psy, "equations", len(nums))
    return decide(nums, neq, dens, psy, X, n)

def nondeg_ok(sub, neq, dens):
    for d in dens:
        v = sp.simplify(d.subs(sub))
        if v == 0: return False
    for e in neq:
        v = sp.simplify(sp.together(e.subs(sub)))
        if v == 0: return False
    return True

def decide(nums, neq, dens, params, X, n):
    """returns ('none'|'complex-only'|'real', detail)"""
    if not nums:
        # free family: test a random rational point
        for _ in range(20):
            sub = {s: sp.Rational(random.randint(-50, 50), random.randint(1, 30)) for s in params}
            if nondeg_ok(sub, neq, dens): return ("real", "free family, params %s, sample %s" % (params, sub))
        return ("degenerate?", "free family but samples degenerate")
    # remove factors that are forced nonzero (denominators / nondegeneracy factors)
    G = sp.groebner(nums, *params, order="lex") if params else None
    if params and list(G) == [1]: return ("none", "ideal is (1)")
    sols = sp.solve(list(G) if params else nums, params, dict=True)
    if not sols: return ("none", "no solutions")
    real_found = []; other = []
    for so in sols:
        free = [s for s in params if s not in so]
        if free:
            for _ in range(20):
                sub = dict(so); sub.update({s: sp.Rational(random.randint(-50, 50), random.randint(1, 30)) for s in free})
                sub = {k: sp.sympify(v).subs(sub) for k, v in sub.items()}
                if all(sp.im(sp.N(v, 30)) == 0 for v in sub.values()) and nondeg_ok(sub, neq, dens):
                    real_found.append(("family", so)); break
            else: other.append(("family-degenerate-or-complex", so))
        else:
            vals = [sp.N(v, 40) for v in so.values()]
            isreal = all(abs(sp.im(v)) < 1e-30 for v in vals)
            if not isreal: other.append(("complex", so)); continue
            if nondeg_ok(so, neq, dens): real_found.append(("point", so))
            else: other.append(("degenerate", so))
    if real_found: return ("real", real_found)
    return ("none-real", other)

if __name__ == "__main__":
    types = pickle.load(open(sys.argv[1], "rb"))
    n = 1 + max(i for c in types for cls in c for b in cls for i in b)
    t0 = time.time()
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    hi = int(sys.argv[3]) if len(sys.argv) > 3 else len(types)
    from collections import Counter
    tally = Counter()
    for k, cfg in enumerate(types):
        if not (lo <= k < hi): continue
        try:
            res = realize(cfg, n, verbose=False)
        except Exception as ex:
            res = ("error", repr(ex)[:200])
        tally[res[0] + ":" + (str(res[1])[:14] if res[0] == "none" else "")] += 1
        print("type", k, "dirs", len(cfg), "rich", sum(1 for cls in cfg for b in cls if len(b) >= 3), "->", res[0], str(res[1])[:300], "%.1fs" % (time.time() - t0))
        sys.stdout.flush()
    print("TALLY", dict(tally))
