"""c11_extensions.py: Proposition 6.4: no point z outside C_11 has at most one point p of C_11 with dir(zp) not
a direction of C_11, so C_11 has no rich extension by one or two points (Lemmas 2.4 and 6.3).  Candidates:
q0..q3 = (0,0), (1,0), (0,1), (-1,-rho), no three collinear; a point with at most one bad point is an
intersection (qi + R d) meet (qj + R d') with d != d' directions of C_11: 374 candidates outside C_11, each
counted exactly in Q(a); one- and two-point extensions are also tested directly, and by brute force inside
the one-step line closure of C_11.
Usage: python c11_extensions.py c11"""
import sys, os, json, itertools, time, importlib.util as _u
_d = os.path.dirname(os.path.abspath(__file__))
def load(name, fn):
    sp = _u.spec_from_file_location(name, os.path.join(_d, fn)); m = _u.module_from_spec(sp); sp.loader.exec_module(m); return m

def extensions(Q, X):
    X = list(X); Xs = set(X)
    D = {Q.dirkey(Q.vsub(q, p)) for p, q in itertools.combinations(X, 2)}
    def bad(z): return [p for p in X if Q.dirkey(Q.vsub(z, p)) not in D]
    quad = next(t for t in itertools.combinations(X, 4) if not any(Q.collinear(list(u)) for u in itertools.combinations(t, 3)))
    Z = set()
    for qi, qj in itertools.combinations(quad, 2):
        for d1 in D:
            for d2 in D:
                if d1 == d2: continue
                z = Q.meet(Q.linekey(qi, d1), Q.linekey(qj, d2))
                if z is not None and z not in Xs: Z.add(z)
    Zb = {z: bad(z) for z in Z}
    Z0 = [z for z in Z if not Zb[z]]; Z1 = [z for z in Z if len(Zb[z]) == 1]
    one = []
    for z in Z0:
        ok, nd = Q.has_property(X + [z]); assert ok  # lemma 3 says yes; independent re-check
        one.append(z)
    two = []
    for x, y in itertools.combinations(Z0 + Z1, 2):
        lk = Q.line_through(x, y)
        def on(p): return Q.linekey(p, lk[0]) == lk
        if not all(on(p) for p in Zb[x]): continue
        if not all(on(p) for p in Zb[y]): continue
        if Q.dirkey(Q.vsub(x, y)) not in D and not any(on(p) for p in X): continue
        ok, nd = Q.has_property(X + [x, y]); assert ok
        two.append((x, y))
    # converse spot-check: random-free exhaustive check on all candidate pairs that the lemma rejects
    rej_ok = 0
    for x, y in itertools.combinations(Z0 + Z1, 2):
        if (x, y) in two or (y, x) in two: continue
        assert not Q.has_property(X + [x, y])[0]; rej_ok += 1
    for z in Z:
        if z not in Z0: assert not Q.has_property(X + [z])[0]
    return dict(D=len(D), Z=len(Z), Zset=Z, Z0=Z0, Z1=Z1, one=one, two=two, rej_checked=rej_ok)

if __name__ == "__main__":
    t0 = time.time(); which = sys.argv[1]
    if which == "c11":
        Q = load("c11field", "c11_field.py"); X = Q.c11()
    assert Q.has_property(X)[0]
    R = extensions(Q, X)
    fp = Q.fmt_pt if hasattr(Q, "fmt_pt") else (lambda p: str(p))
    print(f"{which}: |X| = {len(X)}, directions {R['D']}, candidates {R['Z']} "
          f"with 0 bad points: {len(R['Z0'])}, with 1 bad point: {len(R['Z1'])}")
    print("one-point extensions:", len(R["one"]), [fp(z) for z in R["one"]])
    print("two-point extensions:", len(R["two"]), [(fp(x), fp(y)) for x, y in R["two"]])
    print("rejected candidate pairs re-checked directly (no property):", R["rej_checked"])
    if which == "c11":
        # brute force on the 88-point closure: no single point and no pair of closure points extends C11 (direct check)
        LB = load("c11closure", "c11_closure.py"); K, _ = LB.closure_round(X); Y = [z for z in K if z not in set(X)]
        n1 = sum(Q.has_property(X + [z])[0] for z in Y)
        n2 = sum(Q.has_property(X + [y, z])[0] for y, z in itertools.combinations(Y, 2))
        print(f"brute force in the closure: {len(Y)} outside points, one-point extensions {n1}, two-point extensions {n2}")
    print(f"time {time.time()-t0:.1f}s")
