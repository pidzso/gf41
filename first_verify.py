"""first_verify.py: exact check of every type that realize_first calls REAL (Section 9.1, Theorem A, n = 7 to 11).
Rebuilds the construction with sympy, recomputes the gcd G of the equation numerators, keeps the
irreducible factors that divide no non-degeneracy numerator, builds the point set over Q[s]/(m) for each
such factor m with a real root, and checks from the coordinates alone that the points are distinct, not
collinear and rich; prints directions, rich lines and the comparison with known sets.
Usage: python first_verify.py TYPESFILE REALOUTPUT"""
import sys, os, re, itertools, math, importlib.util
from fractions import Fraction as Fr
import sympy as sp

H = os.path.dirname(os.path.abspath(__file__))
s = sp.Symbol("s")


def load_type(path, k):
    with open(path) as f:
        for i, line in enumerate(f):
            if i == k:
                fs = line.split(); n = int(fs[0]); ids = list(map(int, fs[1].split(",")))
                c = {}; t = 0
                for a in range(n):
                    for b in range(a + 1, n):
                        c[(a, b)] = c[(b, a)] = ids[t]; t += 1
                return n, c
    raise KeyError(k)


def blocks_of(n, c):
    nc = 1 + max(c.values()); out = []; bof = {}
    for k in range(nc):
        seen = set()
        for i in range(n):
            if i in seen: continue
            b = [i] + [j for j in range(i + 1, n) if c[(i, j)] == k]
            seen.update(b)
            if len(b) >= 2:
                out.append((k, tuple(b)))
                for x in b: bof[(x, k)] = tuple(b)
    return nc, out, bof


def construct(n, c, frame, order):
    nc, blocks, bof = blocks_of(n, c)
    X = {}
    a, b, cc = frame
    X[a] = (sp.Integer(0), sp.Integer(0)); X[b] = (sp.Integer(1), sp.Integer(0)); X[cc] = (sp.Integer(0), sp.Integer(1))
    used = 0
    def cdir(k):
        for kk, bb in blocks:
            if kk != k: continue
            kp = [q for q in bb if q in X]
            if len(kp) >= 2: return (X[kp[1]][0] - X[kp[0]][0], X[kp[1]][1] - X[kp[0]][1])
        return None
    for p in order:
        lines = []
        for k in range(nc):
            bb = bof.get((p, k))
            if bb is None: continue
            kp = [q for q in bb if q in X]
            if len(kp) >= 2: lines.append((X[kp[0]], (X[kp[1]][0] - X[kp[0]][0], X[kp[1]][1] - X[kp[0]][1])))
            elif len(kp) == 1:
                d = cdir(k)
                if d is not None: lines.append((X[kp[0]], d))
        if len(lines) >= 2:
            (P1, d1), (P2, d2) = lines[:2]
            den = sp.cancel(d1[0] * d2[1] - d1[1] * d2[0])
            assert den != 0
            t = sp.cancel(((P2[0] - P1[0]) * d2[1] - (P2[1] - P1[1]) * d2[0]) / den)
            X[p] = (sp.cancel(P1[0] + t * d1[0]), sp.cancel(P1[1] + t * d1[1]))
        else:
            assert len(lines) == 1 and used == 0
            used = 1; (P1, d1) = lines[0]
            X[p] = (sp.cancel(P1[0] + s * d1[0]), sp.cancel(P1[1] + s * d1[1]))
    return X, nc, blocks


def cr(u, v): return u[0] * v[1] - u[1] * v[0]


def equations(n, c, X, nc, blocks):
    V = lambda i, j: (X[j][0] - X[i][0], X[j][1] - X[i][1])
    eqs = []; nd = []
    for k, b in blocks:
        for q in b[2:]: eqs.append(sp.cancel(cr(V(b[0], b[1]), V(b[0], q))))
    rep = {}
    for k, b in blocks:
        if k not in rep: rep[k] = V(b[0], b[1])
        else: eqs.append(sp.cancel(cr(rep[k], V(b[0], b[1]))))
    for k, l in itertools.combinations(range(nc), 2): nd.append(sp.cancel(cr(rep[k], rep[l])))
    for p in X:
        for co in X[p]: nd.append(sp.denom(co))
    nums = [sp.numer(e) for e in eqs if e != 0]
    dens = [sp.denom(e) for e in eqs]
    ndn = [sp.numer(e) for e in nd] + dens
    return nums, ndn


# ---------- arithmetic in K = Q[s]/(m) ----------
class KF:
    m = None
    def __init__(self, p): self.p = sp.Poly(p, s, domain="QQ").rem(KF.m)
    def __add__(a, b): return KF(a.p + b.p)
    def __sub__(a, b): return KF(a.p - b.p)
    def __mul__(a, b): return KF(a.p * b.p)
    def z(a): return a.p.is_zero
    def f(a, root): return float(a.p.as_expr().subs(s, root))


def to_K(expr):
    num, den = sp.fraction(sp.cancel(expr))
    dn = sp.Poly(den, s, domain="QQ")
    inv = sp.invert(dn.as_expr(), KF.m.as_expr(), s)
    return KF(sp.expand(num * inv))


def check_points(P):
    """reads only coordinates (pairs of KF): returns (ok, ndirs, rich line sizes per direction)"""
    n = len(P)
    sub = lambda i, j: (P[j][0] - P[i][0], P[j][1] - P[i][1])
    for i, j in itertools.combinations(range(n), 2):
        d = sub(i, j)
        if d[0].z() and d[1].z(): return (False, "repeated point", None)
    pairs = list(itertools.combinations(range(n), 2)); cls = []
    for pr in pairs:
        d = sub(*pr)
        for C in cls:
            e = sub(*C[0])
            if (d[0] * e[1] - d[1] * e[0]).z(): C.append(pr); break
        else: cls.append([pr])
    if len(cls) < 2: return (False, "collinear", None)
    info = []; ok = True
    for C in cls:
        par = list(range(n))
        def fd(x):
            while par[x] != x: x = par[x]
            return x
        for i, j in C: par[fd(i)] = fd(j)
        comp = {}
        for i, j in C: comp.setdefault(fd(i), set()).update((i, j))
        sizes = sorted((len(v) for v in comp.values()), reverse=True)
        if sizes[0] < 3: ok = False
        info.append(sizes)
    return (ok, len(cls), info)


# ---------- known sets (exact, realize_core.py) as float lists for affine comparison ----------
def known_sets():
    sp_ = importlib.util.spec_from_file_location("core", os.path.join(H, "realize_core.py")); C = importlib.util.module_from_spec(sp_); sp_.loader.exec_module(C)
    fl = lambda S: [(p[0].f(), p[1].f()) for p in S]
    E12 = C.E12
    E11 = None
    for q in E12:
        T = [p for p in E12 if p != q]
        if C.check(T)[0]: E11 = T
    E9 = [p for p in C.S11 if p not in (C.V[0], C.W[0])]
    r2 = math.sqrt(2)
    E10 = [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (r2 / 2, 1), (1, 1 + r2), (-1 - r2, -1 - r2), (r2 - 1, 1 - r2), (3 - 2 * r2, r2 - 1)]
    return {"S7": fl(C.SEVEN), "E9": fl(E9), "E10": E10, "S11": fl(C.S11), "E11'": fl(E11), "E12": fl(E12)}


def aff_equiv_float(A, B, tol=1e-7):
    if len(A) != len(B): return False
    def crs(u, v): return u[0] * v[1] - u[1] * v[0]
    tri = next(t for t in itertools.combinations(A, 3) if abs(crs((t[1][0] - t[0][0], t[1][1] - t[0][1]), (t[2][0] - t[0][0], t[2][1] - t[0][1]))) > 1e-6)
    p0, p1, p2 = tri; u1 = (p1[0] - p0[0], p1[1] - p0[1]); u2 = (p2[0] - p0[0], p2[1] - p0[1]); det = crs(u1, u2)
    for q0, q1, q2 in itertools.permutations(B, 3):
        w1 = (q1[0] - q0[0], q1[1] - q0[1]); w2 = (q2[0] - q0[0], q2[1] - q0[1])
        good = True
        for p in A:
            d = (p[0] - p0[0], p[1] - p0[1]); a_ = crs(d, u2) / det; b_ = crs(u1, d) / det
            im = (q0[0] + a_ * w1[0] + b_ * w2[0], q0[1] + a_ * w1[1] + b_ * w2[1])
            if min(abs(im[0] - x[0]) + abs(im[1] - x[1]) for x in B) > tol: good = False; break
        if good: return True
    return False


def main():
    tf, rf = sys.argv[1], sys.argv[2]
    known = known_sets()
    for line in open(rf):
        mm = re.match(r"type (\d+) REAL\S* frame=\[(\d+) (\d+) (\d+)\] order=\[([\d ]*)\]", line)
        if not mm:
            if " REAL " in line or "FAMILY" in line or "HARD" in line: print("NOT HANDLED:", line.strip())
            continue
        k = int(mm.group(1)); frame = tuple(int(mm.group(i)) for i in (2, 3, 4)); order = [int(x) for x in mm.group(5).split()]
        n, c = load_type(tf, k)
        X, nc, blocks = construct(n, c, frame, order)
        nums, ndn = equations(n, c, X, nc, blocks)
        G = None
        for u in nums:
            pu = sp.Poly(u, s, domain="QQ"); G = pu if G is None else G.gcd(pu)
        if G is None:  # no equation left: a free 1-parameter family, or (0 parameters) a rational point
            if any(sp.Symbol("s") in sp.sympify(c).free_symbols for p_ in X.values() for c in p_):
                print("type", k, "FREE FAMILY: not handled here"); continue
            G = sp.Poly(s, s, domain="QQ")  # 0 parameters: field Q = Q[s]/(s)
        print("type", k, "n", n, "G =", G.as_expr() if G is not None else None)
        for m, mult in sp.factor_list(G.as_expr(), s)[1]:
            mp = sp.Poly(m, s, domain="QQ")
            if mp.degree() == 0: continue
            if any(sp.Poly(q, s, domain="QQ").rem(mp).is_zero for q in ndn):
                print("   factor", m, "degenerate"); continue
            roots = sp.real_roots(mp)
            if not roots: print("   factor", m, "no real root"); continue
            KF.m = mp
            P = [(to_K(X[i][0]), to_K(X[i][1])) for i in range(n)]
            ok, nd, info = check_points(P)
            rich = sum(1 for sz in info for x in sz if x >= 3) if info else None
            sizes = sorted(x for sz in info for x in sz if x >= 3) if info else None
            print("   factor", m, "deg", mp.degree(), "disc", sp.discriminant(mp.as_expr(), s) if mp.degree() == 2 else "-", "real roots", len(roots))
            print("   CHECK property", ok, "directions", nd, "rich lines", rich, "rich sizes", sizes)
            for r in roots:
                rv = float(sp.N(r, 30))
                fl = [(p[0].f(r), p[1].f(r)) for p in P]
                eq = [name for name, B in known.items() if aff_equiv_float(fl, B)]
                print("   root %.12f  affinely equal (float) to: %s" % (rv, eq or "NONE (new class?)"))
                print("     coords (exact, as polynomials in the root s):", [(str(p[0].p.as_expr()), str(p[1].p.as_expr())) for p in P])
                print("     floats:", [(round(x, 9), round(y, 9)) for x, y in fl])
        sys.stdout.flush()


if __name__ == "__main__":
    main()
