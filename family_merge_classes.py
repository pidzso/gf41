"""family_merge_classes.py: exact Q(sqrt5) check of the members F(s) at the values of s where two of the 15
directions merge (Theorem A, proof in Section 5): richness, number of directions, and an explicit affine
map onto F(1/2), F(2) or F(-1-sqrt5) (printed as E11', N1, N4), which are pairwise inequivalent.
Usage: python family_merge_classes.py"""
from fractions import Fraction as Fr
from itertools import combinations, permutations

class Q5:
    __slots__ = ("a", "b")
    def __init__(s, a, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): o = c(o); return Q5(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = c(o); return Q5(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return c(o) - s
    def __neg__(s): return Q5(-s.a, -s.b)
    def __mul__(s, o): o = c(o); return Q5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def inv(s):
        nn = s.a * s.a - 5 * s.b * s.b
        assert nn != 0
        return Q5(s.a / nn, -s.b / nn)
    def __truediv__(s, o): return s * c(o).inv()
    def __rtruediv__(s, o): return c(o) * s.inv()
    def __pow__(s, k):
        r = Q5(1)
        for _ in range(k): r = r * s
        return r
    def z(s): return s.a == 0 and s.b == 0
    def key(s): return (s.a, s.b)
    def __float__(s): return float(s.a) + float(s.b) * 5 ** 0.5

def c(x): return x if isinstance(x, Q5) else Q5(x)
r5 = Q5(0, 1)
phi = (1 + r5) / 2
tau = -1 / phi ** 2

def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def mul(k, p): return (k * p[0], k * p[1])
def cr(u, v): return u[0] * v[1] - u[1] * v[0]
def meet(p, d, q, e):
    x = cr(sub(q, p), e) / cr(d, e)
    return add(p, mul(x, d))

def F(s):
    s = c(s)
    u = (s - 1) / (s * tau + 1)
    p0 = (c(0), c(0)); p4 = (c(1), c(0)); p7 = (c(0), c(1))
    p6 = (1 - s, s); p2 = mul(tau, p6)
    p1 = add(p6, mul(u, sub(p4, p2)))
    p3 = meet(p0, sub(p1, p0), p4, sub(p7, p1))
    p5 = meet(p3, sub(p7, p3), p1, sub(p3, p2))
    p8 = meet(p0, sub(p4, p0), p1, sub(p6, p1))
    p9 = meet(p0, sub(p5, p0), p1, sub(p4, p1))
    p10 = meet(p0, sub(p7, p0), p1, sub(p2, p1))
    return [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]

def analyse(P):
    n = len(P)
    assert len({(x.key(), y.key()) for x, y in P}) == n
    dirs = {}
    for i, j in combinations(range(n), 2):
        d = sub(P[j], P[i])
        k = ("inf",) if d[0].z() else (d[1] / d[0]).key()
        dirs.setdefault(k, d)
    ok = True
    for d in dirs.values():
        g = {}
        for z in P:
            kk = cr(d, z).key(); g[kk] = g.get(kk, 0) + 1
        ok = ok and max(g.values()) >= 3
    return ok and len(dirs) > 1, len(dirs)

def equiv(A, B):
    Bs = {(x.key(), y.key()) for x, y in B}
    i0, i1, i2 = next(t for t in combinations(range(len(A)), 3) if not cr(sub(A[t[1]], A[t[0]]), sub(A[t[2]], A[t[0]])).z())
    X0, X1, X2 = A[i0], A[i1], A[i2]
    u, v = sub(X1, X0), sub(X2, X0)
    det = cr(u, v)
    for j0, j1, j2 in permutations(range(len(B)), 3):
        Y0 = B[j0]; U = sub(B[j1], Y0); W = sub(B[j2], Y0)
        def f(p):
            w = sub(p, X0)
            al = cr(w, v) / det; be = cr(u, w) / det
            return add(Y0, add(mul(al, U), mul(be, W)))
        if all((lambda q: (q[0].key(), q[1].key()) in Bs)(f(p)) for p in A):
            return (j0, j1, j2)
    return None

refs = {"E11'": F(Fr(1, 2)), "N1": F(2), "N4": F(-1 - r5)}
for k, v in refs.items():
    print(k, analyse(v))
print("E11'~N1", equiv(refs["E11'"], refs["N1"]), "E11'~N4", equiv(refs["E11'"], refs["N4"]), "N1~N4", equiv(refs["N1"], refs["N4"]))
H = Fr(1, 2)
vals = {"-1-r5": -1 - r5, "-1": -1, "(1-r5)/4": (1 - r5) / 4, "(3-r5)/2": (3 - r5) / 2, "1+r5/5": 1 + r5 / 5,
        "1/2+r5/10": H + r5 / 10, "-r5/5": -r5 / 5, "1/2-r5/10": H - r5 / 10, "(7+3r5)/2": (7 + 3 * r5) / 2,
        "-4-2r5": -4 - 2 * r5, "-(3+r5)/2": -(3 + r5) / 2, "-(1+r5)/4": -(1 + r5) / 4, "2+r5": 2 + r5, "2": 2,
        "(3+r5)/4": (3 + r5) / 4, "(r5-1)/2": (r5 - 1) / 2, "(5+r5)/4": (5 + r5) / 4, "5+2r5": 5 + 2 * r5,
        "(5+r5)/2": (5 + r5) / 2, "-(5+3r5)/2": -(5 + 3 * r5) / 2, "3+r5": 3 + r5, "(1+r5)/2": (1 + r5) / 2,
        "1/2": H, "(1-r5)/2": (1 - r5) / 2, "-2-r5": -2 - r5}
for name, s0 in vals.items():
    P = F(s0)
    ok, nd = analyse(P)
    hit = [k for k, R in refs.items() if equiv(P, R) is not None]
    print(name, round(float(c(s0)), 6), "property", ok, "directions", nd, "equivalent to", hit)
