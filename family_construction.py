"""family_construction.py: the construction of F(s) by ruler and parallels over Q(sqrt5)(s) (Theorem B,
Section 4.2); loaded by family_extensions.py for the points p0..p10 of F(s) (p0 = O)."""
import os, sys, itertools, importlib.util as _u
import sympy as sp
from fractions import Fraction as Fr
_d = os.path.dirname(os.path.abspath(__file__))

r5 = sp.sqrt(5); TAU = (r5 - 3) / 2
RICH = [[0, 1, 3], [0, 2, 6], [0, 4, 8], [0, 5, 9], [0, 7, 10], [1, 2, 10], [1, 4, 9], [1, 6, 8], [2, 3, 9], [2, 5, 8],
        [3, 4, 10], [3, 5, 7], [4, 6, 7], [5, 6, 10], [7, 8, 9]]
ORD = [(1, 5, [2, 3, 9]), (1, 7, [3, 4, 10]), (2, 4, [1, 6, 8]), (2, 7, [5, 6, 10]), (3, 6, [1, 2, 10]), (3, 8, [1, 4, 9]),
       (4, 5, [7, 8, 9]), (6, 9, [2, 5, 8]), (8, 10, [4, 6, 7]), (9, 10, [3, 5, 7])]

def build(s, tau, R):
    """R: ring ops dict(add, sub, mul, div, const). Returns the 11 points (index 0..10)."""
    add, sub, mul, div, C = R["add"], R["sub"], R["mul"], R["div"], R["c"]
    vs = lambda p, q: (sub(p[0], q[0]), sub(p[1], q[1])); va = lambda p, q: (add(p[0], q[0]), add(p[1], q[1]))
    vm = lambda t, p: (mul(t, p[0]), mul(t, p[1]))
    cr = lambda u, v: sub(mul(u[0], v[1]), mul(u[1], v[0]))
    def meet(P1, d1, P2, d2):
        t = div(cr(vs(P2, P1), d2), cr(d1, d2)); return va(P1, vm(t, d1))
    one, zero = C(1), C(0)
    u = div(sub(s, one), add(mul(s, tau), one))
    p = {0: (zero, zero), 4: (one, zero), 7: (zero, one), 6: (sub(one, s), s)}
    p[2] = vm(tau, p[6]); p[1] = va(p[6], vm(u, vs(p[4], p[2])))
    p[3] = meet(p[0], p[1], p[4], vs(p[7], p[1]))
    p[5] = meet(p[3], vs(p[7], p[3]), p[1], vs(p[3], p[2]))
    p[8] = meet(p[0], p[4], p[1], vs(p[6], p[1]))
    p[9] = meet(p[0], p[5], p[1], vs(p[4], p[1]))
    p[10] = meet(p[0], p[7], p[1], vs(p[2], p[1]))
    return [p[i] for i in range(11)]

SYM = dict(add=lambda a, b: a + b, sub=lambda a, b: a - b, mul=lambda a, b: a * b, div=lambda a, b: a / b, c=sp.Integer)
def simp(e): return sp.factor(sp.cancel(sp.together(sp.expand(e))), extension=r5)
def iszero_sym(e):
    n = sp.numer(sp.together(e)); return sp.expand(sp.radsimp(sp.expand(n))) == 0

def part1():
    """exact computation in the rational function field Q(sqrt5)(s): zero tests are exact and canonical."""
    K = sp.QQ.algebraic_field(r5); Fd, s = sp.field("s", K)
    R = dict(add=lambda a, b: a + b, sub=lambda a, b: a - b, mul=lambda a, b: a * b, div=lambda a, b: a / b, c=lambda n: Fd(n))
    tau = Fd(K.from_sympy(TAU))
    P = build(s, tau, R)
    toexpr = lambda x: sp.factor(x.as_expr(), extension=r5)
    for i, p in enumerate(P): print(f"  p{i} = ({toexpr(p[0])}, {toexpr(p[1])})", flush=True)
    cr = lambda u, v: u[0] * v[1] - u[1] * v[0]; vs = lambda p, q: (p[0] - q[0], p[1] - q[1])
    eqs = [cr(vs(P[r[1]], P[r[0]]), vs(P[r[2]], P[r[0]])) for r in RICH] + [cr(vs(P[b], P[a]), vs(P[r[1]], P[r[0]])) for a, b, r in ORD]
    nz = [i for i, e in enumerate(eqs) if e != 0]
    print("equations identically zero:", len(eqs) - len(nz), "of", len(eqs), "; nonzero:", nz)
    bad = set()
    def addroots(poly):  # poly: field element numerator/denominator as sympy expr in s
        e = sp.expand(poly)
        if e.free_symbols: bad.update(str(f) for f, m in sp.factor_list(e, extension=r5)[1])
    for p in P:
        for x in p: addroots(x.denom.as_expr())
    distinct = True
    for i, j in itertools.combinations(range(11), 2):
        dx, dy = P[i][0] - P[j][0], P[i][1] - P[j][1]
        if dx == 0 and dy == 0: distinct = False
        # s where p_i = p_j: common roots of numerators of dx, dy
        g = sp.gcd(sp.expand(dx.numer.as_expr()), sp.expand(dy.numer.as_expr()), extension=r5)
        addroots(g)
    print("pairwise distinct as rational functions:", distinct)
    pairs = list(itertools.combinations(range(11), 2)); cls = []
    for a, b in pairs:
        for c in cls:
            x, y = c[0]
            if cr(vs(P[b], P[a]), vs(P[y], P[x])) == 0: c.append((a, b)); break
        else: cls.append([(a, b)])
    print("generic number of directions:", len(cls))
    noncol = cr(vs(P[4], P[0]), vs(P[7], P[0])) != 0
    print("p0, p4, p7 non-collinear:", noncol)
    rat = []
    for r in RICH[:5]:
        _, i, j = r; k = 0 if P[i][0] != 0 else 1
        rat.append(P[j][k] / P[i][k])
    print("O-line ratios p_j/p_i on lines", RICH[:5], ":", [toexpr(x) for x in rat])
    cover = sorted([tuple(sorted(q)) for r in RICH for q in itertools.combinations(r, 2)] + [(a, b) for a, b, _ in ORD])
    print("rich-line pairs and ordinary pairs partition the 55 pairs:", cover == pairs)
    print("division ratio on rich line [4,6,7]: p6 - p4 = s*(p7 - p4):", all(x == 0 for x in vs(vs(P[6], P[4]), (s * (P[7][0] - P[4][0]), s * (P[7][1] - P[4][1])))))
    print("bad s: roots of these factors (denominators, or p_i = p_j):", sorted(bad))
    return P, s

