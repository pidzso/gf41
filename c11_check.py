"""c11_check.py: exact check of C_11 in Q(a), a^3 + 2a^2 + 3a + 1 = 0 (Theorem A, Section 6.1): richness,
11 directions, rich lines 8 x 3 and 3 x 4, 42 pairs on rich lines, the symmetry (x, y) -> (y, x), and that
rho = -1/a - 1 satisfies rho^3 = rho + 1.  Also loaded by second_identify.py.
Usage: python c11_check.py"""
from fractions import Fraction as F
from itertools import combinations

MIN = [F(1), F(3), F(2)]  # a^3 = -(1 + 3a + 2a^2)

class E:
    __slots__ = ("c",)
    def __init__(s, c):
        c = list(c) + [F(0)] * (3 - len(c))
        s.c = tuple(F(x) for x in c[:3])
    @staticmethod
    def k(x): return x if isinstance(x, E) else E([x])
    def __add__(s, o): o = E.k(o); return E([x + y for x, y in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return E([-x for x in s.c])
    def __sub__(s, o): return s + (-E.k(o))
    def __rsub__(s, o): return E.k(o) - s
    def __mul__(s, o):
        o = E.k(o)
        p = [F(0)] * 5
        for i in range(3):
            for j in range(3):
                p[i + j] += s.c[i] * o.c[j]
        for d in (4, 3):  # reduce a^d = a^(d-3) * a^3
            v = p[d]; p[d] = F(0)
            for i in range(3):
                p[d - 3 + i] -= v * MIN[i]
        return E(p[:3])
    __rmul__ = __mul__
    def iszero(s): return all(x == 0 for x in s.c)
    def inv(s):
        # solve s * x = 1: matrix of multiplication by s
        cols = [(s * E([1 if i == j else 0 for i in range(3)])).c for j in range(3)]
        M = [[cols[j][i] for j in range(3)] + [F(1 if i == 0 else 0)] for i in range(3)]
        for c in range(3):
            piv = next(r for r in range(c, 3) if M[r][c] != 0)
            M[c], M[piv] = M[piv], M[c]
            pv = M[c][c]; M[c] = [x / pv for x in M[c]]
            for r in range(3):
                if r != c and M[r][c] != 0:
                    f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
        return E([M[i][3] for i in range(3)])
    def __truediv__(s, o): return s * E.k(o).inv()
    def key(s): return s.c
    def val(s):
        a = -0.43015970900047
        # refine real root
        for _ in range(60):
            f = a**3 + 2*a*a + 3*a + 1; a -= f / (3*a*a + 4*a + 3)
        return float(s.c[0]) + float(s.c[1]) * a + float(s.c[2]) * a * a

a = E([0, 1]); one = E([1])
q = a * a + 2 * a + 2
P = [(E([0]), E([0])), (one, E([0])), (E([0]), one), (a, E([0])), (E([0]), a), (-one, -q), (-q, -one),
     (q + 1, 2 * a * a + 3 * a + 4), (2 * a * a + 3 * a + 4, q + 1), (-a, a + 1), (a + 1, -a)]

def analyse(pts):
    n = len(pts)
    assert len({(x.key(), y.key()) for x, y in pts}) == n
    dirs = {}
    for i, j in combinations(range(n), 2):
        dx, dy = pts[j][0] - pts[i][0], pts[j][1] - pts[i][1]
        k = ("inf",) if dx.iszero() else (dy / dx).key()
        dirs.setdefault(k, (dx, dy))
    ok, rich = True, []
    for d in dirs.values():
        g = {}
        for i, z in enumerate(pts):
            g.setdefault((d[0] * z[1] - d[1] * z[0]).key(), []).append(i)
        big = [tuple(v) for v in g.values() if len(v) >= 3]
        ok = ok and bool(big)
        rich += big
    return ok and len(dirs) > 1, len(dirs), rich

ok, nd, rich = analyse(P)
print("C11 property", ok, "directions", nd, "rich", len(rich), "sizes", sorted(len(L) for L in rich),
      "pairs on rich lines", sum(len(L) * (len(L) - 1) // 2 for L in rich))
print("rich lines", rich)
print("a^3+2a^2+3a+1 =", (a * a * a + 2 * a * a + 3 * a + 1).c)
rho = None
# a = -1/(1+rho) <=> rho = -1/a - 1 ; check rho^3 = rho + 1 and the float GUESSes exactly
rho = -one / a - 1
print("rho^3-rho-1 =", (rho * rho * rho - rho - 1).c, " rho =", rho.val())
print("q-rho", (q - rho).c, " q+1-rho^3", (q + 1 - rho * rho * rho).c, " 2a^2+3a+4-rho^4", (2 * a * a + 3 * a + 4 - rho * rho * rho * rho).c)
# symmetry (x,y)->(y,x)
S = {(y.key(), x.key()) for x, y in P}
print("swap-symmetric", S == {(x.key(), y.key()) for x, y in P})
for k in range(7, 11):
    good = [T for T in combinations(range(11), k) if analyse([P[i] for i in T])[0]]
    print("subsets of size", k, "with property:", len(good))
print("floats", [(round(x.val(), 6), round(y.val(), 6)) for x, y in P])
