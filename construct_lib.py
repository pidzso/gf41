"""construct_lib.py: exact number-field arithmetic Q[x]/(m), the nine rigid sets, richness test and the
incidence structure of a set with its points at infinity; loaded by construct_first.py and
polygonal_first.py."""
from fractions import Fraction as Fr
import itertools

class NF:
    def __init__(self, m, name="K", approx=None):
        # m: list of Fractions, monic, low degree first (m[-1] == 1)
        self.m = [Fr(c) for c in m]; self.d = len(m) - 1; self.name = name; self.approx = approx
        assert self.m[-1] == 1
    def __call__(self, *c):
        c = [Fr(v) for v in c] + [Fr(0)] * (self.d - len(c)); return El(self, tuple(c[:self.d]))
    def gen(self): return self(0, 1) if self.d > 1 else self(0)

def _pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return r
def _pmod(a, m):
    a = list(a); d = len(m) - 1
    for k in range(len(a) - 1, d - 1, -1):
        c = a[k]
        if c:
            for j in range(d + 1): a[k - d + j] -= c * m[j]
    return a[:d] + [Fr(0)] * max(0, d - len(a))
def _trim(a):
    a = list(a)
    while a and a[-1] == 0: a.pop()
    return a
def _pdivmod(a, b):
    a = _trim(a); b = _trim(b); q = [Fr(0)] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and a:
        c = a[-1] / b[-1]; k = len(a) - len(b); q[k] = c
        for j in range(len(b)): a[k + j] -= c * b[j]
        a = _trim(a)
    return q, a

class El:
    __slots__ = ("K", "c")
    def __init__(self, K, c): self.K = K; self.c = c
    def _co(self, o): return o if isinstance(o, El) else self.K(o)
    def __add__(s, o): o = s._co(o); return El(s.K, tuple(a + b for a, b in zip(s.c, o.c)))
    __radd__ = __add__
    def __sub__(s, o): o = s._co(o); return El(s.K, tuple(a - b for a, b in zip(s.c, o.c)))
    def __rsub__(s, o): return s._co(o) - s
    def __neg__(s): return El(s.K, tuple(-a for a in s.c))
    def __mul__(s, o):
        o = s._co(o)
        if s.K.d == 1: return El(s.K, (s.c[0] * o.c[0],))
        return El(s.K, tuple(_pmod(_pmul(s.c, o.c), s.K.m)))
    __rmul__ = __mul__
    def inv(s):
        assert not s.iszero(), "division by zero"
        if s.K.d == 1: return El(s.K, (1 / s.c[0],))
        # extended Euclid: find u with u*a = 1 mod m
        r0, r1 = list(s.K.m), _trim(s.c); u0, u1 = [Fr(0)], [Fr(1)]
        while len(r1) > 1:
            q, r = _pdivmod(r0, r1)
            r0, r1 = r1, r
            u0, u1 = u1, [x - y for x, y in itertools.zip_longest(u0, _pmul(q, u1), fillvalue=Fr(0))]
        c = r1[0]; u = [x / c for x in u1]
        return El(s.K, tuple(_pmod(u + [Fr(0)] * s.K.d, s.K.m)))
    def __truediv__(s, o): return s * s._co(o).inv()
    def __rtruediv__(s, o): return s._co(o) * s.inv()
    def iszero(s): return all(a == 0 for a in s.c)
    def __eq__(s, o): return (s - o).iszero()
    def __hash__(s): return hash(s.c)
    def f(s):
        x = s.K.approx if s.K.approx is not None else 0.0
        return float(sum(float(a) * x ** i for i, a in enumerate(s.c)))
    def __repr__(s): return f"{[str(a) for a in s.c]}"

# ---------- fields (approx = the real embedding used for floats)
Q1 = NF([0, 1], "Q", 0.0)
K5 = NF([-5, 0, 1], "Q(sqrt5)", 5 ** 0.5)
K2 = NF([-2, 0, 1], "Q(sqrt2)", 2 ** 0.5)
K3 = NF([-3, 0, 1], "Q(sqrt3)", 3 ** 0.5)
_a = -0.4301597090019467
K23 = NF([1, 3, 2, 1], "Q(a), a^3+2a^2+3a+1=0", _a)

def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def det(u, v): return u[0] * v[1] - u[1] * v[0]

# ---------- the examples
def examples():
    E = {}
    K = Q1
    E["S7"] = [(K(a), K(b)) for a, b in [(0, 0), (1, 0), (0, 1), (Fr(1, 2), 0), (0, Fr(1, 2)), (Fr(1, 2), Fr(1, 2)), (Fr(1, 3), Fr(1, 3))]]
    # pentagon frame: V regular pentagon under the order-5 linear map R
    K = K5; s5 = K.gen(); phi = (1 + s5) / 2; t = phi - 1
    def Rv(v): return (-v[1], v[0] + t * v[1])
    V = [(K(1), K(0))]
    for _ in range(4): V.append(Rv(V[-1]))
    def meet(p1, p2, p3, p4):
        d1 = sub(p2, p1); d2 = sub(p4, p3); tt = det(sub(p3, p1), d2) / det(d1, d2)
        return (p1[0] + tt * d1[0], p1[1] + tt * d1[1])
    inner = [meet(V[i], V[(i + 2) % 5], V[(i + 1) % 5], V[(i + 4) % 5]) for i in range(5)]
    O = (K(0), K(0))
    S11 = V + inner + [O]; E["S11"] = S11
    part = [p for p in inner if det(V[0], p).iszero()][0]
    E["E9"] = [p for p in S11 if p != V[0] and p != part]
    sc = [((1, 0), (0, 0)), ((0, 0), (1, 0)), ((Fr(-3, 2), Fr(1, 2)), (0, 0)), ((0, 0), (Fr(-3, 2), Fr(1, 2))), ((Fr(3, 2), Fr(-1, 2)), (2, -1)), ((-2, 1), (-2, 1)), ((2, -1), (Fr(3, 2), Fr(-1, 2))), ((0, 0), (0, 0)), ((Fr(-3, 4), Fr(1, 4)), (Fr(-3, 4), Fr(1, 4))), ((Fr(-7, 2), Fr(3, 2)), (Fr(-11, 2), Fr(5, 2))), ((Fr(7, 4), Fr(-3, 4)), (Fr(7, 4), Fr(-3, 4))), ((Fr(-11, 2), Fr(5, 2)), (Fr(-7, 2), Fr(3, 2)))]
    E["E12"] = [(K(*a), K(*b)) for a, b in sc]
    K = K2; r = K.gen()
    E["E10"] = [(K(0), K(0)), (K(1), K(0)), (K(0), K(1)), (K(1), K(1)), (K(-1), K(1)), (r / 2, K(1)), (K(1), 1 + r),
                (-1 - r, -1 - r), (r - 1, 1 - r), (3 - 2 * r, r - 1)]
    def Pq2(lst): return [(K(Fr(a), Fr(b)), K(Fr(c), Fr(dd))) for (a, b), (c, dd) in lst]
    E["Y14"] = Pq2([(("1", "0"), ("0", "0")), (("-1", "0"), ("0", "1")), (("-1", "0"), ("0", "0")), (("1", "-1"), ("1", "0")),
           (("1", "-1"), ("2", "-1")), (("0", "-1/2"), ("0", "1/2")), (("-1", "0"), ("1", "0")), (("0", "-1/2"), ("1", "0")),
           (("-1", "1/2"), ("0", "1/2")), (("-3/7", "-1/7"), ("2/7", "3/7")), (("-1/7", "-2/7"), ("4/7", "1/7")),
           (("1", "-1"), ("-2", "2")), (("-5", "3"), ("-2", "2")), (("-1/2", "0"), ("0", "1/2"))])
    K = K3; s = K(0, Fr(1, 3))
    bary = {(K(1), K(0), K(0)), (K(0), K(1), K(0)), (K(0), K(0), K(1)), (K(Fr(1, 3)), K(Fr(1, 3)), K(Fr(1, 3)))}
    for tpl in ((1 - 2 * s, s, s), (2 * s - 1, 1 - s, 1 - s), ((1 - s) / 2, (1 - s) / 2, s)):
        bary |= set(itertools.permutations(tpl))
    X13 = sorted([(b[1], b[2]) for b in bary], key=lambda p: (p[0].f(), p[1].f()))
    E["X13"] = X13
    cen = (K(Fr(1, 3)), K(Fr(1, 3)))
    E["X12"] = [p for p in X13 if p != cen]
    K = K23; a = K.gen(); q = a * a + 2 * a + 2; rr = 2 * a * a + 3 * a + 4
    E["C11"] = [(K(0), K(0)), (K(1), K(0)), (K(0), K(1)), (a, K(0)), (K(0), a), (K(-1), -q), (-q, K(-1)), (q + 1, rr), (rr, q + 1), (-a, a + 1), (a + 1, -a)]
    for k, P in E.items(): assert len(set(P)) == len(P), k
    return E

# ---------- property and structure
def dirkey(d):
    dx, dy = d
    if dx.iszero(): return ("inf",)
    return ("s", (dy / dx).c)

def lines_of(P):
    """all lines spanned by P: dict frozenset(indices) -> direction vector"""
    n = len(P); out = {}
    for i, j in itertools.combinations(range(n), 2):
        d = sub(P[j], P[i])
        S = frozenset(k for k in range(n) if det(d, sub(P[k], P[i])).iszero())
        if S not in out: out[S] = d
    return out

def structure(P):
    """returns dict: lines (frozensets), rich lines, direction classes {dirkey: [lines]}, property flag, pair->dirkey"""
    L = lines_of(P)
    dirs = {}
    for S, d in L.items(): dirs.setdefault(dirkey(d), []).append(S)
    rich = [S for S in L if len(S) >= 3]
    ok = len(L) > 1 and all(any(len(S) >= 3 for S in ls) for ls in dirs.values())
    return dict(lines=L, rich=rich, dirs=dirs, ok=ok)

def has_property(P): return structure(P)["ok"]

def pd_incidence(P):
    """the configuration P + D (D = directions as points at infinity), lines with >= 2 of its points.
    returns (npoints, list of lines as frozensets of point ids); P ids 0..n-1, D ids n.., line at infinity included"""
    st = structure(P); n = len(P); dk = list(st["dirs"]); did = {k: n + i for i, k in enumerate(dk)}
    lines = []
    for S, d in st["lines"].items(): lines.append(frozenset(S) | {did[dirkey(d)]})
    # lines through a single point of P with a direction in D
    for p in range(n):
        for k, ls in st["dirs"].items():
            if not any(p in S for S in ls): lines.append(frozenset({p, did[k]}))
    if len(dk) >= 2: lines.append(frozenset(did.values()))
    return n + len(dk), lines, dk

def tvector(npts, lines):
    from collections import Counter
    c = Counter(len(S) for S in lines)
    # points on no line with another? every pair of points lies on exactly one line (check)
    return dict(sorted(c.items()))

def simplicial_info(npts, lines):
    """dual arrangement: npts lines, a vertex of multiplicity k for every k-point line. Simplicial iff 3 f2 == 2 f1."""
    t = tvector(npts, lines); f0 = sum(t.values()); f1 = sum(k * v for k, v in t.items()); f2 = f1 - f0 + 1
    return t, f0, f1, f2, 3 * f2 == 2 * f1

def affine_maps(A, B, first_only=True):
    A = list(A); Bs = set(B)
    if len(A) != len(Bs): return []
    tri = next(t for t in itertools.combinations(A, 3) if not det(sub(t[1], t[0]), sub(t[2], t[0])).iszero())
    p0, p1, p2 = tri; u1, u2 = sub(p1, p0), sub(p2, p0); D = det(u1, u2)
    co = [(det(sub(p, p0), u2) / D, det(u1, sub(p, p0)) / D) for p in A]
    out = []
    for q0, q1, q2 in itertools.permutations(list(Bs), 3):
        w1, w2 = sub(q1, q0), sub(q2, q0)
        if det(w1, w2).iszero(): continue
        if all((q0[0] + c[0] * w1[0] + c[1] * w2[0], q0[1] + c[0] * w1[1] + c[1] * w2[1]) in Bs for c in co):
            out.append((q0, q1, q2))
            if first_only: return out
    return out
