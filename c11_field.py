"""c11_field.py: exact arithmetic in the cubic field Q(a), a^3 + 2a^2 + 3a + 1 = 0 (a real), plane geometry and
the coordinates of C_11; loaded by c11_extensions.py and c11_closure.py."""
from math import gcd
import itertools
import mpmath as mp
mp.mp.dps = 40
AREAL = mp.findroot(lambda t: t**3 + 2*t**2 + 3*t + 1, mp.mpf("-0.43"))

def nz(c0, c1, c2, d):
    if d < 0: c0, c1, c2, d = -c0, -c1, -c2, -d
    g = gcd(gcd(gcd(c0, c1), c2), d)
    if g > 1: c0 //= g; c1 //= g; c2 //= g; d //= g
    if c0 == 0 and c1 == 0 and c2 == 0: return ZERO
    return (c0, c1, c2, d)

ZERO = (0, 0, 0, 1)
ONE = (1, 0, 0, 1)
A = (0, 1, 0, 1)
def E(c0, c1=0, c2=0, d=1): return nz(c0, c1, c2, d)
def add(x, y): return nz(x[0]*y[3] + y[0]*x[3], x[1]*y[3] + y[1]*x[3], x[2]*y[3] + y[2]*x[3], x[3]*y[3])
def sub(x, y): return nz(x[0]*y[3] - y[0]*x[3], x[1]*y[3] - y[1]*x[3], x[2]*y[3] - y[2]*x[3], x[3]*y[3])
def neg(x): return (-x[0], -x[1], -x[2], x[3]) if x != ZERO else ZERO
def _mulv(x, y):
    p0 = x[0]*y[0]; p1 = x[0]*y[1] + x[1]*y[0]; p2 = x[0]*y[2] + x[1]*y[1] + x[2]*y[0]
    p3 = x[1]*y[2] + x[2]*y[1]; p4 = x[2]*y[2]
    return (p0 - p3 + 2*p4, p1 - 3*p3 + 5*p4, p2 - 2*p3 + p4)
def mul(x, y):
    v = _mulv(x, y); return nz(v[0], v[1], v[2], x[3]*y[3])
def inv(x):
    X = (x[0], x[1], x[2])
    c0 = X; c1 = _mulv(X, (0, 1, 0)); c2 = _mulv(X, (0, 0, 1))
    M = [[c0[i], c1[i], c2[i]] for i in range(3)]  # M y = x*y
    det = (M[0][0]*(M[1][1]*M[2][2] - M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2] - M[1][2]*M[2][0])
           + M[0][2]*(M[1][0]*M[2][1] - M[1][1]*M[2][0]))
    assert det != 0
    # first column of adj(M): cofactors C00, C01, C02 transposed -> y = adj(M) e0 / det
    y0 = M[1][1]*M[2][2] - M[1][2]*M[2][1]
    y1 = -(M[1][0]*M[2][2] - M[1][2]*M[2][0])
    y2 = M[1][0]*M[2][1] - M[1][1]*M[2][0]
    r = nz(y0 * x[3], y1 * x[3], y2 * x[3], det)
    assert mul(r, x) == ONE
    return r
def div(x, y): return mul(x, inv(y))
def iszero(x): return x[0] == 0 and x[1] == 0 and x[2] == 0
def fl(x): return (x[0] + x[1]*AREAL + x[2]*AREAL**2) / x[3]
def sign(x):
    if iszero(x): return 0
    v = fl(x); assert abs(v) > mp.mpf(10)**-30, "sign undecided at 40 digits"
    return 1 if v > 0 else -1

def vadd(p, q): return (add(p[0], q[0]), add(p[1], q[1]))
def vsub(p, q): return (sub(p[0], q[0]), sub(p[1], q[1]))
def vmul(t, p): return (mul(t, p[0]), mul(t, p[1]))
O = (ZERO, ZERO)
def eucl(p): return (float(fl(p[0])), float(fl(p[1])))

INF = ("inf",)
def dirkey(d):
    if iszero(d[0]): return INF
    return div(d[1], d[0])
def linekey(p, dk):
    if dk == INF: return (INF, p[0])
    return (dk, sub(p[1], mul(dk, p[0])))
def line_through(p, q): return linekey(p, dirkey(vsub(q, p)))
def meet(L1, L2):
    (s1, c1), (s2, c2) = L1, L2
    if s1 == s2: return None
    if s1 == INF: x = c1; return (x, add(mul(s2, x), c2))
    if s2 == INF: x = c2; return (x, add(mul(s1, x), c1))
    x = div(sub(c2, c1), sub(s1, s2))
    return (x, add(mul(s1, x), c1))
def spanned_lines(P):
    P = list(P); L = {}
    for i, j in itertools.combinations(range(len(P)), 2):
        L.setdefault(line_through(P[i], P[j]), set()).update((i, j))
    return L
def collinear(P):
    P = list(P)
    if len(P) < 3: return True
    k = line_through(P[0], P[1])
    return all(linekey(x, k[0]) == k for x in P)
def has_property(P):
    P = list(set(P))
    if collinear(P): return (False, 1)
    dirs = {dirkey(vsub(y, x)) for x, y in itertools.combinations(P, 2)}
    ok = True
    for dk in dirs:
        cnt = {}
        for x in P:
            k = linekey(x, dk); cnt[k] = cnt.get(k, 0) + 1
        if max(cnt.values()) < 3: ok = False
    return (ok, len(dirs))
def affmap(tri, trib):
    (p0, p1, p2), (q0, q1, q2) = tri, trib
    u1, u2 = vsub(p1, p0), vsub(p2, p0); w1, w2 = vsub(q1, q0), vsub(q2, q0)
    det = sub(mul(u1[0], u2[1]), mul(u1[1], u2[0]))
    if iszero(det): return None
    idet = inv(det)
    def f(p):
        d = vsub(p, p0)
        s_ = mul(sub(mul(d[0], u2[1]), mul(d[1], u2[0])), idet)
        t_ = mul(sub(mul(u1[0], d[1]), mul(u1[1], d[0])), idet)
        return vadd(q0, vadd(vmul(s_, w1), vmul(t_, w2)))
    return f
def invariants(S):
    S = list(S); L = spanned_lines(S)
    prof = sorted(len(v) for v in L.values() if len(v) >= 3)
    return (len(S), len({k[0] for k in L}), tuple(prof))

def fe(e):
    c0, c1, c2, d = e
    s = f"{c0}{c1:+d}a{c2:+d}a2"
    return s if d == 1 else f"({s})/{d}"
def fmt_pt(p): return f"[{fe(p[0])}, {fe(p[1])}]"
import re
def parse_el(s):
    s = s.strip()
    m = re.fullmatch(r"\((-?\d+)([+-]\d+)a([+-]\d+)a2\)/(\d+)", s)
    if m: return E(int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)))
    m = re.fullmatch(r"(-?\d+)([+-]\d+)a([+-]\d+)a2", s)
    return E(int(m.group(1)), int(m.group(2)), int(m.group(3)))
def parse_pt(s):
    a_, b_ = s.strip()[1:-1].split(",")
    return (parse_el(a_), parse_el(b_))

def c11():
    """C11 in the coordinates of Section 6.1: q = a^2+2a+2, r = 2a^2+3a+4."""
    q = E(2, 2, 1); r = E(4, 3, 2); a = A; one = ONE; z = ZERO
    return [(z, z), (one, z), (z, one), (a, z), (z, a), (neg(one), neg(q)), (neg(q), neg(one)),
            (add(q, one), r), (r, add(q, one)), (neg(a), add(a, one)), (add(a, one), neg(a))]

if __name__ == "__main__":
    a = A
    assert add(add(add(mul(a, mul(a, a)), mul(E(2), mul(a, a))), mul(E(3), a)), ONE) == ZERO
    import random
    random.seed(1)
    for _ in range(300):
        x = E(*[random.randint(-9, 9) for _ in range(3)], random.randint(1, 5))
        y = E(*[random.randint(-9, 9) for _ in range(3)], random.randint(1, 5))
        assert abs(fl(mul(x, y)) - fl(x)*fl(y)) < 1e-25
        if not iszero(x): assert mul(x, inv(x)) == ONE
    P = c11()
    print("field self-test ok; a =", mp.nstr(AREAL, 20))
    print("C11 property, directions:", has_property(P))
