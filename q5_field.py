"""q5_field.py: exact arithmetic in Q(sqrt5) and plane geometry (directions, lines, richness test), loaded by
q5_lib.py, family_lib.py and family_extensions.py."""
from math import gcd, cos, sin, pi, sqrt
import itertools

def nz(a, b, d):
    if d < 0: a, b, d = -a, -b, -d
    g = gcd(gcd(a, b), d)
    if g > 1: a //= g; b //= g; d //= g
    if a == 0 and b == 0: return ZERO
    return (a, b, d)

ZERO = (0, 0, 1)
ONE = (1, 0, 1)
def E(a, b=0, d=1): return nz(a, b, d)
def add(x, y): return nz(x[0] * y[2] + y[0] * x[2], x[1] * y[2] + y[1] * x[2], x[2] * y[2])
def sub(x, y): return nz(x[0] * y[2] - y[0] * x[2], x[1] * y[2] - y[1] * x[2], x[2] * y[2])
def neg(x): return (-x[0], -x[1], x[2]) if x != ZERO else ZERO
def mul(x, y): return nz(x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0], x[2] * y[2])
def inv(x):
    n = x[0] * x[0] - 5 * x[1] * x[1]
    assert n != 0
    return nz(x[2] * x[0], -x[2] * x[1], n)
def div(x, y): return mul(x, inv(y))
def iszero(x): return x[0] == 0 and x[1] == 0
def sign(x):
    a, b = x[0], x[1]
    if a >= 0 and b >= 0: return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0: return -1
    # opposite signs: compare a^2 with 5 b^2
    if a > 0: return 1 if a * a > 5 * b * b else -1
    return 1 if 5 * b * b > a * a else -1
def conj(x): return (x[0], -x[1], x[2]) if x != ZERO else ZERO
def fl(x): return (x[0] + x[1] * sqrt(5)) / x[2]

PHI = E(1, 1, 2); IPHI = E(-1, 1, 2)  # phi, 1/phi = phi - 1
COS72 = E(-1, 1, 4)

def vadd(p, q): return (add(p[0], q[0]), add(p[1], q[1]))
def vsub(p, q): return (sub(p[0], q[0]), sub(p[1], q[1]))
def vmul(t, p): return (mul(t, p[0]), mul(t, p[1]))
def vconj(p): return (conj(p[0]), conj(p[1]))
O = (ZERO, ZERO)

def pentagon():
    v = [(ONE, ZERO), (ZERO, ONE)]
    for k in range(1, 4): v.append(vsub(vmul(IPHI, v[k]), v[k - 1]))
    assert vsub(vmul(IPHI, v[4]), v[3]) == v[0]
    return v

def r2(p):
    """exact squared Euclidean norm with v0=(1,0), v1=(cos72, sin72): a^2 + b^2 + 2ab cos72"""
    a, b = p
    return add(add(mul(a, a), mul(b, b)), mul(mul(E(2), COS72), mul(a, b)))
def within(p, R2):  # R2 = (num, den) rational; exact test |p|^2 <= num/den
    return sign(sub(E(R2[0], 0, R2[1]), r2(p))) >= 0
def eucl(p):
    a, b = fl(p[0]), fl(p[1])
    return (a + b * cos(2 * pi / 5), b * sin(2 * pi / 5))

def rot(p):  # rotation by 72 degrees in the frame (maps v_k -> v_{k+1})
    return (neg(p[1]), add(p[0], mul(IPHI, p[1])))
def refl(p):  # reflection fixing v0, swapping v1 <-> v4
    v4 = pentagon()[4]
    return (add(p[0], mul(p[1], v4[0])), mul(p[1], v4[1]))

INF = ("inf",)
def dirkey(d):
    if iszero(d[0]): return INF
    return div(d[1], d[0])
def linekey(p, dk):
    if dk == INF: return (INF, p[0])
    return (dk, sub(p[1], mul(dk, p[0])))
def line_through(p, q):
    return linekey(p, dirkey(vsub(q, p)))
def meet(L1, L2):
    """intersection point of two lines given by keys (dk, c); None if parallel"""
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
    k = line_through(P[0], P[1]) if P[0] != P[1] else None
    return all(linekey(x, k[0]) == k for x in P)

def has_property(P):
    """independent checker: returns (ok, ndirs). Reads only the point list."""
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

def eleven():
    v = pentagon()
    inner = set()
    diags = [line_through(v[i], v[(i + 2) % 5]) for i in range(5)]
    for a, b in itertools.combinations(diags, 2):
        X = meet(a, b)
        if X is not None and X not in v: inner.add(X)
    assert len(inner) == 5
    return v + sorted(inner, key=lambda p: (round(eucl(p)[0], 9), round(eucl(p)[1], 9))) + [O]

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
    """affine invariants used to prune equivalence tests: size, #directions, sorted rich-line profile"""
    S = list(S); L = spanned_lines(S)
    prof = sorted(len(v) for v in L.values() if len(v) >= 3)
    return (len(S), len({k[0] for k in L}), tuple(prof))

def affeq(A, B):
    A = list(A); Bs = frozenset(B)
    if len(A) != len(Bs): return False
    tri = next(t for t in itertools.combinations(A, 3) if not collinear(list(t)))
    for tb in itertools.permutations(list(Bs), 3):
        f = affmap(tri, tb)
        if f and frozenset(f(p) for p in A) == Bs: return True
    return False

if __name__ == "__main__":
    S11 = eleven()
    print("S11", has_property(S11))
    A, B, C = (E(0), E(0)), (E(6), E(0)), (E(0), E(6))
    mid = lambda p, q: vmul(E(1, 0, 2), vadd(p, q))
    S7 = [A, B, C, mid(A, B), mid(B, C), mid(A, C), (E(2), E(2))]
    print("S7", has_property(S7))
    assert frozenset(map(rot, S11)) == frozenset(S11) and frozenset(map(refl, S11)) == frozenset(S11)
    # negative sanity: a 3x3 grid lacks the property? (diagonal directions with knight moves)
    G = [(E(i), E(j)) for i in range(3) for j in range(3)]
    print("3x3 grid", has_property(G))
    print("affeq S11 vs rotated", affeq(S11, list(map(rot, S11))), "S7 vs S11[:7]", affeq(S7, S11[:7]))
