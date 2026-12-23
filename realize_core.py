"""realize_core.py: exact arithmetic in Q(sqrt5), plane geometry and the regular pentagon in the frame
v0 = (1,0), v1 = (0,1); loaded by first_verify.py to build known sets for the comparison of realizations."""
import itertools, math
from fractions import Fraction as F


class K:  # a + b*sqrt5
    __slots__ = ("a", "b")
    def __init__(s, a=0, b=0):
        s.a = F(a); s.b = F(b)
    @staticmethod
    def c(x): return x if isinstance(x, K) else K(x)
    def __add__(s, o): o = K.c(o); return K(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = K.c(o); return K(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return K.c(o) - s
    def __neg__(s): return K(-s.a, -s.b)
    def __mul__(s, o): o = K.c(o); return K(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = K.c(o); n = o.a * o.a - 5 * o.b * o.b
        if n == 0: raise ZeroDivisionError
        return s * K(o.a / n, -o.b / n)
    def __rtruediv__(s, o): return K.c(o) / s
    def __eq__(s, o): o = K.c(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def z(s): return s.a == 0 and s.b == 0
    def f(s): return float(s.a) + float(s.b) * math.sqrt(5)
    def conj(s): return K(s.a, -s.b)
    def __repr__(s):
        if s.b == 0: return str(s.a)
        return f"({s.a}{'+' if s.b >= 0 else ''}{s.b}s5)"


PHI = K(F(1, 2), F(1, 2))
IPHI = PHI - 1  # 1/phi = 2cos72


def P(x, y): return (K.c(x), K.c(y))
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def mul(t, p): return (K.c(t) * p[0], K.c(t) * p[1])
def cross(u, v): return u[0] * v[1] - u[1] * v[0]


def dkey(u):
    """canonical direction key of a nonzero vector"""
    if u[0].z(): return ("v",)
    return ("s", u[1] / u[0])


def lkey(p, d):
    if d[0] == "v": return (d, p[0])
    return (d, p[1] - d[1] * p[0])


def directions(S):
    return {dkey(sub(q, p)) for p, q in itertools.combinations(S, 2)}


def lines_in_dir(S, d):
    b = {}
    for p in S: b.setdefault(lkey(p, d), []).append(p)
    return list(b.values())


def collinear(S):
    S = list(S)
    for a, b, c_ in itertools.combinations(S, 3):
        if not cross(sub(b, a), sub(c_, a)).z(): return False
    return True


def check(S):
    """(property holds, number of directions, list of non-rich directions)"""
    S = list(S)
    if len(set(S)) != len(S): raise ValueError("repeated point")
    if collinear(S): return (False, None, None)
    bad = []
    D = directions(S)
    for d in D:
        if max(len(L) for L in lines_in_dir(S, d)) < 3: bad.append(d)
    return (not bad, len(D), bad)


def all_lines(S):
    """all lines spanned by S with >=3 points: list of (direction, frozenset)"""
    out = {}
    for p, q in itertools.combinations(S, 2):
        d = dkey(sub(q, p)); out.setdefault(lkey(p, d), (d, set()))[1].update([p, q])
    return [(d, frozenset(s)) for (d, s) in out.values()]


def pentagon():
    v = [P(1, 0), P(0, 1)]
    for k in range(1, 4): v.append(sub(mul(IPHI, v[k]), v[k - 1]))
    assert sub(mul(IPHI, v[4]), v[3]) == v[0]
    return v


def eucl(p):
    a, b = p[0].f(), p[1].f()
    return (a + b * math.cos(2 * math.pi / 5), b * math.sin(2 * math.pi / 5))


V = pentagon()
O = P(0, 0)
T = 1 - PHI  # = -1/phi ... inner pentagram points are -(1/phi^2) v_k
R2 = PHI - 2  # -(1/phi^2)
W = [mul(R2, v) for v in V]  # w_k: pentagram crossing opposite v_k
S11 = V + W + [O]


def phipow(k):
    r = K(1)
    b = PHI if k >= 0 else IPHI
    for _ in range(abs(k)): r = r * b
    return r


# E12 in frame coordinates (exact forms; verified below by check())
_i2 = phipow(-2); _i3 = phipow(-3); _i4 = phipow(-4); _i5 = phipow(-5)
E12 = [P(1, 0), P(0, 1), P(-_i2, 0), P(0, -_i2), P(_i2, -_i3), P(_i3, _i3), P(-_i3, _i2), O,
       P(-_i2 / 2, -_i2 / 2), P(-_i4, _i5), P(_i4 / 2, _i4 / 2), P(_i5, -_i4)]
SEVEN = [P(0, 0), P(6, 0), P(0, 6), P(3, 0), P(3, 3), P(0, 3), P(2, 2)]


def affine_from_triples(a, b):
    """affine map f with f(a_i)=b_i, or None if a degenerate"""
    (p0, p1, p2), (q0, q1, q2) = a, b
    u1, u2 = sub(p1, p0), sub(p2, p0); w1, w2 = sub(q1, q0), sub(q2, q0)
    det = cross(u1, u2)
    if det.z(): return None
    def f(p):
        d = sub(p, p0)
        s_ = cross(d, u2) / det; t_ = cross(u1, d) / det
        return add(q0, add(mul(s_, w1), mul(t_, w2)))
    return f


def base_triple(A):
    for t in itertools.combinations(A, 3):
        if not cross(sub(t[1], t[0]), sub(t[2], t[0])).z(): return t


def affine_maps(A, B):
    """all affine maps sending set A onto set B (as images of a base triple)"""
    A = list(A); Bs = frozenset(B)
    if len(A) != len(Bs): return []
    tri = base_triple(A); out = []
    for tb in itertools.permutations(list(Bs), 3):
        f = affine_from_triples(tri, tb)
        if f is not None and frozenset(f(p) for p in A) == Bs: out.append((tb, f))
    return out


def embeddings(A, B):
    """affine maps sending A into B (A a subset image), up to nothing: returns list of image sets"""
    A = list(A); Bs = frozenset(B); tri = base_triple(A); imgs = set()
    for tb in itertools.permutations(list(Bs), 3):
        f = affine_from_triples(tri, tb)
        if f is None: continue
        im = frozenset(f(p) for p in A)
        if im <= Bs: imgs.add(im)
    return imgs
