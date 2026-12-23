"""cyclotomic_lib.py: exact arithmetic in Q(zeta_N) (power basis modulo the N-th cyclotomic polynomial),
points of the plane as complex numbers in Q(zeta_N), and an exact richness test; loaded by
construct_second.py and polygonal_second.py."""
import ctypes, sys, itertools, cmath, math
from fractions import Fraction as Fr
import sympy as sp

def low_priority():
    try:
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)  # BELOW_NORMAL
    except Exception:
        pass

class Cyc:
    def __init__(self, N):
        self.N = N
        x = sp.symbols('x'); self.x = x
        ph = sp.Poly(sp.cyclotomic_poly(N, x), x)
        self.phiP = ph
        self.phi = [int(c) for c in reversed(ph.all_coeffs())]   # low -> high, monic
        self.d = len(self.phi) - 1
        self.zero = tuple(Fr(0) for _ in range(self.d))
        self.one = self.red([1])
        self._zp = {}
        self._conjb = [self.red(self._mono(self.N - j if j else 0)) for j in range(self.d)]
        self.zc = cmath.exp(2j * math.pi / N)

    def _mono(self, j):
        c = [0] * (j + 1); c[j] = 1; return c

    def red(self, c):
        c = [Fr(v) for v in c]
        d, phi = self.d, self.phi
        for i in range(len(c) - 1, d - 1, -1):
            a = c[i]
            if a:
                for j in range(d):
                    c[i - d + j] -= a * phi[j]
                c[i] = Fr(0)
        c = c[:d] + [Fr(0)] * max(0, d - len(c))
        return tuple(c)

    def zp(self, j):
        j %= self.N
        if j not in self._zp:
            self._zp[j] = self.red(self._mono(j))
        return self._zp[j]

    def add(self, a, b): return tuple(x + y for x, y in zip(a, b))
    def sub(self, a, b): return tuple(x - y for x, y in zip(a, b))
    def neg(self, a): return tuple(-x for x in a)
    def scal(self, r, a): r = Fr(r); return tuple(r * x for x in a)

    def mul(self, a, b):
        p = [Fr(0)] * (2 * self.d - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        p[i + j] += x * y
        return self.red(p)

    def conj(self, a):
        out = [Fr(0)] * self.d
        for j, x in enumerate(a):
            if x:
                for k, y in enumerate(self._conjb[j]):
                    out[k] += x * y
        return tuple(out)

    def inv(self, a):
        x = self.x
        P = sp.Poly([sp.Rational(v.numerator, v.denominator) for v in reversed(a)], x, domain='QQ')
        I = sp.invert(P, self.phiP)
        co = [Fr(int(c.p), int(c.q)) for c in reversed(sp.Poly(I, x, domain='QQ').all_coeffs())]
        r = self.red(co)
        assert self.mul(r, a) == self.one
        return r

    def div(self, a, b): return self.mul(a, self.inv(b))

    def num(self, a):
        return sum(float(v) * self.zc ** j for j, v in enumerate(a))

    # real-plane geometry with points as complex numbers z = x + i y
    def cross(self, u, v):
        """2i * (u_x v_y - u_y v_x) = conj(u) v - u conj(v); zero iff u, v parallel (or one is 0)."""
        return self.sub(self.mul(self.conj(u), v), self.mul(u, self.conj(v)))

    def iszero(self, a): return not any(a)


def has_property_exact(F, P):
    """Independent exact check from the statement: P non-collinear, and for every pair x != y some line parallel to xy
    holds >= 3 points of P. Uses only cross products (no direction tables)."""
    n = len(P)
    if len(set(P)) != n: return False, 'repeated point'
    cr = lambda a, b, c: F.cross(F.sub(b, a), F.sub(c, a))
    if all(F.iszero(cr(P[0], P[1], P[k])) for k in range(2, n)):
        return False, 'collinear'
    # rich lines: maximal collinear sets with >= 3 points
    rich = []
    seen = set()
    for i, j in itertools.combinations(range(n), 2):
        if (i, j) in seen: continue
        L = [k for k in range(n) if k in (i, j) or F.iszero(cr(P[i], P[j], P[k]))]
        for a, b in itertools.combinations(L, 2): seen.add((a, b))
        if len(L) >= 3: rich.append(L)
    richvec = [F.sub(P[L[1]], P[L[0]]) for L in rich]
    bad = []
    for i, j in itertools.combinations(range(n), 2):
        v = F.sub(P[j], P[i])
        if not any(F.iszero(F.cross(v, w)) for w in richvec):
            bad.append((i, j))
    ndirs = None
    return (not bad), (len(rich), sorted(len(L) for L in rich), bad[:3])


def ndirs_exact(F, P):
    vs = []
    for i, j in itertools.combinations(range(len(P)), 2):
        v = F.sub(P[j], P[i])
        if not any(F.iszero(F.cross(v, w)) for w in vs): vs.append(v)
    return len(vs)


def bary_all(F, P, tri):
    """exact barycentric (beta, gamma) of every point of P w.r.t. ordered triple tri (affine invariant)."""
    A, B, C = (P[t] for t in tri)
    u, w = F.sub(B, A), F.sub(C, A)
    den = F.cross(u, w)
    assert not F.iszero(den)
    di = F.inv(den)
    out = []
    for Z in P:
        z = F.sub(Z, A)
        out.append((F.mul(F.cross(z, w), di), F.mul(F.cross(u, z), di)))
    return out


def num_bary(Pn, tri):
    A, B, C = (Pn[t] for t in tri)
    u, w = B - A, C - A
    cr = lambda a, b: (a.conjugate() * b).imag
    den = cr(u, w)
    if abs(den) < 1e-9: return None
    return [(cr(Z - A, w) / den, cr(u, Z - A) / den) for Z in Pn]


def find_affine_num(Pn, Tn, tol=1e-7):
    """find ordered triple tri of P mapping to the triple (t0,t1,t2) of T (a fixed non-collinear triple) with equal
    barycentric multisets; numeric search only (exact check done separately)."""
    n = len(Pn)
    if n != len(Tn): return None
    T0 = None
    for tri in itertools.permutations(range(n), 3):
        b = num_bary(Tn, tri)
        if b is not None: T0 = tri; tb = sorted((round(x, 6), round(y, 6)) for x, y in b); break
    for tri in itertools.permutations(range(n), 3):
        b = num_bary(Pn, tri)
        if b is None: continue
        if sorted((round(x, 6), round(y, 6)) for x, y in b) == tb:
            return tri, T0
    return None


def affine_equiv_exact(F, P, T, triP, triT):
    bp = bary_all(F, P, triP); bt = bary_all(F, T, triT)
    return sorted(bp) == sorted(bt)


# ---------------- known examples, built directly in Q(zeta_N) as complex numbers ----------------
def known(F):
    N = F.N; out = {}
    i_ = F.zp(N // 4) if N % 4 == 0 else None
    def pt(x, y):  # x, y in Q(zeta) real elements
        return F.add(x, F.mul(i_, y))
    R = lambda r: F.scal(r, F.one)
    # S7: triangle 0, 1, i
    if i_ is not None:
        A, B, C = R(0), F.one, i_
        mid = lambda p, q: F.scal(Fr(1, 2), F.add(p, q))
        out['S7'] = [A, B, C, mid(A, B), mid(B, C), mid(A, C), F.scal(Fr(1, 3), F.add(F.add(A, B), C))]
    if N % 12 == 0 and i_ is not None:   # X13, X12: sqrt3 = zeta_12 + zeta_12^-1
        s3 = F.add(F.zp(N // 12), F.zp(-N // 12))
        s = F.mul(s3, R(Fr(1, 3)))      # 1/sqrt3
        one = F.one
        trip = set()
        base = [(one, R(0), R(0)), (R(Fr(1, 3)), R(Fr(1, 3)), R(Fr(1, 3)))]
        for t in [(F.sub(one, F.scal(2, s)), s, s), (F.sub(F.scal(2, s), one), F.sub(one, s), F.sub(one, s)),
                  (F.scal(Fr(1, 2), F.sub(one, s)), F.scal(Fr(1, 2), F.sub(one, s)), s)] + base:
            for pm in itertools.permutations(t): trip.add(pm)
        A, B, C = R(0), F.one, i_
        X13 = [F.add(F.mul(b[1], B), F.mul(b[2], C)) for b in trip]
        cen = F.scal(Fr(1, 3), F.add(B, C))
        out['X13'] = X13
        out['X12'] = [p for p in X13 if p != cen]
    if N % 5 == 0:   # S11, E9 from the regular pentagon
        V = [F.zp(j * N // 5) for j in range(5)]
        def meet(p1, p2, p3, p4):
            d1, d2 = F.sub(p2, p1), F.sub(p4, p3)
            t = F.div(F.cross(F.sub(p3, p1), d2), F.cross(d1, d2))
            return F.add(p1, F.mul(t, d1))
        inner = [meet(V[j], V[(j + 2) % 5], V[(j + 1) % 5], V[(j + 4) % 5]) for j in range(5)]
        O = R(0)
        out['S11'] = V + inner + [O]
        part = [p for p in inner if F.iszero(F.cross(V[0], p))]
        assert len(part) == 1
        out['E9'] = [p for p in out['S11'] if p != V[0] and p != part[0]]
    return out
