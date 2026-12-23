"""number_field.py: exact arithmetic in Q[x]/(f) with Fractions, plane geometry (directions, rich lines,
richness test, affine maps between point sets), loaded by rigid_table.py."""
from fractions import Fraction as Fr
import itertools
from collections import Counter


class NF:
    def __init__(self, f):  # f: list of Fractions low->high, degree k
        lc = Fr(f[-1])
        self.f = [Fr(c) / lc for c in f]
        self.k = len(f) - 1

    def __call__(self, *c):
        c = [Fr(x) for x in c] + [Fr(0)] * (self.k - len(c))
        return E(self, tuple(c[:self.k]))


class E:
    __slots__ = ('K', 'c')

    def __init__(self, K, c):
        self.K, self.c = K, c

    def _co(self, o):
        if isinstance(o, E):
            return o
        return self.K(o)

    def __add__(self, o):
        o = self._co(o); return E(self.K, tuple(a + b for a, b in zip(self.c, o.c)))
    __radd__ = __add__

    def __neg__(self):
        return E(self.K, tuple(-a for a in self.c))

    def __sub__(self, o):
        return self + (-self._co(o))

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        o = self._co(o); k = self.K.k
        r = [Fr(0)] * (2 * k)
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    if b:
                        r[i + j] += a * b
        f = self.K.f
        for d in range(2 * k - 1, k - 1, -1):
            if r[d]:
                t = r[d]
                for i in range(k + 1):
                    r[d - k + i] -= t * f[i]
        return E(self.K, tuple(r[:k]))
    __rmul__ = __mul__

    def __pow__(self, e):
        r = self.K(1)
        for _ in range(e):
            r = r * self
        return r

    def inv(self):
        k = self.K.k
        # matrix of multiplication by self
        cols = []
        for i in range(k):
            b = [0] * k; b[i] = 1
            cols.append((self * self.K(*b)).c)
        M = [[cols[j][i] for j in range(k)] + [Fr(1 if i == 0 else 0)] for i in range(k)]
        for c in range(k):
            p = next(r for r in range(c, k) if M[r][c] != 0)
            M[c], M[p] = M[p], M[c]
            pv = M[c][c]
            M[c] = [x / pv for x in M[c]]
            for r in range(k):
                if r != c and M[r][c] != 0:
                    t = M[r][c]
                    M[r] = [x - t * y for x, y in zip(M[r], M[c])]
        return E(self.K, tuple(M[i][k] for i in range(k)))

    def __truediv__(self, o):
        return self * self._co(o).inv()

    def __rtruediv__(self, o):
        return self._co(o) * self.inv()

    def __eq__(self, o):
        return self.c == self._co(o).c

    def __hash__(self):
        return hash(self.c)

    def iszero(self):
        return not any(self.c)

    def __repr__(self):
        return 'E' + str(tuple(str(x) for x in self.c))


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def dkey(v):
    if not v[0].iszero():
        return ('s', v[1] / v[0])
    return ('v',)


def lkey(p, dk):
    if dk[0] == 's':
        return p[1] - dk[1] * p[0]
    return p[0]


def analyse(P):
    n = len(P)
    assert len(set(P)) == n
    dirs = {}
    for i, j in itertools.combinations(range(n), 2):
        dirs.setdefault(dkey(sub(P[j], P[i])), []).append((i, j))
    lines = []
    rich_dirs = set()
    for dk in dirs:
        b = {}
        for i in range(n):
            b.setdefault(lkey(P[i], dk), []).append(i)
        for L in b.values():
            if len(L) >= 3:
                lines.append(tuple(L)); rich_dirs.add(dk)
    rich = all(dk in rich_dirs for dk in dirs) and len(dirs) > 1
    return dict(n=n, ndirs=len(dirs), rich=rich, lines=sorted(lines), sizes=Counter(len(L) for L in lines), dirs=dirs)


def coords(P, i0, i1, i2, p):
    e1 = sub(P[i1], P[i0]); e2 = sub(P[i2], P[i0]); v = sub(p, P[i0])
    D = det(e1, e2)
    return (det(v, e2) / D, det(e1, v) / D)


def affine_maps(P, R, first_only=False):
    """all affine maps taking set P onto set R (same size)."""
    n = len(P)
    Rs = set(R)
    # frame in P
    fr = None
    for i0, i1, i2 in itertools.combinations(range(n), 3):
        if not det(sub(P[i1], P[i0]), sub(P[i2], P[i0])).iszero():
            fr = (i0, i1, i2); break
    i0, i1, i2 = fr
    ab = [coords(P, i0, i1, i2, p) for p in P]
    res = []
    for j0, j1, j2 in itertools.permutations(range(len(R)), 3):
        f1 = sub(R[j1], R[j0]); f2 = sub(R[j2], R[j0])
        if det(f1, f2).iszero():
            continue
        ok = True
        for (a, b) in ab:
            q = (R[j0][0] + a * f1[0] + b * f2[0], R[j0][1] + a * f1[1] + b * f2[1])
            if q not in Rs:
                ok = False; break
        if ok:
            res.append((j0, j1, j2))
            if first_only:
                return res
    return res


def field_gen(P):
    """return True if all affine-frame coordinates are rational (field Q)."""
    n = len(P)
    for i0, i1, i2 in itertools.combinations(range(n), 3):
        if not det(sub(P[i1], P[i0]), sub(P[i2], P[i0])).iszero():
            break
    cs = [coords(P, i0, i1, i2, p) for p in P]
    irr = [c for ab in cs for c in ab if any(c.c[1:])]
    return irr
