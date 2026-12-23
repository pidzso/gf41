"""family_lib.py: helpers for Q(sqrt5) point sets (parsing, directions, affine tests), loaded by
family_extensions.py."""
import os, re, itertools, importlib.util as _u
_d = os.path.dirname(os.path.abspath(__file__))
_sp = _u.spec_from_file_location("q5lib", os.path.join(_d, "q5_lib.py")); A = _u.module_from_spec(_sp); _sp.loader.exec_module(A)
Q = A.Q

def parse_el(s):
    s = s.strip()
    m = re.fullmatch(r"\((-?\d+)([+-]\d+)r5\)/(\d+)", s)
    if m: return Q.E(int(m.group(1)), int(m.group(2)), int(m.group(3)))
    m = re.fullmatch(r"(-?\d+)/(\d+)", s)
    if m: return Q.E(int(m.group(1)), 0, int(m.group(2)))
    return Q.E(int(s))

def parse_pt(s):
    a, b = s.strip()[1:-1].split(",")
    return (parse_el(a), parse_el(b))

def fmt(P): return [A.fmt_pt(p) for p in A.sort_pts(P)]

def to_std(tri):
    """affine map sending tri=(a,b,c) to (0,0),(1,0),(0,1); None if collinear"""
    a, b, c = tri
    u, w = Q.vsub(b, a), Q.vsub(c, a)
    det = Q.sub(Q.mul(u[0], w[1]), Q.mul(u[1], w[0]))
    if Q.iszero(det): return None
    idet = Q.inv(det)
    m00, m01 = Q.mul(w[1], idet), Q.neg(Q.mul(w[0], idet))
    m10, m11 = Q.neg(Q.mul(u[1], idet)), Q.mul(u[0], idet)
    def f(p):
        d = Q.vsub(p, a)
        return (Q.add(Q.mul(m00, d[0]), Q.mul(m01, d[1])), Q.add(Q.mul(m10, d[0]), Q.mul(m11, d[1])))
    return f

def canon(S):
    """exact affine canonical form: lexicographically least sorted image of S under maps sending an ordered
    non-collinear triple of S to (0,0),(1,0),(0,1). Returns (key, aut) where aut = number of triples attaining it
    = order of the affine automorphism group of S (an affine map is fixed by the image of one non-collinear triple)."""
    S = list(S); best = None; cnt = 0
    for tri in itertools.permutations(S, 3):
        f = to_std(tri)
        if f is None: continue
        img = tuple(sorted(f(p) for p in S))
        if best is None or img < best: best, cnt = img, 1
        elif img == best: cnt += 1
    return best, cnt

def conj(S): return [Q.vconj(p) for p in S]

PENT = Q.pentagon()

def has_affine_copy(S, T):
    """does S contain an affine image of the point set T (|T|>=3, T[0..2] non-collinear)? exact"""
    Ss = frozenset(S); t0, t1, t2 = T[0], T[1], T[2]
    g = to_std((t0, t1, t2)); Tstd = [g(p) for p in T[3:]]
    for tri in itertools.permutations(S, 3):
        f = to_std(tri)
        if f is None: continue
        # inverse direction: map standard frame -> tri: x = a + s(b-a) + t(c-a)
        a, b, c = tri; u, w = Q.vsub(b, a), Q.vsub(c, a)
        if all(Q.vadd(a, Q.vadd(Q.vmul(p[0], u), Q.vmul(p[1], w))) in Ss for p in Tstd): return True
    return False

def pentagonal(S): return has_affine_copy(S, PENT)

def info(S):
    """table row data for a point set"""
    ok, nd = Q.has_property(S)
    L = Q.spanned_lines(S)
    prof = sorted((len(v) for v in L.values() if len(v) >= 3), reverse=True)
    key, aut = canon(S)
    return dict(n=len(S), ndirs=nd, ok=ok, profile=prof, aut=aut, key=key)
