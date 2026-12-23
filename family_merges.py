"""family_merges.py: the family F(s) over Q(sqrt5)(s) (Theorem A, proof in Section 5): its 15 generic
collinear triples and directions; the 105 polynomials whose roots are the values of s where two of the
15 directions coincide, factored over Q(sqrt5); the admissible roots, the number of directions of each
such member, and its affine class among F(1/2), F(2), F(-1-sqrt5) (printed as E11', N1, N4).
Usage: python family_merges.py"""
import sys, itertools, time
from sympy import sqrt, symbols, QQ, Poly, factor_list, together, fraction, nsimplify, Rational, simplify, minimal_polynomial, expand, cancel, S, nroots, re, im, N as Nf
from sympy.polys.fields import field
import mpmath as mp
mp.mp.dps = 60
K = QQ.algebraic_field(sqrt(5))
F, s = field("s", K)
r5 = K.from_sympy(sqrt(5))
phi = (1 + F(r5)) / 2
tau = -1 / phi**2
u = (s - 1) / (s * tau + 1)

def V(x, y): return (x, y)
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def mul(c, a): return (c * a[0], c * a[1])
def cr(a, b): return a[0] * b[1] - a[1] * b[0]
def meet(p, d, q, e):
    # p + x d = q + y e
    det = cr(d, e)
    x = cr(sub(q, p), e) / det
    return add(p, mul(x, d))

one, zero = F(1), F(0)
p0 = (zero, zero); p4 = (one, zero); p7 = (zero, one)
p6 = (1 - s, s); p2 = mul(tau, p6)
p1 = add(p6, mul(u, sub(p4, p2)))
p3 = meet(p0, sub(p1, p0), p4, sub(p7, p1))
p5 = meet(p3, sub(p7, p3), p1, sub(p3, p2))
p8 = meet(p0, sub(p4, p0), p1, sub(p6, p1))
p9 = meet(p0, sub(p5, p0), p1, sub(p4, p1))
p10 = meet(p0, sub(p7, p0), p1, sub(p2, p1))
P = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
n = 11
pairs = list(itertools.combinations(range(n), 2))
dvec = {pr: sub(P[pr[1]], P[pr[0]]) for pr in pairs}
# classes of identically parallel pairs
classes = []
for pr in pairs:
    for cl in classes:
        if cr(dvec[pr], dvec[cl[0]]) == 0:
            cl.append(pr); break
    else:
        classes.append([pr])
trip = [t for t in itertools.combinations(range(n), 3) if cr(sub(P[t[1]], P[t[0]]), sub(P[t[2]], P[t[0]])) == 0]
print("generic directions", len(classes), "collinear triples", len(trip), trip)
# 15 rich lines? group triples into lines
print("class sizes", sorted(len(c) for c in classes))

def num_poly(e):
    return Poly.from_dict({k: v for k, v in e.numer.items()}, symbols("s"), domain=K)

sym = symbols("s")
bad = set()
merge_polys = {}
for (i, ci), (j, cj) in itertools.combinations(enumerate(classes), 2):
    f = cr(dvec[ci[0]], dvec[cj[0]])
    pol = num_poly(f)
    for g, _ in pol.factor_list()[1]:
        merge_polys.setdefault(g.monic(), []).append((i, j))
print("distinct irreducible merge factors over Q(sqrt5):", len(merge_polys))
# also the bad values
badvals = [0, 1, float((3 + 5**0.5) / 2), -float((1 + 5**0.5) / 2)]

def evalpt(sv):
    out = []
    for x, y in PXg:
        out.append((mp.mpf(str(Nf(x.subs(sym, sv), 70))), mp.mpf(str(Nf(y.subs(sym, sv), 70)))))
    return out

def ndirs_float(Q, tol=mp.mpf(10)**-40):
    ds = []
    for i, j in pairs:
        d = (Q[j][0] - Q[i][0], Q[j][1] - Q[i][1])
        if all(abs(d[0] * e[1] - d[1] * e[0]) > tol for e in ds):
            ds.append(d)
    return len(ds)

def affine_equiv(A, B, tol=mp.mpf(10)**-35):
    # find affine map sending A onto B (floats, 60 digits)
    a0, a1, a2 = None, None, None
    for t in itertools.combinations(range(len(A)), 3):
        x, y, z = (A[k] for k in t)
        if abs((y[0]-x[0])*(z[1]-x[1]) - (y[1]-x[1])*(z[0]-x[0])) > 1e-6:
            a0, a1, a2 = t; break
    X = [A[a0], A[a1], A[a2]]
    maps = []
    for t in itertools.permutations(range(len(B)), 3):
        Y = [B[k] for k in t]
        M = mp.matrix([[X[1][0]-X[0][0], X[2][0]-X[0][0]], [X[1][1]-X[0][1], X[2][1]-X[0][1]]])
        Mi = M ** -1
        W = mp.matrix([[Y[1][0]-Y[0][0], Y[2][0]-Y[0][0]], [Y[1][1]-Y[0][1], Y[2][1]-Y[0][1]]])
        L = W * Mi
        def f(p):
            v = L * mp.matrix([p[0]-X[0][0], p[1]-X[0][1]])
            return (v[0] + Y[0][0], v[1] + Y[0][1])
        img = [f(p) for p in A]
        if all(min(abs(q[0]-b[0]) + abs(q[1]-b[1]) for b in B) < tol for q in img):
            maps.append((t, L))
    return maps

PXg = [(x.as_expr(), y.as_expr()) for x, y in P]
refs = {"E11'": evalpt(Rational(1, 2)), "N1": evalpt(2), "N4": evalpt(-1 - sqrt(5))}
for k, v in refs.items():
    print(k, "directions", ndirs_float(v))
results = []
PX = [(x.as_expr(), y.as_expr()) for x, y in P]
for g, prs in merge_polys.items():
    print("factor", g.as_expr(), "pairs of classes", prs)
    for rt in Poly(g.as_expr(), sym).nroots(n=50, maxsteps=200):
        if abs(im(rt)) > 1e-30:
            continue
        sv = re(rt)
        if any(abs(float(sv) - b) < 1e-9 for b in badvals):
            results.append((g, float(sv), "bad"))
            continue
        Q = evalpt(nsimplify(sv) if False else sv)
        nd = ndirs_float(Q)
        ident = [k for k, R in refs.items() if affine_equiv(Q, R)]
        results.append((g, float(sv), nd, ident, len(prs)))
for row in results:
    print(row)
