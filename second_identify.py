"""second_identify.py: exact identification, in the second computation at n = 11 (Section 5, Theorem A), of the
realizations of the four rigid realizable types: the two quadratic types at both roots of t^2+3t+1 are
compared by exact affine maps with S_11, F(1/2), F(2) and F(-1-sqrt5) (printed as E11', N1, N4), the cubic
type at the real root of t^3+2t^2+3t+1 with C_11.  Reads types/second-11.txt.
Usage: python second_identify.py"""
import importlib.util
from fractions import Fraction as Fr
from itertools import combinations, permutations
spec = importlib.util.spec_from_file_location("r", "exact_realizer.py"); r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
ns = {}; exec(open("family_merge_classes.py").read().split("refs = {")[0], ns)
Q5, F, analyse5 = ns["Q5"], ns["F"], ns["analyse"]
ns3 = {}; exec(open("c11_check.py").read().split("ok, nd, rich = analyse(P)")[0], ns3)
E, P11, analyse3 = ns3["E"], ns3["P"], ns3["analyse"]

def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def mul(k, p): return (k * p[0], k * p[1])
def cr(u, v): return u[0] * v[1] - u[1] * v[0]
def z(x): return x.z() if hasattr(x, "z") else x.iszero()

def equiv(A, B):
    Bs = {(x.key(), y.key()) for x, y in B}
    i0, i1, i2 = next(t for t in combinations(range(len(A)), 3) if not z(cr(sub(A[t[1]], A[t[0]]), sub(A[t[2]], A[t[0]]))))
    X0, X1, X2 = A[i0], A[i1], A[i2]
    u, v = sub(X1, X0), sub(X2, X0); det = cr(u, v)
    for j0, j1, j2 in permutations(range(len(B)), 3):
        Y0 = B[j0]; U = sub(B[j1], Y0); W = sub(B[j2], Y0)
        good = True
        for p in A:
            w = sub(p, X0); al = cr(w, v) / det; be = cr(u, w) / det
            q = add(Y0, add(mul(al, U), mul(be, W)))
            if (q[0].key(), q[1].key()) not in Bs:
                good = False; break
        if good:
            return True
    return False

def ev_poly(p, vals, one):
    tot = one * 0
    for mon, coef in p.items():
        term = one * Fr(int(coef.numerator), int(coef.denominator))
        for k, e in enumerate(mon):
            if e:
                for _ in range(e):
                    term = term * vals[k]
        tot = tot + term
    return tot

def realize(idx, t0, one):
    with open("types/second-11.txt") as fh:
        for i, l in enumerate(fh):
            if i == idx:
                line = l; break
    n, H, C, m = r.parse(line)
    best = None
    for L in H:
        Lp = r.pts(L, n)
        for a, b in [(Lp[0], Lp[1])]:
            for c in range(n):
                if c not in Lp:
                    res = r.build(n, H, C, a, b, c)
                    if res is not None and (best is None or res[3] < best[3]):
                        best = res
    P, D, cls, np_ = best
    assert np_ == 1
    vals = [t0] + [one * 0] * 23
    return [(ev_poly(P[i][0].numer, vals, one) / ev_poly(P[i][0].denom, vals, one),
             ev_poly(P[i][1].numer, vals, one) / ev_poly(P[i][1].denom, vals, one)) for i in range(n)]

r5 = Q5(0, 1); one5 = Q5(1); phi = (1 + r5) / 2
# affine-regular pentagon: v0=(1,0), v1=(0,1), v_{k+1} = (1/phi) v_k - v_{k-1}
V = [(Q5(1), Q5(0)), (Q5(0), Q5(1))]
for k in range(3):
    V.append(sub(mul(1 / phi, V[-1]), V[-2]))
O = mul(Q5(Fr(1, 5)), (sum((v[0] for v in V), Q5(0)), sum((v[1] for v in V), Q5(0))))
W = [add(O, mul(-1 / phi ** 2, sub(v, O))) for v in V]
S11 = [O] + V + W
refs = {"S11": S11, "E11'": F(Fr(1, 2)), "N1": F(2), "N4": F(-1 - r5)}
print("S11 check", analyse5(S11))
for idx in (184817, 596171, 650874):
    for sg in (1, -1):
        X = realize(idx, (Q5(-3) + sg * r5) / 2, one5)
        ok, nd = analyse5(X)
        print(idx, "root sign", sg, "property", ok, "dirs", nd, "equivalent to", [k for k, R in refs.items() if equiv(X, R)])
a = E([0, 1])
X = realize(1236372, a, E([1]))
ok, nd, rich = analyse3(X)
print(1236372, "property", ok, "dirs", nd, "equivalent to C11:", equiv(X, P11))
