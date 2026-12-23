"""family_extensions.py: one-point extensions of the family F(s) (Theorem B(d), proof in Section 4.3).
By Lemma 2.4 a point x extends F(s) iff dir(x - p) is a direction of F(s) for every p; so x lies on O + R d
and on a_1 + R d' (or a_2 + R d'') for directions d, d' of F(s).  Generic step, exact over Q(sqrt5)(s):
the 224 candidate points x(s); the values of s where some candidate can extend are roots of factors common
to all conditions, of denominators of x(s), or of the condition that the two lines become parallel; every
factor met is checked to be linear, which gives 29 values in Q(sqrt5).  Each is then tested exactly, and every extended set is compared with E_12 (Section 6.1) by exact affine canonical forms.
Usage: python family_extensions.py"""
import os, itertools, importlib.util as _u
import sympy as sp
_d = os.path.dirname(os.path.abspath(__file__))
_sp = _u.spec_from_file_location("familyconstruction", os.path.join(_d, "family_construction.py")); FM = _u.module_from_spec(_sp); _sp.loader.exec_module(FM)
_sp = _u.spec_from_file_location("familylib", os.path.join(_d, "family_lib.py")); L6 = _u.module_from_spec(_sp); _sp.loader.exec_module(L6)
Q = L6.Q
r5 = sp.sqrt(5)

def generic():
    K = sp.QQ.algebraic_field(r5); Fd, s = sp.field("s", K)
    R = dict(add=lambda a, b: a + b, sub=lambda a, b: a - b, mul=lambda a, b: a * b, div=lambda a, b: a / b, c=lambda n: Fd(n))
    P = FM.build(s, Fd(K.from_sympy(FM.TAU)), R)
    cr = lambda u, v: u[0] * v[1] - u[1] * v[0]; vs = lambda p, q: (p[0] - q[0], p[1] - q[1])
    D = [vs(P[r[1]], P[r[0]]) for r in FM.RICH]
    special, nonlinear = set(), []
    def roots_of(poly):
        for f, m in poly.factor_list()[1]:
            if f.degree() <= 0: continue
            if f.degree() > 1: nonlinear.append(str(f)); continue
            c = f.coeffs()  # a*s + b
            fm = f.monic(); b = fm.coeffs()[-1] if len(fm.coeffs()) == 2 else K.zero
            special.add(K.to_sympy(-b) if len(fm.coeffs()) == 2 else sp.Integer(0))
    def meet(P1, d1, P2, d2):
        den = cr(d1, d2)
        if den == 0: return None
        roots_of(den.numer)
        t = cr(vs(P2, P1), d2) / den; return (P1[0] + t * d1[0], P1[1] + t * d1[1])
    ncand = nkept = 0
    for a, b in itertools.product(range(15), range(15)):
        base = [(P[4], D[b], 4)]
        if cr(D[a], D[b]) == 0:
            if cr(D[a], vs(P[4], P[0])) != 0: continue
            base = [(P[7], D[c], 7) for c in range(15)]
        for Pb, db, used in base:
            x = meet(P[0], D[a], Pb, db)
            if x is None: continue
            ncand += 1
            if any(vs(x, P[k])[0] == 0 and vs(x, P[k])[1] == 0 for k in range(11)): continue
            for c in x: roots_of(c.denom)
            common = None; allfree = True
            for k in range(11):
                v = vs(x, P[k]); nums = [cr(v, dd).numer for dd in D]
                if any(n == 0 for n in nums): continue
                allfree = False
                fk = set()
                for n in nums:
                    for f, m in n.factor_list()[1]:
                        if f.degree() > 0: fk.add(f.monic())
                common = fk if common is None else common & fk
            if allfree: print("GENERIC ONE-POINT EXTENSION at candidate", a, b, used); nkept += 1; continue
            for f in common or ():
                if f.degree() > 1: nonlinear.append(str(f)); continue
                fm = f.coeffs(); special.add(K.to_sympy(-fm[-1]) if len(fm) == 2 else sp.Integer(0))
    print("generic step: candidates", ncand, "; generic extensions", nkept, "; nonlinear factors met:", len(nonlinear))
    return special, nonlinear

def direct(s0):
    """exact complete test at s = s0 (element of Q(sqrt5)). Returns list of 12-point extensions found."""
    QR = dict(add=Q.add, sub=Q.sub, mul=Q.mul, div=Q.div, c=lambda n: Q.E(n))
    P = FM.build(s0, Q.E(-3, 1, 2), QR)
    if len(set(P)) < 11: return None
    ok, nd = Q.has_property(P); assert ok
    Dk = {Q.dirkey(Q.vsub(y, x)) for x, y in itertools.combinations(P, 2)}
    def line(p, dk): return Q.linekey(p, dk)
    found = set(); Ps = set(P)
    for da, db in itertools.product(Dk, Dk):
        L1 = line(P[0], da)
        if da == db:
            if line(P[4], db) != L1: continue
            cands = [Q.meet(L1, line(P[7], dc)) for dc in Dk]
        else: cands = [Q.meet(L1, line(P[4], db))]
        for x in cands:
            if x is None or x in Ps: continue
            if all(Q.dirkey(Q.vsub(x, p)) in Dk for p in P): found.add(x)
    out = []
    for x in found:
        S = P + [x]; ok, nd = Q.has_property(S); assert ok, "lemma violated"
        out.append((x, nd))
    return out

def tidy(e):
    """sympy's nsimplify works through floats: the result is accepted only after an exact comparison"""
    v = sp.nsimplify(sp.radsimp(e)); assert sp.simplify(v - e) == 0
    return v

def to_q5(e):
    e = tidy(e); a, b = sp.Rational(e.subs(r5, 0)), sp.Rational(sp.expand(e).coeff(r5))
    assert sp.simplify(a + b * r5 - e) == 0
    den = sp.ilcm(a.q, b.q); return Q.E(int(a * den), int(b * den), int(den))

def e12():
    """E_12 of Section 6.1 in the affine frame v_0 = (1,0), v_1 = (0,1) of the regular pentagon"""
    E = Q.E; g = E(-1, 1, 2); g2 = Q.mul(g, g); g4 = Q.mul(g2, g2); h = E(1, 0, 2); m = E(-1)   # g = 1/phi
    sc = lambda c, p: (Q.mul(c, p[0]), Q.mul(c, p[1]))
    v = [(E(1), E(0)), (E(0), E(1)), (m, g), (Q.neg(g), Q.neg(g)), (g, m)]
    return [(E(0), E(0)), v[0], v[1]] + [sc(Q.neg(g2), p) for p in v] + [sc(g4, v[2]), sc(g4, v[4]), sc(Q.mul(h, g), v[3]), sc(Q.neg(Q.mul(h, Q.mul(g, g2))), v[3])]

if __name__ == "__main__":
    # validation of the direct test: E11' = F(s) for some s and must extend to E12
    special, nonlinear = generic()
    print("nonlinear factors:", sorted(set(nonlinear)))
    PHI = (1 + r5) / 2; bad = {sp.Integer(0), sp.Integer(1), sp.expand(PHI ** 2), sp.expand(-PHI)}
    special = {tidy(x) for x in special}
    print("special s values:", len(special))
    res = {}; T = e12(); key = L6.canon(T)[0]; moved = L6.canon(T[:-1] + [(Q.E(1), Q.E(1))])[0]; eq = ctl = 0
    QR = dict(add=Q.add, sub=Q.sub, mul=Q.mul, div=Q.div, c=lambda n: Q.E(n))
    for s0 in sorted(special, key=lambda e: float(e)):
        if any(sp.simplify(s0 - b) == 0 for b in bad): continue
        ext = direct(to_q5(s0))
        for x, nd in ext or ():
            c = L6.canon(FM.build(to_q5(s0), Q.E(-3, 1, 2), QR) + [x])[0]; eq += c == key; ctl += c == moved
        if ext: res[str(s0)] = [(L6.A.fmt_pt(x), nd) for x, nd in ext]; print("  s =", s0, "extends:", res[str(s0)], flush=True)
    print("s values with a one-point extension:", len(res))
    print("extended sets affinely equal to E_12:", eq, "| control (E_12 with one point moved):", ctl)
