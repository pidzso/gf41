"""conjugate_family.py: Lemma 4.6, exact over Q(sqrt5)(s): with s' = phi^2 - phi^3 s, phi = (1 + sqrt5)/2, the linear map
that sends b_4, b_5 of the conjugate set F-bar(s) to (1,0), (0,1) takes all ten points of F-bar(s) other than O
onto the ten points of F(s') other than O, named as in the proof; the relabelling maps the lines L1, ..., L10 of
Table 1 to L10, L3, L4, L5, L2, L9, L8, L6, L7, L1; and s -> s' takes the four excluded values for F-bar to the
four excluded values for F.  Control that must fail: s' replaced by s' + 1.
Usage: python conjugate_family.py"""
import sympy as sp
r5 = sp.sqrt(5); K = sp.QQ.algebraic_field(r5); R, s = sp.field("s", K)
phi = (1 + R(K.from_sympy(r5))) / 2; bar = 1 - phi
eq = lambda a, b: a - b == 0      # exact: the numerator of the difference is 0 (fractions are not kept in a unique form)
assert eq(phi**2, phi + 1) and eq(phi * bar, R(-1))

def points(p, s):
    """the ten points a_i = q_i, b_i = -p^2 q_i of F_p(s) other than O, by formula (1)"""
    q = [(R(1), R(0)), (R(0), R(1)), ((1 - s) / -p**2, s / -p**2), ((1 - s) / (s - p**2), -p * s / (s - p**2)),
         (p * (1 - s) / (s + p), -s / (s + p))]
    out = {f"a{i}": v for i, v in enumerate(q, 1)}
    out.update({f"b{i}": (-p**2 * v[0], -p**2 * v[1]) for i, v in enumerate(q, 1)})
    return out

FB = points(bar, s)
new = {'a1': 'b4', 'a2': 'b5', 'a3': 'b3', 'a4': 'b2', 'a5': 'b1', 'b1': 'a4', 'b2': 'a5', 'b3': 'a3', 'b4': 'a2', 'b5': 'a1'}
A = {k: FB[v] for k, v in new.items()}
dt = A['a1'][0] * A['a2'][1] - A['a1'][1] * A['a2'][0]
M = lambda v: ((v[0] * A['a2'][1] - v[1] * A['a2'][0]) / dt, (A['a1'][0] * v[1] - A['a1'][1] * v[0]) / dt)
s1 = phi**2 - phi**3 * s
def onto(t):
    F = points(phi, t); return sum(all(map(eq, M(A[k]), F[k])) for k in F)
print("points of F-bar(s) mapped to the point of F(phi^2 - phi^3 s) with the new name:", onto(s1), "of 10")

T = ['a1 a2 b3', 'a1 a4 b5', 'a1 b2 b4', 'a2 a5 b4', 'a2 b1 b5', 'a3 a4 b2', 'a3 a5 b1', 'a4 b1 b3', 'a5 b2 b3', 'a3 b4 b5']
L = [frozenset(w.split()) for w in T]
print("lines L1, ..., L10 go to", [f"L{L.index(frozenset(new[x] for x in l)) + 1}" for l in L])

val = lambda t: phi**2 - phi**3 * t
print("0, 1, bar^2, -bar go to phi^2, -phi, 1, 0:", all(eq(val(t), u) for t, u in zip((R(0), R(1), bar**2, -bar), (phi**2, -phi, R(1), R(0)))))
print("control (s' replaced by s' + 1), points mapped:", onto(s1 + 1), "of 10")
