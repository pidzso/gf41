"""rigid_deletions.py: exact checks of X_13, X_12 (Q(sqrt3)), Y_14, E_10 (Q(sqrt2)), S_7 and S_11 (Theorem D,
Section 6.1): richness, directions, rich lines, the one-point deletions that keep richness (only the
centroid of X_13; none for the others), Galois conjugates, automorphisms, and the rich 10-point subsets of
Y_14 (none).  Y10 in the output is a second coordinate list of E_10, mapped onto it by an affine map.
Usage: python rigid_deletions.py"""
import importlib.util, os, sys, time, itertools
from fractions import Fraction as Fr
sp = importlib.util.spec_from_file_location("fieldlib", os.path.join(os.path.dirname(os.path.abspath(__file__)), "field_lib.py"))
L = importlib.util.module_from_spec(sp); sp.loader.exec_module(L)
t0 = time.time()
K3 = L.field(3); K2 = L.field(2); K5 = L.field(5)

# X13 in barycentric coords on triangle A=(0,0), B=(1,0), C=(0,1): (a,b,c) -> (b,c)
s = K3(0, Fr(1, 3))   # 1/sqrt3
def perms(t): return set(itertools.permutations(t))
bary = {(K3(1), K3(0), K3(0)), (K3(0), K3(1), K3(0)), (K3(0), K3(0), K3(1)), (K3(Fr(1, 3)), K3(Fr(1, 3)), K3(Fr(1, 3)))}
bary |= perms((1 - 2 * s, s, s)) | perms((2 * s - 1, 1 - s, 1 - s)) | perms(((1 - s) / 2, (1 - s) / 2, s))
for b in bary: assert (b[0] + b[1] + b[2]) == K3(1)
X13 = [(b[1], b[2]) for b in bary]
centroid = (K3(Fr(1, 3)), K3(Fr(1, 3)))
X12 = [p for p in X13 if p != centroid]

def Pq2(lst): return [(K2(Fr(a), Fr(b)), K2(Fr(c), Fr(dd))) for (a, b), (c, dd) in lst]
Y14 = Pq2([(("1", "0"), ("0", "0")), (("-1", "0"), ("0", "1")), (("-1", "0"), ("0", "0")), (("1", "-1"), ("1", "0")),
           (("1", "-1"), ("2", "-1")), (("0", "-1/2"), ("0", "1/2")), (("-1", "0"), ("1", "0")), (("0", "-1/2"), ("1", "0")),
           (("-1", "1/2"), ("0", "1/2")), (("-3/7", "-1/7"), ("2/7", "3/7")), (("-1/7", "-2/7"), ("4/7", "1/7")),
           (("1", "-1"), ("-2", "2")), (("-5", "3"), ("-2", "2")), (("-1/2", "0"), ("0", "1/2"))])
Y10 = Pq2([(("1", "0"), ("0", "0")), (("0", "0"), ("1", "0")), (("-1", "0"), ("0", "1")), (("1", "-1"), ("1", "0")),
           (("1", "-1"), ("2", "-1")), (("0", "-1/2"), ("0", "1/2")), (("2", "-2"), ("1", "0")), (("0", "-1/2"), ("1", "0")),
           (("-1", "1/2"), ("0", "1/2")), (("1", "-1"), ("-2", "2"))])
r = K2(0, 1)
E10 = [(K2(0), K2(0)), (K2(1), K2(0)), (K2(0), K2(1)), (K2(1), K2(1)), (K2(-1), K2(1)), (r / 2, K2(1)), (K2(1), 1 + r),
       (-1 - r, -1 - r), (r - 1, 1 - r), (3 - 2 * r, r - 1)]
phi = K5(Fr(1, 2), Fr(1, 2))
V5 = [(K5(1), K5(0)), (K5(0), K5(1)), (K5(-1), phi - 1), (1 - phi, 1 - phi), (phi - 1, K5(-1))]
S11 = L.polygon_seed(K5, V5) + [(K5(0), K5(0))]
S7q = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(1, 2), Fr(0)), (Fr(0), Fr(1, 2)), (Fr(1, 2), Fr(1, 2)), (Fr(1, 3), Fr(1, 3))]

def S7in(K): return [(K(a), K(b)) for a, b in S7q]

sets = dict(X13=X13, X12=X12, Y14=Y14, Y10=Y10, E10=E10, S11=S11, S7=S7in(K3))
for name, P in sets.items():
    a = L.analyse(P)
    from collections import Counter
    print(f"{name}: n={len(P)} property={a['ok']} directions={a['ndirs']} richlines={dict(Counter(a['rich']))} "
          f"F=Q? {L.affine_field_rational(P)}")
    dels = [i for i in range(len(P)) if L.has_property(P[:i] + P[i + 1:])]
    print(f"   one-point deletions keeping property: {len(dels)} {[P[i] for i in dels]}")
    if name != "S7":
        c = L.affine_maps(P, L.conjset(P))
        print(f"   Galois conjugate is affine image: {bool(c)}  conjugate has property: {L.has_property(L.conjset(P))}")
    print(f"   automorphisms: {len(L.affine_maps(P, P, first_only=False))}")
# Y10 is affinely a subset of Y14?
sub10 = 0
for T in itertools.combinations(range(14), 10):
    Q = [Y14[i] for i in T]
    if L.affine_maps(Y10, Q) or L.affine_maps(Y10, L.conjset(Q)): sub10 += 1
print("Y10 affine image (or conj) of a 10-subset of Y14:", sub10)
print("10-subsets of Y14 with the property:", sum(L.has_property([Y14[i] for i in T]) for T in itertools.combinations(range(14), 10)))
# item 3: Y10 vs E10
m1 = L.affine_maps(Y10, E10, first_only=False); m2 = L.affine_maps(Y10, L.conjset(E10), first_only=False)
print(f"Y10 -> E10 affine maps: {len(m1)}, Y10 -> conj(E10): {len(m2)}")
if m1:
    a, b, c = m1[0]; print("  example: base triple of Y10 sent to E10 points", E10[a], E10[b], E10[c])
print(f"time {time.time() - t0:.1f}s")
