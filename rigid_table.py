"""rigid_table.py: the nine rigid rich sets in the coordinates of Section 6.1 (Theorem D, Table 2), exact:
for each set the number of points, richness, the number of directions, the rich lines by size, the order
of the group of affine maps preserving it, and whether its Galois conjugate is rich and affinely equivalent
to it; the identities rho^3 = rho + 1, a = -rho^-3, rho = a^2+2a+2, rho^3 = a^2+2a+3, rho^4 = 2a^2+3a+4 and
the description of C_11 by b = 1/a, v, v'; the rich lines of C_11, E_10, E_12 and Y_14; and the number of
rich 10-point subsets of Y_14.
Usage: python rigid_table.py"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from number_field import NF, E, analyse, affine_maps, field_gen, det, sub

K5 = NF([-5, 0, 1]); K2 = NF([-2, 0, 1]); K3 = NF([-3, 0, 1]); KC = NF([1, 3, 2, 1])
s5 = K5(0, 1); phi = (1 + s5) / 2
r2 = K2(0, 1); r3 = K3(0, 1); a = KC(0, 1)

def pt(K, x, y): return (K(x) if not isinstance(x, E) else x, K(y) if not isinstance(y, E) else y)

def conj(P):
    return [tuple(E(c.K, (c.c[0], -c.c[1])) for c in p) for p in P]

sets = {}
# S7 (over K3 for uniform code; rational)
h = Fr(1, 2); t3 = Fr(1, 3)
sets['S7'] = [pt(K3, *p) for p in [(0, 0), (1, 0), (0, 1), (h, 0), (0, h), (h, h), (t3, t3)]]
# pentagon in frame v0=e1, v1=e2
c = phi - 1
v = [(K5(1), K5(0)), (K5(0), K5(1))]
for k in range(3):
    v.append((c * v[-1][0] - v[-2][0], c * v[-1][1] - v[-2][1]))
# check v5 = v0
v5 = (c * v[4][0] - v[3][0], c * v[4][1] - v[3][1])
assert v5 == v[0], v5
O5 = (K5(0), K5(0))
def sc(l, p): return (l * p[0], l * p[1])
ip2 = 1 / (phi * phi)
w = [sc(-ip2, x) for x in v]
sets['S11'] = [O5] + v + w
sets['E9'] = [O5] + v[1:] + w[1:]
ip4 = ip2 * ip2
E12 = [O5, v[0], v[1]] + w + [sc(ip4, v[2]), sc(ip4, v[4]), sc(1 / (2 * phi), v[3]), sc(-1 / (2 * phi ** 1 if False else 2 * phi * phi * phi), v[3])]
sets['E12'] = E12
# E10
r = r2
sets['E10'] = [pt(K2, 0, 0), pt(K2, 1, 0), pt(K2, 0, 1), pt(K2, 1, 1), pt(K2, -1, 1), (r / 2, K2(1)), (K2(1), 1 + r),
               (-1 - r, -1 - r), (r - 1, 1 - r), (3 - 2 * r, r - 1)]
# C11
q = a * a + 2 * a + 2; rr = 2 * a * a + 3 * a + 4
sets['C11'] = [pt(KC, 0, 0), pt(KC, 1, 0), pt(KC, 0, 1), (a, KC(0)), (KC(0), a), (KC(-1), -q), (-q, KC(-1)), (q + 1, rr), (rr, q + 1),
               (-a, a + 1), (a + 1, -a)]
# X13 barycentric -> (b, c)
sg = r3 / 3
def perms(t): return set(itertools.permutations(t))
bary = {(K3(1), K3(0), K3(0)), (K3(0), K3(1), K3(0)), (K3(0), K3(0), K3(1))}
bary |= perms((1 - 2 * sg, sg, sg)) | perms((2 * sg - 1, 1 - sg, 1 - sg)) | perms(((1 - sg) / 2, (1 - sg) / 2, sg))
cen = (K3(Fr(1, 3)), K3(Fr(1, 3)))
X12 = sorted({(b[1], b[2]) for b in bary}, key=repr)
sets['X12'] = X12
sets['X13'] = X12 + [cen]
# Y14
Y = []
for x, y in [(K2(1), K2(0)), (1 - r / 2, r / 2), (K2(h) - r / 2, K2(h)), (3 - 2 * r, 2 - r)]:
    Y += [(x, y), (-x, y)]
for y in [K2(1), r - 1, r / 2, (3 + r) / 7, (1 + 2 * r) / 7, K2(h)]:
    Y.append((K2(0), y))
sets['Y14'] = Y

res = {}
for name, P in sets.items():
    A = analyse(P)
    aut = affine_maps(P, P)
    irr = field_gen(P)
    print(f"{name}: n={A['n']} rich={A['rich']} dirs={A['ndirs']} lines={dict(sorted(A['sizes'].items()))} |Aut|={len(aut)} field_irrational_coords={len(irr)}", flush=True)
    res[name] = A
    if name != 'S7' and name != 'C11':
        cj = conj(P)
        print(f"   conj rich={analyse(cj)['rich']} conj affinely equal={bool(affine_maps(P, cj, True))}", flush=True)

# C11 closed form identities
rho = q
print('C11: rho^3=rho+1', rho ** 3 == rho + 1, ' a=-rho^-3', a == -1 / rho ** 3, ' q+1=rho^3', q + 1 == rho ** 3, ' r=rho^4', rr == rho ** 4)
b = 1 / a; vv = (-a, 1 + a)
print('  b=-rho^3', b == -rho ** 3, ' bv in C11', sc(b, vv) in sets['C11'], ' b^2v in', sc(b * b, vv) in sets['C11'],
      " b v'", sc(b, (1 + a, -a)) in sets['C11'], " b^2 v'", sc(b * b, (1 + a, -a)) in sets['C11'], ' a=-1/(1+rho)', a == -1 / (1 + rho))
print('  C11 lines', res['C11']['lines'])
print('  E10 lines', res['E10']['lines'])
# S11 axes/diagonals; E9 axis direction through v0
from number_field import dkey
print('E9 has axis-v0 direction:', dkey(v[0]) in res['E9']['dirs'])
# E12 rich lines detail
print('E12 lines', res['E12']['lines'])
print('Y14 lines sizes', res['Y14']['sizes'], ' 6-line:', [L for L in res['Y14']['lines'] if len(L) == 6])

# rich 10-subsets of Y14
cnt = sum(analyse([Y[i] for i in T])['rich'] for T in itertools.combinations(range(14), 10))
print('rich 10-subsets of Y14:', cnt)
