"""design_identities.py: Section 4.2 with lambda a free symbol, exact with sympy (rational functions in s and lambda):
the design T_F of Table 1 covers each of the 20 mixed pairs and each of the 10 index pairs exactly once; exchanging
the indices 1,2 and 4,5 preserves it; with the vectors q_3, q_4, q_5 of Proposition 4.4 seven of its ten lines hold
identically in s and lambda and the determinants of the other three (L2, L4, L10) are -Delta, Delta and
-lambda Delta, with Delta divisible by lambda^2 + 3 lambda + 1; the determinant of the two line equations of the proof
and the ten determinants D_ij; the labels of Table 1 give the Desargues configuration (Proposition 4.5).
Controls that must fail: q_4 with one sign changed, and the labels of two points exchanged.
Usage: python design_identities.py"""
import sympy as sp
from itertools import combinations

s, lam = sp.symbols('s lam')
det = lambda u, v: u[0] * v[1] - u[1] * v[0]
sub = lambda p, q: (p[0] - q[0], p[1] - q[1])
zero = lambda e: sp.cancel(sp.together(e)) == 0
T = {'L1': 'a1 a2 b3', 'L2': 'a1 a4 b5', 'L3': 'a1 b2 b4', 'L4': 'a2 a5 b4', 'L5': 'a2 b1 b5',
     'L6': 'a3 a4 b2', 'L7': 'a3 a5 b1', 'L8': 'a4 b1 b3', 'L9': 'a5 b2 b3', 'L10': 'a3 b4 b5'}
lines = {L: frozenset(w.split()) for L, w in T.items()}

# the design
prs = [p for L in lines.values() for p in combinations(sorted(L), 2)]
mixed = [p for p in prs if p[0][0] != p[1][0]]
pure = [tuple(sorted((p[0][1], p[1][1]))) for p in prs if p[0][0] == p[1][0]]
print('T_F: mixed pairs', len(mixed), 'distinct', len(set(mixed)), '| index pairs', len(pure), 'distinct', len(set(pure)))
g = {'1': '2', '2': '1', '3': '3', '4': '5', '5': '4'}
print('exchanging 1,2 and 4,5 preserves T_F:', {frozenset(w[0] + g[w[1]] for w in L) for L in lines.values()} == set(lines.values()))

# the vectors of Proposition 4.4
q = {1: (sp.Integer(1), sp.Integer(0)), 2: (sp.Integer(0), sp.Integer(1)), 3: ((1 - s) / lam, s / lam),
     4: ((1 - s) / (lam + s), s * (1 + lam) / (lam + s)), 5: ((1 + lam) * (s - 1) / (s - 1 - lam), -s / (s - 1 - lam))}
def dets(q):
    pt = lambda w: q[int(w[1])] if w[0] == 'a' else (lam * q[int(w[1])][0], lam * q[int(w[1])][1])
    out = {}
    for L, w in T.items():
        x, y, z = map(pt, w.split()); out[L] = det(sub(y, x), sub(z, x))
    return out
E = dets(q)
Delta = s * (s - 1) * (lam - 1) * (lam**2 + 3 * lam + 1) / ((lam + s) * (s - 1 - lam))
print('lines that hold for all s and lambda:', [L for L in T if zero(E[L])])
print('L2 = -Delta:', zero(E['L2'] + Delta), '| L4 = Delta:', zero(E['L4'] - Delta), '| L10 = -lambda*Delta:', zero(E['L10'] + lam * Delta))
print('determinant of the two line equations = -lambda(lambda-1)(lambda+s):',
      zero(det((s - lam**2, -(1 - s)), (s, -(1 - s - lam))) + lam * (lam - 1) * (lam + s)))
D = lambda i, j: det(q[i], q[j])
stated = {(1, 2): sp.Integer(1), (1, 3): s / lam, (1, 4): s * (1 + lam) / (lam + s), (2, 4): (s - 1) / (lam + s),
          (3, 4): -s * (s - 1) / (lam + s), (4, 5): -lam * (lam + 2) * s * (s - 1) / ((lam + s) * (s - 1 - lam))}
print('stated D_ij hold:', [f'D{i}{j}' for (i, j), v in stated.items() if zero(D(i, j) - v)])
sym = {(2, 3): (1, 3), (2, 5): (1, 4), (1, 5): (2, 4), (3, 5): (3, 4)}
print('D_ij by the symmetry, up to sign:', [f'D{i}{j}' for (i, j), k in sym.items()
      if any(zero(D(i, j) - e * stated[k].subs(s, 1 - s)) for e in (1, -1))])

# Desargues labels
lab = {'a1': '24', 'a2': '45', 'a3': '13', 'a4': '12', 'a5': '35', 'b1': '15', 'b2': '23', 'b3': '25', 'b4': '34', 'b5': '14'}
tl = {'L1': '245', 'L2': '124', 'L3': '234', 'L4': '345', 'L5': '145', 'L6': '123', 'L7': '135', 'L8': '125', 'L9': '235', 'L10': '134'}
def desargues(lab):
    if len(set(lab.values())) != 10 or len(set(tl.values())) != 10: return False
    inc = all((w in lines[L]) == (set(lab[w]) <= set(tl[L])) for L in T for w in lab)
    joined = {frozenset(p) for p in prs}
    return inc and all((frozenset(p) in joined) == bool(set(lab[p[0]]) & set(lab[p[1]])) for p in combinations(lab, 2))
print('labels of Table 1 give the Desargues configuration:', desargues(lab))
print('labels of a_i and b_i disjoint:', all(not set(lab[f'a{i}']) & set(lab[f'b{i}']) for i in range(1, 6)))

# controls that must fail
q2 = dict(q); q2[4] = ((1 - s) / (lam + s), s * (1 - lam) / (lam + s))
E2 = dets(q2)
print('control (one sign changed in q_4), lines that hold for all s and lambda:', [L for L in T if zero(E2[L])])
lab2 = dict(lab); lab2['a1'], lab2['a2'] = lab['a2'], lab['a1']
print('control (labels of a_1 and a_2 exchanged), Desargues configuration:', desargues(lab2))
