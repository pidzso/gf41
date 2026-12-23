"""psi3_is_s7.py: last sentence of the proof of Theorem F(a): Psi_3 is the sequence of S_7.  Psi_3 is taken from the
column rule of psi_second.py (integers only); the six directions of S_7 are sorted by slope in exact rational
arithmetic; a bijection of the points is searched that takes the cyclic sequence of the classes of pairs of S_7 to
that of Psi_3, up to the starting direction and the sense of rotation.  Controls that must fail: S_7 with its
centroid moved to (1/3, 1/4), and Psi_3 with its first two moves exchanged.
Usage: python psi3_is_s7.py"""
import importlib.util, os
from fractions import Fraction as Fr
from itertools import combinations, permutations
_d = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location("psi2", os.path.join(_d, "psi_second.py")); PS = importlib.util.module_from_spec(_s); _s.loader.exec_module(PS)

pts, f, _ = PS.build(3)
psi = [frozenset(frozenset((pts.index(x), pts.index(y))) for (x, y), c in f.items() if c == col) for col in range(6)]

def classes(P):
    """classes of parallel pairs of P in the order of rotation (vertical first, then by slope), exact"""
    out = {}
    for i, j in combinations(range(len(P)), 2):
        dx, dy = P[j][0] - P[i][0], P[j][1] - P[i][1]
        out.setdefault((0, 0) if dx == 0 else (1, dy / dx), set()).add(frozenset((i, j)))
    return [frozenset(out[k]) for k in sorted(out)]

def same_sequence(P, psi):
    C = classes(P)
    if len(C) != len(psi): return False
    N = len(psi); targets = {tuple(psi[(r + e * i) % N] for i in range(N)) for r in range(N) for e in (1, -1)}
    return any(tuple(frozenset(frozenset(p[x] for x in pr) for pr in c) for c in C) in targets for p in permutations(range(len(P))))

h, t = Fr(1, 2), Fr(1, 3)
S7 = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1)), (h, Fr(0)), (Fr(0), h), (h, h), (t, t)]
print('Psi_3: moves', len(psi), '| S_7: directions', len(classes(S7)))
print('Psi_3 is the sequence of S_7:', same_sequence(S7, psi))
bad = S7[:-1] + [(t, Fr(1, 4))]
print('control (centroid moved): directions', len(classes(bad)), '| same sequence:', same_sequence(bad, psi))
print('control (first two moves of Psi_3 exchanged), same sequence:', same_sequence(S7, [psi[1], psi[0]] + psi[2:]))
