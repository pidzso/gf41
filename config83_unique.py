"""config83_unique.py: Theorem 3.3 (n = 8), the incidence structure of the proof: all systems of eight triples on eight
points in which every point is on three triples and two triples share at most one point are enumerated by a
depth-first search and sorted into isomorphism classes with all 8! relabellings; the eight lines ABC, ADE, AFG,
HBD, HCF, HEG, BEF, CDG of the proof are one of these systems, and with the coordinates of the proof all eight are
collinear exactly modulo a^2 - a + 1, whose discriminant is negative.  Controls that must fail: the eight lines with
BEF replaced by BEG, as a system and as collinearities.
Usage: python config83_unique.py"""
from itertools import combinations, permutations
import sympy as sp

tri = list(combinations(range(8), 3)); found = []
def rec(start, chosen, deg, used):
    if len(chosen) == 8:
        found.append(frozenset(frozenset(t) for t in chosen)); return
    for k in range(start, len(tri)):
        t = tri[k]; pr = set(combinations(t, 2))
        if any(deg[x] == 3 for x in t) or pr & used: continue
        for x in t: deg[x] += 1
        rec(k + 1, chosen + [t], deg, used | pr)
        for x in t: deg[x] -= 1
rec(0, [], [0] * 8, set())
systems = set(found); left = set(systems); orbits = []
while left:
    S = next(iter(left))
    orb = {frozenset(frozenset(p[x] for x in t) for t in S) for p in permutations(range(8))}
    orbits.append(orb); left -= orb
print('labelled systems:', len(systems), '| isomorphism classes:', len(orbits))

to_sys = lambda ls: frozenset(frozenset('ABCDEFGH'.index(c) for c in l) for l in ls)
proof = ['ABC', 'ADE', 'AFG', 'HBD', 'HCF', 'HEG', 'BEF', 'CDG']; changed = [l.replace('BEF', 'BEG') for l in proof]
print('the eight lines of the proof are such a system:', to_sys(proof) in systems)
a = sp.symbols('a')
P = dict(B=(1, 0, 0), D=(0, 1, 0), F=(0, 0, 1), G=(1, 1, 1), H=(a, 1, 0), E=(1, 0, a), C=(a, 1, a), A=(1, 1, a))   # c = h = 1/a, e = a
f = a**2 - a + 1
def rems(ls): return [sp.rem(sp.expand(sp.Matrix([P[c] for c in l]).det()), f, a) for l in ls]
print('collinear modulo a^2-a+1:', sum(r == 0 for r in rems(proof)), 'of 8; discriminant', sp.discriminant(f, a))
print('control (BEF replaced by BEG) is such a system:', to_sys(changed) in systems)
print('control (BEF replaced by BEG) collinear modulo a^2-a+1:', sum(r == 0 for r in rems(changed)), 'of 8')
