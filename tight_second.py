"""tight_second.py: the second enumeration of minimal tight designs for k = |Q| <= 5 (Theorem C, proof in
Section 4.4), with a SAT solver: signed lines of any size >= 3, pairwise sharing at most one signed point,
covering every {a_i, b_j}, i != j, and for each i < j one of {a_i, a_j}, {b_i, b_j}; classes modulo
relabelling and the exchange of a and b.  Writes designs/tight-k-all.json for tight_second_solve.py.
Usage: python tight_second.py k [variant]   (variant 'all', the default, is the one used)"""
import sys, itertools, json, time
from pysat.solvers import Solver
m = int(sys.argv[1]); variant = sys.argv[2] if len(sys.argv) > 2 else 'all'
t0 = time.time()
# signed point (i, s), s = 0 for a, 1 for b
lines = []
for k in range(3, m + 1):
    if variant == 'three' and k > 3: break
    for idx in itertools.combinations(range(m), k):
        for signs in itertools.product((0, 1), repeat=k):
            lines.append(frozenset(zip(idx, signs)))
nL = len(lines); var = {i: i + 1 for i in range(nL)}
clauses = []
for i, j in itertools.combinations(range(nL), 2):
    if len(lines[i] & lines[j]) >= 2: clauses.append([-var[i], -var[j]])
def cont(p, q): return [var[l] for l in range(nL) if p in lines[l] and q in lines[l]]
for i in range(m):
    for j in range(m):
        if i != j: clauses.append(cont((i, 0), (j, 1)))
for i, j in itertools.combinations(range(m), 2):
    clauses.append(cont((i, 0), (j, 0)) + cont((i, 1), (j, 1)))
def covers(S):
    for i in range(m):
        for j in range(m):
            if i != j and not any((i, 0) in lines[l] and (j, 1) in lines[l] for l in S): return False
    for i, j in itertools.combinations(range(m), 2):
        if not any(((i, 0) in lines[l] and (j, 0) in lines[l]) or ((i, 1) in lines[l] and (j, 1) in lines[l]) for l in S): return False
    return True
found = []
with Solver(name='cadical153', bootstrap_with=clauses) as S:
    while S.solve():
        model = S.get_model()
        sel = [l for l in range(nL) if model[l] > 0]
        # shrink to minimal
        changed = True
        while changed:
            changed = False
            for l in list(sel):
                rest = [x for x in sel if x != l]
                if covers(rest): sel = rest; changed = True; break
        found.append(sel)
        S.add_clause([-var[l] for l in sel])
# verify minimality of each
for sel in found:
    assert covers(sel) and all(not covers([x for x in sel if x != l]) for l in sel)
assert len({frozenset(s) for s in found}) == len(found)
def canon(sel):
    best = None
    for perm in itertools.permutations(range(m)):
        for sw in (0, 1):
            img = sorted(tuple(sorted((perm[i], s ^ sw) for i, s in lines[l])) for l in sel)
            if best is None or img < best: best = img
    return tuple(best)
classes = {}
for sel in found:
    classes.setdefault(canon(sel), []).append(sel)
sizes = {}
for c in classes:
    key = tuple(sorted(len(x) for x in c)); sizes[key] = sizes.get(key, 0) + 1
print(f"m={m} variant={variant} candidate lines {nL}; minimal designs {len(found)}; classes {len(classes)}; time {time.time()-t0:.1f}s")
print("classes by line-size profile:", sizes)
out = [[list(map(list, ln)) for ln in c] for c in classes]
json.dump(out, open(f"designs/tight-{m}-{variant}.json", "w"))
