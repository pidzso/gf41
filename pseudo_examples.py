"""pseudo_examples.py: pseudo-examples (Section 8: allowable sequences in which every move reverses a block of
length >= 3 and no move reverses all elements) found by CP-SAT in the formulation of Lemma 8.1: a crossing
time t(p,q) in {0..N-1} for every pair, conditions (i) and (ii) for every triple, every value taken, every
column with a triple of equal times.  A solution is appended to OUT as a line "n N p,q:t ..."; INFEASIBLE
means there is none.
Usage: python pseudo_examples.py n N timelimit [out.txt]"""
import sys, itertools, time
from ortools.sat.python import cp_model

n = int(sys.argv[1]); N = int(sys.argv[2]); TL = float(sys.argv[3]); out = sys.argv[4] if len(sys.argv) > 4 else None
m = cp_model.CpModel()
t = {}
for p, q in itertools.combinations(range(n), 2):
    t[p, q] = m.NewIntVar(0, N - 1, f"t{p}_{q}")
for p, q, r in itertools.combinations(range(n), 3):
    a, b, c = t[p, q], t[p, r], t[q, r]
    inc = m.NewBoolVar("")
    m.Add(a <= b).OnlyEnforceIf(inc); m.Add(b <= c).OnlyEnforceIf(inc)
    m.Add(a >= b).OnlyEnforceIf(inc.Not()); m.Add(b >= c).OnlyEnforceIf(inc.Not())
    # equality all-or-nothing: a == b  <=>  b == c
    eab = m.NewBoolVar(""); ebc = m.NewBoolVar("")
    m.Add(a == b).OnlyEnforceIf(eab); m.Add(a != b).OnlyEnforceIf(eab.Not())
    m.Add(b == c).OnlyEnforceIf(ebc); m.Add(b != c).OnlyEnforceIf(ebc.Not())
    m.Add(eab == ebc)
# richness: for each column, some triple has all three times equal to it
trip = list(itertools.combinations(range(n), 3))
for col in range(N):
    lits = []
    for p, q, r in trip:
        z = m.NewBoolVar("")
        m.Add(t[p, q] == col).OnlyEnforceIf(z); m.Add(t[p, r] == col).OnlyEnforceIf(z); m.Add(t[q, r] == col).OnlyEnforceIf(z)
        lits.append(z)
    m.AddBoolOr(lits)
# symmetry breaking: columns used in order of first use is hard; just fix t(0,1) = 0 is NOT valid in general; skip.
s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = TL; s.parameters.num_workers = 4
t0 = time.time(); st = s.Solve(m)
print("n", n, "N", N, "status", s.StatusName(st), f"{time.time()-t0:.1f}s")
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    T = {k: s.Value(v) for k, v in t.items()}
    line = " ".join(f"{p},{q}:{T[p,q]}" for p, q in sorted(T))
    print(line)
    if out:
        with open(out, "a") as f: f.write(f"{n} {N} {line}\n")
