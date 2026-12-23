"""polygonal_first_sat.py: the CP-SAT model of polygonal_first.py: x_p (point chosen), y_l (line l holds >= 3
chosen points), z_d (some rich line in direction d); for every pair p, q of direction d: x_p + x_q <= 1 + z_d;
solutions re-checked exactly and enumerated with blocking clauses."""
import importlib.util, os, time, itertools
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lib", os.path.join(here, "construct_lib.py")); L = importlib.util.module_from_spec(spec); spec.loader.exec_module(L)

def linekey(p, q):
    # line through p, q: a x + b y = c normalised
    a = q[1] - p[1]; b = p[0] - q[0]; c = a * p[0] + b * p[1]
    if not a.iszero(): inv = a.inv(); return (("1",), (b * inv).c, (c * inv).c)
    inv = b.inv(); return (("0",), (c * inv).c)

def lines_of_candidates(C):
    n = len(C); lines = {}; pairdir = {}
    for i, j in itertools.combinations(range(n), 2):
        k = linekey(C[i], C[j]); lines.setdefault(k, set()).update((i, j))
        pairdir[(i, j)] = L.dirkey(L.sub(C[j], C[i]))
    return lines, pairdir

def invariants(P):
    st = L.structure(P)
    on = sum(1 for i, j in itertools.combinations(range(len(P)), 2) if any(i in S and j in S for S in st["rich"]))
    return (len(P), len(st["dirs"]), tuple(sorted(Counter(len(S) for S in st["rich"]).items())), on)

def solve(C, kmin=7, maxsol=50, sec=600, threads=2, maximize=False, lines_pd=None):
    from ortools.sat.python import cp_model
    t0 = time.time()
    lines, pairdir = lines_pd if lines_pd else lines_of_candidates(C)
    n = len(C)
    m = cp_model.CpModel(); x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    rich = [(k, sorted(S)) for k, S in lines.items() if len(S) >= 3]
    dirof = {}
    for k, S in rich:
        i, j = S[0], S[1]; dirof.setdefault(pairdir[(i, j)], []).append(S)
    z = {}
    for d, Ls in dirof.items():
        ys = []
        for S in Ls:
            y = m.NewBoolVar(""); m.Add(sum(x[i] for i in S) >= 3).OnlyEnforceIf(y); ys.append(y)
        zd = m.NewBoolVar(""); m.AddBoolOr(ys).OnlyEnforceIf(zd); z[d] = zd
    for (i, j), d in pairdir.items():
        if d in z: m.AddBoolOr([x[i].Not(), x[j].Not(), z[d]])
        else: m.AddBoolOr([x[i].Not(), x[j].Not()])
    m.Add(sum(x) >= kmin)
    if maximize: m.Maximize(sum(x))
    s = cp_model.CpSolver(); s.parameters.num_workers = threads
    found = []; classes = Counter(); status = None
    while len(found) < maxsol:
        left = sec - (time.time() - t0)
        if left <= 1: status = "time"; break
        s.parameters.max_time_in_seconds = left
        r = s.Solve(m); status = s.StatusName(r)
        if r not in (cp_model.OPTIMAL, cp_model.FEASIBLE): break
        X = [i for i in range(n) if s.Value(x[i])]
        P = [C[i] for i in X]
        ok = L.structure(P)["ok"]
        inv = invariants(P) if ok else ("NOT AN EXAMPLE",)
        found.append((X, ok, inv)); classes[inv] += 1
        m.AddBoolOr([x[i].Not() for i in X])
        if maximize:
            # after the optimum, keep enumerating at that size only
            m.ClearObjective(); m.Add(sum(x) >= len(X)); maximize = False
    return found, classes, status, time.time() - t0
