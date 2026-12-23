"""q5_lib.py: exact Q(sqrt5) closure and CP-SAT helpers, loaded by family_lib.py."""
import itertools, time, sys, os
import importlib.util as _u
_sp = _u.spec_from_file_location("q5field", os.path.join(os.path.dirname(os.path.abspath(__file__)), "q5_field.py"))
Q = _u.module_from_spec(_sp); _sp.loader.exec_module(Q)
from ortools.sat.python import cp_model

def closure_round(P, R2=None, rich_only=False):
    """P plus all pairwise intersections of the lines spanned by P (only lines with >=3 points of P if rich_only),
    kept if |X|^2 <= R2 (exact; R2 = (num, den) rational or None for no cap). Returns (new set, #lines, #intersections before cap)."""
    P = list(P); L = Q.spanned_lines(P)
    keys = [k for k, v in L.items() if (len(v) >= 3 or not rich_only)]
    out = set(P); allX = set()
    for a, b in itertools.combinations(keys, 2):
        X = Q.meet(a, b)
        if X is None: continue
        allX.add(X)
    for X in allX:
        if R2 is None or Q.within(X, R2): out.add(X)
    return out, len(keys), len(allX | set(P))

def sort_pts(S):
    import math
    return sorted(S, key=lambda p: (round(math.hypot(*Q.eucl(p)), 9), round(math.atan2(Q.eucl(p)[1], Q.eucl(p)[0]), 9)))

def structure(cand):
    """lines (key -> sorted point indices) and directions (dk -> list of line keys) among the candidates, exact."""
    n = len(cand); L = {}
    for i in range(n):
        for j in range(i + 1, n):
            k = Q.line_through(cand[i], cand[j])
            s = L.get(k)
            if s is None: L[k] = {i, j}
            else: s.add(i); s.add(j)
    D = {}
    for k in L: D.setdefault(k[0], []).append(k)
    return L, D

def build_model(cand, L, D, minsize=3, maxsize=None, forbid=(), require=(), orb=None):
    """orb: optional list, orb[i] = orbit id of point i; then x_i is the orbit variable (symmetric examples only)."""
    n = len(cand); m = cp_model.CpModel()
    if orb is None: x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    else:
        y = {o: m.NewBoolVar(f"y{o}") for o in sorted(set(orb))}; x = [y[orb[i]] for i in range(n)]
    nclauses = 0
    if orb is not None:  # pair (a,b) needed only up to the group: one endpoint the first point of its orbit (sound for invariant sets)
        first = {}
        for i in range(n): first.setdefault(orb[i], i)
        isrep = [first[orb[i]] == i for i in range(n)]
    for dk, keys in D.items():
        pairs = []
        for k in keys:
            pts = sorted(L[k])
            for a in range(len(pts)):
                for b in range(a + 1, len(pts)):
                    if orb is None or isrep[pts[a]] or isrep[pts[b]]: pairs.append((pts[a], pts[b]))
        if not pairs: continue
        rich = [k for k in keys if len(L[k]) >= 3]
        if rich:
            Dv = m.NewBoolVar("")
            rs = []
            for k in rich:
                r = m.NewBoolVar(""); m.Add(sum(x[i] for i in L[k]) >= 3).OnlyEnforceIf(r); rs.append(r)
            m.AddBoolOr(rs).OnlyEnforceIf(Dv)
        for a, b in pairs:
            if rich: m.AddBoolOr([x[a].Not(), x[b].Not(), Dv])
            else: m.AddBoolOr([x[a].Not(), x[b].Not()])
            nclauses += 1
    for k, pts in L.items():  # non-collinear: only lines that could hold a whole solution
        if len(pts) >= minsize: m.Add(sum(x) - sum(x[i] for i in pts) >= 1)
    m.Add(sum(x) >= minsize)
    if maxsize is not None: m.Add(sum(x) <= maxsize)
    for F_ in forbid: m.AddBoolOr([x[i].Not() for i in F_])
    for i in require: m.Add(x[i] == 1)
    return m, x, nclauses

def solve_max(cand, L, D, minsize=3, tlim=600, workers=2, **kw):
    m, x, _ = build_model(cand, L, D, minsize, **kw)
    m.Maximize(sum(x))
    s = cp_model.CpSolver(); s.parameters.num_workers = workers; s.parameters.max_time_in_seconds = tlim
    t = time.time(); st = s.Solve(m)
    sol = [i for i in range(len(cand)) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and s.Value(x[i])]
    return s.StatusName(st), sol, s.BestObjectiveBound(), time.time() - t

def feasible(cand, L, D, minsize, tlim=600, workers=2, maxsize=None, forbid=()):
    m, x, _ = build_model(cand, L, D, minsize, maxsize, forbid)
    s = cp_model.CpSolver(); s.parameters.num_workers = workers; s.parameters.max_time_in_seconds = tlim
    t = time.time(); st = s.Solve(m)
    sol = [i for i in range(len(cand)) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and s.Value(x[i])]
    return s.StatusName(st), sol, time.time() - t

def enumerate_all(cand, L, D, minsize, tlim=600, maxsize=None):
    m, x, _ = build_model(cand, L, D, minsize, maxsize)
    class CB(cp_model.CpSolverSolutionCallback):
        def __init__(s): super().__init__(); s.sols = []
        def on_solution_callback(s): s.sols.append(frozenset(i for i in range(len(cand)) if s.Value(x[i])))
    s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = tlim
    cb = CB(); t = time.time(); st = s.Solve(m, cb)
    return s.StatusName(st), set(cb.sols), time.time() - t

def classify(sets_of_points):
    """group point sets into affine classes (exact). Returns list of (rep, members)."""
    classes = []
    for S in sorted(sets_of_points, key=lambda S: -len(S)):
        inv = Q.invariants(S)
        for c in classes:
            if c[0] == inv and Q.affeq(c[1], S): c[2].append(S); break
        else: classes.append([inv, list(S), [S]])
    return [(c[1], c[2], c[0]) for c in classes]

def fmt_pt(p):
    def fe(e): return f"({e[0]}{'+' if e[1] >= 0 else ''}{e[1]}r5)/{e[2]}" if e[1] else (f"{e[0]}/{e[2]}" if e[2] != 1 else f"{e[0]}")
    return f"[{fe(p[0])}, {fe(p[1])}]"
