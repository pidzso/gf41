"""c11_closure.py: the one-step line closure (all intersections of all lines spanned by a set) over Q(a);
loaded by c11_extensions.py for its brute-force check."""
import itertools, time, os, math
import importlib.util as _u
_sp = _u.spec_from_file_location("c11field", os.path.join(os.path.dirname(os.path.abspath(__file__)), "c11_field.py"))
Q = _u.module_from_spec(_sp); _sp.loader.exec_module(Q)
from ortools.sat.python import cp_model

def closure_round(P):
    """P plus all pairwise intersections of all lines spanned by P (uncapped)."""
    P = list(P); L = Q.spanned_lines(P); keys = list(L)
    out = set(P)
    for a, b in itertools.combinations(keys, 2):
        X = Q.meet(a, b)
        if X is not None: out.add(X)
    return out, len(keys)

def sort_pts(S):
    return sorted(S, key=lambda p: (round(math.hypot(*Q.eucl(p)), 9), round(math.atan2(Q.eucl(p)[1], Q.eucl(p)[0]), 9), Q.fmt_pt(p)))

def structure(cand):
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

def build_model(cand, L, D, minsize=3, maxsize=None, require=()):
    n = len(cand); m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    for dk, keys in D.items():
        pairs = []
        for k in keys:
            pts = sorted(L[k])
            pairs += list(itertools.combinations(pts, 2))
        rich = [k for k in keys if len(L[k]) >= 3]
        if rich:
            Dv = m.NewBoolVar(""); rs = []
            for k in rich:
                r = m.NewBoolVar(""); m.Add(sum(x[i] for i in L[k]) >= 3).OnlyEnforceIf(r); rs.append(r)
            m.AddBoolOr(rs).OnlyEnforceIf(Dv)
        for a, b in pairs:
            if rich: m.AddBoolOr([x[a].Not(), x[b].Not(), Dv])
            else: m.AddBoolOr([x[a].Not(), x[b].Not()])
    for k, pts in L.items():
        if len(pts) >= minsize: m.Add(sum(x) - sum(x[i] for i in pts) >= 1)
    m.Add(sum(x) >= minsize)
    if maxsize is not None: m.Add(sum(x) <= maxsize)
    for i in require: m.Add(x[i] == 1)
    return m, x

def enumerate_all(cand, L, D, minsize, tlim=600, maxsize=None):
    m, x = build_model(cand, L, D, minsize, maxsize)
    class CB(cp_model.CpSolverSolutionCallback):
        def __init__(s): super().__init__(); s.sols = []
        def on_solution_callback(s): s.sols.append(frozenset(i for i in range(len(cand)) if s.Value(x[i])))
    s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = tlim
    cb = CB(); t = time.time(); st = s.Solve(m, cb)
    return s.StatusName(st), set(cb.sols), time.time() - t

def solve_max(cand, L, D, minsize=3, tlim=600, workers=2):
    m, x = build_model(cand, L, D, minsize)
    m.Maximize(sum(x))
    s = cp_model.CpSolver(); s.parameters.num_workers = workers; s.parameters.max_time_in_seconds = tlim
    t = time.time(); st = s.Solve(m)
    sol = [i for i in range(len(cand)) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and s.Value(x[i])]
    return s.StatusName(st), sol, s.BestObjectiveBound(), time.time() - t

def sig(S):
    """per-point affine invariant: sorted sizes of the rich lines through the point"""
    L = Q.spanned_lines(S); s = {i: [] for i in range(len(S))}
    for v in L.values():
        if len(v) >= 3:
            for i in v: s[i].append(len(v))
    return [tuple(sorted(s[i])) for i in range(len(S))]

def strong_inv(S): return (Q.invariants(S), tuple(sorted(sig(S))))

def affeq(Aset, B):
    """exact affine equivalence, complete (signature pruning only uses affine invariants)."""
    Aset, B = list(Aset), list(B)
    if len(Aset) != len(B): return False
    sa, sb = sig(Aset), sig(B)
    if sorted(sa) != sorted(sb): return False
    tri = next(t for t in itertools.combinations(range(len(Aset)), 3) if not Q.collinear([Aset[i] for i in t]))
    Bs = frozenset(B)
    cands = [[j for j in range(len(B)) if sb[j] == sa[i]] for i in tri]
    for j0 in cands[0]:
        for j1 in cands[1]:
            if j1 == j0: continue
            for j2 in cands[2]:
                if j2 in (j0, j1): continue
                f = Q.affmap(tuple(Aset[i] for i in tri), (B[j0], B[j1], B[j2]))
                if f and frozenset(f(p) for p in Aset) == Bs: return True
    return False

def autgroup(S):
    """order of the affine automorphism group (number of ordered images of a fixed non-collinear triple)."""
    S = list(S); sa = sig(S); Ss = frozenset(S)
    tri = next(t for t in itertools.combinations(range(len(S)), 3) if not Q.collinear([S[i] for i in t]))
    c = 0
    for j in itertools.permutations(range(len(S)), 3):
        if any(sa[j[k]] != sa[tri[k]] for k in range(3)): continue
        f = Q.affmap(tuple(S[i] for i in tri), tuple(S[k] for k in j))
        if f and frozenset(f(p) for p in S) == Ss: c += 1
    return c

def field_degree(S):
    """degree over Q of the field generated by the coordinates of S in the frame of its first non-collinear triple
    (1 if all rational, else 3, since K has no proper intermediate field)."""
    S = list(S)
    tri = next(t for t in itertools.combinations(range(len(S)), 3) if not Q.collinear([S[i] for i in t]))
    Z, E1, E2 = Q.O, (Q.ONE, Q.ZERO), (Q.ZERO, Q.ONE)
    f = Q.affmap(tuple(S[i] for i in tri), (Z, E1, E2))
    for p in S:
        for c in f(p):
            if c[1] or c[2]: return 3
    return 1
