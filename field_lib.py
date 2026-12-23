"""field_lib.py: exact arithmetic in Q(sqrt d), richness test, affine equivalence and candidate sets, loaded by
rigid_deletions.py."""
from fractions import Fraction as Fr
import itertools


def field(d):
    class K:
        __slots__ = ("a", "b")
        D = d

        def __init__(s, a=0, b=0):
            s.a = Fr(a); s.b = Fr(b)

        @staticmethod
        def c(x):
            return x if isinstance(x, K) else K(x)

        def __add__(s, o): o = K.c(o); return K(s.a + o.a, s.b + o.b)
        __radd__ = __add__

        def __sub__(s, o): o = K.c(o); return K(s.a - o.a, s.b - o.b)

        def __rsub__(s, o): return K.c(o) - s

        def __neg__(s): return K(-s.a, -s.b)

        def __mul__(s, o): o = K.c(o); return K(s.a * o.a + d * s.b * o.b, s.a * o.b + s.b * o.a)
        __rmul__ = __mul__

        def __truediv__(s, o):
            o = K.c(o); n = o.a * o.a - d * o.b * o.b
            if n == 0: raise ZeroDivisionError
            return s * K(o.a / n, -o.b / n)

        def __rtruediv__(s, o): return K.c(o) / s

        def __eq__(s, o): o = K.c(o); return s.a == o.a and s.b == o.b

        def __hash__(s): return hash((s.a, s.b))

        def iszero(s): return s.a == 0 and s.b == 0

        def conj(s): return K(s.a, -s.b)

        def sign(s):
            a, b = s.a, s.b
            sa = (a > 0) - (a < 0); sb = (b > 0) - (b < 0)
            if sb == 0: return sa
            if sa == 0 or sa == sb: return sb
            # opposite signs: compare a^2 with d b^2
            return sa if a * a > d * b * b else sb

        def __float__(s): return float(s.a) + float(s.b) * d ** 0.5

        def __repr__(s): return f"({s.a}{'+' if s.b >= 0 else ''}{s.b}*r{d})"
    return K


def det(u, v): return u[0] * v[1] - u[1] * v[0]


def sub(p, q): return (p[0] - q[0], p[1] - q[1])


def dirkey(v):
    x, y = v
    if not y.iszero(): return (x / y, 1)
    return (1, 0)


def linekey(p, q):
    v = sub(q, p); dk = dirkey(v)
    if dk[1] == 1:   # direction (t,1): invariant x - t*y
        return (dk, p[0] - dk[0] * p[1])
    return (dk, p[1])


def analyse(P):
    """returns dict: ok, ndirs, rich line sizes, bad pairs (dirs without rich line), collinear flag."""
    n = len(P)
    assert len(set(P)) == n, "duplicate points"
    lines = {}
    for i, j in itertools.combinations(range(n), 2):
        lk = linekey(P[i], P[j])
        lines.setdefault(lk, set()).update((i, j))
    dirs = {}
    for lk, s in lines.items():
        dirs.setdefault(lk[0], []).append(len(s))
    collinear = len(lines) == 1
    bad = [dk for dk, sz in dirs.items() if max(sz) < 3]
    rich = sorted((len(s) for s in lines.values() if len(s) >= 3), reverse=True)
    return dict(ok=(not collinear and not bad), ndirs=len(dirs), rich=rich, nbad=len(bad), lines=lines)


def has_property(P):
    return analyse(P)["ok"]


def noncollinear(a, b, c): return not det(sub(b, a), sub(c, a)).iszero()


def affine_maps(P, Q, first_only=True):
    """all real affine maps sending set P onto set Q (any such map sends a triple of P to a triple of Q, so this is exhaustive)."""
    if len(P) != len(Q): return []
    n = len(P)
    base = None
    for t in itertools.combinations(range(n), 3):
        if noncollinear(*(P[i] for i in t)): base = t; break
    i0, j0, k0 = base
    A, B, C = P[i0], P[j0], P[k0]
    u, v = sub(B, A), sub(C, A); dd = det(u, v)
    coords = []
    for p in P:
        w = sub(p, A)
        coords.append((det(w, v) / dd, det(u, w) / dd))
    Qs = set(Q); out = []
    for a, b, c in itertools.permutations(range(n), 3):
        Qa, Qb, Qc = Q[a], Q[b], Q[c]
        if not noncollinear(Qa, Qb, Qc): continue
        uu, vv = sub(Qb, Qa), sub(Qc, Qa)
        ok = True; img = []
        for al, be in coords:
            q = (Qa[0] + al * uu[0] + be * vv[0], Qa[1] + al * uu[1] + be * vv[1])
            if q not in Qs: ok = False; break
            img.append(q)
        if ok and len(set(img)) == n:
            out.append((a, b, c))
            if first_only: return out
    return out


def conjset(P): return [(p[0].conj(), p[1].conj()) for p in P]


def affine_field_rational(P):
    """True iff all affine coordinates relative to one non-collinear triple of P are rational (i.e. F(P) = Q)."""
    n = len(P)
    for t in itertools.combinations(range(n), 3):
        if noncollinear(*(P[i] for i in t)): break
    A, B, C = (P[i] for i in t)
    u, v = sub(B, A), sub(C, A); dd = det(u, v)
    for p in P:
        w = sub(p, A)
        for x in (det(w, v) / dd, det(u, w) / dd):
            if x.b != 0: return False
    return True


def intersect(l1, l2):
    """lines as (point, dir vector); returns point or None if parallel."""
    p, u = l1; q, v = l2
    dd = det(u, v)
    if dd.iszero(): return None
    t = det(sub(q, p), v) / dd
    return (p[0] + t * u[0], p[1] + t * u[1])


def spanned_lines(P):
    """dict linekey -> sorted list of indices."""
    lines = {}
    for i, j in itertools.combinations(range(len(P)), 2):
        lines.setdefault(linekey(P[i], P[j]), set()).update((i, j))
    return {k: sorted(s) for k, s in lines.items()}


def polygon_seed(K, verts):
    """vertices + all crossing points of chords (a,c),(b,d), a<b<c<d (strictly interior crossings)."""
    n = len(verts); pts = set(verts)
    for a, b, c, d in itertools.combinations(range(n), 4):
        x = intersect((verts[a], sub(verts[c], verts[a])), (verts[b], sub(verts[d], verts[b])))
        pts.add(x)
    return list(pts)


def closure(P, m, ml, R2=None, include_seed=True):
    """intersections of lines with >= m points of P, kept if on >= ml such lines and |x|^2 <= R2 (Euclidean)."""
    L = [(P[s[0]], sub(P[s[1]], P[s[0]])) for k, s in spanned_lines(P).items() if len(s) >= m]
    cnt = {}
    for i, j in itertools.combinations(range(len(L)), 2):
        x = intersect(L[i], L[j])
        if x is None: continue
        cnt.setdefault(x, set()).update((i, j))
    out = set(P) if include_seed else set()
    for x, s in cnt.items():
        if len(s) < ml: continue
        if R2 is not None and (x[0] * x[0] + x[1] * x[1] - R2).sign() > 0: continue
        out.add(x)
    return list(out), len(L)


def sat_enumerate(C, k, max_threads=2, time_limit=600, maximize=False, kmax=None):
    """CP-SAT: choose subset S of C, |S| >= k, with the property. enumerate all (x-projection) solutions, or maximize."""
    from ortools.sat.python import cp_model
    n = len(C)
    lines = spanned_lines(C)
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    bydir = {}
    for lk, s in lines.items():
        if len(s) >= 3: bydir.setdefault(lk[0], []).append(s)
    y_by_dir = {}
    for dk, ls in bydir.items():
        ys = []
        for s in ls:
            y = m.NewBoolVar("")
            m.Add(sum(x[i] for i in s) >= 3).OnlyEnforceIf(y)
            m.Add(sum(x[i] for i in s) <= 2).OnlyEnforceIf(y.Not())
            ys.append(y)
        z = m.NewBoolVar("")
        m.AddBoolOr(ys).OnlyEnforceIf(z)
        for y in ys: m.AddImplication(y, z)
        y_by_dir[dk] = z
    for i, j in itertools.combinations(range(n), 2):
        dk = linekey(C[i], C[j])[0]
        z = y_by_dir.get(dk)
        if z is None: m.AddBoolOr([x[i].Not(), x[j].Not()])
        else: m.AddBoolOr([x[i].Not(), x[j].Not(), z])
    for lk, s in lines.items():
        if len(s) >= k:
            ss = set(s); m.Add(sum(x[i] for i in range(n) if i not in ss) >= 1)
    m.Add(sum(x) >= k)
    if kmax is not None: m.Add(sum(x) <= kmax)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = max_threads
    solver.parameters.max_time_in_seconds = time_limit
    if maximize:
        m.Maximize(sum(x))
        st = solver.Solve(m)
        sol = [i for i in range(n) if solver.Value(x[i])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
        return solver.StatusName(st), sol, solver.ObjectiveValue() if sol else None, solver.BestObjectiveBound()
    sols = set()

    class CB(cp_model.CpSolverSolutionCallback):
        def __init__(s): super().__init__()

        def on_solution_callback(s):
            sols.add(frozenset(i for i in range(n) if s.Value(x[i])))
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_workers = 1
    st = solver.Solve(m, CB())
    return solver.StatusName(st), sols
