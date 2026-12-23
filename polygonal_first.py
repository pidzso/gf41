"""polygonal_first.py: the first implementation of the polygonal searches (Theorem E, Section 7), for
3 <= m <= 16.  After the reduction of Section 7 (p0 = (0,0), p1 = (1,0) on a line with exactly
two points; every other point in C_m), a CP-SAT model over {p0, p1} + C_m with the richness condition
written out, every pair with a direction outside D_2m forbidden; all solutions are enumerated until the
solver proves that no further solution exists (INFEASIBLE), and each is re-checked exactly and classified.
Usage: python polygonal_first.py m [maxsol] [sec]"""
import importlib.util, os, sys, time, itertools, math
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__))
def load(n, f):
    s = importlib.util.spec_from_file_location(n, os.path.join(here, f)); mm = importlib.util.module_from_spec(s); s.loader.exec_module(mm); return mm
L = load("lib", "construct_lib.py"); SAT = load("sat", "polygonal_first_sat.py")
import sympy as sp
from fractions import Fraction as Fr

def field(m):
    x = sp.Symbol("x"); mp_ = sp.Poly(sp.minimal_polynomial(2 * sp.cos(sp.pi / m), x), x)
    co = [Fr(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in reversed(mp_.all_coeffs())]
    lc = co[-1]; co = [c / lc for c in co]
    if len(co) == 2: K = L.NF([0, 1], "Q", 0.0); return K, K(-co[0]), mp_
    K = L.NF(co, f"Q(2cos(pi/{m}))", 2 * math.cos(math.pi / m)); return K, K.gen(), mp_

DK = [None]
def run(m, maxsol, sec):
    K, c, mpoly = field(m); M = 2 * m
    R = ((K(0), K(-1)), (K(1), c))
    V = [(K(1), K(0))]
    for _ in range(M - 1): V.append((R[0][0] * V[-1][0] + R[0][1] * V[-1][1], R[1][0] * V[-1][0] + R[1][1] * V[-1][1]))
    assert (R[0][0] * V[-1][0] + R[0][1] * V[-1][1], R[1][0] * V[-1][0] + R[1][1] * V[-1][1]) == V[0], "rotation order"
    mids = [((V[i][0] + V[(i + 1) % M][0]) / 2, (V[i][1] + V[(i + 1) % M][1]) / 2) for i in range(M)]
    D = []
    for v in V + mids:
        if not any(L.det(v, w).iszero() for w in D): D.append(v)
    assert len(D) == M, len(D)
    Dk = set(L.dirkey(d) for d in D); DK[0] = Dk
    # all chords of V have directions in D (sanity)
    assert all(L.dirkey(L.sub(V[j], V[i])) in Dk for i, j in itertools.combinations(range(M), 2))
    out = {}
    for case, p1 in (("vertex", V[0]), ("edge", mids[0])):
        O = (K(0), K(0)); C = [O, p1]
        for i, di in enumerate(D):
            for j, dj in enumerate(D):
                if i == j: continue
                # O + s di = p1 + u dj
                den = L.det(di, dj); s = L.det(p1, dj) / den
                q = (s * di[0], s * di[1])
                if q != O and q != p1 and q not in C: C.append(q)
        t0 = time.time()
        lines, pairdir = SAT.lines_of_candidates(C)
        forb = [(i, j) for (i, j), d in pairdir.items() if d not in Dk]
        res = solve(C, lines, pairdir, forb, maxsol, sec)
        out[case] = (len(C), len(forb), res, time.time() - t0)
    return K, mpoly, out

def solve(C, lines, pairdir, forb, maxsol, sec):
    from ortools.sat.python import cp_model
    t0 = time.time(); n = len(C)
    md = cp_model.CpModel(); x = [md.NewBoolVar(f"x{i}") for i in range(n)]
    md.Add(x[0] == 1); md.Add(x[1] == 1)
    # ordinary line p0p1: no other chosen point on it (automatic: C1 is off the line) -- assert
    for i, j in forb: md.AddBoolOr([x[i].Not(), x[j].Not()])
    dirof = {}
    for k, S in lines.items():
        S = sorted(S)
        if len(S) >= 3: dirof.setdefault(pairdir[(S[0], S[1])], []).append(S)
    z = {}
    for d, Ls in dirof.items():
        ys = []
        for S in Ls:
            y = md.NewBoolVar(""); md.Add(sum(x[i] for i in S) >= 3).OnlyEnforceIf(y); ys.append(y)
        zd = md.NewBoolVar(""); md.AddBoolOr(ys).OnlyEnforceIf(zd); z[d] = zd
    fs = set(forb)
    for (i, j), d in pairdir.items():
        if (i, j) in fs: continue
        if d in z: md.AddBoolOr([x[i].Not(), x[j].Not(), z[d]])
        else: md.AddBoolOr([x[i].Not(), x[j].Not()])
    md.Add(sum(x) >= 3)
    s = cp_model.CpSolver(); s.parameters.num_workers = 2
    found = []; classes = Counter(); status = None
    while len(found) < maxsol:
        left = sec - (time.time() - t0)
        if left <= 1: status = "TIME"; break
        s.parameters.max_time_in_seconds = left
        r = s.Solve(md); status = s.StatusName(r)
        if r not in (cp_model.OPTIMAL, cp_model.FEASIBLE): break
        X = [i for i in range(n) if s.Value(x[i])]
        P = [C[i] for i in X]
        st = L.structure(P); ok = st["ok"] and all(k in DK[0] for k in st["dirs"])
        inv = SAT.invariants(P) if ok else ("NOT AN EXAMPLE",)
        found.append((X, ok, inv)); classes[inv] += 1
        # block exactly this set: some chosen off, or some unchosen on
        md.AddBoolOr([x[i].Not() for i in X] + [x[i] for i in range(n) if i not in set(X)])
    return found, classes, status

if __name__ == "__main__":
    m = int(sys.argv[1]); maxsol = int(sys.argv[2]) if len(sys.argv) > 2 else 2000; sec = float(sys.argv[3]) if len(sys.argv) > 3 else 600
    T0 = time.time()
    KN = {SAT.invariants(P): k for k, P in L.examples().items()}
    K, mpoly, out = run(m, maxsol, sec)
    print(f"m={m}: directions of the regular {2 * m}-gon, field Q(c), c = 2cos(pi/{m}), min poly {mpoly.as_expr()}")
    for case, (nc, nf, (found, classes, status), dt) in out.items():
        print(f"  case {case}: {nc} candidates, {nf} forbidden pairs; solver ended {status} after {len(found)} solutions ({dt:.0f}s)")
        for inv, cnt in sorted(classes.items(), key=lambda kv: str(kv[0])):
            print(f"    {inv}: {cnt} sets -> {KN.get(inv, 'not a known invariant tuple')}")
    print(f"time {time.time() - T0:.0f}s")
