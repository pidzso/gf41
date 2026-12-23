"""polygonal_second.py: the second implementation of the polygonal searches (Theorem E, Section 7), with exact
arithmetic in Q(e^{i pi/(2m)}), for 3 <= m <= 18 and m = 20, 24: candidate set {p0, p1} + C_m (at most
2 + (2m-1)(2m-2) points), a pair has direction k iff Im(zeta^-k (q - q')) = 0 (exact), CP-SAT enumeration of
all solutions until complete, every solution re-checked by an independent exact richness test, and every
solution identified with one of S7, E9, S11, X12, X13 by an exact affine map (floats only propose the map,
the test of the map is exact in the field).  The affine classes printed before are grouped in floating point,
for display only.
Usage: python polygonal_second.py m [timelimit]"""
import sys, os, time, itertools, importlib.util, json
from fractions import Fraction as Fr
here = os.path.dirname(os.path.abspath(__file__))
sp_ = importlib.util.spec_from_file_location("cyclotomiclib", os.path.join(here, "cyclotomic_lib.py")); L = importlib.util.module_from_spec(sp_); sp_.loader.exec_module(L)
L.low_priority()
from ortools.sat.python import cp_model

m = int(sys.argv[1]); TL = float(sys.argv[2]) if len(sys.argv) > 2 else 780
t0 = time.time()
N = 4 * m; F = L.Cyc(N); h = 2 * m
z = F.zp
cand = [F.zero, F.one]; lab = ['p0', 'p1']
invs = {}
for a in range(1, h):
    for b in range(1, h):
        if a == b: continue
        c = (b - a) % N
        if c not in invs: invs[c] = F.inv(F.sub(z(c), z(-c)))
        q = F.mul(F.mul(z(a), F.sub(z(b), z(-b))), invs[c])
        cand.append(q); lab.append((a, b))
n = len(cand)
assert len(set(cand)) == n, "duplicate candidates"
conjs = [F.conj(q) for q in cand]
# direction classes
pairdir = {}
lines = []   # (k, [indices]) with >= 3 points
for k in range(h):
    zm, zk = z(-k), z(k)
    groups = {}
    for i in range(n):
        key = F.sub(F.mul(zm, cand[i]), F.mul(zk, conjs[i]))
        groups.setdefault(key, []).append(i)
    for g in groups.values():
        for i, j in itertools.combinations(g, 2):
            assert (i, j) not in pairdir
            pairdir[(i, j)] = k
        if len(g) >= 3: lines.append((k, g))
tprep = time.time() - t0
npairs = n * (n - 1) // 2
print(f"m={m} candidates={n} pairs={npairs} pairs-in-D2m={len(pairdir)} rich-candidate-lines={len(lines)} prep={tprep:.1f}s", flush=True)

M = cp_model.CpModel()
x = [M.NewBoolVar(f"x{i}") for i in range(n)]
M.Add(x[0] == 1); M.Add(x[1] == 1)
for i, j in itertools.combinations(range(n), 2):
    if (i, j) not in pairdir:
        M.AddBoolOr([x[i].Not(), x[j].Not()])
richk = {k: [] for k in range(h)}
for k, g in lines:
    r = M.NewBoolVar("")
    M.Add(sum(x[i] for i in g) >= 3).OnlyEnforceIf(r)
    M.Add(sum(x[i] for i in g) <= 2).OnlyEnforceIf(r.Not())
    richk[k].append(r)
G = {}
for k in range(h):
    g = M.NewBoolVar(f"G{k}"); G[k] = g
    if richk[k]:
        M.AddBoolOr(richk[k]).OnlyEnforceIf(g)
        for r in richk[k]: M.AddImplication(r, g)
    else:
        M.Add(g == 0)
for (i, j), k in pairdir.items():
    M.AddBoolOr([x[i].Not(), x[j].Not(), G[k]])

class CB(cp_model.CpSolverSolutionCallback):
    def __init__(s):
        super().__init__(); s.sols = []
    def on_solution_callback(s):
        s.sols.append(tuple(i for i in range(n) if s.Value(x[i])))
cb = CB()
S = cp_model.CpSolver()
S.parameters.enumerate_all_solutions = True
S.parameters.num_workers = 1
S.parameters.max_time_in_seconds = TL
st = S.Solve(M, cb)
sols = sorted(set(cb.sols))
print(f"status={S.StatusName(st)} solutions={len(sols)} (raw {len(cb.sols)}) solve={S.WallTime():.1f}s", flush=True)
complete = S.StatusName(st) in ("OPTIMAL", "INFEASIBLE")   # with enumerate_all_solutions OPTIMAL = all found
# independent exact re-check + numeric affine classes (display only; the identification of every solution is below)
classes = []
for sol in sols:
    P = [cand[i] for i in sol]
    ok, info = L.has_property_exact(F, P)
    assert ok, (sol, info)
    Pn = [F.num(p) for p in P]
    placed = False
    for c in classes:
        if len(c['Pn']) == len(Pn) and L.find_affine_num(Pn, c['Pn']) is not None:
            c['count'] += 1; placed = True; break
    if not placed:
        classes.append(dict(P=P, Pn=Pn, sol=sol, count=1, nd=L.ndirs_exact(F, P), info=info))
print(f"affine classes: {len(classes)}", flush=True)
K = L.known(F)
for c in classes:
    ident = []
    for name, T in K.items():
        if len(T) != len(c['P']): continue
        Tn = [F.num(p) for p in T]
        r = L.find_affine_num(c['Pn'], Tn)
        if r is not None:
            ex = L.affine_equiv_exact(F, c['P'], T, r[0], r[1])
            ident.append(f"{name}(exact={ex}, P-triple {[lab[c['sol'][t]] for t in r[0]]} -> {name} triple {r[1]})")
    print(f"  n={len(c['P'])} ndirs={c['nd']} richlines={c['info'][0]} sizes={c['info'][1]} normalised copies={c['count']} "
          f"ident={ident or 'NONE'} rep={[lab[i] for i in c['sol']]}", flush=True)
# identification of every solution by an exact affine map
def identify(P, names):
    """(name of the set of K that P is mapped onto by an exact affine map or None, was a candidate map proposed)"""
    Pn = [F.num(p) for p in P]; proposed = False
    for name in names:
        T = K[name]
        if len(T) != len(P): continue
        r = L.find_affine_num(Pn, [F.num(p) for p in T])
        if r is None: continue
        proposed = True
        if L.affine_equiv_exact(F, P, T, r[0], r[1]): return name, True
    return None, proposed
tally = {}
for sol in sols:
    name = identify([cand[i] for i in sol], K)[0]
    tally[name] = tally.get(name, 0) + 1
none = tally.pop(None, 0)
print(f"m={m} solutions={len(sols)} identified exactly={len(sols) - none} not identified={none} per set: "
      f"{', '.join(f'{k} {tally[k]}' for k in sorted(tally)) or '-'}", flush=True)
# control that must fail: S7 with its last point (the centroid) moved by 10^-9 passes the float search, not the exact test
S7m = K['S7'][:-1] + [F.add(K['S7'][-1], F.scal(Fr(1, 10**9), F.one))]
hit, proposed = identify(S7m, ['S7'])
print(f"control (S7 with one point moved by 10^-9): map proposed={proposed} identified={hit}", flush=True)
print(f"complete={complete} total {time.time() - t0:.1f}s")
