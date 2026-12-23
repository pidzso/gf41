"""tight_first.py: the first enumeration and decision of minimal tight designs for k = |Q| <= 5 (Theorem C,
Definition 4.3, proof in Section 4.4).  A design is a set of signed lines on a_i, b_i (i < k), pairwise
sharing at most one signed point, covering every {a_i, b_j}, i != j, and for each i < j one of {a_i, a_j},
{b_i, b_j}; the SAT model enumerates exactly the inclusion-minimal designs, which are reduced modulo
relabelling and the exchange of a and b, and each class is decided by a Groebner basis in the chart
q_1 = (1,0), q_2 = (0,1) with mu (mu - 1) prod D_ij != 0 imposed by an extra variable (tight_first_solve.py).
Writes designs/tight-first-k.json.
Usage: python tight_first.py k [timelimit_s]"""
import sys, os, itertools, time, json, importlib.util
from pysat.solvers import Cadical153
from pysat.card import CardEnc
_d = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location("tightsolve", os.path.join(_d, "tight_first_solve.py")); S = importlib.util.module_from_spec(_s); _s.loader.exec_module(S)
import sympy as sp

m = int(sys.argv[1]); TL = float(sys.argv[2]) if len(sys.argv) > 2 else 1100
t0 = time.time()
lines = []
for k in range(3, m + 1):
    for idx in itertools.combinations(range(m), k):
        for sg in itertools.product("ab", repeat=k):
            lines.append(tuple(zip(idx, sg)))
LID = {l: n + 1 for n, l in enumerate(lines)}


def pairs(l): return [frozenset(p) for p in itertools.combinations(l, 2)]


cover = {}
for l in lines:
    for p in pairs(l): cover.setdefault(p, []).append(LID[l])
clauses = []
# partial linear space: two lines sharing a signed pair are not both chosen
for p, ls in cover.items():
    for a, b in itertools.combinations(ls, 2): clauses.append([-a, -b])
# coverage
for i in range(m):
    for j in range(m):
        if i != j: clauses.append(list(cover[frozenset({(i, 'a'), (j, 'b')})]))
for i, j in itertools.combinations(range(m), 2):
    clauses.append(cover[frozenset({(i, 'a'), (j, 'a')})] + cover[frozenset({(i, 'b'), (j, 'b')})])
# minimality for pure lines: chosen pure line l -> some pair {i,j} of l whose partner pair (other sign) is uncovered
top = len(lines)
for l in lines:
    if len({s for _, s in l}) > 1: continue
    s0 = l[0][1]; o = 'b' if s0 == 'a' else 'a'
    aux = []
    for (i, _), (j, _) in itertools.combinations(l, 2):
        top += 1; u = top   # u -> partner pair {i:o, j:o} uncovered
        for x in cover[frozenset({(i, o), (j, o)})]: clauses.append([-u, -x])
        aux.append(u)
    clauses.append([-LID[l]] + aux)


def canon(sol):
    best = None
    for perm in itertools.permutations(range(m)):
        for sw in (False, True):
            key = tuple(sorted(tuple(sorted((perm[i], (('b' if s == 'a' else 'a') if sw else s)) for i, s in l)) for l in sol))
            if best is None or key < best: best = key
    return best


classes = {}
nsol = 0
with Cadical153(bootstrap_with=clauses) as so:
    while so.solve():
        model = so.get_model()
        sol = [lines[v - 1] for v in model if 0 < v <= len(lines)]
        nsol += 1
        c = canon(sol)
        classes.setdefault(c, 0); classes[c] += 1
        so.add_clause([-LID[l] for l in sol])
        if time.time() - t0 > TL: print("TIME LIMIT in enumeration"); break
print(f"m={m}: {len(lines)} candidate lines; {nsol} minimal tight designs; {len(classes)} classes mod S_{m} x swap; {time.time() - t0:.1f} s", flush=True)
out = []
nonempty = 0
for c in sorted(classes, key=lambda c: (len(c), c)):
    tri = [t for l in c for t in itertools.combinations(l, 3)]
    t1 = time.time()
    r = S.solve_design(m, tri, lex=False)
    rec = dict(design=["".join(f"{s}{i}" for i, s in l) for l in c], count=classes[c], empty=r["empty"], dim=r["dim"],
               t=round(time.time() - t1, 2))
    if not r["empty"]:
        nonempty += 1
        r2 = S.solve_design(m, tri, lex=True)
        rec["mupoly"] = str(r2["mupoly"]); rec["lex"] = [str(g) for g in r2["lex"]]
        print("  NONEMPTY", rec["design"], "dim", rec["dim"], "mu:", rec["mupoly"], flush=True)
    out.append(rec)
    if time.time() - t0 > TL: print("TIME LIMIT in solving"); break
json.dump(out, open(os.path.join(_d, "designs", f"tight-first-{m}.json"), "w"), indent=0)
print(f"solved {len(out)} of {len(classes)} classes, {nonempty} nonempty; total {time.time() - t0:.1f} s")
