"""tight_second_solve.py: the second decision of the classes of minimal tight designs (Theorem C, proof in
Section 4.4): Groebner basis in the chart q_1 = (1,0), q_2 = (0,1), t = 1 for a and mu for b, equations
(2) of Lemma 4.2, non-degeneracy 1 - z mu (mu - 1) prod D_ij; prints the dimension and the basis elements
in mu alone.  Reads designs/tight-k-all.json (written by tight_second.py).
Usage: python tight_second_solve.py k classindex"""
import sys, json, itertools, time
import sympy as sp
m = int(sys.argv[1]); ci = int(sys.argv[2])
design = json.load(open(f"designs/tight-{m}-all.json"))[ci]
t0 = time.time()
mu, z = sp.symbols('mu z')
xs = [None, None] + list(sp.symbols(f'x2:{m}')); ys = [None, None] + list(sp.symbols(f'y2:{m}'))
def q(i):
    if i == 0: return (sp.Integer(1), sp.Integer(0))
    if i == 1: return (sp.Integer(0), sp.Integer(1))
    return (xs[i], ys[i])
def D(i, j):
    a, b = q(i), q(j); return sp.expand(a[0] * b[1] - a[1] * b[0])
def tt(s): return mu if s == 1 else sp.Integer(1)
eqs = []
for ln in design:
    for (i, si), (j, sj), (k, sk) in itertools.combinations(sorted(map(tuple, ln)), 3):
        e = sp.expand(tt(si) * D(j, k) + tt(sk) * D(i, j) + tt(sj) * D(k, i))
        if e != 0: eqs.append(e)
prodD = sp.Integer(1)
for i, j in itertools.combinations(range(m), 2): prodD *= D(i, j)
sat = sp.expand(1 - z * mu * (mu - 1) * prodD)
gens = [z] + xs[2:] + ys[2:] + [mu]
G = sp.groebner(eqs + [sat], *gens, order='grevlex')
desc = ' '.join(''.join('ab'[s] + str(i) for i, s in sorted(map(tuple, ln))) for ln in design)
if list(G.exprs) == [1]:
    print(f"m={m} class {ci} [{desc}]: EMPTY ({time.time()-t0:.1f}s)", flush=True); sys.exit()
# dimension: largest set of variables free of leading monomials
lms = [sp.Poly(g, *gens).monoms(order='grevlex')[0] for g in G.exprs]
dim = 0
for r in range(len(gens), 0, -1):
    for S in itertools.combinations(range(len(gens)), r):
        if all(any(lm[v] > 0 for v in range(len(gens)) if v not in S) for lm in lms):
            dim = r; break
    if dim: break
Gl = sp.groebner(G.exprs, *gens, order='lex')
mupolys = [sp.factor(g) for g in Gl.exprs if g.free_symbols <= {mu}]
print(f"m={m} class {ci} [{desc}]: dim {dim}; mu-polys {mupolys}; ({time.time()-t0:.1f}s)", flush=True)
for g in Gl.exprs:
    print("   ", sp.factor(g))
