"""tight_first_solve.py: exact solver for a design of the shape {O} u Q u lam Q (Lemma 4.2), loaded by
tight_first.py.  Chart q_1 = (1,0), q_2 = (0,1), q_k = (x_k, y_k); unknowns x_k, y_k, mu = 1/lam; equations
(2) of Lemma 4.2 per signed line; non-degeneracy 1 - z mu (mu-1) prod D_ij.  Returns the Groebner basis, the
elimination polynomial in mu and the dimension of the solution set over C."""
import itertools, time
import sympy as sp

MU = sp.Symbol("mu")
Z = sp.Symbol("z")


def chart_vars(m):
    xs = [sp.Symbol(f"x{k}") for k in range(2, m)]; ys = [sp.Symbol(f"y{k}") for k in range(2, m)]
    return xs, ys


def chart_D(m):
    xs, ys = chart_vars(m)
    q = [(sp.Integer(1), sp.Integer(0)), (sp.Integer(0), sp.Integer(1))] + list(zip(xs, ys))

    def D(i, j): return sp.expand(q[i][0] * q[j][1] - q[i][1] * q[j][0])
    return q, D, xs, ys


def triple_eq(tr, D):
    (i, si), (j, sj), (k, sk) = tr
    t = {s: (sp.Integer(1) if s == "a" else MU) for s in "ab"}
    return sp.expand(t[sk] * D(i, j) + t[si] * D(j, k) + t[sj] * D(k, i))


def krull_dim(G, gens):
    lms = [sp.Poly(g, *gens).monoms(order="grevlex")[0] for g in G]
    best = 0
    n = len(gens)
    for size in range(n, 0, -1):
        for S in itertools.combinations(range(n), size):
            Sset = set(S)
            if all(any(e > 0 and v not in Sset for v, e in enumerate(lm)) for lm in lms):
                return size
    return 0


def solve_design(m, triples, extra=(), lex=True, timeout_note=""):
    q, D, xs, ys = chart_D(m)
    eqs = [triple_eq(tr, D) for tr in triples] + list(extra)
    eqs = [e for e in eqs if e != 0]
    prod = MU * (MU - 1)
    for i, j in itertools.combinations(range(m), 2): prod *= D(i, j)
    sat = sp.expand(1 - Z * prod)
    gens = [Z] + xs + ys + [MU]
    t0 = time.time()
    G = sp.groebner(eqs + [sat], *gens, order="grevlex")
    res = dict(t_grevlex=time.time() - t0)
    if list(G.exprs) == [1]:
        res.update(empty=True, dim=-1, mupoly=None); return res
    res["empty"] = False
    res["dim"] = krull_dim(G.exprs, gens)
    if lex:
        t1 = time.time()
        GL = sp.groebner(eqs + [sat], *gens, order="lex")
        res["t_lex"] = time.time() - t1
        el = [g for g in GL.exprs if g.free_symbols <= {MU}]
        res["mupoly"] = sp.factor(el[0]) if el else 0
        res["lex"] = GL.exprs
    res["grevlex"] = G.exprs
    return res


def parse(s):
    """'a0a1b4' -> ((0,'a'),(1,'a'),(4,'b'))"""
    return tuple((int(s[k + 1:k + 2]), s[k]) for k in range(0, len(s), 2))


if __name__ == "__main__":
    # self-test 1: S7's design on Z3 must give mu = -2 (lam = -1/2), dimension 0
    r = solve_design(3, [parse("a0a1b2"), parse("a1a2b0"), parse("a2a0b1")])
    print("S7 design:", r["empty"], r["dim"], r["mupoly"], f"{r['t_grevlex']:.1f}s")
    # self-test 2: F's design must give mu^2 + 3 mu + 1 and dimension 1
    F = ["a0a1b4", "a0a2b3", "a0b1b2", "b0a1b3", "a1b2a3", "b0a2b4", "b0a3a4", "b1a2a4", "b1a3b4", "b2b3a4"]
    r = solve_design(5, [parse(s) for s in F])
    print("F design:", r["empty"], r["dim"], r["mupoly"], f"{r['t_grevlex']:.1f}s {r.get('t_lex', 0):.1f}s")
    # self-test 3: a design that must be empty: F's design plus a0a1a2 (a0, a1 lie on a0a1b4 already)
    r = solve_design(5, [parse(s) for s in F + ["a0a1a2"]])
    print("F + a0a1a2 (must be empty):", r["empty"], r["dim"])
