"""psi_first.py: the sequences Psi_m of Theorem F(a) (Section 8), built from R_eps as in the proof: the rounding f
of the directions of R_eps (sides to the adjacent odd column, every other pair to its column in R_0), cut
at beta, crossing times read from beta; each Psi_m is checked by pseudo_check_first.py (allowable sequence
by Lemma 8.1, every move with a block of length >= 3, none of length n) and its block structure is printed.
Usage: python psi_first.py m1 m2 ..."""
import sys, math, itertools, importlib.util, os
_d = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location("pc", os.path.join(_d, "pseudo_check_first.py")); PC = importlib.util.module_from_spec(_s); _s.loader.exec_module(PC)

def build(m, eps=1e-4):
    M2 = 2 * m
    P = [("O", 0j)] + [(t, (1 if t % 2 == 0 else 1 - eps) * complex(math.cos(math.pi*t/m), math.sin(math.pi*t/m))) for t in range(M2)]
    n = len(P)
    ang = {}; side = {}
    for x, y in itertools.combinations(range(n), 2):
        dz = P[y][1] - P[x][1]
        ang[x, y] = (math.atan2(dz.imag, dz.real) % math.pi) / (math.pi / M2)
        side[x, y] = P[x][0] != "O" and P[y][0] != "O" and (P[x][0] - P[y][0]) % M2 in (1, M2 - 1)
    def rnd(x, y):
        a = ang[x, y]
        if side[x, y]: return (2 * math.floor(a / 2) + 1) % M2      # nearest odd integer (a is near an even one)
        return round(a) % M2
    # lemma hypotheses: non-side offsets < side offsets < 1
    offs_ns = max(abs(ang[k] - round(ang[k])) if abs(ang[k] - round(ang[k])) < 0.5 else 0 for k in ang if not side[k])
    offs_s = [abs(ang[k] - round(ang[k])) for k in ang if side[k]]
    assert offs_ns < min(offs_s) and max(offs_s) < 0.5, (offs_ns, min(offs_s))
    beta = (offs_ns + min(offs_s)) / 2
    nrm = complex(-math.sin(beta * math.pi / M2), math.cos(beta * math.pi / M2))
    order = sorted(range(n), key=lambda i: (P[i][1] * nrm.conjugate()).real)
    lab = {order[r]: r for r in range(n)}
    T = {}
    for x, y in itertools.combinations(range(n), 2):
        c = rnd(x, y)
        # monotonicity of f along the circle from beta: real angle and column on the same side of beta
        a = ang[x, y]; ta = (a - beta) % M2; tc = (c - beta) % M2
        assert abs(ta - tc) < 1, (x, y, a, c)
        p, q = sorted((lab[x], lab[y])); T[p, q] = (c - 1) % M2      # columns 1,2,...,2m-1,0 after beta -> 0..2m-1
    return n, M2, T

for m in map(int, sys.argv[1:]):
    n, N, T = build(m)
    res = PC.check(n, N, T)
    # block sizes per column
    sizes = []
    for c in range(N):
        pr = [k for k, v in T.items() if v == c]
        par = {}
        def f(x):
            while par.setdefault(x, x) != x: x = par[x]
            return x
        for p, q in pr: par[f(p)] = f(q)
        cl = {}
        for p, q in pr:
            for x in (p, q): cl.setdefault(f(x), set()).add(x)
        sizes.append(tuple(sorted((len(s) for s in cl.values()), reverse=True)))
    print(f"m={m} n={n} N={N} check: {res}; block sizes (column 0, column 1): {sizes[0]} {sizes[1]}; distinct column types {len(set(sizes))}", flush=True)
