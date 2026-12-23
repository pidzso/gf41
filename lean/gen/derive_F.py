"""Re-derive the family F(s) from the construction, compare with the closed form,
and check the 15 rich lines / 10 ordinary pairs, exactly in Q(phi)(s) with phi a symbol reduced by phi^2 = phi + 1.
Also searches each pair's coordinate differences for a factorisation into bad factors (used for distinctness).
usage: python derive_F.py"""
import itertools
import sympy as sp

f, s = sp.symbols("phi s")
M = f**2 - f - 1


def red(e):
    """Reduce a rational function in (phi, s) modulo phi^2 = phi + 1; returns (num, den) with deg_phi <= 1."""
    n, d = sp.fraction(sp.together(e))
    n = sp.rem(sp.expand(n), M, f)
    d = sp.rem(sp.expand(d), M, f)
    # rationalise the denominator: (a + b phi)(a + b - b phi) = a^2 + ab - b^2
    a, b = sp.Poly(d, f).coeff_monomial(1), sp.Poly(d, f).coeff_monomial(f)
    conj = a + b - b * f
    n = sp.rem(sp.expand(n * conj), M, f)
    d = sp.expand(a**2 + a * b - b**2)
    return sp.factor(n), sp.factor(d)


def iszero(e):
    n, d = red(e)
    return sp.expand(n) == 0


def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def mul(t, p): return (t * p[0], t * p[1])
def cr(u, v): return u[0] * v[1] - u[1] * v[0]


def meet(P1, d1, P2, d2):
    t = cr(sub(P2, P1), d2) / cr(d1, d2)
    return add(P1, mul(t, d1))


def construction():
    tau = -1 / f**2
    u = (s - 1) / (s * tau + 1)
    p = {0: (0, 0), 4: (1, 0), 7: (0, 1), 6: (1 - s, s)}
    p[2] = mul(tau, p[6]); p[1] = add(p[6], mul(u, sub(p[4], p[2])))
    p[3] = meet(p[0], p[1], p[4], sub(p[7], p[1]))
    p[5] = meet(p[3], sub(p[7], p[3]), p[1], sub(p[3], p[2]))
    p[8] = meet(p[0], p[4], p[1], sub(p[6], p[1]))
    p[9] = meet(p[0], p[5], p[1], sub(p[4], p[1]))
    p[10] = meet(p[0], p[7], p[1], sub(p[2], p[1]))
    return [tuple(sp.sympify(c) for c in p[i]) for i in range(11)]


A = s - f**2
B = s + f
# closed form (C3), with tau written as phi - 2 (= -1/phi^2 when phi^2 = phi + 1)
CLOSED = [
    (0, 0),
    ((1 - s) / A, -f * s / A),
    ((f - 2) * (1 - s), (f - 2) * s),
    (-f**2 * (1 - s) / A, f**3 * s / A),
    (1, 0),
    (f * (1 - s) / B, -s / B),
    (1 - s, s),
    (0, 1),
    (-f**2, 0),
    (-f**3 * (1 - s) / B, f**2 * s / B),
    (0, -f**2),
]
CLOSED = [tuple(sp.sympify(c) for c in p) for p in CLOSED]
RICH = [[0, 1, 3], [0, 2, 6], [0, 4, 8], [0, 5, 9], [0, 7, 10], [1, 2, 10], [1, 4, 9], [1, 6, 8], [2, 3, 9], [2, 5, 8],
        [3, 4, 10], [3, 5, 7], [4, 6, 7], [5, 6, 10], [7, 8, 9]]

if __name__ == "__main__":
    P = construction()
    ok = all(iszero(P[i][k] - CLOSED[i][k]) for i in range(11) for k in range(2))
    print("construction == closed form (mod phi^2=phi+1):", ok)
    # also check the C3 description: F = {O} + Q + (-phi^2) Q with Q = {p4, p7, p2, p1, p5}
    Q = [4, 7, 2, 1, 5]; image = {4: 8, 7: 10, 2: 6, 1: 3, 5: 9}
    print("p_image = -phi^2 p_q:", all(iszero(CLOSED[image[q]][k] + f**2 * CLOSED[q][k]) for q in Q for k in range(2)))
    col = [iszero(cr(sub(CLOSED[b], CLOSED[a]), sub(CLOSED[c], CLOSED[a]))) for a, b, c in RICH]
    print("15 rich lines collinear:", all(col))
    pairs = list(itertools.combinations(range(11), 2))
    online = {tuple(sorted(q)) for r in RICH for q in itertools.combinations(r, 2)}
    print("pairs on rich lines:", len(online))
    for i, j in pairs:
        if (i, j) in online: continue
        d = sub(CLOSED[j], CLOSED[i])
        hits = [r for r in RICH if iszero(cr(d, sub(CLOSED[r[1]], CLOSED[r[0]])))]
        print(f"  ordinary pair {i}-{j} parallel to {hits}")
    # distinctness data
    for i, j in pairs:
        out = []
        for k in range(2):
            n, d = red(CLOSED[j][k] - CLOSED[i][k])
            out.append(str(n))
        print(f"  diff {i}-{j}: x num {out[0]} | y num {out[1]}")
