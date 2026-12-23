"""c11_cubic.py: Proposition 6.2, exact with sympy: the mirror-symmetric ansatz O, e1, e2, A e1, A e2, v = (t,1-t),
v', B v, B v', C v, C v'; the collinearities give B and C and A^2 (A-1)(t^3 - 2t^2 + 3t - 1); discriminant -23,
one real root; the parallelism conditions of the ordinary pairs as factored products; a Groebner basis of all
conditions, saturated by A(A-1): {A + t, A^3 + 2A^2 + 3A + 1}.
Usage: python c11_cubic.py"""
import sympy as sp
A, t, B, C = sp.symbols('A t B C')
O = sp.Matrix([0, 0]); e1 = sp.Matrix([1, 0]); e2 = sp.Matrix([0, 1])
v = sp.Matrix([t, 1 - t]); vp = sp.Matrix([1 - t, t])
# labels (C11 indices in the order of Section 6.1): 0 O, 1 e1, 2 e2, 3 A e1, 4 A e2, 5 B v, 6 B v', 7 C v, 8 C v', 9 v, 10 v'
P = {0: O, 1: e1, 2: e2, 3: A * e1, 4: A * e2, 5: B * v, 6: B * vp, 7: C * v, 8: C * vp, 9: v, 10: vp}
cr = lambda u, w: u[0] * w[1] - u[1] * w[0]
col = lambda i, j, k: sp.expand(cr(P[j] - P[i], P[k] - P[i]))
# rich lines of C11 (index sets, Section 6.1); three mirror pairs give the equations
rich = [{0, 1, 3}, {0, 2, 4}, {0, 5, 7, 9}, {0, 6, 8, 10}, {1, 2, 9, 10}, {1, 4, 6}, {2, 3, 5}, {3, 8, 9}, {4, 7, 10}, {3, 6, 7}, {4, 5, 8}]
eqs = []
for L in rich:
    Ls = sorted(L)
    for k in Ls[2:]:
        e = col(Ls[0], Ls[1], k)
        if e != 0:
            eqs.append(e)
eqs = list({sp.factor(e) for e in eqs})
print('nonzero collinearity conditions:', eqs)
L1 = col(1, 4, 6); L2 = col(3, 8, 9)
sol = sp.solve([L1, L2], [B, C], dict=True)
print('B, C from {1,4,6} and {3,8,9}:', sol)
s = sol[0]
L3 = sp.factor(sp.numer(sp.together(col(3, 6, 7).subs(s))))
print('{3,6,7} after substitution, numerator:', L3)
f = t**3 - 2 * t**2 + 3 * t - 1
print('disc f =', sp.discriminant(f, t), '| real roots of f:', sp.Poly(f, t).count_roots(), '| f(t) = -m(-t):', sp.expand(f + ((-t)**3 + 2 * t**2 - 3 * t + 1)) == 0)
# all other collinearities with B, C substituted
rest = [sp.factor(sp.numer(sp.together(e.subs(s)))) for e in eqs]
print('all collinearity numerators:', rest)
# parallel conditions: each pair not on a rich line parallel to the rich line with the same direction in C11.
# Pair -> rich line read from C11 exactly (numeric a only to identify; then imposed symbolically)
a = sp.nsolve(sp.Symbol('x')**3 + 2 * sp.Symbol('x')**2 + 3 * sp.Symbol('x') + 1, -0.43)
num = {k: sp.Matrix([sp.N(c.subs({A: a, t: -a, B: 1 / a, C: 1 / a**2}), 30) for c in P[k]]) for k in P}
ordinary = [(i, j) for i in range(11) for j in range(i + 1, 11) if not any({i, j} <= L for L in rich)]
par = []
for i, j in ordinary:
    d = num[j] - num[i]
    best = None
    for L in rich:
        x, y = sorted(L)[:2]
        if abs(cr(d, num[y] - num[x])) < 1e-9:
            best = (x, y)
    assert best is not None, (i, j)
    e = sp.factor(sp.numer(sp.together(cr(P[j] - P[i], P[best[1]] - P[best[0]]).subs(s))))
    par.append(e)
    print('pair', (i, j), 'parallel to rich line through', best, ':', e)
print('number of ordinary pairs', len(ordinary))
G = sp.groebner([sp.numer(sp.together(x)) for x in par] + [L3], t, A, order='lex')
print('Groebner (lex t > A) of parallels + L3:', [sp.factor(g) for g in G.exprs])
# remove degenerate A=0, A=1: saturate
z = sp.Symbol('z')
G2 = sp.groebner([sp.numer(sp.together(x)) for x in par] + [L3, z * A * (A - 1) - 1], z, t, A, order='lex')
print('saturated by A(A-1):', [sp.factor(g) for g in G2.exprs if not g.has(z)])
