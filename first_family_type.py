"""first_family_type.py: exact follow-up, in the first computation at n = 11 (Section 9.1, Theorem A), of the two
two-parameter types whose verdict involves a one-dimensional solution component: for each component the
equations are checked to vanish identically in the free parameter and the non-degeneracy polynomials not
to; for the genuine family (the type of F(1/3), Proposition 5.1) one member is built exactly and checked.
Reads types/first-11.txt (written by enum_first).
Usage: python first_family_type.py"""
import os, importlib.util, itertools
import sympy as sp
H = os.path.dirname(os.path.abspath(__file__))
def load(f, m):
    s = importlib.util.spec_from_file_location(m, os.path.join(H, f)); x = importlib.util.module_from_spec(s); s.loader.exec_module(x); return x
R = load("realize_small.py", "realizesmall"); HD = load("first_two_parameter.py", "hd")
def tidy(e):
    """sympy's nsimplify works through floats: the result is accepted only after an exact comparison"""
    e = sp.simplify(e); v = sp.nsimplify(e); assert sp.simplify(v - e) == 0
    return v
cap = {}
def grab(nums, neq, dens, params, X, n):
    cap["v"] = (nums, neq, dens, params, X); return ("captured", None)
R.decide = grab
lines = {}
with open(os.path.join(H, "types/first-11.txt")) as f:
    for k, line in enumerate(f):
        if k in (53740, 2050890): lines[k] = line
for k, comps in ((53740, [sp.Integer(1)]), (2050890, [(-3 + sp.sqrt(5)) / 2, (-3 - sp.sqrt(5)) / 2])):
    n, classes = HD.to_a3(lines[k])
    R.realize(classes, n)
    nums, neq, dens, params, X = cap["v"]
    s0, s1 = params
    print("type", k, "params", params)
    for v in comps:
        eqz = all(sp.simplify(sp.expand(u.subs(s0, v))) == 0 for u in nums)
        ndz = [e for e in list(neq) + list(dens) if sp.simplify(sp.together(e.subs(s0, v))) == 0]
        print("  s0 =", v, ": all equations identically 0 in s1:", eqz, "; non-degeneracy polys identically 0:", len(ndz))
        if eqz and not ndz:
            sub = {s0: v, s1: sp.Rational(1, 3)}
            pts = [(tidy(X[i][0].as_expr().subs(sub)), tidy(X[i][1].as_expr().subs(sub))) for i in range(n)]
            # property check over Q(sqrt5) by exact sympy zero tests
            def z(e): return sp.simplify(e) == 0
            dirs = []
            for i, j in itertools.combinations(range(n), 2):
                d = (pts[j][0] - pts[i][0], pts[j][1] - pts[i][1])
                assert not (z(d[0]) and z(d[1])), "repeated point"
                for C in dirs:
                    e = C[0]
                    if z(d[0] * e[1] - d[1] * e[0]): C[1].append((i, j)); break
                else: dirs.append((d, [(i, j)]))
            ok = True
            for d, prs in dirs:
                par = list(range(n))
                def fd(x):
                    while par[x] != x: x = par[x]
                    return x
                for i, j in prs: par[fd(i)] = fd(j)
                sizes = {}
                for i, j in prs: sizes.setdefault(fd(i), set()).update((i, j))
                if max(len(v_) for v_ in sizes.values()) < 3: ok = False
            print("    member at s1 = 1/3: property", ok, "directions", len(dirs))
