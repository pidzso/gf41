"""Exact arithmetic in Q[g]/(m(g)) for any irreducible m, property checker and Lean emitter.
Elements are coefficient tuples (c0, c1, ..., c_{d-1}) of 1, g, ..., g^(d-1). Certificates for Lean are computed
with sympy on the unreduced Lean expressions:
  * par identity: det = q * m (linear_combination q * hm),
  * c != 0: g_inv * C = 1 + h * m, so 1 = 0 follows from C = 0 (linear_combination g_inv * hk - h * hm).
The hypothesis hm is written `m(g) = 0` (lhs - rhs = m)."""
import itertools
from fractions import Fraction as Fr
import sympy as sp

G = sp.Symbol("g")


class Fld:
    def __init__(self, name, gname, mcoeffs):
        """mcoeffs: monic minimal polynomial coefficients [m0, m1, ..., m_{d-1}, 1] (m = sum m_i g^i)."""
        self.name, self.g = name, gname
        self.m = [Fr(c) for c in mcoeffs]; self.d = len(mcoeffs) - 1
        self.msym = sum(sp.Rational(c) * G**i for i, c in enumerate(mcoeffs))

    def hyp(self):
        """Lean text of the hypothesis m(g) = 0."""
        terms = []
        for i in range(self.d, -1, -1):
            c = self.m[i]
            if c == 0: continue
            mon = "1" if i == 0 else (self.g if i == 1 else f"{self.g} ^ {i}")
            if i == 0: t = fr(c)
            elif c == 1: t = mon
            else: t = f"{fr(c)} * {mon}"
            terms.append(t)
        return " + ".join(terms).replace("+ -", "- ") + " = 0"


def fr(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


class El:
    __slots__ = ("c", "K")

    def __init__(self, K, c):
        self.K = K
        if not isinstance(c, (list, tuple)): c = [c]
        c = [Fr(x) for x in c] + [Fr(0)] * (K.d - len(c))
        self.c = tuple(c)

    def _c(self, o): return o if isinstance(o, El) else El(self.K, o)
    def __add__(self, o): o = self._c(o); return El(self.K, [x + y for x, y in zip(self.c, o.c)])
    __radd__ = __add__
    def __neg__(self): return El(self.K, [-x for x in self.c])
    def __sub__(self, o): return self + (-self._c(o))
    def __rsub__(self, o): return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o); d = self.K.d; p = [Fr(0)] * (2 * d - 1)
        for i in range(d):
            for j in range(d):
                p[i + j] += self.c[i] * o.c[j]
        for k in range(2 * d - 2, d - 1, -1):  # g^k = g^(k-d) * (-(m0 + ... + m_{d-1} g^(d-1)))
            x = p[k]; p[k] = Fr(0)
            for i in range(d): p[k - d + i] -= x * self.K.m[i]
        return El(self.K, p[:d])
    __rmul__ = __mul__

    def inv(self):
        e = sp.Poly(self.sym(), G); m = sp.Poly(self.K.msym, G)
        iv = sp.invert(e.as_expr(), m.as_expr(), G)
        return from_sym(self.K, iv)

    def __truediv__(self, o): return self * self._c(o).inv()
    def __eq__(self, o): o = self._c(o); return self.c == o.c
    def __hash__(self): return hash(self.c)
    def iszero(self): return all(x == 0 for x in self.c)
    def sym(self): return sum(sp.Rational(x.numerator, x.denominator) * G**i for i, x in enumerate(self.c))
    def __repr__(self): return "El" + str(tuple(str(x) for x in self.c))


def from_sym(K, e):
    r = sp.rem(sp.expand(e), K.msym, G)
    p = sp.Poly(r, G)
    return El(K, [Fr(str(p.coeff_monomial(G**i))) for i in range(K.d)])


def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def det(u, v): return u[0] * v[1] - u[1] * v[0]


def witnesses(P):
    n = len(P); W = {}
    for i, j in itertools.combinations(range(n), 2):
        d = sub(P[j], P[i])
        k = next((k for k in range(n) if k not in (i, j) and det(sub(P[k], P[i]), d).iszero()), None)
        if k is not None: W[(i, j)] = (i, j, k); continue
        found = None
        for a, b, c in itertools.permutations(range(n), 3):
            if b < c and det(sub(P[b], P[a]), d).iszero() and det(sub(P[c], P[a]), d).iszero():
                found = (a, b, c); break
        W[(i, j)] = found
    return W


def has_property(P):
    if len(set(P)) != len(P): return False
    if all(det(sub(P[1], P[0]), sub(P[k], P[0])).iszero() for k in range(len(P))): return False
    return all(w is not None for w in witnesses(P).values())


def ndirs(P):
    ds = []
    for x, y in itertools.combinations(P, 2):
        d = sub(y, x)
        if not any(det(d, e).iszero() for e in ds): ds.append(d)
    return len(ds)


def lean_el(e):
    K = e.K; parts = []
    for i, c in enumerate(e.c):
        if c == 0: continue
        mon = "" if i == 0 else (K.g if i == 1 else f"{K.g} ^ {i}")
        parts.append(f"{fr(c)}" if i == 0 else f"{fr(c)} * {mon}")
    if not parts: return "(0)"
    return "(" + " + ".join(parts) + ")"


def lsym(e):
    """sympy polynomial in G -> Lean text in the generator name."""
    raise NotImplementedError


def emit_example(name, P, K, hname):
    g = K.g; n = len(P); W = witnesses(P); assert all(W.values())
    binder = f"({g} : ℝ) ({hname} : {K.hyp()}) "
    args = f"{g} {hname} "
    ptapp = f"{name}pt {g}"
    tl = lambda e: "(" + str(sp.expand(e)).replace("**", " ^ ").replace("g", g) + ")"
    L = [f"/-! ## {name} ({n} points) -/\n"]
    pts = ", ".join(f"({lean_el(x)}, {lean_el(y)})" for x, y in P)
    L.append(f"/-- The points of {name}. -/\nnoncomputable def {name}pt ({g} : ℝ) : Fin {n} → ℝ × ℝ :=\n  ![{pts}]\n")
    unfold = f"simp only [par, {name}pt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]"

    def detsym(u, v): return sp.expand(u[0].sym() * v[1].sym() - u[1].sym() * v[0].sym())

    def zero_cert(D):
        q, r = sp.div(D, K.msym, G); assert sp.expand(r) == 0
        return f"linear_combination {tl(q)} * {hname}"

    def nonzero_cert(C, hk):
        """from hk : (C = 0 as lhs - rhs) derive 1 = 0."""
        Cr = sp.rem(C, K.msym, G); assert Cr != 0
        gi = sp.invert(Cr, K.msym, G)
        h, r = sp.div(sp.expand(gi * C - 1), K.msym, G); assert sp.expand(r) == 0
        return (f"  have h10 : (1 : ℝ) = 0 := by linear_combination {tl(gi)} * {hk} - {tl(h)} * {hname}\n"
                f"  norm_num at h10\n")

    names = {}
    for (i, j), (a, b, c) in sorted(W.items()):
        d = sub(P[j], P[i])
        for tag, (x, y) in (("1", (a, b)), ("2", (a, c))):
            ln = f"{name}_par_{i}_{j}_{tag}"; names[(i, j, tag)] = ln
            L.append(f"lemma {ln} {binder}:\n    par ({ptapp} {y} - {ptapp} {x}) ({ptapp} {j} - {ptapp} {i}) := by\n"
                     f"  {unfold}\n  {zero_cert(detsym(sub(P[y], P[x]), d))}\n")
    for i, j in itertools.combinations(range(n), 2):
        k = 0 if not (P[i][0] - P[j][0]).iszero() else 1
        proj = "Prod.fst" if k == 0 else "Prod.snd"
        C = sp.expand(P[i][k].sym() - P[j][k].sym())
        L.append(f"lemma {name}_ne_{i}_{j} {binder}: {ptapp} {i} ≠ {ptapp} {j} := by\n  intro h\n"
                 f"  have hk := congrArg {proj} h\n  simp only [{name}pt, Matrix.cons_val] at hk\n"
                 + nonzero_cert(C, "hk"))
    tri = next(t for t in itertools.combinations(range(n), 3)
               if not det(sub(P[t[1]], P[t[0]]), sub(P[t[2]], P[t[0]])).iszero())
    a, b, c = tri
    Dn = detsym(sub(P[b], P[a]), sub(P[c], P[a]))
    L.append(f"lemma {name}_noncol {binder}:\n    ¬ par ({ptapp} {b} - {ptapp} {a}) ({ptapp} {c} - {ptapp} {a}) := by\n"
             f"  intro h\n  {unfold} at h\n" + nonzero_cert(Dn, "h"))
    ne_lines = "\n".join(f"  · exact {name}_ne_{i}_{j} {args}" for i, j in itertools.combinations(range(n), 2))
    L.append(f"lemma {name}_inj {binder}: Function.Injective ({ptapp}) := by\n"
             f"  refine injective_of_lt _ ?_\n  intro i j hij\n"
             f"  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))\n{ne_lines}\n")
    w_lines = "\n".join(
        f"  · exact ⟨{W[(i, j)][0]}, {W[(i, j)][1]}, {W[(i, j)][2]}, by decide, by decide, by decide, "
        f"{names[(i, j, '1')]} {args}, {names[(i, j, '2')]} {args}⟩"
        for i, j in itertools.combinations(range(n), 2))
    L.append(f"lemma {name}_wit {binder}: ∀ i j : Fin {n}, i < j → ∃ k0 k1 k2 : Fin {n}, k0 ≠ k1 ∧ k0 ≠ k2 ∧ k1 ≠ k2 ∧\n"
             f"    par ({ptapp} k1 - {ptapp} k0) ({ptapp} j - {ptapp} i) ∧ par ({ptapp} k2 - {ptapp} k0) ({ptapp} j - {ptapp} i) := by\n"
             f"  intro i j hij\n  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))\n{w_lines}\n")
    L.append(f"/-- {name} is a set of {n} distinct points with the property. -/\n"
             f"theorem {name}_hasProperty {binder}:\n"
             f"    (Finset.univ.image ({ptapp})).card = {n} ∧ HasProperty (Finset.univ.image ({ptapp})) :=\n"
             f"  ⟨card_image_of_inj _ ({name}_inj {args}),\n"
             f"    hasProperty_of _ ({name}_inj {args}) ⟨{a}, {b}, {c}, {name}_noncol {args}⟩ ({name}_wit {args})⟩\n")
    return "\n".join(L)
