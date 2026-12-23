"""Shared exact arithmetic, property checker and Lean emitter for the concrete GF41 examples.
Numbers are a + b*g with rational a, b, where g^2 = p + q*g (g = sqrt d: p = d, q = 0; g = phi: p = q = 1).
A field with g = None is Q itself."""
import itertools
from fractions import Fraction as Fr


class Fld:
    def __init__(self, name, gname, p, q):
        self.name, self.g, self.p, self.q = name, gname, Fr(p), Fr(q)

    def norm(self, a, b):
        # (a + b g)(a + b q - b g) = a^2 + a b q - b^2 p
        return a * a + a * b * self.q - b * b * self.p


class El:
    __slots__ = ("a", "b", "K")

    def __init__(self, K, a, b=0):
        self.K, self.a, self.b = K, Fr(a), Fr(b)

    def _c(self, o): return o if isinstance(o, El) else El(self.K, o)
    def __add__(self, o): o = self._c(o); return El(self.K, self.a + o.a, self.b + o.b)
    __radd__ = __add__
    def __sub__(self, o): o = self._c(o); return El(self.K, self.a - o.a, self.b - o.b)
    def __rsub__(self, o): return self._c(o) - self
    def __neg__(self): return El(self.K, -self.a, -self.b)

    def __mul__(self, o):
        o = self._c(o); K = self.K
        c0, c1, c2 = self.a * o.a, self.a * o.b + self.b * o.a, self.b * o.b
        return El(K, c0 + c2 * K.p, c1 + c2 * K.q)
    __rmul__ = __mul__

    def inv(self):
        K = self.K; n = K.norm(self.a, self.b); assert n != 0
        return El(K, (self.a + self.b * K.q) / n, -self.b / n)

    def __truediv__(self, o): return self * self._c(o).inv()
    def __eq__(self, o): o = self._c(o); return self.a == o.a and self.b == o.b
    def __hash__(self): return hash((self.a, self.b))
    def iszero(self): return self.a == 0 and self.b == 0
    def __repr__(self): return f"({self.a}+{self.b}{self.K.g})"


def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def add(p, q): return (p[0] + q[0], p[1] + q[1])
def smul(t, p): return (t * p[0], t * p[1])
def det(u, v): return u[0] * v[1] - u[1] * v[0]


def det_raw(u, v):
    """det(u, v) as (c0, c1, c2) = coefficients of 1, g, g^2 before reduction (u, v have linear entries)."""
    def m(x, y): return (x.a * y.a, x.a * y.b + x.b * y.a, x.b * y.b)
    A, B = m(u[0], v[1]), m(u[1], v[0])
    return tuple(A[k] - B[k] for k in range(3))


def intersect(p1, p2, q1, q2):
    d1, d2 = sub(p2, p1), sub(q2, q1); den = det(d1, d2)
    if den.iszero(): return None
    t = det(sub(q1, p1), d2) / den
    return add(p1, smul(t, d1))


def witnesses(P):
    """For each pair i<j: a triple (a,b,c) of distinct indices with b-a || j-i and c-a || j-i, or None.
    Prefers (i, j, k) when the pair itself lies on a line with a third point."""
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
    n = len(P)
    if len(set(P)) != n: return False
    if all(det(sub(P[1], P[0]), sub(P[k], P[0])).iszero() for k in range(n)): return False
    return all(w is not None for w in witnesses(P).values())


def ndirs(P):
    ds = []
    for x, y in itertools.combinations(P, 2):
        d = sub(y, x)
        if not any(det(d, e).iszero() for e in ds): ds.append(d)
    return len(ds)


def fr(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def lean_num(e, g):
    if e.b == 0 or g is None:
        assert e.b == 0
        return f"({fr(e.a)})"
    if e.a == 0: return f"({fr(e.b)} * {g})"
    return f"({fr(e.a)} + {fr(e.b)} * {g})"


def emit_example(name, P, K, hyp, hname="hr"):
    """Lean source for one concrete example. K.g None means rational (no generator, no hypothesis).
    hyp: Lean text of the hypothesis, e.g. 'r ^ 2 = 2'."""
    g = K.g; n = len(P)
    W = witnesses(P); assert all(W.values())
    binder = f"({g} : ℝ) ({hname} : {hyp}) " if g else ""
    args = f"{g} {hname} " if g else ""
    ptapp = f"{name}pt {g}" if g else f"{name}pt"
    lin_ne = "phi_lin_ne" if (K.q == 1) else "sqrt_lin_ne"
    L = []
    L.append(f"/-! ## {name} ({n} points) -/\n")
    pts = ", ".join(f"({lean_num(x, g)}, {lean_num(y, g)})" for x, y in P)
    L.append(f"/-- The points of {name}. -/\nnoncomputable def {name}pt {('(' + g + ' : ℝ) ') if g else ''}: Fin {n} → ℝ × ℝ :=\n  ![{pts}]\n")
    unfold = f"simp only [par, {name}pt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]"

    def par_proof(u, v):
        c0, c1, c2 = det_raw(u, v)
        # reduced value must be zero
        assert c0 + c2 * K.p == 0 and c1 + c2 * K.q == 0
        if c2 == 0 or g is None: return "linear_combination"
        return f"linear_combination ({fr(c2)} : ℝ) * {hname}"

    # par lemmas
    names = {}
    for (i, j), (a, b, c) in sorted(W.items()):
        d = sub(P[j], P[i])
        for tag, (x, y) in (("1", (a, b)), ("2", (a, c))):
            ln = f"{name}_par_{i}_{j}_{tag}"
            names[(i, j, tag)] = ln
            L.append(f"lemma {ln} {binder}:\n    par ({ptapp} {y} - {ptapp} {x}) ({ptapp} {j} - {ptapp} {i}) := by\n"
                     f"  {unfold}\n  {par_proof(sub(P[y], P[x]), d)}\n")
    # distinctness
    for i, j in itertools.combinations(range(n), 2):
        k = 0 if not (P[i][0] - P[j][0]).iszero() else 1
        dd = P[i][k] - P[j][k]; assert not dd.iszero()
        proj = "Prod.fst" if k == 0 else "Prod.snd"
        if g is None:
            body = f"  norm_num at hk"
        else:
            body = (f"  exact ({lin_ne} {hname} (a := ({fr(dd.a)} : ℝ)) (b := ({fr(dd.b)} : ℝ)) (by norm_num))\n"
                    f"    (by linear_combination hk)")
        L.append(f"lemma {name}_ne_{i}_{j} {binder}: {ptapp} {i} ≠ {ptapp} {j} := by\n  intro h\n"
                 f"  have hk := congrArg {proj} h\n  simp only [{name}pt, Matrix.cons_val] at hk\n{body}\n")
    # non-collinear triple
    tri = next(t for t in itertools.combinations(range(n), 3)
               if not det(sub(P[t[1]], P[t[0]]), sub(P[t[2]], P[t[0]])).iszero())
    a, b, c = tri
    c0, c1, c2 = det_raw(sub(P[b], P[a]), sub(P[c], P[a]))
    al, be = c0 + c2 * K.p, c1 + c2 * K.q
    if g is None:
        nc = f"  intro h\n  {unfold} at h\n  norm_num at h\n"
    else:
        nc = (f"  intro h\n  {unfold} at h\n  exact ({lin_ne} {hname} (a := ({fr(al)} : ℝ)) (b := ({fr(be)} : ℝ)) (by norm_num))\n"
              f"    (by linear_combination h - ({fr(c2)} : ℝ) * {hname})\n")
    L.append(f"lemma {name}_noncol {binder}:\n    ¬ par ({ptapp} {b} - {ptapp} {a}) ({ptapp} {c} - {ptapp} {a}) := by\n{nc}")
    # injectivity
    ne_lines = "\n".join(f"  · exact {name}_ne_{i}_{j} {args}" for i, j in itertools.combinations(range(n), 2))
    L.append(f"lemma {name}_inj {binder}: Function.Injective ({ptapp}) := by\n"
             f"  refine injective_of_lt _ ?_\n  intro i j hij\n"
             f"  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))\n{ne_lines}\n")
    # witnesses
    w_lines = "\n".join(
        f"  · exact ⟨{W[(i, j)][0]}, {W[(i, j)][1]}, {W[(i, j)][2]}, by decide, by decide, by decide, "
        f"{names[(i, j, '1')]} {args}, {names[(i, j, '2')]} {args}⟩"
        for i, j in itertools.combinations(range(n), 2))
    L.append(f"lemma {name}_wit {binder}: ∀ i j : Fin {n}, i < j → ∃ a b c : Fin {n}, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧\n"
             f"    par ({ptapp} b - {ptapp} a) ({ptapp} j - {ptapp} i) ∧ par ({ptapp} c - {ptapp} a) ({ptapp} j - {ptapp} i) := by\n"
             f"  intro i j hij\n  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))\n{w_lines}\n")
    L.append(f"/-- {name} is a set of {n} distinct points with the property. -/\n"
             f"theorem {name}_hasProperty {binder}:\n"
             f"    (Finset.univ.image ({ptapp})).card = {n} ∧ HasProperty (Finset.univ.image ({ptapp})) :=\n"
             f"  ⟨card_image_of_inj _ ({name}_inj {args}),\n"
             f"    hasProperty_of _ ({name}_inj {args}) ⟨{a}, {b}, {c}, {name}_noncol {args}⟩ ({name}_wit {args})⟩\n")
    return "\n".join(L), W, tri
