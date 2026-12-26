"""Generate TheoremF.lean: the family F(s) in closed form, all identities with certificates.
Every polynomial identity is reduced modulo phi^2 - phi - 1 with an explicit quotient (for linear_combination).
usage: python gen_F.py out.lean"""
import sys, os, itertools
import sympy as sp
from derive_F import CLOSED, RICH, f, s, M, A, B, construction, iszero, sub, cr

r5 = sp.sqrt(5); PHI = (1 + r5) / 2

# Lean text of the coordinates; must agree with CLOSED (checked below)
LEAN = [
    ("0", "0"),
    ("(1 - s) / (s - φ ^ 2)", "-φ * s / (s - φ ^ 2)"),
    ("(φ - 2) * (1 - s)", "(φ - 2) * s"),
    ("-φ ^ 2 * (1 - s) / (s - φ ^ 2)", "φ ^ 3 * s / (s - φ ^ 2)"),
    ("1", "0"),
    ("φ * (1 - s) / (s + φ)", "-s / (s + φ)"),
    ("1 - s", "s"),
    ("0", "1"),
    ("-φ ^ 2", "0"),
    ("-φ ^ 3 * (1 - s) / (s + φ)", "φ ^ 2 * s / (s + φ)"),
    ("0", "-φ ^ 2"),
]
DEN = {1: "A", 3: "A", 5: "B", 9: "B"}


def to_sym(t): return sp.sympify(t.replace("^", "**").replace("φ", "phi"), locals={"phi": f, "s": s})


for i in range(11):
    for k in range(2):
        assert sp.simplify(to_sym(LEAN[i][k]) - CLOSED[i][k]) == 0, (i, k)


def lean(e):
    """sympy polynomial (in phi, s) -> Lean text."""
    t = str(sp.expand(e)).replace("**", " ^ ").replace("phi", "φ")
    return "(" + t + ")"


def dens(*idx):
    d = set(DEN[i] for i in idx if i in DEN)
    return ("A" in d, "B" in d)


def Dexpr(a, b):
    """(sympy, lean) for A^a * B^b."""
    e = A**a * B**b
    parts = []
    if a: parts.append(f"(s - φ ^ 2) ^ {a}")
    if b: parts.append(f"(s + φ) ^ {b}")
    return e, " * ".join(parts) if parts else None


def Dne(a, b):
    parts = []
    if a: parts.append(f"(pow_ne_zero {a} hA)")
    if b: parts.append(f"(pow_ne_zero {b} hB)")
    if len(parts) == 2: return f"(mul_ne_zero {parts[0]} {parts[1]})"
    return parts[0]


def quot(N):
    q, r = sp.div(sp.expand(N), M, f)
    assert sp.expand(r) == 0, r
    return sp.expand(q)


UNF = "simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]"
BIND = "(φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0)"
ARGS = "φ s hφ hA hB"


def par_lemma(name, x, y, i, j):
    """par (p_y - p_x) (p_j - p_i)."""
    u = sub(CLOSED[y], CLOSED[x]); v = sub(CLOSED[j], CLOSED[i])
    a1, b1 = dens(x, y); a2, b2 = dens(i, j)
    a, b = int(a1) + int(a2), int(b1) + int(b2)
    De, Dl = Dexpr(a, b)
    N = sp.cancel(sp.together(cr(u, v) * De))
    assert sp.fraction(N)[1] == 1 or sp.fraction(N)[1].is_number, N
    N = sp.expand(N)
    q = quot(N)
    st = f"lemma {name} {BIND} :\n    par (Fpt φ s {y} - Fpt φ s {x}) (Fpt φ s {j} - Fpt φ s {i}) := by\n  {UNF}\n"
    if Dl is None:
        return st + f"  linear_combination {lean(q)} * hφ\n"
    return st + (f"  refine (mul_eq_zero_iff_right {Dne(a, b)}).mp\n"
                 f"    (Eq.trans ?_ (show {lean(N)} = 0 by linear_combination {lean(q)} * hφ))\n"
                 f"  field_simp\n  ring\n")


def phi_form(c):
    """c in Q(sqrt5) (sympy number) -> (alpha, beta) with c = alpha + beta*phi."""
    c = sp.nsimplify(sp.expand(c), [r5])
    a, b = sp.Rational(c.subs(r5, 0)), sp.Rational(sp.expand((c - c.subs(r5, 0)) / r5))
    assert sp.simplify(a + b * r5 - c) == 0
    return a - b, 2 * b


def frl(x): return f"({sp.Rational(x)} : ℝ)"


def coord_analysis(i, j, k):
    """x_i - x_j (k-th coordinate): returns dict with D exponents, N, c, Pi exps, R (gamma or None)."""
    e = CLOSED[i][k] - CLOSED[j][k]
    a, b = dens(i, j)
    De, Dl = Dexpr(int(a), int(b))
    N = sp.expand(sp.cancel(sp.together(e * De)))
    Nr = sp.rem(N, M, f)
    Nn = sp.expand(Nr.subs(f, PHI))
    if Nn == 0: return None
    c, facs = sp.factor_list(Nn, s, extension=r5)
    ea = eb = 0; R = []
    for fac, m in facs:
        p = sp.Poly(fac, s)
        assert p.degree() == 1
        lc = p.LC(); c = c * lc**m; root = -p.nth(0) / lc
        root = sp.nsimplify(sp.expand(root), [r5])
        if root == 0: ea += m
        elif root == 1: eb += m
        else: R.append((root, m))
    assert len(R) <= 1 and all(m == 1 for _, m in R)
    return dict(a=int(a), b=int(b), N=N, c=c, ea=ea, eb=eb, R=(R[0][0] if R else None))


def ne_lemma(i, j):
    an = [coord_analysis(i, j, k) for k in range(2)]
    pick = next((k for k in range(2) if an[k] is not None and an[k]["R"] is None), None)
    use = [pick] if pick is not None else [0, 1]
    L = [f"lemma F_ne_{i}_{j} (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)\n"
         f"    (hB : s + φ ≠ 0) : Fpt φ s {i} ≠ Fpt φ s {j} := by\n  intro h"]
    Rs = []
    for k in use:
        d = an[k]; assert d is not None
        proj = "Prod.fst" if k == 0 else "Prod.snd"
        xi, xj = LEAN[i][k], LEAN[j][k]
        De, Dl = Dexpr(d["a"], d["b"])
        al, be = phi_form(d["c"])
        cl = f"({frl(al)} + {frl(be)} * φ)"
        Pi_l = f"(s ^ {d['ea']} * (s - 1) ^ {d['eb']})"
        Pi_s = s**d["ea"] * (s - 1)**d["eb"]
        c_s = al + be * f
        if d["R"] is not None:
            ga, gb = phi_form(d["R"]); R_l = f"(s - ({frl(ga)} + {frl(gb)} * φ))"; R_s = s - (ga + gb * f)
        else:
            R_l, R_s = "1", sp.Integer(1)
        target = sp.expand(c_s * Pi_s * R_s)
        D_l = Dl if Dl else "1"
        q = quot(target - d["N"])
        L.append(f"  have hk{k} := congrArg {proj} h\n  simp only [Fpt, Matrix.cons_val] at hk{k}")
        tac = "ring" if Dl is None else "field_simp\n    ring"
        L.append(f"  have e{k} : (({xi} : ℝ) - ({xj})) * {D_l} = {lean(d['N'])} := by\n    {tac}")
        L.append(f"  have f{k} : ({cl} * {Pi_l}) * {R_l} = 0 := by\n"
                 f"    linear_combination (-1 : ℝ) * e{k} + {D_l} * hk{k} + {lean(q)} * hφ")
        L.append(f"  have hc{k} : {cl} * {Pi_l} ≠ 0 :=\n"
                 f"    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))")
        if d["R"] is None:
            L.append(f"  exact hc{k} (by linear_combination f{k})")
        else:
            L.append(f"  have g{k} := (mul_eq_zero.mp f{k}).resolve_left hc{k}")
            Rs.append((ga, gb))
    if len(Rs) == 2:
        (a0, b0), (a1, b1) = Rs
        da, db = a0 - a1, b0 - b1
        assert (da, db) != (0, 0)
        L.append(f"  exact (phi_lin_ne hφ (a := {frl(da)}) (b := {frl(db)}) (by norm_num)) (by linear_combination g1 - g0)")
    return "\n".join(L) + "\n"


def bad_factor_form(N):
    """N polynomial in (phi, s), nonzero mod M: return (c, ea, eb, eA, eB) with N = c s^ea (s-1)^eb A^eA B^eB mod M."""
    Nn = sp.expand(sp.rem(N, M, f).subs(f, PHI))
    c, facs = sp.factor_list(Nn, s, extension=r5)
    e = dict(s=0, s1=0, A=0, B=0)
    for fac, m in facs:
        p = sp.Poly(fac, s); assert p.degree() == 1
        lc = p.LC(); c = c * lc**m; root = sp.nsimplify(sp.expand(-p.nth(0) / lc), [r5])
        if root == 0: e["s"] += m
        elif root == 1: e["s1"] += m
        elif sp.simplify(root - PHI**2) == 0: e["A"] += m
        elif sp.simplify(root + PHI) == 0: e["B"] += m
        else: raise ValueError(f"non-bad root {root}")
    return c, e


def cross_text(x, y, i, j):
    X = lambda k, a: LEAN[a][k]
    return (f"(({X(0, y)} : ℝ) - ({X(0, x)})) * (({X(1, j)}) - ({X(1, i)})) - "
            f"(({X(1, y)}) - ({X(1, x)})) * (({X(0, j)}) - ({X(0, i)}))")


def nonpar_lemma(name, x, y, i, j):
    """¬ par (p_y - p_x) (p_j - p_i), for s outside the bad set."""
    u = sub(CLOSED[y], CLOSED[x]); v = sub(CLOSED[j], CLOSED[i])
    a1, b1 = dens(x, y); a2, b2 = dens(i, j)
    a, b = int(a1) + int(a2), int(b1) + int(b2)
    De, Dl = Dexpr(a, b)
    N = sp.expand(sp.cancel(sp.together(cr(u, v) * De)))
    c, e = bad_factor_form(N)
    al, be = phi_form(c)
    cl = f"({frl(al)} + {frl(be)} * φ)"
    Pi_l = f"(s ^ {e['s']} * (s - 1) ^ {e['s1']} * (s - φ ^ 2) ^ {e['A']} * (s + φ) ^ {e['B']})"
    Pi_s = s**e["s"] * (s - 1)**e["s1"] * A**e["A"] * B**e["B"]
    q = quot(sp.expand((al + be * f) * Pi_s) - N)
    D_l = Dl if Dl else "1"
    tac = "ring" if Dl is None else "field_simp\n    ring"
    return (f"lemma {name} (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)\n"
            f"    (hB : s + φ ≠ 0) : ¬ par (Fpt φ s {y} - Fpt φ s {x}) (Fpt φ s {j} - Fpt φ s {i}) := by\n"
            f"  intro h\n  {UNF} at h\n"
            f"  have e : ({cross_text(x, y, i, j)}) * {D_l} = {lean(N)} := by\n    {tac}\n"
            f"  have hc : {cl} * {Pi_l} ≠ 0 :=\n"
            f"    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (mul_ne_zero (mul_ne_zero\n"
            f"      (pow_ne_zero _ h0) (pow_ne_zero _ h1)) (pow_ne_zero _ hA)) (pow_ne_zero _ hB))\n"
            f"  exact hc (by linear_combination (-1 : ℝ) * e + {D_l} * h + {lean(q)} * hφ)\n")


def construction_part():
    """Closed form = construction by ruler and parallels: incidences, the two vector equations, non-parallel line pairs."""
    O = []
    INC = [("C_p3a", 0, 3, 0, 1), ("C_p3b", 4, 3, 1, 7), ("C_p5a", 3, 5, 3, 7), ("C_p5b", 1, 5, 2, 3),
           ("C_p8a", 0, 8, 0, 4), ("C_p8b", 1, 8, 1, 6), ("C_p9a", 0, 9, 0, 5), ("C_p9b", 1, 9, 1, 4),
           ("C_p10a", 0, 10, 0, 7), ("C_p10b", 1, 10, 1, 2)]
    NP = [("C_np3", 0, 1, 1, 7), ("C_np5", 3, 7, 2, 3), ("C_np8", 0, 4, 1, 6), ("C_np9", 0, 5, 1, 4), ("C_np10", 0, 7, 1, 2)]
    for nm, x, y, i, j in INC: O.append(par_lemma("F_" + nm, x, y, i, j))
    for nm, x, y, i, j in NP: O.append(nonpar_lemma("F_" + nm, x, y, i, j))
    # p1 = p6 + u (p4 - p2), u = (s - 1)/(s tau + 1), tau = phi - 2
    tau = f - 2; u = (s - 1) / (s * tau + 1); U = s * tau + 1
    eqs = []
    for k in range(2):
        rhs = CLOSED[6][k] + u * (CLOSED[4][k] - CLOSED[2][k])
        lhs = CLOSED[1][k]
        De = A * U
        N = sp.expand(sp.cancel(sp.together((lhs - rhs) * De)))
        q = quot(N)
        rl = f"{LEAN[6][k]} + (s - 1) / (s * (φ - 2) + 1) * ({LEAN[4][k]} - ({LEAN[2][k]}))"
        eqs.append(f"lemma F_C_p1_{k} (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hU : s * (φ - 2) + 1 ≠ 0) :\n"
                   f"    ({LEAN[1][k]} : ℝ) = {rl} := by\n"
                   f"  rw [← sub_eq_zero]\n"
                   f"  refine (mul_eq_zero_iff_right (mul_ne_zero hA hU)).mp\n"
                   f"    (Eq.trans ?_ (show {lean(N)} = 0 by linear_combination {lean(q)} * hφ))\n"
                   f"  field_simp\n  ring\n")
    O += eqs
    O.append("""lemma F_hU (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) : s * (φ - 2) + 1 ≠ 0 := by
  intro h
  exact mul_ne_zero (phi_lin_ne hφ (a := (-2 : ℝ)) (b := (1 : ℝ)) (by norm_num)) hA
    (by linear_combination h - (φ - 1) * hφ)
""")
    PS = "Fpt φ s"
    st = ["Fpt φ s 0 = (0, 0) ∧ Fpt φ s 4 = (1, 0) ∧ Fpt φ s 7 = (0, 1) ∧ Fpt φ s 6 = (1 - s, s)",
          "Fpt φ s 2 = (φ - 2) • Fpt φ s 6",
          "Fpt φ s 1 = Fpt φ s 6 + ((s - 1) / (s * (φ - 2) + 1)) • (Fpt φ s 4 - Fpt φ s 2)"]
    pr = ["rfl, rfl, rfl, rfl",
          "by simp only [Fpt, Matrix.cons_val, Prod.smul_mk, smul_eq_mul]",
          "by\n    simp only [Fpt, Matrix.cons_val, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk]\n"
          "    exact Prod.ext (F_C_p1_0 φ s hφ hA hU) (F_C_p1_1 φ s hφ hA hU)"]
    for nm, x, y, i, j in INC:
        st.append(f"par ({PS} {y} - {PS} {x}) ({PS} {j} - {PS} {i})"); pr.append(f"F_{nm} φ s hφ hA hB")
    for nm, x, y, i, j in NP:
        st.append(f"¬ par ({PS} {y} - {PS} {x}) ({PS} {j} - {PS} {i})"); pr.append(f"F_{nm} φ s hφ h0 h1 hA hB")
    O.append("""/-- The closed form is the construction by ruler and parallels (with `τ = φ - 2 = -1/φ ^ 2`, see `tau_eq`):
`p0, p4, p7, p6` are as prescribed, `p2 = τ p6`, `p1 = p6 + u (p4 - p2)` with `u = (s - 1)/(s τ + 1)`, and
`p3, p5, p8, p9, p10` lie on both lines that define them (`p3`: line `p0 p1` and the parallel to `p7 - p1`
through `p4`; `p5`: line `p3 p7` and the parallel to `p3 - p2` through `p1`; `p8`: lines `p0 p4`, `p1 p6`;
`p9`: lines `p0 p5`, `p1 p4`; `p10`: lines `p0 p7`, `p1 p2`), and the two lines are not parallel, so the
intersection point is unique. -/
theorem theoremF_construction (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0)
    (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    """ + " ∧\n    ".join(st) + " := by\n  have hU := F_hU φ s hφ hA\n  exact ⟨" + ",\n    ".join(pr) + "⟩\n")
    return "\n".join(O)


def main(out):
    hdr = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "header.lean"), encoding="utf-8").read()
    W = {}
    online = {}
    for r in RICH:
        for p, q in itertools.combinations(r, 2):
            k = [x for x in r if x not in (p, q)][0]
            online[(p, q)] = k
    ORD = {(1, 5): [2, 3, 9], (1, 7): [3, 4, 10], (2, 4): [1, 6, 8], (2, 7): [5, 6, 10], (3, 6): [1, 2, 10], (3, 8): [1, 4, 9],
           (4, 5): [7, 8, 9], (6, 9): [2, 5, 8], (8, 10): [4, 6, 7], (9, 10): [3, 5, 7]}
    for i, j in itertools.combinations(range(11), 2):
        W[(i, j)] = (i, j, online[(i, j)]) if (i, j) in online else tuple(ORD[(i, j)])
    pts = ",\n    ".join(f"({x}, {y})" for x, y in LEAN)
    O = [hdr]
    O.append("""/-- `par` is symmetric. -/
lemma par_symm {u v : ℝ × ℝ} (h : par u v) : par v u := by
  unfold par at *; linarith

/-! ## Theorem B(a)

`φ` is any real with `φ ^ 2 = φ + 1` (the golden ratio or its conjugate), `τ = -1/φ ^ 2 = φ - 2`.
The eleven points `p0, ..., p10` of the closed form `F(s) = {O} + Q(s) + (-φ ^ 2) Q(s)`,
`Q(s) = {(1,0), (0,1), τ (1-s, s), (1-s, -φ s)/(s-φ^2), (φ (1-s), -s)/(s+φ)}`, indexed as follows:
`p4, p7, p2, p1, p5` are the points of `Q(s)` and `p8, p10, p6, p3, p9` their images under `-φ ^ 2`. -/

lemma tau_eq (φ : ℝ) (hφ : φ ^ 2 = φ + 1) : φ - 2 = -1 / φ ^ 2 := by
  have hφ0 : φ ≠ 0 := by rintro rfl; norm_num at hφ
  field_simp
  linear_combination (φ - 1) * hφ

""")
    O.append(f"/-- The points `p0, ..., p10` of `F(s)`. -/\nnoncomputable def Fpt (φ s : ℝ) : Fin 11 → ℝ × ℝ :=\n  ![{pts}]\n")
    names = {}
    for (i, j), (a, b, c) in sorted(W.items()):
        for tag, (x, y) in (("1", (a, b)), ("2", (a, c))):
            nm = f"F_par_{i}_{j}_{tag}"; names[(i, j, tag)] = nm
            if (x, y) == (i, j):
                O.append(f"lemma {nm} {BIND} :\n    par (Fpt φ s {y} - Fpt φ s {x}) (Fpt φ s {j} - Fpt φ s {i}) := by\n"
                         f"  unfold par; ring\n")
            else:
                O.append(par_lemma(nm, x, y, i, j))
    for i, j in itertools.combinations(range(11), 2):
        O.append(ne_lemma(i, j))
    NEARGS = "φ s hφ h0 h1 hA hB"
    ne_lines = "\n".join(f"  · exact F_ne_{i}_{j} {NEARGS}" for i, j in itertools.combinations(range(11), 2))
    O.append(f"lemma F_inj (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)\n"
             f"    (hB : s + φ ≠ 0) : Function.Injective (Fpt φ s) := by\n"
             f"  refine injective_of_lt _ ?_\n  intro i j hij\n"
             f"  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))\n{ne_lines}\n")
    w_lines = "\n".join(f"  · exact ⟨{a}, {b}, {c}, by decide, by decide, by decide, {names[(i, j, '1')]} {ARGS}, "
                        f"{names[(i, j, '2')]} {ARGS}⟩" for (i, j), (a, b, c) in sorted(W.items()))
    O.append(f"lemma F_wit {BIND} :\n    ∀ i j : Fin 11, i < j → ∃ a b c : Fin 11, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧\n"
             f"      par (Fpt φ s b - Fpt φ s a) (Fpt φ s j - Fpt φ s i) ∧ par (Fpt φ s c - Fpt φ s a) (Fpt φ s j - Fpt φ s i) := by\n"
             f"  intro i j hij\n  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))\n{w_lines}\n")
    O.append("""lemma F_noncol (φ s : ℝ) : ¬ par (Fpt φ s 4 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  norm_num

/-- **Theorem B(a).** For `φ ^ 2 = φ + 1` and `s ∉ {0, 1, φ ^ 2, -φ}`, the eleven points of `F(s)` are
distinct (the set has 11 elements) and the set has the parallel-triples property (which includes
"not all on one line"). -/
theorem theoremF (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ φ ^ 2)
    (h3 : s ≠ -φ) :
    (Finset.univ.image (Fpt φ s)).card = 11 ∧ HasProperty (Finset.univ.image (Fpt φ s)) := by
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hA : s - φ ^ 2 ≠ 0 := sub_ne_zero.mpr h2
  have hB : s + φ ≠ 0 := fun h => h3 (by linear_combination h)
  exact ⟨card_image_of_inj _ (F_inj φ s hφ h0 h1' hA hB),
    hasProperty_of _ (F_inj φ s hφ h0 h1' hA hB) ⟨0, 4, 7, F_noncol φ s⟩ (F_wit φ s hφ hA hB)⟩
""")
    # the 25 conditions of type T
    conds, proofs = [], []
    for a, b, c in RICH:
        conds.append(f"par (Fpt φ s {b} - Fpt φ s {a}) (Fpt φ s {c} - Fpt φ s {a})")
        proofs.append(f"par_symm (F_par_{a}_{b}_2 {ARGS})")
    for (i, j), r in ORD.items():
        conds.append(f"par (Fpt φ s {j} - Fpt φ s {i}) (Fpt φ s {r[1]} - Fpt φ s {r[0]})")
        proofs.append(f"par_symm (F_par_{i}_{j}_1 {ARGS})")
    O.append("/-- The type of `F(s)`: the 15 rich lines are collinear triples, and each of the\n"
             "10 ordinary pairs is parallel to its rich line. -/\n"
             f"theorem theoremF_type {BIND} :\n    " + " ∧\n    ".join(conds) + " :=\n  ⟨" +
             ",\n   ".join(proofs) + "⟩\n")
    O.append(construction_part())
    O.append("""lemma golden_sq : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination h5 / 4

/-- **Theorem B(a)** for the golden ratio `φ = (1 + √5)/2`, with no hypothesis on `φ` left open. -/
theorem theoremF_golden (s : ℝ) (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ ((1 + Real.sqrt 5) / 2) ^ 2)
    (h3 : s ≠ -((1 + Real.sqrt 5) / 2)) :
    (Finset.univ.image (Fpt ((1 + Real.sqrt 5) / 2) s)).card = 11 ∧
      HasProperty (Finset.univ.image (Fpt ((1 + Real.sqrt 5) / 2) s)) :=
  theoremF _ s golden_sq h0 h1 h2 h3

end GF41

#print axioms GF41.theoremF
#print axioms GF41.theoremF_golden
#print axioms GF41.theoremF_type
#print axioms GF41.theoremF_construction
""")
    open(out, "w", encoding="utf-8").write("\n".join(O))
    print("wrote", out)


if __name__ == "__main__":
    main(sys.argv[1])
