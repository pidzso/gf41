"""Build the concrete GF41 examples exactly, check the property with common.py's own checker, and emit Examples.lean.
Sets: S7 (rational), E10, Y14 (octagon frame), X13 (barycentric),
E9 (pentagon 11-set minus a vertex and the opposite inner point), E12 (a base in the pentagon frame,
completed by a search in the S11 line closure).
usage: python examples.py [out.lean]"""
import sys, itertools, os
from fractions import Fraction as Fr
from common import Fld, El, sub, det, intersect, has_property, ndirs, emit_example

Q = Fld("Q", None, 0, 0)
R2 = Fld("Q(sqrt2)", "r", 2, 0)
R3 = Fld("Q(sqrt3)", "r", 3, 0)
R5 = Fld("Q(phi)", "φ", 1, 1)


def pt(K, x, y): return (x if isinstance(x, El) else El(K, x), y if isinstance(y, El) else El(K, y))


def S7():
    return [pt(Q, Fr(a), Fr(b)) for a, b in [(0, 0), (1, 0), (0, 1), ("1/2", 0), (0, "1/2"), ("1/2", "1/2"), ("1/3", "1/3")]]


def E10():
    K = R2; r = El(K, 0, 1); o = lambda x: El(K, x)
    return [pt(K, 0, 0), pt(K, 1, 0), pt(K, 0, 1), pt(K, 1, 1), pt(K, -1, 1), pt(K, r / 2, 1), pt(K, 1, 1 + r),
            pt(K, -1 - r, -1 - r), pt(K, r - 1, 1 - r), pt(K, 3 - 2 * r, r - 1)]


def Y14():
    K = R2
    raw = [(("1", "0"), ("0", "0")), (("-1", "0"), ("0", "1")), (("-1", "0"), ("0", "0")), (("1", "-1"), ("1", "0")),
           (("1", "-1"), ("2", "-1")), (("0", "-1/2"), ("0", "1/2")), (("-1", "0"), ("1", "0")), (("0", "-1/2"), ("1", "0")),
           (("-1", "1/2"), ("0", "1/2")), (("-3/7", "-1/7"), ("2/7", "3/7")), (("-1/7", "-2/7"), ("4/7", "1/7")),
           (("1", "-1"), ("-2", "2")), (("-5", "3"), ("-2", "2")), (("-1/2", "0"), ("0", "1/2"))]
    return [(El(K, Fr(a), Fr(b)), El(K, Fr(c), Fr(d))) for (a, b), (c, d) in raw]


def X13():
    K = R3; s = El(K, 0, Fr(1, 3))  # 1/sqrt3 = sqrt3/3
    one = El(K, 1); z = El(K, 0); third = El(K, Fr(1, 3))
    bary = [(one, z, z), (z, one, z), (z, z, one), (third, third, third)]
    for t in [(1 - 2 * s, s, s), (2 * s - 1, 1 - s, 1 - s), ((1 - s) / 2, (1 - s) / 2, s)]:
        for perm in sorted(set(itertools.permutations(range(3))), key=lambda p: p):
            b = tuple(t[k] for k in perm)
            if b not in bary: bary.append(b)
    assert len(bary) == 13 and all((b[0] + b[1] + b[2]) == 1 for b in bary)
    return [(b[1], b[2]) for b in bary]


def pentagon():
    K = R5; iphi = El(K, -1, 1)  # 1/phi = phi - 1
    v = [pt(K, 1, 0), pt(K, 0, 1)]
    for k in range(1, 4):
        v.append(sub((iphi * v[k][0], iphi * v[k][1]), v[k - 1]))
    assert sub((iphi * v[4][0], iphi * v[4][1]), v[3]) == v[0]
    return v


def S11():
    v = pentagon(); inner = []
    for i in range(5):
        # inner point opposite... collect all diagonal crossings
        pass
    diags = [(v[i], v[(i + 2) % 5]) for i in range(5)]
    for (a, b), (c, d) in itertools.combinations(diags, 2):
        X = intersect(a, b, c, d)
        if X is not None and X not in v and X not in inner: inner.append(X)
    assert len(inner) == 5
    return v, inner, pt(R5, 0, 0)


def E9():
    v, inner, O = S11()
    full = v + inner + [O]
    assert has_property(full)
    sols = [S for S in itertools.combinations(range(11), 9) if has_property([full[i] for i in S])]
    print("  E9 search: 9-subsets of S11 with the property:", len(sols), sols)
    # vertex v0 removed; check the removed inner point is opposite: -v0 direction, i.e. a negative multiple of v0
    S = next(S for S in sols if 0 not in S)
    gone = [i for i in range(11) if i not in S]
    w = full[gone[1]]
    print("  E9 removes", gone, "; removed inner point is a negative multiple of v0:", w[1].iszero() and (w[0].a + w[0].b * 1.618034) < 0)
    return [full[i] for i in S]


def E12():
    K = R5; v, inner, O = S11(); full = v + inner + [O]
    phi = El(K, 0, 1); t = phi - 2; r = (phi * phi).inv()
    base = [O, v[0], v[1]] + [(t * p[0], t * p[1]) for p in v] + [(r * r * v[2][0], r * r * v[2][1]), (r * r * v[4][0], r * r * v[4][1])]
    # S11 line closure
    lines = []
    for a, b in itertools.combinations(full, 2):
        if not any(det(sub(b, a), sub(x, a)).iszero() and det(sub(b, a), sub(y, a)).iszero() for x, y in lines):
            lines.append((a, b))
    cl = set(full)
    for (a, b), (c, d) in itertools.combinations(lines, 2):
        X = intersect(a, b, c, d)
        if X is not None: cl.add(X)
    print("  S11 closure size:", len(cl), "; base points in closure:", sum(p in cl for p in base), "of", len(base))
    rest = [p for p in cl if p not in base]
    sols = [list(e) for e in itertools.combinations(rest, 2) if has_property(base + list(e))]
    print("  E12 completions of the base:", len(sols))
    return base + sols[0], sols


def F_half_ext():
    """F(1/2) (closed form, phi frame) plus every one-point extension; for the cross-check E12 ~ F(1/2) + x."""
    K = R5; phi = El(K, 0, 1); s = El(K, Fr(1, 2)); A = s - phi * phi; B = s + phi
    P = [pt(K, 0, 0), ((1 - s) / A, -phi * s / A), ((phi - 2) * (1 - s), (phi - 2) * s),
         (-phi * phi * (1 - s) / A, phi * phi * phi * s / A), pt(K, 1, 0), (phi * (1 - s) / B, -s / B), (1 - s, s),
         pt(K, 0, 1), (-phi * phi, El(K, 0)), (-phi * phi * phi * (1 - s) / B, phi * phi * s / B), (El(K, 0), -phi * phi)]
    assert has_property(P)
    lines = []
    for a, b in itertools.combinations(P, 2):
        if not any(det(sub(b, a), sub(x, a)).iszero() and det(sub(b, a), sub(y, a)).iszero() for x, y in lines):
            lines.append((a, b))
    cand = set()
    for (a, b), (c, d) in itertools.combinations(lines, 2):
        X = intersect(a, b, c, d)
        if X is not None and X not in P: cand.add(X)
    # Lemma 2.4: an extension point lies on two spanned-direction lines; closure points suffice for a candidate list
    ext = [x for x in cand if has_property(P + [x])]
    return P, ext


def affine_equiv(A, B):
    """Is there an affine bijection mapping set A onto set B (same size)?"""
    if len(A) != len(B): return False
    Bs = set(B)
    p0, p1, p2 = next(t for t in itertools.combinations(A, 3) if not det(sub(t[1], t[0]), sub(t[2], t[0])).iszero())
    u1, u2 = sub(p1, p0), sub(p2, p0); D = det(u1, u2)
    co = [(det(sub(p, p0), u2) / D, det(u1, sub(p, p0)) / D) for p in A]
    for q0, q1, q2 in itertools.permutations(B, 3):
        w1, w2 = sub(q1, q0), sub(q2, q0)
        if det(w1, w2).iszero(): continue
        if all((q0[0] + c[0] * w1[0] + c[1] * w2[0], q0[1] + c[0] * w1[1] + c[1] * w2[1]) in Bs for c in co): return True
    return False


EXDOC = """/-! # GF41: concrete examples (generated by gen/examples.py; do not edit by hand)

Each example is a map `Fin n → ℝ × ℝ`; the set is its image. Coordinates:
* `S7`: triangle `(0,0), (1,0), (0,1)`, its side midpoints and its centroid.
* `E9`, `E12`: affine coordinates `(α, β)` w.r.t. `v0, v1` of a regular pentagon centred at `0`
  (`v0 = (1,0)`, `v1 = (0,1)`, `v_{k+1} = (φ - 1) v_k - v_{k-1}`), entries in `ℚ(φ)`.
  `E9` = the pentagon 11-set `S11` (5 vertices, 5 inner diagonal crossings, centre) minus the vertex
  `v0` and the inner point opposite to it. `E12` = `{0, v0, v1, (φ-2) v_k (k = 0..4), φ^(-4) v2, φ^(-4) v4}`
  plus the unique two points of the `S11` line closure completing it.
* `E10`: coordinates with `r = √2`.
* `X13`: the barycentric description on the triangle `(0,0), (1,0), (0,1)`
  (point `(a,b,c) ↦ (b,c)`), with `1/√3 = r/3`, `r = √3`.
* `Y14`: octagon-frame coordinates (`r = √2`).
The defining relation of `r` (or `φ`) is a hypothesis; any root works (both square roots, both roots
of `φ ^ 2 = φ + 1`). The corollaries at the end instantiate the intended numbers. -/

"""
COROLLARIES = """/-! ## The examples at the actual numbers (no hypothesis left open) -/

lemma golden_sq : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination h5 / 4

/-- E9 at the golden ratio. -/
theorem E9_golden :
    (Finset.univ.image (E9pt ((1 + Real.sqrt 5) / 2))).card = 9 ∧
      HasProperty (Finset.univ.image (E9pt ((1 + Real.sqrt 5) / 2))) :=
  E9_hasProperty ((1 + Real.sqrt 5) / 2) golden_sq
/-- E12 at the golden ratio. -/
theorem E12_golden :
    (Finset.univ.image (E12pt ((1 + Real.sqrt 5) / 2))).card = 12 ∧
      HasProperty (Finset.univ.image (E12pt ((1 + Real.sqrt 5) / 2))) :=
  E12_hasProperty ((1 + Real.sqrt 5) / 2) golden_sq
/-- E10 at `r = √2`. -/
theorem E10_sqrt2 :
    (Finset.univ.image (E10pt (Real.sqrt 2))).card = 10 ∧
      HasProperty (Finset.univ.image (E10pt (Real.sqrt 2))) :=
  E10_hasProperty (Real.sqrt 2) (Real.sq_sqrt (by norm_num))
/-- X13 at `r = √3`. -/
theorem X13_sqrt3 :
    (Finset.univ.image (X13pt (Real.sqrt 3))).card = 13 ∧
      HasProperty (Finset.univ.image (X13pt (Real.sqrt 3))) :=
  X13_hasProperty (Real.sqrt 3) (Real.sq_sqrt (by norm_num))
/-- Y14 at `r = √2`. -/
theorem Y14_sqrt2 :
    (Finset.univ.image (Y14pt (Real.sqrt 2))).card = 14 ∧
      HasProperty (Finset.univ.image (Y14pt (Real.sqrt 2))) :=
  Y14_hasProperty (Real.sqrt 2) (Real.sq_sqrt (by norm_num))
"""
AXIOMS = ["S7_hasProperty", "E9_hasProperty", "E9_golden", "E10_hasProperty", "E10_sqrt2", "E12_hasProperty",
          "E12_golden", "X13_hasProperty", "X13_sqrt3", "Y14_hasProperty", "Y14_sqrt2"]

HEADER = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "header.lean"), encoding="utf-8").read()

if __name__ == "__main__":
    sets = {}
    sets["S7"] = (S7(), Q, None)
    sets["E9"] = (E9(), R5, "φ ^ 2 = φ + 1")
    sets["E10"] = (E10(), R2, "r ^ 2 = 2")
    e12, sols = E12(); sets["E12"] = (e12, R5, "φ ^ 2 = φ + 1")
    sets["X13"] = (X13(), R3, "r ^ 2 = 3")
    sets["Y14"] = (Y14(), R2, "r ^ 2 = 2")
    for nm, (P, K, h) in sets.items():
        print(nm, "n =", len(P), "distinct", len(set(P)) == len(P), "property", has_property(P), "directions", ndirs(P))
    Fh, ext = F_half_ext()
    print("F(1/2) one-point extensions:", len(ext))
    for x in ext:
        print("  F(1/2)+x affinely equivalent to E12:", affine_equiv(Fh + [x], e12))
    if len(sys.argv) > 1:
        out = [HEADER, EXDOC]
        for nm, (P, K, h) in sets.items():
            hn = "hφ" if K is R5 else "hr"
            src, W, tri = emit_example(nm, P, K, h, hname=hn)
            out.append(src)
        out.append(COROLLARIES)
        out.append("end GF41\n")
        out.append("\n".join(f"#print axioms GF41.{nm}" for nm in AXIOMS) + "\n")
        open(sys.argv[1], "w", encoding="utf-8").write("\n".join(out))
        print("wrote", sys.argv[1])
