# Lean 4 formalization for "Point sets in which every direction contains three collinear points"

The six files in this folder are independent Lean 4 files that import Mathlib only. They contain no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` or `implemented_by`, and every `#print axioms` line they print lists only `propext`, `Classical.choice` and `Quot.sound`. Statement numbers refer to the paper (`gf41.tex`).

This README is ASCII: R stands for the reals, phi for the Lean variable named by the Greek letter phi, `!=` for not-equal, `sqrt` for `Real.sqrt`, and `exists`, `forall`, `in`, `and`, `not` for the logical symbols. The labels in the Lean comments and theorem names follow the paper with these exceptions: `E11p` (E11' in comments) is F(1/2), the points of F(s) are numbered p0..p10 (p0 = O), "Theorem F" in TheoremF.lean is Theorem B(a) of the paper, "Theorem 2" in Invariant.lean is Theorem B(c), "Proposition C" in Structure.lean is Theorem F(c), "Lemma 2.2" is Lemma 4.2, "Lemma 3" or "the one-point lemma" is Lemma 2.4.

## The definition

Points are `R x R`. `par u v := u.1 * v.2 - u.2 * v.1 = 0` (u and v are parallel; the zero vector is parallel to everything). `HasProperty P` for `P : Finset (R x R)` is the conjunction of (1) `exists a in P, exists b in P, exists c in P, not par (b - a) (c - a)` and (2) `forall x in P, forall y in P, x != y -> exists a in P, exists b in P, exists c in P, a != b and a != c and b != c and par (b - a) (y - x) and par (c - a) (y - x)`. This is Definition 1.1: (1) says that P is not contained in a line; in (2), b and c lie on the line through a in the direction of y - x, so a, b, c are three points of P on a line parallel to xy. Each concrete set is a map `pt : Fin n -> R x R`, the set is `Finset.univ.image pt`, and every main theorem proves `(Finset.univ.image pt).card = n` (the n points are distinct) together with `HasProperty`.

## Theorems

| Lean theorem (file) | Statement in the paper | Hypotheses |
|---|---|---|
| `GF41.theoremF` (TheoremF.lean) | Theorem B(a), first sentence: the 11 points of F_phi(s) are distinct and F_phi(s) is rich | `phi ^ 2 = phi + 1`, `s != 0`, `s != 1`, `s != phi ^ 2`, `s != -phi` |
| `GF41.theoremF_golden` (TheoremF.lean) | the same for phi = (1 + sqrt5)/2 | the conditions on s |
| `GF41.theoremF_type` (TheoremF.lean) | Theorem B(a), second sentence: the 15 triples {0,1,3}, {0,2,6}, {0,4,8}, {0,5,9}, {0,7,10}, {1,2,10}, {1,4,9}, {1,6,8}, {2,3,9}, {2,5,8}, {3,4,10}, {3,5,7}, {4,6,7}, {5,6,10}, {7,8,9} are collinear, and the 10 pairs on no rich line, 1-5, 1-7, 2-4, 2-7, 3-6, 3-8, 4-5, 6-9, 8-10, 9-10, are parallel to {2,3,9}, {3,4,10}, {1,6,8}, {5,6,10}, {1,2,10}, {1,4,9}, {7,8,9}, {2,5,8}, {4,6,7}, {3,5,7} | `phi ^ 2 = phi + 1`, `s - phi ^ 2 != 0`, `s + phi != 0` |
| `GF41.theoremF_construction` (TheoremF.lean) | the closed form (1) of F_phi(s) is the construction by ruler and parallels from O, p4 = (1,0), p7 = (0,1), p6 = (1-s,s): each constructed point lies on both of its defining lines, which are not parallel | `phi ^ 2 = phi + 1`, `s != 0`, `s - 1 != 0`, `s - phi ^ 2 != 0`, `s + phi != 0` |
| `GF41.S7_hasProperty`, `E9_hasProperty`, `E9_golden`, `E10_hasProperty`, `E10_sqrt2`, `E12_hasProperty`, `E12_golden`, `X13_hasProperty`, `X13_sqrt3`, `Y14_hasProperty`, `Y14_sqrt2` (Examples.lean) | Theorem D (richness): S7, E9, E10, E12, X13, Y14 have 7, 9, 10, 12, 13, 14 distinct points and are rich | `phi ^ 2 = phi + 1`, `r ^ 2 = 2` or `r ^ 2 = 3`; none for the `_golden`, `_sqrt2`, `_sqrt3` forms |
| `GF41.C11_hasProperty` (Examples2.lean) | Theorem D for C11 at every real root of a^3 + 2a^2 + 3a + 1 | `a ^ 3 + 2 * a ^ 2 + 3 * a + 1 = 0` |
| `GF41.cubic_has_root`, `GF41.C11_exists` (Examples2.lean) | the cubic has a real root (intermediate value theorem on [-1, 0]), so C11 exists | none |
| `GF41.X12_hasProperty`, `X12_sqrt3`, `E11p_hasProperty`, `E11p_golden`, `S11_hasProperty`, `S11_golden` (Examples2.lean) | Theorem D for X12, F(1/2), S11 | as above |
| `GF41.ratioSet_image`, `GF41.ratioSet_finite` (Invariant.lean) | Section 2: the ratio set R(X) is invariant under invertible affine maps and finite, with at most abs(X)^3 elements | none |
| `GF41.class_params_finite`, `GF41.uncountably_many_classes` (Invariant.lean) | Theorem B(c), first half: each affine class of the F(s) contains F(s) for finitely many s (at most 11^3, a weaker bound than the 990 of the proof), so the F(s) fall into uncountably many affine classes | `phi : R` arbitrary |
| `GF41.not_hasProperty_of_card_le_four` (Small.lean) | Theorem 3.1 for sets of at most 4 points | `P.card <= 4` |
| `GF41.propC_card_le`, `GF41.dirs_card_le`, `GF41.propC_total` (Structure.lean) | Theorem F(c) in the form of its proof: abs(P on L) <= abs(Dir(B)) <= b choose 2, hence abs(P) <= b + b choose 2 | `HasProperty P`, `v != 0` |
| `GF41.collinear_scaled_iff` (Structure.lean) | Lemma 4.2, for arbitrary nonzero scalars in place of 1 and lambda | `s_i, s_j, s_k != 0` |
| `GF41.hasProperty_insert_iff` (Structure.lean) | Lemma 2.4 | `HasProperty X`, `x` not in `X` |

The field relations are hypotheses about an arbitrary real (`phi ^ 2 = phi + 1`, `r ^ 2 = 2`, `r ^ 2 = 3`), so each theorem also covers the other root; for `theoremF` that is the conjugate family F-bar(s). The point lists are those of the Lean files; they are affinely equivalent to the sets of Section 6.1 (the generators check distinctness, richness and the number of directions of the Lean lists, and `rigid_table.py` the same for the paper's coordinates; no shipped program compares the two lists); this identity is not formalized.

## How to check

The files were checked with Lean 4.36.0 (`leanprover/lean4:v4.36.0`) and Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a Lake project that depends on that Mathlib, run `lake env lean <path>\TheoremF.lean` and likewise for `Examples.lean`, `Examples2.lean`, `Invariant.lean`, `Small.lean` and `Structure.lean`; `gen\check.ps1 <path>\File.lean <project folder>` does the same at below-normal priority and then prints the exit code and the time. The output of Lean consists of the `#print axioms` lines only (no errors, no warnings). Run times: TheoremF.lean 57 to 96 s, Examples.lean 70 to 159 s, Invariant.lean 46 s, Small.lean 41 s, Examples2.lean 45 s, Structure.lean 29 s.

## Generated parts

`TheoremF.lean` is generated by `gen\gen_F.py`, `Examples.lean` by `gen\examples.py` (with `gen\common.py`) and `Examples2.lean` by `gen\examples2.py` (with `gen\common2.py`, exact arithmetic in Q[g]/(m(g)) for any minimal polynomial m); all start from `gen\header.lean` (the definitions and generic lemmas). The generators write, for every pair of points, the witness triple and the certificate of each identity (the quotient used by `linear_combination`, the numerator and denominator used with `field_simp`, the factorization used for distinctness); Lean checks every certificate, so a wrong certificate fails to compile. `Invariant.lean`, `Small.lean` and `Structure.lean` are written by hand. Python 3.14.11 with sympy 1.14.0: `gen\derive_F.py` rebuilds F(s) from its construction and confirms the closed form, the 15 collinear triples and the 10 parallel pairs; `gen\examples.py` and `gen\examples2.py` check distinctness, richness and the numbers of directions of their sets exactly (`gen\examples2.py` includes a control, C11 with one point moved, which is not rich). Usage: `python gen\gen_F.py OUT.lean`, `python gen\examples.py OUT.lean`, `python gen\examples2.py OUT.lean`, `python gen\derive_F.py`.

## Not formalized

Theorems A, C and E; Theorem B(b) and (d), the last sentence of Theorem B(a) (exactly 15 directions for all but finitely many s) and the second half of Theorem B(c); the uniqueness statements of Theorem D and Lemma 6.3; Theorem F(a) and (b); Theorem 3.1 beyond four points, Theorems 3.2 and 3.3; and the identity of the Lean point lists with the named sets up to affine maps.
