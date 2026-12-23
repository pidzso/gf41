import Mathlib

namespace GF41

set_option linter.unusedVariables false

/-! ## The definition (identical in every file of this folder)

`par u v`: the vectors `u` and `v` of the plane are parallel, i.e. their 2x2 determinant vanishes
(the zero vector is parallel to everything). `HasProperty P`: the points of `P` are not all on one
line, and for any two distinct points `x`, `y` of `P` there are three pairwise distinct points
`a`, `b`, `c` of `P` with `b - a` and `c - a` both parallel to `y - x`; that is, `a`, `b`, `c` lie on
one line (the line through `a` with direction `y - x`), and that line is parallel to `xy`. -/

/-- `u` and `v` are parallel. -/
def par (u v : ℝ × ℝ) : Prop := u.1 * v.2 - u.2 * v.1 = 0

/-- The parallel-triples property of a finite planar set. -/
def HasProperty (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ par (b - a) (c - a)) ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ par (b - a) (y - x) ∧ par (c - a) (y - x)

/-! ## Generic lemmas: a set given as the image of an indexing `Fin n → ℝ × ℝ` -/

lemma par_neg_right {u v : ℝ × ℝ} (h : par u v) : par u (-v) := by
  unfold par at *; simp only [Prod.fst_neg, Prod.snd_neg]; linarith

lemma injective_of_lt {n : ℕ} (pt : Fin n → ℝ × ℝ) (h : ∀ i j : Fin n, i < j → pt i ≠ pt j) :
    Function.Injective pt := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h i j hlt hij
  · exact h j i hlt hij.symm

theorem hasProperty_of {n : ℕ} (pt : Fin n → ℝ × ℝ) (hinj : Function.Injective pt)
    (hnc : ∃ i j k : Fin n, ¬ par (pt j - pt i) (pt k - pt i))
    (hw : ∀ i j : Fin n, i < j → ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      par (pt b - pt a) (pt j - pt i) ∧ par (pt c - pt a) (pt j - pt i)) :
    HasProperty (Finset.univ.image pt) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, j, k, h⟩ := hnc
    exact ⟨pt i, by simp, pt j, by simp, pt k, by simp, h⟩
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (h ▸ rfl)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ := hw i j hlt
      exact ⟨pt a, by simp, pt b, by simp, pt c, by simp, hinj.ne hab, hinj.ne hac, hinj.ne hbc,
        h1, h2⟩
    · obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ := hw j i hlt
      have e : pt j - pt i = -(pt i - pt j) := (neg_sub _ _).symm
      exact ⟨pt a, by simp, pt b, by simp, pt c, by simp, hinj.ne hab, hinj.ne hac, hinj.ne hbc,
        e ▸ par_neg_right h1, e ▸ par_neg_right h2⟩

theorem card_image_of_inj {n : ℕ} (pt : Fin n → ℝ × ℝ) (hinj : Function.Injective pt) :
    (Finset.univ.image pt).card = n := by
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- `a + b φ ≠ 0` when `φ ^ 2 = φ + 1` and the norm `a ^ 2 + a b - b ^ 2` is nonzero. -/
lemma phi_lin_ne {φ a b : ℝ} (hφ : φ ^ 2 = φ + 1) (h : a ^ 2 + a * b - b ^ 2 ≠ 0) :
    a + b * φ ≠ 0 := by
  intro h0; apply h; linear_combination (a + b - b * φ) * h0 + b ^ 2 * hφ

/-- `a + b r ≠ 0` when `r ^ 2 = d` and the norm `a ^ 2 - d b ^ 2` is nonzero. -/
lemma sqrt_lin_ne {r d a b : ℝ} (hr : r ^ 2 = d) (h : a ^ 2 - d * b ^ 2 ≠ 0) :
    a + b * r ≠ 0 := by
  intro h0; apply h; linear_combination (a - b * r) * h0 + b ^ 2 * hr
