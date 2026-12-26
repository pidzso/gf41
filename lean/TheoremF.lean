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

/-- `par` is symmetric. -/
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


/-- The points `p0, ..., p10` of `F(s)`. -/
noncomputable def Fpt (φ s : ℝ) : Fin 11 → ℝ × ℝ :=
  ![(0, 0),
    ((1 - s) / (s - φ ^ 2), -φ * s / (s - φ ^ 2)),
    ((φ - 2) * (1 - s), (φ - 2) * s),
    (-φ ^ 2 * (1 - s) / (s - φ ^ 2), φ ^ 3 * s / (s - φ ^ 2)),
    (1, 0),
    (φ * (1 - s) / (s + φ), -s / (s + φ)),
    (1 - s, s),
    (0, 1),
    (-φ ^ 2, 0),
    (-φ ^ 3 * (1 - s) / (s + φ), φ ^ 2 * s / (s + φ)),
    (0, -φ ^ 2)]

lemma F_par_0_1_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 1 - Fpt φ s 0) (Fpt φ s 1 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_1_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 0) (Fpt φ s 1 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_0_2_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 2 - Fpt φ s 0) (Fpt φ s 2 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_2_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 0) (Fpt φ s 2 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_0_3_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 0) (Fpt φ s 3 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_3_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 1 - Fpt φ s 0) (Fpt φ s 3 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_0_4_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 0) (Fpt φ s 4 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_4_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 0) (Fpt φ s 4 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_0_5_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 0) (Fpt φ s 5 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_5_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 0) (Fpt φ s 5 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_0_6_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 0) (Fpt φ s 6 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_6_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 2 - Fpt φ s 0) (Fpt φ s 6 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_0_7_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_7_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_0_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 0) (Fpt φ s 8 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 0) (Fpt φ s 8 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_0_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 0) (Fpt φ s 9 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 0) (Fpt φ s 9 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_0_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 0) (Fpt φ s 10 - Fpt φ s 0) := by
  unfold par; ring

lemma F_par_0_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 0) (Fpt φ s 10 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_1_2_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 2 - Fpt φ s 1) (Fpt φ s 2 - Fpt φ s 1) := by
  unfold par; ring

lemma F_par_1_2_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 1) (Fpt φ s 2 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 7*s + φ ^ 7 + 2*φ ^ 6*s - 2*φ ^ 6 + 2*φ ^ 5*s ^ 2 - 2*φ ^ 5*s - 5*φ ^ 4*s ^ 2 + 4*φ ^ 4*s + φ ^ 4 - φ ^ 3*s ^ 3 + 2*φ ^ 3*s ^ 2 - φ ^ 3*s + 3*φ ^ 2*s ^ 3 - 3*φ ^ 2*s - φ*s ^ 3 + φ*s ^ 2 - 2*s ^ 3 + 2*s ^ 2) = 0 by linear_combination (-φ ^ 5*s + φ ^ 5 + φ ^ 4*s - φ ^ 4 + 2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s - 3*φ ^ 2*s ^ 2 + 3*φ ^ 2*s - φ*s ^ 3 + φ*s ^ 2 + 2*s ^ 3 - 2*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_1_3_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 1) (Fpt φ s 3 - Fpt φ s 1) := by
  unfold par; ring

lemma F_par_1_3_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 0 - Fpt φ s 1) (Fpt φ s 3 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_1_4_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 1) (Fpt φ s 4 - Fpt φ s 1) := by
  unfold par; ring

lemma F_par_1_4_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 1) (Fpt φ s 4 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-φ ^ 6*s ^ 2 + φ ^ 4*s ^ 3 + 2*φ ^ 4*s ^ 2 + φ ^ 3*s ^ 2 - 2*φ ^ 2*s ^ 3 - φ*s ^ 3) = 0 by linear_combination (-φ ^ 4*s ^ 2 - φ ^ 3*s ^ 2 + φ ^ 2*s ^ 3 + φ*s ^ 3) * hφ))
  field_simp
  ring

lemma F_par_1_5_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 2) (Fpt φ s 5 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-2*φ ^ 6*s ^ 2 + 2*φ ^ 6*s + 2*φ ^ 4*s ^ 3 + 2*φ ^ 4*s ^ 2 - 4*φ ^ 4*s + 2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s - 4*φ ^ 2*s ^ 3 + 4*φ ^ 2*s ^ 2 - 2*φ*s ^ 3 + 2*φ*s ^ 2) = 0 by linear_combination (-2*φ ^ 4*s ^ 2 + 2*φ ^ 4*s - 2*φ ^ 3*s ^ 2 + 2*φ ^ 3*s + 2*φ ^ 2*s ^ 3 - 2*φ ^ 2*s ^ 2 + 2*φ*s ^ 3 - 2*φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_1_5_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 2) (Fpt φ s 5 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 1 hA) (pow_ne_zero 2 hB))).mp
    (Eq.trans ?_ (show (2*φ ^ 5*s ^ 2 - 2*φ ^ 5*s + 2*φ ^ 4*s ^ 3 - 2*φ ^ 4*s ^ 2 - 4*φ ^ 3*s ^ 2 + 4*φ ^ 3*s - 4*φ ^ 2*s ^ 3 + 2*φ ^ 2*s ^ 2 + 2*φ ^ 2*s - 2*φ*s ^ 3 + 2*φ*s ^ 2) = 0 by linear_combination (2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s + 2*φ ^ 2*s ^ 3 - 2*φ ^ 2*s + 2*φ*s ^ 3 - 2*φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_1_6_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 1) (Fpt φ s 6 - Fpt φ s 1) := by
  unfold par; ring

lemma F_par_1_6_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 1) (Fpt φ s 6 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 6*s + φ ^ 5*s + 2*φ ^ 4*s ^ 2 - 2*φ ^ 3*s ^ 2 + φ ^ 3*s - φ ^ 2*s ^ 3 - φ ^ 2*s ^ 2 + φ ^ 2*s + φ*s ^ 3 - φ*s ^ 2 + s ^ 3 - s ^ 2) = 0 by linear_combination (-φ ^ 4*s + 2*φ ^ 2*s ^ 2 - φ ^ 2*s - s ^ 3 + s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_1_7_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 3) (Fpt φ s 7 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (φ ^ 4*s - φ ^ 3*s - φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 2 + s ^ 2) = 0 by linear_combination (φ ^ 2*s - s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_1_7_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 3) (Fpt φ s 7 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_1_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 1) (Fpt φ s 8 - Fpt φ s 1) := by
  unfold par; ring

lemma F_par_1_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 1) (Fpt φ s 8 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (φ ^ 6*s - φ ^ 5*s - 2*φ ^ 4*s ^ 2 + 2*φ ^ 3*s ^ 2 - φ ^ 3*s + φ ^ 2*s ^ 3 + φ ^ 2*s ^ 2 - φ ^ 2*s - φ*s ^ 3 + φ*s ^ 2 - s ^ 3 + s ^ 2) = 0 by linear_combination (φ ^ 4*s - 2*φ ^ 2*s ^ 2 + φ ^ 2*s + s ^ 3 - s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_1_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 1) (Fpt φ s 9 - Fpt φ s 1) := by
  unfold par; ring

lemma F_par_1_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 1) (Fpt φ s 9 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (φ ^ 6*s ^ 2 - φ ^ 4*s ^ 3 - 2*φ ^ 4*s ^ 2 - φ ^ 3*s ^ 2 + 2*φ ^ 2*s ^ 3 + φ*s ^ 3) = 0 by linear_combination (φ ^ 4*s ^ 2 + φ ^ 3*s ^ 2 - φ ^ 2*s ^ 3 - φ*s ^ 3) * hφ))
  field_simp
  ring

lemma F_par_1_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 1) (Fpt φ s 10 - Fpt φ s 1) := by
  unfold par; ring

lemma F_par_1_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 2 - Fpt φ s 1) (Fpt φ s 10 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (φ ^ 7*s - φ ^ 7 - 2*φ ^ 6*s + 2*φ ^ 6 - 2*φ ^ 5*s ^ 2 + 2*φ ^ 5*s + 5*φ ^ 4*s ^ 2 - 4*φ ^ 4*s - φ ^ 4 + φ ^ 3*s ^ 3 - 2*φ ^ 3*s ^ 2 + φ ^ 3*s - 3*φ ^ 2*s ^ 3 + 3*φ ^ 2*s + φ*s ^ 3 - φ*s ^ 2 + 2*s ^ 3 - 2*s ^ 2) = 0 by linear_combination (φ ^ 5*s - φ ^ 5 - φ ^ 4*s + φ ^ 4 - 2*φ ^ 3*s ^ 2 + 2*φ ^ 3*s + 3*φ ^ 2*s ^ 2 - 3*φ ^ 2*s + φ*s ^ 3 - φ*s ^ 2 - 2*s ^ 3 + 2*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_2_3_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 2) (Fpt φ s 3 - Fpt φ s 2) := by
  unfold par; ring

lemma F_par_2_3_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 2) (Fpt φ s 3 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 1 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (2*φ ^ 6*s ^ 2 - 2*φ ^ 6*s - 4*φ ^ 4*s ^ 2 + 4*φ ^ 4*s - 2*φ ^ 3*s ^ 2 + 2*φ ^ 3*s) = 0 by linear_combination (2*φ ^ 4*s ^ 2 - 2*φ ^ 4*s + 2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s) * hφ))
  field_simp
  ring

lemma F_par_2_4_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 1) (Fpt φ s 4 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 2*s ^ 2 + 2*φ ^ 2*s + φ*s ^ 2 - 2*φ*s + s ^ 2 - 2*s) = 0 by linear_combination (-s ^ 2 + 2*s) * hφ))
  field_simp
  ring

lemma F_par_2_4_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 1) (Fpt φ s 4 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 5*s + 2*φ ^ 4*s + φ ^ 3*s ^ 2 - 3*φ ^ 2*s ^ 2 + φ ^ 2*s + φ*s ^ 2 - 2*φ*s + 2*s ^ 2 - 2*s) = 0 by linear_combination (-φ ^ 3*s + φ ^ 2*s + φ*s ^ 2 - 2*s ^ 2 + 2*s) * hφ))
  field_simp
  ring

lemma F_par_2_5_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 2) (Fpt φ s 5 - Fpt φ s 2) := by
  unfold par; ring

lemma F_par_2_5_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 2) (Fpt φ s 5 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (φ ^ 4*s + φ ^ 3*s ^ 2 - 2*φ ^ 3*s - 3*φ ^ 2*s ^ 2 + 2*φ ^ 2*s + φ*s ^ 2 - φ*s + 2*s ^ 2 - 2*s) = 0 by linear_combination (φ ^ 2*s + φ*s ^ 2 - φ*s - 2*s ^ 2 + 2*s) * hφ))
  field_simp
  ring

lemma F_par_2_6_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 2) (Fpt φ s 6 - Fpt φ s 2) := by
  unfold par; ring

lemma F_par_2_6_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 0 - Fpt φ s 2) (Fpt φ s 6 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_2_7_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 5) (Fpt φ s 7 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (-φ ^ 2*s ^ 2 + φ ^ 2*s + φ*s ^ 2 - φ*s + s ^ 2 - s) = 0 by linear_combination (-s ^ 2 + s) * hφ))
  field_simp
  ring

lemma F_par_2_7_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 5) (Fpt φ s 7 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (φ ^ 4*s - φ ^ 4 + φ ^ 3*s ^ 2 - 3*φ ^ 3*s + 2*φ ^ 3 - 3*φ ^ 2*s ^ 2 + 3*φ ^ 2*s + φ*s ^ 2 - φ + 2*s ^ 2 - 2*s) = 0 by linear_combination (φ ^ 2*s - φ ^ 2 + φ*s ^ 2 - 2*φ*s + φ - 2*s ^ 2 + 2*s) * hφ))
  field_simp
  ring

lemma F_par_2_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 2) (Fpt φ s 8 - Fpt φ s 2) := by
  unfold par; ring

lemma F_par_2_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 2) (Fpt φ s 8 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (-φ ^ 4*s - φ ^ 3*s ^ 2 + 2*φ ^ 3*s + 3*φ ^ 2*s ^ 2 - 2*φ ^ 2*s - φ*s ^ 2 + φ*s - 2*s ^ 2 + 2*s) = 0 by linear_combination (-φ ^ 2*s - φ*s ^ 2 + φ*s + 2*s ^ 2 - 2*s) * hφ))
  field_simp
  ring

lemma F_par_2_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 2) (Fpt φ s 9 - Fpt φ s 2) := by
  unfold par; ring

lemma F_par_2_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 2) (Fpt φ s 9 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 1 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-2*φ ^ 6*s ^ 2 + 2*φ ^ 6*s + 4*φ ^ 4*s ^ 2 - 4*φ ^ 4*s + 2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s) = 0 by linear_combination (-2*φ ^ 4*s ^ 2 + 2*φ ^ 4*s - 2*φ ^ 3*s ^ 2 + 2*φ ^ 3*s) * hφ))
  field_simp
  ring

lemma F_par_2_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 2) (Fpt φ s 10 - Fpt φ s 2) := by
  unfold par; ring

lemma F_par_2_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 1 - Fpt φ s 2) (Fpt φ s 10 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hA)).mp
    (Eq.trans ?_ (show (φ ^ 5*s - φ ^ 5 - 2*φ ^ 4*s + 2*φ ^ 4 - φ ^ 3*s ^ 2 + φ ^ 3*s + 3*φ ^ 2*s ^ 2 - 2*φ ^ 2*s - φ ^ 2 - φ*s ^ 2 + φ*s - 2*s ^ 2 + 2*s) = 0 by linear_combination (φ ^ 3*s - φ ^ 3 - φ ^ 2*s + φ ^ 2 - φ*s ^ 2 + φ*s + 2*s ^ 2 - 2*s) * hφ))
  field_simp
  ring

lemma F_par_3_4_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 3) (Fpt φ s 4 - Fpt φ s 3) := by
  unfold par; ring

lemma F_par_3_4_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 3) (Fpt φ s 4 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (φ ^ 6*s - φ ^ 5*s - φ ^ 4*s ^ 2 - φ ^ 4*s + φ ^ 3*s ^ 2 + φ ^ 2*s ^ 2) = 0 by linear_combination (φ ^ 4*s - φ ^ 2*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_3_5_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 3) (Fpt φ s 5 - Fpt φ s 3) := by
  unfold par; ring

lemma F_par_3_5_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 3) (Fpt φ s 5 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (φ ^ 6*s ^ 2 - φ ^ 6*s - φ ^ 4*s ^ 3 - φ ^ 4*s ^ 2 + 2*φ ^ 4*s - φ ^ 3*s ^ 2 + φ ^ 3*s + 2*φ ^ 2*s ^ 3 - 2*φ ^ 2*s ^ 2 + φ*s ^ 3 - φ*s ^ 2) = 0 by linear_combination (φ ^ 4*s ^ 2 - φ ^ 4*s + φ ^ 3*s ^ 2 - φ ^ 3*s - φ ^ 2*s ^ 3 + φ ^ 2*s ^ 2 - φ*s ^ 3 + φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_3_6_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 2 - Fpt φ s 1) (Fpt φ s 6 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 6*s ^ 2 + φ ^ 6*s + φ ^ 5*s ^ 2 - φ ^ 5*s + φ ^ 4*s ^ 3 + φ ^ 4*s ^ 2 - 2*φ ^ 4*s - φ ^ 3*s ^ 3 + φ ^ 3*s - 2*φ ^ 2*s ^ 3 + φ ^ 2*s ^ 2 + φ ^ 2*s + φ*s ^ 3 - φ*s ^ 2 + s ^ 3 - s ^ 2) = 0 by linear_combination (-φ ^ 4*s ^ 2 + φ ^ 4*s + φ ^ 2*s ^ 3 - φ ^ 2*s - s ^ 3 + s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_3_6_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 1) (Fpt φ s 6 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (φ ^ 4*s ^ 2 - φ ^ 4*s - φ ^ 3*s ^ 2 + φ ^ 3*s - φ ^ 2*s ^ 3 + φ ^ 2*s + φ*s ^ 3 - φ*s ^ 2 + s ^ 3 - s ^ 2) = 0 by linear_combination (φ ^ 2*s ^ 2 - φ ^ 2*s - s ^ 3 + s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_3_7_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 3) (Fpt φ s 7 - Fpt φ s 3) := by
  unfold par; ring

lemma F_par_3_7_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 3) (Fpt φ s 7 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-φ ^ 6*s ^ 2 + φ ^ 6*s + φ ^ 4*s ^ 3 + φ ^ 4*s ^ 2 - 2*φ ^ 4*s + φ ^ 3*s ^ 2 - φ ^ 3*s - 2*φ ^ 2*s ^ 3 + 2*φ ^ 2*s ^ 2 - φ*s ^ 3 + φ*s ^ 2) = 0 by linear_combination (-φ ^ 4*s ^ 2 + φ ^ 4*s - φ ^ 3*s ^ 2 + φ ^ 3*s + φ ^ 2*s ^ 3 - φ ^ 2*s ^ 2 + φ*s ^ 3 - φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_3_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 1) (Fpt φ s 8 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_3_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 1) (Fpt φ s 8 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (φ ^ 8*s ^ 2 - φ ^ 6*s ^ 3 - 2*φ ^ 6*s ^ 2 - φ ^ 5*s ^ 2 + 2*φ ^ 4*s ^ 3 + φ ^ 3*s ^ 3) = 0 by linear_combination (φ ^ 6*s ^ 2 + φ ^ 5*s ^ 2 - φ ^ 4*s ^ 3 - φ ^ 3*s ^ 3) * hφ))
  field_simp
  ring

lemma F_par_3_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 3) (Fpt φ s 9 - Fpt φ s 3) := by
  unfold par; ring

lemma F_par_3_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 2 - Fpt φ s 3) (Fpt φ s 9 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-2*φ ^ 8*s ^ 2 + 2*φ ^ 8*s + 2*φ ^ 6*s ^ 3 + 2*φ ^ 6*s ^ 2 - 4*φ ^ 6*s + 2*φ ^ 5*s ^ 2 - 2*φ ^ 5*s - 4*φ ^ 4*s ^ 3 + 4*φ ^ 4*s ^ 2 - 2*φ ^ 3*s ^ 3 + 2*φ ^ 3*s ^ 2) = 0 by linear_combination (-2*φ ^ 6*s ^ 2 + 2*φ ^ 6*s - 2*φ ^ 5*s ^ 2 + 2*φ ^ 5*s + 2*φ ^ 4*s ^ 3 - 2*φ ^ 4*s ^ 2 + 2*φ ^ 3*s ^ 3 - 2*φ ^ 3*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_3_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 3) (Fpt φ s 10 - Fpt φ s 3) := by
  unfold par; ring

lemma F_par_3_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 3) (Fpt φ s 10 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 6*s + φ ^ 5*s + φ ^ 4*s ^ 2 + φ ^ 4*s - φ ^ 3*s ^ 2 - φ ^ 2*s ^ 2) = 0 by linear_combination (-φ ^ 4*s + φ ^ 2*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_4_5_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 7) (Fpt φ s 5 - Fpt φ s 4) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (φ ^ 2*s - φ*s - s) = 0 by linear_combination (s) * hφ))
  field_simp
  ring

lemma F_par_4_5_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 7) (Fpt φ s 5 - Fpt φ s 4) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (φ ^ 3*s + φ ^ 2*s ^ 2 - φ ^ 2*s - φ*s ^ 2 - φ*s - s ^ 2) = 0 by linear_combination (φ*s + s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_4_6_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 4) (Fpt φ s 6 - Fpt φ s 4) := by
  unfold par; ring

lemma F_par_4_6_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 4) (Fpt φ s 6 - Fpt φ s 4) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_4_7_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 4) (Fpt φ s 7 - Fpt φ s 4) := by
  unfold par; ring

lemma F_par_4_7_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 4) (Fpt φ s 7 - Fpt φ s 4) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_4_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 4) (Fpt φ s 8 - Fpt φ s 4) := by
  unfold par; ring

lemma F_par_4_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 0 - Fpt φ s 4) (Fpt φ s 8 - Fpt φ s 4) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_4_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 4) (Fpt φ s 9 - Fpt φ s 4) := by
  unfold par; ring

lemma F_par_4_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 1 - Fpt φ s 4) (Fpt φ s 9 - Fpt φ s 4) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 1 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (φ ^ 4*s ^ 2 - 2*φ ^ 2*s ^ 2 - φ*s ^ 2) = 0 by linear_combination (φ ^ 2*s ^ 2 + φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_4_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 4) (Fpt φ s 10 - Fpt φ s 4) := by
  unfold par; ring

lemma F_par_4_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 4) (Fpt φ s 10 - Fpt φ s 4) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 4*s + φ ^ 3*s + φ ^ 2*s) = 0 by linear_combination (-φ ^ 2*s) * hφ))
  field_simp
  ring

lemma F_par_5_6_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 5) (Fpt φ s 6 - Fpt φ s 5) := by
  unfold par; ring

lemma F_par_5_6_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 5) (Fpt φ s 6 - Fpt φ s 5) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (-φ ^ 3*s ^ 2 + φ ^ 3*s - φ ^ 2*s ^ 3 + 2*φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 3 - φ*s + s ^ 3 - s ^ 2) = 0 by linear_combination (-φ*s ^ 2 + φ*s - s ^ 3 + s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_5_7_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 5) (Fpt φ s 7 - Fpt φ s 5) := by
  unfold par; ring

lemma F_par_5_7_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 5) (Fpt φ s 7 - Fpt φ s 5) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 1 hA) (pow_ne_zero 2 hB))).mp
    (Eq.trans ?_ (show (-φ ^ 5*s ^ 2 + φ ^ 5*s - φ ^ 4*s ^ 3 + φ ^ 4*s ^ 2 + 2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s + 2*φ ^ 2*s ^ 3 - φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 3 - φ*s ^ 2) = 0 by linear_combination (-φ ^ 3*s ^ 2 + φ ^ 3*s - φ ^ 2*s ^ 3 + φ ^ 2*s - φ*s ^ 3 + φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_5_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 5) (Fpt φ s 8 - Fpt φ s 5) := by
  unfold par; ring

lemma F_par_5_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 2 - Fpt φ s 5) (Fpt φ s 8 - Fpt φ s 5) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (φ ^ 5*s + 2*φ ^ 4*s ^ 2 - 2*φ ^ 4*s + φ ^ 3*s ^ 3 - 5*φ ^ 3*s ^ 2 + 2*φ ^ 3*s - 3*φ ^ 2*s ^ 3 + 3*φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 3 + φ*s ^ 2 - 2*φ*s + 2*s ^ 3 - 2*s ^ 2) = 0 by linear_combination (φ ^ 3*s + 2*φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 3 - 3*φ*s ^ 2 + 2*φ*s - 2*s ^ 3 + 2*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_5_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 5) (Fpt φ s 9 - Fpt φ s 5) := by
  unfold par; ring

lemma F_par_5_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 0 - Fpt φ s 5) (Fpt φ s 9 - Fpt φ s 5) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_par_5_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 5) (Fpt φ s 10 - Fpt φ s 5) := by
  unfold par; ring

lemma F_par_5_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 5) (Fpt φ s 10 - Fpt φ s 5) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (φ ^ 3*s ^ 2 - φ ^ 3*s + φ ^ 2*s ^ 3 - 2*φ ^ 2*s ^ 2 + φ ^ 2*s - φ*s ^ 3 + φ*s - s ^ 3 + s ^ 2) = 0 by linear_combination (φ*s ^ 2 - φ*s + s ^ 3 - s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_6_7_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 6) (Fpt φ s 7 - Fpt φ s 6) := by
  unfold par; ring

lemma F_par_6_7_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 4 - Fpt φ s 6) (Fpt φ s 7 - Fpt φ s 6) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_6_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 6) (Fpt φ s 8 - Fpt φ s 6) := by
  unfold par; ring

lemma F_par_6_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 1 - Fpt φ s 6) (Fpt φ s 8 - Fpt φ s 6) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hA)).mp
    (Eq.trans ?_ (show (φ ^ 4*s - φ ^ 3*s - φ ^ 2*s ^ 2 + φ*s ^ 2 - φ*s + s ^ 2 - s) = 0 by linear_combination (φ ^ 2*s - s ^ 2 + s) * hφ))
  field_simp
  ring

lemma F_par_6_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 2) (Fpt φ s 9 - Fpt φ s 6) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (φ ^ 5*s ^ 2 - φ ^ 5*s + φ ^ 4*s ^ 3 - 2*φ ^ 4*s ^ 2 + φ ^ 4*s - φ ^ 3*s ^ 3 - φ ^ 3*s ^ 2 + 2*φ ^ 3*s - 2*φ ^ 2*s ^ 3 + 3*φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 3 - φ*s + s ^ 3 - s ^ 2) = 0 by linear_combination (φ ^ 3*s ^ 2 - φ ^ 3*s + φ ^ 2*s ^ 3 - φ ^ 2*s ^ 2 - φ*s ^ 2 + φ*s - s ^ 3 + s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_6_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 2) (Fpt φ s 9 - Fpt φ s 6) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (φ ^ 4*s ^ 2 - 2*φ ^ 4*s - φ ^ 3*s ^ 2 + 2*φ ^ 3*s - φ ^ 2*s ^ 2 + 2*φ ^ 2*s) = 0 by linear_combination (φ ^ 2*s ^ 2 - 2*φ ^ 2*s) * hφ))
  field_simp
  ring

lemma F_par_6_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 6) (Fpt φ s 10 - Fpt φ s 6) := by
  unfold par; ring

lemma F_par_6_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 6) (Fpt φ s 10 - Fpt φ s 6) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (-φ ^ 2*s ^ 2 + φ ^ 2*s + φ*s ^ 2 - φ*s + s ^ 2 - s) = 0 by linear_combination (-s ^ 2 + s) * hφ))
  field_simp
  ring

lemma F_par_7_8_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 7) (Fpt φ s 8 - Fpt φ s 7) := by
  unfold par; ring

lemma F_par_7_8_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 7) (Fpt φ s 8 - Fpt φ s 7) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (φ ^ 4*s - φ ^ 3*s - φ ^ 2*s) = 0 by linear_combination (φ ^ 2*s) * hφ))
  field_simp
  ring

lemma F_par_7_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 7) (Fpt φ s 9 - Fpt φ s 7) := by
  unfold par; ring

lemma F_par_7_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 7) (Fpt φ s 9 - Fpt φ s 7) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (-φ ^ 4*s + φ ^ 3*s + φ ^ 2*s) = 0 by linear_combination (-φ ^ 2*s) * hφ))
  field_simp
  ring

lemma F_par_7_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 7) (Fpt φ s 10 - Fpt φ s 7) := by
  unfold par; ring

lemma F_par_7_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 0 - Fpt φ s 7) (Fpt φ s 10 - Fpt φ s 7) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_8_9_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 8) (Fpt φ s 9 - Fpt φ s 8) := by
  unfold par; ring

lemma F_par_8_9_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 8) (Fpt φ s 9 - Fpt φ s 8) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 1 hB)).mp
    (Eq.trans ?_ (show (φ ^ 4*s - φ ^ 3*s - φ ^ 2*s) = 0 by linear_combination (φ ^ 2*s) * hφ))
  field_simp
  ring

lemma F_par_8_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 6 - Fpt φ s 4) (Fpt φ s 10 - Fpt φ s 8) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_8_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 4) (Fpt φ s 10 - Fpt φ s 8) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_par_9_10_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 3) (Fpt φ s 10 - Fpt φ s 9) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 1 hA) (pow_ne_zero 2 hB))).mp
    (Eq.trans ?_ (show (-φ ^ 7*s ^ 2 + φ ^ 7*s - φ ^ 6*s ^ 3 + φ ^ 6*s ^ 2 + 2*φ ^ 5*s ^ 2 - 2*φ ^ 5*s + 2*φ ^ 4*s ^ 3 - φ ^ 4*s ^ 2 - φ ^ 4*s + φ ^ 3*s ^ 3 - φ ^ 3*s ^ 2) = 0 by linear_combination (-φ ^ 5*s ^ 2 + φ ^ 5*s - φ ^ 4*s ^ 3 + φ ^ 4*s - φ ^ 3*s ^ 3 + φ ^ 3*s ^ 2) * hφ))
  field_simp
  ring

lemma F_par_9_10_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 7 - Fpt φ s 3) (Fpt φ s 10 - Fpt φ s 9) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 1 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-φ ^ 6*s ^ 2 + φ ^ 6*s + 2*φ ^ 4*s ^ 2 - 2*φ ^ 4*s + φ ^ 3*s ^ 2 - φ ^ 3*s) = 0 by linear_combination (-φ ^ 4*s ^ 2 + φ ^ 4*s - φ ^ 3*s ^ 2 + φ ^ 3*s) * hφ))
  field_simp
  ring

lemma F_ne_0_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 1 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - ((1 - s) / (s - φ ^ 2))) * (s - φ ^ 2) ^ 1 = (s - 1) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 2 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - ((φ - 2) * (1 - s))) * 1 = (φ*s - φ - 2*s + 2) := by
    ring
  have f0 : (((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_3 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 3 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (-φ ^ 2 * (1 - s) / (s - φ ^ 2))) * (s - φ ^ 2) ^ 1 = (-φ ^ 2*s + φ ^ 2) := by
    field_simp
    ring
  have f0 : (((-1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (s - 1) * hφ
  have hc0 : ((-1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_4 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 4 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (1)) * 1 = (-1) := by
    ring
  have f0 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_5 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 5 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (φ * (1 - s) / (s + φ))) * (s + φ) ^ 1 = (φ*s - φ) := by
    field_simp
    ring
  have f0 : (((0 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((0 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_6 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 6 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (1 - s)) * 1 = (s - 1) := by
    ring
  have f0 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_7 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 7 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((0 : ℝ) - (1)) * 1 = (-1) := by
    ring
  have f1 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + 1 * hk1 + (0) * hφ
  have hc1 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_0_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 8 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (-φ ^ 2)) * 1 = (φ ^ 2) := by
    ring
  have f0 : (((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (-1) * hφ
  have hc0 : ((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 9 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (-φ ^ 3 * (1 - s) / (s + φ))) * (s + φ) ^ 1 = (-φ ^ 3*s + φ ^ 3) := by
    field_simp
    ring
  have f0 : (((-1 : ℝ) + (-2 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (φ*s - φ + s - 1) * hφ
  have hc0 : ((-1 : ℝ) + (-2 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_0_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 0 ≠ Fpt φ s 10 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((0 : ℝ) - (-φ ^ 2)) * 1 = (φ ^ 2) := by
    ring
  have f1 : (((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + 1 * hk1 + (-1) * hφ
  have hc1 : ((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_1_2 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 2 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((1 - s) / (s - φ ^ 2) : ℝ) - ((φ - 2) * (1 - s))) * (s - φ ^ 2) ^ 1 = (-φ ^ 3*s + φ ^ 3 + 2*φ ^ 2*s - 2*φ ^ 2 + φ*s ^ 2 - φ*s - 2*s ^ 2 + s + 1) := by
    field_simp
    ring
  have f0 : (((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (φ*s - φ - s + 1) * hφ
  have hc0 : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_1_3 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 3 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((1 - s) / (s - φ ^ 2) : ℝ) - (-φ ^ 2 * (1 - s) / (s - φ ^ 2))) * (s - φ ^ 2) ^ 1 = (-φ ^ 2*s + φ ^ 2 - s + 1) := by
    field_simp
    ring
  have f0 : (((-2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (s - 1) * hφ
  have hc0 : ((-2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_1_4 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 4 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((-φ * s / (s - φ ^ 2) : ℝ) - (0)) * (s - φ ^ 2) ^ 1 = (-φ*s) := by
    field_simp
    ring
  have f1 : (((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * hk1 + (0) * hφ
  have hc1 : ((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_1_5 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 5 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((1 - s) / (s - φ ^ 2) : ℝ) - (φ * (1 - s) / (s + φ))) * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 = (-φ ^ 3*s + φ ^ 3 + φ*s ^ 2 - 2*φ*s + φ - s ^ 2 + s) := by
    field_simp
    ring
  have f0 : (((-1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * (s - ((3 : ℝ) + (4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 * hk0 + (φ*s - φ - 3*s + 3) * hφ
  have hc0 : ((-1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g0 := (mul_eq_zero.mp f0).resolve_left hc0
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((-φ * s / (s - φ ^ 2) : ℝ) - (-s / (s + φ))) * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 = (-2*φ ^ 2*s - φ*s ^ 2 + s ^ 2) := by
    field_simp
    ring
  have f1 : (((1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * (s - ((-2 : ℝ) + (-4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 * hk1 + (-2*s) * hφ
  have hc1 : ((1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g1 := (mul_eq_zero.mp f1).resolve_left hc1
  exact (phi_lin_ne hφ (a := (5 : ℝ)) (b := (8 : ℝ)) (by norm_num)) (by linear_combination g1 - g0)

lemma F_ne_1_6 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 6 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((-φ * s / (s - φ ^ 2) : ℝ) - (s)) * (s - φ ^ 2) ^ 1 = (φ ^ 2*s - φ*s - s ^ 2) := by
    field_simp
    ring
  have f1 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * hk1 + (-s) * hφ
  have hc1 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_1_7 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 7 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((1 - s) / (s - φ ^ 2) : ℝ) - (0)) * (s - φ ^ 2) ^ 1 = (1 - s) := by
    field_simp
    ring
  have f0 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_1_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 8 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((-φ * s / (s - φ ^ 2) : ℝ) - (0)) * (s - φ ^ 2) ^ 1 = (-φ*s) := by
    field_simp
    ring
  have f1 : (((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * hk1 + (0) * hφ
  have hc1 : ((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_1_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 9 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((-φ * s / (s - φ ^ 2) : ℝ) - (φ ^ 2 * s / (s + φ))) * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 = (φ ^ 4*s - φ ^ 2*s ^ 2 - φ ^ 2*s - φ*s ^ 2) := by
    field_simp
    ring
  have f1 : (((-1 : ℝ) + (-2 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 * hk1 + (-φ ^ 2*s - φ*s + s ^ 2 - s) * hφ
  have hc1 : ((-1 : ℝ) + (-2 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_1_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 1 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((1 - s) / (s - φ ^ 2) : ℝ) - (0)) * (s - φ ^ 2) ^ 1 = (1 - s) := by
    field_simp
    ring
  have f0 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_2_3 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 3 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((φ - 2) * (1 - s) : ℝ) - (-φ ^ 2 * (1 - s) / (s - φ ^ 2))) * (s - φ ^ 2) ^ 1 = (φ ^ 3*s - φ ^ 3 - 3*φ ^ 2*s + 3*φ ^ 2 - φ*s ^ 2 + φ*s + 2*s ^ 2 - 2*s) := by
    field_simp
    ring
  have f0 : (((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * (s - ((3 : ℝ) + (4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (-φ*s + φ + 6*s - 6) * hφ
  have hc0 : ((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g0 := (mul_eq_zero.mp f0).resolve_left hc0
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : (((φ - 2) * s : ℝ) - (φ ^ 3 * s / (s - φ ^ 2))) * (s - φ ^ 2) ^ 1 = (-2*φ ^ 3*s + 2*φ ^ 2*s + φ*s ^ 2 - 2*s ^ 2) := by
    field_simp
    ring
  have f1 : (((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * (s - ((-2 : ℝ) + (-4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * hk1 + (2*φ*s + 4*s) * hφ
  have hc1 : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g1 := (mul_eq_zero.mp f1).resolve_left hc1
  exact (phi_lin_ne hφ (a := (5 : ℝ)) (b := (8 : ℝ)) (by norm_num)) (by linear_combination g1 - g0)

lemma F_ne_2_4 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 4 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : (((φ - 2) * s : ℝ) - (0)) * 1 = (φ*s - 2*s) := by
    ring
  have f1 : (((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + 1 * hk1 + (0) * hφ
  have hc1 : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_2_5 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 5 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : (((φ - 2) * s : ℝ) - (-s / (s + φ))) * (s + φ) ^ 1 = (φ ^ 2*s + φ*s ^ 2 - 2*φ*s - 2*s ^ 2 + s) := by
    field_simp
    ring
  have f1 : (((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s + φ) ^ 1 * hk1 + (-s) * hφ
  have hc1 : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_2_6 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 6 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((φ - 2) * (1 - s) : ℝ) - (1 - s)) * 1 = (-φ*s + φ + 3*s - 3) := by
    ring
  have f0 : (((3 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((3 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_2_7 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 7 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((φ - 2) * (1 - s) : ℝ) - (0)) * 1 = (-φ*s + φ + 2*s - 2) := by
    ring
  have f0 : (((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_2_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 8 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : (((φ - 2) * s : ℝ) - (0)) * 1 = (φ*s - 2*s) := by
    ring
  have f1 : (((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + 1 * hk1 + (0) * hφ
  have hc1 : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_2_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 9 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((φ - 2) * (1 - s) : ℝ) - (-φ ^ 3 * (1 - s) / (s + φ))) * (s + φ) ^ 1 = (-φ ^ 3*s + φ ^ 3 - φ ^ 2*s + φ ^ 2 - φ*s ^ 2 + 3*φ*s - 2*φ + 2*s ^ 2 - 2*s) := by
    field_simp
    ring
  have f0 : (((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * (s - ((3 : ℝ) + (4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (φ*s - φ + 6*s - 6) * hφ
  have hc0 : ((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g0 := (mul_eq_zero.mp f0).resolve_left hc0
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : (((φ - 2) * s : ℝ) - (φ ^ 2 * s / (s + φ))) * (s + φ) ^ 1 = (φ*s ^ 2 - 2*φ*s - 2*s ^ 2) := by
    field_simp
    ring
  have f1 : (((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * (s - ((-2 : ℝ) + (-4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s + φ) ^ 1 * hk1 + (4*s) * hφ
  have hc1 : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g1 := (mul_eq_zero.mp f1).resolve_left hc1
  exact (phi_lin_ne hφ (a := (5 : ℝ)) (b := (8 : ℝ)) (by norm_num)) (by linear_combination g1 - g0)

lemma F_ne_2_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 2 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : (((φ - 2) * (1 - s) : ℝ) - (0)) * 1 = (-φ*s + φ + 2*s - 2) := by
    ring
  have f0 : (((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((2 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_3_4 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 3 ≠ Fpt φ s 4 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 * (1 - s) / (s - φ ^ 2) : ℝ) - (1)) * (s - φ ^ 2) ^ 1 = (φ ^ 2*s - s) := by
    field_simp
    ring
  have f0 : (((0 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (-s) * hφ
  have hc0 : ((0 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_3_5 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 3 ≠ Fpt φ s 5 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 * (1 - s) / (s - φ ^ 2) : ℝ) - (φ * (1 - s) / (s + φ))) * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 = (φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 2 - φ*s) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (2 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 * hk0 + (-s ^ 2 + s) * hφ
  have hc0 : ((1 : ℝ) + (2 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_3_6 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 3 ≠ Fpt φ s 6 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 * (1 - s) / (s - φ ^ 2) : ℝ) - (1 - s)) * (s - φ ^ 2) ^ 1 = (s ^ 2 - s) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_3_7 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 3 ≠ Fpt φ s 7 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 * (1 - s) / (s - φ ^ 2) : ℝ) - (0)) * (s - φ ^ 2) ^ 1 = (φ ^ 2*s - φ ^ 2) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (1 - s) * hφ
  have hc0 : ((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_3_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 3 ≠ Fpt φ s 8 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((φ ^ 3 * s / (s - φ ^ 2) : ℝ) - (0)) * (s - φ ^ 2) ^ 1 = (φ ^ 3*s) := by
    field_simp
    ring
  have f1 : (((1 : ℝ) + (2 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * hk1 + (-φ*s - s) * hφ
  have hc1 : ((1 : ℝ) + (2 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_3_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 3 ≠ Fpt φ s 9 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 * (1 - s) / (s - φ ^ 2) : ℝ) - (-φ ^ 3 * (1 - s) / (s + φ))) * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 = (φ ^ 5*s - φ ^ 5 - φ ^ 3*s ^ 2 + 2*φ ^ 3*s - φ ^ 3 + φ ^ 2*s ^ 2 - φ ^ 2*s) := by
    field_simp
    ring
  have f0 : (((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * (s - ((3 : ℝ) + (4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 * hk0 + (-φ ^ 3*s + φ ^ 3 - φ ^ 2*s + φ ^ 2 + φ*s ^ 2 - 4*φ*s + 3*φ) * hφ
  have hc0 : ((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g0 := (mul_eq_zero.mp f0).resolve_left hc0
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((φ ^ 3 * s / (s - φ ^ 2) : ℝ) - (φ ^ 2 * s / (s + φ))) * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 = (2*φ ^ 4*s + φ ^ 3*s ^ 2 - φ ^ 2*s ^ 2) := by
    field_simp
    ring
  have f1 : (((0 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * (s - ((-2 : ℝ) + (-4 : ℝ) * φ)) = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 * hk1 + (-2*φ ^ 2*s - φ*s ^ 2 - 2*φ*s) * hφ
  have hc1 : ((0 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  have g1 := (mul_eq_zero.mp f1).resolve_left hc1
  exact (phi_lin_ne hφ (a := (5 : ℝ)) (b := (8 : ℝ)) (by norm_num)) (by linear_combination g1 - g0)

lemma F_ne_3_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 3 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 * (1 - s) / (s - φ ^ 2) : ℝ) - (0)) * (s - φ ^ 2) ^ 1 = (φ ^ 2*s - φ ^ 2) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s - φ ^ 2) ^ 1 * hk0 + (1 - s) * hφ
  have hc0 : ((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_4_5 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 4 ≠ Fpt φ s 5 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((1 : ℝ) - (φ * (1 - s) / (s + φ))) * (s + φ) ^ 1 = (φ*s + s) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_4_6 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 4 ≠ Fpt φ s 6 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((1 : ℝ) - (1 - s)) * 1 = (s) := by
    ring
  have f0 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_4_7 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 4 ≠ Fpt φ s 7 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((1 : ℝ) - (0)) * 1 = (1) := by
    ring
  have f0 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_4_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 4 ≠ Fpt φ s 8 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((1 : ℝ) - (-φ ^ 2)) * 1 = (φ ^ 2 + 1) := by
    ring
  have f0 : (((2 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (-1) * hφ
  have hc0 : ((2 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_4_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 4 ≠ Fpt φ s 9 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((0 : ℝ) - (φ ^ 2 * s / (s + φ))) * (s + φ) ^ 1 = (-φ ^ 2*s) := by
    field_simp
    ring
  have f1 : (((-1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s + φ) ^ 1 * hk1 + (s) * hφ
  have hc1 : ((-1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_4_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 4 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((1 : ℝ) - (0)) * 1 = (1) := by
    ring
  have f0 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_5_6 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 5 ≠ Fpt φ s 6 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((φ * (1 - s) / (s + φ) : ℝ) - (1 - s)) * (s + φ) ^ 1 = (s ^ 2 - s) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_5_7 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 5 ≠ Fpt φ s 7 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((φ * (1 - s) / (s + φ) : ℝ) - (0)) * (s + φ) ^ 1 = (-φ*s + φ) := by
    field_simp
    ring
  have f0 : (((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_5_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 5 ≠ Fpt φ s 8 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((-s / (s + φ) : ℝ) - (0)) * (s + φ) ^ 1 = (-s) := by
    field_simp
    ring
  have f1 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s + φ) ^ 1 * hk1 + (0) * hφ
  have hc1 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_5_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 5 ≠ Fpt φ s 9 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((φ * (1 - s) / (s + φ) : ℝ) - (-φ ^ 3 * (1 - s) / (s + φ))) * (s + φ) ^ 1 = (-φ ^ 3*s + φ ^ 3 - φ*s + φ) := by
    field_simp
    ring
  have f0 : (((-1 : ℝ) + (-3 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (φ*s - φ + s - 1) * hφ
  have hc0 : ((-1 : ℝ) + (-3 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_5_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 5 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((φ * (1 - s) / (s + φ) : ℝ) - (0)) * (s + φ) ^ 1 = (-φ*s + φ) := by
    field_simp
    ring
  have f0 : (((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (0) * hφ
  have hc0 : ((0 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_6_7 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 6 ≠ Fpt φ s 7 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((1 - s : ℝ) - (0)) * 1 = (1 - s) := by
    ring
  have f0 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_6_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 6 ≠ Fpt φ s 8 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((s : ℝ) - (0)) * 1 = (s) := by
    ring
  have f1 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + 1 * hk1 + (0) * hφ
  have hc1 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_6_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 6 ≠ Fpt φ s 9 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((s : ℝ) - (φ ^ 2 * s / (s + φ))) * (s + φ) ^ 1 = (-φ ^ 2*s + φ*s + s ^ 2) := by
    field_simp
    ring
  have f1 : (((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + (s + φ) ^ 1 * hk1 + (s) * hφ
  have hc1 : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_6_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 6 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((1 - s : ℝ) - (0)) * 1 = (1 - s) := by
    ring
  have f0 : (((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (0) * hφ
  have hc0 : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_7_8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 7 ≠ Fpt φ s 8 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (-φ ^ 2)) * 1 = (φ ^ 2) := by
    ring
  have f0 : (((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (-1) * hφ
  have hc0 : ((1 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_7_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 7 ≠ Fpt φ s 9 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((0 : ℝ) - (-φ ^ 3 * (1 - s) / (s + φ))) * (s + φ) ^ 1 = (-φ ^ 3*s + φ ^ 3) := by
    field_simp
    ring
  have f0 : (((-1 : ℝ) + (-2 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (φ*s - φ + s - 1) * hφ
  have hc0 : ((-1 : ℝ) + (-2 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_7_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 7 ≠ Fpt φ s 10 := by
  intro h
  have hk1 := congrArg Prod.snd h
  simp only [Fpt, Matrix.cons_val] at hk1
  have e1 : ((1 : ℝ) - (-φ ^ 2)) * 1 = (φ ^ 2 + 1) := by
    ring
  have f1 : (((2 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e1 + 1 * hk1 + (-1) * hφ
  have hc1 : ((2 : ℝ) + (1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc1 (by linear_combination f1)

lemma F_ne_8_9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 8 ≠ Fpt φ s 9 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 : ℝ) - (-φ ^ 3 * (1 - s) / (s + φ))) * (s + φ) ^ 1 = (-φ ^ 3*s - φ ^ 2*s) := by
    field_simp
    ring
  have f0 : (((-2 : ℝ) + (-3 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (φ*s + 2*s) * hφ
  have hc0 : ((-2 : ℝ) + (-3 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_8_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 8 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 2 : ℝ) - (0)) * 1 = (-φ ^ 2) := by
    ring
  have f0 : (((-1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + 1 * hk0 + (1) * hφ
  have hc0 : ((-1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_ne_9_10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Fpt φ s 9 ≠ Fpt φ s 10 := by
  intro h
  have hk0 := congrArg Prod.fst h
  simp only [Fpt, Matrix.cons_val] at hk0
  have e0 : ((-φ ^ 3 * (1 - s) / (s + φ) : ℝ) - (0)) * (s + φ) ^ 1 = (φ ^ 3*s - φ ^ 3) := by
    field_simp
    ring
  have f0 : (((1 : ℝ) + (2 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1)) * 1 = 0 := by
    linear_combination (-1 : ℝ) * e0 + (s + φ) ^ 1 * hk0 + (-φ*s + φ - s + 1) * hφ
  have hc0 : ((1 : ℝ) + (2 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))
  exact hc0 (by linear_combination f0)

lemma F_inj (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : Function.Injective (Fpt φ s) := by
  refine injective_of_lt _ ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))
  · exact F_ne_0_1 φ s hφ h0 h1 hA hB
  · exact F_ne_0_2 φ s hφ h0 h1 hA hB
  · exact F_ne_0_3 φ s hφ h0 h1 hA hB
  · exact F_ne_0_4 φ s hφ h0 h1 hA hB
  · exact F_ne_0_5 φ s hφ h0 h1 hA hB
  · exact F_ne_0_6 φ s hφ h0 h1 hA hB
  · exact F_ne_0_7 φ s hφ h0 h1 hA hB
  · exact F_ne_0_8 φ s hφ h0 h1 hA hB
  · exact F_ne_0_9 φ s hφ h0 h1 hA hB
  · exact F_ne_0_10 φ s hφ h0 h1 hA hB
  · exact F_ne_1_2 φ s hφ h0 h1 hA hB
  · exact F_ne_1_3 φ s hφ h0 h1 hA hB
  · exact F_ne_1_4 φ s hφ h0 h1 hA hB
  · exact F_ne_1_5 φ s hφ h0 h1 hA hB
  · exact F_ne_1_6 φ s hφ h0 h1 hA hB
  · exact F_ne_1_7 φ s hφ h0 h1 hA hB
  · exact F_ne_1_8 φ s hφ h0 h1 hA hB
  · exact F_ne_1_9 φ s hφ h0 h1 hA hB
  · exact F_ne_1_10 φ s hφ h0 h1 hA hB
  · exact F_ne_2_3 φ s hφ h0 h1 hA hB
  · exact F_ne_2_4 φ s hφ h0 h1 hA hB
  · exact F_ne_2_5 φ s hφ h0 h1 hA hB
  · exact F_ne_2_6 φ s hφ h0 h1 hA hB
  · exact F_ne_2_7 φ s hφ h0 h1 hA hB
  · exact F_ne_2_8 φ s hφ h0 h1 hA hB
  · exact F_ne_2_9 φ s hφ h0 h1 hA hB
  · exact F_ne_2_10 φ s hφ h0 h1 hA hB
  · exact F_ne_3_4 φ s hφ h0 h1 hA hB
  · exact F_ne_3_5 φ s hφ h0 h1 hA hB
  · exact F_ne_3_6 φ s hφ h0 h1 hA hB
  · exact F_ne_3_7 φ s hφ h0 h1 hA hB
  · exact F_ne_3_8 φ s hφ h0 h1 hA hB
  · exact F_ne_3_9 φ s hφ h0 h1 hA hB
  · exact F_ne_3_10 φ s hφ h0 h1 hA hB
  · exact F_ne_4_5 φ s hφ h0 h1 hA hB
  · exact F_ne_4_6 φ s hφ h0 h1 hA hB
  · exact F_ne_4_7 φ s hφ h0 h1 hA hB
  · exact F_ne_4_8 φ s hφ h0 h1 hA hB
  · exact F_ne_4_9 φ s hφ h0 h1 hA hB
  · exact F_ne_4_10 φ s hφ h0 h1 hA hB
  · exact F_ne_5_6 φ s hφ h0 h1 hA hB
  · exact F_ne_5_7 φ s hφ h0 h1 hA hB
  · exact F_ne_5_8 φ s hφ h0 h1 hA hB
  · exact F_ne_5_9 φ s hφ h0 h1 hA hB
  · exact F_ne_5_10 φ s hφ h0 h1 hA hB
  · exact F_ne_6_7 φ s hφ h0 h1 hA hB
  · exact F_ne_6_8 φ s hφ h0 h1 hA hB
  · exact F_ne_6_9 φ s hφ h0 h1 hA hB
  · exact F_ne_6_10 φ s hφ h0 h1 hA hB
  · exact F_ne_7_8 φ s hφ h0 h1 hA hB
  · exact F_ne_7_9 φ s hφ h0 h1 hA hB
  · exact F_ne_7_10 φ s hφ h0 h1 hA hB
  · exact F_ne_8_9 φ s hφ h0 h1 hA hB
  · exact F_ne_8_10 φ s hφ h0 h1 hA hB
  · exact F_ne_9_10 φ s hφ h0 h1 hA hB

lemma F_wit (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    ∀ i j : Fin 11, i < j → ∃ a b c : Fin 11, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      par (Fpt φ s b - Fpt φ s a) (Fpt φ s j - Fpt φ s i) ∧ par (Fpt φ s c - Fpt φ s a) (Fpt φ s j - Fpt φ s i) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))
  · exact ⟨0, 1, 3, by decide, by decide, by decide, F_par_0_1_1 φ s hφ hA hB, F_par_0_1_2 φ s hφ hA hB⟩
  · exact ⟨0, 2, 6, by decide, by decide, by decide, F_par_0_2_1 φ s hφ hA hB, F_par_0_2_2 φ s hφ hA hB⟩
  · exact ⟨0, 3, 1, by decide, by decide, by decide, F_par_0_3_1 φ s hφ hA hB, F_par_0_3_2 φ s hφ hA hB⟩
  · exact ⟨0, 4, 8, by decide, by decide, by decide, F_par_0_4_1 φ s hφ hA hB, F_par_0_4_2 φ s hφ hA hB⟩
  · exact ⟨0, 5, 9, by decide, by decide, by decide, F_par_0_5_1 φ s hφ hA hB, F_par_0_5_2 φ s hφ hA hB⟩
  · exact ⟨0, 6, 2, by decide, by decide, by decide, F_par_0_6_1 φ s hφ hA hB, F_par_0_6_2 φ s hφ hA hB⟩
  · exact ⟨0, 7, 10, by decide, by decide, by decide, F_par_0_7_1 φ s hφ hA hB, F_par_0_7_2 φ s hφ hA hB⟩
  · exact ⟨0, 8, 4, by decide, by decide, by decide, F_par_0_8_1 φ s hφ hA hB, F_par_0_8_2 φ s hφ hA hB⟩
  · exact ⟨0, 9, 5, by decide, by decide, by decide, F_par_0_9_1 φ s hφ hA hB, F_par_0_9_2 φ s hφ hA hB⟩
  · exact ⟨0, 10, 7, by decide, by decide, by decide, F_par_0_10_1 φ s hφ hA hB, F_par_0_10_2 φ s hφ hA hB⟩
  · exact ⟨1, 2, 10, by decide, by decide, by decide, F_par_1_2_1 φ s hφ hA hB, F_par_1_2_2 φ s hφ hA hB⟩
  · exact ⟨1, 3, 0, by decide, by decide, by decide, F_par_1_3_1 φ s hφ hA hB, F_par_1_3_2 φ s hφ hA hB⟩
  · exact ⟨1, 4, 9, by decide, by decide, by decide, F_par_1_4_1 φ s hφ hA hB, F_par_1_4_2 φ s hφ hA hB⟩
  · exact ⟨2, 3, 9, by decide, by decide, by decide, F_par_1_5_1 φ s hφ hA hB, F_par_1_5_2 φ s hφ hA hB⟩
  · exact ⟨1, 6, 8, by decide, by decide, by decide, F_par_1_6_1 φ s hφ hA hB, F_par_1_6_2 φ s hφ hA hB⟩
  · exact ⟨3, 4, 10, by decide, by decide, by decide, F_par_1_7_1 φ s hφ hA hB, F_par_1_7_2 φ s hφ hA hB⟩
  · exact ⟨1, 8, 6, by decide, by decide, by decide, F_par_1_8_1 φ s hφ hA hB, F_par_1_8_2 φ s hφ hA hB⟩
  · exact ⟨1, 9, 4, by decide, by decide, by decide, F_par_1_9_1 φ s hφ hA hB, F_par_1_9_2 φ s hφ hA hB⟩
  · exact ⟨1, 10, 2, by decide, by decide, by decide, F_par_1_10_1 φ s hφ hA hB, F_par_1_10_2 φ s hφ hA hB⟩
  · exact ⟨2, 3, 9, by decide, by decide, by decide, F_par_2_3_1 φ s hφ hA hB, F_par_2_3_2 φ s hφ hA hB⟩
  · exact ⟨1, 6, 8, by decide, by decide, by decide, F_par_2_4_1 φ s hφ hA hB, F_par_2_4_2 φ s hφ hA hB⟩
  · exact ⟨2, 5, 8, by decide, by decide, by decide, F_par_2_5_1 φ s hφ hA hB, F_par_2_5_2 φ s hφ hA hB⟩
  · exact ⟨2, 6, 0, by decide, by decide, by decide, F_par_2_6_1 φ s hφ hA hB, F_par_2_6_2 φ s hφ hA hB⟩
  · exact ⟨5, 6, 10, by decide, by decide, by decide, F_par_2_7_1 φ s hφ hA hB, F_par_2_7_2 φ s hφ hA hB⟩
  · exact ⟨2, 8, 5, by decide, by decide, by decide, F_par_2_8_1 φ s hφ hA hB, F_par_2_8_2 φ s hφ hA hB⟩
  · exact ⟨2, 9, 3, by decide, by decide, by decide, F_par_2_9_1 φ s hφ hA hB, F_par_2_9_2 φ s hφ hA hB⟩
  · exact ⟨2, 10, 1, by decide, by decide, by decide, F_par_2_10_1 φ s hφ hA hB, F_par_2_10_2 φ s hφ hA hB⟩
  · exact ⟨3, 4, 10, by decide, by decide, by decide, F_par_3_4_1 φ s hφ hA hB, F_par_3_4_2 φ s hφ hA hB⟩
  · exact ⟨3, 5, 7, by decide, by decide, by decide, F_par_3_5_1 φ s hφ hA hB, F_par_3_5_2 φ s hφ hA hB⟩
  · exact ⟨1, 2, 10, by decide, by decide, by decide, F_par_3_6_1 φ s hφ hA hB, F_par_3_6_2 φ s hφ hA hB⟩
  · exact ⟨3, 7, 5, by decide, by decide, by decide, F_par_3_7_1 φ s hφ hA hB, F_par_3_7_2 φ s hφ hA hB⟩
  · exact ⟨1, 4, 9, by decide, by decide, by decide, F_par_3_8_1 φ s hφ hA hB, F_par_3_8_2 φ s hφ hA hB⟩
  · exact ⟨3, 9, 2, by decide, by decide, by decide, F_par_3_9_1 φ s hφ hA hB, F_par_3_9_2 φ s hφ hA hB⟩
  · exact ⟨3, 10, 4, by decide, by decide, by decide, F_par_3_10_1 φ s hφ hA hB, F_par_3_10_2 φ s hφ hA hB⟩
  · exact ⟨7, 8, 9, by decide, by decide, by decide, F_par_4_5_1 φ s hφ hA hB, F_par_4_5_2 φ s hφ hA hB⟩
  · exact ⟨4, 6, 7, by decide, by decide, by decide, F_par_4_6_1 φ s hφ hA hB, F_par_4_6_2 φ s hφ hA hB⟩
  · exact ⟨4, 7, 6, by decide, by decide, by decide, F_par_4_7_1 φ s hφ hA hB, F_par_4_7_2 φ s hφ hA hB⟩
  · exact ⟨4, 8, 0, by decide, by decide, by decide, F_par_4_8_1 φ s hφ hA hB, F_par_4_8_2 φ s hφ hA hB⟩
  · exact ⟨4, 9, 1, by decide, by decide, by decide, F_par_4_9_1 φ s hφ hA hB, F_par_4_9_2 φ s hφ hA hB⟩
  · exact ⟨4, 10, 3, by decide, by decide, by decide, F_par_4_10_1 φ s hφ hA hB, F_par_4_10_2 φ s hφ hA hB⟩
  · exact ⟨5, 6, 10, by decide, by decide, by decide, F_par_5_6_1 φ s hφ hA hB, F_par_5_6_2 φ s hφ hA hB⟩
  · exact ⟨5, 7, 3, by decide, by decide, by decide, F_par_5_7_1 φ s hφ hA hB, F_par_5_7_2 φ s hφ hA hB⟩
  · exact ⟨5, 8, 2, by decide, by decide, by decide, F_par_5_8_1 φ s hφ hA hB, F_par_5_8_2 φ s hφ hA hB⟩
  · exact ⟨5, 9, 0, by decide, by decide, by decide, F_par_5_9_1 φ s hφ hA hB, F_par_5_9_2 φ s hφ hA hB⟩
  · exact ⟨5, 10, 6, by decide, by decide, by decide, F_par_5_10_1 φ s hφ hA hB, F_par_5_10_2 φ s hφ hA hB⟩
  · exact ⟨6, 7, 4, by decide, by decide, by decide, F_par_6_7_1 φ s hφ hA hB, F_par_6_7_2 φ s hφ hA hB⟩
  · exact ⟨6, 8, 1, by decide, by decide, by decide, F_par_6_8_1 φ s hφ hA hB, F_par_6_8_2 φ s hφ hA hB⟩
  · exact ⟨2, 5, 8, by decide, by decide, by decide, F_par_6_9_1 φ s hφ hA hB, F_par_6_9_2 φ s hφ hA hB⟩
  · exact ⟨6, 10, 5, by decide, by decide, by decide, F_par_6_10_1 φ s hφ hA hB, F_par_6_10_2 φ s hφ hA hB⟩
  · exact ⟨7, 8, 9, by decide, by decide, by decide, F_par_7_8_1 φ s hφ hA hB, F_par_7_8_2 φ s hφ hA hB⟩
  · exact ⟨7, 9, 8, by decide, by decide, by decide, F_par_7_9_1 φ s hφ hA hB, F_par_7_9_2 φ s hφ hA hB⟩
  · exact ⟨7, 10, 0, by decide, by decide, by decide, F_par_7_10_1 φ s hφ hA hB, F_par_7_10_2 φ s hφ hA hB⟩
  · exact ⟨8, 9, 7, by decide, by decide, by decide, F_par_8_9_1 φ s hφ hA hB, F_par_8_9_2 φ s hφ hA hB⟩
  · exact ⟨4, 6, 7, by decide, by decide, by decide, F_par_8_10_1 φ s hφ hA hB, F_par_8_10_2 φ s hφ hA hB⟩
  · exact ⟨3, 5, 7, by decide, by decide, by decide, F_par_9_10_1 φ s hφ hA hB, F_par_9_10_2 φ s hφ hA hB⟩

lemma F_noncol (φ s : ℝ) : ¬ par (Fpt φ s 4 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 0) := by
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

/-- The type of `F(s)`: the 15 rich lines are collinear triples, and each of the
10 ordinary pairs is parallel to its rich line. -/
theorem theoremF_type (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 1 - Fpt φ s 0) (Fpt φ s 3 - Fpt φ s 0) ∧
    par (Fpt φ s 2 - Fpt φ s 0) (Fpt φ s 6 - Fpt φ s 0) ∧
    par (Fpt φ s 4 - Fpt φ s 0) (Fpt φ s 8 - Fpt φ s 0) ∧
    par (Fpt φ s 5 - Fpt φ s 0) (Fpt φ s 9 - Fpt φ s 0) ∧
    par (Fpt φ s 7 - Fpt φ s 0) (Fpt φ s 10 - Fpt φ s 0) ∧
    par (Fpt φ s 2 - Fpt φ s 1) (Fpt φ s 10 - Fpt φ s 1) ∧
    par (Fpt φ s 4 - Fpt φ s 1) (Fpt φ s 9 - Fpt φ s 1) ∧
    par (Fpt φ s 6 - Fpt φ s 1) (Fpt φ s 8 - Fpt φ s 1) ∧
    par (Fpt φ s 3 - Fpt φ s 2) (Fpt φ s 9 - Fpt φ s 2) ∧
    par (Fpt φ s 5 - Fpt φ s 2) (Fpt φ s 8 - Fpt φ s 2) ∧
    par (Fpt φ s 4 - Fpt φ s 3) (Fpt φ s 10 - Fpt φ s 3) ∧
    par (Fpt φ s 5 - Fpt φ s 3) (Fpt φ s 7 - Fpt φ s 3) ∧
    par (Fpt φ s 6 - Fpt φ s 4) (Fpt φ s 7 - Fpt φ s 4) ∧
    par (Fpt φ s 6 - Fpt φ s 5) (Fpt φ s 10 - Fpt φ s 5) ∧
    par (Fpt φ s 8 - Fpt φ s 7) (Fpt φ s 9 - Fpt φ s 7) ∧
    par (Fpt φ s 5 - Fpt φ s 1) (Fpt φ s 3 - Fpt φ s 2) ∧
    par (Fpt φ s 7 - Fpt φ s 1) (Fpt φ s 4 - Fpt φ s 3) ∧
    par (Fpt φ s 4 - Fpt φ s 2) (Fpt φ s 6 - Fpt φ s 1) ∧
    par (Fpt φ s 7 - Fpt φ s 2) (Fpt φ s 6 - Fpt φ s 5) ∧
    par (Fpt φ s 6 - Fpt φ s 3) (Fpt φ s 2 - Fpt φ s 1) ∧
    par (Fpt φ s 8 - Fpt φ s 3) (Fpt φ s 4 - Fpt φ s 1) ∧
    par (Fpt φ s 5 - Fpt φ s 4) (Fpt φ s 8 - Fpt φ s 7) ∧
    par (Fpt φ s 9 - Fpt φ s 6) (Fpt φ s 5 - Fpt φ s 2) ∧
    par (Fpt φ s 10 - Fpt φ s 8) (Fpt φ s 6 - Fpt φ s 4) ∧
    par (Fpt φ s 10 - Fpt φ s 9) (Fpt φ s 5 - Fpt φ s 3) :=
  ⟨par_symm (F_par_0_1_2 φ s hφ hA hB),
   par_symm (F_par_0_2_2 φ s hφ hA hB),
   par_symm (F_par_0_4_2 φ s hφ hA hB),
   par_symm (F_par_0_5_2 φ s hφ hA hB),
   par_symm (F_par_0_7_2 φ s hφ hA hB),
   par_symm (F_par_1_2_2 φ s hφ hA hB),
   par_symm (F_par_1_4_2 φ s hφ hA hB),
   par_symm (F_par_1_6_2 φ s hφ hA hB),
   par_symm (F_par_2_3_2 φ s hφ hA hB),
   par_symm (F_par_2_5_2 φ s hφ hA hB),
   par_symm (F_par_3_4_2 φ s hφ hA hB),
   par_symm (F_par_3_5_2 φ s hφ hA hB),
   par_symm (F_par_4_6_2 φ s hφ hA hB),
   par_symm (F_par_5_6_2 φ s hφ hA hB),
   par_symm (F_par_7_8_2 φ s hφ hA hB),
   par_symm (F_par_1_5_1 φ s hφ hA hB),
   par_symm (F_par_1_7_1 φ s hφ hA hB),
   par_symm (F_par_2_4_1 φ s hφ hA hB),
   par_symm (F_par_2_7_1 φ s hφ hA hB),
   par_symm (F_par_3_6_1 φ s hφ hA hB),
   par_symm (F_par_3_8_1 φ s hφ hA hB),
   par_symm (F_par_4_5_1 φ s hφ hA hB),
   par_symm (F_par_6_9_1 φ s hφ hA hB),
   par_symm (F_par_8_10_1 φ s hφ hA hB),
   par_symm (F_par_9_10_1 φ s hφ hA hB)⟩

lemma F_C_p3a (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 0) (Fpt φ s 1 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_C_p3b (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 3 - Fpt φ s 4) (Fpt φ s 7 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 4*s + φ ^ 3*s + φ ^ 2*s ^ 2 + φ ^ 2*s - φ*s ^ 2 - s ^ 2) = 0 by linear_combination (-φ ^ 2*s + s ^ 2) * hφ))
  field_simp
  ring

lemma F_C_p5a (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 3) (Fpt φ s 7 - Fpt φ s 3) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-φ ^ 6*s ^ 2 + φ ^ 6*s + φ ^ 4*s ^ 3 + φ ^ 4*s ^ 2 - 2*φ ^ 4*s + φ ^ 3*s ^ 2 - φ ^ 3*s - 2*φ ^ 2*s ^ 3 + 2*φ ^ 2*s ^ 2 - φ*s ^ 3 + φ*s ^ 2) = 0 by linear_combination (-φ ^ 4*s ^ 2 + φ ^ 4*s - φ ^ 3*s ^ 2 + φ ^ 3*s + φ ^ 2*s ^ 3 - φ ^ 2*s ^ 2 + φ*s ^ 3 - φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_C_p5b (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 5 - Fpt φ s 1) (Fpt φ s 3 - Fpt φ s 2) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (2*φ ^ 6*s ^ 2 - 2*φ ^ 6*s - 2*φ ^ 4*s ^ 3 - 2*φ ^ 4*s ^ 2 + 4*φ ^ 4*s - 2*φ ^ 3*s ^ 2 + 2*φ ^ 3*s + 4*φ ^ 2*s ^ 3 - 4*φ ^ 2*s ^ 2 + 2*φ*s ^ 3 - 2*φ*s ^ 2) = 0 by linear_combination (2*φ ^ 4*s ^ 2 - 2*φ ^ 4*s + 2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s - 2*φ ^ 2*s ^ 3 + 2*φ ^ 2*s ^ 2 - 2*φ*s ^ 3 + 2*φ*s ^ 2) * hφ))
  field_simp
  ring

lemma F_C_p8a (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 0) (Fpt φ s 4 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_C_p8b (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 8 - Fpt φ s 1) (Fpt φ s 6 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 6*s + φ ^ 5*s + 2*φ ^ 4*s ^ 2 - 2*φ ^ 3*s ^ 2 + φ ^ 3*s - φ ^ 2*s ^ 3 - φ ^ 2*s ^ 2 + φ ^ 2*s + φ*s ^ 3 - φ*s ^ 2 + s ^ 3 - s ^ 2) = 0 by linear_combination (-φ ^ 4*s + 2*φ ^ 2*s ^ 2 - φ ^ 2*s - s ^ 3 + s ^ 2) * hφ))
  field_simp
  ring

lemma F_C_p9a (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 0) (Fpt φ s 5 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hB)).mp
    (Eq.trans ?_ (show (0) = 0 by linear_combination (0) * hφ))
  field_simp
  ring

lemma F_C_p9b (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 9 - Fpt φ s 1) (Fpt φ s 4 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 1 hB))).mp
    (Eq.trans ?_ (show (-φ ^ 6*s ^ 2 + φ ^ 4*s ^ 3 + 2*φ ^ 4*s ^ 2 + φ ^ 3*s ^ 2 - 2*φ ^ 2*s ^ 3 - φ*s ^ 3) = 0 by linear_combination (-φ ^ 4*s ^ 2 - φ ^ 3*s ^ 2 + φ ^ 2*s ^ 3 + φ*s ^ 3) * hφ))
  field_simp
  ring

lemma F_C_p10a (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 0) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  linear_combination (0) * hφ

lemma F_C_p10b (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    par (Fpt φ s 10 - Fpt φ s 1) (Fpt φ s 2 - Fpt φ s 1) := by
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  refine (mul_eq_zero_iff_right (pow_ne_zero 2 hA)).mp
    (Eq.trans ?_ (show (-φ ^ 7*s + φ ^ 7 + 2*φ ^ 6*s - 2*φ ^ 6 + 2*φ ^ 5*s ^ 2 - 2*φ ^ 5*s - 5*φ ^ 4*s ^ 2 + 4*φ ^ 4*s + φ ^ 4 - φ ^ 3*s ^ 3 + 2*φ ^ 3*s ^ 2 - φ ^ 3*s + 3*φ ^ 2*s ^ 3 - 3*φ ^ 2*s - φ*s ^ 3 + φ*s ^ 2 - 2*s ^ 3 + 2*s ^ 2) = 0 by linear_combination (-φ ^ 5*s + φ ^ 5 + φ ^ 4*s - φ ^ 4 + 2*φ ^ 3*s ^ 2 - 2*φ ^ 3*s - 3*φ ^ 2*s ^ 2 + 3*φ ^ 2*s - φ*s ^ 3 + φ*s ^ 2 + 2*s ^ 3 - 2*s ^ 2) * hφ))
  field_simp
  ring

lemma F_C_np3 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : ¬ par (Fpt φ s 1 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 1) := by
  intro h
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub] at h
  have e : ((((1 - s) / (s - φ ^ 2) : ℝ) - (0)) * ((1) - (-φ * s / (s - φ ^ 2))) - ((-φ * s / (s - φ ^ 2)) - (0)) * ((0) - ((1 - s) / (s - φ ^ 2)))) * (s - φ ^ 2) ^ 2 = (φ ^ 2*s - φ ^ 2 - s ^ 2 + s) := by
    field_simp
    ring
  have hc : ((-1 : ℝ) + (0 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1 * (s - φ ^ 2) ^ 1 * (s + φ) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ h0) (pow_ne_zero _ h1)) (pow_ne_zero _ hA)) (pow_ne_zero _ hB))
  exact hc (by linear_combination (-1 : ℝ) * e + (s - φ ^ 2) ^ 2 * h + (0) * hφ)

lemma F_C_np5 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : ¬ par (Fpt φ s 7 - Fpt φ s 3) (Fpt φ s 3 - Fpt φ s 2) := by
  intro h
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub] at h
  have e : (((0 : ℝ) - (-φ ^ 2 * (1 - s) / (s - φ ^ 2))) * ((φ ^ 3 * s / (s - φ ^ 2)) - ((φ - 2) * s)) - ((1) - (φ ^ 3 * s / (s - φ ^ 2))) * ((-φ ^ 2 * (1 - s) / (s - φ ^ 2)) - ((φ - 2) * (1 - s)))) * (s - φ ^ 2) ^ 2 = (-φ ^ 6*s ^ 2 + φ ^ 6*s + φ ^ 5*s ^ 2 - 2*φ ^ 5*s + φ ^ 5 + φ ^ 4*s ^ 3 + φ ^ 4*s ^ 2 + φ ^ 4*s - 3*φ ^ 4 - φ ^ 3*s ^ 3 + 3*φ ^ 3*s ^ 2 - 2*φ ^ 3*s - 2*φ ^ 2*s ^ 3 - 3*φ ^ 2*s ^ 2 + 5*φ ^ 2*s - φ*s ^ 3 + φ*s ^ 2 + 2*s ^ 3 - 2*s ^ 2) := by
    field_simp
    ring
  have hc : ((1 : ℝ) + (-2 : ℝ) * φ) * (s ^ 0 * (s - 1) ^ 1 * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ h0) (pow_ne_zero _ h1)) (pow_ne_zero _ hA)) (pow_ne_zero _ hB))
  exact hc (by linear_combination (-1 : ℝ) * e + (s - φ ^ 2) ^ 2 * h + (φ ^ 4*s ^ 2 - φ ^ 4*s + φ ^ 3*s - φ ^ 3 - φ ^ 2*s ^ 3 + φ ^ 2*s - φ*s ^ 2 + φ*s + s ^ 3 - s ^ 2) * hφ)

lemma F_C_np8 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : ¬ par (Fpt φ s 4 - Fpt φ s 0) (Fpt φ s 6 - Fpt φ s 1) := by
  intro h
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub] at h
  have e : (((1 : ℝ) - (0)) * ((s) - (-φ * s / (s - φ ^ 2))) - ((0) - (0)) * ((1 - s) - ((1 - s) / (s - φ ^ 2)))) * (s - φ ^ 2) ^ 1 = (-φ ^ 2*s + φ*s + s ^ 2) := by
    field_simp
    ring
  have hc : ((1 : ℝ) + (0 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1 * (s - φ ^ 2) ^ 0 * (s + φ) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ h0) (pow_ne_zero _ h1)) (pow_ne_zero _ hA)) (pow_ne_zero _ hB))
  exact hc (by linear_combination (-1 : ℝ) * e + (s - φ ^ 2) ^ 1 * h + (s) * hφ)

lemma F_C_np9 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : ¬ par (Fpt φ s 5 - Fpt φ s 0) (Fpt φ s 4 - Fpt φ s 1) := by
  intro h
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub] at h
  have e : (((φ * (1 - s) / (s + φ) : ℝ) - (0)) * ((0) - (-φ * s / (s - φ ^ 2))) - ((-s / (s + φ)) - (0)) * ((1) - ((1 - s) / (s - φ ^ 2)))) * (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 = (-φ ^ 2*s ^ 2 + 2*s ^ 2 - s) := by
    field_simp
    ring
  have hc : ((1 : ℝ) + (-1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 0 * (s - φ ^ 2) ^ 0 * (s + φ) ^ 1) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ h0) (pow_ne_zero _ h1)) (pow_ne_zero _ hA)) (pow_ne_zero _ hB))
  exact hc (by linear_combination (-1 : ℝ) * e + (s - φ ^ 2) ^ 1 * (s + φ) ^ 1 * h + (s ^ 2 - s) * hφ)

lemma F_C_np10 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) (hA : s - φ ^ 2 ≠ 0)
    (hB : s + φ ≠ 0) : ¬ par (Fpt φ s 7 - Fpt φ s 0) (Fpt φ s 2 - Fpt φ s 1) := by
  intro h
  simp only [par, Fpt, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub] at h
  have e : (((0 : ℝ) - (0)) * (((φ - 2) * s) - (-φ * s / (s - φ ^ 2))) - ((1) - (0)) * (((φ - 2) * (1 - s)) - ((1 - s) / (s - φ ^ 2)))) * (s - φ ^ 2) ^ 1 = (-φ ^ 3*s + φ ^ 3 + 2*φ ^ 2*s - 2*φ ^ 2 + φ*s ^ 2 - φ*s - 2*s ^ 2 + s + 1) := by
    field_simp
    ring
  have hc : ((-2 : ℝ) + (1 : ℝ) * φ) * (s ^ 1 * (s - 1) ^ 1 * (s - φ ^ 2) ^ 0 * (s + φ) ^ 0) ≠ 0 :=
    mul_ne_zero (phi_lin_ne hφ (by norm_num)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ h0) (pow_ne_zero _ h1)) (pow_ne_zero _ hA)) (pow_ne_zero _ hB))
  exact hc (by linear_combination (-1 : ℝ) * e + (s - φ ^ 2) ^ 1 * h + (φ*s - φ - s + 1) * hφ)

lemma F_C_p1_0 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hU : s * (φ - 2) + 1 ≠ 0) :
    ((1 - s) / (s - φ ^ 2) : ℝ) = 1 - s + (s - 1) / (s * (φ - 2) + 1) * (1 - ((φ - 2) * (1 - s))) := by
  rw [← sub_eq_zero]
  refine (mul_eq_zero_iff_right (mul_ne_zero hA hU)).mp
    (Eq.trans ?_ (show (-φ ^ 3*s + φ ^ 3 + 2*φ ^ 2*s - 2*φ ^ 2 - s + 1) = 0 by linear_combination (-φ*s + φ + s - 1) * hφ))
  field_simp
  ring

lemma F_C_p1_1 (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) (hU : s * (φ - 2) + 1 ≠ 0) :
    (-φ * s / (s - φ ^ 2) : ℝ) = s + (s - 1) / (s * (φ - 2) + 1) * (0 - ((φ - 2) * s)) := by
  rw [← sub_eq_zero]
  refine (mul_eq_zero_iff_right (mul_ne_zero hA hU)).mp
    (Eq.trans ?_ (show (φ ^ 3*s - φ ^ 2*s ^ 2 - φ ^ 2*s + φ*s ^ 2 - φ*s + s ^ 2) = 0 by linear_combination (φ*s - s ^ 2) * hφ))
  field_simp
  ring

lemma F_hU (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (hA : s - φ ^ 2 ≠ 0) : s * (φ - 2) + 1 ≠ 0 := by
  intro h
  exact mul_ne_zero (phi_lin_ne hφ (a := (-2 : ℝ)) (b := (1 : ℝ)) (by norm_num)) hA
    (by linear_combination h - (φ - 1) * hφ)

/-- The closed form is the construction by ruler and parallels (with `τ = φ - 2 = -1/φ ^ 2`, see `tau_eq`):
`p0, p4, p7, p6` are as prescribed, `p2 = τ p6`, `p1 = p6 + u (p4 - p2)` with `u = (s - 1)/(s τ + 1)`, and
`p3, p5, p8, p9, p10` lie on both lines that define them (`p3`: line `p0 p1` and the parallel to `p7 - p1`
through `p4`; `p5`: line `p3 p7` and the parallel to `p3 - p2` through `p1`; `p8`: lines `p0 p4`, `p1 p6`;
`p9`: lines `p0 p5`, `p1 p4`; `p10`: lines `p0 p7`, `p1 p2`), and the two lines are not parallel, so the
intersection point is unique. -/
theorem theoremF_construction (φ s : ℝ) (hφ : φ ^ 2 = φ + 1) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0)
    (hA : s - φ ^ 2 ≠ 0) (hB : s + φ ≠ 0) :
    Fpt φ s 0 = (0, 0) ∧ Fpt φ s 4 = (1, 0) ∧ Fpt φ s 7 = (0, 1) ∧ Fpt φ s 6 = (1 - s, s) ∧
    Fpt φ s 2 = (φ - 2) • Fpt φ s 6 ∧
    Fpt φ s 1 = Fpt φ s 6 + ((s - 1) / (s * (φ - 2) + 1)) • (Fpt φ s 4 - Fpt φ s 2) ∧
    par (Fpt φ s 3 - Fpt φ s 0) (Fpt φ s 1 - Fpt φ s 0) ∧
    par (Fpt φ s 3 - Fpt φ s 4) (Fpt φ s 7 - Fpt φ s 1) ∧
    par (Fpt φ s 5 - Fpt φ s 3) (Fpt φ s 7 - Fpt φ s 3) ∧
    par (Fpt φ s 5 - Fpt φ s 1) (Fpt φ s 3 - Fpt φ s 2) ∧
    par (Fpt φ s 8 - Fpt φ s 0) (Fpt φ s 4 - Fpt φ s 0) ∧
    par (Fpt φ s 8 - Fpt φ s 1) (Fpt φ s 6 - Fpt φ s 1) ∧
    par (Fpt φ s 9 - Fpt φ s 0) (Fpt φ s 5 - Fpt φ s 0) ∧
    par (Fpt φ s 9 - Fpt φ s 1) (Fpt φ s 4 - Fpt φ s 1) ∧
    par (Fpt φ s 10 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 0) ∧
    par (Fpt φ s 10 - Fpt φ s 1) (Fpt φ s 2 - Fpt φ s 1) ∧
    ¬ par (Fpt φ s 1 - Fpt φ s 0) (Fpt φ s 7 - Fpt φ s 1) ∧
    ¬ par (Fpt φ s 7 - Fpt φ s 3) (Fpt φ s 3 - Fpt φ s 2) ∧
    ¬ par (Fpt φ s 4 - Fpt φ s 0) (Fpt φ s 6 - Fpt φ s 1) ∧
    ¬ par (Fpt φ s 5 - Fpt φ s 0) (Fpt φ s 4 - Fpt φ s 1) ∧
    ¬ par (Fpt φ s 7 - Fpt φ s 0) (Fpt φ s 2 - Fpt φ s 1) := by
  have hU := F_hU φ s hφ hA
  exact ⟨rfl, rfl, rfl, rfl,
    by simp only [Fpt, Matrix.cons_val, Prod.smul_mk, smul_eq_mul],
    by
    simp only [Fpt, Matrix.cons_val, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk]
    exact Prod.ext (F_C_p1_0 φ s hφ hA hU) (F_C_p1_1 φ s hφ hA hU),
    F_C_p3a φ s hφ hA hB,
    F_C_p3b φ s hφ hA hB,
    F_C_p5a φ s hφ hA hB,
    F_C_p5b φ s hφ hA hB,
    F_C_p8a φ s hφ hA hB,
    F_C_p8b φ s hφ hA hB,
    F_C_p9a φ s hφ hA hB,
    F_C_p9b φ s hφ hA hB,
    F_C_p10a φ s hφ hA hB,
    F_C_p10b φ s hφ hA hB,
    F_C_np3 φ s hφ h0 h1 hA hB,
    F_C_np5 φ s hφ h0 h1 hA hB,
    F_C_np8 φ s hφ h0 h1 hA hB,
    F_C_np9 φ s hφ h0 h1 hA hB,
    F_C_np10 φ s hφ h0 h1 hA hB⟩

lemma golden_sq : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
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
