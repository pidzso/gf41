import Mathlib

/-!
# GF41: structural statements

Written by hand. `par` and `HasProperty` are copied verbatim from the other files of this folder
(this file compiles on its own with `import Mathlib` only).

* `propC_card_le`, `dirs_card_le`, `propC_total`: Proposition C (Theorem F(c) of the paper, in the form of its proof).
* `collinear_scaled_iff`: Lemma 2.2 (Lemma 4.2 of the paper; the shape `{O} + Q + λ Q`), for arbitrary
  nonzero real scalars.
* `hasProperty_insert_iff`: Lemma 3 (Lemma 2.4 of the paper; adding one point).
-/

namespace GF41

/-- `u` and `v` are parallel. -/
def par (u v : ℝ × ℝ) : Prop := u.1 * v.2 - u.2 * v.1 = 0

noncomputable instance (u v : ℝ × ℝ) : Decidable (par u v) := by unfold par; infer_instance

/-- The parallel-triples property of a finite planar set. -/
def HasProperty (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ par (b - a) (c - a)) ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ par (b - a) (y - x) ∧ par (c - a) (y - x)

/-! ## Elementary facts about `par` -/

lemma par_symm {u v : ℝ × ℝ} (h : par u v) : par v u := by
  unfold par at *; linarith

lemma par_self (u : ℝ × ℝ) : par u u := by unfold par; ring

lemma par_zero (u : ℝ × ℝ) : par u 0 := by unfold par; simp

lemma par_sub {w u v : ℝ × ℝ} (hu : par w u) (hv : par w v) : par w (u - v) := by
  unfold par at *; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination hu - hv

lemma par_add {w u v : ℝ × ℝ} (hu : par w u) (hv : par w v) : par w (u + v) := by
  unfold par at *; simp only [Prod.fst_add, Prod.snd_add]; linear_combination hu + hv

lemma par_neg {w u : ℝ × ℝ} (hu : par w u) : par w (-u) := by
  unfold par at *; simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination -hu

lemma par_trans {u v x : ℝ × ℝ} (hv : v ≠ 0) (h1 : par u v) (h2 : par v x) : par u x := by
  unfold par at *
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    refine (mul_eq_zero_iff_left h').mp ?_
    linear_combination x.2 * h1 + u.2 * h2
  · refine (mul_eq_zero_iff_left h).mp ?_
    linear_combination x.1 * h1 + u.1 * h2

/-! ## Directions -/

/-- The normalised direction of a vector: `(0, 1)` for vertical vectors, else `(1, slope)`. -/
noncomputable def dirOf (u : ℝ × ℝ) : ℝ × ℝ := if u.1 = 0 then (0, 1) else (1, u.2 / u.1)

/-- The set `D(B)` of directions determined by the points of `B`. -/
noncomputable def dirs (B : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  B.offDiag.image (fun p => dirOf (p.2 - p.1))

lemma dirOf_eq_iff {u w : ℝ × ℝ} (hu : u ≠ 0) (hw : w ≠ 0) : dirOf u = dirOf w ↔ par u w := by
  unfold dirOf par
  by_cases hu1 : u.1 = 0 <;> by_cases hw1 : w.1 = 0
  · simp [hu1, hw1]
  · have hu2 : u.2 ≠ 0 := fun h => hu (Prod.ext hu1 h)
    simp only [hu1, hw1, ↓reduceIte, Prod.mk.injEq, zero_ne_one, false_and, false_iff]
    intro h; apply hu2; simpa [hw1] using h
  · have hw2 : w.2 ≠ 0 := fun h => hw (Prod.ext hw1 h)
    simp only [hu1, hw1, ↓reduceIte, Prod.mk.injEq, one_ne_zero, false_and, false_iff]
    intro h; apply hw2; simpa [hu1] using h
  · simp only [hu1, hw1, ↓reduceIte, Prod.mk.injEq, true_and]
    rw [div_eq_div_iff hu1 hw1]
    constructor <;> intro h <;> linarith

lemma dirOf_neg (u : ℝ × ℝ) : dirOf (-u) = dirOf u := by
  unfold dirOf
  simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, neg_div_neg_eq]

/-- `|D(B)| ≤ b (b - 1) / 2`. -/
theorem dirs_card_le (B : Finset (ℝ × ℝ)) : (dirs B).card ≤ B.card.choose 2 := by
  let g : Sym2 (ℝ × ℝ) → ℝ × ℝ := Sym2.lift ⟨fun p q => dirOf (q - p), fun p q => by
    show dirOf (q - p) = dirOf (p - q)
    rw [← dirOf_neg (p - q), neg_sub]⟩
  have hsub : dirs B ⊆ (B.offDiag.image Sym2.mk.uncurry).image g := by
    intro d hd
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨Sym2.mk.uncurry (p1, p2), Finset.mem_image_of_mem _ hp, by simp [g]⟩
  calc (dirs B).card ≤ ((B.offDiag.image Sym2.mk.uncurry).image g).card := Finset.card_le_card hsub
    _ ≤ (B.offDiag.image Sym2.mk.uncurry).card := Finset.card_image_le
    _ = B.card.choose 2 := Sym2.card_image_offDiag B

/-! ## Proposition C -/

/-- **Proposition C.** Let `P` have the property and let `L` be the line through `p0` with direction
`v ≠ 0`. Then the number of points of `P` on `L` is at most the number of directions determined
by the points of `P` off `L`. -/
theorem propC_card_le (P : Finset (ℝ × ℝ)) (hP : HasProperty P) (p0 v : ℝ × ℝ) (hv : v ≠ 0) :
    (P.filter (fun x => par v (x - p0))).card ≤
      (dirs (P.filter (fun x => ¬ par v (x - p0)))).card := by
  obtain ⟨⟨a0, ha0, b0, hb0, c0, hc0, hnc⟩, hall⟩ := hP
  set B := P.filter (fun x => ¬ par v (x - p0)) with hB
  -- two distinct points of `L` span a vector parallel to `v`
  have onL_sub : ∀ p q : ℝ × ℝ, par v (p - p0) → par v (q - p0) → par v (q - p) := by
    intro p q hp hq; have := par_sub hq hp; simpa using this
  -- some point `y` of `P` is off `L`
  obtain ⟨y, hyP, hyL⟩ : ∃ y ∈ P, ¬ par v (y - p0) := by
    by_contra hcon
    push Not at hcon
    exact hnc (par_trans hv (par_symm (onL_sub _ _ (hcon a0 ha0) (hcon b0 hb0)))
      (onL_sub _ _ (hcon a0 ha0) (hcon c0 hc0)))
  have off : ∀ x : ℝ × ℝ, par v (x - p0) → par v (y - x) → False := by
    intro x hx h; apply hyL; have := par_add h hx; simpa using this
  have hyx : ∀ x : ℝ × ℝ, par v (x - p0) → y - x ≠ 0 := by
    intro x hx h; apply hyL; rw [sub_eq_zero.mp h]; exact hx
  refine Finset.card_le_card_of_injOn (fun x => dirOf (y - x)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨hxP, hxL⟩ := hx
    have hxy : x ≠ y := fun h => hyL (h ▸ hxL)
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h1, h2⟩ := hall x hxP y hyP hxy
    -- two distinct points of `L` cannot span a vector parallel to `y - x`
    have key : ∀ p q : ℝ × ℝ, p ≠ q → par v (p - p0) → par v (q - p0) → par (q - p) (y - x) →
        False := by
      intro p q hpq hp hq hk
      exact off x hxL (par_trans (sub_ne_zero.mpr hpq.symm) (onL_sub p q hp hq) hk)
    -- so two of `a, b, c` are off `L`; their difference gives the direction of `y - x`
    have hcb : par (c - b) (y - x) := by
      have := par_sub (par_symm h2) (par_symm h1); exact par_symm (by simpa using this)
    obtain ⟨u, hu, w, hw, huw, hk⟩ : ∃ u ∈ B, ∃ w ∈ B, u ≠ w ∧ par (w - u) (y - x) := by
      have mB : ∀ z ∈ P, ¬ par v (z - p0) → z ∈ B := fun z hz h => Finset.mem_filter.mpr ⟨hz, h⟩
      by_cases haL : par v (a - p0)
      · have hbL : ¬ par v (b - p0) := fun hbL => key a b hab haL hbL h1
        have hcL : ¬ par v (c - p0) := fun hcL => key a c hac haL hcL h2
        exact ⟨b, mB b hb hbL, c, mB c hc hcL, hbc, hcb⟩
      · by_cases hbL : par v (b - p0)
        · have hcL : ¬ par v (c - p0) := fun hcL => key b c hbc hbL hcL hcb
          exact ⟨a, mB a ha haL, c, mB c hc hcL, hac, h2⟩
        · exact ⟨a, mB a ha haL, b, mB b hb hbL, hab, h1⟩
    refine Finset.mem_image.mpr ⟨(u, w), Finset.mem_offDiag.mpr ⟨hu, hw, huw⟩, ?_⟩
    exact (dirOf_eq_iff (sub_ne_zero.mpr huw.symm) (hyx x hxL)).mpr hk
  · intro x hx x' hx' hd
    rw [Finset.mem_coe, Finset.mem_filter] at hx hx'
    by_contra hne
    have hpar : par (y - x) (y - x') := (dirOf_eq_iff (hyx x hx.2) (hyx x' hx'.2)).mp hd
    have h1 : par (y - x) (x' - x) := by
      have := par_sub (par_self (y - x)) hpar; simpa using this
    exact off x hx.2 (par_trans (sub_ne_zero.mpr (Ne.symm hne)) (onL_sub x x' hx.2 hx'.2)
      (par_symm h1))

/-- **Proposition C, total count.** With `b` the number of points of `P` off a line `L`,
`|P| ≤ b + b (b - 1) / 2`. -/
theorem propC_total (P : Finset (ℝ × ℝ)) (hP : HasProperty P) (p0 v : ℝ × ℝ) (hv : v ≠ 0) :
    (P.filter (fun x => par v (x - p0))).card ≤
        (P.filter (fun x => ¬ par v (x - p0))).card.choose 2 ∧
      P.card ≤ (P.filter (fun x => ¬ par v (x - p0))).card +
        (P.filter (fun x => ¬ par v (x - p0))).card.choose 2 := by
  have h1 := (propC_card_le P hP p0 v hv).trans (dirs_card_le _)
  refine ⟨h1, ?_⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := P) (p := fun x => par v (x - p0))
  omega

/-! ## Lemma 2.2: collinearity in the shape `{O} + Q + λ Q` -/

/-- The 2x2 determinant `det(u, v)`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- For vectors `q_i, q_j, q_k` and nonzero scalars `s_i, s_j, s_k`, the points `s_i q_i`, `s_j q_j`,
`s_k q_k` are collinear iff `t_k D_ij + t_i D_jk + t_j D_ki = 0`, with `t = 1/s`, `D_ij = det(q_i, q_j)`. -/
theorem collinear_scaled_iff (qi qj qk : ℝ × ℝ) (si sj sk : ℝ) (hi : si ≠ 0) (hj : sj ≠ 0)
    (hk : sk ≠ 0) :
    par (sj • qj - si • qi) (sk • qk - si • qi) ↔
      (1 / sk) * det2 qi qj + (1 / si) * det2 qj qk + (1 / sj) * det2 qk qi = 0 := by
  have key : (sj • qj - si • qi).1 * (sk • qk - si • qi).2 - (sj • qj - si • qi).2 * (sk • qk - si • qi).1
      = si * sj * sk * ((1 / sk) * det2 qi qj + (1 / si) * det2 qj qk + (1 / sj) * det2 qk qi) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  unfold par
  rw [key]
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hi hj) hk)
  · intro h; rw [h, mul_zero]

/-! ## Lemma 3: adding one point -/

/-- `d` is a direction of `X`: parallel to `b - a` for two distinct points `a, b` of `X`. -/
def IsDir (X : Finset (ℝ × ℝ)) (d : ℝ × ℝ) : Prop := ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ par (b - a) d

/-- **One-point lemma.** If `X` has the property and `x ∉ X`, then `X ∪ {x}` has the property iff
for every `p ∈ X` the direction of `x - p` is a direction of `X`. -/
theorem hasProperty_insert_iff (X : Finset (ℝ × ℝ)) (hX : HasProperty X) (x : ℝ × ℝ) (hx : x ∉ X) :
    HasProperty (insert x X) ↔ ∀ p ∈ X, IsDir X (x - p) := by
  obtain ⟨hnc, hall⟩ := hX
  constructor
  · rintro ⟨-, hall'⟩ p hp
    have hpx : p ≠ x := fun h => hx (h ▸ hp)
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h1, h2⟩ :=
      hall' p (Finset.mem_insert_of_mem hp) x (Finset.mem_insert_self x X) hpx
    have hcb : par (c - b) (x - p) := by
      have := par_sub (par_symm h2) (par_symm h1); exact par_symm (by simpa using this)
    rw [Finset.mem_insert] at ha hb hc
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      rcases hc with rfl | hc
      · exact absurd rfl hac
      exact ⟨b, hb, c, hc, hbc, hcb⟩
    · rcases hb with rfl | hb
      · rcases hc with rfl | hc
        · exact absurd rfl hbc
        exact ⟨a, ha, c, hc, hac, h2⟩
      · exact ⟨a, ha, b, hb, hab, h1⟩
  · intro hdir
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha, b, hb, c, hc, h⟩ := hnc
      exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, c,
        Finset.mem_insert_of_mem hc, h⟩
    -- a pair `(p, x)` or `(x, p)`: lift a pair of `X` parallel to `x - p`
    have lift : ∀ p ∈ X, ∀ w : ℝ × ℝ, (par (x - p) w) → (∃ a ∈ insert x X, ∃ b ∈ insert x X,
        ∃ c ∈ insert x X, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ par (b - a) w ∧ par (c - a) w) := by
      intro p hp w hw
      obtain ⟨a, ha, b, hb, hab, hd⟩ := hdir p hp
      obtain ⟨a', ha', b', hb', c', hc', h1, h2, h3, k1, k2⟩ := hall a ha b hb hab
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hdw : par (b - a) w := by
        by_cases hxp : x - p = 0
        · exact absurd (sub_eq_zero.mp hxp) (fun h => hx (h ▸ hp))
        · exact par_trans hxp hd hw
      exact ⟨a', Finset.mem_insert_of_mem ha', b', Finset.mem_insert_of_mem hb', c',
        Finset.mem_insert_of_mem hc', h1, h2, h3, par_trans hba k1 hdw, par_trans hba k2 hdw⟩
    intro y hy z hz hyz
    rw [Finset.mem_insert] at hy hz
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact absurd (hy.trans hz.symm) hyz
    · rw [hy]
      exact lift z hz (z - x) (by have := par_neg (par_self (x - z)); simpa using this)
    · rw [hz]
      exact lift y hy (x - y) (par_self _)
    · obtain ⟨a, ha, b, hb, c, hc, h⟩ := hall y hy z hz hyz
      exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, c,
        Finset.mem_insert_of_mem hc, h⟩

end GF41

#print axioms GF41.propC_card_le
#print axioms GF41.dirs_card_le
#print axioms GF41.propC_total
#print axioms GF41.collinear_scaled_iff
#print axioms GF41.hasProperty_insert_iff
