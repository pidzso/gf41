import Mathlib

/-!
# GF41: no set of at most 4 points has the property

Written by hand. The definitions `par` and `HasProperty` are copied verbatim from the other files
of this folder (this file compiles on its own with `import Mathlib` only).

Proof. Take a pair `x ≠ y`; its witness line `L` holds three points `a, b, c`. Not all points are on
`L`, so some `d` is off `L`, and `P = {a, b, c, d}`. The pair `a, d` needs a three-point line
parallel to `ad`; any three of the four points include two distinct points of `L` whose difference
is parallel to `ad`, so `ad` is parallel to `L`, i.e. `d ∈ L`, a contradiction.
-/

namespace GF41

/-- `u` and `v` are parallel. -/
def par (u v : ℝ × ℝ) : Prop := u.1 * v.2 - u.2 * v.1 = 0

/-- The parallel-triples property of a finite planar set. -/
def HasProperty (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ par (b - a) (c - a)) ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ par (b - a) (y - x) ∧ par (c - a) (y - x)

lemma par_symm {u v : ℝ × ℝ} (h : par u v) : par v u := by
  unfold par at *; linarith

lemma par_self (u : ℝ × ℝ) : par u u := by unfold par; ring

lemma par_zero (u : ℝ × ℝ) : par u 0 := by unfold par; simp

lemma par_sub {w u v : ℝ × ℝ} (hu : par w u) (hv : par w v) : par w (u - v) := by
  unfold par at *; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination hu - hv

lemma par_trans {u v x : ℝ × ℝ} (hv : v ≠ 0) (h1 : par u v) (h2 : par v x) : par u x := by
  unfold par at *
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    refine (mul_eq_zero_iff_left h').mp ?_
    linear_combination x.2 * h1 + u.2 * h2
  · refine (mul_eq_zero_iff_left h).mp ?_
    linear_combination x.1 * h1 + u.1 * h2

/-- **Small sets.** No set of at most 4 points has the property. -/
theorem not_hasProperty_of_card_le_four (P : Finset (ℝ × ℝ)) (hP : P.card ≤ 4) :
    ¬ HasProperty P := by
  rintro ⟨⟨a0, ha0, b0, hb0, c0, hc0, hnc⟩, hall⟩
  have hab0 : a0 ≠ b0 := by
    rintro rfl; apply hnc; rw [sub_self]; exact par_symm (par_zero _)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h1, h2⟩ := hall a0 ha0 b0 hb0 hab0
  have he : b0 - a0 ≠ 0 := sub_ne_zero.mpr hab0.symm
  set w := b - a with hw
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hab.symm
  -- `onL p`: `p` is on the line `L` through `a` with direction `w`
  have hLb : par w (b - a) := par_self w
  have hLa : par w (a - a) := by rw [sub_self]; exact par_zero w
  have hLc : par w (c - a) := par_trans he h1 (par_symm h2)
  -- some point of `P` is off `L`
  obtain ⟨d, hd, hdL⟩ : ∃ d ∈ P, ¬ par w (d - a) := by
    by_contra hcon
    push Not at hcon
    apply hnc
    have hb' : par w (b0 - a0) := by
      have := par_sub (hcon b0 hb0) (hcon a0 ha0); simpa using this
    have hc' : par w (c0 - a0) := by
      have := par_sub (hcon c0 hc0) (hcon a0 ha0); simpa using this
    exact par_trans hw0 (par_symm hb') hc'
  have hda : d ≠ a := by rintro rfl; exact hdL hLa
  have hdb : d ≠ b := by rintro rfl; exact hdL hLb
  have hdc : d ≠ c := by rintro rfl; exact hdL hLc
  -- `P = {a, b, c, d}`
  have hsub : ({a, b, c, d} : Finset (ℝ × ℝ)) ⊆ P := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset (ℝ × ℝ)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hdc.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hdb.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac, hda.symm⟩
  have hPeq : ({a, b, c, d} : Finset (ℝ × ℝ)) = P :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hP)
  have hmem : ∀ x ∈ P, x = d ∨ par w (x - a) := by
    intro x hx; rw [← hPeq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr hLa
    · exact Or.inr hLb
    · exact Or.inr hLc
    · exact Or.inl rfl
  -- the pair `a, d`
  obtain ⟨a', ha', b', hb', c', hc', hab', hac', hbc', k1, k2⟩ := hall a ha d hd hda.symm
  -- two distinct points `p, q` of `L` with `q - p` parallel to `d - a`
  have key : ∀ p q : ℝ × ℝ, p ≠ q → par w (p - a) → par w (q - a) → par (q - p) (d - a) → False := by
    intro p q hpq hp hq hk
    have hqp : par w (q - p) := by have := par_sub hq hp; simpa using this
    exact hdL (par_trans (sub_ne_zero.mpr hpq.symm) hqp hk)
  rcases hmem a' ha' with rfl | hLa'
  · rcases hmem b' hb' with rfl | hLb'
    · exact hab' rfl
    rcases hmem c' hc' with rfl | hLc'
    · exact hac' rfl
    refine key b' c' hbc' hLb' hLc' ?_
    have := par_sub (par_symm k2) (par_symm k1)
    exact par_symm (by simpa using this)
  · rcases hmem b' hb' with rfl | hLb'
    · rcases hmem c' hc' with rfl | hLc'
      · exact hbc' rfl
      exact key a' c' hac' hLa' hLc' k2
    · exact key a' b' hab' hLa' hLb' k1

end GF41

#print axioms GF41.not_hasProperty_of_card_le_four
