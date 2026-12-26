import Mathlib

/-!
# GF41: the ratio-set invariant

`ratioSet X` is the set of numbers `l` with `c - a = l (b - a)` for three pairwise distinct points
`a, b, c` of `X` (so `a, b, c` are collinear). It is unchanged by every invertible affine map of the
plane, it is finite with at most `|X| ^ 3` elements, and `s ∈ ratioSet (F(s))`. Hence each affine
class contains `F(s)` for at most `11 ^ 3 = 1331` values of `s`, and the sets `F(s)` fall into
uncountably many affine classes. Written by hand; the points `Fpt` are copied verbatim from
`TheoremF.lean` (this file compiles on its own with `import Mathlib` only).
-/

namespace GF41

/-- The ratio set `R(X)`. -/
def ratioSet (X : Finset (ℝ × ℝ)) : Set ℝ :=
  {l | ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c - a = l • (b - a)}

/-- `X` and `Y` are affinely equivalent: some invertible affine map of the plane maps `X` onto `Y`. -/
def AffEquiv (X Y : Finset (ℝ × ℝ)) : Prop :=
  ∃ f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), X.image f = Y

lemma affine_sub (f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (p q : ℝ × ℝ) : f p - f q = f.linear (p - q) := by
  have h := f.toAffineMap.linear_apply_vsub p q
  rw [AffineEquiv.linear_toAffineMap] at h
  simpa [vsub_eq_sub] using h.symm

lemma affine_ratio_iff (f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (a b c : ℝ × ℝ) (l : ℝ) :
    f c - f a = l • (f b - f a) ↔ c - a = l • (b - a) := by
  rw [affine_sub, affine_sub, ← map_smul, f.linear.injective.eq_iff]

/-- **Invariance.** An invertible affine map does not change the ratio set. -/
theorem ratioSet_image (f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (X : Finset (ℝ × ℝ)) :
    ratioSet (X.image f) = ratioSet X := by
  ext l
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', hab, hac, hbc, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    exact ⟨a, ha, b, hb, c, hc, fun e => hab (e ▸ rfl), fun e => hac (e ▸ rfl),
      fun e => hbc (e ▸ rfl), (affine_ratio_iff f a b c l).mp h⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h⟩
    exact ⟨f a, Finset.mem_image_of_mem _ ha, f b, Finset.mem_image_of_mem _ hb, f c,
      Finset.mem_image_of_mem _ hc, f.injective.ne hab, f.injective.ne hac, f.injective.ne hbc,
      (affine_ratio_iff f a b c l).mpr h⟩

theorem ratioSet_affEquiv {X Y : Finset (ℝ × ℝ)} (h : AffEquiv X Y) : ratioSet X = ratioSet Y := by
  obtain ⟨f, rfl⟩ := h
  exact (ratioSet_image f X).symm

/-- The ratio read off from an ordered triple. -/
noncomputable def ratioOf (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if (t.2.1 - t.1).1 ≠ 0 then (t.2.2 - t.1).1 / (t.2.1 - t.1).1
  else (t.2.2 - t.1).2 / (t.2.1 - t.1).2

lemma ratioSet_subset (X : Finset (ℝ × ℝ)) :
    ratioSet X ⊆ ((X ×ˢ X ×ˢ X).image ratioOf : Set ℝ) := by
  rintro l ⟨a, ha, b, hb, c, hc, hab, -, -, h⟩
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b, c), by simp [ha, hb, hc], ?_⟩)
  have h1 : (c - a).1 = l * (b - a).1 := by rw [h]; rfl
  have h2 : (c - a).2 = l * (b - a).2 := by rw [h]; rfl
  unfold ratioOf
  split_ifs with hx
  · simp only at hx ⊢; rw [h1]; field_simp
  · have hy : (b - a).2 ≠ 0 := by
      intro hy; apply hab
      have hx' : (b - a).1 = 0 := not_not.mp hx
      exact (sub_eq_zero.mp (Prod.ext hx' hy)).symm
    simp only at hy ⊢; rw [h2]; field_simp

/-- **Finiteness.** `R(X)` is finite with at most `|X| ^ 3` elements. -/
theorem ratioSet_finite (X : Finset (ℝ × ℝ)) :
    (ratioSet X).Finite ∧ (ratioSet X).ncard ≤ X.card ^ 3 := by
  have hs := ratioSet_subset X
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  calc (ratioSet X).ncard ≤ (((X ×ˢ X ×ˢ X).image ratioOf : Finset ℝ) : Set ℝ).ncard :=
        Set.ncard_le_ncard hs (Finset.finite_toSet _)
    _ = ((X ×ˢ X ×ˢ X).image ratioOf).card := Set.ncard_coe_finset _
    _ ≤ (X ×ˢ X ×ˢ X).card := Finset.card_image_le
    _ = X.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring

/-! ## Application to the family `F(s)` -/

/-- The points `p0, ..., p10` of `F(s)` (copied verbatim from `TheoremF.lean`). -/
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

/-- The set `F(s)`. -/
noncomputable def Fset (φ s : ℝ) : Finset (ℝ × ℝ) := Finset.univ.image (Fpt φ s)

/-- `s ∈ R(F(s))`, witnessed by `p6 - p4 = s (p7 - p4)` (needs only `s ≠ 0, 1`). -/
lemma mem_ratioSet_F (φ s : ℝ) (h0 : s ≠ 0) (h1 : s ≠ 1) : s ∈ ratioSet (Fset φ s) := by
  refine ⟨Fpt φ s 4, Finset.mem_image_of_mem _ (Finset.mem_univ _), Fpt φ s 7,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), Fpt φ s 6,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_, ?_, ?_⟩
  · simp [Fpt]
  · intro h; have h' := congrArg Prod.snd h
    simp only [Fpt, Matrix.cons_val] at h'; exact h0 (by linarith)
  · intro h; have h' := congrArg Prod.snd h
    simp only [Fpt, Matrix.cons_val] at h'; exact h1 (by linarith)
  · simp only [Fpt, Matrix.cons_val, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul]
    ext <;> simp

lemma card_Fset_le (φ s : ℝ) : (Fset φ s).card ≤ 11 := by
  unfold Fset
  exact (Finset.card_image_le).trans (by simp)

/-- **Theorem B(c), finite part.** For any `t`, the parameters `s ∉ {0, 1}` with `F(s)` affinely
equivalent to `F(t)` all lie in `R(F(t))`, a finite set of at most `1331` numbers. -/
theorem class_params_finite (φ t : ℝ) :
    {s | s ≠ 0 ∧ s ≠ 1 ∧ AffEquiv (Fset φ s) (Fset φ t)} ⊆ ratioSet (Fset φ t) ∧
      (ratioSet (Fset φ t)).Finite ∧ (ratioSet (Fset φ t)).ncard ≤ 1331 := by
  refine ⟨?_, (ratioSet_finite _).1, ?_⟩
  · rintro s ⟨h0, h1, he⟩
    rw [← ratioSet_affEquiv he]
    exact mem_ratioSet_F φ s h0 h1
  · calc (ratioSet (Fset φ t)).ncard ≤ (Fset φ t).card ^ 3 := (ratioSet_finite _).2
      _ ≤ 11 ^ 3 := Nat.pow_le_pow_left (card_Fset_le φ t) 3
      _ = 1331 := by norm_num

/-- **Theorem B(c), uncountability.** For every countable set `T` of parameters there is an admissible
`s` (outside `{0, 1, φ ^ 2, -φ}`) such that `F(s)` is affinely equivalent to no `F(t)`, `t ∈ T`.
So the sets `F(s)` (examples by `theoremF`) fall into uncountably many affine classes. -/
theorem uncountably_many_classes (φ : ℝ) (T : Set ℝ) (hT : T.Countable) :
    ∃ s, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ φ ^ 2 ∧ s ≠ -φ ∧ ∀ t ∈ T, ¬ AffEquiv (Fset φ s) (Fset φ t) := by
  by_contra hcon
  push Not at hcon
  have hU : (⋃ t ∈ T, ratioSet (Fset φ t)).Countable :=
    hT.biUnion fun t _ => ((ratioSet_finite _).1).countable
  have hcov : (Set.univ : Set ℝ) ⊆ (⋃ t ∈ T, ratioSet (Fset φ t)) ∪ {0, 1, φ ^ 2, -φ} := by
    intro s _
    by_cases h0 : s = 0
    · simp [h0]
    by_cases h1 : s = 1
    · simp [h1]
    by_cases h2 : s = φ ^ 2
    · simp [h2]
    by_cases h3 : s = -φ
    · simp [h3]
    obtain ⟨t, ht, he⟩ := hcon s h0 h1 h2 h3
    left
    exact Set.mem_biUnion ht ((class_params_finite φ t).1 ⟨h0, h1, he⟩)
  exact Cardinal.not_countable_real
    ((hU.union (Set.toFinite _).countable).mono hcov)

end GF41

#print axioms GF41.ratioSet_image
#print axioms GF41.ratioSet_finite
#print axioms GF41.class_params_finite
#print axioms GF41.uncountably_many_classes
