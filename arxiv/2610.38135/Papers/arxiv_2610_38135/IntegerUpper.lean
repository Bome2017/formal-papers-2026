module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Giannitsi and José Madrid,
   "Exponential decay of threshold correlations for symmetric periodic functions",
   arXiv:2610.38135 (v1), https://arxiv.org/abs/2610.38135. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_38135.CyclicCover
public import Papers.arxiv_2610_38135.NonIntegerUpper

/-!
# Integer Reciprocal Upper Bound and Maximal Iterative Isolating Sequence

This module formalizes the reciprocal-integer upper bound (`\label{prop:upper-integer}`) from
Section 4 (`\label{sec:upper}`) together with the maximal iterative isolating sequence and exact
step-loss product identity used in Section 6 (`\label{prop:loss}`) of Christina Giannitsi and José
Madrid, *"Exponential decay of threshold correlations for symmetric periodic functions"*
(`arXiv:2610.38135v1`):

1. **Iterative cyclic-covering isolating step**: starting from an `α`-isolating set `B` with
   `N = max B` and `d ≥ 1` satisfying `q_{d - 1} ≤ N`, the block `D_d ∪ q_d B` is disjoint, has
   cardinality `|B| + d` and maximum `q_d N`, and is again `α`-isolating
   (`Papers.arxiv_2610_38135.isIsolating_cyclicMultipliers_union_image_mul`), with scaled
   probability identity
   `ℓ ^ (|B| + d) * P_α(D_d ∪ q_d B) = (ℓ ^ |B| * P_α(B)) * ((ℓ - 1) / (ℓ - 2 + ℓ^{-d}))`
   (`Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_step`).
2. **Maximal iterative isolating sequence and step-loss product**: starting from `B_0 = {1, 2, 3}`,
   selecting `d_j` maximally subject to `q_{d_j - 1} ≤ N_j`
   (`Papers.arxiv_2610_38135.maxCoveringDimNat`, `Papers.arxiv_2610_38135.intMaxStep`,
   `Papers.arxiv_2610_38135.intMaxSeq`) yields `N_{j + 1} > N_j^2`, `3 ^ (2 ^ j) ≤ N_j < ℓ ^ |B_j|`,
   `2 L_j < L_{j + 1} < 2 L_j + 1` for `L_j = log_ℓ N_j < d_j`, and the exact finite-product
   identity
   `ρ_α ^ (-|B_j|) * P_α(B_j) = (2 ℓ^2 / 3) * ((ℓ - 1) / (ℓ - 2))^j *`
   `∏_{i < j} (1 + ℓ^{-d_i} / (ℓ - 2))⁻¹`
   (`Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq`).
3. **Reciprocal-integer polynomial-times-exponential upper bound**: interpolating between
   `|B_j| ≤ n < |B_{j + 1}|` via an intermediate step `D_{n - |B_j|} ∪ q_{n - |B_j|} B_j`
   (`Papers.arxiv_2610_38135.exists_isIsolating_card_eq`) yields `C_α > 0` such that
   `F_α(n) ≤ C_α n ^ (log_2 ((1 - ρ_α) / (1 - 2 ρ_α))) ρ_α^n` for every `n ≥ 1`
   (`Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_eq_natCast`,
   `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_mem_natCast`,
   `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_eq_apply_one_div`).

## Main declarations

* `Papers.arxiv_2610_38135.disjoint_cyclicMultipliersNat_image_mul`,
  `Papers.arxiv_2610_38135.card_cyclicMultipliersNat_union_image_mul`,
  `Papers.arxiv_2610_38135.sup_cyclicMultipliersNat_union_image_mul`
* `Papers.arxiv_2610_38135.isIsolating_cyclicMultipliers_union_image_mul`,
  `Papers.arxiv_2610_38135.thresholdProb_cyclicMultipliers_union_image_mul`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_step`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_step_lt`
* `Papers.arxiv_2610_38135.maxCoveringDimNat`, `Papers.arxiv_2610_38135.intMaxSeqNat`,
  `Papers.arxiv_2610_38135.intMaxStepNat`, `Papers.arxiv_2610_38135.intMaxSeq`,
  `Papers.arxiv_2610_38135.intMaxStep`
* `Papers.arxiv_2610_38135.isIsolating_intMaxSeq`,
  `Papers.arxiv_2610_38135.three_pow_two_pow_le_sup_intMaxSeq`,
  `Papers.arxiv_2610_38135.sup_intMaxSeq_lt_pow_card`,
  `Papers.arxiv_2610_38135.sup_intMaxSeq_lt_pow_intMaxStep`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq_le`
* `Papers.arxiv_2610_38135.exists_isIsolating_card_eq`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_eq_natCast`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_mem_natCast`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_eq_apply_one_div`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_cosineWave_zero_le`

## Source correspondence

* Section 4, `\label{prop:upper-integer}` (iterative step and maximal sequence) and Section 1.1,
  `\label{thm:main}`, part `\label{pt:main-integer}`:
  `Papers.arxiv_2610_38135.isIsolating_cyclicMultipliers_union_image_mul`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_step`,
  `Papers.arxiv_2610_38135.intMaxSeq`, `Papers.arxiv_2610_38135.intMaxStep`,
  `Papers.arxiv_2610_38135.isIsolating_intMaxSeq`,
  `Papers.arxiv_2610_38135.exists_isIsolating_card_eq`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_eq_natCast`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_mem_natCast`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_eq_apply_one_div`.
* Section 1.1, cosine sign-correlation specialization (`α = 0`, `ρ_0 = 1 / 4`):
  `Papers.arxiv_2610_38135.exists_minThresholdProb_cosineWave_zero_le`.
* Section 6, `\label{prop:loss}` setup (`L_j` bounds, `d_j > L_j`, logarithmic relation, and exact
  step-loss product):
  `Papers.arxiv_2610_38135.two_pow_mul_logb_le_logb_sup_intMaxSeq`,
  `Papers.arxiv_2610_38135.logb_sup_intMaxSeq_lt_card`,
  `Papers.arxiv_2610_38135.logb_sup_intMaxSeq_lt_intMaxStep`,
  `Papers.arxiv_2610_38135.two_mul_logb_sup_intMaxSeq_lt_succ`,
  `Papers.arxiv_2610_38135.logb_sup_intMaxSeq_succ_lt`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq`,
  `Papers.arxiv_2610_38135.logb_thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq`.
-/

public noncomputable section

open Set

namespace Papers.arxiv_2610_38135

/-! ### Private arithmetic, logarithm, and torus-norm helpers -/

private lemma exists_coe_eq_and_abs_eq_norm (x : UnitAddCircle) :
    ∃ s : ℝ, (s : UnitAddCircle) = x ∧ |s| = ‖x‖ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨u - round u, by simp, UnitAddCircle.norm_eq.symm⟩

private lemma norm_coe_le_abs (r : ℝ) : ‖(r : UnitAddCircle)‖ ≤ |r| :=
  QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs r)

private lemma coe_intCast_unitAddCircle (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨m, by simp⟩

private lemma div_sub_two_add_inv_eq {ℓ : ℝ} (hℓ : 2 < ℓ) {x : ℝ} (hx : 0 < x) :
    (ℓ - 1) / (ℓ - 2 + x⁻¹) = ((ℓ - 1) / (ℓ - 2)) * (1 + x⁻¹ / (ℓ - 2))⁻¹ := by
  have hℓ2 : ℓ - 2 ≠ 0 := by linarith
  have hden1 : ℓ - 2 + x⁻¹ ≠ 0 := by positivity
  have hden2 : 1 + x⁻¹ / (ℓ - 2) ≠ 0 := by positivity
  field_simp [hℓ2, hden1, hden2]

private lemma inv_one_add_div_lt_one {ℓ x : ℝ} (hℓ : 2 < ℓ) (hx : 0 < x) :
    (1 + x⁻¹ / (ℓ - 2))⁻¹ < 1 := by
  have hpos : 0 < x⁻¹ / (ℓ - 2) := div_pos (inv_pos.mpr hx) (by linarith)
  exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma inv_one_add_div_pos {ℓ x : ℝ} (hℓ : 2 < ℓ) (hx : 0 < x) :
    0 < (1 + x⁻¹ / (ℓ - 2))⁻¹ := by
  have hℓ2 : 0 < ℓ - 2 := by linarith
  positivity

private lemma logb_lt_of_nat_pow_lt {a b : ℕ} (ha : 1 < a) {m n : ℕ} (hmn : a ^ m < b ^ n) :
    (m : ℝ) < Real.logb (a : ℝ) (b : ℝ) * (n : ℝ) := by
  have ha_real : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hreal : (a : ℝ) ^ m < (b : ℝ) ^ n := by exact_mod_cast hmn
  have hb_pos : 0 < (b : ℝ) := by
    by_contra! hb0
    have hb_eq : (b : ℝ) = 0 := le_antisymm hb0 (Nat.cast_nonneg b)
    rw [hb_eq] at hreal
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num at hreal
      have h1 : (1 : ℝ) ≤ (a : ℝ) ^ m := one_le_pow₀ ha_real.le
      linarith
    · rw [zero_pow hn0] at hreal
      have : (0 : ℝ) < (a : ℝ) ^ m := pow_pos ha_pos m
      linarith
  have hlog : Real.log ((a : ℝ) ^ m) < Real.log ((b : ℝ) ^ n) :=
    Real.log_lt_log (pow_pos ha_pos m) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog_a : 0 < Real.log (a : ℝ) := Real.log_pos ha_real
  rw [Real.logb, div_mul_eq_mul_div, lt_div_iff₀ hlog_a]
  linarith

/-- Simplification `(1 - ρ_α) / (1 - 2 ρ_α) = (ℓ - 1) / (ℓ - 2)` when `ρ_α⁻¹ = ℓ`. -/
theorem one_sub_thresholdRadius_div_eq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) :
    (1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α) =
      ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hρ_eq : thresholdRadius f α = ((ℓ : ℝ))⁻¹ := by
    rw [← inv_inv (thresholdRadius f α), hℓ]
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by linarith
  have hden : (ℓ : ℝ) - 2 ≠ 0 := by linarith
  have hden' : 1 - 2 * ((ℓ : ℝ))⁻¹ ≠ 0 := by
    have : 2 * ((ℓ : ℝ))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    linarith
  rw [hρ_eq]
  field_simp [hℓ_ne, hden, hden']

/-! ### Section 4: Iterative cyclic-covering step `D_d ∪ q_d B` -/

/-- For `3 ≤ ℓ`, `1 ≤ d`, and any finite set `B` of positive integers, `cyclicMultipliersNat ℓ d`
and `B.image (cyclicModulusNat ℓ d * ·)` are disjoint. -/
theorem disjoint_cyclicMultipliersNat_image_mul {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d)
    {B : Finset ℕ} (hB : ∀ b ∈ B, 1 ≤ b) :
    Disjoint (cyclicMultipliersNat ℓ d) (B.image (cyclicModulusNat ℓ d * ·)) := by
  rw [Finset.disjoint_left]
  intro a ha hmem
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmem
  have ha_le : cyclicModulusNat ℓ d * b ≤ cyclicModulusNat ℓ (d - 1) :=
    le_cyclicModulusNat_of_mem_cyclicMultipliersNat hℓ ha
  have hlt : cyclicModulusNat ℓ (d - 1) < cyclicModulusNat ℓ d := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel]
    exact cyclicModulusNat_lt_succ hℓ m
  have hb1 := hB b hb
  have hmul_le : cyclicModulusNat ℓ d ≤ cyclicModulusNat ℓ d * b :=
    Nat.le_mul_of_pos_right _ hb1
  omega

/-- For `3 ≤ ℓ`, `1 ≤ d`, and any finite set `B` of positive integers,
`(cyclicMultipliersNat ℓ d ∪ B.image (cyclicModulusNat ℓ d * ·)).card = B.card + d`. -/
theorem card_cyclicMultipliersNat_union_image_mul {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d)
    {B : Finset ℕ} (hB : ∀ b ∈ B, 1 ≤ b) :
    (cyclicMultipliersNat ℓ d ∪ B.image (cyclicModulusNat ℓ d * ·)).card = B.card + d := by
  have hq_pos : 0 < cyclicModulusNat ℓ d := cyclicModulusNat_pos (by omega : 2 ≤ ℓ) d
  rw [Finset.card_union_of_disjoint (disjoint_cyclicMultipliersNat_image_mul hℓ hd hB),
    card_cyclicMultipliersNat hℓ d,
    Finset.card_image_of_injective B (mul_right_injective₀ hq_pos.ne'), add_comm]

/-- For `3 ≤ ℓ`, `1 ≤ d`, and nonempty `B ⊂ ℕ_{≥ 1}`, the maximum element of
`cyclicMultipliersNat ℓ d ∪ B.image (cyclicModulusNat ℓ d * ·)` equals
`cyclicModulusNat ℓ d * B.sup id`. -/
theorem sup_cyclicMultipliersNat_union_image_mul {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d)
    {B : Finset ℕ} (hne : B.Nonempty) (hB : ∀ b ∈ B, 1 ≤ b) :
    (cyclicMultipliersNat ℓ d ∪ B.image (cyclicModulusNat ℓ d * ·)).sup id =
      cyclicModulusNat ℓ d * B.sup id := by
  have hsup_mem : B.sup id ∈ B := by
    have heq : B.sup id = B.max' hne := by rw [Finset.max'_eq_sup', Finset.sup'_eq_sup]
    rw [heq]
    exact Finset.max'_mem B hne
  have hsup1 : 1 ≤ B.sup id := hB _ hsup_mem
  have hlt : cyclicModulusNat ℓ (d - 1) < cyclicModulusNat ℓ d := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel]
    exact cyclicModulusNat_lt_succ hℓ m
  refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) ?_
  · rcases Finset.mem_union.mp ha with haD | haB
    · have ha_le := le_cyclicModulusNat_of_mem_cyclicMultipliersNat hℓ haD
      have hq_le : cyclicModulusNat ℓ d ≤ cyclicModulusNat ℓ d * B.sup id :=
        Nat.le_mul_of_pos_right _ hsup1
      exact (ha_le.trans hlt.le).trans hq_le
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haB
      exact Nat.mul_le_mul_left _ (Finset.le_sup (f := id) hb)
  · exact Finset.le_sup (f := id)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B.sup id, hsup_mem, rfl⟩))

/-- Every `b ∈ cyclicMultipliers f α d` is bounded above by `cyclicModulus f α (d - 1)`. -/
theorem le_cyclicModulus_of_mem_cyclicMultipliers {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {d b : ℕ} (hb : b ∈ cyclicMultipliers f α d) :
    b ≤ cyclicModulus f α (d - 1) := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  rw [cyclicMultipliers_def] at hb
  rw [cyclicModulus_def]
  exact le_cyclicModulusNat_of_mem_cyclicMultipliersNat (by omega) hb

/-- For `f ∈ 𝒲`, `0 ≤ α < 1`, `1 ≤ d`, and `B ⊂ ℕ_{≥ 1}`, `cyclicMultipliers f α d` and
`B.image (cyclicModulus f α d * ·)` are disjoint. -/
theorem disjoint_cyclicMultipliers_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {d : ℕ} (hd : 1 ≤ d) {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b) :
    Disjoint (cyclicMultipliers f α d) (B.image (cyclicModulus f α d * ·)) := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  rw [cyclicMultipliers_def, cyclicModulus_def]
  exact disjoint_cyclicMultipliersNat_image_mul (by omega) hd hB

/-- Cardinality of the iterative block
`cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)`. -/
theorem card_cyclicMultipliers_union_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {d : ℕ} (hd : 1 ≤ d) {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b) :
    (cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)).card = B.card + d := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  rw [cyclicMultipliers_def, cyclicModulus_def]
  exact card_cyclicMultipliersNat_union_image_mul (by omega) hd hB

/-- Maximum element of `cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)` for nonempty
`B ⊂ ℕ_{≥ 1}`. -/
theorem sup_cyclicMultipliers_union_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {d : ℕ} (hd : 1 ≤ d) {B : Finset ℕ} (hne : B.Nonempty)
    (hB : ∀ b ∈ B, 1 ≤ b) :
    (cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)).sup id =
      cyclicModulus f α d * B.sup id := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  rw [cyclicMultipliers_def, cyclicModulus_def]
  exact sup_cyclicMultipliersNat_union_image_mul (by omega) hd hne hB

/-- Iterative cyclic-covering isolating step: if `f ∈ 𝒲`, `0 ≤ α < 1`, `(ρ_α)⁻¹ ∈ ℕ`, `B` is
`α`-isolating, `1 ≤ d`, and `cyclicModulus f α (d - 1) ≤ B.sup id`, then
`cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)` is again `α`-isolating. -/
theorem isIsolating_cyclicMultipliers_union_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {B : Finset ℕ} (hB : IsIsolating f α B) {d : ℕ} (hd : 1 ≤ d)
    (hd_le : cyclicModulus f α (d - 1) ≤ B.sup id) :
    IsIsolating f α (cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)) := by
  set ρ : ℝ := thresholdRadius f α
  set q : ℕ := cyclicModulus f α d
  set N : ℕ := B.sup id
  set D : Finset ℕ := cyclicMultipliers f α d
  have hq1 : 1 ≤ q := one_le_cyclicModulus hf hα₀ hα₁ d
  have hN1 : 1 ≤ N := hB.one_le_sup
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hρ_pos : 0 < ρ := thresholdRadius_pos hf hα₀ hα₁
  rw [isIsolating_iff]
  refine ⟨?_, Finset.mem_union_left _ (one_mem_cyclicMultipliers f α hd), ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with haD | haB
    · exact one_le_of_mem_cyclicMultipliers hf hα₀ hα₁ haD
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haB
      have hb1 := hB.one_le b hb
      exact Nat.mul_pos hq1 hb1
  · rw [sup_cyclicMultipliers_union_image_mul hf hα₀ hα₁ hd hB.nonempty hB.one_le,
      posThresholdSet_union, posThresholdSet_image_mul]
    ext t
    have hmem_inter :
        t ∈ posThresholdSet f α D ∩ {t : UnitAddCircle | q • t ∈ posThresholdSet f α B} ↔
          t ∈ posThresholdSet f α D ∧ ‖q • t‖ < ρ / (N : ℝ) := by
      simp only [mem_inter_iff, mem_ofPred_eq, hB.posThresholdSet_eq]
      rfl
    rw [hmem_inter, mem_ofPred_eq, Nat.cast_mul]
    constructor
    · rintro ⟨htD, htq⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      obtain ⟨u, hu_coe, hu_abs⟩ := exists_coe_eq_and_abs_eq_norm (q • (x : UnitAddCircle))
      have hu_lt : |u| < ρ / (N : ℝ) := hu_abs.trans_lt htq
      have hzero : (((q : ℝ) * x - u : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, hu_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
      rw [zsmul_one] at hk
      by_cases hdvd : (q : ℤ) ∣ k
      · obtain ⟨m, hm⟩ := hdvd
        have hkx : x = (m : ℝ) + u / (q : ℝ) := by
          have hk_real : (k : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
          have hqx : (q : ℝ) * x = (q : ℝ) * (m : ℝ) + u := by linarith
          field_simp [hq_pos.ne']
          linarith
        have ht_eq : (x : UnitAddCircle) = ((u / (q : ℝ) : ℝ) : UnitAddCircle) := by
          rw [hkx, AddCircle.coe_add, coe_intCast_unitAddCircle, zero_add]
        rw [ht_eq]
        refine (norm_coe_le_abs (u / (q : ℝ))).trans_lt ?_
        rw [abs_div, abs_of_pos hq_pos, mul_comm (q : ℝ) (N : ℝ), ← div_div]
        exact div_lt_div_of_pos_right hu_lt hq_pos
      · exfalso
        obtain ⟨b, hbD, hb_norm⟩ := exists_mem_cyclicMultipliers_int hf hα₀ hα₁ hρ hd hdvd
        have hgap := thresholdRadius_add_div_le_norm hρ hq1 hb_norm
        have hb1 : 1 ≤ b := one_le_of_mem_cyclicMultipliers hf hα₀ hα₁ hbD
        have hb_le_N : b ≤ N :=
          (le_cyclicModulus_of_mem_cyclicMultipliers hf hα₀ hα₁ hbD).trans hd_le
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
        have hb_le_real : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb_le_N
        have hdecomp : b • (x : UnitAddCircle) =
            ((((((b : ℤ) * k : ℤ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) +
              (((b : ℝ) * u / (q : ℝ) : ℝ) : UnitAddCircle) := by
          have hx_eq : x = (k : ℝ) / (q : ℝ) + u / (q : ℝ) := by
            have hqx : (q : ℝ) * x = (k : ℝ) + u := by linarith
            field_simp [hq_pos.ne']
            linarith
          rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hx_eq, ← AddCircle.coe_add]
          congr 1
          push_cast
          ring
        have hrem_lt : ‖(((b : ℝ) * u / (q : ℝ) : ℝ) : UnitAddCircle)‖ < ρ / (q : ℝ) := by
          refine (norm_coe_le_abs _).trans_lt ?_
          rw [abs_div, abs_mul, abs_of_pos hb_pos, abs_of_pos hq_pos]
          have h1 : (b : ℝ) * |u| < (b : ℝ) * (ρ / (N : ℝ)) :=
            mul_lt_mul_of_pos_left hu_lt hb_pos
          have h2 : (b : ℝ) * (ρ / (N : ℝ)) ≤ (N : ℝ) * (ρ / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hb_le_real (div_nonneg hρ_pos.le hN_pos.le)
          rw [mul_div_cancel₀ _ hN_pos.ne'] at h2
          exact div_lt_div_of_pos_right (h1.trans_le h2) hq_pos
        have htri : ‖(((((b : ℤ) * k : ℤ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤
            ‖b • (x : UnitAddCircle)‖ + ‖(((b : ℝ) * u / (q : ℝ) : ℝ) : UnitAddCircle)‖ := by
          have hsub : (((((b : ℤ) * k : ℤ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
              b • (x : UnitAddCircle) - (((b : ℝ) * u / (q : ℝ) : ℝ) : UnitAddCircle) := by
            rw [hdecomp, add_sub_cancel_right]
          rw [hsub]
          exact norm_sub_le _ _
        have hbt_lt : ‖b • (x : UnitAddCircle)‖ < ρ :=
          (lt_torusEval_iff_norm_lt hf hα₀ hα₁ _).mp ((mem_posThresholdSet_iff.mp htD) b hbD)
        linarith
    · intro ht
      have hqN_pos : (0 : ℝ) < (q : ℝ) * (N : ℝ) := mul_pos hq_pos hN_pos
      refine ⟨?_, ?_⟩
      · rw [posThresholdSet_eq_norm_lt hf hα₀ hα₁]
        intro b hbD
        have hb_le : b ≤ q * N :=
          ((le_cyclicModulus_of_mem_cyclicMultipliers hf hα₀ hα₁ hbD).trans hd_le).trans
            (Nat.le_mul_of_pos_left N hq1)
        have hb_real : (b : ℝ) ≤ (q : ℝ) * (N : ℝ) := by exact_mod_cast hb_le
        have h1 : ‖b • t‖ ≤ (b : ℝ) * ‖t‖ := norm_nsmul_le
        have h2 : (b : ℝ) * ‖t‖ ≤ ((q : ℝ) * (N : ℝ)) * ‖t‖ :=
          mul_le_mul_of_nonneg_right hb_real (norm_nonneg t)
        have h3 : ((q : ℝ) * (N : ℝ)) * ‖t‖ < ρ := by
          have := mul_lt_mul_of_pos_left ht hqN_pos
          rwa [mul_div_cancel₀ _ hqN_pos.ne'] at this
        linarith
      · have h1 : ‖q • t‖ ≤ (q : ℝ) * ‖t‖ := norm_nsmul_le
        have h2 : (q : ℝ) * ‖t‖ < ρ / (N : ℝ) := by
          have := mul_lt_mul_of_pos_left ht hq_pos
          rwa [← mul_div_assoc, mul_div_mul_left _ _ hq_pos.ne'] at this
        linarith
  · refine eq_empty_of_subset (negThresholdSet_subset_of_subset Finset.subset_union_right) ?_
    rw [negThresholdSet_image_mul, hB.negThresholdSet_eq]
    ext
    simp

/-- Threshold correlation of one iterative step: `P_α(D_d ∪ q_d B) = P_α(B) / q_d`. -/
theorem thresholdProb_cyclicMultipliers_union_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {B : Finset ℕ} (hB : IsIsolating f α B) {d : ℕ} (hd : 1 ≤ d)
    (hd_le : cyclicModulus f α (d - 1) ≤ B.sup id) :
    thresholdProb f α (cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)) =
      thresholdProb f α B / (cyclicModulus f α d : ℝ) := by
  have hstep := isIsolating_cyclicMultipliers_union_image_mul hf hα₀ hα₁ hρ hB hd hd_le
  rw [thresholdProb_of_isIsolating hf hα₀ hα₁ hstep,
    thresholdProb_of_isIsolating hf hα₀ hα₁ hB,
    sup_cyclicMultipliers_union_image_mul hf hα₀ hα₁ hd hB.nonempty hB.one_le,
    Nat.cast_mul, mul_comm (cyclicModulus f α d : ℝ) ((B.sup id : ℕ) : ℝ), div_div]

/-- Exact scaled step-probability identity: when `(ρ_α)⁻¹ = ℓ`,
`ℓ ^ (|B| + d) * P_α(D_d ∪ q_d B) = (ℓ ^ |B| * P_α(B)) * ((ℓ - 1) / (ℓ - 2 + ℓ^{-d}))`. -/
theorem thresholdRadius_inv_pow_mul_thresholdProb_step {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ))
    {B : Finset ℕ} (hB : IsIsolating f α B) {d : ℕ} (hd : 1 ≤ d)
    (hd_le : cyclicModulus f α (d - 1) ≤ B.sup id) :
    (ℓ : ℝ) ^ (B.card + d) *
        thresholdProb f α (cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)) =
      ((ℓ : ℝ) ^ B.card * thresholdProb f α B) *
        (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2 + ((ℓ : ℝ) ^ d)⁻¹)) := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ) := ⟨ℓ, by omega, hℓ⟩
  rw [thresholdProb_cyclicMultipliers_union_image_mul hf hα₀ hα₁ hρ hB hd hd_le,
    cyclicModulus_eq_cyclicModulusNat hℓ d, pow_add,
    ← pow_div_cyclicModulusNat_cast_real (by omega : 2 ≤ ℓ) d]
  ring

/-- Strict step-probability upper bound: when `(ρ_α)⁻¹ = ℓ`,
`ℓ ^ (|B| + d) * P_α(D_d ∪ q_d B) < (ℓ ^ |B| * P_α(B)) * ((ℓ - 1) / (ℓ - 2))`. -/
theorem thresholdRadius_inv_pow_mul_thresholdProb_step_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ))
    {B : Finset ℕ} (hB : IsIsolating f α B) {d : ℕ} (hd : 1 ≤ d)
    (hd_le : cyclicModulus f α (d - 1) ≤ B.sup id) :
    (ℓ : ℝ) ^ (B.card + d) *
        thresholdProb f α (cyclicMultipliers f α d ∪ B.image (cyclicModulus f α d * ·)) <
      ((ℓ : ℝ) ^ B.card * thresholdProb f α B) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hN_pos : (0 : ℝ) < ((B.sup id : ℕ) : ℝ) := by exact_mod_cast hB.one_le_sup
  have hprob_pos : 0 < (ℓ : ℝ) ^ B.card * thresholdProb f α B := by
    rw [thresholdProb_of_isIsolating hf hα₀ hα₁ hB]
    positivity
  have hfac_lt : ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2 + ((ℓ : ℝ) ^ d)⁻¹) <
      ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) := by
    have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ d := by positivity
    have hinv_pos : (0 : ℝ) < ((ℓ : ℝ) ^ d)⁻¹ := inv_pos.mpr hpow_pos
    exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  rw [thresholdRadius_inv_pow_mul_thresholdProb_step hf hα₀ hα₁ hℓ hB hd hd_le]
  exact mul_lt_mul_of_pos_left hfac_lt hprob_pos

/-! ### Section 4 & Section 6: Maximal covering dimension and maximal iterative sequence -/

/-- For `3 ≤ ℓ` and any `N : ℕ`, there exists `d ≥ 1` such that `N < cyclicModulusNat ℓ d`. -/
theorem exists_one_le_lt_cyclicModulusNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ N < cyclicModulusNat ℓ d :=
  ⟨N + 1, Nat.le_add_left 1 N,
    (Nat.lt_succ_self N).trans_le ((strictMono_cyclicModulusNat hℓ).id_le (N + 1))⟩

/-- Largest covering dimension `d ≥ 1` with `cyclicModulusNat ℓ (d - 1) ≤ N` (for `3 ≤ ℓ` and
`1 ≤ N`; equivalently, the least `d ≥ 1` with `N < cyclicModulusNat ℓ d`), defaulting to `1` for
`ℓ < 3`. -/
def maxCoveringDimNat (ℓ N : ℕ) : ℕ :=
  if h : 3 ≤ ℓ then
    @Nat.find (fun d ↦ 1 ≤ d ∧ N < cyclicModulusNat ℓ d) inferInstance
      (exists_one_le_lt_cyclicModulusNat h N)
  else
    1

/-- Definitional unfolding of `maxCoveringDimNat`. -/
theorem maxCoveringDimNat_def (ℓ N : ℕ) :
    maxCoveringDimNat ℓ N =
      if h : 3 ≤ ℓ then
        @Nat.find (fun d ↦ 1 ≤ d ∧ N < cyclicModulusNat ℓ d) inferInstance
          (exists_one_le_lt_cyclicModulusNat h N)
      else
        1 := by rfl

private lemma maxCoveringDimNat_of_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : ℕ) :
    maxCoveringDimNat ℓ N =
      @Nat.find (fun d ↦ 1 ≤ d ∧ N < cyclicModulusNat ℓ d) inferInstance
        (exists_one_le_lt_cyclicModulusNat hℓ N) := by
  rw [maxCoveringDimNat_def]
  split_ifs
  rfl

/-- For any `ℓ, N : ℕ`, `1 ≤ maxCoveringDimNat ℓ N`. -/
theorem one_le_maxCoveringDimNat (ℓ N : ℕ) : 1 ≤ maxCoveringDimNat ℓ N := by
  rw [maxCoveringDimNat_def]
  split_ifs with h
  · exact (@Nat.find_spec (fun d ↦ 1 ≤ d ∧ N < cyclicModulusNat ℓ d) inferInstance
      (exists_one_le_lt_cyclicModulusNat h N)).1
  · exact le_rfl

/-- For `3 ≤ ℓ`, `N < cyclicModulusNat ℓ (maxCoveringDimNat ℓ N)`. -/
theorem lt_cyclicModulusNat_maxCoveringDimNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : ℕ) :
    N < cyclicModulusNat ℓ (maxCoveringDimNat ℓ N) := by
  rw [maxCoveringDimNat_of_le hℓ N]
  exact (@Nat.find_spec (fun d ↦ 1 ≤ d ∧ N < cyclicModulusNat ℓ d) inferInstance
    (exists_one_le_lt_cyclicModulusNat hℓ N)).2

/-- For `3 ≤ ℓ` and `1 ≤ N`, `cyclicModulusNat ℓ (maxCoveringDimNat ℓ N - 1) ≤ N`. -/
theorem cyclicModulusNat_pred_maxCoveringDimNat_le {ℓ N : ℕ} (hℓ : 3 ≤ ℓ) (hN : 1 ≤ N) :
    cyclicModulusNat ℓ (maxCoveringDimNat ℓ N - 1) ≤ N := by
  have hd1 : 1 ≤ maxCoveringDimNat ℓ N := one_le_maxCoveringDimNat ℓ N
  rcases Nat.eq_or_lt_of_le hd1 with h1 | hgt
  · rw [← h1, Nat.sub_self, cyclicModulusNat_zero]
    exact hN
  · rw [maxCoveringDimNat_of_le hℓ N] at hgt ⊢
    have hmin := @Nat.find_min (fun d ↦ 1 ≤ d ∧ N < cyclicModulusNat ℓ d) inferInstance
      (exists_one_le_lt_cyclicModulusNat hℓ N)
      ((@Nat.find (fun d ↦ 1 ≤ d ∧ N < cyclicModulusNat ℓ d) inferInstance
        (exists_one_le_lt_cyclicModulusNat hℓ N)) - 1)
      (by omega)
    by_contra! hlt
    exact hmin ⟨by omega, hlt⟩

/-- Maximality of `maxCoveringDimNat ℓ N`: any `d ≥ 1` with `cyclicModulusNat ℓ (d - 1) ≤ N`
satisfies `d ≤ maxCoveringDimNat ℓ N`. -/
theorem le_maxCoveringDimNat_of_cyclicModulusNat_pred_le {ℓ N d : ℕ} (hℓ : 3 ≤ ℓ)
    (hd : 1 ≤ d) (hle : cyclicModulusNat ℓ (d - 1) ≤ N) :
    d ≤ maxCoveringDimNat ℓ N := by
  have hlt : cyclicModulusNat ℓ (d - 1) < cyclicModulusNat ℓ (maxCoveringDimNat ℓ N) :=
    hle.trans_lt (lt_cyclicModulusNat_maxCoveringDimNat hℓ N)
  have hpred_lt : d - 1 < maxCoveringDimNat ℓ N :=
    (strictMono_cyclicModulusNat hℓ).lt_iff_lt.mp hlt
  omega

/-- Unique characterization of `maxCoveringDimNat ℓ N` for `3 ≤ ℓ` and `1 ≤ N`. -/
theorem maxCoveringDimNat_eq_iff {ℓ N d : ℕ} (hℓ : 3 ≤ ℓ) (hN : 1 ≤ N) :
    maxCoveringDimNat ℓ N = d ↔
      1 ≤ d ∧ cyclicModulusNat ℓ (d - 1) ≤ N ∧ N < cyclicModulusNat ℓ d := by
  constructor
  · rintro rfl
    exact ⟨one_le_maxCoveringDimNat ℓ N,
      cyclicModulusNat_pred_maxCoveringDimNat_le hℓ hN,
      lt_cyclicModulusNat_maxCoveringDimNat hℓ N⟩
  · rintro ⟨hd, hle, hlt⟩
    refine le_antisymm ?_ (le_maxCoveringDimNat_of_cyclicModulusNat_pred_le hℓ hd hle)
    by_contra! hgt
    have hpred : d ≤ maxCoveringDimNat ℓ N - 1 := by omega
    have hmono : cyclicModulusNat ℓ d ≤ cyclicModulusNat ℓ (maxCoveringDimNat ℓ N - 1) :=
      (strictMono_cyclicModulusNat hℓ).monotone hpred
    have hle_N := hmono.trans (cyclicModulusNat_pred_maxCoveringDimNat_le hℓ hN)
    omega

/-- Combinatorial maximal iterative isolating sequence `B_0 = {1, 2, 3}`,
`B_{j + 1} = D_{d_j} ∪ q_{d_j} B_j` with maximal step `d_j = maxCoveringDimNat ℓ (max B_j)`. -/
def intMaxSeqNat (ℓ : ℕ) : ℕ → Finset ℕ
  | 0 => {1, 2, 3}
  | j + 1 =>
      let B := intMaxSeqNat ℓ j
      let d := maxCoveringDimNat ℓ (B.sup id)
      cyclicMultipliersNat ℓ d ∪ B.image (cyclicModulusNat ℓ d * ·)

/-- Combinatorial maximal covering step `d_j = maxCoveringDimNat ℓ ((intMaxSeqNat ℓ j).sup id)`. -/
def intMaxStepNat (ℓ j : ℕ) : ℕ :=
  maxCoveringDimNat ℓ ((intMaxSeqNat ℓ j).sup id)

@[simp, grind =]
theorem intMaxSeqNat_zero (ℓ : ℕ) : intMaxSeqNat ℓ 0 = {1, 2, 3} := by rfl

@[simp, grind =]
theorem intMaxSeqNat_succ (ℓ j : ℕ) :
    intMaxSeqNat ℓ (j + 1) =
      cyclicMultipliersNat ℓ (intMaxStepNat ℓ j) ∪
        (intMaxSeqNat ℓ j).image (cyclicModulusNat ℓ (intMaxStepNat ℓ j) * ·) := by rfl

theorem intMaxStepNat_def (ℓ j : ℕ) :
    intMaxStepNat ℓ j = maxCoveringDimNat ℓ ((intMaxSeqNat ℓ j).sup id) := by rfl

theorem one_mem_intMaxSeqNat (ℓ : ℕ) : ∀ j : ℕ, 1 ∈ intMaxSeqNat ℓ j
  | 0 => by simp
  | j + 1 =>
      Finset.mem_union_left _ (one_mem_cyclicMultipliersNat ℓ (one_le_maxCoveringDimNat ℓ _))

theorem nonempty_intMaxSeqNat (ℓ j : ℕ) : (intMaxSeqNat ℓ j).Nonempty :=
  ⟨1, one_mem_intMaxSeqNat ℓ j⟩

theorem one_le_intMaxStepNat (ℓ j : ℕ) : 1 ≤ intMaxStepNat ℓ j :=
  one_le_maxCoveringDimNat ℓ _

theorem one_le_of_mem_intMaxSeqNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∀ (j : ℕ), ∀ b ∈ intMaxSeqNat ℓ j, 1 ≤ b
  | 0, b, hb => by
      rcases Finset.mem_insert.mp hb with rfl | hb2
      · omega
      · rcases Finset.mem_insert.mp hb2 with rfl | hb3
        · omega
        · rw [Finset.mem_singleton.mp hb3]
          omega
  | j + 1, b, hb => by
      rcases Finset.mem_union.mp hb with hbD | hbB
      · exact one_le_of_mem_cyclicMultipliersNat (by omega) hbD
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hbB
        exact Nat.mul_pos (one_le_cyclicModulusNat (by omega) _)
          (one_le_of_mem_intMaxSeqNat hℓ j c hc)

theorem card_intMaxSeqNat_zero (ℓ : ℕ) : (intMaxSeqNat ℓ 0).card = 3 := by
  rw [intMaxSeqNat_zero]
  decide

theorem sup_intMaxSeqNat_zero (ℓ : ℕ) : (intMaxSeqNat ℓ 0).sup id = 3 := by
  rw [intMaxSeqNat_zero]
  decide

/-- Cardinality step `(intMaxSeqNat ℓ (j + 1)).card = (intMaxSeqNat ℓ j).card + intMaxStepNat ℓ j`
for `3 ≤ ℓ`. -/
theorem card_intMaxSeqNat_succ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    (intMaxSeqNat ℓ (j + 1)).card = (intMaxSeqNat ℓ j).card + intMaxStepNat ℓ j := by
  rw [intMaxSeqNat_succ]
  exact card_cyclicMultipliersNat_union_image_mul hℓ (one_le_intMaxStepNat ℓ j)
    (one_le_of_mem_intMaxSeqNat hℓ j)

/-- Maximum step `(intMaxSeqNat ℓ (j + 1)).sup id = (intMaxSeqNat ℓ j).sup id *
cyclicModulusNat ℓ (intMaxStepNat ℓ j)` for `3 ≤ ℓ`. -/
theorem sup_intMaxSeqNat_succ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    (intMaxSeqNat ℓ (j + 1)).sup id =
      (intMaxSeqNat ℓ j).sup id * cyclicModulusNat ℓ (intMaxStepNat ℓ j) := by
  rw [intMaxSeqNat_succ,
    sup_cyclicMultipliersNat_union_image_mul hℓ (one_le_intMaxStepNat ℓ j)
      (nonempty_intMaxSeqNat ℓ j) (one_le_of_mem_intMaxSeqNat hℓ j),
    mul_comm]

/-- For `3 ≤ ℓ`, `3 ≤ (intMaxSeqNat ℓ j).sup id` for every `j`. -/
theorem three_le_sup_intMaxSeqNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    3 ≤ (intMaxSeqNat ℓ j).sup id := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [sup_intMaxSeqNat_succ hℓ j]
      exact ih.trans (Nat.le_mul_of_pos_right _ (cyclicModulusNat_pos (by omega) _))

/-- Lower bound `cyclicModulusNat ℓ (intMaxStepNat ℓ j - 1) ≤ (intMaxSeqNat ℓ j).sup id`
(`3 ≤ ℓ`). -/
theorem cyclicModulusNat_pred_intMaxStepNat_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    cyclicModulusNat ℓ (intMaxStepNat ℓ j - 1) ≤ (intMaxSeqNat ℓ j).sup id :=
  cyclicModulusNat_pred_maxCoveringDimNat_le hℓ
    (by have := three_le_sup_intMaxSeqNat hℓ j; omega)

/-- Strict upper bound `(intMaxSeqNat ℓ j).sup id < cyclicModulusNat ℓ (intMaxStepNat ℓ j)`
(`3 ≤ ℓ`). -/
theorem sup_intMaxSeqNat_lt_cyclicModulusNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    (intMaxSeqNat ℓ j).sup id < cyclicModulusNat ℓ (intMaxStepNat ℓ j) :=
  lt_cyclicModulusNat_maxCoveringDimNat hℓ _

/-- Upper bound `cyclicModulusNat ℓ (intMaxStepNat ℓ j) ≤ ℓ * (intMaxSeqNat ℓ j).sup id - 1`
for `3 ≤ ℓ`. -/
theorem cyclicModulusNat_intMaxStepNat_le_mul_sup_sub_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    cyclicModulusNat ℓ (intMaxStepNat ℓ j) ≤ ℓ * (intMaxSeqNat ℓ j).sup id - 1 := by
  have hd : 1 ≤ intMaxStepNat ℓ j := one_le_intMaxStepNat ℓ j
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd
  have hm_eq : intMaxStepNat ℓ j - 1 = m := by omega
  have hpred := cyclicModulusNat_pred_intMaxStepNat_le hℓ j
  rw [hm_eq] at hpred
  rw [hm, cyclicModulusNat_succ]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left ℓ hpred) 1

/-- Super-quadratic growth `((intMaxSeqNat ℓ j).sup id) ^ 2 < (intMaxSeqNat ℓ (j + 1)).sup id`
for `3 ≤ ℓ`. -/
theorem sq_sup_intMaxSeqNat_lt_succ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    ((intMaxSeqNat ℓ j).sup id) ^ 2 < (intMaxSeqNat ℓ (j + 1)).sup id := by
  have hN3 := three_le_sup_intMaxSeqNat hℓ j
  have hlt := sup_intMaxSeqNat_lt_cyclicModulusNat hℓ j
  rw [sup_intMaxSeqNat_succ hℓ j, sq]
  exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- Sub-quadratic growth `(intMaxSeqNat ℓ (j + 1)).sup id < ℓ * ((intMaxSeqNat ℓ j).sup id) ^ 2`
for `3 ≤ ℓ`. -/
theorem sup_intMaxSeqNat_succ_lt_mul_sq {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    (intMaxSeqNat ℓ (j + 1)).sup id < ℓ * ((intMaxSeqNat ℓ j).sup id) ^ 2 := by
  have hN3 := three_le_sup_intMaxSeqNat hℓ j
  have hq_le := cyclicModulusNat_intMaxStepNat_le_mul_sup_sub_one hℓ j
  have h1 : 1 ≤ ℓ * (intMaxSeqNat ℓ j).sup id := by nlinarith
  have hq_lt : cyclicModulusNat ℓ (intMaxStepNat ℓ j) < ℓ * (intMaxSeqNat ℓ j).sup id := by
    omega
  rw [sup_intMaxSeqNat_succ hℓ j, sq]
  have hmul : (intMaxSeqNat ℓ j).sup id * cyclicModulusNat ℓ (intMaxStepNat ℓ j) <
      (intMaxSeqNat ℓ j).sup id * (ℓ * (intMaxSeqNat ℓ j).sup id) :=
    Nat.mul_lt_mul_of_pos_left hq_lt (by omega)
  linarith

/-- Doubly exponential lower bound `3 ^ (2 ^ j) ≤ (intMaxSeqNat ℓ j).sup id` for `3 ≤ ℓ`. -/
theorem three_pow_two_pow_le_sup_intMaxSeqNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    3 ^ (2 ^ j) ≤ (intMaxSeqNat ℓ j).sup id := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hsq : 3 ^ (2 ^ (j + 1)) = (3 ^ (2 ^ j)) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      rw [hsq]
      exact (Nat.pow_le_pow_left ih 2).trans (sq_sup_intMaxSeqNat_lt_succ hℓ j).le

/-- Strict power upper bound `(intMaxSeqNat ℓ j).sup id < ℓ ^ (intMaxSeqNat ℓ j).card`
for `3 ≤ ℓ`. -/
theorem sup_intMaxSeqNat_lt_pow_card {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    (intMaxSeqNat ℓ j).sup id < ℓ ^ (intMaxSeqNat ℓ j).card := by
  induction j with
  | zero =>
      rw [sup_intMaxSeqNat_zero, card_intMaxSeqNat_zero]
      have h27 : 27 ≤ ℓ ^ 3 := Nat.pow_le_pow_left hℓ 3
      omega
  | succ j ih =>
      have hq_lt : cyclicModulusNat ℓ (intMaxStepNat ℓ j) < ℓ ^ intMaxStepNat ℓ j :=
        cyclicModulusNat_lt_pow (by omega) (one_le_intMaxStepNat ℓ j)
      have hq_pos : 0 < cyclicModulusNat ℓ (intMaxStepNat ℓ j) :=
        cyclicModulusNat_pos (by omega) _
      rw [sup_intMaxSeqNat_succ hℓ j, card_intMaxSeqNat_succ hℓ j, pow_add]
      exact Nat.mul_lt_mul'' ih hq_lt

/-- Step-dimension lower bound `(intMaxSeqNat ℓ j).sup id < ℓ ^ (intMaxStepNat ℓ j)`
for `3 ≤ ℓ`. -/
theorem sup_intMaxSeqNat_lt_pow_intMaxStepNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    (intMaxSeqNat ℓ j).sup id < ℓ ^ intMaxStepNat ℓ j :=
  (sup_intMaxSeqNat_lt_cyclicModulusNat hℓ j).trans
    (cyclicModulusNat_lt_pow (by omega) (one_le_intMaxStepNat ℓ j))

/-- For `3 ≤ ℓ`, `j ↦ (intMaxSeqNat ℓ j).card` is strictly increasing and bounded below by `3`. -/
theorem strictMono_card_intMaxSeqNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    StrictMono (fun j ↦ (intMaxSeqNat ℓ j).card) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [card_intMaxSeqNat_succ hℓ j]
  have hd := one_le_intMaxStepNat ℓ j
  omega

theorem three_le_card_intMaxSeqNat {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : ℕ) :
    3 ≤ (intMaxSeqNat ℓ j).card := by
  simpa using (strictMono_card_intMaxSeqNat hℓ).monotone (Nat.zero_le j)

/-- For `3 ≤ ℓ` and `3 ≤ n`, there exists `j : ℕ` with
`(intMaxSeqNat ℓ j).card ≤ n < (intMaxSeqNat ℓ (j + 1)).card`. -/
theorem exists_card_intMaxSeqNat_le_lt {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ j : ℕ, (intMaxSeqNat ℓ j).card ≤ n ∧ n < (intMaxSeqNat ℓ (j + 1)).card := by
  classical
  have hex : ∃ j : ℕ, n < (intMaxSeqNat ℓ (j + 1)).card :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n)
      ((strictMono_card_intMaxSeqNat hℓ).id_le (n + 1))⟩
  let j : ℕ := Nat.find hex
  refine ⟨j, ?_, Nat.find_spec hex⟩
  rcases eq_or_ne j 0 with hj0 | hj0
  · rw [hj0, card_intMaxSeqNat_zero]
    exact hn
  · have hmin := Nat.find_min hex (Nat.pred_lt hj0)
    have hsucc : Nat.pred j + 1 = j := Nat.succ_pred_eq_of_ne_zero hj0
    rw [hsucc] at hmin
    exact Nat.le_of_not_lt hmin

/-- Maximal iterative isolating sequence `B_j` associated to `f` and `α`. -/
def intMaxSeq (f : ℝ → ℝ) (α : ℝ) (j : ℕ) : Finset ℕ :=
  intMaxSeqNat ⌊(thresholdRadius f α)⁻¹⌋₊ j

/-- Maximal covering step dimension `d_j` associated to `f` and `α`. -/
def intMaxStep (f : ℝ → ℝ) (α : ℝ) (j : ℕ) : ℕ :=
  intMaxStepNat ⌊(thresholdRadius f α)⁻¹⌋₊ j

/-- Definitional unfolding of `intMaxSeq`. -/
theorem intMaxSeq_def (f : ℝ → ℝ) (α : ℝ) (j : ℕ) :
    intMaxSeq f α j = intMaxSeqNat ⌊(thresholdRadius f α)⁻¹⌋₊ j := by rfl

/-- Definitional unfolding of `intMaxStep`. -/
theorem intMaxStep_def (f : ℝ → ℝ) (α : ℝ) (j : ℕ) :
    intMaxStep f α j = intMaxStepNat ⌊(thresholdRadius f α)⁻¹⌋₊ j := by rfl

@[simp, grind =]
theorem intMaxSeq_zero (f : ℝ → ℝ) (α : ℝ) : intMaxSeq f α 0 = {1, 2, 3} := by rfl

@[simp, grind =]
theorem intMaxSeq_succ (f : ℝ → ℝ) (α : ℝ) (j : ℕ) :
    intMaxSeq f α (j + 1) =
      cyclicMultipliers f α (intMaxStep f α j) ∪
        (intMaxSeq f α j).image (cyclicModulus f α (intMaxStep f α j) * ·) := by
  rw [intMaxSeq_def, intMaxSeqNat_succ, cyclicMultipliers_def, cyclicModulus_def,
    intMaxStep_def, intMaxSeq_def]

/-- Characterization `intMaxStep f α j = maxCoveringDimNat ⌊ρ_α⁻¹⌋₊ ((intMaxSeq f α j).sup id)`. -/
theorem intMaxStep_eq_maxCoveringDimNat (f : ℝ → ℝ) (α : ℝ) (j : ℕ) :
    intMaxStep f α j = maxCoveringDimNat ⌊(thresholdRadius f α)⁻¹⌋₊ ((intMaxSeq f α j).sup id) :=
  by rfl

theorem intMaxSeq_eq_intMaxSeqNat {f : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    intMaxSeq f α j = intMaxSeqNat ℓ j := by
  rw [intMaxSeq_def, hℓ, Nat.floor_natCast]

theorem intMaxStep_eq_intMaxStepNat {f : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    intMaxStep f α j = intMaxStepNat ℓ j := by
  rw [intMaxStep_def, hℓ, Nat.floor_natCast]

theorem one_mem_intMaxSeq (f : ℝ → ℝ) (α : ℝ) (j : ℕ) : 1 ∈ intMaxSeq f α j :=
  one_mem_intMaxSeqNat _ j

theorem one_le_intMaxStep (f : ℝ → ℝ) (α : ℝ) (j : ℕ) : 1 ≤ intMaxStep f α j :=
  one_le_intMaxStepNat _ j

theorem one_le_of_mem_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) : ∀ b ∈ intMaxSeq f α j, 1 ≤ b := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact one_le_of_mem_intMaxSeqNat (by omega) j

theorem card_intMaxSeq_zero (f : ℝ → ℝ) (α : ℝ) : (intMaxSeq f α 0).card = 3 := by
  rw [intMaxSeq_zero]
  decide

theorem sup_intMaxSeq_zero (f : ℝ → ℝ) (α : ℝ) : (intMaxSeq f α 0).sup id = 3 := by
  rw [intMaxSeq_zero]
  decide

/-- Cardinality recurrence `(intMaxSeq f α (j + 1)).card = (intMaxSeq f α j).card +
intMaxStep f α j` for `f ∈ 𝒲` and `0 ≤ α < 1`. -/
theorem card_intMaxSeq_succ {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (intMaxSeq f α (j + 1)).card = (intMaxSeq f α j).card + intMaxStep f α j := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact card_intMaxSeqNat_succ (by omega) j

/-- Maximum recurrence `(intMaxSeq f α (j + 1)).sup id = (intMaxSeq f α j).sup id *
cyclicModulus f α (intMaxStep f α j)` for `f ∈ 𝒲` and `0 ≤ α < 1`. -/
theorem sup_intMaxSeq_succ {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (intMaxSeq f α (j + 1)).sup id =
      (intMaxSeq f α j).sup id * cyclicModulus f α (intMaxStep f α j) := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  rw [intMaxSeq_def, sup_intMaxSeqNat_succ (by omega) j, cyclicModulus_def]
  rfl

/-- Lower bound `3 ≤ (intMaxSeq f α j).sup id` for `f ∈ 𝒲` and `0 ≤ α < 1`. -/
theorem three_le_sup_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) : 3 ≤ (intMaxSeq f α j).sup id := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact three_le_sup_intMaxSeqNat (by omega) j

/-- Step admissibility bound `cyclicModulus f α (intMaxStep f α j - 1) ≤ N_j`. -/
theorem cyclicModulus_pred_intMaxStep_le {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    cyclicModulus f α (intMaxStep f α j - 1) ≤ (intMaxSeq f α j).sup id := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  rw [cyclicModulus_def, intMaxStep_def, intMaxSeq_def]
  exact cyclicModulusNat_pred_intMaxStepNat_le (by omega) j

/-- Strict maximality bound `(intMaxSeq f α j).sup id < cyclicModulus f α (intMaxStep f α j)`. -/
theorem sup_intMaxSeq_lt_cyclicModulus {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (intMaxSeq f α j).sup id < cyclicModulus f α (intMaxStep f α j) := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  rw [intMaxSeq_def, cyclicModulus_def, intMaxStep_def]
  exact sup_intMaxSeqNat_lt_cyclicModulusNat (by omega) j

/-- Super-quadratic growth `((intMaxSeq f α j).sup id) ^ 2 < (intMaxSeq f α (j + 1)).sup id`. -/
theorem sq_sup_intMaxSeq_lt_succ {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    ((intMaxSeq f α j).sup id) ^ 2 < (intMaxSeq f α (j + 1)).sup id := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact sq_sup_intMaxSeqNat_lt_succ (by omega) j

/-- Sub-quadratic growth `(intMaxSeq f α (j + 1)).sup id < ⌊ρ_α⁻¹⌋₊ * N_j ^ 2`. -/
theorem sup_intMaxSeq_succ_lt_mul_sq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (intMaxSeq f α (j + 1)).sup id <
      ⌊(thresholdRadius f α)⁻¹⌋₊ * ((intMaxSeq f α j).sup id) ^ 2 := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact sup_intMaxSeqNat_succ_lt_mul_sq (by omega) j

/-- Doubly exponential lower bound `3 ^ (2 ^ j) ≤ (intMaxSeq f α j).sup id`. -/
theorem three_pow_two_pow_le_sup_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    3 ^ (2 ^ j) ≤ (intMaxSeq f α j).sup id := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact three_pow_two_pow_le_sup_intMaxSeqNat (by omega) j

/-- Strict power upper bound `(intMaxSeq f α j).sup id < ⌊ρ_α⁻¹⌋₊ ^ (intMaxSeq f α j).card`. -/
theorem sup_intMaxSeq_lt_pow_card {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (intMaxSeq f α j).sup id < ⌊(thresholdRadius f α)⁻¹⌋₊ ^ (intMaxSeq f α j).card := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact sup_intMaxSeqNat_lt_pow_card (by omega) j

/-- Step-dimension bound `(intMaxSeq f α j).sup id < ⌊ρ_α⁻¹⌋₊ ^ intMaxStep f α j`. -/
theorem sup_intMaxSeq_lt_pow_intMaxStep {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (intMaxSeq f α j).sup id < ⌊(thresholdRadius f α)⁻¹⌋₊ ^ intMaxStep f α j := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact sup_intMaxSeqNat_lt_pow_intMaxStepNat (by omega) j

/-- Strict monotonicity of the cardinality sequence `j ↦ (intMaxSeq f α j).card`. -/
theorem strictMono_card_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    StrictMono (fun j ↦ (intMaxSeq f α j).card) := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact strictMono_card_intMaxSeqNat (by omega)

/-- For every `n ≥ 3`, there exists `j` with `|B_j| ≤ n < |B_{j + 1}|`. -/
theorem exists_card_intMaxSeq_le_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {n : ℕ} (hn : 3 ≤ n) :
    ∃ j : ℕ, (intMaxSeq f α j).card ≤ n ∧ n < (intMaxSeq f α (j + 1)).card := by
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  exact exists_card_intMaxSeqNat_le_lt (by omega) hn

/-- For `f ∈ 𝒲`, `0 ≤ α < 1`, and `(ρ_α)⁻¹ ∈ ℕ`, every `intMaxSeq f α j` is `α`-isolating. -/
theorem isIsolating_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) (j : ℕ) :
    IsIsolating f α (intMaxSeq f α j) := by
  induction j with
  | zero =>
      rw [intMaxSeq_zero]
      exact isIsolating_one_two_three hf hα₀ hα₁
  | succ j ih =>
      rw [intMaxSeq_succ]
      exact isIsolating_cyclicMultipliers_union_image_mul hf hα₀ hα₁ hρ ih
        (one_le_intMaxStep f α j) (cyclicModulus_pred_intMaxStep_le hf hα₀ hα₁ j)

/-- Exact threshold probability `P_α(B_j) = 2 ρ_α / N_j` along `intMaxSeq`. -/
theorem thresholdProb_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) (j : ℕ) :
    thresholdProb f α (intMaxSeq f α j) =
      2 * thresholdRadius f α / (((intMaxSeq f α j).sup id : ℕ) : ℝ) :=
  thresholdProb_of_isIsolating hf hα₀ hα₁ (isIsolating_intMaxSeq hf hα₀ hα₁ hρ j)

private lemma one_lt_natCast_of_thresholdRadius_inv {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) :
    (1 : ℝ) < (ℓ : ℝ) := by
  have hℓ4 := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  exact_mod_cast (by omega : 1 < ℓ)

private lemma cast_sup_intMaxSeq_pos {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (0 : ℝ) < (((intMaxSeq f α j).sup id : ℕ) : ℝ) := by
  have h3 := three_le_sup_intMaxSeq hf hα₀ hα₁ j
  exact_mod_cast (by omega : 0 < (intMaxSeq f α j).sup id)

/-- Logarithmic lower bound `2^j * log_ℓ 3 ≤ log_ℓ N_j` for the maximal iterative sequence. -/
theorem two_pow_mul_logb_le_logb_sup_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    (2 : ℝ) ^ j * Real.logb (ℓ : ℝ) 3 ≤
      Real.logb (ℓ : ℝ) (((intMaxSeq f α j).sup id : ℕ) : ℝ) := by
  have hℓ_gt := one_lt_natCast_of_thresholdRadius_inv hf hα₀ hα₁ hℓ
  have hle : (3 : ℝ) ^ (2 ^ j : ℕ) ≤ (((intMaxSeq f α j).sup id : ℕ) : ℝ) := by
    exact_mod_cast three_pow_two_pow_le_sup_intMaxSeq hf hα₀ hα₁ j
  have hlog := Real.logb_le_logb_of_le hℓ_gt (by positivity : (0 : ℝ) < (3 : ℝ) ^ (2 ^ j : ℕ)) hle
  rwa [Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog

/-- Logarithmic upper bound `log_ℓ N_j < |B_j|` for the maximal iterative sequence. -/
theorem logb_sup_intMaxSeq_lt_card {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    Real.logb (ℓ : ℝ) (((intMaxSeq f α j).sup id : ℕ) : ℝ) < ((intMaxSeq f α j).card : ℝ) := by
  have hℓ_gt := one_lt_natCast_of_thresholdRadius_inv hf hα₀ hα₁ hℓ
  have hlt : (((intMaxSeq f α j).sup id : ℕ) : ℝ) < (ℓ : ℝ) ^ (intMaxSeq f α j).card := by
    have hnat := sup_intMaxSeq_lt_pow_card hf hα₀ hα₁ j
    rw [hℓ, Nat.floor_natCast] at hnat
    exact_mod_cast hnat
  have hlog := Real.logb_lt_logb hℓ_gt (cast_sup_intMaxSeq_pos hf hα₀ hα₁ j) hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one hℓ_gt, mul_one] at hlog

/-- Logarithmic step lower bound `log_ℓ N_j < d_j` for the maximal iterative sequence. -/
theorem logb_sup_intMaxSeq_lt_intMaxStep {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    Real.logb (ℓ : ℝ) (((intMaxSeq f α j).sup id : ℕ) : ℝ) < (intMaxStep f α j : ℝ) := by
  have hℓ_gt := one_lt_natCast_of_thresholdRadius_inv hf hα₀ hα₁ hℓ
  have hlt : (((intMaxSeq f α j).sup id : ℕ) : ℝ) < (ℓ : ℝ) ^ intMaxStep f α j := by
    have hnat := sup_intMaxSeq_lt_pow_intMaxStep hf hα₀ hα₁ j
    rw [hℓ, Nat.floor_natCast] at hnat
    exact_mod_cast hnat
  have hlog := Real.logb_lt_logb hℓ_gt (cast_sup_intMaxSeq_pos hf hα₀ hα₁ j) hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one hℓ_gt, mul_one] at hlog

/-- Lower recurrence `2 * log_ℓ N_j < log_ℓ N_{j + 1}` along `intMaxSeq`. -/
theorem two_mul_logb_sup_intMaxSeq_lt_succ {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    2 * Real.logb (ℓ : ℝ) (((intMaxSeq f α j).sup id : ℕ) : ℝ) <
      Real.logb (ℓ : ℝ) (((intMaxSeq f α (j + 1)).sup id : ℕ) : ℝ) := by
  have hℓ_gt := one_lt_natCast_of_thresholdRadius_inv hf hα₀ hα₁ hℓ
  have hN_pos := cast_sup_intMaxSeq_pos hf hα₀ hα₁ j
  have hlt : (((intMaxSeq f α j).sup id : ℕ) : ℝ) ^ 2 <
      (((intMaxSeq f α (j + 1)).sup id : ℕ) : ℝ) := by
    exact_mod_cast sq_sup_intMaxSeq_lt_succ hf hα₀ hα₁ j
  have hlog := Real.logb_lt_logb hℓ_gt (pow_pos hN_pos 2) hlt
  rwa [Real.logb_pow, Nat.cast_ofNat] at hlog

/-- Upper recurrence `log_ℓ N_{j + 1} < 2 * log_ℓ N_j + 1` along `intMaxSeq`. -/
theorem logb_sup_intMaxSeq_succ_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    Real.logb (ℓ : ℝ) (((intMaxSeq f α (j + 1)).sup id : ℕ) : ℝ) <
      2 * Real.logb (ℓ : ℝ) (((intMaxSeq f α j).sup id : ℕ) : ℝ) + 1 := by
  have hℓ_gt := one_lt_natCast_of_thresholdRadius_inv hf hα₀ hα₁ hℓ
  have hN_pos := cast_sup_intMaxSeq_pos hf hα₀ hα₁ j
  have hN1_pos := cast_sup_intMaxSeq_pos hf hα₀ hα₁ (j + 1)
  have hlt : (((intMaxSeq f α (j + 1)).sup id : ℕ) : ℝ) <
      (ℓ : ℝ) * (((intMaxSeq f α j).sup id : ℕ) : ℝ) ^ 2 := by
    have hnat := sup_intMaxSeq_succ_lt_mul_sq hf hα₀ hα₁ j
    rw [hℓ, Nat.floor_natCast] at hnat
    exact_mod_cast hnat
  have hlog := Real.logb_lt_logb hℓ_gt hN1_pos hlt
  rw [Real.logb_mul (by positivity) (pow_ne_zero 2 hN_pos.ne'), Real.logb_self_eq_one hℓ_gt,
    Real.logb_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma prod_range_le_one {g : ℕ → ℝ} (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i ≤ 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, g i ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ]
      exact (mul_le_mul_of_nonneg_right ih (h0 n)).trans (by simpa using h1 n)

/-- Exact step-loss finite product identity along `intMaxSeq`:
`ρ_α ^ (-|B_j|) * P_α(B_j)` equals
`(2 ℓ^2 / 3) * ((ℓ - 1) / (ℓ - 2))^j * ∏_{i < j} (1 + ℓ^{-d_i} / (ℓ - 2))⁻¹`. -/
theorem thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ))
    (j : ℕ) :
    (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card * thresholdProb f α (intMaxSeq f α j) =
      (2 * (ℓ : ℝ) ^ 2 / 3) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ j *
        ∏ i ∈ Finset.range j, (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ) := ⟨ℓ, by omega, hℓ⟩
  induction j with
  | zero =>
      rw [card_intMaxSeq_zero, intMaxSeq_zero,
        thresholdRadius_inv_pow_three_mul_thresholdProb_one_two_three hf hα₀ hα₁, hℓ]
      simp
  | succ j ih =>
      have hB_iso := isIsolating_intMaxSeq hf hα₀ hα₁ hρ j
      have hd1 := one_le_intMaxStep f α j
      have hd_le := cyclicModulus_pred_intMaxStep_le hf hα₀ hα₁ j
      have hstep := thresholdRadius_inv_pow_mul_thresholdProb_step hf hα₀ hα₁ hℓ hB_iso hd1 hd_le
      have hpow1 : (thresholdRadius f α)⁻¹ ^ ((intMaxSeq f α j).card + intMaxStep f α j) =
          (ℓ : ℝ) ^ ((intMaxSeq f α j).card + intMaxStep f α j) := by rw [hℓ]
      have hpow2 : (ℓ : ℝ) ^ (intMaxSeq f α j).card =
          (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card := by rw [hℓ]
      have hfac := div_sub_two_add_inv_eq (by linarith : (2 : ℝ) < (ℓ : ℝ))
        (pow_pos (by linarith : (0 : ℝ) < (ℓ : ℝ)) (intMaxStep f α j))
      rw [card_intMaxSeq_succ hf hα₀ hα₁ j, intMaxSeq_succ, hpow1, hstep, hpow2, ih, hfac,
        Finset.prod_range_succ, pow_succ]
      ring

/-- Upper bound `ρ_α ^ (-|B_j|) * P_α(B_j) ≤ (2 ℓ^2 / 3) * ((ℓ - 1) / (ℓ - 2))^j` along
`intMaxSeq`. -/
theorem thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq_le {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card * thresholdProb f α (intMaxSeq f α j) ≤
      (2 * (ℓ : ℝ) ^ 2 / 3) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ j := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hprod_le :
      ∏ i ∈ Finset.range j, (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ ≤ 1 :=
    prod_range_le_one (fun i ↦ (inv_one_add_div_pos (by linarith) (by positivity)).le)
      (fun i ↦ (inv_one_add_div_lt_one (by linarith) (by positivity)).le) j
  have hpref_nonneg :
      0 ≤ (2 * (ℓ : ℝ) ^ 2 / 3) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ j := by
    have h1 : 0 ≤ ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) := by
      have : 0 < (ℓ : ℝ) - 2 := by linarith
      have : 0 ≤ (ℓ : ℝ) - 1 := by linarith
      positivity
    positivity
  rw [thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq hf hα₀ hα₁ hℓ j]
  simpa using mul_le_mul_of_nonneg_left hprod_le hpref_nonneg

/-- Strict upper bound `ρ_α ^ (-|B_j|) * P_α(B_j) < (2 ℓ^2 / 3) * ((ℓ - 1) / (ℓ - 2))^j` for
every positive index `1 ≤ j`. -/
theorem thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq_lt {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) {j : ℕ} (hj : 1 ≤ j) :
    (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card * thresholdProb f α (intMaxSeq f α j) <
      (2 * (ℓ : ℝ) ^ 2 / 3) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ j := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hprod_le :
      ∏ i ∈ Finset.range k, (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ ≤ 1 :=
    prod_range_le_one (fun i ↦ (inv_one_add_div_pos (by linarith) (by positivity)).le)
      (fun i ↦ (inv_one_add_div_lt_one (by linarith) (by positivity)).le) k
  have hprod_pos :
      0 < ∏ i ∈ Finset.range k, (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_one_add_div_pos (by linarith) (by positivity)
  have hlast_lt : (1 + ((ℓ : ℝ) ^ intMaxStep f α k)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ < 1 :=
    inv_one_add_div_lt_one (by linarith) (by positivity)
  have hprod_lt :
      ∏ i ∈ Finset.range (k + 1),
          (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ < 1 := by
    rw [Finset.prod_range_succ]
    calc
      (∏ i ∈ Finset.range k, (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹) *
          (1 + ((ℓ : ℝ) ^ intMaxStep f α k)⁻¹ / ((ℓ : ℝ) - 2))⁻¹
          < (∏ i ∈ Finset.range k,
              (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹) * 1 :=
            mul_lt_mul_of_pos_left hlast_lt hprod_pos
      _ ≤ 1 := by simpa using hprod_le
  have hpref_pos :
      0 < (2 * (ℓ : ℝ) ^ 2 / 3) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ (k + 1) := by
    have h1 : 0 < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) := div_pos (by linarith) (by linarith)
    positivity
  rw [thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq hf hα₀ hα₁ hℓ (k + 1)]
  simpa using mul_lt_mul_of_pos_left hprod_lt hpref_pos

/-- Base-`ℓ` logarithmic identity along `intMaxSeq`:
`log_ℓ (ρ_α ^ (-|B_j|) * P_α(B_j)) = |B_j| - log_ℓ N_j + log_ℓ (2 / ℓ)`. -/
theorem logb_thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    Real.logb (ℓ : ℝ)
        ((thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
          thresholdProb f α (intMaxSeq f α j)) =
      ((intMaxSeq f α j).card : ℝ) -
        Real.logb (ℓ : ℝ) (((intMaxSeq f α j).sup id : ℕ) : ℝ) +
        Real.logb (ℓ : ℝ) (2 / (ℓ : ℝ)) := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hN_pos := cast_sup_intMaxSeq_pos hf hα₀ hα₁ j
  have hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ) := ⟨ℓ, by omega, hℓ⟩
  have hρ_eq : thresholdRadius f α = ((ℓ : ℝ))⁻¹ := by
    rw [← inv_inv (thresholdRadius f α), hℓ]
  have hval : (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
      thresholdProb f α (intMaxSeq f α j) =
      ((ℓ : ℝ) ^ (intMaxSeq f α j).card * (2 / (ℓ : ℝ))) /
        (((intMaxSeq f α j).sup id : ℕ) : ℝ) := by
    rw [thresholdProb_intMaxSeq hf hα₀ hα₁ hρ j, hℓ, hρ_eq]
    ring
  rw [hval, Real.logb_div (by positivity) hN_pos.ne',
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one hℓ_gt, mul_one]
  ring

/-! ### Section 4, Proposition 4.2: Reciprocal-integer polynomial-times-exponential bound -/

/-- For every `n ≥ 3`, interpolating between `|B_j| ≤ n < |B_{j + 1}|` produces an `α`-isolating
set `A` of cardinality `n` satisfying
`ρ_α⁻ⁿ P_α(A) < (2 ℓ^2 / 3) * ((ℓ - 1) / (ℓ - 2)) ^ (j + 1)`. -/
theorem exists_isIsolating_card_eq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ))
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ j : ℕ, ∃ A : Finset ℕ, IsIsolating f α A ∧ A.card = n ∧ (intMaxSeq f α j).card ≤ n ∧
      (thresholdRadius f α)⁻¹ ^ n * thresholdProb f α A <
        (2 * (ℓ : ℝ) ^ 2 / 3) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ (j + 1) := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ) := ⟨ℓ, by omega, hℓ⟩
  have hr_gt : 1 < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) := by
    rw [one_lt_div (by linarith)]
    linarith
  obtain ⟨j, hj_le, hj_lt⟩ := exists_card_intMaxSeq_le_lt hf hα₀ hα₁ hn
  rcases eq_or_lt_of_le hj_le with heq | hlt
  · refine ⟨j, intMaxSeq f α j, isIsolating_intMaxSeq hf hα₀ hα₁ hρ j, heq, hj_le, ?_⟩
    rw [← heq]
    have hle := thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq_le hf hα₀ hα₁ hℓ j
    have hpow_lt : (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ j <
        (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ (j + 1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos (by linarith) j) hr_gt
    have hpref_pos : (0 : ℝ) < 2 * (ℓ : ℝ) ^ 2 / 3 := by positivity
    exact hle.trans_lt (mul_lt_mul_of_pos_left hpow_lt hpref_pos)
  · set d : ℕ := n - (intMaxSeq f α j).card
    have hd1 : 1 ≤ d := by omega
    have hd_lt_step : d < intMaxStep f α j := by
      rw [card_intMaxSeq_succ hf hα₀ hα₁ j] at hj_lt
      omega
    have hd_pred_le : d - 1 ≤ intMaxStep f α j - 1 := by omega
    have hmod_le : cyclicModulus f α (d - 1) ≤ (intMaxSeq f α j).sup id :=
      ((strictMono_cyclicModulus hf hα₀ hα₁).monotone hd_pred_le).trans
        (cyclicModulus_pred_intMaxStep_le hf hα₀ hα₁ j)
    have hB_iso := isIsolating_intMaxSeq hf hα₀ hα₁ hρ j
    set A : Finset ℕ :=
      cyclicMultipliers f α d ∪ (intMaxSeq f α j).image (cyclicModulus f α d * ·)
    have hA_iso := isIsolating_cyclicMultipliers_union_image_mul hf hα₀ hα₁ hρ hB_iso hd1 hmod_le
    have hA_card : A.card = n := by
      rw [card_cyclicMultipliers_union_image_mul hf hα₀ hα₁ hd1 hB_iso.one_le]
      omega
    have hstep_lt := thresholdRadius_inv_pow_mul_thresholdProb_step_lt hf hα₀ hα₁ hℓ hB_iso hd1
      hmod_le
    have hB_le := thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq_le hf hα₀ hα₁ hℓ j
    have hcard_sum : (intMaxSeq f α j).card + d = n := by omega
    have hpow_n : (thresholdRadius f α)⁻¹ ^ n = (ℓ : ℝ) ^ ((intMaxSeq f α j).card + d) := by
      rw [hℓ, hcard_sum]
    have hpow_B : (ℓ : ℝ) ^ (intMaxSeq f α j).card =
        (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card := by rw [hℓ]
    refine ⟨j, A, hA_iso, hA_card, hj_le, ?_⟩
    rw [hpow_n]
    refine hstep_lt.trans_le ?_
    rw [hpow_B]
    have hmul := mul_le_mul_of_nonneg_right hB_le (by positivity :
      0 ≤ ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2))
    refine hmul.trans_eq ?_
    rw [pow_succ]
    ring

/-- Reciprocal-integer polynomial-times-exponential upper bound: for `f ∈ 𝒲`, `0 ≤ α < 1`, and
`(ρ_α)⁻¹ = ℓ` (`ℓ : ℕ`), there exists `C > 0` such that
`F_α(n) ≤ C * n ^ log_2((1 - ρ_α) / (1 - 2 ρ_α)) * ρ_α^n` for every `n ≥ 1`. -/
theorem exists_minThresholdProb_le_of_inv_eq_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ}
    (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤
        C * (n : ℝ) ^ Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
          thresholdRadius f α ^ n := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  set r : ℝ := ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)
  have hr_gt : 1 < r := by
    dsimp only [r]
    rw [one_lt_div (by linarith)]
    linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  set p : ℝ := Real.logb 2 r
  have hp_pos : 0 < p := Real.logb_pos (by norm_num) hr_gt
  have hp_eq : Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) = p := by
    rw [one_sub_thresholdRadius_div_eq hf hα₀ hα₁ hℓ]
  set K : ℝ := Real.logb 3 (ℓ : ℝ)
  have hK_gt : 1 < K := by
    dsimp only [K]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith)
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt
  have hKp_gt : 1 < K ^ p := Real.one_lt_rpow hK_gt hp_pos
  have hKp_pos : 0 < K ^ p := zero_lt_one.trans hKp_gt
  set C : ℝ := (ℓ : ℝ) ^ 2 * r * K ^ p
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  rw [hp_eq]
  have hinv_cancel (k : ℕ) : (thresholdRadius f α)⁻¹ ^ k * thresholdRadius f α ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow]
  rcases lt_or_ge n 3 with hn3 | hn3
  · have hprob_le : minThresholdProb f α n ≤ 1 := minThresholdProb_le_one f α n
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnp_ge : 1 ≤ (n : ℝ) ^ p := Real.one_le_rpow hn_real hp_pos.le
    have hℓ_pow_le : (ℓ : ℝ) ^ n ≤ (ℓ : ℝ) ^ 2 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hC_ge : (ℓ : ℝ) ^ 2 ≤ C * (n : ℝ) ^ p := by
      have h1 : 1 ≤ r * K ^ p * (n : ℝ) ^ p := by
        have h12 : 1 ≤ r * K ^ p := one_le_mul_of_one_le_of_one_le hr_gt.le hKp_gt.le
        exact one_le_mul_of_one_le_of_one_le h12 hnp_ge
      calc
        (ℓ : ℝ) ^ 2 = (ℓ : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (ℓ : ℝ) ^ 2 * (r * K ^ p * (n : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * (n : ℝ) ^ p := by
            dsimp only [C]
            ring
    calc
      minThresholdProb f α n ≤ 1 := hprob_le
      _ = (thresholdRadius f α)⁻¹ ^ n * thresholdRadius f α ^ n := (hinv_cancel n).symm
      _ = (ℓ : ℝ) ^ n * thresholdRadius f α ^ n := by rw [hℓ]
      _ ≤ (ℓ : ℝ) ^ 2 * thresholdRadius f α ^ n :=
          mul_le_mul_of_nonneg_right hℓ_pow_le (by positivity)
      _ ≤ (C * (n : ℝ) ^ p) * thresholdRadius f α ^ n :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · obtain ⟨j, A, hA_iso, hA_card, hj_card, hprob_lt⟩ :=
      exists_isIsolating_card_eq hf hα₀ hα₁ hℓ hn3
    have hpow_nat : 3 ^ (2 ^ j) < ℓ ^ n := by
      have h1 : 3 ^ (2 ^ j) ≤ (intMaxSeq f α j).sup id :=
        three_pow_two_pow_le_sup_intMaxSeq hf hα₀ hα₁ j
      have h2 : (intMaxSeq f α j).sup id < ℓ ^ (intMaxSeq f α j).card := by
        have := sup_intMaxSeq_lt_pow_card hf hα₀ hα₁ j
        rwa [hℓ, Nat.floor_natCast] at this
      have h3 : ℓ ^ (intMaxSeq f α j).card ≤ ℓ ^ n :=
        Nat.pow_le_pow_right (by omega) hj_card
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    have h2j_lt : (2 : ℝ) ^ j < K * (n : ℝ) := by
      have h := logb_lt_of_nat_pow_lt (by omega : 1 < 3) hpow_nat
      simpa [K] using h
    have hr_pow_eq : r ^ j = ((2 : ℝ) ^ j) ^ p := by
      have h2_eq : (2 : ℝ) ^ p = r := Real.rpow_logb (by norm_num) (by norm_num) hr_pos
      calc
        r ^ j = r ^ (j : ℝ) := (Real.rpow_natCast r j).symm
        _ = ((2 : ℝ) ^ p) ^ (j : ℝ) := by rw [h2_eq]
        _ = (2 : ℝ) ^ (p * (j : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ ((j : ℝ) * p) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ (j : ℝ)) ^ p := Real.rpow_mul (by norm_num) (j : ℝ) p
        _ = ((2 : ℝ) ^ j) ^ p := by rw [Real.rpow_natCast]
    have hr_pow_le : r ^ j ≤ K ^ p * (n : ℝ) ^ p := by
      rw [hr_pow_eq, ← Real.mul_rpow hK_pos.le (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (by positivity) h2j_lt.le hp_pos.le
    have hr_succ_le : r ^ (j + 1) ≤ (r * K ^ p) * (n : ℝ) ^ p := by
      rw [pow_succ']
      calc
        r * r ^ j ≤ r * (K ^ p * (n : ℝ) ^ p) := mul_le_mul_of_nonneg_left hr_pow_le hr_pos.le
        _ = (r * K ^ p) * (n : ℝ) ^ p := by ring
    have hmin_scaled : (thresholdRadius f α)⁻¹ ^ n * minThresholdProb f α n ≤
        C * (n : ℝ) ^ p := by
      have hmin_le := minThresholdProb_le_thresholdProb (f := f) (α := α) hA_iso.one_le hA_card
      have h1 : (thresholdRadius f α)⁻¹ ^ n * minThresholdProb f α n ≤
          (thresholdRadius f α)⁻¹ ^ n * thresholdProb f α A :=
        mul_le_mul_of_nonneg_left hmin_le (by positivity)
      have h2 : (2 * (ℓ : ℝ) ^ 2 / 3) * r ^ (j + 1) ≤
          (2 * (ℓ : ℝ) ^ 2 / 3) * ((r * K ^ p) * (n : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left hr_succ_le (by positivity)
      have h3 : (2 * (ℓ : ℝ) ^ 2 / 3) * ((r * K ^ p) * (n : ℝ) ^ p) ≤ C * (n : ℝ) ^ p := by
        have h23 : 2 * (ℓ : ℝ) ^ 2 / 3 ≤ (ℓ : ℝ) ^ 2 := by nlinarith
        have hrKn : 0 ≤ (r * K ^ p) * (n : ℝ) ^ p := by positivity
        calc
          (2 * (ℓ : ℝ) ^ 2 / 3) * ((r * K ^ p) * (n : ℝ) ^ p)
              ≤ (ℓ : ℝ) ^ 2 * ((r * K ^ p) * (n : ℝ) ^ p) :=
                mul_le_mul_of_nonneg_right h23 hrKn
          _ = C * (n : ℝ) ^ p := by
                dsimp only [C]
                ring
      exact (h1.trans hprob_lt.le).trans (h2.trans h3)
    calc
      minThresholdProb f α n
          = 1 * minThresholdProb f α n := (one_mul _).symm
      _ = ((thresholdRadius f α)⁻¹ ^ n * thresholdRadius f α ^ n) * minThresholdProb f α n := by
            rw [hinv_cancel n]
      _ = ((thresholdRadius f α)⁻¹ ^ n * minThresholdProb f α n) * thresholdRadius f α ^ n := by
            ring
      _ ≤ (C * (n : ℝ) ^ p) * thresholdRadius f α ^ n :=
          mul_le_mul_of_nonneg_right hmin_scaled (by positivity)

/-- Reciprocal-integer polynomial-times-exponential upper bound under
`∃ m : ℕ, 1 ≤ m ∧ ρ_α⁻¹ = m`. -/
theorem exists_minThresholdProb_le_of_inv_mem_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤
        C * (n : ℝ) ^ Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
          thresholdRadius f α ^ n := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  exact exists_minThresholdProb_le_of_inv_eq_natCast hf hα₀ hα₁ hℓ

/-- Unqualified `ℕ` variant of `exists_minThresholdProb_le_of_inv_mem_natCast`. -/
theorem exists_minThresholdProb_le_of_inv_mem_natCast' {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤
        C * (n : ℝ) ^ Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
          thresholdRadius f α ^ n := by
  obtain ⟨ℓ, hℓ⟩ := hρ
  exact exists_minThresholdProb_le_of_inv_eq_natCast hf hα₀ hα₁ hℓ

/-- Equivalent `α = f (1 / m)` (`4 ≤ m`) form of the reciprocal-integer upper bound. -/
theorem exists_minThresholdProb_le_of_eq_apply_one_div {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} (hm : 4 ≤ m)
    (hα : α = f (1 / (m : ℝ))) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤
        C * (n : ℝ) ^ Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
          thresholdRadius f α ^ n :=
  exists_minThresholdProb_le_of_inv_eq_natCast hf hα₀ hα₁
    ((thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr ⟨hm, hα⟩)

/-- Explicit `(m : ℝ)⁻¹` form of `exists_minThresholdProb_le_of_eq_apply_one_div`. -/
theorem exists_minThresholdProb_le_inv_pow_of_eq_apply_one_div {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} (hm : 4 ≤ m)
    (hα : α = f (1 / (m : ℝ))) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤
        C * (n : ℝ) ^ Real.logb 2 (((m : ℝ) - 1) / ((m : ℝ) - 2)) * ((m : ℝ)⁻¹) ^ n := by
  have hm_inv : (thresholdRadius f α)⁻¹ = (m : ℝ) :=
    (thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr ⟨hm, hα⟩
  have hρ_eq : thresholdRadius f α = (m : ℝ)⁻¹ := by
    rw [← inv_inv (thresholdRadius f α), hm_inv]
  obtain ⟨C, hC, hbound⟩ := exists_minThresholdProb_le_of_inv_eq_natCast hf hα₀ hα₁ hm_inv
  refine ⟨C, hC, fun n hn ↦ (hbound n hn).trans_eq ?_⟩
  rw [one_sub_thresholdRadius_div_eq hf hα₀ hα₁ hm_inv, hρ_eq]

/-- Cosine sign-correlation specialization (`α = 0`, `ρ_0 = 1 / 4`): there exists `C > 0` such that
`F_0(n) ≤ C * n ^ log_2 (3 / 2) * (1 / 4) ^ n` for every `n ≥ 1`. -/
theorem exists_minThresholdProb_cosineWave_zero_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb cosineWave 0 n ≤
        C * (n : ℝ) ^ Real.logb 2 (3 / 2) * (1 / 4 : ℝ) ^ n := by
  have hα₀ : (0 : ℝ) ≤ 0 := le_rfl
  have hα₁ : (0 : ℝ) < 1 := zero_lt_one
  have h4 : (thresholdRadius cosineWave 0)⁻¹ = ((4 : ℕ) : ℝ) := by
    rw [thresholdRadius_cosineWave_zero]
    norm_num
  obtain ⟨C, hC, hbound⟩ :=
    exists_minThresholdProb_le_of_inv_eq_natCast isAntipodalWave_cosineWave hα₀ hα₁ h4
  refine ⟨C, hC, fun n hn ↦ (hbound n hn).trans_eq ?_⟩
  rw [thresholdRadius_cosineWave_zero]
  norm_num

end Papers.arxiv_2610_38135
