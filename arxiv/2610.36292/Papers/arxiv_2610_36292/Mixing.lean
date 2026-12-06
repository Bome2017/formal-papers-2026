module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. L. O'Neil, F. M. Tangerman, J. J. P.
   Veerman, "Complete Expanding Interval Maps are Mixing", arXiv:2610.36292v1,
   https://arxiv.org/abs/2610.36292v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Papers.arxiv_2610_36292.InvariantMeasure
public import Papers.arxiv_2610_36292.PiecewiseEquicontinuous

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted Transfer Operators, Equicontinuity, and Mixing of Complete Expanding Interval Maps

This module completes the formalization of the elementary mixing proof for complete expanding
interval maps (CEIMs) on `[0, 1]`, under standard Lean axioms: normalized branch weights and
weighted transfer operators, uniform `ℓ¹` Lipschitz continuity of branch weights,
jump-plus-continuous decomposition and uniform equicontinuity under weighted transfer iterates,
uniform `supNorm` decay on zero-integral continuous-plus-jump observables, and interval/strong
mixing of every CEIM with respect to any absolutely continuous invariant probability measure.

## Main declarations

* `Papers.arxiv_2610_36292.FundamentalPartition.branchWeight`, `weightedTransferOp`,
  `tsum_branchWeight`, `supNorm_weightedTransferOp_le`, `weightedTransferOp_comp`.
* `Papers.arxiv_2610_36292.FundamentalPartition.weightLipConst`, `weightModulus`,
  `exists_modulus_branchWeight`.
* `Papers.arxiv_2610_36292.FundamentalPartition.weightedJumpPart`, `weightedContPart`,
  `exists_modulus_weightedContPart`, `isPiecewiseEquicontinuous_weightedTransferOp`.
* `Papers.arxiv_2610_36292.FundamentalPartition.tendsto_supNorm_iterate_transferOp_zero`,
  `tendstoUniformly_iterate_transferOp_zero`.
* `Papers.arxiv_2610_36292.IsIntervalMixing`, `isIntervalMixing_iff_isStronglyMixing`,
  `isIntervalMixing_of_isCEIM`, `isStronglyMixing_of_isCEIM`,
  `IsCEIM.isIntervalMixing_invariantMeasure`, `IsCEIM.isStronglyMixing_invariantMeasure`.

## Source correspondence

* `defn:mix-mixing` (`Mixing.tex`, lines 138–144): `IsIntervalMixing`,
  `isIntervalMixing_iff_isStronglyMixing`.
* `eq:weighted` (`Mixing.tex`, lines 191–210): `FundamentalPartition.branchWeight`,
  `tsum_branchWeight`, `weightedTransferOp`, `supNorm_weightedTransferOp_le`,
  `weightedTransferOp_comp`.
* `lem:weights-ratio` (`Mixing.tex`, lines 213–247): `FundamentalPartition.weightLipConst`,
  `weightModulus`, `exists_modulus_branchWeight`.
* `prop:mix-modulus` (`Mixing.tex`, lines 274–296): `FundamentalPartition.weightedJumpPart`,
  `weightedContPart`, `exists_modulus_weightedContPart`,
  `isPiecewiseEquicontinuous_weightedTransferOp`.
* `prop:mix-decay` (`Mixing.tex`, lines 299–330):
  `FundamentalPartition.tendsto_supNorm_iterate_transferOp_zero`,
  `tendstoUniformly_iterate_transferOp_zero`.
* `thm:mix-mixing` (`Mixing.tex`, lines 333–355): `isIntervalMixing_of_isCEIM`,
  `isStronglyMixing_of_isCEIM`, `IsCEIM.isIntervalMixing_invariantMeasure`,
  `IsCEIM.isStronglyMixing_invariantMeasure`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology UniformConvergence

namespace Papers.arxiv_2610_36292

private theorem abs_tsum_le_of_le {α : Type*} {f g : α → ℝ} (hg : Summable g)
    (hle : ∀ a, |f a| ≤ g a) : Summable f ∧ |∑' a, f a| ≤ ∑' a, g a := by
  have hf : Summable f := Summable.of_norm_bounded hg fun a ↦ Real.norm_eq_abs (f a) ▸ hle a
  refine ⟨hf, ?_⟩; rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hf.norm).trans
    (hf.norm.tsum_le_tsum (fun a ↦ Real.norm_eq_abs (f a) ▸ hle a) hg)
private theorem eVariationOn_const_mul_univ_le (α : ℝ) (f : unitInterval → ℝ) :
    eVariationOn (fun y ↦ α * f y) Set.univ ≤ ENNReal.ofReal |α| * eVariationOn f Set.univ := by
  let C : ℝ≥0 := ⟨|α|, abs_nonneg α⟩
  have hlip : LipschitzWith C (fun t : ℝ ↦ α * t) := LipschitzWith.of_dist_le_mul fun u v ↦ by
    change dist (α * u) (α * v) ≤ |α| * dist u v; simp [Real.dist_eq, ← mul_sub, abs_mul]
  rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg α)]
  exact hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
private theorem eVariationOn_add_univ_le (f g : unitInterval → ℝ) :
    eVariationOn (f + g) Set.univ ≤ eVariationOn f Set.univ + eVariationOn g Set.univ := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_add_distrib.trans_le (add_le_add (eVariationOn.sum_le hu hus)
      (eVariationOn.sum_le hu hus)))
  simp only [Pi.add_apply, edist_dist, Real.dist_eq, add_sub_add_comm]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
private theorem eVariationOn_finset_sum_univ_le {α : Type*} (s : Finset α)
    (F : α → unitInterval → ℝ) :
    eVariationOn (fun x ↦ ∑ i ∈ s, F i x) Set.univ ≤ ∑ i ∈ s, eVariationOn (F i) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((fun _ : unitInterval ↦ (0 : ℝ)) '' Set.univ).Subsingleton := by
      rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩; rfl
    simp [eVariationOn.constant_on h0]
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha]
    exact (eVariationOn_add_univ_le _ _).trans (add_le_add le_rfl ih)
private theorem isPiecewiseConstant_finset_sum_univ {α : Type*} (s : Finset α)
    (F : α → unitInterval → ℝ) (hF : ∀ i ∈ s, IsPiecewiseConstant (F i)) :
    IsPiecewiseConstant (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPiecewiseConstant.zero
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x :=
      funext fun x ↦ Finset.sum_insert ha
    exact hEq ▸ (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
private theorem isBounded_finset_sum {α : Type*} (s : Finset α) (F : α → unitInterval → ℝ)
    (hF : ∀ i ∈ s, IsBounded (F i)) : IsBounded (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsBounded.const 0
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x :=
      funext fun x ↦ Finset.sum_insert ha
    exact hEq ▸ (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
private theorem isUniformlyEquicontinuous_add {f g : ℕ → unitInterval → ℝ}
    (hf : IsUniformlyEquicontinuous f) (hg : IsUniformlyEquicontinuous g) :
    IsUniformlyEquicontinuous (fun n y ↦ f n y + g n y) := by
  rw [isUniformlyEquicontinuous_iff] at hf hg ⊢; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun n x y hxy ↦ ?_⟩; rw [add_sub_add_comm]
  linarith [abs_add_le (f n y - f n x) (g n y - g n x),
    hδ₁ n x y (hxy.trans_le (min_le_left _ _)), hδ₂ n x y (hxy.trans_le (min_le_right _ _))]
private theorem isUniformlyEquicontinuous_of_lip {f : ℕ → unitInterval → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ (n : ℕ) (x y : unitInterval), |f n y - f n x| ≤ L * |(y : ℝ) - (x : ℝ)|) :
    IsUniformlyEquicontinuous f := by
  rw [isUniformlyEquicontinuous_iff]; intro ε hε; have hM : 0 < L + 1 := by linarith
  refine ⟨ε / (L + 1), div_pos hε hM, fun n x y hxy ↦ ?_⟩
  exact (hlip n x y).trans_lt ((mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hxy hM).trans_eq (mul_div_cancel₀ ε hM.ne')))
private theorem abs_supNorm_sub_supNorm_le {f g : unitInterval → ℝ}
    (hf : IsBounded f) (hg : IsBounded g) : |supNorm f - supNorm g| ≤ supNorm (f - g) := by
  have h1 : supNorm f ≤ supNorm (f - g) + supNorm g :=
    (congrArg supNorm (show f = (f - g) + g by ext x; simp)).le.trans
      (supNorm_add_le (hf.sub hg) hg)
  have h2 : supNorm g ≤ supNorm (f - g) + supNorm f :=
    (congrArg supNorm (show g = -(f - g) + f by ext x; simp)).le.trans
      ((supNorm_add_le (hf.sub hg).neg hf).trans_eq (by rw [supNorm_neg]))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace FundamentalPartition
variable {T : unitInterval → unitInterval} {ι : Type*}

/-! ### Normalized branch weights and weighted transfer operator -/

section WeightedTransfer
variable [Countable ι] (P : FundamentalPartition T ι)

/-- Normalized `n`-th level branch weight. -/
@[nolint defsWithUnderscore]
noncomputable def branchWeight (n : ℕ) (w : Fin n → ι) (y : unitInterval) : ℝ :=
  (P.invariantDensity (P.nthInvBranch n w y) / P.invariantDensity y) * P.nthInvJac n w y

/-- Definitional unfolding of `FundamentalPartition.branchWeight`. -/
theorem branchWeight_def (n : ℕ) (w : Fin n → ι) (y : unitInterval) : P.branchWeight n w y =
    (P.invariantDensity (P.nthInvBranch n w y) / P.invariantDensity y) * P.nthInvJac n w y := by rfl

/-- Pointwise evaluation formula for `FundamentalPartition.branchWeight`. -/
theorem branchWeight_apply (n : ℕ) (w : Fin n → ι) (y : unitInterval) : P.branchWeight n w y =
    (P.invariantDensity (P.nthInvBranch n w y) / P.invariantDensity y) * P.nthInvJac n w y := by rfl

/-- At level `0`, the unique branch weight is identically `1`. -/
@[simp, grind =]
theorem branchWeight_zero (w : Fin 0 → ι) (y : unitInterval) : P.branchWeight 0 w y = 1 := by
  have h := congrFun (P.nthTransferOp_zero (fun _ ↦ 1)) y
  rw [P.nthTransferOp_apply, tsum_fintype, Finset.univ_unique] at h
  have hjac : P.nthInvJac 0 w y = 1 := by simpa [Subsingleton.elim w default] using h
  rw [P.branchWeight_apply, P.nthInvBranch_zero, div_self (P.invariantDensity_pos y).ne', hjac,
    mul_one]

/-- Strict positivity of every normalized branch weight `P.branchWeight n w y`. -/
theorem branchWeight_pos (n : ℕ) (w : Fin n → ι) (y : unitInterval) : 0 < P.branchWeight n w y :=
  mul_pos (div_pos (P.invariantDensity_pos _) (P.invariantDensity_pos y)) (P.nthInvJac_pos n w y)

/-- Nonnegativity of every normalized branch weight `P.branchWeight n w y`. -/
theorem branchWeight_nonneg (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    0 ≤ P.branchWeight n w y := (P.branchWeight_pos n w y).le

/-- Continuity of `P.branchWeight n w` on `unitInterval`. -/
@[fun_prop]
theorem continuous_branchWeight (n : ℕ) (w : Fin n → ι) : Continuous (P.branchWeight n w) :=
  ((P.invariantDensity.continuous.comp (P.continuous_nthInvBranch n w)).div
    P.invariantDensity.continuous fun y ↦ (P.invariantDensity_pos y).ne').mul
    (P.continuous_nthInvJac n w)

private theorem invariantDensity_div_bounds (x y : unitInterval) :
    (P.distortionConst ^ 2)⁻¹ ≤ P.invariantDensity x / P.invariantDensity y ∧
      P.invariantDensity x / P.invariantDensity y ≤ P.distortionConst ^ 2 := by
  have hD := P.distortionConst_pos
  have hx := P.invariantDensity_bounds x; have hy := P.invariantDensity_bounds y
  refine ⟨(le_div_iff₀ (P.invariantDensity_pos y)).mpr ?_,
    (div_le_iff₀ (P.invariantDensity_pos y)).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.mpr (sq_nonneg _))).trans
      ((by field_simp [hD.ne'] :
        (P.distortionConst ^ 2)⁻¹ * P.distortionConst = P.distortionConst⁻¹).le.trans hx.1)
  · exact hx.2.trans ((by field_simp [hD.ne'] :
        P.distortionConst = P.distortionConst ^ 2 * P.distortionConst⁻¹).le.trans
      (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg _)))

/-- Uniform exponential upper bound on `P.branchWeight n w y`. -/
theorem branchWeight_le (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    P.branchWeight n w y ≤ P.distortionConst ^ 2 * (P.expConst * P.expRate ^ n)⁻¹ := by
  rw [P.branchWeight_apply]
  have hjac : P.nthInvJac n w y ≤ (P.expConst * P.expRate ^ n)⁻¹ := P.nthInvJac_apply n w y ▸
    inv_anti₀ (mul_pos P.expConst_pos (pow_pos P.expRate_pos n))
      (P.expConst_mul_pow_le_abs_derivWithin_nthBranchMap n w
        (P.nthInvBranch_mem_nthInterval n w y))
  exact mul_le_mul (P.invariantDensity_div_bounds _ y).2 hjac
    (P.nthInvJac_nonneg n w y) (sq_nonneg _)

/-- Upper bound on `P.branchWeight n w y` in terms of `n`-th level interval length. -/
theorem branchWeight_le_distortionConst_cube_mul_length (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    P.branchWeight n w y ≤ P.distortionConst ^ 3 * (P.nthRight n w - P.nthLeft n w) :=
  P.branchWeight_apply n w y ▸ (mul_le_mul (P.invariantDensity_div_bounds _ y).2
    (P.nthInvJac_le_distortionConst_mul_length n w y)
    (P.nthInvJac_nonneg n w y) (sq_nonneg _)).trans_eq (by ring)

/-- Positive lower bound on `P.branchWeight n w y` in terms of `n`-th level interval length. -/
theorem length_div_distortionConst_cube_le_branchWeight (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    (P.nthRight n w - P.nthLeft n w) / P.distortionConst ^ 3 ≤ P.branchWeight n w y := by
  rw [P.branchWeight_apply]; have hD := P.distortionConst_pos
  refine (by field_simp [hD.ne'] : (P.nthRight n w - P.nthLeft n w) / P.distortionConst ^ 3 =
    (P.distortionConst ^ 2)⁻¹ * (P.distortionConst⁻¹ * (P.nthRight n w - P.nthLeft n w))).le.trans
    (mul_le_mul (P.invariantDensity_div_bounds _ y).1
      (P.inv_distortionConst_mul_length_le_nthInvJac n w y)
      (mul_nonneg (inv_nonneg.mpr hD.le) (sub_nonneg.mpr (P.nthLeft_le_nthRight n w)))
      (div_nonneg (P.invariantDensity_nonneg _) (P.invariantDensity_nonneg y)))

/-- Iterates of `P.transferOp` fix `P.invariantDensity`. -/
@[simp, grind =]
theorem iterate_transferOp_invariantDensity (n : ℕ) :
    (P.transferOp)^[n] P.invariantDensity = P.invariantDensity := by
  induction n with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply', ih]; exact funext P.transferOp_invariantDensity

/-- Every `n`-th level transfer operator `P.nthTransferOp n` fixes `P.invariantDensity`. -/
@[simp, grind =]
theorem nthTransferOp_invariantDensity (n : ℕ) (y : unitInterval) :
    P.nthTransferOp n P.invariantDensity y = P.invariantDensity y := by
  have hbdd : ∀ x : unitInterval, |P.invariantDensity x| ≤ P.distortionConst := fun x ↦ by
    rw [abs_of_pos (P.invariantDensity_pos x)]; exact (P.invariantDensity_bounds x).2
  rw [← P.iterate_transferOp_eq_nthTransferOp n hbdd, P.iterate_transferOp_invariantDensity]

/-- Summability of the normalized branch weights `w ↦ P.branchWeight n w y`. -/
theorem summable_branchWeight (n : ℕ) (y : unitInterval) :
    Summable (fun w : Fin n → ι ↦ P.branchWeight n w y) := by
  have hbdd : ∀ x : unitInterval, |P.invariantDensity x| ≤ P.distortionConst := fun x ↦ by
    rw [abs_of_pos (P.invariantDensity_pos x)]; exact (P.invariantDensity_bounds x).2
  exact (show (fun w : Fin n → ι ↦ P.branchWeight n w y) = fun w ↦ (P.invariantDensity y)⁻¹ *
    (P.invariantDensity (P.nthInvBranch n w y) * P.nthInvJac n w y) from funext fun w ↦ by
      rw [P.branchWeight_apply, div_eq_mul_inv]; ring) ▸
    (P.summable_nthTransferOp n hbdd y).mul_left (P.invariantDensity y)⁻¹

/-- The normalized branch weights at any level `n` and point `y` sum to `1`. -/
@[simp]
theorem tsum_branchWeight (n : ℕ) (y : unitInterval) : (∑' w, P.branchWeight n w y) = 1 := by
  simp_rw [show ∀ w : Fin n → ι, P.branchWeight n w y = (P.invariantDensity y)⁻¹ *
    (P.invariantDensity (P.nthInvBranch n w y) * P.nthInvJac n w y) from fun w ↦ by
      rw [P.branchWeight_apply, div_eq_mul_inv]; ring]
  rw [tsum_mul_left, ← P.nthTransferOp_apply, P.nthTransferOp_invariantDensity,
    inv_mul_cancel₀ (P.invariantDensity_pos y).ne']

/-- Every normalized branch weight is at most `1`. -/
theorem branchWeight_le_one (n : ℕ) (w : Fin n → ι) (y : unitInterval) : P.branchWeight n w y ≤ 1 :=
  P.tsum_branchWeight n y ▸
    (P.summable_branchWeight n y).le_tsum w fun w' _ ↦ P.branchWeight_nonneg n w' y

/-- Normalized `n`-th level weighted transfer operator on `unitInterval → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedTransferOp (n : ℕ) (f₀ : unitInterval → ℝ) (y : unitInterval) : ℝ :=
  ∑' w : Fin n → ι, f₀ (P.nthInvBranch n w y) * P.branchWeight n w y

/-- Definitional unfolding of `FundamentalPartition.weightedTransferOp`. -/
theorem weightedTransferOp_def (n : ℕ) (f₀ : unitInterval → ℝ) (y : unitInterval) :
    P.weightedTransferOp n f₀ y = ∑' w, f₀ (P.nthInvBranch n w y) * P.branchWeight n w y := by rfl

/-- Pointwise evaluation formula for `FundamentalPartition.weightedTransferOp`. -/
theorem weightedTransferOp_apply (n : ℕ) (f₀ : unitInterval → ℝ) (y : unitInterval) :
    P.weightedTransferOp n f₀ y = ∑' w, f₀ (P.nthInvBranch n w y) * P.branchWeight n w y := by rfl

/-- Summability of the weighted transfer series for any bounded function `f₀`. -/
theorem summable_weightedTransferOp (n : ℕ) {f₀ : unitInterval → ℝ} (hf₀ : IsBounded f₀)
    (y : unitInterval) : Summable (fun w ↦ f₀ (P.nthInvBranch n w y) * P.branchWeight n w y) :=
  (abs_tsum_le_of_le ((P.summable_branchWeight n y).mul_left (supNorm f₀)) fun w ↦ by
    rw [abs_mul, abs_of_nonneg (P.branchWeight_nonneg n w y)]
    exact mul_le_mul_of_nonneg_right (abs_le_supNorm hf₀ _) (P.branchWeight_nonneg n w y)).1

/-- Conjugation bridge expressing `weightedTransferOp` via `nthTransferOp`. -/
theorem weightedTransferOp_eq_nthTransferOp_div (n : ℕ) (f₀ : unitInterval → ℝ) (y : unitInterval) :
    P.weightedTransferOp n f₀ y =
      P.nthTransferOp n (fun x ↦ f₀ x * P.invariantDensity x) y / P.invariantDensity y := by
  rw [P.weightedTransferOp_apply, P.nthTransferOp_apply, div_eq_inv_mul, ← tsum_mul_left]
  exact tsum_congr fun w ↦ by rw [P.branchWeight_apply, div_eq_mul_inv]; ring

/-- Conjugation identity `nthTransferOp n φ y / invariantDensity y`. -/
theorem nthTransferOp_div_invariantDensity (n : ℕ) (φ : unitInterval → ℝ) (y : unitInterval) :
    P.nthTransferOp n φ y / P.invariantDensity y =
      P.weightedTransferOp n (fun x ↦ φ x / P.invariantDensity x) y := by
  rw [P.weightedTransferOp_eq_nthTransferOp_div,
    show (fun x : unitInterval ↦ φ x / P.invariantDensity x * P.invariantDensity x) = φ from
      funext fun x ↦ div_mul_cancel₀ (φ x) (P.invariantDensity_pos x).ne']

/-- Conjugation identity `nthTransferOp n φ y = invariantDensity y * weightedTransferOp ...`. -/
theorem nthTransferOp_eq_invariantDensity_mul_weightedTransferOp (n : ℕ) (φ : unitInterval → ℝ)
    (y : unitInterval) : P.nthTransferOp n φ y =
      P.invariantDensity y * P.weightedTransferOp n (fun x ↦ φ x / P.invariantDensity x) y := by
  rw [← P.nthTransferOp_div_invariantDensity, mul_div_cancel₀ _ (P.invariantDensity_pos y).ne']

/-- At level `0`, `P.weightedTransferOp 0` is the identity operator. -/
@[simp, grind =]
theorem weightedTransferOp_zero (f₀ : unitInterval → ℝ) : P.weightedTransferOp 0 f₀ = f₀ :=
  funext fun y ↦ by rw [P.weightedTransferOp_eq_nthTransferOp_div, P.nthTransferOp_zero,
    mul_div_cancel_right₀ _ (P.invariantDensity_pos y).ne']

/-- `P.weightedTransferOp n` preserves constant functions. -/
@[simp]
theorem weightedTransferOp_const (n : ℕ) (c : ℝ) (y : unitInterval) :
    P.weightedTransferOp n (fun _ ↦ c) y = c := by
  rw [P.weightedTransferOp_apply, tsum_mul_left, P.tsum_branchWeight, mul_one]

/-- Additivity of `P.weightedTransferOp n` on bounded functions. -/
theorem weightedTransferOp_add (n : ℕ) {f g : unitInterval → ℝ} (hf : IsBounded f)
    (hg : IsBounded g) :
    P.weightedTransferOp n (f + g) = P.weightedTransferOp n f + P.weightedTransferOp n g :=
  funext fun y ↦ by simp only [Pi.add_apply, P.weightedTransferOp_apply, add_mul]; exact
    (P.summable_weightedTransferOp n hf y).tsum_add (P.summable_weightedTransferOp n hg y)

/-- Compatibility of `P.weightedTransferOp n` with scalar multiplication. -/
theorem weightedTransferOp_smul (n : ℕ) (c : ℝ) (f : unitInterval → ℝ) :
    P.weightedTransferOp n (c • f) = c • P.weightedTransferOp n f :=
  funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul, P.weightedTransferOp_apply, mul_assoc,
    tsum_mul_left]

/-- Subtraction linearity of `P.weightedTransferOp n` on bounded functions. -/
theorem weightedTransferOp_sub (n : ℕ) {f g : unitInterval → ℝ} (hf : IsBounded f)
    (hg : IsBounded g) :
    P.weightedTransferOp n (f - g) = P.weightedTransferOp n f - P.weightedTransferOp n g :=
  funext fun y ↦ by simp only [Pi.sub_apply, P.weightedTransferOp_apply, sub_mul]; exact
    (P.summable_weightedTransferOp n hf y).tsum_sub (P.summable_weightedTransferOp n hg y)

/-- Pointwise bound `|weightedTransferOp n f₀ y| ≤ supNorm f₀` for bounded `f₀`. -/
theorem abs_weightedTransferOp_le (n : ℕ) {f₀ : unitInterval → ℝ} (hf₀ : IsBounded f₀)
    (y : unitInterval) : |P.weightedTransferOp n f₀ y| ≤ supNorm f₀ := by
  rw [P.weightedTransferOp_apply]
  refine (abs_tsum_le_of_le ((P.summable_branchWeight n y).mul_left (supNorm f₀))
    fun w ↦ ?_).2.trans (by rw [tsum_mul_left, P.tsum_branchWeight, mul_one])
  rw [abs_mul, abs_of_nonneg (P.branchWeight_nonneg n w y)]
  exact mul_le_mul_of_nonneg_right (abs_le_supNorm hf₀ _) (P.branchWeight_nonneg n w y)

/-- `P.weightedTransferOp n` maps bounded functions to bounded functions. -/
theorem isBounded_weightedTransferOp (n : ℕ) {f₀ : unitInterval → ℝ} (hf₀ : IsBounded f₀) :
    IsBounded (P.weightedTransferOp n f₀) :=
  isBounded_iff.mpr ⟨supNorm f₀, P.abs_weightedTransferOp_le n hf₀⟩

/-- Non-expansiveness (`supNorm` contraction) of `P.weightedTransferOp n` on bounded functions. -/
theorem supNorm_weightedTransferOp_le (n : ℕ) {f₀ : unitInterval → ℝ} (hf₀ : IsBounded f₀) :
    supNorm (P.weightedTransferOp n f₀) ≤ supNorm f₀ :=
  (supNorm_le_iff (P.isBounded_weightedTransferOp n hf₀) (supNorm_nonneg f₀)).mpr
    (P.abs_weightedTransferOp_le n hf₀)

/-- Semigroup composition law for `P.weightedTransferOp` on bounded functions. -/
theorem weightedTransferOp_comp (m n : ℕ) {f₀ : unitInterval → ℝ} (hf₀ : IsBounded f₀) :
    P.weightedTransferOp m (P.weightedTransferOp n f₀) = P.weightedTransferOp (m + n) f₀ := by
  let ψ : unitInterval → ℝ := fun x ↦ f₀ x * P.invariantDensity x
  obtain ⟨B, hB⟩ := isBounded_iff.mp (show IsBounded ψ from
    hf₀.mul (IsBounded.continuous P.invariantDensity))
  have hstep : (fun x ↦ P.weightedTransferOp n f₀ x * P.invariantDensity x) = P.nthTransferOp n ψ :=
    funext fun x ↦ by rw [P.weightedTransferOp_eq_nthTransferOp_div,
      div_mul_cancel₀ _ (P.invariantDensity_pos x).ne']
  ext y; rw [P.weightedTransferOp_eq_nthTransferOp_div, hstep,
    ← P.iterate_transferOp_eq_nthTransferOp m (P.abs_nthTransferOp_le n hB),
    ← P.iterate_transferOp_eq_nthTransferOp n hB, ← Function.iterate_add_apply,
    P.iterate_transferOp_eq_nthTransferOp (m + n) hB, ← P.weightedTransferOp_eq_nthTransferOp_div]

end WeightedTransfer

/-! ### Uniform Lipschitz bound and modulus of continuity for branch weights -/

/-- Explicit positive Lipschitz constant governing the `ℓ¹` variation of branch weights. -/
@[nolint defsWithUnderscore]
noncomputable def weightLipConst (P : FundamentalPartition T ι) : ℝ :=
  P.distortionConst ^ 6 + P.distortionConst ^ 4 * P.expConst⁻¹ + P.distortionConst ^ 4

/-- Strict positivity of `P.weightLipConst`. -/
theorem weightLipConst_pos (P : FundamentalPartition T ι) : 0 < P.weightLipConst := by
  have := P.distortionConst_pos; have := P.expConst_pos; unfold weightLipConst; positivity

/-- Linear modulus of continuity `t ↦ weightLipConst * t` governing all branch weights. -/
@[nolint defsWithUnderscore]
noncomputable def weightModulus (P : FundamentalPartition T ι) (t : ℝ) : ℝ := P.weightLipConst * t

/-- Evaluation formula for `FundamentalPartition.weightModulus`. -/
theorem weightModulus_apply (P : FundamentalPartition T ι) (t : ℝ) :
    P.weightModulus t = P.weightLipConst * t := by rfl

/-- Strict monotonicity of `P.weightModulus`. -/
theorem strictMono_weightModulus (P : FundamentalPartition T ι) : StrictMono P.weightModulus :=
  strictMono_id.const_mul P.weightLipConst_pos

/-- Continuity of `P.weightModulus` at `0`. -/
theorem tendsto_weightModulus_zero (P : FundamentalPartition T ι) :
    Tendsto P.weightModulus (𝓝 0) (𝓝 0) := by
  change Tendsto (fun t : ℝ ↦ P.weightLipConst * t) (𝓝 0) (𝓝 0)
  simpa using ((continuous_id (X := ℝ)).const_mul P.weightLipConst).tendsto 0

private theorem tendsto_inv_expConst_mul_expRate_pow (P : FundamentalPartition T ι) :
    Tendsto (fun n : ℕ ↦ (P.expConst * P.expRate ^ n)⁻¹) atTop (𝓝 0) := by
  have hinv := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr P.expRate_pos.le)
    (inv_lt_one_of_one_lt₀ P.one_lt_expRate)
  rw [show (fun n : ℕ ↦ (P.expConst * P.expRate ^ n)⁻¹) =
    fun n : ℕ ↦ P.expConst⁻¹ * (P.expRate⁻¹) ^ n from funext fun _ ↦ by rw [mul_inv, inv_pow]]
  simpa using hinv.const_mul P.expConst⁻¹

section WeightModulus
variable [Countable ι] (P : FundamentalPartition T ι)

/-- Per-branch length-weighted Lipschitz estimate for `P.branchWeight`. -/
theorem abs_branchWeight_sub_le_mul_length (n : ℕ) (w : Fin n → ι) (y y' : unitInterval) :
    |P.branchWeight n w y - P.branchWeight n w y'| ≤
      P.weightLipConst * (P.nthRight n w - P.nthLeft n w) * |(y : ℝ) - (y' : ℝ)| := by
  set D := P.distortionConst; set Lw := P.nthRight n w - P.nthLeft n w
  have hD : 0 < D := P.distortionConst_pos
  have hLw : 0 ≤ Lw := sub_nonneg.mpr (P.nthLeft_le_nthRight n w)
  set a := (P.invariantDensity y)⁻¹; set a' := (P.invariantDensity y')⁻¹
  set b := P.invariantDensity (P.nthInvBranch n w y)
  set b' := P.invariantDensity (P.nthInvBranch n w y')
  set c := P.nthInvJac n w y; set c' := P.nthInvJac n w y'
  have ha_le : a ≤ D :=
    (inv_le_comm₀ (P.invariantDensity_pos y) hD).mpr (P.invariantDensity_bounds y).1
  have ha'_le : a' ≤ D :=
    (inv_le_comm₀ (P.invariantDensity_pos y') hD).mpr (P.invariantDensity_bounds y').1
  have ha'_nn : 0 ≤ a' := inv_nonneg.mpr (P.invariantDensity_nonneg y')
  have hc_le : c ≤ D * Lw := P.nthInvJac_le_distortionConst_mul_length n w y
  have hc_nn : 0 ≤ c := P.nthInvJac_nonneg n w y
  have ha_diff : |a - a'| ≤ D ^ 4 * |(y : ℝ) - (y' : ℝ)| := by
    rw [show a - a' = (P.invariantDensity y' - P.invariantDensity y) * (a * a') by
      dsimp only [a, a']; field_simp [(P.invariantDensity_pos y).ne',
        (P.invariantDensity_pos y').ne'], abs_mul, abs_sub_comm (P.invariantDensity y'),
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (P.invariantDensity_nonneg y)) ha'_nn)]
    exact (mul_le_mul (P.abs_invariantDensity_sub_le y y') (mul_le_mul ha_le ha'_le ha'_nn hD.le)
      (mul_nonneg (inv_nonneg.mpr (P.invariantDensity_nonneg y)) ha'_nn)
      (mul_nonneg (sq_nonneg D) (abs_nonneg _))).trans_eq (by ring)
  have hb_diff : |b - b'| ≤ D ^ 2 * P.expConst⁻¹ * |(y : ℝ) - (y' : ℝ)| := by
    have hexp_inv : (P.expConst * P.expRate ^ n)⁻¹ ≤ P.expConst⁻¹ := inv_anti₀ P.expConst_pos
      (le_mul_of_one_le_right P.expConst_pos.le (one_le_pow₀ P.one_lt_expRate.le))
    exact (P.abs_invariantDensity_sub_le _ _).trans
      ((mul_le_mul_of_nonneg_left ((P.abs_nthInvBranch_sub_le n w y y').trans
        (mul_le_mul_of_nonneg_right hexp_inv (abs_nonneg _))) (sq_nonneg D)).trans_eq (by ring))
  have hc_diff : |c - c'| ≤ D ^ 2 * Lw * |(y : ℝ) - (y' : ℝ)| := by
    simpa [D, Lw, sq, mul_assoc] using P.abs_nthInvJac_sub_le n w y y'
  have h1 : |(a - a') * (b * c)| ≤ D ^ 6 * Lw * |(y : ℝ) - (y' : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (P.invariantDensity_nonneg _) hc_nn)]
    exact (mul_le_mul ha_diff (mul_le_mul (P.invariantDensity_bounds _).2 hc_le hc_nn hD.le)
      (mul_nonneg (P.invariantDensity_nonneg _) hc_nn)
      (mul_nonneg (pow_nonneg hD.le 4) (abs_nonneg _))).trans_eq (by ring)
  have h2 : |(b - b') * (a' * c)| ≤ D ^ 4 * P.expConst⁻¹ * Lw * |(y : ℝ) - (y' : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha'_nn hc_nn)]
    exact (mul_le_mul hb_diff (mul_le_mul ha'_le hc_le hc_nn hD.le) (mul_nonneg ha'_nn hc_nn)
      (mul_nonneg (mul_nonneg (sq_nonneg D) (inv_nonneg.mpr P.expConst_pos.le))
        (abs_nonneg _))).trans_eq (by ring)
  have h3 : |(c - c') * (a' * b')| ≤ D ^ 4 * Lw * |(y : ℝ) - (y' : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha'_nn (P.invariantDensity_nonneg _))]
    exact (mul_le_mul hc_diff
      (mul_le_mul ha'_le (P.invariantDensity_bounds _).2 (P.invariantDensity_nonneg _) hD.le)
      (mul_nonneg ha'_nn (P.invariantDensity_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg D) hLw) (abs_nonneg _))).trans_eq (by ring)
  rw [show P.branchWeight n w y - P.branchWeight n w y' =
      (a - a') * (b * c) + (b - b') * (a' * c) + (c - c') * (a' * b') by
    simp only [P.branchWeight_apply, div_eq_mul_inv, a, a', b, b', c, c']; ring,
    ← show D ^ 6 * Lw * |(y : ℝ) - (y' : ℝ)| + D ^ 4 * P.expConst⁻¹ * Lw * |(y : ℝ) - (y' : ℝ)| +
      D ^ 4 * Lw * |(y : ℝ) - (y' : ℝ)| = P.weightLipConst * Lw * |(y : ℝ) - (y' : ℝ)| by
    unfold weightLipConst; ring]
  linarith [abs_add_le ((a - a') * (b * c) + (b - b') * (a' * c)) ((c - c') * (a' * b')),
    abs_add_le ((a - a') * (b * c)) ((b - b') * (a' * c))]

/-- Single-branch uniform Lipschitz bound for `P.branchWeight`. -/
theorem abs_branchWeight_sub_le (n : ℕ) (w : Fin n → ι) (y y' : unitInterval) :
    |P.branchWeight n w y - P.branchWeight n w y'| ≤
      P.weightLipConst * |(y : ℝ) - (y' : ℝ)| := by
  have hlen : P.nthRight n w - P.nthLeft n w ≤ 1 := by
    linarith [P.zero_le_nthLeft n w, P.nthRight_le_one n w]
  exact (P.abs_branchWeight_sub_le_mul_length n w y y').trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen P.weightLipConst_pos.le)
      (abs_nonneg _)).trans_eq (by ring))

/-- Summability of `w ↦ |branchWeight n w y - branchWeight n w y'|` at every level `n`. -/
theorem summable_abs_branchWeight_sub (n : ℕ) (y y' : unitInterval) :
    Summable (fun w : Fin n → ι ↦ |P.branchWeight n w y - P.branchWeight n w y'|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun w ↦ P.abs_branchWeight_sub_le_mul_length n w y y')
    (((P.summable_nthInterval_length n).mul_left P.weightLipConst).mul_right |(y : ℝ) - (y' : ℝ)|)

/-- Uniform `ℓ¹` Lipschitz bound on `P.branchWeight` across all levels `n`. -/
theorem tsum_abs_branchWeight_sub_le (n : ℕ) (y y' : unitInterval) :
    (∑' w : Fin n → ι, |P.branchWeight n w y - P.branchWeight n w y'|) ≤
      P.weightLipConst * |(y : ℝ) - (y' : ℝ)| := by
  refine ((P.summable_abs_branchWeight_sub n y y').tsum_le_tsum
    (fun w ↦ P.abs_branchWeight_sub_le_mul_length n w y y')
    (((P.summable_nthInterval_length n).mul_left P.weightLipConst).mul_right _)).trans_eq ?_
  simp_rw [mul_assoc P.weightLipConst]
  rw [tsum_mul_left, tsum_mul_right, P.tsum_nthInterval_length n, one_mul]

/-- Existence of a strictly increasing modulus of continuity `ε_w` vanishing at `0` for branch
weights uniformly across all `n > 0`. -/
theorem exists_modulus_branchWeight :
    ∃ ε_w : ℝ → ℝ, StrictMono ε_w ∧ Filter.Tendsto ε_w (nhds 0) (nhds 0) ∧
      ∀ (n : ℕ), 0 < n → ∀ (y y' : unitInterval),
        Summable (fun w : Fin n → ι ↦ |P.branchWeight n w y - P.branchWeight n w y'|) ∧
          (∑' w : Fin n → ι, |P.branchWeight n w y - P.branchWeight n w y'|) ≤
            ε_w |(y : ℝ) - (y' : ℝ)| :=
  ⟨P.weightModulus, P.strictMono_weightModulus, P.tendsto_weightModulus_zero,
    fun n _ y y' ↦ ⟨P.summable_abs_branchWeight_sub n y y', P.tsum_abs_branchWeight_sub_le n y y'⟩⟩

end WeightModulus

/-! ### Jump-plus-continuous decomposition and uniform equicontinuity -/

private theorem eq_of_max_nthLeft_lt_min_nthRight (P : FundamentalPartition T ι) (n : ℕ)
    {w₁ w₂ : Fin n → ι}
    (h : max (P.nthLeft n w₁) (P.nthLeft n w₂) < min (P.nthRight n w₁) (P.nthRight n w₂)) :
    w₁ = w₂ := by
  by_contra hne
  let u := (max (P.nthLeft n w₁) (P.nthLeft n w₂) + min (P.nthRight n w₁) (P.nthRight n w₂)) / 2
  have hu₁ : u ∈ P.nthOpenInterval n w₁ := P.nthOpenInterval_def n w₁ ▸
    ⟨by dsimp [u]; linarith [le_max_left (P.nthLeft n w₁) (P.nthLeft n w₂)],
     by dsimp [u]; linarith [min_le_left (P.nthRight n w₁) (P.nthRight n w₂)]⟩
  have hu₂ : u ∈ P.nthOpenInterval n w₂ := P.nthOpenInterval_def n w₂ ▸
    ⟨by dsimp [u]; linarith [le_max_right (P.nthLeft n w₁) (P.nthLeft n w₂)],
     by dsimp [u]; linarith [min_le_right (P.nthRight n w₁) (P.nthRight n w₂)]⟩
  exact Set.disjoint_left.mp (P.pairwise_disjoint_nthOpenInterval n hne) hu₁ hu₂
private theorem exists_finset_mem_nthInterval (P : FundamentalPartition T ι) (n : ℕ) (z : ℝ) :
    ∃ F : Finset (Fin n → ι), F.card ≤ 2 ∧ ∀ w : Fin n → ι, z ∈ P.nthInterval n w ↔ w ∈ F := by
  classical
  have hL : ({w : Fin n → ι | P.nthLeft n w = z}).Subsingleton := fun w₁ h₁ w₂ h₂ ↦
    P.eq_of_max_nthLeft_lt_min_nthRight n (by
      rw [Set.mem_ofPred_eq] at h₁ h₂; rw [h₁, h₂, max_self]
      exact lt_min (h₁ ▸ P.nthLeft_lt_nthRight n w₁) (h₂ ▸ P.nthLeft_lt_nthRight n w₂))
  have hR : ({w : Fin n → ι | P.nthRight n w = z}).Subsingleton := fun w₁ h₁ w₂ h₂ ↦
    P.eq_of_max_nthLeft_lt_min_nthRight n (by
      rw [Set.mem_ofPred_eq] at h₁ h₂; rw [h₁, h₂, min_self]
      exact max_lt (h₁ ▸ P.nthLeft_lt_nthRight n w₁) (h₂ ▸ P.nthLeft_lt_nthRight n w₂))
  by_cases hopen : ∃ w₀ : Fin n → ι, z ∈ P.nthOpenInterval n w₀
  · obtain ⟨w₀, hw₀⟩ := hopen
    refine ⟨{w₀}, by simp, fun w ↦ ⟨fun hw ↦ Finset.mem_singleton.mpr ?_,
      fun hw ↦ Finset.mem_singleton.mp hw ▸ Ioo_subset_Icc_self hw₀⟩⟩
    rw [P.nthOpenInterval_def] at hw₀; rw [P.nthInterval_def] at hw
    refine P.eq_of_max_nthLeft_lt_min_nthRight n ?_
    rcases eq_or_lt_of_le hw.1 with hl | hl
    · exact (max_le hl.le hw₀.1.le).trans_lt (lt_min (hl ▸ P.nthLeft_lt_nthRight n w) hw₀.2)
    · exact (max_lt hl hw₀.1).trans_le (le_min hw.2 hw₀.2.le)
  · refine ⟨hL.finite.toFinset ∪ hR.finite.toFinset,
      (Finset.card_union_le _ _).trans (add_le_add
        (Finset.card_le_one.mpr fun a ha b hb ↦ hL (hL.finite.mem_toFinset.mp ha)
          (hL.finite.mem_toFinset.mp hb))
        (Finset.card_le_one.mpr fun a ha b hb ↦ hR (hR.finite.mem_toFinset.mp ha)
          (hR.finite.mem_toFinset.mp hb))), fun w ↦ ?_⟩
    rw [Finset.mem_union, hL.finite.mem_toFinset, hR.finite.mem_toFinset,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, P.nthInterval_def]
    refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hw.1 with hl | hl; · exact Or.inl hl
      · rcases eq_or_lt_of_le hw.2 with hr | hr; · exact Or.inr hr.symm
        · exact False.elim (hopen ⟨w, P.nthOpenInterval_def n w ▸ ⟨hl, hr⟩⟩)
    · rcases h with hl | hr; · exact ⟨hl.le, hl ▸ P.nthLeft_le_nthRight n w⟩
      · exact ⟨hr ▸ P.nthLeft_le_nthRight n w, hr.ge⟩
private noncomputable def raySet (c : unitInterval) (closed : Bool) : Set unitInterval :=
  if closed then Set.Ici c else Set.Ioi c
private noncomputable def rayBranchPoint (P : FundamentalPartition T ι) (c : unitInterval)
    (n : ℕ) (w : Fin n → ι) (hc : (c : ℝ) ∈ P.nthInterval n w) : unitInterval :=
  ⟨P.nthBranchMap n w c, (P.bijOn_nthBranchMap n w).mapsTo hc⟩
private theorem preimage_raySet_cases (P : FundamentalPartition T ι) (c : unitInterval)
    (closed : Bool) (n : ℕ) (w : Fin n → ι) (hc : (c : ℝ) ∈ P.nthInterval n w) :
    let y₀ := P.rayBranchPoint c n w hc; let Q := P.nthInvBranch n w ⁻¹' raySet c closed
    Q = Set.Ici y₀ ∨ Q = Set.Ioi y₀ ∨ Q = Set.Iic y₀ ∨ Q = Set.Iio y₀ := by
  intro y₀ Q
  have hy₀ : P.nthInvBranch n w y₀ = c := Subtype.ext (P.nthInvBranch_nthBranchMap n w hc)
  rcases P.strictMono_or_strictAnti_nthInvBranch n w with hmono | hanti
  · cases closed
    · exact Or.inr (Or.inl (Set.ext fun y ↦ by simpa [Q, raySet, ← hy₀] using hmono.lt_iff_lt))
    · exact Or.inl (Set.ext fun y ↦ by simpa [Q, raySet, ← hy₀] using hmono.le_iff_le)
  · cases closed
    · exact Or.inr (Or.inr (Or.inr (Set.ext fun y ↦ by
        simpa [Q, raySet, ← hy₀] using hanti.lt_iff_gt)))
    · exact Or.inr (Or.inr (Or.inl (Set.ext fun y ↦ by
        simpa [Q, raySet, ← hy₀] using hanti.le_iff_ge)))
private theorem eVariationOn_four_ray_indicator_le {Q : Set unitInterval} {y₀ : unitInterval}
    (hQ : Q = Set.Ici y₀ ∨ Q = Set.Ioi y₀ ∨ Q = Set.Iic y₀ ∨ Q = Set.Iio y₀) (α : ℝ) :
    eVariationOn (fun y : unitInterval ↦ α * Q.indicator 1 y) Set.univ ≤ ENNReal.ofReal |α| := by
  let g : unitInterval → ℝ := Q.indicator 1
  have hg01 : ∀ y : unitInterval, 0 ≤ g y ∧ g y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ Q <;> simp [g, hy]
  have hmono_var : ∀ {f : unitInterval → ℝ}, MonotoneOn f Set.univ → f 1 - f 0 ≤ 1 →
      eVariationOn f Set.univ ≤ 1 := fun {f} hm hdiff ↦ by
    rw [show (Set.univ : Set unitInterval) = Set.univ ∩ Set.Icc 0 1 from
      Set.ext fun x ↦ ⟨fun _ ↦ ⟨mem_univ _, x.2.1, x.2.2⟩, fun _ ↦ mem_univ _⟩,
      hm.eVariationOn_eq (mem_univ 0) (mem_univ 1)]; simpa using ENNReal.ofReal_le_ofReal hdiff
  have hanti_var : MonotoneOn (fun y ↦ 1 - g y) Set.univ → eVariationOn g Set.univ ≤ 1 :=
    fun hm ↦ by
      have h1 : eVariationOn (fun y ↦ 1 - g y) Set.univ ≤ 1 :=
        hmono_var hm (by linarith [(hg01 0).2, (hg01 1).1])
      have hlip1 : LipschitzWith 1 (fun t : ℝ ↦ 1 - t) := LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
          show (1 - u) - (1 - v) = -(u - v) by ring, abs_neg]
      have hg_eq : g = (fun t : ℝ ↦ 1 - t) ∘ fun y ↦ 1 - g y := by ext y; simp
      simpa using (congrArg (eVariationOn · Set.univ) hg_eq).le.trans
        ((hlip1.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)).trans (by simpa))
  have hg_var : eVariationOn g Set.univ ≤ 1 := by
    rcases hQ with rfl | rfl | rfl | rfl
    · refine hmono_var (fun x _ y _ hxy ↦ ?_) (by linarith [(hg01 0).1, (hg01 1).2])
      by_cases hx : y₀ ≤ x; · simp [g, Set.mem_Ici.mpr hx, Set.mem_Ici.mpr (hx.trans hxy)]
      · by_cases hy : y₀ ≤ y <;> simp [g, Set.mem_Ici.not.mpr hx, hy]
    · refine hmono_var (fun x _ y _ hxy ↦ ?_) (by linarith [(hg01 0).1, (hg01 1).2])
      by_cases hx : y₀ < x; · simp [g, Set.mem_Ioi.mpr hx, Set.mem_Ioi.mpr (hx.trans_le hxy)]
      · by_cases hy : y₀ < y <;> simp [g, Set.mem_Ioi.not.mpr hx, hy]
    · refine hanti_var fun x _ y _ hxy ↦ ?_
      by_cases hy : y ≤ y₀; · simp [g, Set.mem_Iic.mpr hy, Set.mem_Iic.mpr (hxy.trans hy)]
      · by_cases hx : x ≤ y₀ <;> simp [g, Set.mem_Iic.not.mpr hy, hx]
    · refine hanti_var fun x _ y _ hxy ↦ ?_
      by_cases hy : y < y₀; · simp [g, Set.mem_Iio.mpr hy, Set.mem_Iio.mpr (hxy.trans_lt hy)]
      · by_cases hx : x < y₀ <;> simp [g, Set.mem_Iio.not.mpr hy, hx]
  exact (eVariationOn_const_mul_univ_le α g).trans
    ((mul_le_mul_right hg_var _).trans_eq (mul_one _))
private theorem abs_ray_endpoint_le_of_sep {Q : Set unitInterval} {y₀ y y' : unitInterval}
    (hQ : Q = Set.Ici y₀ ∨ Q = Set.Ioi y₀ ∨ Q = Set.Iic y₀ ∨ Q = Set.Iio y₀)
    (hy : y ∈ Q) (hy' : y' ∉ Q) : |(y : ℝ) - (y₀ : ℝ)| ≤ |(y : ℝ) - (y' : ℝ)| := by
  rcases hQ with rfl | rfl | rfl | rfl
  · have := Subtype.coe_le_coe.mpr hy; have := Subtype.coe_lt_coe.mpr (not_le.mp hy')
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have := Subtype.coe_lt_coe.mpr hy; have := Subtype.coe_le_coe.mpr (not_lt.mp hy')
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have := Subtype.coe_le_coe.mpr hy; have := Subtype.coe_lt_coe.mpr (not_le.mp hy')
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have := Subtype.coe_lt_coe.mpr hy; have := Subtype.coe_le_coe.mpr (not_lt.mp hy')
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

section Decomposition
variable [Countable ι] (P : FundamentalPartition T ι)

/-- Uniform equicontinuity of `n ↦ weightedTransferOp n h₀` for any continuous function `h₀`. -/
theorem isUniformlyEquicontinuous_weightedTransferOp_continuous (h₀ : C(unitInterval, ℝ)) :
    IsUniformlyEquicontinuous (fun n ↦ P.weightedTransferOp n h₀) := by
  rw [isUniformlyEquicontinuous_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h₀.continuous) (ε / 2) (half_pos hε)
  let M : ℝ := supNorm h₀ * P.weightLipConst + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg (supNorm_nonneg h₀) P.weightLipConst_pos.le) zero_lt_one
  refine ⟨min (P.expConst * δ₁) ((ε / 2) / M),
    lt_min (mul_pos P.expConst_pos hδ₁_pos) (div_pos (half_pos hε) hM_pos), fun n x y hxy ↦ ?_⟩
  have hh₀_bdd : IsBounded h₀ := IsBounded.continuous h₀
  have hpt : ∀ w : Fin n → ι,
      |h₀ (P.nthInvBranch n w y) - h₀ (P.nthInvBranch n w x)| ≤ ε / 2 := fun w ↦ by
    have hexp_inv : (P.expConst * P.expRate ^ n)⁻¹ ≤ P.expConst⁻¹ :=
      inv_anti₀ P.expConst_pos (le_mul_of_one_le_right P.expConst_pos.le
        (one_le_pow₀ P.one_lt_expRate.le))
    have hdist : dist (P.nthInvBranch n w y) (P.nthInvBranch n w x) < δ₁ :=
      (Subtype.dist_eq _ _).trans (Real.dist_eq _ _) ▸
        ((P.abs_nthInvBranch_sub_le n w y x).trans
          (mul_le_mul_of_nonneg_right hexp_inv (abs_nonneg _))).trans_lt
          ((mul_lt_mul_of_pos_left (hxy.trans_le (min_le_left _ _))
            (inv_pos.mpr P.expConst_pos)).trans_eq (inv_mul_cancel_left₀ P.expConst_pos.ne' δ₁))
    exact (Real.dist_eq _ _ ▸ hδ₁ hdist).le
  obtain ⟨hs1, h1⟩ := abs_tsum_le_of_le ((P.summable_branchWeight n y).mul_left (ε / 2))
    (f := fun w ↦ (h₀ (P.nthInvBranch n w y) - h₀ (P.nthInvBranch n w x)) * P.branchWeight n w y)
    fun w ↦ by
      rw [abs_mul, abs_of_nonneg (P.branchWeight_nonneg n w y)]
      exact mul_le_mul_of_nonneg_right (hpt w) (P.branchWeight_nonneg n w y)
  rw [tsum_mul_left, P.tsum_branchWeight, mul_one] at h1
  obtain ⟨hs2, h2_raw⟩ := abs_tsum_le_of_le
    ((P.summable_abs_branchWeight_sub n y x).mul_left (supNorm h₀))
    (f := fun w ↦ h₀ (P.nthInvBranch n w x) * (P.branchWeight n w y - P.branchWeight n w x))
    fun w ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le_supNorm hh₀_bdd _) (abs_nonneg _)
  have h2 : |∑' w : Fin n → ι,
      h₀ (P.nthInvBranch n w x) * (P.branchWeight n w y - P.branchWeight n w x)| < ε / 2 :=
    ((h2_raw.trans_eq tsum_mul_left).trans
      ((mul_le_mul_of_nonneg_left (P.tsum_abs_branchWeight_sub_le n y x)
        (supNorm_nonneg h₀)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (abs_nonneg _)))).trans_lt
      ((mul_lt_mul_of_pos_left (hxy.trans_le (min_le_right _ _))
        hM_pos).trans_eq (mul_div_cancel₀ _ hM_pos.ne'))
  rw [P.weightedTransferOp_apply, P.weightedTransferOp_apply,
    ← (P.summable_weightedTransferOp n hh₀_bdd y).tsum_sub
      (P.summable_weightedTransferOp n hh₀_bdd x),
    show (∑' w : Fin n → ι,
      (h₀ (P.nthInvBranch n w y) * P.branchWeight n w y -
        h₀ (P.nthInvBranch n w x) * P.branchWeight n w x)) =
      (∑' w : Fin n → ι,
        (h₀ (P.nthInvBranch n w y) - h₀ (P.nthInvBranch n w x)) * P.branchWeight n w y) +
      ∑' w : Fin n → ι,
        h₀ (P.nthInvBranch n w x) * (P.branchWeight n w y - P.branchWeight n w x) from
      (hs1.tsum_add hs2).symm ▸ tsum_congr fun _ ↦ by ring]
  linarith [abs_add_le
    (∑' w : Fin n → ι,
      (h₀ (P.nthInvBranch n w y) - h₀ (P.nthInvBranch n w x)) * P.branchWeight n w y)
    (∑' w : Fin n → ι,
      h₀ (P.nthInvBranch n w x) * (P.branchWeight n w y - P.branchWeight n w x))]

section SingleRay
variable (c : unitInterval) (closed : Bool) (n : ℕ)
private noncomputable def branchRayJump (w : Fin n → ι) (y : unitInterval) : ℝ :=
  @dite ℝ ((c : ℝ) ∈ P.nthInterval n w) (Classical.propDecidable _)
    (fun hc ↦ P.branchWeight n w (P.rayBranchPoint c n w hc) *
      (P.nthInvBranch n w ⁻¹' raySet c closed).indicator 1 y) (fun _ ↦ 0)
private theorem branchRayJump_of_mem (w : Fin n → ι) (hc : (c : ℝ) ∈ P.nthInterval n w)
    (y : unitInterval) : P.branchRayJump c closed n w y =
      P.branchWeight n w (P.rayBranchPoint c n w hc) *
        (P.nthInvBranch n w ⁻¹' raySet c closed).indicator 1 y := by
  unfold branchRayJump; exact dite_eq_left hc
private theorem branchRayJump_of_notMem (w : Fin n → ι) (hc : (c : ℝ) ∉ P.nthInterval n w)
    (y : unitInterval) : P.branchRayJump c closed n w y = 0 := by
  unfold branchRayJump; exact dite_eq_right hc
private noncomputable def branchRayCont (w : Fin n → ι) (y : unitInterval) : ℝ :=
  @dite ℝ ((c : ℝ) ∈ P.nthInterval n w) (Classical.propDecidable _)
    (fun hc ↦ (P.nthInvBranch n w ⁻¹' raySet c closed).indicator
      (fun z ↦ P.branchWeight n w z - P.branchWeight n w (P.rayBranchPoint c n w hc)) y)
    (fun _ ↦ @ite ℝ ((c : ℝ) < P.nthLeft n w) (Classical.propDecidable _)
      (P.branchWeight n w y) 0)
private theorem branchRayCont_of_mem (w : Fin n → ι) (hc : (c : ℝ) ∈ P.nthInterval n w)
    (y : unitInterval) : P.branchRayCont c closed n w y =
      (P.nthInvBranch n w ⁻¹' raySet c closed).indicator
        (fun z ↦ P.branchWeight n w z - P.branchWeight n w (P.rayBranchPoint c n w hc)) y := by
  unfold branchRayCont; exact dite_eq_left hc
private theorem branchRayCont_of_notMem (w : Fin n → ι) (hc : (c : ℝ) ∉ P.nthInterval n w)
    (y : unitInterval) : P.branchRayCont c closed n w y =
      @ite ℝ ((c : ℝ) < P.nthLeft n w) (Classical.propDecidable _) (P.branchWeight n w y) 0 := by
  unfold branchRayCont; exact dite_eq_right hc
private theorem branchRayJump_add_branchRayCont (w : Fin n → ι) (y : unitInterval) :
    P.branchRayJump c closed n w y + P.branchRayCont c closed n w y =
      (raySet c closed).indicator 1 (P.nthInvBranch n w y) * P.branchWeight n w y := by
  classical
  by_cases hc : (c : ℝ) ∈ P.nthInterval n w
  · rw [P.branchRayJump_of_mem c closed n w hc y, P.branchRayCont_of_mem c closed n w hc y]
    by_cases hy : y ∈ P.nthInvBranch n w ⁻¹' raySet c closed
    · have hy' : P.nthInvBranch n w y ∈ raySet c closed := hy; simp [hy, hy']
    · have hy' : P.nthInvBranch n w y ∉ raySet c closed := hy; simp [hy, hy']
  · rw [P.branchRayJump_of_notMem c closed n w hc y, P.branchRayCont_of_notMem c closed n w hc y,
      zero_add]; rw [P.nthInterval_def, Set.mem_Icc, not_and_or] at hc
    rcases hc with hlt | hgt
    · push Not at hlt
      have hy_gt : c < P.nthInvBranch n w y :=
        Subtype.coe_lt_coe.mp (hlt.trans_le (P.nthInvBranch_mem_nthInterval n w y).1)
      have hmem : P.nthInvBranch n w y ∈ raySet c closed := by
        cases closed; · exact Set.mem_Ioi.mpr hy_gt
        · exact Set.mem_Ici.mpr hy_gt.le
      simp [hlt, hmem]
    · push Not at hgt
      have hnot_lt : ¬ (c : ℝ) < P.nthLeft n w :=
        not_lt.mpr ((P.nthLeft_le_nthRight n w).trans hgt.le)
      have hy_lt : P.nthInvBranch n w y < c :=
        Subtype.coe_lt_coe.mp ((P.nthInvBranch_mem_nthInterval n w y).2.trans_lt hgt)
      have hnot : P.nthInvBranch n w y ∉ raySet c closed := by
        cases closed; · exact Set.mem_Ioi.not.mpr (not_lt.mpr hy_lt.le)
        · exact Set.mem_Ici.not.mpr (not_le.mpr hy_lt)
      simp [hnot_lt, hnot]
private theorem isPiecewiseConstant_branchRayJump (w : Fin n → ι) :
    IsPiecewiseConstant (P.branchRayJump c closed n w) := by
  by_cases hc : (c : ℝ) ∈ P.nthInterval n w
  · rw [show P.branchRayJump c closed n w = (P.nthInvBranch n w ⁻¹' raySet c closed).indicator
        (fun _ ↦ P.branchWeight n w (P.rayBranchPoint c n w hc)) from funext fun y ↦ by
      rw [P.branchRayJump_of_mem c closed n w hc y]
      by_cases hy : y ∈ P.nthInvBranch n w ⁻¹' raySet c closed <;> simp [hy]]
    rcases P.preimage_raySet_cases c closed n w hc with hQ | hQ | hQ | hQ <;> rw [hQ]
    · exact isPiecewiseConstant_indicator_ordConnected ordConnected_Ici _
    · exact isPiecewiseConstant_indicator_ordConnected ordConnected_Ioi _
    · exact isPiecewiseConstant_indicator_ordConnected ordConnected_Iic _
    · exact isPiecewiseConstant_indicator_ordConnected ordConnected_Iio _
  · exact (funext fun y ↦ P.branchRayJump_of_notMem c closed n w hc y) ▸ IsPiecewiseConstant.zero
private theorem eVariationOn_branchRayJump_le (w : Fin n → ι) :
    eVariationOn (P.branchRayJump c closed n w) Set.univ ≤
      ENNReal.ofReal (P.distortionConst ^ 2 * (P.expConst * P.expRate ^ n)⁻¹) := by
  by_cases hc : (c : ℝ) ∈ P.nthInterval n w
  · rw [funext fun y ↦ P.branchRayJump_of_mem c closed n w hc y]
    have h1 := eVariationOn_four_ray_indicator_le (P.preimage_raySet_cases c closed n w hc)
      (P.branchWeight n w (P.rayBranchPoint c n w hc))
    rw [abs_of_pos (P.branchWeight_pos n w _)] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (P.branchWeight_le n w _))
  · have h0 : ((fun _ : unitInterval ↦ (0 : ℝ)) '' Set.univ).Subsingleton := by
      rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩; rfl
    rw [funext fun y ↦ P.branchRayJump_of_notMem c closed n w hc y, eVariationOn.constant_on h0]
    exact zero_le
private theorem abs_branchRayCont_le (w : Fin n → ι) (y : unitInterval) :
    |P.branchRayCont c closed n w y| ≤
      2 * P.distortionConst ^ 3 * (P.nthRight n w - P.nthLeft n w) := by
  classical
  have h0 : 0 ≤ 2 * P.distortionConst ^ 3 * (P.nthRight n w - P.nthLeft n w) :=
    mul_nonneg (mul_nonneg zero_le_two (pow_nonneg P.distortionConst_pos.le 3))
      (sub_nonneg.mpr (P.nthLeft_le_nthRight n w))
  by_cases hc : (c : ℝ) ∈ P.nthInterval n w
  · rw [P.branchRayCont_of_mem c closed n w hc y]
    by_cases hy : y ∈ P.nthInvBranch n w ⁻¹' raySet c closed
    · rw [indicator_of_mem hy]
      have h1 := P.branchWeight_le_distortionConst_cube_mul_length n w y
      have h2 := P.branchWeight_le_distortionConst_cube_mul_length n w (P.rayBranchPoint c n w hc)
      have h3 := abs_sub (P.branchWeight n w y) (P.branchWeight n w (P.rayBranchPoint c n w hc))
      rw [abs_of_nonneg (P.branchWeight_nonneg n w y),
        abs_of_nonneg (P.branchWeight_nonneg n w _)] at h3; linarith
    · rw [indicator_of_notMem hy, abs_zero]; exact h0
  · rw [P.branchRayCont_of_notMem c closed n w hc y]; split_ifs
    · rw [abs_of_nonneg (P.branchWeight_nonneg n w y)]
      have h1 := P.branchWeight_le_distortionConst_cube_mul_length n w y
      have h2 : 0 ≤ P.distortionConst ^ 3 * (P.nthRight n w - P.nthLeft n w) :=
        mul_nonneg (pow_nonneg P.distortionConst_pos.le 3)
          (sub_nonneg.mpr (P.nthLeft_le_nthRight n w)); linarith
    · rw [abs_zero]; exact h0
private theorem abs_branchRayCont_sub_le (w : Fin n → ι) (y y' : unitInterval) :
    |P.branchRayCont c closed n w y - P.branchRayCont c closed n w y'| ≤
      |P.branchWeight n w y - P.branchWeight n w y'| +
        @ite ℝ ((c : ℝ) ∈ P.nthInterval n w) (Classical.propDecidable _)
          (P.weightLipConst * |(y : ℝ) - (y' : ℝ)|) 0 := by
  classical
  by_cases hc : (c : ℝ) ∈ P.nthInterval n w
  · rw [ite_eq_left hc]
    suffices h : |P.branchRayCont c closed n w y - P.branchRayCont c closed n w y'| ≤
        P.weightLipConst * |(y : ℝ) - (y' : ℝ)| by
      linarith [abs_nonneg (P.branchWeight n w y - P.branchWeight n w y')]
    rw [P.branchRayCont_of_mem c closed n w hc y, P.branchRayCont_of_mem c closed n w hc y']
    set Q := P.nthInvBranch n w ⁻¹' raySet c closed; set y₀ := P.rayBranchPoint c n w hc
    have hQ := P.preimage_raySet_cases c closed n w hc
    by_cases hy : y ∈ Q
    · by_cases hy' : y' ∈ Q
      · simp only [hy, hy', indicator_of_mem, sub_sub_sub_cancel_right]
        exact P.abs_branchWeight_sub_le n w y y'
      · simp only [hy, hy', not_false_eq_true, indicator_of_mem, indicator_of_notMem, sub_zero]
        exact (P.abs_branchWeight_sub_le n w y y₀).trans
          (mul_le_mul_of_nonneg_left (abs_ray_endpoint_le_of_sep hQ hy hy') P.weightLipConst_pos.le)
    · by_cases hy' : y' ∈ Q
      · simp only [hy, hy', not_false_eq_true, indicator_of_mem, indicator_of_notMem, zero_sub,
          abs_neg]
        exact (P.abs_branchWeight_sub_le n w y' y₀).trans
          ((mul_le_mul_of_nonneg_left (abs_ray_endpoint_le_of_sep hQ hy' hy)
            P.weightLipConst_pos.le).trans_eq (by rw [abs_sub_comm]))
      · simp only [hy, hy', not_false_eq_true, indicator_of_notMem, sub_self, abs_zero]
        exact mul_nonneg P.weightLipConst_pos.le (abs_nonneg _)
  · rw [ite_eq_right hc, add_zero, P.branchRayCont_of_notMem c closed n w hc y,
      P.branchRayCont_of_notMem c closed n w hc y']; split_ifs <;> simp

private noncomputable def rayJumpPart (y : unitInterval) : ℝ :=
  ∑' w : Fin n → ι, P.branchRayJump c closed n w y
private noncomputable def rayContPart (y : unitInterval) : ℝ :=
  ∑' w : Fin n → ι, P.branchRayCont c closed n w y
private theorem isPiecewiseConstant_rayJumpPart :
    IsPiecewiseConstant (P.rayJumpPart c closed n) := by
  obtain ⟨F, _, hF⟩ := P.exists_finset_mem_nthInterval n (c : ℝ)
  rw [show P.rayJumpPart c closed n = fun y ↦ ∑ w ∈ F, P.branchRayJump c closed n w y from
    funext fun y ↦ tsum_eq_sum fun w hw ↦
      P.branchRayJump_of_notMem c closed n w ((hF w).not.mpr hw) y]
  exact isPiecewiseConstant_finset_sum_univ F _ fun w _ ↦
    P.isPiecewiseConstant_branchRayJump c closed n w
private theorem eVariationOn_rayJumpPart_le :
    eVariationOn (P.rayJumpPart c closed n) Set.univ ≤
      ENNReal.ofReal (2 * P.distortionConst ^ 2 * (P.expConst * P.expRate ^ n)⁻¹) := by
  obtain ⟨F, hF_card, hF⟩ := P.exists_finset_mem_nthInterval n (c : ℝ)
  rw [show P.rayJumpPart c closed n = fun y ↦ ∑ w ∈ F, P.branchRayJump c closed n w y from
    funext fun y ↦ tsum_eq_sum fun w hw ↦
      P.branchRayJump_of_notMem c closed n w ((hF w).not.mpr hw) y]
  have hpos : 0 ≤ P.distortionConst ^ 2 * (P.expConst * P.expRate ^ n)⁻¹ :=
    mul_nonneg (sq_nonneg _)
      (inv_nonneg.mpr (mul_pos P.expConst_pos (pow_pos P.expRate_pos n)).le)
  refine (eVariationOn_finset_sum_univ_le F _).trans
    ((Finset.sum_le_sum fun w _ ↦ P.eVariationOn_branchRayJump_le c closed n w).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hcard_real : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF_card
  exact ENNReal.ofReal_le_ofReal (by nlinarith)
private theorem abs_rayContPart_le (y : unitInterval) :
    |P.rayContPart c closed n y| ≤ 2 * P.distortionConst ^ 3 :=
  ((abs_tsum_le_of_le ((P.summable_nthInterval_length n).mul_left (2 * P.distortionConst ^ 3))
    fun w ↦ P.abs_branchRayCont_le c closed n w y).2).trans_eq
    (by rw [tsum_mul_left, P.tsum_nthInterval_length n, mul_one])
private theorem rayJumpPart_add_rayContPart (y : unitInterval) :
    P.rayJumpPart c closed n y + P.rayContPart c closed n y =
      P.weightedTransferOp n ((raySet c closed).indicator 1) y := by
  obtain ⟨F, _, hF⟩ := P.exists_finset_mem_nthInterval n (c : ℝ)
  have hs_j : Summable (fun w : Fin n → ι ↦ P.branchRayJump c closed n w y) :=
    summable_of_ne_finset_zero fun w hw ↦
      P.branchRayJump_of_notMem c closed n w ((hF w).not.mpr hw) y
  have hs_c : Summable (fun w : Fin n → ι ↦ P.branchRayCont c closed n w y) :=
    (abs_tsum_le_of_le ((P.summable_nthInterval_length n).mul_left (2 * P.distortionConst ^ 3))
      fun w ↦ P.abs_branchRayCont_le c closed n w y).1
  rw [rayJumpPart, rayContPart, ← hs_j.tsum_add hs_c, P.weightedTransferOp_apply]
  exact tsum_congr fun w ↦ P.branchRayJump_add_branchRayCont c closed n w y
private theorem abs_rayContPart_sub_le (y y' : unitInterval) :
    |P.rayContPart c closed n y - P.rayContPart c closed n y'| ≤
      3 * P.weightLipConst * |(y : ℝ) - (y' : ℝ)| := by
  classical
  obtain ⟨F, hF_card, hF⟩ := P.exists_finset_mem_nthInterval n (c : ℝ)
  let iteFn : (Fin n → ι) → ℝ := fun w ↦ @ite ℝ ((c : ℝ) ∈ P.nthInterval n w)
    (Classical.propDecidable _) (P.weightLipConst * |(y : ℝ) - (y' : ℝ)|) 0
  have hs_ite : Summable iteFn := summable_of_ne_finset_zero fun w hw ↦ by
    dsimp only [iteFn]; exact ite_eq_right ((hF w).not.mpr hw)
  have htsum_ite : (∑' w : Fin n → ι, iteFn w) ≤ 2 * P.weightLipConst * |(y : ℝ) - (y' : ℝ)| := by
    rw [tsum_eq_sum fun w hw ↦ by dsimp only [iteFn]; exact ite_eq_right ((hF w).not.mpr hw)]
    have hle : (∑ w ∈ F, iteFn w) ≤ ∑ _w ∈ F, (P.weightLipConst * |(y : ℝ) - (y' : ℝ)|) :=
      Finset.sum_le_sum fun w hw ↦ le_of_eq (ite_eq_left ((hF w).mpr hw))
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard_real : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF_card
    have := mul_nonneg P.weightLipConst_pos.le (abs_nonneg ((y : ℝ) - (y' : ℝ))); nlinarith
  have hs_c : ∀ z, Summable (fun w : Fin n → ι ↦ P.branchRayCont c closed n w z) := fun z ↦
    (abs_tsum_le_of_le ((P.summable_nthInterval_length n).mul_left (2 * P.distortionConst ^ 3))
      fun w ↦ P.abs_branchRayCont_le c closed n w z).1
  rw [rayContPart, rayContPart, ← (hs_c y).tsum_sub (hs_c y')]
  refine (abs_tsum_le_of_le ((P.summable_abs_branchWeight_sub n y y').add hs_ite)
    fun w ↦ P.abs_branchRayCont_sub_le c closed n w y y').2.trans ?_
  rw [(P.summable_abs_branchWeight_sub n y y').tsum_add hs_ite]
  linarith [P.tsum_abs_branchWeight_sub_le n y y']
end SingleRay
private theorem weightedTransferOp_finset_sum (n : ℕ) {α : Type*} (s : Finset α)
    (F : α → unitInterval → ℝ) (hF : ∀ i ∈ s, IsBounded (F i)) (y : unitInterval) :
    P.weightedTransferOp n (fun x ↦ ∑ i ∈ s, F i x) y =
      ∑ i ∈ s, P.weightedTransferOp n (F i) y := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    have hs_bdd := isBounded_finset_sum s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hadd := congrFun (P.weightedTransferOp_add n (hF a (Finset.mem_insert_self a s)) hs_bdd) y
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
private noncomputable def rayDecompK {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀) : ℕ :=
  hj₀.exists_ray_decomp.choose
private noncomputable def rayDecompCoeff {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀) :
    Fin (rayDecompK hj₀) → ℝ := hj₀.exists_ray_decomp.choose_spec.choose
private noncomputable def rayDecompPt {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀) :
    Fin (rayDecompK hj₀) → unitInterval := hj₀.exists_ray_decomp.choose_spec.choose_spec.choose
private noncomputable def rayDecompClosed {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀) :
    Fin (rayDecompK hj₀) → Bool := hj₀.exists_ray_decomp.choose_spec.choose_spec.choose_spec.choose
private theorem rayDecomp_spec {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀) :
    (∀ x, j₀ x = j₀ 0 + ∑ l : Fin (rayDecompK hj₀),
      rayDecompCoeff hj₀ l * (raySet (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l)).indicator 1 x) ∧
      (∑ l, |rayDecompCoeff hj₀ l|) ≤ (eVariationOn j₀ Set.univ).toReal :=
  hj₀.exists_ray_decomp.choose_spec.choose_spec.choose_spec.choose_spec

/-- Finite-jump piecewise constant component of `weightedTransferOp n (j₀ + h₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedJumpPart {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀)
    (n : ℕ) (y : unitInterval) : ℝ := ∑ l : Fin (rayDecompK hj₀),
  rayDecompCoeff hj₀ l * P.rayJumpPart (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) n y

/-- Continuous equicontinuous component of `weightedTransferOp n (j₀ + h₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedContPart {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀)
    (h₀ : C(unitInterval, ℝ)) (n : ℕ) (y : unitInterval) : ℝ := j₀ 0 + (∑ l : Fin (rayDecompK hj₀),
  rayDecompCoeff hj₀ l * P.rayContPart (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) n y) +
  P.weightedTransferOp n h₀ y

/-- Exact jump-plus-continuous decomposition of `weightedTransferOp n (j₀ + h₀)`. -/
theorem weightedTransferOp_eq_jump_add_cont {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀)
    (h₀ : C(unitInterval, ℝ)) (n : ℕ) :
    P.weightedTransferOp n (j₀ + h₀) = P.weightedJumpPart hj₀ n + P.weightedContPart hj₀ h₀ n := by
  have hray_bdd : ∀ l : Fin (rayDecompK hj₀), IsBounded (fun x ↦ rayDecompCoeff hj₀ l *
      (raySet (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l)).indicator 1 x) := fun l ↦
    isBounded_iff.mpr ⟨|rayDecompCoeff hj₀ l|, fun x ↦ by
      by_cases hx : x ∈ raySet (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) <;> simp [hx]⟩
  have hsum_bdd := isBounded_finset_sum Finset.univ _ fun l _ ↦ hray_bdd l; ext y
  have hadd1 := congrFun (P.weightedTransferOp_add n hj₀.isBounded (IsBounded.continuous h₀)) y
  change P.weightedTransferOp n (j₀ + h₀) y =
    P.weightedJumpPart hj₀ n y + P.weightedContPart hj₀ h₀ n y
  rw [hadd1, Pi.add_apply]
  have hj₀_eq : j₀ = (fun _ ↦ j₀ 0) + fun x ↦ ∑ l : Fin (rayDecompK hj₀), rayDecompCoeff hj₀ l *
      (raySet (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l)).indicator 1 x :=
    funext (rayDecomp_spec hj₀).1
  have hadd2 := congrFun (P.weightedTransferOp_add n (IsBounded.const (j₀ 0)) hsum_bdd) y
  rw [← hj₀_eq] at hadd2
  have hsmul : ∀ l : Fin (rayDecompK hj₀), P.weightedTransferOp n (fun x ↦ rayDecompCoeff hj₀ l *
      (raySet (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l)).indicator 1 x) y =
      rayDecompCoeff hj₀ l * (P.rayJumpPart (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) n y +
        P.rayContPart (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) n y) := fun l ↦ by
    rw [P.rayJumpPart_add_rayContPart]
    exact congrFun (P.weightedTransferOp_smul n (rayDecompCoeff hj₀ l) _) y
  rw [hadd2, Pi.add_apply, P.weightedTransferOp_const,
    P.weightedTransferOp_finset_sum n Finset.univ _ (fun l _ ↦ hray_bdd l) y,
    Finset.sum_congr rfl fun l _ ↦ hsmul l]
  simp only [mul_add, Finset.sum_add_distrib, weightedJumpPart, weightedContPart]; ring

/-- Each `weightedJumpPart hj₀ n` is a finite-jump piecewise constant function. -/
theorem isPiecewiseConstant_weightedJumpPart {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀)
    (n : ℕ) : IsPiecewiseConstant (P.weightedJumpPart hj₀ n) := by
  unfold weightedJumpPart
  exact isPiecewiseConstant_finset_sum_univ Finset.univ _ fun _ _ ↦
    (P.isPiecewiseConstant_rayJumpPart _ _ n).smul _

/-- Exponential decay bound on the total variation of `weightedJumpPart hj₀ n`. -/
theorem eVariationOn_weightedJumpPart_le {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀)
    (n : ℕ) : (eVariationOn (P.weightedJumpPart hj₀ n) Set.univ).toReal ≤
      2 * (eVariationOn j₀ Set.univ).toReal * P.distortionConst ^ 2 *
        (P.expConst * P.expRate ^ n)⁻¹ := by
  set K := 2 * P.distortionConst ^ 2 * (P.expConst * P.expRate ^ n)⁻¹
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
    (inv_nonneg.mpr (mul_pos P.expConst_pos (pow_pos P.expRate_pos n)).le)
  have henn : eVariationOn (P.weightedJumpPart hj₀ n) Set.univ ≤
      ENNReal.ofReal ((eVariationOn j₀ Set.univ).toReal * K) := by
    unfold weightedJumpPart; refine (eVariationOn_finset_sum_univ_le Finset.univ _).trans
      ((Finset.sum_le_sum fun l _ ↦ (eVariationOn_const_mul_univ_le (rayDecompCoeff hj₀ l) _).trans
        ((mul_le_mul_right (P.eVariationOn_rayJumpPart_le _ _ n) _).trans_eq
          (ENNReal.ofReal_mul (abs_nonneg _)).symm)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hK_nn, ← Finset.sum_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (rayDecomp_spec hj₀).2 hK_nn)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rw [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hK_nn)] at hreal
  exact hreal.trans_eq (by dsimp [K]; ring)

/-- The total variation of `weightedJumpPart hj₀ n` converges to `0` as `n → ∞`. -/
theorem tendsto_eVariationOn_weightedJumpPart_zero {j₀ : unitInterval → ℝ}
    (hj₀ : IsPiecewiseConstant j₀) :
    Tendsto (fun n ↦ (eVariationOn (P.weightedJumpPart hj₀ n) Set.univ).toReal) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ P.eVariationOn_weightedJumpPart_le hj₀ n) ?_
  simpa using P.tendsto_inv_expConst_mul_expRate_pow.const_mul
    (2 * (eVariationOn j₀ Set.univ).toReal * P.distortionConst ^ 2)

/-- Uniform equicontinuity of `n ↦ weightedContPart hj₀ h₀ n` across all levels `n`. -/
theorem isUniformlyEquicontinuous_weightedContPart {j₀ : unitInterval → ℝ}
    (hj₀ : IsPiecewiseConstant j₀) (h₀ : C(unitInterval, ℝ)) :
    IsUniformlyEquicontinuous (P.weightedContPart hj₀ h₀) := by
  let L_ray : ℝ := (∑ l : Fin (rayDecompK hj₀), |rayDecompCoeff hj₀ l|) * (3 * P.weightLipConst)
  have hL_nn : 0 ≤ L_ray := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (by norm_num) P.weightLipConst_pos.le)
  refine isUniformlyEquicontinuous_add (isUniformlyEquicontinuous_of_lip hL_nn fun n x y ↦ ?_)
    (P.isUniformlyEquicontinuous_weightedTransferOp_continuous h₀)
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  calc
    |∑ l : Fin (rayDecompK hj₀), rayDecompCoeff hj₀ l *
        (P.rayContPart (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) n y -
          P.rayContPart (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) n x)|
        ≤ ∑ l : Fin (rayDecompK hj₀),
            |rayDecompCoeff hj₀ l| * (3 * P.weightLipConst * |(y : ℝ) - (x : ℝ)|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (P.abs_rayContPart_sub_le _ _ n y x) (abs_nonneg _))
    _ = L_ray * |(y : ℝ) - (x : ℝ)| := by rw [← Finset.sum_mul, ← mul_assoc]

/-- Continuity of `weightedContPart hj₀ h₀ n` on `unitInterval` for every `n`. -/
@[fun_prop]
theorem continuous_weightedContPart {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀)
    (h₀ : C(unitInterval, ℝ)) (n : ℕ) : Continuous (P.weightedContPart hj₀ h₀ n) :=
  (P.isUniformlyEquicontinuous_weightedContPart hj₀ h₀).continuous n

/-- Existence of an `n`-independent modulus of continuity `ε_h` vanishing at `0` for
`weightedContPart hj₀ h₀`. -/
theorem exists_modulus_weightedContPart {j₀ : unitInterval → ℝ} (hj₀ : IsPiecewiseConstant j₀)
    (h₀ : C(unitInterval, ℝ)) : ∃ ε_h : ℝ → ℝ, Filter.Tendsto ε_h (nhds 0) (nhds 0) ∧
      ∀ (n : ℕ) (y y' : unitInterval),
        |P.weightedContPart hj₀ h₀ n y - P.weightedContPart hj₀ h₀ n y'| ≤
          ε_h |(y : ℝ) - (y' : ℝ)| := by
  let H := P.weightedContPart hj₀ h₀
  have hH_equi := P.isUniformlyEquicontinuous_weightedContPart hj₀ h₀
  let Rsum : ℕ → unitInterval → ℝ := fun n y ↦ ∑ l : Fin (rayDecompK hj₀),
    rayDecompCoeff hj₀ l * P.rayContPart (rayDecompPt hj₀ l) (rayDecompClosed hj₀ l) n y
  let B_H : ℝ := |j₀ 0| +
    (∑ l : Fin (rayDecompK hj₀), |rayDecompCoeff hj₀ l|) * (2 * P.distortionConst ^ 3) + supNorm h₀
  have hB_nn : 0 ≤ B_H := add_nonneg
    (add_nonneg (abs_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg zero_le_two (pow_nonneg P.distortionConst_pos.le 3)))) (supNorm_nonneg h₀)
  have hH_le : ∀ (n : ℕ) (y : unitInterval), |H n y| ≤ B_H := fun n y ↦ by
    have hR : |Rsum n y| ≤
        (∑ l : Fin (rayDecompK hj₀), |rayDecompCoeff hj₀ l|) * (2 * P.distortionConst ^ 3) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (P.abs_rayContPart_le _ _ n y)
          (abs_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm
    have hw := P.abs_weightedTransferOp_le n (IsBounded.continuous h₀) y
    change |j₀ 0 + Rsum n y + P.weightedTransferOp n h₀ y| ≤ B_H; dsimp only [B_H]
    linarith [abs_add_le (j₀ 0 + Rsum n y) (P.weightedTransferOp n h₀ y),
      abs_add_le (j₀ 0) (Rsum n y)]
  let S : ℝ → Set ℝ := fun t ↦ {r : ℝ | r = 0 ∨ ∃ (n : ℕ) (y y' : unitInterval),
    |(y : ℝ) - (y' : ℝ)| ≤ |t| ∧ r = |H n y - H n y'|}
  have hS_bdd : ∀ t : ℝ, BddAbove (S t) := fun t ↦ ⟨2 * B_H, by
    rintro r (rfl | ⟨n, y, y', -, rfl⟩); · linarith
    · linarith [abs_sub (H n y) (H n y'), hH_le n y, hH_le n y']⟩
  refine ⟨fun t ↦ sSup (S t), Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun n y y' ↦
    le_csSup (hS_bdd _) (Or.inr ⟨n, y, y', by rw [abs_of_nonneg (abs_nonneg _)], rfl⟩)⟩
  obtain ⟨δ, hδ_pos, hmod⟩ := isUniformlyEquicontinuous_iff.mp hH_equi (ε / 2) (half_pos hε)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht ⊢; rw [abs_of_nonneg (le_csSup (hS_bdd t) (Or.inl rfl))]
  have hle : sSup (S t) ≤ ε / 2 := csSup_le ⟨0, Or.inl rfl⟩ (by
    rintro r (rfl | ⟨n, y, y', hyy', rfl⟩); · exact (half_pos hε).le
    · exact (hmod n y' y (hyy'.trans_lt ht)).le)
  linarith

/-- The weighted transfer iterates `n ↦ weightedTransferOp n (j₀ + h₀)` form a piecewise
equicontinuous family with decomposition `weightedJumpPart hj₀ + weightedContPart hj₀ h₀`. -/
theorem isPiecewiseEquicontinuous_weightedTransferOp {j₀ : unitInterval → ℝ}
    (hj₀ : IsPiecewiseConstant j₀) (h₀ : C(unitInterval, ℝ)) :
    IsPiecewiseEquicontinuous (fun n ↦ P.weightedTransferOp n (j₀ + h₀))
      (P.weightedJumpPart hj₀) (P.weightedContPart hj₀ h₀) :=
  isPiecewiseEquicontinuous_iff.mpr ⟨P.weightedTransferOp_eq_jump_add_cont hj₀ h₀,
    fun n ↦ ⟨(P.isPiecewiseConstant_weightedJumpPart hj₀ n).isPureJump,
      (P.isPiecewiseConstant_weightedJumpPart hj₀ n).boundedVariationOn_univ⟩,
    P.tendsto_eVariationOn_weightedJumpPart_zero hj₀,
    P.isUniformlyEquicontinuous_weightedContPart hj₀ h₀⟩

end Decomposition

/-! ### Uniform decay of transfer iterates on zero-integral observables -/

/-- Uniform `supNorm` decay of `(P.transferOp)^[n] φ` to `0` for zero-integral `φ = h₀ + j₀`. -/
theorem tendsto_supNorm_iterate_transferOp_zero [Countable ι] (P : FundamentalPartition T ι)
    {φ : unitInterval → ℝ} (hφ : ∃ (h₀ : C(unitInterval, ℝ)) (j₀ : unitInterval → ℝ),
      IsPiecewiseConstant j₀ ∧ φ = h₀ + j₀) (hint : ∫ x : unitInterval, φ x = 0) :
    Filter.Tendsto (fun n : ℕ ↦ supNorm ((P.transferOp)^[n] φ)) Filter.atTop (nhds 0) := by
  rcases hφ with ⟨h₀, j₀, hj₀, rfl⟩
  let u : C(unitInterval, ℝ) := ⟨fun x ↦ (P.invariantDensity x)⁻¹,
    P.invariantDensity.continuous.inv₀ fun x ↦ (P.invariantDensity_pos x).ne'⟩
  obtain ⟨j₁, h₁, hj₁, hmul_decomp⟩ := hj₀.exists_mul_continuous_decomp u
  let h₂ : C(unitInterval, ℝ) := h₀ * u + h₁
  let f₀ : unitInterval → ℝ := fun x ↦ (h₀ x + j₀ x) / P.invariantDensity x
  have hf₀_eq : f₀ = j₁ + h₂ := funext fun x ↦ by
    have hju : j₀ x * (P.invariantDensity x)⁻¹ = j₁ x + h₁ x := hmul_decomp x
    change (h₀ x + j₀ x) / P.invariantDensity x = j₁ x + (h₀ x * (P.invariantDensity x)⁻¹ + h₁ x)
    rw [div_eq_mul_inv, add_mul, hju]; ring
  have hf₀_bdd : IsBounded f₀ := hf₀_eq ▸ hj₁.isBounded.add (IsBounded.continuous h₂)
  obtain ⟨Bφ, hBφ⟩ := isBounded_iff.mp ((IsBounded.continuous h₀).add hj₀.isBounded)
  let f : ℕ → unitInterval → ℝ := fun n ↦ P.weightedTransferOp n f₀
  have hf_bdd : ∀ n : ℕ, IsBounded (f n) := fun n ↦ P.isBounded_weightedTransferOp n hf₀_bdd
  have hf_anti : Antitone (fun n : ℕ ↦ supNorm (f n)) := antitone_nat_of_succ_le fun n ↦ by
    have hstep : f (n + 1) = P.weightedTransferOp 1 (f n) := by
      dsimp only [f]; rw [P.weightedTransferOp_comp 1 n hf₀_bdd, Nat.add_comm]
    exact hstep ▸ P.supNorm_weightedTransferOp_le 1 (hf_bdd n)
  have hf_bddBelow : BddBelow (Set.range fun n : ℕ ↦ supNorm (f n)) :=
    ⟨0, forall_mem_range.mpr fun n ↦ supNorm_nonneg (f n)⟩
  set L : ℝ := ⨅ n : ℕ, supNorm (f n)
  have hL_tend : Tendsto (fun n : ℕ ↦ supNorm (f n)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hf_anti hf_bddBelow
  have hL_le : ∀ n : ℕ, L ≤ supNorm (f n) := fun n ↦ ciInf_le hf_bddBelow n
  have hL_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L :=
      lt_of_le_of_ne (Real.iInf_nonneg fun n ↦ supNorm_nonneg (f n)) (Ne.symm hL_ne)
    have hpeq : IsPiecewiseEquicontinuous f (P.weightedJumpPart hj₁)
        (P.weightedContPart hj₁ h₂) := by
      dsimp only [f]; rw [hf₀_eq]; exact P.isPiecewiseEquicontinuous_weightedTransferOp hj₁ h₂
    obtain ⟨g, ns, hns_mono, hns_unif⟩ :=
      exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous hpeq
        ⟨supNorm f₀, fun n x ↦ P.abs_weightedTransferOp_le n hf₀_bdd x⟩
    have hg_bdd : IsBounded g := IsBounded.continuous g
    have hns_norm : Tendsto (fun k : ℕ ↦ supNorm (f (ns k) - g)) atTop (𝓝 0) :=
      (tendstoUniformly_iff_tendsto_supNorm (fun k ↦ hf_bdd (ns k)) hg_bdd).mp hns_unif
    have hg_norm_eq : supNorm g = L := tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm (fun k ↦ Real.norm_eq_abs _ ▸
        abs_supNorm_sub_supNorm_le (hf_bdd (ns k)) hg_bdd) hns_norm))
      (hL_tend.comp hns_mono.tendsto_atTop)
    have hg_int_zero : ∫ y : unitInterval, g y * P.invariantDensity y = 0 := by
      have hfn_mul : ∀ (n : ℕ) (y : unitInterval),
          f n y * P.invariantDensity y = P.nthTransferOp n ((h₀ : unitInterval → ℝ) + j₀) y := by
        intro n y; dsimp only [f, f₀]; rw [← P.nthTransferOp_div_invariantDensity,
          div_mul_cancel₀ _ (P.invariantDensity_pos y).ne']; rfl
      have hfn_meas : ∀ n : ℕ, Measurable (fun y ↦ f n y * P.invariantDensity y) := fun n ↦ by
        have hfn_eq : f n = P.weightedJumpPart hj₁ n + P.weightedContPart hj₁ h₂ n := by
          dsimp only [f]; rw [hf₀_eq]; exact P.weightedTransferOp_eq_jump_add_cont hj₁ h₂ n
        exact (hfn_eq ▸ (P.isPiecewiseConstant_weightedJumpPart hj₁ n).measurable.add
          (P.continuous_weightedContPart hj₁ h₂ n).measurable).mul
          P.invariantDensity.continuous.measurable
      have hfn_int : ∀ n : ℕ, ∫ y : unitInterval, f n y * P.invariantDensity y = 0 := fun n ↦ by
        simp_rw [hfn_mul n]
        rw [P.integral_nthTransferOp n (h₀.continuous.measurable.add hj₀.measurable) hBφ, hint]
      have hconst_int : Integrable (fun _ : unitInterval ↦ supNorm f₀ * P.distortionConst) volume :=
        integrable_const _
      have hlim_int := tendsto_integral_of_dominated_convergence
        (fun _ ↦ supNorm f₀ * P.distortionConst) (fun k ↦ (hfn_meas (ns k)).aestronglyMeasurable)
        hconst_int (fun k ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (P.invariantDensity_pos y)]
          exact mul_le_mul (P.abs_weightedTransferOp_le (ns k) hf₀_bdd y)
            (P.invariantDensity_bounds y).2 (P.invariantDensity_nonneg y) (supNorm_nonneg f₀))
        (Filter.Eventually.of_forall fun y ↦
          (hns_unif.tendsto_at y).mul_const (P.invariantDensity y))
      exact tendsto_nhds_unique hlim_int (tendsto_const_nhds.congr fun k ↦ (hfn_int (ns k)).symm)
    have hex_zero : ∃ z₀ : unitInterval, g z₀ = 0 := by
      by_contra hno_zero; push Not at hno_zero
      let ψ : unitInterval → ℝ := fun z ↦ g z * P.invariantDensity z
      have hψ_cont : Continuous ψ := g.continuous.mul P.invariantDensity.continuous
      have hψ_int : Integrable ψ volume :=
        hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hnot_pos : ¬ ∀ z : unitInterval, 0 < g z := fun hall_pos ↦ by
        obtain ⟨z_min, -, hz_min⟩ :=
          isCompact_univ.exists_isMinOn Set.univ_nonempty hψ_cont.continuousOn
        have hle : ψ z_min ≤ ∫ y : unitInterval, ψ y := by
          simpa using integral_mono (integrable_const _) hψ_int fun y ↦ hz_min (mem_univ y)
        linarith [mul_pos (hall_pos z_min) (P.invariantDensity_pos z_min), hg_int_zero]
      have hnot_neg : ¬ ∀ z : unitInterval, g z < 0 := fun hall_neg ↦ by
        obtain ⟨z_max, -, hz_max⟩ :=
          isCompact_univ.exists_isMaxOn Set.univ_nonempty hψ_cont.continuousOn
        have hge : ∫ y : unitInterval, ψ y ≤ ψ z_max := by
          simpa using integral_mono hψ_int (integrable_const _) fun y ↦ hz_max (mem_univ y)
        linarith [mul_neg_of_neg_of_pos (hall_neg z_max) (P.invariantDensity_pos z_max),
          hg_int_zero]
      push Not at hnot_pos hnot_neg
      obtain ⟨z₁, hz₁_le⟩ := hnot_pos; obtain ⟨z₂, hz₂_ge⟩ := hnot_neg
      let G : ℝ → ℝ := fun t ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (G z₁) (G z₂) := Set.Icc_subset_uIcc
        ⟨by simp [G, Set.projIcc_val, (lt_of_le_of_ne hz₁_le (hno_zero z₁)).le],
         by simp [G, Set.projIcc_val, (lt_of_le_of_ne hz₂_ge (hno_zero z₂).symm).le]⟩
      obtain ⟨t, -, ht⟩ :=
        intermediate_value_uIcc (g.continuous.comp continuous_projIcc).continuousOn h0_mem
      exact hno_zero (Set.projIcc (0 : ℝ) 1 zero_le_one t) ht
    obtain ⟨z₀, hz₀⟩ := hex_zero
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp g.continuous.continuousAt (L / 2) (half_pos hL_pos)
    set a : ℝ := max 0 ((z₀ : ℝ) - δ / 2); set b : ℝ := min 1 ((z₀ : ℝ) + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith [z₀.2.2]⟩, ⟨by linarith [z₀.2.1], by linarith⟩⟩
    have hg_on_ab : ∀ x : unitInterval, (x : ℝ) ∈ Set.Icc a b → |g x| ≤ L / 2 := fun x hx ↦ by
      have hdist : dist x z₀ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1, le_max_right (0 : ℝ) ((z₀ : ℝ) - δ / 2)],
          by linarith [hx.2, min_le_right (1 : ℝ) ((z₀ : ℝ) + δ / 2)]⟩
      have hlt := hδ hdist; rw [Real.dist_eq, hz₀, sub_zero] at hlt; exact hlt.le
    obtain ⟨m, hm_len⟩ := ((tendsto_order.mp P.tendsto_inv_expConst_mul_expRate_pow).2
      ((b - a) / 3) (by linarith)).exists
    let J : Set ℝ := Set.Ioo ((2 * a + b) / 3) ((a + 2 * b) / 3)
    have hJ_pos : 0 < volume J := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    let Bad_m : Set ℝ := Set.Icc (0 : ℝ) 1 \ ⋃ w : Fin m → ι, P.nthOpenInterval m w
    obtain ⟨x₀, hx₀J, hx₀_not_bad⟩ := Set.not_subset.mp fun hsub : J ⊆ Bad_m ↦ hJ_pos.ne'
      (measure_mono_null hsub ((P.countable_sdiff_iUnion_nthOpenInterval m).measure_zero volume))
    have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx₀J.1, le_max_left (0 : ℝ) ((z₀ : ℝ) - δ / 2)],
       by linarith [hx₀J.2, min_le_left (1 : ℝ) ((z₀ : ℝ) + δ / 2)]⟩
    have hx₀_union : x₀ ∈ ⋃ w : Fin m → ι, P.nthOpenInterval m w := by
      by_contra hnot; exact hx₀_not_bad ⟨hx₀_Icc, hnot⟩
    obtain ⟨w₀, hw₀_open⟩ := Set.mem_iUnion.mp hx₀_union
    have hw₀_sub : P.nthInterval m w₀ ⊆ Set.Icc a b := fun z hz ↦ by
      rw [P.nthInterval_def] at hz; rw [P.nthOpenInterval_def] at hw₀_open
      have hlen := (P.nthInterval_length_le m w₀).trans_lt hm_len
      exact ⟨by linarith [hz.1, hw₀_open.2, hx₀J.1], by linarith [hz.2, hw₀_open.1, hx₀J.2]⟩
    let α_w : ℝ := (P.nthRight m w₀ - P.nthLeft m w₀) / P.distortionConst ^ 3
    have hα_pos : 0 < α_w :=
      div_pos (sub_pos.mpr (P.nthLeft_lt_nthRight m w₀)) (pow_pos P.distortionConst_pos 3)
    let η : ℝ := α_w * L / 4; have hη_pos : 0 < η := by positivity
    have hwg_pt : ∀ y : unitInterval, |P.weightedTransferOp m g y| ≤ L - 2 * η := fun y ↦ by
      classical
      have hs_ite : Summable (fun w : Fin m → ι ↦
          if w = w₀ then (L / 2) * P.branchWeight m w₀ y else 0) :=
        summable_of_ne_finset_zero (s := {w₀}) fun w hw ↦
          ite_eq_right (Finset.notMem_singleton.mp hw)
      rw [P.weightedTransferOp_apply]
      refine (abs_tsum_le_of_le (((P.summable_branchWeight m y).mul_left L).sub hs_ite)
        fun w ↦ ?_).2.trans ?_
      · rw [abs_mul, abs_of_nonneg (P.branchWeight_nonneg m w y)]
        by_cases hw : w = w₀
        · subst hw; rw [ite_eq_left rfl, show L * P.branchWeight m w y -
            L / 2 * P.branchWeight m w y = (L / 2) * P.branchWeight m w y by ring]
          exact mul_le_mul_of_nonneg_right
            (hg_on_ab _ (hw₀_sub (P.nthInvBranch_mem_nthInterval m w y)))
            (P.branchWeight_nonneg m w y)
        · rw [ite_eq_right hw, sub_zero]
          exact mul_le_mul_of_nonneg_right (hg_norm_eq ▸ abs_le_supNorm hg_bdd _)
            (P.branchWeight_nonneg m w y)
      · rw [((P.summable_branchWeight m y).mul_left L).tsum_sub hs_ite, tsum_mul_left,
          P.tsum_branchWeight, mul_one, tsum_ite_eq]
        have hw_ge := P.length_div_distortionConst_cube_le_branchWeight m w₀ y
        dsimp only [η]; nlinarith
    have hwg_sup : supNorm (P.weightedTransferOp m g) ≤ L - 2 * η :=
      (supNorm_le_iff (P.isBounded_weightedTransferOp m hg_bdd)
        ((abs_nonneg _).trans (hwg_pt 0))).mpr hwg_pt
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hns_norm).2 η hη_pos).exists
    have hdecomp_fk : f (m + ns k) =
        P.weightedTransferOp m g + P.weightedTransferOp m (f (ns k) - g) := by
      calc
        f (m + ns k) = P.weightedTransferOp m (g + (f (ns k) - g)) := by
          dsimp only [f]; rw [← P.weightedTransferOp_comp m (ns k) hf₀_bdd]; congr 1; ext x; simp
        _ = P.weightedTransferOp m g + P.weightedTransferOp m (f (ns k) - g) :=
          P.weightedTransferOp_add m hg_bdd ((hf_bdd (ns k)).sub hg_bdd)
    have hle_sum := hdecomp_fk ▸ supNorm_add_le (P.isBounded_weightedTransferOp m hg_bdd)
      (P.isBounded_weightedTransferOp m ((hf_bdd (ns k)).sub hg_bdd))
    linarith [hL_le (m + ns k), P.supNorm_weightedTransferOp_le m ((hf_bdd (ns k)).sub hg_bdd)]
  rw [hL_zero] at hL_tend; refine squeeze_zero (fun _ ↦ supNorm_nonneg _) (fun n ↦ ?_)
    (by simpa using hL_tend.const_mul P.distortionConst)
  have hiter_eq : (P.transferOp)^[n] ((h₀ : unitInterval → ℝ) + j₀) =
      fun y ↦ P.invariantDensity y * f n y := by
    rw [P.iterate_transferOp_eq_nthTransferOp n hBφ]
    ext y; exact P.nthTransferOp_eq_invariantDensity_mul_weightedTransferOp n _ y
  rw [hiter_eq]; refine (supNorm_le_iff ((IsBounded.continuous P.invariantDensity).mul (hf_bdd n))
    (mul_nonneg P.distortionConst_pos.le (supNorm_nonneg (f n)))).mpr fun y ↦ ?_
  rw [Pi.mul_apply, abs_mul, abs_of_pos (P.invariantDensity_pos y)]
  exact mul_le_mul (P.invariantDensity_bounds y).2 (abs_le_supNorm (hf_bdd n) y)
    (abs_nonneg _) P.distortionConst_pos.le

/-- Uniform convergence `(P.transferOp)^[n] φ → 0` on `unitInterval` for zero-integral
`φ = h₀ + j₀`. -/
theorem tendstoUniformly_iterate_transferOp_zero [Countable ι] (P : FundamentalPartition T ι)
    {φ : unitInterval → ℝ} (hφ : ∃ (h₀ : C(unitInterval, ℝ)) (j₀ : unitInterval → ℝ),
      IsPiecewiseConstant j₀ ∧ φ = h₀ + j₀) (hint : ∫ x : unitInterval, φ x = 0) :
    TendstoUniformly (fun n : ℕ ↦ (P.transferOp)^[n] φ) 0 Filter.atTop := by
  have hφ_bdd : IsBounded φ := by
    rcases hφ with ⟨h₀, j₀, hj₀, rfl⟩; exact (IsBounded.continuous h₀).add hj₀.isBounded
  obtain ⟨B, hB⟩ := isBounded_iff.mp hφ_bdd
  have hiter_bdd : ∀ n : ℕ, IsBounded ((P.transferOp)^[n] φ) := fun n ↦ by
    rw [P.iterate_transferOp_eq_nthTransferOp n hB]
    exact isBounded_iff.mpr ⟨B * P.distortionConst, P.abs_nthTransferOp_le n hB⟩
  refine (tendstoUniformly_iff_tendsto_supNorm (g := (0 : unitInterval → ℝ)) hiter_bdd
    (IsBounded.const 0)).mpr ?_
  simpa only [sub_zero] using P.tendsto_supNorm_iterate_transferOp_zero hφ hint

end FundamentalPartition

/-! ### Interval mixing, equivalence with strong mixing, and mixing of CEIMs -/

/-- A transformation `T : unitInterval → unitInterval` is interval-mixing with respect to `m` if
`m` is finite, `T` preserves `m`, and `|m.real (T^[n] ⁻¹' A ∩ B) - m.real A * m.real B| → 0` for all
order-connected subsets `A, B ⊆ unitInterval`. -/
@[nolint defsWithUnderscore]
def IsIntervalMixing (T : unitInterval → unitInterval)
    (m : MeasureTheory.Measure unitInterval) : Prop :=
  MeasureTheory.IsFiniteMeasure m ∧ MeasureTheory.MeasurePreserving T m m ∧
    ∀ ⦃A B : Set unitInterval⦄, A.OrdConnected → B.OrdConnected →
      Filter.Tendsto (fun n : ℕ ↦ |m.real (T^[n] ⁻¹' A ∩ B) - m.real A * m.real B|)
        Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsIntervalMixing`. -/
theorem isIntervalMixing_def (T : unitInterval → unitInterval)
    (m : MeasureTheory.Measure unitInterval) : IsIntervalMixing T m =
      (MeasureTheory.IsFiniteMeasure m ∧ MeasureTheory.MeasurePreserving T m m ∧
        ∀ ⦃A B : Set unitInterval⦄, A.OrdConnected → B.OrdConnected →
          Filter.Tendsto (fun n : ℕ ↦ |m.real (T^[n] ⁻¹' A ∩ B) - m.real A * m.real B|)
            Filter.atTop (nhds 0)) := by rfl

/-- Logical characterization of `IsIntervalMixing`. -/
@[simp, grind =]
theorem isIntervalMixing_iff {T : unitInterval → unitInterval}
    {m : MeasureTheory.Measure unitInterval} : IsIntervalMixing T m ↔
      MeasureTheory.IsFiniteMeasure m ∧ MeasureTheory.MeasurePreserving T m m ∧
        ∀ ⦃A B : Set unitInterval⦄, A.OrdConnected → B.OrdConnected →
          Filter.Tendsto (fun n : ℕ ↦ |m.real (T^[n] ⁻¹' A ∩ B) - m.real A * m.real B|)
            Filter.atTop (nhds 0) := by rfl

private theorem isSetSemiring_ordConnected :
    MeasureTheory.IsSetSemiring {s : Set unitInterval | s.OrdConnected} where
  empty_mem := ordConnected_empty
  inter_mem _ hs _ ht := Set.OrdConnected.inter hs ht
  sdiff_eq_sUnion' s hs t ht := by
    classical
    have hs' : s.OrdConnected := hs; have ht' : t.OrdConnected := ht
    rcases t.eq_empty_or_nonempty with rfl | hne
    · refine ⟨{s}, by simp [hs'], by simp, by simp⟩
    · let L : Set unitInterval := {x ∈ s | ∀ y ∈ t, x < y}
      let U : Set unitInterval := {x ∈ s | ∀ y ∈ t, y < x}
      have hL : L.OrdConnected := ⟨fun x₁ hx₁ x₂ hx₂ z hz ↦
        ⟨hs'.out hx₁.1 hx₂.1 hz, fun y hy ↦ hz.2.trans_lt (hx₂.2 y hy)⟩⟩
      have hU : U.OrdConnected := ⟨fun x₁ hx₁ x₂ hx₂ z hz ↦
        ⟨hs'.out hx₁.1 hx₂.1 hz, fun y hy ↦ (hx₁.2 y hy).trans_le hz.1⟩⟩
      have hdisj : Disjoint L U := Set.disjoint_left.mpr fun z hzL hzU ↦ by
        obtain ⟨y₀, hy₀⟩ := hne; exact lt_asymm (hzL.2 y₀ hy₀) (hzU.2 y₀ hy₀)
      refine ⟨{L, U}, fun A hA ↦ ?_, fun A hA B hB hAB ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hA with rfl | hA'; · exact hL
        · exact Finset.mem_singleton.mp hA' ▸ hU
      · rw [Finset.coe_insert, Finset.coe_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · exact absurd rfl hAB
        · exact hdisj
        · exact hdisj.symm
        · exact absurd rfl hAB
      · ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
          Set.sUnion_singleton, Set.mem_sdiff, Set.mem_union, L, U, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hxs, hxt⟩ ↦ ?_, ?_⟩
        · by_cases hle : ∃ y ∈ t, y ≤ x
          · refine Or.inr ⟨hxs, fun y hy ↦ ?_⟩; by_contra hnot; push Not at hnot
            obtain ⟨y₁, hy₁t, hy₁x⟩ := hle; exact hxt (ht'.out hy₁t hy ⟨hy₁x, hnot⟩)
          · push Not at hle; exact Or.inl ⟨hxs, hle⟩
        · rintro (⟨hxs, hxL⟩ | ⟨hxs, hxU⟩)
          · exact ⟨hxs, fun hxt ↦ lt_irrefl x (hxL x hxt)⟩
          · exact ⟨hxs, fun hxt ↦ lt_irrefl x (hxU x hxt)⟩
private theorem measurableSpace_eq_generateFrom_ordConnected :
    (inferInstance : MeasurableSpace unitInterval) =
      MeasurableSpace.generateFrom {s : Set unitInterval | s.OrdConnected} := by
  refine le_antisymm ?_
    (MeasurableSpace.generateFrom_le fun _ hs ↦ measurableSet_of_ordConnected hs)
  rw [show (inferInstance : MeasurableSpace unitInterval) =
    MeasurableSpace.comap (Subtype.val : unitInterval → ℝ) (borel ℝ) by
      rw [← BorelSpace.measurable_eq (α := ℝ)]; rfl,
    borel_eq_generateFrom_Iio ℝ, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_mono ?_; rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  exact ⟨fun _ _ _ hy _ hz ↦ (Subtype.coe_le_coe.mpr hz.2).trans_lt hy⟩

/-- Equivalence of `IsIntervalMixing` and `MeasureTheory.IsStronglyMixing` on `unitInterval`. -/
theorem isIntervalMixing_iff_isStronglyMixing {T : unitInterval → unitInterval}
    {m : MeasureTheory.Measure unitInterval} [MeasureTheory.IsProbabilityMeasure m] :
    IsIntervalMixing T m ↔ MeasureTheory.IsStronglyMixing T m := by
  constructor
  · intro h; rcases isIntervalMixing_iff.mp h with ⟨_, hmp, hmix⟩
    refine MeasureTheory.IsStronglyMixing.of_generateFrom_isSetSemiring hmp
      isSetSemiring_ordConnected ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr ordConnected_univ, by simp⟩
      measurableSpace_eq_generateFrom_ordConnected fun A B hA hB ↦ ?_
    simp_rw [probReal_univ, mul_one]; exact tendsto_sub_nhds_zero_iff.mp
      (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hmix hA hB))
  · intro h; obtain ⟨hmp, hmix⟩ := MeasureTheory.isStronglyMixing_prob_iff.mp h
    refine isIntervalMixing_iff.mpr ⟨inferInstance, hmp, fun A B hA hB ↦ ?_⟩
    have hlim := (hmix (measurableSet_of_ordConnected hA)
      (measurableSet_of_ordConnected hB)).sub_const (m.real A * m.real B)
    rw [sub_self] at hlim; simpa only [abs_zero] using hlim.abs

/-- Every complete expanding interval map `T` is interval-mixing with respect to any `T`-invariant
probability measure `m` absolutely continuous with respect to Lebesgue measure. -/
theorem isIntervalMixing_of_isCEIM {T : unitInterval → unitInterval}
    {m : MeasureTheory.Measure unitInterval} [MeasureTheory.IsProbabilityMeasure m] (hT : IsCEIM T)
    (hmp : MeasureTheory.MeasurePreserving T m m) (hac : m ≪ MeasureTheory.volume) :
    IsIntervalMixing T m := by
  have hT_copy : IsCEIM T := hT; rcases (isCEIM_iff T).mp hT with ⟨ι, _, _, ⟨P⟩⟩
  have hm_eq : m = volume.withDensity fun x ↦ ENNReal.ofReal (P.invariantDensity x) := by
    rw [hT_copy.eq_invariantMeasure_of_absolutelyContinuous m hmp hac,
      hT_copy.invariantMeasure_eq_withDensity, ← (hT_copy.fundamentalPartition_invariant_eq P).2]
  have hρ_int : Integrable P.invariantDensity volume :=
    P.invariantDensity.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm_real : ∀ {S : Set unitInterval}, MeasurableSet S →
      m.real S = ∫ x in S, P.invariantDensity x := fun {S} hS ↦ by
    rw [measureReal_def, hm_eq, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
      hρ_int.integrableOn (Filter.Eventually.of_forall P.invariantDensity_nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ ↦ P.invariantDensity_nonneg x)]
  refine isIntervalMixing_iff.mpr ⟨inferInstance, hmp, fun A B hA hB ↦ ?_⟩
  have hA_meas := measurableSet_of_ordConnected hA; have hB_meas := measurableSet_of_ordConnected hB
  let φ : unitInterval → ℝ :=
    fun x ↦ B.indicator 1 x * P.invariantDensity x - m.real B * P.invariantDensity x
  have hind_mul : ∀ x : unitInterval, B.indicator (1 : unitInterval → ℝ) x * P.invariantDensity x =
      B.indicator P.invariantDensity x := fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
  obtain ⟨j₀, h₁, hj₀, hmul_B⟩ := (isPiecewiseConstant_indicator_ordConnected hB
    1).exists_mul_continuous_decomp P.invariantDensity
  let h₀ : C(unitInterval, ℝ) := h₁ - ContinuousMap.const unitInterval (m.real B) *
    P.invariantDensity
  have hφ_decomp : φ = (h₀ : unitInterval → ℝ) + j₀ := funext fun x ↦ by
    have hm : B.indicator (1 : unitInterval → ℝ) x * P.invariantDensity x = j₀ x + h₁ x := hmul_B x
    dsimp only [φ, h₀, Pi.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
      ContinuousMap.const_apply]; linarith
  have hφ_meas : Measurable φ := hφ_decomp ▸ h₀.continuous.measurable.add hj₀.measurable
  obtain ⟨Cφ, hCφ⟩ := isBounded_iff.mp (hφ_decomp ▸ (IsBounded.continuous h₀).add hj₀.isBounded)
  have hφ_int_zero : ∫ x : unitInterval, φ x = 0 := by
    have hint1 : Integrable (fun x ↦ B.indicator 1 x * P.invariantDensity x) volume := by
      simp_rw [hind_mul]; exact hρ_int.indicator hB_meas
    change ∫ x, (B.indicator 1 x * P.invariantDensity x - m.real B * P.invariantDensity x) = 0
    rw [integral_sub hint1 (hρ_int.const_mul (m.real B))]; simp_rw [hind_mul]
    rw [integral_indicator hB_meas, ← hm_real hB_meas, integral_const_mul,
      P.integral_invariantDensity, mul_one, sub_self]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (P.tendsto_supNorm_iterate_transferOp_zero ⟨h₀, j₀, hj₀, hφ_decomp⟩ hφ_int_zero)
  have hpreA_meas : MeasurableSet (T^[n] ⁻¹' A) := hA_meas.preimage (P.measurable.iterate n)
  have hrhs : ∫ x in T^[n] ⁻¹' A, φ x = m.real (T^[n] ⁻¹' A ∩ B) - m.real A * m.real B := by
    have hint1 : IntegrableOn (fun x ↦ B.indicator 1 x * P.invariantDensity x)
        (T^[n] ⁻¹' A) volume := by simp_rw [hind_mul]; exact (hρ_int.indicator hB_meas).integrableOn
    change ∫ x in T^[n] ⁻¹' A,
      (B.indicator 1 x * P.invariantDensity x - m.real B * P.invariantDensity x) = _
    rw [integral_sub hint1 (hρ_int.const_mul (m.real B)).integrableOn]; simp_rw [hind_mul]
    rw [setIntegral_indicator hB_meas, ← hm_real (hpreA_meas.inter hB_meas),
      integral_const_mul, ← hm_real hpreA_meas]
    have hpre_eq : m.real (T^[n] ⁻¹' A) = m.real A := by
      simp only [measureReal_def, (hmp.iterate n).measure_preimage hA_meas.nullMeasurableSet]
    rw [hpre_eq, mul_comm (m.real B)]
  rw [← hrhs, ← P.setIntegral_iterate_transferOp n hφ_meas hCφ hA_meas, ← Real.norm_eq_abs]
  have hiter_bdd : IsBounded ((P.transferOp)^[n] φ) := P.iterate_transferOp_eq_nthTransferOp n hCφ ▸
    isBounded_iff.mpr ⟨Cφ * P.distortionConst, P.abs_nthTransferOp_le n hCφ⟩
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs]; exact abs_le_supNorm hiter_bdd y)).trans ?_)
  rw [setIntegral_const]
  refine (mul_le_mul_of_nonneg_right ?_ (supNorm_nonneg _)).trans_eq (one_mul _)
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    ((measure_mono (Set.subset_univ A)).trans_eq (by simp))

/-- Every complete expanding interval map `T` is strongly mixing with respect to any `T`-invariant
probability measure `m` absolutely continuous with respect to Lebesgue measure. -/
theorem isStronglyMixing_of_isCEIM {T : unitInterval → unitInterval}
    {m : MeasureTheory.Measure unitInterval} [MeasureTheory.IsProbabilityMeasure m] (hT : IsCEIM T)
    (hmp : MeasureTheory.MeasurePreserving T m m) (hac : m ≪ MeasureTheory.volume) :
    MeasureTheory.IsStronglyMixing T m :=
  isIntervalMixing_iff_isStronglyMixing.mp (isIntervalMixing_of_isCEIM hT hmp hac)

/-- Every complete expanding interval map `T` is interval-mixing for `hT.invariantMeasure`. -/
theorem IsCEIM.isIntervalMixing_invariantMeasure {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    IsIntervalMixing T hT.invariantMeasure := by
  have := hT.isProbabilityMeasure_invariantMeasure
  exact isIntervalMixing_of_isCEIM hT hT.measurePreserving_invariantMeasure
    (hT.invariantMeasure_eq_withDensity ▸ withDensity_absolutelyContinuous _ _)

/-- Every complete expanding interval map `T` is strongly mixing for `hT.invariantMeasure`. -/
theorem IsCEIM.isStronglyMixing_invariantMeasure {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    MeasureTheory.IsStronglyMixing T hT.invariantMeasure := by
  have := hT.isProbabilityMeasure_invariantMeasure
  exact isIntervalMixing_iff_isStronglyMixing.mp hT.isIntervalMixing_invariantMeasure

end Papers.arxiv_2610_36292
