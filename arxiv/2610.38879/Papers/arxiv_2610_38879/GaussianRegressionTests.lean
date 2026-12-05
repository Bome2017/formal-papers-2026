module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.PriorMassAndConsistency
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Prediction Metric Covering, Gaussian Regression Testing, and Contraction Lemma

Formalizes the prediction semimetric, volumetric covering bound, likelihood-ratio testing,
KL-neighborhood denominator bound, and direct proof of `lem:gaussian-regression-contraction` of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`, Section 4.2 and
Appendix C.3), proved directly in Lean with standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2610_38879

section PredictionMetricAndCovering

/-- Empirical prediction norm `‖β‖ₙ = n^(-1/2) ‖Z β‖₂` (`04_theory.tex`, line 197). -/
def predNorm {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt n)⁻¹ * ‖Z.toEuclideanLin β‖

/-- Definitional unfolding of `predNorm`. -/
theorem predNorm_def {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d)) :
    predNorm Z β = (Real.sqrt n)⁻¹ * ‖Z.toEuclideanLin β‖ := (rfl)

/-- Standardized prediction semimetric `δₙ(β₁, β₂) = (σ √n)⁻¹ ‖Z (β₁ - β₂)‖₂`
(Appendix C.3). -/
def deltaSemimetric {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ⁻¹ * predNorm Z (β₁ - β₂)

/-- Definitional unfolding of `deltaSemimetric`. -/
theorem deltaSemimetric_def {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    deltaSemimetric Z σ β₁ β₂ = σ⁻¹ * predNorm Z (β₁ - β₂) := (rfl)

/-- `predNorm Z β` is nonnegative. -/
theorem predNorm_nonneg {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d)) : 0 ≤ predNorm Z β :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (norm_nonneg _)

/-- `deltaSemimetric Z σ β₁ β₂` is nonnegative for `0 ≤ σ`. -/
theorem deltaSemimetric_nonneg {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) : 0 ≤ deltaSemimetric Z σ β₁ β₂ :=
  mul_nonneg (inv_nonneg.mpr hσ) (predNorm_nonneg Z _)

/-- `deltaSemimetric` vanishes on equal points. -/
@[simp]
theorem deltaSemimetric_self {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (β : EuclideanSpace ℝ (Fin d)) : deltaSemimetric Z σ β β = 0 := by
  simp [deltaSemimetric_def, predNorm_def]

/-- `deltaSemimetric` is symmetric. -/
theorem deltaSemimetric_symm {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    deltaSemimetric Z σ β₁ β₂ = deltaSemimetric Z σ β₂ β₁ := by
  simp only [deltaSemimetric_def, predNorm_def]
  rw [show β₁ - β₂ = -(β₂ - β₁) by abel, map_neg, norm_neg]

/-- `deltaSemimetric` satisfies the triangle inequality when `0 ≤ σ`. -/
theorem deltaSemimetric_triangle {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (β₁ β₂ β₃ : EuclideanSpace ℝ (Fin d)) :
    deltaSemimetric Z σ β₁ β₃ ≤
      deltaSemimetric Z σ β₁ β₂ + deltaSemimetric Z σ β₂ β₃ := by
  simp only [deltaSemimetric_def, predNorm_def]
  have hsub : β₁ - β₃ = (β₁ - β₂) + (β₂ - β₃) := by abel
  rw [hsub, map_add]
  calc σ⁻¹ * ((Real.sqrt n)⁻¹ * ‖Z.toEuclideanLin (β₁ - β₂) + Z.toEuclideanLin (β₂ - β₃)‖)
      ≤ σ⁻¹ * ((Real.sqrt n)⁻¹ *
          (‖Z.toEuclideanLin (β₁ - β₂)‖ + ‖Z.toEuclideanLin (β₂ - β₃)‖)) := by
        gcongr; exact norm_add_le _ _
    _ = σ⁻¹ * ((Real.sqrt n)⁻¹ * ‖Z.toEuclideanLin (β₁ - β₂)‖) +
          σ⁻¹ * ((Real.sqrt n)⁻¹ * ‖Z.toEuclideanLin (β₂ - β₃)‖) := by ring

private lemma deltaSemimetric_smul_zero {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    deltaSemimetric Z σ (c • x) 0 = c * deltaSemimetric Z σ x 0 := by
  simp only [deltaSemimetric_def, predNorm_def, sub_zero, map_smul, norm_smul,
    Real.norm_of_nonneg hc]
  ring

private lemma norm_sub_eq_sigma_sqrt_delta {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    ‖Z.toEuclideanLin (β₁ - β₂)‖ = σ * Real.sqrt n * deltaSemimetric Z σ β₁ β₂ := by
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [deltaSemimetric_def, predNorm_def]
  field_simp [hσ.ne', hsqrt.ne']

private lemma continuous_predNorm {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) :
    Continuous (predNorm Z) :=
  continuous_const.mul Z.toEuclideanLin.continuous_of_finiteDimensional.norm

private lemma continuous_deltaSemimetric {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun β ↦ deltaSemimetric Z σ β β₀) :=
  continuous_const.mul ((continuous_predNorm Z).comp (continuous_id.sub continuous_const))

/-- Equivalence between Rayleigh bounds on `Z` and bounds on `predNorm Z`. -/
theorem predNorm_bounds_of_rayleigh {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    {Λmin Λmax : ℝ} (hn : 0 < n)
    (hray : ∀ v : EuclideanSpace ℝ (Fin d),
      Λmin * Real.sqrt n * ‖v‖ ≤ ‖Z.toEuclideanLin v‖ ∧
        ‖Z.toEuclideanLin v‖ ≤ Λmax * Real.sqrt n * ‖v‖)
    (v : EuclideanSpace ℝ (Fin d)) :
    Λmin * ‖v‖ ≤ predNorm Z v ∧ predNorm Z v ≤ Λmax * ‖v‖ := by
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [predNorm_def]
  refine ⟨?_, ?_⟩
  · rw [le_inv_mul_iff₀ hsqrt]
    simpa [mul_assoc, mul_comm (Real.sqrt n)] using (hray v).1
  · rw [inv_mul_le_iff₀ hsqrt]
    simpa [mul_assoc, mul_comm (Real.sqrt n)] using (hray v).2

/-- Equivalence between Rayleigh bounds on `Z` and bounds on `deltaSemimetric Z σ`. -/
theorem deltaSemimetric_bounds_of_rayleigh {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    {Λmin Λmax σ : ℝ} (hσ : 0 < σ) (hn : 0 < n)
    (hray : ∀ v : EuclideanSpace ℝ (Fin d),
      Λmin * Real.sqrt n * ‖v‖ ≤ ‖Z.toEuclideanLin v‖ ∧
        ‖Z.toEuclideanLin v‖ ≤ Λmax * Real.sqrt n * ‖v‖)
    (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    (Λmin / σ) * ‖β₁ - β₂‖ ≤ deltaSemimetric Z σ β₁ β₂ ∧
      deltaSemimetric Z σ β₁ β₂ ≤ (Λmax / σ) * ‖β₁ - β₂‖ := by
  have hb := predNorm_bounds_of_rayleigh Z hn hray (β₁ - β₂)
  rw [deltaSemimetric_def]
  refine ⟨?_, ?_⟩
  · calc (Λmin / σ) * ‖β₁ - β₂‖ = σ⁻¹ * (Λmin * ‖β₁ - β₂‖) := by ring
      _ ≤ σ⁻¹ * predNorm Z (β₁ - β₂) := mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.mpr hσ.le)
  · calc σ⁻¹ * predNorm Z (β₁ - β₂) ≤ σ⁻¹ * (Λmax * ‖β₁ - β₂‖) :=
          mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr hσ.le)
      _ = (Λmax / σ) * ‖β₁ - β₂‖ := by ring

private lemma exists_max_nat_of_le {P : ℕ → Prop} {N : ℕ}
    (h0 : P 0) (hle : ∀ m, P m → m ≤ N) :
    ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
  suffices h : ∀ dist k, P k → N - k ≤ dist → ∃ k', P k' ∧ ∀ m, P m → m ≤ k' from
    h N 0 h0 (Nat.sub_le N 0)
  intro dist
  induction dist with
  | zero =>
    intro k hk hsub
    exact ⟨k, hk, fun m hm ↦ (hle m hm).trans (by omega)⟩
  | succ dist ih =>
    intro k hk hsub
    by_cases hmax : ∀ m, P m → m ≤ k
    · exact ⟨k, hk, hmax⟩
    · push Not at hmax
      obtain ⟨m, hm, hkm⟩ := hmax
      exact ih m hm (by have := hle m hm; omega)

private lemma exists_norm_lower_bound_of_injective {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : EuclideanSpace ℝ (Fin d), c₀ * ‖x‖ ≤ ‖Z.toEuclideanLin x‖ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    simp [Subsingleton.eq_zero x]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hd_pos⟩ 1, by
      simp [S, EuclideanSpace.single, PiLp.norm_single]⟩
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖Z.toEuclideanLin x‖) S :=
      Z.toEuclideanLin.continuous_of_finiteDimensional.norm.continuousOn
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hcont
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
    have hZ_inj : Function.Injective Z.toEuclideanLin := fun x y hxy ↦
      WithLp.ofLp_injective 2 (hZ (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hxy))
    have hZu_ne : Z.toEuclideanLin u₀ ≠ 0 := fun h0 ↦ hu₀_ne (hZ_inj (by simpa using h0))
    refine ⟨‖Z.toEuclideanLin u₀‖, norm_pos_iff.mpr hZu_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ S := by
        simp only [S, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hx_pos.ne'
      have hmin : ‖Z.toEuclideanLin u₀‖ ≤ ‖Z.toEuclideanLin (‖x‖⁻¹ • x)‖ := hu₀_min hunit
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hmin
      simpa [mul_comm] using (le_inv_mul_iff₀ hx_pos).mp hmin

/-- Volumetric covering number lemma in the prediction semimetric `deltaSemimetric`
(Appendix C.3). -/
theorem deltaSemimetric_covering {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) {σ r R : ℝ}
    (hσ : 0 < σ) (hn : 0 < n) (hr : 0 < r) (hR : 0 ≤ R)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ β ∈ T, deltaSemimetric Z σ β β₀ ≤ R) ∧
        (T.card : ℝ) ≤ (1 + 2 * R / r) ^ d ∧
        ∀ β : EuclideanSpace ℝ (Fin d), deltaSemimetric Z σ β β₀ ≤ R →
          ∃ β₁ ∈ T, deltaSemimetric Z σ β β₁ ≤ r := by
  let B : EuclideanSpace ℝ (Fin d) → ℝ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun c ρ ↦ {β | deltaSemimetric Z σ β c ≤ ρ}
  have hB_meas : ∀ c ρ, MeasurableSet (B c ρ) := fun c ρ ↦
    (isClosed_le (continuous_deltaSemimetric Z σ c) continuous_const).measurableSet
  have hB_trans : ∀ c ρ, volume (B c ρ) = volume (B 0 ρ) := fun c ρ ↦ by
    have hpre : B c ρ = (fun x ↦ x + (-c)) ⁻¹' B 0 ρ := by
      ext x
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, deltaSemimetric_def, predNorm_def,
        sub_zero, ← sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right volume (-c) (B 0 ρ)]
  have hB_scale : ∀ {ρ : ℝ}, 0 < ρ → volume (B 0 ρ) = ENNReal.ofReal (ρ ^ d) * volume (B 0 1) := by
    intro ρ hρ
    have hsmul : B 0 ρ = ρ • B 0 1 := by
      ext x
      simp only [B, Set.mem_ofPred_eq, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨ρ⁻¹ • x, ?_, ?_⟩
        · rw [deltaSemimetric_smul_zero Z σ (inv_nonneg.mpr hρ.le)]
          exact (inv_mul_le_one₀ hρ).mpr hx
        · rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      · rintro ⟨y, hy, rfl⟩
        rw [deltaSemimetric_smul_zero Z σ hρ.le]
        exact mul_le_of_le_one_right hρ.le hy
    rw [hsmul, Measure.addHaar_smul_of_nonneg volume hρ.le (B 0 1), finrank_euclideanSpace_fin]
  have hB1_pos : 0 < volume (B 0 1) := by
    let L := Z.toEuclideanLin.toContinuousLinearMap
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let ε₀ : ℝ := (σ * Real.sqrt n) / (‖L‖ + 1)
    have hε₀ : 0 < ε₀ := div_pos (mul_pos hσ hsqrt) (by positivity)
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε₀ ⊆ B 0 1 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hmul : ‖Z.toEuclideanLin x‖ ≤ σ * Real.sqrt n := by
        calc ‖Z.toEuclideanLin x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
          _ ≤ (‖L‖ + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
          _ ≤ (‖L‖ + 1) * ε₀ := mul_le_mul_of_nonneg_left hx.le (by positivity)
          _ = σ * Real.sqrt n := by simp only [ε₀]; field_simp [show ‖L‖ + 1 ≠ 0 by positivity]
      simp only [B, Set.mem_ofPred_eq, deltaSemimetric_def, predNorm_def, sub_zero]
      rw [← mul_assoc, ← mul_inv, inv_mul_le_one₀ (mul_pos hσ hsqrt)]
      exact hmul
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hε₀⟩).trans_le
      (measure_mono hsub)
  have hB1_lt_top : volume (B 0 1) < ⊤ := by
    obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_lower_bound_of_injective Z hZ
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsub : B 0 1 ⊆ Metric.closedBall 0 ((σ * Real.sqrt n) / c₀) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [B, Set.mem_ofPred_eq, deltaSemimetric_def, predNorm_def, sub_zero] at hx
      rw [← mul_assoc, ← mul_inv, inv_mul_le_one₀ (mul_pos hσ hsqrt)] at hx
      exact (le_div_iff₀' hc₀).mpr ((hlow x).trans hx)
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hsep_bound : ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ S, deltaSemimetric Z σ x β₀ ≤ R) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < deltaSemimetric Z σ x y) →
      (S.card : ℝ) ≤ (1 + 2 * R / r) ^ d := by
    intro S hS_in hS_sep
    have hdisj : (S : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x ↦ B x (r / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      dsimp only [B, Set.mem_ofPred_eq] at hzx hzy
      have htri := deltaSemimetric_triangle Z hσ.le x z y
      rw [deltaSemimetric_symm Z σ x z] at htri
      exact (hS_sep x hx y hy hxy).not_ge (by linarith)
    have hsub_union : (⋃ x ∈ S, B x (r / 2)) ⊆ B β₀ (R + r / 2) := by
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨x, hxS, hzx⟩ := hz
      dsimp only [B, Set.mem_ofPred_eq] at hzx ⊢
      exact (deltaSemimetric_triangle Z hσ.le z x β₀).trans (by linarith [hS_in x hxS])
    have hvol_le : ∑ x ∈ S, volume (B x (r / 2)) ≤ volume (B β₀ (R + r / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun x _ ↦ hB_meas x (r / 2))]
      exact measure_mono hsub_union
    have hvol_lhs : ∑ x ∈ S, volume (B x (r / 2)) =
        (S.card : ℝ≥0∞) * (ENNReal.ofReal ((r / 2) ^ d) * volume (B 0 1)) := by
      simp_rw [hB_trans _ (r / 2), hB_scale (half_pos hr), Finset.sum_const, nsmul_eq_mul]
    have hvol_rhs : volume (B β₀ (R + r / 2)) =
        ENNReal.ofReal ((R + r / 2) ^ d) * volume (B 0 1) := by
      rw [hB_trans β₀ (R + r / 2), hB_scale (by linarith)]
    rw [hvol_lhs, hvol_rhs, ← mul_assoc] at hvol_le
    have hcancel : (S.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ d) ≤
        ENNReal.ofReal ((R + r / 2) ^ d) :=
      (ENNReal.mul_le_mul_iff_left hB1_pos.ne' hB1_lt_top.ne).mp hvol_le
    have hreal : (S.card : ℝ) * (r / 2) ^ d ≤ (R + r / 2) ^ d := by
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcancel
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg (half_pos hr).le d),
        ENNReal.toReal_ofReal (pow_nonneg (by linarith) d)] at htoReal
      exact htoReal
    calc (S.card : ℝ) ≤ (R + r / 2) ^ d / (r / 2) ^ d :=
          (le_div_iff₀ (pow_pos (half_pos hr) d)).mpr hreal
      _ = ((R + r / 2) / (r / 2)) ^ d := (div_pow _ _ d).symm
      _ = (1 + 2 * R / r) ^ d := by congr 1; field_simp [hr.ne']; ring
  let P_card : ℕ → Prop := fun k ↦ ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    S.card = k ∧ (∀ x ∈ S, deltaSemimetric Z σ x β₀ ≤ R) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < deltaSemimetric Z σ x y)
  have hPle : ∀ m, P_card m → m ≤ Nat.floor ((1 + 2 * R / r) ^ d) := by
    rintro m ⟨S, rfl, h1, h2⟩
    exact Nat.le_floor (hsep_bound S h1 h2)
  obtain ⟨kmax, ⟨T, hkcard, hT_in, hT_sep⟩, hkmax⟩ :=
    exists_max_nat_of_le ⟨∅, rfl, by simp, by simp⟩ hPle
  refine ⟨T, hT_in, hsep_bound T hT_in hT_sep, fun β hβ ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hnot_mem : β ∉ T := fun hmem ↦ by
    have := hnone β hmem
    rw [deltaSemimetric_self] at this
    linarith
  have hS_in : ∀ x ∈ insert β T, deltaSemimetric Z σ x β₀ ≤ R := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact hβ
    · exact hT_in x hxT
  have hS_sep : ∀ x ∈ insert β T, ∀ y ∈ insert β T, x ≠ y → r < deltaSemimetric Z σ x y :=
    fun x hx y hy hxy ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxT <;>
        rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact absurd rfl hxy
      · exact hnone y hyT
      · rw [deltaSemimetric_symm]; exact hnone x hxT
      · exact hT_sep x hxT y hyT hxy
  have hbig := hkmax (insert β T).card ⟨insert β T, rfl, hS_in, hS_sep⟩
  rw [Finset.card_insert_of_notMem hnot_mem, hkcard] at hbig
  omega

end PredictionMetricAndCovering

section GaussianRegressionLRTAndKL

private def lrtSet {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar β₁ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin n)) :=
  let Δ := Z.toEuclideanLin (β₁ - βStar)
  {e | ‖Δ‖ ^ 2 / 2 < ⟪Δ, e⟫}

private lemma measurableSet_lrtSet {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar β₁ : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (lrtSet Z βStar β₁) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

private def likRatio {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (β : EuclideanSpace ℝ (Fin d)) (e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp ((‖e‖ ^ 2 - ‖e - Z.toEuclideanLin (β - βStar)‖ ^ 2) / (2 * σ ^ 2))

private lemma continuous_likRatio_beta {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun β ↦ likRatio Z βStar σ β e) := by
  unfold likRatio
  exact Real.continuous_exp.comp (((continuous_const.sub ((continuous_const.sub
    (Z.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))).norm.pow 2))).div_const _)

private lemma measurable_uncurry_likRatio {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measurable (Function.uncurry fun (β : EuclideanSpace ℝ (Fin d))
      (e : EuclideanSpace ℝ (Fin n)) ↦ ENNReal.ofReal (likRatio Z βStar σ β e)) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      likRatio Z βStar σ p.1 p.2) := by
    unfold likRatio
    refine Real.continuous_exp.comp (((continuous_snd.norm.pow 2).sub
      ((continuous_snd.sub (Z.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_fst.sub continuous_const))).norm.pow 2)).div_const _)
  exact hcont.measurable.ennreal_ofReal

private lemma map_inner_smul_one_eq_gaussianReal {n : ℕ} (m q : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map (fun e ↦ ⟪q, e⟫) =
      gaussianReal ⟪q, m⟫ (σ ^ 2 * ‖q‖ ^ 2).toNNReal := by
  have h := TauCeti.Probability.map_inner_multivariateGaussian m q
    (Matrix.PosSemidef.one.smul (sq_nonneg σ))
  have hvar : ⟪q, (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin q⟫ =
      σ ^ 2 * ‖q‖ ^ 2 := by
    simp only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsmul : WithLp.toLp 2 (σ ^ 2 • q.ofLp) = σ ^ 2 • q := rfl
    rw [hsmul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hvar] at h
  exact h

private lemma gaussian_lrt_typeI_bound {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar β₁ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n)
    (hpos : 0 < deltaSemimetric Z σ β₁ βStar) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (lrtSet Z βStar β₁) ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 8)) := by
  let Δ := Z.toEuclideanLin (β₁ - βStar)
  have hΔ_pos : 0 < ‖Δ‖ := by
    rw [norm_sub_eq_sigma_sqrt_delta Z hσ hn]; positivity
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let c : ℝ := (σ * ‖Δ‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hσ hΔ_pos)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun e ↦ c * ⟪Δ, e⟫
  have hf_meas : Measurable f :=
    (continuous_const.mul (continuous_const.inner continuous_id)).measurable
  have hmap_f : μ₀.map f = gaussianReal 0 1 := by
    have hcomp : μ₀.map f = (μ₀.map (fun e ↦ ⟪Δ, e⟫)).map (fun t ↦ 0 + c * t) := by
      have hg_m : Measurable (fun t : ℝ ↦ 0 + c * t) := by fun_prop
      have hf_m : Measurable (fun e : EuclideanSpace ℝ (Fin n) ↦ ⟪Δ, e⟫) := by fun_prop
      rw [Measure.map_map hg_m hf_m]
      simp [f, Function.comp_def]
    rw [hcomp, map_inner_smul_one_eq_gaussianReal 0 Δ σ,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [inner_zero_right, mul_zero, add_zero]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    simp only [c]
    field_simp [hσ.ne', hΔ_pos.ne']
  have hpre : lrtSet Z βStar β₁ = f ⁻¹' Set.Ioi (‖Δ‖ / (2 * σ)) := by
    ext e
    simp only [lrtSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, f, Δ]
    have h1 : ‖Δ‖ / (2 * σ) = c * (‖Δ‖ ^ 2 / 2) := by
      simp only [c, Δ]; field_simp [hσ.ne', hΔ_pos.ne']
    rw [h1]
    exact (mul_lt_mul_iff_right₀ hc_pos).symm
  have hreal : μ₀.real (lrtSet Z βStar β₁) ≤
      Real.exp (-(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 8) := by
    rw [hpre, Measure.real_def, ← Measure.map_apply hf_meas measurableSet_Ioi, hmap_f,
      ← Measure.real_def, ← gaussianQ_eq_measureReal_Ioi]
    have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := ‖Δ‖ / (2 * σ)) (by positivity)
    have harg : -((‖Δ‖ / (2 * σ)) ^ 2) / 2 = -(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 8 := by
      simp only [deltaSemimetric_def, predNorm_def, Δ, mul_pow, div_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hσ.ne']
      ring
    rw [harg] at hq
    exact hq.trans (mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num))
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma smul_one_inv {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hσ).ne',
    one_smul, Matrix.one_mul]

private lemma lintegral_likRatio_eq_multivariateGaussian {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar β : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    ∫⁻ e in S, ENNReal.ofReal (likRatio Z βStar σ β e)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      multivariateGaussian (Z.toEuclideanLin (β - βStar))
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) S := by
  let Cov : Matrix (Fin n) (Fin n) ℝ := σ ^ 2 • 1
  have hCov_pos : Cov.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  let m : EuclideanSpace ℝ (Fin n) := Z.toEuclideanLin (β - βStar)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hCov_pos 0,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hCov_pos m,
    withDensity_apply _ hS,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 Cov)
      (by
        have hcont : Continuous (fun e ↦ likRatio Z βStar σ β e) := by
          unfold likRatio
          exact Real.continuous_exp.comp (((continuous_id.norm.pow 2).sub
            ((continuous_id.sub continuous_const).norm.pow 2)).div_const _)
        exact hcont.measurable.ennreal_ofReal)
      hS]
  refine setLIntegral_congr_fun hS fun e _ ↦ ?_
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def, likRatio]
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 Cov e)]
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
  congr 1
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x, Cov⁻¹.toEuclideanLin x⟫ = ‖x‖ ^ 2 / σ ^ 2 := fun x ↦ by
    have hsmul : Cov⁻¹.toEuclideanLin x = (σ ^ 2)⁻¹ • x := by
      apply WithLp.ofLp_injective 2
      simp [Cov, smul_one_inv hσ]
    rw [hsmul, real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  have hq0 := hquad e
  have hqm := hquad (e - m)
  rw [hq0, hqm, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [m]
  ring

private lemma gaussian_lrt_typeII_bound {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar β₁ β : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n)
    (hpos : 0 < deltaSemimetric Z σ β₁ βStar)
    (hclose : deltaSemimetric Z σ β β₁ ≤ deltaSemimetric Z σ β₁ βStar / 4) :
    ∫⁻ e in (lrtSet Z βStar β₁)ᶜ, ENNReal.ofReal (likRatio Z βStar σ β e)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 32)) := by
  rw [lintegral_likRatio_eq_multivariateGaussian Z βStar β hσ
    (measurableSet_lrtSet Z βStar β₁).compl]
  let Δ := Z.toEuclideanLin (β₁ - βStar)
  let Δβ := Z.toEuclideanLin (β - βStar)
  have hΔ_pos : 0 < ‖Δ‖ := by
    rw [norm_sub_eq_sigma_sqrt_delta Z hσ hn]; positivity
  let μβ := multivariateGaussian Δβ (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let c : ℝ := (σ * ‖Δ‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hσ hΔ_pos)
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun e ↦ c * ⟪Δ, Δβ - e⟫
  have hh_meas : Measurable h :=
    (continuous_const.mul (continuous_const.inner (continuous_const.sub continuous_id))).measurable
  have hmap_h : μβ.map h = gaussianReal 0 1 := by
    have hcomp : μβ.map h = (μβ.map (fun e ↦ ⟪Δ, e⟫)).map (fun t ↦ c * ⟪Δ, Δβ⟫ + (-c) * t) := by
      have hg_m : Measurable (fun t : ℝ ↦ c * ⟪Δ, Δβ⟫ + (-c) * t) := by fun_prop
      have hf_m : Measurable (fun e : EuclideanSpace ℝ (Fin n) ↦ ⟪Δ, e⟫) := by fun_prop
      rw [Measure.map_map hg_m hf_m]
      refine congrArg (fun g ↦ μβ.map g) ?_
      funext e
      simp only [Function.comp_apply, h, inner_sub_right]
      ring
    rw [hcomp, map_inner_smul_one_eq_gaussianReal Δβ Δ σ,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ (by positivity),
        neg_sq]
      simp only [c]
      field_simp [hσ.ne', hΔ_pos.ne']
  have hdiff_norm : ‖Δβ - Δ‖ ≤ ‖Δ‖ / 4 := by
    have heq1 : Δβ - Δ = Z.toEuclideanLin (β - β₁) := by
      simp only [Δβ, Δ, ← map_sub]
      congr 1; abel
    rw [heq1, norm_sub_eq_sigma_sqrt_delta Z hσ hn, norm_sub_eq_sigma_sqrt_delta Z hσ hn]
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    nlinarith [mul_pos hσ hsqrt]
  have hmean_ge : (3 / 4 : ℝ) * ‖Δ‖ ^ 2 ≤ ⟪Δ, Δβ⟫ := by
    have hid : ⟪Δ, Δβ⟫ = ‖Δ‖ ^ 2 + ⟪Δ, Δβ - Δ⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hneg := real_inner_le_norm (-Δ) (Δβ - Δ)
    rw [inner_neg_left, norm_neg] at hneg
    have hmul : ‖Δ‖ * ‖Δβ - Δ‖ ≤ ‖Δ‖ * (‖Δ‖ / 4) :=
      mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg Δ)
    linarith
  have hsub : (lrtSet Z βStar β₁)ᶜ ⊆ h ⁻¹' Set.Ici (‖Δ‖ / (4 * σ)) := by
    intro e he
    simp only [lrtSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at he
    simp only [Set.mem_preimage, Set.mem_Ici, h]
    have hinner : ‖Δ‖ ^ 2 / 4 ≤ ⟪Δ, Δβ - e⟫ := by
      rw [inner_sub_right]; linarith
    calc ‖Δ‖ / (4 * σ) = c * (‖Δ‖ ^ 2 / 4) := by
          simp only [c]; field_simp [hσ.ne', hΔ_pos.ne']
      _ ≤ c * ⟪Δ, Δβ - e⟫ := mul_le_mul_of_nonneg_left hinner hc_pos.le
  have hIci_eq : (gaussianReal 0 1).real (Set.Ici (‖Δ‖ / (4 * σ))) =
      gaussianQ (‖Δ‖ / (4 * σ)) := by
    rw [gaussianQ_eq_measureReal_Ioi, Measure.real, Measure.real]
    congr 1
    rw [← Set.Ioi_union_left (a := ‖Δ‖ / (4 * σ)), Set.union_comm]
    have hnull : gaussianReal 0 1 {‖Δ‖ / (4 * σ)} = 0 := by
      have _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton _
    exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hnull, zero_add]))
      (measure_mono Set.subset_union_right)
  have hreal : μβ.real (lrtSet Z βStar β₁)ᶜ ≤
      Real.exp (-(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 32) := by
    calc μβ.real (lrtSet Z βStar β₁)ᶜ
        ≤ μβ.real (h ⁻¹' Set.Ici (‖Δ‖ / (4 * σ))) := measureReal_mono hsub
      _ = (gaussianReal 0 1).real (Set.Ici (‖Δ‖ / (4 * σ))) := by
          rw [Measure.real_def, ← Measure.map_apply hh_meas measurableSet_Ici, hmap_h,
            Measure.real_def]
      _ = gaussianQ (‖Δ‖ / (4 * σ)) := hIci_eq
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(‖Δ‖ / (4 * σ)) ^ 2 / 2) :=
          gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity)
      _ ≤ Real.exp (-(‖Δ‖ / (4 * σ)) ^ 2 / 2) :=
          mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 32) := by
          congr 1
          simp only [deltaSemimetric_def, predNorm_def, Δ, mul_pow, div_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg n)]
          field_simp [hσ.ne']
          ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top μβ _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma kl_denom_goodSet_bound {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar : EuclideanSpace ℝ (Fin d)) {σ eps : ℝ} (hσ : 0 < σ) (hn : 0 < n) (heps : 0 < eps)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    (hQ_pos : 0 < Q.real {β | deltaSemimetric Z σ β βStar ≤ eps}) :
    ∃ goodSet : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet goodSet ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) goodSetᶜ ≤
        ENNReal.ofReal ((4 / 9 : ℝ) * ((n : ℝ) * eps ^ 2)⁻¹) ∧
      ∀ e ∈ goodSet,
        ENNReal.ofReal (Q.real {β | deltaSemimetric Z σ β βStar ≤ eps} *
            Real.exp (-2 * (n : ℝ) * eps ^ 2)) ≤
          ∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q := by
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := {β | deltaSemimetric Z σ β βStar ≤ eps}
  have hB₀_meas : MeasurableSet B₀ :=
    (isClosed_le (continuous_deltaSemimetric Z σ βStar) continuous_const).measurableSet
  have hQB₀_ne0 : Q B₀ ≠ 0 := fun h0 ↦ by
    rw [Measure.real, show Q {β | deltaSemimetric Z σ β βStar ≤ eps} = 0 from h0,
      ENNReal.toReal_zero] at hQ_pos
    exact lt_irrefl 0 hQ_pos
  let Qtilde : Measure (EuclideanSpace ℝ (Fin d)) := ProbabilityTheory.cond Q B₀
  have _ : IsProbabilityMeasure Qtilde := ProbabilityTheory.cond_isProbabilityMeasure hQB₀_ne0
  have hae_B₀ : ∀ᵐ β ∂Qtilde, β ∈ B₀ := by
    rw [ae_iff, show {β | ¬ β ∈ B₀} = B₀ᶜ from rfl, cond_apply hB₀_meas Q B₀ᶜ]
    simp
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlin_int : Integrable (fun β ↦ Z.toEuclideanLin (β - βStar)) Qtilde := by
    refine Integrable.of_bound
      (Z.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
      (σ * Real.sqrt n * eps) ?_
    filter_upwards [hae_B₀] with β hβ
    rw [norm_sub_eq_sigma_sqrt_delta Z hσ hn]
    exact mul_le_mul_of_nonneg_left hβ (mul_nonneg hσ.le hsqrt.le)
  let uBar : EuclideanSpace ℝ (Fin n) := ∫ β, Z.toEuclideanLin (β - βStar) ∂Qtilde
  have huBar_norm : ‖uBar‖ ≤ σ * Real.sqrt n * eps := by
    calc ‖uBar‖ ≤ ∫ β, ‖Z.toEuclideanLin (β - βStar)‖ ∂Qtilde :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _β, (σ * Real.sqrt n * eps) ∂Qtilde := by
          refine integral_mono_ae hlin_int.norm (integrable_const _) ?_
          filter_upwards [hae_B₀] with β hβ
          rw [norm_sub_eq_sigma_sqrt_delta Z hσ hn]
          exact mul_le_mul_of_nonneg_left hβ (mul_nonneg hσ.le hsqrt.le)
      _ = σ * Real.sqrt n * eps := by simp
  let goodSet : Set (EuclideanSpace ℝ (Fin n)) :=
    {e | -(3 / 2 : ℝ) * (n : ℝ) * eps ^ 2 ≤ ⟪uBar, e⟫ / σ ^ 2}
  have hgood_meas : MeasurableSet goodSet :=
    (isClosed_le continuous_const
      ((continuous_const.inner continuous_id).div_const (σ ^ 2))).measurableSet
  refine ⟨goodSet, hgood_meas, ?_, ?_⟩
  · let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    let W : EuclideanSpace ℝ (Fin n) → ℝ := fun e ↦ ⟪uBar, e⟫ / σ ^ 2
    let Wlin : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (σ ^ 2)⁻¹ • innerSL ℝ uBar
    have hW_eq : W = Wlin := by ext e; simp [W, Wlin, div_eq_inv_mul]
    have hW_memLp : MemLp W 2 μ₀ := by
      rw [hW_eq]; exact Wlin.comp_memLp' IsGaussian.memLp_two_id
    have hmap_W : μ₀.map W = gaussianReal 0 (‖uBar‖ ^ 2 / σ ^ 2).toNNReal := by
      have hcomp : μ₀.map W =
          (μ₀.map (fun e ↦ ⟪uBar, e⟫)).map (fun t ↦ 0 + (σ ^ 2)⁻¹ * t) := by
        have hg_m : Measurable (fun t : ℝ ↦ 0 + (σ ^ 2)⁻¹ * t) := by fun_prop
        have hf_m : Measurable (fun e : EuclideanSpace ℝ (Fin n) ↦ ⟪uBar, e⟫) := by fun_prop
        rw [Measure.map_map hg_m hf_m]
        refine congrArg (fun g ↦ μ₀.map g) ?_
        funext e; simp [W, div_eq_inv_mul]
      rw [hcomp, map_inner_smul_one_eq_gaussianReal 0 uBar σ,
        TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [inner_zero_right, mul_zero, add_zero]
      congr 1
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      field_simp [hσ.ne']
    have hmean_W : μ₀[W] = 0 := by
      rw [← integral_id_gaussianReal (μ := 0) (v := (‖uBar‖ ^ 2 / σ ^ 2).toNNReal), ← hmap_W]
      simpa using (integral_map hW_memLp.aestronglyMeasurable.aemeasurable
        aestronglyMeasurable_id).symm
    have hvar_W : Var[W; μ₀] = ‖uBar‖ ^ 2 / σ ^ 2 := by
      rw [← variance_id_map hW_memLp.aestronglyMeasurable.aemeasurable, hmap_W,
        variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    have hvar_le : Var[W; μ₀] ≤ (n : ℝ) * eps ^ 2 := by
      rw [hvar_W, div_le_iff₀ (sq_pos_of_pos hσ)]
      calc ‖uBar‖ ^ 2 ≤ (σ * Real.sqrt n * eps) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huBar_norm 2
        _ = (n : ℝ) * eps ^ 2 * σ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    have hc_pos : 0 < (3 / 2 : ℝ) * (n : ℝ) * eps ^ 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    have hsub_bad : goodSetᶜ ⊆ {e | (3 / 2 : ℝ) * (n : ℝ) * eps ^ 2 ≤ |W e - μ₀[W]|} := by
      intro e he
      simp only [goodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at he
      simp only [Set.mem_ofPred_eq, hmean_W, sub_zero]
      exact (show (3 / 2 : ℝ) * (n : ℝ) * eps ^ 2 ≤ -(W e) by
        simp only [W]; linarith).trans (neg_le_abs _)
    refine (measure_mono hsub_bad).trans
      ((meas_ge_le_variance_div_sq hW_memLp hc_pos).trans (ENNReal.ofReal_le_ofReal ?_))
    have hden_pos : 0 < ((3 / 2 : ℝ) * (n : ℝ) * eps ^ 2) ^ 2 := sq_pos_of_pos hc_pos
    calc Var[W; μ₀] / ((3 / 2 : ℝ) * (n : ℝ) * eps ^ 2) ^ 2
        ≤ ((n : ℝ) * eps ^ 2) / ((3 / 2 : ℝ) * (n : ℝ) * eps ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hvar_le hden_pos.le
      _ = (4 / 9 : ℝ) * ((n : ℝ) * eps ^ 2)⁻¹ := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          field_simp [hn_pos.ne', heps.ne']
          ring
  · intro e he
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun β ↦ (‖e‖ ^ 2 - ‖e - Z.toEuclideanLin (β - βStar)‖ ^ 2) / (2 * σ ^ 2)
    have hg_eq : ∀ β, g β =
        ⟪e, Z.toEuclideanLin (β - βStar)⟫ / σ ^ 2 -
          ((n : ℝ) / 2) * deltaSemimetric Z σ β βStar ^ 2 := fun β ↦ by
      have hnorm : ‖Z.toEuclideanLin (β - βStar)‖ ^ 2 =
          σ ^ 2 * (n : ℝ) * deltaSemimetric Z σ β βStar ^ 2 := by
        rw [norm_sub_eq_sigma_sqrt_delta Z hσ hn, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]
      simp only [g, norm_sub_sq_real, hnorm]
      field_simp [hσ.ne']
      ring
    have hg_int : Integrable g Qtilde := by
      refine Integrable.of_bound
        ((((continuous_const.sub ((continuous_const.sub
          (Z.toEuclideanLin.continuous_of_finiteDimensional.comp
            (continuous_id.sub continuous_const))).norm.pow 2))).div_const _)).aestronglyMeasurable
        ((‖e‖ * (σ * Real.sqrt n * eps)) / σ ^ 2 + ((n : ℝ) / 2) * eps ^ 2) ?_
      filter_upwards [hae_B₀] with β hβ
      rw [hg_eq β, Real.norm_eq_abs]
      have hcs : |⟪e, Z.toEuclideanLin (β - βStar)⟫| ≤ ‖e‖ * (σ * Real.sqrt n * eps) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_sub_eq_sigma_sqrt_delta Z hσ hn]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hβ (mul_nonneg hσ.le hsqrt.le)) (norm_nonneg e)
      have h1 : |⟪e, Z.toEuclideanLin (β - βStar)⟫ / σ ^ 2| ≤
          (‖e‖ * (σ * Real.sqrt n * eps)) / σ ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hσ)]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg σ)
      have h2 : |((n : ℝ) / 2) * deltaSemimetric Z σ β βStar ^ 2| ≤ ((n : ℝ) / 2) * eps ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (deltaSemimetric_nonneg Z hσ.le _ _) hβ 2) (by positivity)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hexp_int : Integrable (fun β ↦ likRatio Z βStar σ β e) Qtilde :=
      Integrable.of_bound (continuous_likRatio_beta Z βStar σ e).aestronglyMeasurable
        (Real.exp (‖e‖ ^ 2 / (2 * σ ^ 2)))
        (ae_of_all _ fun β ↦ by
          dsimp only [likRatio]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (sub_le_self _ (sq_nonneg _)) (by positivity)))
    have hjensen := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) hg_int hexp_int
    have hint1 : Integrable (fun β ↦ ⟪e, Z.toEuclideanLin (β - βStar)⟫ / σ ^ 2) Qtilde := by
      have heq : (fun β ↦ ⟪e, Z.toEuclideanLin (β - βStar)⟫ / σ ^ 2) =
          ((σ ^ 2)⁻¹ • innerSL ℝ e) ∘ (fun β ↦ Z.toEuclideanLin (β - βStar)) := by
        ext β; simp [div_eq_inv_mul]
      rw [heq]
      exact ((σ ^ 2)⁻¹ • innerSL ℝ e).integrable_comp hlin_int
    have hint2 : Integrable (fun β ↦ ((n : ℝ) / 2) * deltaSemimetric Z σ β βStar ^ 2) Qtilde := by
      have heq : (fun β ↦ ((n : ℝ) / 2) * deltaSemimetric Z σ β βStar ^ 2) =
          (fun β ↦ ⟪e, Z.toEuclideanLin (β - βStar)⟫ / σ ^ 2) - g := by
        ext β; simp [hg_eq β]
      rw [heq]
      exact hint1.sub hg_int
    have hmean_ge : -2 * (n : ℝ) * eps ^ 2 ≤ ∫ β, g β ∂Qtilde := by
      have hlin_comm :
          ∫ β, ⟪e, Z.toEuclideanLin (β - βStar)⟫ / σ ^ 2 ∂Qtilde = ⟪uBar, e⟫ / σ ^ 2 := by
        have heq : ∀ β, ⟪e, Z.toEuclideanLin (β - βStar)⟫ / σ ^ 2 =
            ((σ ^ 2)⁻¹ • innerSL ℝ e) (Z.toEuclideanLin (β - βStar)) := fun β ↦ by
          simp [div_eq_inv_mul]
        simp_rw [heq]
        rw [ContinuousLinearMap.integral_comp_comm _ hlin_int]
        simp [uBar, div_eq_inv_mul, real_inner_comm]
      have hpen_le : ∫ β, ((n : ℝ) / 2) * deltaSemimetric Z σ β βStar ^ 2 ∂Qtilde ≤
          ((n : ℝ) / 2) * eps ^ 2 := by
        calc ∫ β, ((n : ℝ) / 2) * deltaSemimetric Z σ β βStar ^ 2 ∂Qtilde
            ≤ ∫ _β, ((n : ℝ) / 2) * eps ^ 2 ∂Qtilde := by
              refine integral_mono_ae hint2 (integrable_const _) ?_
              filter_upwards [hae_B₀] with β hβ
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (deltaSemimetric_nonneg Z hσ.le _ _) hβ 2) (by positivity)
          _ = ((n : ℝ) / 2) * eps ^ 2 := by simp
      simp_rw [hg_eq]
      rw [integral_sub hint1 hint2, hlin_comm]
      simp only [goodSet, Set.mem_ofPred_eq] at he
      linarith
    have hexp_ge : Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤ ∫ β, likRatio Z βStar σ β e ∂Qtilde :=
      (Real.exp_le_exp.mpr hmean_ge).trans hjensen
    have hsmul_int : ∫ β, likRatio Z βStar σ β e ∂Qtilde =
        (Q.real B₀)⁻¹ * ∫ β in B₀, likRatio Z βStar σ β e ∂Q := by
      simp only [Qtilde, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
        Measure.real_def, ENNReal.toReal_inv]
    have hlik_intB₀ : IntegrableOn (fun β ↦ likRatio Z βStar σ β e) B₀ Q :=
      Integrable.of_bound (continuous_likRatio_beta Z βStar σ e).aestronglyMeasurable.restrict
        (Real.exp (‖e‖ ^ 2 / (2 * σ ^ 2)))
        (ae_of_all _ fun β ↦ by
          dsimp only [likRatio]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (sub_le_self _ (sq_nonneg _)) (by positivity)))
    have hmul_le : Q.real B₀ * Real.exp (-2 * (n : ℝ) * eps ^ 2) ≤
        ∫ β in B₀, likRatio Z βStar σ β e ∂Q := by
      rw [hsmul_int] at hexp_ge
      exact (le_inv_mul_iff₀ hQ_pos).mp hexp_ge
    calc ENNReal.ofReal (Q.real B₀ * Real.exp (-2 * (n : ℝ) * eps ^ 2))
        ≤ ENNReal.ofReal (∫ β in B₀, likRatio Z βStar σ β e ∂Q) :=
          ENNReal.ofReal_le_ofReal hmul_le
      _ = ∫⁻ β in B₀, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q :=
          ofReal_integral_eq_lintegral_ofReal hlik_intB₀
            (ae_of_all _ fun β ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q := setLIntegral_le_lintegral _ _

end GaussianRegressionLRTAndKL

section ContractionLemma

private lemma measurable_gaussianRegPosterior_real {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    Measurable fun e : EuclideanSpace ℝ (Fin n) ↦
      (gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A := by
  have h_eq : (fun e : EuclideanSpace ℝ (Fin n) ↦
      (gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A) =
      fun e ↦ ((∫⁻ β in A, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) /
        (∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q)).toReal := by
    ext e
    let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / (2 * σ ^ 2)))
    have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have h_div := gaussianRegPosterior_real_eq_div Z (Z.toEuclideanLin βStar + e)
      (sq_pos_of_pos hσ) Q hA K hK0 ENNReal.ofReal_ne_top
    have hlik_eq : ∀ β, K * ENNReal.ofReal
        (Real.exp (-‖(Z.toEuclideanLin βStar + e) - Z.toEuclideanLin β‖ ^ 2 / (2 * σ ^ 2))) =
        ENNReal.ofReal (likRatio Z βStar σ β e) := fun β ↦ by
      have hdiff : (Z.toEuclideanLin βStar + e) - Z.toEuclideanLin β =
          e - Z.toEuclideanLin (β - βStar) := by
        simp only [map_sub]; abel
      rw [hdiff]
      simp only [K, likRatio, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [hlik_eq] at h_div
    exact h_div
  rw [h_eq]
  have hnum : Measurable fun e ↦ ∫⁻ β in A, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q :=
    (measurable_uncurry_likRatio Z βStar σ).lintegral_prod_left'
  have hden : Measurable fun e ↦ ∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q :=
    (measurable_uncurry_likRatio Z βStar σ).lintegral_prod_left'
  exact (hnum.div hden).ennreal_toReal

private lemma posterior_real_le_of_goodDenom {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (βStar : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {e : EuclideanSpace ℝ (Fin n)} {denomLo : ℝ} (hdenomLo : 0 < denomLo)
    (hdenom : ENNReal.ofReal denomLo ≤ ∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) :
    ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A) ≤
      (ENNReal.ofReal denomLo)⁻¹ * ∫⁻ β in A, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q := by
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / (2 * σ ^ 2)))
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hlik_eq : ∀ β, K * ENNReal.ofReal
      (Real.exp (-‖(Z.toEuclideanLin βStar + e) - Z.toEuclideanLin β‖ ^ 2 / (2 * σ ^ 2))) =
      ENNReal.ofReal (likRatio Z βStar σ β e) := fun β ↦ by
    have hdiff : (Z.toEuclideanLin βStar + e) - Z.toEuclideanLin β =
        e - Z.toEuclideanLin (β - βStar) := by
      simp only [map_sub]; abel
    rw [hdiff]
    simp only [K, likRatio, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have h_eq := gaussianRegPosterior_real_eq_div Z (Z.toEuclideanLin βStar + e)
    (sq_pos_of_pos hσ) Q hA K hK0 ENNReal.ofReal_ne_top
  simp_rw [hlik_eq] at h_eq
  have hnum_lt : ∫⁻ β in A, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q < ⊤ := by
    calc ∫⁻ β in A, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q
        ≤ ∫⁻ _β in A, K ∂Q := setLIntegral_mono' hA fun β _ ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)))
      _ = K * Q A := setLIntegral_const _ _
      _ ≤ K * 1 := mul_le_mul_right prob_le_one _
      _ < ⊤ := by simp [K]
  have hden_ne0 : ∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdenomLo) hdenom)
  rw [h_eq, ENNReal.ofReal_toReal (ENNReal.div_ne_top hnum_lt.ne hden_ne0), div_eq_mul_inv,
    mul_comm]
  exact mul_le_mul_left (ENNReal.inv_le_inv.mpr hdenom) _

private lemma setLIntegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset β) (B : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, B i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in B i, f x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hU : (⋃ i ∈ s.cons a ha, B i) = B a ∪ ⋃ i ∈ s, B i := by
      ext x; simp [Finset.mem_cons]
    rw [hU, Finset.sum_cons]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)

private lemma shell_posterior_bound {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) (βStar : EuclideanSpace ℝ (Fin d))
    {σ eps C : ℝ} (hσ : 0 < σ) (hC : 0 < C) (hn : 0 < n) (heps : 0 < eps)
    (hd_le : Real.log 33 * (d : ℝ) ≤ (n : ℝ) * eps ^ 2)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    {goodSet : Set (EuclideanSpace ℝ (Fin n))} (hgood_meas : MeasurableSet goodSet)
    (hdenom_good : ∀ e ∈ goodSet,
      ENNReal.ofReal (Real.exp (-(C + 2) * ((n : ℝ) * eps ^ 2))) ≤
        ∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q)
    {M₀ k : ℕ} (hM₀_pos : 1 ≤ M₀) (hM₀_sq : C + 5 ≤ (49 / 2048 : ℝ) * (M₀ : ℝ) ^ 2) :
    let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    let S := {β | ((M₀ + k : ℕ) : ℝ) * eps < deltaSemimetric Z σ β βStar ∧
      deltaSemimetric Z σ β βStar ≤ (((M₀ + k : ℕ) : ℝ) + 1) * eps}
    ∫⁻ e in goodSet, ENNReal.ofReal
        ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S) ∂μ₀ ≤
      ENNReal.ofReal (2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * ((n : ℝ) * eps ^ 2))) := by
  intro μ₀ S
  let tn : ℝ := (n : ℝ) * eps ^ 2
  let j : ℕ := M₀ + k
  have hj1 : 1 ≤ j := Nat.le_trans hM₀_pos (Nat.le_add_right M₀ k)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hj1_real : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const (continuous_deltaSemimetric Z σ βStar).measurable).inter
      (isClosed_le (continuous_deltaSemimetric Z σ βStar) continuous_const).measurableSet
  let R : ℝ := ((j : ℝ) + 1) * eps
  let r : ℝ := (j : ℝ) * eps / 8
  obtain ⟨T, _hT_in, hT_card, hT_cov⟩ :=
    deltaSemimetric_covering Z hZ hσ hn (by positivity : 0 < r) (by positivity : 0 ≤ R) βStar
  have h16_le : 1 + 2 * R / r ≤ 33 := by
    have h2Rr : 2 * R / r = 16 * (((j : ℝ) + 1) / (j : ℝ)) := by
      simp only [R, r]; field_simp [heps.ne', hj_pos.ne']; ring
    have hj_rat : ((j : ℝ) + 1) / (j : ℝ) ≤ 2 := (div_le_iff₀ hj_pos).mpr (by linarith)
    linarith
  have h33_le : (33 : ℝ) ^ d ≤ Real.exp tn := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr hd_le
  let T' : Finset (EuclideanSpace ℝ (Fin d)) :=
    T.filter (fun β₁ ↦ (7 / 8 : ℝ) * (j : ℝ) * eps < deltaSemimetric Z σ β₁ βStar)
  have hT'_card : (T'.card : ℝ) ≤ (33 : ℝ) ^ d :=
    (Nat.cast_le.mpr (Finset.card_filter_le T _)).trans
      (hT_card.trans (pow_le_pow_left₀ (by positivity) h16_le d))
  have hT'_pos : ∀ β₁ ∈ T', 0 < deltaSemimetric Z σ β₁ βStar := fun β₁ hβ₁ ↦
    lt_trans (by positivity) (Finset.mem_filter.mp hβ₁).2
  have hS_cov : ∀ β ∈ S, ∃ β₁ ∈ T',
      deltaSemimetric Z σ β β₁ ≤ deltaSemimetric Z σ β₁ βStar / 4 := fun β hβ ↦ by
    obtain ⟨β₁, hβ₁T, hclose⟩ := hT_cov β hβ.2
    have htri := deltaSemimetric_triangle Z hσ.le β β₁ βStar
    have hr_eq : r = (1 / 8 : ℝ) * (j : ℝ) * eps := by simp only [r]; ring
    have hgt : (7 / 8 : ℝ) * (j : ℝ) * eps < deltaSemimetric Z σ β₁ βStar := by
      linarith [hβ.1, hclose, hr_eq]
    have h18 : (1 / 8 : ℝ) * (j : ℝ) * eps ≤ ((7 / 8 : ℝ) * (j : ℝ) * eps) / 4 := by
      have : (0 : ℝ) ≤ (j : ℝ) * eps := by positivity
      linarith
    exact ⟨β₁, Finset.mem_filter.mpr ⟨hβ₁T, hgt⟩, by linarith⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ β₁ ∈ T', lrtSet Z βStar β₁
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion (Finset.countable_toSet T') fun β₁ _ ↦ measurableSet_lrtSet Z βStar β₁
  have hj_sq : (M₀ : ℝ) ^ 2 + (k : ℝ) ≤ (j : ℝ) ^ 2 := by
    have hjk : (j : ℝ) = (M₀ : ℝ) + (k : ℝ) := by simp only [j, Nat.cast_add]
    have hM0_1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_pos
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hexp_j : C + 3 - (49 / 2048 : ℝ) * (j : ℝ) ^ 2 ≤ -2 - (49 / 2048 : ℝ) * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hj_sq (by positivity : (0 : ℝ) ≤ 49 / 2048)
    linarith
  have hterm1 :
      ∫⁻ e in goodSet ∩ U,
          ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S)
            ∂μ₀ ≤
        ENNReal.ofReal (Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) := by
    have hle_1 : ∫⁻ e in goodSet ∩ U,
          ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S)
            ∂μ₀ ≤ μ₀ U := by
      calc ∫⁻ e in goodSet ∩ U, ENNReal.ofReal
              ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S) ∂μ₀
          ≤ ∫⁻ _e in goodSet ∩ U, (1 : ℝ≥0∞) ∂μ₀ := by
            refine setLIntegral_mono' (hgood_meas.inter hU_meas) fun e _ ↦ ?_
            have _ := isProbabilityMeasure_gaussianRegPosterior Z
              (Z.toEuclideanLin βStar + e) (sq_pos_of_pos hσ) Q
            exact ENNReal.ofReal_le_one.mpr measureReal_le_one
        _ = μ₀ (goodSet ∩ U) := by simp
        _ ≤ μ₀ U := measure_mono Set.inter_subset_right
    have hpt : ∀ β₁ ∈ T', μ₀ (lrtSet Z βStar β₁) ≤
        ENNReal.ofReal (Real.exp (-(49 / 512 : ℝ) * (j : ℝ) ^ 2 * tn)) := fun β₁ hβ₁ ↦ by
      refine (gaussian_lrt_typeI_bound Z βStar β₁ hσ hn (hT'_pos β₁ hβ₁)).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hsq : ((7 / 8 : ℝ) * (j : ℝ) * eps) ^ 2 ≤ deltaSemimetric Z σ β₁ βStar ^ 2 :=
        pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hβ₁).2.le 2
      calc -(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 8
          ≤ -(n : ℝ) * ((7 / 8 : ℝ) * (j : ℝ) * eps) ^ 2 / 8 := by
            nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        _ = -(49 / 512 : ℝ) * (j : ℝ) ^ 2 * tn := by simp only [tn]; ring
    calc _ ≤ μ₀ U := hle_1
      _ ≤ ∑ β₁ ∈ T', μ₀ (lrtSet Z βStar β₁) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _β₁ ∈ T', ENNReal.ofReal (Real.exp (-(49 / 512 : ℝ) * (j : ℝ) ^ 2 * tn)) :=
          Finset.sum_le_sum hpt
      _ = ENNReal.ofReal ((T'.card : ℝ) * Real.exp (-(49 / 512 : ℝ) * (j : ℝ) ^ 2 * tn)) := by
          simp [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul]
      _ ≤ ENNReal.ofReal (Real.exp tn * Real.exp (-(49 / 512 : ℝ) * (j : ℝ) ^ 2 * tn)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hT'_card.trans h33_le)
            (Real.exp_pos _).le)
      _ ≤ ENNReal.ofReal (Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add, Real.exp_le_exp]
          have htn_nn : 0 ≤ tn := by positivity
          have hj_exp : tn + -(49 / 512 : ℝ) * (j : ℝ) ^ 2 * tn =
              (1 - (49 / 512 : ℝ) * (j : ℝ) ^ 2) * tn := by ring
          rw [hj_exp]
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (j : ℝ), hC]) htn_nn
  let denomLo : ℝ := Real.exp (-(C + 2) * tn)
  have hdenomLo_pos : 0 < denomLo := Real.exp_pos _
  let B₁ : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun β₁ ↦ {β | deltaSemimetric Z σ β β₁ ≤ deltaSemimetric Z σ β₁ βStar / 4}
  have hterm2 :
      ∫⁻ e in goodSet ∩ Uᶜ,
          ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S)
            ∂μ₀ ≤
        ENNReal.ofReal (Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) := by
    have hpt_good : ∀ e ∈ goodSet ∩ Uᶜ,
        ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S) ≤
        (ENNReal.ofReal denomLo)⁻¹ *
          ∑ β₁ ∈ T', ∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q := fun e he ↦ by
      refine (posterior_real_le_of_goodDenom Z βStar hσ Q hS_meas hdenomLo_pos
        (hdenom_good e he.1)).trans (mul_le_mul_right ?_ _)
      have hS_sub : S ⊆ ⋃ β₁ ∈ T', B₁ β₁ := fun β hβ ↦ by
        obtain ⟨β₁, hβ₁, hcl⟩ := hS_cov β hβ
        exact Set.mem_biUnion hβ₁ hcl
      exact (lintegral_mono_set hS_sub).trans (setLIntegral_biUnion_finset_le Q T' B₁ _)
    have hmeas_term : ∀ β₁ : EuclideanSpace ℝ (Fin d),
        Measurable fun e ↦ ∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q := fun β₁ ↦
      (measurable_uncurry_likRatio Z βStar σ).lintegral_prod_left'
    have hmeas_sum : Measurable fun e ↦
        ∑ β₁ ∈ T', ∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q :=
      Finset.measurable_sum _ fun β₁ _ ↦ hmeas_term β₁
    have hswap_sum :
        ∫⁻ e in goodSet ∩ Uᶜ,
            ((ENNReal.ofReal denomLo)⁻¹ *
              ∑ β₁ ∈ T', ∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) ∂μ₀ ≤
          (ENNReal.ofReal denomLo)⁻¹ *
            ∑ β₁ ∈ T', ∫⁻ e in (lrtSet Z βStar β₁)ᶜ,
              (∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) ∂μ₀ := by
      rw [lintegral_const_mul _ hmeas_sum]
      refine mul_le_mul_right ?_ _
      rw [lintegral_finsetSum T' fun β₁ _ ↦ hmeas_term β₁]
      refine Finset.sum_le_sum fun β₁ hβ₁ ↦ lintegral_mono_set fun e he ↦ ?_
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, U, Set.mem_iUnion, exists_prop,
        not_exists, not_and] at he
      exact he.2 β₁ hβ₁
    have hterm_β₁ : ∀ β₁ ∈ T',
        ∫⁻ e in (lrtSet Z βStar β₁)ᶜ,
            (∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) ∂μ₀ ≤
          ENNReal.ofReal (Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) := fun β₁ hβ₁ ↦ by
      have hswap : ∫⁻ e in (lrtSet Z βStar β₁)ᶜ,
            (∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) ∂μ₀ =
          ∫⁻ β in B₁ β₁,
            (∫⁻ e in (lrtSet Z βStar β₁)ᶜ, ENNReal.ofReal (likRatio Z βStar σ β e) ∂μ₀) ∂Q := by
        rw [lintegral_lintegral_swap]
        exact ((measurable_uncurry_likRatio Z βStar σ).comp measurable_swap).aemeasurable
      rw [hswap]
      have hinner_le : ∀ β ∈ B₁ β₁,
          ∫⁻ e in (lrtSet Z βStar β₁)ᶜ, ENNReal.ofReal (likRatio Z βStar σ β e) ∂μ₀ ≤
            ENNReal.ofReal (Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) := fun β hβ ↦ by
        refine (gaussian_lrt_typeII_bound Z βStar β₁ β hσ hn (hT'_pos β₁ hβ₁) hβ).trans
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        have hsq : ((7 / 8 : ℝ) * (j : ℝ) * eps) ^ 2 ≤ deltaSemimetric Z σ β₁ βStar ^ 2 :=
          pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hβ₁).2.le 2
        calc -(n : ℝ) * deltaSemimetric Z σ β₁ βStar ^ 2 / 32
            ≤ -(n : ℝ) * ((7 / 8 : ℝ) * (j : ℝ) * eps) ^ 2 / 32 := by
              nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
          _ = -(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn := by simp only [tn]; ring
      have hB₁_meas : MeasurableSet (B₁ β₁) :=
        (isClosed_le (continuous_deltaSemimetric Z σ β₁) continuous_const).measurableSet
      calc ∫⁻ β in B₁ β₁,
            (∫⁻ e in (lrtSet Z βStar β₁)ᶜ, ENNReal.ofReal (likRatio Z βStar σ β e) ∂μ₀) ∂Q
          ≤ ∫⁻ _β in B₁ β₁, ENNReal.ofReal (Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) ∂Q :=
            setLIntegral_mono' hB₁_meas hinner_le
        _ = ENNReal.ofReal (Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) * Q (B₁ β₁) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) * 1 :=
            mul_le_mul_right prob_le_one _
        _ = ENNReal.ofReal (Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) := mul_one _
    calc _ ≤ ∫⁻ e in goodSet ∩ Uᶜ, ((ENNReal.ofReal denomLo)⁻¹ *
            ∑ β₁ ∈ T', ∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) ∂μ₀ :=
          setLIntegral_mono' (hgood_meas.inter hU_meas.compl) hpt_good
      _ ≤ (ENNReal.ofReal denomLo)⁻¹ * ∑ β₁ ∈ T', ∫⁻ e in (lrtSet Z βStar β₁)ᶜ,
            (∫⁻ β in B₁ β₁, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q) ∂μ₀ := hswap_sum
      _ ≤ (ENNReal.ofReal denomLo)⁻¹ *
            ∑ _β₁ ∈ T', ENNReal.ofReal (Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) :=
          mul_le_mul_right (Finset.sum_le_sum hterm_β₁) _
      _ = (ENNReal.ofReal denomLo)⁻¹ *
            ENNReal.ofReal ((T'.card : ℝ) * Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ (ENNReal.ofReal denomLo)⁻¹ *
            ENNReal.ofReal (Real.exp tn * Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn)) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hT'_card.trans h33_le) (Real.exp_pos _).le)) _
      _ = ENNReal.ofReal ((Real.exp (-(C + 2) * tn))⁻¹ *
            (Real.exp tn * Real.exp (-(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn))) := by
          rw [← ENNReal.ofReal_inv_of_pos hdenomLo_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hdenomLo_pos.le)]
      _ ≤ ENNReal.ofReal (Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have htn_nn : 0 ≤ tn := by positivity
          have hlin : -(-(C + 2) * tn) + (tn + -(49 / 2048 : ℝ) * (j : ℝ) ^ 2 * tn) =
              (C + 3 - (49 / 2048 : ℝ) * (j : ℝ) ^ 2) * tn := by ring
          rw [hlin]
          exact mul_le_mul_of_nonneg_right hexp_j htn_nn
  have hsplit :
      ∫⁻ e in goodSet,
          ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S)
            ∂μ₀ =
        ∫⁻ e in goodSet ∩ U,
            ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S)
              ∂μ₀ +
          ∫⁻ e in goodSet ∩ Uᶜ,
            ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real S)
              ∂μ₀ := by
    rw [← lintegral_add_compl _ hU_meas, Measure.restrict_restrict hU_meas,
      Measure.restrict_restrict hU_meas.compl, Set.inter_comm U goodSet, Set.inter_comm Uᶜ goodSet]
  rw [hsplit]
  calc _ ≤ ENNReal.ofReal (Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) +
          ENNReal.ofReal (Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) :=
        add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

private lemma fixed_n_posterior_tail_bound {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) (βStar : EuclideanSpace ℝ (Fin d))
    {σ eps C : ℝ} (hσ : 0 < σ) (hC : 0 < C) (hn : 0 < n) (heps : 0 < eps)
    (htn1 : 1 ≤ (n : ℝ) * eps ^ 2)
    (hd_le : Real.log 33 * (d : ℝ) ≤ (n : ℝ) * eps ^ 2)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    (hQ : Real.exp (-C * (n : ℝ) * eps ^ 2) ≤ Q.real {β | deltaSemimetric Z σ β βStar ≤ eps})
    {M₀ : ℕ} (hM₀_pos : 1 ≤ M₀) (hM₀_sq : C + 5 ≤ (49 / 2048 : ℝ) * (M₀ : ℝ) ^ 2)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).real
      {e | η₀ < (gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real
        {β | (M₀ : ℝ) * eps < deltaSemimetric Z σ β βStar}} ≤
      (4 / 9 : ℝ) * ((n : ℝ) * eps ^ 2)⁻¹ +
        η₀⁻¹ * (2 * Real.exp (-2 * ((n : ℝ) * eps ^ 2)) /
          (1 - Real.exp (-(49 / 2048 : ℝ)))) := by
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let tn : ℝ := (n : ℝ) * eps ^ 2
  have h1m_pos : 0 < 1 - Real.exp (-(49 / 2048 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let A : Set (EuclideanSpace ℝ (Fin d)) := {β | (M₀ : ℝ) * eps < deltaSemimetric Z σ β βStar}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_deltaSemimetric Z σ βStar).measurable
  have hQ_pos : 0 < Q.real {β | deltaSemimetric Z σ β βStar ≤ eps} :=
    (Real.exp_pos _).trans_le hQ
  obtain ⟨goodSet, hgood_meas, hgood_compl, hgood_denom⟩ :=
    kl_denom_goodSet_bound Z βStar hσ hn heps Q hQ_pos
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦
    {β | (j : ℝ) * eps < deltaSemimetric Z σ β βStar ∧
      deltaSemimetric Z σ β βStar ≤ ((j : ℝ) + 1) * eps}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
    (measurableSet_lt measurable_const (continuous_deltaSemimetric Z σ βStar).measurable).inter
      (isClosed_le (continuous_deltaSemimetric Z σ βStar) continuous_const).measurableSet
  have hA_eq : A ⊆ ⋃ k : ℕ, S (M₀ + k) := by
    intro β hβ
    simp only [A, Set.mem_ofPred_eq] at hβ
    have hx_gt : (M₀ : ℝ) < deltaSemimetric Z σ β βStar / eps := (lt_div_iff₀ heps).mpr hβ
    let m : ℕ := Nat.ceil (deltaSemimetric Z σ β βStar / eps)
    have hm_gt : M₀ < m := Nat.lt_ceil.mpr hx_gt
    let k : ℕ := m - 1 - M₀
    have hmk : M₀ + k = m - 1 := by omega
    have hlo_real : ((m - 1 : ℕ) : ℝ) < deltaSemimetric Z σ β βStar / eps :=
      Nat.lt_ceil.mp (Nat.sub_lt (by omega) one_pos)
    have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      have hm1 : 1 ≤ m := by omega
      exact_mod_cast (Nat.sub_add_cancel hm1).symm
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simp only [S, Set.mem_ofPred_eq, hmk]
    exact ⟨(lt_div_iff₀ heps).mp hlo_real,
      (div_le_iff₀ heps).mp ((Nat.le_ceil _).trans_eq hm_eq)⟩
  have hdenom_good : ∀ e ∈ goodSet,
      ENNReal.ofReal (Real.exp (-(C + 2) * tn)) ≤
        ∫⁻ β, ENNReal.ofReal (likRatio Z βStar σ β e) ∂Q := fun e he ↦ by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hgood_denom e he)
    calc Real.exp (-(C + 2) * tn)
        = Real.exp (-C * (n : ℝ) * eps ^ 2) * Real.exp (-2 * (n : ℝ) * eps ^ 2) := by
          rw [← Real.exp_add]; congr 1; simp only [tn]; ring
      _ ≤ Q.real {β | deltaSemimetric Z σ β βStar ≤ eps} * Real.exp (-2 * (n : ℝ) * eps ^ 2) :=
          mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
  have hshell_bound : ∀ k : ℕ,
      ∫⁻ e in goodSet, ENNReal.ofReal
          ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real (S (M₀ + k))) ∂μ₀ ≤
        ENNReal.ofReal (2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) := fun k ↦ by
    simpa [S, tn] using shell_posterior_bound Z hZ βStar hσ hC hn heps hd_le Q hgood_meas
      hdenom_good hM₀_pos hM₀_sq
  have hsum_shells :
      ∫⁻ e in goodSet,
          ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A)
            ∂μ₀ ≤
        ENNReal.ofReal (2 * Real.exp (-2 * tn) / (1 - Real.exp (-(49 / 2048 : ℝ)))) := by
    have hpt_A : ∀ e, ENNReal.ofReal ((gaussianRegPosterior Z
        (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A) ≤
        ∑' k : ℕ, ENNReal.ofReal ((gaussianRegPosterior Z
          (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real (S (M₀ + k))) := fun e ↦ by
      have _ := isProbabilityMeasure_gaussianRegPosterior Z
        (Z.toEuclideanLin βStar + e) (sq_pos_of_pos hσ) Q
      have hmeas_sum : (gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q) A ≤
          ∑' k : ℕ, (gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q) (S (M₀ + k)) :=
        (measure_mono hA_eq).trans (measure_iUnion_le _)
      simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact hmeas_sum
    have heq_geom : (fun k : ℕ ↦ 2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) =
        fun k : ℕ ↦ (2 * Real.exp (-2 * tn)) * (Real.exp (-(49 / 2048 : ℝ) * tn)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hgeom_summ : Summable (fun k : ℕ ↦
        2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) := by
      rw [heq_geom]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left _
    have htsum_eq : ∑' k : ℕ, 2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn) ≤
        2 * Real.exp (-2 * tn) / (1 - Real.exp (-(49 / 2048 : ℝ))) := by
      rw [heq_geom, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by nlinarith)), ← div_eq_mul_inv]
      have hexp_le : Real.exp (-(49 / 2048 : ℝ) * tn) ≤ Real.exp (-(49 / 2048 : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact div_le_div_of_nonneg_left (by positivity) h1m_pos (by linarith)
    calc ∫⁻ e in goodSet,
          ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A)
            ∂μ₀
        ≤ ∫⁻ e in goodSet, ∑' k : ℕ, ENNReal.ofReal ((gaussianRegPosterior Z
            (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real (S (M₀ + k))) ∂μ₀ :=
          setLIntegral_mono' hgood_meas fun e _ ↦ hpt_A e
      _ = ∑' k : ℕ, ∫⁻ e in goodSet, ENNReal.ofReal ((gaussianRegPosterior Z
            (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real (S (M₀ + k))) ∂μ₀ :=
          lintegral_tsum fun k ↦
            ((measurable_gaussianRegPosterior_real Z βStar hσ Q
              (hS_meas (M₀ + k))).ennreal_ofReal).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) :=
          tsum_le_tsum hshell_bound
      _ = ENNReal.ofReal (∑' k : ℕ, 2 * Real.exp ((-2 - (49 / 2048 : ℝ) * (k : ℝ)) * tn)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom_summ).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * tn) / (1 - Real.exp (-(49 / 2048 : ℝ)))) :=
          ENNReal.ofReal_le_ofReal htsum_eq
  let badPost : Set (EuclideanSpace ℝ (Fin n)) :=
    {e | η₀ < (gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A}
  have hmarkov : μ₀ (badPost ∩ goodSet) ≤
      ENNReal.ofReal (η₀⁻¹ * (2 * Real.exp (-2 * tn) / (1 - Real.exp (-(49 / 2048 : ℝ))))) := by
    have hmeas_inter : μ₀ (badPost ∩ goodSet) ≤
        (μ₀.restrict goodSet) {e | ENNReal.ofReal η₀ ≤
          ENNReal.ofReal ((gaussianRegPosterior Z (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real
            A)} := by
      rw [Measure.restrict_apply' hgood_meas]
      exact measure_mono fun e ⟨he1, he2⟩ ↦ ⟨ENNReal.ofReal_le_ofReal he1.le, he2⟩
    have hmul := mul_meas_ge_le_lintegral₀ (μ := μ₀.restrict goodSet)
      (f := fun e ↦ ENNReal.ofReal ((gaussianRegPosterior Z
        (Z.toEuclideanLin βStar + e) (σ ^ 2) Q).real A))
      ((measurable_gaussianRegPosterior_real Z βStar hσ Q hA_meas).ennreal_ofReal).aemeasurable
      (ENNReal.ofReal η₀)
    have h1 : μ₀ (badPost ∩ goodSet) * ENNReal.ofReal η₀ ≤
        ENNReal.ofReal (2 * Real.exp (-2 * tn) / (1 - Real.exp (-(49 / 2048 : ℝ)))) := by
      rw [mul_comm]
      exact (mul_le_mul_right hmeas_inter _).trans (hmul.trans hsum_shells)
    have hη₀_ne0 : ENNReal.ofReal η₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hη₀).ne'
    have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl hη₀_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr h1
    rwa [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos hη₀,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hη₀.le)] at hdiv
  have hunion : μ₀ badPost ≤ μ₀ goodSetᶜ + μ₀ (badPost ∩ goodSet) :=
    (measure_mono fun e he ↦ by
      by_cases hg : e ∈ goodSet
      · exact Or.inr ⟨he, hg⟩
      · exact Or.inl hg).trans (measure_union_le _ _)
  have htot := hunion.trans (add_le_add hgood_compl hmarkov)
  have hnn1 : 0 ≤ (4 / 9 : ℝ) * ((n : ℝ) * eps ^ 2)⁻¹ := by positivity
  have hnn2 : 0 ≤ η₀⁻¹ * (2 * Real.exp (-2 * tn) / (1 - Real.exp (-(49 / 2048 : ℝ)))) := by
    positivity
  rw [← ENNReal.ofReal_add hnn1 hnn2] at htot
  rw [Measure.real, ← ENNReal.toReal_ofReal (add_nonneg hnn1 hnn2)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htot

/-- Uniform-constant version of `lem:gaussian-regression-contraction`: `M > 0` depends only on
`(C, σ, Λmin)` and is independent of the prior sequence `Q`. -/
theorem gaussian_regression_contraction_uniform
    {d : ℕ → ℕ} {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ}
    {βStar : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {Λmin Λmax σ C : ℝ}
    (hdes : DesignAsmp d Z Λmin Λmax) (hσ : 0 < σ) (hC : 0 < C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ∀ n, Ω → EuclideanSpace ℝ (Fin n)}
    (hε : ∀ n, HasLaw (ε n) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    {eps : ℕ → ℝ} (heps_pos : ∀ᶠ n in atTop, 0 < eps n)
    (hneps : Tendsto (fun n : ℕ ↦ (n : ℝ) * eps n ^ 2) atTop atTop)
    (hd_div : Tendsto (fun n : ℕ ↦ (d n : ℝ) / ((n : ℝ) * eps n ^ 2)) atTop (nhds 0)) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (Q : ∀ n, Measure (EuclideanSpace ℝ (Fin (d n)))),
        (∀ n, IsProbabilityMeasure (Q n)) →
        (∀ᶠ n : ℕ in atTop, Real.exp (-C * (n : ℝ) * eps n ^ 2) ≤
          (Q n).real {β | ‖β - βStar n‖ ≤ (σ / Λmax) * eps n}) →
        ∀ η₀ > 0, Tendsto
          (fun n : ℕ ↦ P.real {ω | η₀ < (gaussianRegPosterior (Z n)
            ((Z n).toEuclideanLin (βStar n) + ε n ω) (σ ^ 2) (Q n)).real
              {β | M * eps n < ‖β - βStar n‖}})
          atTop (nhds 0) := by
  have hΛmin : 0 < Λmin := hdes.1
  have hΛmax : 0 < Λmax := lt_of_lt_of_le hΛmin hdes.2.1
  let M₀ : ℕ := Nat.ceil (Real.sqrt (2048 / 49 * (C + 5))) + 1
  have hM₀_pos : 1 ≤ M₀ := Nat.le_add_left 1 _
  have hM₀_sq : C + 5 ≤ (49 / 2048 : ℝ) * (M₀ : ℝ) ^ 2 := by
    have hsqrt_le : Real.sqrt (2048 / 49 * (C + 5)) ≤ (M₀ : ℝ) :=
      (Nat.le_ceil _).trans (by simp [M₀])
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  let M : ℝ := (σ / Λmin) * (M₀ : ℝ)
  refine ⟨M, by positivity, fun Q hQ_prob hQ η₀ hη₀ ↦ ?_⟩
  let _ := hQ_prob
  have htn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * eps n ^ 2 := hneps.eventually_ge_atTop 1
  have hd_le : ∀ᶠ n : ℕ in atTop, Real.log 33 * (d n : ℝ) ≤ (n : ℝ) * eps n ^ 2 := by
    have hmul : Tendsto (fun n : ℕ ↦ Real.log 33 * ((d n : ℝ) / ((n : ℝ) * eps n ^ 2)))
        atTop (nhds 0) := by
      simpa using hd_div.const_mul (Real.log 33)
    filter_upwards [hmul.eventually (gt_mem_nhds one_pos), htn1] with n hn_lt htn_ge
    have htn_pos : 0 < (n : ℝ) * eps n ^ 2 := lt_of_lt_of_le one_pos htn_ge
    rw [← mul_div_assoc] at hn_lt
    exact ((div_lt_one htn_pos).mp hn_lt).le
  let g : ℕ → ℝ := fun n ↦
    (4 / 9 : ℝ) * ((n : ℝ) * eps n ^ 2)⁻¹ +
      η₀⁻¹ * (2 * Real.exp (-2 * ((n : ℝ) * eps n ^ 2)) / (1 - Real.exp (-(49 / 2048 : ℝ))))
  have hg_tend : Tendsto g atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (4 / 9 : ℝ) * ((n : ℝ) * eps n ^ 2)⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hneps).const_mul (4 / 9 : ℝ)
    have h2 : Tendsto (fun n : ℕ ↦ η₀⁻¹ * (2 * Real.exp (-2 * ((n : ℝ) * eps n ^ 2)) /
        (1 - Real.exp (-(49 / 2048 : ℝ))))) atTop (nhds 0) := by
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-2 * ((n : ℝ) * eps n ^ 2))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (hneps.const_mul_atTop_of_neg (by norm_num))
      simpa using ((hexp.const_mul 2).div_const (1 - Real.exp (-(49 / 2048 : ℝ)))).const_mul η₀⁻¹
    simpa [g] using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hg_tend
  filter_upwards [heps_pos, htn1, hd_le, hdes.2.2, posDef_gramMatrix_of_designAsmp hdes,
    hQ, eventually_ge_atTop 1] with n heps htn_ge hd_le_n hray hgram hQn hn1
  have hZ_inj : Function.Injective (Z n).mulVec :=
    (posDef_gramMatrix_iff_injective (Z n)).mp hgram.1
  have hQ_delta : Real.exp (-C * (n : ℝ) * eps n ^ 2) ≤
      (Q n).real {β | deltaSemimetric (Z n) σ β (βStar n) ≤ eps n} := by
    refine hQn.trans (measureReal_mono fun β hβ ↦ ?_)
    have hray_b := (deltaSemimetric_bounds_of_rayleigh (Z n) hσ hn1 hray β (βStar n)).2
    have hmul : (Λmax / σ) * ‖β - βStar n‖ ≤ (Λmax / σ) * ((σ / Λmax) * eps n) :=
      mul_le_mul_of_nonneg_left hβ (div_nonneg hΛmax.le hσ.le)
    have hid : (Λmax / σ) * ((σ / Λmax) * eps n) = eps n := by
      field_simp [hσ.ne', hΛmax.ne']
    exact hray_b.trans (hmul.trans_eq hid)
  have hball_sub : {β | M * eps n < ‖β - βStar n‖} ⊆
      {β | (M₀ : ℝ) * eps n < deltaSemimetric (Z n) σ β (βStar n)} := fun β hβ ↦ by
    have hray_a := (deltaSemimetric_bounds_of_rayleigh (Z n) hσ hn1 hray β (βStar n)).1
    have hmul : (Λmin / σ) * (M * eps n) < (Λmin / σ) * ‖β - βStar n‖ :=
      mul_lt_mul_of_pos_left hβ (div_pos hΛmin hσ)
    have hid : (Λmin / σ) * (M * eps n) = (M₀ : ℝ) * eps n := by
      simp only [M]; field_simp [hσ.ne', hΛmin.ne']
    exact (hid ▸ hmul).trans_le hray_a
  have hpost_mono : ∀ e,
      (gaussianRegPosterior (Z n) ((Z n).toEuclideanLin (βStar n) + e) (σ ^ 2) (Q n)).real
          {β | M * eps n < ‖β - βStar n‖} ≤
        (gaussianRegPosterior (Z n) ((Z n).toEuclideanLin (βStar n) + e) (σ ^ 2) (Q n)).real
          {β | (M₀ : ℝ) * eps n < deltaSemimetric (Z n) σ β (βStar n)} := fun e ↦ by
    have _ := isProbabilityMeasure_gaussianRegPosterior (Z n)
      ((Z n).toEuclideanLin (βStar n) + e) (sq_pos_of_pos hσ) (Q n)
    exact measureReal_mono hball_sub
  let badM : Set (EuclideanSpace ℝ (Fin n)) :=
    {e | η₀ < (gaussianRegPosterior (Z n) ((Z n).toEuclideanLin (βStar n) + e) (σ ^ 2) (Q n)).real
      {β | M * eps n < ‖β - βStar n‖}}
  let badM0 : Set (EuclideanSpace ℝ (Fin n)) :=
    {e | η₀ < (gaussianRegPosterior (Z n) ((Z n).toEuclideanLin (βStar n) + e) (σ ^ 2) (Q n)).real
      {β | (M₀ : ℝ) * eps n < deltaSemimetric (Z n) σ β (βStar n)}}
  have hbad_sub : badM ⊆ badM0 := fun e he ↦ lt_of_lt_of_le he (hpost_mono e)
  have hA_meas : MeasurableSet {β | (M₀ : ℝ) * eps n < deltaSemimetric (Z n) σ β (βStar n)} :=
    measurableSet_lt measurable_const (continuous_deltaSemimetric (Z n) σ (βStar n)).measurable
  have hbadM0_meas : MeasurableSet badM0 :=
    measurableSet_lt measurable_const
      (measurable_gaussianRegPosterior_real (Z n) (βStar n) hσ (Q n) hA_meas)
  calc P.real {ω | ε n ω ∈ badM}
      ≤ P.real {ω | ε n ω ∈ badM0} := measureReal_mono fun ω hω ↦ hbad_sub hω
    _ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).real badM0 := by
        simp only [Measure.real_def]
        rw [← (hε n).map_eq, Measure.map_apply_of_aemeasurable (hε n).aemeasurable hbadM0_meas]
        rfl
    _ ≤ g n :=
        fixed_n_posterior_tail_bound (Z n) hZ_inj (βStar n) hσ hC hn1 heps htn_ge hd_le_n
          (Q n) hQ_delta hM₀_pos hM₀_sq hη₀

/-- **Gaussian regression contraction lemma (`lem:gaussian-regression-contraction`)**:
under `DesignAsmp`, for a sequence of rates `εₙ → 0` with `n εₙ² → ∞` and `dₙ = o(n εₙ²)`, any
priors `Qₙ` placing at least `exp (-C n εₙ²)` mass in `(σ / Λmax) εₙ`-balls around `βₙ*` yield
posterior contraction at rate `M εₙ` in `P`-probability. -/
theorem gaussian_regression_contraction
    {d : ℕ → ℕ} {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ}
    {βStar : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {Λmin Λmax σ : ℝ}
    (hdes : DesignAsmp d Z Λmin Λmax) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ∀ n, Ω → EuclideanSpace ℝ (Fin n)}
    (hε : ∀ n, HasLaw (ε n) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (Q : ∀ n, Measure (EuclideanSpace ℝ (Fin (d n))))
    [∀ n, IsProbabilityMeasure (Q n)]
    {eps : ℕ → ℝ} (heps_pos : ∀ᶠ n in atTop, 0 < eps n)
    (heps_zero : Tendsto eps atTop (nhds 0))
    (hneps : Tendsto (fun n : ℕ ↦ (n : ℝ) * eps n ^ 2) atTop atTop)
    (hd_div : Tendsto (fun n : ℕ ↦ (d n : ℝ) / ((n : ℝ) * eps n ^ 2)) atTop (nhds 0))
    (hQ : ∃ C > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-C * (n : ℝ) * eps n ^ 2) ≤
      (Q n).real {β | ‖β - βStar n‖ ≤ (σ / Λmax) * eps n}) :
    ∃ M : ℝ, 0 < M ∧ Tendsto (fun n : ℕ ↦ M * eps n) atTop (nhds 0) ∧
      ∀ η₀ > 0, Tendsto
        (fun n : ℕ ↦ P.real {ω | η₀ < (gaussianRegPosterior (Z n)
          ((Z n).toEuclideanLin (βStar n) + ε n ω) (σ ^ 2) (Q n)).real
            {β | M * eps n < ‖β - βStar n‖}})
        atTop (nhds 0) := by
  obtain ⟨C, hC, hQC⟩ := hQ
  obtain ⟨M, hM, hunif⟩ :=
    gaussian_regression_contraction_uniform hdes hσ hC hε heps_pos hneps hd_div
  exact ⟨M, hM, by simpa only [mul_zero] using heps_zero.const_mul M, hunif Q inferInstance hQC⟩

end ContractionLemma

end Papers.arxiv_2610_38879
