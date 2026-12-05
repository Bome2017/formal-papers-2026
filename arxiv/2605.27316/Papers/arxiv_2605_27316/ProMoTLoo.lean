module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.LooSecondMoment
public import Papers.arxiv_2605_27316.ProMoTConvergence

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Simplified LOO Variance Reduction and Iteration Complexity of ProMoT-loo

This module combines the finite-sample leave-one-out second-moment reduction from `LooSecondMoment`
with the stochastic-ascent convergence framework from `ProMoTConvergence` to establish:
- the explicit `O(B^(-1/4))` simplified bound and large-batch `(1 - C / 2)` variance reduction
  (`\label{thm:loo-simplified}`), and
- the variance-reduced polynomial-step iteration complexity of ProMoT-loo
  (`\label{cor:final-LOO-complexity}`) for `arXiv:2605.27316v1`.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».looErrorBound_le_simplified`: `O(B^(-1/4))` bound on `looErrorBound`
  at `λ = (B - 1)^(-1/8)`.
- `Papers.«arxiv-2605.27316».measurable_R2Alignment`: measurability of `R2Alignment`.
- `Papers.«arxiv-2605.27316».thm_loo_simplified`: simplified `O(B^(-1/4))` second-moment bound
  and large-batch `(1 - C / 2)` reduction (`\label{thm:loo-simplified}`).
- `Papers.«arxiv-2605.27316».cor_final_LOO_complexity`: ProMoT-loo polynomial-step iteration
  complexity (`\label{cor:final-LOO-complexity}`, repaired to `∃ t < T`, explicit
  `(1 / 2) * (1 + 1 / (2 * γ))` factor, and parameter-dependent batch-size threshold).

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{thm:loo-simplified}`, `\label{cor:final-LOO-complexity}`)
  and Appendix B.6–B.7 (`\label{app:loo-simplified}`, `\label{app:final-LOO-complexity}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section LooComplexity

/-- At ridge `λ = (B - 1)^(-1/8)`, `looErrorBound` is bounded by `looSimplifiedConst * B^(-1/4)`.
-/
lemma looErrorBound_le_simplified {d B : ℕ} (hd : 1 ≤ d) (hB : 2 ≤ B)
    {p : ℝ → ℝ} (hnn : ∀ z : ℝ, 0 ≤ p z) {I : ℝ} (hI : 0 < I)
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    looErrorBound d B p I σ (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) ≤
      looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set s : ℝ := ((B - 1 : ℕ) : ℝ)
  have hs1 : 1 ≤ s := Nat.one_le_cast.mpr (by omega)
  have hs0 : 0 < s := by linarith
  have hB0 : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  set lam : ℝ := s ^ (-(1 / 8 : ℝ))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs0 _
  have hlam2 : lam ^ 2 = s ^ (-(1 / 4 : ℝ)) := by
    dsimp [lam]
    rw [← Real.rpow_natCast (s ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul hs0.le]
    congr 1; norm_num
  have hlam2s : s ^ (1 / 4 : ℝ) ≤ lam ^ 2 * s := by
    rw [show (lam ^ 2 * s : ℝ) = s ^ (-(1 / 4 : ℝ)) * s ^ (1 : ℝ) by rw [hlam2, Real.rpow_one],
      ← Real.rpow_add hs0, show -(1 / 4 : ℝ) + 1 = (3 / 4 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hs_inv_le : (B : ℝ) ≤ 2 * s := by
    dsimp [s]; rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    have : (2 : ℝ) ≤ B := Nat.ofNat_le_cast.mpr hB
    linarith
  have hs_rpow_le : s ^ (-(1 / 4 : ℝ)) ≤ 2 * (B : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hs0.le, Real.rpow_neg hB0.le, ← Real.inv_rpow hs0.le,
      ← Real.inv_rpow hB0.le]
    have hinv : s⁻¹ ≤ 2 * (B : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀' hs0]
      calc (1 : ℝ) ≤ (B : ℝ) * (B : ℝ)⁻¹ := le_of_eq (mul_inv_cancel₀ hB0.ne').symm
        _ ≤ (2 * s) * (B : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hs_inv_le (inv_nonneg.mpr hB0.le)
        _ = s * (2 * (B : ℝ)⁻¹) := by ring
    have hp := Real.rpow_le_rpow (inv_nonneg.mpr hs0.le) hinv (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hB0.le)] at hp
    have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact hp.trans (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (inv_nonneg.mpr hB0.le) _))
  set μV := I * ∑ i : Fin d, (σ i)⁻¹ ^ 2
  have hμV_pos : 0 < μV := by
    have i0 : Fin d := ⟨0, hd⟩
    exact mul_pos hI (lt_of_lt_of_le (sq_pos_of_pos (inv_pos.mpr (hσ i0)))
      (Finset.single_le_sum (f := fun i : Fin d ↦ (σ i)⁻¹ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i0)))
  have ht1 : 2 * (lam / (μV + lam)) ^ 2 ≤ 2 * μV⁻¹ ^ 2 * s ^ (-(1 / 4 : ℝ)) := by
    have hfrac : lam / (μV + lam) ≤ μV⁻¹ * lam := by
      rw [div_le_iff₀ (by linarith : 0 < μV + lam)]
      have : lam * μV ≤ (μV + lam) * lam := by nlinarith [sq_nonneg lam]
      calc lam = (lam * μV) * μV⁻¹ := by field_simp [hμV_pos.ne']
        _ ≤ ((μV + lam) * lam) * μV⁻¹ :=
            mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hμV_pos.le)
        _ = μV⁻¹ * lam * (μV + lam) := by ring
    have hsq := sq_le_sq' (by linarith [div_nonneg hlam.le (by linarith : 0 ≤ μV + lam)]) hfrac
    rw [mul_pow, hlam2] at hsq
    linarith
  have ht2 : 8 * (d : ℝ) * fourthScoreMoment p * (∑ i : Fin d, (σ i)⁻¹ ^ 4) / (lam ^ 2 * s) ≤
      8 * (d : ℝ) * fourthScoreMoment p * (∑ i : Fin d, (σ i)⁻¹ ^ 4) * s ^ (-(1 / 4 : ℝ)) := by
    have hcoeff_nn : 0 ≤ 8 * (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (fourthScoreMoment_nonneg hnn))
        (Finset.sum_nonneg fun i _ ↦ pow_nonneg (inv_nonneg.mpr (hσ i).le) 4)
    have hinv_s : (lam ^ 2 * s)⁻¹ ≤ s ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hs0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hs0 _) hlam2s
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_s hcoeff_nn
  rw [looErrorBound_def, looSimplifiedConst_def]
  calc 2 * (lam / (μV + lam)) ^ 2 +
        8 * (d : ℝ) * fourthScoreMoment p * (∑ i : Fin d, (σ i)⁻¹ ^ 4) / (lam ^ 2 * s)
      ≤ (2 * μV⁻¹ ^ 2 + 8 * (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) *
          s ^ (-(1 / 4 : ℝ)) := by linarith
    _ ≤ (2 * μV⁻¹ ^ 2 + 8 * (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) *
          (2 * (B : ℝ) ^ (-(1 / 4 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left hs_rpow_le (add_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (fourthScoreMoment_nonneg hnn))
            (Finset.sum_nonneg fun i _ ↦ pow_nonneg (inv_nonneg.mpr (hσ i).le) 4)))
    _ = (4 * μV⁻¹ ^ 2 + 16 * (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) *
          (B : ℝ) ^ (-(1 / 4 : ℝ)) := by ring

/-- Measurability of `μ ↦ R2Alignment d S f p g θ σ μ`. -/
lemma measurable_R2Alignment {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hσ : ∀ i : Fin d, 0 < σ i) :
    Measurable (R2Alignment d S f p g θ σ) := by
  have := isMarkovKernel_batchKernel (B := 1) hreg hσ
  let κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    (batchKernel d 1 p σ).map (fun X : Fin 1 → EuclideanSpace ℝ (Fin d) ↦ X 0)
  have hκ_eq : ∀ μ, κ μ = prodKernelMeasure d p μ σ := fun μ ↦ by
    rw [ProbabilityTheory.Kernel.map_apply _ (measurable_pi_apply 0),
      batchKernel_apply_eq hreg μ hσ]
    exact (measurePreserving_eval_batchMeasure hreg μ hσ 0).map_eq
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec_pair hreg σ
  let f1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun μ x ↦ truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2
  let f2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun μ x ↦ (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2
  let f3 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun μ x ↦ ‖scoreVec d p μ σ x‖ ^ 2
  have hm1 : Measurable (Function.uncurry f1) :=
    (htr.comp measurable_snd).mul ((hsc.norm.pow_const 2))
  have hm2 : Measurable (Function.uncurry f2) :=
    ((htr.comp measurable_snd).pow_const 2).mul (hsc.norm.pow_const 2)
  have hm3 : Measurable (Function.uncurry f3) := hsc.norm.pow_const 2
  have hs1 : Measurable (fun μ ↦ ∫ x, f1 μ x ∂(prodKernelMeasure d p μ σ)) := by
    simpa only [hκ_eq] using
      (hm1.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable
  have hs2 : Measurable (fun μ ↦ ∫ x, f2 μ x ∂(prodKernelMeasure d p μ σ)) := by
    simpa only [hκ_eq] using
      (hm2.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable
  have hs3 : Measurable (fun μ ↦ ∫ x, f3 μ x ∂(prodKernelMeasure d p μ σ)) := by
    simpa only [hκ_eq] using
      (hm3.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable
  rw [show R2Alignment d S f p g θ σ = fun μ ↦
      (∫ x, f1 μ x ∂(prodKernelMeasure d p μ σ)) ^ 2 /
        ((∫ x, f2 μ x ∂(prodKernelMeasure d p μ σ)) *
          ∫ x, f3 μ x ∂(prodKernelMeasure d p μ σ)) from funext fun μ ↦ R2Alignment_def ..]
  exact (hs1.pow_const 2).div (hs2.mul hs3)

private lemma integrable_R2Alignment_and_le_one {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) {gMax : ℝ} (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hσ : ∀ i : Fin d, 0 < σ i) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Ω → EuclideanSpace ℝ (Fin d)) (hμ : Measurable μ) :
    Integrable (fun ω ↦ R2Alignment d S f p g θ σ (μ ω)) P ∧
      (∀ ω : Ω, R2Alignment d S f p g θ σ (μ ω) ≤ 1) := by
  have h1 : ∀ ω : Ω, R2Alignment d S f p g θ σ (μ ω) ≤ 1 := fun ω ↦
    (one_sub_R2Alignment_mul hd hS hf hreg hg_mono hgMax hg_bound hM4 hσ (μ ω)).1
  refine ⟨(integrable_const 1).mono'
    ((measurable_R2Alignment hS hf hreg hg_mono hσ).comp hμ).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_), h1⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_R2Alignment S f p g θ σ (μ ω))]
  exact h1 ω

/-- Simplified `O(B^(-1/4))` second-moment bound and large-batch `(1 - C/2)` reduction
(`\label{thm:loo-simplified}`). -/
theorem thm_loo_simplified {d B : ℕ} (hd : 1 ≤ d) (hB : 2 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) :
    (∀ μ : EuclideanSpace ℝ (Fin d),
      ∫ X, ‖looScoreEstimator d B S f p g θ σ μ
          (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) X‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤
        ((1 - R2Alignment d S f p g θ σ μ) +
            looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
          (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (_ : ∀ t : ℕ, Measurable (μSeq t))
        {T : ℕ} {C : ℝ} (_ : 0 < C)
        (_ : ∀ t < T, C ≤ ∫ ω, R2Alignment d S f p g θ σ (μSeq t ω) ∂P)
        (_ : (2 * looSimplifiedConst d p I σ / C) ^ (4 : ℕ) ≤ (B : ℝ))
        (t : ℕ) (_ : t < T),
        ∫ ω, ∫ X, ‖looScoreEstimator d B S f p g θ σ (μSeq t ω)
            (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) X‖ ^ 2
            ∂(batchMeasure d B p (μSeq t ω) σ) ∂P ≤
          (1 - C / 2) * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hI := fisherInfo_pos_of_fisherRegular hreg
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  have hg_mono' := ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
  set lam : ℝ := ((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
  have hs0 : (0 : ℝ) < (B - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs0 _
  have hS2_nn : 0 ≤ (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hI.le) (scaleSumSq_nonneg d σ)
  have hmul : ∀ a b : ℝ, a ≤ b →
      a * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ ≤
        b * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := fun a b hab ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (sq_nonneg _)) hI.le)
      (scaleSumSq_nonneg d σ)
  have hcond : ∀ μ,
      ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2 ∂(batchMeasure d B p μ σ) ≤
        ((1 - R2Alignment d S f p g θ σ μ) +
            looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
          (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := fun μ ↦ by
    have hu :=
      lem_loo_second_moment_unif hd hB hS hf hmax hreg hM4 hg_mono hg_nn hθ hσ μ hlam
    have hle := looErrorBound_le_simplified hd hB hr.2.1 hI hσ
    exact hu.trans (hmul _ _ (by linarith [hle]))
  refine ⟨hcond, ?_⟩
  intro Ω _ P _ μSeq hμ_meas T C hC0 hC_min hB_large t ht
  have := isMarkovKernel_batchKernel (B := B) hreg hσ
  have hR2_int :=
    (integrable_R2Alignment_and_le_one hd hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ P
      (μSeq t) (hμ_meas t)).1
  have hF_meas : Measurable (fun μ ↦
      ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2 ∂(batchMeasure d B p μ σ)) := by
    have hrew : (fun μ ↦ ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2
        ∂(batchMeasure d B p μ σ)) = fun μ ↦
        ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2 ∂(batchKernel d B p σ μ) :=
      funext fun μ ↦ by rw [batchKernel_apply_eq hreg μ hσ]
    rw [hrew]
    exact ((measurable_looScoreEstimator hS hf hreg hg_mono').norm.pow_const
      2).stronglyMeasurable.integral_kernel_prod_right.measurable
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < looSimplifiedConst d p I σ := looSimplifiedConst_pos hd hr.2.1 hI hσ
  have hrem_small : looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C / 2 := by
    have h14 := Real.rpow_le_rpow
      (pow_nonneg (div_nonneg (mul_nonneg zero_le_two hc_pos.le) hC0.le) 4)
      hB_large (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 * looSimplifiedConst d p I σ / C) 4,
      ← Real.rpow_mul (div_nonneg (mul_nonneg zero_le_two hc_pos.le) hC0.le),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h14
    rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hB_pos _) zero_lt_two]
    rw [div_le_iff₀ hC0] at h14
    linarith
  have hdom_int : Integrable (fun ω ↦
      ((1 - R2Alignment d S f p g θ σ (μSeq t ω)) +
        looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
        (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ) P :=
    (((integrable_const 1).sub hR2_int).add (integrable_const _)).mul_const _
      |>.mul_const _ |>.mul_const _
  have hlhs_int : Integrable (fun ω ↦
      ∫ X, ‖looScoreEstimator d B S f p g θ σ (μSeq t ω) lam X‖ ^ 2
        ∂(batchMeasure d B p (μSeq t ω) σ)) P := by
    refine (integrable_const ((1 + looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
        (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ)).mono'
      (hF_meas.comp (hμ_meas t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ ∫ X, ‖looScoreEstimator d B S f p g θ σ (μSeq t ω) lam X‖ ^ 2
        ∂(batchMeasure d B p (μSeq t ω) σ) := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h0 := zero_le_R2Alignment S f p g θ σ (μSeq t ω)
    exact (hcond (μSeq t ω)).trans (hmul _ _ (by linarith))
  have havg_R2 : 1 - (∫ ω, R2Alignment d S f p g θ σ (μSeq t ω) ∂P) +
      looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 - C / 2 := by
    linarith [hC_min t ht]
  calc ∫ ω, ∫ X, ‖looScoreEstimator d B S f p g θ σ (μSeq t ω) lam X‖ ^ 2
        ∂(batchMeasure d B p (μSeq t ω) σ) ∂P
      ≤ ∫ ω, ((1 - R2Alignment d S f p g θ σ (μSeq t ω)) +
            looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
          (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ ∂P :=
        integral_mono hlhs_int hdom_int fun ω ↦ hcond (μSeq t ω)
    _ = ((1 - (∫ ω, R2Alignment d S f p g θ σ (μSeq t ω) ∂P)) +
            looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
          (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := by
        simp_rw [mul_assoc]
        rw [integral_mul_const]
        congr 1
        have hadd_eq := integral_add (μ := P)
          (f := fun ω ↦ 1 - R2Alignment d S f p g θ σ (μSeq t ω))
          (g := fun _ ↦ looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ)))
          ((integrable_const 1).sub hR2_int) (integrable_const _)
        have hsub_eq := integral_sub (μ := P) (f := fun _ ↦ (1 : ℝ))
          (g := fun ω ↦ R2Alignment d S f p g θ σ (μSeq t ω))
          (integrable_const 1) hR2_int
        rw [hadd_eq, hsub_eq]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ (1 - C / 2) * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ := hmul _ _ havg_R2

/-- Iteration complexity of ProMoT-loo (`\label{cor:final-LOO-complexity}`, repaired to
`∃ t < T`, explicit `(1 / 2) * (1 + 1 / (2 * γ))` factor on `g_*^3 (1 - C/2)`, and explicit
batch-size threshold in terms of `looSimplifiedConst`). -/
theorem cor_final_LOO_complexity {d B : ℕ} (hd : 1 ≤ d) (hB : 2 ≤ B)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmax : IsGlobalMaxOn S f xStar) (hreg : IsFisherRegularKernel p I K)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g) (hθ : 0 < θ)
    (hσ : ∀ i : Fin d, 0 < σ i) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hε : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin d)))
    (hμ_meas : ∀ t : ℕ, Measurable (μSeq t)) (hX_meas : ∀ t : ℕ, Measurable (XSeq t))
    (hupd : ∀ t : ℕ, ∀ ω : Ω,
      μSeq (t + 1) ω = μSeq t ω +
        ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σ)⁻¹) •
          looScoreEstimator d B S f p g θ σ (μSeq t ω)
            (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) (XSeq t ω))
    (hcond : ∀ t : ℕ,
      P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) = (P.map (μSeq t)) ⊗ₘ batchKernel d B p σ)
    {T : ℕ} (hT : 1 ≤ T) {C : ℝ} (hC0 : 0 < C)
    (hC_min : ∀ t < T, C ≤ ∫ ω, R2Alignment d S f p g θ σ (μSeq t ω) ∂P)
    (hB_large : (2 * looSimplifiedConst d p I σ / C) ^ (4 : ℕ) ≤ (B : ℝ))
    (hT_bound : (polyStepConst γ * scaleSumSq d σ *
        (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * I * max K I *
          (g θ (f xStar)) ^ 3 * (1 - C / 2)) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ)) :
    ∃ t < T, ∫ ω, ‖smoothedGrad d S f p g θ σ (μSeq t ω)‖ ^ 2 ∂P < ε := by
  have hI := fisherInfo_pos_of_fisherRegular hreg
  let lam : ℝ := ((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
  have hs0 : (0 : ℝ) < (B - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs0 _
  let η : ℕ → ℝ := fun t ↦ (t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σ)⁻¹
  have hη : ∀ t : ℕ, 0 ≤ η t := fun t ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (inv_nonneg.mpr (scaleSumSq_nonneg d σ))
  have hb := g_bounds_of_globalMax hmax hg_mono hg_nn hθ
  have hg_mono' := ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
  have hloo := thm_loo_simplified hd hB hS hf hmax hreg hM4 hg_mono hg_nn hθ hσ
  set Q_unif : ℝ := (1 + looSimplifiedConst d p I σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
    (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ
  set Q_loo : ℝ := (1 - C / 2) * (g θ (f xStar)) ^ 2 * I * scaleSumSq d σ
  have hsq_unif : ∀ μ,
      Integrable (fun X ↦ ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2)
          (batchMeasure d B p μ σ) ∧
        ∫ X, ‖looScoreEstimator d B S f p g θ σ μ lam X‖ ^ 2
            ∂(batchMeasure d B p μ σ) ≤ Q_unif := fun μ ↦ by
    refine ⟨(lem_loo_second_moment hd hB hS hf hmax hreg hM4 hg_mono hg_nn hθ hσ μ hlam).1, ?_⟩
    have h0 := zero_le_R2Alignment S f p g θ σ μ
    exact (hloo.1 μ).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hI.le)
        (scaleSumSq_nonneg d σ)
  have hsq_traj : ∀ t < T,
      ∫ ω, ∫ X, ‖looScoreEstimator d B S f p g θ σ (μSeq t ω) lam X‖ ^ 2
        ∂(batchMeasure d B p (μSeq t ω) σ) ∂P ≤ Q_loo :=
    fun t ht ↦ hloo.2 P μSeq hμ_meas hC0 hC_min hB_large t ht
  have hasc := onestep_stochastic_ascent_traj hS hf hmax hreg hg_mono hg_nn hθ hσ
    (lem_lip_grad_aniso hS hf hmax hreg hg_mono hg_nn hθ hσ)
    (fun μ X ↦ looScoreEstimator d B S f p g θ σ μ lam X)
    (measurable_looScoreEstimator hS hf hreg hg_mono')
    (fun μ ↦ (lem_loo_unbiased hB hS hf hreg hg_mono hg_nn hθ hσ μ hlam).2)
    hsq_unif P μSeq XSeq hμ_meas hX_meas η hη hupd hcond T hsq_traj
  have hR2 := integrable_R2Alignment_and_le_one hd hS hf hreg hg_mono' hb.1 hb.2 hM4 hσ P
    (μSeq 0) (hμ_meas 0)
  have hC_le_1 : C ≤ 1 := by
    have ht0 := hC_min 0 hT
    have hle1 : ∫ ω, R2Alignment d S f p g θ σ (μSeq 0 ω) ∂P ≤ 1 := by
      calc ∫ ω, R2Alignment d S f p g θ σ (μSeq 0 ω) ∂P
          ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono hR2.1 (integrable_const 1) hR2.2
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  exact polyStep_rate_of_traj_bound (factor := 1 - C / 2) hd hS hf hmax hreg hg_mono hg_nn hθ hσ
    hγ0 hγ1 hε (by linarith) P μSeq hT (by simpa [η] using hasc)
    (by simpa [mul_assoc] using hT_bound)

end LooComplexity

end Papers.arxiv_2605_27316
