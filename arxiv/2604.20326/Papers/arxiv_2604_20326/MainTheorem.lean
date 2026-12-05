/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Sharp multiplier estimates
   for the higher-order Schwarzian derivatives of the Koebe function", arXiv:2604.20326,
   https://arxiv.org/abs/2604.20326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20326.KoebeSchwarzian

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Sharp Multiplier Norm Theorem for Higher-Order Schwarzians of the Koebe Function

This module formalizes Section 2 (`\ref{l-2}`, `\ref{rec-1}`, `\ref{rec-2}`, `\ref{th-m}`) and
Section 1 (`\ref{pro-sh}`) of Jianjun Jin, *Sharp multiplier estimates for the higher-order
Schwarzian derivatives of the Koebe function* (`arXiv:2604.20326`) under standard Lean axioms.

## Main declarations

* `testModelBergman`, `testModelBergman_apply_of_mem`, `testModelBergman_apply_of_notMem`,
  `testModelBergman_norm_sq`: model test functions $z^\Theta (1 - r z^2)^{-\lambda}$ and their
  exact Parseval squared-norm expansion.
* `lemma_l_2_asymp_base`, `lemma_l_2_asymp`, `lemma_l_2_asymp_pow`, `lemma_l_2_bdd`: asymptotic
  behavior and uniform boundedness of the test-function norms (`\ref{l-2}`, `\eqref{a-e-1}`,
  `\eqref{a-e-3}`).
* `lemma_rec_1`: radial dilation contraction for Bergman multipliers (`\ref{rec-1}`).
* `lemma_rec_2_sq`, `lemma_rec_2_sqrt`, `not_lemma_rec_2_literal`: sharp norm of the model
  multiplier (squared and square-root forms repairing the omitted square in `\ref{rec-2}`, and
  disproof of the omitted-square literal).
* `isBergmanMultiplier_higherSchwarzian_koebe`, `theorem_th_m_sq`, `theorem_th_m`: sharp
  multiplier norm of $S_\kappa^{[p,q]}$ (`\ref{th-m}`).
* `prop_pro_sh_sq`, `prop_pro_sh_sqrt`, `not_prop_pro_sh_literal`: Shimorin's sharp
  Schwarzian multiplier norm (squared and square-root forms repairing the omitted square in
  `\ref{pro-sh}`, and disproof of the omitted-square literal).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2604_20326

/-! ### Measure, holomorphic, and power-series helpers -/

private lemma enorm_sq_eq_ofReal_norm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (_root_.norm_nonneg z) 2]

private lemma ae_mem_ball_normalizedWeightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂Complex.normalizedWeightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [Complex.normalizedWeightedDiskAreaMeasure_def,
    ae_withDensity_iff (Complex.measurable_normalizedWeightedDiskAreaDensity α)]
  exact Eventually.of_forall fun z hz ↦ by
    by_contra hnot; exact hz (Complex.normalizedWeightedDiskAreaDensity_of_notMem α hnot)

private lemma lintegral_ball_indicator_eq {β : ℝ} (f : ℂ → ℝ≥0∞) :
    (∫⁻ z, (ball (0 : ℂ) 1).indicator f z ∂Complex.normalizedWeightedDiskAreaMeasure β) =
      ∫⁻ z, f z ∂Complex.normalizedWeightedDiskAreaMeasure β :=
  lintegral_congr_ae
    ((ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun _ hz ↦ indicator_of_mem hz _)

private lemma measurable_ball_indicator_enorm_sq {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2)) := by
  classical
  have hc : ContinuousOn (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) (ball (0 : ℂ) 1) :=
    ENNReal.continuous_ofReal.continuousOn.comp
      ((continuous_norm.comp_continuousOn hf).pow 2) (Set.mapsTo_univ _ _)
  have heq : (ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2) =
      (ball (0 : ℂ) 1).piecewise (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) 0 := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, indicator_of_mem, piecewise_eq_of_mem, enorm_sq_eq_ofReal_norm_sq]
    · simp [hz]
  rw [heq]; exact hc.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

private lemma one_sub_const_mul_sq_re_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (1 - (r : ℂ) * z ^ 2).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm : ‖(r : ℂ) * z ^ 2‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0, norm_pow]; nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  have hre := Complex.re_le_norm ((r : ℂ) * z ^ 2)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma one_sub_sq_norm_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < ‖1 - z ^ 2‖ :=
  norm_pos_iff.mpr <| sub_ne_zero.mpr fun h ↦ by
    have hz1 := mem_ball_zero_iff.mp hz
    have : ‖z ^ 2‖ = 1 := by rw [← h, norm_one]
    rw [norm_pow] at this; nlinarith [norm_nonneg z]

private lemma differentiableOn_pow_mul_one_sub_sq_cpow (Θ : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (lam : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ)))
      (ball (0 : ℂ) 1) := fun _ hz ↦
  ((differentiableAt_id.pow Θ).mul (((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_id.pow 2).const_mul (r : ℂ))).cpow_const
    (Or.inl (one_sub_const_mul_sq_re_pos hr0 hr1 hz)))).differentiableWithinAt

private lemma norm_pow_mul_one_sub_sq_cpow_le (Θ : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (lam : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ ≤
      max ((1 - r) ^ (-lam)) ((2 : ℝ) ^ (-lam)) := by
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hsub := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z ^ 2)
  have hadd := norm_sub_le (1 : ℂ) ((r : ℂ) * z ^ 2)
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0, norm_pow] at hsub hadd
  have hsq : r * ‖z‖ ^ 2 ≤ r := mul_le_of_le_one_right hr0 (pow_le_one₀ (norm_nonneg z) hz1)
  have hrp : ‖1 - (r : ℂ) * z ^ 2‖ ^ (-lam) ≤ max ((1 - r) ^ (-lam)) ((2 : ℝ) ^ (-lam)) := by
    by_cases hneg : 0 ≤ -lam
    · exact (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hneg).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr1) (by linarith)
        (le_of_not_ge hneg)).trans (le_max_left _ _)
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_cpow_real, norm_pow]
  simpa using mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1) hrp (by positivity) zero_le_one

private lemma lintegral_pow_mul_one_sub_sq_cpow_lt_top {α : ℝ} (hα : -1 < α) (Θ : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (lam : ℝ) :
    ∫⁻ z, ‖z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α < ⊤ := by
  let C : ℝ := max ((1 - r) ^ (-lam)) ((2 : ℝ) ^ (-lam))
  have hle : ∫⁻ z, ‖z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α ≤
      ∫⁻ _z, ENNReal.ofReal (C ^ 2) ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    refine lintegral_mono_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    rw [enorm_sq_eq_ofReal_norm_sq]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (norm_pow_mul_one_sub_sq_cpow_le Θ hr0 hr1 lam hz) 2)
  refine hle.trans_lt ?_
  rw [lintegral_const, Complex.normalizedWeightedDiskAreaMeasure_univ hα, mul_one]
  exact ENNReal.ofReal_lt_top

private lemma taylorCoeff_of_hasSum_pow {c : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : Summable fun n ↦ ‖c n‖ * R ^ n)
    (hf : (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) =ᶠ[𝓝 (0 : ℂ)] f) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = c n := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm (by
    simpa [p, FormalMultilinearSeries.ofScalars_norm, show (r : ℝ) = R from rfl] using hc)
  have hp_at : HasFPowerSeriesAt p.sum p 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr hR) hrad)).hasFPowerSeriesAt
  have hsum_eq : p.sum = fun z : ℂ ↦ ∑' k : ℕ, c k * z ^ k := by
    ext z; exact tsum_congr fun k ↦ by simp [p]; ring
  have hf_at : HasFPowerSeriesAt f p 0 := by rw [hsum_eq] at hp_at; exact hp_at.congr hf
  have heq := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n fun _ ↦ (1 : ℂ))
    (hf_at.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hf_at)
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, div_eq_inv_mul] using heq

/-! ### Model test functions and Parseval norm-squared expansion -/

/-- Model test function $z \mapsto z^\Theta (1 - r z^2)^{-\lambda}$ in
`Complex.NormalizedWeightedBergmanSpace 2 α` for `-1 < α`, `0 ≤ r < 1`, `Θ : ℕ`, and
`lam : ℝ`. -/
def testModelBergman (α : ℝ) (hα : -1 < α) (Θ : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (lam : ℝ) : Complex.NormalizedWeightedBergmanSpace 2 α :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α
    (fun z : ℂ ↦ z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ)))
    (differentiableOn_pow_mul_one_sub_sq_cpow Θ hr0 hr1 lam)
    (by
      have hlt := lintegral_pow_mul_one_sub_sq_cpow_lt_top hα Θ hr0 hr1 lam
      simp_rw [Complex.guardedEnormRpow_of_pos zero_lt_two]
      exact (lintegral_mono_set (Set.subset_univ _)).trans_lt (by simpa using hlt))

/-- Evaluation of `testModelBergman` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem testModelBergman_apply_of_mem (α : ℝ) (hα : -1 < α) (Θ : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (lam : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    testModelBergman α hα Θ hr0 hr1 lam z =
      z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ)) :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `testModelBergman` vanishes. -/
theorem testModelBergman_apply_of_notMem (α : ℝ) (hα : -1 < α) (Θ : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (lam : ℝ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    testModelBergman α hα Θ hr0 hr1 lam z = 0 :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz

private noncomputable def asympCoeff (α lam : ℝ) (Θ n : ℕ) : ℝ :=
  ((((2 * n + Θ).factorial : ℝ) /
      Real.Gamma (((2 * n + Θ : ℕ) : ℝ) + α + 2)) * ((n : ℝ) + 1) ^ (α + 1)) *
    ((Real.Gamma ((n : ℝ) + lam) / (n.factorial : ℝ)) / ((n : ℝ) + 1) ^ (lam - 1)) ^ 2

private lemma tendsto_asympCoeff (α lam : ℝ) (Θ : ℕ) :
    Tendsto (asympCoeff α lam Θ) atTop (𝓝 ((2 : ℝ) ^ (-(α + 1)))) := by
  have h1 := Real.tendsto_factorial_div_gamma_add_mul_rpow (Θ := Θ) (α := α)
  have h2 := (Real.tendsto_gamma_add_div_factorial_div_rpow lam).pow 2
  have hmul := h1.mul h2
  rw [one_pow, mul_one] at hmul
  exact hmul.congr fun n ↦ rfl

private lemma asympCoeff_mul_rpow_eq (α lam r : ℝ) (Θ n : ℕ) :
    asympCoeff α lam Θ n * ((n : ℝ) + 1) ^ ((2 * lam - α - 2) - 1) * (r ^ 2) ^ n =
      (((2 * n + Θ).factorial : ℝ) / Real.Gamma (((2 * n + Θ : ℕ) : ℝ) + α + 2)) *
        (Real.Gamma (lam + (n : ℝ)) / (n.factorial : ℝ)) ^ 2 * (r ^ 2) ^ n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow2 : (((n : ℝ) + 1) ^ (lam - 1)) ^ 2 = ((n : ℝ) + 1) ^ (2 * (lam - 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn1.le]; ring_nf
  have hcomb : ((n : ℝ) + 1) ^ (α + 1) / (((n : ℝ) + 1) ^ (lam - 1)) ^ 2 *
      ((n : ℝ) + 1) ^ ((2 * lam - α - 2) - 1) = 1 := by
    rw [hpow2, div_eq_mul_inv, ← Real.rpow_neg hn1.le, ← Real.rpow_add hn1, ← Real.rpow_add hn1,
      show α + 1 + -(2 * (lam - 1)) + ((2 * lam - α - 2) - 1) = 0 by ring, Real.rpow_zero]
  dsimp only [asympCoeff]; rw [add_comm lam (n : ℝ), div_pow]
  calc
    _ = (((2 * n + Θ).factorial : ℝ) / Real.Gamma (((2 * n + Θ : ℕ) : ℝ) + α + 2)) *
          (Real.Gamma ((n : ℝ) + lam) / (n.factorial : ℝ)) ^ 2 *
          (((n : ℝ) + 1) ^ (α + 1) / (((n : ℝ) + 1) ^ (lam - 1)) ^ 2 *
            ((n : ℝ) + 1) ^ ((2 * lam - α - 2) - 1)) * (r ^ 2) ^ n := by ring
    _ = _ := by rw [hcomb, mul_one]

private lemma summable_asympSeries {α lam r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Θ : ℕ) :
    Summable (fun n : ℕ ↦
      (((2 * n + Θ).factorial : ℝ) / Real.Gamma (((2 * n + Θ : ℕ) : ℝ) + α + 2)) *
        (Real.Gamma (lam + (n : ℝ)) / (n.factorial : ℝ)) ^ 2 * (r ^ 2) ^ n) :=
  (Real.summable_mul_add_one_rpow_mul_pow_of_tendsto (p := 2 * lam - α - 2)
    (tendsto_asympCoeff α lam Θ) (by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith)).congr fun n ↦
      asympCoeff_mul_rpow_eq α lam r Θ n

private lemma lintegral_pow_mul_one_sub_sq_cpow_toReal_eq_tsum {α lam : ℝ} (hα : -1 < α)
    (hlam : 0 < lam) (Θ : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫⁻ z, ‖z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal =
      (Real.Gamma (α + 2) / Real.Gamma lam ^ 2) *
        ∑' n : ℕ, (((2 * n + Θ).factorial : ℝ) /
          Real.Gamma (((2 * n + Θ : ℕ) : ℝ) + α + 2)) *
            (Real.Gamma (lam + (n : ℝ)) / (n.factorial : ℝ)) ^ 2 * (r ^ 2) ^ n := by
  let g : ℂ → ℂ := fun z ↦ z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))
  let b : ℕ → ℝ := fun n ↦ Real.Gamma (lam + n) / (Real.Gamma lam * (n.factorial : ℝ)) * r ^ n
  let idx : ℕ → ℕ := fun n ↦ 2 * n + Θ
  let c : ℕ → ℂ := fun k ↦ if Θ ≤ k ∧ (k - Θ) % 2 = 0 then (b ((k - Θ) / 2) : ℂ) else 0
  have hinj : Function.Injective idx := fun m n h ↦ by dsimp only [idx] at h; omega
  have hc_idx : ∀ n : ℕ, c (idx n) = (b n : ℂ) := fun n ↦ by
    dsimp only [c, idx]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by omega, by omega⟩),
      show (2 * n + Θ - Θ) / 2 = n by omega]
  have hc_out : ∀ {k : ℕ}, k ∉ Set.range idx → c k = 0 := fun {k} hk ↦ by
    dsimp only [c]
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hk ⟨(k - Θ) / 2, by
      dsimp only [idx]; omega⟩)
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n ↦ by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < lam + n)
    have := Real.Gamma_pos_of_pos hlam
    dsimp only [b]; positivity
  have hsum_half : Summable fun k : ℕ ↦ ‖c k‖ * (1 / 2 : ℝ) ^ k := by
    have hneg := (Real.hasSum_negBinom hlam (t := r / 4) (by positivity) (by linarith)).summable
    have h2p : ∀ m : ℕ, (1 / 2 : ℝ) ^ (2 * m) = (1 / 4 : ℝ) ^ m := fun m ↦ by
      rw [pow_mul]; norm_num
    refine (hinj.summable_iff fun k hk ↦ by simp [hc_out hk]).mp
      ((hneg.mul_left ((1 / 2 : ℝ) ^ Θ)).congr fun n ↦ ?_)
    dsimp only [Function.comp_def]; rw [hc_idx n, Complex.norm_of_nonneg (hb_nn n)]
    dsimp only [b, idx]; rw [pow_add, h2p, div_pow]; ring
  have hhasSum_ball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → HasSum (fun k : ℕ ↦ c k * z ^ k) (g z) := by
    intro z hz
    have hz_norm : ‖(r : ℂ) * z ^ 2‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hr0, norm_pow]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, sq_nonneg ‖z‖]
    refine (hinj.hasSum_iff fun k hk ↦ by simp [hc_out hk]).mp
      (((Complex.hasSum_negBinom hlam hz_norm).mul_left (z ^ Θ)).congr_fun fun n ↦ ?_)
    dsimp only [Function.comp_def]; rw [hc_idx n]; dsimp only [b, idx]; push_cast
    rw [mul_pow, pow_add]; ring
  have htaylor : ∀ k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0 = c k :=
    taylorCoeff_of_hasSum_pow (by norm_num) hsum_half
      (eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) fun z hz ↦
        (hhasSum_ball (ball_subset_ball (by norm_num) hz)).tsum_eq)
  have hlint' : ∫⁻ z, ‖g z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ∑' k : ℕ, ENNReal.ofReal (Complex.bergmanMonomialNormSq α k * ‖c k‖ ^ 2) :=
    (Complex.lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hα
      (differentiableOn_pow_mul_one_sub_sq_cpow Θ hr0 hr1 lam)).trans
      (tsum_congr fun k ↦ by rw [htaylor k])
  have htsum_enn : (∑' k : ℕ, ENNReal.ofReal (Complex.bergmanMonomialNormSq α k * ‖c k‖ ^ 2)) =
      ∑' n : ℕ, ENNReal.ofReal (Complex.bergmanMonomialNormSq α (idx n) * b n ^ 2) :=
    (hinj.tsum_eq (f := fun k ↦ ENNReal.ofReal (Complex.bergmanMonomialNormSq α k * ‖c k‖ ^ 2))
      (fun k hk ↦ by_contra fun hnot ↦ hk (by simp [hc_out hnot]))).symm.trans
      (tsum_congr fun n ↦ by rw [hc_idx n, Complex.norm_of_nonneg (hb_nn n)])
  have hterm_eq : ∀ n : ℕ, Complex.bergmanMonomialNormSq α (idx n) * b n ^ 2 =
      (Real.Gamma (α + 2) / Real.Gamma lam ^ 2) *
        ((((2 * n + Θ).factorial : ℝ) / Real.Gamma (((2 * n + Θ : ℕ) : ℝ) + α + 2)) *
          (Real.Gamma (lam + (n : ℝ)) / (n.factorial : ℝ)) ^ 2 * (r ^ 2) ^ n) := fun n ↦ by
    rw [Complex.bergmanMonomialNormSq_def]; dsimp only [b, idx]; rw [add_comm lam (n : ℝ)]; ring
  have hsum_real : Summable fun n : ℕ ↦ Complex.bergmanMonomialNormSq α (idx n) * b n ^ 2 :=
    ((summable_asympSeries (α := α) (lam := lam) hr0 hr1 Θ).mul_left
      (Real.Gamma (α + 2) / Real.Gamma lam ^ 2)).congr fun n ↦ (hterm_eq n).symm
  have hnn : ∀ n : ℕ, 0 ≤ Complex.bergmanMonomialNormSq α (idx n) * b n ^ 2 := fun n ↦
    mul_nonneg (Complex.bergmanMonomialNormSq_pos hα _).le (sq_nonneg _)
  change (∫⁻ z, ‖g z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal = _
  rw [hlint', htsum_enn, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum_real,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  simp_rw [hterm_eq]; rw [tsum_mul_left]

/-- Exact Parseval squared-norm formula for `testModelBergman` when `0 < lam`. -/
theorem testModelBergman_norm_sq {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam) (Θ : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖testModelBergman α hα Θ hr0 hr1 lam‖ ^ 2 =
      (Real.Gamma (α + 2) / Real.Gamma lam ^ 2) *
        ∑' n : ℕ, (((2 * n + Θ).factorial : ℝ) /
          Real.Gamma (((2 * n + Θ : ℕ) : ℝ) + α + 2)) *
            (Real.Gamma (lam + (n : ℝ)) / (n.factorial : ℝ)) ^ 2 * (r ^ 2) ^ n := by
  have hae : (∫⁻ z, ‖testModelBergman α hα Θ hr0 hr1 lam z‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α) =
      ∫⁻ z, ‖z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only; rw [testModelBergman_apply_of_mem _ _ _ _ _ _ hz])
  rw [← Real.rpow_two ‖testModelBergman α hα Θ hr0 hr1 lam‖,
    Complex.NormalizedWeightedBergmanSpace.norm_rpow_eq_lintegral zero_lt_two]
  simp_rw [ENNReal.rpow_two]; rw [hae]
  exact lintegral_pow_mul_one_sub_sq_cpow_toReal_eq_tsum hα hlam Θ hr0 hr1

/-! ### Boundary asymptotics and uniform boundedness (`\ref{l-2}`, `\eqref{a-e-1}`,
`\eqref{a-e-3}`) -/

private lemma tendsto_sq_nhdsLT_one : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
  have hc : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    simpa using ((continuous_pow 2).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact pow_lt_one₀ hr.1.le hr.2 two_ne_zero

/-- Base boundary asymptotic (`\eqref{a-e-1}` without the $\sqrt{r}$ factor) for
`-1 < α`, `0 < lam`, `α + 2 < 2 * lam`, and `Θ : ℕ`. -/
theorem lemma_l_2_asymp_base {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (hdom : α + 2 < 2 * lam) (Θ : ℕ) :
    Filter.Tendsto
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (2 * lam - α - 2) *
        (∫⁻ z, ‖z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
          ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal)
      (𝓝[<] 1)
      (𝓝 (Real.Gamma (α + 2) * Real.Gamma (2 * lam - α - 2) /
        ((2 : ℝ) ^ (α + 1) * Real.Gamma lam ^ 2))) := by
  have hmain := Real.tendsto_one_sub_rpow_mul_tsum_of_tendsto
    (show 0 < 2 * lam - α - 2 by linarith) (tendsto_asympCoeff α lam Θ)
  have hcomp :=
    (hmain.comp tendsto_sq_nhdsLT_one).const_mul (Real.Gamma (α + 2) / Real.Gamma lam ^ 2)
  rw [show (Real.Gamma (α + 2) / Real.Gamma lam ^ 2) *
      ((2 : ℝ) ^ (-(α + 1)) * Real.Gamma (2 * lam - α - 2)) =
      Real.Gamma (α + 2) * Real.Gamma (2 * lam - α - 2) /
        ((2 : ℝ) ^ (α + 1) * Real.Gamma lam ^ 2) by
    rw [Real.rpow_neg (by norm_num)]; ring] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  dsimp only [Function.comp_def]
  rw [lintegral_pow_mul_one_sub_sq_cpow_toReal_eq_tsum hα hlam Θ hr.1.le hr.2,
    tsum_congr fun n ↦ asympCoeff_mul_rpow_eq α lam r Θ n]
  ring

private lemma lemma_l_2_asymp_scale {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (hdom : α + 2 < 2 * lam) (Θ k : ℕ) :
    Filter.Tendsto
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (2 * lam - α - 2) *
        (∫⁻ z, ‖(Real.sqrt r : ℂ) ^ k * z ^ Θ *
          (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
          ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal)
      (𝓝[<] 1)
      (𝓝 (Real.Gamma (α + 2) * Real.Gamma (2 * lam - α - 2) /
        ((2 : ℝ) ^ (α + 1) * Real.Gamma lam ^ 2))) := by
  have hid : Tendsto (fun r : ℝ ↦ r ^ k) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow k).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hprod := hid.mul (lemma_l_2_asymp_base hα hlam hdom Θ)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  have hcongr : (fun z : ℂ ↦
        ‖(Real.sqrt r : ℂ) ^ k * z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2) =
      fun z : ℂ ↦ ENNReal.ofReal (r ^ k) *
        ‖z ^ Θ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2 := by
    ext z
    rw [mul_assoc, enorm_sq_eq_ofReal_norm_sq, enorm_sq_eq_ofReal_norm_sq, norm_mul, mul_pow,
      norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg r), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hr.1.le, ENNReal.ofReal_mul (pow_nonneg hr.1.le _)]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.1.le _)]; ring

/-- **Lemma `\ref{l-2}`, part 1 (`\eqref{a-e-1}`)**: sharp boundary asymptotic as $r \to 1^-$ of
$(1 - r^2)^{2\lambda - \alpha - 2} \|\sqrt{r} z^\Theta (1 - r z^2)^{-\lambda}\|_\alpha^2$. -/
theorem lemma_l_2_asymp {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (hdom : α + 2 < 2 * lam) (Θ : ℕ) :
    Filter.Tendsto
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (2 * lam - α - 2) *
        (∫⁻ z, ‖(Real.sqrt r : ℂ) * z ^ Θ *
          (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
          ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal)
      (𝓝[<] 1)
      (𝓝 (Real.Gamma (α + 2) * Real.Gamma (2 * lam - α - 2) /
        ((2 : ℝ) ^ (α + 1) * Real.Gamma lam ^ 2))) := by
  simpa only [pow_one] using lemma_l_2_asymp_scale hα hlam hdom Θ 1

/-- Boundary asymptotic (`\eqref{a-e-1}` with $(\sqrt{r} z)^\Theta$ factor) used in `\eqref{p-2}`
for `-1 < α`, `0 < lam`, `α + 2 < 2 * lam`, and `Θ : ℕ`. -/
theorem lemma_l_2_asymp_pow {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (hdom : α + 2 < 2 * lam) (Θ : ℕ) :
    Filter.Tendsto
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (2 * lam - α - 2) *
        (∫⁻ z, ‖((Real.sqrt r : ℂ) * z) ^ Θ *
          (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
          ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal)
      (𝓝[<] 1)
      (𝓝 (Real.Gamma (α + 2) * Real.Gamma (2 * lam - α - 2) /
        ((2 : ℝ) ^ (α + 1) * Real.Gamma lam ^ 2))) := by
  simpa only [mul_pow] using lemma_l_2_asymp_scale hα hlam hdom Θ Θ

/-- **Lemma `\ref{l-2}`, part 2 (`\eqref{a-e-3}`)**: uniform $A_\alpha^2$-norm boundedness of
$(1 - r z^2)^{-\lambda}$ for $r \in (0, 1)$ when `-1 < α`, `0 < lam`, and `2 * lam < α + 2`. -/
theorem lemma_l_2_bdd {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (hdom : 2 * lam < α + 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal ≤ M := by
  obtain ⟨M₀, _hM₀_nn, hM₀⟩ := Real.exists_tsum_le_of_tendsto_of_lt_zero
    (p := 2 * lam - α - 2) (by linarith) (tendsto_asympCoeff α lam 0)
  have hcoef_pos : 0 < Real.Gamma (α + 2) / Real.Gamma lam ^ 2 :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (sq_pos_of_pos (Real.Gamma_pos_of_pos hlam))
  refine ⟨(Real.Gamma (α + 2) / Real.Gamma lam ^ 2) * M₀ + 1, by positivity, fun r hr ↦ ?_⟩
  have hr2 : r ^ 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
  have hts_le : (∑' n : ℕ, (((2 * n + 0).factorial : ℝ) /
        Real.Gamma (((2 * n + 0 : ℕ) : ℝ) + α + 2)) *
          (Real.Gamma (lam + (n : ℝ)) / (n.factorial : ℝ)) ^ 2 * (r ^ 2) ^ n) ≤ M₀ := by
    rw [tsum_congr fun n ↦ (asympCoeff_mul_rpow_eq α lam r 0 n).symm]
    exact (le_abs_self _).trans (hM₀ (r ^ 2) hr2).2
  have hbase := lintegral_pow_mul_one_sub_sq_cpow_toReal_eq_tsum hα hlam 0 hr.1.le hr.2
  simp only [pow_zero, one_mul] at hbase
  rw [hbase]; linarith [mul_le_mul_of_nonneg_left hts_le hcoef_pos.le]

/-! ### Radial dilation contraction (`\ref{rec-1}`) and model multiplier (`\ref{rec-2}`) -/

/-- **Lemma `\ref{rec-1}`**: for `-1 < α < β`, any Bergman multiplier `g : ℂ → ℂ` from
`A_α^2(Δ)` to `A_β^2(Δ)`, and any `a ∈ ball (0 : ℂ) 1`, the dilated function
`z ↦ g (a * z)` satisfies `‖g_a‖_{M_{α,β}} ≤ ‖g‖_{M_{α,β}}`. -/
theorem lemma_rec_1 {α β : ℝ} (hα : -1 < α) (hαβ : α < β) {g : ℂ → ℂ}
    (hg : Complex.IsBergmanMultiplier α β g) {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    Complex.bergmanMultiplierNorm α β (fun z ↦ g (a * z)) ≤
      Complex.bergmanMultiplierNorm α β g :=
  Complex.bergmanMultiplierNorm_comp_const_mul_le hα (hα.trans hαβ) hg ha

private lemma sqrt_mem_ball {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.sqrt r : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg (Real.sqrt_nonneg r)]
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr.2)

private lemma lintegral_mul_testModel_le {α β : ℝ} (hα : -1 < α) (hαβ : α < β) {g : ℂ → ℂ}
    (hg : Complex.IsBergmanMultiplier α β g) {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ z, ‖g ((Real.sqrt r : ℂ) * z) *
        testModelBergman α hα 0 hr.1.le hr.2 lam z‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure β ≤
      ENNReal.ofReal (Complex.bergmanMultiplierNorm α β g ^ 2 *
        (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
          ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal) := by
  let a : ℂ := (Real.sqrt r : ℂ)
  let φ := testModelBergman α hα 0 hr.1.le hr.2 lam
  have ha : a ∈ ball (0 : ℂ) 1 := sqrt_mem_ball hr
  have hmul_le := Complex.lintegral_mul_le_bergmanMultiplierNorm
    (Complex.isBergmanMultiplier_comp_const_mul hα (hα.trans hαβ) hg ha) φ
  have hrhs_le := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (Complex.bergmanMultiplierNorm_nonneg _ _ _)
      (Complex.NormalizedWeightedBergmanSpace.norm_nonneg φ))
    (mul_le_mul_of_nonneg_right (lemma_rec_1 hα hαβ hg ha)
      (Complex.NormalizedWeightedBergmanSpace.norm_nonneg φ)) 2)
  have hφ_sq : ‖φ‖ ^ 2 = (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
      ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal := by
    have hae_φ : (∫⁻ z, ‖φ z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α) =
        ∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
          ∂Complex.normalizedWeightedDiskAreaMeasure α :=
      lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        dsimp only; simp [φ, testModelBergman_apply_of_mem _ _ _ _ _ _ hz])
    rw [← Real.rpow_two ‖φ‖,
      Complex.NormalizedWeightedBergmanSpace.norm_rpow_eq_lintegral zero_lt_two]
    simp_rw [ENNReal.rpow_two]; rw [hae_φ]
  refine hmul_le.trans (hrhs_le.trans_eq ?_); rw [mul_pow, hφ_sq]

private lemma bergmanMultiplierNorm_sq_ge_of_testModel {α β : ℝ} (hα : -1 < α) (hαβ : α < β)
    {g : ℂ → ℂ} (Θ : ℕ) {K : ℝ}
    (hle : ∀ lam ∈ Set.Ioo (α / 2 + 1) (α / 2 + 3 / 2),
      ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        K * (∫⁻ z, ‖((Real.sqrt r : ℂ) * z) ^ Θ *
              (1 - (r : ℂ) * z ^ 2) ^ (-(((β - α) / 2 + lam : ℝ) : ℂ))‖ₑ ^ 2
              ∂Complex.normalizedWeightedDiskAreaMeasure β).toReal ≤
          Complex.bergmanMultiplierNorm α β g ^ 2 *
            (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
              ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal + C_rem) :
    K * Complex.bergmanModelMultiplierExponent α β ≤
      Complex.bergmanMultiplierNorm α β g ^ 2 := by
  have hβ : -1 < β := hα.trans hαβ
  have hstep : ∀ lam ∈ Set.Ioo (α / 2 + 1) (α / 2 + 3 / 2),
      K * ((1 / (2 : ℝ) ^ (β - α)) * (Real.Gamma (β + 2) / Real.Gamma (α + 2)) *
        (Real.Gamma lam / Real.Gamma ((β - α) / 2 + lam)) ^ 2) ≤
        Complex.bergmanMultiplierNorm α β g ^ 2 := by
    intro lam hlam
    obtain ⟨C_rem, _, hC_le⟩ := hle lam hlam
    have hlam_pos : 0 < lam := by linarith [hlam.1]
    have hlam'_pos : 0 < (β - α) / 2 + lam := by linarith
    have hlimL := (lemma_l_2_asymp_pow hβ hlam'_pos (by linarith [hlam.1]) Θ).const_mul K
    have hlimR_main := ((lemma_l_2_asymp_base hα hlam_pos (by linarith [hlam.1]) 0).const_mul
      (Complex.bergmanMultiplierNorm α β g ^ 2))
    simp_rw [pow_zero, one_mul] at hlimR_main
    have hpow_zero : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) ^ (2 * lam - α - 2)) (𝓝[<] 1) (𝓝 0) := by
      have hbase : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] 1) (𝓝 0) := by
        simpa using (show ContinuousAt (fun r : ℝ ↦ 1 - r ^ 2) 1 by fun_prop).tendsto.mono_left
          nhdsWithin_le_nhds
      have hrp := (Real.continuousAt_rpow_const 0 (2 * lam - α - 2)
        (Or.inr (by linarith [hlam.1]))).tendsto
      rw [Real.zero_rpow (by linarith [hlam.1])] at hrp
      exact hrp.comp hbase
    have hlimR := hlimR_main.add (hpow_zero.mul_const C_rem)
    rw [zero_mul, add_zero] at hlimR
    have hev_le : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        K * ((1 - r ^ 2) ^ (2 * ((β - α) / 2 + lam) - β - 2) *
          (∫⁻ z, ‖((Real.sqrt r : ℂ) * z) ^ Θ *
                (1 - (r : ℂ) * z ^ 2) ^ (-(((β - α) / 2 + lam : ℝ) : ℂ))‖ₑ ^ 2
                ∂Complex.normalizedWeightedDiskAreaMeasure β).toReal) ≤
          Complex.bergmanMultiplierNorm α β g ^ 2 *
            ((1 - r ^ 2) ^ (2 * lam - α - 2) *
              (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
                ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal) +
            (1 - r ^ 2) ^ (2 * lam - α - 2) * C_rem := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      rw [show 2 * ((β - α) / 2 + lam) - β - 2 = 2 * lam - α - 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left (hC_le r hr)
        (Real.rpow_nonneg (show 0 ≤ 1 - r ^ 2 by nlinarith [hr.1, hr.2]) (2 * lam - α - 2))
      rwa [mul_add, mul_left_comm ((1 - r ^ 2) ^ (2 * lam - α - 2)) K,
        mul_left_comm ((1 - r ^ 2) ^ (2 * lam - α - 2))
          (Complex.bergmanMultiplierNorm α β g ^ 2)] at hmul
    have hlim_ineq := le_of_tendsto_of_tendsto hlimL hlimR hev_le
    rw [show 2 * ((β - α) / 2 + lam) - β - 2 = 2 * lam - α - 2 by ring] at hlim_ineq
    have hG_diff := Real.Gamma_pos_of_pos (by linarith [hlam.1] : 0 < 2 * lam - α - 2)
    have hG_a := Real.Gamma_pos_of_pos (by linarith : 0 < α + 2)
    have hG_lam := Real.Gamma_pos_of_pos hlam_pos
    have hdiv := (div_le_iff₀ (show 0 < Real.Gamma (α + 2) * Real.Gamma (2 * lam - α - 2) /
      ((2 : ℝ) ^ (α + 1) * Real.Gamma lam ^ 2) by positivity)).mpr hlim_ineq
    refine le_of_eq_of_le ?_ hdiv
    have hpow2 : (2 : ℝ) ^ (α + 1) / (2 : ℝ) ^ (β + 1) = 1 / (2 : ℝ) ^ (β - α) := by
      rw [← Real.rpow_sub zero_lt_two, one_div, ← Real.rpow_neg zero_le_two]; congr 1; ring
    rw [← hpow2]
    field_simp [hG_a.ne', hG_diff.ne', hG_lam.ne', (Real.Gamma_pos_of_pos hlam'_pos).ne',
      (Real.rpow_pos_of_pos zero_lt_two (β + 1)).ne',
      (Real.rpow_pos_of_pos zero_lt_two (α + 1)).ne']
  let F : ℝ → ℝ := fun lam ↦ K * ((1 / (2 : ℝ) ^ (β - α)) *
    (Real.Gamma (β + 2) / Real.Gamma (α + 2)) *
      (Real.Gamma lam / Real.Gamma ((β - α) / 2 + lam)) ^ 2)
  have hcont_G1 : ContinuousAt Real.Gamma (α / 2 + 1) :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hcont_G2 : ContinuousAt (fun lam : ℝ ↦ Real.Gamma ((β - α) / 2 + lam)) (α / 2 + 1) :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt
  have hcont_F : ContinuousAt F (α / 2 + 1) := continuousAt_const.mul (continuousAt_const.mul
    ((hcont_G1.div hcont_G2 (Real.Gamma_pos_of_pos (by linarith)).ne').pow 2))
  have hev_F : ∀ᶠ lam in 𝓝[>] (α / 2 + 1), F lam ≤ Complex.bergmanMultiplierNorm α β g ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : α / 2 + 1 < α / 2 + 3 / 2)] with lam hlam
    exact hstep lam hlam
  have hfinal := le_of_tendsto (hcont_F.tendsto.mono_left nhdsWithin_le_nhds) hev_F
  rw [show F (α / 2 + 1) = K * Complex.bergmanModelMultiplierExponent α β by
    dsimp only [F]; rw [Complex.bergmanModelMultiplierExponent_def,
      show 1 + α / 2 = α / 2 + 1 by ring, show (β - α) / 2 + (α / 2 + 1) = 1 + β / 2 by ring]]
    at hfinal
  exact hfinal

/-- **Repaired Lemma `\ref{rec-2}` (squared form)**: for `-1 < α < β`, the squared multiplier
norm of
the model function $g_0(z) = (1 - z^2)^{-(\beta - \alpha)/2}$ equals
`Complex.bergmanModelMultiplierExponent α β`:
$$\|g_0\|_{\mathbf{M}_{\alpha,\beta}}^2 =
  \frac{1}{2^{\beta - \alpha}} \frac{\Gamma(\beta + 2)}{\Gamma(\alpha + 2)}
  \left[\frac{\Gamma(1 + \alpha/2)}{\Gamma(1 + \beta/2)}\right]^2.$$ -/
theorem lemma_rec_2_sq {α β : ℝ} (hα : -1 < α) (hαβ : α < β) :
    Complex.bergmanMultiplierNorm α β
        (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) ^ 2 =
      Complex.bergmanModelMultiplierExponent α β := by
  refine le_antisymm (Complex.bergmanMultiplierNorm_one_sub_sq_cpow_sq_le hα hαβ) ?_
  have hg := Complex.isBergmanMultiplier_one_sub_sq_cpow hα hαβ
  have hlb := bergmanMultiplierNorm_sq_ge_of_testModel hα hαβ
    (g := fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) 0 (K := 1) fun lam _ ↦ ?_
  · simpa using hlb
  refine ⟨0, le_rfl, fun r hr ↦ ?_⟩
  have hmul := lintegral_mul_testModel_le hα hαβ hg (lam := lam) hr
  have hlhs_eq : (∫⁻ z, ‖((Real.sqrt r : ℂ) * z) ^ 0 *
        (1 - (r : ℂ) * z ^ 2) ^ (-(((β - α) / 2 + lam : ℝ) : ℂ))‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure β) =
      ∫⁻ z, ‖(1 - ((Real.sqrt r : ℂ) * z) ^ 2) ^ (-((β - α) / 2 : ℂ)) *
        testModelBergman α hα 0 hr.1.le hr.2 lam z‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure β := by
    refine lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun z hz ↦ ?_)
    have hre := one_sub_const_mul_sq_re_pos hr.1.le hr.2 hz
    have hne : 1 - (r : ℂ) * z ^ 2 ≠ 0 :=
      fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact hre.false
    have ha2 : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by norm_cast; exact Real.sq_sqrt hr.1.le
    have hcp := (Complex.cpow_add (-((β - α) / 2 : ℂ)) (-(lam : ℂ)) hne).symm
    rw [show -((β - α) / 2 : ℂ) + -(lam : ℂ) = -(((β - α) / 2 + lam : ℝ) : ℂ) by
      push_cast; ring] at hcp
    simp only [testModelBergman_apply_of_mem _ _ _ _ _ _ hz, mul_pow, ha2, pow_zero, one_mul, hcp]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlhs_eq.symm ▸ hmul)
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)] at hto
  simpa using hto

/-- **Repaired Lemma `\ref{rec-2}` (square-root form)**: for `-1 < α < β`, the
multiplier norm of $g_0(z) = (1 - z^2)^{-(\beta - \alpha)/2}$ equals
`Real.sqrt (Complex.bergmanModelMultiplierExponent α β)`. -/
theorem lemma_rec_2_sqrt {α β : ℝ} (hα : -1 < α) (hαβ : α < β) :
    Complex.bergmanMultiplierNorm α β
        (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) =
      Real.sqrt (Complex.bergmanModelMultiplierExponent α β) := by
  rw [← Real.sqrt_sq (Complex.bergmanMultiplierNorm_nonneg _ _ _), lemma_rec_2_sq hα hαβ]

/-- **Disproof of literal Lemma `\ref{rec-2}`**: omitting the square on the multiplier
norm in `\ref{rec-2}` is false (witnessed at `α = 0, β = 2`, where
`bergmanModelMultiplierExponent 0 2 = 3 / 2 ≠ (3 / 2) ^ 2`). -/
theorem not_lemma_rec_2_literal :
    ¬ (∀ {α β : ℝ}, -1 < α → α < β →
      Complex.bergmanMultiplierNorm α β
          (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) =
        Complex.bergmanModelMultiplierExponent α β) := by
  intro h
  have h02 := h (α := (0 : ℝ)) (β := (2 : ℝ)) (by norm_num) (by norm_num)
  have hsq := lemma_rec_2_sq (α := (0 : ℝ)) (β := (2 : ℝ)) (by norm_num) (by norm_num)
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hE : Complex.bergmanModelMultiplierExponent (0 : ℝ) (2 : ℝ) = 3 / 2 := by
    rw [Complex.bergmanModelMultiplierExponent_def]; norm_num [hG4]
  rw [h02, hE] at hsq; norm_num at hsq

/-! ### Sharp multiplier norm of $S_\kappa^{[p,q]}$ (`\ref{th-m}`) and `\ref{pro-sh}` -/

private lemma lintegral_const_mul_enorm_sq {β : ℝ} (c : ℂ) (f : ℂ → ℂ) :
    ∫⁻ z, ‖c * f z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure β =
      ENNReal.ofReal (‖c‖ ^ 2) *
        ∫⁻ z, ‖f z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure β := by
  have hcongr : (fun z : ℂ ↦ ‖c * f z‖ₑ ^ 2) =
      fun z : ℂ ↦ ENNReal.ofReal (‖c‖ ^ 2) * ‖f z‖ₑ ^ 2 := by
    ext z; rw [enorm_sq_eq_ofReal_norm_sq, enorm_sq_eq_ofReal_norm_sq, norm_mul, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma isBergmanMultiplier_const_mul {α β : ℝ} {g : ℂ → ℂ} (c : ℂ)
    (hg : Complex.IsBergmanMultiplier α β g) :
    Complex.IsBergmanMultiplier α β (fun z ↦ c * g z) := by
  rw [Complex.isBergmanMultiplier_def] at hg ⊢
  obtain ⟨hg_diff, C, hC, hfor⟩ := hg
  refine ⟨hg_diff.const_mul c, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun φ ↦ ?_⟩
  simp_rw [mul_assoc c]; rw [lintegral_const_mul_enorm_sq]
  exact (mul_le_mul_of_nonneg_left (hfor φ) (by positivity)).trans_eq
    (by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring)

private lemma bergmanMultiplierNorm_const_mul_le {α β : ℝ} (c : ℂ) {g : ℂ → ℂ}
    (hg : Complex.IsBergmanMultiplier α β g) :
    Complex.bergmanMultiplierNorm α β (fun z ↦ c * g z) ≤
      ‖c‖ * Complex.bergmanMultiplierNorm α β g := by
  refine Complex.bergmanMultiplierNorm_le_of_forall
    (mul_nonneg (norm_nonneg c) (Complex.bergmanMultiplierNorm_nonneg _ _ _)) fun φ ↦ ?_
  simp_rw [mul_assoc c]; rw [lintegral_const_mul_enorm_sq]
  exact (mul_le_mul_of_nonneg_left (Complex.lintegral_mul_le_bergmanMultiplierNorm hg φ)
    (by positivity)).trans_eq (by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring)

private lemma bergmanMultiplierNorm_const_mul {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β)
    (c : ℂ) {g : ℂ → ℂ} (hg : Complex.IsBergmanMultiplier α β g) :
    Complex.bergmanMultiplierNorm α β (fun z ↦ c * g z) =
      ‖c‖ * Complex.bergmanMultiplierNorm α β g := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, norm_zero]
    exact (Complex.bergmanMultiplierNorm_const hα hαβ 0).trans norm_zero
  refine le_antisymm (bergmanMultiplierNorm_const_mul_le c hg) ?_
  have hmul := bergmanMultiplierNorm_const_mul_le c⁻¹ (isBergmanMultiplier_const_mul c hg)
  have hcongr : Complex.bergmanMultiplierNorm α β (fun z ↦ c⁻¹ * (c * g z)) =
      Complex.bergmanMultiplierNorm α β g :=
    Complex.bergmanMultiplierNorm_congr fun z _ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [hcongr, norm_inv] at hmul
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hmul

/-- For `-1 < α` and `1 ≤ p, q`, the higher-order Schwarzian derivative
`S_κ^{[p, q]}` of the Koebe function is a Bergman multiplier from `A_α^2(Δ)` to
`A_{α + 2p + 2q}^2(Δ)`. -/
theorem isBergmanMultiplier_higherSchwarzian_koebe {α : ℝ} (hα : -1 < α) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Complex.IsBergmanMultiplier α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
      (Complex.higherSchwarzian Complex.koebeFun p q) := by
  let β : ℝ := α + 2 * (p : ℝ) + 2 * (q : ℝ)
  have hαβ : α < β := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    dsimp only [β]; linarith
  have hc_g₀ := isBergmanMultiplier_const_mul (((p + q - 1).factorial : ℕ) : ℂ)
    (Complex.isBergmanMultiplier_one_sub_sq_cpow hα hαβ)
  refine hc_g₀.mono_le
    (Complex.differentiableOn_higherSchwarzian Complex.isSchlicht_koebeFun p q) fun z hz ↦ ?_
  have hexp : -((β - α) / 2 : ℂ) = ((-((p + q : ℕ) : ℝ) : ℝ) : ℂ) := by
    dsimp only [β]; push_cast; ring
  rw [norm_mul, Complex.norm_natCast, hexp, Complex.norm_cpow_real,
    Real.rpow_neg (one_sub_sq_norm_pos hz).le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact koebe_higherSchwarzian_norm_le_all hp hq hz

private lemma norm_one_sub_sq_cpow_sq {w : ℂ} (hw : 0 < ‖w‖) (x : ℝ) :
    ‖w ^ (-(x : ℂ))‖ ^ 2 = ‖w‖ ^ (-(2 * x)) := by
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hw.le]
  congr 1; ring

private lemma koebe_higherSchwarzian_testModel_bound {α : ℝ} (hα : -1 < α) {p q : ℕ}
    (hq : 1 ≤ q) (hpq : q ≤ p) {lam : ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_le : ∀ z ∈ ball (0 : ℂ) 1,
      ‖((p + q - 1).factorial : ℂ) * z ^ (p - q) / (1 - z ^ 2) ^ (p + q)‖ ^ 2 -
        M * ∑ j ∈ Finset.Ico 1 (p + q), ‖1 - z ^ 2‖⁻¹ ^ (2 * (p + q) - j) ≤
        ‖Complex.higherSchwarzian Complex.koebeFun p q z‖ ^ 2)
    {Mj : ℕ → ℝ} (hMj_le : ∀ j ∈ Finset.Ico 1 (p + q), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(((p + q : ℝ) - (j : ℝ) / 2 + lam : ℝ) : ℂ))‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure (α + 2 * (p : ℝ) + 2 * (q : ℝ))).toReal ≤
        Mj j)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((p + q - 1).factorial : ℝ) ^ 2 *
        (∫⁻ z, ‖((Real.sqrt r : ℂ) * z) ^ (p - q) *
            (1 - (r : ℂ) * z ^ 2) ^ (-(((p : ℝ) + (q : ℝ) + lam : ℝ) : ℂ))‖ₑ ^ 2
            ∂Complex.normalizedWeightedDiskAreaMeasure
              (α + 2 * (p : ℝ) + 2 * (q : ℝ))).toReal ≤
      Complex.bergmanMultiplierNorm α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
          (Complex.higherSchwarzian Complex.koebeFun p q) ^ 2 *
          (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ₑ ^ 2
            ∂Complex.normalizedWeightedDiskAreaMeasure α).toReal +
        M * ∑ j ∈ Finset.Ico 1 (p + q), Mj j := by
  let β : ℝ := α + 2 * (p : ℝ) + 2 * (q : ℝ)
  have hαβ : α < β := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (q : ℝ) ≤ p := by exact_mod_cast hpq
    dsimp only [β]; linarith
  have hβ : -1 < β := hα.trans hαβ
  let a : ℂ := (Real.sqrt r : ℂ)
  have ha2 : a ^ 2 = (r : ℂ) := by dsimp only [a]; norm_cast; exact Real.sq_sqrt hr.1.le
  have hmult := isBergmanMultiplier_higherSchwarzian_koebe hα (hq.trans hpq) hq
  let ga : ℂ → ℂ := fun z ↦ Complex.higherSchwarzian Complex.koebeFun p q (a * z)
  have hga := Complex.isBergmanMultiplier_comp_const_mul hα hβ hmult (sqrt_mem_ball hr)
  let φ := testModelBergman α hα 0 hr.1.le hr.2 lam
  have hga_enn := lintegral_mul_testModel_le hα hαβ hmult (lam := lam) hr
  have hga_lt : ∫⁻ z, ‖ga z * φ z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure β ≠ ⊤ :=
    (hga_enn.trans_lt ENNReal.ofReal_lt_top).ne
  have hga_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hga_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)] at hga_toReal
  let s := Finset.Ico 1 (p + q)
  let lamj : ℕ → ℝ := fun j ↦ (p + q : ℝ) - (j : ℝ) / 2 + lam
  have hpt_ae : ∀ᵐ z ∂Complex.normalizedWeightedDiskAreaMeasure β,
      ENNReal.ofReal (((p + q - 1).factorial : ℝ) ^ 2) * ‖(a * z) ^ (p - q) *
          (1 - (r : ℂ) * z ^ 2) ^ (-(((p : ℝ) + (q : ℝ) + lam : ℝ) : ℂ))‖ₑ ^ 2 ≤
        (ball (0 : ℂ) 1).indicator (fun z ↦ ‖ga z * φ z‖ₑ ^ 2) z +
          ENNReal.ofReal M * ∑ j ∈ s, (ball (0 : ℂ) 1).indicator (fun z ↦
            ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lamj j : ℂ))‖ₑ ^ 2) z := by
    refine (ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun z hz ↦ ?_
    have haz : a * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg r)]
      have hsr : Real.sqrt r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr.2)
      nlinarith [mem_ball_zero_iff.mp hz, Real.sqrt_nonneg r, norm_nonneg z]
    have hre := one_sub_const_mul_sq_re_pos hr.1.le hr.2 hz
    have hw_pos : 0 < ‖1 - (r : ℂ) * z ^ 2‖ :=
      norm_pos_iff.mpr fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact hre.false
    have hbound := hM_le (a * z) haz
    rw [show 1 - (a * z) ^ 2 = 1 - (r : ℂ) * z ^ 2 by rw [mul_pow, ha2]] at hbound
    have hrearr : ‖((p + q - 1).factorial : ℂ) * (a * z) ^ (p - q) /
          (1 - (r : ℂ) * z ^ 2) ^ (p + q)‖ ^ 2 ≤
        ‖ga z‖ ^ 2 + M * ∑ j ∈ s, ‖1 - (r : ℂ) * z ^ 2‖⁻¹ ^ (2 * (p + q) - j) := by
      dsimp only [ga]; linarith
    have hmul_phi := mul_le_mul_of_nonneg_right hrearr
      (sq_nonneg ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖)
    have hL_real :
        ‖((p + q - 1).factorial : ℂ) * (a * z) ^ (p - q) /
            (1 - (r : ℂ) * z ^ 2) ^ (p + q)‖ ^ 2 *
          ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ ^ 2 =
        ((p + q - 1).factorial : ℝ) ^ 2 * ‖(a * z) ^ (p - q) *
            (1 - (r : ℂ) * z ^ 2) ^ (-(((p : ℝ) + (q : ℝ) + lam : ℝ) : ℂ))‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul, ← Complex.norm_natCast ((p + q - 1).factorial),
        ← mul_pow, ← norm_mul]
      congr 1
      have hne : 1 - (r : ℂ) * z ^ 2 ≠ 0 :=
        fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact hre.false
      have hcp : (1 - (r : ℂ) * z ^ 2) ^ (-(((p : ℝ) + (q : ℝ) + lam : ℝ) : ℂ)) =
          ((1 - (r : ℂ) * z ^ 2) ^ (p + q))⁻¹ * (1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ)) := by
        rw [show -(((p : ℝ) + (q : ℝ) + lam : ℝ) : ℂ) = (-((p + q : ℕ) : ℂ)) + -(lam : ℂ) by
          push_cast; ring, Complex.cpow_add _ _ hne, Complex.cpow_neg, Complex.cpow_natCast]
      rw [hcp, div_eq_mul_inv]
      ring
    have hR1_real : ‖ga z‖ ^ 2 * ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ ^ 2 =
        ‖ga z * φ z‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul]; simp [φ, testModelBergman_apply_of_mem _ _ _ _ _ _ hz]
    have hR2_sum : (∑ j ∈ s, ‖1 - (r : ℂ) * z ^ 2‖⁻¹ ^ (2 * (p + q) - j) *
          ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lam : ℂ))‖ ^ 2) =
        ∑ j ∈ s, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lamj j : ℂ))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j ≤ 2 * (p + q) := by have := (Finset.mem_Ico.mp hj).2; omega
      rw [← Real.rpow_natCast _ (2 * (p + q) - j), Real.inv_rpow hw_pos.le,
        ← Real.rpow_neg hw_pos.le, norm_one_sub_sq_cpow_sq hw_pos lam, ← Real.rpow_add hw_pos,
        norm_one_sub_sq_cpow_sq hw_pos (lamj j)]
      congr 1; dsimp only [lamj]
      rw [Nat.cast_sub hj_lt, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]; ring
    rw [hL_real, add_mul, hR1_real, mul_assoc M, Finset.sum_mul, hR2_sum] at hmul_phi
    have henn := ENNReal.ofReal_le_ofReal hmul_phi
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add (sq_nonneg _)
      (mul_nonneg hM_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      ENNReal.ofReal_mul hM_nn, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _] at henn
    simp_rw [← enorm_sq_eq_ofReal_norm_sq, indicator_of_mem hz] at henn ⊢
    exact henn
  have hmono := lintegral_mono_ae hpt_ae
  have hmeas1 : Measurable ((ball (0 : ℂ) 1).indicator (fun z ↦ ‖ga z * φ z‖ₑ ^ 2)) :=
    measurable_ball_indicator_enorm_sq
      (hga.differentiableOn.continuousOn.mul φ.differentiableOn.continuousOn)
  have hmeas2 : ∀ j : ℕ, Measurable ((ball (0 : ℂ) 1).indicator (fun z ↦
      ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lamj j : ℂ))‖ₑ ^ 2)) := fun j ↦ by
    have hd := differentiableOn_pow_mul_one_sub_sq_cpow 0 hr.1.le hr.2 (lamj j)
    simp only [pow_zero, one_mul] at hd; exact measurable_ball_indicator_enorm_sq hd.continuousOn
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    MeasureTheory.lintegral_finsetSum s fun j _ ↦ hmeas2 j] at hmono
  simp_rw [lintegral_ball_indicator_eq] at hmono
  have hR_lt : ∀ j ∈ s, ∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(lamj j : ℂ))‖ₑ ^ 2
      ∂Complex.normalizedWeightedDiskAreaMeasure β ≠ ⊤ := fun j _ ↦ by
    have h := lintegral_pow_mul_one_sub_sq_cpow_lt_top hβ 0 hr.1.le hr.2 (lamj j)
    simp only [pow_zero, one_mul] at h; exact h.ne
  have hrhs_ne_top := ENNReal.add_ne_top.mpr ⟨hga_lt,
    ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M)) (ENNReal.sum_ne_top.mpr hR_lt)⟩
  have hto := ENNReal.toReal_mono hrhs_ne_top hmono
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_add hga_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr hR_lt)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn, ENNReal.toReal_sum hR_lt] at hto
  exact hto.trans (add_le_add hga_toReal
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ hMj_le j hj r hr) hM_nn))

private theorem theorem_th_m_sq_of_le {α : ℝ} (hα : -1 < α) {p q : ℕ}
    (hq : 1 ≤ q) (hpq : q ≤ p) :
    Complex.bergmanMultiplierNorm α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
        (Complex.higherSchwarzian Complex.koebeFun p q) ^ 2 =
      NConst α p q := by
  let β : ℝ := α + 2 * (p : ℝ) + 2 * (q : ℝ)
  have hαβ : α < β := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (q : ℝ) ≤ p := by exact_mod_cast hpq
    dsimp only [β]; linarith
  have hβ : -1 < β := hα.trans hαβ
  have hg₀ := Complex.isBergmanMultiplier_one_sub_sq_cpow hα hαβ
  have hupper : Complex.bergmanMultiplierNorm α β
      (Complex.higherSchwarzian Complex.koebeFun p q) ^ 2 ≤ NConst α p q := by
    have hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.higherSchwarzian Complex.koebeFun p q z‖ ≤
        ‖(((p + q - 1).factorial : ℕ) : ℂ) * (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))‖ := fun z hz ↦ by
      have hexp : -((β - α) / 2 : ℂ) = ((-((p + q : ℕ) : ℝ) : ℝ) : ℂ) := by
        dsimp only [β]; push_cast; ring
      rw [norm_mul, Complex.norm_natCast, hexp, Complex.norm_cpow_real,
        Real.rpow_neg (one_sub_sq_norm_pos hz).le, Real.rpow_natCast, ← div_eq_mul_inv]
      exact koebe_higherSchwarzian_norm_le hq hpq hz
    have hle := Complex.bergmanMultiplierNorm_le_of_norm_le
      (isBergmanMultiplier_const_mul (((p + q - 1).factorial : ℕ) : ℂ) hg₀) hdom
    rw [bergmanMultiplierNorm_const_mul hα hαβ.le _ hg₀, Complex.norm_natCast] at hle
    have hsq := (pow_le_pow_left₀ (Complex.bergmanMultiplierNorm_nonneg _ _ _) hle 2).trans_eq
      (mul_pow ((p + q - 1).factorial : ℝ) _ 2)
    refine hsq.trans ?_; rw [NConst_eq_factorial_mul_bergmanModelMultiplierExponent]
    exact mul_le_mul_of_nonneg_left
      (Complex.bergmanMultiplierNorm_one_sub_sq_cpow_sq_le hα hαβ) (sq_nonneg _)
  have hlower : NConst α p q ≤
      Complex.bergmanMultiplierNorm α β (Complex.higherSchwarzian Complex.koebeFun p q) ^ 2 := by
    rw [NConst_eq_factorial_mul_bergmanModelMultiplierExponent]
    refine bergmanMultiplierNorm_sq_ge_of_testModel hα hαβ (p - q) fun lam hlam ↦ ?_
    obtain ⟨M, hM_nn, hM_le⟩ := koebe_higherSchwarzian_norm_sq_lower hq hpq
    let s := Finset.Ico 1 (p + q)
    have hlamj_pos : ∀ j ∈ s, 0 < (p + q : ℝ) - (j : ℝ) / 2 + lam := fun j hj ↦ by
      have : (j : ℝ) < (p + q : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
      linarith [hlam.1]
    have hlamj_dom : ∀ j ∈ s, 2 * ((p + q : ℝ) - (j : ℝ) / 2 + lam) < β + 2 := fun j hj ↦ by
      have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      dsimp only [β]; linarith [hlam.2]
    let Mj : ℕ → ℝ := fun j ↦
      if hj : j ∈ s then (lemma_l_2_bdd hβ (hlamj_pos j hj) (hlamj_dom j hj)).choose else 0
    have hMj_spec : ∀ j ∈ s, 0 < Mj j ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (∫⁻ z, ‖(1 - (r : ℂ) * z ^ 2) ^ (-(((p + q : ℝ) - (j : ℝ) / 2 + lam : ℝ) : ℂ))‖ₑ ^ 2
          ∂Complex.normalizedWeightedDiskAreaMeasure β).toReal ≤ Mj j := fun j hj ↦ by
      dsimp only [Mj]; split_ifs
      exact (lemma_l_2_bdd hβ (hlamj_pos j hj) (hlamj_dom j hj)).choose_spec
    refine ⟨M * ∑ j ∈ s, Mj j,
      mul_nonneg hM_nn (Finset.sum_nonneg fun j hj ↦ (hMj_spec j hj).1.le), fun r hr ↦ ?_⟩
    rw [show ((β - α) / 2 + lam : ℝ) = (p : ℝ) + (q : ℝ) + lam by dsimp only [β]; ring]
    exact koebe_higherSchwarzian_testModel_bound hα hq hpq hM_nn hM_le
      (fun j hj ↦ (hMj_spec j hj).2) hr
  exact le_antisymm hupper hlower

/-- **Theorem `\ref{th-m}` (squared form)**: for `-1 < α` and `1 ≤ p, q`,
$$\|S_\kappa^{[p,q]}\|_{\mathbf{M}_{\alpha,\alpha+2p+2q}}^2 = \mathcal{N}_{\alpha,p,q}.$$ -/
theorem theorem_th_m_sq {α : ℝ} (hα : -1 < α) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Complex.bergmanMultiplierNorm α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
        (Complex.higherSchwarzian Complex.koebeFun p q) ^ 2 =
      NConst α p q := by
  by_cases hpq : q ≤ p
  · exact theorem_th_m_sq_of_le hα hq hpq
  · have hcongr : Complex.bergmanMultiplierNorm α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
          (Complex.higherSchwarzian Complex.koebeFun p q) =
        Complex.bergmanMultiplierNorm α (α + 2 * (q : ℝ) + 2 * (p : ℝ))
          (Complex.higherSchwarzian Complex.koebeFun q p) := by
      rw [show α + 2 * (p : ℝ) + 2 * (q : ℝ) = α + 2 * (q : ℝ) + 2 * (p : ℝ) by ring]
      exact Complex.bergmanMultiplierNorm_congr fun z hz ↦
        higherSchwarzian_comm Complex.isSchlicht_koebeFun p q hz
    rw [hcongr, NConst_comm α p q]
    exact theorem_th_m_sq_of_le hα hp (by omega)

/-- **Theorem `\ref{th-m}`**: for `-1 < α` and `1 ≤ p, q`,
$$\|S_\kappa^{[p,q]}\|_{\mathbf{M}_{\alpha,\alpha+2p+2q}} = \sqrt{\mathcal{N}_{\alpha,p,q}}.$$ -/
theorem theorem_th_m {α : ℝ} (hα : -1 < α) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Complex.bergmanMultiplierNorm α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
        (Complex.higherSchwarzian Complex.koebeFun p q) =
      Real.sqrt (NConst α p q) := by
  rw [← Real.sqrt_sq (Complex.bergmanMultiplierNorm_nonneg _ _ _), theorem_th_m_sq hα hp hq]

/-- **Repaired Proposition `\ref{pro-sh}` (squared form, Shimorin)**: for `-1 < α`,
$$\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}}^2 =
  36 \frac{(\alpha + 3)(\alpha + 5)}{(\alpha + 2)(\alpha + 4)}.$$ -/
theorem prop_pro_sh_sq {α : ℝ} (hα : -1 < α) :
    Complex.bergmanMultiplierNorm α (α + 4) (TauCeti.schwarzian Complex.koebeFun) ^ 2 =
      36 * ((α + 3) * (α + 5)) / ((α + 2) * (α + 4)) := by
  have h11 : Complex.IsBergmanMultiplier α (α + 4)
      (Complex.higherSchwarzian Complex.koebeFun 1 1) := by
    have h := isBergmanMultiplier_higherSchwarzian_koebe hα (p := 1) (q := 1) le_rfl le_rfl
    rwa [show α + 2 * ((1 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) = α + 4 by push_cast; ring] at h
  have hcongr : Complex.bergmanMultiplierNorm α (α + 4) (TauCeti.schwarzian Complex.koebeFun) =
      Complex.bergmanMultiplierNorm α (α + 4)
        (fun z ↦ (6 : ℂ) * Complex.higherSchwarzian Complex.koebeFun 1 1 z) :=
    Complex.bergmanMultiplierNorm_congr fun z hz ↦ by
      rw [higherSchwarzian_one_one Complex.isSchlicht_koebeFun hz]; ring
  rw [hcongr, bergmanMultiplierNorm_const_mul hα (by linarith) (6 : ℂ) h11,
    show ‖(6 : ℂ)‖ = 6 by norm_num, mul_pow]
  have hth := theorem_th_m_sq hα (p := 1) (q := 1) le_rfl le_rfl
  rw [show α + 2 * ((1 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) = α + 4 by push_cast; ring] at hth
  rw [hth, NConst_one_one hα]; ring

/-- **Repaired Proposition `\ref{pro-sh}` (square-root form, Shimorin)**: for `-1 < α`,
$$\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}} =
  \sqrt{36 \frac{(\alpha + 3)(\alpha + 5)}{(\alpha + 2)(\alpha + 4)}}.$$ -/
theorem prop_pro_sh_sqrt {α : ℝ} (hα : -1 < α) :
    Complex.bergmanMultiplierNorm α (α + 4) (TauCeti.schwarzian Complex.koebeFun) =
      Real.sqrt (36 * ((α + 3) * (α + 5)) / ((α + 2) * (α + 4))) := by
  rw [← Real.sqrt_sq (Complex.bergmanMultiplierNorm_nonneg _ _ _), prop_pro_sh_sq hα]

/-- **Disproof of literal Proposition `\ref{pro-sh}`**: omitting the square on
$\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}}$ is false (witnessed at `α = 0`, where
`36 * 3 * 5 / (2 * 4) = 135 / 2 ≠ (135 / 2) ^ 2`). -/
theorem not_prop_pro_sh_literal :
    ¬ (∀ {α : ℝ}, -1 < α →
      Complex.bergmanMultiplierNorm α (α + 4) (TauCeti.schwarzian Complex.koebeFun) =
        36 * (α + 3) * (α + 5) / ((α + 2) * (α + 4))) := by
  intro h
  have h0 := h (α := (0 : ℝ)) (by norm_num)
  have hsq := prop_pro_sh_sq (α := (0 : ℝ)) (by norm_num)
  rw [h0] at hsq; norm_num at hsq

end Papers.arxiv_2604_20326
