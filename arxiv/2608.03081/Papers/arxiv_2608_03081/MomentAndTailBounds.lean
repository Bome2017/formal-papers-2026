module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Keslin,
   "A Proof of the Convergence a Lipschitz Upper Confidence Bound",
   arXiv:2608.03081 (V2.tex), https://arxiv.org/abs/2608.03081.
   Original paper copyright (c) 2026 Gregory Keslin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2608_03081.ReplicationStatistics

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.HalfStudentT.Moments
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Moments.Variance

/-!
# Moment Bounds, Folded-Normal Gap, and Concentration for Gaussian Replications

Inverse-chi moment bounds, exact and uniform $L^1$/$L^2$ bounds for `singleTermDiscrepancy`,
truncated discrepancy lower-bound moments, Leone--Nelson--Nottingham folded-normal expectation gap
bounds, and Chebyshev tail bounds from Gregory Keslin, *"A Proof of the Convergence a Lipschitz
Upper Confidence Bound"* (`arXiv:2608.03081`, `V2.tex`).

## Main declarations

- **Inverse-chi & discrepancy moment bounds**:
  `Papers.arxiv_2608_03081.integral_inv_sq_repSampleStd_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.integral_inv_sq_repSampleStd_le_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.integral_sqrt_sub_one_div_repSampleStd_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.one_le_integral_sigma_div_repSampleStd`,
  `Papers.arxiv_2608_03081.one_div_le_integral_sqrt_sub_one_div_repSampleStd`,
  `Papers.arxiv_2608_03081.one_div_le_integral_sqrt_div_repSampleStd`,
  `Papers.arxiv_2608_03081.integral_sq_singleTermDiscrepancy_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.integral_sq_singleTermDiscrepancy_true_le_three`,
  `Papers.arxiv_2608_03081.integral_singleTermDiscrepancy_true_le_two`,
  `Papers.arxiv_2608_03081.integral_trunc_singleTermDiscrepancy_ge`,
  `Papers.arxiv_2608_03081.integral_sq_trunc_singleTermDiscrepancy_le`.
- **Folded-normal expectation gap**:
  `Papers.arxiv_2608_03081.integral_abs_repSampleMean_sub_add_gaussianRepMeasure`,
  `Papers.arxiv_2608_03081.stdGaussianAbsGap`,
  `Papers.arxiv_2608_03081.integral_singleTermDiscrepancy_true_le`,
  `Papers.arxiv_2608_03081.stdGaussianAbsGap_add_integral_singleTermDiscrepancy_le`.
- **Chebyshev concentration bounds**:
  `Papers.arxiv_2608_03081.measureReal_abs_repSampleMean_sub_ge_le`,
  `Papers.arxiv_2608_03081.measureReal_two_mul_lt_repSampleStd_le`.
- **Concrete witnesses**:
  `Papers.arxiv_2608_03081.repSampleStats_fin_two_witness`,
  `Papers.arxiv_2608_03081.hasLaw_singleTermDiscrepancy_four_zero_one_witness`.

## Source correspondence

Corresponds to `V2.tex`:
- Lines 156, 220--266: inverse-chi moments, folded-normal
  expectation identity, `stdGaussianAbsGap`, and conditional expectation gap bounds.
- Lines 284--287: truncated lower-bound expectation and
  $L^2$ upper bound for large deviations from $\mu$.
- Lines 318--337: Chebyshev deviation bounds for `repSampleMean` and
  `repSampleStd`.

## Formalization Notes

In `V2.tex` lines 224 and 238--240, the reciprocal standard deviation scaling is written with
numerator $n - 1$ rather than $\sqrt{n(n - 1)}$ (since $\sqrt{n} / \hat{\sigma}_i =
\sqrt{n(n - 1)} / (\sigma_i \chi_{n - 1})$ while $\sqrt{n - 1} / \hat{\sigma}_i =
(n - 1) / (\sigma_i \chi_{n - 1})$). Because $\sqrt{n} \ge \sqrt{n - 1} \ge 1$ for $n > 1$, the
stated lower bound holds both for $\sqrt{n - 1} / \hat{\sigma}$ and for $\sqrt{n} / \hat{\sigma}$
(and in fact for $\sigma / \hat{\sigma}$ as well).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_03081

section MomentsAndBounds

variable {X : Type*} {μ σ : X → ℝ} {x : X}

private lemma hasLaw_inv_chiSq_repSampleVar_inverseGamma {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x) :
    HasLaw (fun y ↦ (((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2)⁻¹)
      (inverseGammaMeasure (((m : ℝ) - 1) / 2) (1 / 2)) (gaussianRepMeasure μ σ x) := by
  have hm1 : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  have hV := hasLaw_chiSq_repSampleVar_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ
  have hinv : HasLaw Inv.inv (inverseGammaMeasure (((m : ℝ) - 1) / 2) (1 / 2))
      (chiSquaredMeasure ((m : ℝ) - 1)) := by
    refine ⟨measurable_inv.aemeasurable, ?_⟩
    rw [chiSquaredMeasure_eq_gammaMeasure hm1,
      inverseGammaMeasure_of_pos (half_pos hm1) one_half_pos]
  exact hinv.fun_comp hV

private lemma inv_sq_repSampleStd_eq {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x) (y : ℕ → ℝ) :
    (repSampleStd m y)⁻¹ ^ 2 =
      ((m : ℝ) - 1) / σ x ^ 2 * (((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2)⁻¹ := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  rw [inv_pow, sq_repSampleStd hm]
  field_simp [hm1, hσ.ne']

/-- Integrability of `(repSampleStd m y)⁻¹ ^ 2` under `gaussianRepMeasure μ σ x` for `3 < m` and
`0 < σ x`. -/
theorem integrable_inv_sq_repSampleStd_gaussianRepMeasure {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x) :
    Integrable (fun y ↦ (repSampleStd m y)⁻¹ ^ 2) (gaussianRepMeasure μ σ x) := by
  have hm1 : 1 < m := lt_trans (by decide : 1 < 3) hm
  have hm3 : (3 : ℝ) < m := by exact_mod_cast hm
  have hint_ig : Integrable id (inverseGammaMeasure (((m : ℝ) - 1) / 2) (1 / 2)) :=
    (integrable_id_inverseGammaMeasure_iff (by linarith) one_half_pos).2 (by linarith)
  have hint_V := (hasLaw_inv_chiSq_repSampleVar_inverseGamma (μ := μ) (σ := σ) (x := x) hm1
    hσ).integrable hint_ig
  exact (hint_V.const_mul (((m : ℝ) - 1) / σ x ^ 2)).congr
    (.of_forall fun y ↦ (inv_sq_repSampleStd_eq hm1 hσ y).symm)

/-- Exact second inverse moment of `repSampleStd m` under `gaussianRepMeasure μ σ x` for `3 < m`
and `0 < σ x`. -/
theorem integral_inv_sq_repSampleStd_gaussianRepMeasure {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x) :
    ∫ y, (repSampleStd m y)⁻¹ ^ 2 ∂gaussianRepMeasure μ σ x =
      ((m : ℝ) - 1) / (σ x ^ 2 * ((m : ℝ) - 3)) := by
  have hm1 : 1 < m := lt_trans (by decide : 1 < 3) hm
  have hm3 : (3 : ℝ) < m := by exact_mod_cast hm
  have hlaw := hasLaw_inv_chiSq_repSampleVar_inverseGamma (μ := μ) (σ := σ) (x := x) hm1 hσ
  have heq : (fun y ↦ (repSampleStd m y)⁻¹ ^ 2) =
      fun y ↦ ((m : ℝ) - 1) / σ x ^ 2 * (((m : ℝ) - 1) * repSampleVar m y / σ x ^ 2)⁻¹ :=
    funext (inv_sq_repSampleStd_eq hm1 hσ)
  rw [heq, integral_const_mul, hlaw.integral_eq,
    integral_id_inverseGammaMeasure one_half_pos (by linarith)]
  have hsub : ((m : ℝ) - 1) / 2 - 1 = ((m : ℝ) - 3) / 2 := by ring
  rw [hsub]
  field_simp [hσ.ne', show (m : ℝ) - 3 ≠ 0 by linarith]

/-- Uniform upper bound `3 / σ(x)²` on `𝔼[(repSampleStd m)⁻¹ ^ 2]` for `3 < m` and `0 < σ x`. -/
theorem integral_inv_sq_repSampleStd_le_gaussianRepMeasure {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x) :
    ∫ y, (repSampleStd m y)⁻¹ ^ 2 ∂gaussianRepMeasure μ σ x ≤ 3 / σ x ^ 2 := by
  rw [integral_inv_sq_repSampleStd_gaussianRepMeasure hm hσ]
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < σ x ^ 2 * ((m : ℝ) - 3) := mul_pos (sq_pos_of_pos hσ) (by linarith)
  rw [div_le_div_iff₀ hden (sq_pos_of_pos hσ)]
  nlinarith [sq_pos_of_pos hσ]

/-- Integrability of `(repSampleStd m y)⁻¹` under `gaussianRepMeasure μ σ x` for `2 < m` and
`0 < σ x`. -/
theorem integrable_inv_repSampleStd_gaussianRepMeasure {m : ℕ} (hm : 2 < m) (hσ : 0 < σ x) :
    Integrable (fun y ↦ (repSampleStd m y)⁻¹) (gaussianRepMeasure μ σ x) := by
  have hm1 : 1 < m := lt_trans one_lt_two hm
  have hm2 : (2 : ℝ) < m := by exact_mod_cast hm
  have hν : 0 < (m : ℝ) - 1 := by linarith
  have hchi := hasLaw_chi_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm1 hσ
  have hint_u : Integrable (fun u : ℝ ↦ u ^ (-1 : ℝ)) (chiMeasure ((m : ℝ) - 1) 1) :=
    (integrable_rpow_chiMeasure_iff hν one_pos (-1)).2 (by linarith)
  have hint_comp := hchi.integrable_fun_comp hint_u
  have heq : (fun y ↦ (repSampleStd m y)⁻¹) =
      fun y ↦ (√((m : ℝ) - 1) / σ x) *
        (√((m : ℝ) - 1) * repSampleStd m y / σ x) ^ (-1 : ℝ) := by
    funext y
    rw [Real.rpow_neg_one]
    have h1 : √((m : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 hν).ne'
    field_simp [h1, hσ.ne']
  rw [heq]
  exact hint_comp.const_mul _

/-- Exact Gamma-ratio formula for `𝔼[√(m - 1) / repSampleStd m]` under
`gaussianRepMeasure μ σ x` for `2 < m` and `0 < σ x` (`V2.tex` line 238). -/
theorem integral_sqrt_sub_one_div_repSampleStd_gaussianRepMeasure {m : ℕ} (hm : 2 < m)
    (hσ : 0 < σ x) :
    ∫ y, √((m : ℝ) - 1) / repSampleStd m y ∂gaussianRepMeasure μ σ x =
      ((m : ℝ) - 1) / (σ x * √2) *
        (Real.Gamma ((m : ℝ) / 2 - 1) / Real.Gamma ((m : ℝ) / 2 - 1 / 2)) := by
  have hm1 : 1 < m := lt_trans one_lt_two hm
  have hm2 : (2 : ℝ) < m := by exact_mod_cast hm
  have hν : 0 < (m : ℝ) - 1 := by linarith
  have hchi := hasLaw_chi_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm1 hσ
  have heq : (fun y ↦ √((m : ℝ) - 1) / repSampleStd m y) =
      fun y ↦ (((m : ℝ) - 1) / σ x) *
        (√((m : ℝ) - 1) * repSampleStd m y / σ x) ^ (-1 : ℝ) := by
    funext y
    rw [Real.rpow_neg_one]
    have hsqrt_ne : √((m : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 hν).ne'
    by_cases hy : repSampleStd m y = 0
    · rw [hy]; simp
    · field_simp [hsqrt_ne, hσ.ne', hy]
      exact Real.sq_sqrt hν.le
  rw [heq, integral_const_mul, ← Function.comp_def (f := fun u : ℝ ↦ u ^ (-1 : ℝ)),
    hchi.integral_comp (by fun_prop),
    integral_rpow_chiMeasure hν one_pos (by linarith : -((m : ℝ) - 1) < -1)]
  have h1 : (1 : ℝ) ^ (-1 : ℝ) = 1 := Real.one_rpow _
  have h2 : (2 : ℝ) ^ ((-1 : ℝ) / 2) = (√2)⁻¹ := by
    rw [neg_div, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have ha1 : ((m : ℝ) - 1 + (-1)) / 2 = (m : ℝ) / 2 - 1 := by ring
  have ha2 : ((m : ℝ) - 1) / 2 = (m : ℝ) / 2 - 1 / 2 := by ring
  rw [h1, h2, ha1, ha2]
  ring

/-- `1 ≤ ∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x` for `2 < m` and `0 < σ x`. -/
theorem one_le_integral_sigma_div_repSampleStd {m : ℕ} (hm : 2 < m) (hσ : 0 < σ x) :
    1 ≤ ∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x := by
  have hm1 : 1 < m := lt_trans one_lt_two hm
  have hm2 : (2 : ℝ) < m := by exact_mod_cast hm
  set ν : ℝ := (m : ℝ) - 1
  have hν : 1 < ν := by dsimp [ν]; linarith
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hsqrtν : 0 < √ν := Real.sqrt_pos.2 hν0
  have hpos_u : ∀ᵐ u ∂chiMeasure ν 1, 0 < u := ae_pos_chiMeasure hν0
  have hnonneg : 0 ≤ ∫ u, (u - 2 * √ν + ν * u ^ (-1 : ℝ)) ∂chiMeasure ν 1 := by
    refine integral_nonneg_of_ae (hpos_u.mono fun u hu ↦ ?_)
    have hsq : 0 ≤ (u - √ν) ^ 2 / u := div_nonneg (sq_nonneg _) hu.le
    have hid : (u - √ν) ^ 2 / u = u - 2 * √ν + ν * u ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, sub_sq, Real.sq_sqrt hν0.le]
      field_simp [hu.ne']
    change 0 ≤ u - 2 * √ν + ν * u ^ (-1 : ℝ)
    rw [← hid]
    exact hsq
  have hi1 : Integrable (fun u : ℝ ↦ u) (chiMeasure ν 1) := by
    simpa only [pow_one] using integrable_pow_chiMeasure ν 1 1
  have hi_inv : Integrable (fun u : ℝ ↦ u ^ (-1 : ℝ)) (chiMeasure ν 1) :=
    (integrable_rpow_chiMeasure_iff hν0 one_pos (-1)).2 (by linarith)
  have _ : IsProbabilityMeasure (chiMeasure ν 1) :=
    isProbabilityMeasure_chiMeasure hν0.le one_pos
  have hi2 : Integrable (fun u : ℝ ↦ u - 2 * √ν) (chiMeasure ν 1) :=
    hi1.sub (integrable_const _)
  simp_rw [integral_add hi2 (hi_inv.const_mul ν), integral_sub hi1 (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, one_mul] at hnonneg
  have hle : ∫ u, u ∂chiMeasure ν 1 ≤ √ν := by
    simpa only [one_mul] using integral_id_chiMeasure_le (k := ν) zero_le_one
  have hchi_ge : 1 ≤ ∫ u, √ν * u ^ (-1 : ℝ) ∂chiMeasure ν 1 := by
    rw [integral_const_mul]
    have hmul : √ν ≤ ν * ∫ u, u ^ (-1 : ℝ) ∂chiMeasure ν 1 := by linarith
    have hmul' : √ν ≤ √ν * (√ν * ∫ u, u ^ (-1 : ℝ) ∂chiMeasure ν 1) := by
      calc √ν ≤ ν * ∫ u, u ^ (-1 : ℝ) ∂chiMeasure ν 1 := hmul
        _ = √ν * (√ν * ∫ u, u ^ (-1 : ℝ) ∂chiMeasure ν 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt hν0.le]
    have h1 : √ν * 1 ≤ √ν * (√ν * ∫ u, u ^ (-1 : ℝ) ∂chiMeasure ν 1) := by rwa [mul_one]
    exact le_of_mul_le_mul_left h1 hsqrtν
  have hchi := hasLaw_chi_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm1 hσ
  have heq : (fun y ↦ σ x / repSampleStd m y) =
      fun y ↦ √ν * (√ν * repSampleStd m y / σ x) ^ (-1 : ℝ) := by
    funext y
    rw [Real.rpow_neg_one]
    have hsqrt_ne : √ν ≠ 0 := hsqrtν.ne'
    have heq' : √ν * (√ν * repSampleStd m y / σ x)⁻¹ = σ x / repSampleStd m y := by
      by_cases hy : repSampleStd m y = 0
      · rw [hy]; simp
      · field_simp [hsqrt_ne, hσ.ne', hy]
    exact heq'.symm
  rw [heq, ← Function.comp_def (f := fun u : ℝ ↦ √ν * u ^ (-1 : ℝ)),
    hchi.integral_comp (by fun_prop)]
  exact hchi_ge

/-- `1 / σ x ≤ ∫ y, (repSampleStd m y)⁻¹ ∂gaussianRepMeasure μ σ x` for `2 < m` and `0 < σ x`. -/
theorem one_div_le_integral_inv_repSampleStd {m : ℕ} (hm : 2 < m) (hσ : 0 < σ x) :
    1 / σ x ≤ ∫ y, (repSampleStd m y)⁻¹ ∂gaussianRepMeasure μ σ x := by
  have h1 := one_le_integral_sigma_div_repSampleStd (μ := μ) (σ := σ) (x := x) hm hσ
  have heq : (fun y ↦ σ x / repSampleStd m y) = fun y ↦ σ x * (repSampleStd m y)⁻¹ := by
    funext y
    exact div_eq_mul_inv _ _
  rw [heq, integral_const_mul] at h1
  rwa [div_le_iff₀' hσ]

private lemma integrable_const_div_repSampleStd {m : ℕ} (hm : 2 < m) (hσ : 0 < σ x) (c : ℝ) :
    Integrable (fun y ↦ c / repSampleStd m y) (gaussianRepMeasure μ σ x) :=
  ((integrable_inv_repSampleStd_gaussianRepMeasure hm hσ).const_mul c).congr
    (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

/-- `1 / σ x ≤ ∫ y, √((m : ℝ) - 1) / repSampleStd m y ∂gaussianRepMeasure μ σ x` for `2 < m`
and `0 < σ x`. -/
theorem one_div_le_integral_sqrt_sub_one_div_repSampleStd {m : ℕ} (hm : 2 < m) (hσ : 0 < σ x) :
    1 / σ x ≤ ∫ y, √((m : ℝ) - 1) / repSampleStd m y ∂gaussianRepMeasure μ σ x := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt1 : 1 ≤ √((m : ℝ) - 1) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √((m : ℝ) - 1) := Real.sqrt_le_sqrt (by linarith)
  refine (one_div_le_integral_inv_repSampleStd hm hσ).trans (integral_mono
    (integrable_inv_repSampleStd_gaussianRepMeasure hm hσ)
    (integrable_const_div_repSampleStd hm hσ _) fun y ↦ ?_)
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.2 (repSampleStd_nonneg m y)) hsqrt1

/-- `1 / σ x ≤ ∫ y, √(m : ℝ) / repSampleStd m y ∂gaussianRepMeasure μ σ x` for `2 < m` and
`0 < σ x`. -/
theorem one_div_le_integral_sqrt_div_repSampleStd {m : ℕ} (hm : 2 < m) (hσ : 0 < σ x) :
    1 / σ x ≤ ∫ y, √(m : ℝ) / repSampleStd m y ∂gaussianRepMeasure μ σ x := by
  have hsqrt : √((m : ℝ) - 1) ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by linarith)
  refine (one_div_le_integral_sqrt_sub_one_div_repSampleStd (μ := μ) (σ := σ) (x := x) hm
    hσ).trans (integral_mono (integrable_const_div_repSampleStd hm hσ _)
    (integrable_const_div_repSampleStd hm hσ _) fun y ↦ ?_)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hsqrt (inv_nonneg.2 (repSampleStd_nonneg m y))

private lemma indepFun_sq_repSampleMean_inv_sq_repSampleStd {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x)
    (val : ℝ) :
    IndepFun (fun y ↦ (m : ℝ) * (repSampleMean m y - val) ^ 2) (fun y ↦ (repSampleStd m y)⁻¹ ^ 2)
      (gaussianRepMeasure μ σ x) :=
  (indepFun_repSampleMean_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ).comp
    (((measurable_id.sub_const val).pow_const 2).const_mul (m : ℝ)) (measurable_inv.pow_const 2)

private lemma sq_singleTermDiscrepancy_eq {m : ℕ} (val : ℝ) :
    (fun y ↦ singleTermDiscrepancy m val y ^ 2) =
      fun y ↦ ((m : ℝ) * (repSampleMean m y - val) ^ 2) * ((repSampleStd m y)⁻¹ ^ 2) := by
  funext y
  simp only [singleTermDiscrepancy_apply, div_eq_mul_inv, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg m), sq_abs]

/-- Square-integrability of `singleTermDiscrepancy m val` under `gaussianRepMeasure μ σ x` for
`3 < m` and `0 < σ x`. -/
theorem integrable_sq_singleTermDiscrepancy_gaussianRepMeasure {m : ℕ} (hm : 3 < m)
    (hσ : 0 < σ x) (val : ℝ) :
    Integrable (fun y ↦ singleTermDiscrepancy m val y ^ 2) (gaussianRepMeasure μ σ x) := by
  have hm1 : 1 < m := lt_trans (by decide : 1 < 3) hm
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  have hind := indepFun_sq_repSampleMean_inv_sq_repSampleStd (μ := μ) (σ := σ) (x := x) hm1 hσ val
  have hmean := gaussianReal_sub_const
    (hasLaw_repSampleMean_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm0 hσ) val
  have hi_sq : Integrable (fun z : ℝ ↦ z ^ 2)
      (gaussianReal (μ x - val) (NNReal.mk (σ x ^ 2 / m) (by positivity))) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal 2 (μ := μ x - val)
        (v := NNReal.mk (σ x ^ 2 / m) (by positivity))).integrable_sq
  have hi1 : Integrable (fun y ↦ (m : ℝ) * (repSampleMean m y - val) ^ 2)
      (gaussianRepMeasure μ σ x) := (hmean.integrable_fun_comp hi_sq).const_mul (m : ℝ)
  have hi2 := integrable_inv_sq_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ
  rw [sq_singleTermDiscrepancy_eq val]
  exact IndepFun.integrable_mul hind hi1 hi2

/-- Explicit $L^2$ second moment of `singleTermDiscrepancy m val` under `gaussianRepMeasure μ σ x`
for `3 < m` and `0 < σ x`. -/
theorem integral_sq_singleTermDiscrepancy_gaussianRepMeasure {m : ℕ} (hm : 3 < m)
    (hσ : 0 < σ x) (val : ℝ) :
    ∫ y, singleTermDiscrepancy m val y ^ 2 ∂gaussianRepMeasure μ σ x =
      ((m : ℝ) - 1) / ((m : ℝ) - 3) * (1 + (m : ℝ) * (μ x - val) ^ 2 / σ x ^ 2) := by
  have hm1 : 1 < m := lt_trans (by decide : 1 < 3) hm
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  have hm0R : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hind := indepFun_sq_repSampleMean_inv_sq_repSampleStd (μ := μ) (σ := σ) (x := x) hm1 hσ val
  rw [sq_singleTermDiscrepancy_eq val,
    IndepFun.integral_fun_mul_eq_mul_integral hind (by fun_prop) (by fun_prop)]
  have hmean := gaussianReal_sub_const
    (hasLaw_repSampleMean_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm0 hσ) val
  have h1 : ∫ y, (m : ℝ) * (repSampleMean m y - val) ^ 2 ∂gaussianRepMeasure μ σ x =
      σ x ^ 2 + (m : ℝ) * (μ x - val) ^ 2 := by
    rw [integral_const_mul, ← Function.comp_def (f := fun z : ℝ ↦ z ^ 2),
      hmean.integral_comp (by fun_prop), integral_sq_gaussianReal]
    change (m : ℝ) * (σ x ^ 2 / (m : ℝ) + (μ x - val) ^ 2) = _
    rw [mul_add, mul_div_cancel₀ _ hm0R.ne']
  rw [h1, integral_inv_sq_repSampleStd_gaussianRepMeasure hm hσ]
  field_simp [hσ.ne']

/-- Integrability of `singleTermDiscrepancy m val` under `gaussianRepMeasure μ σ x` for `2 < m`
and `0 < σ x`. -/
theorem integrable_singleTermDiscrepancy_gaussianRepMeasure {m : ℕ} (hm : 2 < m) (hσ : 0 < σ x)
    (val : ℝ) :
    Integrable (singleTermDiscrepancy m val) (gaussianRepMeasure μ σ x) := by
  have hm1 : 1 < m := lt_trans one_lt_two hm
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  have hind := (indepFun_repSampleMean_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x)
    hm1 hσ).comp (continuous_abs.measurable.comp (measurable_id.sub_const val)) measurable_inv
  have hmean := gaussianReal_sub_const
    (hasLaw_repSampleMean_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm0 hσ) val
  have hi_abs : Integrable (fun z : ℝ ↦ |z|)
      (gaussianReal (μ x - val) (NNReal.mk (σ x ^ 2 / m) (by positivity))) :=
    integrable_abs_gaussianReal _ _
  have hi1 : Integrable (fun y ↦ |repSampleMean m y - val|) (gaussianRepMeasure μ σ x) :=
    hmean.integrable_fun_comp hi_abs
  have hi2 := integrable_inv_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ
  have heq : singleTermDiscrepancy m val =
      fun y ↦ √(m : ℝ) * (|repSampleMean m y - val| * (repSampleStd m y)⁻¹) := by
    funext y
    rw [singleTermDiscrepancy_apply, div_eq_mul_inv, mul_assoc]
  rw [heq]
  exact (IndepFun.integrable_mul hind hi1 hi2).const_mul _

/-- Uniform $L^2$ upper bound `≤ 3` for `singleTermDiscrepancy m (μ x)` when `3 < m` and
`0 < σ x`. -/
theorem integral_sq_singleTermDiscrepancy_true_le_three {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x) :
    ∫ y, singleTermDiscrepancy m (μ x) y ^ 2 ∂gaussianRepMeasure μ σ x ≤ 3 := by
  rw [integral_sq_singleTermDiscrepancy_gaussianRepMeasure hm hσ (μ x)]
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, add_zero, mul_one]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) - 3)]
  linarith

/-- Uniform $L^1$ upper bound `≤ 2` for `singleTermDiscrepancy m (μ x)` when `3 < m` and
`0 < σ x` (`V2.tex` line 156). -/
theorem integral_singleTermDiscrepancy_true_le_two {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x) :
    ∫ y, singleTermDiscrepancy m (μ x) y ∂gaussianRepMeasure μ σ x ≤ 2 := by
  have hmem : MemLp (singleTermDiscrepancy m (μ x)) 2 (gaussianRepMeasure μ σ x) :=
    (memLp_two_iff_integrable_sq (measurable_singleTermDiscrepancy m (μ x)).aestronglyMeasurable).2
      (integrable_sq_singleTermDiscrepancy_gaussianRepMeasure hm hσ (μ x))
  calc
    ∫ y, singleTermDiscrepancy m (μ x) y ∂gaussianRepMeasure μ σ x
        ≤ √(∫ y, singleTermDiscrepancy m (μ x) y ^ 2 ∂gaussianRepMeasure μ σ x) :=
          integral_le_sqrt_integral_sq hmem
    _ ≤ √3 := Real.sqrt_le_sqrt (integral_sq_singleTermDiscrepancy_true_le_three hm hσ)
    _ ≤ √(2 ^ 2 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Integrability of the truncated discrepancy lower bound under `gaussianRepMeasure μ σ x` for
`2 < m` and `0 < σ x`. -/
theorem integrable_trunc_singleTermDiscrepancy_gaussianRepMeasure {m : ℕ} (hm : 2 < m)
    (hσ : 0 < σ x) (M : ℝ) :
    Integrable (fun y ↦ √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y)
      (gaussianRepMeasure μ σ x) := by
  have hm_trunc : Measurable
      (fun y ↦ √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y) :=
    (measurable_const.mul ((measurable_const.sub (continuous_abs.measurable.comp
      ((measurable_repSampleMean m).sub_const (μ x)))).max measurable_const)).div
      (measurable_repSampleStd m)
  refine ((integrable_inv_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm
    hσ).const_mul (√(m : ℝ) * max M 0)).mono' hm_trunc.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hpos : 0 ≤ √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (repSampleStd_nonneg m y)
  rw [Real.norm_eq_abs, abs_of_nonneg hpos, div_eq_mul_inv, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (max_le_max (by linarith [abs_nonneg (repSampleMean m y - μ x)]) le_rfl)
    (inv_nonneg.2 (repSampleStd_nonneg m y))

/-- Truncated discrepancy lower-bound expectation (`V2.tex` lines 284--287): for `3 < m`,
`0 < σ x ≤ σ_max`, and `0 ≤ M`,
`2 * M / σ_max - 1 ≤ ∫ y, √m * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y`. -/
theorem integral_trunc_singleTermDiscrepancy_ge {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x)
    {σ_max : ℝ} (hσ_max : σ x ≤ σ_max) {M : ℝ} (hM : 0 ≤ M) :
    2 * M / σ_max - 1 ≤
      ∫ y, √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y
        ∂gaussianRepMeasure μ σ x := by
  have hm2 : 2 < m := lt_trans (by decide : 2 < 3) hm
  have hm1 : 1 < m := lt_trans one_lt_two hm2
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hnonneg :
      0 ≤ ∫ y, √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y
        ∂gaussianRepMeasure μ σ x :=
    integral_nonneg fun y ↦
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (repSampleStd_nonneg m y)
  rcases le_or_gt (2 * M / σ_max) 1 with hsmall | _
  · linarith
  have hsqrtm : 2 ≤ √(m : ℝ) := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by linarith)
  let Z : (ℕ → ℝ) → ℝ := fun y ↦ (√(m : ℝ) / σ x) * (repSampleMean m y - μ x)
  have hZ : HasLaw Z (gaussianReal 0 1) (gaussianRepMeasure μ σ x) :=
    hasLaw_std_repSampleMean_gaussianRepMeasure hm0 hσ
  have hind : IndepFun (fun y ↦ σ x / repSampleStd m y) (fun y ↦ 2 * M / σ_max - |Z y|)
      (gaussianRepMeasure μ σ x) := by
    have hbase := indepFun_repSampleMean_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ)
      (x := x) hm1 hσ
    exact hbase.symm.comp (measurable_const.div measurable_id)
      (measurable_const.sub (continuous_abs.measurable.comp
        ((measurable_id.sub_const (μ x)).const_mul _)))
  have hi_std : Integrable (fun y ↦ σ x / repSampleStd m y) (gaussianRepMeasure μ σ x) := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm2
        hσ).const_mul (σ x)
  have hi_z : Integrable (fun y ↦ 2 * M / σ_max - |Z y|) (gaussianRepMeasure μ σ x) :=
    (integrable_const _).sub (hZ.integrable_fun_comp (integrable_abs_gaussianReal 0 1))
  have hi_trunc := integrable_trunc_singleTermDiscrepancy_gaussianRepMeasure (μ := μ) (σ := σ)
    (x := x) hm2 hσ M
  have hpt : ∀ y, (σ x / repSampleStd m y) * (2 * M / σ_max - |Z y|) ≤
      √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y := by
    intro y
    have hZabs : |Z y| = (√(m : ℝ) / σ x) * |repSampleMean m y - μ x| := by
      have hm0R : (0 : ℝ) < m := Nat.cast_pos.2 hm0
      simp only [Z, abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.2 hm0R) hσ)]
    have hM_bound : 2 * M / σ_max ≤ √(m : ℝ) * M / σ x := by
      calc 2 * M / σ_max ≤ 2 * M / σ x :=
            div_le_div_of_nonneg_left (by positivity) hσ hσ_max
        _ ≤ √(m : ℝ) * M / σ x :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrtm hM) hσ.le
    have hinner : σ x * (2 * M / σ_max - |Z y|) ≤
        √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 := by
      calc σ x * (2 * M / σ_max - |Z y|)
          ≤ σ x * (√(m : ℝ) * M / σ x - |Z y|) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hM_bound _) hσ.le
        _ = √(m : ℝ) * (M - |repSampleMean m y - μ x|) := by
            rw [hZabs]
            field_simp [hσ.ne']
        _ ≤ √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hinner (repSampleStd_nonneg m y)
  have hprod_le :
      ∫ y, (σ x / repSampleStd m y) * (2 * M / σ_max - |Z y|) ∂gaussianRepMeasure μ σ x ≤
        ∫ y, √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y
          ∂gaussianRepMeasure μ σ x :=
    integral_mono (IndepFun.integrable_mul hind hi_std hi_z) hi_trunc hpt
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind
    (measurable_const.div (measurable_repSampleStd m)).aestronglyMeasurable
    hi_z.aestronglyMeasurable] at hprod_le
  have hEz : ∫ y, (2 * M / σ_max - |Z y|) ∂gaussianRepMeasure μ σ x =
      2 * M / σ_max - √(2 / Real.pi) := by
    have hi_abs := hZ.integrable_fun_comp (integrable_abs_gaussianReal 0 1)
    rw [integral_sub (integrable_const _) hi_abs, integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul,
      ← Function.comp_def (f := fun z : ℝ ↦ |z|), hZ.integral_comp (by fun_prop),
      integral_abs_gaussianReal]
    simp
  have hpi : √(2 / Real.pi) ≤ 1 := by
    calc √(2 / Real.pi) ≤ √1 := Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).2 Real.two_le_pi)
      _ = 1 := Real.sqrt_one
  have h1 : 1 ≤ ∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x :=
    one_le_integral_sigma_div_repSampleStd hm2 hσ
  have hdiff_nonneg : 0 ≤ 2 * M / σ_max - √(2 / Real.pi) := by linarith
  calc 2 * M / σ_max - 1 ≤ 2 * M / σ_max - √(2 / Real.pi) := by linarith
    _ = 1 * (2 * M / σ_max - √(2 / Real.pi)) := (one_mul _).symm
    _ ≤ (∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x) *
          (2 * M / σ_max - √(2 / Real.pi)) := mul_le_mul_of_nonneg_right h1 hdiff_nonneg
    _ = (∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x) *
          (∫ y, (2 * M / σ_max - |Z y|) ∂gaussianRepMeasure μ σ x) := by rw [hEz]
    _ ≤ ∫ y, √(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y
          ∂gaussianRepMeasure μ σ x := hprod_le

/-- Square-integrability of the truncated discrepancy lower bound under `gaussianRepMeasure μ σ x`
for `3 < m` and `0 < σ x`. -/
theorem integrable_sq_trunc_singleTermDiscrepancy_gaussianRepMeasure {m : ℕ} (hm : 3 < m)
    (hσ : 0 < σ x) (M : ℝ) :
    Integrable (fun y ↦ (√(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y) ^ 2)
      (gaussianRepMeasure μ σ x) := by
  have hi := (integrable_inv_sq_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm
    hσ).const_mul ((m : ℝ) * max M 0 ^ 2)
  have hm_sq : Measurable (fun y ↦
      (√(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y) ^ 2) :=
    (((measurable_const.mul ((measurable_const.sub (continuous_abs.measurable.comp
      ((measurable_repSampleMean m).sub_const (μ x)))).max measurable_const)).div
      (measurable_repSampleStd m)).pow_const 2)
  refine hi.mono' hm_sq.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have h0 : 0 ≤ (√(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y) ^ 2 :=
    sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
    div_eq_mul_inv, ← inv_pow, mul_assoc]
  have hmax : 0 ≤ max (M - |repSampleMean m y - μ x|) 0 := le_max_right _ _
  have hmax_le : max (M - |repSampleMean m y - μ x|) 0 ≤ max M 0 :=
    max_le_max (by linarith [abs_nonneg (repSampleMean m y - μ x)]) le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmax hmax_le 2) (sq_nonneg _))
    (Nat.cast_nonneg m)

/-- Second-moment upper bound `≤ 3 * m * M ^ 2 / σ(x)²` for the truncated discrepancy lower bound
(`V2.tex` line 287). -/
theorem integral_sq_trunc_singleTermDiscrepancy_le {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x)
    {M : ℝ} (hM : 0 ≤ M) :
    ∫ y, (√(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y) ^ 2
        ∂gaussianRepMeasure μ σ x ≤
      3 * (m : ℝ) * M ^ 2 / σ x ^ 2 := by
  have hmono :
      ∫ y, (√(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y) ^ 2
          ∂gaussianRepMeasure μ σ x ≤
        ∫ y, ((m : ℝ) * M ^ 2) * (repSampleStd m y)⁻¹ ^ 2 ∂gaussianRepMeasure μ σ x := by
    refine integral_mono
      (integrable_sq_trunc_singleTermDiscrepancy_gaussianRepMeasure hm hσ M)
      ((integrable_inv_sq_repSampleStd_gaussianRepMeasure hm hσ).const_mul _) (fun y ↦ ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), div_eq_mul_inv, ← inv_pow, mul_assoc,
      mul_assoc]
    have hmax : 0 ≤ max (M - |repSampleMean m y - μ x|) 0 := le_max_right _ _
    have hmax_le : max (M - |repSampleMean m y - μ x|) 0 ≤ M :=
      max_le (by linarith [abs_nonneg (repSampleMean m y - μ x)]) hM
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmax hmax_le 2) (sq_nonneg _))
      (Nat.cast_nonneg m)
  rw [integral_const_mul] at hmono
  calc
    ∫ y, (√(m : ℝ) * max (M - |repSampleMean m y - μ x|) 0 / repSampleStd m y) ^ 2
        ∂gaussianRepMeasure μ σ x
        ≤ ((m : ℝ) * M ^ 2) *
            ∫ y, (repSampleStd m y)⁻¹ ^ 2 ∂gaussianRepMeasure μ σ x := hmono
    _ ≤ ((m : ℝ) * M ^ 2) * (3 / σ x ^ 2) :=
          mul_le_mul_of_nonneg_left
            (integral_inv_sq_repSampleStd_le_gaussianRepMeasure hm hσ) (by positivity)
    _ = 3 * (m : ℝ) * M ^ 2 / σ x ^ 2 := by ring

end MomentsAndBounds

section FoldedNormalAndGap

variable {X : Type*} {μ σ : X → ℝ} {x : X}

/-- Leone--Nelson--Nottingham folded-normal expectation identity (`V2.tex` line 230) for
`repSampleMean m y - μ x + Δ` under `gaussianRepMeasure μ σ x` when `0 < m` and `0 < σ x`. -/
theorem integral_abs_repSampleMean_sub_add_gaussianRepMeasure {m : ℕ} (hm : 0 < m)
    (hσ : 0 < σ x) (Δ : ℝ) :
    ∫ y, |repSampleMean m y - μ x + Δ| ∂gaussianRepMeasure μ σ x =
      (σ x / √(m : ℝ)) * √(2 / Real.pi) *
          Real.exp (-Δ ^ 2 / (2 * (σ x / √(m : ℝ)) ^ 2)) +
        Δ * (2 * cdf (gaussianReal 0 1) (Δ / (σ x / √(m : ℝ))) - 1) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmean := hasLaw_repSampleMean_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ
  have hshift := gaussianReal_add_const (gaussianReal_sub_const hmean (μ x)) Δ
  have hmu : μ x - μ x + Δ = Δ := by ring
  rw [hmu] at hshift
  have hv_ne : NNReal.mk (σ x ^ 2 / m) (by positivity) ≠ 0 := by
    intro h0
    have hcoe : (NNReal.mk (σ x ^ 2 / m) (by positivity) : ℝ) = 0 :=
      congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h0
    have hpos : (0 : ℝ) < σ x ^ 2 / m := by positivity
    rw [NNReal.coe_mk] at hcoe
    linarith
  have hfold := hshift.abs_gaussianReal_foldedNormalMeasure hv_ne
  have hsqrt : √(σ x ^ 2 / (m : ℝ)) = σ x / √(m : ℝ) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσ.le]
  have hs_pos : 0 < σ x / √(m : ℝ) := div_pos hσ (Real.sqrt_pos.2 hmR)
  have hfold' : HasLaw (fun y ↦ |repSampleMean m y - μ x + Δ|)
      (foldedNormalMeasure Δ (σ x / √(m : ℝ))) (gaussianRepMeasure μ σ x) := by
    simpa only [NNReal.coe_mk, hsqrt] using hfold
  simpa using hfold'.integral_foldedNormalMeasure hs_pos

/-- Expected absolute shift increment `𝔼[|Z + t| - |Z|]` for `Z ∼ N(0, 1)`. -/
def stdGaussianAbsGap (t : ℝ) : ℝ :=
  ∫ z, (|z + t| - |z|) ∂gaussianReal (0 : ℝ) 1

/-- Unfolding lemma for `stdGaussianAbsGap`. -/
lemma stdGaussianAbsGap_def (t : ℝ) :
    stdGaussianAbsGap t = ∫ z, (|z + t| - |z|) ∂gaussianReal (0 : ℝ) 1 := rfl

private lemma abs_add_add_abs_neg_add (t z : ℝ) :
    |z + t| + |-z + t| = 2 * max |t| |z| := by
  wlog ht : 0 ≤ t generalizing t z
  · have h := this (-t) (-z) (by linarith)
    simpa only [abs_neg, show -z + -t = -(z + t) by ring,
      show - -z + -t = -(-z + t) by ring] using h
  wlog hz : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith)
    simpa only [abs_neg, neg_neg, add_comm |z + t|] using h
  rw [abs_of_nonneg ht, abs_of_nonneg hz, abs_of_nonneg (add_nonneg hz ht)]
  rcases le_total t z with htz | hzt
  · rw [max_eq_right htz, abs_of_nonpos (by linarith : -z + t ≤ 0)]
    ring
  · rw [max_eq_left hzt, abs_of_nonneg (by linarith : 0 ≤ -z + t)]
    ring

/-- Symmetrized positive-part formula
`stdGaussianAbsGap t = ∫ z, max (|t| - |z|) 0 ∂gaussianReal 0 1`. -/
theorem stdGaussianAbsGap_eq_posPart (t : ℝ) :
    stdGaussianAbsGap t = ∫ z, max (|t| - |z|) 0 ∂gaussianReal (0 : ℝ) 1 := by
  have hi_id : Integrable (fun z : ℝ ↦ z) (gaussianReal (0 : ℝ) 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hi_abs : Integrable (fun z : ℝ ↦ |z|) (gaussianReal (0 : ℝ) 1) :=
    integrable_abs_gaussianReal 0 1
  have hi_pos : Integrable (fun z : ℝ ↦ |z + t| - |z|) (gaussianReal (0 : ℝ) 1) :=
    ((hi_id.add (integrable_const t)).abs).sub hi_abs
  have hi_neg : Integrable (fun z : ℝ ↦ |-z + t| - |z|) (gaussianReal (0 : ℝ) 1) :=
    ((hi_id.neg.add (integrable_const t)).abs).sub hi_abs
  have hsym : stdGaussianAbsGap t = ∫ z, (|-z + t| - |z|) ∂gaussianReal (0 : ℝ) 1 := by
    rw [stdGaussianAbsGap_def]
    have hmap : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    conv_lhs => rw [← hmap, integral_map measurable_neg.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [abs_neg]
  have hsum : 2 * stdGaussianAbsGap t =
      ∫ z, 2 * max (|t| - |z|) 0 ∂gaussianReal (0 : ℝ) 1 := by
    calc 2 * stdGaussianAbsGap t
        = stdGaussianAbsGap t + stdGaussianAbsGap t := two_mul _
      _ = (∫ z, (|z + t| - |z|) ∂gaussianReal (0 : ℝ) 1) +
            ∫ z, (|-z + t| - |z|) ∂gaussianReal (0 : ℝ) 1 := by
          conv_lhs =>
            lhs; rw [stdGaussianAbsGap_def]
          conv_lhs =>
            rhs; rw [hsym]
      _ = ∫ z, ((|z + t| - |z|) + (|-z + t| - |z|)) ∂gaussianReal (0 : ℝ) 1 :=
          (integral_add hi_pos hi_neg).symm
      _ = ∫ z, 2 * max (|t| - |z|) 0 ∂gaussianReal (0 : ℝ) 1 := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have hadd := abs_add_add_abs_neg_add t z
          have hmax : max |t| |z| - |z| = max (|t| - |z|) 0 := by
            rw [← max_sub_sub_right |t| |z| |z|, sub_self]
          linarith
  rw [integral_const_mul] at hsum
  linarith

/-- Nonnegativity of `stdGaussianAbsGap`. -/
theorem stdGaussianAbsGap_nonneg (t : ℝ) : 0 ≤ stdGaussianAbsGap t := by
  rw [stdGaussianAbsGap_eq_posPart]
  exact integral_nonneg fun z ↦ le_max_right _ _

private lemma integrable_max_sub_abs_gaussianReal (t : ℝ) :
    Integrable (fun z : ℝ ↦ max (|t| - |z|) 0) (gaussianReal (0 : ℝ) 1) := by
  refine (integrable_const |t|).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_nonneg z]) (abs_nonneg t)

/-- Monotonicity of `stdGaussianAbsGap` in `|t|`. -/
theorem stdGaussianAbsGap_mono_abs {t₁ t₂ : ℝ} (h : |t₁| ≤ |t₂|) :
    stdGaussianAbsGap t₁ ≤ stdGaussianAbsGap t₂ := by
  rw [stdGaussianAbsGap_eq_posPart, stdGaussianAbsGap_eq_posPart]
  exact integral_mono (integrable_max_sub_abs_gaussianReal t₁)
    (integrable_max_sub_abs_gaussianReal t₂) fun z ↦
    max_le_max (sub_le_sub_right h _) le_rfl

/-- Strict positivity of `stdGaussianAbsGap t` for `t ≠ 0`. -/
theorem stdGaussianAbsGap_pos {t : ℝ} (ht : t ≠ 0) : 0 < stdGaussianAbsGap t := by
  rw [stdGaussianAbsGap_eq_posPart]
  set a : ℝ := |t| / 2
  have ha : 0 < a := div_pos (abs_pos.2 ht) two_pos
  have hi := integrable_max_sub_abs_gaussianReal t
  have hmass : 0 < (gaussianReal (0 : ℝ) 1).real (Ioo (-a) a) :=
    measureReal_gaussianReal_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.2 (by linarith : -a < a))
      (by rw [EReal.preimage_coe_Ioo])
  have hset : a * (gaussianReal (0 : ℝ) 1).real (Ioo (-a) a) ≤
      ∫ z in Ioo (-a) a, max (|t| - |z|) 0 ∂gaussianReal (0 : ℝ) 1 := by
    have hle := setIntegral_ge_of_const_le_real measurableSet_Ioo
      (measure_ne_top _ _) (c := a) (f := fun z ↦ max (|t| - |z|) 0)
      (fun z hz ↦ by
        have hza : |z| < a := abs_lt.2 hz
        calc a = |t| - a := by dsimp [a]; ring
          _ ≤ |t| - |z| := by linarith
          _ ≤ max (|t| - |z|) 0 := le_max_left _ _)
      hi.integrableOn
    linarith
  calc 0 < a * (gaussianReal (0 : ℝ) 1).real (Ioo (-a) a) := mul_pos ha hmass
    _ ≤ ∫ z in Ioo (-a) a, max (|t| - |z|) 0 ∂gaussianReal (0 : ℝ) 1 := hset
    _ ≤ ∫ z, max (|t| - |z|) 0 ∂gaussianReal (0 : ℝ) 1 :=
          setIntegral_le_integral hi (.of_forall fun z ↦ le_max_right _ _)

/-- Product factorization of the expected single-term discrepancy gap in terms of
`stdGaussianAbsGap`. -/
theorem integral_singleTermDiscrepancy_sub_true_eq {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x)
    (val : ℝ) :
    ∫ y, singleTermDiscrepancy m val y ∂gaussianRepMeasure μ σ x -
        ∫ y, singleTermDiscrepancy m (μ x) y ∂gaussianRepMeasure μ σ x =
      (∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x) *
        stdGaussianAbsGap ((√(m : ℝ) / σ x) * (μ x - val)) := by
  have hm2 : 2 < m := lt_trans (by decide : 2 < 3) hm
  have hm1 : 1 < m := lt_trans one_lt_two hm2
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  let Z : (ℕ → ℝ) → ℝ := fun y ↦ (√(m : ℝ) / σ x) * (repSampleMean m y - μ x)
  let t : ℝ := (√(m : ℝ) / σ x) * (μ x - val)
  have hZ : HasLaw Z (gaussianReal 0 1) (gaussianRepMeasure μ σ x) :=
    hasLaw_std_repSampleMean_gaussianRepMeasure hm0 hσ
  have hind : IndepFun (fun y ↦ σ x / repSampleStd m y) (fun y ↦ |Z y + t| - |Z y|)
      (gaussianRepMeasure μ σ x) := by
    have hbase := indepFun_repSampleMean_repSampleStd_gaussianRepMeasure (μ := μ) (σ := σ)
      (x := x) hm1 hσ
    exact hbase.symm.comp (measurable_const.div measurable_id)
      ((continuous_abs.measurable.comp
        (((measurable_id.sub_const (μ x)).const_mul _).add_const t)).sub
        (continuous_abs.measurable.comp ((measurable_id.sub_const (μ x)).const_mul _)))
  have hi_val := integrable_singleTermDiscrepancy_gaussianRepMeasure (μ := μ) (σ := σ) (x := x)
    hm2 hσ val
  have hi_true := integrable_singleTermDiscrepancy_gaussianRepMeasure (μ := μ) (σ := σ) (x := x)
    hm2 hσ (μ x)
  have heq : (fun y ↦ singleTermDiscrepancy m val y - singleTermDiscrepancy m (μ x) y) =
      fun y ↦ (σ x / repSampleStd m y) * (|Z y + t| - |Z y|) := by
    funext y
    simp only [singleTermDiscrepancy_apply, Z, t]
    have hlin : (√(m : ℝ) / σ x) * (repSampleMean m y - μ x) + (√(m : ℝ) / σ x) * (μ x - val) =
        (√(m : ℝ) / σ x) * (repSampleMean m y - val) := by ring
    have hpos : 0 ≤ √(m : ℝ) / σ x := div_nonneg (Real.sqrt_nonneg _) hσ.le
    rw [hlin, abs_mul, abs_mul, abs_of_nonneg hpos]
    field_simp [hσ.ne']
  have hm_z : Measurable fun y ↦ |Z y + t| - |Z y| :=
    (continuous_abs.measurable.comp
      (((measurable_repSampleMean m).sub_const (μ x)).const_mul _ |>.add_const t)).sub
      (continuous_abs.measurable.comp (((measurable_repSampleMean m).sub_const (μ x)).const_mul _))
  rw [← integral_sub hi_val hi_true, heq,
    IndepFun.integral_fun_mul_eq_mul_integral hind
      (measurable_const.div (measurable_repSampleStd m)).aestronglyMeasurable
      hm_z.aestronglyMeasurable]
  congr 1
  rw [stdGaussianAbsGap_def, ← Function.comp_def (f := fun z : ℝ ↦ |z + t| - |z|),
    hZ.integral_comp (by fun_prop)]

/-- The true mean function `μ x` minimizes the conditional expected single-term discrepancy for
`3 < m` and `0 < σ x` (`V2.tex` line 255). -/
theorem integral_singleTermDiscrepancy_true_le {m : ℕ} (hm : 3 < m) (hσ : 0 < σ x) (val : ℝ) :
    ∫ y, singleTermDiscrepancy m (μ x) y ∂gaussianRepMeasure μ σ x ≤
      ∫ y, singleTermDiscrepancy m val y ∂gaussianRepMeasure μ σ x := by
  have hm2 : 2 < m := lt_trans (by decide : 2 < 3) hm
  have hprod := integral_singleTermDiscrepancy_sub_true_eq (μ := μ) (σ := σ) (x := x) hm hσ val
  have h1 : 0 ≤ ∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x :=
    le_trans zero_le_one (one_le_integral_sigma_div_repSampleStd hm2 hσ)
  have h2 : 0 ≤ stdGaussianAbsGap ((√(m : ℝ) / σ x) * (μ x - val)) := stdGaussianAbsGap_nonneg _
  linarith [mul_nonneg h1 h2]

/-- Quantitative conditional expectation gap (`V2.tex` lines 224--245): when `3 < m`,
`0 < σ x ≤ σ_max`, `0 < ε`, and `ε ≤ |μ x - val|`, the expected single-term discrepancy at `val`
exceeds the true-mean expectation by at least `stdGaussianAbsGap (2 * ε / σ_max)`. -/
theorem stdGaussianAbsGap_add_integral_singleTermDiscrepancy_le {m : ℕ} (hm : 3 < m)
    (hσ : 0 < σ x) {σ_max ε : ℝ} (hσ_max : σ x ≤ σ_max) (hε : 0 < ε) {val : ℝ}
    (hval : ε ≤ |μ x - val|) :
    stdGaussianAbsGap (2 * ε / σ_max) +
        ∫ y, singleTermDiscrepancy m (μ x) y ∂gaussianRepMeasure μ σ x ≤
      ∫ y, singleTermDiscrepancy m val y ∂gaussianRepMeasure μ σ x := by
  have hm2 : 2 < m := lt_trans (by decide : 2 < 3) hm
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hσmax_pos : 0 < σ_max := lt_of_lt_of_le hσ hσ_max
  have hsqrtm : 2 ≤ √(m : ℝ) := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have harg_le : |2 * ε / σ_max| ≤ |(√(m : ℝ) / σ x) * (μ x - val)| := by
    rw [abs_of_pos (div_pos (mul_pos two_pos hε) hσmax_pos), abs_mul,
      abs_of_pos (div_pos (Real.sqrt_pos.2 (by positivity)) hσ)]
    calc 2 * ε / σ_max ≤ 2 * ε / σ x :=
          div_le_div_of_nonneg_left (by positivity) hσ hσ_max
      _ = (2 / σ x) * ε := by ring
      _ ≤ (√(m : ℝ) / σ x) * |μ x - val| :=
          mul_le_mul (div_le_div_of_nonneg_right hsqrtm hσ.le) hval hε.le (by positivity)
  have hgap_le : stdGaussianAbsGap (2 * ε / σ_max) ≤
      stdGaussianAbsGap ((√(m : ℝ) / σ x) * (μ x - val)) :=
    stdGaussianAbsGap_mono_abs harg_le
  have h1 : 1 ≤ ∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x :=
    one_le_integral_sigma_div_repSampleStd hm2 hσ
  have hprod := integral_singleTermDiscrepancy_sub_true_eq (μ := μ) (σ := σ) (x := x) hm hσ val
  have hgap_nonneg : 0 ≤ stdGaussianAbsGap (2 * ε / σ_max) := stdGaussianAbsGap_nonneg _
  have hmul : stdGaussianAbsGap (2 * ε / σ_max) ≤
      (∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x) *
        stdGaussianAbsGap ((√(m : ℝ) / σ x) * (μ x - val)) := by
    calc stdGaussianAbsGap (2 * ε / σ_max)
        = 1 * stdGaussianAbsGap (2 * ε / σ_max) := (one_mul _).symm
      _ ≤ (∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x) *
            stdGaussianAbsGap (2 * ε / σ_max) :=
          mul_le_mul_of_nonneg_right h1 hgap_nonneg
      _ ≤ (∫ y, σ x / repSampleStd m y ∂gaussianRepMeasure μ σ x) *
            stdGaussianAbsGap ((√(m : ℝ) / σ x) * (μ x - val)) :=
          mul_le_mul_of_nonneg_left hgap_le (le_trans zero_le_one h1)
  linarith

end FoldedNormalAndGap

section TailConcentration

variable {X : Type*} {μ σ : X → ℝ} {x : X}

/-- Chebyshev tail bound for `repSampleMean m` under `gaussianRepMeasure μ σ x` (`V2.tex`
Lemma 4, line 322). -/
theorem measureReal_abs_repSampleMean_sub_ge_le {m : ℕ} (hm : 0 < m) (hσ : 0 < σ x)
    {δ : ℝ} (hδ : 0 < δ) :
    (gaussianRepMeasure μ σ x).real {y | δ ≤ |repSampleMean m y - μ x|} ≤
      σ x ^ 2 / ((m : ℝ) * δ ^ 2) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmean := hasLaw_repSampleMean_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ
  have hmem : MemLp (repSampleMean m) 2 (gaussianRepMeasure μ σ x) :=
    hmean.memLp (memLp_id_gaussianReal 2)
  have hE : ∫ y, repSampleMean m y ∂gaussianRepMeasure μ σ x = μ x := by
    rw [hmean.integral_eq, integral_id_gaussianReal]
  have hVar : Var[repSampleMean m; gaussianRepMeasure μ σ x] = σ x ^ 2 / (m : ℝ) := by
    rw [hmean.variance_eq, variance_id_gaussianReal]
    rfl
  have hcheb := meas_ge_le_variance_div_sq hmem hδ
  rw [hE, hVar] at hcheb
  have hreal : (gaussianRepMeasure μ σ x).real {y | δ ≤ |repSampleMean m y - μ x|} ≤
      (ENNReal.ofReal (σ x ^ 2 / (m : ℝ) / δ ^ 2)).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  simpa only [div_div] using hreal

/-- Chebyshev upper-tail bound for `repSampleStd m` via `χ²_{m - 1}` under
`gaussianRepMeasure μ σ x` (`V2.tex` Lemma 4, lines 332--337). -/
theorem measureReal_two_mul_lt_repSampleStd_le {m : ℕ} (hm : 1 < m) (hσ : 0 < σ x) :
    (gaussianRepMeasure μ σ x).real {y | 2 * σ x < repSampleStd m y} ≤
      2 / (9 * ((m : ℝ) - 1)) := by
  have hm1 : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  set ν : ℝ := (m : ℝ) - 1
  set V : (ℕ → ℝ) → ℝ := fun y ↦ ν * repSampleVar m y / σ x ^ 2
  have hV := hasLaw_chiSq_repSampleVar_gaussianRepMeasure (μ := μ) (σ := σ) (x := x) hm hσ
  have hi2 : Integrable (fun z : ℝ ↦ z ^ 2) (chiSquaredMeasure ν) := by
    have hi_rpow : Integrable (fun z : ℝ ↦ z ^ (2 : ℝ)) (chiSquaredMeasure ν) :=
      (integrable_rpow_chiSquaredMeasure_iff hm1 2).2 (by linarith)
    refine hi_rpow.congr ((ae_nonneg_chiSquaredMeasure ν).mono fun z hz ↦ ?_)
    exact Real.rpow_two z
  have hmem_chi : MemLp id 2 (chiSquaredMeasure ν) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (by simpa using hi2)
  have hmem : MemLp V 2 (gaussianRepMeasure μ σ x) := hV.memLp hmem_chi
  have hE : ∫ y, V y ∂gaussianRepMeasure μ σ x = ν := by
    rw [hV.integral_eq, integral_id_chiSquaredMeasure hm1.le]
  have hVar : Var[V; gaussianRepMeasure μ σ x] = 2 * ν := by
    rw [hV.variance_eq, variance_id_chiSquaredMeasure hm1.le]
  have hcheb := meas_ge_le_variance_div_sq hmem (c := 3 * ν) (by positivity)
  rw [hE, hVar] at hcheb
  have hsub : {y : ℕ → ℝ | 2 * σ x < repSampleStd m y} ⊆ {y : ℕ → ℝ | 3 * ν ≤ |V y - ν|} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hsq : (2 * σ x) ^ 2 < repSampleStd m y ^ 2 :=
      pow_lt_pow_left₀ hy (by positivity) two_ne_zero
    rw [sq_repSampleStd hm] at hsq
    have hV_gt : 4 * ν < V y := by
      dsimp [V]
      rw [lt_div_iff₀ (sq_pos_of_pos hσ)]
      calc 4 * ν * σ x ^ 2 = ν * (2 * σ x) ^ 2 := by ring
        _ < ν * repSampleVar m y := mul_lt_mul_of_pos_left hsq hm1
    exact le_trans (by linarith) (le_abs_self (V y - ν))
  have hreal : (gaussianRepMeasure μ σ x).real {y | 2 * σ x < repSampleStd m y} ≤
      (ENNReal.ofReal (2 * ν / (3 * ν) ^ 2)).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono hsub).trans hcheb)
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  refine hreal.trans_eq ?_
  field_simp [hm1.ne']
  ring

end TailConcentration

section Witnesses

/-- Concrete benchmark witness on `Fin 2 → ℝ`: for `y = ![0, 2, ...]`, `repSampleMean 2 y = 1`,
`repSampleVar 2 y = 2`, `repSampleStd 2 y = √2`, and `singleTermDiscrepancy 2 0 y = 1`. -/
theorem repSampleStats_fin_two_witness :
    let y : ℕ → ℝ := fun j ↦ if j = 0 then 0 else 2
    repSampleMean 2 y = 1 ∧ repSampleVar 2 y = 2 ∧ repSampleStd 2 y = √2 ∧
      singleTermDiscrepancy 2 0 y = 1 := by
  intro y
  have hm : repSampleMean 2 y = 1 := by
    rw [repSampleMean_apply, sampleMean_apply, Fin.sum_univ_two]
    norm_num [y]
  have hv : repSampleVar 2 y = 2 := by
    rw [repSampleVar_apply, sampleSumSqDev_apply, Fin.sum_univ_two]
    have hm' : sampleMean (fun j : Fin 2 ↦ y j) = 1 := hm
    rw [hm']
    norm_num [y]
  have hs : repSampleStd 2 y = √2 := by
    rw [repSampleStd_apply, hv]
  have hd : singleTermDiscrepancy 2 0 y = 1 := by
    rw [singleTermDiscrepancy_apply, hm, hs]
    norm_num
  exact ⟨hm, hv, hs, hd⟩

/-- Concrete distributional witness (`m = 4`, `μ = 0`, `σ = 1`): `singleTermDiscrepancy 4 0` has
law `halfStudentTMeasure 3 1`, second moment `3`, and first moment at most `2`. -/
theorem hasLaw_singleTermDiscrepancy_four_zero_one_witness :
    let μ : Unit → ℝ := fun _ ↦ 0
    let σ : Unit → ℝ := fun _ ↦ 1
    HasLaw (singleTermDiscrepancy 4 0) (halfStudentTMeasure 3 1) (gaussianRepMeasure μ σ ()) ∧
      ∫ y, singleTermDiscrepancy 4 0 y ^ 2 ∂gaussianRepMeasure μ σ () = 3 ∧
      ∫ y, singleTermDiscrepancy 4 0 y ∂gaussianRepMeasure μ σ () ≤ 2 := by
  intro μ σ
  have hdeg : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have hlaw : HasLaw (singleTermDiscrepancy 4 0) (halfStudentTMeasure 3 1)
      (gaussianRepMeasure μ σ ()) := by
    simpa only [hdeg] using
      hasLaw_singleTermDiscrepancy_true_gaussianRepMeasure (μ := μ) (σ := σ) (x := ())
        (by decide : 1 < 4) one_pos
  have hsq : ∫ y, singleTermDiscrepancy 4 0 y ^ 2 ∂gaussianRepMeasure μ σ () = 3 := by
    have h := integral_sq_singleTermDiscrepancy_gaussianRepMeasure (μ := μ) (σ := σ) (x := ())
      (by decide : 3 < 4) one_pos 0
    have hnum : (((4 : ℕ) : ℝ) - 1) / (((4 : ℕ) : ℝ) - 3) *
        (1 + ((4 : ℕ) : ℝ) * (0 - 0) ^ 2 / 1 ^ 2) = 3 := by norm_num
    exact h.trans hnum
  have h1 : ∫ y, singleTermDiscrepancy 4 0 y ∂gaussianRepMeasure μ σ () ≤ 2 :=
    integral_singleTermDiscrepancy_true_le_two (μ := μ) (σ := σ) (x := ())
      (by decide : 3 < 4) one_pos
  exact ⟨hlaw, hsq, h1⟩

end Witnesses

end Papers.arxiv_2608_03081
