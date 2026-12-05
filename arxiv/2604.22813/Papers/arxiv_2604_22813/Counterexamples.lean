module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   "Cyclic fractional Gaussian noise: time and frequency domain properties", arXiv:2604.22813
   (v1), https://arxiv.org/abs/2604.22813. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BivariateFractionalBrownian.SpectralDensity
public import Papers.arxiv_2604_22813.TimeDomain
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Genuine-Carrier Time-Domain, CAF, Asymptotic, and Spectral Counterexamples

This module proves compiling, genuine-carrier counterexamples documenting statement discrepancies
in Sections 2.2, 3, and 4 of Hubert Woszczek and Agnieszka Wyłomańska, *Cyclic fractional Gaussian
noise: time and frequency domain properties* (`arXiv:2604.22813v1`).

Every stochastic-process counterexample instantiates `ProbabilityTheory.exists_twoSidedWienerDriver`
twice on `(Ω₁ × Ω₂, P₁.prod P₂)` under all standing assumptions (`0 < H₁ < 1`, `0 < H₂ < 1`,
`|ρ| ≤ 1`, `0 < σ₁`, `0 < σ₂`).

## Main declarations

* `Papers.arxiv_2604_22813.wellBalancedFbmLiteralKernel`,
  `Papers.arxiv_2604_22813.wellBalancedFbmLiteralKernel_half_ae_eq_zero`,
  `Papers.arxiv_2604_22813.memLp_wellBalancedFbmLiteralKernel_half`,
  `Papers.arxiv_2604_22813.wellBalancedFbmLiteralKernel_half_integral_sq_eq_zero`,
  `Papers.arxiv_2604_22813.exists_wellBalancedLiteralKernel_half_var_zero`: vanishing `L²` norm
  and Wiener-integral variance of `f_+ + f_-` at `H = 1 / 2`.
* `Papers.arxiv_2604_22813.exists_bivariateFbm_cov_exponent_ne`,
  `Papers.arxiv_2604_22813.exists_bivariateFbm_rho_cos_denom_gt_one`,
  `Papers.arxiv_2604_22813.exists_bivariateFbm_wellBalanced_extra_cos_ne`,
  `Papers.arxiv_2604_22813.exists_bivariateFbm_causal_eta_sign_ne`,
  `Papers.arxiv_2604_22813.exists_bivariateFbm_causal_eta_critical_line_ne`: bivariate fBm
  covariance exponent, `ρ₁₂` denominator/factor, and `η₁₂` sign and `H₁ + H₂ = 1` counterexamples.
* `Papers.arxiv_2604_22813.exists_bivariateFgn_extra_rho_ne`,
  `Papers.arxiv_2604_22813.exists_bivariateFgn_missing_abs_half_ne`: bivariate fGn outer
  `ρ_{jk}` and negative-lag absolute-value counterexamples.
* `Papers.arxiv_2604_22813.exists_cfgn_mode_collision_zero`,
  `Papers.arxiv_2604_22813.exists_cfgn_mode_collision_pi_div_two`,
  `Papers.arxiv_2604_22813.cfgnCafPos_eq_zero_of_eq_params`,
  `Papers.arxiv_2604_22813.cfgnCafNeg_eq_zero_of_eq_params`,
  `Papers.arxiv_2604_22813.exists_cfgn_vanishing_cyclic_acvf_of_eq_params`: cyclic frequency
  mode collisions (`2ω₀ ∈ πℤ`) and vanishing `±2ω₀` CAFs at `(H₁, σ₁, ρ) = (H₂, σ₂, 0)`.
* `Papers.arxiv_2604_22813.exists_cfgn_acvf_arctan_stat_sign_flip`,
  `Papers.arxiv_2604_22813.exists_cfgn_acvf_arctan_cyc_sign_flip`,
  `Papers.arxiv_2604_22813.exists_cfgn_acvf_asymptotic_not_isEquivalent_half`: `arctan` phase
  sign flips (`c₁₁ + c₂₂ < 0` or `c₁₁ - c₂₂ < 0`) and `~` failure at `max H₁ H₂ = 1 / 2`.
* `Papers.arxiv_2604_22813.exists_bivariateFgn_spectral_missing_two_pi_ne`,
  `Papers.arxiv_2604_22813.exists_bivariateFgn_spectral_exp_sign_ne`,
  `Papers.arxiv_2604_22813.exists_bivariateFgn_cov_not_summable_three_quarters`,
  `Papers.arxiv_2604_22813.wellBalanced_spectralCoeff_offdiag_prefactor_ne`,
  `Papers.arxiv_2604_22813.causal_spectralCoeff_small_freq_conj_ne`: frequency-domain `1 / (2π)`
  normalization (`b` and `cfgnCafZero`), `e^{±i h μ}` sign, non-summability for `H > 1 / 2`,
  well-balanced `c_{12}^{wb}` prefactor, and small-frequency `μ → 0⁻` conjugation counterexamples.

## Source correspondence

* `main_2.tex` (`arXiv:2604.22813v1`):
  * Section 2.2, Definition 3 (`main_2.tex:326`), Theorem 1 (`\label{th1}`, `main_2.tex:338–358`),
    Theorem 2 (`\label{gammaeq}`, `main_2.tex:368`), Definition 4 (`main_2.tex:379`), and Theorem 3
    (`\label{th3}`, `main_2.tex:393`, `417`)
  * Section 3, Proposition 2 (`\label{cafprop}`, `main_2.tex:466–471`) and Definition 6
    (`main_2.tex:506`)
  * Section 4, Proposition 4 (`\label{autocovasympt}`, `main_2.tex:566–592`)

## Formalization Notes

All results in this module are compiling disproofs corresponding to entries in
`README.md#formalization-notes`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_22813

/-! ### Private Algebraic, Analytic, and Driver Helpers -/

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by
  decide

private lemma rho_eq_zero_of_zero (kind : BivariateFbmKind) (H₁ H₂ : ℝ) :
    bivariateFbmRho kind H₁ H₂ 0 = 0 := by
  cases kind <;> simp [bivariateFbmRho_apply]

private lemma eta_eq_zero_of_zero (kind : BivariateFbmKind) (H₁ H₂ : ℝ) :
    bivariateFbmEta kind H₁ H₂ 0 = 0 := by
  cases kind <;> simp [bivariateFbmEta_apply]

private lemma weight_eq_zero_of_zero (kind : BivariateFbmKind) (H₁ H₂ u : ℝ) :
    bivariateFbmWeight kind H₁ H₂ 0 u = 0 := by
  rw [bivariateFbmWeight_apply, rho_eq_zero_of_zero, eta_eq_zero_of_zero]
  split_ifs <;> ring

private lemma bivariateFgnCov_rho_zero (kind : BivariateFbmKind) (H₁ H₂ σ₁ σ₂ : ℝ) (h : ℤ) :
    bivariateFgnCov kind H₁ H₂ 0 σ₁ σ₂ h = 0 := by
  rw [bivariateFgnCov_apply, weight_eq_zero_of_zero, weight_eq_zero_of_zero,
    weight_eq_zero_of_zero]
  ring

private lemma bivariateFgnCov_self_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (kind : BivariateFbmKind) (σ : ℝ) :
    bivariateFgnCov kind H H 1 σ σ 0 = σ ^ 2 := by
  rw [bivariateFgnCov_apply, bivariateFbmWeight_self_one hH0 hH1,
    bivariateFbmWeight_self_one hH0 hH1, bivariateFbmWeight_self_one hH0 hH1]
  simp only [Int.cast_zero, zero_add, zero_sub, abs_one, Real.one_rpow, abs_neg, abs_zero,
    Real.zero_rpow (by linarith : H + H ≠ 0)]
  ring

private lemma sin_pi_mul_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma sin_half_pi_mul_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2) :
    0 < Real.sin (x * Real.pi / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma tendsto_bivariateFgnCov_div (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Tendsto (fun h : ℕ ↦ bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (h : ℤ) / (h : ℝ) ^ (H₁ + H₂ - 2))
      atTop (𝓝 (bivariateFgnAsymptoticConst kind H₁ H₂ ρ σ₁ σ₂)) := by
  have hadd := (tendsto_bivariateFgnCov_asymptotic kind H₁ H₂ ρ σ₁ σ₂).add_const
    (bivariateFgnAsymptoticConst kind H₁ H₂ ρ σ₁ σ₂)
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hh0 : (h : ℝ) ^ (H₁ + H₂ - 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hh) _).ne'
  field_simp [hh0]
  ring

section Drivers

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
  (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
  (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
  (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
  (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)

private lemma fbm_causal_14_12_cov (s t : ℝ) :
    cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (1 / 2) 1 1 1 0 t,
        bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (1 / 2) 1 1 1 1 s;
        P₁.prod P₂] =
      (1 / 2 : ℝ) *
        ((bivariateFbmRho .causal (1 / 4) (1 / 2) 1 -
            bivariateFbmEta .causal (1 / 4) (1 / 2) 1 * Real.sign t) * |t| ^ (3 / 4 : ℝ) +
          (bivariateFbmRho .causal (1 / 4) (1 / 2) 1 -
            bivariateFbmEta .causal (1 / 4) (1 / 2) 1 * Real.sign (-s)) * |s| ^ (3 / 4 : ℝ) -
          (bivariateFbmRho .causal (1 / 4) (1 / 2) 1 -
            bivariateFbmEta .causal (1 / 4) (1 / 2) 1 * Real.sign (t - s)) *
              |t - s| ^ (3 / 4 : ℝ)) := by
  rw [bivariateFbmCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 0 1 s t,
    bivariateFbmCovEntry_apply]
  simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFbmCov_apply, bivariateFbmWeight_apply,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, show (3 / 4 : ℝ) ≠ 1 by norm_num]
  ring

private lemma fbm_causal_14_34_cov (s t : ℝ) :
    cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (3 / 4) 1 1 1 0 t,
        bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (3 / 4) 1 1 1 1 s;
        P₁.prod P₂] =
      (1 / 2 : ℝ) *
        ((bivariateFbmRho .causal (1 / 4) (3 / 4) 1 -
            bivariateFbmEta .causal (1 / 4) (3 / 4) 1 * Real.sign t * Real.log |t|) * |t| +
          (bivariateFbmRho .causal (1 / 4) (3 / 4) 1 -
            bivariateFbmEta .causal (1 / 4) (3 / 4) 1 * Real.sign (-s) * Real.log |s|) * |s| -
          (bivariateFbmRho .causal (1 / 4) (3 / 4) 1 -
            bivariateFbmEta .causal (1 / 4) (3 / 4) 1 * Real.sign (t - s) * Real.log |t - s|) *
              |t - s|) := by
  rw [bivariateFbmCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 0 1 s t,
    bivariateFbmCovEntry_apply]
  simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFbmCov_apply, bivariateFbmWeight_apply,
    show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one, abs_neg]
  ring

private lemma cfgn_omega_zero_cov_eq (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (σ₁ σ₂ : ℝ) (h : ℤ) :
    cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0 σ₁ σ₂ 0 h,
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0 σ₁ σ₂ 0 0; P₁.prod P₂] =
      bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ h := by
  have hc := cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
    hH₁0 hH₁1 hH₂0 hH₂1 (by norm_num : |(0 : ℝ)| ≤ 1) σ₁ σ₂ 0 0 h
  rw [zero_add] at hc
  rw [hc, cfgnAcvf_apply, cfgnAcvfStat_apply, cfgnAcvfCyc_apply,
    bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply,
    bivariateFgnCovEntry_apply]
  simp only [fin2_one_ne_zero, ↓reduceIte, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, add_zero, bivariateFgnCov_rho_zero]
  ring

end Drivers

private lemma cfgn_half_2_1_entries (kind : BivariateFbmKind) :
    bivariateFgnCovEntry kind (1 / 2) (1 / 2) 0 2 1 0 0 0 = 4 ∧
      bivariateFgnCovEntry kind (1 / 2) (1 / 2) 0 2 1 1 1 0 = 1 ∧
      bivariateFgnCovEntry kind (1 / 2) (1 / 2) 0 2 1 0 1 0 = 0 ∧
      bivariateFgnCovEntry kind (1 / 2) (1 / 2) 0 2 1 1 0 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [bivariateFgnCovEntry_apply]
  · simp only [↓reduceIte,
      bivariateFgnCov_self_zero (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  · simp only [fin2_one_ne_zero, ↓reduceIte,
      bivariateFgnCov_self_zero (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  · simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFgnCov_rho_zero]
  · simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFgnCov_rho_zero]

/-! ### 1. Well-Balanced Moving-Average Kernel Sign -/

/-- Additive literal well-balanced kernel from `main_2.tex:326`:
`σ * wellBalancedFbmConst H * (fbmPlusKernel t (H - 1 / 2) x + fbmMinusKernel t (H - 1 / 2) x)`. -/
noncomputable def wellBalancedFbmLiteralKernel (σ H t x : ℝ) : ℝ :=
  σ * wellBalancedFbmConst H *
    (fbmPlusKernel t (H - 1 / 2) x + fbmMinusKernel t (H - 1 / 2) x)

/-- Definitional unfolding of `Papers.arxiv_2604_22813.wellBalancedFbmLiteralKernel`. -/
theorem wellBalancedFbmLiteralKernel_def (σ H t x : ℝ) :
    wellBalancedFbmLiteralKernel σ H t x =
      σ * wellBalancedFbmConst H *
        (fbmPlusKernel t (H - 1 / 2) x + fbmMinusKernel t (H - 1 / 2) x) := by
  rfl

/-- Evaluation of `Papers.arxiv_2604_22813.wellBalancedFbmLiteralKernel`. -/
@[simp, grind =]
theorem wellBalancedFbmLiteralKernel_apply (σ H t x : ℝ) :
    wellBalancedFbmLiteralKernel σ H t x =
      σ * wellBalancedFbmConst H *
        (fbmPlusKernel t (H - 1 / 2) x + fbmMinusKernel t (H - 1 / 2) x) := by
  rfl

/-- At `H = 1 / 2`, the additive literal well-balanced kernel vanishes Lebesgue-almost everywhere
(specifically for every `x ∉ {0, t}`). -/
theorem wellBalancedFbmLiteralKernel_half_ae_eq_zero (σ t : ℝ) :
    wellBalancedFbmLiteralKernel σ (1 / 2) t =ᵐ[volume] 0 := by
  have hnull : volume ({(0 : ℝ), t} : Set ℝ) = 0 :=
    measure_union_null (measure_singleton 0) (measure_singleton t)
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  by_contra hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  rcases hmem with ⟨hx0, hxt⟩
  have h1 : (if 0 < t - x then (t - x) ^ (0 : ℝ) else 0) +
      (if 0 < -(t - x) then (-(t - x)) ^ (0 : ℝ) else 0) = 1 := by
    simp only [Real.rpow_zero]
    split_ifs <;> first | linarith | exact absurd (by linarith) hxt
  have h2 : (if 0 < -x then (-x) ^ (0 : ℝ) else 0) +
      (if 0 < x then x ^ (0 : ℝ) else 0) = 1 := by
    simp only [Real.rpow_zero]
    split_ifs <;> first | linarith | exact absurd (by linarith) hx0
  apply hx
  simp only [wellBalancedFbmLiteralKernel_apply, sub_self, fbmPlusKernel_apply,
    fbmMinusKernel_apply, Pi.zero_apply]
  linear_combination (σ * wellBalancedFbmConst (1 / 2)) * (h1 - h2)

/-- At `H = 1 / 2`, the additive kernel `wellBalancedFbmLiteralKernel σ (1 / 2) t` belongs to
`L²(ℝ)` (as the zero class). -/
theorem memLp_wellBalancedFbmLiteralKernel_half (σ t : ℝ) :
    MemLp (wellBalancedFbmLiteralKernel σ (1 / 2) t) 2 volume :=
  (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 volume).ae_eq
    (wellBalancedFbmLiteralKernel_half_ae_eq_zero σ t).symm

/-- At `H = 1 / 2`, the square of the additive kernel `f_+ + f_-` has zero Lebesgue integral
on `ℝ` for every scale `σ` and time `t`. -/
theorem wellBalancedFbmLiteralKernel_half_integral_sq_eq_zero (σ t : ℝ) :
    ∫ x : ℝ, (wellBalancedFbmLiteralKernel σ (1 / 2) t x) ^ 2 = 0 := by
  have hae : (fun x : ℝ ↦ (wellBalancedFbmLiteralKernel σ (1 / 2) t x) ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [wellBalancedFbmLiteralKernel_half_ae_eq_zero σ t] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, zero_pow two_ne_zero]
  simp only [integral_congr_ae hae, Pi.zero_apply, integral_zero]

/-- On a genuine two-sided Wiener product space `(Ω₁ × Ω₂, P₁.prod P₂)` with standing
parameters `H₁ = H₂ = 1 / 2`, `ρ = 1`, `σ₁ = σ₂ = 1`, the two-sided Wiener integral of the
additive kernel `wellBalancedFbmLiteralKernel 1 (1 / 2) 1` has variance `0 ≠ 1`, whereas the
repaired well-balanced coordinate process `bivariateFbmCoord` has unit variance `1`. -/
theorem exists_wellBalancedLiteralKernel_half_var_zero :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let φLit : Lp ℝ 2 (volume : Measure ℝ) :=
        (memLp_wellBalancedFbmLiteralKernel_half 1 1).toLp
          (wellBalancedFbmLiteralKernel 1 (1 / 2) 1)
      let Xlit : Ω₁ × Ω₂ → ℝ := fun ω ↦ twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φLit ω.1
      let Z := bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .wellBalanced
        (1 / 2) (1 / 2) 1 1 1
      ∫ x : ℝ, (wellBalancedFbmLiteralKernel 1 (1 / 2) 1 x) ^ 2 = 0 ∧
        Var[Xlit; P₁.prod P₂] = 0 ∧ Var[Z 0 1; P₁.prod P₂] = (1 : ℝ) ^ 2 ∧
        Var[Xlit; P₁.prod P₂] ≠ Var[Z 0 1; P₁.prod P₂] := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  let φLit : Lp ℝ 2 (volume : Measure ℝ) :=
    (memLp_wellBalancedFbmLiteralKernel_half 1 1).toLp (wellBalancedFbmLiteralKernel 1 (1 / 2) 1)
  have hφ0 : φLit = 0 := by
    apply Lp.ext
    filter_upwards [(memLp_wellBalancedFbmLiteralKernel_half 1 1).coeFn_toLp,
      wellBalancedFbmLiteralKernel_half_ae_eq_zero 1 1, Lp.coeFn_zero ℝ 2 volume] with x h1 h2 h3
    rw [h1, h2, h3]
  have hX_ae : (fun ω : Ω₁ × Ω₂ ↦ twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φLit ω.1) =ᵐ[
      P₁.prod P₂] 0 := by
    have hae1 : ⇑(twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φLit) =ᵐ[P₁] 0 := by
      rw [hφ0, map_zero]
      exact Lp.coeFn_zero ℝ 2 P₁
    exact (measurePreserving_fst (μ := P₁) (ν := P₂)).quasiMeasurePreserving.ae hae1
  have hvar_lit :
      Var[fun ω : Ω₁ × Ω₂ ↦ twoSidedWienerIntegral hpos₁ hneg₁ hind₁ φLit ω.1; P₁.prod P₂] = 0 := by
    rw [variance_congr hX_ae, variance_zero]
  have hvar_rep :
      Var[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .wellBalanced
          (1 / 2) (1 / 2) 1 1 1 0 1; P₁.prod P₂] = (1 : ℝ) ^ 2 := by
    simpa only [↓reduceIte] using
      bivariateFbmCoord_variance_one hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .wellBalanced
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 0
  refine ⟨wellBalancedFbmLiteralKernel_half_integral_sq_eq_zero 1 1, hvar_lit, hvar_rep, ?_⟩
  rw [hvar_lit, hvar_rep]
  norm_num

/-! ### 2. Bivariate fBm Covariance Formula Discrepancies -/

/-- On a genuine two-sided Wiener product space at `H₁ = H₂ = 1 / 2`, `ρ = 1`, `σ₁ = σ₂ = 1`,
and `s = t = 2`, `cov[Z₀ 2, Z₀ 2; P₁.prod P₂] = 2`, which disagrees with replacing `H_j + H_k`
by `H_j * H_k` in one or both marginal terms of the fBm covariance display. -/
theorem exists_bivariateFbm_cov_exponent_ne (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Z := bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1
      cov[Z 0 2, Z 0 2; P₁.prod P₂] = 2 ∧
        cov[Z 0 2, Z 0 2; P₁.prod P₂] ≠
          ((1 : ℝ) * 1 / 2) *
            (bivariateFbmWeight kind (1 / 2) (1 / 2) 1 2 * |(2 : ℝ)| ^ ((1 / 2 : ℝ) + 1 / 2) +
              bivariateFbmWeight kind (1 / 2) (1 / 2) 1 (-2) * |(2 : ℝ)| ^ ((1 / 2 : ℝ) * (1 / 2)) -
              bivariateFbmWeight kind (1 / 2) (1 / 2) 1 (2 - 2) *
                |(2 - 2 : ℝ)| ^ ((1 / 2 : ℝ) + 1 / 2)) ∧
        cov[Z 0 2, Z 0 2; P₁.prod P₂] ≠
          (1 / 2 : ℝ) *
            (|(2 : ℝ)| ^ ((1 / 2 : ℝ) * (1 / 2)) + |(2 : ℝ)| ^ ((1 / 2 : ℝ) * (1 / 2)) - 0) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hcov :
      cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1 0 2,
        bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1 0 2;
        P₁.prod P₂] = 2 := by
    rw [bivariateFbmCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 0 0 2 2]
    simp only [bivariateFbmCovEntry_apply, ↓reduceIte, bivariateFbmCov_apply,
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have hlt : (2 : ℝ) ^ ((1 / 2 : ℝ) * (1 / 2)) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1)
  refine ⟨hcov, ?_, ?_⟩
  · rw [hcov,
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num; linarith
  · rw [hcov]; norm_num; linarith

/-- On a genuine two-sided Wiener product space at `H₁ = H₂ = 1 / 3`, `ρ = 1`, `σ₁ = σ₂ = 1`,
and `s = t = 1`, `cov[Z₀ 1, Z₁ 1; P₁.prod P₂] = 1`, whereas replacing `sin((H₁ + H₂)π/2)` with
`cos((H₁ + H₂)π/2)` in the `ρ₁₂` denominator produces `√3 > 1`, exceeding the Cauchy–Schwarz
bound `σ₁ * σ₂ = 1`, and vanishes in the denominator at `H₁ = H₂ = 1 / 2`. -/
theorem exists_bivariateFbm_rho_cos_denom_gt_one (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Z := bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 3) (1 / 3) 1 1 1
      let rhoCosLit : ℝ :=
        (1 : ℝ) * Real.sqrt (Real.Gamma (2 * (1 / 3 : ℝ) + 1) * Real.Gamma (2 * (1 / 3 : ℝ) + 1) *
            Real.sin (Real.pi * (1 / 3 : ℝ)) * Real.sin (Real.pi * (1 / 3 : ℝ))) /
          (Real.Gamma ((1 / 3 : ℝ) + 1 / 3 + 1) * Real.cos (((1 / 3 : ℝ) + 1 / 3) * Real.pi / 2)) *
          Real.cos (((1 / 3 : ℝ) - 1 / 3) * Real.pi / 2)
      cov[Z 0 1, Z 1 1; P₁.prod P₂] = 1 ∧ rhoCosLit = Real.sqrt 3 ∧
        cov[Z 0 1, Z 1 1; P₁.prod P₂] < rhoCosLit ∧
        Real.Gamma ((1 / 2 : ℝ) + 1 / 2 + 1) *
          Real.cos (((1 / 2 : ℝ) + 1 / 2) * Real.pi / 2) = 0 := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hcov :
      cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 3) (1 / 3) 1 1 1 0 1,
        bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 3) (1 / 3) 1 1 1 1 1;
        P₁.prod P₂] = 1 := by
    rw [bivariateFbmCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 0 1 1 1]
    simp only [bivariateFbmCovEntry_apply, fin2_one_ne_zero, ↓reduceIte, bivariateFbmCov_apply,
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
    norm_num
  have hΓ : 0 < Real.Gamma (5 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hsqrt3 :
      (1 : ℝ) * Real.sqrt (Real.Gamma (2 * (1 / 3 : ℝ) + 1) * Real.Gamma (2 * (1 / 3 : ℝ) + 1) *
          Real.sin (Real.pi * (1 / 3 : ℝ)) * Real.sin (Real.pi * (1 / 3 : ℝ))) /
        (Real.Gamma ((1 / 3 : ℝ) + 1 / 3 + 1) * Real.cos (((1 / 3 : ℝ) + 1 / 3) * Real.pi / 2)) *
        Real.cos (((1 / 3 : ℝ) - 1 / 3) * Real.pi / 2) = Real.sqrt 3 := by
    rw [show 2 * (1 / 3 : ℝ) + 1 = 5 / 3 by norm_num, show (1 / 3 : ℝ) + 1 / 3 + 1 = 5 / 3 by
        norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
      show ((1 / 3 : ℝ) + 1 / 3) * Real.pi / 2 = Real.pi / 3 by ring,
      show ((1 / 3 : ℝ) - 1 / 3) * Real.pi / 2 = 0 by norm_num,
      Real.cos_zero, Real.sin_pi_div_three, Real.cos_pi_div_three,
      show Real.Gamma (5 / 3) * Real.Gamma (5 / 3) * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) =
        (Real.Gamma (5 / 3) * (Real.sqrt 3 / 2)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp [hΓ.ne']
  have hden0 : Real.Gamma ((1 / 2 : ℝ) + 1 / 2 + 1) *
      Real.cos (((1 / 2 : ℝ) + 1 / 2) * Real.pi / 2) = 0 := by
    rw [show ((1 / 2 : ℝ) + 1 / 2) * Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two,
      mul_zero]
  refine ⟨hcov, hsqrt3, ?_, hden0⟩
  rw [hcov, hsqrt3]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- On a genuine two-sided Wiener product space for `.wellBalanced` 2d fBm at `H₁ = 1 / 4`,
`H₂ = 3 / 4`, `ρ = 1`, `σ₁ = σ₂ = 1`, `s = t = 1`, `cov[Z₀ 1, Z₁ 1; P₁.prod P₂]` equals
`bivariateFbmRho .wellBalanced (1 / 4) (3 / 4) 1 > 0`, which strictly exceeds
`bivariateFbmRho .wellBalanced (1 / 4) (3 / 4) 1 * Real.cos ((3 / 4 - 1 / 4) * Real.pi / 2)`. -/
theorem exists_bivariateFbm_wellBalanced_extra_cos_ne :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Z := bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .wellBalanced
        (1 / 4) (3 / 4) 1 1 1
      cov[Z 0 1, Z 1 1; P₁.prod P₂] = bivariateFbmRho .wellBalanced (1 / 4) (3 / 4) 1 ∧
        cov[Z 0 1, Z 1 1; P₁.prod P₂] ≠
          bivariateFbmRho .wellBalanced (1 / 4) (3 / 4) 1 *
            Real.cos (((3 / 4 : ℝ) - 1 / 4) * Real.pi / 2) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hcov : cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .wellBalanced
        (1 / 4) (3 / 4) 1 1 1 0 1,
      bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .wellBalanced
        (1 / 4) (3 / 4) 1 1 1 1 1; P₁.prod P₂] =
      bivariateFbmRho .wellBalanced (1 / 4) (3 / 4) 1 := by
    rw [bivariateFbmCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .wellBalanced
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 0 1 1 1,
      bivariateFbmCovEntry_apply]
    simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFbmCov_apply, bivariateFbmWeight_apply,
      bivariateFbmEta_apply]
    norm_num; ring
  have hρ_pos : 0 < bivariateFbmRho .wellBalanced (1 / 4) (3 / 4) 1 := by
    rw [bivariateFbmRho_apply]
    have hΓ1 : 0 < Real.Gamma (2 * (1 / 4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hΓ2 : 0 < Real.Gamma (2 * (3 / 4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hΓ12 : 0 < Real.Gamma ((1 / 4 : ℝ) + 3 / 4 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hs1 := sin_pi_mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hs2 := sin_pi_mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    have hs12 := sin_half_pi_mul_pos (by norm_num : (0 : ℝ) < 1 / 4 + 3 / 4) (by norm_num)
    positivity
  have hcos_lt : Real.cos (((3 / 4 : ℝ) - 1 / 4) * Real.pi / 2) < 1 := by
    rw [show ((3 / 4 : ℝ) - 1 / 4) * Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  refine ⟨hcov, ?_⟩
  rw [hcov]
  nlinarith

/-- On a genuine two-sided Wiener product space for `.causal` 2d fBm at `H₁ = 1 / 4`,
`H₂ = 1 / 2`, `ρ = 1`, `σ₁ = σ₂ = 1`, `bivariateFbmEta .causal (1 / 4) (1 / 2) 1 < 0`, so
`cov[Z₀ 2, Z₁ 1; P₁.prod P₂]` disagrees with omitting the minus sign on `η₁₂` (and satisfies
`cov[Z₀ 2, Z₁ 1; P₁.prod P₂] < cov[Z₀ 1, Z₁ 2; P₁.prod P₂]` as well as
`cov[Z₀ (-1), Z₁ 1; P₁.prod P₂] - cov[Z₀ 1, Z₁ (-1); P₁.prod P₂] < 0`). -/
theorem exists_bivariateFbm_causal_eta_sign_ne :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Z := bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal
        (1 / 4) (1 / 2) 1 1 1
      let rho12 := bivariateFbmRho .causal (1 / 4) (1 / 2) 1
      let etaLit := -bivariateFbmEta .causal (1 / 4) (1 / 2) 1
      bivariateFbmEta .causal (1 / 4) (1 / 2) 1 < 0 ∧
        cov[Z 0 2, Z 1 1; P₁.prod P₂] < cov[Z 0 1, Z 1 2; P₁.prod P₂] ∧
        cov[Z 0 (-1), Z 1 1; P₁.prod P₂] - cov[Z 0 1, Z 1 (-1); P₁.prod P₂] < 0 ∧
        cov[Z 0 2, Z 1 1; P₁.prod P₂] ≠
          (1 / 2 : ℝ) * ((rho12 - etaLit * Real.sign 2) * |(2 : ℝ)| ^ (3 / 4 : ℝ) +
            (rho12 - etaLit * Real.sign (-1)) * |(1 : ℝ)| ^ (3 / 4 : ℝ) -
            (rho12 - etaLit * Real.sign (2 - 1)) * |(2 - 1 : ℝ)| ^ (3 / 4 : ℝ)) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hη_neg : bivariateFbmEta .causal (1 / 4) (1 / 2) 1 < 0 := by
    rw [bivariateFbmEta_apply, ite_eq_right (by norm_num : (1 / 4 : ℝ) + 1 / 2 ≠ 1)]
    have hΓ1 : 0 < Real.Gamma (2 * (1 / 4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hΓ2 : 0 < Real.Gamma (2 * (1 / 2 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hΓ12 : 0 < Real.Gamma ((1 / 4 : ℝ) + 1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hs1 := sin_pi_mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hs2 := sin_pi_mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hcos : 0 < Real.cos (((1 / 4 : ℝ) + 1 / 2) * Real.pi / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hs_diff := sin_half_pi_mul_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 4) (by norm_num)
    rw [neg_mul, one_mul, neg_div, neg_mul, neg_lt_zero]
    positivity
  have h2_pow : (2 : ℝ) ^ (3 / 4 : ℝ) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (3 / 4 : ℝ) < 1)
  have hcov21 := fbm_causal_14_12_cov hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ 1 2
  have hcov12 := fbm_causal_14_12_cov hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ 2 1
  have hcov_neg1 := fbm_causal_14_12_cov hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ 1 (-1)
  have hcov_pos1 := fbm_causal_14_12_cov hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ (-1) 1
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 2 - 1),
    show |(2 : ℝ)| = 2 by norm_num, show |(1 : ℝ)| = 1 by norm_num,
    show |(2 - 1 : ℝ)| = 1 by norm_num, Real.one_rpow] at hcov21
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 1),
    Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
    Real.sign_of_neg (by norm_num : (1 - 2 : ℝ) < 0),
    show |(1 : ℝ)| = 1 by norm_num, show |(2 : ℝ)| = 2 by norm_num,
    show |(1 - 2 : ℝ)| = 1 by norm_num, Real.one_rpow] at hcov12
  rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
    Real.sign_of_neg (by norm_num : (-1 - 1 : ℝ) < 0),
    show |(-1 : ℝ)| = 1 by norm_num, show |(1 : ℝ)| = 1 by norm_num,
    show |(-1 - 1 : ℝ)| = 2 by norm_num, Real.one_rpow] at hcov_neg1
  rw [neg_neg, Real.sign_of_pos (by norm_num : (0 : ℝ) < 1),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 - (-1)),
    show |(1 : ℝ)| = 1 by norm_num, show |(-1 : ℝ)| = 1 by norm_num,
    show |(1 - (-1) : ℝ)| = 2 by norm_num, Real.one_rpow] at hcov_pos1
  have hprod_neg : bivariateFbmEta .causal (1 / 4) (1 / 2) 1 * (2 - (2 : ℝ) ^ (3 / 4 : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos hη_neg (by linarith)
  refine ⟨hη_neg, ?_, ?_, ?_⟩
  · rw [hcov21, hcov12]; linarith
  · rw [hcov_neg1, hcov_pos1]; linarith
  · rw [hcov21, Real.sign_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 2 - 1),
      show |(2 : ℝ)| = 2 by norm_num, show |(1 : ℝ)| = 1 by norm_num,
      show |(2 - 1 : ℝ)| = 1 by norm_num, Real.one_rpow]
    intro heq
    have : 2 * bivariateFbmEta .causal (1 / 4) (1 / 2) 1 * (2 - (2 : ℝ) ^ (3 / 4 : ℝ)) = 0 := by
      linarith
    linarith

/-- On a genuine two-sided Wiener product space for `.causal` 2d fBm on the critical line
`H₁ + H₂ = 1` (`H₁ = 1 / 4`, `H₂ = 3 / 4`, `ρ = 1`, `σ₁ = σ₂ = 1`, `s = 1`, `t = 2`),
`0 < bivariateFbmEta .causal (1 / 4) (3 / 4) 1` (while `cos((H₁ + H₂)π/2) = 0`), producing a
strict logarithmic time-reversal asymmetry `cov[Z₀ 2, Z₁ 1; μ] < cov[Z₀ 1, Z₁ 2; μ]`. -/
theorem exists_bivariateFbm_causal_eta_critical_line_ne :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Z := bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal
        (1 / 4) (3 / 4) 1 1 1
      0 < bivariateFbmEta .causal (1 / 4) (3 / 4) 1 ∧
        Real.cos (((1 / 4 : ℝ) + 3 / 4) * Real.pi / 2) = 0 ∧
        cov[Z 0 2, Z 1 1; P₁.prod P₂] =
          bivariateFbmRho .causal (1 / 4) (3 / 4) 1 -
            bivariateFbmEta .causal (1 / 4) (3 / 4) 1 * Real.log 2 ∧
        cov[Z 0 1, Z 1 2; P₁.prod P₂] =
          bivariateFbmRho .causal (1 / 4) (3 / 4) 1 +
            bivariateFbmEta .causal (1 / 4) (3 / 4) 1 * Real.log 2 ∧
        cov[Z 0 2, Z 1 1; P₁.prod P₂] ≠ cov[Z 0 1, Z 1 2; P₁.prod P₂] := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hη_pos : 0 < bivariateFbmEta .causal (1 / 4) (3 / 4) 1 := by
    rw [bivariateFbmEta_apply, ite_eq_left (by norm_num : (1 / 4 : ℝ) + 3 / 4 = 1)]
    have hΓ1 : 0 < Real.Gamma (2 * (1 / 4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hΓ2 : 0 < Real.Gamma (2 * (3 / 4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hs1 := sin_pi_mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hs2 := sin_pi_mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    have hs_diff := sin_half_pi_mul_pos (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 4) (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hcos0 : Real.cos (((1 / 4 : ℝ) + 3 / 4) * Real.pi / 2) = 0 := by
    rw [show ((1 / 4 : ℝ) + 3 / 4) * Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcov21 := fbm_causal_14_34_cov hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ 1 2
  have hcov12 := fbm_causal_14_34_cov hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ 2 1
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2),
    show |(2 : ℝ)| = 2 by norm_num, show |(1 : ℝ)| = 1 by norm_num,
    show |(2 - 1 : ℝ)| = 1 by norm_num, Real.log_one] at hcov21
  rw [Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
    Real.sign_of_neg (by norm_num : (1 - 2 : ℝ) < 0),
    show |(1 : ℝ)| = 1 by norm_num, show |(2 : ℝ)| = 2 by norm_num,
    show |(1 - 2 : ℝ)| = 1 by norm_num, Real.log_one] at hcov12
  have hcov21' :
      cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (3 / 4) 1 1 1 0 2,
        bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (3 / 4) 1 1 1 1 1;
        P₁.prod P₂] =
      bivariateFbmRho .causal (1 / 4) (3 / 4) 1 -
        bivariateFbmEta .causal (1 / 4) (3 / 4) 1 * Real.log 2 := by
    rw [hcov21]; ring
  have hcov12' :
      cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (3 / 4) 1 1 1 0 1,
        bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (3 / 4) 1 1 1 1 2;
        P₁.prod P₂] =
      bivariateFbmRho .causal (1 / 4) (3 / 4) 1 +
        bivariateFbmEta .causal (1 / 4) (3 / 4) 1 * Real.log 2 := by
    rw [hcov12]; ring
  refine ⟨hη_pos, hcos0, hcov21', hcov12', ?_⟩
  rw [hcov21', hcov12']
  linarith [mul_pos hη_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

/-! ### 3. Bivariate fGn Covariance Formula Discrepancies -/

/-- On a genuine two-sided Wiener product space at `H₁ = H₂ = 1 / 2`, `ρ = 1 / 2`, `σ₁ = σ₂ = 1`,
`n = 0`, `h = 0`, `cov[b₀ 0, b₁ 0; P₁.prod P₂] = 1 / 2`, whereas multiplying the already
`ρ₁₂`-weighted formula by an extra outer `ρ₁₂ = 1 / 2` yields `1 / 4 ≠ 1 / 2`. -/
theorem exists_bivariateFgn_extra_rho_ne (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
        (1 / 2) (1 / 2) (1 / 2) 1 1
      cov[b 0 0, b 1 0; P₁.prod P₂] = 1 / 2 ∧
        cov[b 0 0, b 1 0; P₁.prod P₂] ≠
          bivariateFbmRho kind (1 / 2) (1 / 2) (1 / 2) *
            bivariateFgnCov kind (1 / 2) (1 / 2) (1 / 2) 1 1 0 := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hrho : bivariateFbmRho kind (1 / 2) (1 / 2) (1 / 2) = 1 / 2 :=
    bivariateFbmRho_self (by norm_num) (by norm_num) kind (1 / 2)
  have hfg : bivariateFgnCov kind (1 / 2) (1 / 2) (1 / 2) 1 1 0 = 1 / 2 := by
    rw [bivariateFgnCov_apply, bivariateFbmWeight_apply, bivariateFbmWeight_apply,
      bivariateFbmWeight_apply, hrho, bivariateFbmEta_self_eq_zero]
    simp only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ↓reduceIte, zero_mul, sub_zero,
      Real.rpow_one]
    norm_num
  have hcov : cov[bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
        (1 / 2) (1 / 2) (1 / 2) 1 1 0 0,
      bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
        (1 / 2) (1 / 2) (1 / 2) 1 1 1 0; P₁.prod P₂] = 1 / 2 := by
    rw [bivariateFgnCoord_covariance_sub_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      sub_zero, bivariateFgnCovEntry_apply]
    simpa only [fin2_one_ne_zero, ↓reduceIte] using hfg
  refine ⟨hcov, ?_⟩
  rw [hcov, hrho, hfg]
  norm_num

/-- At `H₁ = H₂ = 1 / 2`, `ρ = 1`, `σ₁ = σ₂ = 1`, `n = 2`, `h = -2` (exponent `H₁ + H₂ = 1`),
`cov[b₀ 0, b₀ 2; P₁.prod P₂] = 0`, whereas omitting absolute values on `h + 1` and `h` yields
`(1 / 2) * ((-1) + 3 - 2 * (-2)) = 3 ≠ 0`. -/
theorem exists_bivariateFgn_missing_abs_half_ne (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1
      cov[b 0 0, b 0 2; P₁.prod P₂] = 0 ∧
        cov[b 0 0, b 0 2; P₁.prod P₂] ≠
          (1 / 2 : ℝ) * (((-2 + 1 : ℝ) ^ (1 : ℝ)) + |(-2 - 1 : ℝ)| ^ (1 : ℝ) -
            2 * ((-2 : ℝ) ^ (1 : ℝ))) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hcov : cov[bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1
        0 0,
      bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1 0 2;
      P₁.prod P₂] = 0 := by
    rw [bivariateFgnCoord_covariance_sub_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (0 - 2 : ℤ) = -2 by norm_num]
    simp only [bivariateFgnCovEntry_apply, ↓reduceIte, bivariateFgnCov_apply,
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  refine ⟨hcov, ?_⟩
  rw [hcov]
  norm_num

/-! ### 4. Cyclic Autocorrelation Frequency Degeneracies -/

/-- When `ω₀ = 0`, `H₁ = H₂ = 1 / 2`, `ρ = 0`, `σ₁ = 2`, `σ₂ = 1`, the modes `0`, `2ω₀`, and
`-2ω₀` coincide (`e^{±i 2ω₀ n} = 1`), so `cov[Y n, Y n; P₁.prod P₂] = 4` for every `n : ℕ`,
merging `R_Y^{2ω₀}(0) = R_Y^{-2ω₀}(0) = 3 / 4` into `R_Y^0(0) = 5 / 2 ≠ 4`. -/
theorem exists_cfgn_mode_collision_zero (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Y := cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 0 2 1 0
      (∀ n : ℕ, cov[Y (n : ℤ), Y (n : ℤ); P₁.prod P₂] = 4) ∧
        cfgnCafZero kind (1 / 2) (1 / 2) 0 2 1 0 0 = (5 / 2 : ℂ) ∧
        cfgnCafPos kind (1 / 2) (1 / 2) 0 2 1 0 0 = (3 / 4 : ℂ) ∧
        cfgnCafNeg kind (1 / 2) (1 / 2) 0 2 1 0 0 = (3 / 4 : ℂ) ∧
        cfgnCafZero kind (1 / 2) (1 / 2) 0 2 1 0 0 ≠ (4 : ℂ) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  obtain ⟨hg11, hg22, hg01, hg10⟩ := cfgn_half_2_1_entries kind
  have hcov : ∀ n : ℕ,
      cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 0 2 1 0 (n : ℤ),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 0 2 1 0 (n : ℤ);
        P₁.prod P₂] = 4 := by
    intro n
    have hc := cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : |(0 : ℝ)| ≤ 1) 2 1 0 (n : ℤ) 0
    rw [add_zero] at hc
    rw [hc, cfgnAcvf_apply, cfgnAcvfStat_apply, cfgnAcvfCyc_apply, hg11, hg22, hg01, hg10]
    norm_num
  have hcaf0 : cfgnCafZero kind (1 / 2) (1 / 2) 0 2 1 0 0 = (5 / 2 : ℂ) := by
    rw [cfgnCafZero_apply, cfgnAcvfStat_apply, hg11, hg22, hg01, hg10]; norm_num
  have hcafPos : cfgnCafPos kind (1 / 2) (1 / 2) 0 2 1 0 0 = (3 / 4 : ℂ) := by
    rw [cfgnCafPos_apply, hg11, hg22, hg01, hg10]; norm_num
  have hcafNeg : cfgnCafNeg kind (1 / 2) (1 / 2) 0 2 1 0 0 = (3 / 4 : ℂ) := by
    rw [cfgnCafNeg_eq, hg11, hg22, hg01, hg10]; norm_num
  refine ⟨hcov, hcaf0, hcafPos, hcafNeg, ?_⟩
  rw [hcaf0]; norm_num

/-- When `ω₀ = π / 2`, `H₁ = H₂ = 1 / 2`, `ρ = 0`, `σ₁ = 2`, `σ₂ = 1`, the nonzero cyclic
frequencies `2ω₀ = π` and `-2ω₀ = -π` coincide modulo `2π` (`e^{i 2ω₀ n} = e^{-i 2ω₀ n}`),
combining `R_Y^{±2ω₀}(0) = 3 / 4` into the single alternating mode `(3 / 2) * (-1) ^ n`. -/
theorem exists_cfgn_mode_collision_pi_div_two (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Y := cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
        (1 / 2) (1 / 2) 0 2 1 (Real.pi / 2)
      (∀ n : ℕ, cov[Y (n : ℤ), Y (n : ℤ); P₁.prod P₂] = 5 / 2 + (3 / 2) * (-1 : ℝ) ^ n) ∧
        cfgnCafPos kind (1 / 2) (1 / 2) 0 2 1 (Real.pi / 2) 0 = (3 / 4 : ℂ) ∧
        cfgnCafNeg kind (1 / 2) (1 / 2) 0 2 1 (Real.pi / 2) 0 = (3 / 4 : ℂ) ∧
        ∀ n : ℕ, Complex.exp (Complex.I * (2 * (Real.pi / 2) : ℂ) * (n : ℂ)) =
          Complex.exp (-Complex.I * (2 * (Real.pi / 2) : ℂ) * (n : ℂ)) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  obtain ⟨hg11, hg22, hg01, hg10⟩ := cfgn_half_2_1_entries kind
  have hcov : ∀ n : ℕ,
      cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
          (1 / 2) (1 / 2) 0 2 1 (Real.pi / 2) (n : ℤ),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
          (1 / 2) (1 / 2) 0 2 1 (Real.pi / 2) (n : ℤ); P₁.prod P₂] =
        5 / 2 + (3 / 2) * (-1 : ℝ) ^ n := by
    intro n
    have hc := cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : |(0 : ℝ)| ≤ 1) 2 1 (Real.pi / 2) (n : ℤ) 0
    rw [add_zero] at hc
    rw [hc, cfgnAcvf_apply, cfgnAcvfStat_apply, cfgnAcvfCyc_apply, hg11, hg22, hg01, hg10]
    simp only [Int.cast_zero, mul_zero, Real.cos_zero, Real.sin_zero, add_zero, sub_self,
      Int.cast_natCast, show Real.pi / 2 * (2 * (n : ℝ)) = (n : ℝ) * Real.pi by ring,
      Real.cos_nat_mul_pi]
    ring
  have hcafPos : cfgnCafPos kind (1 / 2) (1 / 2) 0 2 1 (Real.pi / 2) 0 = (3 / 4 : ℂ) := by
    rw [cfgnCafPos_apply, hg11, hg22, hg01, hg10]; norm_num
  have hcafNeg : cfgnCafNeg kind (1 / 2) (1 / 2) 0 2 1 (Real.pi / 2) 0 = (3 / 4 : ℂ) := by
    rw [cfgnCafNeg_eq, hg11, hg22, hg01, hg10]; norm_num
  refine ⟨hcov, hcafPos, hcafNeg, fun n ↦ ?_⟩
  rw [show Complex.I * (2 * (Real.pi / 2 : ℂ)) * (n : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) *
        Complex.I by push_cast; ring,
    show -Complex.I * (2 * (Real.pi / 2 : ℂ)) * (n : ℂ) =
      ((-((n : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  have hsin : Complex.sin ((n : ℂ) * (Real.pi : ℂ)) = 0 := by
    exact_mod_cast Real.sin_nat_mul_pi n
  rw [Complex.cos_neg, Complex.sin_neg, hsin]
  simp

/-- When `H₁ = H₂ = H`, `σ₁ = σ₂ = σ`, and `ρ = 0`, the positive-frequency cyclic autocorrelation
function `cfgnCafPos` vanishes identically for every lag `h : ℤ`. -/
theorem cfgnCafPos_eq_zero_of_eq_params (kind : BivariateFbmKind) (H σ ω₀ : ℝ) (h : ℤ) :
    cfgnCafPos kind H H 0 σ σ ω₀ h = 0 := by
  rw [cfgnCafPos_apply, bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply,
    bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply]
  simp only [fin2_one_ne_zero, ↓reduceIte, sub_self, bivariateFgnCov_rho_zero, add_zero,
    Complex.ofReal_zero, mul_zero]

/-- When `H₁ = H₂ = H`, `σ₁ = σ₂ = σ`, and `ρ = 0`, the negative-frequency cyclic autocorrelation
function `cfgnCafNeg` vanishes identically for every lag `h : ℤ`. -/
theorem cfgnCafNeg_eq_zero_of_eq_params (kind : BivariateFbmKind) (H σ ω₀ : ℝ) (h : ℤ) :
    cfgnCafNeg kind H H 0 σ σ ω₀ h = 0 := by
  rw [cfgnCafNeg_apply, cfgnCafPos_eq_zero_of_eq_params, map_zero]

/-- On a genuine two-sided Wiener product space, for any `H ∈ (0, 1)`, `σ > 0`, and `ω₀ : ℝ`,
when `(H₁, σ₁, ρ) = (H₂, σ₂, 0) = (H, σ, 0)` the cyclic ACVF component and `±2ω₀` CAFs vanish
identically, leaving the cfGn covariance time-invariant (purely stationary). -/
theorem exists_cfgn_vanishing_cyclic_acvf_of_eq_params (kind : BivariateFbmKind)
    {H σ : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hσ : 0 < σ) (ω₀ : ℝ) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Y := cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H H 0 σ σ ω₀
      0 < σ ∧ ∀ n h : ℤ,
        cov[Y (n + h), Y n; P₁.prod P₂] = cfgnAcvfStat kind H H 0 σ σ ω₀ h ∧
        cfgnAcvfCyc kind H H 0 σ σ ω₀ n h = 0 ∧
        cfgnCafPos kind H H 0 σ σ ω₀ h = 0 ∧
        cfgnCafNeg kind H H 0 σ σ ω₀ h = 0 := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, hσ, fun n h ↦ ?_⟩
  have hcyc0 : cfgnAcvfCyc kind H H 0 σ σ ω₀ n h = 0 := by
    rw [cfgnAcvfCyc_apply, bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply,
      bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply]
    simp only [fin2_one_ne_zero, ↓reduceIte, sub_self, bivariateFgnCov_rho_zero, zero_mul,
      add_zero, mul_zero]
  have hcov := cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
    hH0 hH1 hH0 hH1 (by norm_num : |(0 : ℝ)| ≤ 1) σ σ ω₀ n h
  rw [cfgnAcvf_apply, hcyc0, add_zero] at hcov
  exact ⟨hcov, hcyc0, cfgnCafPos_eq_zero_of_eq_params kind H σ ω₀ h,
    cfgnCafNeg_eq_zero_of_eq_params kind H σ ω₀ h⟩

/-! ### 5. Large-Lag Asymptotic Phase Branch and `IsEquivalent` Counterexamples -/

/-- On a genuine two-sided Wiener product space at `H₁ = H₂ = 1 / 4`, `ρ = 0`, `σ₁ = σ₂ = 1`,
`ω₀ = 0`, `n = 0`, `c₁₁ + c₂₂ = -1 / 4 < 0` and `cov[Y h, Y 0; μ] / h ^ (-3 / 2)` converges to
`-1 / 8`, whereas substituting `φ_stat = Real.arctan ((c₂₁ - c₁₂) / (c₁₁ + c₂₂)) = 0` yields the
positive prefactor `+1 / 8 ≠ -1 / 8`. -/
theorem exists_cfgn_acvf_arctan_stat_sign_flip (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Y := cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 4) (1 / 4) 0 1 1 0
      let c11 := bivariateFgnAsymptoticConst kind (1 / 4) (1 / 4) 1 1 1
      let c22 := bivariateFgnAsymptoticConst kind (1 / 4) (1 / 4) 1 1 1
      let c12 := bivariateFgnAsymptoticConst kind (1 / 4) (1 / 4) 0 1 1
      let c21 := bivariateFgnAsymptoticConst kind (1 / 4) (1 / 4) 0 1 1
      let aStat := (1 / 2 : ℝ) * Real.sqrt ((c11 + c22) ^ 2 + (c21 - c12) ^ 2)
      let phiStatLit := Real.arctan ((c21 - c12) / (c11 + c22))
      c11 + c22 < 0 ∧
        aStat * Real.cos (0 - phiStatLit) = 1 / 8 ∧
        Tendsto (fun h : ℕ ↦ cov[Y (h : ℤ), Y 0; P₁.prod P₂] / (h : ℝ) ^ (-3 / 2 : ℝ))
          atTop (𝓝 (-1 / 8 : ℝ)) ∧
        (-1 / 8 : ℝ) ≠ aStat * Real.cos (0 - phiStatLit) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  set c11 := bivariateFgnAsymptoticConst kind (1 / 4) (1 / 4) 1 1 1
  set c12 := bivariateFgnAsymptoticConst kind (1 / 4) (1 / 4) 0 1 1
  have hc11 : c11 = -1 / 8 := by
    dsimp [c11]; rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
  have hc12 : c12 = 0 := by
    dsimp [c12]; rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
  have haStat : (1 / 2 : ℝ) * Real.sqrt ((c11 + c11) ^ 2 + (c12 - c12) ^ 2) *
      Real.cos (0 - Real.arctan ((c12 - c12) / (c11 + c11))) = 1 / 8 := by
    rw [hc11, hc12, show (-1 / 8 + -1 / 8 : ℝ) ^ 2 + (0 - 0) ^ 2 = (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num [Real.arctan_zero]
  have htend : Tendsto (fun h : ℕ ↦
      cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 4) (1 / 4) 0 1 1 0 (h : ℤ),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 4) (1 / 4) 0 1 1 0 0; P₁.prod P₂] /
        (h : ℝ) ^ (-3 / 2 : ℝ)) atTop (𝓝 (-1 / 8 : ℝ)) := by
    have heq : (fun h : ℕ ↦
        cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 4) (1 / 4) 0 1 1 0 (h : ℤ),
          cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 4) (1 / 4) 0 1 1 0 0; P₁.prod P₂] /
          (h : ℝ) ^ (-3 / 2 : ℝ)) =
        fun h : ℕ ↦ bivariateFgnCov kind (1 / 4) (1 / 4) 1 1 1 (h : ℤ) /
          (h : ℝ) ^ ((1 / 4 : ℝ) + 1 / 4 - 2) := by
      ext h
      rw [cfgn_omega_zero_cov_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
        (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        show (1 / 4 : ℝ) + 1 / 4 - 2 = -3 / 2 by norm_num]
    rw [heq, ← hc11]
    exact tendsto_bivariateFgnCov_div kind (1 / 4) (1 / 4) 1 1 1
  refine ⟨by rw [hc11]; norm_num, haStat, htend, ?_⟩
  rw [haStat]; norm_num

/-- On a genuine two-sided Wiener product space at `H₁ = H₂ = 3 / 4`, `ρ = 0`, `σ₁ = 1`, `σ₂ = 2`,
`ω₀ = 0`, `n = 0`, `c₁₁ - c₂₂ = -9 / 8 < 0` and
`cfgnAcvfCyc kind (3 / 4) (3 / 4) 0 1 2 0 0 h / h ^ (-1 / 2)` converges to `-9 / 16`, whereas
substituting `φ_cyc = Real.arctan ((c₂₁ + c₁₂) / (c₁₁ - c₂₂)) = 0` yields `+9 / 16 ≠ -9 / 16` (and
the total ACVF ratio `cov[Y h, Y 0; μ] / h ^ (-1 / 2)` converges to `3 / 8 ≠ 3 / 2`). -/
theorem exists_cfgn_acvf_arctan_cyc_sign_flip (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Y := cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (3 / 4) (3 / 4) 0 1 2 0
      let c11 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 1 1 1
      let c22 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 1 2 2
      let c12 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 0 1 2
      let c21 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 0 2 1
      let aStat := (1 / 2 : ℝ) * Real.sqrt ((c11 + c22) ^ 2 + (c21 - c12) ^ 2)
      let aCyc := (1 / 2 : ℝ) * Real.sqrt ((c11 - c22) ^ 2 + (c21 + c12) ^ 2)
      let phiCycLit := Real.arctan ((c21 + c12) / (c11 - c22))
      c11 - c22 < 0 ∧
        aCyc * Real.cos (0 - phiCycLit) = 9 / 16 ∧
        Tendsto (fun h : ℕ ↦
            cfgnAcvfCyc kind (3 / 4) (3 / 4) 0 1 2 0 0 (h : ℤ) / (h : ℝ) ^ (-1 / 2 : ℝ))
          atTop (𝓝 (-9 / 16 : ℝ)) ∧
        (-9 / 16 : ℝ) ≠ aCyc * Real.cos (0 - phiCycLit) ∧
        Tendsto (fun h : ℕ ↦ cov[Y (h : ℤ), Y 0; P₁.prod P₂] / (h : ℝ) ^ (-1 / 2 : ℝ))
          atTop (𝓝 (3 / 8 : ℝ)) ∧
        (3 / 8 : ℝ) ≠ aStat * Real.cos 0 + aCyc * Real.cos (0 - phiCycLit) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  set c11 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 1 1 1
  set c22 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 1 2 2
  set c12 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 0 1 2
  set c21 := bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 0 2 1
  have hc11 : c11 = 3 / 8 := by
    dsimp [c11]; rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
  have hc22 : c22 = 3 / 2 := by
    dsimp [c22]; rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
  have hc12 : c12 = 0 := by
    dsimp [c12]; rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
  have hc21 : c21 = 0 := by
    dsimp [c21]; rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
  have haCyc : (1 / 2 : ℝ) * Real.sqrt ((c11 - c22) ^ 2 + (c21 + c12) ^ 2) *
      Real.cos (0 - Real.arctan ((c21 + c12) / (c11 - c22))) = 9 / 16 := by
    rw [hc11, hc22, hc12, hc21, show (3 / 8 - 3 / 2 : ℝ) ^ 2 + (0 + 0) ^ 2 = (9 / 8 : ℝ) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Real.arctan_zero]
  have haStat : (1 / 2 : ℝ) * Real.sqrt ((c11 + c22) ^ 2 + (c21 - c12) ^ 2) * Real.cos 0 =
      15 / 16 := by
    rw [hc11, hc22, hc12, hc21, show (3 / 8 + 3 / 2 : ℝ) ^ 2 + (0 - 0) ^ 2 = (15 / 8 : ℝ) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have htend_cyc : Tendsto (fun h : ℕ ↦
      cfgnAcvfCyc kind (3 / 4) (3 / 4) 0 1 2 0 0 (h : ℤ) / (h : ℝ) ^ (-1 / 2 : ℝ))
      atTop (𝓝 (-9 / 16 : ℝ)) := by
    have heq : (fun h : ℕ ↦
        cfgnAcvfCyc kind (3 / 4) (3 / 4) 0 1 2 0 0 (h : ℤ) / (h : ℝ) ^ (-1 / 2 : ℝ)) =
        fun h : ℕ ↦ (1 / 2 : ℝ) *
          (bivariateFgnCov kind (3 / 4) (3 / 4) 1 1 1 (h : ℤ) /
              (h : ℝ) ^ ((3 / 4 : ℝ) + 3 / 4 - 2) -
            bivariateFgnCov kind (3 / 4) (3 / 4) 1 2 2 (h : ℤ) /
              (h : ℝ) ^ ((3 / 4 : ℝ) + 3 / 4 - 2)) := by
      ext h
      rw [cfgnAcvfCyc_apply, bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply,
        bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply]
      simp only [fin2_one_ne_zero, ↓reduceIte, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
        bivariateFgnCov_rho_zero, add_zero]
      rw [show (3 / 4 : ℝ) + 3 / 4 - 2 = -1 / 2 by norm_num]
      ring
    rw [heq]
    have hlim := ((tendsto_bivariateFgnCov_div kind (3 / 4) (3 / 4) 1 1 1).sub
      (tendsto_bivariateFgnCov_div kind (3 / 4) (3 / 4) 1 2 2)).const_mul (1 / 2 : ℝ)
    change Tendsto _ atTop (𝓝 ((1 / 2 : ℝ) * (c11 - c22))) at hlim
    rw [hc11, hc22] at hlim
    simpa only [show (1 / 2 : ℝ) * (3 / 8 - 3 / 2) = -9 / 16 by norm_num] using hlim
  have htend_tot : Tendsto (fun h : ℕ ↦
      cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (3 / 4) (3 / 4) 0 1 2 0 (h : ℤ),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (3 / 4) (3 / 4) 0 1 2 0 0; P₁.prod P₂] /
        (h : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 (3 / 8 : ℝ)) := by
    have heq : (fun h : ℕ ↦
        cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (3 / 4) (3 / 4) 0 1 2 0 (h : ℤ),
          cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (3 / 4) (3 / 4) 0 1 2 0 0; P₁.prod P₂] /
          (h : ℝ) ^ (-1 / 2 : ℝ)) =
        fun h : ℕ ↦ bivariateFgnCov kind (3 / 4) (3 / 4) 1 1 1 (h : ℤ) /
          (h : ℝ) ^ ((3 / 4 : ℝ) + 3 / 4 - 2) := by
      ext h
      rw [cfgn_omega_zero_cov_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
        (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        show (3 / 4 : ℝ) + 3 / 4 - 2 = -1 / 2 by norm_num]
    rw [heq, ← hc11]
    exact tendsto_bivariateFgnCov_div kind (3 / 4) (3 / 4) 1 1 1
  refine ⟨by rw [hc11, hc22]; norm_num, haCyc, htend_cyc, ?_, htend_tot, ?_⟩
  · rw [haCyc]; norm_num
  · rw [haStat, haCyc]; norm_num

/-- On a genuine two-sided Wiener product space at `H₁ = 1 / 2`, `H₂ = 1 / 4`, `ρ = 0`,
`σ₁ = σ₂ = 1`, `ω₀ = π / 2`, `n = 1`, we have `H₁ > H₂` with `c₁₁ = 0` (so the `H₁ > H₂` leading
term is identically zero), whereas `cov[Y (1 + 2 * m), Y 1; P₁.prod P₂] ≠ 0` for all `m ≥ 1`,
refuting `Asymptotics.IsEquivalent Filter.atTop` with the zero function. -/
theorem exists_cfgn_acvf_asymptotic_not_isEquivalent_half (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let Y := cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 4) 0 1 1 (Real.pi / 2)
      let c11 := bivariateFgnAsymptoticConst kind (1 / 2) (1 / 2) 1 1 1
      c11 = 0 ∧
        (∀ m : ℕ, 1 ≤ m → cov[Y (1 + (2 * m : ℕ) : ℤ), Y 1; P₁.prod P₂] ≠ 0) ∧
        ¬ Asymptotics.IsEquivalent Filter.atTop
          (fun h : ℕ ↦ cov[Y (1 + (h : ℤ)), Y 1; P₁.prod P₂])
          (fun h : ℕ ↦ (c11 / 2) * (h : ℝ) ^ (2 * (1 / 2 : ℝ) - 2) *
            (Real.cos ((Real.pi / 2) * (h : ℝ)) +
              Real.cos ((Real.pi / 2) * (2 * 1 + (h : ℝ))))) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩
  dsimp only
  have hc11 : bivariateFgnAsymptoticConst kind (1 / 2) (1 / 2) 1 1 1 = 0 := by
    rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
  have hg11_zero : ∀ m : ℕ, 1 ≤ m →
      bivariateFgnCov kind (1 / 2) (1 / 2) 1 1 1 (2 * (m : ℤ)) = 0 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    rw [bivariateFgnCov_apply,
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    push_cast
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      abs_of_pos (by linarith : 0 < 2 * (m : ℝ) + 1),
      abs_of_pos (by linarith : 0 < 2 * (m : ℝ) - 1),
      abs_of_pos (by linarith : 0 < 2 * (m : ℝ))]
    ring
  have hg22_neg : ∀ m : ℕ, 1 ≤ m →
      bivariateFgnCov kind (1 / 4) (1 / 4) 1 1 1 (2 * (m : ℤ)) < 0 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    rw [bivariateFgnCov_apply,
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1),
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1),
      bivariateFbmWeight_self_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)]
    push_cast
    rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      abs_of_pos (by linarith : 0 < 2 * (m : ℝ) + 1),
      abs_of_pos (by linarith : 0 < 2 * (m : ℝ) - 1),
      abs_of_pos (by linarith : 0 < 2 * (m : ℝ)),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    set a := Real.sqrt (2 * (m : ℝ) + 1)
    set b := Real.sqrt (2 * (m : ℝ) - 1)
    set c := 2 * Real.sqrt (2 * (m : ℝ))
    have ha_sq : a ^ 2 = 2 * (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = 2 * (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
    have hc_sq : c ^ 2 = 8 * (m : ℝ) := by
      dsimp [c]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hab_sq : (a * b) ^ 2 < (2 * (m : ℝ)) ^ 2 := by rw [mul_pow, ha_sq, hb_sq]; nlinarith
    have hab_lt : a * b < 2 * (m : ℝ) := by
      nlinarith [Real.sqrt_nonneg (2 * (m : ℝ) + 1), Real.sqrt_nonneg (2 * (m : ℝ) - 1)]
    have hsum_sq : (a + b) ^ 2 < c ^ 2 := by linarith
    have hsum_lt : a + b < c := by
      nlinarith [Real.sqrt_nonneg (2 * (m : ℝ) + 1), Real.sqrt_nonneg (2 * (m : ℝ) - 1),
        Real.sqrt_nonneg (2 * (m : ℝ))]
    linarith
  have hcov_ne : ∀ m : ℕ, 1 ≤ m →
      cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 4) 0 1 1 (Real.pi / 2)
          (1 + (2 * m : ℕ) : ℤ),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 4) 0 1 1 (Real.pi / 2) 1;
        P₁.prod P₂] ≠ 0 := by
    intro m hm
    have hc := cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      (by norm_num : |(0 : ℝ)| ≤ 1) 1 1 (Real.pi / 2) 1 (2 * (m : ℤ))
    have hcast : (1 + ((2 * m : ℕ) : ℤ) : ℤ) = 1 + 2 * (m : ℤ) := by push_cast; ring
    rw [hcast, hc, cfgnAcvf_apply, cfgnAcvfStat_apply, cfgnAcvfCyc_apply,
      bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply, bivariateFgnCovEntry_apply,
      bivariateFgnCovEntry_apply]
    simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFgnCov_rho_zero, hg11_zero m hm,
      zero_add, sub_zero, zero_sub]
    have harg1 : (Real.pi / 2) * ((2 * (m : ℤ) : ℤ) : ℝ) = (m : ℝ) * Real.pi := by
      push_cast; ring
    have harg2 : (Real.pi / 2) * (2 * ((1 : ℤ) : ℝ) + ((2 * (m : ℤ) : ℤ) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [harg1, harg2, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi, pow_succ]
    have hval : (1 / 2 : ℝ) * (bivariateFgnCov kind (1 / 4) (1 / 4) 1 1 1 (2 * (m : ℤ)) *
          (-1 : ℝ) ^ m + 0 * 0) +
        (1 / 2 : ℝ) * (-bivariateFgnCov kind (1 / 4) (1 / 4) 1 1 1 (2 * (m : ℤ)) *
          ((-1 : ℝ) ^ m * -1) + 0 * 0) =
        (-1 : ℝ) ^ m * bivariateFgnCov kind (1 / 4) (1 / 4) 1 1 1 (2 * (m : ℤ)) := by ring
    rw [hval]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) (hg22_neg m hm).ne
  refine ⟨hc11, hcov_ne, fun heq ↦ ?_⟩
  have hzero_fun : (fun h : ℕ ↦ (bivariateFgnAsymptoticConst kind (1 / 2) (1 / 2) 1 1 1 / 2) *
      (h : ℝ) ^ (2 * (1 / 2 : ℝ) - 2) *
      (Real.cos ((Real.pi / 2) * (h : ℝ)) +
        Real.cos ((Real.pi / 2) * (2 * 1 + (h : ℝ))))) = 0 := by
    ext h; rw [hc11]; simp
  rw [hzero_fun, Asymptotics.isEquivalent_zero_iff_eventually_zero, Filter.EventuallyEq,
    eventually_atTop] at heq
  obtain ⟨N, hN⟩ := heq
  have h0 := hN (2 * (N + 1)) (by omega)
  rw [Pi.zero_apply] at h0
  exact hcov_ne (N + 1) (by omega) (by simpa [Int.natCast_add] using h0)

/-! ### 6. Frequency-Domain Spectral Density and Small-Frequency Counterexamples -/

private lemma ne_two_pi_mul_int_of_mem_Ioo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 2 * Real.pi)
    (k : ℤ) : μ ≠ 2 * Real.pi * (k : ℝ) := by
  intro hk; rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0; nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk1
    nlinarith [Real.pi_pos]

private lemma one_div_two_pi_ne_one : (1 / (2 * Real.pi) : ℂ) ≠ 1 := by
  intro h; have hr : 1 / (2 * Real.pi) = (1 : ℝ) := by exact_mod_cast h
  have hpi := Real.pi_ne_zero; field_simp [hpi] at hr; linarith [Real.two_le_pi]

private lemma bivariateFgnCov_half_self (kind : BivariateFbmKind) (h : ℤ) :
    bivariateFgnCov kind (1 / 2) (1 / 2) 1 1 1 h = if h = 0 then 1 else 0 := by
  rw [bivariateFgnCov_apply, bivariateFbmWeight_self_one (by norm_num) (by norm_num) kind,
    bivariateFbmWeight_self_one (by norm_num) (by norm_num) kind,
    bivariateFbmWeight_self_one (by norm_num) (by norm_num) kind,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have : (h : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hh
    rw [abs_of_neg (by exact_mod_cast hh : (h : ℝ) < 0)]
    simp [hh.ne, abs_of_nonpos (by linarith : (h : ℝ) + 1 ≤ 0),
      abs_of_nonpos (by linarith : (h : ℝ) - 1 ≤ 0)]; ring
  · simp; norm_num
  · have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hh
    rw [abs_of_pos (by exact_mod_cast hh : (0 : ℝ) < h)]
    simp [hh.ne', abs_of_pos (by linarith : 0 < (h : ℝ) + 1),
      abs_of_nonneg (by linarith : 0 ≤ (h : ℝ) - 1)]; ring

private lemma bivariateFgnSpectralDensity_half_self_of_ne (kind : BivariateFbmKind) (μ : ℝ)
    (hμ : ∀ k : ℤ, μ ≠ 2 * Real.pi * (k : ℝ)) :
    bivariateFgnSpectralDensity kind (1 / 2) (1 / 2) 1 1 1 μ = (1 / (2 * Real.pi) : ℂ) := by
  have hsum : Summable (bivariateFgnCov kind (1 / 2) (1 / 2) 1 1 1) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable.congr fun h ↦ (bivariateFgnCov_half_self kind h).symm
  rw [bivariateFgnSpectralDensity_eq_tsum_of_summable kind (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsum hμ, tsum_eq_single (0 : ℤ) fun h hh ↦ by
      rw [bivariateFgnCov_half_self]; simp [hh]]
  rw [bivariateFgnCov_half_self]; simp

private lemma bivariateFgnSpectralCoeff_causal_im_pos {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (hlt : H₁ < H₂) :
    0 < (bivariateFgnSpectralCoeff .causal H₁ H₂ 1 1 1).im := by
  rw [bivariateFgnSpectralCoeff_causal_eq hH₁0 hH₁1 hH₂0 hH₂1,
    show -Complex.I * ((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ) = (((H₂ - H₁) * Real.pi / 2 : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
  have hΓ1 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * H₁ + 1)
  have hΓ2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * H₂ + 1); have hpi := Real.pi_pos
  have hs1 := sin_pi_mul_pos hH₁0 hH₁1; have hs2 := sin_pi_mul_pos hH₂0 hH₂1
  exact mul_pos (by positivity) (sin_half_pi_mul_pos (sub_pos.mpr hlt) (by linarith))

/-- At `H₁ = H₂ = 1 / 2`, `ρ = 1`, `σ₁ = σ₂ = 1`, the unscaled Fourier and `cfgnCafZero` series
at `μ = π` (`μ ∉ 2πℤ`) equal `1`, whereas `bivariateFgnSpectralDensity` equals `1 / (2π) ≠ 1`. -/
theorem exists_bivariateFgn_spectral_missing_two_pi_ne (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂) (P₁ : Measure Ω₁)
      (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1
      let s0 := ∑' h : ℤ, cfgnCafZero kind (1 / 2) (1 / 2) 1 1 1 (Real.pi / 10) h *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (h : ℂ))
      (∀ k : ℤ, Real.pi ≠ 2 * Real.pi * (k : ℝ)) ∧
        (∑' h : ℤ, Complex.exp (Complex.I * (h : ℂ) * (Real.pi : ℂ)) *
          (cov[b 0 h, b 0 0; P₁.prod P₂] : ℂ)) = 1 ∧
        (∑' h : ℤ, Complex.exp (-Complex.I * (h : ℂ) * (Real.pi : ℂ)) *
          (cov[b 0 h, b 0 0; P₁.prod P₂] : ℂ)) = 1 ∧
        bivariateFgnSpectralDensity kind (1 / 2) (1 / 2) 1 1 1 Real.pi =
          (1 / (2 * Real.pi) : ℂ) ∧
        bivariateFgnSpectralDensity kind (1 / 2) (1 / 2) 1 1 1 Real.pi ≠ 1 ∧
        s0 = 1 ∧ s0 ≠ (1 / (2 * Real.pi) : ℂ) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, ?_⟩; dsimp only
  set b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (1 / 2) (1 / 2) 1 1 1
  have hpi_not := ne_two_pi_mul_int_of_mem_Ioo Real.pi_pos (by linarith [Real.pi_pos])
  have hcov : ∀ h : ℤ, cov[b 0 h, b 0 0; P₁.prod P₂] = if h = 0 then (1 : ℝ) else 0 := fun h ↦ by
    simpa only [zero_add, bivariateFgnCovEntry_apply, ↓reduceIte, bivariateFgnCov_half_self] using
      bivariateFgnCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (H₁ := 1 / 2)
        (H₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ρ := 1)
        (by norm_num) 1 1 0 0 0 h
  have hsum_fun : ∀ s : ℂ, (∑' h : ℤ, Complex.exp (s * (h : ℂ) * (Real.pi : ℂ)) *
        (cov[b 0 h, b 0 0; P₁.prod P₂] : ℂ)) = 1 := fun s ↦ by
    rw [tsum_eq_single (0 : ℤ) fun h hh ↦ by simp [hcov h, hh]]; simp [hcov 0]
  have hs0 : (∑' h : ℤ, cfgnCafZero kind (1 / 2) (1 / 2) 1 1 1 (Real.pi / 10) h *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (h : ℂ))) = 1 := by
    rw [tsum_eq_single (0 : ℤ) fun h hh ↦ by
      simp only [cfgnCafZero_apply, cfgnAcvfStat_apply, bivariateFgnCovEntry_apply,
        fin2_one_ne_zero, ↓reduceIte, bivariateFgnCov_half_self, hh]; simp]
    simp only [cfgnCafZero_apply, cfgnAcvfStat_apply, bivariateFgnCovEntry_apply, fin2_one_ne_zero,
      ↓reduceIte, bivariateFgnCov_half_self]; simp; norm_num
  have hd := bivariateFgnSpectralDensity_half_self_of_ne kind Real.pi hpi_not
  exact ⟨hpi_not, hsum_fun Complex.I, hsum_fun (-Complex.I), hd, hd ▸ one_div_two_pi_ne_one,
    hs0, hs0 ▸ one_div_two_pi_ne_one.symm⟩

/-- For `.causal` 2d fGn at `H₁ = 1 / 4`, `H₂ = 1 / 2`, `ρ = 1`, `σ₁ = σ₂ = 1`, there exists
`μ ∉ 2πℤ` with `(f₁₂(μ)).im ≠ 0`, so the `+i h μ` series equals `starRingEnd ℂ (f₁₂(μ)) ≠ f₁₂(μ)`,
refuting the unconjugated positive-exponent series convention. -/
theorem exists_bivariateFgn_spectral_exp_sign_ne :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂) (P₁ : Measure Ω₁)
      (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂) (μ : ℝ),
      let b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (1 / 2) 1 1 1
      let f₁₂ := bivariateFgnSpectralDensity .causal (1 / 4) (1 / 2) 1 1 1
      (∀ k : ℤ, μ ≠ 2 * Real.pi * (k : ℝ)) ∧
        Summable (fun h : ℤ ↦ cov[b 0 h, b 1 0; P₁.prod P₂]) ∧ (f₁₂ μ).im ≠ 0 ∧
        (1 / (2 * (Real.pi : ℂ))) * (∑' h : ℤ, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
          (cov[b 0 h, b 1 0; P₁.prod P₂] : ℂ)) = starRingEnd ℂ (f₁₂ μ) ∧
        (1 / (2 * (Real.pi : ℂ))) * (∑' h : ℤ, Complex.exp (-Complex.I * (h : ℂ) * (μ : ℂ)) *
          (cov[b 0 h, b 1 0; P₁.prod P₂] : ℂ)) = f₁₂ μ ∧
        starRingEnd ℂ (f₁₂ μ) ≠ f₁₂ μ := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  have hc_im := bivariateFgnSpectralCoeff_causal_im_pos (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨μ, hμ_pos, hμ_Ioo⟩ := ((Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_bivariateFgnSpectralDensity_nhdsGT_zero .causal (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 2) 1 1 1)).eventually (lt_mem_nhds hc_im)).and
    (Ioo_mem_nhdsGT Real.two_pi_pos) |>.exists
  have hμ_not := ne_two_pi_mul_int_of_mem_Ioo hμ_Ioo.1 hμ_Ioo.2
  have hf_im : (bivariateFgnSpectralDensity .causal (1 / 4) (1 / 2) 1 1 1 μ).im ≠ 0 := by
    simp only [Function.comp_apply, Complex.div_ofReal_im] at hμ_pos
    exact fun h0 ↦ by rw [h0, zero_div] at hμ_pos; exact hμ_pos.false
  set b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (1 / 4) (1 / 2) 1 1 1
  have hcov : ∀ h : ℤ, cov[b 0 h, b 1 0; P₁.prod P₂] =
      bivariateFgnCov .causal (1 / 4) (1 / 2) 1 1 1 h := fun h ↦ by
    simpa only [zero_add, bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte] using
      bivariateFgnCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ .causal (H₁ := 1 / 4)
        (H₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ρ := 1)
        (by norm_num) 1 1 0 1 0 h
  have hsum := summable_bivariateFgnCov_of_add_lt_one .causal
    (by norm_num : (1 / 4 : ℝ) + 1 / 2 < 1) 1 1 1
  have hf_neg : (1 / (2 * (Real.pi : ℂ))) * (∑' h : ℤ, Complex.exp (-Complex.I * (h : ℂ) *
      (μ : ℂ)) * (cov[b 0 h, b 1 0; P₁.prod P₂] : ℂ)) =
      bivariateFgnSpectralDensity .causal (1 / 4) (1 / 2) 1 1 1 μ := by
    simp_rw [hcov]; exact (bivariateFgnSpectralDensity_eq_tsum_of_summable .causal (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsum hμ_not).symm
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg, hpos₁, hneg₁, hind₁,
    hpos₂, hneg₂, hind₂, μ, hμ_not, hsum.congr fun h ↦ (hcov h).symm, hf_im, ?_, hf_neg,
    mt Complex.conj_eq_iff_im.mp hf_im⟩
  rw [← hf_neg, map_mul, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_tsum]; congr 1; refine tsum_congr fun h ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, map_neg,
    Complex.conj_I, neg_neg, map_intCast, Complex.conj_ofReal]

/-- At `H₁ = H₂ = 3 / 4`, `ρ = 1`, `σ₁ = σ₂ = 1`, `bivariateFgnCov` is non-summable over `ℤ`,
whereas `integral_exp_mul_bivariateFgnSpectralDensity` still recovers `cov[b₀ h, b₀ 0]`. -/
theorem exists_bivariateFgn_cov_not_summable_three_quarters (kind : BivariateFbmKind) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂) (P₁ : Measure Ω₁)
      (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      let b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (3 / 4) (3 / 4) 1 1 1
      ¬ Summable (fun h : ℤ ↦ bivariateFgnCov kind (3 / 4) (3 / 4) 1 1 1 h) ∧
        ¬ Summable (fun h : ℤ ↦ cov[b 0 h, b 0 0; P₁.prod P₂]) ∧
        ∀ h : ℤ, (∫ μ in Set.Ioc (-Real.pi) Real.pi,
            Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
              bivariateFgnSpectralDensity kind (3 / 4) (3 / 4) 1 1 1 μ) =
          (cov[b 0 h, b 0 0; P₁.prod P₂] : ℂ) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  have hnot : ¬ Summable (fun h : ℤ ↦ bivariateFgnCov kind (3 / 4) (3 / 4) 1 1 1 h) := by
    intro hsum
    have hc : bivariateFgnAsymptoticConst kind (3 / 4) (3 / 4) 1 1 1 = 3 / 8 := by
      rw [bivariateFgnAsymptoticConst_self (by norm_num) (by norm_num)]; norm_num
    have htend := tendsto_bivariateFgnCov_div kind (3 / 4) (3 / 4) 1 1 1
    rw [hc, show (3 / 4 : ℝ) + 3 / 4 - 2 = -1 / 2 by norm_num] at htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((htend.eventually (lt_mem_nhds
      (by norm_num : (3 / 16 : ℝ) < 3 / 8))).and (eventually_ge_atTop 1))
    have hshift : Summable (fun m : ℕ ↦ (3 / 16 : ℝ) * ((m + N : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
        obtain ⟨hlow, h1⟩ := hN (m + N) (Nat.le_add_left N m)
        exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr h1) _)).mp hlow).le)
        ((summable_nat_add_iff N).mpr (hsum.comp_injective Nat.cast_injective))
    have hnat : Summable (fun m : ℕ ↦ ((m + N : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) := by
      simpa only [← mul_assoc, show (16 / 3 : ℝ) * (3 / 16) = 1 by norm_num, one_mul] using
        hshift.mul_left (16 / 3 : ℝ)
    exact absurd (Real.summable_nat_rpow.mp ((summable_nat_add_iff N).mp hnat)) (by norm_num)
  set b := bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (3 / 4) (3 / 4) 1 1 1
  have hcov : ∀ h : ℤ, cov[b 0 h, b 0 0; P₁.prod P₂] =
      bivariateFgnCov kind (3 / 4) (3 / 4) 1 1 1 h := fun h ↦ by
    simpa only [zero_add, bivariateFgnCovEntry_apply, ↓reduceIte] using
      bivariateFgnCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind (H₁ := 3 / 4)
        (H₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ρ := 1)
        (by norm_num) 1 1 0 0 0 h
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, hnot, fun hs ↦ hnot (hs.congr hcov), fun h ↦ ?_⟩
  rw [hcov h]; exact integral_exp_mul_bivariateFgnSpectralDensity kind (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 1 1 h

/-- At `H₁ = H₂ = 1 / 2`, `ρ = 1`, `σ₁ = σ₂ = 1`, `bivariateFgnSpectralCoeff .wellBalanced` and
`bivariateFgnSpectralDensity` at `π` equal `1 / (2π)`, whereas using a `1 / (2π)` prefactor
for off-diagonal well-balanced entries gives `1 / (8π) ≠ 1 / (2π)`. -/
theorem wellBalanced_spectralCoeff_offdiag_prefactor_ne :
    let cWbLit : ℂ := ((1 / (2 * Real.pi) * 1 * 1 * 1 * Real.cos ((1 / 2 - 1 / 2) *
      Real.pi / 2) * Real.cos ((1 / 2 - 1 / 2) * Real.pi / 2) * Real.Gamma (1 / 2 + 1 / 2) *
      Real.Gamma (1 / 2 + 1 / 2) * wellBalancedFbmConst (1 / 2) *
      wellBalancedFbmConst (1 / 2) : ℝ) : ℂ)
    bivariateFgnSpectralCoeff .wellBalanced (1 / 2) (1 / 2) 1 1 1 = (1 / (2 * Real.pi) : ℂ) ∧
      bivariateFgnSpectralDensity .wellBalanced (1 / 2) (1 / 2) 1 1 1 Real.pi =
        (1 / (2 * Real.pi) : ℂ) ∧ cWbLit = (1 / (8 * Real.pi) : ℂ) ∧
      cWbLit ≠ bivariateFgnSpectralCoeff .wellBalanced (1 / 2) (1 / 2) 1 1 1 := by
  have hc : bivariateFgnSpectralCoeff .wellBalanced (1 / 2) (1 / 2) 1 1 1 =
      (1 / (2 * Real.pi) : ℂ) := by
    rw [bivariateFgnSpectralCoeff_self .wellBalanced (by norm_num) (by norm_num),
      show 2 * (1 / 2 : ℝ) + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    push_cast; ring
  refine ⟨hc, bivariateFgnSpectralDensity_half_self_of_ne .wellBalanced Real.pi
    (ne_two_pi_mul_int_of_mem_Ioo Real.pi_pos (by linarith [Real.pi_pos])), ?_, fun heq ↦ ?_⟩
  · simp only [wellBalancedFbmConst_apply, ↓reduceIte, sub_self, zero_mul, zero_div,
      Real.cos_zero, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.Gamma_one]; push_cast; ring
  · simp only [wellBalancedFbmConst_apply, ↓reduceIte, sub_self, zero_mul, zero_div,
      Real.cos_zero, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.Gamma_one, mul_one, hc] at heq
    have hr : 1 / (2 * Real.pi) * (1 / 2) * (1 / 2) = 1 / (2 * Real.pi) := by exact_mod_cast heq
    have hpi := Real.pi_ne_zero; field_simp [hpi] at hr; norm_num at hr

/-- For `.causal` 2d fGn at `H₁ = 1 / 4`, `H₂ = 3 / 4`, `ρ = 1`, `σ₁ = σ₂ = 1`, the `μ → 0⁻`
limit `starRingEnd ℂ c` differs from `c`, refuting an unconjugated two-sided limit at `0`. -/
theorem causal_spectralCoeff_small_freq_conj_ne :
    let c := bivariateFgnSpectralCoeff .causal (1 / 4) (3 / 4) 1 1 1
    let f := bivariateFgnSpectralDensity .causal (1 / 4) (3 / 4) 1 1 1
    c.im ≠ 0 ∧ starRingEnd ℂ c ≠ c ∧
      Tendsto (fun μ : ℝ ↦ f μ / ((((-μ) ^ (-((1 / 4 : ℝ) + 3 / 4 - 1)) : ℝ) : ℂ)))
        (𝓝[<] 0) (𝓝 (starRingEnd ℂ c)) ∧
      ¬ Tendsto (fun μ : ℝ ↦ f μ / (((|μ| ^ (-((1 / 4 : ℝ) + 3 / 4 - 1)) : ℝ) : ℂ)))
        (𝓝[≠] 0) (𝓝 c) := by
  have hc_im := (bivariateFgnSpectralCoeff_causal_im_pos (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num)).ne'
  have hconj := mt Complex.conj_eq_iff_im.mp hc_im
  have hlt := tendsto_bivariateFgnSpectralDensity_nhdsLT_zero .causal
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 3 / 4) 1 1 1
  refine ⟨hc_im, hconj, hlt, fun htwo ↦ hconj (tendsto_nhds_unique hlt ?_)⟩
  exact (htwo.mono_left (nhdsWithin_mono (0 : ℝ) fun _ (hμ : _ ∈ Set.Iio (0 : ℝ)) ↦
    ne_of_lt hμ)).congr' (eventually_nhdsWithin_of_forall fun μ hμ ↦ by rw [abs_of_neg hμ])

end Papers.arxiv_2604_22813
