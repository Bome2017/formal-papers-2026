module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import Papers.arxiv_2606_23556.GaussianConcentration

import PaperLib.Analysis.Complex.LipschitzLogBranch
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Non-Vanishing of Gaussian Partition Functions for Sparse Lipschitz Systems

This module formalizes the phase-cancellation lower bound and inductive non-vanishing estimates
for sparse systems of `ℓ²`-Lipschitz functions on `ℝⁿ` from Alexander Barvinok, *Computing
Gaussian and exponential integrals in $\mathbb{R}^n$* (`arXiv:2606.23556v3`).

## Main declarations

* `Papers.«arxiv-2606.23556».integrable_of_isL2Lipschitz`: integrability of `ℓ²`-Lipschitz
  functions under `stdGaussianPi n`.
* `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_ge_half`,
  `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_ge_half_of_le`: phase-cancellation lower
  bound `‖∫ exp f‖ ≥ (1 / 2) * ∫ ‖exp f‖` for `L`-Lipschitz complex functions with `L ≤ 1 / 4`.
* `Papers.«arxiv-2606.23556».gaussian_base_case`,
  `Papers.«arxiv-2606.23556».gaussian_inductive_step`,
  `Papers.«arxiv-2606.23556».gaussian_perturbation_aux`,
  `Papers.«arxiv-2606.23556».gaussian_claim_5_3`: quantitative perturbation bounds for
  exponential integrals under coordinate-support replacement.
* `Papers.«arxiv-2606.23556».gaussian_integral_ne_zero_of_support_subset`,
  `Papers.«arxiv-2606.23556».gaussian_integral_ne_zero`: non-vanishing of
  `∫ x, Complex.exp (∑ i : Fin m, ϕ i x) ∂stdGaussianPi n` under bounded coordinate incidence `c`
  and coordinate-sharing `ℓ²` weight `∑ L_i^2 ≤ 1 / (64 * c)`.

## Source correspondence

Corresponds to Section 1.2 (lines 93–105) and Section 5 (lines 519–685) of
`lipschitz.tex` (`arXiv:2606.23556v3`), building on Theorem 5.1 in
`Papers.«arxiv-2606.23556».GaussianConcentration`:

* Lemma 5.2: `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_ge_half`,
  `Papers.«arxiv-2606.23556».gaussian_norm_integral_exp_ge_half_of_le`.
* Claim 5.3, Base 5.4, and Induction 5.5: `Papers.«arxiv-2606.23556».gaussian_claim_5_3`,
  `Papers.«arxiv-2606.23556».gaussian_base_case`,
  `Papers.«arxiv-2606.23556».gaussian_inductive_step`,
  `Papers.«arxiv-2606.23556».gaussian_perturbation_aux`.
* Theorem 1.2: `Papers.«arxiv-2606.23556».gaussian_integral_ne_zero_of_support_subset`,
  `Papers.«arxiv-2606.23556».gaussian_integral_ne_zero`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23556

/-! ### Integrability of `ℓ²`-Lipschitz functions -/

/-- Any `L`-Lipschitz complex function in `ℓ²` is integrable under `stdGaussianPi n`. -/
theorem integrable_of_isL2Lipschitz {n : ℕ} {L : ℝ}
    {f : (Fin n → ℝ) → ℂ} (hf : IsL2Lipschitz L f) :
    Integrable f (stdGaussianPi n) := by
  have hint_dom : Integrable
      (fun x : Fin n → ℝ ↦ ‖f 0‖ + max L 0 * Real.exp (1 * l2Norm x)) (stdGaussianPi n) :=
    (integrable_const ‖f 0‖).add
      ((integrable_exp_mul_l2Norm_stdGaussianPi n 1).const_mul (max L 0))
  refine hint_dom.mono' hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have h1 : ‖f x‖ ≤ ‖f 0‖ + L * l2Norm x := by
    calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by ring_nf
      _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + L * l2Norm (x - 0) := add_le_add le_rfl (hf x 0)
      _ = ‖f 0‖ + L * l2Norm x := by simp
  have h2 : L * l2Norm x ≤ max L 0 * l2Norm x :=
    mul_le_mul_of_nonneg_right (le_max_left L 0) (l2Norm_nonneg x)
  have h3 : l2Norm x ≤ Real.exp (1 * l2Norm x) := by
    rw [one_mul]
    linarith [Real.add_one_le_exp (l2Norm x)]
  have h4 : max L 0 * l2Norm x ≤ max L 0 * Real.exp (1 * l2Norm x) :=
    mul_le_mul_of_nonneg_left h3 (le_max_right L 0)
  linarith

/-! ### Phase-cancellation lower bound (Lemma 5.2) -/

/-- Phase-cancellation lower bound under `stdGaussianPi n`: if `f : (Fin n → ℝ) → ℂ` is
`(1 / 4)`-Lipschitz in `ℓ²`, then
`(1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂stdGaussianPi n ≤`
`‖∫ x, Complex.exp (f x) ∂stdGaussianPi n‖`. -/
theorem gaussian_norm_integral_exp_ge_half {n : ℕ}
    {f : (Fin n → ℝ) → ℂ} (hf : IsL2Lipschitz (1 / 4) f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂stdGaussianPi n ≤
      ‖∫ x, Complex.exp (f x) ∂stdGaussianPi n‖ := by
  let μ : Measure (Fin n → ℝ) := stdGaussianPi n
  let m : ℂ := ∫ y, f y ∂μ
  let f₀ : (Fin n → ℝ) → ℂ := fun x ↦ f x - m
  have hf₀_lip : IsL2Lipschitz (1 / 4) f₀ := fun x y ↦ by
    simpa [f₀] using hf x y
  have hf_int : Integrable f μ := integrable_of_isL2Lipschitz hf
  have hf₀_int : Integrable f₀ μ := integrable_of_isL2Lipschitz hf₀_lip
  have hf₀_mean : ∫ x, f₀ x ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const m)]
    simp [m]
  let g : (Fin n → ℝ) → ℝ := fun x ↦ (f₀ x).re
  let h : (Fin n → ℝ) → ℝ := fun x ↦ (f₀ x).im
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    change ∫ x, Complex.reCLM (f₀ x) ∂μ = 0
    rw [Complex.reCLM.integral_comp_comm hf₀_int, hf₀_mean]
    simp
  have hh_mean : ∫ x, h x ∂μ = 0 := by
    change ∫ x, Complex.imCLM (f₀ x) ∂μ = 0
    rw [Complex.imCLM.integral_comp_comm hf₀_int, hf₀_mean]
    simp
  have hexp_int : Integrable (fun x ↦ Real.exp (g x)) μ := by
    have hcexp : Integrable (fun x ↦ Complex.exp (g x : ℂ)) μ :=
      integrable_exp_of_isL2Lipschitz hf₀_lip.re
    simpa [Complex.exp_ofReal_re] using Complex.reCLM.integrable_comp hcexp
  have hpq : Real.HolderConjugate (16 : ℝ) (16 / 15) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h16g_lip : IsL2Lipschitz 4 (fun x ↦ ((16 * g x : ℝ) : ℂ)) := by
    have h1 := hf₀_lip.re.const_mul (16 : ℂ)
    have hconst : ‖(16 : ℂ)‖ * (1 / 4 : ℝ) = 4 := by norm_num
    rw [hconst] at h1
    refine fun x y ↦ ?_
    simpa [Complex.ofReal_mul] using h1 x y
  have hp_exp_int : Integrable (fun x ↦ Real.exp (16 * g x)) μ := by
    have hcexp : Integrable (fun x ↦ Complex.exp ((16 * g x : ℝ) : ℂ)) μ :=
      integrable_exp_of_isL2Lipschitz h16g_lip
    have hcomp := Complex.reCLM.integrable_comp hcexp
    simpa only [Complex.reCLM_apply, Complex.exp_ofReal_re] using hcomp
  have htail_im : μ.real {x | 1 < |h x|} ≤ 2 * Real.exp (-8) := by
    have hsub : {x | 1 < |h x|} ⊆ {x | 1 ≤ |h x|} := fun _ hx ↦
      le_of_lt (Set.mem_ofPred_eq.mp hx)
    have ht := gaussian_lipschitz_abs_tail_le (L := 1 / 4) (by norm_num) hf₀_lip.im hh_mean
      (a := 1) zero_le_one
    have hexp_eq : (-1 ^ 2 / (2 * (1 / 4 : ℝ) ^ 2)) = -8 := by norm_num
    rw [hexp_eq] at ht
    exact (measureReal_mono hsub).trans ht
  have hmgf_re : ∫ x, Real.exp (16 * g x) ∂μ ≤ Real.exp 8 := by
    have h16g_mean : ∫ x, 16 * g x ∂μ = 0 := by
      rw [integral_const_mul, hg_mean, mul_zero]
    have hm := gaussian_lipschitz_mgf_le (L := 4) (by norm_num) h16g_lip h16g_mean
    have hexp_eq : ((4 : ℝ) ^ 2 / 2) = 8 := by norm_num
    rwa [hexp_eq] at hm
  have hbound : (μ.real {x | 1 < |(f₀ x).im|}) ^ (16 / 15 : ℝ)⁻¹ *
      (∫ x, Real.exp (16 * (f₀ x).re) ∂μ) ^ (16 : ℝ)⁻¹ ≤ 2 * Real.exp (-7) := by
    change (μ.real {x | 1 < |h x|}) ^ (16 / 15 : ℝ)⁻¹ *
      (∫ x, Real.exp (16 * g x) ∂μ) ^ (16 : ℝ)⁻¹ ≤ 2 * Real.exp (-7)
    have hfac1 : (μ.real {x | 1 < |h x|}) ^ (16 / 15 : ℝ)⁻¹ ≤ 2 * Real.exp (-15 / 2) := by
      have hrpow1 : (μ.real {x | 1 < |h x|}) ^ (16 / 15 : ℝ)⁻¹ ≤
          (2 * Real.exp (-8)) ^ (16 / 15 : ℝ)⁻¹ :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg htail_im (by norm_num)
      have hrpow2 : (2 : ℝ) ^ (16 / 15 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hexp_pow : (Real.exp (-8)) ^ (16 / 15 : ℝ)⁻¹ = Real.exp (-15 / 2) := by
        rw [← Real.exp_mul]
        congr 1
        norm_num
      calc (μ.real {x | 1 < |h x|}) ^ (16 / 15 : ℝ)⁻¹
          ≤ (2 * Real.exp (-8)) ^ (16 / 15 : ℝ)⁻¹ := hrpow1
        _ = (2 : ℝ) ^ (16 / 15 : ℝ)⁻¹ * (Real.exp (-8)) ^ (16 / 15 : ℝ)⁻¹ :=
            Real.mul_rpow (by norm_num) (Real.exp_pos _).le
        _ ≤ 2 * Real.exp (-15 / 2) := by
            rw [hexp_pow]
            simpa using mul_le_mul_of_nonneg_right hrpow2 (Real.exp_pos _).le
    have hfac2 : (∫ x, Real.exp (16 * g x) ∂μ) ^ (16 : ℝ)⁻¹ ≤ Real.exp (1 / 2) := by
      have hrpow1 : (∫ x, Real.exp (16 * g x) ∂μ) ^ (16 : ℝ)⁻¹ ≤
          (Real.exp 8) ^ (16 : ℝ)⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf_re (by norm_num)
      have hexp_pow : (Real.exp 8) ^ (16 : ℝ)⁻¹ = Real.exp (1 / 2) := by
        rw [← Real.exp_mul]
        congr 1
        norm_num
      exact hrpow1.trans_eq hexp_pow
    calc (μ.real {x | 1 < |h x|}) ^ (16 / 15 : ℝ)⁻¹ *
          (∫ x, Real.exp (16 * g x) ∂μ) ^ (16 : ℝ)⁻¹
        ≤ (2 * Real.exp (-15 / 2)) * Real.exp (1 / 2) :=
          mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _)
            (by positivity)
      _ = 2 * (Real.exp (-15 / 2) * Real.exp (1 / 2)) := by ring
      _ = 2 * Real.exp (-7) := by
          rw [← Real.exp_add]
          norm_num
  have hhalf := norm_integral_exp_ge_half_integral_norm_of_holder μ hf₀_lip.continuous
    hf₀_int hf₀_mean hexp_int hpq hp_exp_int hbound
  have hshift_int : ∫ x, Complex.exp (f x) ∂μ = Complex.exp m * ∫ x, Complex.exp (f₀ x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    simp [f₀]
  have hshift_norm : ∫ x, ‖Complex.exp (f x)‖ ∂μ =
      ‖Complex.exp m‖ * ∫ x, ‖Complex.exp (f₀ x)‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← norm_mul, ← Complex.exp_add]
    congr 2
    simp [f₀]
  rw [hshift_int, hshift_norm, norm_mul]
  calc (1 / 2 : ℝ) * (‖Complex.exp m‖ * ∫ x, ‖Complex.exp (f₀ x)‖ ∂μ)
      = ‖Complex.exp m‖ * ((1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f₀ x)‖ ∂μ) := by ring
    _ ≤ ‖Complex.exp m‖ * ‖∫ x, Complex.exp (f₀ x) ∂μ‖ :=
        mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)

/-- Phase-cancellation lower bound under `stdGaussianPi n` for any `L ≤ 1 / 4`. -/
theorem gaussian_norm_integral_exp_ge_half_of_le {n : ℕ} {L : ℝ} (hL : L ≤ 1 / 4)
    {f : (Fin n → ℝ) → ℂ} (hf : IsL2Lipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂stdGaussianPi n ≤
      ‖∫ x, Complex.exp (f x) ∂stdGaussianPi n‖ :=
  gaussian_norm_integral_exp_ge_half (hf.mono hL)

/-! ### Base case, inductive step, Claim 5.3, and Theorem 1.2 -/

private lemma gaussian_base_case_deriv {n : ℕ} {ϕ ϕ_hat : (Fin n → ℝ) → ℂ}
    (hϕ : IsL2Lipschitz 1 ϕ) (hhat : IsL2Lipschitz 1 ϕ_hat)
    {τ : ℝ} (hτ : ∀ x, ‖ϕ_hat x - ϕ x‖ ≤ τ) :
    let ϕt : ℝ → (Fin n → ℝ) → ℂ := fun s x ↦ ((1 - s : ℝ) : ℂ) * ϕ x + (s : ℂ) * ϕ_hat x
    let G : ℝ → ℂ := fun s ↦ ∫ x, Complex.exp (ϕt s x) ∂stdGaussianPi n
    let G' : ℝ → ℂ :=
      fun s ↦ ∫ x, (ϕ_hat x - ϕ x) * Complex.exp (ϕt s x) ∂stdGaussianPi n
    ContinuousOn G (Icc 0 1) ∧ ContinuousOn G' (Icc 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' s) s := by
  intro ϕt G G'
  let μ : Measure (Fin n → ℝ) := stdGaussianPi n
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hτ 0)
  let B : ℝ := Real.exp (‖ϕ 0‖ + 2 * τ)
  have hdom_int : Integrable (fun x : Fin n → ℝ ↦ B * Real.exp (1 * l2Norm x)) μ :=
    (integrable_exp_mul_l2Norm_stdGaussianPi n 1).const_mul B
  have hϕ_bound : ∀ x : Fin n → ℝ, ‖ϕ x‖ ≤ ‖ϕ 0‖ + l2Norm x := fun x ↦ by
    calc ‖ϕ x‖ = ‖ϕ 0 + (ϕ x - ϕ 0)‖ := by ring_nf
      _ ≤ ‖ϕ 0‖ + ‖ϕ x - ϕ 0‖ := norm_add_le _ _
      _ ≤ ‖ϕ 0‖ + 1 * l2Norm (x - 0) := add_le_add le_rfl (hϕ x 0)
      _ = ‖ϕ 0‖ + l2Norm x := by simp
  have hpt_bound : ∀ s ∈ Icc (-1 : ℝ) 2, ∀ x : Fin n → ℝ,
      ‖Complex.exp (ϕt s x)‖ ≤ B * Real.exp (1 * l2Norm x) := by
    intro s hs x
    have hs_abs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hϕt_eq : ϕt s x = ϕ x + (s : ℂ) * (ϕ_hat x - ϕ x) := by
      dsimp [ϕt]
      push_cast
      ring
    have hnorm_ϕt : ‖ϕt s x‖ ≤ ‖ϕ 0‖ + l2Norm x + 2 * τ := by
      calc ‖ϕt s x‖ = ‖ϕ x + (s : ℂ) * (ϕ_hat x - ϕ x)‖ := by rw [hϕt_eq]
        _ ≤ ‖ϕ x‖ + ‖(s : ℂ) * (ϕ_hat x - ϕ x)‖ := norm_add_le _ _
        _ = ‖ϕ x‖ + |s| * ‖ϕ_hat x - ϕ x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖ϕ 0‖ + l2Norm x) + 2 * τ :=
            add_le_add (hϕ_bound x) (mul_le_mul hs_abs (hτ x) (norm_nonneg _) zero_le_two)
    rw [Complex.norm_exp]
    calc Real.exp (ϕt s x).re
        ≤ Real.exp ‖ϕt s x‖ := Real.exp_le_exp.mpr (Complex.re_le_norm _)
      _ ≤ Real.exp (‖ϕ 0‖ + l2Norm x + 2 * τ) := Real.exp_le_exp.mpr hnorm_ϕt
      _ = B * Real.exp (1 * l2Norm x) := by
          dsimp [B]
          rw [← Real.exp_add]
          congr 1
          ring
  have hϕt_cont_x : ∀ s : ℝ, Continuous (ϕt s) := fun s ↦
    (continuous_const.mul hϕ.continuous).add (continuous_const.mul hhat.continuous)
  have hderiv_all : ∀ s ∈ Ioo (-1 : ℝ) 2, HasDerivAt G (G' s) s := by
    intro s hs
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t x ↦ Complex.exp (ϕt t x))
      (F' := fun t x ↦ (ϕ_hat x - ϕ x) * Complex.exp (ϕt t x))
      (x₀ := s) (bound := fun x ↦ τ * (B * Real.exp (1 * l2Norm x)))
      (s := Ioo (-1 : ℝ) 2) (isOpen_Ioo.mem_nhds hs)
      (.of_forall fun t ↦ (Complex.continuous_exp.comp (hϕt_cont_x t)).aestronglyMeasurable)
      (hdom_int.mono' (Complex.continuous_exp.comp (hϕt_cont_x s)).aestronglyMeasurable
        (.of_forall fun x ↦ hpt_bound s (Ioo_subset_Icc_self hs) x))
      (((hhat.continuous.sub hϕ.continuous).mul
        (Complex.continuous_exp.comp (hϕt_cont_x s))).aestronglyMeasurable)
      (.of_forall fun x t ht ↦ by
        rw [norm_mul]
        exact mul_le_mul (hτ x) (hpt_bound t (Ioo_subset_Icc_self ht) x) (norm_nonneg _) hτ0)
      (hdom_int.const_mul τ)
      (.of_forall fun x t _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ ϕt u x) (ϕ_hat x - ϕ x) t := by
          have heq : (fun u : ℝ ↦ ϕt u x) =
              fun u : ℝ ↦ ϕ x + (u : ℂ) * (ϕ_hat x - ϕ x) := by
            ext u
            dsimp [ϕt]
            push_cast
            ring
          rw [heq]
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
            (ϕ_hat x - ϕ x)).const_add (ϕ x)
        exact (hlin.cexp).congr_deriv (by ring))
    exact h1.2
  have hG_cont : ContinuousOn G (Icc 0 1) := fun s hs ↦
    (hderiv_all s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
  have hG'_cont : ContinuousOn G' (Icc 0 1) := by
    refine continuousOn_of_dominated (μ := μ)
      (bound := fun x ↦ τ * (B * Real.exp (1 * l2Norm x)))
      (fun t _ ↦ ((hhat.continuous.sub hϕ.continuous).mul
        (Complex.continuous_exp.comp (hϕt_cont_x t))).aestronglyMeasurable)
      (fun t ht ↦ .of_forall fun x ↦ by
        rw [norm_mul]
        have ht' : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact mul_le_mul (hτ x) (hpt_bound t ht' x) (norm_nonneg _) hτ0)
      (hdom_int.const_mul τ)
      (.of_forall fun x ↦ Continuous.continuousOn (by
        have hϕt_cont_t : Continuous (fun t : ℝ ↦ ϕt t x) := by
          dsimp [ϕt]
          fun_prop
        exact continuous_const.mul (Complex.continuous_exp.comp hϕt_cont_t)))
  exact ⟨hG_cont, hG'_cont,
    fun s hs ↦ hderiv_all s (Ioo_subset_Ioo (by norm_num) (by norm_num) hs)⟩

private lemma gaussian_base_case_le_quarter {n : ℕ} {L τ : ℝ} (hL : L ≤ 1 / 4)
    {ϕ ϕ_hat : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz L ϕ) (hhat : IsL2Lipschitz L ϕ_hat)
    (hτ : ∀ x, ‖ϕ_hat x - ϕ x‖ ≤ τ) :
    (∫ x, Complex.exp (ϕ x) ∂stdGaussianPi n ≠ 0) ∧
    (∫ x, Complex.exp (ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
    ∃ α : ℂ,
      ∫ x, Complex.exp (ϕ_hat x) ∂stdGaussianPi n =
        Complex.exp α * ∫ x, Complex.exp (ϕ x) ∂stdGaussianPi n ∧
      ‖α‖ ≤ 2 * τ := by
  let μ : Measure (Fin n → ℝ) := stdGaussianPi n
  have hϕq : IsL2Lipschitz (1 / 4) ϕ := hϕ.mono hL
  have hhatq : IsL2Lipschitz (1 / 4) ϕ_hat := hhat.mono hL
  have hϕ1 : IsL2Lipschitz 1 ϕ := hϕq.mono (by norm_num)
  have hhat1 : IsL2Lipschitz 1 ϕ_hat := hhatq.mono (by norm_num)
  let ϕt : ℝ → (Fin n → ℝ) → ℂ := fun s x ↦ ((1 - s : ℝ) : ℂ) * ϕ x + (s : ℂ) * ϕ_hat x
  let G : ℝ → ℂ := fun s ↦ ∫ x, Complex.exp (ϕt s x) ∂μ
  let G' : ℝ → ℂ := fun s ↦ ∫ x, (ϕ_hat x - ϕ x) * Complex.exp (ϕt s x) ∂μ
  obtain ⟨hG_cont, hG'_cont, hG_deriv⟩ := gaussian_base_case_deriv hϕ1 hhat1 hτ
  have hϕt_cont_x : ∀ s : ℝ, Continuous (ϕt s) := fun s ↦
    (continuous_const.mul hϕ.continuous).add (continuous_const.mul hhat.continuous)
  have hhalf_s : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (ϕt s x)‖ ∂μ ≤ ‖G s‖ := fun s hs ↦
    gaussian_norm_integral_exp_ge_half (hϕq.convexCombo hhatq hs.1 hs.2)
  have hG_ne : ∀ s ∈ Icc (0 : ℝ) 1, G s ≠ 0 := by
    intro s hs
    have hint_norm : Integrable (fun x ↦ ‖Complex.exp (ϕt s x)‖) μ :=
      (integrable_exp_of_isL2Lipschitz (hϕq.convexCombo hhatq hs.1 hs.2)).norm
    have hpos_int : 0 < ∫ x, ‖Complex.exp (ϕt s x)‖ ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hint_norm]
      have hsupp_univ : Function.support (fun x ↦ ‖Complex.exp (ϕt s x)‖) = Set.univ := by
        ext x
        simp [Complex.exp_ne_zero]
      rw [hsupp_univ, measure_univ]
      exact zero_lt_one
    have hpos_G : 0 < ‖G s‖ := lt_of_lt_of_le (by positivity) (hhalf_s s hs)
    exact norm_pos_iff.mp hpos_G
  have hG'_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖G' s‖ ≤ (2 * τ) * ‖G s‖ := by
    intro s hs
    have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hτ 0)
    have hint_norm : Integrable (fun x ↦ ‖Complex.exp (ϕt s x)‖) μ :=
      (integrable_exp_of_isL2Lipschitz (hϕq.convexCombo hhatq hs.1 hs.2)).norm
    have hint_G' : Integrable (fun x ↦ (ϕ_hat x - ϕ x) * Complex.exp (ϕt s x)) μ := by
      refine (hint_norm.const_mul τ).mono'
        (((hhat.continuous.sub hϕ.continuous).mul
          (Complex.continuous_exp.comp (hϕt_cont_x s))).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hτ x) (norm_nonneg _)
    calc ‖G' s‖
        ≤ ∫ x, ‖(ϕ_hat x - ϕ x) * Complex.exp (ϕt s x)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, τ * ‖Complex.exp (ϕt s x)‖ ∂μ := by
          refine integral_mono hint_G'.norm (hint_norm.const_mul τ) fun x ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hτ x) (norm_nonneg _)
      _ = τ * ∫ x, ‖Complex.exp (ϕt s x)‖ ∂μ := integral_const_mul _ _
      _ ≤ τ * (2 * ‖G s‖) :=
          mul_le_mul_of_nonneg_left (by linarith [hhalf_s s hs]) hτ0
      _ = (2 * τ) * ‖G s‖ := by ring
  obtain ⟨α, hG1, hα⟩ :=
    exists_exp_mul_eq_of_hasDerivAt_Icc hG_cont hG'_cont hG_deriv hG_ne hG'_le
  have hG0_eq : G 0 = ∫ x, Complex.exp (ϕ x) ∂μ := by
    simp [G, ϕt]
  have hG1_eq : G 1 = ∫ x, Complex.exp (ϕ_hat x) ∂μ := by
    simp [G, ϕt]
  refine ⟨?_, ?_, α, ?_, hα⟩
  · simpa [hG0_eq] using hG_ne 0 (left_mem_Icc.mpr zero_le_one)
  · simpa [hG1_eq] using hG_ne 1 (right_mem_Icc.mpr zero_le_one)
  · simpa [hG0_eq, hG1_eq] using hG1

/-- Base case (`m = 1`) of the exponential-integral perturbation estimate (Base 5.4): if
`ϕ, ϕ_hat` are `L`-Lipschitz in `ℓ²` with `L ≤ 1 / 8` and `‖ϕ_hat x - ϕ x‖ ≤ τ` everywhere, then
both exponential integrals are nonzero and their ratio is `Complex.exp α` with `‖α‖ ≤ 2 * τ`. -/
theorem gaussian_base_case {n : ℕ} {L τ : ℝ} (hL : L ≤ 1 / 8)
    {ϕ ϕ_hat : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz L ϕ) (hhat : IsL2Lipschitz L ϕ_hat)
    (hτ : ∀ x, ‖ϕ_hat x - ϕ x‖ ≤ τ) :
    (∫ x, Complex.exp (ϕ x) ∂stdGaussianPi n ≠ 0) ∧
    (∫ x, Complex.exp (ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
    ∃ α : ℂ,
      ∫ x, Complex.exp (ϕ_hat x) ∂stdGaussianPi n =
        Complex.exp α * ∫ x, Complex.exp (ϕ x) ∂stdGaussianPi n ∧
      ‖α‖ ≤ 2 * τ :=
  gaussian_base_case_le_quarter (hL.trans (by norm_num)) hϕ hhat hτ

private lemma norm_projJ_sub_le_l2Norm {n : ℕ} (J : Finset (Fin n)) (x y : Fin n → ℝ) :
    ‖WithLp.toLp 2 (fun j : {j : Fin n // j ∈ J} ↦ x j.1) -
      WithLp.toLp 2 (fun j : {j : Fin n // j ∈ J} ↦ y j.1)‖ ≤ l2Norm (x - y) := by
  rw [EuclideanSpace.norm_eq, l2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_coe_sort J (fun j ↦ (x j - y j) ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

private lemma cauchy_schwarz_support_sum {m n : ℕ} (J : Finset (Fin n))
    (S_rest : Fin (m + 1) → Finset (Fin n)) (I : Finset (Fin (m + 1)))
    (L_rest : Fin (m + 1) → ℝ) (hL_rest : ∀ i, 0 ≤ L_rest i)
    {c : ℝ} (hc : 1 ≤ c)
    (hcol_J : ∀ j : {j : Fin n // j ∈ J},
      ((I.filter fun i ↦ j.1 ∈ S_rest i).card : ℝ) ≤ c - 1)
    (xJ' xJ'' : EuclideanSpace ℝ {j : Fin n // j ∈ J}) :
    ∑ i ∈ I, L_rest i * √(∑ j : {j : Fin n // j ∈ J},
      if j.1 ∈ S_rest i then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0) ≤
      √((c - 1) * ∑ i ∈ I, L_rest i ^ 2) * ‖xJ' - xJ''‖ := by
  let d : Fin (m + 1) → ℝ := fun i ↦
    √(∑ j : {j : Fin n // j ∈ J},
      if j.1 ∈ S_rest i then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun _ ↦ Real.sqrt_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I L_rest d
  have hsum_d2 : ∑ i ∈ I, d i ^ 2 ≤ (c - 1) * ‖xJ' - xJ''‖ ^ 2 := by
    have hsq_eq : ∀ i ∈ I, d i ^ 2 = ∑ j : {j : Fin n // j ∈ J},
        if j.1 ∈ S_rest i then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0 := fun i _ ↦
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by
        split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    rw [Finset.sum_congr rfl hsq_eq, Finset.sum_comm]
    have hj_le : ∀ j : {j : Fin n // j ∈ J},
        (∑ i ∈ I, if j.1 ∈ S_rest i then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0) ≤
          (c - 1) * (xJ'.ofLp j - xJ''.ofLp j) ^ 2 := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcol_J j) (sq_nonneg _)
    calc ∑ j : {j : Fin n // j ∈ J},
          ∑ i ∈ I, (if j.1 ∈ S_rest i then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0)
        ≤ ∑ j : {j : Fin n // j ∈ J}, (c - 1) * (xJ'.ofLp j - xJ''.ofLp j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hj_le j
      _ = (c - 1) * ∑ j : {j : Fin n // j ∈ J}, (xJ'.ofLp j - xJ''.ofLp j) ^ 2 := by
          rw [Finset.mul_sum]
      _ = (c - 1) * ‖xJ' - xJ''‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_eq]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hc1 : 0 ≤ c - 1 := by linarith
  have hSL : 0 ≤ ∑ i ∈ I, L_rest i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_bound :
      (∑ i ∈ I, L_rest i * d i) ^ 2 ≤
        (√((c - 1) * ∑ i ∈ I, L_rest i ^ 2) * ‖xJ' - xJ''‖) ^ 2 := by
    calc (∑ i ∈ I, L_rest i * d i) ^ 2
        ≤ (∑ i ∈ I, L_rest i ^ 2) * ∑ i ∈ I, d i ^ 2 := hcs
      _ ≤ (∑ i ∈ I, L_rest i ^ 2) * ((c - 1) * ‖xJ' - xJ''‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_d2 hSL
      _ = ((c - 1) * ∑ i ∈ I, L_rest i ^ 2) * ‖xJ' - xJ''‖ ^ 2 := by ring
      _ = √((c - 1) * ∑ i ∈ I, L_rest i ^ 2) ^ 2 * ‖xJ' - xJ''‖ ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hc1 hSL)]
      _ = (√((c - 1) * ∑ i ∈ I, L_rest i ^ 2) * ‖xJ' - xJ''‖) ^ 2 := by ring
  calc ∑ i ∈ I, L_rest i * d i
      = √((∑ i ∈ I, L_rest i * d i) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hL_rest i) (hd_nonneg i))).symm
    _ ≤ √((√((c - 1) * ∑ i ∈ I, L_rest i ^ 2) * ‖xJ' - xJ''‖) ^ 2) :=
        Real.sqrt_le_sqrt hsq_bound
    _ = √((c - 1) * ∑ i ∈ I, L_rest i ^ 2) * ‖xJ' - xJ''‖ :=
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma integral_exp_add_lift_eq {m n : ℕ} (J : Finset (Fin n))
    (ϕ_last : (Fin n → ℝ) → ℂ) (ϕ_rest : Fin (m + 1) → (Fin n → ℝ) → ℂ)
    {L_last : ℝ} {L_rest : Fin (m + 1) → ℝ}
    (hlast_supp : coordSupport ϕ_last ⊆ J) (hlast_lip : IsL2Lipschitz L_last ϕ_last)
    (hrest_lip : ∀ i, IsL2Lipschitz (L_rest i) (ϕ_rest i))
    (ψ : EuclideanSpace ℝ {j : Fin n // j ∈ J} → ℂ)
    {K : ℝ≥0} (hψ_lip : LipschitzWith K ψ)
    (hψ_exp : ∀ xJ : EuclideanSpace ℝ {j : Fin n // j ∈ J},
      Complex.exp (ψ xJ) =
        ∫ y : Fin n → ℝ,
          Complex.exp (∑ i : Fin (m + 1), fixCoords J (ϕ_rest i) xJ.ofLp y)
          ∂stdGaussianPi n) :
    ∫ x, Complex.exp ((∑ i : Fin (m + 1), ϕ_rest i x) + ϕ_last x) ∂stdGaussianPi n =
      ∫ x, Complex.exp (ϕ_last x +
        ψ (WithLp.toLp 2 fun j : {j : Fin n // j ∈ J} ↦ x j.1)) ∂stdGaussianPi n := by
  let projJ : (Fin n → ℝ) → EuclideanSpace ℝ {j : Fin n // j ∈ J} :=
    fun x ↦ WithLp.toLp 2 fun j : {j : Fin n // j ∈ J} ↦ x j.1
  have hsum_lip : IsL2Lipschitz (∑ i : Fin (m + 1), L_rest i)
      (fun x ↦ ∑ i : Fin (m + 1), ϕ_rest i x) :=
    IsL2Lipschitz.sum Finset.univ L_rest ϕ_rest (fun i _ ↦ hrest_lip i)
  have hint_L : Integrable
      (fun x ↦ Complex.exp ((∑ i : Fin (m + 1), ϕ_rest i x) + ϕ_last x))
      (stdGaussianPi n) :=
    integrable_exp_of_isL2Lipschitz (hsum_lip.add hlast_lip)
  have hψ_n_lip : IsL2Lipschitz (K : ℝ) (fun x ↦ ψ (projJ x)) := fun x y ↦ by
    have h1 : ‖ψ (projJ x) - ψ (projJ y)‖ ≤ (K : ℝ) * ‖projJ x - projJ y‖ :=
      hψ_lip.norm_sub_le (projJ x) (projJ y)
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_projJ_sub_le_l2Norm J x y) K.coe_nonneg)
  have hint_R : Integrable (fun x ↦ Complex.exp (ϕ_last x + ψ (projJ x)))
      (stdGaussianPi n) :=
    integrable_exp_of_isL2Lipschitz (hlast_lip.add hψ_n_lip)
  rw [stdGaussianPi_def] at hint_L hint_R ⊢
  rw [integral_pi_fixCoords J (gaussianReal 0 1) hint_L,
    integral_pi_fixCoords J (gaussianReal 0 1) hint_R]
  refine integral_congr_ae (.of_forall fun xJ ↦ ?_)
  let extJ : Fin n → ℝ := fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else 0
  have hL_inner :
      (∫ y : Fin n → ℝ,
        fixCoords J (fun x ↦ Complex.exp ((∑ i : Fin (m + 1), ϕ_rest i x) + ϕ_last x))
          xJ y ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      Complex.exp (ϕ_last extJ) * Complex.exp (ψ (WithLp.toLp 2 xJ)) := by
    have hcongr : ∀ y : Fin n → ℝ,
        fixCoords J (fun x ↦ Complex.exp ((∑ i : Fin (m + 1), ϕ_rest i x) + ϕ_last x))
          xJ y =
        Complex.exp (ϕ_last extJ) *
          Complex.exp (∑ i : Fin (m + 1), fixCoords J (ϕ_rest i) xJ y) := by
      intro y
      simp only [fixCoords_def]
      have hlast_eq :
          ϕ_last (fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else y j) = ϕ_last extJ := by
        refine eq_of_eqOn_coordSupport ϕ_last fun j hj ↦ ?_
        simp [extJ, hlast_supp hj]
      rw [hlast_eq, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [hcongr, integral_const_mul]
    rw [← stdGaussianPi_def, ← hψ_exp (WithLp.toLp 2 xJ)]
  have hR_inner :
      (∫ y : Fin n → ℝ,
        fixCoords J (fun x ↦ Complex.exp (ϕ_last x + ψ (projJ x))) xJ y
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      Complex.exp (ϕ_last extJ) * Complex.exp (ψ (WithLp.toLp 2 xJ)) := by
    have hcongr : ∀ y : Fin n → ℝ,
        fixCoords J (fun x ↦ Complex.exp (ϕ_last x + ψ (projJ x))) xJ y =
        Complex.exp (ϕ_last extJ) * Complex.exp (ψ (WithLp.toLp 2 xJ)) := by
      intro y
      simp only [fixCoords_def]
      have hlast_eq :
          ϕ_last (fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else y j) = ϕ_last extJ := by
        refine eq_of_eqOn_coordSupport ϕ_last fun j hj ↦ ?_
        simp [extJ, hlast_supp hj]
      have hproj_eq :
          projJ (fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else y j) = WithLp.toLp 2 xJ := by
        ext j
        simp [projJ, j.2]
      rw [hlast_eq, hproj_eq, Complex.exp_add]
    simp_rw [hcongr, integral_const]
    simp
  exact hL_inner.trans hR_inner.symm

private lemma inductive_step_support_bounds {m n : ℕ} {c : ℝ}
    (S : Fin (m + 2) → Finset (Fin n)) (L : Fin (m + 2) → ℝ)
    (hcol : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin (m + 2),
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
        1 / (64 * c)) :
    let J : Finset (Fin n) := S (Fin.last (m + 1))
    let I : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun i : Fin (m + 1) ↦ ¬ Disjoint (S i.castSucc) J
    (∀ (σ : Fin (m + 1) ≃ Fin (m + 1)) (j : Fin n),
      ((Finset.univ.filter fun k : Fin (m + 1) ↦ j ∈ S (σ k).castSucc \ J).card : ℝ) ≤ c) ∧
    (∀ (σ : Fin (m + 1) ≃ Fin (m + 1)) (k₁ : Fin (m + 1)),
      (∑ k₂ ∈ Finset.univ.filter (fun k₂ : Fin (m + 1) ↦
        ¬ Disjoint (S (σ k₂).castSucc \ J) (S (σ k₁).castSucc \ J)), L (σ k₂).castSucc ^ 2) ≤
        1 / (64 * c)) ∧
    (∀ j : {j : Fin n // j ∈ J},
      ((I.filter fun i ↦ j.1 ∈ S i.castSucc).card : ℝ) ≤ c - 1) := by
  intro J I
  refine ⟨?_, ?_, ?_⟩
  · intro σ j
    let emb : Fin (m + 1) ↪ Fin (m + 2) :=
      ⟨fun k ↦ (σ k).castSucc, fun a b hab ↦ σ.injective (Fin.castSucc_inj.mp hab)⟩
    have hsub : (Finset.univ.filter fun k : Fin (m + 1) ↦ j ∈ S (σ k).castSucc \ J).map emb ⊆
        Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hk.2).1⟩
    have hcard : (Finset.univ.filter fun k : Fin (m + 1) ↦ j ∈ S (σ k).castSucc \ J).card ≤
        (Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i).card := by
      simpa using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans (hcol j)
  · intro σ k₁
    let emb : Fin (m + 1) ↪ Fin (m + 2) :=
      ⟨fun k ↦ (σ k).castSucc, fun a b hab ↦ σ.injective (Fin.castSucc_inj.mp hab)⟩
    let F₁ := Finset.univ.filter fun k₂ : Fin (m + 1) ↦
      ¬ Disjoint (S (σ k₂).castSucc \ J) (S (σ k₁).castSucc \ J)
    let F₂ := Finset.univ.filter fun i : Fin (m + 2) ↦ ¬ Disjoint (S i) (S (emb k₁))
    have hsub : F₁.map emb ⊆ F₂ := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨k₂, hk₂, rfl⟩
      rw [Finset.mem_filter] at hk₂ ⊢
      exact ⟨Finset.mem_univ _, fun hdisj ↦
        hk₂.2 (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset)⟩
    calc ∑ k₂ ∈ F₁, L (σ k₂).castSucc ^ 2
        = ∑ i ∈ F₁.map emb, L i ^ 2 := (Finset.sum_map F₁ emb (fun i ↦ L i ^ 2)).symm
      _ ≤ ∑ i ∈ F₂, L i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ ≤ 1 / (64 * c) := hsum (emb k₁)
  · intro j
    let Fall : Finset (Fin (m + 2)) := Finset.univ.filter fun k : Fin (m + 2) ↦ j.1 ∈ S k
    have hlast_mem : Fin.last (m + 1) ∈ Fall := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, j.2⟩
    have hsub : (I.filter fun i ↦ j.1 ∈ S i.castSucc).map Fin.castSuccEmb ⊆
        Fall.erase (Fin.last (m + 1)) := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩⟩
    have hcard : (I.filter fun i ↦ j.1 ∈ S i.castSucc).card ≤ Fall.card - 1 := by
      simpa [Finset.card_erase_of_mem hlast_mem] using Finset.card_le_card hsub
    have hpos : 1 ≤ Fall.card := Finset.card_pos.mpr ⟨Fin.last (m + 1), hlast_mem⟩
    have hcast : ((I.filter fun i ↦ j.1 ∈ S i.castSucc).card : ℝ) ≤ (Fall.card : ℝ) - 1 := by
      have h1 : ((I.filter fun i ↦ j.1 ∈ S i.castSucc).card : ℝ) ≤ ((Fall.card - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard
      rwa [Nat.cast_sub hpos, Nat.cast_one] at h1
    exact hcast.trans (sub_le_sub_right (hcol j.1) 1)

private lemma inductive_step_telescope (m : ℕ)
    (ih : ∀ {n : ℕ} {c : ℝ}, 1 ≤ c →
      ∀ (ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ) (ϕ_hat : (Fin n → ℝ) → ℂ)
        (S : Fin (m + 1) → Finset (Fin n)) (L : Fin (m + 1) → ℝ),
        (∀ i, 0 ≤ L i) →
        (∀ i, IsL2Lipschitz (L i) (ϕ i)) → IsL2Lipschitz (L (Fin.last m)) ϕ_hat →
        (∀ i, coordSupport (ϕ i) ⊆ S i) → coordSupport ϕ_hat ⊆ S (Fin.last m) →
        (∀ j : Fin n,
          ((Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i).card : ℝ) ≤ c) →
        (∀ k : Fin (m + 1),
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
            1 / (64 * c)) →
        ∀ {τ : ℝ}, (∀ x, ‖ϕ_hat x - ϕ (Fin.last m) x‖ ≤ τ) →
        (∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ≠ 0) ∧
        (∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
        ∃ α : ℂ,
          ∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n =
            Complex.exp α * ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ∧
          ‖α‖ ≤ 2 * τ)
    {n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (ϕ : Fin (m + 2) → (Fin n → ℝ) → ℂ) (S : Fin (m + 2) → Finset (Fin n))
    (L : Fin (m + 2) → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hϕ_lip : ∀ i, IsL2Lipschitz (L i) (ϕ i)) (hϕ_supp : ∀ i, coordSupport (ϕ i) ⊆ S i)
    (hcol_perm : ∀ (σ : Fin (m + 1) ≃ Fin (m + 1)) (j : Fin n),
      ((Finset.univ.filter fun k : Fin (m + 1) ↦
        j ∈ S (σ k).castSucc \ S (Fin.last (m + 1))).card : ℝ) ≤ c)
    (hsum_perm : ∀ (σ : Fin (m + 1) ≃ Fin (m + 1)) (k₁ : Fin (m + 1)),
      (∑ k₂ ∈ Finset.univ.filter (fun k₂ : Fin (m + 1) ↦
        ¬ Disjoint (S (σ k₂).castSucc \ S (Fin.last (m + 1)))
          (S (σ k₁).castSucc \ S (Fin.last (m + 1)))), L (σ k₂).castSucc ^ 2) ≤
        1 / (64 * c))
    (xJ' xJ'' : EuclideanSpace ℝ {j : Fin n // j ∈ S (Fin.last (m + 1))})
    (T : Finset (Fin (m + 1))) :
    ∃ α : ℂ,
      (∫ y : Fin n → ℝ,
        Complex.exp (∑ i : Fin (m + 1),
          if i ∈ T then fixCoords (S (Fin.last (m + 1))) (ϕ i.castSucc) xJ'.ofLp y
          else fixCoords (S (Fin.last (m + 1))) (ϕ i.castSucc) xJ''.ofLp y) ∂stdGaussianPi n) =
      Complex.exp α *
        (∫ y : Fin n → ℝ,
          Complex.exp (∑ i : Fin (m + 1),
            fixCoords (S (Fin.last (m + 1))) (ϕ i.castSucc) xJ''.ofLp y)
          ∂stdGaussianPi n) ∧
      ‖α‖ ≤ 2 * ∑ i ∈ T, L i.castSucc *
        √(∑ j : {j : Fin n // j ∈ S (Fin.last (m + 1))},
          if j.1 ∈ S i.castSucc then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0) := by
  let J : Finset (Fin n) := S (Fin.last (m + 1))
  let d : Fin (m + 1) → ℝ := fun i ↦
    √(∑ j : {j : Fin n // j ∈ J},
      if j.1 ∈ S i.castSucc then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0)
  change ∃ α : ℂ, _ ∧ ‖α‖ ≤ 2 * ∑ i ∈ T, L i.castSucc * d i
  induction T using Finset.induction with
  | empty =>
      exact ⟨0, by simp, by simp⟩
  | @insert i₀ T hi₀ ih_T =>
      rcases ih_T with ⟨α, hα_eq, hα_norm⟩
      let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i₀ (Fin.last m)
      let gT : Fin (m + 1) → (Fin n → ℝ) → ℂ := fun i y ↦
        if i ∈ T then fixCoords J (ϕ i.castSucc) xJ'.ofLp y
        else fixCoords J (ϕ i.castSucc) xJ''.ofLp y
      let gIns : Fin (m + 1) → (Fin n → ℝ) → ℂ := fun i y ↦
        if i ∈ insert i₀ T then fixCoords J (ϕ i.castSucc) xJ'.ofLp y
        else fixCoords J (ϕ i.castSucc) xJ''.ofLp y
      let ϕ' : Fin (m + 1) → (Fin n → ℝ) → ℂ := fun k ↦ gT (σ k)
      let ϕ_hat' : (Fin n → ℝ) → ℂ := fixCoords J (ϕ i₀.castSucc) xJ'.ofLp
      let S' : Fin (m + 1) → Finset (Fin n) := fun k ↦ S (σ k).castSucc \ J
      let L' : Fin (m + 1) → ℝ := fun k ↦ L (σ k).castSucc
      have hL0' : ∀ k, 0 ≤ L' k := fun k ↦ hL0 (σ k).castSucc
      have hϕ'_lip : ∀ k, IsL2Lipschitz (L' k) (ϕ' k) := fun k ↦ by
        by_cases hkT : σ k ∈ T
        · have heq : ϕ' k = fixCoords J (ϕ (σ k).castSucc) xJ'.ofLp :=
            funext fun y ↦ by simp [ϕ', gT, hkT]
          rw [heq]
          exact (hϕ_lip (σ k).castSucc).fixCoords (hL0' k) J _
        · have heq : ϕ' k = fixCoords J (ϕ (σ k).castSucc) xJ''.ofLp :=
            funext fun y ↦ by simp [ϕ', gT, hkT]
          rw [heq]
          exact (hϕ_lip (σ k).castSucc).fixCoords (hL0' k) J _
      have hhat'_lip : IsL2Lipschitz (L' (Fin.last m)) ϕ_hat' := by
        dsimp [L', σ]
        rw [Equiv.swap_apply_right]
        exact (hϕ_lip i₀.castSucc).fixCoords (hL0 i₀.castSucc) J _
      have hϕ'_supp : ∀ k, coordSupport (ϕ' k) ⊆ S' k := fun k ↦ by
        by_cases hkT : σ k ∈ T
        · have heq : ϕ' k = fixCoords J (ϕ (σ k).castSucc) xJ'.ofLp :=
            funext fun y ↦ by simp [ϕ', gT, hkT]
          rw [heq]
          exact (coordSupport_fixCoords_subset J (ϕ (σ k).castSucc) _).trans
            (Finset.sdiff_subset_sdiff (hϕ_supp (σ k).castSucc) Subset.rfl)
        · have heq : ϕ' k = fixCoords J (ϕ (σ k).castSucc) xJ''.ofLp :=
            funext fun y ↦ by simp [ϕ', gT, hkT]
          rw [heq]
          exact (coordSupport_fixCoords_subset J (ϕ (σ k).castSucc) _).trans
            (Finset.sdiff_subset_sdiff (hϕ_supp (σ k).castSucc) Subset.rfl)
      have hhat'_supp : coordSupport ϕ_hat' ⊆ S' (Fin.last m) := by
        dsimp [ϕ_hat', S', σ]
        rw [Equiv.swap_apply_right]
        exact (coordSupport_fixCoords_subset J (ϕ i₀.castSucc) _).trans
          (Finset.sdiff_subset_sdiff (hϕ_supp i₀.castSucc) Subset.rfl)
      have hdiff' : ∀ y : Fin n → ℝ,
          ‖ϕ_hat' y - ϕ' (Fin.last m) y‖ ≤ L i₀.castSucc * d i₀ := by
        intro y
        have hlast_eq : ϕ' (Fin.last m) y = fixCoords J (ϕ i₀.castSucc) xJ''.ofLp y := by
          have hσ : σ (Fin.last m) = i₀ := Equiv.swap_apply_right i₀ (Fin.last m)
          simp [ϕ', gT, hσ, hi₀]
        rw [hlast_eq]
        refine (norm_fixCoords_sub_le_l2_of_lip (hL0 i₀.castSucc) (hϕ_lip i₀.castSucc) J
          xJ'.ofLp xJ''.ofLp y).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_))
            (hL0 i₀.castSucc))
        split_ifs with hc_mem hs_mem hs_mem
        · exact le_rfl
        · exact (hs_mem (hϕ_supp i₀.castSucc hc_mem)).elim
        · exact sq_nonneg _
        · exact le_rfl
      obtain ⟨_, _, β, hβ_eq, hβ_norm⟩ := ih hc ϕ' ϕ_hat' S' L' hL0'
        hϕ'_lip hhat'_lip hϕ'_supp hhat'_supp (hcol_perm σ) (hsum_perm σ) hdiff'
      have hsum_T : ∀ y : Fin n → ℝ,
          ∑ k : Fin (m + 1), ϕ' k y = ∑ i : Fin (m + 1), gT i y := fun y ↦
        Equiv.sum_comp σ (fun i ↦ gT i y)
      have hsum_ins : ∀ y : Fin n → ℝ,
          (∑ k : Fin m, ϕ' k.castSucc y) + ϕ_hat' y =
            ∑ i : Fin (m + 1), gIns i y := by
        intro y
        let ψ' : Fin (m + 1) → (Fin n → ℝ) → ℂ := Function.update ϕ' (Fin.last m) ϕ_hat'
        have h1 : (∑ k : Fin m, ϕ' k.castSucc y) + ϕ_hat' y =
            ∑ k : Fin (m + 1), ψ' k y := by
          rw [Fin.sum_univ_castSucc (fun k ↦ ψ' k y)]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [ψ']
          · simp [ψ']
        have h2 : ∀ k : Fin (m + 1), ψ' k y = gIns (σ k) y := by
          intro k
          by_cases hk : k = Fin.last m
          · subst hk
            have hσ : σ (Fin.last m) = i₀ := Equiv.swap_apply_right i₀ (Fin.last m)
            simp [ψ', ϕ_hat', gIns, hσ]
          · have hσ_ne : σ k ≠ i₀ := fun heq ↦ hk (σ.injective (heq.trans
              (Equiv.swap_apply_right i₀ (Fin.last m)).symm))
            simp [ψ', ϕ', gT, Function.update_of_ne hk, gIns, hσ_ne]
        rw [h1]
        simp_rw [h2]
        exact Equiv.sum_comp σ (fun i ↦ gIns i y)
      simp_rw [hsum_T, hsum_ins] at hβ_eq
      dsimp only [gIns, gT, J] at hβ_eq
      refine ⟨β + α, ?_, ?_⟩
      · rw [hβ_eq, hα_eq, Complex.exp_add, mul_assoc]
      · calc ‖β + α‖ ≤ ‖β‖ + ‖α‖ := norm_add_le _ _
          _ ≤ 2 * (L i₀.castSucc * d i₀) + 2 * ∑ i ∈ T, L i.castSucc * d i :=
              add_le_add hβ_norm hα_norm
          _ = 2 * ∑ i ∈ insert i₀ T, L i.castSucc * d i := by
              rw [Finset.sum_insert hi₀]
              ring

private lemma inductive_step_quad (m : ℕ)
    (ih : ∀ {n : ℕ} {c : ℝ}, 1 ≤ c →
      ∀ (ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ) (ϕ_hat : (Fin n → ℝ) → ℂ)
        (S : Fin (m + 1) → Finset (Fin n)) (L : Fin (m + 1) → ℝ),
        (∀ i, 0 ≤ L i) →
        (∀ i, IsL2Lipschitz (L i) (ϕ i)) → IsL2Lipschitz (L (Fin.last m)) ϕ_hat →
        (∀ i, coordSupport (ϕ i) ⊆ S i) → coordSupport ϕ_hat ⊆ S (Fin.last m) →
        (∀ j : Fin n,
          ((Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i).card : ℝ) ≤ c) →
        (∀ k : Fin (m + 1),
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
            1 / (64 * c)) →
        ∀ {τ : ℝ}, (∀ x, ‖ϕ_hat x - ϕ (Fin.last m) x‖ ≤ τ) →
        (∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ≠ 0) ∧
        (∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
        ∃ α : ℂ,
          ∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n =
            Complex.exp α * ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ∧
          ‖α‖ ≤ 2 * τ)
    {n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (ϕ : Fin (m + 2) → (Fin n → ℝ) → ℂ) (S : Fin (m + 2) → Finset (Fin n))
    (L : Fin (m + 2) → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hϕ_lip : ∀ i, IsL2Lipschitz (L i) (ϕ i)) (hϕ_supp : ∀ i, coordSupport (ϕ i) ⊆ S i)
    (hcol : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin (m + 2),
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
        1 / (64 * c)) :
    let J : Finset (Fin n) := S (Fin.last (m + 1))
    let I : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun i : Fin (m + 1) ↦ ¬ Disjoint (S i.castSucc) J
    let S_L : ℝ := ∑ i ∈ I, L i.castSucc ^ 2
    let Kψ : ℝ≥0 := ⟨2 * √((c - 1) * S_L), by positivity⟩
    let E := EuclideanSpace ℝ {j : Fin n // j ∈ J}
    let Ψ : E → ℂ := fun xJ ↦
      ∫ y : Fin n → ℝ,
        Complex.exp (∑ i : Fin (m + 1), fixCoords J (ϕ i.castSucc) xJ.ofLp y)
        ∂stdGaussianPi n
    Ψ 0 ≠ 0 ∧ ∀ xJ' xJ'' : E,
      ∃ α : ℂ, Ψ xJ' = Complex.exp α * Ψ xJ'' ∧ ‖α‖ ≤ (Kψ : ℝ) * ‖xJ' - xJ''‖ := by
  intro J I S_L Kψ E Ψ
  obtain ⟨hcol_perm, hsum_perm, hcol_J⟩ := inductive_step_support_bounds S L hcol hsum
  have hΨ0 : Ψ 0 ≠ 0 := by
    refine (ih hc
      (fun i ↦ fixCoords J (ϕ i.castSucc) (0 : E).ofLp)
      (fixCoords J (ϕ (Fin.last m).castSucc) (0 : E).ofLp)
      (fun i ↦ S i.castSucc \ J) (fun i ↦ L i.castSucc)
      (fun i ↦ hL0 i.castSucc)
      (fun i ↦ (hϕ_lip i.castSucc).fixCoords (hL0 i.castSucc) J _)
      ((hϕ_lip (Fin.last m).castSucc).fixCoords (hL0 (Fin.last m).castSucc) J _)
      (fun i ↦ (coordSupport_fixCoords_subset J (ϕ i.castSucc) _).trans
        (Finset.sdiff_subset_sdiff (hϕ_supp i.castSucc) Subset.rfl))
      ((coordSupport_fixCoords_subset J (ϕ (Fin.last m).castSucc) _).trans
        (Finset.sdiff_subset_sdiff (hϕ_supp (Fin.last m).castSucc) Subset.rfl))
      (hcol_perm (Equiv.refl _)) (hsum_perm (Equiv.refl _))
      (τ := 0) (fun x ↦ by simp)).1
  refine ⟨hΨ0, fun xJ' xJ'' ↦ ?_⟩
  let d : Fin (m + 1) → ℝ := fun i ↦
    √(∑ j : {j : Fin n // j ∈ J},
      if j.1 ∈ S i.castSucc then (xJ'.ofLp j - xJ''.ofLp j) ^ 2 else 0)
  obtain ⟨α, hα_eq, hα_norm⟩ := inductive_step_telescope m ih hc ϕ S L hL0 hϕ_lip hϕ_supp
    hcol_perm hsum_perm xJ' xJ'' I
  have hgI_eq : ∀ y : Fin n → ℝ,
      (∑ i : Fin (m + 1), if i ∈ I then fixCoords J (ϕ i.castSucc) xJ'.ofLp y
        else fixCoords J (ϕ i.castSucc) xJ''.ofLp y) =
      ∑ i : Fin (m + 1), fixCoords J (ϕ i.castSucc) xJ'.ofLp y := by
    intro y
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hiI
    · rfl
    · have hdisj_S : Disjoint (S i.castSucc) J := by simpa [I] using hiI
      have hdisj_supp : Disjoint (coordSupport (ϕ i.castSucc)) J :=
        hdisj_S.mono_left (hϕ_supp i.castSucc)
      rw [fixCoords_eq_self_of_disjoint J (ϕ i.castSucc) xJ'.ofLp hdisj_supp,
        fixCoords_eq_self_of_disjoint J (ϕ i.castSucc) xJ''.ofLp hdisj_supp]
  have hcongr :
      (∫ y : Fin n → ℝ,
        Complex.exp (∑ i : Fin (m + 1),
          if i ∈ I then fixCoords J (ϕ i.castSucc) xJ'.ofLp y
          else fixCoords J (ϕ i.castSucc) xJ''.ofLp y) ∂stdGaussianPi n) =
      ∫ y : Fin n → ℝ,
        Complex.exp (∑ i : Fin (m + 1), fixCoords J (ϕ i.castSucc) xJ'.ofLp y)
        ∂stdGaussianPi n :=
    integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hgI_eq y])
  dsimp only [J] at hcongr
  rw [hcongr] at hα_eq
  have hcs_bound : ∑ i ∈ I, L i.castSucc * d i ≤ √((c - 1) * S_L) * ‖xJ' - xJ''‖ :=
    cauchy_schwarz_support_sum J (fun i ↦ S i.castSucc) I (fun i ↦ L i.castSucc)
      (fun i ↦ hL0 i.castSucc) hc hcol_J xJ' xJ''
  have hα_le : ‖α‖ ≤ (Kψ : ℝ) * ‖xJ' - xJ''‖ := by
    calc ‖α‖ ≤ 2 * ∑ i ∈ I, L i.castSucc * d i := hα_norm
      _ ≤ 2 * (√((c - 1) * S_L) * ‖xJ' - xJ''‖) := by gcongr
      _ = (Kψ : ℝ) * ‖xJ' - xJ''‖ := by
          rw [show (Kψ : ℝ) = 2 * √((c - 1) * S_L) from rfl]
          ring
  exact ⟨α, hα_eq, hα_le⟩

/-- Inductive step (`m + 1 ↦ m + 2`) of the support-envelope exponential-integral perturbation
estimate (Induction 5.5). -/
theorem gaussian_inductive_step (m : ℕ)
    (ih : ∀ {n : ℕ} {c : ℝ}, 1 ≤ c →
      ∀ (ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ) (ϕ_hat : (Fin n → ℝ) → ℂ)
        (S : Fin (m + 1) → Finset (Fin n)) (L : Fin (m + 1) → ℝ),
        (∀ i, 0 ≤ L i) →
        (∀ i, IsL2Lipschitz (L i) (ϕ i)) → IsL2Lipschitz (L (Fin.last m)) ϕ_hat →
        (∀ i, coordSupport (ϕ i) ⊆ S i) → coordSupport ϕ_hat ⊆ S (Fin.last m) →
        (∀ j : Fin n,
          ((Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i).card : ℝ) ≤ c) →
        (∀ k : Fin (m + 1),
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
            1 / (64 * c)) →
        ∀ {τ : ℝ}, (∀ x, ‖ϕ_hat x - ϕ (Fin.last m) x‖ ≤ τ) →
        (∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ≠ 0) ∧
        (∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
        ∃ α : ℂ,
          ∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n =
            Complex.exp α * ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ∧
          ‖α‖ ≤ 2 * τ)
    {n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (ϕ : Fin (m + 2) → (Fin n → ℝ) → ℂ) (ϕ_hat : (Fin n → ℝ) → ℂ)
    (S : Fin (m + 2) → Finset (Fin n)) (L : Fin (m + 2) → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hϕ_lip : ∀ i, IsL2Lipschitz (L i) (ϕ i)) (hhat_lip : IsL2Lipschitz (L (Fin.last (m +
      1))) ϕ_hat)
    (hϕ_supp : ∀ i, coordSupport (ϕ i) ⊆ S i)
    (hhat_supp : coordSupport ϕ_hat ⊆ S (Fin.last (m + 1)))
    (hcol : ∀ j : Fin n, ((Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin (m + 2),
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
        1 / (64 * c))
    {τ : ℝ} (hτ : ∀ x, ‖ϕ_hat x - ϕ (Fin.last (m + 1)) x‖ ≤ τ) :
    (∫ x, Complex.exp (∑ i : Fin (m + 2), ϕ i x) ∂stdGaussianPi n ≠ 0) ∧
    (∫ x, Complex.exp ((∑ i : Fin (m + 1), ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
    ∃ α : ℂ,
      ∫ x, Complex.exp ((∑ i : Fin (m + 1), ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n =
        Complex.exp α * ∫ x, Complex.exp (∑ i : Fin (m + 2), ϕ i x) ∂stdGaussianPi n ∧
      ‖α‖ ≤ 2 * τ := by
  let J : Finset (Fin n) := S (Fin.last (m + 1))
  by_cases hJ : J = ∅
  · have hlast_const : ∀ x : Fin n → ℝ, ϕ (Fin.last (m + 1)) x = ϕ (Fin.last (m + 1)) 0 :=
      fun x ↦ eq_of_eqOn_coordSupport (ϕ (Fin.last (m + 1))) fun j hj ↦
        (Finset.notMem_empty j (hJ ▸ hϕ_supp (Fin.last (m + 1)) hj)).elim
    have hhat_const : ∀ x : Fin n → ℝ, ϕ_hat x = ϕ_hat 0 :=
      fun x ↦ eq_of_eqOn_coordSupport ϕ_hat fun j hj ↦
        (Finset.notMem_empty j (hJ ▸ hhat_supp hj)).elim
    have hcol' : ∀ j : Fin n,
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i.castSucc).card : ℝ) ≤ c := by
      intro j
      have hsub : (Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i.castSucc).map
            Fin.castSuccEmb ⊆
          Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i := by
        intro i hi
        rcases Finset.mem_map.mp hi with ⟨k, hk, rfl⟩
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ _, hk.2⟩
      have hcard : (Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i.castSucc).card ≤
          (Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i).card := by
        simpa using Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hcard).trans (hcol j)
    have hsum' : ∀ k : Fin (m + 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦
          ¬ Disjoint (S i.castSucc) (S k.castSucc)), L i.castSucc ^ 2) ≤ 1 / (64 * c) := by
      intro k
      let F₁ := Finset.univ.filter fun i : Fin (m + 1) ↦
        ¬ Disjoint (S i.castSucc) (S k.castSucc)
      let F₂ := Finset.univ.filter fun i : Fin (m + 2) ↦ ¬ Disjoint (S i) (S k.castSucc)
      have hsub : F₁.map Fin.castSuccEmb ⊆ F₂ := by
        intro i hi
        rcases Finset.mem_map.mp hi with ⟨k', hk', rfl⟩
        rw [Finset.mem_filter] at hk' ⊢
        exact ⟨Finset.mem_univ _, hk'.2⟩
      calc ∑ i ∈ F₁, L i.castSucc ^ 2
          = ∑ i ∈ F₁.map Fin.castSuccEmb, L i ^ 2 :=
            (Finset.sum_map F₁ Fin.castSuccEmb (fun i ↦ L i ^ 2)).symm
        _ ≤ ∑ i ∈ F₂, L i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ ≤ 1 / (64 * c) := hsum k.castSucc
    obtain ⟨hZ_ne, _⟩ := ih hc (fun i ↦ ϕ i.castSucc) (ϕ (Fin.last m).castSucc)
      (fun i ↦ S i.castSucc) (fun i ↦ L i.castSucc) (fun i ↦ hL0 i.castSucc)
      (fun i ↦ hϕ_lip i.castSucc) (hϕ_lip (Fin.last m).castSucc)
      (fun i ↦ hϕ_supp i.castSucc) (hϕ_supp (Fin.last m).castSucc) hcol' hsum'
      (τ := 0) (fun x ↦ by simp)
    let Z : ℂ := ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i.castSucc x) ∂stdGaussianPi n
    have hint1 :
        (∫ x, Complex.exp (∑ i : Fin (m + 2), ϕ i x) ∂stdGaussianPi n) =
        Complex.exp (ϕ (Fin.last (m + 1)) 0) * Z := by
      calc (∫ x, Complex.exp (∑ i : Fin (m + 2), ϕ i x) ∂stdGaussianPi n)
          = ∫ x, Complex.exp (ϕ (Fin.last (m + 1)) 0) *
              Complex.exp (∑ i : Fin (m + 1), ϕ i.castSucc x) ∂stdGaussianPi n := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [Fin.sum_univ_castSucc, hlast_const x, add_comm, Complex.exp_add]
        _ = Complex.exp (ϕ (Fin.last (m + 1)) 0) * Z := integral_const_mul _ _
    have hint2 :
        (∫ x, Complex.exp ((∑ i : Fin (m + 1), ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n) =
        Complex.exp (ϕ_hat 0) * Z := by
      calc (∫ x, Complex.exp ((∑ i : Fin (m + 1), ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n)
          = ∫ x, Complex.exp (ϕ_hat 0) *
              Complex.exp (∑ i : Fin (m + 1), ϕ i.castSucc x) ∂stdGaussianPi n := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [hhat_const x, add_comm, Complex.exp_add]
        _ = Complex.exp (ϕ_hat 0) * Z := integral_const_mul _ _
    rw [hint1, hint2]
    refine ⟨mul_ne_zero (Complex.exp_ne_zero _) hZ_ne,
      mul_ne_zero (Complex.exp_ne_zero _) hZ_ne, ϕ_hat 0 - ϕ (Fin.last (m + 1)) 0, ?_, ?_⟩
    · rw [← mul_assoc, ← Complex.exp_add, sub_add_cancel]
    · have h0 : ‖ϕ_hat 0 - ϕ (Fin.last (m + 1)) 0‖ ≤ τ := hτ 0
      linarith [norm_nonneg (ϕ_hat 0 - ϕ (Fin.last (m + 1)) 0)]
  · have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
    let I : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun i : Fin (m + 1) ↦ ¬ Disjoint (S i.castSucc) J
    let S_L : ℝ := ∑ i ∈ I, L i.castSucc ^ 2
    let Kψ : ℝ≥0 := ⟨2 * √((c - 1) * S_L), by positivity⟩
    let E := EuclideanSpace ℝ {j : Fin n // j ∈ J}
    let Ψ : E → ℂ := fun xJ ↦
      ∫ y : Fin n → ℝ,
        Complex.exp (∑ i : Fin (m + 1), fixCoords J (ϕ i.castSucc) xJ.ofLp y)
        ∂stdGaussianPi n
    obtain ⟨hΨ0, hquad⟩ := inductive_step_quad m ih hc ϕ S L hL0 hϕ_lip hϕ_supp hcol hsum
    obtain ⟨ψ, hψ_lip, _, hψ_exp⟩ :=
      Complex.exists_lipschitzWith_exp_eq (K := Kψ) hΨ0 hquad
    let F_J := Finset.univ.filter fun k : Fin (m + 2) ↦ ¬ Disjoint (S k) J
    have hlast_mem : Fin.last (m + 1) ∈ F_J := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ?_⟩
      rcases hJ_ne with ⟨j, hj⟩
      exact ⟨j, hj, hj⟩
    have hI_sub : I.map Fin.castSuccEmb ⊆ F_J.erase (Fin.last (m + 1)) := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩⟩
    have hSL_sum : L (Fin.last (m + 1)) ^ 2 + S_L ≤ 1 / (64 * c) := by
      have h1 : S_L ≤ ∑ k ∈ F_J.erase (Fin.last (m + 1)), L k ^ 2 := by
        calc S_L = ∑ k ∈ I.map Fin.castSuccEmb, L k ^ 2 :=
              (Finset.sum_map I Fin.castSuccEmb (fun k ↦ L k ^ 2)).symm
          _ ≤ ∑ k ∈ F_J.erase (Fin.last (m + 1)), L k ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun _ _ _ ↦ sq_nonneg _
      have h2 : L (Fin.last (m + 1)) ^ 2 + ∑ k ∈ F_J.erase (Fin.last (m + 1)), L k ^ 2 =
          ∑ k ∈ F_J, L k ^ 2 :=
        Finset.add_sum_erase F_J (fun k ↦ L k ^ 2) hlast_mem
      calc L (Fin.last (m + 1)) ^ 2 + S_L
          ≤ L (Fin.last (m + 1)) ^ 2 + ∑ k ∈ F_J.erase (Fin.last (m + 1)), L k ^ 2 := by linarith
        _ = ∑ k ∈ F_J, L k ^ 2 := h2
        _ ≤ 1 / (64 * c) := hsum (Fin.last (m + 1))
    have hc1 : 0 ≤ c - 1 := by linarith
    have hSL : 0 ≤ S_L := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hLip_sq : (L (Fin.last (m + 1)) + (Kψ : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      have hK_eq : (Kψ : ℝ) = (2 * √(c - 1)) * √S_L := by
        rw [show (Kψ : ℝ) = 2 * √((c - 1) * S_L) from rfl, Real.sqrt_mul hc1 S_L]
        ring
      have hcs_alg :
          (1 * L (Fin.last (m + 1)) + (2 * √(c - 1)) * √S_L) ^ 2 ≤
            (1 ^ 2 + (2 * √(c - 1)) ^ 2) * (L (Fin.last (m + 1)) ^ 2 + √S_L ^ 2) := by
        nlinarith [sq_nonneg (1 * √S_L - (2 * √(c - 1)) * L (Fin.last (m + 1)))]
      have h4c : 1 ^ 2 + (2 * √(c - 1)) ^ 2 = 4 * c - 3 := by
        rw [mul_pow, Real.sq_sqrt hc1]
        ring
      rw [hK_eq]
      calc (L (Fin.last (m + 1)) + (2 * √(c - 1)) * √S_L) ^ 2
          = (1 * L (Fin.last (m + 1)) + (2 * √(c - 1)) * √S_L) ^ 2 := by ring
        _ ≤ (1 ^ 2 + (2 * √(c - 1)) ^ 2) * (L (Fin.last (m + 1)) ^ 2 + √S_L ^ 2) := hcs_alg
        _ = (4 * c - 3) * (L (Fin.last (m + 1)) ^ 2 + S_L) := by rw [h4c, Real.sq_sqrt hSL]
        _ ≤ (4 * c - 3) * (1 / (64 * c)) :=
            mul_le_mul_of_nonneg_left hSL_sum (by linarith)
        _ ≤ (1 / 4 : ℝ) ^ 2 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            linarith
    have hLip_nonneg : 0 ≤ L (Fin.last (m + 1)) + (Kψ : ℝ) :=
      add_nonneg (hL0 (Fin.last (m + 1))) Kψ.coe_nonneg
    have hLip_le : L (Fin.last (m + 1)) + (Kψ : ℝ) ≤ 1 / 4 := by
      nlinarith
    let projJ : (Fin n → ℝ) → E := fun x ↦ WithLp.toLp 2 fun j : {j : Fin n // j ∈ J} ↦ x j.1
    have hψ_n_lip : IsL2Lipschitz (Kψ : ℝ) (fun x ↦ ψ (projJ x)) := fun x y ↦ by
      have h1 : ‖ψ (projJ x) - ψ (projJ y)‖ ≤ (Kψ : ℝ) * ‖projJ x - projJ y‖ :=
        hψ_lip.norm_sub_le (projJ x) (projJ y)
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_projJ_sub_le_l2Norm J x y) Kψ.coe_nonneg)
    let F₁ : (Fin n → ℝ) → ℂ := fun x ↦ ϕ (Fin.last (m + 1)) x + ψ (projJ x)
    let F₂ : (Fin n → ℝ) → ℂ := fun x ↦ ϕ_hat x + ψ (projJ x)
    have hF₁_lip : IsL2Lipschitz (L (Fin.last (m + 1)) + (Kψ : ℝ)) F₁ :=
      (hϕ_lip (Fin.last (m + 1))).add hψ_n_lip
    have hF₂_lip : IsL2Lipschitz (L (Fin.last (m + 1)) + (Kψ : ℝ)) F₂ :=
      hhat_lip.add hψ_n_lip
    have hF_diff : ∀ x : Fin n → ℝ, ‖F₂ x - F₁ x‖ ≤ τ := fun x ↦ by
      have hsub : F₂ x - F₁ x = ϕ_hat x - ϕ (Fin.last (m + 1)) x := by
        dsimp [F₁, F₂]
        ring
      rw [hsub]
      exact hτ x
    obtain ⟨hne1, hne2, α, hα_eq, hα_norm⟩ :=
      gaussian_base_case_le_quarter hLip_le hF₁_lip hF₂_lip hF_diff
    have hint_eq₁ :
        (∫ x, Complex.exp (∑ i : Fin (m + 2), ϕ i x) ∂stdGaussianPi n) =
        ∫ x, Complex.exp (ϕ (Fin.last (m + 1)) x + ψ (projJ x)) ∂stdGaussianPi n := by
      have hsum_cast : ∀ x : Fin n → ℝ,
          ∑ i : Fin (m + 2), ϕ i x =
            (∑ i : Fin (m + 1), ϕ i.castSucc x) + ϕ (Fin.last (m + 1)) x :=
        fun x ↦ Fin.sum_univ_castSucc (fun i ↦ ϕ i x)
      simp_rw [hsum_cast]
      exact integral_exp_add_lift_eq J (ϕ (Fin.last (m + 1))) (fun i ↦ ϕ i.castSucc)
        (hϕ_supp (Fin.last (m + 1))) (hϕ_lip (Fin.last (m + 1))) (fun i ↦ hϕ_lip i.castSucc)
        ψ hψ_lip hψ_exp
    have hint_eq₂ :
        (∫ x, Complex.exp ((∑ i : Fin (m + 1), ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n) =
        ∫ x, Complex.exp (ϕ_hat x + ψ (projJ x)) ∂stdGaussianPi n :=
      integral_exp_add_lift_eq J ϕ_hat (fun i ↦ ϕ i.castSucc)
        hhat_supp hhat_lip (fun i ↦ hϕ_lip i.castSucc) ψ hψ_lip hψ_exp
    rw [hint_eq₁, hint_eq₂]
    exact ⟨hne1, hne2, α, hα_eq, hα_norm⟩

/-- Support-envelope inductive perturbation estimate: for any `m : ℕ`, if `ϕ : Fin (m + 1) → ...`
and `ϕ_hat` are `L i`-Lipschitz in `ℓ²` with `0 ≤ L i`, coordinate supports contained in
`S : Fin (m + 1) → Finset (Fin n)` satisfying the incidence bound `c ≥ 1` and
`∑_{i : ¬ Disjoint (S i) (S k)} L i ^ 2 ≤ 1 / (64 * c)`, and `‖ϕ_hat x - ϕ (Fin.last m) x‖ ≤ τ`,
then both exponential integrals are nonzero and their ratio is `Complex.exp α` with
`‖α‖ ≤ 2 * τ`. -/
theorem gaussian_perturbation_aux {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ) (ϕ_hat : (Fin n → ℝ) → ℂ)
    (S : Fin (m + 1) → Finset (Fin n)) (L : Fin (m + 1) → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hϕ_lip : ∀ i, IsL2Lipschitz (L i) (ϕ i)) (hhat_lip : IsL2Lipschitz (L (Fin.last m)) ϕ_hat)
    (hϕ_supp : ∀ i, coordSupport (ϕ i) ⊆ S i)
    (hhat_supp : coordSupport ϕ_hat ⊆ S (Fin.last m))
    (hcol : ∀ j : Fin n, ((Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin (m + 1),
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
        1 / (64 * c))
    {τ : ℝ} (hτ : ∀ x, ‖ϕ_hat x - ϕ (Fin.last m) x‖ ≤ τ) :
    (∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ≠ 0) ∧
    (∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
    ∃ α : ℂ,
      ∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n =
        Complex.exp α * ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ∧
      ‖α‖ ≤ 2 * τ := by
  induction m generalizing n c τ with
  | zero =>
      by_cases hS0 : S 0 = ∅
      · have h0_const : ∀ x : Fin n → ℝ, ϕ 0 x = ϕ 0 0 :=
          fun x ↦ eq_of_eqOn_coordSupport (ϕ 0) fun j hj ↦
            (Finset.notMem_empty j (hS0 ▸ hϕ_supp 0 hj)).elim
        have hhat_const : ∀ x : Fin n → ℝ, ϕ_hat x = ϕ_hat 0 :=
          fun x ↦ eq_of_eqOn_coordSupport ϕ_hat fun j hj ↦
            (Finset.notMem_empty j (hS0 ▸ hhat_supp hj)).elim
        have hint1 :
            (∫ x, Complex.exp (∑ i : Fin 1, ϕ i x) ∂stdGaussianPi n) = Complex.exp (ϕ 0 0) := by
          calc (∫ x, Complex.exp (∑ i : Fin 1, ϕ i x) ∂stdGaussianPi n)
              = ∫ _x : Fin n → ℝ, Complex.exp (ϕ 0 0) ∂stdGaussianPi n := by
                refine integral_congr_ae (.of_forall fun x ↦ ?_)
                simp [h0_const x]
            _ = Complex.exp (ϕ 0 0) := by simp
        have hint2 :
            (∫ x, Complex.exp ((∑ i : Fin 0, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n) =
              Complex.exp (ϕ_hat 0) := by
          calc (∫ x, Complex.exp ((∑ i : Fin 0, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n)
              = ∫ _x : Fin n → ℝ, Complex.exp (ϕ_hat 0) ∂stdGaussianPi n := by
                refine integral_congr_ae (.of_forall fun x ↦ ?_)
                simp [hhat_const x]
            _ = Complex.exp (ϕ_hat 0) := by simp
        rw [hint1, hint2]
        refine ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _, ϕ_hat 0 - ϕ 0 0, ?_, ?_⟩
        · rw [← Complex.exp_add, sub_add_cancel]
        · have h0 : ‖ϕ_hat 0 - ϕ 0 0‖ ≤ τ := by
            simpa using hτ 0
          linarith [norm_nonneg (ϕ_hat 0 - ϕ 0 0)]
      · have hS0_ne : (S 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        have h0_mem : (0 : Fin 1) ∈ Finset.univ.filter (fun i : Fin 1 ↦ ¬ Disjoint (S i) (S 0))
          := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ?_⟩
          rcases hS0_ne with ⟨j, hj⟩
          exact ⟨j, hj, hj⟩
        have hL0_sq : L 0 ^ 2 ≤ 1 / (64 * c) :=
          (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) h0_mem).trans (hsum 0)
        have hL0_sq' : L 0 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have hdiv : 1 / (64 * c) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hL0_le : L 0 ≤ 1 / 8 := by
          nlinarith [hL0 0]
        have hhat_lip' : IsL2Lipschitz (L 0) ϕ_hat := by
          simpa using hhat_lip
        have hbase := gaussian_base_case hL0_le (hϕ_lip 0) hhat_lip' hτ
        simpa using hbase
  | succ m ih =>
      exact gaussian_inductive_step m ih hc ϕ ϕ_hat S L hL0
        hϕ_lip hhat_lip hϕ_supp hhat_supp hcol hsum hτ

/-- Quantitative perturbation estimate for Gaussian exponential integrals (Claim 5.3): when
replacing the last function `ϕ (Fin.last m)` with an `L (Fin.last m)`-Lipschitz function `ϕ_hat`
whose coordinate support is contained in `coordSupport (ϕ (Fin.last m))` and which satisfies
`‖ϕ_hat x - ϕ (Fin.last m) x‖ ≤ τ` everywhere, both exponential integrals are nonzero and their
ratio is `Complex.exp α` with `‖α‖ ≤ 2 * τ`. -/
theorem gaussian_claim_5_3 {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ) (ϕ_hat : (Fin n → ℝ) → ℂ)
    (L : Fin (m + 1) → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hϕ : ∀ i, IsL2Lipschitz (L i) (ϕ i)) (hhat : IsL2Lipschitz (L (Fin.last m)) ϕ_hat)
    (hsupp : coordSupport ϕ_hat ⊆ coordSupport (ϕ (Fin.last m)))
    (hcol : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin (m + 1),
      (∑ i ∈ @Finset.filter (Fin (m + 1)) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * c))
    {τ : ℝ} (hτ : ∀ x, ‖ϕ_hat x - ϕ (Fin.last m) x‖ ≤ τ) :
    (∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ≠ 0) ∧
    (∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n ≠ 0) ∧
    ∃ α : ℂ,
      ∫ x, Complex.exp ((∑ i : Fin m, ϕ i.castSucc x) + ϕ_hat x) ∂stdGaussianPi n =
        Complex.exp α * ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdGaussianPi n ∧
      ‖α‖ ≤ 2 * τ := by
  classical
  refine gaussian_perturbation_aux hc ϕ ϕ_hat (fun i ↦ coordSupport (ϕ i)) L hL0
    hϕ hhat (fun _ ↦ Subset.rfl) hsupp hcol ?_ hτ
  intro k
  have hk := hsum k
  simp_rw [sharesCoord_iff] at hk
  rwa [Finset.filter_congr_decidable]

/-- Non-vanishing of the Gaussian exponential integral
`∫ x, Complex.exp (∑ i : Fin m, ϕ i x) ∂stdGaussianPi n` for `L i`-Lipschitz functions `ϕ i`
in `ℓ²` with support envelopes `coordSupport (ϕ i) ⊆ S i`, bounded coordinate incidence `c ≥ 1`,
and `∑_{i : ¬ Disjoint (S i) (S k)} L i ^ 2 ≤ 1 / (64 * c)` for all `k`. -/
theorem gaussian_integral_ne_zero_of_support_subset {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (ϕ : Fin m → (Fin n → ℝ) → ℂ) (S : Fin m → Finset (Fin n)) (L : Fin m → ℝ)
    (hL0 : ∀ i, 0 ≤ L i) (hϕ : ∀ i, IsL2Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i, coordSupport (ϕ i) ⊆ S i)
    (hcol : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin m ↦ j ∈ S i).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin m,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
        1 / (64 * c)) :
    ∫ x, Complex.exp (∑ i : Fin m, ϕ i x) ∂stdGaussianPi n ≠ 0 := by
  cases m with
  | zero =>
      simp
  | succ m =>
      exact (gaussian_perturbation_aux hc ϕ (ϕ (Fin.last m)) S L hL0 hϕ (hϕ (Fin.last m))
        hsupp (hsupp (Fin.last m)) hcol hsum (τ := 0) (fun x ↦ by simp)).1

/-- Non-vanishing of the Gaussian exponential integral
`∫ x, Complex.exp (∑ i : Fin m, ϕ i x) ∂stdGaussianPi n` (Theorem 1.2) for `L i`-Lipschitz
functions `ϕ i` in `ℓ²` (`0 ≤ L i`) with bounded coordinate incidence `c ≥ 1` and
`∑_{i ∈ I_k} L i ^ 2 ≤ 1 / (64 * c)` for all `k`. -/
theorem gaussian_integral_ne_zero {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (ϕ : Fin m → (Fin n → ℝ) → ℂ) (L : Fin m → ℝ)
    (hL0 : ∀ i, 0 ≤ L i) (hϕ : ∀ i, IsL2Lipschitz (L i) (ϕ i))
    (hcol : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin m,
      (∑ i ∈ @Finset.filter (Fin m) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * c)) :
    ∫ x, Complex.exp (∑ i : Fin m, ϕ i x) ∂stdGaussianPi n ≠ 0 := by
  cases m with
  | zero =>
      simp
  | succ m =>
      exact (gaussian_claim_5_3 hc ϕ (ϕ (Fin.last m)) L hL0 hϕ (hϕ (Fin.last m))
        Subset.rfl hcol hsum (τ := 0) (fun x ↦ by simp)).1

end Papers.arxiv_2606_23556
