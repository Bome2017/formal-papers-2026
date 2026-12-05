module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "The
   Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise
   perturbation", arXiv:2606.04950, https://arxiv.org/abs/2606.04950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import Papers.arxiv_2606_04950.AiryPropagator

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Hermite Mode Propagators and Finite-Rank Classical Tricomi Solutions

This module formalizes the spatial Hermite mode propagators, smooth Laguerre temporal functions,
and finite-rank classical solutions of the non-homogeneous Tricomi Cauchy problem in Lean with
standard axioms, together with the rigorous normalization correction for the mode prefactor under
the paper's unnormalized spatial Fourier convention.

## Main declarations

- `Papers.arxiv_2606_04950.exists_abs_airyAi_airyBi_neg_le`,
  `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_le_on_Icc`, and
  `Papers.arxiv_2606_04950.exists_abs_deriv_tricomiPropagator_le_on_Icc`: global bounds on
  $\mathrm{Ai}(-y)$ and $\mathrm{Bi}(-y)$ on $[0, \infty)$ (from the Bessel $J_{\pm 1/3}$
  Sonin–Pólya decay estimates) and polynomial frequency bounds on $C(t, s, |\xi|)$ and
  $\partial_t C(t, s, |\xi|)$ for $t, s \in [0, T]$.
- `Papers.arxiv_2606_04950.tricomiModeCoeffComplex` and
  `Papers.arxiv_2606_04950.tricomiModeCoeff`: complex and real mode propagators with the
  corrected $(2\pi)^{-1/2}$ prefactor, proved to be purely real (`tricomiModeCoeffComplex_im`) via
  Hermite parity $\varphi_n(-\xi) = (-1)^n \varphi_n(\xi)$ and evenness of $C(t, s, |\xi|)$, plus
  real cosine/sine Fourier formulas for even and odd modes.
- `Papers.arxiv_2606_04950.isClassicalTricomiSolution_tricomiModeCoeff`: global $C^2$ regularity
  on $[0, \infty) \times \mathbb{R}$, initial conditions, and PDE satisfaction
  $\partial_{tt} u = t\, \partial_{xx} u + \psi(t)\varphi_n(x)$ for each Hermite mode and any
  continuous temporal function $\psi : \mathbb{R} \to \mathbb{R}$, proved via dominated Fréchet
  differentiation under the frequency integral and Mathlib's Fourier inversion theorem.
- `Papers.arxiv_2606_04950.isClassicalTricomiSolution_sum_tricomiModeCoeff`,
  `Papers.arxiv_2606_04950.eq_sum_tricomiModeCoeff_of_isClassicalTricomiSolution`, and
  `Papers.arxiv_2606_04950.laguerreTemporalFun`: existence and unconditional uniqueness of the
  finite-mode classical solution $U_N(t, x)$ for arbitrary finite index sets, together with the
  smooth orthonormal Laguerre temporal basis $\psi_m(t) = (-1)^m e^{-t/2} L_m(t)$ on $[0, \infty)$.
- `Papers.arxiv_2606_04950.tricomi_pde_residual_literal_prefactor_ne`: formal counterexample
  showing that the literal $(2\pi)^{-1}$ prefactor leaves a nonzero PDE residual for nonzero
  continuous temporal forcing.

## Source correspondence

- `Additive_Tricomi.tex`, Section 1 (`\eqref{1bis_N}`, `u_{mn}`, `\eqref{def C}`, lines 250–290)
  and Section 2 (`\eqref{data}`, `\eqref{U_N}`, lines 341–358).

## Formalization Notes

- Because the unnormalized Fourier transform satisfies
  $\widehat{\varphi}_n(\xi) = \sqrt{2\pi}(-i)^n \varphi_n(\xi)$
  (`spatialFourier_hermiteFunction`), substituting $\widehat{h}$ into the Fourier inversion formula
  $(2\pi)^{-1} \int_{\mathbb{R}} e^{i x \xi} \widehat{u}(t, \xi)\, d\xi$ cancels $\sqrt{2\pi}$
  against $2\pi$ to yield the prefactor $(2\pi)^{-1/2} (-i)^n$ rather than $(2\pi)^{-1} (-i)^n$
  written on lines 282 and 356; using the literal $(2\pi)^{-1}$ prefactor multiplies the solution
  by $(2\pi)^{-1/2}$ and fails to satisfy the non-homogeneous PDE
  (`tricomi_pde_residual_literal_prefactor_ne`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology FourierTransform ContDiff Interval SchwartzMap

namespace Papers.arxiv_2606_04950

/-! ### 1. Global bounds on negative-axis Airy functions and Tricomi propagator -/

/-- Both `Real.airyAi (-y)` and `Real.airyBi (-y)` are uniformly bounded for `y ≥ 0`, proved by
combining continuity on `[0, 2]` with the `J_{±1/3}` representations and the Sonin–Pólya
`O(z ^ (-1 / 2))` bound for `Real.besselJ`. -/
theorem exists_abs_airyAi_airyBi_neg_le :
    ∃ M > 0, ∀ y : ℝ, 0 ≤ y → |Real.airyAi (-y)| ≤ M ∧ |Real.airyBi (-y)| ≤ M := by
  obtain ⟨C₁, hC₁, hJ1⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (-1 / 3)
  obtain ⟨C₂, hC₂, hJ2⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (1 / 3)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2) |>.bddAbove_image
    ((Real.continuous_airyAi.comp continuous_neg).norm.continuousOn)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2) |>.bddAbove_image
    ((Real.continuous_airyBi.comp continuous_neg).norm.continuousOn)
  set K : ℝ := (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * (C₁ + C₂)
  set M : ℝ := max 1 (max (max B₁ B₂) K)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y hy ↦ ?_⟩
  by_cases hy2 : y ≤ 2
  · have h1 : |Real.airyAi (-y)| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ ⟨y, ⟨hy, hy2⟩, rfl⟩
    have h2 : |Real.airyBi (-y)| ≤ B₂ := by simpa [Real.norm_eq_abs] using hB₂ ⟨y, ⟨hy, hy2⟩, rfl⟩
    exact ⟨h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
      h2.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · push Not at hy2
    have hy_pos : 0 < y := by linarith
    set z : ℝ := 2 / 3 * y ^ (3 / 2 : ℝ)
    have hz_ge1 : 1 ≤ z := by
      have h2_32 : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using h
      have hy_32 := Real.rpow_le_rpow (by norm_num) hy2.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      dsimp [z]; linarith
    have hz_pos : 0 < z := by linarith
    have hre1 : (Complex.besselJ (-1 / 3 : ℂ) (z : ℂ)).re = Real.besselJ (-1 / 3) z := by
      have := congrArg Complex.re (Real.ofReal_besselJ_of_nonneg (-1 / 3) hz_pos.le)
      push_cast at this; simpa using this.symm
    have hre2 : (Complex.besselJ (1 / 3 : ℂ) (z : ℂ)).re = Real.besselJ (1 / 3) z := by
      have := congrArg Complex.re (Real.ofReal_besselJ_of_nonneg (1 / 3) hz_pos.le)
      push_cast at this; simpa using this.symm
    have hprod1 : Real.sqrt y * z ^ (-(1 / 2 : ℝ)) ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : z ^ (-(1 / 2 : ℝ)) = (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * y ^ (-(3 / 4 : ℝ)) := by
        dsimp [z]
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hy_pos.le _),
          ← Real.rpow_mul hy_pos.le, show (3 / 2 : ℝ) * -(1 / 2 : ℝ) = -(3 / 4 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
        congr 2; norm_num
      have h3 : Real.sqrt y * y ^ (-(3 / 4 : ℝ)) = y ^ (-1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy_pos]; congr 1; norm_num
      calc Real.sqrt y * z ^ (-(1 / 2 : ℝ))
        _ = (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt y * y ^ (-(3 / 4 : ℝ))) := by rw [h1]; ring
        _ = (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * y ^ (-1 / 4 : ℝ) := by rw [h3]
        _ ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by positivity)
        _ = (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := mul_one _
    have hsum_bd : Real.sqrt y * (|Real.besselJ (-1 / 3) z| + |Real.besselJ (1 / 3) z|) ≤ K := by
      calc Real.sqrt y * (|Real.besselJ (-1 / 3) z| + |Real.besselJ (1 / 3) z|)
        _ ≤ Real.sqrt y * (C₁ * z ^ (-(1 / 2 : ℝ)) + C₂ * z ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add (hJ1 z hz_ge1) (hJ2 z hz_ge1))
              (Real.sqrt_nonneg y)
        _ = (Real.sqrt y * z ^ (-(1 / 2 : ℝ))) * (C₁ + C₂) := by ring
        _ ≤ K := mul_le_mul_of_nonneg_right hprod1 (by positivity)
    have hAi : |Real.airyAi (-y)| ≤ K := by
      rw [Real.airyAi_neg_eq_besselJ_re hy_pos]
      change |Real.sqrt y / 3 * ((Complex.besselJ (-1 / 3 : ℂ) (z : ℂ)).re +
        (Complex.besselJ (1 / 3 : ℂ) (z : ℂ)).re)| ≤ K
      rw [hre1, hre2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt y / 3)]
      exact (mul_le_mul (by linarith [Real.sqrt_nonneg y]) (abs_add_le _ _)
        (abs_nonneg _) (Real.sqrt_nonneg y)).trans hsum_bd
    have hBi : |Real.airyBi (-y)| ≤ K := by
      rw [Real.airyBi_neg_eq_besselJ_re hy_pos]
      change |Real.sqrt (y / 3) * ((Complex.besselJ (-1 / 3 : ℂ) (z : ℂ)).re -
        (Complex.besselJ (1 / 3 : ℂ) (z : ℂ)).re)| ≤ K
      rw [hre1, hre2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (by simpa using abs_sub _ _)
        (abs_nonneg _) (Real.sqrt_nonneg y)).trans hsum_bd
    exact ⟨hAi.trans ((le_max_right _ _).trans (le_max_right _ _)),
      hBi.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Uniform bound on `|tricomiPropagator t s (|ξ|)|` for `(t, s) ∈ [0, T] × [0, T]` and `ξ ∈ ℝ`. -/
theorem exists_abs_tricomiPropagator_le_on_Icc (T : ℝ) :
    ∃ B > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |tricomiPropagator t s (|ξ|)| ≤ B := by
  obtain ⟨M, hM, hAiry⟩ := exists_abs_airyAi_airyBi_neg_le
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))))
    |>.bddAbove_image continuous_tricomiPropagator_uncurry.norm.continuousOn
  set B : ℝ := max 1 (max B₀ (2 * Real.pi * M ^ 2))
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht s hs ξ ↦ ?_⟩
  by_cases hξ1 : |ξ| ≤ 1
  · have hbd : |tricomiPropagator t s (|ξ|)| ≤ B₀ := by
      simpa [Real.norm_eq_abs] using hB₀ ⟨(t, s, ξ), ⟨ht, hs, abs_le.mp hξ1⟩, rfl⟩
    exact hbd.trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hξ1
    have hρ_pos : 0 < |ξ| := by linarith
    rw [tricomiPropagator_of_pos hρ_pos]
    set a := |ξ| ^ (2 / 3 : ℝ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ_pos _
    have hdiv_le : Real.pi / a ≤ Real.pi :=
      div_le_self Real.pi_pos.le (Real.one_le_rpow hξ1.le (by norm_num))
    have hcross : |Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
        Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))| ≤ 2 * M ^ 2 := by
      have htri := abs_sub (Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)))
        (Real.airyAi (-(a * t)) * Real.airyBi (-(a * s)))
      rw [abs_mul, abs_mul] at htri
      have h1 := mul_le_mul (hAiry (a * t) (mul_nonneg ha_pos.le ht.1)).2
        (hAiry (a * s) (mul_nonneg ha_pos.le hs.1)).1 (abs_nonneg _) hM.le
      have h2 := mul_le_mul (hAiry (a * t) (mul_nonneg ha_pos.le ht.1)).1
        (hAiry (a * s) (mul_nonneg ha_pos.le hs.1)).2 (abs_nonneg _) hM.le
      linarith [show M * M + M * M = 2 * M ^ 2 by ring]
    rw [abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos ha_pos)]
    exact ((mul_le_mul hdiv_le hcross (abs_nonneg _) Real.pi_pos.le).trans_eq (by ring)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private theorem exists_abs_deriv_airyAi_airyBi_neg_le :
    ∃ K > 0, ∀ y : ℝ, 0 ≤ y →
      |deriv Real.airyAi (-y)| ≤ K * (1 + y ^ 2) ∧
        |deriv Real.airyBi (-y)| ≤ K * (1 + y ^ 2) := by
  obtain ⟨M, hM, hAiry⟩ := exists_abs_airyAi_airyBi_neg_le
  set K : ℝ := max 1 (max |deriv Real.airyAi 0| (max |deriv Real.airyBi 0| M))
  have hAi0 : |deriv Real.airyAi 0| ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hBi0 : |deriv Real.airyBi 0| ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMK : M ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y hy ↦ ?_⟩
  have hmv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf'' : ∀ z : ℝ, deriv (deriv f) z = z * f z)
      (hbd : ∀ u : ℝ, 0 ≤ u → |f (-u)| ≤ M) (hf0 : |deriv f 0| ≤ K) :
      |deriv f (-y)| ≤ K * (1 + y ^ 2) := by
    have hdf : Differentiable ℝ (deriv f) := by
      simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by simp)
    have hddf : Continuous (deriv (deriv f)) := by
      rw [funext hf'']; exact continuous_id.mul hf.continuous
    have hsub : deriv f 0 - deriv f (-y) = ∫ z in (-y)..0, deriv (deriv f) z :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ (hdf z).hasDerivAt) (hddf.intervalIntegrable _ _)).symm
    have hint_bd : ‖∫ z in (-y)..0, deriv (deriv f) z‖ ≤ (y * M) * |0 - (-y)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
      rw [uIoc_of_le (by linarith : -y ≤ 0)] at hz; rw [Real.norm_eq_abs, hf'' z, abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨hz.1.le, by linarith [hz.2]⟩)
        (by simpa using hbd (-z) (by linarith [hz.2])) (abs_nonneg _) hy
    rw [Real.norm_eq_abs, sub_neg_eq_add, zero_add, abs_of_nonneg hy, ← hsub] at hint_bd
    have htri := abs_sub_abs_le_abs_sub (deriv f (-y)) (deriv f 0)
    rw [abs_sub_comm] at htri; nlinarith
  exact ⟨hmv Real.airyAi Real.contDiff_airyAi Real.deriv_deriv_airyAi
      (fun u hu ↦ (hAiry u hu).1) hAi0,
    hmv Real.airyBi Real.contDiff_airyBi Real.deriv_deriv_airyBi
      (fun u hu ↦ (hAiry u hu).2) hBi0⟩

/-- Polynomial growth bound on `|(∂_t C)(t, s, |ξ|)|` for `(t, s) ∈ [0, T] × [0, T]` and `ξ ∈ ℝ`. -/
theorem exists_abs_deriv_tricomiPropagator_le_on_Icc (T : ℝ) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |deriv (fun τ ↦ tricomiPropagator τ s (|ξ|)) t| ≤ B * (1 + ξ ^ 2) := by
  obtain ⟨M, hM, hAiry⟩ := exists_abs_airyAi_airyBi_neg_le
  obtain ⟨K, hK, hdAiry⟩ := exists_abs_deriv_airyAi_airyBi_neg_le
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))))
    |>.bddAbove_image contDiff_deriv_tricomiPropagator_abs.continuous.norm.continuousOn
  set B₁ : ℝ := 2 * Real.pi * K * M * (1 + T ^ 2)
  set B : ℝ := max 1 (max B₀ B₁)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B, hB_pos, fun t ht s hs ξ ↦ ?_⟩
  by_cases hξ1 : |ξ| ≤ 1
  · have hbd : |deriv (fun τ ↦ tricomiPropagator τ s (|ξ|)) t| ≤ B₀ := by
      simpa [Real.norm_eq_abs] using hB₀ ⟨(t, s, ξ), ⟨ht, hs, abs_le.mp hξ1⟩, rfl⟩
    exact (hbd.trans ((le_max_left _ _).trans (le_max_right _ _))).trans
      (le_mul_of_one_le_right hB_pos.le (by linarith [sq_nonneg ξ]))
  · push Not at hξ1
    have hρ_pos : 0 < |ξ| := by linarith
    rw [deriv_tricomiPropagator_left hρ_pos]
    set a := |ξ| ^ (2 / 3 : ℝ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ_pos _
    have ha_sq_le : a ^ 2 ≤ ξ ^ 2 := by
      rw [← sq_abs ξ]; dsimp [a]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ_pos.le, ← Real.rpow_natCast |ξ| 2]
      exact Real.rpow_le_rpow_of_exponent_le hξ1.le (by norm_num)
    have ht_sq : t ^ 2 ≤ T ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg ht.1, abs_of_nonneg hT]; exact ht.2)
    have hpoly : 1 + (a * t) ^ 2 ≤ (1 + T ^ 2) * (1 + ξ ^ 2) := by
      have h1 : (a * t) ^ 2 ≤ ξ ^ 2 * T ^ 2 := by
        rw [mul_pow]; exact mul_le_mul ha_sq_le ht_sq (sq_nonneg t) (sq_nonneg ξ)
      nlinarith [sq_nonneg ξ, sq_nonneg T]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have htri := abs_sub (deriv Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)))
      (deriv Real.airyAi (-(a * t)) * Real.airyBi (-(a * s)))
    rw [abs_mul, abs_mul] at htri
    have h1 := mul_le_mul (hdAiry (a * t) (mul_nonneg ha_pos.le ht.1)).2
      (hAiry (a * s) (mul_nonneg ha_pos.le hs.1)).1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (hdAiry (a * t) (mul_nonneg ha_pos.le ht.1)).1
      (hAiry (a * s) (mul_nonneg ha_pos.le hs.1)).2 (abs_nonneg _) (by positivity)
    have h3 : Real.pi * |deriv Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
        deriv Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))| ≤ B₁ * (1 + ξ ^ 2) := by
      calc Real.pi * |deriv Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
              deriv Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))|
        _ ≤ Real.pi * (2 * K * M * (1 + (a * t) ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
        _ = 2 * Real.pi * K * M * (1 + (a * t) ^ 2) := by ring
        _ ≤ 2 * Real.pi * K * M * ((1 + T ^ 2) * (1 + ξ ^ 2)) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = B₁ * (1 + ξ ^ 2) := by dsimp [B₁]; ring
    exact h3.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity))

/-! ### 2. Hermite mode propagators and reality via parity -/

private def timeDuhamel (ψ : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, tricomiPropagator t s (|ξ|) * ψ s

private def timeDuhamelDeriv (ψ : ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, deriv (fun τ ↦ tricomiPropagator τ s (|ξ|)) t * ψ s

private theorem continuous_timeDuhamel {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (fun p : ℝ × ℝ ↦ timeDuhamel ψ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
    (f := fun p s ↦ tricomiPropagator p.1 s (|p.2|) * ψ s)
    ((continuous_tricomiPropagator_uncurry.comp
      (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))).mul
      (hψ.comp continuous_snd)) continuous_fst

private theorem continuous_timeDuhamelDeriv {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (fun p : ℝ × ℝ ↦ timeDuhamelDeriv ψ p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
    (f := fun p s ↦ deriv (fun τ ↦ tricomiPropagator τ s (|p.2|)) p.1 * ψ s)
    ((contDiff_deriv_tricomiPropagator_abs.continuous.comp
      (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))).mul
      (hψ.comp continuous_snd)) continuous_fst

private theorem abs_timeDuhamel_le_on_Icc {ψ : ℝ → ℝ} (hψ : Continuous ψ) (T : ℝ) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ, |timeDuhamel ψ t ξ| ≤ C := by
  obtain ⟨B, hB, hprop⟩ := exists_abs_tricomiPropagator_le_on_Icc T
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.bddAbove_image hψ.norm.continuousOn
  set Cψ : ℝ := max 1 Mψ
  set C : ℝ := max 1 (B * Cψ * (max T 0 + 1))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ξ ↦ ?_⟩
  have hbd : ∀ s ∈ Ι (0 : ℝ) t, ‖tricomiPropagator t s (|ξ|) * ψ s‖ ≤ B * Cψ := by
    intro s hs; rw [uIoc_of_le ht.1] at hs
    have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hm : |ψ s| ≤ Cψ := by
      have h : ‖ψ s‖ ≤ Mψ := hMψ ⟨s, hs_mem, rfl⟩
      rw [Real.norm_eq_abs] at h; exact h.trans (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hprop t ht s hs_mem ξ) hm (abs_nonneg _) hB.le
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
  exact (hnorm.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2, le_max_left T 0])
    (by positivity))).trans (le_max_right _ _)

private theorem abs_timeDuhamelDeriv_le_on_Icc {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ, |timeDuhamelDeriv ψ t ξ| ≤ C * (1 + ξ ^ 2) := by
  obtain ⟨B, hB, hprop⟩ := exists_abs_deriv_tricomiPropagator_le_on_Icc T hT
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.bddAbove_image hψ.norm.continuousOn
  set Cψ : ℝ := max 1 Mψ
  set C : ℝ := max 1 (B * Cψ * (T + 1))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ξ ↦ ?_⟩
  have hbd : ∀ s ∈ Ι (0 : ℝ) t,
      ‖deriv (fun τ ↦ tricomiPropagator τ s (|ξ|)) t * ψ s‖ ≤ B * (1 + ξ ^ 2) * Cψ := by
    intro s hs; rw [uIoc_of_le ht.1] at hs
    have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hm : |ψ s| ≤ Cψ := by
      have h : ‖ψ s‖ ≤ Mψ := hMψ ⟨s, hs_mem, rfl⟩
      rw [Real.norm_eq_abs] at h; exact h.trans (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hprop t ht s hs_mem ξ) hm (abs_nonneg _) (by positivity)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
  calc |timeDuhamelDeriv ψ t ξ| ≤ B * (1 + ξ ^ 2) * Cψ * t := hnorm
    _ = (B * Cψ * t) * (1 + ξ ^ 2) := by ring
    _ ≤ (B * Cψ * (T + 1)) * (1 + ξ ^ 2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)) (by positivity)
    _ ≤ C * (1 + ξ ^ 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem timeDuhamel_even (ψ : ℝ → ℝ) (t ξ : ℝ) :
    timeDuhamel ψ t (-ξ) = timeDuhamel ψ t ξ := by simp [timeDuhamel, abs_neg]

private theorem hasDerivAt_timeDuhamel {ψ : ℝ → ℝ} (hψ : Continuous ψ) (ξ t : ℝ) :
    HasDerivAt (fun τ ↦ timeDuhamel ψ τ ξ) (timeDuhamelDeriv ψ t ξ) t := by
  let g : ℝ → ℂ := fun s ↦ (ψ s : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hψ
  have hc := hasDerivAt_tricomiFreqSolution hg ξ t
  have heq : tricomiFreqSolution g ξ = fun τ ↦ (timeDuhamel ψ τ ξ : ℂ) := by
    ext τ; rw [tricomiFreqSolution_def, timeDuhamel, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; push_cast; rfl
  have hder : (∫ s in (0 : ℝ)..t,
        ((deriv (fun τ ↦ tricomiPropagator τ s (|ξ|)) t : ℝ) : ℂ) * g s) =
      (timeDuhamelDeriv ψ t ξ : ℂ) := by
    rw [timeDuhamelDeriv, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; push_cast; rfl
  rw [heq, hder] at hc
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl

private theorem hasDerivAt_timeDuhamelDeriv {ψ : ℝ → ℝ} (hψ : Continuous ψ) (ξ t : ℝ) :
    HasDerivAt (fun τ ↦ timeDuhamelDeriv ψ τ ξ)
      (-(t * ξ ^ 2) * timeDuhamel ψ t ξ + ψ t) t := by
  let g : ℝ → ℂ := fun s ↦ (ψ s : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hψ
  have hc := hasDerivAt_deriv_tricomiFreqSolution hg ξ t
  have heq : deriv (tricomiFreqSolution g ξ) = fun τ ↦ (timeDuhamelDeriv ψ τ ξ : ℂ) := by
    ext τ; rw [deriv_tricomiFreqSolution hg ξ τ, timeDuhamelDeriv,
      ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; push_cast; rfl
  have hval : -((t * ξ ^ 2 : ℝ) : ℂ) * tricomiFreqSolution g ξ t + g t =
      ((-(t * ξ ^ 2) * timeDuhamel ψ t ξ + ψ t : ℝ) : ℂ) := by
    have h0 : tricomiFreqSolution g ξ t = (timeDuhamel ψ t ξ : ℂ) := by
      rw [tricomiFreqSolution_def, timeDuhamel, ← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; push_cast; rfl
    rw [h0]; dsimp [g]; push_cast; ring
  rw [heq, hval] at hc
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl

/-- Complex-valued mode propagator for temporal profile `ψ : ℝ → ℝ` and Hermite mode `n : ℕ`, with
the exact `(2π)^(-1/2) * (-i)^n` normalization coming from `spatialFourier_hermiteFunction`. -/
def tricomiModeCoeffComplex (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℂ :=
  ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
    ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (((∫ s in (0 : ℝ)..t, tricomiPropagator t s (|ξ|) * ψ s) : ℝ) : ℂ) *
      (TauCeti.hermiteFunction n ξ : ℂ)

/-- Definitional unfolding of `tricomiModeCoeffComplex`. -/
theorem tricomiModeCoeffComplex_def (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    tricomiModeCoeffComplex ψ n t x =
      ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (((∫ s in (0 : ℝ)..t, tricomiPropagator t s (|ξ|) * ψ s) : ℝ) : ℂ) *
          (TauCeti.hermiteFunction n ξ : ℂ) := (rfl)

/-- Real-valued Hermite mode propagator `u_n(ψ, t, x) = (tricomiModeCoeffComplex ψ n t x).re`. -/
def tricomiModeCoeff (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  (tricomiModeCoeffComplex ψ n t x).re

/-- Definitional unfolding of `tricomiModeCoeff`. -/
theorem tricomiModeCoeff_def (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    tricomiModeCoeff ψ n t x = (tricomiModeCoeffComplex ψ n t x).re := (rfl)

/-- At `t = 0`, `tricomiModeCoeffComplex ψ n 0 x = 0`. -/
@[simp, grind =]
theorem tricomiModeCoeffComplex_zero_left (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    tricomiModeCoeffComplex ψ n 0 x = 0 := by simp [tricomiModeCoeffComplex_def]

/-- At `t = 0`, `tricomiModeCoeff ψ n 0 x = 0`. -/
@[simp, grind =]
theorem tricomiModeCoeff_zero_left (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    tricomiModeCoeff ψ n 0 x = 0 := by simp [tricomiModeCoeff_def]

/-- Reality of `tricomiModeCoeffComplex` via Hermite parity `φ_n(-ξ) = (-1)^n φ_n(ξ)`. -/
theorem conj_tricomiModeCoeffComplex (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    starRingEnd ℂ (tricomiModeCoeffComplex ψ n t x) = tricomiModeCoeffComplex ψ n t x := by
  rw [tricomiModeCoeffComplex_def]
  change starRingEnd ℂ (((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (timeDuhamel ψ t ξ : ℂ) * (TauCeti.hermiteFunction n ξ : ℂ)) =
    ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (timeDuhamel ψ t ξ : ℂ) * (TauCeti.hermiteFunction n ξ : ℂ)
  rw [map_mul, ← integral_conj, ← integral_neg_eq_self (G := ℝ) (E := ℂ) (μ := volume)]
  have hpow : starRingEnd ℂ ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) =
      ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) * (-1 : ℂ) ^ n := by
    rw [map_div₀, map_pow, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    have hi : Complex.I ^ n = (-1 : ℂ) ^ n * (-Complex.I) ^ n := by rw [← mul_pow]; congr 1; ring
    rw [hi]; ring
  rw [hpow, mul_assoc, ← integral_const_mul]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [map_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_ofReal,
    timeDuhamel_even, TauCeti.hermiteFunction_neg]
  have hexp : starRingEnd ℂ (Complex.I * (x : ℂ) * ((-ξ : ℝ) : ℂ)) =
      Complex.I * (x : ℂ) * (ξ : ℂ) := by simp [Complex.conj_I]
  rw [hexp]; push_cast
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * -1 = 1 by ring, one_pow]
  calc (-1 : ℂ) ^ n * (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (timeDuhamel ψ t ξ : ℂ) *
          ((-1 : ℂ) ^ n * (TauCeti.hermiteFunction n ξ : ℂ)))
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (timeDuhamel ψ t ξ : ℂ) *
            (TauCeti.hermiteFunction n ξ : ℂ)) := by ring
    _ = _ := by rw [h1, one_mul]

/-- The imaginary part of `tricomiModeCoeffComplex ψ n t x` vanishes identically. -/
@[simp, grind =]
theorem tricomiModeCoeffComplex_im (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    (tricomiModeCoeffComplex ψ n t x).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_tricomiModeCoeffComplex ψ n t x)

/-- Coercion `(tricomiModeCoeff ψ n t x : ℂ) = tricomiModeCoeffComplex ψ n t x`. -/
@[simp, grind =]
theorem ofReal_tricomiModeCoeff (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    (tricomiModeCoeff ψ n t x : ℂ) = tricomiModeCoeffComplex ψ n t x :=
  Complex.ext rfl (tricomiModeCoeffComplex_im ψ n t x).symm

private theorem integrable_pow_mul_hermiteFunction (k n : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * |TauCeti.hermiteFunction n ξ|) volume := by
  simpa only [Real.norm_eq_abs, TauCeti.hermiteSchwartzMap_apply] using
    (TauCeti.hermiteSchwartzMap n).integrable_pow_mul volume k

private theorem integrable_one_add_sq_pow_hermite (m n : ℕ) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ m * |TauCeti.hermiteFunction n ξ|) volume := by
  have hp (q : Polynomial ℝ) :
      Integrable (fun ξ : ℝ ↦ |q.eval ξ| * |TauCeti.hermiteFunction n ξ|) volume := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq1 hq2 =>
      refine (hq1.add hq2).mono' (((q₁ + q₂).continuous.abs.mul
        (TauCeti.continuous_hermiteFunction n).abs).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, Polynomial.eval_add]
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      nlinarith [abs_add_le (q₁.eval ξ) (q₂.eval ξ), abs_nonneg (TauCeti.hermiteFunction n ξ)]
    | monomial j c =>
      exact ((integrable_pow_mul_hermiteFunction j n).const_mul |c|).congr
        (Eventually.of_forall fun ξ ↦ by
          simp only [Polynomial.eval_monomial, abs_mul, abs_pow]; ring)
  let p : Polynomial ℝ := (1 + Polynomial.X ^ 2) ^ m
  refine (hp p).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [show p.eval ξ = (1 + ξ ^ 2) ^ m by simp [p], abs_of_pos (pow_pos (by positivity) m)]

private theorem integrable_modeIntegrand {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (timeDuhamel ψ t ξ : ℂ) * (TauCeti.hermiteFunction n ξ : ℂ)) volume := by
  obtain ⟨C, _, hbd⟩ := abs_timeDuhamel_le_on_Icc hψ t
  refine ((TauCeti.integrable_hermiteFunction n).norm.const_mul C).mono'
    ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp
        ((continuous_timeDuhamel hψ).comp (continuous_const.prodMk continuous_id)))).mul
      (Complex.continuous_ofReal.comp (TauCeti.continuous_hermiteFunction n))).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
    have harg : Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd t ⟨ht, le_rfl⟩ ξ) (norm_nonneg _)

/-- Explicit real cosine formula for even Hermite modes `n = 2 * k`. -/
theorem tricomiModeCoeff_even {ψ : ℝ → ℝ} (hψ : Continuous ψ) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    tricomiModeCoeff ψ (2 * k) t x =
      ((-1 : ℝ) ^ k / Real.sqrt (2 * Real.pi)) *
        ∫ ξ : ℝ, Real.cos (x * ξ) *
          (∫ s in (0 : ℝ)..t, tricomiPropagator t s (|ξ|) * ψ s) *
          TauCeti.hermiteFunction (2 * k) ξ := by
  rw [tricomiModeCoeff_def, tricomiModeCoeffComplex_def]
  change (((-Complex.I) ^ (2 * k) / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (timeDuhamel ψ t ξ : ℂ) * (TauCeti.hermiteFunction (2 * k) ξ : ℂ)).re =
    ((-1 : ℝ) ^ k / Real.sqrt (2 * Real.pi)) *
      ∫ ξ : ℝ, Real.cos (x * ξ) * timeDuhamel ψ t ξ * TauCeti.hermiteFunction (2 * k) ξ
  have hpre : (-Complex.I) ^ (2 * k) / (Real.sqrt (2 * Real.pi) : ℂ) =
      (((-1 : ℝ) ^ k / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    rw [pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [sq], Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hpre, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (integrable_modeIntegrand hψ (2 * k) ht x)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have hexp : Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) =
      (Real.cos (x * ξ) : ℂ) + (Real.sin (x * ξ) : ℂ) * Complex.I := by
    rw [show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, add_mul, add_mul, Complex.add_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have h2 : ((Real.sin (x * ξ) : ℂ) * Complex.I * (timeDuhamel ψ t ξ : ℂ) *
      (TauCeti.hermiteFunction (2 * k) ξ : ℂ)).re = 0 := by
    have hEq : (Real.sin (x * ξ) : ℂ) * Complex.I * (timeDuhamel ψ t ξ : ℂ) *
        (TauCeti.hermiteFunction (2 * k) ξ : ℂ) =
        ((Real.sin (x * ξ) * timeDuhamel ψ t ξ * TauCeti.hermiteFunction (2 * k) ξ : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    rw [hEq, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, zero_mul, sub_self]
  rw [h2, add_zero]

/-- Explicit real sine formula for odd Hermite modes `n = 2 * k + 1`. -/
theorem tricomiModeCoeff_odd {ψ : ℝ → ℝ} (hψ : Continuous ψ) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    tricomiModeCoeff ψ (2 * k + 1) t x =
      ((-1 : ℝ) ^ k / Real.sqrt (2 * Real.pi)) *
        ∫ ξ : ℝ, Real.sin (x * ξ) *
          (∫ s in (0 : ℝ)..t, tricomiPropagator t s (|ξ|) * ψ s) *
          TauCeti.hermiteFunction (2 * k + 1) ξ := by
  rw [tricomiModeCoeff_def, tricomiModeCoeffComplex_def]
  change (((-Complex.I) ^ (2 * k + 1) / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (timeDuhamel ψ t ξ : ℂ) * (TauCeti.hermiteFunction (2 * k + 1) ξ : ℂ)).re =
    ((-1 : ℝ) ^ k / Real.sqrt (2 * Real.pi)) *
      ∫ ξ : ℝ, Real.sin (x * ξ) * timeDuhamel ψ t ξ * TauCeti.hermiteFunction (2 * k + 1) ξ
  have hpre : (-Complex.I) ^ (2 * k + 1) / (Real.sqrt (2 * Real.pi) : ℂ) =
      (((-1 : ℝ) ^ k / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I) := by
    rw [pow_succ, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [sq], Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]; ring
  rw [hpre, mul_assoc, Complex.re_ofReal_mul]; congr 1
  rw [← integral_const_mul, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      ((integrable_modeIntegrand hψ (2 * k + 1) ht x).const_mul (-Complex.I))]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have hexp : Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) =
      (Real.cos (x * ξ) : ℂ) + (Real.sin (x * ξ) : ℂ) * Complex.I := by
    rw [show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hEq : -Complex.I * (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (timeDuhamel ψ t ξ : ℂ) * (TauCeti.hermiteFunction (2 * k + 1) ξ : ℂ)) =
      ((Real.sin (x * ξ) * timeDuhamel ψ t ξ * TauCeti.hermiteFunction (2 * k + 1) ξ : ℝ) : ℂ) -
        ((Real.cos (x * ξ) * timeDuhamel ψ t ξ * TauCeti.hermiteFunction (2 * k + 1) ξ : ℝ) : ℂ) *
          Complex.I := by
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    calc -Complex.I * (((Real.cos (x * ξ) : ℂ) + (Real.sin (x * ξ) : ℂ) * Complex.I) *
            (timeDuhamel ψ t ξ : ℂ) * (TauCeti.hermiteFunction (2 * k + 1) ξ : ℂ))
      _ = -(Complex.I ^ 2) * ((Real.sin (x * ξ) : ℂ) * (timeDuhamel ψ t ξ : ℂ) *
            (TauCeti.hermiteFunction (2 * k + 1) ξ : ℂ)) -
          (Real.cos (x * ξ) : ℂ) * (timeDuhamel ψ t ξ : ℂ) *
            (TauCeti.hermiteFunction (2 * k + 1) ξ : ℂ) * Complex.I := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hEq, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, zero_mul, sub_self, sub_zero]

/-! ### 3. Dominated Fréchet derivatives, Fourier inversion, and classical PDE solution -/

/-- Fourier inversion for `TauCeti.hermiteFunction n`:
`(1 / √(2π)) * (-i)^n * ∫ ξ : ℝ, exp(i * x * ξ) * φ_n(ξ) = φ_n(x)` for every `n : ℕ` and `x : ℝ`. -/
theorem fourier_inversion_hermiteFunction (n : ℕ) (x : ℝ) :
    ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
        (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (TauCeti.hermiteFunction n ξ : ℂ)) =
      (TauCeti.hermiteFunction n x : ℂ) := by
  let f : ℝ → ℂ := fun y ↦ (TauCeti.hermiteFunction n y : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (TauCeti.continuous_hermiteFunction n)
  have hf_int : Integrable f volume := (TauCeti.integrable_hermiteFunction n).ofReal
  have hFour_f : 𝓕 f = fun v ↦ (Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I) ^ n *
      (TauCeti.hermiteFunction n (2 * Real.pi * v) : ℂ) := by
    ext v; rw [← spatialFourier_two_pi_mul, spatialFourier_hermiteFunction]
  have hFour_int : Integrable (𝓕 f) volume := by
    rw [hFour_f]
    exact (hf_int.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul _
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hFour_int) x
  rw [Real.fourierInv_eq'] at hinv
  have hinner : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • 𝓕 f v) =
      ∫ v : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x : ℝ) * v)) * 𝓕 f v :=
    integral_congr_ae (Eventually.of_forall fun v ↦ by
      dsimp only; rw [real_inner_eq_re_inner ℝ v x, RCLike.inner_apply]
      simp only [RCLike.conj_to_real, RCLike.re_to_real, smul_eq_mul]
      congr 1; congr 1; push_cast; ring)
  have hcov : (∫ v : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x : ℝ) * v)) * 𝓕 f v) =
      ((2 * Real.pi)⁻¹ : ℝ) • ∫ ξ : ℝ,
        Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * 𝓕 f (ξ / (2 * Real.pi)) := by
    have h := Measure.integral_comp_mul_left
      (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * 𝓕 f (ξ / (2 * Real.pi)))
      (2 * Real.pi)
    simp only [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))] at h
    rw [← h]; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [mul_div_cancel_left₀ v (by positivity),
      show (2 : ℂ) * ↑Real.pi * Complex.I * ((x : ℝ) * v) =
        Complex.I * (x : ℂ) * ((2 * Real.pi * v : ℝ) : ℂ) by push_cast; ring]
  rw [hinner, hcov, Complex.real_smul] at hinv
  have hFour_div (ξ : ℝ) : 𝓕 f (ξ / (2 * Real.pi)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I) ^ n * (TauCeti.hermiteFunction n ξ : ℂ) := by
    rw [← spatialFourier_eq_fourier, spatialFourier_hermiteFunction]
  simp_rw [hFour_div] at hinv
  have hpull : (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I) ^ n * (TauCeti.hermiteFunction n ξ : ℂ))) =
      ((Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I) ^ n) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (TauCeti.hermiteFunction n ξ : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; ring)
  set c : ℝ := Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hreal : (2 * Real.pi)⁻¹ * c = c⁻¹ := by rw [← hc_sq]; field_simp [hc_pos.ne']
  have hconst : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (-Complex.I) ^ n) =
      (-Complex.I) ^ n / (c : ℂ) := by
    calc (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (-Complex.I) ^ n)
      _ = (((2 * Real.pi)⁻¹ * c : ℝ) : ℂ) * (-Complex.I) ^ n := by push_cast; ring
      _ = (-Complex.I) ^ n / (c : ℂ) := by rw [hreal]; push_cast; ring
  rw [hpull, ← mul_assoc, hconst] at hinv; exact hinv

private theorem norm_exp_I_mul_ofReal (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have harg : Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]; exact Complex.norm_exp_ofReal_mul_I _

private theorem continuousOn_hermiteFourierIntegral {g : ℝ → ℝ → ℝ} {q : ℝ → ℂ} {m n : ℕ}
    (hg_cont : Continuous (Function.uncurry g)) (hq_cont : Continuous q)
    (hq_bd : ∀ ξ : ℝ, ‖q ξ‖ ≤ (1 + ξ ^ 2) ^ m)
    (hg_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g t ξ| ≤ C * (1 + ξ ^ 2) ^ m) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ : ℝ, Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
        (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ))
      (Ici (0 : ℝ) ×ˢ univ) := by
  intro p₀ hp₀
  have hp₀_nn : 0 ≤ p₀.1 := hp₀.1
  set T : ℝ := p₀.1 + 1
  have hT_nn : 0 ≤ T := by dsimp [T]; linarith
  have hp₀_lt_T : p₀.1 < T := by dsimp [T]; linarith
  obtain ⟨C, _, hbd⟩ := hg_bd T hT_nn
  let F : ℝ × ℝ → ℝ → ℂ := fun p ξ ↦
    Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)
  let V : Set (ℝ × ℝ) := Icc (0 : ℝ) T ×ˢ univ
  have hV_nhds : V ∈ 𝓝[Ici (0 : ℝ) ×ˢ univ] p₀ :=
    Filter.mem_of_superset
      (inter_mem_nhdsWithin _ ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hp₀_lt_T, trivial⟩))
      fun p ⟨hp1, hp2⟩ ↦ ⟨⟨hp1.1, hp2.1.le⟩, trivial⟩
  have hcont_V : ContinuousOn (fun p ↦ ∫ ξ : ℝ, F p ξ) V := by
    refine continuousOn_of_dominated (bound := fun ξ ↦
        C * ((1 + ξ ^ 2) ^ (2 * m) * |TauCeti.hermiteFunction n ξ|))
      (fun p _ ↦ ((((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (hg_cont.comp (continuous_const.prodMk continuous_id)))).mul
        hq_cont).mul (Complex.continuous_ofReal.comp
          (TauCeti.continuous_hermiteFunction n))).aestronglyMeasurable)
      (fun p hp ↦ Eventually.of_forall fun ξ ↦ ?_)
      ((integrable_one_add_sq_pow_hermite (2 * m) n).const_mul C)
      (Eventually.of_forall fun ξ ↦ Continuous.continuousOn
        ((((Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const)).mul
          (Complex.continuous_ofReal.comp
            (hg_cont.comp (continuous_fst.prodMk continuous_const)))).mul
          continuous_const).mul continuous_const))
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |g p.1 ξ| * ‖q ξ‖ * |TauCeti.hermiteFunction n ξ|
        ≤ (C * (1 + ξ ^ 2) ^ m) * (1 + ξ ^ 2) ^ m * |TauCeti.hermiteFunction n ξ| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hbd p.1 hp.1 ξ) (hq_bd ξ) (norm_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = C * ((1 + ξ ^ 2) ^ (2 * m) * |TauCeti.hermiteFunction n ξ|) := by
          rw [two_mul, pow_add]; ring
  exact (hcont_V p₀ ⟨⟨hp₀_nn, hp₀_lt_T.le⟩, trivial⟩).mono_of_mem_nhdsWithin hV_nhds

private theorem integrable_hermiteFourier_term {g : ℝ → ℝ → ℝ} {q : ℝ → ℂ} {k m n : ℕ}
    (hg_cont : Continuous (Function.uncurry g)) (hq_cont : Continuous q)
    (hq_bd : ∀ ξ : ℝ, ‖q ξ‖ ≤ (1 + ξ ^ 2) ^ k)
    {T C : ℝ} (hC : 0 ≤ C) (hg_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ, |g t ξ| ≤ C * (1 + ξ ^ 2) ^ m)
    {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) T) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)) volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)) volume :=
    ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (hg_cont.comp (continuous_const.prodMk continuous_id)))).mul
      hq_cont).mul (Complex.continuous_ofReal.comp
        (TauCeti.continuous_hermiteFunction n))).aestronglyMeasurable
  refine ((integrable_one_add_sq_pow_hermite (m + k) n).const_mul C).mono' hmeas
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |g p.1 ξ| * ‖q ξ‖ * |TauCeti.hermiteFunction n ξ|
      ≤ (C * (1 + ξ ^ 2) ^ m) * (1 + ξ ^ 2) ^ k * |TauCeti.hermiteFunction n ξ| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hg_bd p.1 hp ξ) (hq_bd ξ) (norm_nonneg _)
            (mul_nonneg hC (pow_nonneg (by positivity) m)))
          (abs_nonneg _)
    _ = C * ((1 + ξ ^ 2) ^ (m + k) * |TauCeti.hermiteFunction n ξ|) := by rw [pow_add]; ring

private theorem hasFDerivAt_hermiteFourierIntegral {g g' : ℝ → ℝ → ℝ} {q : ℝ → ℂ} {m n : ℕ}
    (hg_cont : Continuous (Function.uncurry g)) (hg'_cont : Continuous (Function.uncurry g'))
    (hq_cont : Continuous q) (hq_bd : ∀ ξ : ℝ, ‖q ξ‖ ≤ (1 + ξ ^ 2) ^ m)
    (hg_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg'_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g' t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg_deriv : ∀ t ξ : ℝ, HasDerivAt (fun τ ↦ g τ ξ) (g' t ξ) t)
    {p₀ : ℝ × ℝ} (hp₀ : 0 < p₀.1) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦
        ∫ ξ : ℝ, Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
          (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (∫ ξ : ℝ, Complex.exp (Complex.I * (p₀.2 : ℂ) * (ξ : ℂ)) *
            (g' p₀.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (∫ ξ : ℝ, Complex.exp (Complex.I * (p₀.2 : ℂ) * (ξ : ℂ)) *
            (g p₀.1 ξ : ℂ) * (Complex.I * (ξ : ℂ) * q ξ) *
            (TauCeti.hermiteFunction n ξ : ℂ))) p₀ := by
  let F : ℝ × ℝ → ℝ → ℂ := fun p ξ ↦
    Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)
  let A : ℝ × ℝ → ℝ → ℂ := fun p ξ ↦
    Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g' p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)
  let B : ℝ × ℝ → ℝ → ℂ := fun p ξ ↦
    Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * (Complex.I * (ξ : ℂ) * q ξ) * (TauCeti.hermiteFunction n ξ : ℂ)
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let S₁ : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ L₁
  let S₂ : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ L₂
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℂ) := fun p ξ ↦ S₁ (A p ξ) + S₂ (B p ξ)
  set δ : ℝ := p₀.1 / 2
  have hδ_pos : 0 < δ := half_pos hp₀
  set T : ℝ := p₀.1 + δ
  have hT_nn : 0 ≤ T := by positivity
  obtain ⟨Cg, hCg, hbd_g⟩ := hg_bd T hT_nn
  obtain ⟨Cg', hCg', hbd_g'⟩ := hg'_bd T hT_nn
  let U : Set (ℝ × ℝ) := Metric.ball p₀ δ
  have hU_nhds : U ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ hδ_pos
  have hU_Icc : ∀ p ∈ U, p.1 ∈ Icc (0 : ℝ) T := by
    intro p hp
    have hdist : |p.1 - p₀.1| < δ := by
      have h1 : dist p.1 p₀.1 ≤ dist p p₀ := le_max_left _ _
      rw [Real.dist_eq] at h1
      exact h1.trans_lt (Metric.mem_ball.mp hp)
    rw [abs_lt] at hdist
    exact ⟨by dsimp [δ] at hdist; linarith, by dsimp [T]; linarith⟩
  have hq'_bd (ξ : ℝ) : ‖Complex.I * (ξ : ℂ) * q ξ‖ ≤ (1 + ξ ^ 2) ^ (m + 1) := by
    have hξ : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1)]
    have hpos : 0 ≤ 1 + ξ ^ 2 := by positivity
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ']
    exact mul_le_mul hξ (hq_bd ξ) (norm_nonneg _) hpos
  have hp₀_Icc : p₀.1 ∈ Icc (0 : ℝ) T := hU_Icc p₀ (Metric.mem_ball_self hδ_pos)
  have hF_meas (p : ℝ × ℝ) : AEStronglyMeasurable (F p) volume :=
    ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (hg_cont.comp (continuous_const.prodMk continuous_id)))).mul
      hq_cont).mul (Complex.continuous_ofReal.comp
        (TauCeti.continuous_hermiteFunction n))).aestronglyMeasurable
  have hF₀_int : Integrable (F p₀) volume :=
    integrable_hermiteFourier_term hg_cont hq_cont hq_bd hCg.le hbd_g hp₀_Icc
  have hA₀_int : Integrable (A p₀) volume :=
    integrable_hermiteFourier_term hg'_cont hq_cont hq_bd hCg'.le hbd_g' hp₀_Icc
  have hB₀_int : Integrable (B p₀) volume :=
    integrable_hermiteFourier_term hg_cont
      ((continuous_const.mul Complex.continuous_ofReal).mul hq_cont) hq'_bd hCg.le hbd_g hp₀_Icc
  have hF'₀_int : Integrable (F' p₀) volume :=
    (S₁.integrable_comp hA₀_int).add (S₂.integrable_comp hB₀_int)
  set dom : ℝ → ℝ := fun ξ ↦
    (Cg' * ‖S₁‖ + Cg * ‖S₂‖) * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|)
  have hdom_int : Integrable dom volume :=
    (integrable_one_add_sq_pow_hermite (2 * m + 2) n).const_mul _
  have hF'_bound : ∀ᵐ ξ ∂volume, ∀ p ∈ U, ‖F' p ξ‖ ≤ dom ξ := by
    refine Eventually.of_forall fun ξ p hp ↦ ?_
    have hp_Icc := hU_Icc p hp
    have h1_ge : 1 ≤ 1 + ξ ^ 2 := by linarith [sq_nonneg ξ]
    have hpos_ξ : 0 ≤ (1 + ξ ^ 2) ^ m := pow_nonneg (by positivity) m
    have hA_le : ‖A p ξ‖ ≤ Cg' * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|) := by
      dsimp only [A]
      rw [norm_mul, norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        |g' p.1 ξ| * ‖q ξ‖ * |TauCeti.hermiteFunction n ξ|
          ≤ (Cg' * (1 + ξ ^ 2) ^ (m + 1)) * (1 + ξ ^ 2) ^ m * |TauCeti.hermiteFunction n ξ| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hbd_g' p.1 hp_Icc ξ) (hq_bd ξ) (norm_nonneg _) (by positivity))
              (abs_nonneg _)
        _ ≤ (Cg' * (1 + ξ ^ 2) ^ (m + 1)) * ((1 + ξ ^ 2) * (1 + ξ ^ 2) ^ m) *
              |TauCeti.hermiteFunction n ξ| := by
            gcongr; exact le_mul_of_one_le_left hpos_ξ h1_ge
        _ = Cg' * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|) := by
            rw [show 2 * m + 2 = (m + 1) + 1 + m by omega, pow_add, pow_add, pow_one]; ring
    have hB_le : ‖B p ξ‖ ≤ Cg * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|) := by
      dsimp only [B]
      rw [norm_mul, norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        |g p.1 ξ| * ‖Complex.I * (ξ : ℂ) * q ξ‖ * |TauCeti.hermiteFunction n ξ|
          ≤ (Cg * (1 + ξ ^ 2) ^ (m + 1)) * (1 + ξ ^ 2) ^ (m + 1) * |TauCeti.hermiteFunction n ξ| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hbd_g p.1 hp_Icc ξ) (hq'_bd ξ) (norm_nonneg _) (by positivity))
              (abs_nonneg _)
        _ = Cg * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|) := by
            rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add]; ring
    dsimp only [F', dom]
    calc
      ‖S₁ (A p ξ) + S₂ (B p ξ)‖ ≤ ‖S₁ (A p ξ)‖ + ‖S₂ (B p ξ)‖ := norm_add_le _ _
      _ ≤ ‖S₁‖ * ‖A p ξ‖ + ‖S₂‖ * ‖B p ξ‖ := add_le_add (S₁.le_opNorm _) (S₂.le_opNorm _)
      _ ≤ ‖S₁‖ * (Cg' * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|)) +
          ‖S₂‖ * (Cg * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hB_le (norm_nonneg _))
      _ = (Cg' * ‖S₁‖ + Cg * ‖S₂‖) * ((1 + ξ ^ 2) ^ (2 * m + 2) * |TauCeti.hermiteFunction n ξ|) :=
        by ring
  have hdiff : ∀ᵐ ξ ∂volume, ∀ p ∈ U, HasFDerivAt (fun r ↦ F r ξ) (F' p ξ) p := by
    refine Eventually.of_forall fun ξ p _ ↦ ?_
    have hexp_d : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)))
        (Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) * (Complex.I * (ξ : ℂ))) p.2 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * (Complex.I * (ξ : ℂ)))
          (1 * (Complex.I * (ξ : ℂ))) p.2 := Complex.ofRealCLM.hasDerivAt.mul_const _
      exact ((h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_deriv
        (one_mul _)).cexp
    have hf1 : HasFDerivAt (fun r : ℝ × ℝ ↦ Complex.exp (Complex.I * (r.2 : ℂ) * (ξ : ℂ)))
        (L₂.smulRight (Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) * (Complex.I * (ξ : ℂ)))) p :=
      (hexp_d.hasFDerivAt.comp p L₂.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [L₂])
    have hf2 : HasFDerivAt (fun r : ℝ × ℝ ↦ (g r.1 ξ : ℂ)) (L₁.smulRight (g' p.1 ξ : ℂ)) p :=
      ((hg_deriv p.1 ξ).ofReal_comp.hasFDerivAt.comp p L₁.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [L₁])
    have hprod := (hf1.mul hf2).mul_const (q ξ * (TauCeti.hermiteFunction n ξ : ℂ))
    refine (hprod.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp [F]; ring)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [F', S₁, S₂, A, B, L₁, L₂]
    ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le hU_nhds
    (Eventually.of_forall hF_meas) hF₀_int hF'₀_int.aestronglyMeasurable hF'_bound hdom_int hdiff
  refine hmain.congr_fderiv ?_
  calc
    ∫ ξ : ℝ, F' p₀ ξ = (∫ ξ : ℝ, S₁ (A p₀ ξ)) + ∫ ξ : ℝ, S₂ (B p₀ ξ) :=
      integral_add (S₁.integrable_comp hA₀_int) (S₂.integrable_comp hB₀_int)
    _ = S₁ (∫ ξ : ℝ, A p₀ ξ) + S₂ (∫ ξ : ℝ, B p₀ ξ) := by
      rw [← S₁.integral_comp_comm hA₀_int, ← S₂.integral_comp_comm hB₀_int]
    _ = _ := rfl

private theorem hasFDerivWithinAt_hermiteFourierIntegral {g g' : ℝ → ℝ → ℝ} {q : ℝ → ℂ} {m n : ℕ}
    (hg_cont : Continuous (Function.uncurry g)) (hg'_cont : Continuous (Function.uncurry g'))
    (hq_cont : Continuous q) (hq_bd : ∀ ξ : ℝ, ‖q ξ‖ ≤ (1 + ξ ^ 2) ^ m)
    (hg_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg'_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g' t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg_deriv : ∀ t ξ : ℝ, HasDerivAt (fun τ ↦ g τ ξ) (g' t ξ) t)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ici (0 : ℝ) ×ˢ univ) :
    HasFDerivWithinAt
      (fun p : ℝ × ℝ ↦
        ∫ ξ : ℝ, Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
          (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (∫ ξ : ℝ, Complex.exp (Complex.I * (p₀.2 : ℂ) * (ξ : ℂ)) *
            (g' p₀.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (∫ ξ : ℝ, Complex.exp (Complex.I * (p₀.2 : ℂ) * (ξ : ℂ)) *
            (g p₀.1 ξ : ℂ) * (Complex.I * (ξ : ℂ) * q ξ) *
            (TauCeti.hermiteFunction n ξ : ℂ)))
      (Ici (0 : ℝ) ×ˢ univ) p₀ := by
  let S_open : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hclos : closure S_open = Ici (0 : ℝ) ×ˢ univ := by
    rw [closure_prod_eq, closure_Ioi, closure_univ]
  have hsub : S_open ⊆ Ici (0 : ℝ) ×ˢ univ := hclos ▸ subset_closure
  let I_fn : ℝ × ℝ → ℂ := fun p ↦
    ∫ ξ : ℝ, Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)
  let A_int : ℝ × ℝ → ℂ := fun p ↦
    ∫ ξ : ℝ, Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g' p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)
  let B_int : ℝ × ℝ → ℂ := fun p ↦
    ∫ ξ : ℝ, Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * (Complex.I * (ξ : ℂ) * q ξ) * (TauCeti.hermiteFunction n ξ : ℂ)
  let S₁ : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let S₂ : ℂ →L[ℝ] (ℝ × ℝ →L[ℝ] ℂ) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let D_fn : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℂ) := fun p ↦ S₁ (A_int p) + S₂ (B_int p)
  have hq_bd1 (ξ : ℝ) : ‖q ξ‖ ≤ (1 + ξ ^ 2) ^ (m + 1) := by
    have hpos : 0 ≤ (1 + ξ ^ 2) ^ m := pow_nonneg (by positivity) m
    exact (hq_bd ξ).trans
      (by rw [pow_succ]; exact le_mul_of_one_le_right hpos (by linarith [sq_nonneg ξ]))
  have hq'_bd (ξ : ℝ) : ‖Complex.I * (ξ : ℂ) * q ξ‖ ≤ (1 + ξ ^ 2) ^ (m + 1) := by
    have hξ : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1)]
    have hpos : 0 ≤ 1 + ξ ^ 2 := by positivity
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ']
    exact mul_le_mul hξ (hq_bd ξ) (norm_nonneg _) hpos
  have hI_cont := continuousOn_hermiteFourierIntegral (n := n) hg_cont hq_cont hq_bd1 hg_bd
  have hA_cont := continuousOn_hermiteFourierIntegral (n := n) hg'_cont hq_cont hq_bd1 hg'_bd
  have hB_cont := continuousOn_hermiteFourierIntegral (n := n) hg_cont
    ((continuous_const.mul Complex.continuous_ofReal).mul hq_cont) hq'_bd hg_bd
  have hD_cont : ContinuousOn D_fn (Ici (0 : ℝ) ×ˢ univ) :=
    (S₁.continuous.comp_continuousOn hA_cont).add (S₂.continuous.comp_continuousOn hB_cont)
  have hopen_fderiv : ∀ p ∈ S_open, HasFDerivAt I_fn (D_fn p) p := fun p hp ↦
    hasFDerivAt_hermiteFourierIntegral hg_cont hg'_cont hq_cont hq_bd hg_bd hg'_bd hg_deriv hp.1
  rw [← hclos]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun p hp ↦ (hopen_fderiv p hp).differentiableAt.differentiableWithinAt)
    ((convex_Ioi (0 : ℝ)).prod convex_univ) (isOpen_Ioi.prod isOpen_univ)
    (fun p hp ↦ (hI_cont p (hclos ▸ hp)).mono hsub)
    ((hD_cont p₀ hp₀).mono hsub |>.congr'
      (eventuallyEq_nhdsWithin_of_eqOn fun p hp ↦ (hopen_fderiv p hp).fderiv.symm))

private theorem hasDerivAt_fst_hermiteFourier {g g' : ℝ → ℝ → ℝ} {q : ℝ → ℂ} {m n : ℕ}
    (hg_cont : Continuous (Function.uncurry g)) (hg'_cont : Continuous (Function.uncurry g'))
    (hq_cont : Continuous q) (hq_bd : ∀ ξ : ℝ, ‖q ξ‖ ≤ (1 + ξ ^ 2) ^ m)
    (hg_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg'_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g' t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg_deriv : ∀ t ξ : ℝ, HasDerivAt (fun τ ↦ g τ ξ) (g' t ξ) t)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (g τ ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ))
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (g' s ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)) s := by
  have hemb : HasDerivAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have hf := (hasFDerivAt_hermiteFourierIntegral (n := n) hg_cont hg'_cont hq_cont hq_bd
    hg_bd hg'_bd hg_deriv (p₀ := (s, x)) hs).comp_hasDerivAt s hemb
  exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

private theorem hasDerivAt_snd_hermiteFourier {g g' : ℝ → ℝ → ℝ} {q : ℝ → ℂ} {m n : ℕ}
    (hg_cont : Continuous (Function.uncurry g)) (hg'_cont : Continuous (Function.uncurry g'))
    (hq_cont : Continuous q) (hq_bd : ∀ ξ : ℝ, ‖q ξ‖ ≤ (1 + ξ ^ 2) ^ m)
    (hg_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg'_bd : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g' t ξ| ≤ C * (1 + ξ ^ 2) ^ (m + 1))
    (hg_deriv : ∀ t ξ : ℝ, HasDerivAt (fun τ ↦ g τ ξ) (g' t ξ) t)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
        (g t ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ))
      (∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) *
        (g t ξ : ℂ) * (Complex.I * (ξ : ℂ) * q ξ) * (TauCeti.hermiteFunction n ξ : ℂ)) y := by
  have hemb : HasDerivAt (fun z : ℝ ↦ (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  have hf := (hasFDerivAt_hermiteFourierIntegral (n := n) hg_cont hg'_cont hq_cont hq_bd
    hg_bd hg'_bd hg_deriv (p₀ := (t, y)) ht).comp_hasDerivAt y hemb
  exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- **Classical PDE Solution for Each Hermite Mode**: for every continuous temporal profile
`ψ : ℝ → ℝ` and Hermite mode `n : ℕ`, `tricomiModeCoeff ψ n` is a classical `C^2` solution of
`∂_{tt} u(t, x) = t * ∂_{xx} u(t, x) + ψ(t) * φ_n(x)` on `[0, ∞) × ℝ` with zero Cauchy data. -/
theorem isClassicalTricomiSolution_tricomiModeCoeff {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ) :
    IsClassicalTricomiSolution (fun t x ↦ ψ t * TauCeti.hermiteFunction n x)
      (tricomiModeCoeff ψ n) := by
  rw [isClassicalTricomiSolution_def]
  let S : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ univ
  have hS_unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  let g₀ : ℝ → ℝ → ℝ := timeDuhamel ψ
  let g₁ : ℝ → ℝ → ℝ := timeDuhamelDeriv ψ
  let g₂ : ℝ → ℝ → ℝ := fun t ξ ↦ -(t * ξ ^ 2) * timeDuhamel ψ t ξ + ψ t
  have hg₀_cont : Continuous (Function.uncurry g₀) := continuous_timeDuhamel hψ
  have hg₁_cont : Continuous (Function.uncurry g₁) := continuous_timeDuhamelDeriv hψ
  have hg₂_cont : Continuous (Function.uncurry g₂) :=
    (((continuous_fst.mul (continuous_snd.pow 2)).neg).mul hg₀_cont).add (hψ.comp continuous_fst)
  have hg₀_bd (m : ℕ) : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g₀ t ξ| ≤ C * (1 + ξ ^ 2) ^ m := fun T _ ↦ by
    obtain ⟨C, hC, hbd⟩ := abs_timeDuhamel_le_on_Icc hψ T
    exact ⟨C, hC, fun t ht ξ ↦ (hbd t ht ξ).trans
      (le_mul_of_one_le_right hC.le (one_le_pow₀ (by linarith [sq_nonneg ξ])))⟩
  have hg₁_bd (m : ℕ) (hm : 1 ≤ m) : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g₁ t ξ| ≤ C * (1 + ξ ^ 2) ^ m := fun T hT ↦ by
    obtain ⟨C, hC, hbd⟩ := abs_timeDuhamelDeriv_le_on_Icc hψ T hT
    exact ⟨C, hC, fun t ht ξ ↦ (hbd t ht ξ).trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ (by linarith [sq_nonneg ξ] : 1 ≤ 1 + ξ ^ 2) hm) hC.le)⟩
  have hg₂_bd (m : ℕ) (hm : 1 ≤ m) : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ : ℝ,
      |g₂ t ξ| ≤ C * (1 + ξ ^ 2) ^ m := fun T hT ↦ by
    obtain ⟨C₀, hC₀, hbd₀⟩ := abs_timeDuhamel_le_on_Icc hψ T
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.bddAbove_image hψ.norm.continuousOn
    set Cψ : ℝ := max 1 Mψ
    set C : ℝ := T * C₀ + Cψ
    have hCψ_pos : 0 < Cψ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg hT hC₀.le) hCψ_pos
    refine ⟨C, hC_pos, fun t ht ξ ↦ ?_⟩
    have h2 : |ψ t| ≤ Cψ := by
      have hmψ : ‖ψ t‖ ≤ Mψ := hMψ ⟨t, ht, rfl⟩
      rw [Real.norm_eq_abs] at hmψ; exact hmψ.trans (le_max_right _ _)
    have htri := abs_add_le (-(t * ξ ^ 2) * timeDuhamel ψ t ξ) (ψ t)
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sq_nonneg ξ)] at htri
    have hterm1 : t * ξ ^ 2 * |timeDuhamel ψ t ξ| ≤ T * C₀ * (1 + ξ ^ 2) := by
      have htC : t * |timeDuhamel ψ t ξ| ≤ T * C₀ :=
        mul_le_mul ht.2 (hbd₀ t ht ξ) (abs_nonneg _) hT
      calc t * ξ ^ 2 * |timeDuhamel ψ t ξ| = (t * |timeDuhamel ψ t ξ|) * ξ ^ 2 := by ring
        _ ≤ (T * C₀) * (1 + ξ ^ 2) :=
          mul_le_mul htC (by linarith) (sq_nonneg ξ) (mul_nonneg hT hC₀.le)
    have hterm2 : |ψ t| ≤ Cψ * (1 + ξ ^ 2) :=
      h2.trans (le_mul_of_one_le_right hCψ_pos.le (by linarith [sq_nonneg ξ]))
    have hpow : 1 + ξ ^ 2 ≤ (1 + ξ ^ 2) ^ m := by
      simpa using pow_le_pow_right₀ (by linarith [sq_nonneg ξ] : 1 ≤ 1 + ξ ^ 2) hm
    calc |g₂ t ξ| ≤ T * C₀ * (1 + ξ ^ 2) + Cψ * (1 + ξ ^ 2) := by dsimp [g₂]; linarith
      _ = C * (1 + ξ ^ 2) := by dsimp [C]; ring
      _ ≤ C * (1 + ξ ^ 2) ^ m := mul_le_mul_of_nonneg_left hpow hC_pos.le
  let q₀ : ℝ → ℂ := fun _ ↦ 1
  let q₁ : ℝ → ℂ := fun ξ ↦ Complex.I * (ξ : ℂ) * q₀ ξ
  let q₂ : ℝ → ℂ := fun ξ ↦ Complex.I * (ξ : ℂ) * q₁ ξ
  have hq₀_cont : Continuous q₀ := continuous_const
  have hq₁_cont : Continuous q₁ := (continuous_const.mul Complex.continuous_ofReal).mul hq₀_cont
  have hq₂_cont : Continuous q₂ := (continuous_const.mul Complex.continuous_ofReal).mul hq₁_cont
  have hq₀_bd (ξ : ℝ) : ‖q₀ ξ‖ ≤ (1 + ξ ^ 2) ^ 0 := by simp [q₀]
  have hq₁_bd (ξ : ℝ) : ‖q₁ ξ‖ ≤ (1 + ξ ^ 2) ^ 1 := by
    have hξ : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1)]
    simpa [q₁, q₀, Real.norm_eq_abs] using hξ
  let J : (ℝ → ℝ → ℝ) → (ℝ → ℂ) → ℝ × ℝ → ℂ := fun g q p ↦
    ∫ ξ : ℝ, Complex.exp (Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
      (g p.1 ξ : ℂ) * q ξ * (TauCeti.hermiteFunction n ξ : ℂ)
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hJ₀_fderiv : ∀ p ∈ S,
      HasFDerivWithinAt (J g₀ q₀) (L₁.smulRight (J g₁ q₀ p) + L₂.smulRight (J g₀ q₁ p)) S p :=
    fun p hp ↦ hasFDerivWithinAt_hermiteFourierIntegral hg₀_cont hg₁_cont hq₀_cont hq₀_bd
      (hg₀_bd 1) (hg₁_bd 1 le_rfl) (fun t ξ ↦ hasDerivAt_timeDuhamel hψ ξ t) hp
  have hJ₁₀_fderiv : ∀ p ∈ S,
      HasFDerivWithinAt (J g₁ q₀) (L₁.smulRight (J g₂ q₀ p) + L₂.smulRight (J g₁ q₁ p)) S p :=
    fun p hp ↦ hasFDerivWithinAt_hermiteFourierIntegral hg₁_cont hg₂_cont hq₀_cont hq₀_bd
      (hg₁_bd 1 le_rfl) (hg₂_bd 1 le_rfl) (fun t ξ ↦ hasDerivAt_timeDuhamelDeriv hψ ξ t) hp
  have hJ₀₁_fderiv : ∀ p ∈ S,
      HasFDerivWithinAt (J g₀ q₁) (L₁.smulRight (J g₁ q₁ p) + L₂.smulRight (J g₀ q₂ p)) S p :=
    fun p hp ↦ hasFDerivWithinAt_hermiteFourierIntegral hg₀_cont hg₁_cont hq₁_cont hq₁_bd
      (hg₀_bd 2) (hg₁_bd 2 (by omega)) (fun t ξ ↦ hasDerivAt_timeDuhamel hψ ξ t) hp
  have hJ₁₀_cd1 : ContDiffOn ℝ 1 (J g₁ q₀) S := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl]
    refine contDiffOn_succ_of_fderiv_apply
      (fun p hp ↦ (hJ₁₀_fderiv p hp).differentiableWithinAt) (by simp) (fun v ↦ ?_)
    have hc1 := continuousOn_hermiteFourierIntegral (n := n) hg₂_cont hq₀_cont
      (fun ξ ↦ (hq₀_bd ξ).trans (by linarith [sq_nonneg ξ])) (hg₂_bd 1 le_rfl)
    have hc2 := continuousOn_hermiteFourierIntegral (n := n) hg₁_cont hq₁_cont
      hq₁_bd (hg₁_bd 1 le_rfl)
    rw [contDiffOn_zero]
    exact (((continuousOn_const (c := (L₁ v : ℂ))).mul hc1).add
      ((continuousOn_const (c := (L₂ v : ℂ))).mul hc2)).congr fun p hp ↦ by
      rw [(hJ₁₀_fderiv p hp).fderivWithin (hS_unique p hp)]; simp [J]
  have hJ₀₁_cd1 : ContDiffOn ℝ 1 (J g₀ q₁) S := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl]
    refine contDiffOn_succ_of_fderiv_apply
      (fun p hp ↦ (hJ₀₁_fderiv p hp).differentiableWithinAt) (by simp) (fun v ↦ ?_)
    have hq₂_bd (ξ : ℝ) : ‖q₂ ξ‖ ≤ (1 + ξ ^ 2) ^ 2 := by
      have hξ : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1)]
      have hpos : 0 ≤ 1 + ξ ^ 2 := by positivity
      rw [show q₂ ξ = Complex.I * (ξ : ℂ) * q₁ ξ from rfl, norm_mul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, sq]
      exact mul_le_mul hξ (by simpa using hq₁_bd ξ) (norm_nonneg _) hpos
    have hc1 := continuousOn_hermiteFourierIntegral (n := n) hg₁_cont hq₁_cont
      hq₁_bd (hg₁_bd 1 le_rfl)
    have hc2 := continuousOn_hermiteFourierIntegral (n := n) hg₀_cont hq₂_cont hq₂_bd (hg₀_bd 2)
    rw [contDiffOn_zero]
    exact (((continuousOn_const (c := (L₁ v : ℂ))).mul hc1).add
      ((continuousOn_const (c := (L₂ v : ℂ))).mul hc2)).congr fun p hp ↦ by
      rw [(hJ₀₁_fderiv p hp).fderivWithin (hS_unique p hp)]; simp [J]
  have hJ₀_cd2 : ContDiffOn ℝ 2 (J g₀ q₀) S := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl]
    refine contDiffOn_succ_of_fderiv_apply
      (fun p hp ↦ (hJ₀_fderiv p hp).differentiableWithinAt) (by simp) (fun v ↦ ?_)
    exact (((contDiffOn_const (c := (L₁ v : ℂ))).mul hJ₁₀_cd1).add
      ((contDiffOn_const (c := (L₂ v : ℂ))).mul hJ₀₁_cd1)).congr fun p hp ↦ by
      rw [(hJ₀_fderiv p hp).fderivWithin (hS_unique p hp)]; simp
  set c_pre : ℂ := (-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)
  have hU_eq : Function.uncurry (tricomiModeCoeffComplex ψ n) = fun p ↦ c_pre * J g₀ q₀ p := by
    ext ⟨t, x⟩; simp [tricomiModeCoeffComplex_def, J, g₀, q₀, timeDuhamel, c_pre]
  have hu_cd2 : ContDiffOn ℝ 2 (Function.uncurry (tricomiModeCoeff ψ n)) S := by
    change ContDiffOn ℝ 2 (Complex.reCLM ∘ Function.uncurry (tricomiModeCoeffComplex ψ n)) S
    rw [hU_eq]; exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hJ₀_cd2)
  refine ⟨hu_cd2, fun x ↦ tricomiModeCoeff_zero_left ψ n x, fun x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hemb : HasDerivWithinAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : ℝ)) (Ici 0) 0 :=
      HasDerivAt.hasDerivWithinAt ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
    have hmaps : MapsTo (fun τ : ℝ ↦ (τ, x)) (Ici 0) S := fun _ hτ ↦ ⟨hτ, trivial⟩
    have hdJ := (hJ₀_fderiv (0, x) ⟨le_rfl, trivial⟩).comp_hasDerivWithinAt 0 hemb hmaps
    have hd_val : (L₁.smulRight (J g₁ q₀ (0, x)) + L₂.smulRight (J g₀ q₁ (0, x))) (1, 0) = 0 := by
      simp [L₁, L₂, J, g₁, q₀, timeDuhamelDeriv]
    have hdU : HasDerivWithinAt (fun τ ↦ tricomiModeCoeffComplex ψ n τ x) 0 (Ici 0) 0 := by
      have h1 := (hdJ.congr_deriv hd_val).const_mul c_pre
      rw [mul_zero] at h1
      exact h1.congr
        (fun τ _ ↦ by dsimp [J]; simp [tricomiModeCoeffComplex_def, g₀, q₀, timeDuhamel, c_pre])
        (by dsimp [J]; simp [tricomiModeCoeffComplex_def, g₀, q₀, timeDuhamel, c_pre])
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hdU
    have hdu : HasDerivWithinAt (fun τ ↦ tricomiModeCoeff ψ n τ x) 0 (Ici 0) 0 :=
      (hre.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by simp)
    exact hdu.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  · have hdt2 : HasDerivAt (fun s : ℝ ↦ J g₁ q₀ (s, x)) (J g₂ q₀ (t, x)) t :=
      hasDerivAt_fst_hermiteFourier (n := n) hg₁_cont hg₂_cont hq₀_cont hq₀_bd
        (hg₁_bd 1 le_rfl) (hg₂_bd 1 le_rfl) (fun u ξ ↦ hasDerivAt_timeDuhamelDeriv hψ ξ u) ht x
    have hdx2 : HasDerivAt (fun y : ℝ ↦ J g₀ q₁ (t, y)) (J g₀ q₂ (t, x)) x :=
      hasDerivAt_snd_hermiteFourier (n := n) hg₀_cont hg₁_cont hq₁_cont hq₁_bd
        (hg₀_bd 2) (hg₁_bd 2 (by omega)) (fun u ξ ↦ hasDerivAt_timeDuhamel hψ ξ u) ht x
    have h_u_t : deriv (deriv (fun τ ↦ tricomiModeCoeff ψ n τ x)) t =
        (c_pre * J g₂ q₀ (t, x)).re := by
      have hd1 : ∀ᶠ s in 𝓝 t, deriv (fun τ ↦ tricomiModeCoeff ψ n τ x) s =
          (c_pre * J g₁ q₀ (s, x)).re := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        have hc := (hasDerivAt_fst_hermiteFourier (n := n) hg₀_cont hg₁_cont hq₀_cont hq₀_bd
          (hg₀_bd 1) (hg₁_bd 1 le_rfl) (fun u ξ ↦ hasDerivAt_timeDuhamel hψ ξ u)
          hs x).const_mul c_pre
        have hc' : HasDerivAt (fun τ ↦ tricomiModeCoeffComplex ψ n τ x)
            (c_pre * J g₁ q₀ (s, x)) s :=
          hc.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
            simp [tricomiModeCoeffComplex_def, g₀, q₀, timeDuhamel, c_pre])
        exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc').congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl).deriv
      have hd2 : HasDerivAt (fun s ↦ (c_pre * J g₁ q₀ (s, x)).re)
          (c_pre * J g₂ q₀ (t, x)).re t :=
        ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hdt2.const_mul c_pre)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
      exact (hd2.congr_of_eventuallyEq hd1).deriv
    have h_u_x : deriv (deriv (fun z ↦ tricomiModeCoeff ψ n t z)) x =
        (c_pre * J g₀ q₂ (t, x)).re := by
      have hd1 (y : ℝ) : deriv (fun z ↦ tricomiModeCoeff ψ n t z) y =
          (c_pre * J g₀ q₁ (t, y)).re := by
        have hc := (hasDerivAt_snd_hermiteFourier (n := n) hg₀_cont hg₁_cont hq₀_cont hq₀_bd
          (hg₀_bd 1) (hg₁_bd 1 le_rfl) (fun u ξ ↦ hasDerivAt_timeDuhamel hψ ξ u)
          ht y).const_mul c_pre
        have hc' : HasDerivAt (fun z ↦ tricomiModeCoeffComplex ψ n t z)
            (c_pre * J g₀ q₁ (t, y)) y :=
          hc.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
            simp [tricomiModeCoeffComplex_def, g₀, q₀, timeDuhamel, c_pre])
        exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc').congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl).deriv
      have hd2 : HasDerivAt (fun y ↦ (c_pre * J g₀ q₁ (t, y)).re)
          (c_pre * J g₀ q₂ (t, x)).re x :=
        ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
          (hdx2.const_mul c_pre)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
      rw [funext hd1]; exact hd2.deriv
    rw [h_u_t, h_u_x]
    obtain ⟨C₀, hC₀, hbd₀⟩ := abs_timeDuhamel_le_on_Icc hψ t
    have hq₂_bd (ξ : ℝ) : ‖q₂ ξ‖ ≤ (1 + ξ ^ 2) ^ 1 := by
      have hq₂_val : q₂ ξ = -((ξ : ℂ) ^ 2) := by
        dsimp [q₂, q₁, q₀]
        calc Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ) * 1)
          _ = (Complex.I ^ 2) * (ξ : ℂ) ^ 2 := by ring
          _ = -((ξ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      rw [hq₂_val, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_one]
      linarith
    have hint_g₀q₂ : Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (g₀ t ξ : ℂ) * q₂ ξ * (TauCeti.hermiteFunction n ξ : ℂ)) volume :=
      integrable_hermiteFourier_term (T := t) (m := 0) (k := 1) hg₀_cont hq₂_cont hq₂_bd hC₀.le
        (fun s hs ξ ↦ by simpa using hbd₀ s hs ξ) (p := (t, x)) ⟨ht.le, le_rfl⟩
    have hint_ψ : Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (ψ t : ℂ) * (TauCeti.hermiteFunction n ξ : ℂ)) volume := by
      have hf_int : Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (TauCeti.hermiteFunction n ξ : ℂ)) volume :=
        (TauCeti.integrable_hermiteFunction n).norm.mono'
          (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_ofReal.comp
              (TauCeti.continuous_hermiteFunction n))).aestronglyMeasurable)
          (Eventually.of_forall fun ξ ↦ by
            rw [norm_mul, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real])
      exact (hf_int.const_mul (ψ t : ℂ)).congr (Eventually.of_forall fun ξ ↦ by dsimp only; ring)
    have hsplit : J g₂ q₀ (t, x) =
        (t : ℂ) * J g₀ q₂ (t, x) +
          (ψ t : ℂ) * ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
            (TauCeti.hermiteFunction n ξ : ℂ) := by
      dsimp only [J]
      have hpt : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
            (g₂ t ξ : ℂ) * q₀ ξ * (TauCeti.hermiteFunction n ξ : ℂ)) =
          (fun ξ : ℝ ↦ (t : ℂ) * (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
              (g₀ t ξ : ℂ) * q₂ ξ * (TauCeti.hermiteFunction n ξ : ℂ)) +
            (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
              (ψ t : ℂ) * (TauCeti.hermiteFunction n ξ : ℂ))) := by
        ext ξ
        have hq₂_val : q₂ ξ = -((ξ : ℂ) ^ 2) := by
          dsimp [q₂, q₁, q₀]
          calc Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ) * 1)
            _ = (Complex.I ^ 2) * (ξ : ℂ) ^ 2 := by ring
            _ = -((ξ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
        dsimp only [g₂, g₀, q₀]; rw [hq₂_val]; push_cast; ring
      rw [hpt, integral_add (hint_g₀q₂.const_mul (t : ℂ)) hint_ψ, integral_const_mul]
      congr 1; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; ring)
    have hcomb_c : c_pre * J g₂ q₀ (t, x) =
        (t : ℂ) * (c_pre * J g₀ q₂ (t, x)) +
          ((ψ t * TauCeti.hermiteFunction n x : ℝ) : ℂ) := by
      rw [hsplit, mul_add]; congr 1
      · ring
      · calc
          c_pre * ((ψ t : ℂ) * ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
              (TauCeti.hermiteFunction n ξ : ℂ))
            = (ψ t : ℂ) * (c_pre * ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
                (TauCeti.hermiteFunction n ξ : ℂ)) := by ring
          _ = (ψ t : ℂ) * (TauCeti.hermiteFunction n x : ℂ) := by
              rw [fourier_inversion_hermiteFunction]
          _ = ((ψ t * TauCeti.hermiteFunction n x : ℝ) : ℂ) := by push_cast; rfl
    have hre_comb := congrArg Complex.re hcomb_c
    rwa [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hre_comb

/-- Smoothness (`ContDiffOn ℝ 2`) of `Function.uncurry (tricomiModeCoeff ψ n)` on `[0, ∞) × ℝ`. -/
theorem contDiffOn_tricomiModeCoeff {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ) :
    ContDiffOn ℝ 2 (Function.uncurry (tricomiModeCoeff ψ n)) (Ici (0 : ℝ) ×ˢ univ) :=
  ((isClassicalTricomiSolution_def _ _).mp (isClassicalTricomiSolution_tricomiModeCoeff hψ n)).1

/-! ### 4. Finite-rank classical solutions and smooth Laguerre temporal basis -/

private theorem deriv_deriv_const_mul_of_contDiffAt {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f z) (c : ℝ) :
    deriv (deriv (fun r ↦ c * f r)) z = c * deriv (deriv f) z := by
  obtain ⟨U, hU, hdf⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hzV⟩ := mem_nhds_iff.mp hU
  have hdf_V : ContDiffOn ℝ 2 f V := hdf.mono hVU
  have hd1_eq : ∀ᶠ r in 𝓝 z, deriv (fun w ↦ c * f w) r = c * deriv f r := by
    filter_upwards [hV_open.mem_nhds hzV] with r hr
    exact deriv_const_mul c ((hdf_V.differentiableOn two_ne_zero r hr).differentiableAt
      (hV_open.mem_nhds hr))
  have hd2_at : DifferentiableAt ℝ (deriv f) z :=
    ((hdf_V.deriv_of_isOpen hV_open (by norm_num)).differentiableOn one_ne_zero z hzV)
      |>.differentiableAt (hV_open.mem_nhds hzV)
  exact ((hd2_at.hasDerivAt.const_mul c).congr_of_eventuallyEq hd1_eq).deriv

private theorem deriv_deriv_add_of_contDiffAt {f₁ f₂ : ℝ → ℝ} {z : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ z) (hf₂ : ContDiffAt ℝ 2 f₂ z) :
    deriv (deriv (fun r ↦ f₁ r + f₂ r)) z = deriv (deriv f₁) z + deriv (deriv f₂) z := by
  obtain ⟨U₁, hU₁, hd1⟩ := hf₁.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U₂, hU₂, hd2⟩ := hf₂.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hzV⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  have hd1_V : ContDiffOn ℝ 2 f₁ V := hd1.mono (hVU.trans inter_subset_left)
  have hd2_V : ContDiffOn ℝ 2 f₂ V := hd2.mono (hVU.trans inter_subset_right)
  have hev : ∀ᶠ r in 𝓝 z, deriv (fun w ↦ f₁ w + f₂ w) r = deriv f₁ r + deriv f₂ r := by
    filter_upwards [hV_open.mem_nhds hzV] with r hr
    exact deriv_add
      ((hd1_V.differentiableOn two_ne_zero r hr).differentiableAt (hV_open.mem_nhds hr))
      ((hd2_V.differentiableOn two_ne_zero r hr).differentiableAt (hV_open.mem_nhds hr))
  have hd1' : DifferentiableAt ℝ (deriv f₁) z :=
    ((hd1_V.deriv_of_isOpen hV_open (by norm_num)).differentiableOn one_ne_zero z hzV)
      |>.differentiableAt (hV_open.mem_nhds hzV)
  have hd2' : DifferentiableAt ℝ (deriv f₂) z :=
    ((hd2_V.deriv_of_isOpen hV_open (by norm_num)).differentiableOn one_ne_zero z hzV)
      |>.differentiableAt (hV_open.mem_nhds hzV)
  exact ((hd1'.hasDerivAt.add hd2'.hasDerivAt).congr_of_eventuallyEq hev).deriv

private theorem differentiableWithinAt_Ici_zero {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ)) (x : ℝ) :
    DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Ici 0) 0 := by
  have hemb : HasDerivWithinAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : ℝ)) (Ici 0) 0 :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  have hmaps : MapsTo (fun τ : ℝ ↦ (τ, x)) (Ici 0) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hτ ↦ ⟨hτ, trivial⟩
  have hfu : DifferentiableWithinAt ℝ (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ) (0, x) :=
    hu.differentiableOn two_ne_zero (0, x) ⟨le_rfl, trivial⟩
  exact ((hfu.hasFDerivWithinAt.comp_hasDerivWithinAt 0 hemb hmaps).congr
    (fun _ _ ↦ rfl) rfl).differentiableWithinAt

/-- Linearity of `IsClassicalTricomiSolution` under scalar multiplication. -/
theorem IsClassicalTricomiSolution.const_mul {h u : ℝ → ℝ → ℝ}
    (hu : IsClassicalTricomiSolution h u) (c : ℝ) :
    IsClassicalTricomiSolution (fun t x ↦ c * h t x) (fun t x ↦ c * u t x) := by
  rw [isClassicalTricomiSolution_def] at hu ⊢
  refine ⟨hu.1.const_smul c, fun x ↦ by simp [hu.2.1 x], fun x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [derivWithin_const_mul c (differentiableWithinAt_Ici_zero hu.1 x), hu.2.2.1 x, mul_zero]
  · have hS_nhds : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
      Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
        fun p hp ↦ ⟨hp.1.le, trivial⟩
    have hc : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) :=
      (hu.1 (t, x) ⟨ht.le, trivial⟩).contDiffAt hS_nhds
    have hc_t : ContDiffAt ℝ 2 (fun τ ↦ u τ x) t :=
      hc.comp t (contDiffAt_id.prodMk contDiffAt_const)
    have hc_x : ContDiffAt ℝ 2 (fun y ↦ u t y) x :=
      hc.comp x (contDiffAt_const.prodMk contDiffAt_id)
    rw [deriv_deriv_const_mul_of_contDiffAt hc_t c, deriv_deriv_const_mul_of_contDiffAt hc_x c,
      hu.2.2.2 t ht x]
    ring

/-- Linearity of `IsClassicalTricomiSolution` under binary addition. -/
theorem IsClassicalTricomiSolution.add {h₁ u₁ h₂ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalTricomiSolution h₁ u₁) (hu₂ : IsClassicalTricomiSolution h₂ u₂) :
    IsClassicalTricomiSolution (fun t x ↦ h₁ t x + h₂ t x) (fun t x ↦ u₁ t x + u₂ t x) := by
  rw [isClassicalTricomiSolution_def] at hu₁ hu₂ ⊢
  refine ⟨hu₁.1.add hu₂.1, fun x ↦ by simp [hu₁.2.1 x, hu₂.2.1 x], fun x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hadd := derivWithin_add (differentiableWithinAt_Ici_zero hu₁.1 x)
      (differentiableWithinAt_Ici_zero hu₂.1 x)
    change derivWithin (fun τ ↦ u₁ τ x + u₂ τ x) (Ici 0) 0 =
      derivWithin (fun τ ↦ u₁ τ x) (Ici 0) 0 + derivWithin (fun τ ↦ u₂ τ x) (Ici 0) 0 at hadd
    rw [hadd, hu₁.2.2.1 x, hu₂.2.2.1 x, add_zero]
  · have hS_nhds : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
      Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
        fun p hp ↦ ⟨hp.1.le, trivial⟩
    have hc1_t : ContDiffAt ℝ 2 (fun τ ↦ u₁ τ x) t :=
      ((hu₁.1 (t, x) ⟨ht.le, trivial⟩).contDiffAt hS_nhds).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have hc2_t : ContDiffAt ℝ 2 (fun τ ↦ u₂ τ x) t :=
      ((hu₂.1 (t, x) ⟨ht.le, trivial⟩).contDiffAt hS_nhds).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have hc1_x : ContDiffAt ℝ 2 (fun y ↦ u₁ t y) x :=
      ((hu₁.1 (t, x) ⟨ht.le, trivial⟩).contDiffAt hS_nhds).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    have hc2_x : ContDiffAt ℝ 2 (fun y ↦ u₂ t y) x :=
      ((hu₂.1 (t, x) ⟨ht.le, trivial⟩).contDiffAt hS_nhds).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    rw [deriv_deriv_add_of_contDiffAt hc1_t hc2_t, deriv_deriv_add_of_contDiffAt hc1_x hc2_x,
      hu₁.2.2.2 t ht x, hu₂.2.2.2 t ht x]
    ring

/-- Zero is a classical Tricomi solution for zero forcing. -/
theorem isClassicalTricomiSolution_zero :
    IsClassicalTricomiSolution (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [isClassicalTricomiSolution_def]
  exact ⟨contDiffOn_const, fun _ ↦ rfl, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- **Finite-Rank Classical Existence (`U_N`)**: for any finite index set `I : Finset (ι × ℕ)`,
continuous temporal functions `ψ : ι → ℝ → ℝ`, and real weights `z : ι × ℕ → ℝ`, the finite mode
superposition `∑ p ∈ I, z p * tricomiModeCoeff (ψ p.1) p.2 t x` is a classical `C^2` solution of
the deterministic Tricomi Cauchy problem with forcing
`W_I(t, x) = ∑ p ∈ I, z p * ψ p.1 t * φ_{p.2}(x)`. -/
theorem isClassicalTricomiSolution_sum_tricomiModeCoeff {ι : Type*} (I : Finset (ι × ℕ))
    {ψ : ι → ℝ → ℝ} (hψ : ∀ m, Continuous (ψ m)) (z : ι × ℕ → ℝ) :
    IsClassicalTricomiSolution
      (fun t x ↦ ∑ p ∈ I, z p * (ψ p.1 t * TauCeti.hermiteFunction p.2 x))
      (fun t x ↦ ∑ p ∈ I, z p * tricomiModeCoeff (ψ p.1) p.2 t x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isClassicalTricomiSolution_zero
  | @insert p s hp ih =>
    simpa only [Finset.sum_insert hp] using
      ((isClassicalTricomiSolution_tricomiModeCoeff (hψ p.1) p.2).const_mul (z p)).add ih

/-- **Finite-Rank Classical Uniqueness (`U_N`)**: any classical `C^2` solution `u` of the
deterministic Tricomi Cauchy problem with finite-rank forcing
`W_I(t, x) = ∑ p ∈ I, z p * ψ p.1 t * φ_{p.2}(x)` coincides identically on `[0, ∞) × ℝ` with
`∑ p ∈ I, z p * tricomiModeCoeff (ψ p.1) p.2 t x`. -/
theorem eq_sum_tricomiModeCoeff_of_isClassicalTricomiSolution {ι : Type*} (I : Finset (ι × ℕ))
    {ψ : ι → ℝ → ℝ} (hψ : ∀ m, Continuous (ψ m)) (z : ι × ℕ → ℝ) {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalTricomiSolution
      (fun t x ↦ ∑ p ∈ I, z p * (ψ p.1 t * TauCeti.hermiteFunction p.2 x)) u)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    u t x = ∑ p ∈ I, z p * tricomiModeCoeff (ψ p.1) p.2 t x :=
  eq_of_isClassicalTricomiSolution hu (isClassicalTricomiSolution_sum_tricomiModeCoeff I hψ z) ht x

/-- Smooth orthonormal Laguerre temporal basis `ψ_m(t) = e^{-t / 2} * Q_m(t)` on `[0, ∞)`, where
`Q_m = orthonormalLaguerrePoly 1 1 m`. -/
def laguerreTemporalFun (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(t / 2)) * (Polynomial.orthonormalLaguerrePoly 1 1 m).eval t

/-- Definitional unfolding of `laguerreTemporalFun`. -/
theorem laguerreTemporalFun_def (m : ℕ) (t : ℝ) :
    laguerreTemporalFun m t =
      Real.exp (-(t / 2)) * (Polynomial.orthonormalLaguerrePoly 1 1 m).eval t :=
  (rfl)

/-- Every `laguerreTemporalFun m` is `C^∞` on `ℝ`. -/
theorem contDiff_laguerreTemporalFun (m : ℕ) : ContDiff ℝ ∞ (laguerreTemporalFun m) := by
  have heq : laguerreTemporalFun m =
      fun t ↦ Real.exp (-(t / 2)) *
        Polynomial.aeval t (Polynomial.orthonormalLaguerrePoly 1 1 m) :=
    funext fun t ↦ by simp [laguerreTemporalFun_def]
  rw [heq]
  exact (Real.contDiff_exp.comp ((contDiff_id.div_const 2).neg)).mul
    (Polynomial.contDiff_aeval (Polynomial.orthonormalLaguerrePoly 1 1 m) ∞)

/-- Continuity of `laguerreTemporalFun m`. -/
@[fun_prop]
theorem continuous_laguerreTemporalFun (m : ℕ) : Continuous (laguerreTemporalFun m) :=
  (contDiff_laguerreTemporalFun m).continuous

/-- Orthonormality of `laguerreTemporalFun` in `L^2([0, ∞))`:
`∫ t in Ioi 0, laguerreTemporalFun k t * laguerreTemporalFun m t = if k = m then 1 else 0`. -/
theorem integral_laguerreTemporalFun_mul (k m : ℕ) :
    ∫ t in Ioi (0 : ℝ), laguerreTemporalFun k t * laguerreTemporalFun m t =
      if k = m then 1 else 0 := by
  have horth := Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure
    (r := 1) (rate := 1) zero_lt_one zero_lt_one k m
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one] at horth
  rw [← horth]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [laguerreTemporalFun]
  have hexp : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-(1 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrpow : (1 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * t ^ ((1 : ℝ) - 1) = 1 := by
    rw [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  rw [smul_eq_mul, hrpow, one_mul, ← hexp]; ring

/-! ### 5. Disproof of PDE satisfaction for the literal `(2π)^(-1)` prefactor -/

/-- Unscaled `(2π)^(-1)` mode formula differing from `tricomiModeCoeff` by `(2π)^(-1/2)`. -/
def tricomiModeCoeffLiteral (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * tricomiModeCoeff ψ n t x

/-- Definitional unfolding of `tricomiModeCoeffLiteral` as the `(2π)^(-1)` real-part integral. -/
theorem tricomiModeCoeffLiteral_eq_re (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    tricomiModeCoeffLiteral ψ n t x =
      (((-Complex.I) ^ n / ((2 * Real.pi : ℝ) : ℂ)) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (((∫ s in (0 : ℝ)..t, tricomiPropagator t s (|ξ|) * ψ s) : ℝ) : ℂ) *
          (TauCeti.hermiteFunction n ξ : ℂ)).re := by
  rw [tricomiModeCoeffLiteral, tricomiModeCoeff_def, tricomiModeCoeffComplex_def,
    ← Complex.re_ofReal_mul]; congr 1
  set c : ℝ := Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  rw [show (2 * Real.pi : ℝ) = c * c by rw [← sq, hc_sq] ]; push_cast
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  field_simp [hc_ne]

/-- **Nonzero PDE Residual of `tricomiModeCoeffLiteral`**: for any continuous `ψ : ℝ → ℝ`, `n : ℕ`,
and `t > 0, x ∈ ℝ` where `ψ t ≠ 0` and `φ_n(x) ≠ 0`, `tricomiModeCoeffLiteral ψ n` fails to satisfy
`∂_{tt} u = t * ∂_{xx} u + ψ(t) * φ_n(x)`. -/
theorem tricomi_pde_residual_literal_prefactor_ne {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hψt : ψ t ≠ 0) (hφx : TauCeti.hermiteFunction n x ≠ 0) :
    deriv (deriv (fun τ ↦ tricomiModeCoeffLiteral ψ n τ x)) t -
        t * deriv (deriv (fun y ↦ tricomiModeCoeffLiteral ψ n t y)) x ≠
      ψ t * TauCeti.hermiteFunction n x := by
  have hpde := ((isClassicalTricomiSolution_def _ _).mp
    ((isClassicalTricomiSolution_tricomiModeCoeff hψ n).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹)).2.2.2 t ht x
  change deriv (deriv (fun τ ↦ tricomiModeCoeffLiteral ψ n τ x)) t =
    t * deriv (deriv (fun y ↦ tricomiModeCoeffLiteral ψ n t y)) x +
      (Real.sqrt (2 * Real.pi))⁻¹ * (ψ t * TauCeti.hermiteFunction n x) at hpde
  intro heq
  have hinv_eq : (Real.sqrt (2 * Real.pi))⁻¹ = 1 :=
    mul_right_cancel₀ (mul_ne_zero hψt hφx) (by linarith)
  have hsqrt_eq : Real.sqrt (2 * Real.pi) = 1 := inv_eq_one.mp hinv_eq
  have hgt : 1 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one]; linarith [Real.two_le_pi]
  linarith

/-- Concrete witness (`ψ = laguerreTemporalFun 0`, `n = 0`): `tricomiModeCoeffLiteral` fails
`IsClassicalTricomiSolution`. -/
theorem not_isClassicalTricomiSolution_tricomiModeCoeffLiteral_zero :
    ¬ IsClassicalTricomiSolution
      (fun t x ↦ laguerreTemporalFun 0 t * TauCeti.hermiteFunction 0 x)
      (tricomiModeCoeffLiteral (laguerreTemporalFun 0) 0) := by
  intro hsol
  have hpde := ((isClassicalTricomiSolution_def _ _).mp hsol).2.2.2 1 zero_lt_one 0
  have hψ1 : laguerreTemporalFun 0 1 ≠ 0 := by simp [laguerreTemporalFun_def, Real.exp_ne_zero]
  have hφ0 : TauCeti.hermiteFunction 0 0 ≠ 0 := by
    rw [TauCeti.hermiteFunction_zero]; exact div_ne_zero (Real.exp_ne_zero _) (by positivity)
  exact tricomi_pde_residual_literal_prefactor_ne (continuous_laguerreTemporalFun 0) 0
    zero_lt_one hψ1 hφ0 (by linarith)

end Papers.arxiv_2606_04950
