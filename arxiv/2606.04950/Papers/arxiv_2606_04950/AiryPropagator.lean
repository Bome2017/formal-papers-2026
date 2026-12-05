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

public import PaperLib.Analysis.SpecialFunctions.Airy
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Airy Fourier Propagator and Deterministic Tricomi Cauchy Problem

This module formalizes the Airy Fourier propagator, the frequency-space variation-of-parameters
representation, the unnormalized spatial Fourier transform on Hermite functions (together with the
exact $\sqrt{2\pi}$ normalization correction), and unconditional classical uniqueness on the
hyperbolic half-plane via the Tricomi characteristic cone energy under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_04950.tricomiPropagator`: the Tricomi Fourier propagator $C(t, s, \rho)$,
  together with its hypergeometric representation across $\rho \ge 0$, smoothness, diagonal
  Wronskian derivative, and homogeneous ODE.
- `Papers.arxiv_2606_04950.tricomiFreqSolution`: frequency-space Duhamel solution
  $\widehat{u}(t, \xi) = \int_0^t C(t, s, |\xi|)\, g(s)\, ds$, its derivatives, ODE, and 1D Cauchy
  uniqueness.
- `Papers.arxiv_2606_04950.spatialFourier`: the unnormalized spatial Fourier transform
  $\int_{\mathbb{R}} e^{-i\xi x} f(x)\, dx$, its Hermite eigenfunction law with factor
  $\sqrt{2\pi}(-i)^n$, and the disproof of the unscaled formula.
- `Papers.arxiv_2606_04950.IsClassicalTricomiSolution` and
  `Papers.arxiv_2606_04950.eq_of_isClassicalTricomiSolution`: classical solutions on
  $[0, \infty) \times \mathbb{R}$ and unconditional uniqueness without spatial decay assumptions.

## Source correspondence

- `Additive_Tricomi.tex`, Section 1 (`\eqref{tricomi det}`, `\eqref{tricomi det 2}`,
  `\eqref{eq:u-hat}`, `\eqref{eq:C}`, `\eqref{eq:solution}`, lines 186–257) and Section 2 (line
  352).

## Formalization Notes

- Under the paper's unnormalized Fourier transform
  $\widehat{f}(\xi) = \int_{\mathbb{R}} e^{-i\xi x} f(x)\, dx$ (line 194), the unit-$L^2$ Hermite
  functions satisfy $\widehat{\varphi}_n(\xi) = \sqrt{2\pi}(-i)^n \varphi_n(\xi)$ rather than the
  unscaled identity $\widehat{\varphi}_n(\xi) = (-i)^n \varphi_n(\xi)$ stated on line 352; the
  disproof is formalized in `not_spatialFourier_hermiteFunction_eq_unscaled` (see
  `Papers/arxiv_2606_04950/HermitePropagator.lean` for the $(2\pi)^{-1/2}$ mode prefactor).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology FourierTransform ContDiff Interval

namespace Papers.arxiv_2606_04950

/-! ### 1. Tricomi Fourier propagator and hypergeometric representation -/

/-- The Tricomi Fourier propagator $C(t, s, \rho)$ in frequency space: for $\rho > 0$ it is given
by the Airy cross-product
$-(\pi / \rho^{2/3}) [\mathrm{Bi}(-\rho^{2/3} t)\mathrm{Ai}(-\rho^{2/3} s) -
\mathrm{Ai}(-\rho^{2/3} t)\mathrm{Bi}(-\rho^{2/3} s)]$, extended continuously by $t - s$ for
$\rho \le 0$. -/
def tricomiPropagator (t s ρ : ℝ) : ℝ :=
  if 0 < ρ then
    -(Real.pi / ρ ^ (2 / 3 : ℝ)) *
      (Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) -
        Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s)))
  else
    t - s

/-- Definitional unfolding of `tricomiPropagator`. -/
theorem tricomiPropagator_def (t s ρ : ℝ) :
    tricomiPropagator t s ρ =
      if 0 < ρ then
        -(Real.pi / ρ ^ (2 / 3 : ℝ)) *
          (Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) -
            Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s)))
      else
        t - s :=
  (rfl)

/-- Airy formula for `tricomiPropagator t s ρ` when `0 < ρ`. -/
theorem tricomiPropagator_of_pos {ρ : ℝ} (hρ : 0 < ρ) (t s : ℝ) :
    tricomiPropagator t s ρ =
      -(Real.pi / ρ ^ (2 / 3 : ℝ)) *
        (Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) -
          Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s))) := by
  rw [tricomiPropagator_def, ite_eq_left_iff.mpr fun h ↦ absurd hρ h]

/-- Linear fallback `tricomiPropagator t s ρ = t - s` when `ρ ≤ 0`. -/
@[grind =]
theorem tricomiPropagator_of_nonpos {ρ : ℝ} (hρ : ρ ≤ 0) (t s : ℝ) :
    tricomiPropagator t s ρ = t - s := by
  rw [tricomiPropagator_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hρ)]

/-- At zero frequency `ρ = 0`, `tricomiPropagator t s 0 = t - s`. -/
@[simp, grind =]
theorem tricomiPropagator_zero_right (t s : ℝ) :
    tricomiPropagator t s 0 = t - s :=
  tricomiPropagator_of_nonpos le_rfl t s

/-- Diagonal vanishing `tricomiPropagator t t ρ = 0` for all `t, ρ : ℝ`. -/
@[simp, grind =]
theorem tricomiPropagator_diag (t ρ : ℝ) :
    tricomiPropagator t t ρ = 0 := by
  rw [tricomiPropagator_def]
  split_ifs <;> ring

/-- Antisymmetry of `tricomiPropagator` in the time arguments `(t, s)`. -/
theorem tricomiPropagator_swap (t s ρ : ℝ) :
    tricomiPropagator s t ρ = -tricomiPropagator t s ρ := by
  rw [tricomiPropagator_def, tricomiPropagator_def]
  split_ifs <;> ring

private def hgFunRe (b w : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(b : ℂ)} (w : ℂ)).re

private theorem contDiff_hgFunRe (b : ℝ) : ContDiff ℝ ∞ (hgFunRe b) := by
  have h1 : Differentiable ℂ (fun z : ℂ ↦ Complex.regularizedHGFun 0 {(b : ℂ)} z) :=
    fun z ↦ (Complex.analyticAt_regularizedHGFun_zero z).differentiableAt
  exact h1.contDiff.real_of_complex

private theorem hasDerivAt_hgFunRe (b w : ℝ) :
    HasDerivAt (hgFunRe b) (hgFunRe (b + 1) w) w := by
  change HasDerivAt (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℂ)).re)
    (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (w : ℂ)).re w
  rw [Complex.ofReal_add, Complex.ofReal_one]
  exact Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b w

private theorem hgFunRe_zero (b : ℝ) : hgFunRe b 0 = (Real.Gamma b)⁻¹ := by
  simpa [hgFunRe] using Complex.regularizedHGFun_zero_singleton_ofReal_zero_re b

private theorem three_cpow_ofReal_local (a : ℝ) :
    (3 : ℂ) ^ (a : ℂ) = (((3 : ℝ) ^ a : ℝ) : ℂ) := by
  simpa using (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3) a).symm

private theorem airyAi_real_hg (x : ℝ) :
    Real.airyAi x =
      (3 : ℝ) ^ (-2 / 3 : ℝ) * hgFunRe (2 / 3) (x ^ 3 / 9) -
        (3 : ℝ) ^ (-4 / 3 : ℝ) * x * hgFunRe (4 / 3) (x ^ 3 / 9) := by
  rw [Real.airyAi_def, TauCeti.airyAi_def]
  have hc1 : (3 : ℂ) ^ (-2 / 3 : ℂ) = (((3 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [show (-2 / 3 : ℂ) = ((-2 / 3 : ℝ) : ℂ) by push_cast; rfl, three_cpow_ofReal_local]
  have hc2 : (3 : ℂ) ^ (-4 / 3 : ℂ) * (x : ℂ) =
      (((3 : ℝ) ^ (-4 / 3 : ℝ) * x : ℝ) : ℂ) := by
    rw [show (-4 / 3 : ℂ) = ((-4 / 3 : ℝ) : ℂ) by push_cast; rfl,
      three_cpow_ofReal_local, Complex.ofReal_mul]
  have harg : (x : ℂ) ^ 3 / 9 = ((x ^ 3 / 9 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc1, hc2, harg, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rfl

private theorem airyBi_real_hg (x : ℝ) :
    Real.airyBi x =
      (3 : ℝ) ^ (-1 / 6 : ℝ) * hgFunRe (2 / 3) (x ^ 3 / 9) +
        (3 : ℝ) ^ (-5 / 6 : ℝ) * x * hgFunRe (4 / 3) (x ^ 3 / 9) := by
  rw [Real.airyBi_def, TauCeti.airyBi_def]
  have hc1 : (3 : ℂ) ^ (-1 / 6 : ℂ) = (((3 : ℝ) ^ (-1 / 6 : ℝ) : ℝ) : ℂ) := by
    rw [show (-1 / 6 : ℂ) = ((-1 / 6 : ℝ) : ℂ) by push_cast; rfl, three_cpow_ofReal_local]
  have hc2 : (3 : ℂ) ^ (-5 / 6 : ℂ) * (x : ℂ) =
      (((3 : ℝ) ^ (-5 / 6 : ℝ) * x : ℝ) : ℂ) := by
    rw [show (-5 / 6 : ℂ) = ((-5 / 6 : ℝ) : ℂ) by push_cast; rfl,
      three_cpow_ofReal_local, Complex.ofReal_mul]
  have harg : (x : ℂ) ^ 3 / 9 = ((x ^ 3 / 9 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc1, hc2, harg, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rfl

private theorem three_cross_coeff :
    (3 : ℝ) ^ (-1 / 6 : ℝ) * (3 : ℝ) ^ (-4 / 3 : ℝ) +
      (3 : ℝ) ^ (-5 / 6 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) =
      2 / (3 * Real.sqrt 3) := by
  have hp1 : (3 : ℝ) ^ (-1 / 6 : ℝ) * (3 : ℝ) ^ (-4 / 3 : ℝ) = (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; norm_num
  have hp2 : (3 : ℝ) ^ (-5 / 6 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) = (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; norm_num
  have hp3 : (3 : ℝ) ^ (-(3 / 2 : ℝ)) = (3 * Real.sqrt 3)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hp1, hp2, hp3]; ring

/-- Entire hypergeometric representation of `tricomiPropagator t s ρ` valid for all `ρ ≥ 0`, in
which the singular prefactor `ρ ^ (-2 / 3)` cancels completely and only `ρ ^ 2` appears. -/
theorem tricomiPropagator_eq_regularizedHGFun {ρ : ℝ} (hρ : 0 ≤ ρ) (t s : ℝ) :
    tricomiPropagator t s ρ =
      (2 * Real.pi / (3 * Real.sqrt 3)) *
        (t * (Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} ((-ρ ^ 2 * t ^ 3 / 9 : ℝ) : ℂ)).re *
            (Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} ((-ρ ^ 2 * s ^ 3 / 9 : ℝ) : ℂ)).re -
          s * (Complex.regularizedHGFun 0 {(2 / 3 : ℂ)} ((-ρ ^ 2 * t ^ 3 / 9 : ℝ) : ℂ)).re *
            (Complex.regularizedHGFun 0 {(4 / 3 : ℂ)} ((-ρ ^ 2 * s ^ 3 / 9 : ℝ) : ℂ)).re) := by
  have hb23 : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
  have hb43 : (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hb23, hb43]
  change tricomiPropagator t s ρ =
    (2 * Real.pi / (3 * Real.sqrt 3)) *
      (t * hgFunRe (4 / 3) (-ρ ^ 2 * t ^ 3 / 9) * hgFunRe (2 / 3) (-ρ ^ 2 * s ^ 3 / 9) -
        s * hgFunRe (2 / 3) (-ρ ^ 2 * t ^ 3 / 9) * hgFunRe (4 / 3) (-ρ ^ 2 * s ^ 3 / 9))
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · rw [tricomiPropagator_zero_right]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul,
      zero_div, hgFunRe_zero]
    have hG43 : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hGamma : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
      have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
        show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
      have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
      rw [href]; field_simp [hsq3]
    have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [hG43]
    calc
      t - s = (2 * Real.pi / (3 * Real.sqrt 3)) * (t - s) *
          (3 / (2 * Real.pi / Real.sqrt 3)) := by
        field_simp [Real.pi_ne_zero, hsq3]
      _ = (2 * Real.pi / (3 * Real.sqrt 3)) * (t - s) *
          (3 / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3))) := by rw [hGamma]
      _ = (2 * Real.pi / (3 * Real.sqrt 3)) *
          (t * ((1 / 3 : ℝ) * Real.Gamma (1 / 3))⁻¹ * (Real.Gamma (2 / 3))⁻¹ -
            s * (Real.Gamma (2 / 3))⁻¹ * ((1 / 3 : ℝ) * Real.Gamma (1 / 3))⁻¹) := by
        field_simp [hG1, hG2]
  · rw [tricomiPropagator_of_pos hρ_pos]
    set a := ρ ^ (2 / 3 : ℝ)
    have ha_ne : a ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    have ha3 : a ^ 3 = ρ ^ 2 := by
      dsimp [a]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hρ_pos.le,
        show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have harg (u : ℝ) : (-(a * u)) ^ 3 / 9 = -ρ ^ 2 * u ^ 3 / 9 := by
      calc (-(a * u)) ^ 3 / 9 = -(a ^ 3) * u ^ 3 / 9 := by ring
      _ = -ρ ^ 2 * u ^ 3 / 9 := by rw [ha3]
    rw [airyBi_real_hg (-(a * t)), airyAi_real_hg (-(a * s)),
      airyAi_real_hg (-(a * t)), airyBi_real_hg (-(a * s)), harg t, harg s]
    set F1t := hgFunRe (2 / 3) (-ρ ^ 2 * t ^ 3 / 9)
    set F2t := hgFunRe (4 / 3) (-ρ ^ 2 * t ^ 3 / 9)
    set F1s := hgFunRe (2 / 3) (-ρ ^ 2 * s ^ 3 / 9)
    set F2s := hgFunRe (4 / 3) (-ρ ^ 2 * s ^ 3 / 9)
    have hcross :
        ((3 : ℝ) ^ (-1 / 6 : ℝ) * F1t + (3 : ℝ) ^ (-5 / 6 : ℝ) * -(a * t) * F2t) *
            ((3 : ℝ) ^ (-2 / 3 : ℝ) * F1s - (3 : ℝ) ^ (-4 / 3 : ℝ) * -(a * s) * F2s) -
          ((3 : ℝ) ^ (-2 / 3 : ℝ) * F1t - (3 : ℝ) ^ (-4 / 3 : ℝ) * -(a * t) * F2t) *
            ((3 : ℝ) ^ (-1 / 6 : ℝ) * F1s + (3 : ℝ) ^ (-5 / 6 : ℝ) * -(a * s) * F2s) =
        a * (((3 : ℝ) ^ (-1 / 6 : ℝ) * (3 : ℝ) ^ (-4 / 3 : ℝ) +
            (3 : ℝ) ^ (-5 / 6 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ)) *
          (s * F1t * F2s - t * F2t * F1s)) := by ring
    rw [hcross, three_cross_coeff]
    field_simp [ha_ne]
    ring

private def tricomiPropagatorHG (t s ρ : ℝ) : ℝ :=
  (2 * Real.pi / (3 * Real.sqrt 3)) *
    (t * hgFunRe (4 / 3) (-ρ ^ 2 * t ^ 3 / 9) * hgFunRe (2 / 3) (-ρ ^ 2 * s ^ 3 / 9) -
      s * hgFunRe (2 / 3) (-ρ ^ 2 * t ^ 3 / 9) * hgFunRe (4 / 3) (-ρ ^ 2 * s ^ 3 / 9))

private theorem tricomiPropagator_eq_hg {ρ : ℝ} (hρ : 0 ≤ ρ) (t s : ℝ) :
    tricomiPropagator t s ρ = tricomiPropagatorHG t s ρ := by
  have h := tricomiPropagator_eq_regularizedHGFun hρ t s
  have hb23 : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
  have hb43 : (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hb23, hb43] at h
  exact h

private theorem tricomiPropagatorHG_even_right (t s ρ : ℝ) :
    tricomiPropagatorHG t s |ρ| = tricomiPropagatorHG t s ρ := by
  simp only [tricomiPropagatorHG, sq_abs]

private theorem contDiff_tricomiPropagatorHG :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ tricomiPropagatorHG p.1 p.2.1 p.2.2) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hρ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have harg_t : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ -p.2.2 ^ 2 * p.1 ^ 3 / 9) :=
    (((hρ.pow 2).neg.mul (ht.pow 3)).div_const 9)
  have harg_s : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ -p.2.2 ^ 2 * p.2.1 ^ 3 / 9) :=
    (((hρ.pow 2).neg.mul (hs.pow 3)).div_const 9)
  exact contDiff_const.mul
    (((ht.mul ((contDiff_hgFunRe (4 / 3)).comp harg_t)).mul
        ((contDiff_hgFunRe (2 / 3)).comp harg_s)).sub
      ((hs.mul ((contDiff_hgFunRe (2 / 3)).comp harg_t)).mul
        ((contDiff_hgFunRe (4 / 3)).comp harg_s)))

/-- Joint continuity of `(t, s, ξ) ↦ tricomiPropagator t s |ξ|` on all of `ℝ × ℝ × ℝ`, across the
apparent `|ξ| ^ (-2 / 3)` singularity at `ξ = 0`. -/
theorem continuous_tricomiPropagator_uncurry :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ tricomiPropagator p.1 p.2.1 |p.2.2|) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ tricomiPropagator p.1 p.2.1 |p.2.2|) =
      fun p : ℝ × ℝ × ℝ ↦ tricomiPropagatorHG p.1 p.2.1 p.2.2 := by
    ext p
    rw [tricomiPropagator_eq_hg (abs_nonneg p.2.2), tricomiPropagatorHG_even_right]
  rw [heq]
  exact contDiff_tricomiPropagatorHG.continuous

/-- Joint `C^∞` smoothness of `(t, s, ξ) ↦ tricomiPropagator t s |ξ|` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_tricomiPropagator_abs :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ tricomiPropagator p.1 p.2.1 |p.2.2|) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ tricomiPropagator p.1 p.2.1 |p.2.2|) =
      fun p : ℝ × ℝ × ℝ ↦ tricomiPropagatorHG p.1 p.2.1 p.2.2 := by
    ext p
    rw [tricomiPropagator_eq_hg (abs_nonneg p.2.2), tricomiPropagatorHG_even_right]
  rw [heq]
  exact contDiff_tricomiPropagatorHG

/-- Joint continuity of `(t, s, ρ) ↦ tricomiPropagator t s ρ` on `ℝ × ℝ × [0, ∞)`. -/
theorem continuousOn_tricomiPropagator :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ tricomiPropagator p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ici 0) := by
  refine contDiff_tricomiPropagatorHG.continuous.continuousOn.congr ?_
  rintro ⟨t, s, ρ⟩ ⟨_, _, hρ⟩
  exact tricomiPropagator_eq_hg hρ t s

/-- Right-hand continuity of `tricomiPropagator t s ρ` at `ρ = 0`:
`lim_{ρ → 0⁺} C(t, s, ρ) = t - s`. -/
theorem tendsto_tricomiPropagator_nhdsGT_zero (t s : ℝ) :
    Tendsto (tricomiPropagator t s) (𝓝[>] 0) (𝓝 (t - s)) := by
  have hcont : ContinuousOn (tricomiPropagator t s) (Ici 0) :=
    continuousOn_tricomiPropagator.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun ρ hρ ↦ ⟨trivial, trivial, hρ⟩
  have h0 : ContinuousWithinAt (tricomiPropagator t s) (Ici 0) 0 := hcont 0 (le_refl 0)
  have htend : Tendsto (tricomiPropagator t s) (𝓝[≥] 0) (𝓝 (tricomiPropagator t s 0)) := h0
  rw [tricomiPropagator_zero_right] at htend
  exact htend.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- For every frequency parameter `ρ : ℝ`, `(t, s) ↦ tricomiPropagator t s ρ` is `C^∞` on
`ℝ × ℝ`. -/
theorem contDiff_tricomiPropagator (ρ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ tricomiPropagator p.1 p.2 ρ) := by
  by_cases hρ : 0 < ρ
  · have heq : (fun p : ℝ × ℝ ↦ tricomiPropagator p.1 p.2 ρ) =
        fun p : ℝ × ℝ ↦
          -(Real.pi / ρ ^ (2 / 3 : ℝ)) *
            (Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * p.1)) * Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * p.2)) -
              Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * p.1)) * Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * p.2))) := by
      ext p; exact tricomiPropagator_of_pos hρ p.1 p.2
    rw [heq]
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -(ρ ^ (2 / 3 : ℝ) * p.1)) :=
      (contDiff_const.mul contDiff_fst).neg
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -(ρ ^ (2 / 3 : ℝ) * p.2)) :=
      (contDiff_const.mul contDiff_snd).neg
    exact contDiff_const.mul
      (((Real.contDiff_airyBi.comp h1).mul (Real.contDiff_airyAi.comp h2)).sub
        ((Real.contDiff_airyAi.comp h1).mul (Real.contDiff_airyBi.comp h2)))
  · push Not at hρ
    have heq : (fun p : ℝ × ℝ ↦ tricomiPropagator p.1 p.2 ρ) = fun p : ℝ × ℝ ↦ p.1 - p.2 := by
      ext p; exact tricomiPropagator_of_nonpos hρ p.1 p.2
    rw [heq]
    exact contDiff_fst.sub contDiff_snd

/-- First derivative of `t ↦ tricomiPropagator t s ρ` for `0 < ρ`. -/
theorem hasDerivAt_tricomiPropagator_left {ρ : ℝ} (hρ : 0 < ρ) (t s : ℝ) :
    HasDerivAt (fun τ ↦ tricomiPropagator τ s ρ)
      (Real.pi *
        (deriv Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) -
          deriv Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * t)) *
            Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s)))) t := by
  set a := ρ ^ (2 / 3 : ℝ)
  have ha_ne : a ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hlin : HasDerivAt (fun τ : ℝ ↦ -(a * τ)) (-a) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (-a) |>
      HasDerivAt.congr_of_eventuallyEq <| Eventually.of_forall fun τ ↦ by simp
  have hBi : HasDerivAt (fun τ : ℝ ↦ Real.airyBi (-(a * τ)))
      (deriv Real.airyBi (-(a * t)) * (-a)) t :=
    (Real.differentiable_airyBi _).hasDerivAt.comp t hlin
  have hAi : HasDerivAt (fun τ : ℝ ↦ Real.airyAi (-(a * τ)))
      (deriv Real.airyAi (-(a * t)) * (-a)) t :=
    (Real.differentiable_airyAi _).hasDerivAt.comp t hlin
  have hcomb := (((hBi.mul_const (Real.airyAi (-(a * s)))).sub
    (hAi.mul_const (Real.airyBi (-(a * s))))).const_mul (-(Real.pi / a)))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply]
    exact tricomiPropagator_of_pos hρ τ s
  · field_simp [ha_ne]; ring

/-- Pointwise formula for `deriv (fun τ ↦ tricomiPropagator τ s ρ) t` when `0 < ρ`. -/
theorem deriv_tricomiPropagator_left {ρ : ℝ} (hρ : 0 < ρ) (t s : ℝ) :
    deriv (fun τ ↦ tricomiPropagator τ s ρ) t =
      Real.pi *
        (deriv Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) -
          deriv Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * t)) * Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s))) :=
  (hasDerivAt_tricomiPropagator_left hρ t s).deriv

/-- First derivative of `t ↦ tricomiPropagator t s ρ` when `ρ ≤ 0`. -/
theorem hasDerivAt_tricomiPropagator_left_of_nonpos {ρ : ℝ} (hρ : ρ ≤ 0) (t s : ℝ) :
    HasDerivAt (fun τ ↦ tricomiPropagator τ s ρ) 1 t := by
  have heq : (fun τ ↦ tricomiPropagator τ s ρ) = fun τ ↦ τ - s :=
    funext fun τ ↦ tricomiPropagator_of_nonpos hρ τ s
  rw [heq]
  simpa using (hasDerivAt_id t).sub_const s

/-- Differentiability of `t ↦ tricomiPropagator t s ρ` for all `s, ρ : ℝ`. -/
theorem differentiable_tricomiPropagator_left (s ρ : ℝ) :
    Differentiable ℝ (fun τ ↦ tricomiPropagator τ s ρ) := by
  by_cases hρ : 0 < ρ
  · exact fun τ ↦ (hasDerivAt_tricomiPropagator_left hρ τ s).differentiableAt
  · push Not at hρ
    exact fun τ ↦ (hasDerivAt_tricomiPropagator_left_of_nonpos hρ τ s).differentiableAt

/-- On the diagonal `t = s`, `(∂_t C)(s, s, ρ) = 1` for every `s, ρ : ℝ` by the Airy Wronskian
identity `Ai * Bi' - Ai' * Bi = π⁻¹`. -/
@[simp]
theorem deriv_tricomiPropagator_diag (s ρ : ℝ) :
    deriv (fun t ↦ tricomiPropagator t s ρ) s = 1 := by
  by_cases hρ : 0 < ρ
  · rw [deriv_tricomiPropagator_left hρ s s]
    have hW := Real.wronskian_airyAi_airyBi (-(ρ ^ (2 / 3 : ℝ) * s))
    calc
      Real.pi * (deriv Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s)) *
            Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) -
          deriv Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) *
            Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s)))
        = Real.pi * (Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) *
              deriv Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s)) -
            deriv Real.airyAi (-(ρ ^ (2 / 3 : ℝ) * s)) *
              Real.airyBi (-(ρ ^ (2 / 3 : ℝ) * s))) := by ring
      _ = Real.pi * (Real.pi)⁻¹ := by rw [hW]
      _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  · push Not at hρ
    exact (hasDerivAt_tricomiPropagator_left_of_nonpos hρ s s).deriv

private theorem differentiable_deriv_airyAi_local : Differentiable ℝ (deriv Real.airyAi) := by
  simpa only [iteratedDeriv_one] using Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

private theorem differentiable_deriv_airyBi_local : Differentiable ℝ (deriv Real.airyBi) := by
  simpa only [iteratedDeriv_one] using Real.contDiff_airyBi.differentiable_iteratedDeriv 1 (by simp)

/-- Second-derivative homogeneous ODE `(∂_{tt} C)(t, s, ρ) = -(t * ρ ^ 2) * C(t, s, ρ)` for all
`ρ ≥ 0` and `t, s : ℝ`. -/
theorem hasDerivAt_deriv_tricomiPropagator_left {ρ : ℝ} (hρ : 0 ≤ ρ) (t s : ℝ) :
    HasDerivAt (deriv (fun τ ↦ tricomiPropagator τ s ρ))
      (-(t * ρ ^ 2) * tricomiPropagator t s ρ) t := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · have hd : deriv (fun τ ↦ tricomiPropagator τ s 0) = fun _ ↦ 1 :=
      funext fun τ ↦ (hasDerivAt_tricomiPropagator_left_of_nonpos le_rfl τ s).deriv
    rw [hd]
    simpa using hasDerivAt_const t (1 : ℝ)
  · set a := ρ ^ (2 / 3 : ℝ)
    have ha_ne : a ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    have ha3 : a ^ 3 = ρ ^ 2 := by
      dsimp [a]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hρ_pos.le,
        show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hd : deriv (fun τ ↦ tricomiPropagator τ s ρ) = fun τ ↦
        Real.pi * (deriv Real.airyBi (-(a * τ)) * Real.airyAi (-(a * s)) -
          deriv Real.airyAi (-(a * τ)) * Real.airyBi (-(a * s))) :=
      funext fun τ ↦ deriv_tricomiPropagator_left hρ_pos τ s
    have hlin : HasDerivAt (fun τ : ℝ ↦ -(a * τ)) (-a) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (-a) |>
        HasDerivAt.congr_of_eventuallyEq <| Eventually.of_forall fun τ ↦ by simp
    have hBi' : HasDerivAt (fun τ : ℝ ↦ deriv Real.airyBi (-(a * τ)))
        (deriv (deriv Real.airyBi) (-(a * t)) * (-a)) t :=
      (differentiable_deriv_airyBi_local _).hasDerivAt.comp t hlin
    have hAi' : HasDerivAt (fun τ : ℝ ↦ deriv Real.airyAi (-(a * τ)))
        (deriv (deriv Real.airyAi) (-(a * t)) * (-a)) t :=
      (differentiable_deriv_airyAi_local _).hasDerivAt.comp t hlin
    have hcomb := (((hBi'.mul_const (Real.airyAi (-(a * s)))).sub
      (hAi'.mul_const (Real.airyBi (-(a * s))))).const_mul Real.pi)
    rw [hd]
    refine hcomb.congr_deriv ?_
    rw [Real.deriv_deriv_airyBi, Real.deriv_deriv_airyAi, tricomiPropagator_of_pos hρ_pos]
    change Real.pi * ((-(a * t) * Real.airyBi (-(a * t)) * -a) * Real.airyAi (-(a * s)) -
        (-(a * t) * Real.airyAi (-(a * t)) * -a) * Real.airyBi (-(a * s))) =
      -(t * ρ ^ 2) * (-(Real.pi / a) *
        (Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
          Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))))
    rw [← ha3]
    field_simp [ha_ne]

/-- Pointwise homogeneous ODE `deriv (deriv (fun τ ↦ tricomiPropagator τ s ρ)) t =
-(t * ρ ^ 2) * tricomiPropagator t s ρ` for `ρ ≥ 0`. -/
theorem deriv_deriv_tricomiPropagator_left {ρ : ℝ} (hρ : 0 ≤ ρ) (t s : ℝ) :
    deriv (deriv (fun τ ↦ tricomiPropagator τ s ρ)) t =
      -(t * ρ ^ 2) * tricomiPropagator t s ρ :=
  (hasDerivAt_deriv_tricomiPropagator_left hρ t s).deriv

/-- Joint `C^∞` smoothness of `(t, s, ξ) ↦ deriv (fun τ ↦ tricomiPropagator τ s |ξ|) t`. -/
theorem contDiff_deriv_tricomiPropagator_abs :
    ContDiff ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ tricomiPropagator τ p.2.1 |p.2.2|) p.1) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ tricomiPropagator q.1 q.2.1 |q.2.2|
  have hF : ContDiff ℝ ∞ F := contDiff_tricomiPropagator_abs
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ tricomiPropagator τ p.2.1 |p.2.2|) p.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ F p (1, 0, 0) := by
    ext p
    have hd : DifferentiableAt ℝ F p := hF.differentiable (by simp) p
    have hemb : HasDerivAt (fun τ : ℝ ↦ (τ, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (p.2.1, p.2.2))
    exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hemb).deriv
  rw [heq]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-! ### 2. Variation of parameters in frequency space -/

/-- Frequency-space Duhamel solution `û(t, ξ) = ∫ s in 0..t, C(t, s, |ξ|) * g(s)` of the
Fourier-transformed Tricomi ODE `∂_{tt} û(t, ξ) = -t * ξ^2 * û(t, ξ) + g(t)` with zero Cauchy data
at `t = 0`. -/
def tricomiFreqSolution (g : ℝ → ℂ) (ξ t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ| : ℂ) * g s

/-- Definitional unfolding of `tricomiFreqSolution`. -/
theorem tricomiFreqSolution_def (g : ℝ → ℂ) (ξ t : ℝ) :
    tricomiFreqSolution g ξ t =
      ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ| : ℂ) * g s :=
  (rfl)

/-- Initial displacement `tricomiFreqSolution g ξ 0 = 0`. -/
@[simp, grind =]
theorem tricomiFreqSolution_zero (g : ℝ → ℂ) (ξ : ℝ) :
    tricomiFreqSolution g ξ 0 = 0 := by
  simp [tricomiFreqSolution_def]

private theorem hasDerivAt_duhamel_interval {K : ℝ → ℝ → ℂ} {K' : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hK : Continuous (Function.uncurry K))
    (hK' : Continuous (Function.uncurry K'))
    (hderiv : ∀ t s : ℝ, HasDerivAt (fun τ ↦ K τ s) (K' t s) t)
    (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, K τ s * g s)
      (K t t * g t + ∫ s in (0 : ℝ)..t, K' t s * g s) t := by
  have hcont_Kg : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2 * g p.2) :=
    hK.mul (hg.comp continuous_snd)
  have hcont_K'g : Continuous (fun p : ℝ × ℝ ↦ K' p.1 p.2 * g p.2) :=
    hK'.mul (hg.comp continuous_snd)
  set a : ℝ := min 0 (t - 1)
  set b : ℝ := max 0 (t + 1)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b) |>.prod
    (isCompact_Icc (a := a) (b := b))).bddAbove_image hcont_K'g.norm.continuousOn
  set C : ℝ := max M 0
  have hbound : ∀ u ∈ Icc a b, ∀ s ∈ Icc a b, ‖K' u s * g s‖ ≤ C := by
    intro u hu s hs
    exact (hM ⟨(u, s), ⟨hu, hs⟩, rfl⟩).trans (le_max_left _ _)
  have ht_Icc : t ∈ Icc a b := ⟨(min_le_right _ _).trans (by linarith),
    (by linarith : t ≤ t + 1).trans (le_max_right _ _)⟩
  have huIoc_sub : Ι (0 : ℝ) t ⊆ Icc a b :=
    uIoc_subset_uIcc.trans (Icc_subset_Icc (min_le_iff.mpr ?_) (le_max_iff.mpr ?_))
  swap
  · rcases le_total 0 t with h0t | ht0
    · rw [min_eq_left h0t]; left; exact le_rfl
    · rw [min_eq_right ht0]; right; linarith
  swap
  · rcases le_total 0 t with h0t | ht0
    · rw [max_eq_right h0t]; right; linarith
    · rw [max_eq_left ht0]; left; exact le_rfl
  have hball_mem : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t zero_lt_one
  have hball_sub : Metric.ball t 1 ⊆ Icc a b := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    exact ⟨(min_le_right _ _).trans (by linarith),
      (by linarith : τ ≤ t + 1).trans (le_max_right _ _)⟩
  have hpart1 : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..t, K τ s * g s)
      (∫ s in (0 : ℝ)..t, K' t s * g s) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ C) hball_mem
      (Eventually.of_forall fun τ ↦
        (hcont_Kg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hcont_Kg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
      (hcont_K'g.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun s hs τ hτ ↦
        hbound τ (hball_sub hτ) s (huIoc_sub hs))
      intervalIntegrable_const
      (Eventually.of_forall fun s _ τ _ ↦ (hderiv τ s).mul_const (g s))).2
  have hpart2 : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, K t s * g s) (K t t * g t) t :=
    ((hcont_Kg.comp (continuous_const.prodMk continuous_id)).integral_hasStrictDerivAt
      0 t).hasDerivAt
  let R : ℝ → ℂ := fun τ ↦ ∫ s in t..τ, (K τ s - K t s) * g s
  have hR : HasDerivAt R 0 t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    have hC_nonneg : 0 ≤ C := le_max_right _ _
    have hδ : 0 < min 1 (ε / (C + 1)) := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hhε : |h| ≤ ε / (C + 1) := hh.le.trans (min_le_right _ _)
    have hth_ball : t + h ∈ Metric.ball t 1 := by
      rw [Metric.mem_ball, Real.dist_eq]; simpa using hh1
    have hth_Icc : t + h ∈ Icc a b := hball_sub hth_ball
    have hseg : uIcc t (t + h) ⊆ Icc a b :=
      Icc_subset_Icc (le_min ht_Icc.1 hth_Icc.1) (max_le ht_Icc.2 hth_Icc.2)
    have hR0 : R t = 0 := by simp [R]
    simp only [hR0, sub_zero, smul_zero]
    have hint_bound : ∀ s ∈ Ι t (t + h), ‖(K (t + h) s - K t s) * g s‖ ≤ C * |h| := by
      intro s hs
      have hs_Icc : s ∈ Icc a b := hseg (uIoc_subset_uIcc hs)
      have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (f := fun u ↦ K u s * g s)
        (fun u _ ↦ ((hderiv u s).mul_const (g s)).differentiableAt)
        (fun u hu ↦ by rw [((hderiv u s).mul_const (g s)).deriv]; exact hbound u hu s hs_Icc)
        ht_Icc hth_Icc
      simpa [sub_mul, Real.norm_eq_abs] using hmv
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
      (C := C * |h|) hint_bound
    calc
      ‖R (t + h)‖ ≤ C * |h| * |t + h - t| := hnorm_int
      _ = C * |h| * |h| := by ring_nf
      _ ≤ (C + 1) * (ε / (C + 1)) * |h| := by
        have hC1 : C ≤ C + 1 := by linarith
        gcongr
      _ = ε * ‖h‖ := by
        rw [Real.norm_eq_abs]
        field_simp [show C + 1 ≠ 0 by positivity]
  have hsum := ((hpart2.add hpart1).sub_const (∫ s in (0 : ℝ)..t, K t s * g s)).add hR
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
  dsimp only [Pi.add_apply, Pi.sub_apply, R]
  have hint_τ : ∀ u v : ℝ, IntervalIntegrable (fun s ↦ K τ s * g s) volume u v :=
    fun u v ↦ (hcont_Kg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
  have hint_t : ∀ u v : ℝ, IntervalIntegrable (fun s ↦ K t s * g s) volume u v :=
    fun u v ↦ (hcont_Kg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
  have hsplit_τ := (intervalIntegral.integral_add_adjacent_intervals (hint_τ 0 t) (hint_τ t τ)).symm
  have hsplit_t := (intervalIntegral.integral_add_adjacent_intervals (hint_t 0 t) (hint_t t τ)).symm
  have hsub : (∫ s in t..τ, (K τ s - K t s) * g s) =
      (∫ s in t..τ, K τ s * g s) - ∫ s in t..τ, K t s * g s := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (hint_τ t τ) (hint_t t τ)
  rw [hsub, hsplit_τ]
  linear_combination -hsplit_t

/-- First time derivative of `tricomiFreqSolution g ξ` via Leibniz's rule and diagonal vanishing
`C(t, t, |ξ|) = 0`. -/
theorem hasDerivAt_tricomiFreqSolution {g : ℝ → ℂ} (hg : Continuous g) (ξ t : ℝ) :
    HasDerivAt (tricomiFreqSolution g ξ)
      (∫ s in (0 : ℝ)..t, ((deriv (fun τ ↦ tricomiPropagator τ s |ξ|) t : ℝ) : ℂ) * g s) t := by
  have hK : Continuous (Function.uncurry fun τ s : ℝ ↦ (tricomiPropagator τ s |ξ| : ℂ)) :=
    Complex.continuous_ofReal.comp (contDiff_tricomiPropagator |ξ|).continuous
  have hK' : Continuous
      (Function.uncurry fun τ s : ℝ ↦
        ((deriv (fun u ↦ tricomiPropagator u s |ξ|) τ : ℝ) : ℂ)) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ tricomiPropagator τ p.2 |ξ|) p.1) :=
      contDiff_deriv_tricomiPropagator_abs.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := ξ))))
    exact Complex.continuous_ofReal.comp hc
  have hderiv : ∀ τ s : ℝ, HasDerivAt (fun u ↦ (tricomiPropagator u s |ξ| : ℂ))
      ((deriv (fun u ↦ tricomiPropagator u s |ξ|) τ : ℝ) : ℂ) τ :=
    fun τ s ↦ (differentiable_tricomiPropagator_left s |ξ| τ).hasDerivAt.ofReal_comp
  have hd := hasDerivAt_duhamel_interval hK hK' hderiv hg t
  rw [tricomiPropagator_diag, Complex.ofReal_zero, zero_mul, zero_add] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ (tricomiFreqSolution_def g ξ τ).symm)

/-- Pointwise formula for `deriv (tricomiFreqSolution g ξ) t`. -/
theorem deriv_tricomiFreqSolution {g : ℝ → ℂ} (hg : Continuous g) (ξ t : ℝ) :
    deriv (tricomiFreqSolution g ξ) t =
      ∫ s in (0 : ℝ)..t, ((deriv (fun τ ↦ tricomiPropagator τ s |ξ|) t : ℝ) : ℂ) * g s :=
  (hasDerivAt_tricomiFreqSolution hg ξ t).deriv

/-- Initial velocity `deriv (tricomiFreqSolution g ξ) 0 = 0`. -/
@[simp]
theorem deriv_tricomiFreqSolution_zero {g : ℝ → ℂ} (hg : Continuous g) (ξ : ℝ) :
    deriv (tricomiFreqSolution g ξ) 0 = 0 := by
  rw [deriv_tricomiFreqSolution hg]
  simp

/-- Second time derivative of `tricomiFreqSolution g ξ`: combining `(∂_t C)(t, t, |ξ|) = 1` with
the homogeneous ODE `∂_{tt} C = -t * ξ^2 * C` yields the non-homogeneous frequency ODE. -/
theorem hasDerivAt_deriv_tricomiFreqSolution {g : ℝ → ℂ} (hg : Continuous g) (ξ t : ℝ) :
    HasDerivAt (deriv (tricomiFreqSolution g ξ))
      (-((t * ξ ^ 2 : ℝ) : ℂ) * tricomiFreqSolution g ξ t + g t) t := by
  have hK : Continuous
      (Function.uncurry fun τ s : ℝ ↦
        ((deriv (fun u ↦ tricomiPropagator u s |ξ|) τ : ℝ) : ℂ)) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ tricomiPropagator τ p.2 |ξ|) p.1) :=
      contDiff_deriv_tricomiPropagator_abs.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := ξ))))
    exact Complex.continuous_ofReal.comp hc
  have hK' : Continuous
      (Function.uncurry fun τ s : ℝ ↦
        ((-(τ * |ξ| ^ 2) * tricomiPropagator τ s |ξ| : ℝ) : ℂ)) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ -(p.1 * |ξ| ^ 2) * tricomiPropagator p.1 p.2 |ξ|) :=
      ((continuous_fst.mul continuous_const).neg).mul (contDiff_tricomiPropagator |ξ|).continuous
    exact Complex.continuous_ofReal.comp hc
  have hderiv : ∀ τ s : ℝ,
      HasDerivAt (fun u ↦ ((deriv (fun v ↦ tricomiPropagator v s |ξ|) u : ℝ) : ℂ))
        ((-(τ * |ξ| ^ 2) * tricomiPropagator τ s |ξ| : ℝ) : ℂ) τ :=
    fun τ s ↦ (hasDerivAt_deriv_tricomiPropagator_left (abs_nonneg ξ) τ s).ofReal_comp
  have hd := (hasDerivAt_duhamel_interval hK hK' hderiv hg t).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (deriv_tricomiFreqSolution hg ξ τ))
  refine hd.congr_deriv ?_
  rw [deriv_tricomiPropagator_diag, Complex.ofReal_one, one_mul, sq_abs]
  have hpull : (∫ s in (0 : ℝ)..t, ((-(t * ξ ^ 2) * tricomiPropagator t s |ξ| : ℝ) : ℂ) * g s) =
      -((t * ξ ^ 2 : ℝ) : ℂ) * tricomiFreqSolution g ξ t := by
    rw [tricomiFreqSolution_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    push_cast; ring
  rw [hpull, add_comm]

/-- Pointwise frequency-space ODE
`deriv (deriv (tricomiFreqSolution g ξ)) t = -(t * ξ ^ 2) * tricomiFreqSolution g ξ t + g t`. -/
theorem deriv_deriv_tricomiFreqSolution {g : ℝ → ℂ} (hg : Continuous g) (ξ t : ℝ) :
    deriv (deriv (tricomiFreqSolution g ξ)) t =
      -((t * ξ ^ 2 : ℝ) : ℂ) * tricomiFreqSolution g ξ t + g t :=
  (hasDerivAt_deriv_tricomiFreqSolution hg ξ t).deriv

/-- Uniqueness for the 1D Fourier-transformed Tricomi Cauchy problem
`v''(t) = -(t * ξ ^ 2) * v(t) + g(t)` with `v(0) = 0` and `v'(0) = 0`: every twice-differentiable
solution on `ℝ` coincides with `tricomiFreqSolution g ξ`. -/
theorem eq_tricomiFreqSolution_of_ode {g v : ℝ → ℂ} {ξ : ℝ} (hg : Continuous g)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hv0 : v 0 = 0) (hdv0 : deriv v 0 = 0)
    (hode : ∀ t : ℝ, deriv (deriv v) t = -((t * ξ ^ 2 : ℝ) : ℂ) * v t + g t) (t : ℝ) :
    v t = tricomiFreqSolution g ξ t := by
  let u := tricomiFreqSolution g ξ
  have hu : Differentiable ℝ u := fun τ ↦ (hasDerivAt_tricomiFreqSolution hg ξ τ).differentiableAt
  have hu' : Differentiable ℝ (deriv u) :=
    fun τ ↦ (hasDerivAt_deriv_tricomiFreqSolution hg ξ τ).differentiableAt
  let w : ℝ → ℂ := fun s ↦ v s - u s
  have hw : Differentiable ℝ w := hv.sub hu
  have hdw_eq : deriv w = fun s ↦ deriv v s - deriv u s :=
    funext fun s ↦ ((hv s).hasDerivAt.sub (hu s).hasDerivAt).deriv
  have hw' : Differentiable ℝ (deriv w) := by
    rw [hdw_eq]; exact hv'.sub hu'
  have hw0 : w 0 = 0 := by simp [w, u, hv0]
  have hdw0 : deriv w 0 = 0 := by
    rw [hdw_eq]
    simp [u, hdv0, deriv_tricomiFreqSolution_zero hg]
  have hw_ode (s : ℝ) : deriv (deriv w) s = -((s * ξ ^ 2 : ℝ) : ℂ) * w s := by
    have hd2 : deriv (fun τ ↦ deriv v τ - deriv u τ) s =
        deriv (deriv v) s - deriv (deriv u) s :=
      ((hv' s).hasDerivAt.sub (hu' s).hasDerivAt).deriv
    rw [hdw_eq, hd2, hode s, deriv_deriv_tricomiFreqSolution hg ξ s]
    dsimp [w, u]; ring
  let φ : ℝ → ℝ := fun s ↦ tricomiPropagator s t |ξ|
  have hφ : Differentiable ℝ φ := differentiable_tricomiPropagator_left t |ξ|
  have hφ' : Differentiable ℝ (deriv φ) :=
    fun s ↦ (hasDerivAt_deriv_tricomiPropagator_left (abs_nonneg ξ) s t).differentiableAt
  let W : ℝ → ℂ := fun s ↦ deriv w s * (φ s : ℂ) - w s * ((deriv φ s : ℝ) : ℂ)
  have hW_deriv (s : ℝ) : HasDerivAt W 0 s := by
    refine (((hw' s).hasDerivAt.mul (hφ s).hasDerivAt.ofReal_comp).sub
      ((hw s).hasDerivAt.mul (hφ' s).hasDerivAt.ofReal_comp)).congr_deriv ?_
    rw [hw_ode s, deriv_deriv_tricomiPropagator_left (abs_nonneg ξ) s t, sq_abs]
    push_cast; ring
  have hW_const := is_const_of_deriv_eq_zero (fun s ↦ (hW_deriv s).differentiableAt)
    (fun s ↦ (hW_deriv s).deriv) t 0
  have hW0 : W 0 = 0 := by simp [W, hw0, hdw0]
  have hWt : W t = -w t := by
    dsimp [W, φ]
    rw [tricomiPropagator_diag, deriv_tricomiPropagator_diag]
    simp
  rw [hW0, hWt, neg_eq_zero] at hW_const
  exact sub_eq_zero.mp hW_const

/-! ### 3. Unnormalized spatial Fourier transform and Hermite eigenfunction law -/

/-- The unnormalized spatial Fourier transform `f̂(ξ) = ∫ x : ℝ, exp(-i * ξ * x) * f(x)`. -/
def spatialFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x

/-- Definitional unfolding of `spatialFourier`. -/
theorem spatialFourier_def (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourier f ξ =
      ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x :=
  (rfl)

/-- Bridge between `spatialFourier` and Mathlib's `2π`-normalized Fourier integral `𝓕`:
`spatialFourier f (2 * π * w) = 𝓕 f w`. -/
theorem spatialFourier_two_pi_mul (f : ℝ → ℂ) (w : ℝ) :
    spatialFourier f (2 * Real.pi * w) = 𝓕 f w := by
  rw [spatialFourier_def, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_eq_re_inner ℝ x w, RCLike.inner_apply, Complex.ofReal_mul]
  simp only [RCLike.conj_to_real, RCLike.re_to_real, smul_eq_mul]
  congr 1; congr 1; push_cast; ring

/-- Bridge `spatialFourier f ξ = 𝓕 f (ξ / (2 * π))` for every `ξ : ℝ`. -/
theorem spatialFourier_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourier f ξ = 𝓕 f (ξ / (2 * Real.pi)) := by
  rw [← spatialFourier_two_pi_mul]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Exact eigenvalue identity for the unit-$L^2$ Hermite functions `TauCeti.hermiteFunction n`
under the unnormalized spatial Fourier transform:
`spatialFourier φ_n ξ = √(2π) * (-i)^n * φ_n(ξ)` for all `n : ℕ` and `ξ : ℝ`. -/
theorem spatialFourier_hermiteFunction (n : ℕ) (ξ : ℝ) :
    spatialFourier (fun x ↦ (TauCeti.hermiteFunction n x : ℂ)) ξ =
      (Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I) ^ n * (TauCeti.hermiteFunction n ξ : ℂ) := by
  set c : ℝ := Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  set d : ℝ := Real.sqrt c
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hc_pos
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hf := congr_fun (TauCeti.fourier_twoPiHermiteFunction n) (ξ / c)
  rw [← spatialFourier_two_pi_mul, spatialFourier_def] at hf
  have harg (y : ℝ) : (c * y : ℝ) = Real.sqrt (2 * Real.pi) * y := rfl
  have hcov :
      (∫ y : ℝ, Complex.exp (-Complex.I * ((2 * Real.pi * (ξ / c) : ℝ) : ℂ) * (y : ℂ)) *
          (TauCeti.twoPiHermiteFunction n y : ℂ)) =
        (c⁻¹ : ℝ) • ∫ x : ℝ,
          Complex.exp (-Complex.I * ((2 * Real.pi * (ξ / c) : ℝ) : ℂ) * ((c⁻¹ * x : ℝ) : ℂ)) *
            (TauCeti.twoPiHermiteFunction n (c⁻¹ * x) : ℂ) := by
    have h := Measure.integral_comp_mul_left
      (fun x : ℝ ↦
        Complex.exp (-Complex.I * ((2 * Real.pi * (ξ / c) : ℝ) : ℂ) * ((c⁻¹ * x : ℝ) : ℂ)) *
          (TauCeti.twoPiHermiteFunction n (c⁻¹ * x) : ℂ)) c
    simp only [abs_of_pos (inv_pos.mpr hc_pos)] at h; rw [← h]
    exact integral_congr_ae
      (Eventually.of_forall fun y ↦ by dsimp only; rw [inv_mul_cancel_left₀ hc_ne])
  rw [hcov, Complex.real_smul] at hf
  have hint_eq :
      (∫ x : ℝ,
          Complex.exp (-Complex.I * ((2 * Real.pi * (ξ / c) : ℝ) : ℂ) * ((c⁻¹ * x : ℝ) : ℂ)) *
            (TauCeti.twoPiHermiteFunction n (c⁻¹ * x) : ℂ)) =
        (d : ℂ) * spatialFourier (fun x ↦ (TauCeti.hermiteFunction n x : ℂ)) ξ := by
    rw [spatialFourier_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [TauCeti.twoPiHermiteFunction_def, ← harg, mul_inv_cancel_left₀ hc_ne]
    have hreal : (2 * Real.pi * (ξ / c)) * (c⁻¹ * x) = ξ * x := by rw [← hc_sq]; field_simp [hc_ne]
    have hexp : -Complex.I * ((2 * Real.pi * (ξ / c) : ℝ) : ℂ) * ((c⁻¹ * x : ℝ) : ℂ) =
        -Complex.I * (ξ : ℂ) * (x : ℂ) := by
      calc -Complex.I * ((2 * Real.pi * (ξ / c) : ℝ) : ℂ) * ((c⁻¹ * x : ℝ) : ℂ)
        _ = -Complex.I * (((2 * Real.pi * (ξ / c)) * (c⁻¹ * x) : ℝ) : ℂ) := by push_cast; ring
        _ = -Complex.I * (ξ : ℂ) * (x : ℂ) := by rw [hreal]; push_cast; ring
    rw [hexp]; change _ = (d : ℂ) * _; push_cast; ring
  rw [hint_eq, TauCeti.twoPiHermiteFunction_def, ← harg, mul_div_cancel₀ _ hc_ne] at hf
  have hc_ne_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
  apply mul_left_cancel₀ hd_ne; apply mul_left_cancel₀ (inv_ne_zero hc_ne_c)
  calc
    (c : ℂ)⁻¹ * ((d : ℂ) * spatialFourier (fun x ↦ (TauCeti.hermiteFunction n x : ℂ)) ξ)
      = ((c⁻¹ : ℝ) : ℂ) * ((d : ℂ) *
          spatialFourier (fun x ↦ (TauCeti.hermiteFunction n x : ℂ)) ξ) := by simp
    _ = (-Complex.I) ^ n * ((d * TauCeti.hermiteFunction n ξ : ℝ) : ℂ) := hf
    _ = (c : ℂ)⁻¹ * ((d : ℂ) * ((c : ℂ) * (-Complex.I) ^ n *
          (TauCeti.hermiteFunction n ξ : ℂ))) := by push_cast; field_simp [hc_ne_c]

/-- Disproof of the unscaled Hermite Fourier formula: for every `n : ℕ`, `spatialFourier φ_n` is
not identically equal to `(-i)^n * φ_n`, because the unnormalized Fourier convention introduces the
strictly greater-than-one factor `√(2π)`. -/
theorem not_spatialFourier_hermiteFunction_eq_unscaled (n : ℕ) :
    ¬ ∀ ξ : ℝ, spatialFourier (fun x ↦ (TauCeti.hermiteFunction n x : ℂ)) ξ =
      (-Complex.I) ^ n * (TauCeti.hermiteFunction n ξ : ℂ) := by
  intro hall
  have hnorm : ∃ ξ : ℝ, TauCeti.hermiteFunction n ξ ≠ 0 := by
    by_contra! hzero
    have hint := TauCeti.integral_hermiteFunction_mul_hermiteFunction n n
    simp only [↓reduceIte, hzero, mul_zero, integral_zero] at hint
    exact zero_ne_one hint
  obtain ⟨ξ, hξ⟩ := hnorm
  have heq := hall ξ; rw [spatialFourier_hermiteFunction] at heq
  have hφ_ne : (TauCeti.hermiteFunction n ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hi_ne : (-Complex.I) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr Complex.I_ne_zero)
  have hscale : (Real.sqrt (2 * Real.pi) : ℂ) = 1 :=
    mul_right_cancel₀ hφ_ne (mul_right_cancel₀ hi_ne (by linear_combination heq))
  have hreal : Real.sqrt (2 * Real.pi) = 1 := by exact_mod_cast hscale
  have hgt : 1 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one]; linarith [Real.two_le_pi]
  linarith

/-! ### 4. Deterministic Tricomi Cauchy problem and unconditional `C^2` uniqueness -/

/-- A function `u : ℝ → ℝ → ℝ` is a classical solution of the non-homogeneous Tricomi Cauchy
problem `∂_{tt} u(t, x) = t * ∂_{xx} u(t, x) + h(t, x)` on `[0, ∞) × ℝ` with zero initial
displacement and velocity if `Function.uncurry u` is `C^2` on `[0, ∞) × ℝ`, `u(0, x) = 0`, the
right-hand time derivative `derivWithin (fun t ↦ u t x) (Set.Ici 0) 0` vanishes for all `x`, and
the PDE holds at every interior point `t > 0, x ∈ ℝ`. -/
def IsClassicalTricomiSolution (h u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ x : ℝ, u 0 x = 0) ∧
    (∀ x : ℝ, derivWithin (fun t ↦ u t x) (Set.Ici 0) 0 = 0) ∧
    ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (deriv (fun τ ↦ u τ x)) t = t * deriv (deriv (fun y ↦ u t y)) x + h t x

/-- Definitional unfolding of `IsClassicalTricomiSolution`. -/
theorem isClassicalTricomiSolution_def (h u : ℝ → ℝ → ℝ) :
    IsClassicalTricomiSolution h u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
        (∀ x : ℝ, u 0 x = 0) ∧
        (∀ x : ℝ, derivWithin (fun t ↦ u t x) (Set.Ici 0) 0 = 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          deriv (deriv (fun τ ↦ u τ x)) t = t * deriv (deriv (fun y ↦ u t y)) x + h t x :=
  Iff.rfl

/-- Equivalence characterization `isClassicalTricomiSolution_iff`. -/
theorem isClassicalTricomiSolution_iff (h u : ℝ → ℝ → ℝ) :
    IsClassicalTricomiSolution h u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
        (∀ x : ℝ, u 0 x = 0) ∧
        (∀ x : ℝ, derivWithin (fun t ↦ u t x) (Set.Ici 0) 0 = 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          deriv (deriv (fun τ ↦ u τ x)) t = t * deriv (deriv (fun y ↦ u t y)) x + h t x :=
  Iff.rfl

/-- For a globally `C^1` function on `ℝ × ℝ`, the right-hand time derivative on `[0, ∞)` at `0`
agrees with the two-sided derivative `deriv (fun t ↦ u t x) 0`. -/
theorem derivWithin_Ici_zero_eq_deriv_of_contDiff {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x : ℝ) :
    derivWithin (fun t ↦ u t x) (Set.Ici 0) 0 = deriv (fun t ↦ u t x) 0 := by
  have hemb : HasDerivAt (fun t : ℝ ↦ (t, x)) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  have hd : DifferentiableAt ℝ (Function.uncurry u ∘ fun t ↦ (t, x)) 0 :=
    ((hu.differentiable one_ne_zero (0, x)).hasFDerivAt.comp_hasDerivAt 0 hemb).differentiableAt
  exact hd.derivWithin (uniqueDiffOn_Ici 0 0 (le_refl 0))

private theorem hasDerivAt_leibniz_var_endpoints {K K' : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {a' b' t₀ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ univ))
    (hK' : ContinuousOn (Function.uncurry K') (Ioi 0 ×ˢ univ))
    (hderiv : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun τ ↦ K τ x) (K' t x) t)
    (ht₀ : 0 < t₀) (hab : a t₀ ≤ b t₀)
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a t..b t, K t x)
      ((∫ x in a t₀..b t₀, K' t₀ x) + b' * K t₀ (b t₀) - a' * K t₀ (a t₀)) t₀ := by
  set δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀
  set c : ℝ := t₀ - δ; set d : ℝ := t₀ + δ
  have hc_pos : 0 < c := by dsimp [c, δ]; linarith
  have ht₀_Icc : t₀ ∈ Icc c d := ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
  have hsub_rect : Icc c d ×ˢ Icc (a t₀ - 1) (b t₀ + 1) ⊆ Ioi 0 ×ˢ univ :=
    fun p hp ↦ ⟨lt_of_lt_of_le hc_pos hp.1.1, trivial⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := d) |>.prod
    (isCompact_Icc (a := a t₀ - 1) (b := b t₀ + 1))).bddAbove_image
    (hK'.mono hsub_rect).norm
  set C : ℝ := max M 0
  have hbound : ∀ u ∈ Icc c d, ∀ x ∈ Icc (a t₀ - 1) (b t₀ + 1), ‖K' u x‖ ≤ C :=
    fun u hu x hx ↦ (hM ⟨(u, x), ⟨hu, hx⟩, rfl⟩).trans (le_max_left _ _)
  have hball_mem : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
  have hball_sub : Metric.ball t₀ δ ⊆ Icc c d := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    exact ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
  have huIoc_sub : Ι (a t₀) (b t₀) ⊆ Icc (a t₀ - 1) (b t₀ + 1) := by
    rw [uIoc_of_le hab]; exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont_slice {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
      (τ : ℝ) (hτ : 0 < τ) : Continuous (G τ) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hG (τ, x) ⟨mem_Ioi.mpr hτ, trivial⟩).continuousAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨mem_Ioi.mpr hτ, trivial⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hpart1 : HasDerivAt (fun τ ↦ ∫ x in a t₀..b t₀, K τ x)
      (∫ x in a t₀..b t₀, K' t₀ x) t₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ C) hball_mem ?_ ((hcont_slice hK t₀ ht₀).intervalIntegrable _ _)
      (hcont_slice hK' t₀ ht₀).aestronglyMeasurable
      (Eventually.of_forall fun x hx τ hτ ↦ hbound τ (hball_sub hτ) x (huIoc_sub hx))
      intervalIntegrable_const
      (Eventually.of_forall fun x _ τ hτ ↦
        hderiv τ (lt_of_lt_of_le hc_pos (hball_sub hτ).1) x)).2
    filter_upwards [hball_mem] with τ hτ
    exact (hcont_slice hK τ (lt_of_lt_of_le hc_pos (hball_sub hτ).1)).aestronglyMeasurable
  have hpart_b : HasDerivAt (fun τ ↦ ∫ x in b t₀..b τ, K t₀ x) (K t₀ (b t₀) * b') t₀ :=
    (((hcont_slice hK t₀ ht₀).integral_hasStrictDerivAt (b t₀) (b t₀)).hasDerivAt).comp t₀ hb
  have hpart_a : HasDerivAt (fun τ ↦ ∫ x in a t₀..a τ, K t₀ x) (K t₀ (a t₀) * a') t₀ :=
    (((hcont_slice hK t₀ ht₀).integral_hasStrictDerivAt (a t₀) (a t₀)).hasDerivAt).comp t₀ ha
  have hrem_endpoint : ∀ (e : ℝ → ℝ) (e' : ℝ), HasDerivAt e e' t₀ → e t₀ ∈ Icc (a t₀) (b t₀) →
      HasDerivAt (fun τ ↦ ∫ x in e t₀..e τ, (K τ x - K t₀ x)) 0 t₀ := by
    intro e e' he he_mem
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have htend : Tendsto (fun h : ℝ ↦ e (t₀ + h)) (𝓝 0) (𝓝 (e t₀)) := by
      have hadd : Continuous (fun h : ℝ ↦ t₀ + h) := continuous_const.add continuous_id
      have h1 : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
        simpa only [add_zero] using hadd.tendsto (0 : ℝ)
      exact he.continuousAt.tendsto.comp h1
    have he_near : ∀ᶠ h in 𝓝 (0 : ℝ), |e (t₀ + h) - e t₀| < 1 :=
      (Metric.tendsto_nhds.mp htend 1 zero_lt_one).mono fun h hh ↦ by rwa [Real.dist_eq] at hh
    have he_lip : ∀ᶠ h in 𝓝 (0 : ℝ), |e (t₀ + h) - e t₀| ≤ (|e'| + 1) * |h| := by
      filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.mp he).bound zero_lt_one] with h hh
      simp only [smul_eq_mul, one_mul, Real.norm_eq_abs] at hh
      have htri := abs_add_le (e (t₀ + h) - e t₀ - h * e') (h * e')
      rw [sub_add_cancel, abs_mul] at htri; linarith
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    have hC_nn : 0 ≤ C := le_max_right _ _
    have hdenom : 0 < (C + 1) * (|e'| + 1) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (div_pos hε hdenom)), he_near, he_lip]
      with h hh hnear hlip
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hhδ : |h| < δ := hh.trans_le (min_le_left _ _)
    have hhε : |h| ≤ ε / ((C + 1) * (|e'| + 1)) := hh.le.trans (min_le_right _ _)
    have hth_Icc : t₀ + h ∈ Icc c d := hball_sub (by rw [Metric.mem_ball, Real.dist_eq]; simpa)
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    have hseg : uIcc (e t₀) (e (t₀ + h)) ⊆ Icc (a t₀ - 1) (b t₀ + 1) := by
      rw [abs_lt] at hnear; rintro x ⟨hx1, hx2⟩
      exact ⟨(le_min (by linarith [he_mem.1]) (by linarith [he_mem.1])).trans hx1,
        hx2.trans (max_le (by linarith [he_mem.2]) (by linarith [he_mem.2]))⟩
    have hint_bound : ∀ x ∈ Ι (e t₀) (e (t₀ + h)), ‖K (t₀ + h) x - K t₀ x‖ ≤ C * |h| := by
      intro x hx
      have hx_Icc : x ∈ Icc (a t₀ - 1) (b t₀ + 1) := hseg (uIoc_subset_uIcc hx)
      have hmv := (convex_Icc c d).norm_image_sub_le_of_norm_deriv_le (f := fun u ↦ K u x)
        (fun u (hu : u ∈ Icc c d) ↦ (hderiv u (lt_of_lt_of_le hc_pos hu.1) x).differentiableAt)
        (fun u (hu : u ∈ Icc c d) ↦ by
          rw [(hderiv u (lt_of_lt_of_le hc_pos hu.1) x).deriv]; exact hbound u hu x hx_Icc)
        ht₀_Icc hth_Icc
      simpa [Real.norm_eq_abs] using hmv
    calc
      ‖∫ x in e t₀..e (t₀ + h), (K (t₀ + h) x - K t₀ x)‖
        ≤ C * |h| * |e (t₀ + h) - e t₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
      _ ≤ (C + 1) * |h| * ((|e'| + 1) * |h|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)) hlip
          (abs_nonneg _) (by positivity)
      _ = ((C + 1) * (|e'| + 1) * |h|) * |h| := by ring
      _ ≤ ((C + 1) * (|e'| + 1) * (ε / ((C + 1) * (|e'| + 1)))) * |h| := by gcongr
      _ = ε * ‖h‖ := by rw [Real.norm_eq_abs]; field_simp [hdenom.ne']
  have hcomb := (((hpart1.add hpart_b).sub hpart_a).add (hrem_endpoint b b' hb ⟨hab, le_rfl⟩)).sub
    (hrem_endpoint a a' ha ⟨le_rfl, hab⟩)
  have hev_eq : (fun t ↦ ∫ x in a t..b t, K t x) =ᶠ[𝓝 t₀]
      (((((fun τ ↦ ∫ x in a t₀..b t₀, K τ x) + fun τ ↦ ∫ x in b t₀..b τ, K t₀ x) -
          fun τ ↦ ∫ x in a t₀..a τ, K t₀ x) +
        fun τ ↦ ∫ x in b t₀..b τ, (K τ x - K t₀ x)) -
        fun τ ↦ ∫ x in a t₀..a τ, (K τ x - K t₀ x)) := by
    filter_upwards [hball_mem] with τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le hc_pos (hball_sub hτ).1
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have hint_τ (u v : ℝ) : IntervalIntegrable (K τ) volume u v :=
      (hcont_slice hK τ hτ_pos).intervalIntegrable u v
    have hint_0 (u v : ℝ) : IntervalIntegrable (K t₀) volume u v :=
      (hcont_slice hK t₀ ht₀).intervalIntegrable u v
    rw [intervalIntegral.integral_sub (hint_τ (b t₀) (b τ)) (hint_0 (b t₀) (b τ)),
      intervalIntegral.integral_sub (hint_τ (a t₀) (a τ)) (hint_0 (a t₀) (a τ))]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_τ (a τ) (a t₀)) (hint_τ (a t₀) (b τ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_τ (a t₀) (b t₀)) (hint_τ (b t₀) (b τ))
    rw [intervalIntegral.integral_symm (a t₀) (a τ)] at h1
    linear_combination -h1 - h2
  exact (hcomb.congr_of_eventuallyEq hev_eq).congr_deriv (by ring)

/-- **Unconditional Classical Uniqueness for the Deterministic Tricomi Cauchy Problem**:
if `u₁` and `u₂` are classical `C^2` solutions of `∂_{tt} u = t * ∂_{xx} u + h` on `[0, ∞) × ℝ`
with `u(0, x) = 0` and `∂_t^+ u(0, x) = 0`, then `u₁ t x = u₂ t x` for all `t ≥ 0` and `x ∈ ℝ`,
with no spatial decay or integrability assumptions on `u₁, u₂, h`. -/
theorem eq_of_isClassicalTricomiSolution {h u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalTricomiSolution h u₁) (hu₂ : IsClassicalTricomiSolution h u₂)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : u₁ t x = u₂ t x := by
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
  let w : ℝ → ℝ → ℝ := fun τ y ↦ u₁ τ y - u₂ τ y
  let W : ℝ × ℝ → ℝ := Function.uncurry w
  have hw_cd : ContDiffOn ℝ 2 W S := hu₁.1.sub hu₂.1
  have hw0 : ∀ y : ℝ, w 0 y = 0 := fun y ↦ by simp [w, hu₁.2.1 y, hu₂.2.1 y]
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact sub_eq_zero.mp (hw0 x)
  have hemb_t (τ y : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)
  have hemb_x (τ y : ℝ) : HasDerivAt (fun z : ℝ ↦ (τ, z)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y τ).prodMk (hasDerivAt_id y)
  have hemb_t0 (y : ℝ) :
      HasDerivWithinAt (fun τ : ℝ ↦ (τ, y)) ((1 : ℝ), (0 : ℝ)) (Ici 0) (0 : ℝ) :=
    (hemb_t 0 y).hasDerivWithinAt
  have hmaps_t0 (y : ℝ) : MapsTo (fun τ : ℝ ↦ (τ, y)) (Ici 0) S := fun _ hτ ↦ ⟨hτ, trivial⟩
  have hdw0 (y : ℝ) : derivWithin (fun τ ↦ w τ y) (Ici 0) 0 = 0 := by
    have hd1 := (((hu₁.1.differentiableOn two_ne_zero (0, y) ⟨le_rfl, trivial⟩).hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt 0 (hemb_t0 y) (hmaps_t0 y)).differentiableWithinAt
    have hd2 := (((hu₂.1.differentiableOn two_ne_zero (0, y) ⟨le_rfl, trivial⟩).hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt 0 (hemb_t0 y) (hmaps_t0 y)).differentiableWithinAt
    have hsub := derivWithin_sub hd1 hd2
    change derivWithin (fun τ ↦ w τ y) (Ici 0) 0 =
      derivWithin (fun τ ↦ u₁ τ y) (Ici 0) 0 - derivWithin (fun τ ↦ u₂ τ y) (Ici 0) 0 at hsub
    rw [hsub, hu₁.2.2.1 y, hu₂.2.2.1 y, sub_self]
  have hopen_mem (τ : ℝ) (hτ : 0 < τ) (y : ℝ) : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (τ, y) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨mem_Ioi.mpr hτ, trivial⟩
  have hS_nhds (τ : ℝ) (hτ : 0 < τ) (y : ℝ) : S ∈ 𝓝 (τ, y) :=
    Filter.mem_of_superset (hopen_mem τ hτ y) fun p hp ↦ ⟨hp.1.le, trivial⟩
  have hw_cda (τ : ℝ) (hτ : 0 < τ) (y : ℝ) : ContDiffAt ℝ 2 W (τ, y) :=
    (hw_cd (τ, y) ⟨hτ.le, trivial⟩).contDiffAt (hS_nhds τ hτ y)
  have hderiv2_sub {f₁ f₂ : ℝ → ℝ} {z : ℝ}
      (hc1 : ContDiffAt ℝ 2 f₁ z) (hc2 : ContDiffAt ℝ 2 f₂ z) :
      deriv (deriv (fun r ↦ f₁ r - f₂ r)) z = deriv (deriv f₁) z - deriv (deriv f₂) z := by
    obtain ⟨U₁, hU₁, hd1⟩ := hc1.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨U₂, hU₂, hd2⟩ := hc2.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp (inter_mem hU₁ hU₂) with ⟨V, hVsub, hVopen, hzV⟩
    have hev : deriv (fun r ↦ f₁ r - f₂ r) =ᶠ[𝓝 z] fun r ↦ deriv f₁ r - deriv f₂ r := by
      filter_upwards [hVopen.mem_nhds hzV] with r hr
      have hc1r : ContDiffAt ℝ 2 f₁ r := (hd1 r (hVsub hr).1).contDiffAt
        (Filter.mem_of_superset (hVopen.mem_nhds hr) fun u hu ↦ (hVsub hu).1)
      have hc2r : ContDiffAt ℝ 2 f₂ r := (hd2 r (hVsub hr).2).contDiffAt
        (Filter.mem_of_superset (hVopen.mem_nhds hr) fun u hu ↦ (hVsub hu).2)
      exact ((hc1r.differentiableAt two_ne_zero).hasDerivAt.sub
        (hc2r.differentiableAt two_ne_zero).hasDerivAt).deriv
    have hd1' : DifferentiableAt ℝ (deriv f₁) z := by
      have hf1 : deriv f₁ = fun r ↦ fderiv ℝ f₁ r 1 := funext fun r ↦ rfl
      rw [hf1]
      exact (((hc1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ)))
    have hd2' : DifferentiableAt ℝ (deriv f₂) z := by
      have hf2 : deriv f₂ = fun r ↦ fderiv ℝ f₂ r 1 := funext fun r ↦ rfl
      rw [hf2]
      exact (((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ)))
    rw [hev.deriv_eq]; exact (hd1'.hasDerivAt.sub hd2'.hasDerivAt).deriv
  have hw_pde (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      deriv (deriv (fun s ↦ w s y)) τ = τ * deriv (deriv (fun z ↦ w τ z)) y := by
    have hu1_at : ContDiffAt ℝ 2 (Function.uncurry u₁) (τ, y) :=
      (hu₁.1 (τ, y) ⟨hτ.le, trivial⟩).contDiffAt (hS_nhds τ hτ y)
    have hu2_at : ContDiffAt ℝ 2 (Function.uncurry u₂) (τ, y) :=
      (hu₂.1 (τ, y) ⟨hτ.le, trivial⟩).contDiffAt (hS_nhds τ hτ y)
    have ht1 : ContDiffAt ℝ 2 (fun s ↦ u₁ s y) τ :=
      hu1_at.comp τ (contDiffAt_id.prodMk contDiffAt_const)
    have ht2 : ContDiffAt ℝ 2 (fun s ↦ u₂ s y) τ :=
      hu2_at.comp τ (contDiffAt_id.prodMk contDiffAt_const)
    have hx1 : ContDiffAt ℝ 2 (fun z ↦ u₁ τ z) y :=
      hu1_at.comp y (contDiffAt_const.prodMk contDiffAt_id)
    have hx2 : ContDiffAt ℝ 2 (fun z ↦ u₂ τ z) y :=
      hu2_at.comp y (contDiffAt_const.prodMk contDiffAt_id)
    change deriv (deriv (fun s ↦ u₁ s y - u₂ s y)) τ =
      τ * deriv (deriv (fun z ↦ u₁ τ z - u₂ τ z)) y
    rw [hderiv2_sub ht1 ht2, hderiv2_sub hx1 hx2, hu₁.2.2.2 τ hτ y, hu₂.2.2.2 τ hτ y]
    ring
  have hS_unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hW_diff1 : ContDiffOn ℝ 1 (fderivWithin ℝ W S) S :=
    hw_cd.fderivWithin hS_unique (m := 1) (by norm_num)
  have hW_diff2 : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ W S) S) S :=
    (hW_diff1.fderivWithin hS_unique (m := 0) le_rfl).continuousOn
  let wt_ext : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ W S p (1, 0)
  let wx_ext : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ W S p (0, 1)
  let wtt_ext : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (fderivWithin ℝ W S) S p (1, 0) (1, 0)
  let wxx_ext : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (fderivWithin ℝ W S) S p (0, 1) (0, 1)
  let wxt_ext : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (fderivWithin ℝ W S) S p (1, 0) (0, 1)
  have hwt_cont : ContinuousOn wt_ext S := (hW_diff1.clm_apply contDiffOn_const).continuousOn
  have hwx_cont : ContinuousOn wx_ext S := (hW_diff1.clm_apply contDiffOn_const).continuousOn
  have hwtt_cont : ContinuousOn wtt_ext S :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ)
        ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hW_diff2)
  have hwxx_cont : ContinuousOn wxx_ext S :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ)
        ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hW_diff2)
  have hwxt_cont : ContinuousOn wxt_ext S :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ)
        ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hW_diff2)
  have hfderiv_eq_open (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      fderivWithin ℝ W S (τ, y) = fderiv ℝ W (τ, y) :=
    fderivWithin_eq_fderiv (hS_unique (τ, y) ⟨hτ.le, trivial⟩)
      ((hw_cda τ hτ y).differentiableAt (by norm_num))
  have hfderiv2_eq_open (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      fderivWithin ℝ (fderivWithin ℝ W S) S (τ, y) = fderiv ℝ (fderiv ℝ W) (τ, y) := by
    have hev : fderivWithin ℝ W S =ᶠ[𝓝 (τ, y)] fderiv ℝ W := by
      filter_upwards [hopen_mem τ hτ y] with p hp using hfderiv_eq_open p.1 hp.1 p.2
    rw [fderivWithin_eq_fderiv (hS_unique (τ, y) ⟨hτ.le, trivial⟩)
      ((hW_diff1.differentiableOn one_ne_zero (τ, y) ⟨hτ.le, trivial⟩).differentiableAt
        (hS_nhds τ hτ y))]
    exact hev.fderiv_eq
  have hwt_eq_deriv (τ : ℝ) (hτ : 0 < τ) (y : ℝ) : wt_ext (τ, y) = deriv (fun s ↦ w s y) τ := by
    dsimp [wt_ext]; rw [hfderiv_eq_open τ hτ y]
    exact ((((hw_cda τ hτ y).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
      (hemb_t τ y)).deriv).symm
  have hwx_eq_deriv (τ : ℝ) (hτ : 0 < τ) (y : ℝ) : wx_ext (τ, y) = deriv (fun z ↦ w τ z) y := by
    dsimp [wx_ext]; rw [hfderiv_eq_open τ hτ y]
    exact ((((hw_cda τ hτ y).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
      (hemb_x τ y)).deriv).symm
  have hsecond_t (v : ℝ × ℝ) (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      HasDerivAt (fun s ↦ fderivWithin ℝ W S (s, y) v)
        (fderivWithin ℝ (fderivWithin ℝ W S) S (τ, y) (1, 0) v) τ := by
    have hd2 := ((hw_cda τ hτ y).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc := hd2.hasFDerivAt.comp_hasDerivAt τ (hemb_t τ y)
    have happ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt τ hc
    have hev : (fun s ↦ fderivWithin ℝ W S (s, y) v) =ᶠ[𝓝 τ]
        (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ W ∘ fun s ↦ (s, y)) := by
      filter_upwards [eventually_gt_nhds hτ] with s hs
      exact congrArg (· v) (hfderiv_eq_open s hs y)
    refine (happ.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hfderiv2_eq_open τ hτ y]; rfl
  have hsecond_x (v : ℝ × ℝ) (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      HasDerivAt (fun z ↦ fderivWithin ℝ W S (τ, z) v)
        (fderivWithin ℝ (fderivWithin ℝ W S) S (τ, y) (0, 1) v) y := by
    have hd2 := ((hw_cda τ hτ y).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc := hd2.hasFDerivAt.comp_hasDerivAt y (hemb_x τ y)
    have happ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt y hc
    have hev : (fun z ↦ fderivWithin ℝ W S (τ, z) v) =ᶠ[𝓝 y]
        (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ W ∘ fun z ↦ (τ, z)) :=
      Eventually.of_forall fun z ↦ congrArg (· v) (hfderiv_eq_open τ hτ z)
    refine (happ.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hfderiv2_eq_open τ hτ y]; rfl
  have hwtt_hasDerivAt (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      HasDerivAt (fun s ↦ wt_ext (s, y)) (wtt_ext (τ, y)) τ := hsecond_t (1, 0) τ hτ y
  have hwxt_hasDerivAt_t (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      HasDerivAt (fun s ↦ wx_ext (s, y)) (wxt_ext (τ, y)) τ := hsecond_t (0, 1) τ hτ y
  have hwxx_hasDerivAt (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      HasDerivAt (fun z ↦ wx_ext (τ, z)) (wxx_ext (τ, y)) y := hsecond_x (0, 1) τ hτ y
  have hwt_hasDerivAt_x (τ : ℝ) (hτ : 0 < τ) (y : ℝ) :
      HasDerivAt (fun z ↦ wt_ext (τ, z)) (wxt_ext (τ, y)) y := by
    refine (hsecond_x (1, 0) τ hτ y).congr_deriv ?_
    dsimp [wxt_ext]; rw [hfderiv2_eq_open τ hτ y]
    exact ((hw_cda τ hτ y).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hwtt_pde (τ : ℝ) (hτ : 0 < τ) (y : ℝ) : wtt_ext (τ, y) = τ * wxx_ext (τ, y) := by
    have hevt : deriv (fun s ↦ w s y) =ᶠ[𝓝 τ] fun s ↦ wt_ext (s, y) := by
      filter_upwards [eventually_gt_nhds hτ] with s hs using (hwt_eq_deriv s hs y).symm
    have h1 := ((hwtt_hasDerivAt τ hτ y).congr_of_eventuallyEq hevt).deriv
    have h2 := (hwxx_hasDerivAt τ hτ y).deriv
    rw [funext fun z ↦ hwx_eq_deriv τ hτ z] at h2
    rw [← h1, ← h2, hw_pde τ hτ y]
  have hwt_zero (y : ℝ) : wt_ext (0, y) = 0 := by
    have hc := ((hw_cd.differentiableOn (by simp) (0, y) ⟨le_rfl, trivial⟩).hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt 0 (hemb_t0 y) (hmaps_t0 y)
    have h1 := (hc.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm
    change wt_ext (0, y) = derivWithin (fun τ ↦ w τ y) (Ici 0) 0 at h1
    rw [h1, hdw0 y]
  have hwx_zero (y : ℝ) : wx_ext (0, y) = 0 := by
    have hmaps : MapsTo (fun z : ℝ ↦ ((0 : ℝ), z)) univ S := fun _ _ ↦ ⟨le_rfl, trivial⟩
    have hc := ((hw_cd.differentiableOn (by simp) (0, y) ⟨le_rfl, trivial⟩).hasFDerivWithinAt)
      |>.comp_hasDerivWithinAt y (hemb_x 0 y).hasDerivWithinAt hmaps
    have hconst : (W ∘ fun z : ℝ ↦ ((0 : ℝ), z)) = fun _ ↦ (0 : ℝ) := funext fun z ↦ hw0 z
    rw [hconst, hasDerivWithinAt_univ] at hc
    exact (hc.unique (hasDerivAt_const y (0 : ℝ)))
  set T : ℝ := t + 1
  let R : ℝ → ℝ := fun τ ↦ (2 / 3 : ℝ) * (T ^ (3 / 2 : ℝ) - τ ^ (3 / 2 : ℝ))
  let a : ℝ → ℝ := fun τ ↦ x - R τ
  let b : ℝ → ℝ := fun τ ↦ x + R τ
  have hR_pos (τ : ℝ) (hτ : τ ∈ Icc 0 t) : 0 < R τ := by
    have hlt : τ ^ (3 / 2 : ℝ) < T ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow hτ.1 (by linarith [hτ.2] : τ < T) (by norm_num)
    dsimp [R]; positivity
  have hab_lt (τ : ℝ) (hτ : τ ∈ Icc 0 t) : a τ < b τ := by dsimp [a, b]; linarith [hR_pos τ hτ]
  have ha_mono (τ : ℝ) (hτ : τ ∈ Icc 0 t) : a 0 ≤ a τ ∧ b τ ≤ b 0 := by
    have hnn : 0 ≤ τ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hτ.1 _
    have h0 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    dsimp [a, b, R]; rw [h0]; constructor <;> linarith
  have hR_deriv (τ : ℝ) (hτ : 0 < τ) : HasDerivAt R (-(τ ^ (1 / 2 : ℝ))) τ := by
    have hr : HasDerivAt (fun s : ℝ ↦ s ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) τ := by
      simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
        Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hτ.ne')
    exact (((hasDerivAt_const τ (T ^ (3 / 2 : ℝ))).sub hr).const_mul
      (2 / 3 : ℝ)).congr_deriv (by ring)
  have ha_deriv (τ : ℝ) (hτ : 0 < τ) : HasDerivAt a (τ ^ (1 / 2 : ℝ)) τ := by
    refine ((hasDerivAt_const τ x).sub (hR_deriv τ hτ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hb_deriv (τ : ℝ) (hτ : 0 < τ) : HasDerivAt b (-(τ ^ (1 / 2 : ℝ))) τ := by
    refine ((hasDerivAt_const τ x).add (hR_deriv τ hτ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  let K : ℝ → ℝ → ℝ := fun τ y ↦ (wt_ext (τ, y)) ^ 2 / τ + (wx_ext (τ, y)) ^ 2
  let K' : ℝ → ℝ → ℝ := fun τ y ↦
    (2 * wt_ext (τ, y) * wtt_ext (τ, y) * τ - (wt_ext (τ, y)) ^ 2) / τ ^ 2 +
      2 * wx_ext (τ, y) * wxt_ext (τ, y)
  let E : ℝ → ℝ := fun τ ↦ if 0 < τ then ∫ y in a τ..b τ, K τ y else 0
  have hE_cont0 : ContinuousWithinAt E (Icc 0 t) 0 := by
    have hrect_sub : Icc 0 t ×ˢ Icc (a 0) (b 0) ⊆ S := fun p hp ↦ ⟨hp.1.1, trivial⟩
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t) |>.prod
      (isCompact_Icc (a := a 0) (b := b 0))).bddAbove_image (hwtt_cont.mono hrect_sub).norm
    set C₂ : ℝ := max M₂ 0
    have hwt_lip : ∀ τ ∈ Ioo 0 t, ∀ y ∈ Icc (a 0) (b 0), |wt_ext (τ, y)| ≤ C₂ * τ := by
      intro τ hτ y hy
      have hcont_seg : ContinuousOn (fun s ↦ wt_ext (s, y)) (Icc 0 τ) :=
        hwt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs.1, trivial⟩
      have hderiv_seg : ∀ s ∈ Ico 0 τ, HasDerivWithinAt (fun r ↦ wt_ext (r, y))
          (if s = 0 then wtt_ext (0, y) else wtt_ext (s, y)) (Ici s) s := by
        intro s hs
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp only [↓reduceIte]
          have hd2 := (hW_diff1.differentiableOn one_ne_zero (0, y)
            ⟨le_rfl, trivial⟩).hasFDerivWithinAt
          have hc := hd2.comp_hasDerivWithinAt 0 (hemb_t0 y) (hmaps_t0 y)
          exact (ContinuousLinearMap.apply ℝ ℝ
            ((1 : ℝ), (0 : ℝ))).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt
            0 hc (mapsTo_univ _ _)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
          exact (hwtt_hasDerivAt s hs_pos y).hasDerivWithinAt
      have hbd_seg : ∀ s ∈ Ico 0 τ,
          ‖if s = 0 then wtt_ext (0, y) else wtt_ext (s, y)‖ ≤ C₂ := by
        intro s hs; split_ifs with hs0
        · subst hs0; exact (hM₂ ⟨(0, y), ⟨⟨le_rfl, ht_pos.le⟩, hy⟩, rfl⟩).trans (le_max_left _ _)
        · exact (hM₂ ⟨(s, y), ⟨⟨hs.1, hs.2.le.trans hτ.2.le⟩, hy⟩, rfl⟩).trans (le_max_left _ _)
      simpa [hwt_zero y, Real.norm_eq_abs] using
        norm_image_sub_le_of_norm_deriv_right_le_segment hcont_seg hderiv_seg hbd_seg
          τ ⟨hτ.1.le, le_rfl⟩
    have hwx_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hwx_cont.mono hrect_sub)
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hL : 0 < b 0 - a 0 := sub_pos.mpr (hab_lt 0 ⟨le_rfl, ht_pos.le⟩)
    rcases Metric.uniformContinuousOn_iff.mp hwx_uc (Real.sqrt (ε / (2 * (b 0 - a 0))))
      (Real.sqrt_pos.mpr (by positivity)) with ⟨δ₁, hδ₁, huc⟩
    have hC2_pos : 0 < C₂ ^ 2 + 1 := by positivity
    set δ₂ : ℝ := ε / (2 * (b 0 - a 0) * (C₂ ^ 2 + 1))
    have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
    refine ⟨min t (min δ₁ δ₂), lt_min ht_pos (lt_min hδ₁ hδ₂), fun τ hτ_mem hτ_dist ↦ ?_⟩
    have hE0 : E 0 = 0 := by simp [E]
    rw [hE0, Real.dist_eq, sub_zero]
    rcases hτ_mem.1.eq_or_lt with rfl | hτ_pos
    · simp [E, hε]
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_dist
    have hτ_lt_t : τ < t := hτ_dist.trans_le (min_le_left _ _)
    have hτ_lt_δ1 : τ < δ₁ := hτ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hτ_le_δ2 : τ ≤ δ₂ := hτ_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hEτ : E τ = ∫ y in a τ..b τ, K τ y := by simp [E, hτ_pos]
    have hab_τ : a τ ≤ b τ := (hab_lt τ ⟨hτ_pos.le, hτ_lt_t.le⟩).le
    have hK_nn : ∀ y : ℝ, 0 ≤ K τ y := fun y ↦
      add_nonneg (div_nonneg (sq_nonneg _) hτ_pos.le) (sq_nonneg _)
    rw [abs_of_nonneg (by rw [hEτ]; exact intervalIntegral.integral_nonneg hab_τ fun y _ ↦ hK_nn y),
      hEτ]
    have hpt_bd : ∀ y ∈ Ι (a τ) (b τ), ‖K τ y‖ ≤ ε / (b 0 - a 0) := by
      intro y hy; rw [uIoc_of_le hab_τ] at hy
      have hy0 : y ∈ Icc (a 0) (b 0) :=
        ⟨(ha_mono τ ⟨hτ_pos.le, hτ_lt_t.le⟩).1.trans hy.1.le,
          hy.2.trans (ha_mono τ ⟨hτ_pos.le, hτ_lt_t.le⟩).2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
      have h1 : (wt_ext (τ, y)) ^ 2 / τ ≤ ε / (2 * (b 0 - a 0)) := by
        have hwl := hwt_lip τ ⟨hτ_pos, hτ_lt_t⟩ y hy0
        have hC2_nn : 0 ≤ C₂ * τ := (abs_nonneg _).trans hwl
        have hsq : (wt_ext (τ, y)) ^ 2 ≤ (C₂ * τ) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hC2_nn])
        calc
          (wt_ext (τ, y)) ^ 2 / τ ≤ (C₂ * τ) ^ 2 / τ := div_le_div_of_nonneg_right hsq hτ_pos.le
          _ = C₂ ^ 2 * τ := by field_simp [hτ_pos.ne']
          _ ≤ (C₂ ^ 2 + 1) * δ₂ := mul_le_mul (by linarith) hτ_le_δ2 hτ_pos.le (by positivity)
          _ = ε / (2 * (b 0 - a 0)) := by dsimp [δ₂]; field_simp [hL.ne', hC2_pos.ne']
      have h2 : (wx_ext (τ, y)) ^ 2 ≤ ε / (2 * (b 0 - a 0)) := by
        have hdist : dist (τ, y) (0, y) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, max_eq_left (abs_nonneg τ),
            abs_of_pos hτ_pos]; exact hτ_lt_δ1
        have hw_uc := huc (τ, y) ⟨⟨hτ_pos.le, hτ_lt_t.le⟩, hy0⟩ (0, y)
          ⟨⟨le_rfl, ht_pos.le⟩, hy0⟩ hdist
        rw [Real.dist_eq, hwx_zero y, sub_zero] at hw_uc
        have hsq := sq_le_sq.mpr (hw_uc.le.trans (le_abs_self _))
        rwa [Real.sq_sqrt (by positivity)] at hsq
      calc
        K τ y ≤ ε / (2 * (b 0 - a 0)) + ε / (2 * (b 0 - a 0)) := add_le_add h1 h2
        _ = ε / (b 0 - a 0) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
    rw [Real.norm_eq_abs,
      abs_of_nonneg (intervalIntegral.integral_nonneg hab_τ fun y _ ↦ hK_nn y),
      abs_of_nonneg (sub_nonneg.mpr hab_τ)] at hnorm
    have hlen_lt : b τ - a τ < b 0 - a 0 := by
      have h0 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      have hpos : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτ_pos _
      dsimp [a, b, R]; rw [h0]; linarith
    calc
      ∫ y in a τ..b τ, K τ y ≤ (ε / (b 0 - a 0)) * (b τ - a τ) := hnorm
      _ < (ε / (b 0 - a 0)) * (b 0 - a 0) := mul_lt_mul_of_pos_left hlen_lt (div_pos hε hL)
      _ = ε := div_mul_cancel₀ ε hL.ne'
  have hsub_open : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ S := fun p hp ↦ ⟨hp.1.le, trivial⟩
  have hK_cont : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ univ) :=
    (((hwt_cont.mono hsub_open).pow 2).div continuousOn_fst fun p hp ↦ hp.1.ne').add
      ((hwx_cont.mono hsub_open).pow 2)
  have hK'_cont : ContinuousOn (Function.uncurry K') (Ioi 0 ×ˢ univ) :=
    ((((continuousOn_const.mul (hwt_cont.mono hsub_open)).mul (hwtt_cont.mono hsub_open)).mul
      continuousOn_fst).sub ((hwt_cont.mono hsub_open).pow 2)).div
      (continuousOn_fst.pow 2) (fun p hp ↦ pow_ne_zero 2 hp.1.ne') |>.add
      ((continuousOn_const.mul (hwx_cont.mono hsub_open)).mul (hwxt_cont.mono hsub_open))
  have hK_deriv (τ : ℝ) (hτ : 0 < τ) (y : ℝ) : HasDerivAt (fun s ↦ K s y) (K' τ y) τ := by
    refine ((((hwtt_hasDerivAt τ hτ y).pow 2).div (hasDerivAt_id τ) hτ.ne').add
      ((hwxt_hasDerivAt_t τ hτ y).pow 2)).congr_deriv ?_
    dsimp [K']; ring
  have hE_eq_open (τ : ℝ) (hτ : 0 < τ) : E =ᶠ[𝓝 τ] fun s ↦ ∫ y in a s..b s, K s y := by
    filter_upwards [eventually_gt_nhds hτ] with s hs
    exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hE_deriv_neg : ∀ τ ∈ Ioo 0 t, ∃ E' ≤ 0, HasDerivAt E E' τ := by
    intro τ hτ
    have hab_τ : a τ ≤ b τ := (hab_lt τ ⟨hτ.1.le, hτ.2.le⟩).le
    have hleib := (hasDerivAt_leibniz_var_endpoints hK_cont hK'_cont hK_deriv hτ.1 hab_τ
      (ha_deriv τ hτ.1) (hb_deriv τ hτ.1)).congr_of_eventuallyEq (hE_eq_open τ hτ.1)
    refine ⟨_, ?_, hleib⟩
    have hprod_deriv : ∀ y ∈ uIcc (a τ) (b τ),
        HasDerivAt (fun z ↦ 2 * wt_ext (τ, z) * wx_ext (τ, z))
          (2 * wxt_ext (τ, y) * wx_ext (τ, y) + 2 * wt_ext (τ, y) * wxx_ext (τ, y)) y := by
      intro y _
      refine ((((hwt_hasDerivAt_x τ hτ.1 y).const_mul 2).mul
        (hwxx_hasDerivAt τ hτ.1 y)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hc_slice {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G S) : Continuous (fun y ↦ G (τ, y)) :=
      hG.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hτ.1.le, trivial⟩
    have hint_prod : IntervalIntegrable
        (fun y ↦ 2 * wxt_ext (τ, y) * wx_ext (τ, y) + 2 * wt_ext (τ, y) * wxx_ext (τ, y))
        volume (a τ) (b τ) :=
      (((continuous_const.mul (hc_slice hwxt_cont)).mul (hc_slice hwx_cont)).add
        ((continuous_const.mul (hc_slice hwt_cont)).mul
          (hc_slice hwxx_cont))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y ↦ (wt_ext (τ, y)) ^ 2 / τ ^ 2) volume (a τ) (b τ) :=
      (((hc_slice hwt_cont).pow 2).div_const _).intervalIntegrable _ _
    have hK'_split : (∫ y in a τ..b τ, K' τ y) =
        (∫ y in a τ..b τ, (2 * wxt_ext (τ, y) * wx_ext (τ, y) +
            2 * wt_ext (τ, y) * wxx_ext (τ, y))) -
          ∫ y in a τ..b τ, (wt_ext (τ, y)) ^ 2 / τ ^ 2 := by
      rw [← intervalIntegral.integral_sub hint_prod hint2]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp [K']; rw [hwtt_pde τ hτ.1 y]; field_simp [hτ.1.ne']; ring
    rw [hK'_split, intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_prod]
    have hbulk_nn : 0 ≤ ∫ y in a τ..b τ, (wt_ext (τ, y)) ^ 2 / τ ^ 2 :=
      intervalIntegral.integral_nonneg hab_τ fun y _ ↦ by positivity
    set r4 : ℝ := τ ^ (1 / 4 : ℝ)
    have hr4_pos : 0 < r4 := Real.rpow_pos_of_pos hτ.1 _
    have hr4_sq : τ ^ (1 / 2 : ℝ) = r4 ^ 2 := by
      dsimp [r4]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.1.le]; congr 1; norm_num
    have hr4_pow4 : τ = r4 ^ 4 := by
      dsimp [r4]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hτ.1.le,
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hsq_id (u v : ℝ) :
        -(r4 ^ 2) * (u ^ 2 / r4 ^ 4 + v ^ 2) = -(u / r4) ^ 2 - (r4 * v) ^ 2 := by
      field_simp [hr4_pos.ne']; ring
    have hb_sq : -(τ ^ (1 / 2 : ℝ)) * K τ (b τ) + 2 * wt_ext (τ, b τ) * wx_ext (τ, b τ) =
        -(wt_ext (τ, b τ) / r4 - r4 * wx_ext (τ, b τ)) ^ 2 := by
      dsimp [K]; rw [hr4_sq]
      conv_lhs => enter [1, 2, 1, 2]; rw [hr4_pow4]
      rw [hsq_id]; field_simp [hr4_pos.ne']; ring
    have ha_sq : -(τ ^ (1 / 2 : ℝ)) * K τ (a τ) - 2 * wt_ext (τ, a τ) * wx_ext (τ, a τ) =
        -(wt_ext (τ, a τ) / r4 + r4 * wx_ext (τ, a τ)) ^ 2 := by
      dsimp [K]; rw [hr4_sq]
      conv_lhs => enter [1, 2, 1, 2]; rw [hr4_pow4]
      rw [hsq_id]; field_simp [hr4_pos.ne']; ring
    linarith [sq_nonneg (wt_ext (τ, b τ) / r4 - r4 * wx_ext (τ, b τ)),
      sq_nonneg (wt_ext (τ, a τ) / r4 + r4 * wx_ext (τ, a τ))]
  have hE_zero : ∀ τ ∈ Ioc 0 t, E τ = 0 := by
    intro τ hτ
    have hcont_Icc : ContinuousOn E (Icc 0 τ) := fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · exact hE_cont0.mono (Icc_subset_Icc_right hτ.2)
      · exact ((hasDerivAt_leibniz_var_endpoints hK_cont hK'_cont hK_deriv hs_pos
          (hab_lt s ⟨hs.1, hs.2.trans hτ.2⟩).le (ha_deriv s hs_pos) (hb_deriv s hs_pos))
          |>.congr_of_eventuallyEq (hE_eq_open s hs_pos)).continuousAt
          |>.continuousWithinAt
    have hanti : AntitoneOn E (Icc 0 τ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) hcont_Icc
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hE_deriv_neg s ⟨hs.1, hs.2.trans_le hτ.2⟩).choose_spec.2.differentiableAt
            |>.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          obtain ⟨E', hle, hd⟩ := hE_deriv_neg s ⟨hs.1, hs.2.trans_le hτ.2⟩
          rwa [hd.deriv])
    have hle0 : E τ ≤ E 0 := hanti ⟨le_rfl, hτ.1.le⟩ ⟨hτ.1.le, le_rfl⟩ hτ.1.le
    have hE0 : E 0 = 0 := by simp [E]
    have hnn : 0 ≤ E τ := by
      simp only [E, hτ.1, ↓reduceIte]
      exact intervalIntegral.integral_nonneg (hab_lt τ ⟨hτ.1.le, hτ.2⟩).le fun y _ ↦
        add_nonneg (div_nonneg (sq_nonneg _) hτ.1.le) (sq_nonneg _)
    linarith
  have hwt_x_zero : ∀ τ ∈ Ioc 0 t, wt_ext (τ, x) = 0 := by
    intro τ hτ
    have hab_τ := hab_lt τ ⟨hτ.1.le, hτ.2⟩
    have hK_cont_all : Continuous (K τ) :=
      (((hwt_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun y ↦ ⟨hτ.1.le, trivial⟩).pow 2).div_const τ).add
        ((hwx_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun y ↦ ⟨hτ.1.le, trivial⟩).pow 2)
    have hint_zero : ∫ y in Ioc (a τ) (b τ), K τ y = 0 := by
      rw [← intervalIntegral.integral_of_le hab_τ.le]
      simpa [E, hτ.1] using hE_zero τ hτ
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun y ↦ add_nonneg (div_nonneg (sq_nonneg _) hτ.1.le) (sq_nonneg _))
      (hK_cont_all.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint_zero
    have hx_oo : x ∈ Ioo (a τ) (b τ) := by
      dsimp [a, b]; have := hR_pos τ ⟨hτ.1.le, hτ.2⟩; exact ⟨by linarith, by linarith⟩
    have hKx0 : K τ x = 0 := by
      by_contra hne
      have hpos_x : 0 < K τ x := lt_of_le_of_ne
        (add_nonneg (div_nonneg (sq_nonneg _) hτ.1.le) (sq_nonneg _)) (Ne.symm hne)
      rcases Metric.mem_nhds_iff.mp (inter_mem (Ioo_mem_nhds hx_oo.1 hx_oo.2)
        (hK_cont_all.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos_x))) with ⟨δ, hδ, hsub⟩
      have hae1 : ∀ᵐ y ∂volume.restrict (Ioc (a τ) (b τ)), K τ y = 0 := hae
      have hae' : ∀ᵐ y ∂volume, y ∈ Ioc (a τ) (b τ) → K τ y = 0 :=
        (ae_restrict_iff' measurableSet_Ioc).mp hae1
      have hsub_null : Metric.ball x δ ⊆ {y : ℝ | ¬ (y ∈ Ioc (a τ) (b τ) → K τ y = 0)} := by
        intro y hy himp
        exact ((hsub hy).2 : 0 < K τ y).ne' (himp (Ioo_subset_Ioc_self (hsub hy).1))
      exact (Metric.measure_ball_pos volume x hδ).ne'
        (measure_mono_null hsub_null (ae_iff.mp hae'))
    dsimp [K] at hKx0
    have h1 : (wt_ext (τ, x)) ^ 2 / τ = 0 := by
      linarith [div_nonneg (sq_nonneg (wt_ext (τ, x))) hτ.1.le, sq_nonneg (wx_ext (τ, x))]
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h1).resolve_right hτ.1.ne')
  have hw_cont_x : ContinuousOn (fun τ ↦ w τ x) (Icc 0 t) :=
    hw_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ ⟨hτ.1, trivial⟩
  have hw_const := constant_of_has_deriv_right_zero hw_cont_x (fun τ hτ ↦ ?_) t ⟨ht_pos.le, le_rfl⟩
  · rw [hw0 x] at hw_const; exact sub_eq_zero.mp hw_const
  · rcases hτ.1.eq_or_lt with rfl | hτ_pos
    · have hc := ((hw_cd.differentiableOn (by simp) (0, x) ⟨le_rfl, trivial⟩).hasFDerivWithinAt)
        |>.comp_hasDerivWithinAt 0 (hemb_t0 x) (hmaps_t0 x)
      exact (hc.congr (fun _ _ ↦ rfl) rfl).congr_deriv (hwt_zero x)
    · have hd : DifferentiableAt ℝ (W ∘ fun s ↦ (s, x)) τ :=
        (((hw_cda τ hτ_pos x).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
          (hemb_t τ x)).differentiableAt
      have h0 := hwt_x_zero τ ⟨hτ_pos, hτ.2.le⟩
      rw [hwt_eq_deriv τ hτ_pos x] at h0
      exact (hd.hasDerivAt.congr_deriv h0).hasDerivWithinAt

end Papers.arxiv_2606_04950
