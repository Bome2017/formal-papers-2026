module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.LinearAdjoint

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Longitudinal Mode Shapes, Green's-Function Solutions, and Stress Profiles

This module formalizes the $\mathcal{O}(\epsilon^2)$ longitudinal mode-shape boundary-value
problems for the mean mode $X_0(u)$ and second-harmonic mode $X_2(u)$ in shear-stretch anisotropic
($\tilde{k}_1, \tilde{k}_2$) and isotropic ($\tilde{k}_1 = \tilde{k}_2 = \kappa$) Cosserat rods,
non-resonance of the complex second-harmonic wavenumber $\lambda$ ($\cos \lambda \neq 0$),
closed-form Green's-function solutions, uniqueness on $[0, 1]$, and the associated longitudinal
stress mode shapes $P_0(u), P_2(u)$ (including tip vanishing, first-order stress balance ODEs, and
the closed-form real-part formula for $P_0$ at isotropic unit longitudinal drag) from
`arXiv:2605.14702v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.quadForcingR0`, `Papers.arxiv_2605_14702.quadForcingR2`:
  mean and second-harmonic longitudinal forcing profiles in shear-stretch anisotropic generality,
  together with isotropic specializations `quadForcingR0_iso` and `quadForcingR2_iso`.
* `Papers.arxiv_2605_14702.quadLambda`, `Papers.arxiv_2605_14702.quadLambda_sq`,
  `Papers.arxiv_2605_14702.quadLambda_ne_zero`,
  `Papers.arxiv_2605_14702.cos_quadLambda_ne_zero`: complex second-harmonic wavenumber
  $\lambda = (-2 i \omega_c \tilde{\gamma}_1 / \tilde{k}_1)^{1/2}$ and non-resonance
  $\cos \lambda \neq 0$.
* `Papers.arxiv_2605_14702.IsQuadModeX0`, `Papers.arxiv_2605_14702.IsQuadModeX2`:
  mixed boundary-value problem predicates on $[0, 1]$ for $X_0$ and $X_2$.
* `Papers.arxiv_2605_14702.quadModeX0`, `Papers.arxiv_2605_14702.quadModeX2`,
  `Papers.arxiv_2605_14702.quadModeX0_isQuadModeX0`,
  `Papers.arxiv_2605_14702.quadModeX2_isQuadModeX2`,
  `Papers.arxiv_2605_14702.isQuadModeX0_unique`,
  `Papers.arxiv_2605_14702.isQuadModeX2_unique`: closed-form Green's-function solutions,
  derivative formulas, existence, and uniqueness on $[0, 1]$.
* `Papers.arxiv_2605_14702.quadStressP0`, `Papers.arxiv_2605_14702.quadStressP2`,
  `Papers.arxiv_2605_14702.quadStressP0_one`, `Papers.arxiv_2605_14702.quadStressP2_one`,
  `Papers.arxiv_2605_14702.deriv_quadStressP0_on_Icc`,
  `Papers.arxiv_2605_14702.deriv_quadStressP2_on_Icc`,
  `Papers.arxiv_2605_14702.quadStressP0_re_iso`: longitudinal stress mode shapes $P_0, P_2$,
  tip vanishing at $u = 1$, first-order stress balance ODEs, and the closed-form identity for
  $2\,\mathrm{Re}\,P_0(u)$ at isotropic unit longitudinal drag.

## Source correspondence

* Section IV (`sec:weaklynonlinearreduction`, Eqs. (22)–(25)) of `manuscript.tex`:
  $\mathcal{O}(\epsilon^2)$ longitudinal displacement and tension modes $X_0, X_2, P_0, P_2$,
  mode-shape ODEs, and mixed boundary conditions.
* Appendix B.2 (`sec:weaklynonlinear`): quadratic longitudinal forcing and boundary conditions
  (`eq:quadratictheory`, `eq:quadraticclamping`, `eq:quadratictheoryBC`, `eq:longitudinalforcing`,
  `eq:longitudinalforcingBC`), mode-shape ODEs and mixed boundary conditions
  (`eq:longitudinalODE`, `eq:ODEBCs`), complex wavenumber $\lambda$, and stress mode shapes
  $P_0, P_2$ (`eq:pdefinitions`). In `v2`, shear-stretch anisotropy
  ($\tilde{k}_1 \neq \tilde{k}_2$) is integrated directly into Appendix B.2 and the text states
  that the ODEs may be solved analytically or numerically, so `quadModeX0` and `quadModeX2`
  establish explicit analytical Green's-function solutions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### 1. Longitudinal Modal Forcing Profiles `quadForcingR0` and `quadForcingR2` -/

/-- Mean ($\omega = 0$) $\mathcal{O}(\epsilon^2)$ longitudinal forcing profile
$R_0(u) = \Theta^*(u)(i \omega_c \tilde{\gamma}_1 Y(u) - \tilde{k}_1 Y''(u)) +
(\tilde{k}_2 - \tilde{k}_1) \Theta'(u) (Y'(u) - \nu \Theta(u))^*$ in shear-stretch anisotropic
generality. -/
noncomputable def quadForcingR0 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  star (Θ u) * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (kt1 : ℂ) * iteratedDeriv 2 Y u) +
    ((kt2 - kt1 : ℝ) : ℂ) * deriv Θ u * star (deriv Y u - (nu : ℂ) * Θ u)

/-- Unapplied unfolding identity for `quadForcingR0`. -/
theorem quadForcingR0_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) :
    quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ = fun u ↦
      star (Θ u) * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (kt1 : ℂ) * iteratedDeriv 2 Y u) +
        ((kt2 - kt1 : ℝ) : ℂ) * deriv Θ u * star (deriv Y u - (nu : ℂ) * Θ u) := by rfl

@[simp, grind =]
theorem quadForcingR0_apply (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u =
      star (Θ u) * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (kt1 : ℂ) * iteratedDeriv 2 Y u) +
        ((kt2 - kt1 : ℝ) : ℂ) * deriv Θ u * star (deriv Y u - (nu : ℂ) * Θ u) := by rfl

/-- Shear-stretch isotropic specialization ($\tilde{k}_1 = \tilde{k}_2 = \kappa$) of
`quadForcingR0`. -/
theorem quadForcingR0_iso (κ gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    quadForcingR0 κ κ gt1 ωc nu Y Θ u =
      star (Θ u) * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (κ : ℂ) * iteratedDeriv 2 Y u) := by
  simp

/-- Second-harmonic ($2\omega_c$) $\mathcal{O}(\epsilon^2)$ longitudinal forcing profile
$R_2(u) = \Theta(u)(i \omega_c \tilde{\gamma}_1 Y(u) - \tilde{k}_1 Y''(u)) +
(\tilde{k}_2 - \tilde{k}_1) \Theta'(u) (Y'(u) - \nu \Theta(u))$ in shear-stretch anisotropic
generality. -/
noncomputable def quadForcingR2 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  Θ u * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (kt1 : ℂ) * iteratedDeriv 2 Y u) +
    ((kt2 - kt1 : ℝ) : ℂ) * deriv Θ u * (deriv Y u - (nu : ℂ) * Θ u)

/-- Unapplied unfolding identity for `quadForcingR2`. -/
theorem quadForcingR2_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) :
    quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ = fun u ↦
      Θ u * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (kt1 : ℂ) * iteratedDeriv 2 Y u) +
        ((kt2 - kt1 : ℝ) : ℂ) * deriv Θ u * (deriv Y u - (nu : ℂ) * Θ u) := by rfl

@[simp, grind =]
theorem quadForcingR2_apply (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u =
      Θ u * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (kt1 : ℂ) * iteratedDeriv 2 Y u) +
        ((kt2 - kt1 : ℝ) : ℂ) * deriv Θ u * (deriv Y u - (nu : ℂ) * Θ u) := by rfl

/-- Shear-stretch isotropic specialization ($\tilde{k}_1 = \tilde{k}_2 = \kappa$) of
`quadForcingR2`. -/
theorem quadForcingR2_iso (κ gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    quadForcingR2 κ κ gt1 ωc nu Y Θ u =
      Θ u * (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (κ : ℂ) * iteratedDeriv 2 Y u) := by
  simp

/-- Global continuity of `quadForcingR0` when $Y \in C^2(\mathbb{R})$ and
$\Theta \in C^1(\mathbb{R})$. -/
theorem continuous_quadForcingR0 (kt1 kt2 gt1 ωc nu : ℝ) {Y Θ : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) :
    Continuous (quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ) := by
  have hY2 : Continuous (iteratedDeriv 2 Y) := hY.continuous_iteratedDeriv 2 le_rfl
  have hdY : Continuous (deriv Y) := hY.continuous_deriv (by norm_num)
  have hdΘ : Continuous (deriv Θ) := hΘ.continuous_deriv_one
  rw [quadForcingR0_def]
  exact (hΘ.continuous.star.mul
    ((continuous_const.mul hY.continuous).sub (continuous_const.mul hY2))).add
    ((continuous_const.mul hdΘ).mul (hdY.sub (continuous_const.mul hΘ.continuous)).star)

/-- Global continuity of `quadForcingR2` when $Y \in C^2(\mathbb{R})$ and
$\Theta \in C^1(\mathbb{R})$. -/
theorem continuous_quadForcingR2 (kt1 kt2 gt1 ωc nu : ℝ) {Y Θ : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) :
    Continuous (quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ) := by
  have hY2 : Continuous (iteratedDeriv 2 Y) := hY.continuous_iteratedDeriv 2 le_rfl
  have hdY : Continuous (deriv Y) := hY.continuous_deriv (by norm_num)
  have hdΘ : Continuous (deriv Θ) := hΘ.continuous_deriv_one
  rw [quadForcingR2_def]
  exact (hΘ.continuous.mul
    ((continuous_const.mul hY.continuous).sub (continuous_const.mul hY2))).add
    ((continuous_const.mul hdΘ).mul (hdY.sub (continuous_const.mul hΘ.continuous)))

/-! ### 2. Complex Second-Harmonic Wavenumber `quadLambda` and Non-Resonance -/

/-- Complex second-harmonic longitudinal wavenumber
$\lambda = (-2 i \omega_c \tilde{\gamma}_1 / \tilde{k}_1)^{1/2}$. -/
noncomputable def quadLambda (kt1 gt1 ωc : ℝ) : ℂ :=
  (-(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ))) ^ ((1 : ℂ) / 2)

/-- Unfolding identity for `quadLambda`. -/
theorem quadLambda_def (kt1 gt1 ωc : ℝ) :
    quadLambda kt1 gt1 ωc =
      (-(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ))) ^ ((1 : ℂ) / 2) := by rfl

/-- Squaring `quadLambda` recovers $-2 i \omega_c \tilde{\gamma}_1 / \tilde{k}_1$ unconditionally
for all real parameters. -/
@[simp]
theorem quadLambda_sq (kt1 gt1 ωc : ℝ) :
    quadLambda kt1 gt1 ωc ^ 2 = -(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ)) := by
  rw [quadLambda_def]
  set z : ℂ := -(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ))
  by_cases hz : z = 0
  · rw [hz, Complex.zero_cpow (by norm_num)]; norm_num
  · rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    have hmul : ((2 : ℕ) : ℂ) * (Complex.log z * ((1 : ℂ) / 2)) = Complex.log z := by ring
    rw [hmul, Complex.exp_log hz]

/-- Nonvanishing of `quadLambda` when $\tilde{k}_1 \neq 0$, $\tilde{\gamma}_1 \neq 0$, and
$\omega_c \neq 0$. -/
theorem quadLambda_ne_zero {kt1 gt1 ωc : ℝ} (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hωc : ωc ≠ 0) :
    quadLambda kt1 gt1 ωc ≠ 0 := by
  intro hzero
  have hsq := quadLambda_sq kt1 gt1 ωc
  rw [hzero, zero_pow two_ne_zero] at hsq
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hgt1_c : (gt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt1
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  have hne : -(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hωc_c) hgt1_c) hkt1_c)
  exact hne hsq.symm

private theorem im_eq_zero_of_cos_eq_zero {z : ℂ} (hcos : Complex.cos z = 0) : z.im = 0 := by
  rw [Complex.cos] at hcos
  have hsum : Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I) = 0 :=
    (div_eq_zero_iff.mp hcos).resolve_right two_ne_zero
  have heq : Complex.exp (z * Complex.I) = -Complex.exp (-z * Complex.I) :=
    eq_neg_of_add_eq_zero_left hsum
  have hnorm : ‖Complex.exp (z * Complex.I)‖ = ‖Complex.exp (-z * Complex.I)‖ := by
    rw [heq, norm_neg]
  rw [Complex.norm_exp, Complex.norm_exp] at hnorm
  have hre : (z * Complex.I).re = (-z * Complex.I).re := Real.exp_injective hnorm
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, neg_neg] at hre
  linarith

/-- Non-resonance of the second-harmonic longitudinal boundary-value problem:
$\cos \lambda \neq 0$ whenever $\tilde{k}_1 \neq 0$, $\tilde{\gamma}_1 \neq 0$, and
$\omega_c \neq 0$. -/
theorem cos_quadLambda_ne_zero {kt1 gt1 ωc : ℝ} (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0)
    (hωc : ωc ≠ 0) :
    Complex.cos (quadLambda kt1 gt1 ωc) ≠ 0 := by
  intro hcos
  have him0 : (quadLambda kt1 gt1 ωc).im = 0 := im_eq_zero_of_cos_eq_zero hcos
  have hsq_im0 : (quadLambda kt1 gt1 ωc ^ 2).im = 0 := by
    rw [sq, Complex.mul_im, him0, mul_zero, zero_mul, add_zero]
  have hsq_eq : quadLambda kt1 gt1 ωc ^ 2 =
      Complex.I * ((-2 * ωc * gt1 / kt1 : ℝ) : ℂ) := by
    rw [quadLambda_sq]; push_cast; ring
  rw [hsq_eq] at hsq_im0
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add] at hsq_im0
  have hne : -2 * ωc * gt1 / kt1 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hωc) hgt1) hkt1
  exact hne hsq_im0

/-! ### 3. Mode-Shape Boundary-Value Problem Predicates `IsQuadModeX0` and `IsQuadModeX2` -/

/-- Mean ($\omega = 0$) $\mathcal{O}(\epsilon^2)$ longitudinal mode-shape boundary-value problem:
$X_0 \in C^2(\mathbb{R})$, $X_0(0) = 0$, $X_0'(1) = -\frac{1}{2} \nu |\Theta(1)|^2$, and
$\tilde{k}_1 X_0''(u) = R_0(u)$ for all $u \in [0, 1]$. -/
def IsQuadModeX0 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X0 : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 X0 ∧
    X0 0 = 0 ∧
    deriv X0 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (kt1 : ℂ) * iteratedDeriv 2 X0 u = quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u

/-- Unfolding equivalence for `IsQuadModeX0`. -/
theorem IsQuadModeX0_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X0 : ℝ → ℂ) :
    IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0 ↔
      ContDiff ℝ 2 X0 ∧
        X0 0 = 0 ∧
        deriv X0 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (kt1 : ℂ) * iteratedDeriv 2 X0 u = quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u := Iff.rfl

@[simp, grind =]
theorem isQuadModeX0_iff (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X0 : ℝ → ℂ) :
    IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0 ↔
      ContDiff ℝ 2 X0 ∧
        X0 0 = 0 ∧
        deriv X0 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (kt1 : ℂ) * iteratedDeriv 2 X0 u = quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u := Iff.rfl

/-- Isotropic specialization ($\tilde{k}_1 = \tilde{k}_2 = \kappa$) of `IsQuadModeX0`. -/
theorem isQuadModeX0_iso_iff (κ gt1 ωc nu : ℝ) (Y Θ X0 : ℝ → ℂ) :
    IsQuadModeX0 κ κ gt1 ωc nu Y Θ X0 ↔
      ContDiff ℝ 2 X0 ∧
        X0 0 = 0 ∧
        deriv X0 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (κ : ℂ) * iteratedDeriv 2 X0 u =
            star (Θ u) *
              (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (κ : ℂ) * iteratedDeriv 2 Y u) := by
  simp [IsQuadModeX0_def]

/-- Second-harmonic ($2\omega_c$) $\mathcal{O}(\epsilon^2)$ longitudinal mode-shape boundary-value
problem: $X_2 \in C^2(\mathbb{R})$, $X_2(0) = 0$, $X_2'(1) = -\frac{1}{2} \nu \Theta(1)^2$, and
$\tilde{k}_1 X_2''(u) - 2 i \omega_c \tilde{\gamma}_1 X_2(u) = R_2(u)$ for all $u \in [0, 1]$. -/
def IsQuadModeX2 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 X2 ∧
    X2 0 = 0 ∧
    deriv X2 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (kt1 : ℂ) * iteratedDeriv 2 X2 u -
          2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) * X2 u =
        quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u

/-- Unfolding equivalence for `IsQuadModeX2`. -/
theorem IsQuadModeX2_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 : ℝ → ℂ) :
    IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2 ↔
      ContDiff ℝ 2 X2 ∧
        X2 0 = 0 ∧
        deriv X2 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (kt1 : ℂ) * iteratedDeriv 2 X2 u -
              2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) * X2 u =
            quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u := Iff.rfl

@[simp, grind =]
theorem isQuadModeX2_iff (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 : ℝ → ℂ) :
    IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2 ↔
      ContDiff ℝ 2 X2 ∧
        X2 0 = 0 ∧
        deriv X2 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (kt1 : ℂ) * iteratedDeriv 2 X2 u -
              2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) * X2 u =
            quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u := Iff.rfl

/-- Isotropic specialization ($\tilde{k}_1 = \tilde{k}_2 = \kappa$) of `IsQuadModeX2`. -/
theorem isQuadModeX2_iso_iff (κ gt1 ωc nu : ℝ) (Y Θ X2 : ℝ → ℂ) :
    IsQuadModeX2 κ κ gt1 ωc nu Y Θ X2 ↔
      ContDiff ℝ 2 X2 ∧
        X2 0 = 0 ∧
        deriv X2 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (κ : ℂ) * iteratedDeriv 2 X2 u -
              2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) * X2 u =
            Θ u *
              (Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u - (κ : ℂ) * iteratedDeriv 2 Y u) := by
  simp [IsQuadModeX2_def]

/-! ### 4. Closed-Form Green's-Function Solutions and Uniqueness on `[0, 1]` -/

/-- Closed-form analytical solution for the mean $\mathcal{O}(\epsilon^2)$ longitudinal mode shape
$X_0(u) = -\frac{1}{2} \nu |\Theta(1)|^2 u +
\frac{1}{\tilde{k}_1} \int_0^u \int_1^{\zeta_1} R_0(\zeta_2)\,\mathrm{d}\zeta_2\,\mathrm{d}\zeta_1$.
-/
noncomputable def quadModeX0 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) * (u : ℂ) +
    (1 / (kt1 : ℂ)) * ∫ ζ1 in (0 : ℝ)..u, ∫ ζ2 in (1 : ℝ)..ζ1,
      quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2

/-- Unfolding identity for `quadModeX0`. -/
theorem quadModeX0_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    quadModeX0 kt1 kt2 gt1 ωc nu Y Θ u =
      -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) * (u : ℂ) +
        (1 / (kt1 : ℂ)) * ∫ ζ1 in (0 : ℝ)..u, ∫ ζ2 in (1 : ℝ)..ζ1,
          quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2 := by rfl

/-- `quadModeX0` vanishes at the clamped base $u = 0$. -/
@[simp]
theorem quadModeX0_zero (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) :
    quadModeX0 kt1 kt2 gt1 ωc nu Y Θ 0 = 0 := by
  simp [quadModeX0_def]

private theorem contDiff_one_primitive {f : ℝ → ℂ} (hf : Continuous f) (a : ℝ) :
    ContDiff ℝ 1 (fun u ↦ ∫ x in a..u, f x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hf.integral_hasStrictDerivAt a u).hasDerivAt.differentiableAt, ?_⟩
  have hderiv : deriv (fun u ↦ ∫ x in a..u, f x) = f :=
    funext fun u ↦ hf.deriv_integral f a u
  rwa [hderiv]

private theorem contDiff_two_of_deriv_contDiff_one {F : ℝ → ℂ}
    (hd : Differentiable ℝ F) (hd1 : ContDiff ℝ 1 (deriv F)) :
    ContDiff ℝ 2 F := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd, by simp, hd1⟩

private theorem hasDerivAt_quadModeX0 {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) (u : ℝ) :
    HasDerivAt (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ)
      (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) +
        (1 / (kt1 : ℂ)) * ∫ ζ2 in (1 : ℝ)..u, quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2) u := by
  have hR0 := continuous_quadForcingR0 kt1 kt2 gt1 ωc nu hY hΘ
  have hI1_cont : Continuous (fun ζ1 ↦ ∫ ζ2 in (1 : ℝ)..ζ1,
      quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2) :=
    (contDiff_one_primitive hR0 1).continuous
  have hlin : HasDerivAt (fun s : ℝ ↦ -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) * (s : ℂ))
      (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ)) u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul
      (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ))
  exact hlin.add (((hI1_cont.integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul (1 / (kt1 : ℂ)))

/-- Spatial derivative of `quadModeX0` when $Y \in C^2(\mathbb{R})$ and
$\Theta \in C^1(\mathbb{R})$. -/
theorem deriv_quadModeX0 {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) (u : ℝ) :
    deriv (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) u =
      -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) +
        (1 / (kt1 : ℂ)) * ∫ ζ2 in (1 : ℝ)..u, quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2 :=
  (hasDerivAt_quadModeX0 hY hΘ u).deriv

/-- Second spatial derivative of `quadModeX0` when $Y \in C^2(\mathbb{R})$ and
$\Theta \in C^1(\mathbb{R})$. -/
theorem iteratedDeriv_two_quadModeX0 {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) (u : ℝ) :
    iteratedDeriv 2 (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) u =
      (1 / (kt1 : ℂ)) * quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd_eq : deriv (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) =
      fun s ↦ -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) +
        (1 / (kt1 : ℂ)) * ∫ ζ2 in (1 : ℝ)..s, quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2 :=
    funext (deriv_quadModeX0 hY hΘ)
  rw [hd_eq]
  have hR0 := continuous_quadForcingR0 kt1 kt2 gt1 ωc nu hY hΘ
  have hd2 : HasDerivAt
      (fun s ↦ -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) +
        (1 / (kt1 : ℂ)) * ∫ ζ2 in (1 : ℝ)..s, quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2)
      ((1 / (kt1 : ℂ)) * quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u) u :=
    (((hR0.integral_hasStrictDerivAt 1 u).hasDerivAt).const_mul (1 / (kt1 : ℂ))).const_add _
  exact hd2.deriv

/-- When $\tilde{k}_1 \neq 0$, $Y \in C^2(\mathbb{R})$, and $\Theta \in C^1(\mathbb{R})$, the
closed-form formula `quadModeX0` solves `IsQuadModeX0`. -/
theorem quadModeX0_isQuadModeX0 {kt1 kt2 gt1 ωc nu : ℝ} (hkt1 : kt1 ≠ 0)
    {Y Θ : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) :
    IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) := by
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hR0 := continuous_quadForcingR0 kt1 kt2 gt1 ωc nu hY hΘ
  have hd_eq : deriv (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) =
      fun s ↦ -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) +
        (1 / (kt1 : ℂ)) * ∫ ζ2 in (1 : ℝ)..s, quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ ζ2 :=
    funext (deriv_quadModeX0 hY hΘ)
  have hcd : ContDiff ℝ 2 (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) := by
    refine contDiff_two_of_deriv_contDiff_one
      (fun u ↦ (hasDerivAt_quadModeX0 hY hΘ u).differentiableAt) ?_
    rw [hd_eq]
    exact contDiff_const.add (contDiff_const.mul (contDiff_one_primitive hR0 1))
  refine ⟨hcd, quadModeX0_zero kt1 kt2 gt1 ωc nu Y Θ, ?_, fun u _ ↦ ?_⟩
  · rw [deriv_quadModeX0 hY hΘ 1, intervalIntegral.integral_same, mul_zero, add_zero]
  · rw [iteratedDeriv_two_quadModeX0 hY hΘ u]; field_simp [hkt1_c]

/-- Closed-form Green's-function solution for the second-harmonic $\mathcal{O}(\epsilon^2)$
longitudinal mode shape $X_2(u)$. -/
noncomputable def quadModeX2 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  let lam := quadLambda kt1 gt1 ωc
  let R2 := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ
  (Complex.sin (lam * (u : ℂ)) / (lam * Complex.cos lam)) *
      (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 -
        (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..1,
          Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ))) * R2 ζ) +
    (1 / (lam * (kt1 : ℂ))) * ∫ ζ in (0 : ℝ)..u,
      Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * R2 ζ

/-- Unfolding identity for `quadModeX2`. -/
theorem quadModeX2_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    quadModeX2 kt1 kt2 gt1 ωc nu Y Θ u =
      let lam := quadLambda kt1 gt1 ωc
      let R2 := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ
      (Complex.sin (lam * (u : ℂ)) / (lam * Complex.cos lam)) *
          (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 -
            (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..1,
              Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ))) * R2 ζ) +
        (1 / (lam * (kt1 : ℂ))) * ∫ ζ in (0 : ℝ)..u,
          Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * R2 ζ := by rfl

/-- `quadModeX2` vanishes at the clamped base $u = 0$. -/
@[simp]
theorem quadModeX2_zero (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ : ℝ → ℂ) :
    quadModeX2 kt1 kt2 gt1 ωc nu Y Θ 0 = 0 := by
  simp [quadModeX2_def]

private theorem hasDerivAt_sin_mul_ofReal (lam : ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (lam * (s : ℂ)))
      (Complex.cos (lam * (u : ℂ)) * lam) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul lam
  exact (Complex.hasDerivAt_sin (lam * (u : ℂ))).scomp u hlin |>.congr_deriv (mul_comm _ _)

private theorem hasDerivAt_cos_mul_ofReal (lam : ℂ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (lam * (s : ℂ)))
      (-Complex.sin (lam * (u : ℂ)) * lam) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul lam
  exact (Complex.hasDerivAt_cos (lam * (u : ℂ))).scomp u hlin |>.congr_deriv (mul_comm _ _)

private theorem continuous_sin_mul_ofReal (lam : ℂ) :
    Continuous (fun s : ℝ ↦ Complex.sin (lam * (s : ℂ))) :=
  Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem continuous_cos_mul_ofReal (lam : ℂ) :
    Continuous (fun s : ℝ ↦ Complex.cos (lam * (s : ℂ))) :=
  Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem contDiff_one_sin_mul_ofReal (lam : ℂ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ Complex.sin (lam * (s : ℂ))) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_sin_mul_ofReal lam u).differentiableAt, ?_⟩
  have hd : deriv (fun s : ℝ ↦ Complex.sin (lam * (s : ℂ))) =
      fun u : ℝ ↦ Complex.cos (lam * (u : ℂ)) * lam :=
    funext fun u ↦ (hasDerivAt_sin_mul_ofReal lam u).deriv
  rw [hd]
  exact (continuous_cos_mul_ofReal lam).mul continuous_const

private theorem contDiff_one_cos_mul_ofReal (lam : ℂ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ Complex.cos (lam * (s : ℂ))) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_cos_mul_ofReal lam u).differentiableAt, ?_⟩
  have hd : deriv (fun s : ℝ ↦ Complex.cos (lam * (s : ℂ))) =
      fun u : ℝ ↦ -Complex.sin (lam * (u : ℂ)) * lam :=
    funext fun u ↦ (hasDerivAt_cos_mul_ofReal lam u).deriv
  rw [hd]
  exact (continuous_sin_mul_ofReal lam).neg.mul continuous_const

private theorem integral_sin_sub_eq (lam : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (u : ℝ) :
    ∫ ζ in (0 : ℝ)..u, Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ =
      Complex.sin (lam * (u : ℂ)) * (∫ ζ in (0 : ℝ)..u, Complex.cos (lam * (ζ : ℂ)) * f ζ) -
        Complex.cos (lam * (u : ℂ)) * (∫ ζ in (0 : ℝ)..u, Complex.sin (lam * (ζ : ℂ)) * f ζ) := by
  have hhc : IntervalIntegrable (fun ζ : ℝ ↦ Complex.cos (lam * (ζ : ℂ)) * f ζ)
      MeasureTheory.volume 0 u :=
    ((continuous_cos_mul_ofReal lam).mul hf).intervalIntegrable 0 u
  have hhs : IntervalIntegrable (fun ζ : ℝ ↦ Complex.sin (lam * (ζ : ℂ)) * f ζ)
      MeasureTheory.volume 0 u :=
    ((continuous_sin_mul_ofReal lam).mul hf).intervalIntegrable 0 u
  have hpt : (fun ζ : ℝ ↦ Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ) =
      fun ζ : ℝ ↦ Complex.sin (lam * (u : ℂ)) * (Complex.cos (lam * (ζ : ℂ)) * f ζ) -
        Complex.cos (lam * (u : ℂ)) * (Complex.sin (lam * (ζ : ℂ)) * f ζ) := by
    ext ζ; rw [mul_sub, Complex.sin_sub]; ring
  rw [hpt, intervalIntegral.integral_sub (hhc.const_mul _) (hhs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem integral_cos_sub_eq (lam : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (u : ℝ) :
    ∫ ζ in (0 : ℝ)..u, Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ =
      Complex.cos (lam * (u : ℂ)) * (∫ ζ in (0 : ℝ)..u, Complex.cos (lam * (ζ : ℂ)) * f ζ) +
        Complex.sin (lam * (u : ℂ)) * (∫ ζ in (0 : ℝ)..u, Complex.sin (lam * (ζ : ℂ)) * f ζ) := by
  have hhc : IntervalIntegrable (fun ζ : ℝ ↦ Complex.cos (lam * (ζ : ℂ)) * f ζ)
      MeasureTheory.volume 0 u :=
    ((continuous_cos_mul_ofReal lam).mul hf).intervalIntegrable 0 u
  have hhs : IntervalIntegrable (fun ζ : ℝ ↦ Complex.sin (lam * (ζ : ℂ)) * f ζ)
      MeasureTheory.volume 0 u :=
    ((continuous_sin_mul_ofReal lam).mul hf).intervalIntegrable 0 u
  have hpt : (fun ζ : ℝ ↦ Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ) =
      fun ζ : ℝ ↦ Complex.cos (lam * (u : ℂ)) * (Complex.cos (lam * (ζ : ℂ)) * f ζ) +
        Complex.sin (lam * (u : ℂ)) * (Complex.sin (lam * (ζ : ℂ)) * f ζ) := by
    ext ζ; rw [mul_sub, Complex.cos_sub]; ring
  rw [hpt, intervalIntegral.integral_add (hhc.const_mul _) (hhs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem hasDerivAt_integral_sin_sub (lam : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ ζ in (0 : ℝ)..s, Complex.sin (lam * ((s : ℂ) - (ζ : ℂ))) * f ζ)
      (lam * ∫ ζ in (0 : ℝ)..u, Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ) u := by
  have hfn : (fun s : ℝ ↦ ∫ ζ in (0 : ℝ)..s, Complex.sin (lam * ((s : ℂ) - (ζ : ℂ))) * f ζ) =
      fun s : ℝ ↦
        Complex.sin (lam * (s : ℂ)) * (∫ ζ in (0 : ℝ)..s, Complex.cos (lam * (ζ : ℂ)) * f ζ) -
          Complex.cos (lam * (s : ℂ)) * (∫ ζ in (0 : ℝ)..s, Complex.sin (lam * (ζ : ℂ)) * f ζ) :=
    funext (integral_sin_sub_eq lam hf)
  rw [hfn, integral_cos_sub_eq lam hf u]
  have hc_cont : Continuous (fun ζ : ℝ ↦ Complex.cos (lam * (ζ : ℂ)) * f ζ) :=
    (continuous_cos_mul_ofReal lam).mul hf
  have hs_cont : Continuous (fun ζ : ℝ ↦ Complex.sin (lam * (ζ : ℂ)) * f ζ) :=
    (continuous_sin_mul_ofReal lam).mul hf
  have hd := ((hasDerivAt_sin_mul_ofReal lam u).mul
    (hc_cont.integral_hasStrictDerivAt 0 u).hasDerivAt).sub
    ((hasDerivAt_cos_mul_ofReal lam u).mul
      (hs_cont.integral_hasStrictDerivAt 0 u).hasDerivAt)
  exact hd.congr_deriv (by ring)

private theorem hasDerivAt_integral_cos_sub (lam : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ ζ in (0 : ℝ)..s, Complex.cos (lam * ((s : ℂ) - (ζ : ℂ))) * f ζ)
      (-lam * (∫ ζ in (0 : ℝ)..u, Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ) + f u) u := by
  have hfn : (fun s : ℝ ↦ ∫ ζ in (0 : ℝ)..s, Complex.cos (lam * ((s : ℂ) - (ζ : ℂ))) * f ζ) =
      fun s : ℝ ↦
        Complex.cos (lam * (s : ℂ)) * (∫ ζ in (0 : ℝ)..s, Complex.cos (lam * (ζ : ℂ)) * f ζ) +
          Complex.sin (lam * (s : ℂ)) * (∫ ζ in (0 : ℝ)..s, Complex.sin (lam * (ζ : ℂ)) * f ζ) :=
    funext (integral_cos_sub_eq lam hf)
  rw [hfn, integral_sin_sub_eq lam hf u]
  have hc_cont : Continuous (fun ζ : ℝ ↦ Complex.cos (lam * (ζ : ℂ)) * f ζ) :=
    (continuous_cos_mul_ofReal lam).mul hf
  have hs_cont : Continuous (fun ζ : ℝ ↦ Complex.sin (lam * (ζ : ℂ)) * f ζ) :=
    (continuous_sin_mul_ofReal lam).mul hf
  have hd := ((hasDerivAt_cos_mul_ofReal lam u).mul
    (hc_cont.integral_hasStrictDerivAt 0 u).hasDerivAt).add
    ((hasDerivAt_sin_mul_ofReal lam u).mul
      (hs_cont.integral_hasStrictDerivAt 0 u).hasDerivAt)
  refine hd.congr_deriv ?_
  have htrig : Complex.cos (lam * (u : ℂ)) ^ 2 + Complex.sin (lam * (u : ℂ)) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (lam * (u : ℂ))
  linear_combination f u * htrig

private theorem contDiff_one_integral_cos_sub (lam : ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    ContDiff ℝ 1
      (fun s : ℝ ↦ ∫ ζ in (0 : ℝ)..s, Complex.cos (lam * ((s : ℂ) - (ζ : ℂ))) * f ζ) := by
  have hfn : (fun s : ℝ ↦ ∫ ζ in (0 : ℝ)..s, Complex.cos (lam * ((s : ℂ) - (ζ : ℂ))) * f ζ) =
      fun s : ℝ ↦
        Complex.cos (lam * (s : ℂ)) * (∫ ζ in (0 : ℝ)..s, Complex.cos (lam * (ζ : ℂ)) * f ζ) +
          Complex.sin (lam * (s : ℂ)) * (∫ ζ in (0 : ℝ)..s, Complex.sin (lam * (ζ : ℂ)) * f ζ) :=
    funext (integral_cos_sub_eq lam hf)
  rw [hfn]
  have hc1 := contDiff_one_primitive ((continuous_cos_mul_ofReal lam).mul hf) 0
  have hs1 := contDiff_one_primitive ((continuous_sin_mul_ofReal lam).mul hf) 0
  exact ((contDiff_one_cos_mul_ofReal lam).mul hc1).add ((contDiff_one_sin_mul_ofReal lam).mul hs1)

private theorem hasDerivAt_quadModeX2 {kt1 kt2 gt1 ωc nu : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hωc : ωc ≠ 0)
    {Y Θ : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) (u : ℝ) :
    HasDerivAt (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ)
      (let lam := quadLambda kt1 gt1 ωc
       let R2 := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ
       (Complex.cos (lam * (u : ℂ)) / Complex.cos lam) *
           (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 -
             (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..1,
               Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ))) * R2 ζ) +
         (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..u,
           Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * R2 ζ) u := by
  set lam := quadLambda kt1 gt1 ωc
  set R2 := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ
  set Ctip : ℂ := -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 -
    (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..1, Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ))) * R2 ζ
  have hlam : lam ≠ 0 := quadLambda_ne_zero hkt1 hgt1 hωc
  have hcos : Complex.cos lam ≠ 0 := cos_quadLambda_ne_zero hkt1 hgt1 hωc
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hR2 : Continuous R2 := continuous_quadForcingR2 kt1 kt2 gt1 ωc nu hY hΘ
  have hd1 := ((hasDerivAt_sin_mul_ofReal lam u).div_const (lam * Complex.cos lam)).mul_const Ctip
  have hd2 := (hasDerivAt_integral_sin_sub lam hR2 u).const_mul (1 / (lam * (kt1 : ℂ)))
  exact (hd1.add hd2).congr_deriv (by dsimp only [Ctip]; field_simp [hlam, hcos, hkt1_c])

/-- Spatial derivative of `quadModeX2` when $\tilde{k}_1 \neq 0$, $\tilde{\gamma}_1 \neq 0$,
$\omega_c \neq 0$, $Y \in C^2(\mathbb{R})$, and $\Theta \in C^1(\mathbb{R})$. -/
theorem deriv_quadModeX2 {kt1 kt2 gt1 ωc nu : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hωc : ωc ≠ 0)
    {Y Θ : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) (u : ℝ) :
    deriv (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) u =
      let lam := quadLambda kt1 gt1 ωc
      let R2 := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ
      (Complex.cos (lam * (u : ℂ)) / Complex.cos lam) *
          (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 -
            (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..1,
              Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ))) * R2 ζ) +
        (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..u,
          Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * R2 ζ :=
  (hasDerivAt_quadModeX2 hkt1 hgt1 hωc hY hΘ u).deriv

/-- Second spatial derivative of `quadModeX2` when $\tilde{k}_1 \neq 0$,
$\tilde{\gamma}_1 \neq 0$, $\omega_c \neq 0$, $Y \in C^2(\mathbb{R})$, and
$\Theta \in C^1(\mathbb{R})$. -/
theorem iteratedDeriv_two_quadModeX2 {kt1 kt2 gt1 ωc nu : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hωc : ωc ≠ 0)
    {Y Θ : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) (u : ℝ) :
    iteratedDeriv 2 (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) u =
      -quadLambda kt1 gt1 ωc ^ 2 * quadModeX2 kt1 kt2 gt1 ωc nu Y Θ u +
        (1 / (kt1 : ℂ)) * quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  let lam := quadLambda kt1 gt1 ωc
  let R2 := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ
  let Ctip : ℂ := -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 -
    (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..1, Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ))) * R2 ζ
  have hlam : lam ≠ 0 := quadLambda_ne_zero hkt1 hgt1 hωc
  have hcos : Complex.cos lam ≠ 0 := cos_quadLambda_ne_zero hkt1 hgt1 hωc
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hR2 : Continuous R2 := continuous_quadForcingR2 kt1 kt2 gt1 ωc nu hY hΘ
  have hd_eq : deriv (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) =
      fun s : ℝ ↦ (Complex.cos (lam * (s : ℂ)) / Complex.cos lam) * Ctip +
        (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..s,
          Complex.cos (lam * ((s : ℂ) - (ζ : ℂ))) * R2 ζ :=
    funext (deriv_quadModeX2 (kt2 := kt2) (nu := nu) hkt1 hgt1 hωc hY hΘ)
  rw [hd_eq]
  have hd1 := ((hasDerivAt_cos_mul_ofReal lam u).div_const (Complex.cos lam)).mul_const Ctip
  have hd2 := (hasDerivAt_integral_cos_sub lam hR2 u).const_mul (1 / (kt1 : ℂ))
  have htot : HasDerivAt
      (fun s : ℝ ↦ (Complex.cos (lam * (s : ℂ)) / Complex.cos lam) * Ctip +
        (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..s,
          Complex.cos (lam * ((s : ℂ) - (ζ : ℂ))) * R2 ζ) _ u := hd1.add hd2
  rw [htot.deriv, quadModeX2_def]
  dsimp only [lam, R2, Ctip] at hlam hcos ⊢
  field_simp [hlam, hcos, hkt1_c]
  ring

/-- When $\tilde{k}_1 \neq 0$, $\tilde{\gamma}_1 \neq 0$, $\omega_c \neq 0$,
$Y \in C^2(\mathbb{R})$, and $\Theta \in C^1(\mathbb{R})$, the closed-form Green's-function
formula `quadModeX2` solves `IsQuadModeX2`. -/
theorem quadModeX2_isQuadModeX2 {kt1 kt2 gt1 ωc nu : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hωc : ωc ≠ 0)
    {Y Θ : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) :
    IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) := by
  let lam := quadLambda kt1 gt1 ωc
  let R2 := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ
  have hcos : Complex.cos lam ≠ 0 := cos_quadLambda_ne_zero hkt1 hgt1 hωc
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hR2 : Continuous R2 := continuous_quadForcingR2 kt1 kt2 gt1 ωc nu hY hΘ
  have hd_eq : deriv (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) =
      fun s : ℝ ↦ (Complex.cos (lam * (s : ℂ)) / Complex.cos lam) *
          (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2 -
            (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..1,
              Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ))) * R2 ζ) +
        (1 / (kt1 : ℂ)) * ∫ ζ in (0 : ℝ)..s,
          Complex.cos (lam * ((s : ℂ) - (ζ : ℂ))) * R2 ζ :=
    funext (deriv_quadModeX2 (kt2 := kt2) (nu := nu) hkt1 hgt1 hωc hY hΘ)
  have hcd : ContDiff ℝ 2 (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) := by
    refine contDiff_two_of_deriv_contDiff_one
      (fun u ↦ (hasDerivAt_quadModeX2 hkt1 hgt1 hωc hY hΘ u).differentiableAt) ?_
    rw [hd_eq]
    exact (((contDiff_one_cos_mul_ofReal lam).div_const _).mul contDiff_const).add
      (contDiff_const.mul (contDiff_one_integral_cos_sub lam hR2))
  refine ⟨hcd, quadModeX2_zero kt1 kt2 gt1 ωc nu Y Θ, ?_, fun u _ ↦ ?_⟩
  · rw [deriv_quadModeX2 hkt1 hgt1 hωc hY hΘ 1]
    dsimp only [lam] at hcos ⊢
    simp only [Complex.ofReal_one, mul_one, div_self hcos, one_mul]
    ring
  · rw [iteratedDeriv_two_quadModeX2 hkt1 hgt1 hωc hY hΘ u, quadLambda_sq]
    field_simp [hkt1_c]
    ring

private theorem eq_zero_on_Icc_of_deriv_eq_zero_of_zero {D : ℝ → ℂ}
    (hD : Differentiable ℝ D) (hD0 : D 0 = 0)
    (hdD : ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv D u = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, D u = 0 := by
  intro u hu
  have hsub : Set.uIcc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hu.1]
    exact fun s hs ↦ ⟨hs.1, hs.2.trans hu.2⟩
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt D 0 s :=
    fun s hs ↦ hdD s (hsub hs) ▸ (hD s).hasDerivAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_const (c := (0 : ℂ)))
  rw [intervalIntegral.integral_zero, hD0, sub_zero] at hint
  exact hint.symm

/-- Uniqueness of the first derivative on $[0, 1]$ for solutions of `IsQuadModeX0` when
$\tilde{k}_1 \neq 0$. -/
theorem isQuadModeX0_deriv_unique {kt1 kt2 gt1 ωc nu : ℝ} (hkt1 : kt1 ≠ 0)
    {Y Θ X0 X0' : ℝ → ℂ}
    (h1 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (h2 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0') :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv X0 u = deriv X0' u := by
  rcases h1 with ⟨hcd1, _, hd1, hode1⟩
  rcases h2 with ⟨hcd2, _, hd2, hode2⟩
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  let G : ℝ → ℂ := deriv X0 - deriv X0'
  have hdX0 : Differentiable ℝ (deriv X0) := hcd1.differentiable_deriv_two
  have hdX0' : Differentiable ℝ (deriv X0') := hcd2.differentiable_deriv_two
  intro u hu
  have hsub : Set.uIcc u (1 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hu.2]
    exact fun s hs ↦ ⟨hu.1.trans hs.1, hs.2⟩
  have hG_deriv : ∀ s ∈ Set.uIcc u (1 : ℝ), HasDerivAt G 0 s := by
    intro s hs
    have heq_mul : (kt1 : ℂ) * iteratedDeriv 2 X0 s = (kt1 : ℂ) * iteratedDeriv 2 X0' s :=
      (hode1 s (hsub hs)).trans (hode2 s (hsub hs)).symm
    have heq2 : deriv (deriv X0) s = deriv (deriv X0') s := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using mul_left_cancel₀ hkt1_c heq_mul
    have hd_sub : HasDerivAt G (deriv (deriv X0) s - deriv (deriv X0') s) s :=
      (hdX0 s).hasDerivAt.sub (hdX0' s).hasDerivAt
    rwa [heq2, sub_self] at hd_sub
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (intervalIntegrable_const (c := (0 : ℂ)))
  have hG1 : G 1 = 0 := by simp [G, hd1, hd2]
  rw [intervalIntegral.integral_zero, hG1, zero_sub, zero_eq_neg] at hint
  exact sub_eq_zero.mp hint

/-- Uniqueness on $[0, 1]$ for solutions of `IsQuadModeX0` when $\tilde{k}_1 \neq 0$. -/
theorem isQuadModeX0_unique {kt1 kt2 gt1 ωc nu : ℝ} (hkt1 : kt1 ≠ 0)
    {Y Θ X0 X0' : ℝ → ℂ}
    (h1 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (h2 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0') :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, X0 u = X0' u := by
  have hd_eq := isQuadModeX0_deriv_unique hkt1 h1 h2
  have hX0_diff : Differentiable ℝ X0 := h1.1.differentiable (by decide)
  have hX0'_diff : Differentiable ℝ X0' := h2.1.differentiable (by decide)
  have hzero := eq_zero_on_Icc_of_deriv_eq_zero_of_zero (D := X0 - X0')
    (hX0_diff.sub hX0'_diff) (by simp [h1.2.1, h2.2.1])
    (fun u hu ↦ by
      rw [((hX0_diff u).hasDerivAt.sub (hX0'_diff u).hasDerivAt).deriv, hd_eq u hu, sub_self])
  exact fun u hu ↦ sub_eq_zero.mp (hzero u hu)

/-- Every solution of `IsQuadModeX0` agrees with `quadModeX0` and its first derivative on
$[0, 1]$ when $\tilde{k}_1 \neq 0$, $Y \in C^2(\mathbb{R})$, and $\Theta \in C^1(\mathbb{R})$. -/
theorem IsQuadModeX0.eq_quadModeX0 {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ X0 : ℝ → ℂ}
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0) (hkt1 : kt1 ≠ 0)
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      X0 u = quadModeX0 kt1 kt2 gt1 ωc nu Y Θ u ∧
        deriv X0 u = deriv (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) u := by
  have hsol : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ) :=
    quadModeX0_isQuadModeX0 hkt1 hY hΘ
  exact fun u hu ↦
    ⟨isQuadModeX0_unique hkt1 hX0 hsol u hu, isQuadModeX0_deriv_unique hkt1 hX0 hsol u hu⟩

private theorem star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- Uniqueness of the first derivative on $[0, 1]$ for solutions of `IsQuadModeX2` when
$\tilde{k}_1 \neq 0$, proved via the real part of the Dirichlet-Neumann energy identity. -/
theorem isQuadModeX2_deriv_unique {kt1 kt2 gt1 ωc nu : ℝ} (hkt1 : kt1 ≠ 0)
    {Y Θ X2 X2' : ℝ → ℂ}
    (h1 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (h2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2') :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv X2 u = deriv X2' u := by
  rcases h1 with ⟨hcd1, h01, hd1, hode1⟩
  rcases h2 with ⟨hcd2, h02, hd2, hode2⟩
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  let D : ℝ → ℂ := X2 - X2'
  have hD_cd : ContDiff ℝ 2 D := hcd1.sub hcd2
  have hD_diff : Differentiable ℝ D := hD_cd.differentiable (by decide)
  have hdD_diff : Differentiable ℝ (deriv D) := hD_cd.differentiable_deriv_two
  have hdD_cont : Continuous (deriv D) := hD_cd.continuous_deriv (by norm_num)
  have hd2D_cont : Continuous (deriv (deriv D)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hD_cd.continuous_iteratedDeriv 2 le_rfl
  let B : ℝ → ℂ := fun u ↦ star (D u) * deriv D u
  let F : ℝ → ℂ := fun u ↦ star (deriv D u) * deriv D u + star (D u) * deriv (deriv D) u
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    ((hdD_cont.star.mul hdD_cont).add
      (hD_diff.continuous.star.mul hd2D_cont)).intervalIntegrable 0 1
  have hB_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt B (F u) u :=
    fun u _ ↦ ((hD_diff u).hasDerivAt.star).mul (hdD_diff u).hasDerivAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hF_int
  have hD0 : D 0 = 0 := by simp [D, h01, h02]
  have hdD1 : deriv D 1 = 0 := by
    have hsub := ((hcd1.differentiable (by decide) 1).hasDerivAt.sub
      (hcd2.differentiable (by decide) 1).hasDerivAt).deriv
    change deriv D 1 = _ at hsub
    rw [hsub, hd1, hd2, sub_self]
  have hB_end : B 1 - B 0 = 0 := by simp [B, hD0, hdD1]
  rw [hB_end] at hint
  have hcongr : ∫ u in (0 : ℝ)..1, F u =
      ∫ u in (0 : ℝ)..1,
        (((Complex.normSq (deriv D u) : ℝ) : ℂ) +
          Complex.I * ((2 * ωc * gt1 / kt1 * Complex.normSq (D u) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hsub_ode : (kt1 : ℂ) * (iteratedDeriv 2 X2 u - iteratedDeriv 2 X2' u) =
        2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) * (X2 u - X2' u) := by
      linear_combination hode1 u hu - hode2 u hu
    have hd2_D : deriv (deriv D) u = iteratedDeriv 2 X2 u - iteratedDeriv 2 X2' u := by
      have hsub1 : deriv D = deriv X2 - deriv X2' :=
        funext fun s ↦ ((hcd1.differentiable (by decide) s).hasDerivAt.sub
          (hcd2.differentiable (by decide) s).hasDerivAt).deriv
      rw [hsub1, ((hcd1.differentiable_deriv_two u).hasDerivAt.sub
        (hcd2.differentiable_deriv_two u).hasDerivAt).deriv,
        iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hd2_eq : deriv (deriv D) u =
        (2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ)) * D u := by
      rw [hd2_D]
      apply mul_left_cancel₀ hkt1_c
      rw [hsub_ode]; dsimp only [D, Pi.sub_apply]; field_simp [hkt1_c]
    dsimp only [F]
    rw [star_mul_self_eq_normSq, hd2_eq,
      show star (D u) * (2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ) * D u) =
        (2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (kt1 : ℂ)) * (star (D u) * D u) by ring,
      star_mul_self_eq_normSq]
    push_cast
    ring
  rw [hcongr] at hint
  have hint_split : ∫ u in (0 : ℝ)..1,
        (((Complex.normSq (deriv D u) : ℝ) : ℂ) +
          Complex.I * ((2 * ωc * gt1 / kt1 * Complex.normSq (D u) : ℝ) : ℂ)) =
      ((∫ u in (0 : ℝ)..1, Complex.normSq (deriv D u) : ℝ) : ℂ) +
        Complex.I *
          ((∫ u in (0 : ℝ)..1, 2 * ωc * gt1 / kt1 * Complex.normSq (D u) : ℝ) : ℂ) := by
    have hi1 : IntervalIntegrable (fun u ↦ ((Complex.normSq (deriv D u) : ℝ) : ℂ))
        MeasureTheory.volume 0 1 :=
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hdD_cont)).intervalIntegrable
        0 1
    have hi2 : IntervalIntegrable
        (fun u ↦ Complex.I * ((2 * ωc * gt1 / kt1 * Complex.normSq (D u) : ℝ) : ℂ))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
        (Complex.continuous_normSq.comp hD_diff.continuous)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [hint_split] at hint
  have hre : ∫ u in (0 : ℝ)..1, Complex.normSq (deriv D u) = 0 := by
    have hre_eq := congrArg Complex.re hint
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, Complex.zero_re] at hre_eq
    exact hre_eq
  intro u hu
  have hdD_u : deriv D u = 0 := by
    by_contra hne
    have hnorm_cont : Continuous (fun s ↦ Complex.normSq (deriv D s)) :=
      Complex.continuous_normSq.comp hdD_cont
    have hpos := intervalIntegral.integral_pos zero_lt_one hnorm_cont.continuousOn
      (fun s _ ↦ Complex.normSq_nonneg _)
      ⟨u, hu, Complex.normSq_pos.mpr hne⟩
    linarith
  have hsub_u : deriv D u = deriv X2 u - deriv X2' u :=
    ((hcd1.differentiable (by decide) u).hasDerivAt.sub
      (hcd2.differentiable (by decide) u).hasDerivAt).deriv
  rw [hsub_u] at hdD_u
  exact sub_eq_zero.mp hdD_u

/-- Uniqueness on $[0, 1]$ for solutions of `IsQuadModeX2` when $\tilde{k}_1 \neq 0$. -/
theorem isQuadModeX2_unique {kt1 kt2 gt1 ωc nu : ℝ} (hkt1 : kt1 ≠ 0)
    {Y Θ X2 X2' : ℝ → ℂ}
    (h1 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (h2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2') :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, X2 u = X2' u := by
  have hd_eq := isQuadModeX2_deriv_unique hkt1 h1 h2
  have hX2_diff : Differentiable ℝ X2 := h1.1.differentiable (by decide)
  have hX2'_diff : Differentiable ℝ X2' := h2.1.differentiable (by decide)
  have hzero := eq_zero_on_Icc_of_deriv_eq_zero_of_zero (D := X2 - X2')
    (hX2_diff.sub hX2'_diff) (by simp [h1.2.1, h2.2.1])
    (fun u hu ↦ by
      rw [((hX2_diff u).hasDerivAt.sub (hX2'_diff u).hasDerivAt).deriv, hd_eq u hu, sub_self])
  exact fun u hu ↦ sub_eq_zero.mp (hzero u hu)

/-- Every solution of `IsQuadModeX2` agrees with `quadModeX2` and its first derivative on
$[0, 1]$ when $\tilde{k}_1 \neq 0$, $\tilde{\gamma}_1 \neq 0$, $\omega_c \neq 0$,
$Y \in C^2(\mathbb{R})$, and $\Theta \in C^1(\mathbb{R})$. -/
theorem IsQuadModeX2.eq_quadModeX2 {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ X2 : ℝ → ℂ}
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hωc : ωc ≠ 0)
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      X2 u = quadModeX2 kt1 kt2 gt1 ωc nu Y Θ u ∧
        deriv X2 u = deriv (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) u := by
  have hsol : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ) :=
    quadModeX2_isQuadModeX2 hkt1 hgt1 hωc hY hΘ
  exact fun u hu ↦
    ⟨isQuadModeX2_unique hkt1 hX2 hsol u hu, isQuadModeX2_deriv_unique hkt1 hX2 hsol u hu⟩

/-! ### 5. Stress Mode Shapes `quadStressP0`, `quadStressP2` and Closed-Form Identities -/

/-- Mean ($\omega = 0$) $\mathcal{O}(\epsilon^2)$ longitudinal stress mode shape
$P_0(u) = \tilde{k}_1 \left(X_0'(u) + \Theta^*(u)(Y'(u) - \nu \Theta(u)) +
\frac{1}{2} \nu |\Theta(u)|^2\right)$. -/
noncomputable def quadStressP0 (kt1 nu : ℝ) (Y Θ X0 : ℝ → ℂ) (u : ℝ) : ℂ :=
  (kt1 : ℂ) * (deriv X0 u + star (Θ u) * (deriv Y u - (nu : ℂ) * Θ u) +
    ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ u‖ ^ 2 : ℂ))

/-- Unapplied unfolding identity for `quadStressP0`. -/
theorem quadStressP0_def (kt1 nu : ℝ) (Y Θ X0 : ℝ → ℂ) :
    quadStressP0 kt1 nu Y Θ X0 = fun u ↦
      (kt1 : ℂ) * (deriv X0 u + star (Θ u) * (deriv Y u - (nu : ℂ) * Θ u) +
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ u‖ ^ 2 : ℂ)) := by rfl

@[simp, grind =]
theorem quadStressP0_apply (kt1 nu : ℝ) (Y Θ X0 : ℝ → ℂ) (u : ℝ) :
    quadStressP0 kt1 nu Y Θ X0 u =
      (kt1 : ℂ) * (deriv X0 u + star (Θ u) * (deriv Y u - (nu : ℂ) * Θ u) +
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ u‖ ^ 2 : ℂ)) := by rfl

/-- Second-harmonic ($2\omega_c$) $\mathcal{O}(\epsilon^2)$ longitudinal stress mode shape
$P_2(u) = \tilde{k}_1 \left(X_2'(u) + \Theta(u)(Y'(u) - \nu \Theta(u)) +
\frac{1}{2} \nu \Theta(u)^2\right)$. -/
noncomputable def quadStressP2 (kt1 nu : ℝ) (Y Θ X2 : ℝ → ℂ) (u : ℝ) : ℂ :=
  (kt1 : ℂ) * (deriv X2 u + Θ u * (deriv Y u - (nu : ℂ) * Θ u) +
    ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ u ^ 2)

/-- Unapplied unfolding identity for `quadStressP2`. -/
theorem quadStressP2_def (kt1 nu : ℝ) (Y Θ X2 : ℝ → ℂ) :
    quadStressP2 kt1 nu Y Θ X2 = fun u ↦
      (kt1 : ℂ) * (deriv X2 u + Θ u * (deriv Y u - (nu : ℂ) * Θ u) +
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ u ^ 2) := by rfl

@[simp, grind =]
theorem quadStressP2_apply (kt1 nu : ℝ) (Y Θ X2 : ℝ → ℂ) (u : ℝ) :
    quadStressP2 kt1 nu Y Θ X2 u =
      (kt1 : ℂ) * (deriv X2 u + Θ u * (deriv Y u - (nu : ℂ) * Θ u) +
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ u ^ 2) := by rfl

/-- Tip vanishing $P_0(1) = 0$ under the primal transverse tip boundary condition
$Y'(1) - \nu \Theta(1) = 0$ and the mean-mode tip boundary condition
$X_0'(1) = -\frac{1}{2} \nu |\Theta(1)|^2$. -/
theorem quadStressP0_one (kt1 nu : ℝ) {Y Θ X0 : ℝ → ℂ}
    (hdY1 : deriv Y 1 - (nu : ℂ) * Θ 1 = 0)
    (hdX0 : deriv X0 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ)) :
    quadStressP0 kt1 nu Y Θ X0 1 = 0 := by
  rw [quadStressP0_apply, hdY1, hdX0]; ring

/-- Tip vanishing $P_0(1) = 0$ for any solution of `IsQuadModeX0` when
$Y'(1) - \nu \Theta(1) = 0$. -/
theorem IsQuadModeX0.quadStressP0_one {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ X0 : ℝ → ℂ}
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hdY1 : deriv Y 1 - (nu : ℂ) * Θ 1 = 0) :
    quadStressP0 kt1 nu Y Θ X0 1 = 0 :=
  Papers.arxiv_2605_14702.quadStressP0_one kt1 nu hdY1 hX0.2.2.1

/-- Tip vanishing $P_2(1) = 0$ under the primal transverse tip boundary condition
$Y'(1) - \nu \Theta(1) = 0$ and the second-harmonic tip boundary condition
$X_2'(1) = -\frac{1}{2} \nu \Theta(1)^2$. -/
theorem quadStressP2_one (kt1 nu : ℝ) {Y Θ X2 : ℝ → ℂ}
    (hdY1 : deriv Y 1 - (nu : ℂ) * Θ 1 = 0)
    (hdX2 : deriv X2 1 = -((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ 1 ^ 2) :
    quadStressP2 kt1 nu Y Θ X2 1 = 0 := by
  rw [quadStressP2_apply, hdY1, hdX2]; ring

/-- Tip vanishing $P_2(1) = 0$ for any solution of `IsQuadModeX2` when
$Y'(1) - \nu \Theta(1) = 0$. -/
theorem IsQuadModeX2.quadStressP2_one {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ X2 : ℝ → ℂ}
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (hdY1 : deriv Y 1 - (nu : ℂ) * Θ 1 = 0) :
    quadStressP2 kt1 nu Y Θ X2 1 = 0 :=
  Papers.arxiv_2605_14702.quadStressP2_one kt1 nu hdY1 hX2.2.2.1

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- First-order longitudinal stress balance ODE on $[0, 1]$ for $P_2(u)$:
$P_2'(u) = i \omega_c \tilde{\gamma}_1 (2 X_2(u) + \Theta(u) Y(u)) +
\tilde{k}_2 \Theta'(u) (Y'(u) - \nu \Theta(u))$ when $Y \in C^2(\mathbb{R})$,
$\Theta \in C^1(\mathbb{R})$, and $X_2$ satisfies `IsQuadModeX2`. -/
theorem deriv_quadStressP2_on_Icc {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ X2 : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      deriv (quadStressP2 kt1 nu Y Θ X2) u =
        Complex.I * (ωc : ℂ) * (gt1 : ℂ) * (2 * X2 u + Θ u * Y u) +
          (kt2 : ℂ) * deriv Θ u * (deriv Y u - (nu : ℂ) * Θ u) := by
  rcases hX2 with ⟨hX2_cd, _, _, hode⟩
  have hfn : quadStressP2 kt1 nu Y Θ X2 =
      fun s ↦ (kt1 : ℂ) * (deriv X2 s + Θ s * deriv Y s -
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ s ^ 2) :=
    funext fun s ↦ by rw [quadStressP2_apply]; push_cast; ring
  intro u hu
  rw [hfn]
  have hdX2 : HasDerivAt (deriv X2) (iteratedDeriv 2 X2 u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hX2_cd.differentiable_deriv_two u).hasDerivAt
  have hdY : HasDerivAt (deriv Y) (iteratedDeriv 2 Y u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hY.differentiable_deriv_two u).hasDerivAt
  have hdΘ : HasDerivAt Θ (deriv Θ u) u := (hΘ.differentiable one_ne_zero u).hasDerivAt
  have hd_tot : HasDerivAt
      (fun s ↦ (kt1 : ℂ) * (deriv X2 s + Θ s * deriv Y s -
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * Θ s ^ 2)) _ u :=
    ((hdX2.add (hdΘ.mul hdY)).sub ((hdΘ.pow 2).const_mul (((1 / 2 : ℝ) : ℂ) * (nu : ℂ)))).const_mul
      (kt1 : ℂ)
  rw [hd_tot.deriv]
  have hode_u := hode u hu
  rw [quadForcingR2_apply] at hode_u
  push_cast at hode_u ⊢
  linear_combination hode_u

/-- First-order longitudinal stress balance ODE on $[0, 1]$ for $P_0(u)$ when
$Y \in C^2(\mathbb{R})$, $\Theta \in C^1(\mathbb{R})$, and $X_0$ satisfies `IsQuadModeX0`,
eliminating both $X_0''$ and $Y''$. -/
theorem deriv_quadStressP0_on_Icc {kt1 kt2 gt1 ωc nu : ℝ} {Y Θ X0 : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 1 Θ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      deriv (quadStressP0 kt1 nu Y Θ X0) u =
        Complex.I * (ωc : ℂ) * (gt1 : ℂ) * (star (Θ u) * Y u) +
          ((kt2 - kt1 : ℝ) : ℂ) * deriv Θ u * star (deriv Y u - (nu : ℂ) * Θ u) +
          (kt1 : ℂ) * (star (deriv Θ u) * deriv Y u -
            ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (star (deriv Θ u) * Θ u + star (Θ u) * deriv Θ u)) := by
  rcases hX0 with ⟨hX0_cd, _, _, hode⟩
  have hfn : quadStressP0 kt1 nu Y Θ X0 =
      fun s ↦ (kt1 : ℂ) * (deriv X0 s + star (Θ s) * deriv Y s -
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (star (Θ s) * Θ s)) :=
    funext fun s ↦ by rw [quadStressP0_apply, ← star_mul_self_eq_norm_sq (Θ s)]; push_cast; ring
  intro u hu
  rw [hfn]
  have hdX0 : HasDerivAt (deriv X0) (iteratedDeriv 2 X0 u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hX0_cd.differentiable_deriv_two u).hasDerivAt
  have hdY : HasDerivAt (deriv Y) (iteratedDeriv 2 Y u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hY.differentiable_deriv_two u).hasDerivAt
  have hdΘ : HasDerivAt Θ (deriv Θ u) u := (hΘ.differentiable one_ne_zero u).hasDerivAt
  have hd_tot : HasDerivAt
      (fun s ↦ (kt1 : ℂ) * (deriv X0 s + star (Θ s) * deriv Y s -
        ((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (star (Θ s) * Θ s))) _ u :=
    ((hdX0.add (hdΘ.star.mul hdY)).sub
      ((hdΘ.star.mul hdΘ).const_mul (((1 / 2 : ℝ) : ℂ) * (nu : ℂ)))).const_mul (kt1 : ℂ)
  rw [hd_tot.deriv]
  have hode_u := hode u hu
  rw [quadForcingR0_apply] at hode_u
  push_cast at hode_u ⊢
  linear_combination hode_u

/-- At shear-stretch isotropy ($\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$,
$\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$) and unit longitudinal drag ($\tilde{\gamma}_1 = 1$,
$\tilde{\gamma}_3 \neq 0$), for any critical primal eigenmode $(Y, \Theta)$ on $[0, 1]$ and any
solution $X_0$ of `IsQuadModeX0`,
$2\,\mathrm{Re}\,X_0'(u) = (1 - \nu) |\Theta(1)|^2 - |\Theta(u)|^2$ for all $u \in [0, 1]$. -/
theorem two_mul_deriv_quadModeX0_re_iso {κ gt3 nu Fc ωc : ℝ}
    (hκ : κ ≠ 0) (hgt3 : gt3 ≠ 0) (hnu : nu = 1 - Fc / κ)
    {Y Θ X0 : ℝ → ℂ}
    (hm : IsPrimalEigenmode κ κ 1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 κ κ 1 ωc nu Y Θ X0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      2 * (deriv X0 u).re = (1 - nu) * ‖Θ 1‖ ^ 2 - ‖Θ u‖ ^ 2 := by
  obtain ⟨_, hΘ, _, _, _, _, hode_m⟩ := (isPrimalEigenmode_iff hgt3 Y Θ).mp hm
  rcases hX0 with ⟨hX0_cd, _, hdX0_1, hode_X0⟩
  have hκ_c : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hmu : anisoMu κ nu Fc = κ := anisoMu_iso hκ hnu rfl
  let F : ℝ → ℂ := fun s ↦ deriv X0 s + star (deriv X0 s) + star (Θ s) * Θ s
  have hdX0_diff : Differentiable ℝ (deriv X0) := hX0_cd.differentiable_deriv_two
  have hΘ_diff : Differentiable ℝ Θ := hΘ.differentiable (by decide)
  intro u hu
  have hsub : Set.uIcc u (1 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hu.2]
    exact fun s hs ↦ ⟨hu.1.trans hs.1, hs.2⟩
  have hF_deriv : ∀ s ∈ Set.uIcc u (1 : ℝ), HasDerivAt F 0 s := by
    intro s hs
    have hs_Icc := hsub hs
    have hm1 := (hode_m s hs_Icc).1
    rw [hmu] at hm1
    have hR0_s : quadForcingR0 κ κ 1 ωc nu Y Θ s = -(κ : ℂ) * (star (Θ s) * deriv Θ s) := by
      rw [quadForcingR0_iso, Complex.ofReal_one]
      linear_combination -star (Θ s) * hm1
    have hX0_s : deriv (deriv X0) s = -(star (Θ s) * deriv Θ s) := by
      have heq : (κ : ℂ) * iteratedDeriv 2 X0 s = (κ : ℂ) * (-(star (Θ s) * deriv Θ s)) := by
        rw [hode_X0 s hs_Icc, hR0_s]; ring
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using mul_left_cancel₀ hκ_c heq
    have hdF := (((hdX0_diff s).hasDerivAt.add (hdX0_diff s).hasDerivAt.star).add
      ((hΘ_diff s).hasDerivAt.star.mul (hΘ_diff s).hasDerivAt))
    refine hdF.congr_deriv ?_
    rw [hX0_s]
    simp only [star_neg, star_mul, star_star]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (intervalIntegrable_const (c := (0 : ℂ)))
  rw [intervalIntegral.integral_zero] at hint
  have hFu_eq_F1 : F u = F 1 := (sub_eq_zero.mp hint.symm).symm
  have hc_half : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have hc_nu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  have hc_norm : star ((‖Θ 1‖ ^ 2 : ℂ)) = (‖Θ 1‖ ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow]; exact Complex.conj_ofReal _
  have hF1 : F 1 = ((1 - nu : ℝ) : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) := by
    dsimp only [F]
    rw [hdX0_1, star_mul_self_eq_norm_sq]
    simp only [star_mul, star_neg, hc_half, hc_nu, hc_norm]
    push_cast; ring
  have hFu_re : (F u).re = 2 * (deriv X0 u).re + ‖Θ u‖ ^ 2 := by
    dsimp only [F]
    rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]
    ring
  have hF1_re : (F 1).re = (1 - nu) * ‖Θ 1‖ ^ 2 := by
    rw [hF1, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre := congrArg Complex.re hFu_eq_F1
  rw [hFu_re, hF1_re] at hre
  linarith

private theorem ofReal_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

/-- Closed-form formula on $[0, 1]$ for $2\,\mathrm{Re}\,P_0(u)$ at shear-stretch isotropy
($\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$, $\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$) and unit
longitudinal drag ($\tilde{\gamma}_1 = 1$, $\tilde{\gamma}_3 \neq 0$) for any primal eigenmode
$(Y, \Theta)$ satisfying `IsPrimalEigenmode` and any solution $X_0$ of `IsQuadModeX0`. -/
theorem quadStressP0_re_iso_of_isPrimalEigenmode {κ gt3 nu Fc ωc : ℝ}
    (hκ : κ ≠ 0) (hgt3 : gt3 ≠ 0) (hnu : nu = 1 - Fc / κ)
    {Y Θ X0 : ℝ → ℂ}
    (hm : IsPrimalEigenmode κ κ 1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 κ κ 1 ωc nu Y Θ X0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      2 * (quadStressP0 κ nu Y Θ X0 u).re =
        κ * ((star (Θ u) * deriv Y u + Θ u * star (deriv Y u)).re - (1 + nu) * ‖Θ u‖ ^ 2) +
          Fc * ‖Θ 1‖ ^ 2 := by
  intro u hu
  have hdX0_re := two_mul_deriv_quadModeX0_re_iso hκ hgt3 hnu hm hX0 u hu
  have hP0_eq : quadStressP0 κ nu Y Θ X0 u =
      (κ : ℂ) * (deriv X0 u + star (Θ u) * deriv Y u -
        ((1 / 2 * nu * ‖Θ u‖ ^ 2 : ℝ) : ℂ)) := by
    rw [quadStressP0_apply]
    have hnorm := star_mul_self_eq_norm_sq (Θ u)
    push_cast at hnorm ⊢
    linear_combination -(κ : ℂ) * (nu : ℂ) * hnorm
  have hpair_re : 2 * (star (Θ u) * deriv Y u).re =
      (star (Θ u) * deriv Y u + Θ u * star (deriv Y u)).re := by
    have hst : Θ u * star (deriv Y u) = star (star (Θ u) * deriv Y u) := by
      simp [star_mul, mul_comm]
    rw [hst, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hFc : κ * (1 - nu) = Fc := by
    rw [hnu]; field_simp [hκ]; ring
  rw [hP0_eq, ofReal_mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  calc
    2 * (κ * ((deriv X0 u).re + (star (Θ u) * deriv Y u).re - 1 / 2 * nu * ‖Θ u‖ ^ 2))
      = κ * (2 * (deriv X0 u).re + 2 * (star (Θ u) * deriv Y u).re - nu * ‖Θ u‖ ^ 2) := by ring
    _ = κ * ((1 - nu) * ‖Θ 1‖ ^ 2 - ‖Θ u‖ ^ 2 +
          (star (Θ u) * deriv Y u + Θ u * star (deriv Y u)).re - nu * ‖Θ u‖ ^ 2) := by
        rw [hdX0_re, hpair_re]
    _ = κ * ((star (Θ u) * deriv Y u + Θ u * star (deriv Y u)).re - (1 + nu) * ‖Θ u‖ ^ 2) +
          (κ * (1 - nu)) * ‖Θ 1‖ ^ 2 := by ring
    _ = κ * ((star (Θ u) * deriv Y u + Θ u * star (deriv Y u)).re - (1 + nu) * ‖Θ u‖ ^ 2) +
          Fc * ‖Θ 1‖ ^ 2 := by rw [hFc]

/-- Closed-form formula on $[0, 1]$ for $2\,\mathrm{Re}\,P_0(u)$ at shear-stretch isotropy
($\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$, $\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$) and unit
longitudinal drag ($\tilde{\gamma}_1 = 1$, $\tilde{\gamma}_3 \neq 0$) for any global primal
eigenmode $(Y, \Theta)$ satisfying `IsGlobalPrimalEigenmode` and any solution $X_0$ of
`IsQuadModeX0`. -/
theorem quadStressP0_re_iso {κ gt3 nu Fc ωc : ℝ}
    (hκ : κ ≠ 0) (hgt3 : gt3 ≠ 0) (hnu : nu = 1 - Fc / κ)
    {Y Θ X0 : ℝ → ℂ}
    (hm : IsGlobalPrimalEigenmode κ κ 1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 κ κ 1 ωc nu Y Θ X0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      2 * (quadStressP0 κ nu Y Θ X0 u).re =
        κ * ((star (Θ u) * deriv Y u + Θ u * star (deriv Y u)).re - (1 + nu) * ‖Θ u‖ ^ 2) +
          Fc * ‖Θ 1‖ ^ 2 :=
  quadStressP0_re_iso_of_isPrimalEigenmode hκ hgt3 hnu hm.isPrimalEigenmode hX0

end Papers.arxiv_2605_14702
