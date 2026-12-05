module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri N. Berdinsky, "Henstock--Kurzweil
   Gauge Integral in the Non--Gaussian Regime: A Machine--Verified Construction",
   arXiv:2609.10793 (v1), https://arxiv.org/abs/2609.10793. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Non-Gaussian One-Mode Integrals and Coupling Smoothness

This module formalizes the one-dimensional anharmonic integral
`I(ω, j, λ) = ∫_ℝ exp(-(ω / 2) x² + j x - λ x⁴) dx` and its polynomial moments
`M_m(ω, j, λ) = ∫_ℝ x^m exp(-(ω / 2) x² + j x - λ x⁴) dx` for squared frequency `ω > 0`,
external source `j ∈ ℝ`, and quartic coupling `λ ≥ 0`, under standard Lean axioms.

Although the formal perturbative Taylor series in `λ` at `λ = 0` has zero radius of convergence,
dominated differentiation in the interior `(0, ∞)` together with a direct non-perturbative
remainder bound `0 ≤ e^{-u} - 1 + u ≤ u²` at `λ = 0` establishes `C^∞` regularity on the closed
half-line `[0, ∞)` and explicit moment formulas for all derivatives.

## Main declarations

* `Papers.«arxiv-2609.10793».oneModeWeight`: the one-mode non-Gaussian Boltzmann weight
  `exp(-(ω / 2) x² + j x - λ x⁴)`.
* `Papers.«arxiv-2609.10793».nonGaussianOneModeIntegral`: the one-mode integral `I(ω, j, λ)`.
* `Papers.«arxiv-2609.10793».oneModeMoment`: the polynomial moments `M_m(ω, j, λ)`.
* `Papers.«arxiv-2609.10793».integrable_pow_mul_oneModeWeight`,
  `Papers.«arxiv-2609.10793».nonGaussianOneModeFinite`: absolute integrability of all polynomial
  moments and finiteness of `I(ω, j, λ)` for `ω > 0` and `λ ≥ 0`.
* `Papers.«arxiv-2609.10793».nonGaussianOneModePos`,
  `Papers.«arxiv-2609.10793».nonGaussianOneModeStrictAntiOn`,
  `Papers.«arxiv-2609.10793».nonGaussianOneModeAntitone`,
  `Papers.«arxiv-2609.10793».nonGaussianOneModeFreeValue`: strict positivity, monotonicity in
  `λ ≥ 0`, and closed-form Gaussian evaluation at `λ = 0`.
* `Papers.«arxiv-2609.10793».hasDerivAt_oneModeMoment`,
  `Papers.«arxiv-2609.10793».iteratedDeriv_oneModeMoment`,
  `Papers.«arxiv-2609.10793».iteratedDeriv_nonGaussianOneModeIntegral`,
  `Papers.«arxiv-2609.10793».nonGaussianOneModeSmooth`: interior differentiation under the
  integral sign, explicit `k`-th coupling derivatives `(-1)^k M_{4k}(ω, j, λ)`, and `C^∞`
  smoothness on `(0, ∞)`.
* `Papers.«arxiv-2609.10793».hasDerivWithinAt_oneModeMoment_zero`,
  `Papers.«arxiv-2609.10793».nonGaussianOneModeDifferentiable`,
  `Papers.«arxiv-2609.10793».nonGaussianOneModeDerivAtZero`,
  `Papers.«arxiv-2609.10793».contDiffOn_Ici_oneModeMoment`: one-sided coupling derivatives at
  `λ = 0` and `C^∞` smoothness on `[0, ∞)`.
* `Papers.«arxiv-2609.10793».oneModeMoment_even_free`,
  `Papers.«arxiv-2609.10793».nonGaussianOneMode_partition_firstOrder_bounds`: closed-form free
  Gaussian even moments and the quantitative two-sided first-order partition-function estimate
  `0 ≤ I(1, 0, λ) - √(2π)(1 - 3λ) ≤ 105 √(2π) λ²`.

## Source correspondence

* `HkNonGaussian_en.tex` (`arXiv:2609.10793v1`), Section 3
  (`\label{sec:onemode}`):
  - `\eqref{eq:onemode}`, `\eqref{eq:moments}`: `oneModeWeight`, `nonGaussianOneModeIntegral`,
    `oneModeMoment`.
  - Theorem 3.1 (`\label{thm:finite}`): `integrable_pow_mul_oneModeWeight`,
    `integrable_abs_pow_mul_oneModeWeight`, `nonGaussianOneModeFinite`.
  - Proposition 3.2 (`\label{prop:posmono}`): `nonGaussianOneModePos`,
    `nonGaussianOneModeStrictAntiOn`, `nonGaussianOneModeAntitone`,
    `nonGaussianOneModeFreeValue`.
  - Theorem 3.3(1) (`\label{thm:diff}`): `hasDerivAt_oneModeMoment`,
    `hasDerivAt_nonGaussianOneModeIntegral`.
  - Theorem 3.3(2) (`\label{thm:diff}`): `iteratedDeriv_oneModeMoment`,
    `iteratedDeriv_nonGaussianOneModeIntegral`, `nonGaussianOneModeSmooth`,
    `contDiffOn_nonGaussianOneModeIntegral`.
  - Theorem 3.3(3) & `\eqref{eq:derzero}` (`\label{thm:diff}`):
    `hasDerivWithinAt_oneModeMoment_zero`, `hasDerivWithinAt_oneModeIntegral_zero`,
    `hasDerivWithinAt_oneModeMoment`, `nonGaussianOneModeDifferentiable`,
    `nonGaussianOneModeDerivAtZero`, `contDiffOn_Ici_oneModeMoment`.
  - Example 3.5: `oneModeMoment_even_free`, `oneModeMoment_two_free`,
    `oneModeMoment_four_free`, `oneModeMoment_six_free`, `oneModeMoment_eight_free`,
    `nonGaussianOneMode_partition_firstOrder_bounds`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_10793

open MeasureTheory Set Filter
open scoped ContDiff Topology

/-! ### 1. One-mode Boltzmann weight, integral, and moments -/

/-- The one-mode non-Gaussian Boltzmann weight
`w_{ω, j, λ}(x) = exp(-(ω / 2) x² + j x - λ x⁴)`. -/
def oneModeWeight (om j lam x : ℝ) : ℝ :=
  Real.exp (-(om / 2) * x ^ 2 + j * x - lam * x ^ 4)

/-- Explicit exponential formula for `oneModeWeight`. -/
theorem oneModeWeight_def (om j lam x : ℝ) :
    oneModeWeight om j lam x = Real.exp (-(om / 2) * x ^ 2 + j * x - lam * x ^ 4) := by rfl

@[simp]
theorem oneModeWeight_zero_lam (om j x : ℝ) :
    oneModeWeight om j 0 x = Real.exp (-(om / 2) * x ^ 2 + j * x) := by
  simp [oneModeWeight_def]

/-- Evaluation of `oneModeWeight` at zero quartic coupling `λ = 0`. -/
theorem oneModeWeight_zero (om j x : ℝ) :
    oneModeWeight om j 0 x = Real.exp (-(om / 2) * x ^ 2 + j * x) :=
  oneModeWeight_zero_lam om j x

@[simp]
theorem oneModeWeight_at_zero (om j lam : ℝ) :
    oneModeWeight om j lam 0 = 1 := by simp [oneModeWeight_def]

@[simp]
theorem oneModeWeight_pos (om j lam x : ℝ) : 0 < oneModeWeight om j lam x := by
  rw [oneModeWeight_def]; exact Real.exp_pos _

@[simp]
theorem oneModeWeight_nonneg (om j lam x : ℝ) : 0 ≤ oneModeWeight om j lam x :=
  (oneModeWeight_pos om j lam x).le

/-- Increasing the quartic coupling `λ` decreases `oneModeWeight` pointwise. -/
theorem oneModeWeight_antitone (om j x : ℝ) {l₁ l₂ : ℝ} (h : l₁ ≤ l₂) :
    oneModeWeight om j l₂ x ≤ oneModeWeight om j l₁ x := by
  rw [oneModeWeight_def, oneModeWeight_def]
  apply Real.exp_le_exp.2
  have hx : (0 : ℝ) ≤ x ^ 4 := by positivity
  nlinarith

/-- Decomposition `w_{ω, j, λ}(x) = exp(-λ x⁴) w_{ω, j, 0}(x)` separating the quartic factor
from the Gaussian factor. -/
theorem oneModeWeight_eq_exp_mul_zero (om j lam x : ℝ) :
    oneModeWeight om j lam x = Real.exp (-(lam * x ^ 4)) * oneModeWeight om j 0 x := by
  rw [oneModeWeight_def, oneModeWeight_zero_lam, ← Real.exp_add]; ring_nf

/-- Continuity of the one-mode weight `x ↦ w_{ω, j, λ}(x)`. -/
theorem continuous_oneModeWeight (om j lam : ℝ) : Continuous (oneModeWeight om j lam) := by
  change Continuous fun x ↦ Real.exp (-(om / 2) * x ^ 2 + j * x - lam * x ^ 4)
  fun_prop

/-- The one-mode non-Gaussian integral
`I(ω, j, λ) = ∫ x : ℝ, exp(-(ω / 2) x² + j x - λ x⁴)`. -/
def nonGaussianOneModeIntegral (om j lam : ℝ) : ℝ :=
  ∫ x : ℝ, oneModeWeight om j lam x

/-- Integral representation of `nonGaussianOneModeIntegral` in terms of `oneModeWeight`. -/
theorem nonGaussianOneModeIntegral_def (om j lam : ℝ) :
    nonGaussianOneModeIntegral om j lam = ∫ x : ℝ, oneModeWeight om j lam x := by rfl

/-- Explicit exponential integral representation of `nonGaussianOneModeIntegral`. -/
theorem nonGaussianOneModeIntegral_eq_integral_exp (om j lam : ℝ) :
    nonGaussianOneModeIntegral om j lam =
      ∫ x : ℝ, Real.exp (-(om / 2) * x ^ 2 + j * x - lam * x ^ 4) := by rfl

/-- The `m`-th polynomial moment of the one-mode non-Gaussian weight,
`M_m(ω, j, λ) = ∫ x : ℝ, x^m exp(-(ω / 2) x² + j x - λ x⁴)`. -/
def oneModeMoment (om j lam : ℝ) (m : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ m * oneModeWeight om j lam x

/-- Integral representation of `oneModeMoment` in terms of `oneModeWeight`. -/
theorem oneModeMoment_def (om j lam : ℝ) (m : ℕ) :
    oneModeMoment om j lam m = ∫ x : ℝ, x ^ m * oneModeWeight om j lam x := by rfl

/-- Explicit exponential integral representation of `oneModeMoment`. -/
theorem oneModeMoment_eq_integral_exp (om j lam : ℝ) (m : ℕ) :
    oneModeMoment om j lam m =
      ∫ x : ℝ, x ^ m * Real.exp (-(om / 2) * x ^ 2 + j * x - lam * x ^ 4) := by rfl

@[simp]
theorem oneModeMoment_zero (om j lam : ℝ) :
    oneModeMoment om j lam 0 = nonGaussianOneModeIntegral om j lam := by
  simp [oneModeMoment_def, nonGaussianOneModeIntegral_def]

/-- Alias identifying the zeroth moment `M_0(ω, j, λ)` with `I(ω, j, λ)`. -/
theorem oneModeMoment_zero_eq (om j lam : ℝ) :
    oneModeMoment om j lam 0 = nonGaussianOneModeIntegral om j lam :=
  oneModeMoment_zero om j lam

/-- At vanishing external source `j = 0`, every odd moment `M_{2k + 1}(ω, 0, λ)` vanishes by odd
reflection symmetry `x ↦ -x`. -/
theorem oneModeMoment_odd_zero_source (om lam : ℝ) (k : ℕ) :
    oneModeMoment om 0 lam (2 * k + 1) = 0 := by
  rw [oneModeMoment_def]
  have hodd : ∀ x : ℝ,
      (-x) ^ (2 * k + 1) * oneModeWeight om 0 lam (-x) =
        -(x ^ (2 * k + 1) * oneModeWeight om 0 lam x) := by
    intro x
    have hpow : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) :=
       Odd.neg_pow ⟨k, rfl⟩ x
    have hw : oneModeWeight om 0 lam (-x) = oneModeWeight om 0 lam x := by
      rw [oneModeWeight_def, oneModeWeight_def]
      congr 1
      ring
    rw [hpow, hw, neg_mul]
  have hsymm : (∫ x : ℝ, x ^ (2 * k + 1) * oneModeWeight om 0 lam x) =
      -(∫ x : ℝ, x ^ (2 * k + 1) * oneModeWeight om 0 lam x) := by
    calc (∫ x : ℝ, x ^ (2 * k + 1) * oneModeWeight om 0 lam x)
        = ∫ x : ℝ, (-x) ^ (2 * k + 1) * oneModeWeight om 0 lam (-x) := by
          rw [← integral_neg_eq_self]
      _ = ∫ x : ℝ, -(x ^ (2 * k + 1) * oneModeWeight om 0 lam x) :=
          integral_congr_ae (Eventually.of_forall hodd)
      _ = -(∫ x : ℝ, x ^ (2 * k + 1) * oneModeWeight om 0 lam x) :=
          integral_neg _
  linarith

/-! ### 2. Finiteness, positivity, monotonicity, and Gaussian evaluation -/

private lemma quadratic_le (om j x : ℝ) (hom : 0 < om) :
    -(om / 2) * x ^ 2 + j * x ≤ j ^ 2 / om - (om / 4) * x ^ 2 := by
  have hne : om ≠ 0 := ne_of_gt hom
  have key : j ^ 2 / om - (om / 4) * x ^ 2 - (-(om / 2) * x ^ 2 + j * x) =
      (om / 4) * (x - 2 * j / om) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg (x - 2 * j / om), hom.le]

private lemma abs_pow_le_one_add (x : ℝ) (k : ℕ) : |x| ^ k ≤ 1 + x ^ (2 * k) := by
  have h2 : (0 : ℝ) ≤ x ^ (2 * k) := by
    rw [pow_mul]
    positivity
  rcases le_or_gt |x| 1 with h | h
  · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    linarith
  · have hle : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ h.le (by omega)
    have heq : |x| ^ (2 * k) = x ^ (2 * k) := by
      rw [← abs_pow, abs_of_nonneg h2]
    rw [heq] at hle
    linarith

/-- For `ω > 0`, `j ∈ ℝ`, `λ ≥ 0`, and `k ∈ ℕ`, the polynomial-weighted one-mode integrand
`x ↦ x^k w_{ω, j, λ}(x)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_oneModeWeight (om j lam : ℝ) (hom : 0 < om) (hlam : 0 ≤ lam)
    (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k * oneModeWeight om j lam x) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k * oneModeWeight om j lam x) volume :=
    ((continuous_pow k).mul (continuous_oneModeWeight om j lam)).aestronglyMeasurable
  have hb : (0 : ℝ) < om / 4 := by positivity
  have hs : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hint : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-(om / 4) * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq hb hs
    have heq : (fun x : ℝ ↦ x ^ (((2 * k : ℕ)) : ℝ) * Real.exp (-(om / 4) * x ^ 2)) =
        fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-(om / 4) * x ^ 2) := by
      funext x
      rw [Real.rpow_natCast]
    rwa [heq] at h
  have hint0 : Integrable (fun x : ℝ ↦ Real.exp (-(om / 4) * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hdom : Integrable
      (fun x : ℝ ↦ Real.exp (j ^ 2 / om) *
        (Real.exp (-(om / 4) * x ^ 2) + x ^ (2 * k) * Real.exp (-(om / 4) * x ^ 2))) :=
    (hint0.add hint).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  have hw : oneModeWeight om j lam x ≤ Real.exp (j ^ 2 / om) * Real.exp (-(om / 4) * x ^ 2) := by
    rw [oneModeWeight_def, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h4 : (0 : ℝ) ≤ lam * x ^ 4 := by positivity
    have hq := quadratic_le om j x hom
    linarith
  have habs : ‖x ^ k * oneModeWeight om j lam x‖ = |x| ^ k * oneModeWeight om j lam x := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_pos (oneModeWeight_pos om j lam x)]
  rw [habs]
  calc |x| ^ k * oneModeWeight om j lam x
      ≤ |x| ^ k * (Real.exp (j ^ 2 / om) * Real.exp (-(om / 4) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ (1 + x ^ (2 * k)) * (Real.exp (j ^ 2 / om) * Real.exp (-(om / 4) * x ^ 2)) :=
        mul_le_mul_of_nonneg_right (abs_pow_le_one_add x k) (by positivity)
    _ = Real.exp (j ^ 2 / om) *
          (Real.exp (-(om / 4) * x ^ 2) + x ^ (2 * k) * Real.exp (-(om / 4) * x ^ 2)) := by
        ring

/-- For `ω > 0`, `j ∈ ℝ`, `λ ≥ 0`, and `k ∈ ℕ`, the absolute-moment integrand
`x ↦ |x|^k w_{ω, j, λ}(x)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_oneModeWeight (om j lam : ℝ) (hom : 0 < om) (hlam : 0 ≤ lam)
    (k : ℕ) : Integrable (fun x : ℝ ↦ |x| ^ k * oneModeWeight om j lam x) := by
  have h := (integrable_pow_mul_oneModeWeight om j lam hom hlam k).norm
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
    abs_of_pos (oneModeWeight_pos om j lam x)]

/-- For `ω > 0` and `λ ≥ 0`, the one-mode non-Gaussian weight `w_{ω, j, λ}` is integrable
on `ℝ`. -/
theorem nonGaussianOneModeFinite (om j lam : ℝ) (hom : 0 < om) (hlam : 0 ≤ lam) :
    Integrable (oneModeWeight om j lam) := by
  simpa using integrable_pow_mul_oneModeWeight om j lam hom hlam 0

/-- For `ω > 0` and `λ ≥ 0`, every even moment `M_{2k}(ω, j, λ)` is strictly positive. -/
theorem oneModeMoment_even_pos (om j lam : ℝ) (hom : 0 < om) (hlam : 0 ≤ lam) (k : ℕ) :
    0 < oneModeMoment om j lam (2 * k) := by
  rw [oneModeMoment_def]
  have hint := integrable_pow_mul_oneModeWeight om j lam hom hlam (2 * k)
  have hnn : ∀ x : ℝ, 0 ≤ x ^ (2 * k) * oneModeWeight om j lam x := by
    intro x
    have hx : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
    exact mul_nonneg hx (oneModeWeight_nonneg om j lam x)
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hcont : Continuous (fun x : ℝ ↦ x ^ (2 * k) * oneModeWeight om j lam x) :=
    (continuous_pow (2 * k)).mul (continuous_oneModeWeight om j lam)
  have hmem : (1 : ℝ) ∈
      Function.support (fun x : ℝ ↦ x ^ (2 * k) * oneModeWeight om j lam x) := by
    simp [Function.mem_support, ne_of_gt (oneModeWeight_pos om j lam 1)]
  exact hcont.isOpen_support.measure_pos volume ⟨1, hmem⟩

/-- For `ω > 0` and `λ ≥ 0`, the one-mode integral `I(ω, j, λ)` is strictly positive. -/
theorem nonGaussianOneModePos (om j lam : ℝ) (hom : 0 < om) (hlam : 0 ≤ lam) :
    0 < nonGaussianOneModeIntegral om j lam := by
  have h := oneModeMoment_even_pos om j lam hom hlam 0
  simpa using h

/-- On `[0, ∞)`, the one-mode integral `λ ↦ I(ω, j, λ)` is strictly decreasing in the quartic
coupling. -/
theorem nonGaussianOneModeStrictAntiOn (om j : ℝ) (hom : 0 < om) :
    StrictAntiOn (fun lam : ℝ ↦ nonGaussianOneModeIntegral om j lam) (Ici 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  have hint₁ := nonGaussianOneModeFinite om j l₁ hom hl₁
  have hint₂ := nonGaussianOneModeFinite om j l₂ hom hl₂
  dsimp only
  rw [nonGaussianOneModeIntegral_def, nonGaussianOneModeIntegral_def, ← sub_pos,
    ← integral_sub hint₁ hint₂]
  have hnn : ∀ x : ℝ, 0 ≤ oneModeWeight om j l₁ x - oneModeWeight om j l₂ x := fun x ↦
    sub_nonneg.mpr (oneModeWeight_antitone om j x hlt.le)
  rw [integral_pos_iff_support_of_nonneg hnn (hint₁.sub hint₂)]
  have hcont : Continuous (fun x : ℝ ↦ oneModeWeight om j l₁ x - oneModeWeight om j l₂ x) :=
    (continuous_oneModeWeight om j l₁).sub (continuous_oneModeWeight om j l₂)
  have hlt1 : oneModeWeight om j l₂ 1 < oneModeWeight om j l₁ 1 := by
    rw [oneModeWeight_def, oneModeWeight_def]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hmem : (1 : ℝ) ∈
      Function.support (fun x : ℝ ↦ oneModeWeight om j l₁ x - oneModeWeight om j l₂ x) :=
    Function.mem_support.mpr (sub_ne_zero.mpr (ne_of_gt hlt1))
  exact hcont.isOpen_support.measure_pos volume ⟨1, hmem⟩

/-- For `ω > 0` and `0 ≤ λ₁ ≤ λ₂`, turning up the quartic coupling decreases `I(ω, j, λ)`. -/
theorem nonGaussianOneModeAntitone (om j : ℝ) (hom : 0 < om) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h : l₁ ≤ l₂) :
    nonGaussianOneModeIntegral om j l₂ ≤ nonGaussianOneModeIntegral om j l₁ :=
  (nonGaussianOneModeStrictAntiOn om j hom).antitoneOn h₁ (h₁.trans h) h

/-- Closed-form Gaussian value of the one-mode integral at zero quartic coupling:
`I(ω, j, 0) = √(2π / ω) exp(j² / (2ω))` for `ω > 0`. -/
theorem nonGaussianOneModeFreeValue (om j : ℝ) (hom : 0 < om) :
    nonGaussianOneModeIntegral om j 0 =
      Real.sqrt (2 * Real.pi / om) * Real.exp (j ^ 2 / (2 * om)) := by
  have hne : om ≠ 0 := ne_of_gt hom
  have h1 : ∀ x : ℝ,
      oneModeWeight om j 0 x =
        Real.exp (j ^ 2 / (2 * om)) * Real.exp (-(om / 2) * (x - j / om) ^ 2) := by
    intro x
    rw [oneModeWeight_zero_lam, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [nonGaussianOneModeIntegral_def, integral_congr_ae (Eventually.of_forall h1),
    integral_const_mul]
  have h2 : (∫ x : ℝ, Real.exp (-(om / 2) * (x - j / om) ^ 2)) =
      ∫ x : ℝ, Real.exp (-(om / 2) * x ^ 2) :=
    integral_sub_right_eq_self (fun x ↦ Real.exp (-(om / 2) * x ^ 2)) (j / om)
  rw [h2, integral_gaussian, show Real.pi / (om / 2) = 2 * Real.pi / om by field_simp]
  ring

/-! ### 3. Smoothness in the coupling without Taylor series -/

private lemma exp_neg_sub_one_add_le (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) - 1 + u ≤ u ^ 2 := by
  have h1 : (1 : ℝ) + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : (0 : ℝ) < 1 + u := by linarith
  have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + u) ≤ 1 - u + u ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma exp_neg_sub_one_add_nonneg (u : ℝ) :
    0 ≤ Real.exp (-u) - 1 + u := by
  have h := Real.add_one_le_exp (-u)
  linarith

/-- For `ω > 0`, `m ∈ ℕ`, and interior coupling `λ > 0`, the moment `λ ↦ M_m(ω, j, λ)` is
differentiable at `λ` with derivative `-M_{m + 4}(ω, j, λ)`. -/
theorem hasDerivAt_oneModeMoment (om j : ℝ) (hom : 0 < om) (m : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ oneModeMoment om j l m) (-oneModeMoment om j lam (m + 4)) lam := by
  have hhalf : 0 ≤ lam / 2 := by linarith
  have hbound_int : Integrable
      (fun x : ℝ ↦ x ^ 4 * oneModeWeight om j (lam / 2) x +
        x ^ (2 * m + 4) * oneModeWeight om j (lam / 2) x) :=
    (integrable_pow_mul_oneModeWeight om j (lam / 2) hom hhalf 4).add
      (integrable_pow_mul_oneModeWeight om j (lam / 2) hom hhalf (2 * m + 4))
  have hmeas : ∀ᶠ l in 𝓝 lam,
      AEStronglyMeasurable (fun x : ℝ ↦ x ^ m * oneModeWeight om j l x) volume := by
    filter_upwards with l
    exact ((continuous_pow m).mul (continuous_oneModeWeight om j l)).aestronglyMeasurable
  have hFint : Integrable (fun x : ℝ ↦ x ^ m * oneModeWeight om j lam x) volume :=
    integrable_pow_mul_oneModeWeight om j lam hom hlam.le m
  have hF'meas : AEStronglyMeasurable
      (fun x : ℝ ↦ -(x ^ (m + 4) * oneModeWeight om j lam x)) volume :=
    (((continuous_pow (m + 4)).mul (continuous_oneModeWeight om j lam)).neg).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(volume : Measure ℝ), ∀ l ∈ Metric.ball lam (lam / 2),
      ‖-(x ^ (m + 4) * oneModeWeight om j l x)‖ ≤
        x ^ 4 * oneModeWeight om j (lam / 2) x +
          x ^ (2 * m + 4) * oneModeWeight om j (lam / 2) x := by
    filter_upwards with x l hl
    have hl2 : lam / 2 ≤ l := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hl
      linarith [hl.1]
    have hw : oneModeWeight om j l x ≤ oneModeWeight om j (lam / 2) x :=
      oneModeWeight_antitone om j x hl2
    have habs4 : |x| ^ 4 = x ^ 4 := by
      rw [← abs_pow]
      exact abs_of_nonneg (by positivity)
    have hnorm : ‖-(x ^ (m + 4) * oneModeWeight om j l x)‖ =
        |x| ^ m * x ^ 4 * oneModeWeight om j l x := by
      rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        abs_of_pos (oneModeWeight_pos om j l x), pow_add, habs4]
    rw [hnorm]
    have h1 : |x| ^ m * x ^ 4 * oneModeWeight om j l x ≤
        |x| ^ m * x ^ 4 * oneModeWeight om j (lam / 2) x :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    have h3 : |x| ^ m * x ^ 4 * oneModeWeight om j (lam / 2) x ≤
        (1 + x ^ (2 * m)) * x ^ 4 * oneModeWeight om j (lam / 2) x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_pow_le_one_add x m) (by positivity))
        (oneModeWeight_nonneg om j (lam / 2) x)
    refine (h1.trans h3).trans_eq ?_
    rw [pow_add]
    ring
  have h_diff : ∀ᵐ x ∂(volume : Measure ℝ), ∀ l ∈ Metric.ball lam (lam / 2),
      HasDerivAt (fun l ↦ x ^ m * oneModeWeight om j l x)
        (-(x ^ (m + 4) * oneModeWeight om j l x)) l := by
    filter_upwards with x l _
    have h0 : HasDerivAt (fun l : ℝ ↦ l * x ^ 4) (x ^ 4) l := by
      simpa using (hasDerivAt_id l).mul_const (x ^ 4)
    have hg : HasDerivAt (fun l : ℝ ↦ -(om / 2) * x ^ 2 + j * x - l * x ^ 4) (-x ^ 4) l :=
      h0.const_sub (-(om / 2) * x ^ 2 + j * x)
    have hres := hg.exp.const_mul (x ^ m)
    have heqfn : (fun l ↦ x ^ m * oneModeWeight om j l x) =
        fun l ↦ x ^ m * Real.exp (-(om / 2) * x ^ 2 + j * x - l * x ^ 4) := rfl
    rw [heqfn, oneModeWeight_def]
    convert hres using 1
    rw [pow_add]
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds lam (by linarith : (0 : ℝ) < lam / 2))
    hmeas hFint hF'meas h_bound hbound_int h_diff
  have h2 := hmain.2
  rw [integral_neg] at h2
  exact h2

/-- For `ω > 0` and interior coupling `λ > 0`, the one-mode integral `λ ↦ I(ω, j, λ)` is
differentiable at `λ` with derivative `-M_4(ω, j, λ)`. -/
theorem hasDerivAt_nonGaussianOneModeIntegral (om j : ℝ) (hom : 0 < om) {lam : ℝ}
    (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ nonGaussianOneModeIntegral om j l) (-oneModeMoment om j lam 4) lam := by
  simpa using hasDerivAt_oneModeMoment om j hom 0 hlam

/-- For `ω > 0`, `m, k ∈ ℕ`, and interior coupling `λ > 0`, the `k`-th coupling derivative of
`M_m(ω, j, λ)` equals `(-1)^k M_{m + 4k}(ω, j, λ)`. -/
theorem iteratedDeriv_oneModeMoment (om j : ℝ) (hom : 0 < om) (m k : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    iteratedDeriv k (fun l ↦ oneModeMoment om j l m) lam =
      (-1 : ℝ) ^ k * oneModeMoment om j lam (m + 4 * k) := by
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun l ↦ oneModeMoment om j l m) =ᶠ[𝓝 lam]
        fun l ↦ (-1 : ℝ) ^ k * oneModeMoment om j l (m + 4 * k) := by
      filter_upwards [isOpen_Ioi.mem_nhds hlam] with l hl
      exact ih hl
    rw [heq.deriv_eq,
      ((hasDerivAt_oneModeMoment om j hom (m + 4 * k) hlam).const_mul ((-1 : ℝ) ^ k)).deriv]
    have hidx : m + 4 * k + 4 = m + 4 * (k + 1) := by omega
    rw [hidx, pow_succ]
    ring

/-- For `ω > 0`, `k ∈ ℕ`, and interior coupling `λ > 0`, the `k`-th coupling derivative of the
one-mode integral `I(ω, j, λ)` equals `(-1)^k M_{4k}(ω, j, λ)`. -/
theorem iteratedDeriv_nonGaussianOneModeIntegral (om j : ℝ) (hom : 0 < om) (k : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    iteratedDeriv k (fun l ↦ nonGaussianOneModeIntegral om j l) lam =
      (-1 : ℝ) ^ k * oneModeMoment om j lam (4 * k) := by
  simpa using iteratedDeriv_oneModeMoment om j hom 0 k hlam

private lemma contDiffOn_oneModeMoment_nat (om j : ℝ) (hom : 0 < om) (n : ℕ) :
    ∀ m : ℕ, ContDiffOn ℝ n (fun l ↦ oneModeMoment om j l m) (Ioi 0) := by
  induction n with
  | zero =>
    intro m
    have h0 : ContDiffOn ℝ 0 (fun l ↦ oneModeMoment om j l m) (Ioi 0) :=
      contDiffOn_zero.mpr fun l hl ↦
        (hasDerivAt_oneModeMoment om j hom m hl).continuousAt.continuousWithinAt
    simpa using h0
  | succ n ih =>
    intro m
    have hdiff : DifferentiableOn ℝ (fun l ↦ oneModeMoment om j l m) (Ioi 0) := fun l hl ↦
      (hasDerivAt_oneModeMoment om j hom m hl).differentiableAt.differentiableWithinAt
    have hd : ContDiffOn ℝ n (deriv (fun l ↦ oneModeMoment om j l m)) (Ioi 0) :=
      ContDiffOn.congr (ih (m + 4)).neg
        (fun l hl ↦ (hasDerivAt_oneModeMoment om j hom m hl).deriv)
    exact (contDiffOn_succ_iff_deriv_of_isOpen (n := (n : WithTop ℕ∞)) isOpen_Ioi).mpr
      ⟨hdiff, by simp, hd⟩

/-- For `ω > 0` and every `m ∈ ℕ`, the moment `λ ↦ M_m(ω, j, λ)` is smooth (`C^∞`) on `(0, ∞)`. -/
theorem nonGaussianOneModeSmooth (om j : ℝ) (hom : 0 < om) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun l ↦ oneModeMoment om j l m) (Ioi 0) :=
  contDiffOn_infty.mpr fun n ↦ contDiffOn_oneModeMoment_nat om j hom n m

/-- For `ω > 0`, the one-mode integral `λ ↦ I(ω, j, λ)` is smooth (`C^∞`) on `(0, ∞)`. -/
theorem contDiffOn_nonGaussianOneModeIntegral (om j : ℝ) (hom : 0 < om) :
    ContDiffOn ℝ ∞ (fun l ↦ nonGaussianOneModeIntegral om j l) (Ioi 0) := by
  simpa using nonGaussianOneModeSmooth om j hom 0

/-- At the boundary point `λ = 0`, every moment `λ ↦ M_m(ω, j, λ)` (`ω > 0`) admits a right
derivative on `[0, ∞)` equal to `-M_{m + 4}(ω, j, 0)`. -/
theorem hasDerivWithinAt_oneModeMoment_zero (om j : ℝ) (hom : 0 < om) (m : ℕ) :
    HasDerivWithinAt (fun l ↦ oneModeMoment om j l m)
      (-oneModeMoment om j 0 (m + 4)) (Ici 0) 0 := by
  set f : ℝ → ℝ := fun l ↦ oneModeMoment om j l m with hf
  set C : ℝ := ∫ x : ℝ, |x| ^ (m + 8) * oneModeWeight om j 0 x with hC
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ l : ℝ, 0 < l → ‖slope f 0 l - (-oneModeMoment om j 0 (m + 4))‖ ≤ l * C := by
    intro l hl
    have hint_l := integrable_pow_mul_oneModeWeight om j l hom hl.le m
    have hint_0 := integrable_pow_mul_oneModeWeight om j 0 hom le_rfl m
    have hint_m4 := integrable_pow_mul_oneModeWeight om j 0 hom le_rfl (m + 4)
    have hint_abs := integrable_abs_pow_mul_oneModeWeight om j 0 hom le_rfl (m + 8)
    have hI1 : Integrable
        (fun x : ℝ ↦ (x ^ m * oneModeWeight om j l x - x ^ m * oneModeWeight om j 0 x) / l)
        volume :=
      (hint_l.sub hint_0).div_const l
    have hslope : slope f 0 l =
        (∫ x : ℝ, (x ^ m * oneModeWeight om j l x - x ^ m * oneModeWeight om j 0 x)) / l := by
      rw [slope_def_field, hf]
      simp only [oneModeMoment_def, sub_zero]
      rw [integral_sub hint_l hint_0]
    have hrepr : slope f 0 l - (-oneModeMoment om j 0 (m + 4)) =
        ∫ x : ℝ, ((x ^ m * oneModeWeight om j l x - x ^ m * oneModeWeight om j 0 x) / l +
          x ^ (m + 4) * oneModeWeight om j 0 x) := by
      rw [hslope, sub_neg_eq_add, oneModeMoment_def, ← integral_div, integral_add hI1 hint_m4]
    rw [hrepr]
    have hbound : ∀ x : ℝ,
        ‖(x ^ m * oneModeWeight om j l x - x ^ m * oneModeWeight om j 0 x) / l +
          x ^ (m + 4) * oneModeWeight om j 0 x‖ ≤
          l * (|x| ^ (m + 8) * oneModeWeight om j 0 x) := by
      intro x
      have hx4 : (0 : ℝ) ≤ l * x ^ 4 := by positivity
      set u := l * x ^ 4 with hu
      have hexpr : (x ^ m * oneModeWeight om j l x - x ^ m * oneModeWeight om j 0 x) / l +
          x ^ (m + 4) * oneModeWeight om j 0 x =
          x ^ m * (((Real.exp (-u) - 1 + u) / l) * oneModeWeight om j 0 x) := by
        rw [oneModeWeight_eq_exp_mul_zero om j l x, pow_add, hu]
        field_simp
      rw [hexpr, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_pow, abs_of_pos (oneModeWeight_pos om j 0 x)]
      have h1 : 0 ≤ (Real.exp (-u) - 1 + u) / l :=
        div_nonneg (exp_neg_sub_one_add_nonneg u) hl.le
      rw [abs_of_nonneg h1]
      have h2 : (Real.exp (-u) - 1 + u) / l ≤ l * x ^ 8 := by
        rw [div_le_iff₀ hl]
        calc Real.exp (-u) - 1 + u ≤ u ^ 2 := exp_neg_sub_one_add_le u hx4
          _ = l * x ^ 8 * l := by rw [hu]; ring
      have habs8 : |x| ^ 8 = x ^ 8 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
      calc |x| ^ m * ((Real.exp (-u) - 1 + u) / l * oneModeWeight om j 0 x)
          ≤ |x| ^ m * ((l * x ^ 8) * oneModeWeight om j 0 x) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2 (oneModeWeight_nonneg om j 0 x))
              (by positivity)
        _ = l * (|x| ^ (m + 8) * oneModeWeight om j 0 x) := by rw [pow_add, habs8]; ring
    calc ‖∫ x : ℝ, ((x ^ m * oneModeWeight om j l x - x ^ m * oneModeWeight om j 0 x) / l +
            x ^ (m + 4) * oneModeWeight om j 0 x)‖
        ≤ ∫ x : ℝ, l * (|x| ^ (m + 8) * oneModeWeight om j 0 x) :=
          norm_integral_le_of_norm_le (hint_abs.const_mul l) (Eventually.of_forall hbound)
      _ = l * C := by rw [hC, integral_const_mul]
  have hsq : Tendsto (fun l : ℝ ↦ l * C) (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝 0) := by
    have h : Tendsto (fun l : ℝ ↦ l * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hl.2)
  simpa using key l hl0

/-- For `ω > 0`, `m ∈ ℕ`, and `λ ≥ 0`, the moment `λ ↦ M_m(ω, j, λ)` has derivative within
`[0, ∞)` equal to `-M_{m + 4}(ω, j, λ)`. -/
theorem hasDerivWithinAt_oneModeMoment (om j : ℝ) (hom : 0 < om) (m : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    HasDerivWithinAt (fun l ↦ oneModeMoment om j l m)
      (-oneModeMoment om j lam (m + 4)) (Ici 0) lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · exact hasDerivWithinAt_oneModeMoment_zero om j hom m
  · exact (hasDerivAt_oneModeMoment om j hom m hpos).hasDerivWithinAt

/-- At `λ = 0`, the one-mode integral `λ ↦ I(ω, j, λ)` (`ω > 0`) admits a right derivative on
`[0, ∞)` equal to `-M_4(ω, j, 0)`. -/
theorem hasDerivWithinAt_oneModeIntegral_zero (om j : ℝ) (hom : 0 < om) :
    HasDerivWithinAt (fun l ↦ nonGaussianOneModeIntegral om j l)
      (-oneModeMoment om j 0 4) (Ici 0) 0 := by
  simpa using hasDerivWithinAt_oneModeMoment_zero om j hom 0

/-- For `ω > 0` and `λ ≥ 0`, the one-mode integral `λ ↦ I(ω, j, λ)` has derivative within
`[0, ∞)` equal to `-M_4(ω, j, λ)`. -/
theorem nonGaussianOneModeDifferentiable (om j : ℝ) (hom : 0 < om) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    HasDerivWithinAt (fun l ↦ nonGaussianOneModeIntegral om j l)
      (-oneModeMoment om j lam 4) (Ici 0) lam := by
  simpa using hasDerivWithinAt_oneModeMoment om j hom 0 hlam

/-- Explicit integral formula for the right coupling derivative of `I(ω, j, λ)` at `λ = 0`:
`∂_λ I(ω, j, 0) = -∫ x : ℝ, x^4 exp(-(ω / 2) x² + j x)`. -/
theorem nonGaussianOneModeDerivAtZero (om j : ℝ) (hom : 0 < om) :
    HasDerivWithinAt (fun l ↦ nonGaussianOneModeIntegral om j l)
      (-∫ x : ℝ, x ^ 4 * Real.exp (-(om / 2) * x ^ 2 + j * x)) (Ici 0) 0 := by
  simpa [oneModeMoment_def, oneModeWeight_zero_lam] using
    hasDerivWithinAt_oneModeIntegral_zero om j hom

private lemma contDiffOn_Ici_oneModeMoment_nat (om j : ℝ) (hom : 0 < om) (n : ℕ) :
    ∀ m : ℕ, ContDiffOn ℝ n (fun l ↦ oneModeMoment om j l m) (Ici 0) := by
  have hs : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  induction n with
  | zero =>
    intro m
    have h0 : ContDiffOn ℝ 0 (fun l ↦ oneModeMoment om j l m) (Ici 0) :=
      contDiffOn_zero.mpr fun l hl ↦
        (hasDerivWithinAt_oneModeMoment om j hom m hl).continuousWithinAt
    simpa using h0
  | succ n ih =>
    intro m
    have hdiff : DifferentiableOn ℝ (fun l ↦ oneModeMoment om j l m) (Ici 0) := fun l hl ↦
      (hasDerivWithinAt_oneModeMoment om j hom m hl).differentiableWithinAt
    have hd : ContDiffOn ℝ n (derivWithin (fun l ↦ oneModeMoment om j l m) (Ici 0)) (Ici 0) :=
      ContDiffOn.congr (ih (m + 4)).neg fun l hl ↦
        (hasDerivWithinAt_oneModeMoment om j hom m hl).derivWithin (hs l hl)
    exact (contDiffOn_succ_iff_derivWithin (n := (n : WithTop ℕ∞)) hs).mpr
      ⟨hdiff, by simp, hd⟩

/-- For `ω > 0` and every `m ∈ ℕ`, the moment `λ ↦ M_m(ω, j, λ)` is smooth (`C^∞`) on the closed
half-line `[0, ∞)` in the sense of one-sided derivatives at `λ = 0`. -/
theorem contDiffOn_Ici_oneModeMoment (om j : ℝ) (hom : 0 < om) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun l ↦ oneModeMoment om j l m) (Ici 0) :=
  contDiffOn_infty.mpr fun n ↦ contDiffOn_Ici_oneModeMoment_nat om j hom n m

/-- For `ω > 0`, the one-mode integral `λ ↦ I(ω, j, λ)` is smooth (`C^∞`) on the closed
half-line `[0, ∞)`. -/
theorem contDiffOn_Ici_nonGaussianOneModeIntegral (om j : ℝ) (hom : 0 < om) :
    ContDiffOn ℝ ∞ (fun l ↦ nonGaussianOneModeIntegral om j l) (Ici 0) := by
  simpa using contDiffOn_Ici_oneModeMoment om j hom 0

/-- On the closed half-line `[0, ∞)` (including `λ = 0`), the `k`-th relative coupling derivative
of `M_m(ω, j, λ)` equals `(-1)^k M_{m + 4k}(ω, j, λ)`. -/
theorem iteratedDerivWithin_Ici_oneModeMoment (om j : ℝ) (hom : 0 < om) (m k : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    iteratedDerivWithin k (fun l ↦ oneModeMoment om j l m) (Ici 0) lam =
      (-1 : ℝ) ^ k * oneModeMoment om j lam (m + 4 * k) := by
  have hs : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    have hcongr : EqOn (iteratedDerivWithin k (fun l ↦ oneModeMoment om j l m) (Ici 0))
        (fun l ↦ (-1 : ℝ) ^ k * oneModeMoment om j l (m + 4 * k)) (Ici 0) :=
      fun l hl ↦ ih hl
    rw [derivWithin_congr hcongr (ih hlam),
      ((hasDerivWithinAt_oneModeMoment om j hom (m + 4 * k) hlam).const_mul
        ((-1 : ℝ) ^ k)).derivWithin (hs lam hlam)]
    have hidx : m + 4 * k + 4 = m + 4 * (k + 1) := by omega
    rw [hidx, pow_succ]
    ring

/-- On the closed half-line `[0, ∞)` (including `λ = 0`), the `k`-th relative coupling derivative
of `I(ω, j, λ)` equals `(-1)^k M_{4k}(ω, j, λ)`. -/
theorem iteratedDerivWithin_Ici_nonGaussianOneModeIntegral (om j : ℝ) (hom : 0 < om) (k : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    iteratedDerivWithin k (fun l ↦ nonGaussianOneModeIntegral om j l) (Ici 0) lam =
      (-1 : ℝ) ^ k * oneModeMoment om j lam (4 * k) := by
  simpa using iteratedDerivWithin_Ici_oneModeMoment om j hom 0 k hlam

/-! ### 4. Free Gaussian even moments and first-order partition-function bounds -/

private lemma oneModeMoment_even_free_gamma (om : ℝ) (hom : 0 < om) (k : ℕ) :
    oneModeMoment om 0 0 (2 * k) =
      (om / 2) ^ (-((k : ℝ) + 1 / 2)) * Real.Gamma ((k : ℝ) + 1 / 2) := by
  have hb : 0 < om / 2 := half_pos hom
  have hq : (-1 : ℝ) < (2 * k : ℕ) := by
    have h0 : (0 : ℝ) ≤ (2 * k : ℕ) := Nat.cast_nonneg _
    linarith
  have hIoi : (∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) =
      (om / 2) ^ (-((k : ℝ) + 1 / 2)) * (1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
    have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * k : ℕ)) (b := om / 2)
      (by norm_num) hq hb
    have hfun : EqOn
        (fun x : ℝ ↦ x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(om / 2) * x ^ (2 : ℝ)))
        (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) (Ioi 0) := by
      intro x _
      dsimp only
      rw [Real.rpow_natCast, Real.rpow_two]
    rw [← setIntegral_congr_fun measurableSet_Ioi hfun, hgamma]
    have hexp1 : -(((2 * k : ℕ) : ℝ) + 1) / 2 = -((k : ℝ) + 1 / 2) := by
      push_cast
      ring
    have hexp2 : (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [hexp1, hexp2]
  have hIic : (∫ x in Iic (0 : ℝ), x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) =
      (∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ)
      (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2))
    rw [neg_zero] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hpow : (-x) ^ (2 * k) = x ^ (2 * k) := Even.neg_pow (even_two_mul k) x
    simp [hpow]
  have hint : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) := by
    have h := integrable_pow_mul_oneModeWeight om 0 0 hom le_rfl (2 * k)
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    simp [oneModeWeight_zero_lam]
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
    disjoint_iff_inf_le.mpr fun _ hx ↦ not_lt.mpr hx.1 hx.2
  have hsplit : (∫ x : ℝ, x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) =
      (∫ x in Iic (0 : ℝ), x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) +
        (∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2)) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have heq : oneModeMoment om 0 0 (2 * k) =
      ∫ x : ℝ, x ^ (2 * k) * Real.exp (-(om / 2) * x ^ 2) := by
    rw [oneModeMoment_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [oneModeWeight_zero_lam]
  rw [heq, hsplit, hIic, hIoi]
  ring

/-- Recurrence relation for free Gaussian even moments (`j = 0`, `λ = 0`, `ω > 0`):
`M_{2(k + 1)}(ω, 0, 0) = ((2k + 1) / ω) M_{2k}(ω, 0, 0)`. -/
theorem oneModeMoment_even_free_succ (om : ℝ) (hom : 0 < om) (k : ℕ) :
    oneModeMoment om 0 0 (2 * (k + 1)) =
      ((2 * (k : ℝ) + 1) / om) * oneModeMoment om 0 0 (2 * k) := by
  have hb : 0 < om / 2 := half_pos hom
  have hne : om ≠ 0 := ne_of_gt hom
  rw [oneModeMoment_even_free_gamma om hom (k + 1), oneModeMoment_even_free_gamma om hom k]
  have harg : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by
    push_cast
    ring
  have hexp : -(((k + 1 : ℕ) : ℝ) + 1 / 2) = (-1 : ℝ) + (-((k : ℝ) + 1 / 2)) := by
    push_cast
    ring
  have hpos : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
  rw [hexp, Real.rpow_add hb, Real.rpow_neg_one, harg, Real.Gamma_add_one hpos]
  field_simp

/-- Closed-form formula for the free Gaussian even moments (`j = 0`, `λ = 0`, `ω > 0`):
`M_{2k}(ω, 0, 0) = ((∏ i ∈ range k, (2i + 1)) / ω^k) √(2π / ω)`. -/
theorem oneModeMoment_even_free (om : ℝ) (hom : 0 < om) (k : ℕ) :
    oneModeMoment om 0 0 (2 * k) =
      ((∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) / om ^ k) *
        Real.sqrt (2 * Real.pi / om) := by
  have hne : om ≠ 0 := ne_of_gt hom
  induction k with
  | zero =>
    simp [nonGaussianOneModeFreeValue om 0 hom]
  | succ k ih =>
    rw [oneModeMoment_even_free_succ om hom k, ih, Finset.prod_range_succ, pow_succ]
    field_simp

/-- Free Gaussian second moment for general frequency `ω > 0`:
`M_2(ω, 0, 0) = √(2π / ω) / ω`. -/
theorem oneModeMoment_two_free_general (om : ℝ) (hom : 0 < om) :
    oneModeMoment om 0 0 2 = Real.sqrt (2 * Real.pi / om) / om := by
  have h := oneModeMoment_even_free om hom 1
  simpa [div_eq_mul_inv, mul_comm] using h

/-- Free Gaussian fourth moment for general frequency `ω > 0`:
`M_4(ω, 0, 0) = (3 / ω²) √(2π / ω)`. -/
theorem oneModeMoment_four_free_general (om : ℝ) (hom : 0 < om) :
    oneModeMoment om 0 0 4 = (3 / om ^ 2) * Real.sqrt (2 * Real.pi / om) := by
  have h := oneModeMoment_even_free om hom 2
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Free Gaussian sixth moment for general frequency `ω > 0`:
`M_6(ω, 0, 0) = (15 / ω³) √(2π / ω)`. -/
theorem oneModeMoment_six_free_general (om : ℝ) (hom : 0 < om) :
    oneModeMoment om 0 0 6 = (15 / om ^ 3) * Real.sqrt (2 * Real.pi / om) := by
  have h := oneModeMoment_even_free om hom 3
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Free Gaussian eighth moment for general frequency `ω > 0`:
`M_8(ω, 0, 0) = (105 / ω⁴) √(2π / ω)`. -/
theorem oneModeMoment_eight_free_general (om : ℝ) (hom : 0 < om) :
    oneModeMoment om 0 0 8 = (105 / om ^ 4) * Real.sqrt (2 * Real.pi / om) := by
  have h := oneModeMoment_even_free om hom 4
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Standard free Gaussian second moment at unit frequency: `M_2(1, 0, 0) = √(2π)`. -/
theorem oneModeMoment_two_free :
    oneModeMoment 1 0 0 2 = Real.sqrt (2 * Real.pi) := by
  simpa using oneModeMoment_two_free_general 1 zero_lt_one

/-- Standard free Gaussian fourth moment at unit frequency: `M_4(1, 0, 0) = 3 √(2π)`. -/
theorem oneModeMoment_four_free :
    oneModeMoment 1 0 0 4 = 3 * Real.sqrt (2 * Real.pi) := by
  simpa using oneModeMoment_four_free_general 1 zero_lt_one

/-- Standard free Gaussian sixth moment at unit frequency: `M_6(1, 0, 0) = 15 √(2π)`. -/
theorem oneModeMoment_six_free :
    oneModeMoment 1 0 0 6 = 15 * Real.sqrt (2 * Real.pi) := by
  simpa using oneModeMoment_six_free_general 1 zero_lt_one

/-- Standard free Gaussian eighth moment at unit frequency: `M_8(1, 0, 0) = 105 √(2π)`. -/
theorem oneModeMoment_eight_free :
    oneModeMoment 1 0 0 8 = 105 * Real.sqrt (2 * Real.pi) := by
  simpa using oneModeMoment_eight_free_general 1 zero_lt_one

/-- Quantitative two-sided remainder estimate for the first-order coupling approximation to
`I(ω, j, λ)` for `ω > 0` and `λ ≥ 0`:
`0 ≤ I(ω, j, λ) - (I(ω, j, 0) - λ M_4(ω, j, 0)) ≤ λ² M_8(ω, j, 0)`. -/
theorem nonGaussianOneMode_firstOrder_bounds (om j lam : ℝ) (hom : 0 < om) (hlam : 0 ≤ lam) :
    0 ≤ nonGaussianOneModeIntegral om j lam -
          (nonGaussianOneModeIntegral om j 0 - lam * oneModeMoment om j 0 4) ∧
      nonGaussianOneModeIntegral om j lam -
          (nonGaussianOneModeIntegral om j 0 - lam * oneModeMoment om j 0 4) ≤
        lam ^ 2 * oneModeMoment om j 0 8 := by
  have hint_l := nonGaussianOneModeFinite om j lam hom hlam
  have hint_0 := nonGaussianOneModeFinite om j 0 hom le_rfl
  have hint_4 := integrable_pow_mul_oneModeWeight om j 0 hom le_rfl 4
  have hint_8 := integrable_pow_mul_oneModeWeight om j 0 hom le_rfl 8
  have hdiff : Integrable (fun x : ℝ ↦ oneModeWeight om j lam x - oneModeWeight om j 0 x) :=
    hint_l.sub hint_0
  have hmul4 : Integrable (fun x : ℝ ↦ lam * (x ^ 4 * oneModeWeight om j 0 x)) :=
    hint_4.const_mul lam
  have hrepr : nonGaussianOneModeIntegral om j lam -
      (nonGaussianOneModeIntegral om j 0 - lam * oneModeMoment om j 0 4) =
      ∫ x : ℝ, (oneModeWeight om j lam x - oneModeWeight om j 0 x +
        lam * (x ^ 4 * oneModeWeight om j 0 x)) := by
    rw [integral_add hdiff hmul4, integral_sub hint_l hint_0, integral_const_mul,
      ← nonGaussianOneModeIntegral_def, ← nonGaussianOneModeIntegral_def, ← oneModeMoment_def]
    ring
  have hpt : ∀ x : ℝ,
      oneModeWeight om j lam x - oneModeWeight om j 0 x +
          lam * (x ^ 4 * oneModeWeight om j 0 x) =
        (Real.exp (-(lam * x ^ 4)) - 1 + lam * x ^ 4) * oneModeWeight om j 0 x := by
    intro x
    rw [oneModeWeight_eq_exp_mul_zero om j lam x]
    ring
  rw [hrepr]
  constructor
  · refine integral_nonneg fun x ↦ ?_
    rw [hpt x]
    exact mul_nonneg (exp_neg_sub_one_add_nonneg (lam * x ^ 4)) (oneModeWeight_nonneg om j 0 x)
  · rw [oneModeMoment_def, ← integral_const_mul]
    refine integral_mono (hdiff.add hmul4) (hint_8.const_mul (lam ^ 2)) fun x ↦ ?_
    rw [hpt x]
    have hu : 0 ≤ lam * x ^ 4 := by positivity
    calc (Real.exp (-(lam * x ^ 4)) - 1 + lam * x ^ 4) * oneModeWeight om j 0 x
        ≤ (lam * x ^ 4) ^ 2 * oneModeWeight om j 0 x :=
          mul_le_mul_of_nonneg_right (exp_neg_sub_one_add_le (lam * x ^ 4) hu)
            (oneModeWeight_nonneg om j 0 x)
      _ = lam ^ 2 * (x ^ 8 * oneModeWeight om j 0 x) := by ring

/-- First-order coupling approximation and non-perturbative remainder bound for the
unit-frequency, zero-source partition function `I(1, 0, λ)` (`λ ≥ 0`):
`0 ≤ I(1, 0, λ) - √(2π)(1 - 3λ) ≤ 105 √(2π) λ²`. -/
theorem nonGaussianOneMode_partition_firstOrder_bounds {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ nonGaussianOneModeIntegral 1 0 lam - Real.sqrt (2 * Real.pi) * (1 - 3 * lam) ∧
      nonGaussianOneModeIntegral 1 0 lam - Real.sqrt (2 * Real.pi) * (1 - 3 * lam) ≤
        105 * Real.sqrt (2 * Real.pi) * lam ^ 2 := by
  have h := nonGaussianOneMode_firstOrder_bounds 1 0 lam zero_lt_one hlam
  have h0 : nonGaussianOneModeIntegral 1 0 0 = Real.sqrt (2 * Real.pi) := by
    simpa using nonGaussianOneModeFreeValue 1 0 zero_lt_one
  rw [h0, oneModeMoment_four_free, oneModeMoment_eight_free] at h
  have hlin : Real.sqrt (2 * Real.pi) - lam * (3 * Real.sqrt (2 * Real.pi)) =
      Real.sqrt (2 * Real.pi) * (1 - 3 * lam) := by ring
  have hquad : lam ^ 2 * (105 * Real.sqrt (2 * Real.pi)) =
      105 * Real.sqrt (2 * Real.pi) * lam ^ 2 := by ring
  rw [hlin, hquad] at h
  exact h

end Papers.arxiv_2609_10793
