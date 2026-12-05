module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Papers.arxiv_2609_11778.LinePotentials

import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One-Dimensional Quadrature Root Factors, Error Indicators, and Spectral Bounds

This module formalizes the trapezoidal and Gauss–Legendre quadrature root factors
$\Psi_{n,p}^{\mathrm{TZ}}$ and $\Psi_{n,p}^{\mathrm{GL}}$, one-dimensional line
error indicators, dominant singularity-pair exponential ratio decay (Remark 1), periodic
trapezoidal rules on $[0, 2\pi)$ bridged to `intervalIntegral.compositeTrapezoidal`, and spectral
Gauss–Legendre error bounds on $[-1, 1]$ governed by `bernsteinRadius`, following Section 3.1 of
Krantz, Matharu, and Tornberg (`arXiv:2609.11778v1`) under standard Lean axioms.

## Main declarations

* `tzRootFactor`, `glRootFactor`, `tzLineIndicator`, `glLineIndicator`,
  `tendsto_tzRootFactor_div_atTop`, `tendsto_glRootFactor_div_atTop`,
  `tendsto_tzLineIndicator_div_atTop`, `tendsto_glLineIndicator_div_atTop`:
  quadrature root factors, line indicators, and Remark 1 exponential dominance of the closest root
  pair.
* `gaussLegendreIccNode`, `gaussLegendreIccWeight`, `gaussLegendreIccQuad`,
  `abs_integral_sub_gaussLegendreIccQuad_le`, `lineQuadError_gaussLegendreIcc_le`:
  mapped Gauss–Legendre quadrature on $[-1, 1]$ and Bernstein-radius spectral error bounds.
* `periodicTrapezoidalNode`, `periodicTrapezoidalWeight`, `periodicTrapezoidalQuad`,
  `periodicTrapezoidalQuad_eq_compositeTrapezoidal`: equispaced $n$-point trapezoidal rule on
  $[0, 2\pi)$ bridged to `intervalIntegral.compositeTrapezoidal`.

## Source correspondence

* `\label{ss:error_formulas_one_dimension}`, `\eqref{eq:tz_root_factor}`–`\eqref{eq:egl_1d}`,
  Remark 1 (lines 387–400), `\label{ss:axisymmetric_discretization}` (line 224).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial Interval

namespace Papers.arxiv_2609_11778

/-! ### 4. Quadrature root factors, error indicators, and dominant-pair decay -/

/-- Trapezoidal-rule quadrature root factor
$\Psi_{n,p}^{\mathrm{TZ}}(t_0) = \frac{4\pi n^{p-1}}{\Gamma(p)} e^{-n|\mathrm{Im}\,t_0|}$. -/
noncomputable def tzRootFactor (n : ℕ) (p : ℝ) (t₀ : ℂ) : ℝ :=
  (4 * Real.pi * (n : ℝ) ^ (p - 1) / Real.Gamma p) * Real.exp (-(n : ℝ) * |t₀.im|)

/-- Definitional formula for `tzRootFactor`. -/
theorem tzRootFactor_def (n : ℕ) (p : ℝ) (t₀ : ℂ) : tzRootFactor n p t₀ =
    (4 * Real.pi * (n : ℝ) ^ (p - 1) / Real.Gamma p) * Real.exp (-(n : ℝ) * |t₀.im|) := rfl

/-- Nonnegativity of `tzRootFactor` for `0 < p`. -/
theorem tzRootFactor_nonneg (n : ℕ) {p : ℝ} (hp : 0 < p) (t₀ : ℂ) : 0 ≤ tzRootFactor n p t₀ := by
  rw [tzRootFactor_def]; have hGamma := Real.Gamma_pos_of_pos hp; positivity

/-- Strict positivity of `tzRootFactor` for `1 ≤ n` and `0 < p`. -/
theorem tzRootFactor_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (t₀ : ℂ) :
    0 < tzRootFactor n p t₀ := by
  rw [tzRootFactor_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGamma := Real.Gamma_pos_of_pos hp; positivity

/-- Conjugate invariance of `tzRootFactor`. -/
@[simp, grind =]
theorem tzRootFactor_conj (n : ℕ) (p : ℝ) (t₀ : ℂ) :
    tzRootFactor n p (starRingEnd ℂ t₀) = tzRootFactor n p t₀ := by simp [tzRootFactor_def]

/-- Exponential convergence of `tzRootFactor` to `0` as `n → ∞` when `t₀.im ≠ 0`. -/
theorem tendsto_tzRootFactor_atTop (p : ℝ) {t₀ : ℂ} (ht₀ : t₀.im ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ tzRootFactor n p t₀) Filter.atTop (nhds 0) := by
  have hmul := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p - 1) |t₀.im|
    (abs_pos.mpr ht₀)).comp tendsto_natCast_atTop_atTop).const_mul (4 * Real.pi / Real.Gamma p)
  rw [mul_zero] at hmul; refine hmul.congr fun n ↦ ?_
  rw [tzRootFactor_def]; dsimp only [Function.comp_apply]
  rw [show -|t₀.im| * (n : ℝ) = -(n : ℝ) * |t₀.im| by ring]; ring

/-- Exact exponential ratio identity for `tzRootFactor` when `1 ≤ n` and `0 < p`. -/
theorem tzRootFactor_div_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (t₀ t₁ : ℂ) :
    tzRootFactor n p t₁ / tzRootFactor n p t₀ = Real.exp (-(n : ℝ) * (|t₁.im| - |t₀.im|)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGamma := Real.Gamma_pos_of_pos hp
  rw [tzRootFactor_def, tzRootFactor_def, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  congr 1; ring

/-- **Dominant-pair exponential ratio decay for trapezoidal quadrature**: for `0 < p` and
`|t₀.im| < |t₁.im|`, $\Psi_{n,p}^{\mathrm{TZ}}(t_1) / \Psi_{n,p}^{\mathrm{TZ}}(t_0) \to 0$. -/
theorem tendsto_tzRootFactor_div_atTop {p : ℝ} (hp : 0 < p) {t₀ t₁ : ℂ}
    (hdom : |t₀.im| < |t₁.im|) :
    Filter.Tendsto (fun n : ℕ ↦ tzRootFactor n p t₁ / tzRootFactor n p t₀)
      Filter.atTop (nhds 0) := by
  have hexp := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hdom)))
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [tzRootFactor_div_eq hn hp t₀ t₁, neg_mul]; rfl

/-- Gauss–Legendre quadrature root factor
$\Psi_{n,p}^{\mathrm{GL}}(t_0) = \frac{4\pi}{\Gamma(p)}
\left|\frac{2n+1}{\sqrt{t_0^2 - 1}}\right|^{p-1} \varrho(t_0)^{-(2n+1)}$. -/
noncomputable def glRootFactor (n : ℕ) (p : ℝ) (t₀ : ℂ) : ℝ :=
  (4 * Real.pi / Real.Gamma p) *
    ((2 * (n : ℝ) + 1) / ‖splitSqrtSubOne t₀‖) ^ (p - 1) / (bernsteinRadius t₀) ^ (2 * n + 1)

/-- Definitional formula for `glRootFactor`. -/
theorem glRootFactor_def (n : ℕ) (p : ℝ) (t₀ : ℂ) : glRootFactor n p t₀ = (4 * Real.pi /
    Real.Gamma p) * ((2 * (n : ℝ) + 1) / ‖splitSqrtSubOne t₀‖) ^ (p - 1) /
      (bernsteinRadius t₀) ^ (2 * n + 1) := rfl

/-- Nonnegativity of `glRootFactor` for `0 < p`. -/
theorem glRootFactor_nonneg (n : ℕ) {p : ℝ} (hp : 0 < p) (t₀ : ℂ) : 0 ≤ glRootFactor n p t₀ := by
  rw [glRootFactor_def]; have hGamma := Real.Gamma_pos_of_pos hp
  have hr_pos : 0 < bernsteinRadius t₀ := zero_lt_one.trans_le (one_le_bernsteinRadius t₀)
  positivity

private lemma splitSqrtSubOne_ne_zero_of_notMem_Icc {t₀ : ℂ}
    (ht₀ : t₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) : splitSqrtSubOne t₀ ≠ 0 := by
  intro h0; apply ht₀; rcases (splitSqrtSubOne_eq_zero_iff t₀).mp h0 with rfl | rfl
  · exact ⟨1, ⟨by norm_num, by norm_num⟩, Complex.ofReal_one⟩
  · exact ⟨-1, ⟨by norm_num, by norm_num⟩, by push_cast; rfl⟩

/-- Strict positivity of `glRootFactor` for `0 < p` and `t₀ ∉ [-1, 1]`. -/
theorem glRootFactor_pos (n : ℕ) {p : ℝ} (hp : 0 < p) {t₀ : ℂ}
    (ht₀ : t₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) : 0 < glRootFactor n p t₀ := by
  rw [glRootFactor_def]; have hGamma := Real.Gamma_pos_of_pos hp
  have hs_pos : 0 < ‖splitSqrtSubOne t₀‖ :=
    norm_pos_iff.mpr (splitSqrtSubOne_ne_zero_of_notMem_Icc ht₀)
  have hr_pos : 0 < bernsteinRadius t₀ :=
    zero_lt_one.trans ((one_lt_bernsteinRadius_iff t₀).mpr ht₀)
  positivity

/-- Conjugate invariance of `glRootFactor`. -/
@[simp, grind =]
theorem glRootFactor_conj (n : ℕ) (p : ℝ) (t₀ : ℂ) :
    glRootFactor n p (starRingEnd ℂ t₀) = glRootFactor n p t₀ := by
  rw [glRootFactor_def, glRootFactor_def, norm_splitSqrtSubOne_conj, bernsteinRadius_conj]

/-- Exponential convergence of `glRootFactor` to `0` as `n → ∞` when
`t₀ ∉ [-1, 1]`. -/
theorem tendsto_glRootFactor_atTop (p : ℝ) {t₀ : ℂ}
    (ht₀ : t₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ glRootFactor n p t₀) Filter.atTop (nhds 0) := by
  have hr_gt : 1 < bernsteinRadius t₀ := (one_lt_bernsteinRadius_iff t₀).mpr ht₀
  have hs_pos : 0 < ‖splitSqrtSubOne t₀‖ :=
    norm_pos_iff.mpr (splitSqrtSubOne_ne_zero_of_notMem_Icc ht₀)
  have hmul := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p - 1)
    (Real.log (bernsteinRadius t₀)) (Real.log_pos hr_gt)).comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).const_mul
    ((4 * Real.pi / Real.Gamma p) / ‖splitSqrtSubOne t₀‖ ^ (p - 1))
  rw [mul_zero] at hmul; refine hmul.congr fun n ↦ ?_
  have hpow_exp : (bernsteinRadius t₀) ^ (2 * n + 1) =
      Real.exp (Real.log (bernsteinRadius t₀) * (2 * (n : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans hr_gt)]
    congr 1; push_cast; ring
  dsimp only [Function.comp_apply]; rw [glRootFactor_def, Real.div_rpow (by positivity) hs_pos.le,
    show -Real.log (bernsteinRadius t₀) * (2 * (n : ℝ) + 1) =
      -(Real.log (bernsteinRadius t₀) * (2 * (n : ℝ) + 1)) by ring,
    Real.exp_neg, ← hpow_exp]; ring

/-- Exact geometric ratio identity for `glRootFactor` when `0 < p` and
`1 < bernsteinRadius t₀ < bernsteinRadius t₁`. -/
theorem glRootFactor_div_eq (n : ℕ) {p : ℝ} (hp : 0 < p) {t₀ t₁ : ℂ}
    (h₀ : 1 < bernsteinRadius t₀) (hdom : bernsteinRadius t₀ < bernsteinRadius t₁) :
    glRootFactor n p t₁ / glRootFactor n p t₀ =
      (‖splitSqrtSubOne t₀‖ / ‖splitSqrtSubOne t₁‖) ^ (p - 1) *
        (bernsteinRadius t₀ / bernsteinRadius t₁) ^ (2 * n + 1) := by
  have hs₀ : 0 < ‖splitSqrtSubOne t₀‖ := norm_pos_iff.mpr
    (splitSqrtSubOne_ne_zero_of_notMem_Icc ((one_lt_bernsteinRadius_iff t₀).mp h₀))
  have hs₁ : 0 < ‖splitSqrtSubOne t₁‖ := norm_pos_iff.mpr
    (splitSqrtSubOne_ne_zero_of_notMem_Icc ((one_lt_bernsteinRadius_iff t₁).mp (h₀.trans hdom)))
  have hGamma_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hr₀_pos : 0 < bernsteinRadius t₀ := zero_lt_one.trans h₀
  have hr₁_pos : 0 < bernsteinRadius t₁ := hr₀_pos.trans hdom
  rw [glRootFactor_def, glRootFactor_def, Real.div_rpow hn_pos.le hs₁.le,
    Real.div_rpow hn_pos.le hs₀.le, Real.div_rpow hs₀.le hs₁.le, div_pow]
  field_simp [(Real.rpow_pos_of_pos hn_pos _).ne', (Real.rpow_pos_of_pos hs₀ _).ne',
    (Real.rpow_pos_of_pos hs₁ _).ne', pow_ne_zero (2 * n + 1) hr₀_pos.ne',
    pow_ne_zero (2 * n + 1) hr₁_pos.ne']

/-- **Dominant-pair exponential ratio decay for Gauss–Legendre quadrature**: for `0 < p` and
`1 < bernsteinRadius t₀ < bernsteinRadius t₁`,
$\Psi_{n,p}^{\mathrm{GL}}(t_1) / \Psi_{n,p}^{\mathrm{GL}}(t_0) \to 0$. -/
theorem tendsto_glRootFactor_div_atTop {p : ℝ} (hp : 0 < p) {t₀ t₁ : ℂ}
    (h₀ : 1 < bernsteinRadius t₀) (hdom : bernsteinRadius t₀ < bernsteinRadius t₁) :
    Filter.Tendsto (fun n : ℕ ↦ glRootFactor n p t₁ / glRootFactor n p t₀)
      Filter.atTop (nhds 0) := by
  have hr₀_pos : 0 < bernsteinRadius t₀ := zero_lt_one.trans h₀
  have hr₁_pos : 0 < bernsteinRadius t₁ := hr₀_pos.trans hdom
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ (bernsteinRadius t₀ / bernsteinRadius t₁) ^ (2 * n + 1))
      Filter.atTop (nhds 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr₀_pos.le hr₁_pos.le) ((div_lt_one hr₁_pos).mpr hdom)).comp
    (Filter.tendsto_atTop_mono (fun n : ℕ ↦ by dsimp; omega) Filter.tendsto_id)
  have hmul := hgeom.const_mul ((‖splitSqrtSubOne t₀‖ / ‖splitSqrtSubOne t₁‖) ^ (p - 1))
  rw [mul_zero] at hmul; exact hmul.congr fun n ↦ (glRootFactor_div_eq n hp h₀ hdom).symm

section LineIndicators
variable (n : ℕ) (p : ℝ) (g : ℂ → ℂ) (y : ℂ → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (t₀ : ℂ)

/-- Trapezoidal-rule 1D quadrature error indicator
$|g(t_0)| |G(t_0)|^p \Psi_{n,p}^{\mathrm{TZ}}(t_0)$. -/
noncomputable def tzLineIndicator : ℝ := ‖g t₀‖ * ‖curveGeomFactor y x t₀‖ ^ p * tzRootFactor n p t₀

/-- Definitional formula for `tzLineIndicator`. -/
theorem tzLineIndicator_def : tzLineIndicator n p g y x t₀ =
    ‖g t₀‖ * ‖curveGeomFactor y x t₀‖ ^ p * tzRootFactor n p t₀ := rfl

/-- Gauss–Legendre 1D quadrature error indicator
$|g(t_0)| |G(t_0)|^p \Psi_{n,p}^{\mathrm{GL}}(t_0)$. -/
noncomputable def glLineIndicator : ℝ := ‖g t₀‖ * ‖curveGeomFactor y x t₀‖ ^ p * glRootFactor n p t₀

/-- Definitional formula for `glLineIndicator`. -/
theorem glLineIndicator_def : glLineIndicator n p g y x t₀ =
    ‖g t₀‖ * ‖curveGeomFactor y x t₀‖ ^ p * glRootFactor n p t₀ := rfl

end LineIndicators

/-- Nonnegativity of `tzLineIndicator` for `0 < p`. -/
theorem tzLineIndicator_nonneg (n : ℕ) {p : ℝ} (hp : 0 < p) (g : ℂ → ℂ) (y : ℂ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t₀ : ℂ) : 0 ≤ tzLineIndicator n p g y x t₀ :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) p))
    (tzRootFactor_nonneg n hp t₀)

/-- Nonnegativity of `glLineIndicator` for `0 < p`. -/
theorem glLineIndicator_nonneg (n : ℕ) {p : ℝ} (hp : 0 < p) (g : ℂ → ℂ) (y : ℂ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (t₀ : ℂ) : 0 ≤ glLineIndicator n p g y x t₀ :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) p))
    (glRootFactor_nonneg n hp t₀)

/-- Strict positivity of `tzLineIndicator` at a simple non-vanishing root `t₀`. -/
theorem tzLineIndicator_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    {y : ℂ → Fin 3 → ℂ} {x : EuclideanSpace ℝ (Fin 3)} {t₀ : ℂ} (hg : g t₀ ≠ 0)
    (hsimple : ∑ i : Fin 3, (y t₀ i - (x i : ℂ)) * deriv (fun t ↦ y t i) t₀ ≠ 0) :
    0 < tzLineIndicator n p g y x t₀ :=
  mul_pos (mul_pos (norm_pos_iff.mpr hg) (Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (curveGeomFactor_ne_zero hsimple)) p)) (tzRootFactor_pos hn hp t₀)

/-- Strict positivity of `glLineIndicator` at a simple non-vanishing root `t₀`
outside `[-1, 1]`. -/
theorem glLineIndicator_pos (n : ℕ) {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ} {y : ℂ → Fin 3 → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} {t₀ : ℂ} (hg : g t₀ ≠ 0)
    (hsimple : ∑ i : Fin 3, (y t₀ i - (x i : ℂ)) * deriv (fun t ↦ y t i) t₀ ≠ 0)
    (ht₀ : t₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) : 0 < glLineIndicator n p g y x t₀ :=
  mul_pos (mul_pos (norm_pos_iff.mpr hg) (Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (curveGeomFactor_ne_zero hsimple)) p)) (glRootFactor_pos n hp ht₀)

/-- Conjugate invariance of `tzLineIndicator` for real-symmetric `g` and `y`. -/
theorem tzLineIndicator_conj (n : ℕ) (p : ℝ) {g : ℂ → ℂ}
    (hg_conj : ∀ t : ℂ, g (starRingEnd ℂ t) = starRingEnd ℂ (g t)) {y : ℂ → Fin 3 → ℂ}
    (hy_conj : ∀ (t : ℂ) (i : Fin 3), y (starRingEnd ℂ t) i = starRingEnd ℂ (y t i))
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℂ}
    (hy_diff : ∀ i : Fin 3, DifferentiableAt ℂ (fun t ↦ y t i) t₀) :
    tzLineIndicator n p g y x (starRingEnd ℂ t₀) = tzLineIndicator n p g y x t₀ := by
  rw [tzLineIndicator_def, tzLineIndicator_def, hg_conj t₀, Complex.norm_conj,
    norm_curveGeomFactor_conj hy_conj hy_diff, tzRootFactor_conj]

/-- Conjugate invariance of `glLineIndicator` for real-symmetric `g` and `y`. -/
theorem glLineIndicator_conj (n : ℕ) (p : ℝ) {g : ℂ → ℂ}
    (hg_conj : ∀ t : ℂ, g (starRingEnd ℂ t) = starRingEnd ℂ (g t)) {y : ℂ → Fin 3 → ℂ}
    (hy_conj : ∀ (t : ℂ) (i : Fin 3), y (starRingEnd ℂ t) i = starRingEnd ℂ (y t i))
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℂ}
    (hy_diff : ∀ i : Fin 3, DifferentiableAt ℂ (fun t ↦ y t i) t₀) :
    glLineIndicator n p g y x (starRingEnd ℂ t₀) = glLineIndicator n p g y x t₀ := by
  rw [glLineIndicator_def, glLineIndicator_def, hg_conj t₀, Complex.norm_conj,
    norm_curveGeomFactor_conj hy_conj hy_diff, glRootFactor_conj]

/-- Convergence of `tzLineIndicator` to `0` as `n → ∞` when `t₀.im ≠ 0`. -/
theorem tendsto_tzLineIndicator_atTop (p : ℝ) (g : ℂ → ℂ) (y : ℂ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℂ} (ht₀ : t₀.im ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ tzLineIndicator n p g y x t₀) Filter.atTop (nhds 0) := by
  simpa [tzLineIndicator_def] using
    (tendsto_tzRootFactor_atTop p ht₀).const_mul (‖g t₀‖ * ‖curveGeomFactor y x t₀‖ ^ p)

/-- Convergence of `glLineIndicator` to `0` as `n → ∞` when `t₀ ∉ [-1, 1]`. -/
theorem tendsto_glLineIndicator_atTop (p : ℝ) (g : ℂ → ℂ) (y : ℂ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℂ} (ht₀ : t₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ glLineIndicator n p g y x t₀) Filter.atTop (nhds 0) := by
  simpa [glLineIndicator_def] using
    (tendsto_glRootFactor_atTop p ht₀).const_mul (‖g t₀‖ * ‖curveGeomFactor y x t₀‖ ^ p)

private lemma tendsto_indicator_div {r₀ r₁ : ℕ → ℝ}
    (hr : Filter.Tendsto (fun n ↦ r₁ n / r₀ n) Filter.atTop (nhds 0))
    (hr₀ : ∀ᶠ n in Filter.atTop, r₀ n ≠ 0) {a₀ b₀ a₁ b₁ : ℂ} (p : ℝ)
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    Filter.Tendsto (fun n ↦ (‖a₁‖ * ‖b₁‖ ^ p * r₁ n) / (‖a₀‖ * ‖b₀‖ ^ p * r₀ n))
      Filter.atTop (nhds 0) := by
  have hc : ‖a₀‖ * ‖b₀‖ ^ p ≠ 0 := mul_ne_zero (norm_pos_iff.mpr ha₀).ne'
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hb₀) p).ne'
  have h := hr.const_mul ((‖a₁‖ * ‖b₁‖ ^ p) / (‖a₀‖ * ‖b₀‖ ^ p))
  rw [mul_zero] at h; refine h.congr' (hr₀.mono fun n hn ↦ by field_simp)

/-- Dominant-pair ratio decay for `tzLineIndicator` when `|t₀.im| < |t₁.im|`. -/
theorem tendsto_tzLineIndicator_div_atTop {p : ℝ} (hp : 0 < p) (g : ℂ → ℂ) (y : ℂ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ t₁ : ℂ} (hg₀ : g t₀ ≠ 0)
    (hsimple₀ : ∑ i : Fin 3, (y t₀ i - (x i : ℂ)) * deriv (fun t ↦ y t i) t₀ ≠ 0)
    (hdom : |t₀.im| < |t₁.im|) :
    Filter.Tendsto (fun n : ℕ ↦ tzLineIndicator n p g y x t₁ / tzLineIndicator n p g y x t₀)
      Filter.atTop (nhds 0) :=
  tendsto_indicator_div (tendsto_tzRootFactor_div_atTop hp hdom)
    (Filter.eventually_ge_atTop 1 |>.mono fun _ hn ↦ (tzRootFactor_pos hn hp t₀).ne')
    p hg₀ (curveGeomFactor_ne_zero hsimple₀)

/-- Dominant-pair ratio decay for `glLineIndicator` when
`1 < bernsteinRadius t₀ < bernsteinRadius t₁`. -/
theorem tendsto_glLineIndicator_div_atTop {p : ℝ} (hp : 0 < p) (g : ℂ → ℂ) (y : ℂ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ t₁ : ℂ} (hg₀ : g t₀ ≠ 0)
    (hsimple₀ : ∑ i : Fin 3, (y t₀ i - (x i : ℂ)) * deriv (fun t ↦ y t i) t₀ ≠ 0)
    (h₀ : 1 < bernsteinRadius t₀) (hdom : bernsteinRadius t₀ < bernsteinRadius t₁) :
    Filter.Tendsto (fun n : ℕ ↦ glLineIndicator n p g y x t₁ / glLineIndicator n p g y x t₀)
      Filter.atTop (nhds 0) :=
  tendsto_indicator_div (tendsto_glRootFactor_div_atTop hp h₀ hdom)
    (Filter.Eventually.of_forall fun n ↦
      (glRootFactor_pos n hp ((one_lt_bernsteinRadius_iff t₀).mp h₀)).ne')
    p hg₀ (curveGeomFactor_ne_zero hsimple₀)

/-! ### 5. Spectral Gauss–Legendre error bound on `[-1, 1]` governed by `bernsteinRadius` -/

/-- The `(n + 1)`-point Gauss–Legendre nodes on `[-1, 1]`, mapped via $t \mapsto -1 + 2t$. -/
noncomputable def gaussLegendreIccNode (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  -1 + 2 * Quadrature.gaussLegendreUnitNodes n j

/-- Definitional formula for `gaussLegendreIccNode`. -/
theorem gaussLegendreIccNode_def (n : ℕ) (j : Fin (n + 1)) :
    gaussLegendreIccNode n j = -1 + 2 * Quadrature.gaussLegendreUnitNodes n j := rfl

/-- Every Gauss–Legendre node on `[-1, 1]` lies in `(-1, 1)`. -/
theorem gaussLegendreIccNode_mem_Ioo (n : ℕ) (j : Fin (n + 1)) :
    gaussLegendreIccNode n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [gaussLegendreIccNode_def]
  exact ⟨by linarith [(Quadrature.gaussLegendreUnitNodes_mem_Ioo n j).1],
   by linarith [(Quadrature.gaussLegendreUnitNodes_mem_Ioo n j).2]⟩

/-- Every Gauss–Legendre node on `[-1, 1]` lies in `Set.Icc (-1 : ℝ) 1`. -/
theorem gaussLegendreIccNode_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    gaussLegendreIccNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreIccNode_mem_Ioo n j)

/-- The `(n + 1)`-point Gauss–Legendre weights on `[-1, 1]`, scaled from `[0, 1]`. -/
noncomputable def gaussLegendreIccWeight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule n).weights j

/-- Definitional formula for `gaussLegendreIccWeight`. -/
theorem gaussLegendreIccWeight_def (n : ℕ) (j : Fin (n + 1)) :
    gaussLegendreIccWeight n j = 2 * (Quadrature.gaussLegendreUnitRule n).weights j := rfl

/-- Every Gauss–Legendre weight on `[-1, 1]` is strictly positive. -/
theorem gaussLegendreIccWeight_pos (n : ℕ) (j : Fin (n + 1)) : 0 < gaussLegendreIccWeight n j :=
  mul_pos two_pos (Quadrature.isPositive_gaussLegendreUnitRule n j)

/-- The Gauss–Legendre weights on `[-1, 1]` sum to `2`. -/
theorem sum_gaussLegendreIccWeight (n : ℕ) : ∑ j : Fin (n + 1), gaussLegendreIccWeight n j = 2 := by
  simp_rw [gaussLegendreIccWeight_def, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule n).sum_weights, mul_one]

/-- The `(n + 1)`-point Gauss–Legendre quadrature functional on `C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
noncomputable def gaussLegendreIccQuad (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
  ∑ j : Fin (n + 1),
    f ⟨gaussLegendreIccNode n j, gaussLegendreIccNode_mem_Icc n j⟩ * gaussLegendreIccWeight n j

/-- Definitional finite-sum formula for `gaussLegendreIccQuad`. -/
theorem gaussLegendreIccQuad_def (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    gaussLegendreIccQuad n f = ∑ j : Fin (n + 1),
      f ⟨gaussLegendreIccNode n j, gaussLegendreIccNode_mem_Icc n j⟩ *
        gaussLegendreIccWeight n j := rfl

/-- Agreement of `gaussLegendreIccQuad` with `Quadrature.UnitRule.evalInterval`. -/
theorem gaussLegendreIccQuad_eq_evalInterval (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    gaussLegendreIccQuad n f = (Quadrature.gaussLegendreUnitRule n).evalInterval (-1) 2
      (fun t ↦ f (Set.projIcc (-1) 1 (by norm_num) t)) := by
  rw [gaussLegendreIccQuad_def, Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -1 + 2 * (Quadrature.gaussLegendreUnitRule n).nodes j = gaussLegendreIccNode n j by
    rw [Quadrature.gaussLegendreUnitRule_nodes, gaussLegendreIccNode_def],
    Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (gaussLegendreIccNode_mem_Icc n j),
    gaussLegendreIccWeight_def, smul_eq_mul]; ring

/-- Agreement of `gaussLegendreIccQuad` with `lineQuadApprox`. -/
theorem gaussLegendreIccQuad_eq_lineQuadApprox (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    {v : ℝ → ℝ} (hv : ∀ (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1), v t = f ⟨t, ht⟩) :
    gaussLegendreIccQuad n f =
      lineQuadApprox (gaussLegendreIccNode n) (gaussLegendreIccWeight n) v := by
  rw [gaussLegendreIccQuad_def, lineQuadApprox_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hv _ (gaussLegendreIccNode_mem_Icc n j)]

/-- Polynomial exactness of `gaussLegendreIccQuad n` up to degree `2 * n + 1`. -/
theorem gaussLegendreIccQuad_toContinuousMapOn (n : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ (2 * n + 1)) :
    gaussLegendreIccQuad n (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      ∫ t in (-1 : ℝ)..1, p.eval t := by
  rw [gaussLegendreIccQuad_eq_evalInterval, Quadrature.UnitRule.evalInterval_congr
    (g := fun t ↦ p.eval t) _ (-1) 2 fun j ↦ by
      rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1)
        (by rw [Quadrature.gaussLegendreUnitRule_nodes]; exact gaussLegendreIccNode_mem_Icc n j)]
      simp]
  simpa [show (-1 : ℝ) + 2 = 1 by norm_num] using
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly (-1) 2
      (Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hp))

/-- **Spectral Gauss–Legendre quadrature bound on `[-1, 1]` governed by `bernsteinRadius`**: if
`f : C(Set.Icc (-1 : ℝ) 1, ℝ)` extends holomorphically with bound `M` on
`{w : ℂ | bernsteinRadius w < ρ}` (`1 < ρ`), then for every `n : ℕ`,
$\left|\int_{-1}^1 f(t)\,dt - Q_n^{\mathrm{GL}}(f)\right| \le 8 M \rho^{-(2n+1)} / (\rho - 1)$. -/
theorem abs_integral_sub_gaussLegendreIccQuad_le {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {w : ℂ | bernsteinRadius w < ρ})
    (hF_ext : ∀ t : Set.Icc (-1 : ℝ) 1, F (t.1 : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w : ℂ, bernsteinRadius w < ρ → ‖F w‖ ≤ M) (n : ℕ) :
    |(∫ t in (-1 : ℝ)..1, f (Set.projIcc (-1) 1 (by norm_num) t)) -
        gaussLegendreIccQuad n f| ≤ 8 * M * ρ ^ (-(2 * n + 1 : ℤ)) / (ρ - 1) := by
  have hE_eq : Complex.bernsteinEllipse ρ = {w : ℂ | bernsteinRadius w < ρ} :=
    Set.ext fun w ↦ mem_bernsteinEllipse_iff_bernsteinRadius_lt hρ w
  obtain ⟨p, hp_mem, hp_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (2 * n + 1) f
  let pC : C(Set.Icc (-1 : ℝ) 1, ℝ) := p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  have hbest : ‖f - pC‖ ≤ 2 * M * ρ ^ (-(2 * n + 1 : ℤ)) / (ρ - 1) := hp_err ▸
    Polynomial.Chebyshev.bestUniformError_le_of_differentiableOn_bernsteinEllipse hρ f
      (hE_eq ▸ hF_diff) hF_ext
      (fun w hw ↦ hF_bound w ((mem_bernsteinEllipse_iff_bernsteinRadius_lt hρ w).mp hw)) (2 * n + 1)
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ f (Set.projIcc (-1) 1 (by norm_num) t))
      MeasureTheory.volume (-1) 1 := (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  have hdiff_eq :
      (∫ t in (-1 : ℝ)..1, f (Set.projIcc (-1) 1 (by norm_num) t)) - gaussLegendreIccQuad n f =
        (∫ t in (-1 : ℝ)..1, (f (Set.projIcc (-1) 1 (by norm_num) t) - p.eval t)) -
          gaussLegendreIccQuad n (f - pC) := by
    rw [intervalIntegral.integral_sub hf_int (p.continuous.intervalIntegrable _ _),
      ← gaussLegendreIccQuad_toContinuousMapOn n hp_mem]
    simp only [gaussLegendreIccQuad_def, ContinuousMap.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hint_bound :
      |∫ t in (-1 : ℝ)..1, (f (Set.projIcc (-1) 1 (by norm_num) t) - p.eval t)| ≤ 2 * ‖f - pC‖ := by
    rw [← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.uIoc (-1 : ℝ) 1,
        ‖f (Set.projIcc (-1) 1 (by norm_num) t) - p.eval t‖ ≤ ‖f - pC‖ := fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hp_eval : p.eval t = pC (Set.projIcc (-1) 1 (by norm_num) t) := by
        rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Set.Ioc_subset_Icc_self ht)]
        simp [pC]
      rw [hp_eval]; exact ContinuousMap.norm_coe_le_norm (f - pC) _
    calc ‖∫ t in (-1 : ℝ)..1, (f (Set.projIcc (-1) 1 (by norm_num) t) - p.eval t)‖
        ≤ ‖f - pC‖ * |(1 : ℝ) - (-1)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 2 * ‖f - pC‖ := by norm_num; ring
  have hquad_bound : |gaussLegendreIccQuad n (f - pC)| ≤ 2 * ‖f - pC‖ := by
    rw [gaussLegendreIccQuad_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, sum_gaussLegendreIccWeight, mul_comm]))
    rw [abs_mul, abs_of_pos (gaussLegendreIccWeight_pos n j)]
    have hj := ContinuousMap.norm_coe_le_norm (f - pC)
      ⟨gaussLegendreIccNode n j, gaussLegendreIccNode_mem_Icc n j⟩
    rw [Real.norm_eq_abs] at hj
    exact mul_le_mul_of_nonneg_right hj (gaussLegendreIccWeight_pos n j).le
  calc |(∫ t in (-1 : ℝ)..1, f (Set.projIcc (-1) 1 (by norm_num) t)) - gaussLegendreIccQuad n f|
      ≤ |∫ t in (-1 : ℝ)..1, (f (Set.projIcc (-1) 1 (by norm_num) t) - p.eval t)| +
          |gaussLegendreIccQuad n (f - pC)| := by rw [hdiff_eq]; exact abs_sub _ _
    _ ≤ 4 * (2 * M * ρ ^ (-(2 * n + 1 : ℤ)) / (ρ - 1)) := by linarith
    _ = 8 * M * ρ ^ (-(2 * n + 1 : ℤ)) / (ρ - 1) := by ring

/-- Spectral Gauss–Legendre error bound for `lineQuadError` on `[-1, 1]` when the
line-potential integrand extends holomorphically with bound `M` on
`{w : ℂ | bernsteinRadius w < ρ}` (`1 < ρ`). -/
theorem lineQuadError_gaussLegendreIcc_le {ρ M : ℝ} (hρ : 1 < ρ)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)} {p : ℝ} {g : ℝ → ℝ}
    (hy : ContinuousOn y (Set.Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hoff : ∀ t ∈ Set.Icc (-1 : ℝ) 1, y t ≠ x) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {w : ℂ | bernsteinRadius w < ρ})
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (linePotentialIntegrand y x p g t : ℂ))
    (hF_bound : ∀ w : ℂ, bernsteinRadius w < ρ → ‖F w‖ ≤ M) (n : ℕ) :
    lineQuadError (-1) 1 (gaussLegendreIccNode n) (gaussLegendreIccWeight n) y x p g ≤
      8 * M * ρ ^ (-(2 * n + 1 : ℤ)) / (ρ - 1) := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ linePotentialIntegrand y x p g t.1,
    (continuousOn_linePotentialIntegrand p hy hg hoff).domRestrict⟩
  have hint_eq : linePotentialIntegral (-1) 1 y x p g =
      ∫ t in (-1 : ℝ)..1, f (Set.projIcc (-1) 1 (by norm_num) t) := by
    rw [linePotentialIntegral_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ht]; rfl
  rw [lineQuadError_def, hint_eq, ← gaussLegendreIccQuad_eq_lineQuadApprox n f (fun _ _ ↦ rfl)]
  exact abs_integral_sub_gaussLegendreIccQuad_le hρ f hF_diff (fun t ↦ hF_ext t.1 t.2) hF_bound n


/-! ### 6. Equispaced periodic trapezoidal rule on `[0, 2π)` -/

/-- Equispaced $n$-point trapezoidal node $\phi_t = 2\pi t / n \in [0, 2\pi)$ (`t : Fin n`). -/
noncomputable def periodicTrapezoidalNode (n : ℕ) (t : Fin n) : ℝ :=
  intervalIntegral.trapezoidalNode 0 (2 * Real.pi) n t.1

/-- Definitional bridge from `periodicTrapezoidalNode` to `intervalIntegral.trapezoidalNode`. -/
theorem periodicTrapezoidalNode_def (n : ℕ) (t : Fin n) :
    periodicTrapezoidalNode n t = intervalIntegral.trapezoidalNode 0 (2 * Real.pi) n t.1 := rfl

/-- Explicit coordinate formula $\phi_t = 2\pi t / n$. -/
theorem periodicTrapezoidalNode_eq (n : ℕ) (t : Fin n) :
    periodicTrapezoidalNode n t = 2 * Real.pi * (t.1 : ℝ) / (n : ℝ) := by
  rw [periodicTrapezoidalNode_def, intervalIntegral.trapezoidalNode_def,
    intervalIntegral.trapezoidalStep_def]; ring

/-- Every `periodicTrapezoidalNode n t` lies in $[0, 2\pi)$. -/
theorem periodicTrapezoidalNode_mem_Ico {n : ℕ} (t : Fin n) :
    periodicTrapezoidalNode n t ∈ Set.Ico 0 (2 * Real.pi) := by
  have hn : 0 < n := Nat.zero_lt_of_lt t.isLt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_lt : (t.1 : ℝ) < n := Nat.cast_lt.mpr t.isLt
  rw [periodicTrapezoidalNode_eq]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hn_pos]
  nlinarith [Real.pi_pos]

/-- Uniform periodic trapezoidal weight $w_t^\phi = 2\pi / n$. -/
noncomputable def periodicTrapezoidalWeight (n : ℕ) (_ : Fin n) : ℝ :=
  intervalIntegral.trapezoidalStep 0 (2 * Real.pi) n

/-- Definitional formula for `periodicTrapezoidalWeight`. -/
theorem periodicTrapezoidalWeight_def (n : ℕ) (t : Fin n) :
    periodicTrapezoidalWeight n t = intervalIntegral.trapezoidalStep 0 (2 * Real.pi) n := rfl

/-- Explicit value $w_t^\phi = 2\pi / n$. -/
@[simp, grind =] theorem periodicTrapezoidalWeight_apply (n : ℕ) (t : Fin n) :
    periodicTrapezoidalWeight n t = 2 * Real.pi / (n : ℝ) := by
  rw [periodicTrapezoidalWeight_def, intervalIntegral.trapezoidalStep_def, sub_zero]

/-- Equispaced $n$-point periodic trapezoidal quadrature on $[0, 2\pi)$. -/
noncomputable def periodicTrapezoidalQuad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  lineQuadApprox (periodicTrapezoidalNode n) (periodicTrapezoidalWeight n) f

/-- Definitional formula for `periodicTrapezoidalQuad`. -/
theorem periodicTrapezoidalQuad_def (n : ℕ) (f : ℝ → ℝ) :
    periodicTrapezoidalQuad n f =
      lineQuadApprox (periodicTrapezoidalNode n) (periodicTrapezoidalWeight n) f := rfl

/-- For any function satisfying $f(2\pi) = f(0)$ and $n \ge 1$, `periodicTrapezoidalQuad n f`
equals `intervalIntegral.compositeTrapezoidal f 0 (2 * Real.pi) n`. -/
theorem periodicTrapezoidalQuad_eq_compositeTrapezoidal {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ}
    (hper : f (2 * Real.pi) = f 0) :
    periodicTrapezoidalQuad n f = intervalIntegral.compositeTrapezoidal f 0 (2 * Real.pi) n := by
  rw [periodicTrapezoidalQuad_def, lineQuadApprox_def,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f 0 (2 * Real.pi) hn, hper,
    add_self_div_two]
  have hsum : ∑ i : Fin n, f (periodicTrapezoidalNode n i) * periodicTrapezoidalWeight n i =
      intervalIntegral.trapezoidalStep 0 (2 * Real.pi) n *
        ∑ k ∈ Finset.range n, f (intervalIntegral.trapezoidalNode 0 (2 * Real.pi) n k) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ intervalIntegral.trapezoidalStep 0 (2 * Real.pi) n *
        f (intervalIntegral.trapezoidalNode 0 (2 * Real.pi) n k)) n]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [periodicTrapezoidalNode_def, periodicTrapezoidalWeight_def, mul_comm]
  rw [hsum]; congr 1
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), intervalIntegral.trapezoidalNode_zero]

end Papers.arxiv_2609_11778
