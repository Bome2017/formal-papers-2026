module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.Defs

import PaperLib.Probability.LogSobolev.BakryEmery
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One-Dimensional Non-Gaussian and Gaussian Standing-Assumption Benchmarks

This module formalizes Example 1 (`\label{ex:nongauss}`, Section 3, lines 349–474) of
`arXiv:2609.18118v1`, verifying strong log-concavity, smoothness, initial-potential dominance,
and global strong convexity of the Schrödinger potential $\mathcal{H} = R + V_\pi$ for the 1D
non-Gaussian target $V_\pi(x) = \frac{x^2}{2 c_\pi} + \beta \log(1 + e^x)$ paired with a Gaussian
initial potential $V_0(x) = \frac{x^2}{2 \sigma_0^2}$, together with joint hypothesis
non-vacuity benchmarks in both the negative curvature-deficit regime ($\alpha_h - L_\pi < 0$ with
$b^2 < \alpha_\pi / 4$) and the positive curvature-excess Gaussian regime ($\alpha_h - L_\pi > 0$).

## Main declarations

- **Potentials and analytic Schrödinger curvature bound**:
  - `Papers.arxiv_2609_18118.logisticSigmoid`: logistic sigmoid $u(x) = (1 + e^{-x})^{-1}$.
  - `Papers.arxiv_2609_18118.nonGaussTargetPotential`: non-Gaussian target potential
    $V_\pi(x) = \frac{x^2}{2 c_\pi} + \beta \log(1 + e^x)$.
  - `Papers.arxiv_2609_18118.quadraticInitialPotential`: Gaussian potential
    $V_0(x) = \frac{x^2}{2 \sigma_0^2}$.
  - `Papers.arxiv_2609_18118.nonGaussAlphaH`: analytic lower bound $\alpha_h$ on
    $\mathcal{H}''(x)$.
- **Calculus bounds and standing-assumption verification**:
  - `Papers.arxiv_2609_18118.logisticSigmoid_pos`,
    `Papers.arxiv_2609_18118.logisticSigmoid_lt_one`,
    `Papers.arxiv_2609_18118.logisticSigmoid_mul_one_sub_pos`,
    `Papers.arxiv_2609_18118.logisticSigmoid_mul_one_sub_le`,
    `Papers.arxiv_2609_18118.hasDerivAt_logisticSigmoid`: sigmoid bounds and derivative.
  - `Papers.arxiv_2609_18118.hasDerivAt_nonGaussTargetPotential`,
    `Papers.arxiv_2609_18118.hasDerivAt_deriv_nonGaussTargetPotential`,
    `Papers.arxiv_2609_18118.nonGaussTargetPotential_strongLogConcaveSmooth`,
    `Papers.arxiv_2609_18118.nonGaussInitialDiff_strongConvexOn`: target derivatives,
    `StrongLogConcaveSmoothPotential`, and dominance.
  - `Papers.arxiv_2609_18118.deriv2_schrodingerPotential_nonGauss`,
    `Papers.arxiv_2609_18118.nonGaussAlphaH_le_deriv2_schrodingerPotential`,
    `Papers.arxiv_2609_18118.schrodingerPotential_nonGauss_strongConvexOn`: exact four-term
    $\mathcal{H}''(x)$, lower bound $\mathcal{H}''(x) \ge \alpha_h$, and strong convexity of
    $\mathcal{H}$.
- **Joint hypothesis non-vacuity benchmarks**:
  - `Papers.arxiv_2609_18118.example_nonGauss_joint_assumptions`: non-Gaussian witness at
    $c_\pi = 2$, $\beta = 1/2$, $\sigma_0^2 = 1$, $\delta = 1/2$.
  - `Papers.arxiv_2609_18118.example_gauss_joint_assumptions`: Gaussian witness at
    $c_\pi = 2$, $\sigma_0^2 = 1$, $\delta = 1/2$.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 3, Example 1 (`\label{ex:nongauss}`, lines 349–474):
    - `\label{eq:target_ex}` (lines 352–370): `nonGaussTargetPotential`,
      `hasDerivAt_nonGaussTargetPotential`, `hasDerivAt_deriv_nonGaussTargetPotential`,
      `nonGaussTargetPotential_strongLogConcaveSmooth`.
    - `\label{eq:c0_condition}` (lines 386–404): `quadraticInitialPotential`,
      `nonGaussInitialDiff_strongConvexOn`.
    - `\label{eq:h_condition}` (lines 406–462): `nonGaussAlphaH`,
      `deriv2_schrodingerPotential_nonGauss`, `nonGaussAlphaH_le_deriv2_schrodingerPotential`,
      `schrodingerPotential_nonGauss_strongConvexOn`.
    - Lines 467–471: `example_nonGauss_joint_assumptions` and `example_gauss_joint_assumptions`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2609_18118

section Definitions

/-- The standard logistic sigmoid function $u(x) = (1 + e^{-x})^{-1}$. -/
@[expose] def logisticSigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Pointwise evaluation of `logisticSigmoid`. -/
@[simp]
theorem logisticSigmoid_apply (x : ℝ) :
    logisticSigmoid x = (1 + Real.exp (-x))⁻¹ :=
  rfl

/-- Non-Gaussian target potential $V_\pi(x) = \frac{x^2}{2 c_\pi} + \beta \log(1 + e^x)$
from Example 1. -/
@[expose] def nonGaussTargetPotential (c_π β x : ℝ) : ℝ :=
  x ^ 2 / (2 * c_π) + β * Real.log (1 + Real.exp x)

/-- Pointwise evaluation of `nonGaussTargetPotential`. -/
@[simp]
theorem nonGaussTargetPotential_apply (c_π β x : ℝ) :
    nonGaussTargetPotential c_π β x = x ^ 2 / (2 * c_π) + β * Real.log (1 + Real.exp x) :=
  rfl

/-- Centered 1D Gaussian initial potential $V_0(x) = \frac{x^2}{2 \sigma_0^2}$ from Example 1. -/
@[expose] def quadraticInitialPotential (σ₀_sq x : ℝ) : ℝ :=
  x ^ 2 / (2 * σ₀_sq)

/-- Pointwise evaluation of `quadraticInitialPotential`. -/
@[simp]
theorem quadraticInitialPotential_apply (σ₀_sq x : ℝ) :
    quadraticInitialPotential σ₀_sq x = x ^ 2 / (2 * σ₀_sq) :=
  rfl

/-- Analytic lower bound $\alpha_h$ on the second derivative of the Schrödinger potential
$\mathcal{H}''(x)$ for the non-Gaussian target:
$$\alpha_h := -\frac{\beta}{8} + \frac{1}{2 c_\pi^2} - \frac{\beta}{2 e c_\pi}
  - \frac{\beta^2}{4} + \frac{1}{c_\pi}.$$ -/
@[expose] def nonGaussAlphaH (c_π β : ℝ) : ℝ :=
  -β / 8 + 1 / (2 * c_π ^ 2) - β / (2 * Real.exp 1 * c_π) - β ^ 2 / 4 + 1 / c_π

/-- Pointwise evaluation of `nonGaussAlphaH`. -/
@[simp]
theorem nonGaussAlphaH_apply (c_π β : ℝ) :
    nonGaussAlphaH c_π β =
      -β / 8 + 1 / (2 * c_π ^ 2) - β / (2 * Real.exp 1 * c_π) - β ^ 2 / 4 + 1 / c_π :=
  rfl

end Definitions

section SigmoidProperties

/-- Strict positivity $u(x) > 0$ of the logistic sigmoid. -/
theorem logisticSigmoid_pos (x : ℝ) : 0 < logisticSigmoid x := by
  rw [logisticSigmoid_apply]
  positivity

/-- Strict upper bound $u(x) < 1$ of the logistic sigmoid. -/
theorem logisticSigmoid_lt_one (x : ℝ) : logisticSigmoid x < 1 := by
  rw [logisticSigmoid_apply]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-x)])

/-- Strict positivity $u(x)(1 - u(x)) > 0$ of the logistic sigmoid derivative. -/
theorem logisticSigmoid_mul_one_sub_pos (x : ℝ) :
    0 < logisticSigmoid x * (1 - logisticSigmoid x) :=
  mul_pos (logisticSigmoid_pos x) (sub_pos.mpr (logisticSigmoid_lt_one x))

/-- Sharp quadratic upper bound $u(x)(1 - u(x)) \le \frac{1}{4}$ attained at $x = 0$. -/
theorem logisticSigmoid_mul_one_sub_le (x : ℝ) :
    logisticSigmoid x * (1 - logisticSigmoid x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (logisticSigmoid x - 1 / 2)]

private lemma logisticSigmoid_eq_exp_div (x : ℝ) :
    logisticSigmoid x = Real.exp x / (1 + Real.exp x) := by
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  have h2 : 0 < 1 + Real.exp x := by positivity
  rw [logisticSigmoid_apply, Real.exp_neg]
  field_simp
  ring

private lemma logisticSigmoid_neg (x : ℝ) :
    logisticSigmoid (-x) = 1 - logisticSigmoid x := by
  have h1 : 0 < 1 + Real.exp x := by positivity
  have h2 : 0 < 1 + Real.exp (-x) := by positivity
  rw [logisticSigmoid_apply, neg_neg, logisticSigmoid_apply, Real.exp_neg]
  field_simp
  ring

private lemma logisticSigmoid_mul_one_sub_eq_exp_div (x : ℝ) :
    logisticSigmoid x * (1 - logisticSigmoid x) = Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  rw [logisticSigmoid_apply]
  field_simp
  ring

/-- Derivative identity $u'(x) = u(x)(1 - u(x))$ for the logistic sigmoid. -/
theorem hasDerivAt_logisticSigmoid (x : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid x * (1 - logisticSigmoid x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
  refine (h1.inv (by positivity : 1 + Real.exp (-x) ≠ 0)).congr_deriv ?_
  rw [logisticSigmoid_mul_one_sub_eq_exp_div]
  ring

private lemma contDiff_logisticSigmoid : ContDiff ℝ ⊤ logisticSigmoid :=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv fun x ↦
    ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-x)))

end SigmoidProperties

section PotentialRegularity

/-- One-dimensional specialization `hessianPotential V x v v = deriv (deriv V) x * ‖v‖ ^ 2`. -/
theorem hessianPotential_real_apply (V : ℝ → ℝ) (x v : ℝ) :
    hessianPotential V x v v = deriv (deriv V) x * ‖v‖ ^ 2 := by
  have hv : v = v • (1 : ℝ) := by simp
  conv_lhs => rw [hv]
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    hessianPotential_real_one_one, Real.norm_eq_abs, sq_abs]
  ring

/-- First derivative $V_\pi'(x) = \frac{x}{c_\pi} + \beta u(x)$ of the non-Gaussian target
potential. -/
theorem hasDerivAt_nonGaussTargetPotential (c_π β x : ℝ) :
    HasDerivAt (nonGaussTargetPotential c_π β) (x / c_π + β * logisticSigmoid x) x := by
  have hquad : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c_π)) (x / c_π) x := by
    refine ((hasDerivAt_pow 2 x).div_const (2 * c_π)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    exact mul_div_mul_left x c_π two_ne_zero
  have hlog : HasDerivAt (fun y : ℝ ↦ β * Real.log (1 + Real.exp y))
      (β * logisticSigmoid x) x := by
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp y) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_add 1
    refine ((hinner.log (by positivity : 1 + Real.exp x ≠ 0)).const_mul β).congr_deriv ?_
    rw [logisticSigmoid_eq_exp_div]
  exact hquad.add hlog

private lemma deriv_nonGaussTargetPotential (c_π β x : ℝ) :
    deriv (nonGaussTargetPotential c_π β) x = x / c_π + β * logisticSigmoid x :=
  (hasDerivAt_nonGaussTargetPotential c_π β x).deriv

/-- Second derivative $V_\pi''(x) = \frac{1}{c_\pi} + \beta u(x)(1 - u(x))$ of the non-Gaussian
target potential. -/
theorem hasDerivAt_deriv_nonGaussTargetPotential (c_π β x : ℝ) :
    HasDerivAt (deriv (nonGaussTargetPotential c_π β))
      (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) x := by
  rw [funext (deriv_nonGaussTargetPotential c_π β)]
  have h1 : HasDerivAt (fun y : ℝ ↦ y / c_π) (1 / c_π) x := (hasDerivAt_id x).div_const c_π
  have h2 : HasDerivAt (fun y : ℝ ↦ β * logisticSigmoid y)
      (β * (logisticSigmoid x * (1 - logisticSigmoid x))) x :=
    (hasDerivAt_logisticSigmoid x).const_mul β
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma deriv2_nonGaussTargetPotential (c_π β x : ℝ) :
    deriv (deriv (nonGaussTargetPotential c_π β)) x =
      1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x) :=
  (hasDerivAt_deriv_nonGaussTargetPotential c_π β x).deriv

private lemma contDiff_nonGaussTargetPotential (c_π β : ℝ) :
    ContDiff ℝ 2 (nonGaussTargetPotential c_π β) := by
  have h1 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 / (2 * c_π)) :=
    (contDiff_id.pow 2).div_const (2 * c_π)
  have h2 : ContDiff ℝ 2 (fun x : ℝ ↦ β * Real.log (1 + Real.exp x)) :=
    contDiff_const.mul ((contDiff_const.add Real.contDiff_exp).log fun x ↦
      ne_of_gt (add_pos zero_lt_one (Real.exp_pos x)))
  exact h1.add h2

/-- Assumption 1 for Example 1: for $c_\pi > 0$ and $\beta > 0$,
$V_\pi$ is $(1 / c_\pi)$-strongly log-concave and $(1 / c_\pi + \beta / 4)$-smooth. -/
theorem nonGaussTargetPotential_strongLogConcaveSmooth {c_π β : ℝ} (hc_π : 0 < c_π) (hβ : 0 < β) :
    StrongLogConcaveSmoothPotential (nonGaussTargetPotential c_π β)
      (1 / c_π) (1 / c_π + β / 4) := by
  refine strongLogConcaveSmoothPotential_of_hessian_bounds
    (one_div_pos.mpr hc_π) (by linarith [show 0 ≤ β / 4 by positivity])
    (contDiff_nonGaussTargetPotential c_π β) (fun x v ↦ ?_) (fun x v ↦ ?_)
  · rw [hessianPotential_real_apply, deriv2_nonGaussTargetPotential]
    have hnn : 0 ≤ β * logisticSigmoid x * (1 - logisticSigmoid x) := by
      have hu := (logisticSigmoid_mul_one_sub_pos x).le
      nlinarith
    nlinarith [sq_nonneg ‖v‖]
  · rw [hessianPotential_real_apply, deriv2_nonGaussTargetPotential]
    have hβu : β * logisticSigmoid x * (1 - logisticSigmoid x) ≤ β / 4 := by
      have hmul := mul_le_mul_of_nonneg_left (logisticSigmoid_mul_one_sub_le x) hβ.le
      linarith
    nlinarith [sq_nonneg ‖v‖]

private lemma hasDerivAt_quadraticInitialPotential (σ₀_sq x : ℝ) :
    HasDerivAt (quadraticInitialPotential σ₀_sq) (x / σ₀_sq) x := by
  refine ((hasDerivAt_pow 2 x).div_const (2 * σ₀_sq)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  exact mul_div_mul_left x σ₀_sq two_ne_zero

/-- First derivative of the 1D quadratic potential $V_0(x) = x^2 / (2 \sigma_0^2)$. -/
theorem deriv_quadraticInitialPotential (σ₀_sq x : ℝ) :
    deriv (quadraticInitialPotential σ₀_sq) x = x / σ₀_sq :=
  (hasDerivAt_quadraticInitialPotential σ₀_sq x).deriv

/-- Second derivative of the 1D quadratic potential $V_0(x) = x^2 / (2 \sigma_0^2)$. -/
theorem deriv2_quadraticInitialPotential (σ₀_sq x : ℝ) :
    deriv (deriv (quadraticInitialPotential σ₀_sq)) x = 1 / σ₀_sq := by
  rw [funext (deriv_quadraticInitialPotential σ₀_sq)]
  exact ((hasDerivAt_id x).div_const σ₀_sq).deriv

/-- Twice continuous differentiability of `quadraticInitialPotential`. -/
theorem contDiff_quadraticInitialPotential (σ₀_sq : ℝ) :
    ContDiff ℝ 2 (quadraticInitialPotential σ₀_sq) :=
  (contDiff_id.pow 2).div_const (2 * σ₀_sq)

/-- Strong log-concavity and smoothness of `quadraticInitialPotential σ₀_sq` for
$\sigma_0^2 > 0$. -/
theorem quadraticInitialPotential_strongLogConcaveSmooth {σ₀_sq : ℝ} (hσ : 0 < σ₀_sq) :
    StrongLogConcaveSmoothPotential (quadraticInitialPotential σ₀_sq)
      (1 / σ₀_sq) (1 / σ₀_sq) := by
  refine strongLogConcaveSmoothPotential_of_hessian_bounds
    (one_div_pos.mpr hσ) le_rfl (contDiff_quadraticInitialPotential σ₀_sq)
    (fun x v ↦ ?_) (fun x v ↦ ?_)
  · rw [hessianPotential_real_apply, deriv2_quadraticInitialPotential]
  · rw [hessianPotential_real_apply, deriv2_quadraticInitialPotential]

/-- Assumption 2(a) for Example 1: when
$1 / c_\pi + \beta / 4 < 1 / \sigma_0^2$ and $\delta \in (0, 1)$, the difference potential
$V_0 - \frac{1 + \delta}{2} V_\pi$ is globally strongly convex with parameter
$\alpha_d = \frac{1}{\sigma_0^2} - \frac{1 + \delta}{2}(\frac{1}{c_\pi} + \frac{\beta}{4})$. -/
theorem nonGaussInitialDiff_strongConvexOn {c_π β σ₀_sq δ : ℝ}
    (hc_π : 0 < c_π) (hβ : 0 < β) (hσ : 0 < σ₀_sq) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdom : 1 / c_π + β / 4 < 1 / σ₀_sq) :
    StrongConvexOn Set.univ (1 / σ₀_sq - ((1 + δ) / 2) * (1 / c_π + β / 4))
      (fun x ↦ quadraticInitialPotential σ₀_sq x -
        ((1 + δ) / 2) * nonGaussTargetPotential c_π β x) := by
  set W : ℝ → ℝ := fun x ↦
    quadraticInitialPotential σ₀_sq x - ((1 + δ) / 2) * nonGaussTargetPotential c_π β x
  set α_d : ℝ := 1 / σ₀_sq - ((1 + δ) / 2) * (1 / c_π + β / 4)
  have hθ0 : 0 < (1 + δ) / 2 := by linarith
  have hθ1 : (1 + δ) / 2 < 1 := by linarith
  have hLπ_pos : 0 < 1 / c_π + β / 4 := by positivity
  have hσ_inv : 0 < 1 / σ₀_sq := one_div_pos.mpr hσ
  have hα_d : 0 < α_d := by dsimp [α_d]; linarith [mul_lt_of_lt_one_left hLπ_pos hθ1]
  have hα_d_le : α_d ≤ 1 / σ₀_sq := by dsimp [α_d]; nlinarith
  have hC2 : ContDiff ℝ 2 W :=
    (contDiff_quadraticInitialPotential σ₀_sq).sub
      (contDiff_const.mul (contDiff_nonGaussTargetPotential c_π β))
  have hderiv1 : ∀ x : ℝ, deriv W x =
      deriv (quadraticInitialPotential σ₀_sq) x -
        ((1 + δ) / 2) * deriv (nonGaussTargetPotential c_π β) x := by
    intro x
    rw [deriv_quadraticInitialPotential, deriv_nonGaussTargetPotential]
    exact ((hasDerivAt_quadraticInitialPotential σ₀_sq x).sub
      ((hasDerivAt_nonGaussTargetPotential c_π β x).const_mul ((1 + δ) / 2))).deriv
  have hderiv2 : ∀ x : ℝ, deriv (deriv W) x =
      1 / σ₀_sq - ((1 + δ) / 2) * (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) := by
    intro x
    rw [funext hderiv1]
    have h1 : HasDerivAt (deriv (quadraticInitialPotential σ₀_sq)) (1 / σ₀_sq) x := by
      rw [funext (deriv_quadraticInitialPotential σ₀_sq)]
      exact (hasDerivAt_id x).div_const σ₀_sq
    exact (h1.sub ((hasDerivAt_deriv_nonGaussTargetPotential c_π β x).const_mul
      ((1 + δ) / 2))).deriv
  refine (strongLogConcaveSmoothPotential_of_hessian_bounds hα_d hα_d_le hC2
    (fun x v ↦ ?_) (fun x v ↦ ?_)).2.2.2.1
  · rw [hessianPotential_real_apply, hderiv2]
    have hβu : β * logisticSigmoid x * (1 - logisticSigmoid x) ≤ β / 4 := by
      have hmul := mul_le_mul_of_nonneg_left (logisticSigmoid_mul_one_sub_le x) hβ.le
      linarith
    have hsub : α_d ≤ 1 / σ₀_sq -
        ((1 + δ) / 2) * (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) := by
      dsimp [α_d, logisticSigmoid] at *
      nlinarith
    nlinarith [sq_nonneg ‖v‖]
  · rw [hessianPotential_real_apply, hderiv2]
    have hunn : 0 ≤ β * logisticSigmoid x * (1 - logisticSigmoid x) := by
      have hu := (logisticSigmoid_mul_one_sub_pos x).le
      nlinarith
    have hcπ_nn : 0 ≤ 1 / c_π := (one_div_pos.mpr hc_π).le
    have hsub : 1 / σ₀_sq -
        ((1 + δ) / 2) * (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) ≤
        1 / σ₀_sq := by
      nlinarith
    nlinarith [sq_nonneg ‖v‖]

end PotentialRegularity

section SchrodingerPotentialBounds

private lemma schrodingerPotential_nonGauss_eq (c_π β x : ℝ) :
    schrodingerPotential (nonGaussTargetPotential c_π β) x =
      -(1 / 2) * (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) +
        (1 / 4) * (x / c_π + β * logisticSigmoid x) ^ 2 +
        nonGaussTargetPotential c_π β x := by
  rw [schrodingerPotential_apply, schrodingerKinetic_apply, laplacian_real_eq_deriv2,
    gradient_real_eq_deriv, deriv2_nonGaussTargetPotential, deriv_nonGaussTargetPotential,
    Real.norm_eq_abs, sq_abs]

private lemma contDiff_schrodingerPotential_nonGauss (c_π β : ℝ) :
    ContDiff ℝ 2 (schrodingerPotential (nonGaussTargetPotential c_π β)) := by
  rw [funext (schrodingerPotential_nonGauss_eq c_π β)]
  have hu : ContDiff ℝ 2 logisticSigmoid := contDiff_logisticSigmoid.of_le le_top
  have h1 : ContDiff ℝ 2
      (fun x : ℝ ↦ -(1 / 2 : ℝ) * (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x))) :=
    contDiff_const.mul (contDiff_const.add ((contDiff_const.mul hu).mul (contDiff_const.sub hu)))
  have h2 : ContDiff ℝ 2
      (fun x : ℝ ↦ (1 / 4 : ℝ) * (x / c_π + β * logisticSigmoid x) ^ 2) :=
    contDiff_const.mul (((contDiff_id.div_const c_π).add (contDiff_const.mul hu)).pow 2)
  exact (h1.add h2).add (contDiff_nonGaussTargetPotential c_π β)

private lemma hasDerivAt_sigmoid_var (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ logisticSigmoid y * (1 - logisticSigmoid y))
      (logisticSigmoid x * (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x)) x := by
  have hu := hasDerivAt_logisticSigmoid x
  refine (hu.mul (hu.const_sub 1)).congr_deriv ?_
  ring

private lemma hasDerivAt_sigmoid_third (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ logisticSigmoid y * (1 - logisticSigmoid y) * (1 - 2 * logisticSigmoid y))
      (logisticSigmoid x * (1 - logisticSigmoid x) *
        (1 - 6 * logisticSigmoid x + 6 * logisticSigmoid x ^ 2)) x := by
  have hu := hasDerivAt_logisticSigmoid x
  have hv := hasDerivAt_sigmoid_var x
  refine (hv.mul ((hu.const_mul 2).const_sub 1)).congr_deriv ?_
  ring

/-- Exact four-term formula for the second derivative $\mathcal{H}''(x)$ of the Schrödinger
potential for the 1D non-Gaussian target (Section 3, Example 1, lines 410–416). -/
theorem deriv2_schrodingerPotential_nonGauss (c_π β x : ℝ) :
    deriv (deriv (schrodingerPotential (nonGaussTargetPotential c_π β))) x =
      -(β / 2) * logisticSigmoid x * (1 - logisticSigmoid x) *
          (1 - 6 * logisticSigmoid x + 6 * logisticSigmoid x ^ 2) +
        (1 / 2) * (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) ^ 2 +
        (β / 2) * (x / c_π + β * logisticSigmoid x) * logisticSigmoid x *
          (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x) +
        (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) := by
  have hderiv1 : ∀ y : ℝ, deriv (schrodingerPotential (nonGaussTargetPotential c_π β)) y =
      -(β / 2) * (logisticSigmoid y * (1 - logisticSigmoid y) * (1 - 2 * logisticSigmoid y)) +
        (1 / 2) * ((y / c_π + β * logisticSigmoid y) *
          (1 / c_π + β * logisticSigmoid y * (1 - logisticSigmoid y))) +
        (y / c_π + β * logisticSigmoid y) := by
    intro y
    rw [funext (schrodingerPotential_nonGauss_eq c_π β)]
    have ha : HasDerivAt
        (fun z : ℝ ↦ -(1 / 2 : ℝ) * (1 / c_π + β * logisticSigmoid z * (1 - logisticSigmoid z)))
        (-(β / 2) * (logisticSigmoid y * (1 - logisticSigmoid y) * (1 - 2 * logisticSigmoid y)))
        y := by
      have ha' := (((hasDerivAt_sigmoid_var y).const_mul β).const_add (1 / c_π)).const_mul
        (-(1 / 2 : ℝ))
      have heq : (fun z : ℝ ↦ -(1 / 2 : ℝ) *
          (1 / c_π + β * logisticSigmoid z * (1 - logisticSigmoid z))) =
          fun z : ℝ ↦ -(1 / 2 : ℝ) *
            (1 / c_π + β * (logisticSigmoid z * (1 - logisticSigmoid z))) := by ext z; ring
      rw [heq]
      refine ha'.congr_deriv ?_
      ring
    have hb : HasDerivAt
        (fun z : ℝ ↦ (1 / 4 : ℝ) * (z / c_π + β * logisticSigmoid z) ^ 2)
        ((1 / 2) * ((y / c_π + β * logisticSigmoid y) *
          (1 / c_π + β * logisticSigmoid y * (1 - logisticSigmoid y)))) y := by
      have hg : HasDerivAt (fun z : ℝ ↦ z / c_π + β * logisticSigmoid z)
          (1 / c_π + β * logisticSigmoid y * (1 - logisticSigmoid y)) y := by
        simpa only [funext (deriv_nonGaussTargetPotential c_π β)] using
          hasDerivAt_deriv_nonGaussTargetPotential c_π β y
      refine (((hasDerivAt_pow 2 (y / c_π + β * logisticSigmoid y)).comp y hg).const_mul
        (1 / 4 : ℝ)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    exact ((ha.add hb).add (hasDerivAt_nonGaussTargetPotential c_π β y)).deriv
  rw [funext hderiv1]
  have hd1 : HasDerivAt
      (fun y : ℝ ↦ -(β / 2) *
        (logisticSigmoid y * (1 - logisticSigmoid y) * (1 - 2 * logisticSigmoid y)))
      (-(β / 2) * (logisticSigmoid x * (1 - logisticSigmoid x) *
        (1 - 6 * logisticSigmoid x + 6 * logisticSigmoid x ^ 2))) x :=
    (hasDerivAt_sigmoid_third x).const_mul (-(β / 2))
  have hd3 : HasDerivAt (fun y : ℝ ↦ y / c_π + β * logisticSigmoid y)
      (1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) x := by
    simpa only [funext (deriv_nonGaussTargetPotential c_π β)] using
      hasDerivAt_deriv_nonGaussTargetPotential c_π β x
  have hd2 : HasDerivAt
      (fun y : ℝ ↦ (1 / 2 : ℝ) * ((y / c_π + β * logisticSigmoid y) *
        (1 / c_π + β * logisticSigmoid y * (1 - logisticSigmoid y))))
      ((1 / 2) * ((1 / c_π + β * logisticSigmoid x * (1 - logisticSigmoid x)) ^ 2 +
        (x / c_π + β * logisticSigmoid x) *
          (β * (logisticSigmoid x * (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x)))))
      x := by
    have hg : HasDerivAt (fun y : ℝ ↦ 1 / c_π + β * logisticSigmoid y * (1 - logisticSigmoid y))
        (β * (logisticSigmoid x * (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x))) x := by
      have hvar := ((hasDerivAt_sigmoid_var x).const_mul β).const_add (1 / c_π)
      have heq : (fun y : ℝ ↦ 1 / c_π + β * logisticSigmoid y * (1 - logisticSigmoid y)) =
          fun y : ℝ ↦ 1 / c_π + β * (logisticSigmoid y * (1 - logisticSigmoid y)) := by ext y; ring
      rwa [heq]
    refine ((hd3.mul hg).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  refine ((hd1.add hd2).add hd3).deriv.trans ?_
  ring

private lemma abs_mul_exp_neg_abs_le (x : ℝ) :
    |x| * Real.exp (-|x|) ≤ Real.exp (-1) := by
  have h1 : Real.exp 1 * |x| ≤ Real.exp |x| := Real.exp_one_mul_le_exp
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-|x|)).le) (Real.exp_pos (-1)).le
  have hlhs : Real.exp (-1) * (Real.exp 1 * |x|) * Real.exp (-|x|) =
      |x| * Real.exp (-|x|) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-1) * Real.exp |x| * Real.exp (-|x|) = Real.exp (-1) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

private lemma abs_sigmoid_skew_le_nonneg {y : ℝ} (hy : 0 ≤ y) :
    |y * logisticSigmoid y * (1 - logisticSigmoid y) * (1 - 2 * logisticSigmoid y)| ≤
      y * Real.exp (-y) := by
  set u : ℝ := logisticSigmoid y
  have hu0 : 0 < u := logisticSigmoid_pos y
  have hu1 : u < 1 := logisticSigmoid_lt_one y
  have habs_skew : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hvar_nn : 0 ≤ u * (1 - u) := (logisticSigmoid_mul_one_sub_pos y).le
  have hden : 1 ≤ (1 + Real.exp (-y)) ^ 2 := by nlinarith [Real.exp_pos (-y)]
  have hvar_le : u * (1 - u) ≤ Real.exp (-y) := by
    rw [show u * (1 - u) = Real.exp (-y) / (1 + Real.exp (-y)) ^ 2 from
      logisticSigmoid_mul_one_sub_eq_exp_div y]
    exact div_le_self (Real.exp_pos (-y)).le hden
  have habs_eq : |y * u * (1 - u) * (1 - 2 * u)| = y * (u * (1 - u)) * |1 - 2 * u| := by
    rw [show y * u * (1 - u) * (1 - 2 * u) = (y * (u * (1 - u))) * (1 - 2 * u) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg hy hvar_nn)]
  have hstep1 : y * (u * (1 - u)) * |1 - 2 * u| ≤ y * (u * (1 - u)) * 1 :=
    mul_le_mul_of_nonneg_left habs_skew (mul_nonneg hy hvar_nn)
  have hstep2 : y * (u * (1 - u)) ≤ y * Real.exp (-y) :=
    mul_le_mul_of_nonneg_left hvar_le hy
  linarith

private lemma abs_sigmoid_skew_le (x : ℝ) :
    |x * logisticSigmoid x * (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x)| ≤
      Real.exp (-1) := by
  have heven : (-x) * logisticSigmoid (-x) * (1 - logisticSigmoid (-x)) *
      (1 - 2 * logisticSigmoid (-x)) =
      x * logisticSigmoid x * (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x) := by
    rw [logisticSigmoid_neg]
    ring
  have hstep : |x * logisticSigmoid x * (1 - logisticSigmoid x) * (1 - 2 * logisticSigmoid x)| ≤
      |x| * Real.exp (-|x|) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact abs_sigmoid_skew_le_nonneg hx
    · rw [abs_of_nonpos hx, ← heven]; exact abs_sigmoid_skew_le_nonneg (neg_nonneg.mpr hx)
  exact hstep.trans (abs_mul_exp_neg_abs_le x)

/-- Pointwise lower bound $\mathcal{H}''(x) \ge \alpha_h$ for all
$x \in \mathbb{R}$ when $c_\pi > 0$ and $\beta > 0$. -/
theorem nonGaussAlphaH_le_deriv2_schrodingerPotential {c_π β : ℝ}
    (hc_π : 0 < c_π) (hβ : 0 < β) (x : ℝ) :
    nonGaussAlphaH c_π β ≤
      deriv (deriv (schrodingerPotential (nonGaussTargetPotential c_π β))) x := by
  rw [nonGaussAlphaH_apply, deriv2_schrodingerPotential_nonGauss]
  set u : ℝ := logisticSigmoid x
  have hu0 : 0 < u := logisticSigmoid_pos x
  have hu1 : u < 1 := logisticSigmoid_lt_one x
  have hvar0 : 0 ≤ u * (1 - u) := (logisticSigmoid_mul_one_sub_pos x).le
  have hvar4 : u * (1 - u) ≤ 1 / 4 := logisticSigmoid_mul_one_sub_le x
  have hb1 : -(β / 8) ≤ -(β / 2) * u * (1 - u) * (1 - 6 * u + 6 * u ^ 2) := by
    have hpoly : 1 - 6 * u + 6 * u ^ 2 ≤ 1 := by nlinarith
    have hprod : u * (1 - u) * (1 - 6 * u + 6 * u ^ 2) ≤ 1 / 4 := by nlinarith
    nlinarith
  have hb2 : 1 / (2 * c_π ^ 2) ≤ (1 / 2) * (1 / c_π + β * u * (1 - u)) ^ 2 := by
    have hcπ_nn : 0 ≤ 1 / c_π := (one_div_pos.mpr hc_π).le
    have hβu_nn : 0 ≤ β * u * (1 - u) := by nlinarith
    have hsq : (1 / c_π) ^ 2 ≤ (1 / c_π + β * u * (1 - u)) ^ 2 := by nlinarith
    linarith [show 1 / (2 * c_π ^ 2) = (1 / 2) * (1 / c_π) ^ 2 by ring]
  have hb3 : -(β / (2 * Real.exp 1 * c_π)) ≤
      (β / (2 * c_π)) * x * u * (1 - u) * (1 - 2 * u) := by
    have hskew_lo := (abs_le.mp (abs_sigmoid_skew_le x)).1
    have hmul := mul_le_mul_of_nonneg_left hskew_lo (by positivity : 0 ≤ β / (2 * c_π))
    have heq_lhs : (β / (2 * c_π)) * (-Real.exp (-1)) = -(β / (2 * Real.exp 1 * c_π)) := by
      have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hc_ne : c_π ≠ 0 := hc_π.ne'
      rw [Real.exp_neg]; field_simp
    linarith
  have hb4 : -(β ^ 2 / 4) ≤ (β ^ 2 / 2) * u ^ 2 * (1 - u) * (1 - 2 * u) := by
    have hu2 : 0 ≤ u ^ 2 * (1 - u) ∧ u ^ 2 * (1 - u) ≤ 1 / 4 := ⟨by nlinarith, by nlinarith⟩
    have hprod : -(1 / 4) ≤ u ^ 2 * (1 - u) * (1 - 2 * u) := by
      nlinarith [show -1 ≤ 1 - 2 * u by linarith, show 1 - 2 * u ≤ 1 by linarith]
    nlinarith [sq_nonneg β]
  have hb5 : 1 / c_π ≤ 1 / c_π + β * u * (1 - u) := by nlinarith
  have hsplit : (β / 2) * (x / c_π + β * u) * u * (1 - u) * (1 - 2 * u) =
      (β / (2 * c_π)) * x * u * (1 - u) * (1 - 2 * u) +
        (β ^ 2 / 2) * u ^ 2 * (1 - u) * (1 - 2 * u) := by ring
  linarith

/-- Assumption 2(b) for Example 1: for $c_\pi > 0$ and $\beta > 0$, the
Schrödinger potential $\mathcal{H} = R + V_\pi$ is globally $\alpha_h$-strongly convex on
$\mathbb{R}$. -/
theorem schrodingerPotential_nonGauss_strongConvexOn {c_π β : ℝ} (hc_π : 0 < c_π) (hβ : 0 < β) :
    StrongConvexOn Set.univ (nonGaussAlphaH c_π β)
      (schrodingerPotential (nonGaussTargetPotential c_π β)) := by
  refine MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge
    (contDiff_schrodingerPotential_nonGauss c_π β) fun x v ↦ ?_
  change nonGaussAlphaH c_π β * ‖v‖ ^ 2 ≤
    hessianPotential (schrodingerPotential (nonGaussTargetPotential c_π β)) x v v
  rw [hessianPotential_real_apply]
  exact mul_le_mul_of_nonneg_right
    (nonGaussAlphaH_le_deriv2_schrodingerPotential hc_π hβ x) (sq_nonneg ‖v‖)

end SchrodingerPotentialBounds

section JointNonVacuityBenchmarks

/-- Global strong convexity of centered 1D quadratic potentials $b + a x^2$ for $c \le 2a$. -/
theorem quad_add_const_strongConvexOn {b a c : ℝ} (hc : c ≤ 2 * a) :
    StrongConvexOn Set.univ c (fun x : ℝ ↦ b + a * x ^ 2) := by
  have hC2 : ContDiff ℝ 2 (fun x : ℝ ↦ b + a * x ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  refine MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge hC2 fun x v ↦ ?_
  change c * ‖v‖ ^ 2 ≤ hessianPotential (fun y : ℝ ↦ b + a * y ^ 2) x v v
  have hd1 : deriv (fun y : ℝ ↦ b + a * y ^ 2) = fun y : ℝ ↦ (2 * a) * y := by
    ext y
    refine ((((hasDerivAt_pow 2 y).const_mul a).const_add b).congr_deriv ?_).deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hd2 : deriv (deriv (fun y : ℝ ↦ b + a * y ^ 2)) x = 2 * a := by
    rw [hd1]
    refine (((hasDerivAt_id x).const_mul (2 * a)).congr_deriv ?_).deriv
    ring
  rw [hessianPotential_real_apply, hd2]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v‖)

/-- Joint non-vacuity benchmark for the 1D non-Gaussian target (`\label{ex:nongauss}`, lines
467–471): at $c_\pi = 2$, $\beta = 1/2$, $\sigma_0^2 = 1$, $\delta = 1/2$, the pair
$(V_\pi, V_0)$ satisfies `WassersteinLogConcaveAssumptions` with $\alpha_h > 0$, lies in the
negative curvature-deficit regime $\alpha_h - L_\pi < 0$, and satisfies
$b^2 = (L_\pi - \alpha_h) / 2 < \alpha_\pi / 4$. -/
theorem example_nonGauss_joint_assumptions :
    WassersteinLogConcaveAssumptions (nonGaussTargetPotential 2 (1 / 2))
      (quadraticInitialPotential 1) (1 / 2) (1 / 2 + 1 / 8) 1 1 (1 / 2)
      (1 - (3 / 4) * (1 / 2 + 1 / 8)) (nonGaussAlphaH 2 (1 / 2)) ∧
    nonGaussAlphaH 2 (1 / 2) - (1 / 2 + 1 / 8) < 0 ∧
    ((1 / 2 + 1 / 8) - nonGaussAlphaH 2 (1 / 2)) / 2 < (1 / 2) / 4 := by
  have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hα_h_eq : nonGaussAlphaH 2 (1 / 2) = 1 / 2 - 1 / (8 * Real.exp 1) := by
    rw [nonGaussAlphaH_apply]
    field_simp
    ring
  have hinv_pos : 0 < 1 / (8 * Real.exp 1) := by positivity
  have hinv_lt : 1 / (8 * Real.exp 1) < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hα_h_pos : 0 < nonGaussAlphaH 2 (1 / 2) := by linarith
  have hα_h_lt : nonGaussAlphaH 2 (1 / 2) < 1 / 2 := by linarith
  refine ⟨(wassersteinLogConcaveAssumptions_iff (nonGaussTargetPotential 2 (1 / 2))
    (quadraticInitialPotential 1) (1 / 2) (1 / 2 + 1 / 8) 1 1 (1 / 2)
    (1 - (3 / 4) * (1 / 2 + 1 / 8)) (nonGaussAlphaH 2 (1 / 2))).mpr ?_,
    by linarith, by linarith⟩
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, ?_, hα_h_pos,
    contDiff_schrodingerPotential_nonGauss 2 (1 / 2),
    schrodingerPotential_nonGauss_strongConvexOn (by norm_num) (by norm_num)⟩
  · have h := nonGaussTargetPotential_strongLogConcaveSmooth
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : (1 : ℝ) / 2 + (1 / 2) / 4 = 1 / 2 + 1 / 8 := by norm_num
    rwa [heq] at h
  · have h := quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 1)
    have heq : (1 : ℝ) / 1 = 1 := by norm_num
    rwa [heq] at h
  · have h := nonGaussInitialDiff_strongConvexOn (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num)
    have heq : (1 : ℝ) / 1 - ((1 + 1 / 2) / 2) * (1 / 2 + (1 / 2) / 4) =
        1 - (3 / 4) * (1 / 2 + 1 / 8) := by norm_num
    rwa [heq] at h

/-- Joint non-vacuity benchmark for the 1D Gaussian regime (Section 3, Remark 1 & Figure 1): at
$c_\pi = 2$, $\sigma_0^2 = 1$, $\delta = 1/2$, the pair $(V_\pi, V_0)$ satisfies
`WassersteinLogConcaveAssumptions` with $\alpha_h = 1 / 8 + 1 / 2$ in the positive
curvature-excess regime $0 < \alpha_h - L_\pi$. -/
theorem example_gauss_joint_assumptions :
    WassersteinLogConcaveAssumptions (quadraticInitialPotential 2)
      (quadraticInitialPotential 1) (1 / 2) (1 / 2) 1 1 (1 / 2)
      (1 - (3 / 4) * (1 / 2)) (1 / 8 + 1 / 2) ∧
    (0 : ℝ) < (1 / 8 + 1 / 2) - 1 / 2 := by
  have hschrod_eq : schrodingerPotential (quadraticInitialPotential 2) =
      fun x : ℝ ↦ -(1 / 4 : ℝ) + (5 / 16 : ℝ) * x ^ 2 := by
    ext x
    rw [schrodingerPotential_apply, schrodingerKinetic_apply, laplacian_real_eq_deriv2,
      gradient_real_eq_deriv, deriv2_quadraticInitialPotential,
      deriv_quadraticInitialPotential, quadraticInitialPotential_apply, Real.norm_eq_abs, sq_abs]
    ring
  have hdiff_eq : (fun x : ℝ ↦ quadraticInitialPotential 1 x -
      ((1 + (1 / 2 : ℝ)) / 2) * quadraticInitialPotential 2 x) =
      fun x : ℝ ↦ (0 : ℝ) + (5 / 16 : ℝ) * x ^ 2 := by
    ext x
    simp only [quadraticInitialPotential_apply]
    ring
  have hschrod_C2 : ContDiff ℝ 2 (schrodingerPotential (quadraticInitialPotential 2)) := by
    rw [hschrod_eq]
    exact contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  refine ⟨(wassersteinLogConcaveAssumptions_iff (quadraticInitialPotential 2)
    (quadraticInitialPotential 1) (1 / 2) (1 / 2) 1 1 (1 / 2)
    (1 - (3 / 4) * (1 / 2)) (1 / 8 + 1 / 2)).mpr ?_, by norm_num⟩
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, hschrod_C2, ?_⟩
  · exact quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 2)
  · have h := quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 1)
    have heq : (1 : ℝ) / 1 = 1 := by norm_num
    rwa [heq] at h
  · rw [hdiff_eq]
    exact quad_add_const_strongConvexOn (by norm_num)
  · rw [hschrod_eq]
    exact quad_add_const_strongConvexOn (by norm_num)

end JointNonVacuityBenchmarks

end Papers.arxiv_2609_18118

end

end
