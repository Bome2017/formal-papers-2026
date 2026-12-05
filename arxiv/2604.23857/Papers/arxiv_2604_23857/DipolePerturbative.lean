module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathy K. R., Rickmoy Samanta,
   "Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections",
   arXiv:2604.23857 (v2), https://arxiv.org/abs/2604.23857v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23857.TorusGeometricCorrections
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbative Dynamics of Equal Opposite-Sign Dipoles on the Flat Torus

Formalizes Section 5.1 (`\label{perts}`, equal opposite-sign dipole, lines 987–1097) of
Aswathy K. R. and Rickmoy Samanta, *Dissipative Vortex Binaries in Compact Fluid Domains with
Geometric Corrections* (`arXiv:2604.23857v2`).
-/

namespace Papers.arxiv_2604_23857

public section

open Filter Topology

/-! ### 1. Zeroth-Order Planar Solution & Autonomous Torus-Corrected Angular Dynamics -/

/-- Zeroth-order planar squared separation $R_0(t) = R_i - \frac{2\Gamma\gamma}{\pi} t$. -/
noncomputable def dipoleZerothSqR (Γ γ Rᵢ t : ℝ) : ℝ := Rᵢ - 2 * Γ * γ / Real.pi * t

theorem dipoleZerothSqR_def :
    dipoleZerothSqR = fun Γ γ Rᵢ t ↦ Rᵢ - 2 * Γ * γ / Real.pi * t := by rfl

@[simp] theorem dipoleZerothSqR_apply (Γ γ Rᵢ t : ℝ) :
    dipoleZerothSqR Γ γ Rᵢ t = Rᵢ - 2 * Γ * γ / Real.pi * t := by rfl

/-- Zeroth-order planar dipole orientation $\theta_0(t) = \theta_i$. -/
def dipoleZerothTheta (θᵢ _t : ℝ) : ℝ := θᵢ

theorem dipoleZerothTheta_def : dipoleZerothTheta = fun θᵢ _t ↦ θᵢ := by rfl

@[simp] theorem dipoleZerothTheta_apply (θᵢ t : ℝ) : dipoleZerothTheta θᵢ t = θᵢ := by rfl

/-- Auxiliary tangent variable $q(t) = \tan\theta_i\, e^{-4\Gamma\gamma a t}$. -/
noncomputable def dipoleTanQ (Γ γ a θᵢ t : ℝ) : ℝ :=
  Real.tan θᵢ * Real.exp (-4 * Γ * γ * a * t)

theorem dipoleTanQ_def :
    dipoleTanQ = fun Γ γ a θᵢ t ↦ Real.tan θᵢ * Real.exp (-4 * Γ * γ * a * t) := by rfl

@[simp] theorem dipoleTanQ_apply (Γ γ a θᵢ t : ℝ) :
    dipoleTanQ Γ γ a θᵢ t = Real.tan θᵢ * Real.exp (-4 * Γ * γ * a * t) := by rfl

/-- Exact autonomous torus-corrected dipole angle
$\theta(t) = \tan^{-1}(\tan\theta_i\, e^{-4\Gamma\gamma a t})$. -/
noncomputable def dipolePerturbTheta (Γ γ a θᵢ t : ℝ) : ℝ :=
  Real.arctan (dipoleTanQ Γ γ a θᵢ t)

theorem dipolePerturbTheta_def :
    dipolePerturbTheta = fun Γ γ a θᵢ t ↦ Real.arctan (dipoleTanQ Γ γ a θᵢ t) := by rfl

@[simp] theorem dipolePerturbTheta_apply (Γ γ a θᵢ t : ℝ) :
    dipolePerturbTheta Γ γ a θᵢ t = Real.arctan (dipoleTanQ Γ γ a θᵢ t) := by rfl

/-- Tangent identity $\tan\theta(t) = q(t) = \tan\theta_i\, e^{-4\Gamma\gamma a t}$. -/
theorem tan_dipolePerturbTheta (Γ γ a θᵢ t : ℝ) :
    Real.tan (dipolePerturbTheta Γ γ a θᵢ t) = dipoleTanQ Γ γ a θᵢ t := by
  rw [dipolePerturbTheta_apply, Real.tan_arctan]

/-- Initial value $\theta(0) = \theta_i$ for $\theta_i \in (-\pi/2, \pi/2)$. -/
theorem dipolePerturbTheta_zero (Γ γ a : ℝ) {θᵢ : ℝ}
    (hθ : θᵢ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    dipolePerturbTheta Γ γ a θᵢ 0 = θᵢ := by
  rw [dipolePerturbTheta_apply, dipoleTanQ_apply, mul_zero, Real.exp_zero, mul_one,
    Real.arctan_tan hθ.1 hθ.2]

private theorem hasDerivAt_const_mul_var (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa only [id, mul_one] using (hasDerivAt_id t).const_mul c

private theorem hasDerivAt_dipoleTanQ (Γ γ a θᵢ t : ℝ) :
    HasDerivAt (dipoleTanQ Γ γ a θᵢ) (-4 * Γ * γ * a * dipoleTanQ Γ γ a θᵢ t) t :=
  ((Real.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_var (-4 * Γ * γ * a) t)).const_mul
    (Real.tan θᵢ) |>.congr_deriv (by simp only [dipoleTanQ_apply]; ring)

/-- Exact autonomous angular ODE $\dot{\theta}(t) = -2\Gamma\gamma a \sin(2\theta(t))$ satisfied
by `dipolePerturbTheta` for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_dipolePerturbTheta (Γ γ a θᵢ t : ℝ) :
    HasDerivAt (dipolePerturbTheta Γ γ a θᵢ)
      (dipoleTorusThetaDot Γ γ a (dipolePerturbTheta Γ γ a θᵢ t)) t := by
  have harctan := (Real.hasDerivAt_arctan (dipoleTanQ Γ γ a θᵢ t)).comp t
    (hasDerivAt_dipoleTanQ Γ γ a θᵢ t)
  set u := dipoleTanQ Γ γ a θᵢ t
  have hne : √(1 + u ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  rw [dipoleTorusThetaDot_apply, dipolePerturbTheta_apply, Real.sin_two_mul, Real.sin_arctan,
    Real.cos_arctan]
  refine harctan.congr_deriv ?_
  field_simp [hne, hden]; rw [Real.sq_sqrt (by positivity)]; ring

/-! ### 2. Integrating-Factor Radial Solution `R(t)` -/

/-- Integrating-factor exponent
$M(t) = 4\Gamma\gamma(a + b)t + \log\!\left(\frac{1 + q(t)^2}{1 + \tan^2\theta_i}\right)$. -/
noncomputable def dipoleIntegratingExponent (Γ γ a b θᵢ t : ℝ) : ℝ :=
  4 * Γ * γ * (a + b) * t +
    Real.log ((1 + (dipoleTanQ Γ γ a θᵢ t) ^ 2) / (1 + (Real.tan θᵢ) ^ 2))

theorem dipoleIntegratingExponent_def :
    dipoleIntegratingExponent = fun Γ γ a b θᵢ t ↦ 4 * Γ * γ * (a + b) * t +
      Real.log ((1 + (dipoleTanQ Γ γ a θᵢ t) ^ 2) / (1 + (Real.tan θᵢ) ^ 2)) := by rfl

@[simp] theorem dipoleIntegratingExponent_apply (Γ γ a b θᵢ t : ℝ) :
    dipoleIntegratingExponent Γ γ a b θᵢ t = 4 * Γ * γ * (a + b) * t +
      Real.log ((1 + (dipoleTanQ Γ γ a θᵢ t) ^ 2) / (1 + (Real.tan θᵢ) ^ 2)) := by rfl

/-- Integrating-factor radial solution
$R(t) = e^{M(t)}\left[R_i - \frac{2\Gamma\gamma}{\pi}\int_0^t e^{-M(s)}\,ds\right]$. -/
noncomputable def dipolePerturbSqRIntegral (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  Real.exp (dipoleIntegratingExponent Γ γ a b θᵢ t) * (Rᵢ - (2 * Γ * γ / Real.pi) *
    ∫ s in (0 : ℝ)..t, Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s))

theorem dipolePerturbSqRIntegral_def :
    dipolePerturbSqRIntegral = fun Γ γ a b Rᵢ θᵢ t ↦
      Real.exp (dipoleIntegratingExponent Γ γ a b θᵢ t) * (Rᵢ - (2 * Γ * γ / Real.pi) *
        ∫ s in (0 : ℝ)..t, Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s)) := by rfl

@[simp] theorem dipolePerturbSqRIntegral_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ t =
      Real.exp (dipoleIntegratingExponent Γ γ a b θᵢ t) * (Rᵢ - (2 * Γ * γ / Real.pi) *
        ∫ s in (0 : ℝ)..t, Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s)) := by rfl

/-- Initial value $M(0) = 0$ of the integrating-factor exponent. -/
theorem dipoleIntegratingExponent_zero (Γ γ a b θᵢ : ℝ) :
    dipoleIntegratingExponent Γ γ a b θᵢ 0 = 0 := by
  have hpos : 0 < 1 + (Real.tan θᵢ) ^ 2 := by positivity
  rw [dipoleIntegratingExponent_apply, dipoleTanQ_apply]; simp [div_self hpos.ne']

/-- Derivative of the integrating-factor exponent:
$M'(t) = 4\Gamma\gamma\bigl(b + a\cos(2\theta(t))\bigr)$. -/
theorem hasDerivAt_dipoleIntegratingExponent (Γ γ a b θᵢ t : ℝ) :
    HasDerivAt (dipoleIntegratingExponent Γ γ a b θᵢ)
      (4 * Γ * γ * (b + a * Real.cos (2 * dipolePerturbTheta Γ γ a θᵢ t))) t := by
  set q := dipoleTanQ Γ γ a θᵢ
  have hnum : HasDerivAt (fun s ↦ 1 + (q s) ^ 2) (2 * q t * (-4 * Γ * γ * a * q t)) t := by
    simpa [q] using ((hasDerivAt_dipoleTanQ Γ γ a θᵢ t).pow 2).const_add 1
  have hden_pos : 0 < 1 + (Real.tan θᵢ) ^ 2 := by positivity
  have hnum_pos : 0 < 1 + (q t) ^ 2 := by positivity
  have hlog := (hnum.div_const (1 + (Real.tan θᵢ) ^ 2)).log (div_pos hnum_pos hden_pos).ne'
  rw [dipolePerturbTheta_apply, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
    Real.sq_sqrt (by positivity)]
  refine ((hasDerivAt_const_mul_var (4 * Γ * γ * (a + b)) t).add hlog).congr_deriv ?_
  dsimp [q]; field_simp [hnum_pos.ne', hden_pos.ne']; ring

private theorem continuous_dipoleIntegratingExponent (Γ γ a b θᵢ : ℝ) :
    Continuous (dipoleIntegratingExponent Γ γ a b θᵢ) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_dipoleIntegratingExponent Γ γ a b θᵢ t).continuousAt

/-- Initial value $R(0) = R_i$ of the integrating-factor radial solution. -/
theorem dipolePerturbSqRIntegral_zero (Γ γ a b Rᵢ θᵢ : ℝ) :
    dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ 0 = Rᵢ := by
  rw [dipolePerturbSqRIntegral_apply, dipoleIntegratingExponent_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_same, mul_zero, sub_zero]

/-- Planar recovery $R(t) = R_i - \frac{2\Gamma\gamma}{\pi} t$ at $a = b = 0$. -/
theorem dipolePerturbSqRIntegral_zero_geom (Γ γ Rᵢ θᵢ t : ℝ) :
    dipolePerturbSqRIntegral Γ γ 0 0 Rᵢ θᵢ t = dipoleZerothSqR Γ γ Rᵢ t := by
  have hM : ∀ s : ℝ, dipoleIntegratingExponent Γ γ 0 0 θᵢ s = 0 := fun s ↦ by
    have hpos : 0 < 1 + (Real.tan θᵢ) ^ 2 := by positivity
    simp [dipoleIntegratingExponent_apply, dipoleTanQ_apply, div_self hpos.ne']
  rw [dipolePerturbSqRIntegral_apply, dipoleZerothSqR_apply, hM t, Real.exp_zero, one_mul]
  simp_rw [hM, neg_zero, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero]

/-- Exact radial ODE $\dot{R}(t) = -\frac{2\Gamma\gamma}{\pi} + 4\Gamma\gamma b R(t) +
4\Gamma\gamma a R(t) \cos(2\theta(t))$ satisfied by `dipolePerturbSqRIntegral`. -/
theorem hasDerivAt_dipolePerturbSqRIntegral (Γ γ a b Rᵢ θᵢ t : ℝ) :
    HasDerivAt (dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ)
      (dipoleTorusSqRDot Γ γ a b
        (dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ t)
        (dipolePerturbTheta Γ γ a θᵢ t)) t := by
  set M := dipoleIntegratingExponent Γ γ a b θᵢ
  have hexpM : HasDerivAt (fun s ↦ Real.exp (M s))
      (Real.exp (M t) * (4 * Γ * γ * (b + a * Real.cos (2 * dipolePerturbTheta Γ γ a θᵢ t)))) t :=
    (Real.hasDerivAt_exp (M t)).comp t (hasDerivAt_dipoleIntegratingExponent Γ γ a b θᵢ t)
  have hint_cont : Continuous (fun s ↦ Real.exp (-M s)) :=
    (continuous_dipoleIntegratingExponent Γ γ a b θᵢ).neg.rexp
  have hint : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (-M s)) (Real.exp (-M t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  have hbrack : HasDerivAt
      (fun u ↦ Rᵢ - (2 * Γ * γ / Real.pi) * ∫ s in (0 : ℝ)..u, Real.exp (-M s))
      (-((2 * Γ * γ / Real.pi) * Real.exp (-M t))) t := by
    simpa [sub_eq_add_neg] using (hint.const_mul (2 * Γ * γ / Real.pi)).neg.const_add Rᵢ
  rw [dipoleTorusSqRDot_apply, dipolePerturbSqRIntegral_apply]
  refine (hexpM.mul hbrack).congr_deriv ?_
  have hexp_inv : Real.exp (M t) * Real.exp (-M t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(2 * Γ * γ / Real.pi) * hexp_inv

/-! ### 3. Gauss Hypergeometric `₂F₁` Closed Form, Case-1 Disproof, and Repair -/

/-- Repaired Gauss hypergeometric closed form for `R(t)` using `+4 Γ γ (a - b) t`. -/
noncomputable def dipolePerturbSqRHypergeomRepaired (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  (Real.exp (4 * Γ * γ * (a + b) * t) *
      (1 + (Real.tan θᵢ) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) / (1 + (Real.tan θᵢ) ^ 2)) *
    (Rᵢ + (1 + (Real.tan θᵢ) ^ 2) / (2 * Real.pi * (a - b) * (Real.tan θᵢ) ^ 2) *
      (₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a)) (-(1 / (Real.tan θᵢ) ^ 2)) -
        Real.exp (4 * Γ * γ * (a - b) * t) * ₂F₁ (1 : ℝ) ((a - b) / (2 * a))
          (3 / 2 - b / (2 * a)) (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2))))

theorem dipolePerturbSqRHypergeomRepaired_def :
    dipolePerturbSqRHypergeomRepaired = fun Γ γ a b Rᵢ θᵢ t ↦
      (Real.exp (4 * Γ * γ * (a + b) * t) *
          (1 + (Real.tan θᵢ) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) / (1 + (Real.tan θᵢ) ^ 2)) *
        (Rᵢ + (1 + (Real.tan θᵢ) ^ 2) / (2 * Real.pi * (a - b) * (Real.tan θᵢ) ^ 2) *
          (₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a)) (-(1 / (Real.tan θᵢ) ^ 2)) -
            Real.exp (4 * Γ * γ * (a - b) * t) * ₂F₁ (1 : ℝ) ((a - b) / (2 * a))
              (3 / 2 - b / (2 * a)) (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2)))) := by
  rfl

@[simp] theorem dipolePerturbSqRHypergeomRepaired_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ θᵢ t =
      (Real.exp (4 * Γ * γ * (a + b) * t) *
          (1 + (Real.tan θᵢ) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) / (1 + (Real.tan θᵢ) ^ 2)) *
        (Rᵢ + (1 + (Real.tan θᵢ) ^ 2) / (2 * Real.pi * (a - b) * (Real.tan θᵢ) ^ 2) *
          (₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a)) (-(1 / (Real.tan θᵢ) ^ 2)) -
            Real.exp (4 * Γ * γ * (a - b) * t) * ₂F₁ (1 : ℝ) ((a - b) / (2 * a))
              (3 / 2 - b / (2 * a)) (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2)))) := by
  rfl

/-- Printed Gauss hypergeometric formula from Section 5.1 with `-4 Γ γ (a - b) t`. -/
noncomputable def dipolePerturbSqRHypergeomPrinted (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  (Real.exp (4 * Γ * γ * (a + b) * t) *
      (1 + (Real.tan θᵢ) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) / (1 + (Real.tan θᵢ) ^ 2)) *
    (Rᵢ + (1 + (Real.tan θᵢ) ^ 2) / (2 * Real.pi * (a - b) * (Real.tan θᵢ) ^ 2) *
      (₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a)) (-(1 / (Real.tan θᵢ) ^ 2)) -
        Real.exp (-4 * Γ * γ * (a - b) * t) * ₂F₁ (1 : ℝ) ((a - b) / (2 * a))
          (3 / 2 - b / (2 * a)) (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2))))

theorem dipolePerturbSqRHypergeomPrinted_def :
    dipolePerturbSqRHypergeomPrinted = fun Γ γ a b Rᵢ θᵢ t ↦
      (Real.exp (4 * Γ * γ * (a + b) * t) *
          (1 + (Real.tan θᵢ) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) / (1 + (Real.tan θᵢ) ^ 2)) *
        (Rᵢ + (1 + (Real.tan θᵢ) ^ 2) / (2 * Real.pi * (a - b) * (Real.tan θᵢ) ^ 2) *
          (₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a)) (-(1 / (Real.tan θᵢ) ^ 2)) -
            Real.exp (-4 * Γ * γ * (a - b) * t) * ₂F₁ (1 : ℝ) ((a - b) / (2 * a))
              (3 / 2 - b / (2 * a)) (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2)))) := by
  rfl

@[simp] theorem dipolePerturbSqRHypergeomPrinted_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    dipolePerturbSqRHypergeomPrinted Γ γ a b Rᵢ θᵢ t =
      (Real.exp (4 * Γ * γ * (a + b) * t) *
          (1 + (Real.tan θᵢ) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) / (1 + (Real.tan θᵢ) ^ 2)) *
        (Rᵢ + (1 + (Real.tan θᵢ) ^ 2) / (2 * Real.pi * (a - b) * (Real.tan θᵢ) ^ 2) *
          (₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a)) (-(1 / (Real.tan θᵢ) ^ 2)) -
            Real.exp (-4 * Γ * γ * (a - b) * t) * ₂F₁ (1 : ℝ) ((a - b) / (2 * a))
              (3 / 2 - b / (2 * a)) (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2)))) := by
  rfl

private theorem coeff_one_alpha_succ (α : ℝ) (hα : ∀ n : ℕ, α + n ≠ 0) (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 : ℝ) α (α + 1) n = α / (α + n) := by
  have hmul : ∀ m : ℕ,
      (ascPochhammer ℝ m).eval (α + 1) * α = (ascPochhammer ℝ m).eval α * (α + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one]
      linear_combination (α + 1 + k) * ih
  have hpoch : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_ne_zero ih (by simpa [add_assoc, add_comm (1 : ℝ), Nat.cast_succ] using hα (k + 1))
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  have h1 : ((n.factorial : ℕ) : ℝ)⁻¹ * ((n.factorial : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [eq_div_iff (hα n)]
  calc ((n.factorial : ℕ) : ℝ)⁻¹ * ((n.factorial : ℕ) : ℝ) * (ascPochhammer ℝ n).eval α *
        ((ascPochhammer ℝ n).eval (α + 1))⁻¹ * (α + (n : ℝ))
      = (((n.factorial : ℕ) : ℝ)⁻¹ * ((n.factorial : ℕ) : ℝ)) *
          ((ascPochhammer ℝ n).eval α * (α + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval (α + 1))⁻¹ := by ring
    _ = α := by rw [h1, one_mul, ← hmul n]; field_simp [hpoch]

private theorem hasFPowerSeriesOnBall_hypergeom (a b c : ℝ) :
    HasFPowerSeriesOnBall (₂F₁ a b c : ℝ → ℝ) (ordinaryHypergeometricSeries ℝ a b c) 0 1 := by
  have hrad : (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
    by_cases h : ∀ k : ℕ, (k : ℝ) ≠ -a ∧ (k : ℝ) ≠ -b ∧ (k : ℝ) ≠ -c
    · exact (ordinaryHypergeometricSeries_radius_eq_one ℝ a b c h).ge
    · push Not at h; obtain ⟨k, hk⟩ := h
      by_cases ha : (k : ℝ) = -a
      · rw [show a =
        -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₁]; exact le_top
      · by_cases hb : (k : ℝ) = -b
        · rw [show b = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₂]
          exact le_top
        · have := hk ha hb
          rw [show c = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₃]
          exact le_top
  exact ((ordinaryHypergeometricSeries ℝ a b c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad

private theorem hasSum_hypergeom_one_alpha (α : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient 1 α (α + 1) n * z ^ n)
      (₂F₁ (1 : ℝ) α (α + 1) z) := by
  have hball := hasFPowerSeriesOnBall_hypergeom (1 : ℝ) α (α + 1)
  have hz_eball : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]; exact ENNReal.ofReal_lt_one.mpr hz
  set p := ordinaryHypergeometricSeries ℝ 1 α (α + 1)
  simpa only [sub_zero, p, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
    hball.hasSum_sub hz_eball

private theorem hasDerivAt_hypergeom_ode (α : ℝ) (hα : ∀ n : ℕ, α + n ≠ 0) {z : ℝ} (hz : |z| < 1) :
    ∃ f' : ℝ, HasDerivAt (₂F₁ (1 : ℝ) α (α + 1)) f' z ∧
      z * f' + α * ₂F₁ (1 : ℝ) α (α + 1) z = α / (1 - z) := by
  have hball := hasFPowerSeriesOnBall_hypergeom (1 : ℝ) α (α + 1)
  have hz_eball : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]; exact ENNReal.ofReal_lt_one.mpr hz
  have hf_deriv := hball.hasFDerivAt (by rwa [← eNorm_eq_nnNorm, ← edist_zero_right])
  rw [zero_add] at hf_deriv
  set p := ordinaryHypergeometricSeries ℝ 1 α (α + 1)
  set f' : ℝ := continuousMultilinearCurryFin1 ℝ ℝ ℝ (p.changeOrigin z 1) 1
  have hderiv_sum : HasSum (fun n ↦ p.derivSeries.coeff n 1 * z ^ n) f' := by
    have h3 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum (hball.fderiv.hasSum_sub hz_eball)
    rw [hf_deriv.fderiv] at h3; simp only [ContinuousLinearMap.apply_apply, sub_zero] at h3
    exact h3.congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]; simp [smul_eq_mul, mul_comm]
  have hz_deriv_sum : HasSum
      (fun n : ℕ ↦ (n : ℝ) * ordinaryHypergeometricCoefficient 1 α (α + 1) n * z ^ n) (z * f') := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
    refine (hderiv_sum.mul_left z).congr_fun fun m ↦ ?_
    rw [FormalMultilinearSeries.derivSeries_coeff_one, nsmul_eq_mul]
    have hcoeff : p.coeff (m + 1) = ordinaryHypergeometricCoefficient 1 α (α + 1) (m + 1) := by
      have h1 := ordinaryHypergeometricSeries_apply_eq (𝔸 := ℝ) (1 : ℝ) α (α + 1) (1 : ℝ) (m + 1)
      rwa [one_pow, smul_eq_mul, mul_one] at h1
    rw [hcoeff, pow_succ]; push_cast; ring
  have hval_sum := hasSum_hypergeom_one_alpha α hz
  have hgeom : HasSum (fun n : ℕ ↦ α * z ^ n) (α / (1 - z)) := by
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_abs_lt_one hz).mul_left α
  refine ⟨f', hf_deriv.hasDerivAt,
    (hz_deriv_sum.add (hval_sum.mul_left α)).unique (hgeom.congr_fun fun n ↦ ?_)⟩
  rw [coeff_one_alpha_succ α hα n]; field_simp [hα n]; ring

private theorem hasDerivAt_hypergeom_bracket {Γ γ a b θᵢ : ℝ}
    (ha : a ≠ 0) (hq : Real.tan θᵢ ≠ 0) (hc : ∀ n : ℕ, (a - b) / (2 * a) + n ≠ 0)
    {s : ℝ} (hs : Real.exp (8 * a * Γ * γ * s) / (Real.tan θᵢ) ^ 2 < 1) :
    HasDerivAt
      (fun u : ℝ ↦ Real.exp (4 * Γ * γ * (a - b) * u) *
        ₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a))
          (-(Real.exp (8 * a * Γ * γ * u) / (Real.tan θᵢ) ^ 2)))
      (4 * Γ * γ * (a - b) * ((Real.tan θᵢ) ^ 2 / (1 + (Real.tan θᵢ) ^ 2)) *
        Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s)) s := by
  set qᵢ := Real.tan θᵢ; set α := (a - b) / (2 * a)
  rw [show 3 / 2 - b / (2 * a) = α + 1 by dsimp [α]; field_simp [ha]; ring]
  set z : ℝ → ℝ := fun u ↦ -(Real.exp (8 * a * Γ * γ * u) / qᵢ ^ 2)
  have hz_abs : |z s| < 1 := by
    dsimp [z]; rw [abs_neg, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_ne_zero hq))]; exact hs
  obtain ⟨f', hf'_deriv, hf'_eq⟩ := hasDerivAt_hypergeom_ode α hc hz_abs
  have hz_deriv : HasDerivAt z ((8 * a * Γ * γ) * z s) s :=
    (((Real.hasDerivAt_exp _).comp s (hasDerivAt_const_mul_var (8 * a * Γ * γ) s)).div_const
      (qᵢ ^ 2)).neg.congr_deriv (by dsimp [z]; ring)
  have hexp_pref : HasDerivAt (fun u ↦ Real.exp ((4 * Γ * γ * (a - b)) * u))
      (Real.exp ((4 * Γ * γ * (a - b)) * s) * (4 * Γ * γ * (a - b))) s :=
    (Real.hasDerivAt_exp _).comp s (hasDerivAt_const_mul_var (4 * Γ * γ * (a - b)) s)
  refine (hexp_pref.mul (hf'_deriv.comp s hz_deriv)).congr_deriv ?_
  have h1q_pos : 0 < 1 + qᵢ ^ 2 := by positivity
  have h1qt_pos : 0 < 1 + (dipoleTanQ Γ γ a θᵢ s) ^ 2 := by positivity
  have hlog_eq : Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s) =
      Real.exp (-4 * Γ * γ * (a + b) * s) *
        ((1 + qᵢ ^ 2) / (1 + (dipoleTanQ Γ γ a θᵢ s) ^ 2)) := by
    rw [dipoleIntegratingExponent_apply, neg_add, Real.exp_add,
      show -(4 * Γ * γ * (a + b) * s) = -4 * Γ * γ * (a + b) * s by ring]
    congr 1; rw [Real.exp_neg, Real.exp_log (div_pos h1qt_pos h1q_pos), inv_div]
  have hderiv_id : Real.exp (4 * Γ * γ * (a - b) * s) * (4 * Γ * γ * (a - b)) *
        (₂F₁ (1 : ℝ) α (α + 1) ∘ z) s +
      Real.exp (4 * Γ * γ * (a - b) * s) * (f' * (8 * a * Γ * γ * z s)) =
      8 * a * Γ * γ * Real.exp (4 * Γ * γ * (a - b) * s) *
        (z s * f' + α * ₂F₁ (1 : ℝ) α (α + 1) (z s)) := by
    simp only [Function.comp_apply]; dsimp [α]; field_simp [ha]; ring
  have h_one_sub_z : 1 - z s =
      (1 + (dipoleTanQ Γ γ a θᵢ s) ^ 2) * Real.exp (8 * a * Γ * γ * s) / qᵢ ^ 2 := by
    dsimp [z]; rw [dipoleTanQ_apply, mul_pow, ← Real.exp_nat_mul, sub_neg_eq_add,
      show (2 : ℕ) * (-4 * Γ * γ * a * s) = -(8 * a * Γ * γ * s) by ring]
    field_simp [hq]; dsimp [qᵢ]
    rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
      add_comm]
  have hexp_rel : Real.exp (4 * Γ * γ * (a - b) * s) / Real.exp (8 * a * Γ * γ * s) =
      Real.exp (-4 * Γ * γ * (a + b) * s) := by rw [← Real.exp_sub]; congr 1; ring
  rw [hderiv_id, hf'_eq, hlog_eq, h_one_sub_z]; dsimp [α]
  have h1qt_ne : 1 + (dipoleTanQ Γ γ a θᵢ s) ^ 2 ≠ 0 := h1qt_pos.ne'
  have hexp8_ne : Real.exp (8 * a * Γ * γ * s) ≠ 0 := Real.exp_ne_zero _
  calc 8 * a * Γ * γ * Real.exp (4 * Γ * γ * (a - b) * s) *
        (((a - b) / (2 * a)) /
          ((1 + (dipoleTanQ Γ γ a θᵢ s) ^ 2) * Real.exp (8 * a * Γ * γ * s) / qᵢ ^ 2))
      = 4 * Γ * γ * (a - b) * qᵢ ^ 2 *
          (Real.exp (4 * Γ * γ * (a - b) * s) / Real.exp (8 * a * Γ * γ * s)) /
          (1 + (dipoleTanQ Γ γ a θᵢ s) ^ 2) := by field_simp [ha, hq, h1qt_ne, hexp8_ne]; ring
    _ = 4 * Γ * γ * (a - b) * (qᵢ ^ 2 / (1 + qᵢ ^ 2)) *
          (Real.exp (-4 * Γ * γ * (a + b) * s) *
            ((1 + qᵢ ^ 2) / (1 + (dipoleTanQ Γ γ a θᵢ s) ^ 2))) := by
        rw [hexp_rel]; field_simp [h1q_pos.ne', h1qt_ne]

/-- Equality between the repaired `₂F₁` closed form and `dipolePerturbSqRIntegral`. Here
`ha : a ≠ 0`, `hc`, `h0 : 1 / (Real.tan θᵢ) ^ 2 < 1`, and
`ht : Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2 < 1` supply the non-pole and `|z| < 1`
convergence-disk domain guards for Mathlib's `ordinaryHypergeometric` (`₂F₁`). -/
theorem dipolePerturbSqRHypergeomRepaired_eq_integral {Γ γ a b Rᵢ θᵢ t : ℝ}
    (ha : a ≠ 0) (hab : a ≠ b) (hq : Real.tan θᵢ ≠ 0)
    (hc : ∀ n : ℕ, (a - b) / (2 * a) + n ≠ 0) (h0 : 1 / (Real.tan θᵢ) ^ 2 < 1)
    (ht : Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2 < 1) :
    dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ θᵢ t =
      dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ t := by
  set qᵢ := Real.tan θᵢ; set α := (a - b) / (2 * a); set c := 3 / 2 - b / (2 * a)
  set G : ℝ → ℝ := fun u ↦
    Real.exp (4 * Γ * γ * (a - b) * u) * ₂F₁ (1 : ℝ) α c (-(Real.exp (8 * a * Γ * γ * u) / qᵢ ^ 2))
  have hint_cont : Continuous (fun s ↦ 4 * Γ * γ * (a - b) * (qᵢ ^ 2 / (1 + qᵢ ^ 2)) *
      Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s)) :=
    continuous_const.mul (continuous_dipoleIntegratingExponent Γ γ a b θᵢ).neg.rexp
  have huIcc : ∀ s ∈ Set.uIcc 0 t, Real.exp (8 * a * Γ * γ * s) / (Real.tan θᵢ) ^ 2 < 1 := by
    intro s hs; have hq_sq : 0 < (Real.tan θᵢ) ^ 2 := sq_pos_of_ne_zero hq
    have hlt0 : Real.exp (8 * a * Γ * γ * 0) < (Real.tan θᵢ) ^ 2 := by
      rw [mul_zero, Real.exp_zero]; exact (div_lt_one hq_sq).mp h0
    have hltt : Real.exp (8 * a * Γ * γ * t) < (Real.tan θᵢ) ^ 2 := (div_lt_one hq_sq).mp ht
    rw [div_lt_one hq_sq]
    rcases Set.mem_uIcc.mp hs with ⟨h0s, hst⟩ | ⟨hts, hs0⟩ <;> by_cases hsign : 0 ≤ 8 * a * Γ * γ
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hsign)).trans_lt hltt
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h0s (le_of_not_ge hsign))).trans_lt hlt0
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs0 hsign)).trans_lt hlt0
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hts (le_of_not_ge hsign))).trans_lt hltt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_hypergeom_bracket ha hq hc (huIcc s hs))
    (hint_cont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hG0 : G 0 - G t = ₂F₁ (1 : ℝ) α c (-(1 / qᵢ ^ 2)) - Real.exp (4 * Γ * γ * (a - b) * t) *
      ₂F₁ (1 : ℝ) α c (-(Real.exp (8 * a * Γ * γ * t) / qᵢ ^ 2)) := by simp [G]
  have h1q_pos : 0 < 1 + qᵢ ^ 2 := by positivity
  have h1qt_pos : 0 < 1 + (dipoleTanQ Γ γ a θᵢ t) ^ 2 := by positivity
  have hexpM : Real.exp (dipoleIntegratingExponent Γ γ a b θᵢ t) =
      Real.exp (4 * Γ * γ * (a + b) * t) * (1 + qᵢ ^ 2 * Real.exp (-8 * a * Γ * γ * t)) /
        (1 + qᵢ ^ 2) := by
    rw [dipoleIntegratingExponent_apply, Real.exp_add, Real.exp_log (div_pos h1qt_pos h1q_pos),
      dipoleTanQ_apply, mul_pow, ← Real.exp_nat_mul,
      show (↑(2 : ℕ) : ℝ) * (-4 * Γ * γ * a * t) = -8 * a * Γ * γ * t by push_cast; ring]
    dsimp [qᵢ]; ring
  have h_int_eq : (1 + qᵢ ^ 2) / (2 * Real.pi * (a - b) * qᵢ ^ 2) *
      (₂F₁ (1 : ℝ) α c (-(1 / qᵢ ^ 2)) - Real.exp (4 * Γ * γ * (a - b) * t) *
        ₂F₁ (1 : ℝ) α c (-(Real.exp (8 * a * Γ * γ * t) / qᵢ ^ 2))) =
      -((2 * Γ * γ / Real.pi) *
        ∫ s in (0 : ℝ)..t, Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s)) := by
    rw [← hG0, ← neg_sub (G t) (G 0), ← hFTC]
    field_simp [h1q_pos.ne', sub_ne_zero.mpr hab, hq, Real.pi_ne_zero]; ring
  rw [dipolePerturbSqRHypergeomRepaired_apply, dipolePerturbSqRIntegral_apply, hexpM]
  dsimp [qᵢ, α, c]; rw [h_int_eq]; ring

/-- Exact radial ODE satisfied by `dipolePerturbSqRHypergeomRepaired`. Here `ha : a ≠ 0`, `hc`,
`h0 : 1 / (Real.tan θᵢ) ^ 2 < 1`, and `ht : Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2 < 1`
supply the non-pole and `|z| < 1` convergence-disk domain guards for Mathlib's
`ordinaryHypergeometric` (`₂F₁`). -/
theorem hasDerivAt_dipolePerturbSqRHypergeomRepaired {Γ γ a b Rᵢ θᵢ t : ℝ}
    (ha : a ≠ 0) (hab : a ≠ b) (hq : Real.tan θᵢ ≠ 0)
    (hc : ∀ n : ℕ, (a - b) / (2 * a) + n ≠ 0) (h0 : 1 / (Real.tan θᵢ) ^ 2 < 1)
    (ht : Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2 < 1) :
    HasDerivAt (dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ θᵢ)
      (dipoleTorusSqRDot Γ γ a b
        (dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ θᵢ t)
        (dipolePerturbTheta Γ γ a θᵢ t)) t := by
  have hev : ∀ᶠ s in 𝓝 t, Real.exp (8 * a * Γ * γ * s) / (Real.tan θᵢ) ^ 2 < 1 :=
    ((continuous_const.mul continuous_id).rexp.div_const _).continuousAt.eventually
      (Iio_mem_nhds ht)
  have heq_nhd : dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ θᵢ =ᶠ[𝓝 t]
      dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ := by
    filter_upwards [hev] with s hs
    exact dipolePerturbSqRHypergeomRepaired_eq_integral ha hab hq hc h0 hs
  have hderiv := (hasDerivAt_dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ t).congr_of_eventuallyEq heq_nhd
  rwa [dipolePerturbSqRHypergeomRepaired_eq_integral ha hab hq hc h0 ht]

private theorem printed_sub_repaired_eq {Γ γ a b Rᵢ θᵢ t : ℝ} (hab : a ≠ b) :
    dipolePerturbSqRHypergeomPrinted Γ γ a b Rᵢ θᵢ t -
      dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ θᵢ t =
      (Real.exp (4 * Γ * γ * (a + b) * t) *
          (1 + (Real.tan θᵢ) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) /
          (2 * Real.pi * (a - b) * (Real.tan θᵢ) ^ 2)) *
        (Real.exp (4 * Γ * γ * (a - b) * t) - Real.exp (-4 * Γ * γ * (a - b) * t)) *
        ₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a))
          (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan θᵢ) ^ 2)) := by
  have h1q_ne : 1 + (Real.tan θᵢ) ^ 2 ≠ 0 := by positivity
  simp only [dipolePerturbSqRHypergeomPrinted_apply, dipolePerturbSqRHypergeomRepaired_apply]
  field_simp [sub_ne_zero.mpr hab, h1q_ne, Real.pi_ne_zero]; ring

private theorem exp_neg_pi_tan_sq : (Real.tan (Real.pi / 3)) ^ 2 = 3 := by
  rw [Real.tan_pi_div_three, Real.sq_sqrt (by norm_num)]

private theorem exp_neg_pi_tan_ne : Real.tan (Real.pi / 3) ≠ 0 := fun h0 ↦ by
  have h := exp_neg_pi_tan_sq; rw [h0, zero_pow (by norm_num)] at h; norm_num at h

private theorem exp_neg_pi_alpha_pos :
    0 < (torusCoeffA (Real.exp (-Real.pi)) - torusCoeffB (Real.exp (-Real.pi))) /
      (2 * torusCoeffA (Real.exp (-Real.pi))) :=
  div_pos_of_neg_of_neg (sub_neg.mpr (torusCoeffA_exp_neg_pi_neg.trans torusCoeffB_exp_neg_pi_pos))
    (by linarith [torusCoeffA_exp_neg_pi_neg])

private theorem alternating_series_pos {g : ℕ → ℝ} {S : ℝ} (hsum : HasSum g S)
    (h01 : 0 < g 0 + g 1) (hpair : ∀ k : ℕ, 0 ≤ g (2 * k) + g (2 * k + 1)) : 0 < S := by
  have htend : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (2 * (m + 1)), g i) atTop (𝓝 S) :=
    hsum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun m0 ↦ ⟨m0, fun m hm ↦ by omega⟩)
  have hge : ∀ m : ℕ, g 0 + g 1 ≤ ∑ i ∈ Finset.range (2 * (m + 1)), g i := fun m ↦ by
    induction m with
    | zero => simp [Finset.sum_range_succ]
    | succ m ih =>
      rw [show 2 * (m + 1 + 1) = (2 * (m + 1) + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc]
      linarith [hpair (m + 1)]
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds htend hge]

private theorem exp_neg_pi_hypergeom_pos {Γ γ t : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : 0 ≤ t) :
    let a := torusCoeffA (Real.exp (-Real.pi))
    let b := torusCoeffB (Real.exp (-Real.pi))
    0 < ₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a))
      (-(Real.exp (8 * a * Γ * γ * t) / (Real.tan (Real.pi / 3)) ^ 2)) := by
  intro a b
  have ha : a < 0 := torusCoeffA_exp_neg_pi_neg
  set α : ℝ := (a - b) / (2 * a)
  set z : ℝ := -(Real.exp (8 * a * Γ * γ * t) / (Real.tan (Real.pi / 3)) ^ 2)
  have hα : 0 < α := exp_neg_pi_alpha_pos
  have hexp_le : Real.exp (8 * a * Γ * γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_pos hΓ hγ).le ht])
  have hnonneg : 0 ≤ Real.exp (8 * a * Γ * γ * t) / (Real.tan (Real.pi / 3)) ^ 2 := by positivity
  have hz_gt : -1 < z := by dsimp [z]; rw [exp_neg_pi_tan_sq]; linarith
  have hz_le0 : z ≤ 0 := by dsimp [z]; linarith
  have hbc : 3 / 2 - b / (2 * a) = α + 1 := by dsimp [α]; field_simp [ha.ne]; ring
  rw [hbc]
  let g : ℕ → ℝ := fun n ↦ (α / (α + n)) * z ^ n
  have hsum : HasSum g (₂F₁ (1 : ℝ) α (α + 1) z) :=
    (hasSum_hypergeom_one_alpha α (abs_lt.mpr ⟨hz_gt, by linarith⟩)).congr_fun fun n ↦ by
      dsimp [g]; rw [coeff_one_alpha_succ α (fun k ↦ by positivity) n]
  refine alternating_series_pos hsum ?_ ?_
  · have h0 : g 0 = 1 := by simp [g, div_self hα.ne']
    have h1 : g 1 = (α / (α + 1)) * z := by simp [g]
    have hlt : α / (α + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  · intro k
    have hpow : 0 ≤ z ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg z) k
    have hle : α / (α + (2 * k + 1 : ℕ)) ≤ α / (α + (2 * k : ℕ)) :=
      div_le_div_of_nonneg_left hα.le (by positivity) (by push_cast; linarith)
    have hmul : -(α / (α + (2 * k : ℕ))) ≤ (α / (α + (2 * k + 1 : ℕ))) * z := by
      nlinarith [div_nonneg hα.le (show 0 ≤ α + (2 * k + 1 : ℕ) by positivity)]
    rw [show g (2 * k) + g (2 * k + 1) =
        z ^ (2 * k) * (α / (α + (2 * k : ℕ)) + (α / (α + (2 * k + 1 : ℕ))) * z) by
        dsimp [g]; rw [pow_succ]; ring]
    exact mul_nonneg hpow (by linarith)

private theorem exp_neg_pi_hypergeom_eq {Γ γ Rᵢ t : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : 0 ≤ t) :
    let a := torusCoeffA (Real.exp (-Real.pi))
    let b := torusCoeffB (Real.exp (-Real.pi))
    dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ (Real.pi / 3) t =
      dipolePerturbSqRIntegral Γ γ a b Rᵢ (Real.pi / 3) t := by
  intro a b
  have ha : a < 0 := torusCoeffA_exp_neg_pi_neg; have hb : 0 < b := torusCoeffB_exp_neg_pi_pos
  have hexp_le : Real.exp (8 * a * Γ * γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_pos hΓ hγ).le ht])
  exact dipolePerturbSqRHypergeomRepaired_eq_integral ha.ne (ha.trans hb).ne exp_neg_pi_tan_ne
    (fun n ↦ (add_pos_of_pos_of_nonneg exp_neg_pi_alpha_pos (Nat.cast_nonneg n)).ne')
    (by rw [exp_neg_pi_tan_sq]; norm_num) (by rw [exp_neg_pi_tan_sq]; linarith)

/-- Case-1 ODE counterexample on the benchmark torus `ρ = e^{-π}` at `θᵢ = π / 3`: for any
`Γ > 0`, `γ > 0`, and `Rᵢ`, `dipolePerturbSqRHypergeomPrinted` (with `-4 Γ γ (a - b) t`) fails to
satisfy the radial ODE `dipoleTorusSqRDot` at `t = 0`. -/
theorem not_hasDerivAt_dipoleHypergeomPrinted_on_exp_neg_pi {Γ γ Rᵢ : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) :
    let a := torusCoeffA (Real.exp (-Real.pi))
    let b := torusCoeffB (Real.exp (-Real.pi))
    ¬ HasDerivAt (dipolePerturbSqRHypergeomPrinted Γ γ a b Rᵢ (Real.pi / 3))
        (dipoleTorusSqRDot Γ γ a b
          (dipolePerturbSqRHypergeomPrinted Γ γ a b Rᵢ (Real.pi / 3) 0)
          (dipolePerturbTheta Γ γ a (Real.pi / 3) 0)) 0 := by
  intro a b hprint
  have ha : a < 0 := torusCoeffA_exp_neg_pi_neg; have hb : 0 < b := torusCoeffB_exp_neg_pi_pos
  have hab : a ≠ b := (ha.trans hb).ne
  have hrep := hasDerivAt_dipolePerturbSqRHypergeomRepaired (Γ := Γ) (γ := γ) (Rᵢ := Rᵢ)
    ha.ne hab exp_neg_pi_tan_ne
    (fun n ↦ (add_pos_of_pos_of_nonneg exp_neg_pi_alpha_pos (Nat.cast_nonneg n)).ne')
    (by rw [exp_neg_pi_tan_sq]; norm_num)
    (by rw [mul_zero, Real.exp_zero, exp_neg_pi_tan_sq]; norm_num)
  have hval0 : dipolePerturbSqRHypergeomPrinted Γ γ a b Rᵢ (Real.pi / 3) 0 =
      dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ (Real.pi / 3) 0 := by
    simp [dipolePerturbSqRHypergeomPrinted_apply, dipolePerturbSqRHypergeomRepaired_apply]
  rw [hval0] at hprint
  have hdiff := hprint.sub hrep; rw [sub_self] at hdiff
  let D : ℝ → ℝ := fun s ↦
    Real.exp (4 * Γ * γ * (a - b) * s) - Real.exp (-4 * Γ * γ * (a - b) * s)
  let Q : ℝ → ℝ := fun s ↦
    (Real.exp (4 * Γ * γ * (a + b) * s) *
        (1 + (Real.tan (Real.pi / 3)) ^ 2 * Real.exp (-8 * a * Γ * γ * s)) /
        (2 * Real.pi * (a - b) * (Real.tan (Real.pi / 3)) ^ 2)) *
      ₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a))
        (-(Real.exp (8 * a * Γ * γ * s) / (Real.tan (Real.pi / 3)) ^ 2))
  have hD_deriv : HasDerivAt D (8 * Γ * γ * (a - b)) 0 := by
    have hexp0 : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) c 0 := fun c ↦ by
      simpa [Function.comp_def, mul_zero, Real.exp_zero] using
        (Real.hasDerivAt_exp (c * 0)).comp (0 : ℝ) (hasDerivAt_const_mul_var c 0)
    exact ((hexp0 (4 * Γ * γ * (a - b))).sub (hexp0 (-4 * Γ * γ * (a - b)))).congr_deriv (by ring)
  have hQ_deriv : DifferentiableAt ℝ Q 0 := by
    set α := (a - b) / (2 * a)
    have hz_abs : |-(Real.exp (8 * a * Γ * γ * 0) / (Real.tan (Real.pi / 3)) ^ 2)| < 1 := by
      rw [mul_zero, Real.exp_zero, exp_neg_pi_tan_sq]; norm_num
    obtain ⟨f', hf', _⟩ := hasDerivAt_hypergeom_ode α
      (fun n ↦ (add_pos_of_pos_of_nonneg exp_neg_pi_alpha_pos (Nat.cast_nonneg n)).ne') hz_abs
    have hF_diff : DifferentiableAt ℝ
        (fun s ↦ ₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a))
          (-(Real.exp (8 * a * Γ * γ * s) / (Real.tan (Real.pi / 3)) ^ 2))) 0 := by
      rw [show 3 / 2 - b / (2 * a) = α + 1 by dsimp [α]; field_simp [ha.ne]; ring]
      exact hf'.differentiableAt.comp 0 ((differentiableAt_id.const_mul _).exp.div_const _).neg
    exact ((((differentiableAt_id.const_mul _).exp.mul ((differentiableAt_const _).add
      ((differentiableAt_id.const_mul _).exp.const_mul _))).div_const _)).mul hF_diff
  have hprod : HasDerivAt (fun s ↦ D s * Q s) ((8 * Γ * γ * (a - b)) * Q 0) 0 :=
    (hD_deriv.mul hQ_deriv.hasDerivAt).congr_deriv (by simp [D])
  rw [show (dipolePerturbSqRHypergeomPrinted Γ γ a b Rᵢ (Real.pi / 3) -
      dipolePerturbSqRHypergeomRepaired Γ γ a b Rᵢ (Real.pi / 3)) = fun s ↦ D s * Q s from
      funext fun s ↦ by rw [Pi.sub_apply, printed_sub_repaired_eq hab]; dsimp [D, Q]; ring] at hdiff
  have hzero := hdiff.unique hprod
  have h_eq : (8 * Γ * γ * (a - b)) * Q 0 =
      (4 * Γ * γ / (Real.pi * (Real.tan (Real.pi / 3)) ^ 2) *
        (1 + (Real.tan (Real.pi / 3)) ^ 2)) *
        ₂F₁ (1 : ℝ) ((a - b) / (2 * a)) (3 / 2 - b / (2 * a))
          (-(Real.exp (8 * a * Γ * γ * 0) / (Real.tan (Real.pi / 3)) ^ 2)) := by
    dsimp [Q]; simp only [mul_zero, Real.exp_zero, one_mul]
    field_simp [sub_ne_zero.mpr hab, exp_neg_pi_tan_ne, Real.pi_ne_zero]; ring
  rw [h_eq] at hzero
  have h_pref_pos : 0 < 4 * Γ * γ / (Real.pi * (Real.tan (Real.pi / 3)) ^ 2) *
      (1 + (Real.tan (Real.pi / 3)) ^ 2) := by rw [exp_neg_pi_tan_sq]; positivity
  exact (mul_pos h_pref_pos (exp_neg_pi_hypergeom_pos hΓ hγ le_rfl)).ne hzero

/-- Case-1 value counterexample on `ρ = e^{-π}` at `θᵢ = π / 3`: for every `t > 0`,
`dipolePerturbSqRHypergeomPrinted` (with `-4 Γ γ (a - b) t`) differs strictly from
`dipolePerturbSqRIntegral`. -/
theorem dipoleHypergeomPrinted_ne_integral_on_exp_neg_pi {Γ γ Rᵢ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : 0 < t) :
    let a := torusCoeffA (Real.exp (-Real.pi))
    let b := torusCoeffB (Real.exp (-Real.pi))
    dipolePerturbSqRHypergeomPrinted Γ γ a b Rᵢ (Real.pi / 3) t ≠
      dipolePerturbSqRIntegral Γ γ a b Rᵢ (Real.pi / 3) t := by
  intro a b
  have ha : a < 0 := torusCoeffA_exp_neg_pi_neg; have hb : 0 < b := torusCoeffB_exp_neg_pi_pos
  have hab : a ≠ b := (ha.trans hb).ne
  rw [← exp_neg_pi_hypergeom_eq (Rᵢ := Rᵢ) hΓ hγ ht.le, ← sub_ne_zero, printed_sub_repaired_eq hab]
  have hpref_ne : Real.exp (4 * Γ * γ * (a + b) * t) *
      (1 + (Real.tan (Real.pi / 3)) ^ 2 * Real.exp (-8 * a * Γ * γ * t)) /
      (2 * Real.pi * (a - b) * (Real.tan (Real.pi / 3)) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (by positivity))
      (mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hab))
        (by rw [exp_neg_pi_tan_sq]; norm_num))
  have hexp_diff_ne : Real.exp (4 * Γ * γ * (a - b) * t) -
      Real.exp (-4 * Γ * γ * (a - b) * t) ≠ 0 := by
    have hneg : 4 * Γ * γ * (a - b) * t < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (ha.trans hb))) ht
    have h1 : Real.exp (4 * Γ * γ * (a - b) * t) < 1 := Real.exp_lt_one_iff.mpr hneg
    have h2 : 1 < Real.exp (-4 * Γ * γ * (a - b) * t) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  exact mul_ne_zero (mul_ne_zero hpref_ne hexp_diff_ne) (exp_neg_pi_hypergeom_pos hΓ hγ ht.le).ne'

/-! ### 4. Small-`(a, b)` First-Order Asymptotics & Benchmark Torus Witness -/

/-- Leading-order small-`(a, b)` squared-separation expansion
$R_{\mathrm{lin}}(t) = R_i - \frac{2\Gamma\gamma}{\pi}t +
4\Gamma\gamma(b + a\cos(2\theta_i))\left(R_i t - \frac{\Gamma\gamma}{\pi}t^2\right)$. -/
noncomputable def dipoleFirstOrderSqR (Γ γ a b Rᵢ θᵢ t : ℝ) : ℝ :=
  Rᵢ - 2 * Γ * γ / Real.pi * t +
    4 * Γ * γ * (b + a * Real.cos (2 * θᵢ)) * (Rᵢ * t - Γ * γ / Real.pi * t ^ 2)

theorem dipoleFirstOrderSqR_def :
    dipoleFirstOrderSqR = fun Γ γ a b Rᵢ θᵢ t ↦ Rᵢ - 2 * Γ * γ / Real.pi * t +
      4 * Γ * γ * (b + a * Real.cos (2 * θᵢ)) * (Rᵢ * t - Γ * γ / Real.pi * t ^ 2) := by rfl

@[simp] theorem dipoleFirstOrderSqR_apply (Γ γ a b Rᵢ θᵢ t : ℝ) :
    dipoleFirstOrderSqR Γ γ a b Rᵢ θᵢ t = Rᵢ - 2 * Γ * γ / Real.pi * t +
      4 * Γ * γ * (b + a * Real.cos (2 * θᵢ)) * (Rᵢ * t - Γ * γ / Real.pi * t ^ 2) := by rfl

/-- Leading-order small-`a` dipole orientation
$\theta_{\mathrm{lin}}(t) = \theta_i - 2\Gamma\gamma a t \sin(2\theta_i)$. -/
noncomputable def dipoleFirstOrderTheta (Γ γ a θᵢ t : ℝ) : ℝ :=
  θᵢ - 2 * Γ * γ * a * t * Real.sin (2 * θᵢ)

theorem dipoleFirstOrderTheta_def :
    dipoleFirstOrderTheta = fun Γ γ a θᵢ t ↦ θᵢ - 2 * Γ * γ * a * t * Real.sin (2 * θᵢ) := by rfl

@[simp] theorem dipoleFirstOrderTheta_apply (Γ γ a θᵢ t : ℝ) :
    dipoleFirstOrderTheta Γ γ a θᵢ t = θᵢ - 2 * Γ * γ * a * t * Real.sin (2 * θᵢ) := by rfl

private theorem quadratic_taylor_rem_bound {f f' : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x : ℝ, |f' x - f' 0| ≤ B * |x|) (x : ℝ) :
    |f x - f 0 - f' 0 * x| ≤ (B / 2) * x ^ 2 := by
  have hnn : ∀ {g g' : ℝ → ℝ}, (∀ y, HasDerivAt g (g' y) y) →
      (∀ y, |g' y - g' 0| ≤ B * |y|) → ∀ y ≥ 0, |g y - g 0 - g' 0 * y| ≤ (B / 2) * y ^ 2 := by
    intro g g' hg hg' y hy
    have haux : ∀ s : ℝ, (∀ z, s * (g' z - g' 0) ≤ B * |z|) →
        s * (g y - g 0 - g' 0 * y) ≤ (B / 2) * y ^ 2 := fun s hs ↦ by
      let w : ℝ → ℝ := fun z ↦ (B / 2) * z ^ 2 - s * (g z - g 0 - g' 0 * z)
      have hsq : ∀ z, HasDerivAt (fun u : ℝ ↦ (B / 2) * u ^ 2) (B * z) z := fun z ↦ by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 z).const_mul (B / 2)).congr_deriv (by ring)
      have hw : ∀ z, HasDerivAt w (B * z - s * (g' z - g' 0)) z := fun z ↦
        (hsq z).sub ((((hg z).sub_const (g 0)).sub (hasDerivAt_const_mul_var (g' 0) z)).const_mul s)
      have hw0 := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun z _ ↦ (hw z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hw z).hasDerivWithinAt) fun z hz ↦ by
          rw [interior_Ici] at hz; have h := hs z; rw [abs_of_pos hz] at h; linarith)
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
      simp only [w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_self] at hw0; linarith
    exact abs_le.mpr
      ⟨by linarith [haux (-1) fun z ↦ by have h := (abs_le.mp (hg' z)).1; linarith],
       by linarith [haux 1 fun z ↦ by have h := (abs_le.mp (hg' z)).2; linarith]⟩
  rcases le_total 0 x with hx | hx
  · exact hnn hf hf' x hx
  · have hres := hnn (g := fun y ↦ f (-y)) (g' := fun y ↦ -f' (-y))
      (fun y ↦ ((hf (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring))
      (fun y ↦ by
        have h := hf' (-y)
        rw [abs_neg] at h
        exact (congrArg abs (by ring : -f' (-y) - -f' (-0) = -(f' (-y) - f' 0))).trans_le
          ((abs_neg _).trans_le h))
      (-x) (neg_nonneg.mpr hx)
    have heq2 : |f (- -x) - f 0 - -f' 0 * -x| = |f x - f 0 - f' 0 * x| :=
      congrArg abs (by ring)
    rwa [neg_zero, heq2, neg_sq] at hres

private theorem mvt_lipschitz_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hC : ∀ x : ℝ, |f' x| ≤ C) (x : ℝ) :
    |f x - f 0| ≤ C * |x| := by
  simpa [Real.norm_eq_abs, Real.dist_eq] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hf z).differentiableAt)
    (fun z _ ↦ by rw [(hf z).deriv, Real.norm_eq_abs]; exact hC z)
    (Set.mem_univ 0) (Set.mem_univ x)

/-- Quantitative $O(a^2)$ error bound for the first-order dipole orientation approximation
$\theta(t) = \theta_i - 2\Gamma\gamma a t \sin(2\theta_i) + O(a^2)$: for $\theta_i \in (-\pi/2,
\pi/2)$ and $t \in \mathbb{R}$,
$|\theta(t) - \theta_{\mathrm{lin}}(t)| \le 4\Gamma^2 \gamma^2 t^2 a^2$. -/
theorem dipolePerturbTheta_sub_firstOrder_bound {Γ γ a θᵢ t : ℝ}
    (hθ : θᵢ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |dipolePerturbTheta Γ γ a θᵢ t - dipoleFirstOrderTheta Γ γ a θᵢ t| ≤
      4 * Γ ^ 2 * γ ^ 2 * t ^ 2 * a ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ Real.arctan (Real.tan θᵢ * Real.exp x)
  let f' : ℝ → ℝ := fun x ↦ Real.tan θᵢ * Real.exp x / (1 + (Real.tan θᵢ * Real.exp x) ^ 2)
  have hf : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦
    ((Real.hasDerivAt_arctan _).comp x
      ((Real.hasDerivAt_exp x).const_mul (Real.tan θᵢ))).congr_deriv (by dsimp [f']; ring)
  have hf' : ∀ x : ℝ, HasDerivAt f'
      ((Real.tan θᵢ * Real.exp x * (1 - (Real.tan θᵢ * Real.exp x) ^ 2)) /
        (1 + (Real.tan θᵢ * Real.exp x) ^ 2) ^ 2) x := fun x ↦ by
    set u : ℝ → ℝ := fun y ↦ Real.tan θᵢ * Real.exp y
    have hu : HasDerivAt u (u x) x := (Real.hasDerivAt_exp x).const_mul (Real.tan θᵢ)
    exact (hu.div (by simpa using (hu.pow 2).const_add 1) (by positivity)).congr_deriv
      (by dsimp [u]; ring)
  have hlip : ∀ x : ℝ, |f' x - f' 0| ≤ (1 / 2) * |x| := mvt_lipschitz_of_hasDerivAt hf' fun x ↦ by
    set u := Real.tan θᵢ * Real.exp x; have hden : 0 < (1 + u ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have h1 : |1 - u ^ 2| ≤ 1 + u ^ 2 :=
      (abs_sub 1 (u ^ 2)).trans_eq (by rw [abs_one, abs_of_nonneg (sq_nonneg u)])
    have h2 : |u| * (1 + u ^ 2) ≤ (1 / 2 : ℝ) * (1 + u ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (|u| - 1), sq_abs u, sq_nonneg u]
    exact ((abs_mul u (1 - u ^ 2)).trans_le (mul_le_mul_of_nonneg_left h1 (abs_nonneg u))).trans h2
  have hrem := quadratic_taylor_rem_bound hf hlip (-4 * Γ * γ * a * t)
  have hf0 : f 0 = θᵢ := by simp [f, Real.arctan_tan hθ.1 hθ.2]
  have hf'0 : f' 0 = 1 / 2 * Real.sin (2 * θᵢ) := by
    have hne : √(1 + (Real.tan θᵢ) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsin : Real.sin (2 * θᵢ) = 2 * Real.tan θᵢ / (1 + (Real.tan θᵢ) ^ 2) := by
      conv_lhs => rw [← Real.arctan_tan hθ.1 hθ.2]
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      field_simp [hne]; rw [Real.sq_sqrt (by positivity)]
    simp only [f', Real.exp_zero, mul_one, hsin]; ring
  rw [show dipolePerturbTheta Γ γ a θᵢ t - dipoleFirstOrderTheta Γ γ a θᵢ t =
      f (-4 * Γ * γ * a * t) - f 0 - f' 0 * (-4 * Γ * γ * a * t) by
      rw [dipolePerturbTheta_apply, dipoleTanQ_apply, dipoleFirstOrderTheta_apply, hf0, hf'0]
      dsimp [f]; ring]
  exact hrem.trans_eq (by ring)

private theorem abs_b_add_a_cos_le (a b φ : ℝ) : |b + a * Real.cos φ| ≤ |a| + |b| := by
  nlinarith [abs_add_le b (a * Real.cos φ), abs_mul a (Real.cos φ),
    Real.abs_cos_le_one φ, abs_nonneg a, abs_nonneg b]

private theorem dipoleIntegratingExponent_abs_le (Γ γ a b θᵢ s : ℝ) :
    |dipoleIntegratingExponent Γ γ a b θᵢ s| ≤ 4 * |Γ| * |γ| * (|a| + |b|) * |s| := by
  have hmvt := mvt_lipschitz_of_hasDerivAt (hasDerivAt_dipoleIntegratingExponent Γ γ a b θᵢ)
    (fun y ↦ by
      have h1 := abs_b_add_a_cos_le a b (2 * dipolePerturbTheta Γ γ a θᵢ y)
      calc |4 * Γ * γ * (b + a * Real.cos (2 * dipolePerturbTheta Γ γ a θᵢ y))|
          = 4 * |Γ| * |γ| * |b + a * Real.cos (2 * dipolePerturbTheta Γ γ a θᵢ y)| := by
            simp only [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        _ ≤ 4 * |Γ| * |γ| * (|a| + |b|) := by gcongr) s
  rwa [dipoleIntegratingExponent_zero, sub_zero] at hmvt

private theorem dipoleIntegratingExponent_linear_bound (Γ γ a b θᵢ : ℝ)
    (hθ : θᵢ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (t : ℝ) :
    |dipoleIntegratingExponent Γ γ a b θᵢ t - 4 * Γ * γ * (b + a * Real.cos (2 * θᵢ)) * t| ≤
      8 * Γ ^ 2 * γ ^ 2 * t ^ 2 * a ^ 2 := by
  set M := dipoleIntegratingExponent Γ γ a b θᵢ; set θ := dipolePerturbTheta Γ γ a θᵢ
  set c₁ := 4 * Γ * γ * (b + a * Real.cos (2 * θᵢ))
  have hθ_lip : ∀ y : ℝ, |θ y - θᵢ| ≤ 2 * |Γ| * |γ| * |a| * |y| := fun y ↦ by
    have hmvt := mvt_lipschitz_of_hasDerivAt (hasDerivAt_dipolePerturbTheta Γ γ a θᵢ) (fun z ↦ by
      rw [dipoleTorusThetaDot_apply]
      have hsin := Real.abs_sin_le_one (2 * θ z)
      calc |-2 * Γ * γ * a * Real.sin (2 * θ z)|
          = 2 * |Γ| * |γ| * |a| * |Real.sin (2 * θ z)| := by
            simp only [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        _ ≤ 2 * |Γ| * |γ| * |a| := mul_le_of_le_one_right (by positivity) hsin) y
    rwa [dipolePerturbTheta_zero Γ γ a hθ] at hmvt
  have hN : ∀ y : ℝ, HasDerivAt (fun z ↦ M z - c₁ * z)
      (4 * Γ * γ * a * (Real.cos (2 * θ y) - Real.cos (2 * θᵢ))) y := fun y ↦
    ((hasDerivAt_dipoleIntegratingExponent Γ γ a b θᵢ y).sub
      (hasDerivAt_const_mul_var c₁ y)).congr_deriv (by ring)
  have hN' : ∀ y : ℝ, |4 * Γ * γ * a * (Real.cos (2 * θ y) - Real.cos (2 * θᵢ)) -
      4 * Γ * γ * a * (Real.cos (2 * θ 0) - Real.cos (2 * θᵢ))| ≤
      (16 * Γ ^ 2 * γ ^ 2 * a ^ 2) * |y| := fun y ↦ by
    rw [show θ 0 = θᵢ from dipolePerturbTheta_zero Γ γ a hθ, sub_self, mul_zero, sub_zero]
    have hcos : |Real.cos (2 * θ y) - Real.cos (2 * θᵢ)| ≤ 2 * |θ y - θᵢ| := by
      simpa [Real.dist_eq, ← mul_sub, abs_mul] using
        Real.lipschitzWith_cos.dist_le_mul (2 * θ y) (2 * θᵢ)
    calc |4 * Γ * γ * a * (Real.cos (2 * θ y) - Real.cos (2 * θᵢ))|
        = 4 * |Γ| * |γ| * |a| * |Real.cos (2 * θ y) - Real.cos (2 * θᵢ)| := by
          simp only [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      _ ≤ 4 * |Γ| * |γ| * |a| * (2 * (2 * |Γ| * |γ| * |a| * |y|)) := by
          gcongr; exact hcos.trans (by linarith [hθ_lip y])
      _ = (16 * Γ ^ 2 * γ ^ 2 * a ^ 2) * |y| := by rw [← sq_abs Γ, ← sq_abs γ, ← sq_abs a]; ring
  have hrem := quadratic_taylor_rem_bound hN hN' t
  rw [show M 0 = 0 from dipoleIntegratingExponent_zero Γ γ a b θᵢ,
    show θ 0 = θᵢ from dipolePerturbTheta_zero Γ γ a hθ] at hrem
  simp only [mul_zero, zero_mul, sub_zero, sub_self] at hrem
  exact hrem.trans_eq (by ring)

private theorem abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1 - x| ≤ x ^ 2 := by
  have h := Real.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
    Nat.succ_eq_add_one, Nat.reduceAdd] at h
  rw [sq_abs] at h
  have h1 : |Real.exp x - 1 - x| ≤ x ^ 2 * (3 / 4) := by
    rw [show Real.exp x - 1 - x = Real.exp x - (1 + x) by ring]; exact h.trans_eq (by ring)
  linarith [sq_nonneg x]

private theorem integral_abs_le_const_mul {f : ℝ → ℝ} (C : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf : Continuous f) (hbd : ∀ s ∈ Set.Icc 0 t, |f s| ≤ C) :
    |∫ s in (0 : ℝ)..t, f s| ≤ C * t := by
  rw [← Real.norm_eq_abs]
  have hnorm : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ s in (0 : ℝ)..t, ‖f s‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht
  have hmono : (∫ s in (0 : ℝ)..t, ‖f s‖) ≤ ∫ _ in (0 : ℝ)..t, C :=
    intervalIntegral.integral_mono_on ht (hf.norm.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t) fun s hs ↦ by rw [Real.norm_eq_abs]; exact hbd s hs
  exact hnorm.trans (hmono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm]))

private theorem integral_exp_neg_sub_linear_bound {Γ γ a b t : ℝ} {M : ℝ → ℝ} (hM : Continuous M)
    (hM_bd : ∀ s ∈ Set.Icc 0 t, |M s| ≤ 1) (ht : 0 ≤ t)
    (hsq : ∀ s : ℝ, (M s) ^ 2 ≤ 32 * Γ ^ 2 * γ ^ 2 * s ^ 2 * (a ^ 2 + b ^ 2)) :
    |(∫ s in (0 : ℝ)..t, Real.exp (-M s)) - (t - ∫ s in (0 : ℝ)..t, M s)| ≤
      32 * Γ ^ 2 * γ ^ 2 * t ^ 3 * (a ^ 2 + b ^ 2) := by
  have hsub : (∫ s in (0 : ℝ)..t, Real.exp (-M s)) - (t - ∫ s in (0 : ℝ)..t, M s) =
      ∫ s in (0 : ℝ)..t, (Real.exp (-M s) - 1 - (-M s)) := by
    have h1 : (∫ s in (0 : ℝ)..t, (Real.exp (-M s) - 1 - (-M s))) =
        (∫ s in (0 : ℝ)..t, (Real.exp (-M s) - 1)) - ∫ s in (0 : ℝ)..t, (-M s) :=
      intervalIntegral.integral_sub
        ((hM.neg.rexp.sub continuous_const).intervalIntegrable 0 t)
        (hM.neg.intervalIntegrable 0 t)
    have h2 : (∫ s in (0 : ℝ)..t, (Real.exp (-M s) - 1)) =
        (∫ s in (0 : ℝ)..t, Real.exp (-M s)) - ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_sub (hM.neg.rexp.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t)
    have h3 : (∫ s in (0 : ℝ)..t, (-M s)) = -∫ s in (0 : ℝ)..t, M s :=
      intervalIntegral.integral_neg
    have h4 : (∫ _ in (0 : ℝ)..t, (1 : ℝ)) = t := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    linarith
  rw [hsub]
  refine (integral_abs_le_const_mul (32 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (a ^ 2 + b ^ 2)) ht
    ((hM.neg.rexp.sub continuous_const).sub hM.neg) fun s hs ↦ ?_).trans_eq (by ring)
  change |Real.exp (-M s) - 1 - (-M s)| ≤ 32 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (a ^ 2 + b ^ 2)
  have hMs : |-M s| ≤ 1 := by rw [abs_neg]; exact hM_bd s hs
  have hs2 : s ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs s, ← sq_abs t, abs_of_nonneg hs.1, abs_of_nonneg ht]
    exact pow_le_pow_left₀ hs.1 hs.2 2
  exact (abs_exp_sub_one_sub_le hMs).trans (by rw [neg_sq]; exact (hsq s).trans (by gcongr))

private theorem integral_M_sub_quad_bound {Γ γ a b θᵢ t : ℝ}
    (hθ : θᵢ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (ht : 0 ≤ t) :
    let M := dipoleIntegratingExponent Γ γ a b θᵢ
    let c₁ := 4 * Γ * γ * (b + a * Real.cos (2 * θᵢ))
    |(∫ s in (0 : ℝ)..t, M s) - c₁ * (t ^ 2 / 2)| ≤ 8 * Γ ^ 2 * γ ^ 2 * t ^ 3 * a ^ 2 := by
  intro M c₁
  have hM := continuous_dipoleIntegratingExponent Γ γ a b θᵢ
  rw [show (∫ s in (0 : ℝ)..t, M s) - c₁ * (t ^ 2 / 2) = ∫ s in (0 : ℝ)..t, (M s - c₁ * s) by
    have hc1 : ∫ s in (0 : ℝ)..t, c₁ * s = c₁ * (t ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [← hc1]
    exact (intervalIntegral.integral_sub (hM.intervalIntegrable 0 t)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t)).symm]
  refine (integral_abs_le_const_mul (8 * Γ ^ 2 * γ ^ 2 * t ^ 2 * a ^ 2) ht
    (hM.sub (continuous_const.mul continuous_id)) fun s hs ↦ ?_).trans_eq (by ring)
  have hs2 : s ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs s, ← sq_abs t, abs_of_nonneg hs.1, abs_of_nonneg ht]
    exact pow_le_pow_left₀ hs.1 hs.2 2
  exact (dipoleIntegratingExponent_linear_bound Γ γ a b θᵢ hθ s).trans (by gcongr)

private theorem t_sub_integral_exp_neg_bound {Γ γ a b θᵢ t : ℝ} (ht : 0 ≤ t)
    (hM_bd : ∀ s ∈ Set.Icc 0 t, |dipoleIntegratingExponent Γ γ a b θᵢ s| ≤ 1) :
    |t - ∫ s in (0 : ℝ)..t, Real.exp (-dipoleIntegratingExponent Γ γ a b θᵢ s)| ≤
      8 * |Γ| * |γ| * (|a| + |b|) * t ^ 2 := by
  set M := dipoleIntegratingExponent Γ γ a b θᵢ
  have hM := continuous_dipoleIntegratingExponent Γ γ a b θᵢ
  rw [show t - ∫ s in (0 : ℝ)..t, Real.exp (-M s) = ∫ s in (0 : ℝ)..t, (1 - Real.exp (-M s)) by
    have h1 : (∫ s in (0 : ℝ)..t, ((1 : ℝ) - Real.exp (-M s))) =
        (∫ _ in (0 : ℝ)..t, (1 : ℝ)) - ∫ s in (0 : ℝ)..t, Real.exp (-M s) :=
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 t)
        (hM.neg.rexp.intervalIntegrable 0 t)
    have h2 : (∫ _ in (0 : ℝ)..t, (1 : ℝ)) = t := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    linarith]
  refine (integral_abs_le_const_mul (8 * |Γ| * |γ| * (|a| + |b|) * t) ht
    (continuous_const.sub hM.neg.rexp) fun s hs ↦ ?_).trans_eq (by ring)
  change |1 - Real.exp (-M s)| ≤ 8 * |Γ| * |γ| * (|a| + |b|) * t
  have hMs : |-M s| ≤ 1 := by rw [abs_neg]; exact hM_bd s hs
  have hsq : |M s| ^ 2 ≤ |M s| := by
    rw [sq]; exact (mul_le_mul_of_nonneg_right (hM_bd s hs) (abs_nonneg _)).trans_eq (one_mul _)
  have h1 : |Real.exp (-M s) - 1 - (-M s)| ≤ |M s| := by
    have h0 := abs_exp_sub_one_sub_le hMs; rw [neg_sq, ← sq_abs (M s)] at h0; exact h0.trans hsq
  have h2 : |1 - Real.exp (-M s)| ≤ |Real.exp (-M s) - 1 - (-M s)| + |M s| := by
    rw [abs_sub_comm]; simpa [sub_add_cancel] using abs_add_le (Real.exp (-M s) - 1 - (-M s)) (-M s)
  have hs_abs : |s| ≤ t := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hMs_t : |M s| ≤ 4 * |Γ| * |γ| * (|a| + |b|) * t :=
    (dipoleIntegratingExponent_abs_le Γ γ a b θᵢ s).trans (by gcongr)
  linarith

/-- Quantitative $O(a^2 + b^2)$ error bound for the leading-order radial expansion
`dipoleFirstOrderSqR`: whenever $\theta_i \in (-\pi/2, \pi/2)$, `t ≥ 0`, and `|M(s)| ≤ 1` for all
`s ∈ [0, t]`, `|R(t) - R_lin(t)|` is bounded explicitly by a quadratic expression in `(a, b)`. -/
theorem dipolePerturbSqR_sub_firstOrder_bound {Γ γ a b Rᵢ θᵢ t : ℝ}
    (hθ : θᵢ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (ht : 0 ≤ t)
    (hM_bd : ∀ s ∈ Set.Icc 0 t, |dipoleIntegratingExponent Γ γ a b θᵢ s| ≤ 1) :
    |dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ t - dipoleFirstOrderSqR Γ γ a b Rᵢ θᵢ t| ≤
      (40 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (|Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t) +
        208 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi) * (a ^ 2 + b ^ 2) := by
  set M := dipoleIntegratingExponent Γ γ a b θᵢ
  set c₁ := 4 * Γ * γ * (b + a * Real.cos (2 * θᵢ))
  have hc1_abs : |c₁| ≤ 4 * |Γ| * |γ| * (|a| + |b|) := by
    have h1 := abs_b_add_a_cos_le a b (2 * θᵢ)
    calc |c₁| = 4 * |Γ| * |γ| * |b + a * Real.cos (2 * θᵢ)| := by
          simp only [c₁, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      _ ≤ 4 * |Γ| * |γ| * (|a| + |b|) := by gcongr
  have hab_sq : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hM_sq : ∀ s : ℝ, (M s) ^ 2 ≤ 32 * Γ ^ 2 * γ ^ 2 * s ^ 2 * (a ^ 2 + b ^ 2) := fun s ↦ by
    calc (M s) ^ 2 = |M s| ^ 2 := (sq_abs (M s)).symm
      _ ≤ (4 * |Γ| * |γ| * (|a| + |b|) * |s|) ^ 2 := by
          gcongr; exact dipoleIntegratingExponent_abs_le Γ γ a b θᵢ s
      _ = 16 * Γ ^ 2 * γ ^ 2 * s ^ 2 * (|a| + |b|) ^ 2 := by
          rw [← sq_abs Γ, ← sq_abs γ, ← sq_abs s]; ring
      _ ≤ 16 * Γ ^ 2 * γ ^ 2 * s ^ 2 * (2 * (a ^ 2 + b ^ 2)) := by gcongr
      _ = 32 * Γ ^ 2 * γ ^ 2 * s ^ 2 * (a ^ 2 + b ^ 2) := by ring
  have hexp_pos_bd : |Real.exp (M t) - 1 - M t| ≤ 32 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (a ^ 2 + b ^ 2) :=
    (abs_exp_sub_one_sub_le (hM_bd t ⟨ht, le_rfl⟩)).trans (hM_sq t)
  set I := ∫ s in (0 : ℝ)..t, Real.exp (-M s)
  have hM_cont := continuous_dipoleIntegratingExponent Γ γ a b θᵢ
  have hI_rem := integral_exp_neg_sub_linear_bound hM_cont hM_bd ht hM_sq
  have hIM_c1 := integral_M_sub_quad_bound (Γ := Γ) (γ := γ) (a := a) (b := b) hθ ht
  have htI_bd := t_sub_integral_exp_neg_bound ht hM_bd
  set η := 2 * Γ * γ / Real.pi
  have hη_abs : |η| = 2 * |Γ| * |γ| / Real.pi := by
    simp only [η, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos Real.pi_pos]
  have hI_bd : |I| ≤ 3 * t := integral_abs_le_const_mul 3 ht hM_cont.neg.rexp fun s hs ↦ by
    have hMs : |-M s| ≤ 1 := by rw [abs_neg]; exact hM_bd s hs
    have h1 := (abs_sub_le_iff.mp (abs_exp_sub_one_sub_le hMs)).1
    have h2 : -M s ≤ 1 := (abs_le.mp hMs).2
    have h3 : (-M s) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (-M s), sq_abs (-M s), (abs_le.mp hMs).1]
    rw [abs_of_pos (Real.exp_pos _)]; linarith
  have hR_I : |Rᵢ - η * I| ≤ |Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t := by
    calc |Rᵢ - η * I| ≤ |Rᵢ| + |η * I| := abs_sub _ _
      _ = |Rᵢ| + |η| * |I| := by rw [abs_mul]
      _ ≤ |Rᵢ| + (2 * |Γ| * |γ| / Real.pi) * (3 * t) := by rw [hη_abs]; gcongr
      _ = |Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t := by ring
  have ha2_le : a ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_right (sq_nonneg b)
  set T1 := (Real.exp (M t) - 1 - M t) * (Rᵢ - η * I)
  set T2 := (M t - c₁ * t) * (Rᵢ - η * I)
  set T3 := c₁ * t * (η * (t - I))
  set T4 := η * (((∫ s in (0 : ℝ)..t, M s) - c₁ * (t ^ 2 / 2)) - (I - (t - ∫ s in (0 : ℝ)..t, M s)))
  have h_decomp : dipolePerturbSqRIntegral Γ γ a b Rᵢ θᵢ t -
      dipoleFirstOrderSqR Γ γ a b Rᵢ θᵢ t = T1 + T2 + T3 + T4 := by
    rw [dipolePerturbSqRIntegral_apply, dipoleFirstOrderSqR_apply]
    dsimp [T1, T2, T3, T4, M, c₁, I, η]; ring
  have hterm1 : |T1| ≤
      32 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (|Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t) * (a ^ 2 + b ^ 2) := by
    rw [show T1 = (Real.exp (M t) - 1 - M t) * (Rᵢ - η * I) by rfl, abs_mul]
    exact (mul_le_mul hexp_pos_bd hR_I (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : |T2| ≤
      8 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (|Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t) * (a ^ 2 + b ^ 2) := by
    rw [show T2 = (M t - c₁ * t) * (Rᵢ - η * I) by rfl, abs_mul]
    have hM_lin_t : |M t - c₁ * t| ≤ 8 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (a ^ 2 + b ^ 2) :=
      (dipoleIntegratingExponent_linear_bound Γ γ a b θᵢ hθ t).trans (by gcongr)
    exact (mul_le_mul hM_lin_t hR_I (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm3 : |T3| ≤ 128 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (a ^ 2 + b ^ 2) := by
    rw [show T3 = c₁ * t * (η * (t - I)) by rfl, abs_mul, abs_mul c₁ t, abs_mul η (t - I),
      abs_of_nonneg ht, hη_abs]
    calc |c₁| * t * ((2 * |Γ| * |γ| / Real.pi) * |t - I|)
        ≤ (4 * |Γ| * |γ| * (|a| + |b|)) * t *
            ((2 * |Γ| * |γ| / Real.pi) * (8 * |Γ| * |γ| * (|a| + |b|) * t ^ 2)) := by gcongr
      _ = 64 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (|a| + |b|) ^ 2 := by ring
      _ ≤ 64 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (2 * (a ^ 2 + b ^ 2)) := by gcongr
      _ = 128 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (a ^ 2 + b ^ 2) := by ring
  have hterm4 : |T4| ≤ 80 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (a ^ 2 + b ^ 2) := by
    dsimp [T4]; rw [abs_mul, hη_abs]
    have hdiff : |(∫ s in (0 : ℝ)..t, M s) - c₁ * (t ^ 2 / 2) -
        (I - (t - ∫ s in (0 : ℝ)..t, M s))| ≤ 40 * Γ ^ 2 * γ ^ 2 * t ^ 3 * (a ^ 2 + b ^ 2) := by
      have htri := abs_sub ((∫ s in (0 : ℝ)..t, M s) - c₁ * (t ^ 2 / 2))
        (I - (t - ∫ s in (0 : ℝ)..t, M s))
      have ha_bd : 8 * Γ ^ 2 * γ ^ 2 * t ^ 3 * a ^ 2 ≤
          8 * Γ ^ 2 * γ ^ 2 * t ^ 3 * (a ^ 2 + b ^ 2) := by gcongr
      linarith
    calc (2 * |Γ| * |γ| / Real.pi) *
          |(∫ s in (0 : ℝ)..t, M s) - c₁ * (t ^ 2 / 2) - (I - (t - ∫ s in (0 : ℝ)..t, M s))|
        ≤ (2 * |Γ| * |γ| / Real.pi) * (40 * Γ ^ 2 * γ ^ 2 * t ^ 3 * (a ^ 2 + b ^ 2)) := by gcongr
      _ = 80 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (a ^ 2 + b ^ 2) := by
          rw [← sq_abs Γ, ← sq_abs γ]; ring
  rw [h_decomp]
  have htri : |T1 + T2 + T3 + T4| ≤ |T1| + |T2| + |T3| + |T4| :=
    calc |T1 + T2 + T3 + T4| ≤ |T1 + T2 + T3| + |T4| := abs_add_le _ _
      _ ≤ |T1 + T2| + |T3| + |T4| := by gcongr; exact abs_add_le _ _
      _ ≤ |T1| + |T2| + |T3| + |T4| := by gcongr; exact abs_add_le _ _
  have hsum_eq :
      32 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (|Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t) * (a ^ 2 + b ^ 2) +
        8 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (|Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t) * (a ^ 2 + b ^ 2) +
        128 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (a ^ 2 + b ^ 2) +
        80 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi * (a ^ 2 + b ^ 2) =
      (40 * Γ ^ 2 * γ ^ 2 * t ^ 2 * (|Rᵢ| + 6 * |Γ| * |γ| / Real.pi * t) +
        208 * |Γ| ^ 3 * |γ| ^ 3 * t ^ 3 / Real.pi) * (a ^ 2 + b ^ 2) := by ring
  linarith only [htri, hterm1, hterm2, hterm3, hterm4, hsum_eq]

/-- Concrete non-vacuity witness on the benchmark square torus `ρ = e^{-π}` at
`(Γ, γ, Rᵢ, θᵢ) = (1, 1, 1, π / 3)` jointly instantiating `a(e^{-π}) < 0`, `b(e^{-π}) > 0`,
`θ(0) = π / 3`, the autonomous angular ODE, the integrating-factor radial ODE, the repaired `₂F₁`
closed form `dipolePerturbSqRHypergeomRepaired = dipolePerturbSqRIntegral` for all `t ≥ 0`, the
Case-1 counterexample to `dipolePerturbSqRHypergeomPrinted`, and the first-order angular bound. -/
theorem exp_neg_pi_dipole_pert_witness (t : ℝ) (ht : 0 ≤ t) :
    let a := torusCoeffA (Real.exp (-Real.pi))
    let b := torusCoeffB (Real.exp (-Real.pi))
    a < 0 ∧ 0 < b ∧
      dipolePerturbTheta 1 1 a (Real.pi / 3) 0 = Real.pi / 3 ∧
      HasDerivAt (dipolePerturbTheta 1 1 a (Real.pi / 3))
        (dipoleTorusThetaDot 1 1 a (dipolePerturbTheta 1 1 a (Real.pi / 3) t)) t ∧
      HasDerivAt (dipolePerturbSqRIntegral 1 1 a b 1 (Real.pi / 3))
        (dipoleTorusSqRDot 1 1 a b
          (dipolePerturbSqRIntegral 1 1 a b 1 (Real.pi / 3) t)
          (dipolePerturbTheta 1 1 a (Real.pi / 3) t)) t ∧
      dipolePerturbSqRHypergeomRepaired 1 1 a b 1 (Real.pi / 3) t =
        dipolePerturbSqRIntegral 1 1 a b 1 (Real.pi / 3) t ∧
      ¬ HasDerivAt (dipolePerturbSqRHypergeomPrinted 1 1 a b 1 (Real.pi / 3))
        (dipoleTorusSqRDot 1 1 a b
          (dipolePerturbSqRHypergeomPrinted 1 1 a b 1 (Real.pi / 3) 0)
          (dipolePerturbTheta 1 1 a (Real.pi / 3) 0)) 0 ∧
      |dipolePerturbTheta 1 1 a (Real.pi / 3) t -
        dipoleFirstOrderTheta 1 1 a (Real.pi / 3) t| ≤ 4 * 1 ^ 2 * 1 ^ 2 * t ^ 2 * a ^ 2 := by
  intro a b
  have hθ : (Real.pi / 3 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨torusCoeffA_exp_neg_pi_neg, torusCoeffB_exp_neg_pi_pos,
    dipolePerturbTheta_zero 1 1 a hθ,
    hasDerivAt_dipolePerturbTheta 1 1 a (Real.pi / 3) t,
    hasDerivAt_dipolePerturbSqRIntegral 1 1 a b 1 (Real.pi / 3) t,
    exp_neg_pi_hypergeom_eq zero_lt_one zero_lt_one ht,
    not_hasDerivAt_dipoleHypergeomPrinted_on_exp_neg_pi zero_lt_one zero_lt_one,
    dipolePerturbTheta_sub_firstOrder_bound hθ⟩

end

end Papers.arxiv_2604_23857
