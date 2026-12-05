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

public import Papers.arxiv_2605_14702.BalanceJets
public import Papers.arxiv_2605_14702.QuadModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Leading-Order Harmonic Ansatz and Quadratic Weakly Nonlinear Theory

This module formalizes the $\mathcal{O}(\varepsilon)$ harmonic ansatz and
$\mathcal{O}(\varepsilon^2)$ quadratic weakly nonlinear theory for planar Cosserat rods under
$\tilde{\mathcal{F}} = \tilde{\mathcal{F}}_c + \varepsilon^2 \chi$ in shear-stretch anisotropic
($\tilde{k}_1, \tilde{k}_2$) and isotropic ($\tilde{k}_1 = \tilde{k}_2 = \kappa$) generality from
`arXiv:2605.14702v2` (`manuscript.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14702.ansatzX1`, `Papers.arxiv_2605_14702.ansatzY1`,
  `Papers.arxiv_2605_14702.ansatzTheta1`: $\mathcal{O}(\varepsilon)$ ansatz and derivative API.
- `Papers.arxiv_2605_14702.order1_twoScale_of_isPrimalEigenmode`,
  `Papers.arxiv_2605_14702.order1_twoScale_iff_isPrimalEigenmode`: equivalence between
  `IsPrimalEigenmode` and vanishing of the $\mathcal{O}(\varepsilon)$ BVP jets.
- `Papers.arxiv_2605_14702.quadForcingField1`,
  `Papers.arxiv_2605_14702.quadBoundaryForcingB1`: quadratic bulk and tip forcing fields and
  exact harmonic decompositions into `quadForcingR0` and `quadForcingR2`.
- `Papers.arxiv_2605_14702.quadDispX2`, `Papers.arxiv_2605_14702.ansatzY2`,
  `Papers.arxiv_2605_14702.ansatzTheta2`, `Papers.arxiv_2605_14702.quadStressF1_2`,
  `Papers.arxiv_2605_14702.quadStressF1_2_eq_constitutive`,
  `Papers.arxiv_2605_14702.quadStressF1_2_tip`: assembled $\mathcal{O}(\varepsilon^2)$ fields,
  constitutive identity, and tip traction $-\chi$.
- `Papers.arxiv_2605_14702.quadDispX2_satisfies_order2`,
  `Papers.arxiv_2605_14702.quadModeX0_quadModeX2_satisfies_order2`: full
  $\mathcal{O}(\varepsilon^2)$ BVP verification.

## Source correspondence

- Sections IV–V and Appendix B.1–B.2 (`eq:dynamicsquadratic`–`eq:pdefinitions`) of
  `manuscript.tex` (`arXiv:2605.14702v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Private Conjugate-Pair and Harmonic Calculus Helpers -/

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private theorem ofReal_re_add_star (z : ℂ) : (((z + star z).re : ℝ) : ℂ) = z + star z := by
  apply Complex.ext <;> simp

private theorem eq_re_add_star_of_ofReal {r : ℝ} {z : ℂ} (h : (r : ℂ) = z + star z) :
    r = (z + star z).re := by simpa using congrArg Complex.re h

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.normSq_apply]; ring

private theorem mul_star_self_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private theorem re_add_star_zero_of_eq_zero {r : ℝ} {a f : ℂ} (h : f = 0)
    (hr : (r : ℂ) = a * f + star (a * f)) : r = 0 := by
  have hfs : star f = 0 := by rw [h, star_zero]
  exact Complex.ofReal_eq_zero.mp (by rw [hr, star_mul]; linear_combination a * h + star a * hfs)

private theorem exp_I_mul_self (ωc τ : ℝ) :
    Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) *
        Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring

private theorem exp_I_mul_star_self (ωc τ : ℝ) :
    Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) *
        star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) = 1 := by
  rw [mul_star_self_eq_norm_sq, show Complex.I * (ωc : ℂ) * (τ : ℂ) =
    ((ωc * τ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]; norm_num

private theorem star_exp_I_mul_self (ωc τ : ℝ) :
    star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) *
        Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) = 1 := by
  rw [mul_comm, exp_I_mul_star_self]

private theorem harmonic_pair_mul_star_left (ωc τ : ℝ) (p q : ℂ) :
    let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
    let E2 := Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))
    (p * E1 + star (p * E1)) * (q * E1 + star (q * E1)) =
      (p * q * E2 + star p * q) + star (p * q * E2 + star p * q) := by
  dsimp only
  have h1 := exp_I_mul_self ωc τ
  have h2 := exp_I_mul_star_self ωc τ
  have h3 := star_exp_I_mul_self ωc τ
  have h4 : star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) *
      star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) =
      star (Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))) := by rw [← star_mul, h1]
  simp only [star_add, star_mul, star_star]
  linear_combination (p * q) * h1 + (p * star q) * h2 + (star p * q) * h3 + (star p * star q) * h4

private theorem harmonic_pair_mul_star_right (ωc τ : ℝ) (p q : ℂ) :
    let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
    let E2 := Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))
    (p * E1 + star (p * E1)) * (q * E1 + star (q * E1)) =
      (p * q * E2 + p * star q) + star (p * q * E2 + p * star q) := by
  dsimp only; rw [harmonic_pair_mul_star_left]; simp only [star_add, star_mul, star_star]; ring

/-! ### Section 1: `O(ε)` Two-Scale Harmonic Ansatz and Derivative API -/

/-- Leading-order longitudinal perturbation ansatz $x^{(1)}(u, \tau, T) = 0$. -/
def ansatzX1 : TwoScaleField := fun _ _ _ ↦ 0
/-- Unapplied unfolding of `ansatzX1`. -/
theorem ansatzX1_def : ansatzX1 = fun (_ _ _ : ℝ) ↦ (0 : ℝ) := by unfold ansatzX1; rfl
/-- `ansatzX1` equals the zero `TwoScaleField`. -/
theorem ansatzX1_eq_zero : ansatzX1 = 0 := by unfold ansatzX1; rfl
@[simp, grind =]
theorem ansatzX1_apply (u τ T : ℝ) : ansatzX1 u τ T = 0 := by unfold ansatzX1; rfl

/-- Leading-order real-valued transverse perturbation ansatz
$y^{(1)}(u, \tau, T) = \mathrm{Re}(A(T) Y(u) e^{i\omega_c\tau} + \mathrm{c.c.})$. -/
noncomputable def ansatzY1 (A : ℝ → ℂ) (ωc : ℝ) (Y : ℝ → ℂ) : TwoScaleField := fun u τ T ↦
  (A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
    star (A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re
/-- Unapplied unfolding of `ansatzY1`. -/
theorem ansatzY1_def (A : ℝ → ℂ) (ωc : ℝ) (Y : ℝ → ℂ) :
    ansatzY1 A ωc Y = fun (u τ T : ℝ) ↦
      (A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re := by
  unfold ansatzY1; rfl
@[simp, grind =]
theorem ansatzY1_apply (A : ℝ → ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u τ T : ℝ) :
    ansatzY1 A ωc Y u τ T =
      (A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re := by
  unfold ansatzY1; rfl

/-- Leading-order real-valued angular perturbation ansatz
$\theta^{(1)}(u, \tau, T) = \mathrm{Re}(A(T) \Theta(u) e^{i\omega_c\tau} + \mathrm{c.c.})$. -/
noncomputable def ansatzTheta1 (A : ℝ → ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) : TwoScaleField := fun u τ T ↦
  (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
    star (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re
/-- Unapplied unfolding of `ansatzTheta1`. -/
theorem ansatzTheta1_def (A : ℝ → ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) :
    ansatzTheta1 A ωc Θ = fun (u τ T : ℝ) ↦
      (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re := by
  unfold ansatzTheta1; rfl
@[simp, grind =]
theorem ansatzTheta1_apply (A : ℝ → ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u τ T : ℝ) :
    ansatzTheta1 A ωc Θ u τ T =
      (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re := by
  unfold ansatzTheta1; rfl

/-- Casting `ansatzY1` to `ℂ` recovers $A(T) Y(u) e^{i\omega_c\tau} + \mathrm{c.c.}$. -/
theorem ofReal_ansatzY1 (A : ℝ → ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u τ T : ℝ) :
    ((ansatzY1 A ωc Y u τ T : ℝ) : ℂ) =
      A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) :=
  ofReal_re_add_star _

/-- Casting `ansatzTheta1` to `ℂ` recovers $A(T) \Theta(u) e^{i\omega_c\tau} + \mathrm{c.c.}$. -/
theorem ofReal_ansatzTheta1 (A : ℝ → ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u τ T : ℝ) :
    ((ansatzTheta1 A ωc Θ u τ T : ℝ) : ℂ) =
      A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) :=
  ofReal_re_add_star _

/-- Under $Y(1) = 1$, $y^{(1)}(1, \tau, T) = 2\,\mathrm{Re}(A(T) e^{i\omega_c\tau})$. -/
theorem ansatzY1_tip {Y : ℝ → ℂ} (hY1 : Y 1 = 1) (A : ℝ → ℂ) (ωc τ T : ℝ) :
    ansatzY1 A ωc Y 1 τ T = 2 * (A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))).re := by
  simp only [ansatzY1_apply, hY1, mul_one, Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Complex-cast form of `ansatzY1_tip` under $Y(1) = 1$. -/
theorem ofReal_ansatzY1_tip {Y : ℝ → ℂ} (hY1 : Y 1 = 1) (A : ℝ → ℂ) (ωc τ T : ℝ) :
    ((ansatzY1 A ωc Y 1 τ T : ℝ) : ℂ) =
      A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [ofReal_ansatzY1, hY1, mul_one]

private theorem ansatz_harmonic_eq (A : ℝ → ℂ) (ωc : ℝ) (F : ℝ → ℂ) (u τ T : ℝ) :
    (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re =
      2 * ((A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) * F u).re := by
  rw [show A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) * F u by ring,
    Complex.add_re, Complex.star_def, Complex.conj_re]; ring

private theorem contDiff_harmonic_u {n : ℕ∞} (A : ℝ → ℂ) (ωc : ℝ) {F : ℝ → ℂ}
    (hF : ContDiff ℝ n F) (τ T : ℝ) :
    ContDiff ℝ n (fun u ↦
      (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) := by
  rw [show (fun u ↦ (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) =
      fun u ↦ 2 * Complex.reCLM ((A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) * F u) from
    funext fun u ↦ ansatz_harmonic_eq A ωc F u τ T]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_const.mul hF))

private theorem deriv_harmonic_u (A : ℝ → ℂ) (ωc : ℝ) {F : ℝ → ℂ} {u : ℝ}
    (hF : DifferentiableAt ℝ F u) (τ T : ℝ) :
    deriv (fun s ↦
        (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          star (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) u =
      (A T * deriv F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re := by
  let α : ℂ := A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
  rw [show (fun s ↦ (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) =
      fun s ↦ 2 * Complex.reCLM (α * F s) from funext fun s ↦ ansatz_harmonic_eq A ωc F s τ T,
    ansatz_harmonic_eq A ωc (deriv F) u τ T]
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
    (hF.hasDerivAt.const_mul α)).const_mul 2).deriv

private theorem iteratedDeriv_two_harmonic_u (A : ℝ → ℂ) (ωc : ℝ) {F : ℝ → ℂ}
    (hF : ContDiff ℝ 2 F) (u τ T : ℝ) :
    iteratedDeriv 2 (fun s ↦
        (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          star (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) u =
      (A T * iteratedDeriv 2 F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * iteratedDeriv 2 F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s ↦ (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) =
      fun s ↦ (A T * deriv F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv F s * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re from
      funext fun s ↦ deriv_harmonic_u A ωc (hF.differentiable (by decide) s) τ T,
    deriv_harmonic_u A ωc (hF.differentiable_deriv_two u) τ T, iteratedDeriv_succ,
    iteratedDeriv_one]

private theorem hasDerivAt_harmonic_τ (A : ℝ → ℂ) (ωc : ℝ) (F : ℝ → ℂ) (u τ T : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (s : ℂ)) +
          star (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (s : ℂ)))).re)
      ((A T * (Complex.I * (ωc : ℂ) * F u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (Complex.I * (ωc : ℂ) * F u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) τ := by
  rw [show (fun s : ℝ ↦ (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (s : ℂ)) +
        star (A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (s : ℂ)))).re) =
      fun s : ℝ ↦ 2 * Complex.reCLM ((A T * F u) *
        Complex.exp (Complex.I * (ωc : ℂ) * (s : ℂ))) from funext fun s ↦ by
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.star_def, Complex.conj_re]; ring]
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ωc : ℂ) * (s : ℂ)) (Complex.I * (ωc : ℂ)) τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp.const_mul (Complex.I * (ωc : ℂ))
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
    (hlin.cexp.const_mul (A T * F u))).const_mul 2).congr_deriv ?_
  rw [show (A T * F u) * (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) * (Complex.I * (ωc : ℂ))) =
    A T * (Complex.I * (ωc : ℂ) * F u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) by ring]
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.star_def, Complex.conj_re]; ring

private theorem hasDerivAt_harmonic_T {A : ℝ → ℂ} {T : ℝ} (hA : DifferentiableAt ℝ A T)
    (ωc : ℝ) (F : ℝ → ℂ) (u τ : ℝ) :
    HasDerivAt (fun S : ℝ ↦
        (A S * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          star (A S * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re)
      ((deriv A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (deriv A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) T := by
  rw [show (fun S : ℝ ↦ (A S * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A S * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) =
      fun S : ℝ ↦ 2 * Complex.reCLM
        (A S * (F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) from funext fun S ↦ by
    rw [show A S * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      A S * (F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) by ring]
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.star_def, Complex.conj_re]; ring]
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt T
    (hA.hasDerivAt.mul_const _)).const_mul 2).congr_deriv ?_
  rw [Complex.reCLM_apply, show deriv A T * (F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) =
    deriv A T * F u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) by ring,
    Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Spatial $C^n$ regularity of `ansatzY1` when $Y \in C^n(\mathbb{R})$. -/
theorem contDiff_ansatzY1_u {n : ℕ∞} (A : ℝ → ℂ) (ωc : ℝ) {Y : ℝ → ℂ} (hY : ContDiff ℝ n Y)
    (τ T : ℝ) : ContDiff ℝ n (fun u ↦ ansatzY1 A ωc Y u τ T) := contDiff_harmonic_u A ωc hY τ T

/-- Spatial $C^n$ regularity of `ansatzTheta1` when $\Theta \in C^n(\mathbb{R})$. -/
theorem contDiff_ansatzTheta1_u {n : ℕ∞} (A : ℝ → ℂ) (ωc : ℝ) {Θ : ℝ → ℂ} (hΘ : ContDiff ℝ n Θ)
    (τ T : ℝ) : ContDiff ℝ n (fun u ↦ ansatzTheta1 A ωc Θ u τ T) :=
  contDiff_harmonic_u A ωc hΘ τ T

/-- Spatial derivative $\partial_u y^{(1)}$ of `ansatzY1`. -/
theorem deriv_ansatzY1_u (A : ℝ → ℂ) (ωc : ℝ) {Y : ℝ → ℂ} {u : ℝ} (hY : DifferentiableAt ℝ Y u)
    (τ T : ℝ) : deriv (fun s ↦ ansatzY1 A ωc Y s τ T) u =
      (A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  deriv_harmonic_u A ωc hY τ T

/-- Complex-cast spatial derivative $\partial_u y^{(1)}$ of `ansatzY1`. -/
theorem ofReal_deriv_ansatzY1_u (A : ℝ → ℂ) (ωc : ℝ) {Y : ℝ → ℂ} {u : ℝ}
    (hY : DifferentiableAt ℝ Y u) (τ T : ℝ) :
    ((deriv (fun s ↦ ansatzY1 A ωc Y s τ T) u : ℝ) : ℂ) =
      A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [deriv_ansatzY1_u A ωc hY τ T]; exact ofReal_re_add_star _

/-- Spatial derivative $\partial_u \theta^{(1)}$ of `ansatzTheta1`. -/
theorem deriv_ansatzTheta1_u (A : ℝ → ℂ) (ωc : ℝ) {Θ : ℝ → ℂ} {u : ℝ}
    (hΘ : DifferentiableAt ℝ Θ u) (τ T : ℝ) :
    deriv (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u =
      (A T * deriv Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  deriv_harmonic_u A ωc hΘ τ T

/-- Complex-cast spatial derivative $\partial_u \theta^{(1)}$ of `ansatzTheta1`. -/
theorem ofReal_deriv_ansatzTheta1_u (A : ℝ → ℂ) (ωc : ℝ) {Θ : ℝ → ℂ} {u : ℝ}
    (hΘ : DifferentiableAt ℝ Θ u) (τ T : ℝ) :
    ((deriv (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u : ℝ) : ℂ) =
      A T * deriv Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [deriv_ansatzTheta1_u A ωc hΘ τ T]; exact ofReal_re_add_star _

/-- Second spatial derivative $\partial_u^2 y^{(1)}$ of `ansatzY1`. -/
theorem iteratedDeriv_two_ansatzY1_u (A : ℝ → ℂ) (ωc : ℝ) {Y : ℝ → ℂ} (hY : ContDiff ℝ 2 Y)
    (u τ T : ℝ) : iteratedDeriv 2 (fun s ↦ ansatzY1 A ωc Y s τ T) u =
      (A T * iteratedDeriv 2 Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * iteratedDeriv 2 Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  iteratedDeriv_two_harmonic_u A ωc hY u τ T

/-- Complex-cast second spatial derivative $\partial_u^2 y^{(1)}$ of `ansatzY1`. -/
theorem ofReal_iteratedDeriv_two_ansatzY1_u (A : ℝ → ℂ) (ωc : ℝ) {Y : ℝ → ℂ}
    (hY : ContDiff ℝ 2 Y) (u τ T : ℝ) :
    ((iteratedDeriv 2 (fun s ↦ ansatzY1 A ωc Y s τ T) u : ℝ) : ℂ) =
      A T * iteratedDeriv 2 Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * iteratedDeriv 2 Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [iteratedDeriv_two_ansatzY1_u A ωc hY u τ T]; exact ofReal_re_add_star _

/-- Second spatial derivative $\partial_u^2 \theta^{(1)}$ of `ansatzTheta1`. -/
theorem iteratedDeriv_two_ansatzTheta1_u (A : ℝ → ℂ) (ωc : ℝ) {Θ : ℝ → ℂ} (hΘ : ContDiff ℝ 2 Θ)
    (u τ T : ℝ) : iteratedDeriv 2 (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u =
      (A T * iteratedDeriv 2 Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * iteratedDeriv 2 Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  iteratedDeriv_two_harmonic_u A ωc hΘ u τ T

/-- Complex-cast second spatial derivative $\partial_u^2 \theta^{(1)}$ of `ansatzTheta1`. -/
theorem ofReal_iteratedDeriv_two_ansatzTheta1_u (A : ℝ → ℂ) (ωc : ℝ) {Θ : ℝ → ℂ}
    (hΘ : ContDiff ℝ 2 Θ) (u τ T : ℝ) :
    ((iteratedDeriv 2 (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u : ℝ) : ℂ) =
      A T * iteratedDeriv 2 Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * iteratedDeriv 2 Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [iteratedDeriv_two_ansatzTheta1_u A ωc hΘ u τ T]; exact ofReal_re_add_star _

/-- Fast-time differentiability of `ansatzY1`. -/
theorem differentiableAt_ansatzY1_τ (A : ℝ → ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u τ T : ℝ) :
    DifferentiableAt ℝ (fun s ↦ ansatzY1 A ωc Y u s T) τ :=
  (hasDerivAt_harmonic_τ A ωc Y u τ T).differentiableAt

/-- Fast-time derivative $\partial_\tau y^{(1)}$ of `ansatzY1`. -/
theorem deriv_ansatzY1_τ (A : ℝ → ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u τ T : ℝ) :
    deriv (fun s ↦ ansatzY1 A ωc Y u s T) τ =
      (A T * (Complex.I * (ωc : ℂ) * Y u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (Complex.I * (ωc : ℂ) * Y u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  (hasDerivAt_harmonic_τ A ωc Y u τ T).deriv

/-- Complex-cast fast-time derivative $\partial_\tau y^{(1)}$ of `ansatzY1`. -/
theorem ofReal_deriv_ansatzY1_τ (A : ℝ → ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u τ T : ℝ) :
    ((deriv (fun s ↦ ansatzY1 A ωc Y u s T) τ : ℝ) : ℂ) =
      A T * (Complex.I * (ωc : ℂ) * Y u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (Complex.I * (ωc : ℂ) * Y u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [deriv_ansatzY1_τ]; exact ofReal_re_add_star _

/-- Fast-time differentiability of `ansatzTheta1`. -/
theorem differentiableAt_ansatzTheta1_τ (A : ℝ → ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u τ T : ℝ) :
    DifferentiableAt ℝ (fun s ↦ ansatzTheta1 A ωc Θ u s T) τ :=
  (hasDerivAt_harmonic_τ A ωc Θ u τ T).differentiableAt

/-- Fast-time derivative $\partial_\tau \theta^{(1)}$ of `ansatzTheta1`. -/
theorem deriv_ansatzTheta1_τ (A : ℝ → ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u τ T : ℝ) :
    deriv (fun s ↦ ansatzTheta1 A ωc Θ u s T) τ =
      (A T * (Complex.I * (ωc : ℂ) * Θ u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (Complex.I * (ωc : ℂ) * Θ u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  (hasDerivAt_harmonic_τ A ωc Θ u τ T).deriv

/-- Complex-cast fast-time derivative $\partial_\tau \theta^{(1)}$ of `ansatzTheta1`. -/
theorem ofReal_deriv_ansatzTheta1_τ (A : ℝ → ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u τ T : ℝ) :
    ((deriv (fun s ↦ ansatzTheta1 A ωc Θ u s T) τ : ℝ) : ℂ) =
      A T * (Complex.I * (ωc : ℂ) * Θ u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (Complex.I * (ωc : ℂ) * Θ u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [deriv_ansatzTheta1_τ]; exact ofReal_re_add_star _

/-- Slow-time differentiability of `ansatzY1`. -/
theorem differentiableAt_ansatzY1_T {A : ℝ → ℂ} {T : ℝ} (hA : DifferentiableAt ℝ A T)
    (ωc : ℝ) (Y : ℝ → ℂ) (u τ : ℝ) : DifferentiableAt ℝ (fun S ↦ ansatzY1 A ωc Y u τ S) T :=
  (hasDerivAt_harmonic_T hA ωc Y u τ).differentiableAt

/-- Slow-time derivative $\partial_T y^{(1)}$ of `ansatzY1`. -/
theorem deriv_ansatzY1_T {A : ℝ → ℂ} {T : ℝ} (hA : DifferentiableAt ℝ A T)
    (ωc : ℝ) (Y : ℝ → ℂ) (u τ : ℝ) :
    deriv (fun S ↦ ansatzY1 A ωc Y u τ S) T =
      (deriv A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (deriv A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  (hasDerivAt_harmonic_T hA ωc Y u τ).deriv

/-- Complex-cast slow-time derivative $\partial_T y^{(1)}$ of `ansatzY1`. -/
theorem ofReal_deriv_ansatzY1_T {A : ℝ → ℂ} {T : ℝ} (hA : DifferentiableAt ℝ A T)
    (ωc : ℝ) (Y : ℝ → ℂ) (u τ : ℝ) :
    ((deriv (fun S ↦ ansatzY1 A ωc Y u τ S) T : ℝ) : ℂ) =
      deriv A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (deriv A T * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [deriv_ansatzY1_T hA ωc Y u τ]; exact ofReal_re_add_star _

/-- Slow-time differentiability of `ansatzTheta1`. -/
theorem differentiableAt_ansatzTheta1_T {A : ℝ → ℂ} {T : ℝ} (hA : DifferentiableAt ℝ A T)
    (ωc : ℝ) (Θ : ℝ → ℂ) (u τ : ℝ) : DifferentiableAt ℝ (fun S ↦ ansatzTheta1 A ωc Θ u τ S) T :=
  (hasDerivAt_harmonic_T hA ωc Θ u τ).differentiableAt

/-- Slow-time derivative $\partial_T \theta^{(1)}$ of `ansatzTheta1`. -/
theorem deriv_ansatzTheta1_T {A : ℝ → ℂ} {T : ℝ} (hA : DifferentiableAt ℝ A T)
    (ωc : ℝ) (Θ : ℝ → ℂ) (u τ : ℝ) :
    deriv (fun S ↦ ansatzTheta1 A ωc Θ u τ S) T =
      (deriv A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (deriv A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  (hasDerivAt_harmonic_T hA ωc Θ u τ).deriv

/-- Complex-cast slow-time derivative $\partial_T \theta^{(1)}$ of `ansatzTheta1`. -/
theorem ofReal_deriv_ansatzTheta1_T {A : ℝ → ℂ} {T : ℝ} (hA : DifferentiableAt ℝ A T)
    (ωc : ℝ) (Θ : ℝ → ℂ) (u τ : ℝ) :
    ((deriv (fun S ↦ ansatzTheta1 A ωc Θ u τ S) T : ℝ) : ℂ) =
      deriv A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (deriv A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [deriv_ansatzTheta1_T hA ωc Θ u τ]; exact ofReal_re_add_star _

private theorem eq_zero_of_re_exp_zero {ωc : ℝ} (hω : ωc ≠ 0) {a z : ℂ} (ha : a ≠ 0)
    (h : ∀ τ : ℝ, 2 * ((a * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) * z).re = 0) :
    z = 0 := by
  have h0 := h 0; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  have hre : (a * z).re = 0 := by linarith
  have hpi := h (Real.pi / (2 * ωc))
  have harg : Complex.I * (ωc : ℂ) * ((Real.pi / (2 * ωc) : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hωc : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω; push_cast; field_simp [hωc]
  have hexpI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]; norm_cast; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [harg, hexpI,
    show ((a * Complex.I) * z).re = -(a * z).im by simp [Complex.mul_re]; ring] at hpi
  have him : (a * z).im = 0 := by linarith [hpi]
  exact (mul_eq_zero.mp (Complex.ext (by simpa using hre) (by simpa using him))).resolve_left ha

private theorem jet1_order1_bc2 {kt2 nu ωc : ℝ} {Y Θ A : ℝ → ℂ} (hY : ContDiff ℝ 2 Y)
    {x2 x3 y2 y3 θ2 θ3 : TwoScaleField} {τ T : ℝ}
    (hx2u : ∀ τ T, ContDiff ℝ 2 (x2 · τ T)) (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T))
    (hy2u : ∀ τ T, ContDiff ℝ 2 (y2 · τ T)) (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T)) :
    jet1 (fun ε ↦ twoScaleFollowerResidual2 kt2
      (pertX nu ansatzX1 x2 x3 ε) (pertY (ansatzY1 A ωc Y) y2 y3 ε)
      (pertTheta (ansatzTheta1 A ωc Θ) θ2 θ3 ε) τ T) =
      kt2 * (deriv (fun s ↦ ansatzY1 A ωc Y s τ T) 1 - nu * ansatzTheta1 A ωc Θ 1 τ T) :=
  jet1_twoScaleFollowerResidual2 kt2 nu ansatzX1 x2 x3 (ansatzY1 A ωc Y) y2 y3
    (ansatzTheta1 A ωc Θ) θ2 θ3 τ T (differentiableAt_const 0)
    ((hx2u τ T).differentiable (by decide) 1) ((hx3u τ T).differentiable (by decide) 1)
    ((contDiff_ansatzY1_u A ωc hY τ T).differentiable (by decide) 1)
    ((hy2u τ T).differentiable (by decide) 1) ((hy3u τ T).differentiable (by decide) 1)

private theorem jet1_order1_bc3 {ωc : ℝ} {Θ A : ℝ → ℂ} (hΘ : ContDiff ℝ 2 Θ)
    {θ2 θ3 : TwoScaleField} {τ T : ℝ}
    (hθ2u : ∀ τ T, ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T)) :
    jet1 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta (ansatzTheta1 A ωc Θ) θ2 θ3 ε) τ T) =
      deriv (fun s ↦ ansatzTheta1 A ωc Θ s τ T) 1 :=
  jet1_twoScaleFollowerResidual3 (ansatzTheta1 A ωc Θ) θ2 θ3 τ T
    ((contDiff_ansatzTheta1_u A ωc hΘ τ T).differentiable (by decide) 1)
    ((hθ2u τ T).differentiable (by decide) 1) ((hθ3u τ T).differentiable (by decide) 1)

private theorem jet1_order1_bal2 {kt1 kt2 nu Fc ωc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    {Y Θ A : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 2 Θ) (hA : Differentiable ℝ A)
    {x2 x3 y2 y3 θ2 θ3 : TwoScaleField} {u τ T : ℝ}
    (hx2u : ∀ τ T, ContDiff ℝ 2 (x2 · τ T)) (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T))
    (hy2u : ∀ τ T, ContDiff ℝ 2 (y2 · τ T)) (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T))
    (hθ2u : ∀ τ T, ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : ∀ u τ T, DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : ∀ u τ T, DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : ∀ u τ T, DifferentiableAt ℝ (x2 u τ ·) T)
    (hx3T : ∀ u τ T, DifferentiableAt ℝ (x3 u τ ·) T)
    (hy2τ : ∀ u τ T, DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : ∀ u τ T, DifferentiableAt ℝ (y3 u · T) τ)
    (hy2T : ∀ u τ T, DifferentiableAt ℝ (y2 u τ ·) T)
    (hy3T : ∀ u τ T, DifferentiableAt ℝ (y3 u τ ·) T) :
    jet1 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
      (pertX nu ansatzX1 x2 x3 ε) (pertY (ansatzY1 A ωc Y) y2 y3 ε)
      (pertTheta (ansatzTheta1 A ωc Θ) θ2 θ3 ε) u τ T) =
      deriv (fun s ↦ ansatzY1 A ωc Y u s T) τ -
        (kt2 * iteratedDeriv 2 (fun s ↦ ansatzY1 A ωc Y s τ T) u -
          anisoMu kt2 nu Fc * deriv (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u) :=
  jet1_twoScaleBalance2 hFc ansatzX1 x2 x3 (ansatzY1 A ωc Y) y2 y3
    (ansatzTheta1 A ωc Θ) θ2 θ3 u τ T contDiff_const (hx2u τ T) (hx3u τ T)
    (contDiff_ansatzY1_u A ωc hY τ T) (hy2u τ T) (hy3u τ T)
    (contDiff_ansatzTheta1_u A ωc hΘ τ T) (hθ2u τ T) (hθ3u τ T)
    (differentiableAt_const 0) (hx2τ u τ T) (hx3τ u τ T)
    (differentiableAt_const 0) (hx2T u τ T) (hx3T u τ T)
    (differentiableAt_ansatzY1_τ A ωc Y u τ T) (hy2τ u τ T) (hy3τ u τ T)
    (differentiableAt_ansatzY1_T (hA T) ωc Y u τ) (hy2T u τ T) (hy3T u τ T)

private theorem jet1_order1_bal3 {kt1 kt2 gt3 nu Fc ωc : ℝ} (hFc : kt1 * (nu - 1) = -Fc)
    {Y Θ A : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 2 Θ) (hA : Differentiable ℝ A)
    {x2 x3 y2 y3 θ2 θ3 : TwoScaleField} {u τ T : ℝ}
    (hx2u : ∀ τ T, ContDiff ℝ 2 (x2 · τ T)) (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T))
    (hy2u : ∀ τ T, ContDiff ℝ 2 (y2 · τ T)) (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T))
    (hθ2u : ∀ τ T, ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T))
    (hθ2τ : ∀ u τ T, DifferentiableAt ℝ (θ2 u · T) τ)
    (hθ3τ : ∀ u τ T, DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ2T : ∀ u τ T, DifferentiableAt ℝ (θ2 u τ ·) T)
    (hθ3T : ∀ u τ T, DifferentiableAt ℝ (θ3 u τ ·) T) :
    jet1 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
      (pertX nu ansatzX1 x2 x3 ε) (pertY (ansatzY1 A ωc Y) y2 y3 ε)
      (pertTheta (ansatzTheta1 A ωc Θ) θ2 θ3 ε) u τ T) =
      gt3 * deriv (fun s ↦ ansatzTheta1 A ωc Θ u s T) τ -
        (iteratedDeriv 2 (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u +
          anisoMu kt2 nu Fc *
            (deriv (fun s ↦ ansatzY1 A ωc Y s τ T) u - nu * ansatzTheta1 A ωc Θ u τ T)) :=
  jet1_twoScaleBalance3 hFc ansatzX1 x2 x3 (ansatzY1 A ωc Y) y2 y3
    (ansatzTheta1 A ωc Θ) θ2 θ3 u τ T (differentiableAt_const 0)
    ((hx2u τ T).differentiable (by decide) u) ((hx3u τ T).differentiable (by decide) u)
    ((contDiff_ansatzY1_u A ωc hY τ T).differentiable (by decide) u)
    ((hy2u τ T).differentiable (by decide) u) ((hy3u τ T).differentiable (by decide) u)
    (contDiff_ansatzTheta1_u A ωc hΘ τ T) (hθ2u τ T) (hθ3u τ T)
    (differentiableAt_ansatzTheta1_τ A ωc Θ u τ T) (hθ2τ u τ T) (hθ3τ u τ T)
    (differentiableAt_ansatzTheta1_T (hA T) ωc Θ u τ) (hθ2T u τ T) (hθ3T u τ T)

/-- Forward direction: whenever $(Y, \Theta)$ is a critical primal eigenmode (`IsPrimalEigenmode`),
`(ansatzX1, ansatzY1 A ωc Y, ansatzTheta1 A ωc Θ)` satisfies clamping at $u = 0$ and annihilates
all three $\mathcal{O}(\varepsilon)$ follower-force and balance jets. -/
theorem order1_twoScale_of_isPrimalEigenmode {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hgt3 : gt3 ≠ 0) (hFc : kt1 * (nu - 1) = -Fc)
    {Y Θ A : ℝ → ℂ} (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hA : Differentiable ℝ A) (χ : ℝ)
    {x2 x3 y2 y3 θ2 θ3 : TwoScaleField}
    (hx2u : ∀ τ T, ContDiff ℝ 2 (x2 · τ T)) (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T))
    (hy2u : ∀ τ T, ContDiff ℝ 2 (y2 · τ T)) (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T))
    (hθ2u : ∀ τ T, ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : ∀ u τ T, DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : ∀ u τ T, DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : ∀ u τ T, DifferentiableAt ℝ (x2 u τ ·) T)
    (hx3T : ∀ u τ T, DifferentiableAt ℝ (x3 u τ ·) T)
    (hy2τ : ∀ u τ T, DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : ∀ u τ T, DifferentiableAt ℝ (y3 u · T) τ)
    (hy2T : ∀ u τ T, DifferentiableAt ℝ (y2 u τ ·) T)
    (hy3T : ∀ u τ T, DifferentiableAt ℝ (y3 u τ ·) T)
    (hθ2τ : ∀ u τ T, DifferentiableAt ℝ (θ2 u · T) τ)
    (hθ3τ : ∀ u τ T, DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ2T : ∀ u τ T, DifferentiableAt ℝ (θ2 u τ ·) T)
    (hθ3T : ∀ u τ T, DifferentiableAt ℝ (θ3 u τ ·) T) :
    let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
    (∀ τ T, x1 0 τ T = 0 ∧ y1 0 τ T = 0 ∧ θ1 0 τ T = 0) ∧
    (∀ τ T,
      jet1 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet1 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet1 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
      jet1 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet1 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet1 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) := by
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, hY0, hΘ0, hdY1, hdΘ1, hode⟩
  have hY_d : Differentiable ℝ Y := hY.differentiable (by decide)
  have hΘ_d : Differentiable ℝ Θ := hΘ.differentiable (by decide)
  dsimp only
  refine ⟨fun τ T ↦ ⟨rfl, by simp [ansatzY1_apply, hY0], by simp [ansatzTheta1_apply, hΘ0]⟩,
    ?_, ?_⟩
  · intro τ T; refine ⟨?_, ?_, ?_⟩
    · rw [jet1_twoScaleFollowerResidual1 kt1 Fc χ nu ansatzX1 x2 x3 (ansatzY1 A ωc Y) y2 y3
        (ansatzTheta1 A ωc Θ) θ2 θ3 τ T (differentiableAt_const 0)
        ((hx2u τ T).differentiable (by decide) 1) ((hx3u τ T).differentiable (by decide) 1)
        ((contDiff_ansatzY1_u A ωc hY τ T).differentiable (by decide) 1)
        ((hy2u τ T).differentiable (by decide) 1) ((hy3u τ T).differentiable (by decide) 1)]
      simp [ansatzX1_def]
    · rw [jet1_order1_bc2 hY hx2u hx3u hy2u hy3u, mul_eq_zero]; right
      refine re_add_star_zero_of_eq_zero (a := A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))
        hdY1 ?_
      push_cast; rw [ofReal_deriv_ansatzY1_u A ωc (hY_d 1) τ T, ofReal_ansatzTheta1]
      simp only [star_sub, star_mul, star_ofReal]; ring
    · rw [jet1_order1_bc3 hΘ hθ2u hθ3u, deriv_ansatzTheta1_u A ωc (hΘ_d 1) τ T, hdΘ1]; simp
  · intro u hu τ T; obtain ⟨hode1, hode2⟩ := hode u hu; refine ⟨?_, ?_, ?_⟩
    · rw [jet1_twoScaleBalance1 kt1 kt2 gt1 nu ansatzX1 x2 x3 (ansatzY1 A ωc Y) y2 y3
        (ansatzTheta1 A ωc Θ) θ2 θ3 u τ T contDiff_const (hx2u τ T) (hx3u τ T)
        (contDiff_ansatzY1_u A ωc hY τ T) (hy2u τ T) (hy3u τ T)
        (contDiff_ansatzTheta1_u A ωc hΘ τ T) (hθ2u τ T) (hθ3u τ T)
        (differentiableAt_const 0) (hx2τ u τ T) (hx3τ u τ T)
        (differentiableAt_const 0) (hx2T u τ T) (hx3T u τ T)
        (differentiableAt_ansatzY1_τ A ωc Y u τ T) (hy2τ u τ T) (hy3τ u τ T)
        (differentiableAt_ansatzY1_T (hA T) ωc Y u τ) (hy2T u τ T) (hy3T u τ T)]
      simp [ansatzX1_def]
    · rw [jet1_order1_bal2 hFc hY hΘ hA hx2u hx3u hy2u hy3u hθ2u hθ3u hx2τ hx3τ hx2T hx3T
        hy2τ hy3τ hy2T hy3T]
      refine re_add_star_zero_of_eq_zero (a := A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))
        (sub_eq_zero.mpr hode1.symm) ?_
      push_cast; rw [ofReal_deriv_ansatzY1_τ, ofReal_iteratedDeriv_two_ansatzY1_u A ωc hY u τ T,
        ofReal_deriv_ansatzTheta1_u A ωc (hΘ_d u) τ T]
      simp only [star_sub, star_mul, star_ofReal]; ring
    · rw [jet1_order1_bal3 hFc hY hΘ hA hx2u hx3u hy2u hy3u hθ2u hθ3u hθ2τ hθ3τ hθ2T hθ3T]
      refine re_add_star_zero_of_eq_zero (a := A T * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))
        (sub_eq_zero.mpr hode2.symm) ?_
      push_cast; rw [ofReal_deriv_ansatzTheta1_τ,
        ofReal_iteratedDeriv_two_ansatzTheta1_u A ωc hΘ u τ T,
        ofReal_deriv_ansatzY1_u A ωc (hY_d u) τ T, ofReal_ansatzTheta1]
      simp only [star_sub, star_add, star_mul, star_ofReal]; ring

/-- Exact equivalence between `IsPrimalEigenmode` and vanishing of the $\mathcal{O}(\varepsilon)$
clamping, follower-force, and balance jets for `(ansatzX1, ansatzY1 A ωc Y, ansatzTheta1 A ωc Θ)`
when $\omega_c \neq 0$ and $A$ is not identically zero. -/
theorem order1_twoScale_iff_isPrimalEigenmode {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) (hFc : kt1 * (nu - 1) = -Fc) (hω : ωc ≠ 0)
    {Y Θ A : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 2 Θ)
    (hA : Differentiable ℝ A) (hAne : ∃ T, A T ≠ 0) (χ : ℝ)
    {x2 x3 y2 y3 θ2 θ3 : TwoScaleField}
    (hx2u : ∀ τ T, ContDiff ℝ 2 (x2 · τ T)) (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T))
    (hy2u : ∀ τ T, ContDiff ℝ 2 (y2 · τ T)) (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T))
    (hθ2u : ∀ τ T, ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : ∀ u τ T, DifferentiableAt ℝ (x2 u · T) τ)
    (hx3τ : ∀ u τ T, DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : ∀ u τ T, DifferentiableAt ℝ (x2 u τ ·) T)
    (hx3T : ∀ u τ T, DifferentiableAt ℝ (x3 u τ ·) T)
    (hy2τ : ∀ u τ T, DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : ∀ u τ T, DifferentiableAt ℝ (y3 u · T) τ)
    (hy2T : ∀ u τ T, DifferentiableAt ℝ (y2 u τ ·) T)
    (hy3T : ∀ u τ T, DifferentiableAt ℝ (y3 u τ ·) T)
    (hθ2τ : ∀ u τ T, DifferentiableAt ℝ (θ2 u · T) τ)
    (hθ3τ : ∀ u τ T, DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ2T : ∀ u τ T, DifferentiableAt ℝ (θ2 u τ ·) T)
    (hθ3T : ∀ u τ T, DifferentiableAt ℝ (θ3 u τ ·) T) :
    IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ ↔
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      (∀ τ T, x1 0 τ T = 0 ∧ y1 0 τ T = 0 ∧ θ1 0 τ T = 0) ∧
      (∀ τ T,
        jet1 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleFollowerResidual2 kt2
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet1 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) := by
  refine ⟨fun hm ↦ order1_twoScale_of_isPrimalEigenmode hgt3 hFc hm hA χ
      hx2u hx3u hy2u hy3u hθ2u hθ3u hx2τ hx3τ hx2T hx3T hy2τ hy3τ hy2T hy3T hθ2τ hθ3τ hθ2T hθ3T,
    ?_⟩
  rintro ⟨hclamp, hbc, hbal⟩; rcases hAne with ⟨T0, hAT0⟩
  have hY_d : Differentiable ℝ Y := hY.differentiable (by decide)
  have hΘ_d : Differentiable ℝ Θ := hΘ.differentiable (by decide)
  rw [isPrimalEigenmode_iff hgt3]; refine ⟨hY, hΘ, ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_zero_of_re_exp_zero hω hAT0 fun τ ↦ ?_
    have hy0 := (hclamp τ T0).2.1
    rwa [ansatzY1_apply, ansatz_harmonic_eq A ωc Y 0 τ T0] at hy0
  · refine eq_zero_of_re_exp_zero hω hAT0 fun τ ↦ ?_
    have hθ0 := (hclamp τ T0).2.2
    rwa [ansatzTheta1_apply, ansatz_harmonic_eq A ωc Θ 0 τ T0] at hθ0
  · refine eq_zero_of_re_exp_zero hω hAT0 fun τ ↦ ?_
    have hbc2 := ((hbc τ T0).2.1)
    rw [jet1_order1_bc2 hY hx2u hx3u hy2u hy3u, mul_eq_zero] at hbc2
    have hbc2' := hbc2.resolve_left hkt2
    rw [deriv_ansatzY1_u A ωc (hY_d 1) τ T0, ansatz_harmonic_eq A ωc (deriv Y) 1 τ T0,
      ansatzTheta1_apply, ansatz_harmonic_eq A ωc Θ 1 τ T0] at hbc2'
    let α : ℂ := A T0 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
    rw [show α * (deriv Y 1 - (nu : ℂ) * Θ 1) = α * deriv Y 1 - (nu : ℂ) * (α * Θ 1) by ring,
      Complex.sub_re, Complex.re_ofReal_mul]; linarith
  · refine eq_zero_of_re_exp_zero hω hAT0 fun τ ↦ ?_
    have hbc3 := (hbc τ T0).2.2
    rwa [jet1_order1_bc3 hΘ hθ2u hθ3u, deriv_ansatzTheta1_u A ωc (hΘ_d 1) τ T0,
      ansatz_harmonic_eq A ωc (deriv Θ) 1 τ T0] at hbc3
  · intro u hu; refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero]; refine eq_zero_of_re_exp_zero hω hAT0 fun τ ↦ ?_
      have hb2 := (hbal u hu τ T0).2.1
      rw [jet1_order1_bal2 hFc hY hΘ hA hx2u hx3u hy2u hy3u hθ2u hθ3u hx2τ hx3τ hx2T hx3T
        hy2τ hy3τ hy2T hy3T, deriv_ansatzY1_τ,
        ansatz_harmonic_eq A ωc (fun s ↦ Complex.I * (ωc : ℂ) * Y s) u τ T0,
        iteratedDeriv_two_ansatzY1_u A ωc hY u τ T0,
        ansatz_harmonic_eq A ωc (iteratedDeriv 2 Y) u τ T0,
        deriv_ansatzTheta1_u A ωc (hΘ_d u) τ T0, ansatz_harmonic_eq A ωc (deriv Θ) u τ T0] at hb2
      let α : ℂ := A T0 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
      rw [show α * ((kt2 : ℂ) * iteratedDeriv 2 Y u - (anisoMu kt2 nu Fc : ℂ) * deriv Θ u -
          Complex.I * (ωc : ℂ) * Y u) = (kt2 : ℂ) * (α * iteratedDeriv 2 Y u) -
          (anisoMu kt2 nu Fc : ℂ) * (α * deriv Θ u) - α * (Complex.I * (ωc : ℂ) * Y u) by ring,
        Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; linarith
    · rw [← sub_eq_zero]; refine eq_zero_of_re_exp_zero hω hAT0 fun τ ↦ ?_
      have hb3 := (hbal u hu τ T0).2.2
      rw [jet1_order1_bal3 hFc hY hΘ hA hx2u hx3u hy2u hy3u hθ2u hθ3u hθ2τ hθ3τ hθ2T hθ3T,
        deriv_ansatzTheta1_τ, ansatz_harmonic_eq A ωc (fun s ↦ Complex.I * (ωc : ℂ) * Θ s) u τ T0,
        iteratedDeriv_two_ansatzTheta1_u A ωc hΘ u τ T0,
        ansatz_harmonic_eq A ωc (iteratedDeriv 2 Θ) u τ T0,
        deriv_ansatzY1_u A ωc (hY_d u) τ T0, ansatz_harmonic_eq A ωc (deriv Y) u τ T0,
        ansatzTheta1_apply, ansatz_harmonic_eq A ωc Θ u τ T0] at hb3
      let α : ℂ := A T0 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
      rw [show α * (iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u) -
          (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * Θ u)) = α * iteratedDeriv 2 Θ u +
          (anisoMu kt2 nu Fc : ℂ) * (α * deriv Y u - (nu : ℂ) * (α * Θ u)) -
          (gt3 : ℂ) * (α * (Complex.I * (ωc : ℂ) * Θ u)) by ring]
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]; linarith

/-! ### Section 2: `O(ε²)` Bulk and Boundary Forcing and Harmonic Expansions -/

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ longitudinal bulk forcing field
$f_1^{(2)}(u, \tau, T) = (\tilde{k}_1 - \tilde{k}_2)\partial_u \theta^{(1)}
(\partial_u y^{(1)} - \nu \theta^{(1)}) + \theta^{(1)}(\tilde{k}_1 \partial_u^2 y^{(1)} -
\tilde{\gamma}_1 \partial_\tau y^{(1)})$ in shear-stretch anisotropic generality. -/
noncomputable def quadForcingField1 (kt1 kt2 gt1 nu : ℝ) (y1 θ1 : TwoScaleField)
    (u τ T : ℝ) : ℝ :=
  (kt1 - kt2) * deriv (fun s ↦ θ1 s τ T) u * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) +
    θ1 u τ T * (kt1 * iteratedDeriv 2 (fun s ↦ y1 s τ T) u - gt1 * deriv (fun s ↦ y1 u s T) τ)

/-- Unapplied unfolding of `quadForcingField1`. -/
theorem quadForcingField1_def (kt1 kt2 gt1 nu : ℝ) (y1 θ1 : TwoScaleField) :
    quadForcingField1 kt1 kt2 gt1 nu y1 θ1 = fun u τ T ↦
      (kt1 - kt2) * deriv (fun s ↦ θ1 s τ T) u * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) +
        θ1 u τ T * (kt1 * iteratedDeriv 2 (fun s ↦ y1 s τ T) u -
          gt1 * deriv (fun s ↦ y1 u s T) τ) := by
  unfold quadForcingField1; rfl

@[simp, grind =]
theorem quadForcingField1_apply (kt1 kt2 gt1 nu : ℝ) (y1 θ1 : TwoScaleField) (u τ T : ℝ) :
    quadForcingField1 kt1 kt2 gt1 nu y1 θ1 u τ T =
      (kt1 - kt2) * deriv (fun s ↦ θ1 s τ T) u * (deriv (fun s ↦ y1 s τ T) u - nu * θ1 u τ T) +
        θ1 u τ T * (kt1 * iteratedDeriv 2 (fun s ↦ y1 s τ T) u -
          gt1 * deriv (fun s ↦ y1 u s T) τ) := by
  unfold quadForcingField1; rfl

/-- Shear-stretch isotropic specialization ($\tilde{k}_1 = \tilde{k}_2 = \kappa$) of
`quadForcingField1`:
$f_1^{(2)} = \theta^{(1)}(\kappa \partial_u^2 y^{(1)} - \tilde{\gamma}_1 \partial_\tau y^{(1)})$. -/
theorem quadForcingField1_iso (κ gt1 nu : ℝ) (y1 θ1 : TwoScaleField) (u τ T : ℝ) :
    quadForcingField1 κ κ gt1 nu y1 θ1 u τ T =
      θ1 u τ T * (κ * iteratedDeriv 2 (fun s ↦ y1 s τ T) u -
        gt1 * deriv (fun s ↦ y1 u s T) τ) := by
  simp [quadForcingField1_apply]

/-- Bridge between `jet2_twoScaleBalance1_transverse` and `quadForcingField1`: on $x^{(1)} = 0$,
$\mathcal{J}_2(\text{twoScaleBalance1}) = \tilde{\gamma}_1 \partial_\tau x^{(2)} -
\tilde{k}_1 \partial_u^2 x^{(2)} - f_1^{(2)}$. -/
theorem jet2_twoScaleBalance1_eq_quadForcingField1 (kt1 kt2 gt1 nu : ℝ)
    {x1 : TwoScaleField} (hx1 : x1 = 0) (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy1u : ContDiff ℝ 2 (y1 · τ T)) (hy2u : ContDiff ℝ 2 (y2 · τ T))
    (hy3u : ContDiff ℝ 2 (y3 · τ T)) (hθ1u : ContDiff ℝ 2 (θ1 · τ T))
    (hθ2u : ContDiff ℝ 2 (θ2 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : DifferentiableAt ℝ (x2 u · T) τ) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy2τ : DifferentiableAt ℝ (y2 u · T) τ)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy1T : DifferentiableAt ℝ (y1 u τ ·) T)
    (hy2T : DifferentiableAt ℝ (y2 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    jet2 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) =
      gt1 * deriv (fun s ↦ x2 u s T) τ - kt1 * iteratedDeriv 2 (fun s ↦ x2 s τ T) u -
        quadForcingField1 kt1 kt2 gt1 nu y1 θ1 u τ T := by
  rw [jet2_twoScaleBalance1_transverse kt1 kt2 gt1 nu hx1 x2 x3 y1 y2 y3 θ1 θ2 θ3 u τ T
    hx2u hx3u hy1u hy2u hy3u hθ1u hθ2u hθ3u hx2τ hx3τ hx2T hx3T hy1τ hy2τ hy3τ hy1T hy2T hy3T,
    quadForcingField1_apply]
  ring

/-- Complex-cast harmonic decomposition of `quadForcingField1` on `(ansatzY1 A ωc Y,
ansatzTheta1 A ωc Θ)` in terms of `-quadForcingR2` and `-quadForcingR0`. -/
theorem ofReal_quadForcingField1_ansatz (kt1 kt2 gt1 ωc nu : ℝ) (A : ℝ → ℂ)
    {Y Θ : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : Differentiable ℝ Θ) (u τ T : ℝ) :
    let W : ℂ :=
      A T ^ 2 * (-quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u) *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * (-quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u)
    ((quadForcingField1 kt1 kt2 gt1 nu (ansatzY1 A ωc Y) (ansatzTheta1 A ωc Θ) u τ T : ℝ) : ℂ) =
      W + star W := by
  dsimp only; have hY_d : DifferentiableAt ℝ Y u := hY.differentiable (by decide) u
  rw [quadForcingField1_apply]; push_cast
  rw [ofReal_deriv_ansatzTheta1_u A ωc (hΘ u) τ T, ofReal_deriv_ansatzY1_u A ωc hY_d τ T,
    ofReal_ansatzTheta1, ofReal_iteratedDeriv_two_ansatzY1_u A ωc hY u τ T,
    ofReal_deriv_ansatzY1_τ]
  have hsub1 : (A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) -
      (nu : ℂ) * (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) =
      A T * (deriv Y u - (nu : ℂ) * Θ u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (deriv Y u - (nu : ℂ) * Θ u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
    simp only [star_sub, star_mul, star_ofReal]; ring
  have hsub2 : (kt1 : ℂ) * (A T * iteratedDeriv 2 Y u *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * iteratedDeriv 2 Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) -
      (gt1 : ℂ) * (A T * (Complex.I * (ωc : ℂ) * Y u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (Complex.I * (ωc : ℂ) * Y u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) =
      A T * ((kt1 : ℂ) * iteratedDeriv 2 Y u - Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * ((kt1 : ℂ) * iteratedDeriv 2 Y u -
          Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
    simp only [star_sub, star_mul, star_ofReal]; ring
  have hp1 := harmonic_pair_mul_star_right ωc τ (A T * deriv Θ u)
    (A T * (deriv Y u - (nu : ℂ) * Θ u))
  have hp2 := harmonic_pair_mul_star_left ωc τ (A T * Θ u)
    (A T * ((kt1 : ℂ) * iteratedDeriv 2 Y u - Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u))
  dsimp only at hp1 hp2
  rw [hsub1, hsub2, mul_assoc ((kt1 : ℂ) - (kt2 : ℂ)), hp1, hp2,
    quadForcingR2_apply, quadForcingR0_apply]
  have hn1 : A T * star (A T) = (‖A T‖ ^ 2 : ℂ) := mul_star_self_eq_norm_sq (A T)
  have hn2 : star (A T) * A T = (‖A T‖ ^ 2 : ℂ) := star_mul_self_eq_norm_sq (A T)
  simp only [star_add, star_neg, star_sub, star_mul, star_star, star_ofReal, star_pow]
  push_cast
  linear_combination
    (((kt1 : ℂ) - (kt2 : ℂ)) * deriv Θ u * (star (deriv Y u) - star (Θ u) * (nu : ℂ)) +
      ((kt1 : ℂ) - (kt2 : ℂ)) * star (deriv Θ u) * (deriv Y u - (nu : ℂ) * Θ u)) * hn1 +
    (star (Θ u) * ((kt1 : ℂ) * iteratedDeriv 2 Y u - Complex.I * (ωc : ℂ) * (gt1 : ℂ) * Y u) +
      Θ u * (star (iteratedDeriv 2 Y u) * (kt1 : ℂ) -
        star (Y u) * ((gt1 : ℂ) * ((ωc : ℂ) * star Complex.I)))) * hn2

/-- Real-valued harmonic decomposition of `quadForcingField1` on `(ansatzY1, ansatzTheta1)`. -/
theorem quadForcingField1_ansatz (kt1 kt2 gt1 ωc nu : ℝ) (A : ℝ → ℂ)
    {Y Θ : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : Differentiable ℝ Θ) (u τ T : ℝ) :
    let W : ℂ :=
      A T ^ 2 * (-quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u) *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * (-quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u)
    quadForcingField1 kt1 kt2 gt1 nu (ansatzY1 A ωc Y) (ansatzTheta1 A ωc Θ) u τ T =
      (W + star W).re :=
  eq_re_add_star_of_ofReal (ofReal_quadForcingField1_ansatz kt1 kt2 gt1 ωc nu A hY hΘ u τ T)

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ free-end longitudinal boundary forcing
$b_1^{(2)}(\tau, T) = -\frac{1}{2} \nu (\theta^{(1)}(1, \tau, T))^2 - \frac{\chi}{\tilde{k}_1}$. -/
noncomputable def quadBoundaryForcingB1 (kt1 nu χ : ℝ) (θ1 : TwoScaleField) (τ T : ℝ) : ℝ :=
  -(1 / 2) * nu * θ1 1 τ T ^ 2 - χ / kt1
/-- Unapplied unfolding of `quadBoundaryForcingB1`. -/
theorem quadBoundaryForcingB1_def (kt1 nu χ : ℝ) (θ1 : TwoScaleField) :
    quadBoundaryForcingB1 kt1 nu χ θ1 = fun τ T ↦ -(1 / 2) * nu * θ1 1 τ T ^ 2 - χ / kt1 := by
  unfold quadBoundaryForcingB1; rfl
@[simp, grind =]
theorem quadBoundaryForcingB1_apply (kt1 nu χ : ℝ) (θ1 : TwoScaleField) (τ T : ℝ) :
    quadBoundaryForcingB1 kt1 nu χ θ1 τ T = -(1 / 2) * nu * θ1 1 τ T ^ 2 - χ / kt1 := by
  unfold quadBoundaryForcingB1; rfl

/-- Under $\tilde{k}_1 \neq 0$ and $\partial_u y^{(1)}(1) = \nu \theta^{(1)}(1)$, the quadratic
longitudinal follower-force jet at $u = 1$ equals
$\tilde{k}_1 (\partial_u x^{(2)}(1) - b_1^{(2)})$. -/
theorem jet2_twoScaleFollowerResidual1_eq_quadBoundaryForcingB1 {kt1 : ℝ} (hkt1 : kt1 ≠ 0)
    (Fc χ nu : ℝ) {x1 : TwoScaleField} (hx1 : x1 = 0) (x2 x3 y1 y2 y3 θ1 θ2 θ3 : TwoScaleField)
    (τ T : ℝ) (hx2 : DifferentiableAt ℝ (x2 · τ T) 1) (hx3 : DifferentiableAt ℝ (x3 · τ T) 1)
    (hy1 : DifferentiableAt ℝ (y1 · τ T) 1) (hy2 : DifferentiableAt ℝ (y2 · τ T) 1)
    (hy3 : DifferentiableAt ℝ (y3 · τ T) 1)
    (hy1_tip : deriv (fun s ↦ y1 s τ T) 1 = nu * θ1 1 τ T) :
    jet2 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) =
      kt1 * (deriv (fun s ↦ x2 s τ T) 1 - quadBoundaryForcingB1 kt1 nu χ θ1 τ T) := by
  rw [jet2_twoScaleFollowerResidual1_transverse kt1 Fc χ nu hx1 x2 x3 y1 y2 y3 θ1 θ2 θ3 τ T
    hx2 hx3 hy1 hy2 hy3, hy1_tip, quadBoundaryForcingB1_apply]
  field_simp [hkt1]; ring

/-- Complex-cast exact harmonic decomposition of `quadBoundaryForcingB1` on `ansatzTheta1`. -/
theorem ofReal_quadBoundaryForcingB1_ansatz (kt1 ωc nu χ : ℝ) (A Θ : ℝ → ℂ) (τ T : ℝ) :
    let B : ℂ :=
      -((1 / 2 : ℝ) : ℂ) * A T ^ 2 * (nu : ℂ) * Θ 1 ^ 2 *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) -
        ((1 / 2 : ℝ) : ℂ) * (‖A T‖ ^ 2 : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) -
        ((χ / (2 * kt1) : ℝ) : ℂ)
    ((quadBoundaryForcingB1 kt1 nu χ (ansatzTheta1 A ωc Θ) τ T : ℝ) : ℂ) = B + star B := by
  dsimp only; rw [quadBoundaryForcingB1_apply]; push_cast
  rw [sq (ansatzTheta1 A ωc Θ 1 τ T : ℂ), ofReal_ansatzTheta1]
  have hp := harmonic_pair_mul_star_left ωc τ (A T * Θ 1) (A T * Θ 1)
  dsimp only at hp
  have hnA : star (A T) * A T = (‖A T‖ ^ 2 : ℂ) := star_mul_self_eq_norm_sq (A T)
  have hnΘ : star (Θ 1) * Θ 1 = (‖Θ 1‖ ^ 2 : ℂ) := star_mul_self_eq_norm_sq (Θ 1)
  have hhalf : (χ : ℂ) / (kt1 : ℂ) =
      ((χ / (2 * kt1) : ℝ) : ℂ) + ((χ / (2 * kt1) : ℝ) : ℂ) := by push_cast; ring
  have hstA : star ((‖A T‖ ^ 2 : ℂ)) = (‖A T‖ ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow]; exact star_ofReal _
  have hstΘ : star ((‖Θ 1‖ ^ 2 : ℂ)) = (‖Θ 1‖ ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow]; exact star_ofReal _
  rw [hp, hhalf]
  simp only [star_sub, star_add, star_mul, star_pow, star_div₀, star_ofNat, star_one, star_neg,
    star_star, star_ofReal, hstA, hstΘ]
  push_cast
  have hprod : star (A T) * star (Θ 1) * (A T * Θ 1) = (‖A T‖ ^ 2 : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) := by
    linear_combination (star (Θ 1) * Θ 1) * hnA + (‖A T‖ ^ 2 : ℂ) * hnΘ
  have hprod2 : A T * Θ 1 * (star (Θ 1) * star (A T)) = (‖A T‖ ^ 2 : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) := by
    linear_combination hprod
  linear_combination -((1 / 2 : ℂ) * (nu : ℂ)) * hprod2 - ((1 / 2 : ℂ) * (nu : ℂ)) * hprod

/-- Real-valued exact harmonic decomposition of `quadBoundaryForcingB1` on `ansatzTheta1`. -/
theorem quadBoundaryForcingB1_ansatz (kt1 ωc nu χ : ℝ) (A Θ : ℝ → ℂ) (τ T : ℝ) :
    let B : ℂ :=
      -((1 / 2 : ℝ) : ℂ) * A T ^ 2 * (nu : ℂ) * Θ 1 ^ 2 *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) -
        ((1 / 2 : ℝ) : ℂ) * (‖A T‖ ^ 2 : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ) -
        ((χ / (2 * kt1) : ℝ) : ℂ)
    quadBoundaryForcingB1 kt1 nu χ (ansatzTheta1 A ωc Θ) τ T = (B + star B).re :=
  eq_re_add_star_of_ofReal (ofReal_quadBoundaryForcingB1_ansatz kt1 ωc nu χ A Θ τ T)

/-! ### Section 3: Assembled `O(ε²)` Displacement and Stress Fields -/

/-- Assembled real-valued $\mathcal{O}(\varepsilon^2)$ longitudinal displacement field
$x^{(2)}(u, \tau, T) = \mathrm{Re}\bigl(A(T)^2 X_2(u) e^{2 i \omega_c \tau} +
|A(T)|^2 X_0(u) - \frac{\chi}{2\tilde{k}_1} u + \mathrm{c.c.}\bigr)$. -/
noncomputable def quadDispX2 (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) : TwoScaleField := fun u τ T ↦
  (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
    (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ) +
    star (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
      (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ))).re
/-- Unapplied unfolding of `quadDispX2`. -/
theorem quadDispX2_def (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) :
    quadDispX2 kt1 ωc χ A X0 X2 = fun (u τ T : ℝ) ↦
      (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ) +
        star (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ))).re := by
  unfold quadDispX2; rfl
@[simp, grind =]
theorem quadDispX2_apply (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) (u τ T : ℝ) :
    quadDispX2 kt1 ωc χ A X0 X2 u τ T =
      (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ) +
        star (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ))).re := by
  unfold quadDispX2; rfl

/-- Complex-cast form of `quadDispX2`. -/
theorem ofReal_quadDispX2 (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) (u τ T : ℝ) :
    ((quadDispX2 kt1 ωc χ A X0 X2 u τ T : ℝ) : ℂ) =
      (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ)) +
      star (A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) * u : ℝ) : ℂ)) :=
  ofReal_re_add_star _

private theorem quadDispX2_reCLM_eq (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) (u τ T : ℝ) :
    quadDispX2 kt1 ωc χ A X0 X2 u τ T =
      2 * Complex.reCLM ((A T ^ 2 * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))) * X2 u +
        (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) : ℝ) : ℂ) * (u : ℂ)) := by
  rw [quadDispX2_apply, show A T ^ 2 * X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      A T ^ 2 * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) * X2 u by ring,
    Complex.ofReal_mul]
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Spatial $C^n$ regularity of `quadDispX2` when $X_0, X_2 \in C^n(\mathbb{R})$. -/
theorem contDiff_quadDispX2_u {n : ℕ∞} (kt1 ωc χ : ℝ) (A : ℝ → ℂ) {X0 X2 : ℝ → ℂ}
    (hX0 : ContDiff ℝ n X0) (hX2 : ContDiff ℝ n X2) (τ T : ℝ) :
    ContDiff ℝ n (fun u ↦ quadDispX2 kt1 ωc χ A X0 X2 u τ T) := by
  rw [show (fun u ↦ quadDispX2 kt1 ωc χ A X0 X2 u τ T) = fun u ↦ 2 * Complex.reCLM
      ((A T ^ 2 * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))) * X2 u +
        (‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) : ℝ) : ℂ) * (u : ℂ)) from
    funext fun u ↦ quadDispX2_reCLM_eq kt1 ωc χ A X0 X2 u τ T]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp
    (((contDiff_const.mul hX2).add (contDiff_const.mul hX0)).sub
      (contDiff_const.mul Complex.ofRealCLM.contDiff)))

/-- Spatial derivative $\partial_u x^{(2)}$ of `quadDispX2`. -/
theorem deriv_quadDispX2_u (kt1 ωc χ : ℝ) (A : ℝ → ℂ) {X0 X2 : ℝ → ℂ} {u : ℝ}
    (hX0 : DifferentiableAt ℝ X0 u) (hX2 : DifferentiableAt ℝ X2 u) (τ T : ℝ) :
    deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) u =
      (A T ^ 2 * deriv X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * deriv X0 u - ((χ / (2 * kt1) : ℝ) : ℂ) +
        star (A T ^ 2 * deriv X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          (‖A T‖ ^ 2 : ℂ) * deriv X0 u - ((χ / (2 * kt1) : ℝ) : ℂ))).re := by
  let β : ℂ := A T ^ 2 * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))
  rw [show (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) = fun s ↦ 2 * Complex.reCLM
      (β * X2 s + (‖A T‖ ^ 2 : ℂ) * X0 s - ((χ / (2 * kt1) : ℝ) : ℂ) * (s : ℂ)) from
    funext fun s ↦ quadDispX2_reCLM_eq kt1 ωc χ A X0 X2 s τ T]
  have hlin : HasDerivAt (fun s : ℝ ↦ ((χ / (2 * kt1) : ℝ) : ℂ) * (s : ℂ))
      ((χ / (2 * kt1) : ℝ) : ℂ) u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul (((χ / (2 * kt1) : ℝ) : ℂ))
  have hd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (((hX2.hasDerivAt.const_mul β).fun_add
    (hX0.hasDerivAt.const_mul (‖A T‖ ^ 2 : ℂ))).fun_sub hlin)).const_mul 2).deriv
  change deriv (fun s ↦ 2 * Complex.reCLM (β * X2 s + (‖A T‖ ^ 2 : ℂ) * X0 s -
      ((χ / (2 * kt1) : ℝ) : ℂ) * (s : ℂ))) u = _ at hd
  rw [hd, Complex.reCLM_apply, show β * deriv X2 u + (‖A T‖ ^ 2 : ℂ) * deriv X0 u -
      ((χ / (2 * kt1) : ℝ) : ℂ) = A T ^ 2 * deriv X2 u *
      Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) + (‖A T‖ ^ 2 : ℂ) * deriv X0 u -
      ((χ / (2 * kt1) : ℝ) : ℂ) by dsimp [β]; ring,
    Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Complex-cast spatial derivative $\partial_u x^{(2)}$ of `quadDispX2`. -/
theorem ofReal_deriv_quadDispX2_u (kt1 ωc χ : ℝ) (A : ℝ → ℂ) {X0 X2 : ℝ → ℂ} {u : ℝ}
    (hX0 : DifferentiableAt ℝ X0 u) (hX2 : DifferentiableAt ℝ X2 u) (τ T : ℝ) :
    ((deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) u : ℝ) : ℂ) =
      (A T ^ 2 * deriv X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * deriv X0 u - ((χ / (2 * kt1) : ℝ) : ℂ)) +
      star (A T ^ 2 * deriv X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * deriv X0 u - ((χ / (2 * kt1) : ℝ) : ℂ)) := by
  rw [deriv_quadDispX2_u kt1 ωc χ A hX0 hX2 τ T]; exact ofReal_re_add_star _

/-- Second spatial derivative $\partial_u^2 x^{(2)}$ of `quadDispX2`. -/
theorem iteratedDeriv_two_quadDispX2_u (kt1 ωc χ : ℝ) (A : ℝ → ℂ) {X0 X2 : ℝ → ℂ}
    (hX0 : ContDiff ℝ 2 X0) (hX2 : ContDiff ℝ 2 X2) (u τ T : ℝ) :
    iteratedDeriv 2 (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) u =
      (A T ^ 2 * iteratedDeriv 2 X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * iteratedDeriv 2 X0 u +
        star (A T ^ 2 * iteratedDeriv 2 X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          (‖A T‖ ^ 2 : ℂ) * iteratedDeriv 2 X0 u)).re := by
  let β : ℂ := A T ^ 2 * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))
  have hX0_d : Differentiable ℝ X0 := hX0.differentiable (by decide)
  have hX2_d : Differentiable ℝ X2 := hX2.differentiable (by decide)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) = fun s ↦ 2 * Complex.reCLM
        (β * deriv X2 s + (‖A T‖ ^ 2 : ℂ) * deriv X0 s - ((χ / (2 * kt1) : ℝ) : ℂ)) from
      funext fun s ↦ by
        rw [deriv_quadDispX2_u kt1 ωc χ A (hX0_d s) (hX2_d s) τ T,
          show A T ^ 2 * deriv X2 s * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) =
            β * deriv X2 s by dsimp [β]; ring]
        simp only [Complex.reCLM_apply, Complex.add_re, Complex.star_def, Complex.conj_re]; ring]
  have hd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
    ((((hX2.differentiable_deriv_two u).hasDerivAt.const_mul β).fun_add
      ((hX0.differentiable_deriv_two u).hasDerivAt.const_mul (‖A T‖ ^ 2 : ℂ))).sub_const
      (((χ / (2 * kt1) : ℝ) : ℂ)))).const_mul 2).deriv
  change deriv (fun s ↦ 2 * Complex.reCLM (β * deriv X2 s + (‖A T‖ ^ 2 : ℂ) * deriv X0 s -
      ((χ / (2 * kt1) : ℝ) : ℂ))) u = _ at hd
  rw [hd, Complex.reCLM_apply, show β * deriv (deriv X2) u +
      (‖A T‖ ^ 2 : ℂ) * deriv (deriv X0) u = A T ^ 2 * iteratedDeriv 2 X2 u *
      Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
      (‖A T‖ ^ 2 : ℂ) * iteratedDeriv 2 X0 u by
    dsimp [β]; rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    ring]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Complex-cast second spatial derivative $\partial_u^2 x^{(2)}$ of `quadDispX2`. -/
theorem ofReal_iteratedDeriv_two_quadDispX2_u (kt1 ωc χ : ℝ) (A : ℝ → ℂ) {X0 X2 : ℝ → ℂ}
    (hX0 : ContDiff ℝ 2 X0) (hX2 : ContDiff ℝ 2 X2) (u τ T : ℝ) :
    ((iteratedDeriv 2 (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) u : ℝ) : ℂ) =
      (A T ^ 2 * iteratedDeriv 2 X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * iteratedDeriv 2 X0 u) +
      star (A T ^ 2 * iteratedDeriv 2 X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * iteratedDeriv 2 X0 u) := by
  rw [iteratedDeriv_two_quadDispX2_u kt1 ωc χ A hX0 hX2 u τ T]; exact ofReal_re_add_star _

private theorem hasDerivAt_quadDispX2_τ (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) (u τ T : ℝ) :
    HasDerivAt (fun s : ℝ ↦ quadDispX2 kt1 ωc χ A X0 X2 u s T)
      ((A T ^ 2 * (2 * Complex.I * (ωc : ℂ) * X2 u) *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T ^ 2 * (2 * Complex.I * (ωc : ℂ) * X2 u) *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)))).re) τ := by
  rw [show (fun s : ℝ ↦ quadDispX2 kt1 ωc χ A X0 X2 u s T) = fun s : ℝ ↦ 2 * Complex.reCLM
      ((A T ^ 2 * X2 u) * Complex.exp (2 * Complex.I * (ωc : ℂ) * (s : ℂ)) +
        ((‖A T‖ ^ 2 : ℂ) * X0 u - ((χ / (2 * kt1) : ℝ) : ℂ) * (u : ℂ))) from funext fun s ↦ by
    rw [quadDispX2_reCLM_eq]; congr 1; congr 1; ring]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Complex.I * (ωc : ℂ) * (s : ℂ))
      (2 * Complex.I * (ωc : ℂ)) τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp.const_mul (2 * Complex.I * (ωc : ℂ))
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ ((hlin.cexp.const_mul
    (A T ^ 2 * X2 u)).add_const _)).const_mul 2).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.star_def, Complex.conj_re]
  rw [show (A T ^ 2 * X2 u) * (Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) *
      (2 * Complex.I * (ωc : ℂ))) = A T ^ 2 * (2 * Complex.I * (ωc : ℂ) * X2 u) *
        Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) by ring]; ring

/-- Fast-time differentiability of `quadDispX2`. -/
theorem differentiableAt_quadDispX2_τ (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) (u τ T : ℝ) :
    DifferentiableAt ℝ (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 u s T) τ :=
  (hasDerivAt_quadDispX2_τ kt1 ωc χ A X0 X2 u τ T).differentiableAt

/-- Fast-time derivative $\partial_\tau x^{(2)}$ of `quadDispX2`. -/
theorem deriv_quadDispX2_τ (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) (u τ T : ℝ) :
    deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 u s T) τ =
      (A T ^ 2 * (2 * Complex.I * (ωc : ℂ) * X2 u) *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T ^ 2 * (2 * Complex.I * (ωc : ℂ) * X2 u) *
          Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)))).re :=
  (hasDerivAt_quadDispX2_τ kt1 ωc χ A X0 X2 u τ T).deriv

/-- Complex-cast fast-time derivative $\partial_\tau x^{(2)}$ of `quadDispX2`. -/
theorem ofReal_deriv_quadDispX2_τ (kt1 ωc χ : ℝ) (A X0 X2 : ℝ → ℂ) (u τ T : ℝ) :
    ((deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 u s T) τ : ℝ) : ℂ) =
      A T ^ 2 * (2 * Complex.I * (ωc : ℂ) * X2 u) *
        Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
      star (A T ^ 2 * (2 * Complex.I * (ωc : ℂ) * X2 u) *
        Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
  rw [deriv_quadDispX2_τ]; exact ofReal_re_add_star _

/-- Slow-time differentiability of `quadDispX2` for any differentiable amplitude $A(T)$. -/
theorem differentiableAt_quadDispX2_T (kt1 ωc χ : ℝ) {A : ℝ → ℂ} {T : ℝ}
    (hA : DifferentiableAt ℝ A T) (X0 X2 : ℝ → ℂ) (u τ : ℝ) :
    DifferentiableAt ℝ (fun S ↦ quadDispX2 kt1 ωc χ A X0 X2 u τ S) T := by
  rw [show (fun S : ℝ ↦ quadDispX2 kt1 ωc χ A X0 X2 u τ S) = fun S : ℝ ↦ 2 * Complex.reCLM
      ((A S * A S) * (X2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))) +
        (star (A S) * A S) * X0 u - ((χ / (2 * kt1) : ℝ) : ℂ) * (u : ℂ)) from funext fun S ↦ by
    rw [quadDispX2_reCLM_eq, ← star_mul_self_eq_norm_sq (A S)]; congr 1; congr 1; ring]
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt T ((((hA.hasDerivAt.mul
    hA.hasDerivAt).mul_const _).fun_add ((hA.hasDerivAt.star.mul hA.hasDerivAt).mul_const
    _)).sub_const _)).const_mul 2).differentiableAt

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ transverse displacement ansatz $y^{(2)} = 0$. -/
def ansatzY2 : TwoScaleField := fun _ _ _ ↦ 0
/-- Unapplied unfolding of `ansatzY2`. -/
theorem ansatzY2_def : ansatzY2 = fun (_ _ _ : ℝ) ↦ (0 : ℝ) := by unfold ansatzY2; rfl
/-- `ansatzY2` equals the zero `TwoScaleField`. -/
theorem ansatzY2_eq_zero : ansatzY2 = 0 := by unfold ansatzY2; rfl
@[simp, grind =]
theorem ansatzY2_apply (u τ T : ℝ) : ansatzY2 u τ T = 0 := by unfold ansatzY2; rfl

/-- Quadratic $\mathcal{O}(\varepsilon^2)$ angular perturbation ansatz $\theta^{(2)} = 0$. -/
def ansatzTheta2 : TwoScaleField := fun _ _ _ ↦ 0
/-- Unapplied unfolding of `ansatzTheta2`. -/
theorem ansatzTheta2_def : ansatzTheta2 = fun (_ _ _ : ℝ) ↦ (0 : ℝ) := by unfold ansatzTheta2; rfl
/-- `ansatzTheta2` equals the zero `TwoScaleField`. -/
theorem ansatzTheta2_eq_zero : ansatzTheta2 = 0 := by unfold ansatzTheta2; rfl
@[simp, grind =]
theorem ansatzTheta2_apply (u τ T : ℝ) : ansatzTheta2 u τ T = 0 := by unfold ansatzTheta2; rfl

/-- Constitutively consistent $\mathcal{O}(\varepsilon^2)$ longitudinal stress field
$F_1^{(2)}(u, \tau, T) = \mathrm{Re}\bigl(A(T)^2 P_2(u) e^{2 i \omega_c \tau} +
|A(T)|^2 P_0(u) - \frac{\chi}{2} + \mathrm{c.c.}\bigr)$, whose constant term evaluates to $-\chi$.
-/
noncomputable def quadStressF1_2 (ωc χ : ℝ) (A P0 P2 : ℝ → ℂ) : TwoScaleField := fun u τ T ↦
  (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
    (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ) +
    star (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
      (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ))).re
/-- Unapplied unfolding of `quadStressF1_2`. -/
theorem quadStressF1_2_def (ωc χ : ℝ) (A P0 P2 : ℝ → ℂ) :
    quadStressF1_2 ωc χ A P0 P2 = fun (u τ T : ℝ) ↦
      (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ) +
        star (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ))).re := by
  unfold quadStressF1_2; rfl
@[simp, grind =]
theorem quadStressF1_2_apply (ωc χ : ℝ) (A P0 P2 : ℝ → ℂ) (u τ T : ℝ) :
    quadStressF1_2 ωc χ A P0 P2 u τ T =
      (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ) +
        star (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ))).re := by
  unfold quadStressF1_2; rfl

/-- Complex-cast form of `quadStressF1_2`. -/
theorem ofReal_quadStressF1_2 (ωc χ : ℝ) (A P0 P2 : ℝ → ℂ) (u τ T : ℝ) :
    ((quadStressF1_2 ωc χ A P0 P2 u τ T : ℝ) : ℂ) =
      (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ)) +
      star (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (‖A T‖ ^ 2 : ℂ) * P0 u - ((χ / 2 : ℝ) : ℂ)) :=
  ofReal_re_add_star _

/-- Complex-cast decomposition of `quadStressF1_2` separating the $2\omega_c$ harmonic pair,
the mean stress $2 |A(T)|^2 \mathrm{Re}\,P_0(u)$, and the detuning $-\chi$. -/
theorem ofReal_quadStressF1_2_split (ωc χ : ℝ) (A P0 P2 : ℝ → ℂ) (u τ T : ℝ) :
    ((quadStressF1_2 ωc χ A P0 P2 u τ T : ℝ) : ℂ) =
      A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T ^ 2 * P2 u * Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))) +
        2 * (‖A T‖ ^ 2 : ℂ) * ((P0 u).re : ℂ) - (χ : ℂ) := by
  rw [ofReal_quadStressF1_2]
  have hP0 : P0 u + star (P0 u) = 2 * ((P0 u).re : ℂ) := by
    rw [← ofReal_re_add_star (P0 u)]; simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    push_cast; ring
  have hstA : star ((‖A T‖ ^ 2 : ℂ)) = (‖A T‖ ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow]; exact star_ofReal _
  simp only [star_sub, star_add, star_mul, hstA, star_ofReal]
  push_cast; linear_combination (‖A T‖ ^ 2 : ℂ) * hP0

/-- Exact constitutive identity $F_1^{(2)} = \tilde{k}_1 h_1^{(2)}$ for $\tilde{k}_1 \neq 0$ on
`(quadDispX2, ansatzY1, ansatzTheta1)`. -/
theorem quadStressF1_2_eq_constitutive {kt1 : ℝ} (hkt1 : kt1 ≠ 0) (ωc nu χ : ℝ)
    (A : ℝ → ℂ) {Y Θ X0 X2 : ℝ → ℂ} {u : ℝ}
    (hY : DifferentiableAt ℝ Y u) (hX0 : DifferentiableAt ℝ X0 u)
    (hX2 : DifferentiableAt ℝ X2 u) (τ T : ℝ) :
    kt1 * cubicQuadStrainH1 nu (quadDispX2 kt1 ωc χ A X0 X2)
        (ansatzY1 A ωc Y) (ansatzTheta1 A ωc Θ) u τ T =
      quadStressF1_2 ωc χ A (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2) u τ T := by
  apply Complex.ofReal_injective
  rw [ofReal_quadStressF1_2, cubicQuadStrainH1_apply]; push_cast
  rw [ofReal_deriv_quadDispX2_u kt1 ωc χ A hX0 hX2 τ T, ofReal_ansatzTheta1,
    ofReal_deriv_ansatzY1_u A ωc hY τ T]
  have hsub : (A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * deriv Y u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) -
      (nu : ℂ) * (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) =
      A T * (deriv Y u - (nu : ℂ) * Θ u) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (A T * (deriv Y u - (nu : ℂ) * Θ u) *
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
    simp only [star_sub, star_mul, star_ofReal]; ring
  have hp1 := harmonic_pair_mul_star_left ωc τ (A T * Θ u) (A T * (deriv Y u - (nu : ℂ) * Θ u))
  have hp2 := harmonic_pair_mul_star_left ωc τ (A T * Θ u) (A T * Θ u)
  dsimp only at hp1 hp2
  rw [hsub, sq (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
      star (A T * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))),
    hp1, hp2, quadStressP0_apply, quadStressP2_apply]
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hnA : star (A T) * A T = (‖A T‖ ^ 2 : ℂ) := star_mul_self_eq_norm_sq (A T)
  have hnΘ : star (Θ u) * Θ u = (‖Θ u‖ ^ 2 : ℂ) := star_mul_self_eq_norm_sq (Θ u)
  have hprod : star (A T) * star (Θ u) * (A T * Θ u) = (‖A T‖ ^ 2 : ℂ) * (‖Θ u‖ ^ 2 : ℂ) := by
    linear_combination (star (Θ u) * Θ u) * hnA + (‖A T‖ ^ 2 : ℂ) * hnΘ
  have hprod2 : A T * Θ u * (star (Θ u) * star (A T)) = (‖A T‖ ^ 2 : ℂ) * (‖Θ u‖ ^ 2 : ℂ) := by
    linear_combination hprod
  simp only [star_add, star_sub, star_mul, star_pow, star_div₀, star_ofNat, star_star, star_ofReal]
  push_cast; field_simp [hkt1_c]
  linear_combination
    2 * (kt1 : ℂ) * (star (Θ u) * (deriv Y u - (nu : ℂ) * Θ u) +
      Θ u * (star (deriv Y u) - star (Θ u) * (nu : ℂ))) * hnA +
    (kt1 : ℂ) * (nu : ℂ) * (hprod + hprod2)

/-- At $u = 1$, `quadStressF1_2` evaluates to $-\chi$ matching `eq:followerquadratic`. -/
theorem quadStressF1_2_tip {kt1 kt2 gt1 ωc nu : ℝ} (χ : ℝ) (A : ℝ → ℂ) {Y Θ X0 X2 : ℝ → ℂ}
    (hdY1 : deriv Y 1 - (nu : ℂ) * Θ 1 = 0) (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2) (τ T : ℝ) :
    quadStressF1_2 ωc χ A (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2) 1 τ T =
      -χ := by
  rw [quadStressF1_2_apply, hX0.quadStressP0_one hdY1, hX2.quadStressP2_one hdY1]
  simp only [mul_zero, zero_mul, add_zero, zero_sub, star_neg, star_ofReal, Complex.add_re,
    Complex.neg_re, Complex.ofReal_re]
  ring

/-! ### Section 4: Full `O(ε²)` Two-Scale PDE and Boundary Condition Verification -/

/-- Whenever $(Y, \Theta)$ satisfies `IsPrimalEigenmode` and $(X_0, X_2)$ solve `IsQuadModeX0` and
`IsQuadModeX2`, the assembled $\mathcal{O}(\varepsilon^2)$ tuple
`(quadDispX2 kt1 ωc χ A X0 X2, ansatzY2, ansatzTheta2)` satisfies clamping at $u = 0$ and
annihilates all three $\mathcal{O}(\varepsilon^2)$ follower-force and bulk balance jets. -/
theorem quadDispX2_satisfies_order2 {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hFc : kt1 * (nu - 1) = -Fc)
    {Y Θ X0 X2 A : ℝ → ℂ} (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0) (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (hA : Differentiable ℝ A) (χ : ℝ) {x3 y3 θ3 : TwoScaleField}
    (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T)) (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T))
    (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T))
    (hx3τ : ∀ u τ T, DifferentiableAt ℝ (x3 u · T) τ)
    (hx3T : ∀ u τ T, DifferentiableAt ℝ (x3 u τ ·) T)
    (hy3τ : ∀ u τ T, DifferentiableAt ℝ (y3 u · T) τ)
    (hy3T : ∀ u τ T, DifferentiableAt ℝ (y3 u τ ·) T)
    (hθ3τ : ∀ u τ T, DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ3T : ∀ u τ T, DifferentiableAt ℝ (θ3 u τ ·) T) :
    let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
    let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
    (∀ τ T, x2 0 τ T = 0 ∧ y2 0 τ T = 0 ∧ θ2 0 τ T = 0) ∧
    (∀ τ T,
      jet2 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
      jet2 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) := by
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, hdY1, _, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, hX0_0, _, hX0_ode⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, hX2_0, _, hX2_ode⟩
  have hY_d : Differentiable ℝ Y := hY.differentiable (by decide)
  have hΘ_d : Differentiable ℝ Θ := hΘ.differentiable (by decide)
  have hX0_d : Differentiable ℝ X0 := hX0_cd.differentiable (by decide)
  have hX2_d : Differentiable ℝ X2 := hX2_cd.differentiable (by decide)
  dsimp only; refine ⟨fun τ T ↦ ⟨by simp [quadDispX2_apply, hX0_0, hX2_0], rfl, rfl⟩, ?_, ?_⟩
  · intro τ T
    have hx2u := contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T
    have hy1u := contDiff_ansatzY1_u A ωc hY τ T
    have hθ1u := contDiff_ansatzTheta1_u A ωc hΘ τ T
    refine ⟨?_, ?_, ?_⟩
    · rw [jet2_twoScaleFollowerResidual1_transverse kt1 Fc χ nu ansatzX1_eq_zero
        (quadDispX2 kt1 ωc χ A X0 X2) x3 (ansatzY1 A ωc Y) ansatzY2 y3 (ansatzTheta1 A ωc Θ)
        ansatzTheta2 θ3 τ T (hx2u.differentiable (by decide) 1)
        ((hx3u τ T).differentiable (by decide) 1) (hy1u.differentiable (by decide) 1)
        (differentiableAt_const 0) ((hy3u τ T).differentiable (by decide) 1),
        ← cubicQuadStrainH1_apply nu (quadDispX2 kt1 ωc χ A X0 X2) (ansatzY1 A ωc Y)
        (ansatzTheta1 A ωc Θ) 1 τ T,
        quadStressF1_2_eq_constitutive hkt1 ωc nu χ A (hY_d 1) (hX0_d 1) (hX2_d 1) τ T,
        quadStressF1_2_tip χ A hdY1 hX0 hX2 τ T]; ring
    · rw [jet2_twoScaleFollowerResidual2_transverse kt2 nu ansatzX1_eq_zero
        (quadDispX2 kt1 ωc χ A X0 X2) x3 (ansatzY1 A ωc Y) ansatzY2 y3 (ansatzTheta1 A ωc Θ)
        ansatzTheta2 θ3 τ T (hx2u.differentiable (by decide) 1)
        ((hx3u τ T).differentiable (by decide) 1) (hy1u.differentiable (by decide) 1)
        (differentiableAt_const 0) ((hy3u τ T).differentiable (by decide) 1)]
      simp [ansatzY2_def]
    · rw [jet2_twoScaleFollowerResidual3_transverse (ansatzTheta1 A ωc Θ) ansatzTheta2 θ3 τ T
        (hθ1u.differentiable (by decide) 1) (differentiableAt_const 0)
        ((hθ3u τ T).differentiable (by decide) 1)]; simp [ansatzTheta2_def]
  · intro u hu τ T
    have hx2u := contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T
    have hy1u := contDiff_ansatzY1_u A ωc hY τ T
    have hθ1u := contDiff_ansatzTheta1_u A ωc hΘ τ T
    have hx2τ := differentiableAt_quadDispX2_τ kt1 ωc χ A X0 X2 u τ T
    have hx2T := differentiableAt_quadDispX2_T kt1 ωc χ (hA T) X0 X2 u τ
    have hy1τ := differentiableAt_ansatzY1_τ A ωc Y u τ T
    have hy1T := differentiableAt_ansatzY1_T (hA T) ωc Y u τ
    have hθ1τ := differentiableAt_ansatzTheta1_τ A ωc Θ u τ T
    have hθ1T := differentiableAt_ansatzTheta1_T (hA T) ωc Θ u τ
    have hd2_0 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) u = 0 := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [jet2_twoScaleBalance1_eq_quadForcingField1 kt1 kt2 gt1 nu ansatzX1_eq_zero
        (quadDispX2 kt1 ωc χ A X0 X2) x3 (ansatzY1 A ωc Y) ansatzY2 y3 (ansatzTheta1 A ωc Θ)
        ansatzTheta2 θ3 u τ T hx2u (hx3u τ T) hy1u contDiff_const (hy3u τ T) hθ1u
        contDiff_const (hθ3u τ T) hx2τ (hx3τ u τ T) hx2T (hx3T u τ T) hy1τ
        (differentiableAt_const 0) (hy3τ u τ T) hy1T (differentiableAt_const 0) (hy3T u τ T)]
      suffices h0 : ((gt1 * deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 u s T) τ -
          kt1 * iteratedDeriv 2 (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) u -
          quadForcingField1 kt1 kt2 gt1 nu (ansatzY1 A ωc Y) (ansatzTheta1 A ωc Θ) u τ T : ℝ) :
          ℂ) = 0 from Complex.ofReal_eq_zero.mp h0
      push_cast; rw [ofReal_deriv_quadDispX2_τ,
        ofReal_iteratedDeriv_two_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd u τ T,
        ofReal_quadForcingField1_ansatz kt1 kt2 gt1 ωc nu A hY hΘ_d u τ T]
      let E2 : ℂ := Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ))
      have hode0 : (kt1 : ℂ) * iteratedDeriv 2 X0 u - quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u = 0 :=
        sub_eq_zero.mpr (hX0_ode u hu)
      have hode2 : (kt1 : ℂ) * iteratedDeriv 2 X2 u - 2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) * X2 u -
          quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u = 0 := sub_eq_zero.mpr (hX2_ode u hu)
      have hode0_s : star ((kt1 : ℂ) * iteratedDeriv 2 X0 u -
          quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ u) = 0 := by rw [hode0, star_zero]
      have hode2_s : star ((kt1 : ℂ) * iteratedDeriv 2 X2 u -
          2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) * X2 u -
          quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ u) = 0 := by rw [hode2, star_zero]
      simp only [star_add, star_sub, star_neg, star_mul, star_pow, star_ofNat, star_ofReal]
        at hode0_s hode2_s ⊢
      linear_combination -(A T ^ 2 * E2) * hode2 - (star (A T) ^ 2 * star E2) * hode2_s -
        (‖A T‖ ^ 2 : ℂ) * hode0 - (‖A T‖ ^ 2 : ℂ) * hode0_s
    · rw [jet2_twoScaleBalance2_transverse hFc ansatzX1_eq_zero (quadDispX2 kt1 ωc χ A X0 X2) x3
        (ansatzY1 A ωc Y) ansatzY2 y3 (ansatzTheta1 A ωc Θ) ansatzTheta2 θ3 u τ T hx2u (hx3u τ T)
        hy1u contDiff_const (hy3u τ T) hθ1u contDiff_const (hθ3u τ T) hx2τ (hx3τ u τ T) hx2T
        (hx3T u τ T) hy1τ (differentiableAt_const 0) (hy3τ u τ T) hy1T (differentiableAt_const 0)
        (hy3T u τ T)]
      simp only [ansatzY2_def, ansatzTheta2_def, deriv_const, hd2_0]; ring
    · rw [jet2_twoScaleBalance3_transverse hFc ansatzX1_eq_zero (quadDispX2 kt1 ωc χ A X0 X2) x3
        (ansatzY1 A ωc Y) ansatzY2 y3 (ansatzTheta1 A ωc Θ) ansatzTheta2 θ3 u τ T
        (hx2u.differentiable (by decide) u) ((hx3u τ T).differentiable (by decide) u)
        (hy1u.differentiable (by decide) u) (differentiableAt_const 0)
        ((hy3u τ T).differentiable (by decide) u) hθ1u contDiff_const (hθ3u τ T) hθ1τ
        (differentiableAt_const 0) (hθ3τ u τ T) hθ1T (differentiableAt_const 0) (hθ3T u τ T)]
      simp only [ansatzY2_def, ansatzTheta2_def, deriv_const, hd2_0]; ring

/-- Concrete instantiation of `quadDispX2_satisfies_order2` using the Green's-function solutions
`quadModeX0` and `quadModeX2` when $\tilde{k}_1, \tilde{\gamma}_1, \tilde{\gamma}_3, \omega_c
\neq 0$. -/
theorem quadModeX0_quadModeX2_satisfies_order2 {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0)
    (hFc : kt1 * (nu - 1) = -Fc) {Y Θ A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ) (hA : Differentiable ℝ A) (χ : ℝ)
    {x3 y3 θ3 : TwoScaleField} (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T))
    (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T)) (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T))
    (hx3τ : ∀ u τ T, DifferentiableAt ℝ (x3 u · T) τ)
    (hx3T : ∀ u τ T, DifferentiableAt ℝ (x3 u τ ·) T)
    (hy3τ : ∀ u τ T, DifferentiableAt ℝ (y3 u · T) τ)
    (hy3T : ∀ u τ T, DifferentiableAt ℝ (y3 u τ ·) T)
    (hθ3τ : ∀ u τ T, DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ3T : ∀ u τ T, DifferentiableAt ℝ (θ3 u τ ·) T) :
    let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
    let x2 := quadDispX2 kt1 ωc χ A (quadModeX0 kt1 kt2 gt1 ωc nu Y Θ)
      (quadModeX2 kt1 kt2 gt1 ωc nu Y Θ)
    let y2 := ansatzY2; let θ2 := ansatzTheta2
    (∀ τ T, x2 0 τ T = 0 ∧ y2 0 τ T = 0 ∧ θ2 0 τ T = 0) ∧
    (∀ τ T,
      jet2 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
      jet2 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet2 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) := by
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, _, _, _⟩
  exact quadDispX2_satisfies_order2 hkt1 hgt3 hFc hm
    (quadModeX0_isQuadModeX0 hkt1 hY (hΘ.of_le (by decide)))
    (quadModeX2_isQuadModeX2 hkt1 hgt1 hωc hY (hΘ.of_le (by decide)))
    hA χ hx3u hy3u hθ3u hx3τ hx3T hy3τ hy3T hθ3τ hθ3T

end Papers.arxiv_2605_14702
