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

public import Papers.arxiv_2605_14702.CubicDefs
public import Papers.arxiv_2605_14702.QuadraticTheory

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cubic Weakly Nonlinear Reduction, Fredholm Solvability, and Supercritical Hopf Theorem

This module formalizes the $\mathcal{O}(\varepsilon^3)$ boundary-homogenizing transform, the
exact $\mathcal{O}(\varepsilon^3)$ forced linear system and harmonic decomposition into
`resonantVectorG` and non-secular $e^{\pm 3 i \omega_c \tau}$ forcing, fast-period orthogonality
and exact equivalence between Fredholm solvability and the Stuart-Landau normal form, and the
end-to-end conditional supercritical Hopf theorem from `arXiv:2605.14702v2` (`manuscript.tex`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.cubicTildeY3`, `Papers.arxiv_2605_14702.cubicTildeTheta3`,
  `Papers.arxiv_2605_14702.cubicTildeProfile`,
  `Papers.arxiv_2605_14702.cubicTransform_satisfiesPrimalBC_iff`:
  boundary-homogenizing transform (`eq:cubic_transform`) and exact equivalence with
  `SatisfiesPrimalBC`.
* `Papers.arxiv_2605_14702.nonSecularVector3`, `Papers.arxiv_2605_14702.cubicTotalForcing`,
  `Papers.arxiv_2605_14702.cubicForcedSystem_exact`:
  exact $\mathcal{O}(\varepsilon^3)$ forced linear system decomposition into
  `resonantVectorG * e^{i\omega_c\tau} + c.c.` and `nonSecularVector3 * e^{3i\omega_c\tau} + c.c.`
  with zero remainder.
* `Papers.arxiv_2605_14702.fredholm_solvability_of_periodic_cubic`,
  `Papers.arxiv_2605_14702.cubic_periodic_solvability_iff_stuartLandau`:
  fast-period orthogonality over $[0, 2\pi/\omega_c]$ and equivalence between Fredholm
  orthogonality and `SolvesStuartLandau`.
* `Papers.arxiv_2605_14702.supercritical_hopf_weakly_nonlinear_theorem`:
  end-to-end weakly nonlinear supercritical Hopf normal-form theorem tying together the
  $\mathcal{O}(\varepsilon)$, $\mathcal{O}(\varepsilon^2)$, and $\mathcal{O}(\varepsilon^3)$
  expansions, Stuart-Landau orbital stability, and square-root tip displacement scaling.

## Source correspondence

* Sections III–V and Appendix B.3–B.4 (`eq:dynamicscubic`–`eq:stuart_landau`) of `manuscript.tex`
  (`arXiv:2605.14702v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Private Algebraic, Conjugation, and Calculus Helpers -/

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private theorem two_mul_ofReal_re (z : ℂ) : 2 * ((z.re : ℝ) : ℂ) = z + star z := by
  apply Complex.ext <;> simp; ring

private theorem re_mul_two (a z : ℂ) : 2 * a * ((z.re : ℝ) : ℂ) = a * (z + star z) := by
  rw [mul_assoc, mul_comm a, ← mul_assoc, two_mul_ofReal_re, mul_comm]

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.normSq_apply]; ring

private theorem mul_star_self_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private theorem exp_I_mul_self (ωc τ : ℝ) :
    Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) *
        Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring

private theorem exp_I_mul_star_self (ωc τ : ℝ) :
    Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) *
        star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) = 1 := by
  rw [mul_star_self_eq_norm_sq, show Complex.I * (ωc : ℂ) * (τ : ℂ) =
    ((ωc * τ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]; norm_num

private theorem exp_two_I (ωc τ : ℝ) :
    Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) ^ 2 := by rw [sq, ← exp_I_mul_self]

private theorem exp_three_I (ωc τ : ℝ) :
    Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) ^ 3 := by
  rw [show 3 * Complex.I * (ωc : ℂ) * (τ : ℂ) =
      Complex.I * (ωc : ℂ) * (τ : ℂ) + 2 * Complex.I * (ωc : ℂ) * (τ : ℂ) by ring,
    Complex.exp_add, exp_two_I]; ring

private theorem star_exp_I_eq_inv (ωc τ : ℝ) :
    star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) =
      (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))⁻¹ :=
  eq_inv_of_mul_eq_one_right (exp_I_mul_star_self ωc τ)

private theorem contDiff_one_deriv_of_two_real {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) f := hf
  simpa [iteratedDeriv_one] using (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp h).2

/-! ### Section 1: `O(ε³)` Boundary-Homogenizing Transform (`eq:cubic_transform`) -/

/-- Homogenized $\mathcal{O}(\varepsilon^3)$ transverse perturbation field
$\tilde{y}^{(3)}(u, \tau, T) = y^{(3)}(u, \tau, T) + \frac{\chi}{\tilde{k}_1}
\theta^{(1)}(1, \tau, T) u$. -/
noncomputable def cubicTildeY3 (kt1 χ : ℝ) (θ1 y3 : TwoScaleField) : TwoScaleField :=
  fun u τ T ↦ y3 u τ T + (χ / kt1) * θ1 1 τ T * u

/-- Unapplied unfolding of `cubicTildeY3`. -/
theorem cubicTildeY3_def (kt1 χ : ℝ) (θ1 y3 : TwoScaleField) :
    cubicTildeY3 kt1 χ θ1 y3 = fun u τ T ↦ y3 u τ T + (χ / kt1) * θ1 1 τ T * u := by rfl

@[simp, grind =]
theorem cubicTildeY3_apply (kt1 χ : ℝ) (θ1 y3 : TwoScaleField) (u τ T : ℝ) :
    cubicTildeY3 kt1 χ θ1 y3 u τ T = y3 u τ T + (χ / kt1) * θ1 1 τ T * u := by rfl

/-- Homogenized $\mathcal{O}(\varepsilon^3)$ angular perturbation field
$\tilde{\theta}^{(3)}(u, \tau, T) = \theta^{(3)}(u, \tau, T) -
\frac{1}{6}(\theta^{(1)}(u, \tau, T))^3$. -/
noncomputable def cubicTildeTheta3 (θ1 θ3 : TwoScaleField) : TwoScaleField :=
  fun u τ T ↦ θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3

/-- Unapplied unfolding of `cubicTildeTheta3`. -/
theorem cubicTildeTheta3_def (θ1 θ3 : TwoScaleField) :
    cubicTildeTheta3 θ1 θ3 = fun u τ T ↦ θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3 := by rfl

@[simp, grind =]
theorem cubicTildeTheta3_apply (θ1 θ3 : TwoScaleField) (u τ T : ℝ) :
    cubicTildeTheta3 θ1 θ3 u τ T = θ3 u τ T - (1 / 6) * θ1 u τ T ^ 3 := by rfl

/-- Complex-cast 3-component homogenized $\mathcal{O}(\varepsilon^3)$ profile
$\tilde{\xi}^{(3)}(\cdot, \tau, T) = (x^{(3)}, \tilde{y}^{(3)}, \tilde{\theta}^{(3)})$. -/
noncomputable def cubicTildeProfile (kt1 χ : ℝ) (θ1 x3 y3 θ3 : TwoScaleField) (τ T : ℝ) :
    RodProfile :=
  mkProfile (fun u ↦ (x3 u τ T : ℂ)) (fun u ↦ (cubicTildeY3 kt1 χ θ1 y3 u τ T : ℂ))
    (fun u ↦ (cubicTildeTheta3 θ1 θ3 u τ T : ℂ))

/-- Unapplied unfolding of `cubicTildeProfile`. -/
theorem cubicTildeProfile_def (kt1 χ : ℝ) (θ1 x3 y3 θ3 : TwoScaleField) (τ T : ℝ) :
    cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T =
      mkProfile (fun u ↦ (x3 u τ T : ℂ)) (fun u ↦ (cubicTildeY3 kt1 χ θ1 y3 u τ T : ℂ))
        (fun u ↦ (cubicTildeTheta3 θ1 θ3 u τ T : ℂ)) := by rfl

@[simp, grind =]
theorem cubicTildeProfile_zero (kt1 χ : ℝ) (θ1 x3 y3 θ3 : TwoScaleField) (τ T u : ℝ) :
    cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T u 0 = (x3 u τ T : ℂ) := by
  rw [cubicTildeProfile_def, mkProfile_zero]

@[simp, grind =]
theorem cubicTildeProfile_one (kt1 χ : ℝ) (θ1 x3 y3 θ3 : TwoScaleField) (τ T u : ℝ) :
    cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T u 1 = (cubicTildeY3 kt1 χ θ1 y3 u τ T : ℂ) := by
  rw [cubicTildeProfile_def, mkProfile_one]

@[simp, grind =]
theorem cubicTildeProfile_two (kt1 χ : ℝ) (θ1 x3 y3 θ3 : TwoScaleField) (τ T u : ℝ) :
    cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T u 2 = (cubicTildeTheta3 θ1 θ3 u τ T : ℂ) := by
  rw [cubicTildeProfile_def, mkProfile_two]

/-- Spatial $C^n$ regularity of `cubicTildeY3` when $y^{(3)}(\cdot, \tau, T) \in C^n$. -/
theorem contDiff_cubicTildeY3_u {n : ℕ∞} (kt1 χ : ℝ) (θ1 : TwoScaleField) {y3 : TwoScaleField}
    (hy3 : ∀ τ T, ContDiff ℝ n (y3 · τ T)) (τ T : ℝ) :
    ContDiff ℝ n (fun u ↦ cubicTildeY3 kt1 χ θ1 y3 u τ T) := by
  simp_rw [cubicTildeY3_apply]; exact (hy3 τ T).add (contDiff_const.mul contDiff_id)

/-- Spatial $C^n$ regularity of `cubicTildeTheta3` when $\theta^{(1)}, \theta^{(3)} \in C^n$. -/
theorem contDiff_cubicTildeTheta3_u {n : ℕ∞} {θ1 θ3 : TwoScaleField}
    (hθ1 : ∀ τ T, ContDiff ℝ n (θ1 · τ T)) (hθ3 : ∀ τ T, ContDiff ℝ n (θ3 · τ T)) (τ T : ℝ) :
    ContDiff ℝ n (fun u ↦ cubicTildeTheta3 θ1 θ3 u τ T) := by
  simp_rw [cubicTildeTheta3_apply]; exact (hθ3 τ T).sub (contDiff_const.mul ((hθ1 τ T).pow 3))

/-- Spatial $C^n$ regularity of every component of `cubicTildeProfile`. -/
theorem contDiff_cubicTildeProfile {n : ℕ∞} (kt1 χ : ℝ) {θ1 x3 y3 θ3 : TwoScaleField}
    (hx3 : ∀ τ T, ContDiff ℝ n (x3 · τ T)) (hy3 : ∀ τ T, ContDiff ℝ n (y3 · τ T))
    (hθ1 : ∀ τ T, ContDiff ℝ n (θ1 · τ T)) (hθ3 : ∀ τ T, ContDiff ℝ n (θ3 · τ T))
    (τ T : ℝ) (i : Fin 3) :
    ContDiff ℝ n (fun u ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T u i) := by
  fin_cases i <;> dsimp
  · simp_rw [cubicTildeProfile_zero]; exact Complex.ofRealCLM.contDiff.comp (hx3 τ T)
  · simp_rw [cubicTildeProfile_one]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_cubicTildeY3_u kt1 χ θ1 hy3 τ T)
  · simp_rw [cubicTildeProfile_two]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_cubicTildeTheta3_u hθ1 hθ3 τ T)

private theorem differentiableAt_cubicTildeY3_u (kt1 χ : ℝ) (θ1 : TwoScaleField)
    {y3 : TwoScaleField} {u τ T : ℝ} (hy3 : DifferentiableAt ℝ (y3 · τ T) u) :
    DifferentiableAt ℝ (fun s ↦ cubicTildeY3 kt1 χ θ1 y3 s τ T) u := by
  simp_rw [cubicTildeY3_apply]; exact hy3.add (differentiableAt_id.const_mul _)

private theorem differentiableAt_cubicTildeY3_τ (kt1 χ : ℝ) {θ1 y3 : TwoScaleField}
    {u τ T : ℝ} (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hθ1τ : DifferentiableAt ℝ (θ1 1 · T) τ) :
    DifferentiableAt ℝ (fun s ↦ cubicTildeY3 kt1 χ θ1 y3 u s T) τ := by
  simp_rw [cubicTildeY3_apply]; exact hy3τ.add ((hθ1τ.const_mul _).mul_const u)

private theorem differentiableAt_cubicTildeTheta3_u {θ1 θ3 : TwoScaleField} {u τ T : ℝ}
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) u) (hθ3 : DifferentiableAt ℝ (θ3 · τ T) u) :
    DifferentiableAt ℝ (fun s ↦ cubicTildeTheta3 θ1 θ3 s τ T) u := by
  simp_rw [cubicTildeTheta3_apply]; exact hθ3.sub ((hθ1.pow 3).const_mul _)

private theorem differentiableAt_cubicTildeTheta3_τ {θ1 θ3 : TwoScaleField} {u τ T : ℝ}
    (hθ1τ : DifferentiableAt ℝ (θ1 u · T) τ) (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ) :
    DifferentiableAt ℝ (fun s ↦ cubicTildeTheta3 θ1 θ3 u s T) τ := by
  simp_rw [cubicTildeTheta3_apply]; exact hθ3τ.sub ((hθ1τ.pow 3).const_mul _)

/-- Spatial derivative $\partial_u \tilde{y}^{(3)}$ of `cubicTildeY3`. -/
theorem deriv_cubicTildeY3_u (kt1 χ : ℝ) (θ1 : TwoScaleField) {y3 : TwoScaleField} {u τ T : ℝ}
    (hy3 : DifferentiableAt ℝ (y3 · τ T) u) :
    deriv (fun s ↦ cubicTildeY3 kt1 χ θ1 y3 s τ T) u =
      deriv (fun s ↦ y3 s τ T) u + (χ / kt1) * θ1 1 τ T := by
  simp_rw [cubicTildeY3_apply]
  exact (hy3.hasDerivAt.add (by simpa only [mul_one] using (hasDerivAt_id' u).const_mul _)).deriv

/-- Second spatial derivative $\partial_u^2 \tilde{y}^{(3)}$ of `cubicTildeY3`. -/
theorem iteratedDeriv_two_cubicTildeY3_u (kt1 χ : ℝ) (θ1 : TwoScaleField) {y3 : TwoScaleField}
    {τ T : ℝ} (hy3 : ContDiff ℝ 2 (y3 · τ T)) (u : ℝ) :
    iteratedDeriv 2 (fun s ↦ cubicTildeY3 kt1 χ θ1 y3 s τ T) u =
      iteratedDeriv 2 (fun s ↦ y3 s τ T) u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s ↦ cubicTildeY3 kt1 χ θ1 y3 s τ T) =
        fun s ↦ deriv (fun r ↦ y3 r τ T) s + (χ / kt1) * θ1 1 τ T from
      funext fun s ↦ deriv_cubicTildeY3_u kt1 χ θ1 (hy3.differentiable (by decide) s),
    deriv_add_const]

/-- Fast-time derivative $\partial_\tau \tilde{y}^{(3)}$ of `cubicTildeY3`. -/
theorem deriv_cubicTildeY3_τ (kt1 χ : ℝ) {θ1 y3 : TwoScaleField} {u τ T : ℝ}
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hθ1τ : DifferentiableAt ℝ (θ1 1 · T) τ) :
    deriv (fun s ↦ cubicTildeY3 kt1 χ θ1 y3 u s T) τ =
      deriv (fun s ↦ y3 u s T) τ + (χ / kt1) * deriv (fun s ↦ θ1 1 s T) τ * u := by
  rw [show (fun s ↦ cubicTildeY3 kt1 χ θ1 y3 u s T) = fun s ↦ y3 u s T + ((χ / kt1) * u) * θ1 1 s T
      from funext fun s ↦ by rw [cubicTildeY3_apply]; ring,
    (hy3τ.hasDerivAt.fun_add (hθ1τ.hasDerivAt.const_mul _)).deriv]; ring

/-- Spatial derivative $\partial_u \tilde{\theta}^{(3)}$ of `cubicTildeTheta3`. -/
theorem deriv_cubicTildeTheta3_u {θ1 θ3 : TwoScaleField} {u τ T : ℝ}
    (hθ1 : DifferentiableAt ℝ (θ1 · τ T) u) (hθ3 : DifferentiableAt ℝ (θ3 · τ T) u) :
    deriv (fun s ↦ cubicTildeTheta3 θ1 θ3 s τ T) u =
      deriv (fun s ↦ θ3 s τ T) u - (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 s τ T) u := by
  rw [show (fun s ↦ cubicTildeTheta3 θ1 θ3 s τ T) = fun s ↦ θ3 s τ T - (1 / 6) * θ1 s τ T ^ 3 from
      funext fun s ↦ cubicTildeTheta3_apply θ1 θ3 s τ T,
    (hθ3.hasDerivAt.fun_sub ((hθ1.hasDerivAt.fun_pow 3).const_mul (1 / 6))).deriv]; ring

/-- Second spatial derivative $\partial_u^2 \tilde{\theta}^{(3)}$ of `cubicTildeTheta3`. -/
theorem iteratedDeriv_two_cubicTildeTheta3_u {θ1 θ3 : TwoScaleField} {τ T : ℝ}
    (hθ1 : ContDiff ℝ 2 (θ1 · τ T)) (hθ3 : ContDiff ℝ 2 (θ3 · τ T)) (u : ℝ) :
    iteratedDeriv 2 (fun s ↦ cubicTildeTheta3 θ1 θ3 s τ T) u =
      iteratedDeriv 2 (fun s ↦ θ3 s τ T) u -
        θ1 u τ T * deriv (fun s ↦ θ1 s τ T) u ^ 2 -
        (1 / 2) * θ1 u τ T ^ 2 * iteratedDeriv 2 (fun s ↦ θ1 s τ T) u := by
  have hd {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      ((contDiff_one_deriv_of_two_real hf).differentiable one_ne_zero u).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s ↦ cubicTildeTheta3 θ1 θ3 s τ T) = fun s ↦ deriv (fun r ↦ θ3 r τ T) s -
        (1 / 2) * θ1 s τ T ^ 2 * deriv (fun r ↦ θ1 r τ T) s from
      funext fun s ↦ deriv_cubicTildeTheta3_u (hθ1.differentiable (by decide) s)
        (hθ3.differentiable (by decide) s),
    ((hd hθ3).fun_sub ((((hθ1.differentiable (by decide) u).hasDerivAt.fun_pow 2).const_mul
      (1 / 2)).fun_mul (hd hθ1))).deriv]; ring

/-- Fast-time derivative $\partial_\tau \tilde{\theta}^{(3)}$ of `cubicTildeTheta3`. -/
theorem deriv_cubicTildeTheta3_τ {θ1 θ3 : TwoScaleField} {u τ T : ℝ}
    (hθ1τ : DifferentiableAt ℝ (θ1 u · T) τ) (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ) :
    deriv (fun s ↦ cubicTildeTheta3 θ1 θ3 u s T) τ =
      deriv (fun s ↦ θ3 u s T) τ - (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 u s T) τ := by
  rw [show (fun s ↦ cubicTildeTheta3 θ1 θ3 u s T) = fun s ↦ θ3 u s T - (1 / 6) * θ1 u s T ^ 3 from
      funext fun s ↦ cubicTildeTheta3_apply θ1 θ3 u s T,
    (hθ3τ.hasDerivAt.fun_sub ((hθ1τ.hasDerivAt.fun_pow 3).const_mul (1 / 6))).deriv]; ring

private theorem deriv_ofReal_comp_eq {f : ℝ → ℝ} {u : ℝ} (hf : DifferentiableAt ℝ f u) :
    deriv (fun s ↦ (f s : ℂ)) u = ((deriv f u : ℝ) : ℂ) :=
  (hf.hasDerivAt.ofReal_comp).deriv

private theorem iteratedDeriv_two_ofReal_comp_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u : ℝ) :
    iteratedDeriv 2 (fun s ↦ (f s : ℂ)) u = ((iteratedDeriv 2 f u : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s ↦ (f s : ℂ)) = fun s ↦ ((deriv f s : ℝ) : ℂ) from
      funext fun s ↦ deriv_ofReal_comp_eq (hf.differentiable (by decide) s)]
  exact deriv_ofReal_comp_eq ((contDiff_one_deriv_of_two_real hf).differentiable one_ne_zero u)

/-- Exact equivalence (`eq:clampingcubic`, `eq:followercubic_stress`, `eq:followercubic_geom`,
`eq:cubic_transform_clamp`, `eq:cubic_transform_free`): under clamping
$x^{(3)}(0) = y^{(3)}(0) = \theta^{(3)}(0) = 0$ and the leading/quadratic BCs, vanishing of all
three $\mathcal{O}(\varepsilon^3)$ follower-force residuals at $u = 1$ holds if and only if
`cubicTildeProfile` satisfies `SatisfiesPrimalBC nu`. -/
theorem cubicTransform_satisfiesPrimalBC_iff {kt1 kt2 nu Fc χ : ℝ}
    (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (τ T : ℝ)
    (hx2_1 : DifferentiableAt ℝ (x2 · τ T) 1) (hx3_1 : DifferentiableAt ℝ (x3 · τ T) 1)
    (hy1_1 : DifferentiableAt ℝ (y1 · τ T) 1) (hy3_1 : DifferentiableAt ℝ (y3 · τ T) 1)
    (hθ1_1 : DifferentiableAt ℝ (θ1 · τ T) 1) (hθ2_1 : DifferentiableAt ℝ (θ2 · τ T) 1)
    (hθ3_1 : DifferentiableAt ℝ (θ3 · τ T) 1)
    (hθ1_0 : θ1 0 τ T = 0)
    (hy1_tip : deriv (fun s ↦ y1 s τ T) 1 = nu * θ1 1 τ T)
    (hdθ1_tip : deriv (fun s ↦ θ1 s τ T) 1 = 0)
    (hx2_tip : deriv (fun s ↦ x2 s τ T) 1 = -(1 / 2) * nu * θ1 1 τ T ^ 2 - χ / kt1)
    (hx3_0 : x3 0 τ T = 0) (hy3_0 : y3 0 τ T = 0) (hθ3_0 : θ3 0 τ T = 0) :
    (jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ↔
    SatisfiesPrimalBC nu (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) := by
  rw [jet3_twoScaleFollowerResidual1_cubic kt1 Fc χ nu hx1 hy2 hθ2 x2 x3 y1 y3 θ1 θ3 τ T
      hx2_1 hx3_1 hy1_1 hy3_1,
    jet3_twoScaleFollowerResidual2_cubic kt2 nu hx1 hy2 hθ2 x2 x3 y1 y3 θ1 θ3 τ T
      hx2_1 hx3_1 hy1_1 hy3_1,
    jet3_twoScaleFollowerResidual3_cubic θ1 θ2 θ3 τ T hθ1_1 hθ2_1 hθ3_1,
    cubicStrainH2_tip_eq hy1_tip hx2_tip, SatisfiesPrimalBC_def,
    show deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T s 0) 1 =
        ((deriv (fun s ↦ x3 s τ T) 1 : ℝ) : ℂ) from by
      simp only [cubicTildeProfile_zero]; exact deriv_ofReal_comp_eq hx3_1,
    show deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T s 1) 1 -
        (nu : ℂ) * cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T 1 2 =
        ((deriv (fun s ↦ y3 s τ T) 1 - nu * (θ3 1 τ T - (1 / 6) * θ1 1 τ T ^ 3) +
          (χ / kt1) * θ1 1 τ T : ℝ) : ℂ) from by
      simp only [cubicTildeProfile_one, cubicTildeProfile_two]
      rw [deriv_ofReal_comp_eq (differentiableAt_cubicTildeY3_u kt1 χ θ1 hy3_1),
        deriv_cubicTildeY3_u kt1 χ θ1 hy3_1, cubicTildeTheta3_apply]; push_cast; ring,
    show deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T s 2) 1 =
        ((deriv (fun s ↦ θ3 s τ T) 1 : ℝ) : ℂ) from by
      simp only [cubicTildeProfile_two]
      rw [deriv_ofReal_comp_eq (differentiableAt_cubicTildeTheta3_u hθ1_1 hθ3_1),
        deriv_cubicTildeTheta3_u hθ1_1 hθ3_1, hdθ1_tip]; push_cast; ring]
  simp only [cubicTildeProfile_zero, cubicTildeProfile_one, cubicTildeProfile_two,
    cubicTildeY3_apply, cubicTildeTheta3_apply, hx3_0, hy3_0, hθ1_0, hθ3_0, Complex.ofReal_zero,
    mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    true_and, Complex.ofReal_eq_zero]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦
      ⟨(mul_eq_zero.mp h1).resolve_left hkt1, (mul_eq_zero.mp h2).resolve_left hkt2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by rw [h1, mul_zero], by rw [h2, mul_zero], h3⟩⟩

/-! ### Section 2: Exact `O(ε³)` Forced Linear System and Complete Harmonic Decomposition -/

/-- Non-secular third-harmonic ($e^{3 i \omega_c \tau}$) forcing profile
$g_{1,3}(u)$ for the transverse balance equation. -/
noncomputable def nonSecularG1_3 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 P2 : ℝ → ℂ) (u : ℝ) : ℂ :=
  Complex.I * (ωc : ℂ) * (((1 - (kt2 / kt1) * gt1 : ℝ) : ℂ)) *
      (2 * X2 u * Θ u + Y u * Θ u ^ 2) +
    (((1 - kt2 / kt1 : ℝ) : ℂ)) * deriv Θ u * (P2 u + (kt2 : ℂ) * Θ u * anisoH2 nu Y Θ u)

/-- Unapplied unfolding of `nonSecularG1_3`. -/
theorem nonSecularG1_3_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 P2 : ℝ → ℂ) :
    nonSecularG1_3 kt1 kt2 gt1 ωc nu Y Θ X2 P2 = fun u ↦
      Complex.I * (ωc : ℂ) * (((1 - (kt2 / kt1) * gt1 : ℝ) : ℂ)) *
          (2 * X2 u * Θ u + Y u * Θ u ^ 2) +
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * deriv Θ u *
          (P2 u + (kt2 : ℂ) * Θ u * anisoH2 nu Y Θ u) := by rfl

@[simp, grind =]
theorem nonSecularG1_3_apply (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 P2 : ℝ → ℂ) (u : ℝ) :
    nonSecularG1_3 kt1 kt2 gt1 ωc nu Y Θ X2 P2 u =
      Complex.I * (ωc : ℂ) * (((1 - (kt2 / kt1) * gt1 : ℝ) : ℂ)) *
          (2 * X2 u * Θ u + Y u * Θ u ^ 2) +
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * deriv Θ u *
          (P2 u + (kt2 : ℂ) * Θ u * anisoH2 nu Y Θ u) := by rfl

/-- Non-secular third-harmonic ($e^{3 i \omega_c \tau}$) forcing profile
$g_{3,3}(u)$ for the angular torque equation. -/
noncomputable def nonSecularG3_3 (kt1 kt2 nu Fc : ℝ) (Y Θ P2 : ℝ → ℂ) (u : ℝ) : ℂ :=
  Θ u * (deriv Θ u ^ 2 - (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * P2 u) -
    (((1 - kt2 / kt1 : ℝ) : ℂ)) * P2 u * anisoH2 nu Y Θ u

/-- Unapplied unfolding of `nonSecularG3_3`. -/
theorem nonSecularG3_3_def (kt1 kt2 nu Fc : ℝ) (Y Θ P2 : ℝ → ℂ) :
    nonSecularG3_3 kt1 kt2 nu Fc Y Θ P2 = fun u ↦
      Θ u * (deriv Θ u ^ 2 - (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * P2 u) -
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * P2 u * anisoH2 nu Y Θ u := by rfl

@[simp, grind =]
theorem nonSecularG3_3_apply (kt1 kt2 nu Fc : ℝ) (Y Θ P2 : ℝ → ℂ) (u : ℝ) :
    nonSecularG3_3 kt1 kt2 nu Fc Y Θ P2 u =
      Θ u * (deriv Θ u ^ 2 - (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * P2 u) -
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * P2 u * anisoH2 nu Y Θ u := by rfl

/-- Non-secular third-harmonic forcing vector $\mathcal{G}_3(u)$ multiplying
$A(T)^3 e^{3 i \omega_c \tau}$ in $\Gamma^{-1} f^{(3)}$. -/
noncomputable def nonSecularVector3 (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    (Y Θ X2 P2 : ℝ → ℂ) (a : ℂ) : RodProfile :=
  mkProfile 0
    (fun u ↦ a ^ 3 * nonSecularG1_3 kt1 kt2 gt1 ωc nu Y Θ X2 P2 u)
    (fun u ↦ (gt3 : ℂ)⁻¹ * (a ^ 3 * nonSecularG3_3 kt1 kt2 nu Fc Y Θ P2 u))

/-- Unapplied unfolding of `nonSecularVector3`. -/
theorem nonSecularVector3_def (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    (Y Θ X2 P2 : ℝ → ℂ) (a : ℂ) :
    nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a =
      mkProfile 0
        (fun u ↦ a ^ 3 * nonSecularG1_3 kt1 kt2 gt1 ωc nu Y Θ X2 P2 u)
        (fun u ↦ (gt3 : ℂ)⁻¹ * (a ^ 3 * nonSecularG3_3 kt1 kt2 nu Fc Y Θ P2 u)) := by rfl

@[simp, grind =]
theorem nonSecularVector3_zero (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    (Y Θ X2 P2 : ℝ → ℂ) (a : ℂ) (u : ℝ) :
    nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u 0 = 0 := by
  simp [nonSecularVector3]

@[simp, grind =]
theorem nonSecularVector3_one (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    (Y Θ X2 P2 : ℝ → ℂ) (a : ℂ) (u : ℝ) :
    nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u 1 =
      a ^ 3 * nonSecularG1_3 kt1 kt2 gt1 ωc nu Y Θ X2 P2 u := by
  simp [nonSecularVector3]

@[simp, grind =]
theorem nonSecularVector3_two (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    (Y Θ X2 P2 : ℝ → ℂ) (a : ℂ) (u : ℝ) :
    nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u 2 =
      (gt3 : ℂ)⁻¹ * (a ^ 3 * nonSecularG3_3 kt1 kt2 nu Fc Y Θ P2 u) := by
  simp [nonSecularVector3]

/-- Total $\mathcal{O}(\varepsilon^3)$ forcing vector $\Gamma^{-1} f^{(3)}(u, \tau, T)$:
$\mathcal{G}(T) e^{i\omega_c\tau} + \mathcal{G}_3(T) e^{3i\omega_c\tau} + \mathrm{c.c.}$. -/
noncomputable def cubicTotalForcing (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (τ : ℝ) : RodProfile :=
  fun u i ↦
    let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
    let E3 := Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))
    let z1 := resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u i * E1
    let z3 := nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u i * E3
    (z1 + star z1) + (z3 + star z3)

/-- Unfolding of `cubicTotalForcing`. -/
theorem cubicTotalForcing_def (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (τ : ℝ) :
    cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da τ =
      fun u i ↦
        let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
        let E3 := Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))
        let z1 := resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u i * E1
        let z3 := nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u i * E3
        (z1 + star z1) + (z3 + star z3) := by rfl

/-- Pointwise unfolding of `cubicTotalForcing`. -/
@[simp, grind =]
theorem cubicTotalForcing_apply (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (τ u : ℝ) (i : Fin 3) :
    cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da τ u i =
      let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
      let E3 := Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))
      let z1 := resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u i * E1
      let z3 := nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u i * E3
      (z1 + star z1) + (z3 + star z3) := by rfl

/-- Longitudinal component of `cubicTotalForcing` vanishes identically. -/
theorem cubicTotalForcing_zero (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (τ u : ℝ) :
    cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da τ u 0 = 0 := by
  simp

private theorem deriv_cubicTildeProfile_zero_τ (kt1 χ : ℝ) (θ1 x3 y3 θ3 : TwoScaleField)
    {u τ T : ℝ} (hx3τ : DifferentiableAt ℝ (x3 u · T) τ) :
    deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u 0) τ =
      ((deriv (fun s ↦ x3 u s T) τ : ℝ) : ℂ) := by
  simp only [cubicTildeProfile_zero]; exact deriv_ofReal_comp_eq hx3τ

private theorem deriv_cubicTildeProfile_one_τ (kt1 χ : ℝ) {θ1 y3 : TwoScaleField}
    (x3 θ3 : TwoScaleField) {u τ T : ℝ} (hy3τ : DifferentiableAt ℝ (y3 u · T) τ)
    (hθ1τ : DifferentiableAt ℝ (θ1 1 · T) τ) :
    deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u 1) τ =
      ((deriv (fun s ↦ y3 u s T) τ +
        (χ / kt1) * deriv (fun s ↦ θ1 1 s T) τ * u : ℝ) : ℂ) := by
  simp only [cubicTildeProfile_one]
  rw [deriv_ofReal_comp_eq (differentiableAt_cubicTildeY3_τ kt1 χ hy3τ hθ1τ),
    deriv_cubicTildeY3_τ kt1 χ hy3τ hθ1τ]

private theorem deriv_cubicTildeProfile_two_τ (kt1 χ : ℝ) {θ1 θ3 : TwoScaleField}
    (x3 y3 : TwoScaleField) {u τ T : ℝ} (hθ1τ : DifferentiableAt ℝ (θ1 u · T) τ)
    (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ) :
    deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u 2) τ =
      ((deriv (fun s ↦ θ3 u s T) τ -
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 u s T) τ : ℝ) : ℂ) := by
  simp only [cubicTildeProfile_two]
  rw [deriv_ofReal_comp_eq (differentiableAt_cubicTildeTheta3_τ hθ1τ hθ3τ),
    deriv_cubicTildeTheta3_τ hθ1τ hθ3τ]

private theorem cubic_jet3_bal1_exact (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ) (hgt1 : gt1 ≠ 0)
    {x1 y2 θ2 : TwoScaleField} (hx1 : x1 = 0) (hy2 : y2 = 0) (hθ2 : θ2 = 0)
    (x2 x3 y1 y3 θ1 θ3 : TwoScaleField) (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (u τ T : ℝ)
    (hx2u : ContDiff ℝ 2 (x2 · τ T)) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy1u : ContDiff ℝ 2 (y1 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ1u : ContDiff ℝ 2 (θ1 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx2τ : DifferentiableAt ℝ (x2 u · T) τ) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx2T : DifferentiableAt ℝ (x2 u τ ·) T) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy1τ : DifferentiableAt ℝ (y1 u · T) τ) (hy3τ : DifferentiableAt ℝ (y3 u · T) τ)
    (hy1T : DifferentiableAt ℝ (y1 u τ ·) T) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    ((gt1 : ℂ)⁻¹ * (jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) : ℂ)) =
      deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u 0) τ -
        linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u 0 -
        cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da τ u 0 := by
  rw [jet3_twoScaleBalance1_cubic kt1 kt2 gt1 nu hx1 hy2 hθ2 x2 x3 y1 y3 θ1 θ3 u τ T
    hx2u hx3u hy1u hy3u hθ1u hθ3u hx2τ hx3τ hx2T hx3T hy1τ hy3τ hy1T hy3T, linearOpL_zero,
    deriv_cubicTildeProfile_zero_τ kt1 χ θ1 x3 y3 θ3 hx3τ,
    show iteratedDeriv 2 (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T s 0) u =
        ((iteratedDeriv 2 (fun s ↦ x3 s τ T) u : ℝ) : ℂ) from by
      simp only [cubicTildeProfile_zero]; exact iteratedDeriv_two_ofReal_comp_eq hx3u u,
    cubicTotalForcing_zero]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hgt1]; ring

private theorem cubic_jet3_bal2_exact {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ} (hkt1 : kt1 ≠ 0)
    (hgt3 : gt3 ≠ 0) (hFc : kt1 * (nu - 1) = -Fc) {Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0) (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (χ : ℝ) (x3 y3 θ3 : TwoScaleField) (u τ T : ℝ) (hA : DifferentiableAt ℝ A T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx3u : ContDiff ℝ 2 (x3 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T)) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx3T : DifferentiableAt ℝ (x3 u τ ·) T) (hy3τ : DifferentiableAt ℝ (y3 u · T) τ)
    (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) :
    let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
    let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
    let P0 := quadStressP0 kt1 nu Y Θ X0; let P2 := quadStressP2 kt1 nu Y Θ X2
    (jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) : ℂ) =
      deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u 1) τ -
        linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u 1 -
        cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T) τ u 1 := by
  dsimp only
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, _, _, hm_ode⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, hX0_ode⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, hX2_ode⟩
  have hθ1u := contDiff_ansatzTheta1_u A ωc hΘ τ T
  have hd1u : iteratedDeriv 2 (fun s ↦ cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ)
      x3 y3 θ3 τ T s 1) u = ((iteratedDeriv 2 (fun s ↦ y3 s τ T) u : ℝ) : ℂ) := by
    have hy : ContDiff ℝ 2 (fun s ↦ cubicTildeY3 kt1 χ (ansatzTheta1 A ωc Θ) y3 s τ T) := by
      simp_rw [cubicTildeY3_apply]; exact hy3u.add (contDiff_const.mul contDiff_id)
    simp only [cubicTildeProfile_one]
    rw [iteratedDeriv_two_ofReal_comp_eq hy u, iteratedDeriv_two_cubicTildeY3_u kt1 χ _ hy3u u]
  have hd2u : deriv (fun s ↦ cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ)
      x3 y3 θ3 τ T s 2) u = ((deriv (fun s ↦ θ3 s τ T) u - (1 / 2) * ansatzTheta1 A ωc Θ u τ T ^ 2
        * deriv (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u : ℝ) : ℂ) := by
    simp only [cubicTildeProfile_two]
    rw [deriv_ofReal_comp_eq (differentiableAt_cubicTildeTheta3_u
        (hθ1u.differentiable (by decide) u) (hθ3u.differentiable (by decide) u)),
      deriv_cubicTildeTheta3_u (hθ1u.differentiable (by decide) u)
        (hθ3u.differentiable (by decide) u)]
  rw [jet3_twoScaleBalance2_cubic_expanded hFc ansatzX1_eq_zero ansatzY2_eq_zero
    ansatzTheta2_eq_zero (quadDispX2 kt1 ωc χ A X0 X2) x3 (ansatzY1 A ωc Y) y3
    (ansatzTheta1 A ωc Θ) θ3 u τ T (contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T) hx3u
    (contDiff_ansatzY1_u A ωc hY τ T) hy3u hθ1u hθ3u
    (differentiableAt_quadDispX2_τ kt1 ωc χ A X0 X2 u τ T) hx3τ
    (differentiableAt_quadDispX2_T kt1 ωc χ hA X0 X2 u τ) hx3T
    (differentiableAt_ansatzY1_τ A ωc Y u τ T) hy3τ
    (differentiableAt_ansatzY1_T hA ωc Y u τ) hy3T, linearOpL_one,
    deriv_cubicTildeProfile_one_τ kt1 χ x3 θ3 hy3τ (differentiableAt_ansatzTheta1_τ A ωc Θ 1 τ T),
    hd1u, hd2u]
  have hFc_eq : (Fc : ℂ) = (kt1 : ℂ) * (1 - (nu : ℂ)) := by
    have : Fc = kt1 * (1 - nu) := by linarith
    rw [this]; push_cast; ring
  have hmu_eq : (anisoMu kt2 nu Fc : ℂ) = (kt2 : ℂ) * (nu : ℂ) + (kt1 : ℂ) * (1 - (nu : ℂ)) := by
    rw [anisoMu_def]; push_cast; rw [hFc_eq]
  have hstarI : star Complex.I = -Complex.I := Complex.conj_I
  have hm1 := sub_eq_zero.mpr (hm_ode u hu).1; rw [hmu_eq] at hm1
  have hx2 := sub_eq_zero.mpr (hX2_ode u hu); rw [quadForcingR2_apply] at hx2; push_cast at hx2
  have hx0 := sub_eq_zero.mpr (hX0_ode u hu); rw [quadForcingR0_apply] at hx0; push_cast at hx0
  have hm1_s := congrArg star hm1; have hx2_s := congrArg star hx2; have hx0_s := congrArg star hx0
  simp only [star_zero, star_sub, star_add, star_mul, star_one, star_ofNat, star_star,
    star_ofReal, hstarI] at hm1_s hx2_s hx0 hx0_s
  rw [cubicTotalForcing_apply, resonantVectorG_one, nonSecularVector3_one,
    anisoG1_apply, anisoG2_apply, nonSecularG1_3_apply, anisoH2_apply, cubicQuadStrainH1_apply,
    re_mul_two (deriv Θ u) _, quadStressP0_apply, quadStressP2_apply]
  push_cast
  rw [ofReal_ansatzTheta1, ofReal_deriv_ansatzTheta1_u A ωc (hΘ.differentiable (by decide) u) τ T,
    ofReal_deriv_ansatzY1_u A ωc (hY.differentiable (by decide) u) τ T, ofReal_deriv_ansatzY1_τ,
    ofReal_deriv_ansatzY1_T hA ωc Y u τ, ofReal_deriv_ansatzTheta1_τ A ωc Θ 1 τ T,
    ofReal_iteratedDeriv_two_ansatzY1_u A ωc hY u τ T,
    ofReal_deriv_quadDispX2_u kt1 ωc χ A (hX0_cd.differentiable (by decide) u)
      (hX2_cd.differentiable (by decide) u) τ T,
    ofReal_iteratedDeriv_two_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd u τ T,
    ofReal_deriv_quadDispX2_τ, hmu_eq, hFc_eq, ← mul_star_self_eq_norm_sq (A T),
    ← star_mul_self_eq_norm_sq (Θ u), exp_two_I, exp_three_I]
  simp only [star_add, star_sub, star_mul, star_pow, star_div₀, star_ofNat, star_one,
    star_star, star_ofReal, hstarI, star_exp_I_eq_inv]
  push_cast
  set E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
  have hE1_ne : E1 ≠ 0 := Complex.exp_ne_zero _
  field_simp [Complex.ofReal_ne_zero.mpr hkt1, hE1_ne]
  let tc : ℂ := E1 ^ 2 * A T * Θ u + star (Θ u) * star (A T)
  linear_combination -(kt1 : ℂ) * tc ^ 2 * A T * E1 ^ 2 * hm1 -
    (kt1 : ℂ) * tc ^ 2 * star (A T) * hm1_s + 2 * (kt2 : ℂ) * tc * A T ^ 2 * E1 ^ 4 * hx2 +
    2 * (kt2 : ℂ) * tc * star (A T) ^ 2 * hx2_s +
    2 * (kt2 : ℂ) * tc * A T * star (A T) * E1 ^ 2 * (hx0 + hx0_s)

private theorem cubic_jet3_bal3_exact {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ} (hkt1 : kt1 ≠ 0)
    (hgt3 : gt3 ≠ 0) (hFc : kt1 * (nu - 1) = -Fc) {Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0) (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (χ : ℝ) (x3 y3 θ3 : TwoScaleField) (u τ T : ℝ) (hA : DifferentiableAt ℝ A T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx3u : ContDiff ℝ 2 (x3 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T)) (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ3T : DifferentiableAt ℝ (θ3 u τ ·) T) :
    let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
    let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
    let P0 := quadStressP0 kt1 nu Y Θ X0; let P2 := quadStressP2 kt1 nu Y Θ X2
    ((gt3 : ℂ)⁻¹ * (jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) : ℂ)) =
      deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u 2) τ -
        linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u 2 -
        cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T) τ u 2 := by
  dsimp only
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, _, _, hm_ode⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  have hθ1u := contDiff_ansatzTheta1_u A ωc hΘ τ T
  have hθ1τ := differentiableAt_ansatzTheta1_τ A ωc Θ u τ T
  have hd2u : iteratedDeriv 2 (fun s ↦ cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ)
      x3 y3 θ3 τ T s 2) u = ((iteratedDeriv 2 (fun s ↦ θ3 s τ T) u -
        ansatzTheta1 A ωc Θ u τ T * deriv (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u ^ 2 -
        (1 / 2) * ansatzTheta1 A ωc Θ u τ T ^ 2 *
          iteratedDeriv 2 (fun s ↦ ansatzTheta1 A ωc Θ s τ T) u : ℝ) : ℂ) := by
    have hθ : ContDiff ℝ 2 (fun s ↦ cubicTildeTheta3 (ansatzTheta1 A ωc Θ) θ3 s τ T) := by
      simp_rw [cubicTildeTheta3_apply]; exact hθ3u.sub (contDiff_const.mul (hθ1u.pow 3))
    simp only [cubicTildeProfile_two]
    rw [iteratedDeriv_two_ofReal_comp_eq hθ u, iteratedDeriv_two_cubicTildeTheta3_u hθ1u hθ3u u]
  have hd1u : deriv (fun s ↦ cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ)
      x3 y3 θ3 τ T s 1) u =
      ((deriv (fun s ↦ y3 s τ T) u + (χ / kt1) * ansatzTheta1 A ωc Θ 1 τ T : ℝ) : ℂ) := by
    simp only [cubicTildeProfile_one]
    rw [deriv_ofReal_comp_eq (differentiableAt_cubicTildeY3_u kt1 χ _
        (hy3u.differentiable (by decide) u)),
      deriv_cubicTildeY3_u kt1 χ _ (hy3u.differentiable (by decide) u)]
  rw [jet3_twoScaleBalance3_cubic hFc ansatzX1_eq_zero ansatzY2_eq_zero ansatzTheta2_eq_zero
    (quadDispX2 kt1 ωc χ A X0 X2) x3 (ansatzY1 A ωc Y) y3 (ansatzTheta1 A ωc Θ) θ3 u τ T
    ((contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T).differentiable (by decide) u)
    (hx3u.differentiable (by decide) u)
    ((contDiff_ansatzY1_u A ωc hY τ T).differentiable (by decide) u)
    (hy3u.differentiable (by decide) u) hθ1u hθ3u hθ1τ hθ3τ
    (differentiableAt_ansatzTheta1_T hA ωc Θ u τ) hθ3T,
    linearOpL_two, deriv_cubicTildeProfile_two_τ kt1 χ x3 y3 hθ1τ hθ3τ, hd2u, hd1u,
    cubicTildeProfile_two, cubicTildeTheta3_apply]
  have hre_p0 (a b c : ℂ) : 2 * a * (b - c * ((quadStressP0 kt1 nu Y Θ X0 u).re : ℂ)) =
      2 * a * b - c * a * (quadStressP0 kt1 nu Y Θ X0 u + star (quadStressP0 kt1 nu Y Θ X0 u)) := by
    rw [mul_sub, show 2 * a * (c * ((quadStressP0 kt1 nu Y Θ X0 u).re : ℂ)) =
      c * a * (2 * ((quadStressP0 kt1 nu Y Θ X0 u).re : ℂ)) by ring, two_mul_ofReal_re]
  have hstarI : star Complex.I = -Complex.I := Complex.conj_I
  have hm2 := sub_eq_zero.mpr (hm_ode u hu).2; have hm2_s := congrArg star hm2
  simp only [star_zero, star_sub, star_add, star_mul, star_ofReal, hstarI] at hm2_s
  rw [cubicTotalForcing_apply, resonantVectorG_two, nonSecularVector3_two,
    anisoG3_apply, anisoG4_apply, nonSecularG3_3_apply, anisoH2_apply,
    cubicQuadStrainH1_apply, cubicStrainH2_apply,
    hre_p0 (Θ u) _ _, re_mul_two (deriv Y u - (nu : ℂ) * Θ u) _,
    quadStressP0_apply, quadStressP2_apply]
  push_cast
  rw [ofReal_ansatzTheta1 A ωc Θ u τ T, ofReal_ansatzTheta1 A ωc Θ 1 τ T,
    ofReal_deriv_ansatzTheta1_u A ωc (hΘ.differentiable (by decide) u) τ T,
    ofReal_deriv_ansatzY1_u A ωc (hY.differentiable (by decide) u) τ T,
    ofReal_deriv_ansatzTheta1_τ A ωc Θ u τ T, ofReal_deriv_ansatzTheta1_T hA ωc Θ u τ,
    ofReal_iteratedDeriv_two_ansatzTheta1_u A ωc hΘ u τ T,
    ofReal_deriv_quadDispX2_u kt1 ωc χ A (hX0_cd.differentiable (by decide) u)
      (hX2_cd.differentiable (by decide) u) τ T]
  push_cast
  rw [← mul_star_self_eq_norm_sq (A T), ← star_mul_self_eq_norm_sq (Θ u),
    ← star_mul_self_eq_norm_sq (deriv Θ u), exp_two_I, exp_three_I]
  simp only [star_add, star_sub, star_mul, star_pow, star_div₀, star_inv₀, star_ofNat, star_one,
    star_star, star_ofReal, hstarI, star_exp_I_eq_inv]
  set E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
  have hE1_ne : E1 ≠ 0 := Complex.exp_ne_zero _
  field_simp [Complex.ofReal_ne_zero.mpr hkt1, Complex.ofReal_ne_zero.mpr hgt3, hE1_ne]
  let tc : ℂ := E1 ^ 2 * A T * Θ u + star (Θ u) * star (A T)
  linear_combination -6 * (kt1 : ℂ) * tc ^ 2 * A T * E1 ^ 2 * hm2 -
    6 * (kt1 : ℂ) * tc ^ 2 * star (A T) * hm2_s

/-- Vector form of the exact $\mathcal{O}(\varepsilon^3)$ forced linear system
(`eq:cubic_transform`, Appendix B.3–B.4):
$\Gamma^{-1} (\mathcal{J}_3(\mathrm{twoScaleBalance}_{1,2,3})) =
(\partial_\tau - \mathcal{L})\tilde{\xi}^{(3)} - (\mathcal{G} e^{i\omega_c\tau} +
\mathcal{G}_3 e^{3i\omega_c\tau} + \mathrm{c.c.})$ identically on $[0, 1]$ for all three
components $i \in \mathrm{Fin}\,3$. -/
theorem cubicForcedSystem_exact {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hFc : kt1 * (nu - 1) = -Fc)
    {Y Θ X0 X2 A : ℝ → ℂ} (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (χ : ℝ) (x3 y3 θ3 : TwoScaleField) (u τ T : ℝ)
    (hA : DifferentiableAt ℝ A T) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx3u : ContDiff ℝ 2 (x3 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T))
    (hx3τ : DifferentiableAt ℝ (x3 u · T) τ) (hx3T : DifferentiableAt ℝ (x3 u τ ·) T)
    (hy3τ : DifferentiableAt ℝ (y3 u · T) τ) (hy3T : DifferentiableAt ℝ (y3 u τ ·) T)
    (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ) (hθ3T : DifferentiableAt ℝ (θ3 u τ ·) T)
    (i : Fin 3) :
    let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
    let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
    let P0 := quadStressP0 kt1 nu Y Θ X0; let P2 := quadStressP2 kt1 nu Y Θ X2
    let b1 : ℝ → ℂ := fun s ↦ (jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
      (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) s τ T) : ℂ)
    let b2 : ℝ → ℂ := fun s ↦ (jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
      (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) s τ T) : ℂ)
    let b3 : ℝ → ℂ := fun s ↦ (jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
      (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) s τ T) : ℂ)
    gammaInvApply gt1 gt3 (mkProfile b1 b2 b3) u i =
      deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u i) τ -
        linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u i -
        cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T) τ u i := by
  dsimp only
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, _, _, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  fin_cases i <;> dsimp
  · rw [gammaInvApply_zero, mkProfile_zero]
    exact cubic_jet3_bal1_exact kt1 kt2 gt1 gt3 ωc nu Fc χ hgt1 ansatzX1_eq_zero ansatzY2_eq_zero
      ansatzTheta2_eq_zero _ x3 _ y3 _ θ3 Y Θ X2 _ _ (A T) (deriv A T) u τ T
      (contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T) hx3u (contDiff_ansatzY1_u A ωc hY τ T)
      hy3u (contDiff_ansatzTheta1_u A ωc hΘ τ T) hθ3u
      (differentiableAt_quadDispX2_τ kt1 ωc χ A X0 X2 u τ T) hx3τ
      (differentiableAt_quadDispX2_T kt1 ωc χ hA X0 X2 u τ) hx3T
      (differentiableAt_ansatzY1_τ A ωc Y u τ T) hy3τ
      (differentiableAt_ansatzY1_T hA ωc Y u τ) hy3T
  · rw [gammaInvApply_one, mkProfile_one]
    exact cubic_jet3_bal2_exact hkt1 hgt3 hFc hm hX0 hX2 χ x3 y3 θ3 u τ T hA hu
      hx3u hy3u hθ3u hx3τ hx3T hy3τ hy3T
  · rw [gammaInvApply_two, mkProfile_two]
    exact cubic_jet3_bal3_exact hkt1 hgt3 hFc hm hX0 hX2 χ x3 y3 θ3 u τ T hA hu
      hx3u hy3u hθ3u hθ3τ hθ3T

/-! ### Section 3: Fast-Period Fourier Orthogonality -/

private theorem star_exp_I_mul_real (c ωc τ : ℝ) :
    star (Complex.exp ((c : ℂ) * Complex.I * (ωc : ℂ) * (τ : ℂ))) =
      Complex.exp (-(c : ℂ) * Complex.I * (ωc : ℂ) * (τ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; ring

private theorem exp_neg_I_mul_period {ωc : ℝ} (hωc : ωc ≠ 0) :
    Complex.exp (-Complex.I * (ωc : ℂ) * ((2 * Real.pi / ωc : ℝ) : ℂ)) = 1 := by
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  rw [show -Complex.I * (ωc : ℂ) * ((2 * Real.pi / ωc : ℝ) : ℂ) =
      ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hωc_c],
    Complex.exp_int_mul_two_pi_mul_I]

/-- Fast-period harmonic orthogonality on $[0, 2\pi/\omega_c]$ for nonzero frequency
$\omega_c \neq 0$ and integer harmonic $n \in \mathbb{Z}$. -/
theorem intervalIntegral_exp_int_mul_I_mul_ofReal {ωc : ℝ} (hωc : ωc ≠ 0) (n : ℤ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi / ωc),
        Complex.exp ((n : ℤ) * Complex.I * (ωc : ℂ) * (τ : ℂ)) =
      if n = 0 then ((2 * Real.pi / ωc : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    let k : ℂ := (n : ℤ) * Complex.I * (ωc : ℂ)
    have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hωc)
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ωc),
        HasDerivAt (fun s : ℝ ↦ Complex.exp (k * (s : ℂ)) / k)
          (Complex.exp ((n : ℤ) * Complex.I * (ωc : ℂ) * (τ : ℂ))) τ := fun τ _ ↦
      (((hasDerivAt_id τ).ofReal_comp.const_mul k).cexp.div_const k).congr_deriv (by
        simp only [k, id_eq, Complex.ofReal_one, mul_one]; exact mul_div_cancel_right₀ _ hk)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).continuousOn.intervalIntegrable)]
    rw [show k * ((2 * Real.pi / ωc : ℝ) : ℂ) = (n : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [k]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hωc],
      Complex.exp_int_mul_two_pi_mul_I]; simp

private theorem intervalIntegral_exp_neg_I_mul_harmonic_sum {ωc : ℝ} (hωc : ωc ≠ 0)
    (c1 cm1 c3 cm3 : ℂ) :
    ((ωc / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..(2 * Real.pi / ωc),
        Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) *
          ((c1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
              cm1 * star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) +
            (c3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
              cm3 * star (Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))))) =
      c1 := by
  let f : ℤ → ℝ → ℂ := fun n τ ↦ Complex.exp ((n : ℤ) * Complex.I * (ωc : ℂ) * (τ : ℂ))
  have hf (n : ℤ) : IntervalIntegrable (f n) MeasureTheory.volume 0 (2 * Real.pi / ωc) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).continuousOn.intervalIntegrable
  have hpt : (fun τ : ℝ ↦ Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) *
        ((c1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
            cm1 * star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) +
          (c3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
            cm3 * star (Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)))))) =
      fun τ ↦ c1 * f 0 τ + cm1 * f (-2) τ + c3 * f 2 τ + cm3 * f (-4) τ := by
    ext τ
    have hs1 := star_exp_I_mul_real 1 ωc τ; have hs3 := star_exp_I_mul_real 3 ωc τ
    simp only [Complex.ofReal_one, one_mul, neg_mul, Complex.ofReal_ofNat] at hs1 hs3
    have he (c a b : ℂ) {n : ℤ} (hab : a + b = (n : ℤ) * Complex.I * (ωc : ℂ) * (τ : ℂ)) :
        Complex.exp a * (c * Complex.exp b) = c * f n τ := by
      rw [mul_left_comm, ← Complex.exp_add, hab]
    rw [hs1, hs3, mul_add, mul_add, mul_add,
      he c1 _ _ (n := 0) (by push_cast; ring), he cm1 _ _ (n := -2) (by push_cast; ring),
      he c3 _ _ (n := 2) (by push_cast; ring), he cm3 _ _ (n := -4) (by push_cast; ring)]
    ring
  rw [hpt, intervalIntegral.integral_add
      (((hf 0).const_mul c1).add ((hf (-2)).const_mul cm1) |>.add ((hf 2).const_mul c3))
      ((hf (-4)).const_mul cm3),
    intervalIntegral.integral_add ((hf 0).const_mul c1 |>.add ((hf (-2)).const_mul cm1))
      ((hf 2).const_mul c3),
    intervalIntegral.integral_add ((hf 0).const_mul c1) ((hf (-2)).const_mul cm1)]
  simp only [intervalIntegral.integral_const_mul, f,
    intervalIntegral_exp_int_mul_I_mul_ofReal hωc, ↓reduceIte, Int.reduceNeg, Int.neg_eq_zero,
    OfNat.ofNat_ne_zero]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hωc, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-- First-harmonic fast-period Fourier projection of `cubicTotalForcing` over $[0, 2\pi/\omega_c]$
recovers `resonantVectorG` identically. -/
theorem integral_exp_neg_I_mul_cubicTotalForcing {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ}
    (hωc : ωc ≠ 0) (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (u : ℝ) (i : Fin 3) :
    ((ωc / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..(2 * Real.pi / ωc),
        Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) *
          cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da τ u i =
      resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u i := by
  rw [show (fun τ : ℝ ↦ Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) *
        cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da τ u i) =
      fun τ : ℝ ↦ Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) *
        ((resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u i *
            Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          star (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u i) *
            star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) +
          (nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u i *
            Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          star (nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 a u i) *
            star (Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))))) from
      funext fun τ ↦ by rw [cubicTotalForcing_apply]; simp only [star_mul]; ring]
  exact intervalIntegral_exp_neg_I_mul_harmonic_sum hωc _ _ _ _

/-! ### Section 4: Fast-Period Orthogonality and Fredholm Solvability <=> Stuart-Landau -/

private theorem continuous_deriv_of_contDiff2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv f) := by
  simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)

private theorem continuous_linearOpL_of_contDiff (kt1 kt2 gt1 gt3 nu Fc : ℝ) {Φ : RodProfile}
    (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i)) :
    ∀ i, Continuous (fun u ↦ linearOpL kt1 kt2 gt1 gt3 nu Fc Φ u i) := fun i ↦ by
  have h0_2 := (hΦ 0).continuous_iteratedDeriv 2 le_rfl
  have h1_2 := (hΦ 1).continuous_iteratedDeriv 2 le_rfl
  have h2_2 := (hΦ 2).continuous_iteratedDeriv 2 le_rfl
  have h1_1 := continuous_deriv_of_contDiff2 (hΦ 1)
  have h2_1 := continuous_deriv_of_contDiff2 (hΦ 2)
  fin_cases i <;> dsimp <;> first
    | (simp_rw [linearOpL_zero]; fun_prop)
    | (simp_rw [linearOpL_one]; fun_prop)
    | (simp_rw [linearOpL_two]; fun_prop)

private theorem intervalIntegrable_gammaInnerIntegrand_of_continuousOn (gt1 gt3 : ℝ)
    {Ψ Φ : RodProfile} (hΨ : ∀ i, Continuous (fun u ↦ Ψ u i))
    (hΦ : ∀ i, ContinuousOn (fun u ↦ Φ u i) (Set.Icc 0 1)) :
    IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ Φ) MeasureTheory.volume 0 1 := by
  have hc : ContinuousOn (gammaInnerIntegrand gt1 gt3 Ψ Φ) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one,
      show gammaInnerIntegrand gt1 gt3 Ψ Φ = fun u ↦ star (Ψ u 0) * (gt1 : ℂ) * Φ u 0 +
          star (Ψ u 1) * Φ u 1 + star (Ψ u 2) * (gt3 : ℂ) * Φ u 2 from
        funext fun u ↦ gammaInnerIntegrand_def gt1 gt3 Ψ Φ u]
    exact ((((hΨ 0).continuousOn.star.mul (continuousOn_const (c := (gt1 : ℂ)))).mul (hΦ 0)).add
      ((hΨ 1).continuousOn.star.mul (hΦ 1))).add
      (((hΨ 2).continuousOn.star.mul (continuousOn_const (c := (gt3 : ℂ)))).mul (hΦ 2))
  exact hc.intervalIntegrable

private theorem continuous_resonantVectorG_comp (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    {Y Θ X0 X2 : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 2 Θ)
    (hX0 : ContDiff ℝ 2 X0) (hX2 : ContDiff ℝ 2 X2) (a da : ℂ) (i : Fin 3) :
    Continuous (fun u ↦ resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2
      (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2) a da u i) := by
  have := hY.continuous; have := hΘ.continuous; have := hX0.continuous; have := hX2.continuous
  have := continuous_deriv_of_contDiff2 hY; have := continuous_deriv_of_contDiff2 hΘ
  have := continuous_deriv_of_contDiff2 hX0; have := continuous_deriv_of_contDiff2 hX2
  fin_cases i <;> dsimp
  · simp_rw [resonantVectorG_zero]; exact continuous_const
  · simp_rw [resonantVectorG_one, anisoG1_def, anisoG2_def, anisoH2_def, quadStressP0_def,
      quadStressP2_def]; fun_prop
  · simp_rw [resonantVectorG_two, anisoG3_def, anisoG4_def, anisoH2_def, quadStressP0_def,
      quadStressP2_def]; fun_prop

private theorem continuous_nonSecularVector3_comp (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    {Y Θ X2 : ℝ → ℂ} (hY : ContDiff ℝ 2 Y) (hΘ : ContDiff ℝ 2 Θ)
    (hX2 : ContDiff ℝ 2 X2) (a : ℂ) (i : Fin 3) :
    Continuous (fun u ↦ nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2
      (quadStressP2 kt1 nu Y Θ X2) a u i) := by
  have := hY.continuous; have := hΘ.continuous; have := hX2.continuous
  have := continuous_deriv_of_contDiff2 hY; have := continuous_deriv_of_contDiff2 hΘ
  have := continuous_deriv_of_contDiff2 hX2
  fin_cases i <;> dsimp
  · simp_rw [nonSecularVector3_zero]; exact continuous_const
  · simp_rw [nonSecularVector3_one, nonSecularG1_3_def, anisoH2_def, quadStressP2_def]; fun_prop
  · simp_rw [nonSecularVector3_two, nonSecularG3_3_def, anisoH2_def, quadStressP2_def]; fun_prop

private theorem deriv_quadDispX2_tip_of_isQuadModes {kt1 kt2 gt1 ωc nu : ℝ} (hkt1 : kt1 ≠ 0)
    {Y Θ X0 X2 : ℝ → ℂ} (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2) (χ : ℝ) (A : ℝ → ℂ) (τ T : ℝ) :
    deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) 1 =
      -(1 / 2) * nu * ansatzTheta1 A ωc Θ 1 τ T ^ 2 - χ / kt1 := by
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, hdX0, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, hdX2, _⟩
  apply Complex.ofReal_injective
  rw [ofReal_deriv_quadDispX2_u kt1 ωc χ A (hX0_cd.differentiable (by decide) 1)
    (hX2_cd.differentiable (by decide) 1) τ T, hdX0, hdX2]
  push_cast
  rw [ofReal_ansatzTheta1, ← exp_I_mul_self ωc τ, ← mul_star_self_eq_norm_sq (A T),
    ← mul_star_self_eq_norm_sq (Θ 1)]
  simp only [star_add, star_sub, star_mul, star_pow, star_div₀, star_ofNat, star_one, star_neg,
    star_ofReal, star_star]
  field_simp [Complex.ofReal_ne_zero.mpr hkt1]
  linear_combination 2 * (nu : ℂ) * (kt1 : ℂ) * A T * star (A T) * Θ 1 * star (Θ 1) *
    exp_I_mul_star_self ωc τ

/-- **Fast-Period Fredholm Solvability Theorem**:
for any $\frac{2\pi}{\omega_c}$-periodic $C^2$ family $\tilde{\Phi}(\tau)$ satisfying
`SatisfiesPrimalBC nu` and the forced linear PDE
$\partial_\tau \tilde{\Phi} - \mathcal{L}\tilde{\Phi} =
(\mathcal{G} e^{i\omega_c\tau} + \mathrm{c.c.}) + (\mathcal{G}_3 e^{3i\omega_c\tau} +
\mathrm{c.c.})$ on $[0, 1] \times \mathbb{R}$, any critical adjoint eigenmode $\Psi$ satisfies
the Fredholm orthogonality condition $(\Psi, \mathcal{G})_\Gamma = 0$. -/
theorem fredholm_solvability_of_periodic_cubic {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0) {ΨY ΨΘ : ℝ → ℂ}
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (Φtilde dΦtilde : ℝ → RodProfile) (G G3 : RodProfile)
    (hper : ∀ τ, Φtilde (τ + 2 * Real.pi / ωc) = Φtilde τ)
    (hΦ_cd : ∀ τ i, ContDiff ℝ 2 (fun u ↦ Φtilde τ u i))
    (hbc : ∀ τ, SatisfiesPrimalBC nu (Φtilde τ))
    (hΦ_cont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ Φtilde p.2 p.1 i))
    (hdΦ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ i, HasDerivAt (fun s ↦ Φtilde s u i) (dΦtilde τ u i) τ)
    (hdΦ_cont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ dΦtilde p.2 p.1 i))
    (hG_cont : ∀ i, ContinuousOn (fun u ↦ G u i) (Set.Icc 0 1))
    (hG3_cont : ∀ i, ContinuousOn (fun u ↦ G3 u i) (Set.Icc 0 1))
    (heq : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ i,
      dΦtilde τ u i - linearOpL kt1 kt2 gt1 gt3 nu Fc (Φtilde τ) u i =
        (G u i * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          star (G u i * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) +
        (G3 u i * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
          star (G3 u i * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))))) :
    gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ) G = 0 := by
  let Ψ : RodProfile := mkProfile 0 ΨY ΨΘ
  rcases (isAdjointEigenmode_iff hgt3 ΨY ΨΘ).mp hadj with ⟨hΨY, hΨΘ, _, _, _, _, _⟩
  have hΨ_cont (i : Fin 3) : Continuous (fun u ↦ Ψ u i) := by
    fin_cases i <;> dsimp [Ψ] <;> first
      | (simp_rw [mkProfile_zero]; exact continuous_const)
      | (simp_rw [mkProfile_one]; exact hΨY.continuous)
      | (simp_rw [mkProfile_two]; exact hΨΘ.continuous)
  let P : ℝ := 2 * Real.pi / ωc
  let R : ℝ → RodProfile := fun τ u i ↦
    dΦtilde τ u i - linearOpL kt1 kt2 gt1 gt3 nu Fc (Φtilde τ) u i
  let S : ℝ → RodProfile := fun τ u i ↦ dΦtilde τ u i - Complex.I * (ωc : ℂ) * Φtilde τ u i
  have hS_cont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ S p.1 p.2 i) := fun i ↦
    ((hdΦ_cont i).comp continuous_swap).sub
      (continuous_const.mul ((hΦ_cont i).comp continuous_swap))
  have hi (Q : RodProfile) (hQ : ∀ i, ContinuousOn (fun u ↦ Q u i) (Set.Icc 0 1)) :=
    intervalIntegrable_gammaInnerIntegrand_of_continuousOn gt1 gt3 hΨ_cont hQ
  have hRS (τ : ℝ) : gammaInner gt1 gt3 Ψ (R τ) = gammaInner gt1 gt3 Ψ (S τ) := by
    let T_op : RodProfile := fun u i ↦
      Complex.I * (ωc : ℂ) * Φtilde τ u i - linearOpL kt1 kt2 gt1 gt3 nu Fc (Φtilde τ) u i
    have hadd : R τ = S τ + T_op := by ext u i; simp only [R, S, T_op, Pi.add_apply]; ring
    rw [hadd, gammaInner_add_right gt1 gt3 Ψ (S τ) T_op
        (hi _ fun i ↦ ((hS_cont i).comp (continuous_const.prodMk continuous_id)).continuousOn)
        (hi _ fun i ↦ ((continuous_const.mul (hΦ_cd τ i).continuous).sub
          (continuous_linearOpL_of_contDiff kt1 kt2 gt1 gt3 nu Fc (hΦ_cd τ) i)).continuousOn),
      fredholm_orthogonality_core hgt1 hgt3 hadj (hΦ_cd τ) (hbc τ), add_zero]
  let Gs : RodProfile := fun u i ↦ star (G u i)
  let G3s : RodProfile := fun u i ↦ star (G3 u i)
  have hiG := hi G hG_cont; have hiGs := hi Gs fun i ↦ (hG_cont i).star
  have hiG3 := hi G3 hG3_cont; have hiG3s := hi G3s fun i ↦ (hG3_cont i).star
  let F : ℝ → ℝ → ℂ := fun τ u ↦
    Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) * gammaInnerIntegrand gt1 gt3 Ψ (S τ) u
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (ωc : ℂ) * (p.1 : ℂ)) *
      gammaInnerIntegrand gt1 gt3 Ψ (S p.1) p.2)
    have (i : Fin 3) : Continuous (fun p : ℝ × ℝ ↦ Ψ p.2 i) := (hΨ_cont i).comp continuous_snd
    simp_rw [gammaInnerIntegrand_def]; fun_prop
  have hF_int : MeasureTheory.IntegrableOn (Function.uncurry F)
      (Set.uIoc 0 P ×ˢ Set.uIoc 0 1) MeasureTheory.volume :=
    (hF_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [← intervalIntegral_exp_neg_I_mul_harmonic_sum hωc (gammaInner gt1 gt3 Ψ G)
      (gammaInner gt1 gt3 Ψ Gs) (gammaInner gt1 gt3 Ψ G3) (gammaInner gt1 gt3 Ψ G3s),
    show (∫ τ in (0 : ℝ)..P, Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) * _) =
        ∫ τ in (0 : ℝ)..P, ∫ u in (0 : ℝ)..1, F τ u from
      intervalIntegral.integral_congr fun τ _ ↦ by
        let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
        let E3 := Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))
        have hcongr : Set.EqOn (gammaInnerIntegrand gt1 gt3 Ψ (R τ))
            (fun u ↦ E1 * gammaInnerIntegrand gt1 gt3 Ψ G u +
              star E1 * gammaInnerIntegrand gt1 gt3 Ψ Gs u +
              (E3 * gammaInnerIntegrand gt1 gt3 Ψ G3 u +
                star E3 * gammaInnerIntegrand gt1 gt3 Ψ G3s u)) (Set.uIcc 0 1) := fun u hu ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hu
          simp only [gammaInnerIntegrand_def, R, Gs, G3s, heq u hu τ 0, heq u hu τ 1,
            heq u hu τ 2, star_mul]; ring
        have hR : gammaInner gt1 gt3 Ψ (R τ) = gammaInner gt1 gt3 Ψ G * E1 +
            gammaInner gt1 gt3 Ψ Gs * star E1 +
            (gammaInner gt1 gt3 Ψ G3 * E3 + gammaInner gt1 gt3 Ψ G3s * star E3) := by
          rw [gammaInner_def, intervalIntegral.integral_congr hcongr,
            intervalIntegral.integral_add ((hiG.const_mul E1).add (hiGs.const_mul (star E1)))
              ((hiG3.const_mul E3).add (hiG3s.const_mul (star E3))),
            intervalIntegral.integral_add (hiG.const_mul E1) (hiGs.const_mul (star E1)),
            intervalIntegral.integral_add (hiG3.const_mul E3) (hiG3s.const_mul (star E3))]
          simp only [intervalIntegral.integral_const_mul, gammaInner_def]; ring
        rw [← hR, hRS τ, gammaInner_def, ← intervalIntegral.integral_const_mul],
    MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int,
    intervalIntegral.integral_congr fun u hu ↦ ?_, intervalIntegral.integral_zero, mul_zero]
  rw [Set.uIcc_of_le zero_le_one] at hu
  let w (i : Fin 3) (τ : ℝ) := Complex.exp (-Complex.I * (ωc : ℂ) * (τ : ℂ)) * S τ u i
  have hwi (i : Fin 3) : IntervalIntegrable (w i) MeasureTheory.volume 0 P :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((hS_cont i).comp (continuous_id.prodMk continuous_const))).continuousOn.intervalIntegrable
  have hcomp (i : Fin 3) : ∫ τ in (0 : ℝ)..P, w i τ = 0 := by
    have hg : ∀ τ ∈ Set.uIcc (0 : ℝ) P, HasDerivAt
        (fun s : ℝ ↦ Complex.exp (-Complex.I * (ωc : ℂ) * (s : ℂ)) * Φtilde s u i) (w i τ) τ :=
      fun τ _ ↦ (((hasDerivAt_id τ).ofReal_comp.const_mul (-Complex.I * (ωc : ℂ))).cexp.mul
        (hdΦ u hu τ i)).congr_deriv (by simp only [w, S, id_eq, Complex.ofReal_one]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hwi i),
      show Φtilde P u i = Φtilde 0 u i by simpa [P] using congrFun (congrFun (hper 0) u) i]
    dsimp only [P]; rw [exp_neg_I_mul_period hωc]; simp
  rw [show (fun τ ↦ F τ u) = fun τ ↦ (star (Ψ u 0) * (gt1 : ℂ)) * w 0 τ +
        star (Ψ u 1) * w 1 τ + (star (Ψ u 2) * (gt3 : ℂ)) * w 2 τ from
      funext fun τ ↦ by simp only [F, w, gammaInnerIntegrand_def]; ring,
    intervalIntegral.integral_add (((hwi 0).const_mul _).add ((hwi 1).const_mul _))
      ((hwi 2).const_mul _),
    intervalIntegral.integral_add ((hwi 0).const_mul _) ((hwi 1).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, hcomp, mul_zero, add_zero]

/-- Exact unconditional equivalence at slow time $T$ between the Fredholm orthogonality
condition $(\Psi, \mathcal{G})_\Gamma = 0$ and `HasDerivAt A (stuartLandauRHS α β χ (A T)) T`
whenever $\mathcal{N} \neq 0$ and $A$ is differentiable at $T$. -/
theorem fredholm_cubic_iff_hasDerivAt_stuartLandau {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ}
    (hgt3 : gt3 ≠ 0) {ΨY ΨΘ Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0) {T : ℝ} (hA : DifferentiableAt ℝ A T) :
    let P0 := quadStressP0 kt1 nu Y Θ X0; let P2 := quadStressP2 kt1 nu Y Θ X2
    let α := landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
    let β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
    gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T)) = 0 ↔
      HasDerivAt A (stuartLandauRHS α β χ (A T)) T := by
  dsimp only
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, _, _, _⟩
  rcases (isAdjointEigenmode_iff hgt3 ΨY ΨΘ).mp hadj with ⟨hΨY, hΨΘ, _, _, _, _, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  have := hΨY.continuous; have := hΨΘ.continuous
  have := hY.continuous; have := hΘ.continuous; have := hX2_cd.continuous
  have := continuous_deriv_of_contDiff2 hY; have := continuous_deriv_of_contDiff2 hΘ
  have := continuous_deriv_of_contDiff2 hX0_cd; have := continuous_deriv_of_contDiff2 hX2_cd
  rw [fredholm_resonantVectorG_iff_stuartLandauRHS hgt3 hN_ne
    (by simp_rw [anisoG1_def, anisoG3_def, anisoH2_def, quadStressP0_def, quadStressP2_def]
        exact (by fun_prop : Continuous _).continuousOn.intervalIntegrable)
    (by simp_rw [anisoG2_def, anisoG4_def, anisoH2_def]
        exact (by fun_prop : Continuous _).continuousOn.intervalIntegrable)
    (by exact (by fun_prop : Continuous _).continuousOn.intervalIntegrable)]
  exact ⟨fun hd ↦ hd ▸ hA.hasDerivAt, fun hd ↦ hd.deriv⟩

private theorem cubicTildeProfile_satisfiesPrimalBC {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ}
    (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) {Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0) (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (x3 y3 θ3 : TwoScaleField) (τ T : ℝ) (hx3u : ContDiff ℝ 2 (x3 · τ T))
    (hy3u : ContDiff ℝ 2 (y3 · τ T)) (hθ3u : ContDiff ℝ 2 (θ3 · τ T)) (hx3_0 : x3 0 τ T = 0)
    (hy3_0 : y3 0 τ T = 0) (hθ3_0 : θ3 0 τ T = 0)
    (hbc3 : let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) :
    SatisfiesPrimalBC nu (cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ) x3 y3 θ3 τ T) := by
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, hΘ0, hdY1, hdΘ1, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  have hy1_tip : deriv (fun s ↦ ansatzY1 A ωc Y s τ T) 1 = nu * ansatzTheta1 A ωc Θ 1 τ T := by
    apply Complex.ofReal_injective; push_cast
    rw [ofReal_deriv_ansatzY1_u A ωc (hY.differentiable (by decide) 1) τ T, ofReal_ansatzTheta1,
      sub_eq_zero.mp hdY1]
    simp only [star_mul, star_ofReal]; ring
  exact (cubicTransform_satisfiesPrimalBC_iff hkt1 hkt2 ansatzX1_eq_zero ansatzY2_eq_zero
    ansatzTheta2_eq_zero (quadDispX2 kt1 ωc χ A X0 X2) x3 (ansatzY1 A ωc Y) y3
    (ansatzTheta1 A ωc Θ) θ3 τ T
    ((contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T).differentiable (by decide) 1)
    (hx3u.differentiable (by decide) 1)
    ((contDiff_ansatzY1_u A ωc hY τ T).differentiable (by decide) 1)
    (hy3u.differentiable (by decide) 1)
    ((contDiff_ansatzTheta1_u A ωc hΘ τ T).differentiable (by decide) 1)
    (ansatzTheta2_eq_zero ▸ differentiableAt_const 0) (hθ3u.differentiable (by decide) 1)
    (by simp [ansatzTheta1_apply, hΘ0]) hy1_tip
    (by rw [deriv_ansatzTheta1_u A ωc (hΘ.differentiable (by decide) 1) τ T, hdΘ1]; simp)
    (deriv_quadDispX2_tip_of_isQuadModes hkt1 hX0 hX2 χ A τ T) hx3_0 hy3_0 hθ3_0).mp hbc3

private theorem cubicTildeProfile_forced_eq {kt1 kt2 gt1 gt3 ωc nu Fc : ℝ}
    (hkt1 : kt1 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hFc : kt1 * (nu - 1) = -Fc)
    {Y Θ X0 X2 A : ℝ → ℂ} (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0) (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (χ : ℝ) (x3 y3 θ3 : TwoScaleField) (u τ T : ℝ) (hA : DifferentiableAt ℝ A T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx3u : ContDiff ℝ 2 (x3 · τ T)) (hy3u : ContDiff ℝ 2 (y3 · τ T))
    (hθ3u : ContDiff ℝ 2 (θ3 · τ T)) (hx3τ : DifferentiableAt ℝ (x3 u · T) τ)
    (hx3T : DifferentiableAt ℝ (x3 u τ ·) T) (hy3τ : DifferentiableAt ℝ (y3 u · T) τ)
    (hy3T : DifferentiableAt ℝ (y3 u τ ·) T) (hθ3τ : DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ3T : DifferentiableAt ℝ (θ3 u τ ·) T)
    (hbal3 : let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) (i : Fin 3) :
    let θ1 := ansatzTheta1 A ωc Θ
    let P0 := quadStressP0 kt1 nu Y Θ X0; let P2 := quadStressP2 kt1 nu Y Θ X2
    deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u i) τ -
      linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u i =
      cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T) τ u i := by
  rcases hbal3 with ⟨hb1, hb2, hb3⟩
  have hex := cubicForcedSystem_exact hkt1 hgt1 hgt3 hFc hm hX0 hX2 χ x3 y3 θ3 u τ T
    hA hu hx3u hy3u hθ3u hx3τ hx3T hy3τ hy3T hθ3τ hθ3T
  fin_cases i <;> dsimp <;> [have h := hex 0; have h := hex 1; have h := hex 2] <;>
    dsimp only at h
  · rw [gammaInvApply_zero, mkProfile_zero, hb1, Complex.ofReal_zero, mul_zero] at h
    linear_combination -h
  · rw [gammaInvApply_one, mkProfile_one, hb2, Complex.ofReal_zero] at h; linear_combination -h
  · rw [gammaInvApply_two, mkProfile_two, hb3, Complex.ofReal_zero, mul_zero] at h
    linear_combination -h

/-- **Cubic Periodic Solvability <=> Stuart-Landau Theorem**:
if $(x^{(3)}, y^{(3)}, \theta^{(3)})$ produces a $\frac{2\pi}{\omega_c}$-periodic homogenized
profile `cubicTildeProfile` solving the exact $\mathcal{O}(\varepsilon^3)$ clamping,
follower-force, and bulk balance jets at slow time $T$, then the Fredholm solvability condition
$(\Psi, \mathcal{G})_\Gamma = 0$ holds and is equivalent to `HasDerivAt A (stuartLandauRHS α β χ
(A T)) T`. -/
theorem cubic_periodic_solvability_iff_stuartLandau {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ}
    (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0)
    (hFc : kt1 * (nu - 1) = -Fc) {ΨY ΨΘ Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (x3 y3 θ3 : TwoScaleField) (T : ℝ) (hA : DifferentiableAt ℝ A T)
    (hx3u : ∀ τ, ContDiff ℝ 2 (x3 · τ T)) (hy3u : ∀ τ, ContDiff ℝ 2 (y3 · τ T))
    (hθ3u : ∀ τ, ContDiff ℝ 2 (θ3 · τ T))
    (hx3τ : ∀ u τ, DifferentiableAt ℝ (x3 u · T) τ)
    (hx3T : ∀ u τ, DifferentiableAt ℝ (x3 u τ ·) T)
    (hy3τ : ∀ u τ, DifferentiableAt ℝ (y3 u · T) τ)
    (hy3T : ∀ u τ, DifferentiableAt ℝ (y3 u τ ·) T)
    (hθ3τ : ∀ u τ, DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ3T : ∀ u τ, DifferentiableAt ℝ (θ3 u τ ·) T)
    (hx3_cont : Continuous (fun p : ℝ × ℝ ↦ x3 p.1 p.2 T))
    (hy3_cont : Continuous (fun p : ℝ × ℝ ↦ y3 p.1 p.2 T))
    (hθ3_cont : Continuous (fun p : ℝ × ℝ ↦ θ3 p.1 p.2 T))
    (hdx3τ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ x3 p.1 s T) p.2))
    (hdy3τ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ y3 p.1 s T) p.2))
    (hdθ3τ_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ3 p.1 s T) p.2))
    (hx3_0 : ∀ τ, x3 0 τ T = 0) (hy3_0 : ∀ τ, y3 0 τ T = 0) (hθ3_0 : ∀ τ, θ3 0 τ T = 0)
    (hper : ∀ τ,
      cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ) x3 y3 θ3 (τ + 2 * Real.pi / ωc) T =
        cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ) x3 y3 θ3 τ T)
    (hbc3 : ∀ τ,
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0)
    (hbal3 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ,
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) :
    let P0 := quadStressP0 kt1 nu Y Θ X0; let P2 := quadStressP2 kt1 nu Y Θ X2
    let α := landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
    let β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
    (gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T)) = 0 ↔
      HasDerivAt A (stuartLandauRHS α β χ (A T)) T) ∧
    gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T)) = 0 ∧
    HasDerivAt A (stuartLandauRHS α β χ (A T)) T := by
  dsimp only
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, _, _, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  have hiff := fredholm_cubic_iff_hasDerivAt_stuartLandau (χ := χ) hgt3 hm hadj hX0 hX2 hN_ne hA
  let θ1 : TwoScaleField := ansatzTheta1 A ωc Θ
  let Φtilde : ℝ → RodProfile := fun τ ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T
  let dΦtilde : ℝ → RodProfile := fun τ u i ↦ deriv (fun s ↦ Φtilde s u i) τ
  have hth_p : Continuous (fun p : ℝ × ℝ ↦ θ1 p.1 p.2 T) := by
    rw [funext fun p : ℝ × ℝ ↦ ansatzTheta1_apply A ωc Θ p.1 p.2 T]; fun_prop
  have hdth_p : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ1 p.1 s T) p.2) := by
    rw [funext fun p : ℝ × ℝ ↦ deriv_ansatzTheta1_τ A ωc Θ p.1 p.2 T]; fun_prop
  have hdth1_p : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ1 1 s T) p.2) :=
    hdth_p.comp (continuous_const.prodMk continuous_snd)
  have hΦ_cont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ Φtilde p.2 p.1 i) := fun i ↦ by
    fin_cases i <;> dsimp [Φtilde] <;> first
      | (simp_rw [cubicTildeProfile_zero]; fun_prop)
      | (simp_rw [cubicTildeProfile_one, cubicTildeY3_apply]; fun_prop)
      | (simp_rw [cubicTildeProfile_two, cubicTildeTheta3_apply]; fun_prop)
  have hdΦ (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (i : Fin 3) :
      HasDerivAt (fun s ↦ Φtilde s u i) (dΦtilde τ u i) τ := by
    refine DifferentiableAt.hasDerivAt ?_
    have hθ1τ (r) := differentiableAt_ansatzTheta1_τ A ωc Θ r τ T
    fin_cases i <;> dsimp [Φtilde] <;> first
      | (simp_rw [cubicTildeProfile_zero]
         exact (hx3τ u τ).hasDerivAt.ofReal_comp.differentiableAt)
      | (simp_rw [cubicTildeProfile_one]; exact (differentiableAt_cubicTildeY3_τ kt1 χ
           (hy3τ u τ) (hθ1τ 1)).hasDerivAt.ofReal_comp.differentiableAt)
      | (simp_rw [cubicTildeProfile_two]; exact (differentiableAt_cubicTildeTheta3_τ (hθ1τ u)
           (hθ3τ u τ)).hasDerivAt.ofReal_comp.differentiableAt)
  have hdΦ_cont : ∀ i, Continuous (fun p : ℝ × ℝ ↦ dΦtilde p.2 p.1 i) := fun i ↦ by
    fin_cases i <;> dsimp [dΦtilde, Φtilde]
    · rw [show _ = fun p : ℝ × ℝ ↦ ((deriv (fun s ↦ x3 p.1 s T) p.2 : ℝ) : ℂ) from
        funext fun p ↦ deriv_cubicTildeProfile_zero_τ kt1 χ θ1 x3 y3 θ3 (hx3τ p.1 p.2)]; fun_prop
    · rw [show _ = fun p : ℝ × ℝ ↦ ((deriv (fun s ↦ y3 p.1 s T) p.2 + (χ / kt1) *
          deriv (fun s ↦ θ1 1 s T) p.2 * p.1 : ℝ) : ℂ) from funext fun p ↦
        deriv_cubicTildeProfile_one_τ kt1 χ x3 θ3 (hy3τ p.1 p.2)
          (differentiableAt_ansatzTheta1_τ A ωc Θ 1 p.2 T)]; fun_prop
    · rw [show _ = fun p : ℝ × ℝ ↦ ((deriv (fun s ↦ θ3 p.1 s T) p.2 - (1 / 2) *
          θ1 p.1 p.2 T ^ 2 * deriv (fun s ↦ θ1 p.1 s T) p.2 : ℝ) : ℂ) from funext fun p ↦
        deriv_cubicTildeProfile_two_τ kt1 χ x3 y3
          (differentiableAt_ansatzTheta1_τ A ωc Θ p.1 p.2 T) (hθ3τ p.1 p.2)]; fun_prop
  have hfred := fredholm_solvability_of_periodic_cubic hgt1 hgt3 hωc hadj Φtilde dΦtilde _ _ hper
    (fun τ i ↦ contDiff_cubicTildeProfile kt1 χ (fun _ _ ↦ hx3u τ) (fun _ _ ↦ hy3u τ)
      (fun _ _ ↦ contDiff_ansatzTheta1_u A ωc hΘ τ T) (fun _ _ ↦ hθ3u τ) τ T i)
    (fun τ ↦ cubicTildeProfile_satisfiesPrimalBC hkt1 hkt2 hgt3 hm hX0 hX2 x3 y3 θ3 τ T
      (hx3u τ) (hy3u τ) (hθ3u τ) (hx3_0 τ) (hy3_0 τ) (hθ3_0 τ) (hbc3 τ))
    hΦ_cont hdΦ hdΦ_cont
    (fun i ↦ (continuous_resonantVectorG_comp kt1 kt2 gt1 gt3 ωc nu Fc χ hY hΘ hX0_cd hX2_cd
      (A T) (deriv A T) i).continuousOn)
    (fun i ↦ (continuous_nonSecularVector3_comp kt1 kt2 gt1 gt3 ωc nu Fc hY hΘ hX2_cd
      (A T) i).continuousOn)
    fun u hu τ i ↦ by
      rw [cubicTildeProfile_forced_eq hkt1 hgt1 hgt3 hFc hm hX0 hX2 χ x3 y3 θ3 u τ T hA hu
        (hx3u τ) (hy3u τ) (hθ3u τ) (hx3τ u τ) (hx3T u τ) (hy3τ u τ) (hy3T u τ) (hθ3τ u τ)
        (hθ3T u τ) (hbal3 u hu τ) i, cubicTotalForcing_apply]
  exact ⟨hiff, hfred, hiff.mp hfred⟩

/-! ### Section 5: End-to-End Conditional Supercritical Hopf Theorem -/

/-- **Weakly Nonlinear Supercritical Hopf Theorem**:
given critical primal and adjoint eigenmodes $(Y, \Theta)$ ($Y(1) = 1$) and $(\Psi_Y, \Psi_\Theta)$
with $\mathcal{N} \neq 0$, quadratic longitudinal modes $(X_0, X_2)$, supercritical Landau
coefficients ($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$, $\chi > 0$), and a smooth
$\frac{2\pi}{\omega_c}$-periodic cubic closure $(x^{(3)}, y^{(3)}, \theta^{(3)})$ solving the
$\mathcal{O}(\varepsilon^3)$ clamping, follower-force, and balance jets, all perturbative orders
$\mathcal{O}(\varepsilon), \mathcal{O}(\varepsilon^2), \mathcal{O}(\varepsilon^3)$ hold exactly,
$A$ solves `SolvesStuartLandau α β χ A`, nonzero trajectories converge to
`saturatedAmplitude α β χ`, and above threshold $\tilde{\mathcal{F}} > \tilde{\mathcal{F}}_c$
the limit cycle exhibits square-root tip displacement scaling. -/
theorem supercritical_hopf_weakly_nonlinear_theorem {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ}
    (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0)
    (hFc : kt1 * (nu - 1) = -Fc) {ΨY ΨΘ Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (hY1 : Y 1 = 1) (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (halpha : (landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2
      (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2)).re < 0)
    (hbeta : 0 < (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ).re) (hχ : 0 < χ)
    (hA : Differentiable ℝ A) (x3 y3 θ3 : TwoScaleField)
    (hx3u : ∀ τ T, ContDiff ℝ 2 (x3 · τ T)) (hy3u : ∀ τ T, ContDiff ℝ 2 (y3 · τ T))
    (hθ3u : ∀ τ T, ContDiff ℝ 2 (θ3 · τ T))
    (hx3τ : ∀ u τ T, DifferentiableAt ℝ (x3 u · T) τ)
    (hx3T : ∀ u τ T, DifferentiableAt ℝ (x3 u τ ·) T)
    (hy3τ : ∀ u τ T, DifferentiableAt ℝ (y3 u · T) τ)
    (hy3T : ∀ u τ T, DifferentiableAt ℝ (y3 u τ ·) T)
    (hθ3τ : ∀ u τ T, DifferentiableAt ℝ (θ3 u · T) τ)
    (hθ3T : ∀ u τ T, DifferentiableAt ℝ (θ3 u τ ·) T)
    (hx3_cont : ∀ T, Continuous (fun p : ℝ × ℝ ↦ x3 p.1 p.2 T))
    (hy3_cont : ∀ T, Continuous (fun p : ℝ × ℝ ↦ y3 p.1 p.2 T))
    (hθ3_cont : ∀ T, Continuous (fun p : ℝ × ℝ ↦ θ3 p.1 p.2 T))
    (hdx3τ_cont : ∀ T, Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ x3 p.1 s T) p.2))
    (hdy3τ_cont : ∀ T, Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ y3 p.1 s T) p.2))
    (hdθ3τ_cont : ∀ T, Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ3 p.1 s T) p.2))
    (hx3_0 : ∀ τ T, x3 0 τ T = 0) (hy3_0 : ∀ τ T, y3 0 τ T = 0)
    (hθ3_0 : ∀ τ T, θ3 0 τ T = 0)
    (hper : ∀ τ T,
      cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ) x3 y3 θ3 (τ + 2 * Real.pi / ωc) T =
        cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ) x3 y3 θ3 τ T)
    (hbc3 : ∀ τ T,
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0)
    (hbal3 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) :
    let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
    let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
    let P0 := quadStressP0 kt1 nu Y Θ X0; let P2 := quadStressP2 kt1 nu Y Θ X2
    let α := landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
    let β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
    ((∀ τ T, x1 0 τ T = 0 ∧ y1 0 τ T = 0 ∧ θ1 0 τ T = 0) ∧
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
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0)) ∧
    ((∀ τ T, x2 0 τ T = 0 ∧ y2 0 τ T = 0 ∧ θ2 0 τ T = 0) ∧
      (∀ u τ T, kt1 * cubicQuadStrainH1 nu x2 y1 θ1 u τ T = quadStressF1_2 ωc χ A P0 P2 u τ T) ∧
      (∀ τ T, quadStressF1_2 ωc χ A P0 P2 1 τ T = -χ) ∧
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
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0)) ∧
    ((∀ τ T, SatisfiesPrimalBC nu (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T (i : Fin 3),
        deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u i) τ -
          linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u i =
          cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T)
            τ u i)) ∧
    SolvesStuartLandau α β χ A ∧
    ((A 0 ≠ 0 →
        Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds (saturatedAmplitude α β χ))) ∧
      (∀ (φ : ℝ) {F : ℝ}, Fc < F →
        let ρ : ℂ := (saturatedAmplitude α β 1 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
        SolvesStuartLandau α β 1 (periodicAnsatz ρ (slowFreqShift α β 1)) ∧
        (∀ t : ℝ, modulatedTransverseY (Real.sqrt (F - Fc)) ωc Y
          (periodicAnsatz ρ (slowFreqShift α β 1)) 1 t =
            predictedTipDisplacement α β Fc F ωc φ t) ∧
        (ωc + (F - Fc) * slowFreqShift α β 1 ≠ 0 →
          sSup (Set.range fun t : ℝ ↦ |predictedTipDisplacement α β Fc F ωc φ t|) =
            2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) ∧
          0 < 2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc)))) := by
  dsimp only
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, _, _, _, hdY1, _, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  have h0_cd {f : TwoScaleField} (hf : f = 0) : ∀ τ T, ContDiff ℝ 2 (f · τ T) := fun _ _ ↦ by
    rw [hf]; exact contDiff_const
  have h0_dτ {f : TwoScaleField} (hf : f = 0) : ∀ u τ T, DifferentiableAt ℝ (f u · T) τ :=
    fun _ _ _ ↦ by rw [hf]; exact differentiableAt_const 0
  have h0_dT {f : TwoScaleField} (hf : f = 0) : ∀ u τ T, DifferentiableAt ℝ (f u τ ·) T :=
    fun _ _ _ ↦ by rw [hf]; exact differentiableAt_const 0
  have hord1 := order1_twoScale_of_isPrimalEigenmode hgt3 hFc hm hA χ
    (fun τ T ↦ contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T) hx3u
    (h0_cd ansatzY2_eq_zero) hy3u (h0_cd ansatzTheta2_eq_zero) hθ3u
    (fun u τ T ↦ differentiableAt_quadDispX2_τ kt1 ωc χ A X0 X2 u τ T) hx3τ
    (fun u τ T ↦ differentiableAt_quadDispX2_T kt1 ωc χ (hA T) X0 X2 u τ) hx3T
    (h0_dτ ansatzY2_eq_zero) hy3τ (h0_dT ansatzY2_eq_zero) hy3T
    (h0_dτ ansatzTheta2_eq_zero) hθ3τ (h0_dT ansatzTheta2_eq_zero) hθ3T
  obtain ⟨h2_clamp, h2_bc, h2_bal⟩ := quadDispX2_satisfies_order2 hkt1 hgt3 hFc hm hX0 hX2 hA χ
    hx3u hy3u hθ3u hx3τ hx3T hy3τ hy3T hθ3τ hθ3T
  have hSL := (solvesStuartLandau_iff_deriv _ _ χ A).mpr ⟨hA, fun T ↦
    ((cubic_periodic_solvability_iff_stuartLandau hkt1 hkt2 hgt1 hgt3 hωc hFc hm hadj hN_ne hX0
      hX2 x3 y3 θ3 T (hA T) (hx3u · T) (hy3u · T) (hθ3u · T) (hx3τ · · T) (hx3T · · T)
      (hy3τ · · T) (hy3T · · T) (hθ3τ · · T) (hθ3T · · T) (hx3_cont T) (hy3_cont T) (hθ3_cont T)
      (hdx3τ_cont T) (hdy3τ_cont T) (hdθ3τ_cont T) (hx3_0 · T) (hy3_0 · T) (hθ3_0 · T)
      (hper · T) (hbc3 · T) (fun u hu τ ↦ hbal3 u hu τ T)).2.2).deriv⟩
  refine ⟨hord1, ⟨h2_clamp, fun u τ T ↦ quadStressF1_2_eq_constitutive hkt1 ωc nu χ A
      (hY.differentiable (by decide) u) (hX0_cd.differentiable (by decide) u)
      (hX2_cd.differentiable (by decide) u) τ T,
      fun τ T ↦ quadStressF1_2_tip χ A hdY1 hX0 hX2 τ T, h2_bc, h2_bal⟩,
    ⟨fun τ T ↦ cubicTildeProfile_satisfiesPrimalBC hkt1 hkt2 hgt3 hm hX0 hX2 x3 y3 θ3 τ T
        (hx3u τ T) (hy3u τ T) (hθ3u τ T) (hx3_0 τ T) (hy3_0 τ T) (hθ3_0 τ T) (hbc3 τ T),
      fun u hu τ T i ↦ cubicTildeProfile_forced_eq hkt1 hgt1 hgt3 hFc hm hX0 hX2 χ x3 y3 θ3 u τ T
        (hA T) hu (hx3u τ T) (hy3u τ T) (hθ3u τ T) (hx3τ u τ T) (hx3T u τ T) (hy3τ u τ T)
        (hy3T u τ T) (hθ3τ u τ T) (hθ3T u τ T) (hbal3 u hu τ T) i⟩,
    hSL, ⟨fun hA0 ↦ tendsto_norm_saturatedAmplitude_of_solvesStuartLandau halpha hbeta hχ hSL hA0,
      fun φ {F} hF ↦ ?_⟩⟩
  obtain ⟨hcyc, htip⟩ := modulatedTransverseY_eq_predictedTipDisplacement hF.le hY1 halpha hbeta
  exact ⟨hcyc, htip, fun hΩ ↦ sSup_abs_predictedTipDisplacement halpha hbeta hF hΩ⟩

end Papers.arxiv_2605_14702
