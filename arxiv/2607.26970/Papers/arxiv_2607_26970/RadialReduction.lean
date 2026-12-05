module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tian Wu, "A singular profile for the
   relativistic heat cost and the special Lagrangian curvature equation", arXiv:2607.26970,
   https://arxiv.org/abs/2607.26970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2607_26970.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Radial Profile Reduction for the Relativistic Heat Cost

This module formalizes the rotationally symmetric profile $u(x', t) = \sqrt{r(t)^2 - |x'|^2}$,
its gradient and $c$-normal map $T_u(x', t) = (A(t)x', B(t))$, and the block upper-triangular
reduction of the relativistic optimal transport PDE to a scalar second-order ODE in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2607_26970.radialProfile`,
  `Papers.arxiv_2607_26970.radialFactorProfile`,
  `Papers.arxiv_2607_26970.radialShiftProfile`: the radial profile $u(x', t) =
  \sqrt{r(t)^2 - |x'|^2}$, radial factor $A(t) = 1 - \frac{a}{r(t)\sqrt{1 + \dot{r}(t)^2}}$, and
  axial shift $B(t) = t + \frac{a\dot{r}(t)}{\sqrt{1 + \dot{r}(t)^2}}$.
* `Papers.arxiv_2607_26970.gradient_radialProfile`,
  `Papers.arxiv_2607_26970.contDiffOn_radialProfile_ball`,
  `Papers.arxiv_2607_26970.cNormalMap_radialProfile`: gradient formula, $C^k$ smoothness on
  open balls, and explicit formula $T_u(x', t) = (A(t)x', B(t))$.
* `Papers.arxiv_2607_26970.fderiv_cNormalMap_radialProfile_det`,
  `Papers.arxiv_2607_26970.otPDEMatrix_radialProfile_det`,
  `Papers.arxiv_2607_26970.otPDEMatrix_radialProfile_trace`,
  `Papers.arxiv_2607_26970.hessianMatrix_radialProfile_two_zero`,
  `Papers.arxiv_2607_26970.isSmoothOTSolution_radialProfile_iff`: upper-triangular Jacobian
  determinant $\det D T_u = A(t)^{n-1}\dot{B}(t)$, trace, Hessian at the origin, and equivalence
  with the reduced scalar ODE.

## Source correspondence

* Section 3.1: `radialProfile`, `radialFactorProfile`, `radialShiftProfile`,
  `cNormalMap_radialProfile`, `fderiv_cNormalMap_radialProfile_det`,
  `otPDEMatrix_radialProfile_det`, `isSmoothOTSolution_radialProfile_iff`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal RealInnerProductSpace Asymptotics

namespace Papers.arxiv_2607_26970

/-! ### Rotationally Symmetric Profile, Gradient, and $c$-Normal Map -/

/-- Rotationally symmetric potential profile $u(x', t) = \sqrt{r(t)^2 - |x'|^2}$ with meridian
$r : \mathbb{R} \to \mathbb{R}$. -/
def radialProfile {n : ℕ} (r : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(r (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2)

/-- Radial scaling factor $A(t) = 1 - \frac{a}{r(t)\sqrt{1 + \dot{r}(t)^2}}$ in the $c$-normal map
of a rotationally symmetric profile. -/
def radialFactorProfile (a : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - a / (r t * √(1 + deriv r t ^ 2))

/-- Axial shift $B(t) = t + \frac{a\dot{r}(t)}{\sqrt{1 + \dot{r}(t)^2}}$ in the $c$-normal map of a
rotationally symmetric profile. -/
def radialShiftProfile (a : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  t + a * deriv r t / √(1 + deriv r t ^ 2)

theorem radialProfile_def {n : ℕ} (r : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialProfile r x = √(r (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2) := by
  rfl

theorem radialFactorProfile_def (a : ℝ) (r : ℝ → ℝ) (t : ℝ) :
    radialFactorProfile a r t = 1 - a / (r t * √(1 + deriv r t ^ 2)) := by
  rfl

theorem radialShiftProfile_def (a : ℝ) (r : ℝ → ℝ) (t : ℝ) :
    radialShiftProfile a r t = t + a * deriv r t / √(1 + deriv r t ^ 2) := by
  rfl

@[simp]
theorem radialProfile_joinCoords {n : ℕ} (hn : 1 ≤ n) (r : ℝ → ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    radialProfile r (joinCoords x' t) = √(r t ^ 2 - ‖x'‖ ^ 2) := by
  rw [radialProfile_def, timeCoord_joinCoords hn, spatialPart_joinCoords]

/-- Along the symmetry axis $x' = 0$, a non-negative meridian satisfies $u(0, t) = r(t)$. -/
theorem radialProfile_axis {n : ℕ} (hn : 1 ≤ n) {r : ℝ → ℝ} {t : ℝ} (hr : 0 ≤ r t) :
    radialProfile r (joinCoords (0 : EuclideanSpace ℝ (Fin (n - 1))) t) = r t := by
  rw [radialProfile_joinCoords hn, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hr]

/-- Strict positivity of the radicand $r(t)^2 - |x'|^2$ whenever $|x'| < r(t)$. -/
theorem radialProfile_radicand_pos {n : ℕ} {r : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    0 < r (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2 := by
  nlinarith [norm_nonneg (spatialPart x)]

/-- Strict positivity of `radialProfile r x` whenever $|x'| < r(t)$. -/
theorem radialProfile_pos {n : ℕ} {r : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    0 < radialProfile r x :=
  Real.sqrt_pos.mpr (radialProfile_radicand_pos hx)

/-- Squared radial profile identity $u(x', t)^2 = r(t)^2 - |x'|^2$ when $|x'| \le r(t)$. -/
theorem radialProfile_sq {n : ℕ} {r : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖spatialPart x‖ ≤ r (timeCoord x)) :
    radialProfile r x ^ 2 = r (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg (spatialPart x)])

/-- Exact gradient relation for `radialProfile r` at a point with $|x'| < r(t)$ where $r$ has
derivative $s$ at $t$. -/
theorem hasGradientAt_radialProfile {n : ℕ} (hn : 1 ≤ n) {r : ℝ → ℝ} {s : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖spatialPart x‖ < r (timeCoord x))
    (hr : HasDerivAt r s (timeCoord x)) :
    HasGradientAt (radialProfile r)
      (joinCoords (-(1 / radialProfile r x) • spatialPart x)
        (r (timeCoord x) * s / radialProfile r x)) x := by
  have hrad_pos : 0 < r (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2 :=
    radialProfile_radicand_pos hx
  have hu_pos : 0 < radialProfile r x := Real.sqrt_pos.mpr hrad_pos
  have hf_r : HasFDerivAt (fun y ↦ r (timeCoord y)) (s • timeCoordCLM n) x :=
    hr.comp_hasFDerivAt x (hasFDerivAt_timeCoord x)
  have hf_r2 : HasFDerivAt (fun y ↦ r (timeCoord y) ^ 2)
      ((2 * r (timeCoord x)) • (s • timeCoordCLM n)) x := by
    have hcomp := hf_r.pow 2
    convert hcomp using 1
    ext v
    simp only [Nat.add_one_sub_one, pow_one, smul_apply, smul_eq_mul]
    ring
  have hf_x2 : HasFDerivAt (fun y ↦ ‖spatialPart y‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ (spatialPart x)).comp (spatialPartCLM n)) x := by
    have hns := HasFDerivAt.norm_sq (hasFDerivAt_spatialPart x)
    convert hns using 1
    ext v
    simp [two_smul]
  have hf_rad : HasFDerivAt (fun y ↦ r (timeCoord y) ^ 2 - ‖spatialPart y‖ ^ 2)
      ((2 * r (timeCoord x)) • (s • timeCoordCLM n) -
        ((2 : ℝ) • innerSL ℝ (spatialPart x)).comp (spatialPartCLM n)) x :=
    hf_r2.sub hf_x2
  have hf_u := hf_rad.sqrt hrad_pos.ne'
  set g := joinCoords (-(1 / radialProfile r x) • spatialPart x)
    (r (timeCoord x) * s / radialProfile r x)
  have hL : (1 / (2 * radialProfile r x)) •
      ((2 * r (timeCoord x)) • (s • timeCoordCLM n) -
        ((2 : ℝ) • innerSL ℝ (spatialPart x)).comp (spatialPartCLM n)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g := by
    ext v
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, timeCoordCLM_apply,
      spatialPartCLM_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [inner_eq_spatialPart_add_timeCoord hn g v]
    simp only [g, spatialPart_joinCoords, timeCoord_joinCoords hn, inner_smul_left,
      RCLike.conj_to_real]
    have hu_ne : radialProfile r x ≠ 0 := hu_pos.ne'
    field_simp [hu_ne]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, ← hL]
  change HasFDerivAt (fun y ↦ √(r (timeCoord y) ^ 2 - ‖spatialPart y‖ ^ 2)) _ x at hf_u
  convert hf_u using 1
  · ext y; exact (radialProfile_def r y).symm
  · rw [radialProfile_def]

/-- Explicit Fréchet derivative of `radialProfile r` at a point with $|x'| < r(t)$ where $r$ has
derivative $s$ at $t$. -/
theorem hasFDerivAt_radialProfile {n : ℕ} (hn : 1 ≤ n) {r : ℝ → ℝ} {s : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖spatialPart x‖ < r (timeCoord x))
    (hr : HasDerivAt r s (timeCoord x)) :
    HasFDerivAt (radialProfile r)
      (innerSL ℝ (joinCoords (-(1 / radialProfile r x) • spatialPart x)
        (r (timeCoord x) * s / radialProfile r x))) x :=
  (hasGradientAt_radialProfile hn hx hr).hasFDerivAt

/-- Gradient formula $\nabla u(x', t) = (-x'/u, r\dot{r}/u)$ for `radialProfile r`. -/
theorem gradient_radialProfile {n : ℕ} (hn : 1 ≤ n) {r : ℝ → ℝ} {s : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖spatialPart x‖ < r (timeCoord x))
    (hr : HasDerivAt r s (timeCoord x)) :
    gradient (radialProfile r) x =
      joinCoords (-(1 / radialProfile r x) • spatialPart x)
        (r (timeCoord x) * s / radialProfile r x) :=
  (hasGradientAt_radialProfile hn hx hr).gradient

/-- Gradient formula for `radialProfile r` written with `deriv r (timeCoord x)`. -/
theorem gradient_radialProfile_of_differentiableAt {n : ℕ} (hn : 1 ≤ n) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖spatialPart x‖ < r (timeCoord x))
    (hr : DifferentiableAt ℝ r (timeCoord x)) :
    gradient (radialProfile r) x =
      joinCoords (-(1 / radialProfile r x) • spatialPart x)
        (r (timeCoord x) * deriv r (timeCoord x) / radialProfile r x) :=
  gradient_radialProfile hn hx hr.hasDerivAt

/-- Pointwise $C^k$ regularity of `radialProfile r` at $x$ when $r$ is $C^k$ at $t$ and
$|x'| < r(t)$. -/
theorem contDiffAt_radialProfile {n : ℕ} {k : WithTop ℕ∞} {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hr : ContDiffAt ℝ k r (timeCoord x))
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    ContDiffAt ℝ k (radialProfile r) x := by
  have hr_comp : ContDiffAt ℝ k (fun y ↦ r (timeCoord y)) x :=
    hr.comp x contDiff_timeCoord.contDiffAt
  have hx_norm : ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖spatialPart y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt.comp x contDiff_spatialPart.contDiffAt
  exact ((hr_comp.pow 2).sub hx_norm).sqrt (radialProfile_radicand_pos hx).ne'

/-- $C^k$ regularity of `radialProfile r` on a subset $\Omega \subseteq \mathbb{R}^n$ whenever
$r$ is $C^k$ on `timeCoord '' Ω` and $|x'| < r(t)$ on $\Omega$. -/
theorem contDiffOn_radialProfile {n : ℕ} {k : WithTop ℕ∞} {r : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hr : ContDiffOn ℝ k r (timeCoord '' Ω))
    (hdom : ∀ x ∈ Ω, ‖spatialPart x‖ < r (timeCoord x)) :
    ContDiffOn ℝ k (radialProfile r) Ω := by
  have hr_comp : ContDiffOn ℝ k (fun y ↦ r (timeCoord y)) Ω :=
    hr.comp contDiff_timeCoord.contDiffOn (Set.mapsTo_image timeCoord Ω)
  have hx_norm : ContDiffOn ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖spatialPart y‖ ^ 2) Ω :=
    ((contDiff_norm_sq ℝ).comp contDiff_spatialPart).contDiffOn
  exact ((hr_comp.pow 2).sub hx_norm).sqrt fun x hx ↦ (radialProfile_radicand_pos (hdom x hx)).ne'

/-- $C^k$ regularity of `radialProfile r` on an open ball $B_\eta(0)$ when $r$ is $C^k$ on
$(-\eta, \eta)$ with $r(t) \ge \eta$ there. -/
theorem contDiffOn_radialProfile_ball {n : ℕ} {k : WithTop ℕ∞} {η : ℝ} {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ k r (Set.Ioo (-η) η)) (hlower : ∀ t ∈ Set.Ioo (-η) η, η ≤ r t) :
    ContDiffOn ℝ k (radialProfile r) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) := by
  refine contDiffOn_radialProfile (hr.mono ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact timeCoord_mem_Ioo_of_mem_ball hx
  · intro x hx
    exact (norm_spatialPart_lt_of_mem_ball hx).trans_le
      (hlower (timeCoord x) (timeCoord_mem_Ioo_of_mem_ball hx))

/-- Identity $1 + |\nabla u(x)|^2 = \frac{r(t)^2 (1 + \dot{r}(t)^2)}{u(x)^2}$ for the radial
profile. -/
theorem one_add_norm_sq_gradient_radialProfile {n : ℕ} (hn : 1 ≤ n) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖spatialPart x‖ < r (timeCoord x))
    (hr : DifferentiableAt ℝ r (timeCoord x)) :
    1 + ‖gradient (radialProfile r) x‖ ^ 2 =
      r (timeCoord x) ^ 2 * (1 + deriv r (timeCoord x) ^ 2) / radialProfile r x ^ 2 := by
  have hu_pos : 0 < radialProfile r x := radialProfile_pos hx
  have hu_sq : radialProfile r x ^ 2 = r (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2 :=
    radialProfile_sq hx.le
  rw [gradient_radialProfile_of_differentiableAt hn hx hr, norm_sq_joinCoords hn, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hu_pos)]
  have hu_ne : radialProfile r x ≠ 0 := hu_pos.ne'
  field_simp [hu_ne]
  rw [hu_sq]
  ring

/-- Identity $\sqrt{1 + |\nabla u(x)|^2} = \frac{r(t)\sqrt{1 + \dot{r}(t)^2}}{u(x)}$ for the
radial profile. -/
theorem sqrt_one_add_norm_sq_gradient_radialProfile {n : ℕ} (hn : 1 ≤ n) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖spatialPart x‖ < r (timeCoord x))
    (hr : DifferentiableAt ℝ r (timeCoord x)) :
    √(1 + ‖gradient (radialProfile r) x‖ ^ 2) =
      r (timeCoord x) * √(1 + deriv r (timeCoord x) ^ 2) / radialProfile r x := by
  have hr_pos : 0 < r (timeCoord x) := (norm_nonneg (spatialPart x)).trans_lt hx
  have hu_pos : 0 < radialProfile r x := radialProfile_pos hx
  have hq_nonneg : 0 ≤ 1 + deriv r (timeCoord x) ^ 2 := by positivity
  rw [one_add_norm_sq_gradient_radialProfile hn hx hr,
    Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le,
    Real.sqrt_sq hu_pos.le]

/-- Explicit radial $c$-normal map formula $T_u(x', t) = (A(t)x', B(t))$ for `radialProfile r`. -/
theorem cNormalMap_radialProfile {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖spatialPart x‖ < r (timeCoord x))
    (hr : DifferentiableAt ℝ r (timeCoord x)) :
    cNormalMap a (radialProfile r) x =
      joinCoords (radialFactorProfile a r (timeCoord x) • spatialPart x)
        (radialShiftProfile a r (timeCoord x)) := by
  have hr_pos : 0 < r (timeCoord x) := (norm_nonneg (spatialPart x)).trans_lt hx
  have hu_pos : 0 < radialProfile r x := radialProfile_pos hx
  have hsqrt_pos : 0 < √(1 + deriv r (timeCoord x) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [cNormalMap_def, sqrt_one_add_norm_sq_gradient_radialProfile hn hx hr,
    gradient_radialProfile_of_differentiableAt hn hx hr]
  conv_lhs =>
    lhs
    rw [← joinCoords_spatialPart_timeCoord hn x]
  rw [← joinCoords_smul, ← joinCoords_add]
  congr 1
  · rw [smul_smul]
    have hcoeff : 1 + a / (r (timeCoord x) * √(1 + deriv r (timeCoord x) ^ 2) /
          radialProfile r x) * -(1 / radialProfile r x) =
        radialFactorProfile a r (timeCoord x) := by
      rw [radialFactorProfile_def]
      have hu_ne : radialProfile r x ≠ 0 := hu_pos.ne'
      have hr_ne : r (timeCoord x) ≠ 0 := hr_pos.ne'
      have hs_ne : √(1 + deriv r (timeCoord x) ^ 2) ≠ 0 := hsqrt_pos.ne'
      field_simp [hu_ne, hr_ne, hs_ne]
      ring
    rw [← hcoeff, add_smul, one_smul]
  · rw [radialShiftProfile_def]
    have hu_ne : radialProfile r x ≠ 0 := hu_pos.ne'
    have hr_ne : r (timeCoord x) ≠ 0 := hr_pos.ne'
    have hs_ne : √(1 + deriv r (timeCoord x) ^ 2) ≠ 0 := hsqrt_pos.ne'
    field_simp [hu_ne, hr_ne, hs_ne]

/-! ### Block Upper-Triangular Jacobian and Scalar ODE Reduction -/

private theorem differentiableAt_deriv_of_contDiffAt_two {r : ℝ → ℝ} {t₀ : ℝ}
    (hr : ContDiffAt ℝ 2 r t₀) :
    DifferentiableAt ℝ (deriv r) t₀ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ r) t₀ :=
    (hr.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfun : deriv r = fun t ↦ fderiv ℝ r t 1 := by
    ext t
    rw [← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t₀ hdf

/-- Derivative formula $\dot{B}(t) = 1 + \frac{a\ddot{r}(t)}{(1 + \dot{r}(t)^2)^{3/2}}$ for
`radialShiftProfile`. -/
theorem hasDerivAt_radialShiftProfile (a : ℝ) {r : ℝ → ℝ} {t₀ : ℝ} (hr : ContDiffAt ℝ 2 r t₀) :
    HasDerivAt (radialShiftProfile a r)
      (1 + a * deriv (deriv r) t₀ / (1 + deriv r t₀ ^ 2) ^ ((3 : ℝ) / 2)) t₀ := by
  have hdiff_dr : DifferentiableAt ℝ (deriv r) t₀ := differentiableAt_deriv_of_contDiffAt_two hr
  have hs : HasDerivAt (deriv r) (deriv (deriv r) t₀) t₀ := hdiff_dr.hasDerivAt
  have hq_pos : 0 < 1 + deriv r t₀ ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + deriv r t₀ ^ 2) := Real.sqrt_pos.mpr hq_pos
  have hsq : HasDerivAt (fun t ↦ 1 + deriv r t ^ 2) (2 * deriv r t₀ * deriv (deriv r) t₀) t₀ := by
    convert (hasDerivAt_const t₀ (1 : ℝ)).add (hs.pow 2) using 1
    simp only [Nat.add_one_sub_one, pow_one, zero_add]
    ring
  have hsqrt : HasDerivAt (fun t ↦ √(1 + deriv r t ^ 2))
      ((2 * deriv r t₀ * deriv (deriv r) t₀) / (2 * √(1 + deriv r t₀ ^ 2))) t₀ :=
    hsq.sqrt hq_pos.ne'
  have hdiv : HasDerivAt (fun t ↦ a * deriv r t / √(1 + deriv r t ^ 2))
      ((a * deriv (deriv r) t₀ * √(1 + deriv r t₀ ^ 2) -
          a * deriv r t₀ * ((2 * deriv r t₀ * deriv (deriv r) t₀) /
            (2 * √(1 + deriv r t₀ ^ 2)))) /
        √(1 + deriv r t₀ ^ 2) ^ 2) t₀ :=
    (hs.const_mul a).div hsqrt hsqrt_pos.ne'
  have hsum : HasDerivAt (radialShiftProfile a r)
      (1 + (a * deriv (deriv r) t₀ * √(1 + deriv r t₀ ^ 2) -
          a * deriv r t₀ * ((2 * deriv r t₀ * deriv (deriv r) t₀) /
            (2 * √(1 + deriv r t₀ ^ 2)))) /
        √(1 + deriv r t₀ ^ 2) ^ 2) t₀ :=
    (hasDerivAt_id t₀).add hdiv
  convert hsum using 1
  have hrpow : (1 + deriv r t₀ ^ 2) ^ ((3 : ℝ) / 2) =
      (1 + deriv r t₀ ^ 2) * √(1 + deriv r t₀ ^ 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hq_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt_sq : √(1 + deriv r t₀ ^ 2) ^ 2 = 1 + deriv r t₀ ^ 2 := Real.sq_sqrt hq_pos.le
  rw [hrpow, hsqrt_sq]
  have hq_ne : 1 + deriv r t₀ ^ 2 ≠ 0 := hq_pos.ne'
  have hs_ne : √(1 + deriv r t₀ ^ 2) ≠ 0 := hsqrt_pos.ne'
  field_simp [hq_ne, hs_ne]
  rw [hsqrt_sq]
  ring

/-- Scalar derivative $\mathrm{deriv}\, B(t) = 1 + \frac{a\ddot{r}(t)}{(1 + \dot{r}(t)^2)^{3/2}}$
of `radialShiftProfile`. -/
theorem deriv_radialShiftProfile (a : ℝ) {r : ℝ → ℝ} {t₀ : ℝ} (hr : ContDiffAt ℝ 2 r t₀) :
    deriv (radialShiftProfile a r) t₀ =
      1 + a * deriv (deriv r) t₀ / (1 + deriv r t₀ ^ 2) ^ ((3 : ℝ) / 2) :=
  (hasDerivAt_radialShiftProfile a hr).deriv

/-- Differentiability of `radialFactorProfile a r` at a $C^2$ point where $r(t_0) \ne 0$. -/
theorem differentiableAt_radialFactorProfile (a : ℝ) {r : ℝ → ℝ} {t₀ : ℝ}
    (hr : ContDiffAt ℝ 2 r t₀) (hr0 : r t₀ ≠ 0) :
    DifferentiableAt ℝ (radialFactorProfile a r) t₀ := by
  have hr_diff : DifferentiableAt ℝ r t₀ := (hr.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdr_diff : DifferentiableAt ℝ (deriv r) t₀ := differentiableAt_deriv_of_contDiffAt_two hr
  have hq_pos : 0 < 1 + deriv r t₀ ^ 2 := by positivity
  have hsqrt_diff : DifferentiableAt ℝ (fun t ↦ √(1 + deriv r t ^ 2)) t₀ :=
    ((differentiableAt_const 1).add (hdr_diff.pow 2)).sqrt hq_pos.ne'
  have hden_ne : r t₀ * √(1 + deriv r t₀ ^ 2) ≠ 0 :=
    mul_ne_zero hr0 (Real.sqrt_pos.mpr hq_pos).ne'
  exact (differentiableAt_const 1).sub
    ((differentiableAt_const a).div (hr_diff.mul hsqrt_diff) hden_ne)

private noncomputable def radialBlockCLM {n : ℕ} (A₀ A' B' : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (joinCoordsCLM n).comp
    ((A₀ • spatialPartCLM n + (A' • timeCoordCLM n).smulRight x').prod (B' • timeCoordCLM n))

private theorem hasFDerivAt_joinCoords_smul_timeCoord {n : ℕ} {A B : ℝ → ℝ} {A' B' : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : HasDerivAt A A' (timeCoord x))
    (hB : HasDerivAt B B' (timeCoord x)) :
    HasFDerivAt (fun y ↦ joinCoords (A (timeCoord y) • spatialPart y) (B (timeCoord y)))
      (radialBlockCLM (A (timeCoord x)) A' B' (spatialPart x)) x := by
  have hAt : HasFDerivAt (fun y ↦ A (timeCoord y)) (A' • timeCoordCLM n) x :=
    hA.comp_hasFDerivAt x (hasFDerivAt_timeCoord x)
  have hBt : HasFDerivAt (fun y ↦ B (timeCoord y)) (B' • timeCoordCLM n) x :=
    hB.comp_hasFDerivAt x (hasFDerivAt_timeCoord x)
  have hsmul : HasFDerivAt (fun y ↦ A (timeCoord y) • spatialPart y)
      (A (timeCoord x) • spatialPartCLM n + (A' • timeCoordCLM n).smulRight (spatialPart x)) x :=
    hAt.smul (hasFDerivAt_spatialPart x)
  exact hasFDerivAt_joinCoords hsmul hBt

private noncomputable def radialBlockMatrix {n : ℕ} (A₀ A' B' : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (radialBlockCLM A₀ A' B' x').toLinearMap

private theorem radialBlockMatrix_apply_of_lt {n : ℕ} (hn : 1 ≤ n) (A₀ A' B' : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {i j : Fin n} (hj : j.1 < n - 1) :
    radialBlockMatrix A₀ A' B' x' i j = if i = j then A₀ else 0 := by
  rw [radialBlockMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change radialBlockCLM A₀ A' B' x' (EuclideanSpace.single j 1) i = if i = j then A₀ else 0
  have hj_ne : j ≠ ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
    intro h
    have : j.1 = n - 1 := congrArg Fin.val h
    omega
  have htc : timeCoord (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    rw [timeCoord_of_pos (by omega)]
    change (EuclideanSpace.single j (1 : ℝ)) ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = 0
    simp [hj_ne.symm]
  have hsp : spatialPart (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ) := by
    ext k
    simp only [spatialPart_apply, PiLp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; ext; have := congrArg Fin.val h1; simp_all
    · exfalso; apply h1; ext; have := congrArg Fin.val h2; simp_all
    · rfl
  simp only [radialBlockCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    joinCoordsCLM_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    spatialPartCLM_apply, timeCoordCLM_apply, htc, mul_zero, zero_smul, add_zero, smul_eq_mul]
  rw [hsp]
  by_cases hi : i.1 < n - 1
  · rw [joinCoords_apply_of_lt _ _ hi, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs with hik hij hij
    · simp
    · exfalso; apply hij; ext; have := congrArg Fin.val hik; simp_all
    · exfalso; apply hik; ext; have := congrArg Fin.val hij; simp_all
    · simp
  · rw [joinCoords_apply_of_ge _ _ (Nat.not_lt.mp hi)]
    have hij : i ≠ j := by
      intro h
      rw [h] at hi
      exact hi hj
    simp [hij]

private theorem radialBlockMatrix_apply_last {n : ℕ} (hn : 1 ≤ n) (A₀ A' B' : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {i j : Fin n} (hj : ¬ j.1 < n - 1) :
    radialBlockMatrix A₀ A' B' x' i j =
      if hi : i.1 < n - 1 then A' * x' ⟨i.1, hi⟩ else B' := by
  rw [radialBlockMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change radialBlockCLM A₀ A' B' x' (EuclideanSpace.single j 1) i = _
  have hj_eq : j = ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
    ext
    have hj_lt : j.1 < n := j.2
    have hj_ge : n - 1 ≤ j.1 := Nat.not_lt.mp hj
    dsimp only
    omega
  have htc : timeCoord (EuclideanSpace.single j (1 : ℝ)) = 1 := by
    rw [timeCoord_of_pos (by omega), hj_eq]
    change (EuclideanSpace.single (⟨n - 1, _⟩ : Fin n) (1 : ℝ)) ⟨n - 1, _⟩ = 1
    simp
  have hsp : spatialPart (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    ext k
    simp only [spatialPart_apply, PiLp.zero_apply, PiLp.single_apply]
    split_ifs with h1
    · exfalso
      have h1v := congrArg Fin.val h1
      dsimp at h1v
      exact hj (h1v ▸ k.2)
    · rfl
  simp only [radialBlockCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    joinCoordsCLM_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    spatialPartCLM_apply, timeCoordCLM_apply, htc, mul_one, smul_eq_mul]
  rw [hsp, smul_zero, zero_add]
  split_ifs with hi
  · rw [joinCoords_apply_of_lt _ _ hi, PiLp.smul_apply, smul_eq_mul]
  · rw [joinCoords_apply_of_ge _ _ (Nat.not_lt.mp hi)]

private theorem radialBlockMatrix_isUpperTriangular {n : ℕ} (hn : 1 ≤ n) (A₀ A' B' : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    (radialBlockMatrix A₀ A' B' x').IsUpperTriangular := by
  intro i j hij
  have hj : j.1 < n - 1 := by
    have hi := i.2
    have hlt : j.1 < i.1 := hij
    omega
  rw [radialBlockMatrix_apply_of_lt hn A₀ A' B' x' hj]
  exact ite_eq_right (ne_of_gt hij)

private theorem radialBlockMatrix_det {n : ℕ} (hn : 1 ≤ n) (A₀ A' B' : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    (radialBlockMatrix A₀ A' B' x').det = A₀ ^ (n - 1) * B' := by
  rw [Matrix.det_of_isUpperTriangular (radialBlockMatrix_isUpperTriangular hn A₀ A' B' x')]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [Fin.prod_univ_castSucc, Nat.add_sub_cancel]
  have hlast : radialBlockMatrix A₀ A' B' x' (Fin.last m) (Fin.last m) = B' := by
    rw [radialBlockMatrix_apply_last (by omega) A₀ A' B' x' (by simp)]
    simp
  have hcast : ∀ k : Fin m,
      radialBlockMatrix A₀ A' B' x' k.castSucc k.castSucc = A₀ := fun k ↦ by
    rw [radialBlockMatrix_apply_of_lt (by omega) A₀ A' B' x' (by simp [k.2])]
    simp
  simp [hlast, hcast]

private theorem radialBlockMatrix_trace {n : ℕ} (hn : 1 ≤ n) (A₀ A' B' : ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    (radialBlockMatrix A₀ A' B' x').trace = (n - 1 : ℝ) * A₀ + B' := by
  rw [Matrix.trace]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [Fin.sum_univ_castSucc]
  have hlast : radialBlockMatrix A₀ A' B' x' (Fin.last m) (Fin.last m) = B' := by
    rw [radialBlockMatrix_apply_last (by omega) A₀ A' B' x' (by simp)]
    simp
  have hcast : ∀ k : Fin m,
      radialBlockMatrix A₀ A' B' x' k.castSucc k.castSucc = A₀ := fun k ↦ by
    rw [radialBlockMatrix_apply_of_lt (by omega) A₀ A' B' x' (by simp [k.2])]
    simp
  simp [hlast, hcast, nsmul_eq_mul]

private theorem fderiv_cNormalMap_radialProfile_eq {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hr : ContDiffAt ℝ 2 r (timeCoord x))
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    fderiv ℝ (cNormalMap a (radialProfile r)) x =
      radialBlockCLM (radialFactorProfile a r (timeCoord x))
        (deriv (radialFactorProfile a r) (timeCoord x))
        (deriv (radialShiftProfile a r) (timeCoord x)) (spatialPart x) := by
  have hr_pos : 0 < r (timeCoord x) := (norm_nonneg (spatialPart x)).trans_lt hx
  have hr1 : ContDiffAt ℝ 1 r (timeCoord x) := hr.of_le (by norm_num)
  have hdiff_ev : ∀ᶠ t in 𝓝 (timeCoord x), DifferentiableAt ℝ r t :=
    (hr1.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
  have htc_cont : Continuous (timeCoord (n := n)) :=
    (contDiff_timeCoord (n := n) (k := ∞)).continuous
  have hsp_cont : Continuous (spatialPart (n := n)) :=
    (contDiff_spatialPart (n := n) (k := ∞)).continuous
  have hdiff_y : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ r (timeCoord y) :=
    htc_cont.continuousAt.eventually hdiff_ev
  have hdom_y : ∀ᶠ y in 𝓝 x, ‖spatialPart y‖ < r (timeCoord y) := by
    have hsp : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖spatialPart y‖) x :=
      hsp_cont.continuousAt.norm
    have hrt : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ r (timeCoord y)) x :=
      hr1.continuousAt.comp (x := x) htc_cont.continuousAt
    exact hsp.eventually_lt hrt hx
  have hev : cNormalMap a (radialProfile r) =ᶠ[𝓝 x]
      fun y ↦ joinCoords (radialFactorProfile a r (timeCoord y) • spatialPart y)
        (radialShiftProfile a r (timeCoord y)) := by
    filter_upwards [hdiff_y, hdom_y] with y hy_diff hy_dom
    exact cNormalMap_radialProfile hn a hy_dom hy_diff
  have hA : HasDerivAt (radialFactorProfile a r)
      (deriv (radialFactorProfile a r) (timeCoord x)) (timeCoord x) :=
    (differentiableAt_radialFactorProfile a hr hr_pos.ne').hasDerivAt
  have hB : HasDerivAt (radialShiftProfile a r)
      (deriv (radialShiftProfile a r) (timeCoord x)) (timeCoord x) := by
    rw [deriv_radialShiftProfile a hr]
    exact hasDerivAt_radialShiftProfile a hr
  have hF : HasFDerivAt
      (fun y ↦ joinCoords (radialFactorProfile a r (timeCoord y) • spatialPart y)
        (radialShiftProfile a r (timeCoord y)))
      (radialBlockCLM (radialFactorProfile a r (timeCoord x))
        (deriv (radialFactorProfile a r) (timeCoord x))
        (deriv (radialShiftProfile a r) (timeCoord x)) (spatialPart x)) x :=
    hasFDerivAt_joinCoords_smul_timeCoord hA hB
  exact (hF.congr_of_eventuallyEq hev).fderiv

/-- Block upper-triangular Jacobian determinant formula
$\det D T_u(x) = A(t)^{n - 1} \dot{B}(t)$ for the radial profile. -/
theorem fderiv_cNormalMap_radialProfile_det {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hr : ContDiffAt ℝ 2 r (timeCoord x))
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    (fderiv ℝ (cNormalMap a (radialProfile r)) x).det =
      radialFactorProfile a r (timeCoord x) ^ (n - 1) *
        deriv (radialShiftProfile a r) (timeCoord x) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    fderiv_cNormalMap_radialProfile_eq hn a hr hx]
  exact radialBlockMatrix_det hn _ _ _ _

private theorem toMatrix_otPDEMatrix_radialProfile {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hr : ContDiffAt ℝ 2 r (timeCoord x))
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    otPDEMatrix a (radialProfile r) x =
      radialBlockMatrix (radialFactorProfile a r (timeCoord x))
        (deriv (radialFactorProfile a r) (timeCoord x))
        (deriv (radialShiftProfile a r) (timeCoord x)) (spatialPart x) := by
  have hu2 : ContDiffAt ℝ 2 (radialProfile r) x := contDiffAt_radialProfile hr hx
  rw [← toMatrix_fderiv_cNormalMap_eq_otPDEMatrix a hu2,
    fderiv_cNormalMap_radialProfile_eq hn a hr hx]
  rfl

/-- Determinant of `otPDEMatrix` for `radialProfile r`:
$\det(\mathrm{otPDEMatrix}\,a\,u\,x) =
A(t)^{n-1}\left(1 + \frac{a\ddot{r}(t)}{(1 + \dot{r}(t)^2)^{3/2}}\right)$. -/
theorem otPDEMatrix_radialProfile_det {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hr : ContDiffAt ℝ 2 r (timeCoord x))
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    (otPDEMatrix a (radialProfile r) x).det =
      radialFactorProfile a r (timeCoord x) ^ (n - 1) *
        (1 + a * deriv (deriv r) (timeCoord x) /
          (1 + deriv r (timeCoord x) ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [toMatrix_otPDEMatrix_radialProfile hn a hr hx, radialBlockMatrix_det hn,
    deriv_radialShiftProfile a hr]

/-- Trace of `otPDEMatrix` for `radialProfile r`:
$\mathrm{tr}(\mathrm{otPDEMatrix}\,a\,u\,x) = (n - 1)A(t) + \dot{B}(t)$. -/
theorem otPDEMatrix_radialProfile_trace {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {r : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hr : ContDiffAt ℝ 2 r (timeCoord x))
    (hx : ‖spatialPart x‖ < r (timeCoord x)) :
    (otPDEMatrix a (radialProfile r) x).trace =
      (n - 1 : ℝ) * radialFactorProfile a r (timeCoord x) +
        deriv (radialShiftProfile a r) (timeCoord x) := by
  rw [toMatrix_otPDEMatrix_radialProfile hn a hr hx, radialBlockMatrix_trace hn]

/-- Trace of `otPDEMatrix` at the origin in dimension $n = 2$. -/
theorem otPDEMatrix_radialProfile_trace_two_zero (a : ℝ) {r : ℝ → ℝ} (hr : ContDiffAt ℝ 2 r 0)
    (hr0 : 0 < r 0) :
    (otPDEMatrix a (radialProfile r) (0 : EuclideanSpace ℝ (Fin 2))).trace =
      radialFactorProfile a r 0 + deriv (radialShiftProfile a r) 0 := by
  have h := otPDEMatrix_radialProfile_trace (n := 2) (by omega) a (x := 0)
    (by simpa using hr) (by simpa using hr0)
  rw [h, timeCoord_zero]
  norm_num

/-- Coordinate Hessian of `radialProfile r` at the origin in dimension $n = 2$ when
$\dot{r}(0) = 0$: $D^2 u(0) = \mathrm{diag}(-1 / r(0), \ddot{r}(0))$. -/
theorem hessianMatrix_radialProfile_two_zero {r : ℝ → ℝ} (hr : ContDiffAt ℝ 2 r 0) (hr0 : 0 < r 0)
    (hr0' : deriv r 0 = 0) :
    hessianMatrix (radialProfile r) (0 : EuclideanSpace ℝ (Fin 2)) =
      Matrix.diagonal ![-1 / r 0, deriv (deriv r) 0] := by
  have hr1 : ContDiffAt ℝ 1 r 0 := hr.of_le (by norm_num)
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ r t :=
    (hr1.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
  have hdiff_y : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ r (timeCoord y) := by
    have h0 : ContinuousAt (timeCoord (n := 2)) 0 :=
      (contDiff_timeCoord (n := 2) (k := ∞)).continuous.continuousAt
    simpa [timeCoord_zero] using h0.eventually (by simpa [timeCoord_zero] using hdiff_ev)
  have hdom_y : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ‖spatialPart y‖ < r (timeCoord y) := by
    have hsp : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖spatialPart y‖) 0 :=
      (contDiff_spatialPart (n := 2) (k := ∞)).continuous.continuousAt.norm
    have hrt : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ r (timeCoord y)) 0 := by
      have htc : ContinuousAt (timeCoord (n := 2)) 0 :=
        (contDiff_timeCoord (n := 2) (k := ∞)).continuous.continuousAt
      have hr_at : ContinuousAt r (timeCoord (0 : EuclideanSpace ℝ (Fin 2))) := by
        simpa [timeCoord_zero] using hr1.continuousAt
      exact hr_at.comp (x := (0 : EuclideanSpace ℝ (Fin 2))) htc
    exact hsp.eventually_lt hrt (by simpa using hr0)
  have hgrad_ev : gradient (radialProfile r) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))]
      fun y ↦ joinCoords (-(1 / radialProfile r y) • spatialPart y)
        ((r (timeCoord y) / radialProfile r y) * deriv r (timeCoord y)) := by
    filter_upwards [hdiff_y, hdom_y] with y hy_diff hy_dom
    rw [gradient_radialProfile_of_differentiableAt (by omega) hy_dom hy_diff, mul_div_right_comm]
  have hu_at0 : radialProfile r (0 : EuclideanSpace ℝ (Fin 2)) = r 0 := by
    simpa using radialProfile_axis (n := 2) (by omega) hr0.le
  have hu_diff : DifferentiableAt ℝ (radialProfile r) (0 : EuclideanSpace ℝ (Fin 2)) :=
    ((contDiffAt_radialProfile (by simpa using hr) (by simpa using hr0)).of_le
      (by norm_num)).differentiableAt one_ne_zero
  have hc_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / radialProfile r y))
      0 := by
    have hinv := (hu_diff.inv (hu_at0 ▸ hr0.ne')).neg
    change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(radialProfile r y)⁻¹) 0 at hinv
    simpa [one_div] using hinv
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / radialProfile r y) • spatialPart y) (-(1 / r 0) • spatialPartCLM 2) 0 := by
    convert hc_diff.hasFDerivAt.smul (hasFDerivAt_spatialPart (0 : EuclideanSpace ℝ (Fin 2)))
      using 1
    simp [hu_at0, neg_smul]
  have hp_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ r (timeCoord y) / radialProfile r y) 0 := by
    have hr_d0 : DifferentiableAt ℝ r (timeCoord (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa [timeCoord_zero] using hr1.differentiableAt one_ne_zero
    have hrt : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ r (timeCoord y)) 0 :=
      hr_d0.comp (0 : EuclideanSpace ℝ (Fin 2))
        (hasFDerivAt_timeCoord (0 : EuclideanSpace ℝ (Fin 2))).differentiableAt
    exact (DifferentiableAt.mul hrt (hu_diff.inv (hu_at0 ▸ hr0.ne'))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)
  have hq_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv r (timeCoord y))
      (deriv (deriv r) 0 • timeCoordCLM 2) 0 := by
    have hdr0 : HasDerivAt (deriv r) (deriv (deriv r) 0)
        (timeCoord (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa [timeCoord_zero] using (differentiableAt_deriv_of_contDiffAt_two hr).hasDerivAt
    exact hdr0.comp_hasFDerivAt 0 (hasFDerivAt_timeCoord 0)
  have hf2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (r (timeCoord y) / radialProfile r y) *
        deriv r (timeCoord y)) (deriv (deriv r) 0 • timeCoordCLM 2) 0 := by
    convert hp_diff.hasFDerivAt.mul hq_fderiv using 1
    ext v
    simp [hu_at0, hr0', hr0.ne']
  have hG : HasFDerivAt (gradient (radialProfile r))
      ((joinCoordsCLM 2).comp
        ((-(1 / r 0) • spatialPartCLM 2).prod (deriv (deriv r) 0 • timeCoordCLM 2))) 0 :=
    (hasFDerivAt_joinCoords hf1 hf2).congr_of_eventuallyEq hgrad_ev
  refine Matrix.ext fun i j ↦ ?_
  have hij : hessianMatrix (radialProfile r) (0 : EuclideanSpace ℝ (Fin 2)) i j =
      (fderiv ℝ (gradient (radialProfile r)) 0 (EuclideanSpace.single j 1)) i := by
    let pr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i
    have hcomp := (pr.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) hG).fderiv
    have heval := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      f (EuclideanSpace.single j 1)) hcomp
    have hlhs : (fderiv ℝ (⇑pr ∘ gradient (radialProfile r)) 0) (EuclideanSpace.single j 1) =
        hessianMatrix (radialProfile r) 0 i j := by
      rw [hessianMatrix_apply]
      rfl
    have hrhs : (pr.comp (joinCoordsCLM 2 ∘SL ((-(1 / r 0) • spatialPartCLM 2).prod
        (deriv (deriv r) 0 • timeCoordCLM 2)))) (EuclideanSpace.single j 1) =
        ((fderiv ℝ (gradient (radialProfile r)) 0) (EuclideanSpace.single j 1)) i := by
      rw [hG.fderiv]
      rfl
    exact hlhs.symm.trans (heval.trans hrhs)
  rw [hij, hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, joinCoordsCLM_apply,
    smul_apply, spatialPartCLM_apply, timeCoordCLM_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · simp [Matrix.diagonal, joinCoords_apply_of_lt, spatialPart_apply]; ring
  · simp [Matrix.diagonal, joinCoords_apply_of_lt, spatialPart_apply]
  · simp [Matrix.diagonal, joinCoords_apply_of_ge, timeCoord_of_pos]
  · simp [Matrix.diagonal, joinCoords_apply_of_ge, timeCoord_of_pos]

/-- Equivalence between `IsSmoothOTSolution` for `radialProfile r` on $B_\eta(0)$ and the reduced
second-order scalar ODE on $(-\eta, \eta)$. -/
theorem isSmoothOTSolution_radialProfile_iff {n : ℕ} (hn : 1 ≤ n) {a lam η : ℝ} (hη : 0 < η)
    {r : ℝ → ℝ} (hr : ContDiffOn ℝ ∞ r (Set.Ioo (-η) η))
    (hlower : ∀ t ∈ Set.Ioo (-η) η, η ≤ r t) :
    IsSmoothOTSolution a lam (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) (radialProfile r) ↔
      ∀ t ∈ Set.Ioo (-η) η,
        radialFactorProfile a r t ^ (n - 1) *
          (1 + a * deriv (deriv r) t / (1 + deriv r t ^ 2) ^ ((3 : ℝ) / 2)) = lam := by
  rw [isSmoothOTSolution_def]
  constructor
  · rintro ⟨_, hpde⟩ t ht
    let x : EuclideanSpace ℝ (Fin n) := joinCoords 0 t
    have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η := by
      rw [joinCoords_mem_ball_iff hn hη, norm_zero, zero_pow two_ne_zero, zero_add]
      have ht_abs : |t| < η := abs_lt.mpr ht
      exact sq_lt_sq.mpr (by simpa [abs_of_pos hη] using ht_abs)
    have hxt : timeCoord x = t := timeCoord_joinCoords hn _ _
    have hr2 : ContDiffAt ℝ 2 r t := ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp))
    have hx_lt : ‖spatialPart x‖ < r (timeCoord x) := by
      rw [hxt]
      dsimp only [x]
      rw [spatialPart_joinCoords, norm_zero]
      exact hη.trans_le (hlower t ht)
    have hdet := otPDEMatrix_radialProfile_det hn a (x := x) (by rwa [hxt]) hx_lt
    rw [hxt] at hdet
    rw [← hdet]
    exact hpde x hx_mem
  · intro hode
    refine ⟨contDiffOn_radialProfile_ball hr hlower, fun x hx ↦ ?_⟩
    have ht : timeCoord x ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hx
    have hr2 : ContDiffAt ℝ 2 r (timeCoord x) :=
      ((hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp))
    have hx_lt : ‖spatialPart x‖ < r (timeCoord x) :=
      (norm_spatialPart_lt_of_mem_ball hx).trans_le (hlower _ ht)
    rw [otPDEMatrix_radialProfile_det hn a hr2 hx_lt]
    exact hode (timeCoord x) ht


end Papers.arxiv_2607_26970
