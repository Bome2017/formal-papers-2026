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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2607_26970.RadialReduction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Verification Engines for Radial Relativistic Optimal Transport Profiles

This module provides reusable verification engines for rotationally symmetric profiles
$u(x', t) = \sqrt{r(t)^2 - |x'|^2}$: 1D-to-$n$D $c$-convexity (`isCConvexOn_radialProfile`),
reparametrized Borel pushforward slicing (`volume_image_reparametrized_eq`), positive and sharp
negative $C^{1,\alpha}$ gradient Hölder regularity criteria (`isC1HolderOn_radialProfile`,
`not_isC1HolderOn_radialProfile`), and uniform $C^0$ convergence on balls
(`tendstoUniformlyOn_radialProfile`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_26970.radialFactorProfile_mem_Ico`,
  `Papers.arxiv_2607_26970.radialProfile_pos_of_mem_ball`,
  `Papers.arxiv_2607_26970.abs_sub_radialShiftProfile_le`,
  `Papers.arxiv_2607_26970.three_fourth_sq_le_sq_sub_radialShiftProfile`,
  `Papers.arxiv_2607_26970.norm_spatialPart_sub_smul_le_sqrt`,
  `Papers.arxiv_2607_26970.norm_sub_cNormalMap_radialProfile_lt`: radius and separation bounds for
  radial profiles on balls $B_\eta(0)$.
* `Papers.arxiv_2607_26970.radialProfile_oneDim_support_le`,
  `Papers.arxiv_2607_26970.isCConvexOn_radialProfile`: 1D-to-$n$D $c$-convexity engine.
* `Papers.arxiv_2607_26970.volume_image_reparametrized_eq`: reparametrized Borel slicing engine
  computing $|\Phi(E)| = \lambda |E|$.
* `Papers.arxiv_2607_26970.isC1HolderOn_radialProfile`,
  `Papers.arxiv_2607_26970.not_isC1HolderOn_radialProfile`: positive and sharp negative
  $C^{1,\alpha}$ gradient Hölder regularity criteria.
* `Papers.arxiv_2607_26970.tendstoUniformlyOn_radialProfile`: uniform $C^0$ convergence of
  radial profiles on balls.

## Source correspondence

* Section 3.3: `radialProfile_pos_of_mem_ball`,
  `abs_sub_radialShiftProfile_le`, `three_fourth_sq_le_sq_sub_radialShiftProfile`,
  `norm_spatialPart_sub_smul_le_sqrt`.
* Section 3.4:
  `radialProfile_oneDim_support_le`, `isCConvexOn_radialProfile`,
  `volume_image_reparametrized_eq`, `isC1HolderOn_radialProfile`, `not_isC1HolderOn_radialProfile`.
* Section 4 (`\label{lem:perturbed}`, uniform limit): `tendstoUniformlyOn_radialProfile`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal RealInnerProductSpace Asymptotics

namespace Papers.arxiv_2607_26970

/-! ### 1D-to-$n$D $c$-Convexity Engine -/

/-- Radial factor bounds $0 \le A(t) < 1$ whenever $0 < a \le r(t)$. -/
theorem radialFactorProfile_mem_Ico {a : ℝ} (ha : 0 < a) {r : ℝ → ℝ} {t : ℝ} (hrt : a ≤ r t) :
    0 ≤ radialFactorProfile a r t ∧ radialFactorProfile a r t < 1 := by
  have hr_pos : 0 < r t := ha.trans_le hrt
  have hsqrt_ge : 1 ≤ √(1 + deriv r t ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (deriv r t)])
  have hden_ge : a ≤ r t * √(1 + deriv r t ^ 2) := by nlinarith
  have hden_pos : 0 < r t * √(1 + deriv r t ^ 2) := by positivity
  rw [radialFactorProfile_def]
  constructor
  · have hle : a / (r t * √(1 + deriv r t ^ 2)) ≤ 1 := (div_le_one hden_pos).mpr hden_ge
    linarith
  · have hpos : 0 < a / (r t * √(1 + deriv r t ^ 2)) := div_pos ha hden_pos
    linarith

/-- Positivity of `radialProfile r` on $B_\eta(0)$ when $\eta < a \le r$. -/
theorem radialProfile_pos_of_mem_ball {n : ℕ} {a η : ℝ} (hη_lt : η < a) {r : ℝ → ℝ}
    (hr : ∀ t ∈ Set.Ioo (-η) η, a ≤ r t) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :
    0 < radialProfile r x :=
  radialProfile_pos (lt_trans (norm_spatialPart_lt_of_mem_ball hx)
    (hη_lt.trans_le (hr _ (timeCoord_mem_Ioo_of_mem_ball hx))))

/-- Axial shift separation bound $|t - B(t_0)| \le a/2$ on $(-\eta, \eta)$ when $\eta \le a/8$
and $|t_0 - B(t_0)| \le a/4$. -/
theorem abs_sub_radialShiftProfile_le {a η : ℝ} (hη : η ≤ a / 8) {r : ℝ → ℝ}
    (hbound : ∀ t ∈ Set.Ioo (-η) η, a * |deriv r t| / √(1 + deriv r t ^ 2) ≤ a / 4)
    {t t₀ : ℝ} (ht : t ∈ Set.Ioo (-η) η) (ht₀ : t₀ ∈ Set.Ioo (-η) η) :
    |t - radialShiftProfile a r t₀| ≤ a / 2 := by
  have hsqrt_pos : 0 < √(1 + deriv r t₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : |t - t₀| ≤ a / 4 := by
    have : |t - t₀| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    linarith
  have h2 : |t₀ - radialShiftProfile a r t₀| ≤ a / 4 := by
    rw [radialShiftProfile_def, sub_add_cancel_left, abs_neg, abs_div, abs_mul,
      abs_of_pos hsqrt_pos]
    have ha_nn : 0 ≤ a := by linarith [ht₀.1, ht₀.2, hη]
    rw [abs_of_nonneg ha_nn]
    exact hbound t₀ ht₀
  calc
    |t - radialShiftProfile a r t₀|
        = |(t - t₀) + (t₀ - radialShiftProfile a r t₀)| := by ring_nf
    _ ≤ |t - t₀| + |t₀ - radialShiftProfile a r t₀| := abs_add_le _ _
    _ ≤ a / 4 + a / 4 := add_le_add h1 h2
    _ = a / 2 := by ring

/-- Closed-interval variant of `abs_sub_radialShiftProfile_le` on $[-\eta, \eta]$. -/
theorem abs_sub_radialShiftProfile_le_of_mem_Icc {a η : ℝ} (hη : η ≤ a / 8) {r : ℝ → ℝ}
    (hbound : ∀ t ∈ Set.Icc (-η) η, a * |deriv r t| / √(1 + deriv r t ^ 2) ≤ a / 4)
    {t t₀ : ℝ} (ht : t ∈ Set.Icc (-η) η) (ht₀ : t₀ ∈ Set.Icc (-η) η) :
    |t - radialShiftProfile a r t₀| ≤ a / 2 := by
  have hsqrt_pos : 0 < √(1 + deriv r t₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : |t - t₀| ≤ a / 4 := by
    have : |t - t₀| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    linarith
  have h2 : |t₀ - radialShiftProfile a r t₀| ≤ a / 4 := by
    rw [radialShiftProfile_def, sub_add_cancel_left, abs_neg, abs_div, abs_mul,
      abs_of_pos hsqrt_pos]
    have ha_nn : 0 ≤ a := by linarith [ht₀.1, ht₀.2, hη]
    rw [abs_of_nonneg ha_nn]
    exact hbound t₀ ht₀
  calc
    |t - radialShiftProfile a r t₀|
        = |(t - t₀) + (t₀ - radialShiftProfile a r t₀)| := by ring_nf
    _ ≤ |t - t₀| + |t₀ - radialShiftProfile a r t₀| := abs_add_le _ _
    _ ≤ a / 4 + a / 4 := add_le_add h1 h2
    _ = a / 2 := by ring

/-- Lower bound $3a^2/4 \le a^2 - (t - B(t_0))^2$ on $(-\eta, \eta)$. -/
theorem three_fourth_sq_le_sq_sub_radialShiftProfile {a η : ℝ} (hη : η ≤ a / 8) {r : ℝ → ℝ}
    (hbound : ∀ t ∈ Set.Ioo (-η) η, a * |deriv r t| / √(1 + deriv r t ^ 2) ≤ a / 4)
    {t t₀ : ℝ} (ht : t ∈ Set.Ioo (-η) η) (ht₀ : t₀ ∈ Set.Ioo (-η) η) :
    3 * a ^ 2 / 4 ≤ a ^ 2 - (t - radialShiftProfile a r t₀) ^ 2 := by
  have habs := abs_sub_radialShiftProfile_le hη hbound ht ht₀
  have hsq : (t - radialShiftProfile a r t₀) ^ 2 ≤ (a / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  linarith

/-- Spatial distance domination $|x' - A(t_0)x_0'| \le \sqrt{a^2 - (t - B(t_0))^2}$ on
$B_\eta(0)$. -/
theorem norm_spatialPart_sub_smul_le_sqrt {n : ℕ} {a η : ℝ} (ha : 0 < a) (hη : η ≤ a / 8)
    {r : ℝ → ℝ} (hr : ∀ t ∈ Set.Ioo (-η) η, a ≤ r t)
    (hbound : ∀ t ∈ Set.Ioo (-η) η, a * |deriv r t| / √(1 + deriv r t ^ 2) ≤ a / 4)
    {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η)
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :
    ‖spatialPart x - radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ ≤
      √(a ^ 2 - (timeCoord x - radialShiftProfile a r (timeCoord x₀)) ^ 2) := by
  have ht : timeCoord x ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hx
  have ht₀ : timeCoord x₀ ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hx₀
  have hA := radialFactorProfile_mem_Ico ha (hr _ ht₀)
  have hsp : ‖spatialPart x - radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ < a / 4 := by
    have h1 := norm_sub_le (spatialPart x)
      (radialFactorProfile a r (timeCoord x₀) • spatialPart x₀)
    have h2 : ‖radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg hA.1]
      nlinarith [(norm_spatialPart_lt_of_mem_ball hx₀).le, norm_nonneg (spatialPart x₀)]
    have h3 : ‖spatialPart x‖ < η := norm_spatialPart_lt_of_mem_ball hx
    linarith
  have hrad := three_fourth_sq_le_sq_sub_radialShiftProfile hη hbound ht ht₀
  refine Real.le_sqrt_of_sq_le ?_
  have hsq1 : ‖spatialPart x - radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ ^ 2 ≤
      (a / 4) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsp.le 2
  nlinarith

/-- Strict relativistic speed bound $|x - T_u(x_0)| < a$ for all $x, x_0 \in B_\eta(0)$. -/
theorem norm_sub_cNormalMap_radialProfile_lt {n : ℕ} (hn : 1 ≤ n) {a η : ℝ} (ha : 0 < a)
    (hη : η ≤ a / 8) {r : ℝ → ℝ} (hr_c1 : ContDiffOn ℝ 1 r (Set.Ioo (-η) η))
    (hr : ∀ t ∈ Set.Ioo (-η) η, a ≤ r t)
    (hbound : ∀ t ∈ Set.Ioo (-η) η, a * |deriv r t| / √(1 + deriv r t ^ 2) ≤ a / 4)
    {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η)
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :
    ‖x - cNormalMap a (radialProfile r) x₀‖ < a := by
  have ht : timeCoord x ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hx
  have ht₀ : timeCoord x₀ ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hx₀
  have hη_pos : 0 < η := (abs_nonneg (timeCoord x)).trans_lt (abs_timeCoord_lt_of_mem_ball hx)
  have hx₀_lt : ‖spatialPart x₀‖ < r (timeCoord x₀) :=
    (norm_spatialPart_lt_of_mem_ball hx₀).trans_le (by linarith [hr _ ht₀])
  have hr_diff : DifferentiableAt ℝ r (timeCoord x₀) :=
    (hr_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht₀)
  rw [cNormalMap_radialProfile hn a hx₀_lt hr_diff]
  have hsq : ‖x - joinCoords (radialFactorProfile a r (timeCoord x₀) • spatialPart x₀)
      (radialShiftProfile a r (timeCoord x₀))‖ ^ 2 =
      ‖spatialPart x - radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ ^ 2 +
        (timeCoord x - radialShiftProfile a r (timeCoord x₀)) ^ 2 := by
    rw [norm_sq_eq_spatialPart_add_timeCoord hn, spatialPart_sub, timeCoord_sub,
      spatialPart_joinCoords, timeCoord_joinCoords hn]
  have hA := radialFactorProfile_mem_Ico ha (hr _ ht₀)
  have hsp : ‖spatialPart x - radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ < a / 4 := by
    have h1 := norm_sub_le (spatialPart x)
      (radialFactorProfile a r (timeCoord x₀) • spatialPart x₀)
    have h2 : ‖radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg hA.1]
      nlinarith [(norm_spatialPart_lt_of_mem_ball hx₀).le, norm_nonneg (spatialPart x₀)]
    linarith [norm_spatialPart_lt_of_mem_ball hx]
  have htime := abs_sub_radialShiftProfile_le hη hbound ht ht₀
  have hsq_lt : ‖x - joinCoords (radialFactorProfile a r (timeCoord x₀) • spatialPart x₀)
      (radialShiftProfile a r (timeCoord x₀))‖ ^ 2 < a ^ 2 := by
    rw [hsq]
    have h1 : ‖spatialPart x - radialFactorProfile a r (timeCoord x₀) • spatialPart x₀‖ ^ 2 <
        (a / 4) ^ 2 :=
      pow_lt_pow_left₀ hsp (norm_nonneg _) two_ne_zero
    have h2 : (timeCoord x - radialShiftProfile a r (timeCoord x₀)) ^ 2 ≤ (a / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htime 2
    nlinarith [sq_pos_of_pos ha]
  nlinarith [norm_nonneg (x - joinCoords (radialFactorProfile a r (timeCoord x₀) • spatialPart x₀)
    (radialShiftProfile a r (timeCoord x₀)))]

/-- One-dimensional support inequality
$A(t_0) r(t_0) + \sqrt{a^2 - (t - B(t_0))^2} \le r(t)$ on $(-\eta, \eta)$. -/
theorem radialProfile_oneDim_support_le {a η : ℝ} (ha : 0 < a) (hη : η ≤ a / 8) {r : ℝ → ℝ}
    (hr_c1 : ContDiffOn ℝ 1 r (Set.Ioo (-η) η))
    (hr_mono : StrictMonoOn (deriv r) (Set.Ioo (-η) η))
    (hr : ∀ t ∈ Set.Ioo (-η) η, a ≤ r t)
    (hbound : ∀ t ∈ Set.Ioo (-η) η, a * |deriv r t| / √(1 + deriv r t ^ 2) ≤ a / 4)
    {t t₀ : ℝ} (ht : t ∈ Set.Ioo (-η) η) (ht₀ : t₀ ∈ Set.Ioo (-η) η) :
    radialFactorProfile a r t₀ * r t₀ + √(a ^ 2 - (t - radialShiftProfile a r t₀) ^ 2) ≤ r t := by
  set r₀ := r t₀
  set A₀ := radialFactorProfile a r t₀
  set B₀ := radialShiftProfile a r t₀
  set s₀ := deriv r t₀
  set q₀ := √(1 + s₀ ^ 2)
  have hr₀_pos : 0 < r₀ := ha.trans_le (hr t₀ ht₀)
  have hq₀_pos : 0 < q₀ := Real.sqrt_pos.mpr (by positivity)
  have hq₀_sq : q₀ ^ 2 = 1 + s₀ ^ 2 := Real.sq_sqrt (by positivity)
  let g : ℝ → ℝ := fun τ ↦ A₀ * r₀ + √(a ^ 2 - (τ - B₀) ^ 2)
  let g' : ℝ → ℝ := fun τ ↦ -(τ - B₀) / √(a ^ 2 - (τ - B₀) ^ 2)
  let h : ℝ → ℝ := fun τ ↦ r τ - g τ
  let h' : ℝ → ℝ := fun τ ↦ deriv r τ - g' τ
  have hw_pos : ∀ τ ∈ Set.Ioo (-η) η, 0 < a ^ 2 - (τ - B₀) ^ 2 := fun τ hτ ↦ by
    have := three_fourth_sq_le_sq_sub_radialShiftProfile hη hbound hτ ht₀
    linarith [sq_pos_of_pos ha]
  have hg_deriv : ∀ τ ∈ Set.Ioo (-η) η, HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have hwτ : HasDerivAt (fun x ↦ a ^ 2 - (x - B₀) ^ 2) (-2 * (τ - B₀)) τ := by
      have hx : HasDerivAt (fun x ↦ x - B₀) 1 τ := (hasDerivAt_id τ).sub_const B₀
      convert (hasDerivAt_const τ (a ^ 2)).sub (hx.pow 2) using 1
      simp only [Nat.add_one_sub_one, pow_one, mul_one, zero_sub]
      ring
    have hsq := hwτ.sqrt (hw_pos τ hτ).ne'
    convert (hasDerivAt_const τ (A₀ * r₀)).add hsq using 1
    simp only [g', zero_add]
    ring
  have hg'_deriv : ∀ τ ∈ Set.Ioo (-η) η,
      HasDerivAt g' (-a ^ 2 / ((a ^ 2 - (τ - B₀) ^ 2) * √(a ^ 2 - (τ - B₀) ^ 2))) τ :=
    fun τ hτ ↦ by
      have hwτ_pos : 0 < a ^ 2 - (τ - B₀) ^ 2 := hw_pos τ hτ
      have hsqrt_pos : 0 < √(a ^ 2 - (τ - B₀) ^ 2) := Real.sqrt_pos.mpr hwτ_pos
      have hwτ : HasDerivAt (fun x ↦ a ^ 2 - (x - B₀) ^ 2) (-2 * (τ - B₀)) τ := by
        have hx : HasDerivAt (fun x ↦ x - B₀) 1 τ := (hasDerivAt_id τ).sub_const B₀
        convert (hasDerivAt_const τ (a ^ 2)).sub (hx.pow 2) using 1
        simp only [Nat.add_one_sub_one, pow_one, mul_one, zero_sub]
        ring
      have hden : HasDerivAt (fun x ↦ √(a ^ 2 - (x - B₀) ^ 2)) (g' τ) τ := by
        convert hwτ.sqrt hwτ_pos.ne' using 1
        simp only [g']
        ring
      have hnum : HasDerivAt (fun x ↦ -(x - B₀)) (-1) τ :=
        ((hasDerivAt_id τ).sub_const B₀).neg
      convert hnum.div hden hsqrt_pos.ne' using 1
      have hsq : √(a ^ 2 - (τ - B₀) ^ 2) ^ 2 = a ^ 2 - (τ - B₀) ^ 2 :=
        Real.sq_sqrt hwτ_pos.le
      simp only [g']
      have hw_ne : a ^ 2 - (τ - B₀) ^ 2 ≠ 0 := hwτ_pos.ne'
      have hs_ne : √(a ^ 2 - (τ - B₀) ^ 2) ≠ 0 := hsqrt_pos.ne'
      field_simp [hw_ne, hs_ne]
      rw [hsq]
      ring
  have hg'_anti : StrictAntiOn g' (Set.Ioo (-η) η) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (-η) η) ?_ ?_
    · exact fun τ hτ ↦ (hg'_deriv τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Ioo] at hτ
      rw [(hg'_deriv τ hτ).deriv]
      have hwτ_pos : 0 < a ^ 2 - (τ - B₀) ^ 2 := hw_pos τ hτ
      have hsqrt_pos : 0 < √(a ^ 2 - (τ - B₀) ^ 2) := Real.sqrt_pos.mpr hwτ_pos
      exact div_neg_of_neg_of_pos (by linarith [sq_pos_of_pos ha]) (mul_pos hwτ_pos hsqrt_pos)
  have hh'_mono : StrictMonoOn h' (Set.Ioo (-η) η) := by
    intro x hx y hy hxy
    dsimp only [h']
    linarith [hr_mono hx hy hxy, hg'_anti hx hy hxy]
  have hh_deriv : ∀ τ ∈ Set.Ioo (-η) η, HasDerivAt h (h' τ) τ := fun τ hτ ↦ by
    have hrτ : DifferentiableAt ℝ r τ :=
      (hr_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hτ)
    exact hrτ.hasDerivAt.sub (hg_deriv τ hτ)
  have ht₀_sub : t₀ - B₀ = -(a * s₀ / q₀) := by
    simp only [B₀, radialShiftProfile_def, s₀, q₀]
    ring
  have hrad₀ : a ^ 2 - (t₀ - B₀) ^ 2 = (a / q₀) ^ 2 := by
    rw [ht₀_sub]
    have hq_ne : q₀ ≠ 0 := hq₀_pos.ne'
    field_simp [hq_ne]
    rw [hq₀_sq]
    ring
  have hsqrt₀ : √(a ^ 2 - (t₀ - B₀) ^ 2) = a / q₀ := by
    rw [hrad₀, Real.sqrt_sq (div_pos ha hq₀_pos).le]
  have hh_zero : h t₀ = 0 := by
    dsimp only [h, g]
    rw [hsqrt₀]
    have hAr : A₀ * r₀ = r₀ - a / q₀ := by
      dsimp only [A₀, s₀, q₀]
      rw [radialFactorProfile_def]
      change (1 - a / (r₀ * q₀)) * r₀ = r₀ - a / q₀
      have hr_ne : r₀ ≠ 0 := hr₀_pos.ne'
      have hq_ne : q₀ ≠ 0 := hq₀_pos.ne'
      field_simp [hr_ne, hq_ne]
    rw [hAr]
    ring
  have hh'_zero : h' t₀ = 0 := by
    dsimp only [h', g']
    rw [hsqrt₀, ht₀_sub]
    have ha_ne : a ≠ 0 := ha.ne'
    have hq_ne : q₀ ≠ 0 := hq₀_pos.ne'
    field_simp [ha_ne, hq_ne]
    ring
  change g t ≤ r t
  suffices 0 ≤ h t by dsimp only [h] at this; linarith
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Set.Icc t t₀ ⊆ Set.Ioo (-η) η := fun τ hτ ↦
      ⟨lt_of_lt_of_le ht.1 hτ.1, lt_of_le_of_lt hτ.2 ht₀.2⟩
    have hcont : ContinuousOn h (Set.Icc t t₀) := fun τ hτ ↦
      (hh_deriv τ (hsub hτ)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope h h' hlt hcont
      (fun τ hτ ↦ hh_deriv τ (hsub (Set.Ioo_subset_Icc_self hτ)))
    have hhc : h' c < 0 := by
      rw [← hh'_zero]
      exact hh'_mono (hsub (Set.Ioo_subset_Icc_self hc)) ht₀ hc.2
    have hden : 0 < t₀ - t := sub_pos.mpr hlt
    rw [hh_zero, zero_sub, eq_div_iff hden.ne'] at hc_slope
    nlinarith
  · rw [hh_zero]
  · have hsub : Set.Icc t₀ t ⊆ Set.Ioo (-η) η := fun τ hτ ↦
      ⟨lt_of_lt_of_le ht₀.1 hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    have hcont : ContinuousOn h (Set.Icc t₀ t) := fun τ hτ ↦
      (hh_deriv τ (hsub hτ)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope h h' hgt hcont
      (fun τ hτ ↦ hh_deriv τ (hsub (Set.Ioo_subset_Icc_self hτ)))
    have hhc : 0 < h' c := by
      rw [← hh'_zero]
      exact hh'_mono ht₀ (hsub (Set.Ioo_subset_Icc_self hc)) hc.1
    have hden : 0 < t - t₀ := sub_pos.mpr hgt
    rw [hh_zero, sub_zero, eq_div_iff hden.ne'] at hc_slope
    nlinarith

/-- Full $c$-convexity of the radial profile `radialProfile r` on $B_\eta(0)$ from 1D derivative
monotonicity and radius bounds. -/
theorem isCConvexOn_radialProfile {n : ℕ} (hn : 1 ≤ n) {a η : ℝ} (ha : 0 < a) (hη : η ≤ a / 8)
    {r : ℝ → ℝ} (hr_c1 : ContDiffOn ℝ 1 r (Set.Ioo (-η) η))
    (hr_mono : StrictMonoOn (deriv r) (Set.Ioo (-η) η))
    (hr : ∀ t ∈ Set.Ioo (-η) η, a ≤ r t)
    (hbound : ∀ t ∈ Set.Ioo (-η) η, a * |deriv r t| / √(1 + deriv r t ^ 2) ≤ a / 4) :
    IsCConvexOn a (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) (radialProfile r) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η
  have hη_lt : η < a := by linarith
  have hcont : ContinuousOn (radialProfile r) B :=
    (contDiffOn_radialProfile_ball hr_c1 fun t ht ↦ hη_lt.le.trans (hr t ht)).continuousOn
  rw [isCConvexOn_def]
  refine ⟨hcont.lowerSemicontinuousOn, fun x₀ hx₀ ↦ ?_⟩
  let y₀ := cNormalMap a (radialProfile r) x₀
  have ht₀ : timeCoord x₀ ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hx₀
  have hr₀_ge : a ≤ r (timeCoord x₀) := hr _ ht₀
  have hr₀_pos : 0 < r (timeCoord x₀) := ha.trans_le hr₀_ge
  have hx₀_lt : ‖spatialPart x₀‖ < r (timeCoord x₀) :=
    lt_trans (norm_spatialPart_lt_of_mem_ball hx₀) (hη_lt.trans_le hr₀_ge)
  have hu₀_pos : 0 < radialProfile r x₀ := radialProfile_pos hx₀_lt
  have hr₀_diff : DifferentiableAt ℝ r (timeCoord x₀) :=
    (hr_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht₀)
  have hy₀_eq : y₀ = joinCoords (radialFactorProfile a r (timeCoord x₀) • spatialPart x₀)
      (radialShiftProfile a r (timeCoord x₀)) :=
    cNormalMap_radialProfile hn a hx₀_lt hr₀_diff
  have hlt₀ : ‖x₀ - y₀‖ < a :=
    norm_sub_cNormalMap_radialProfile_lt hn ha hη hr_c1 hr hbound hx₀ hx₀
  let b : ℝ := radialProfile r x₀ - √(a ^ 2 - ‖x₀ - y₀‖ ^ 2)
  refine ⟨fun x ↦ relativisticCost a x y₀ + (b : EReal), ?_⟩
  rw [isCSupportAt_def]
  refine ⟨?_, fun x hx ↦ ?_, ?_⟩
  · exact (isCLinear_def _ _).mpr ⟨y₀, b, fun _ ↦ rfl⟩
  · have hlt_x : ‖x - y₀‖ < a :=
      norm_sub_cNormalMap_radialProfile_lt hn ha hη hr_c1 hr hbound hx hx₀
    rw [relativisticCost_of_lt hlt_x, ← EReal.coe_add, EReal.coe_le_coe_iff]
    set t := timeCoord x
    set t₀ := timeCoord x₀
    set r₀ := r t₀
    set A₀ := radialFactorProfile a r t₀
    set B₀ := radialShiftProfile a r t₀
    set s₀ := deriv r t₀
    set q₀ := √(1 + s₀ ^ 2)
    have ht : t ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hx
    have hA₀ := radialFactorProfile_mem_Ico ha hr₀_ge
    have hq₀_pos : 0 < q₀ := Real.sqrt_pos.mpr (by positivity)
    have hq₀_sq : q₀ ^ 2 = 1 + s₀ ^ 2 := Real.sq_sqrt (by positivity)
    have h_cost₀ : √(a ^ 2 - ‖x₀ - y₀‖ ^ 2) = (1 - A₀) * radialProfile r x₀ := by
      have hdiff_xy : x₀ - y₀ = joinCoords ((1 - A₀) • spatialPart x₀) (t₀ - B₀) := by
        rw [hy₀_eq]
        conv_lhs =>
          lhs
          rw [← joinCoords_spatialPart_timeCoord hn x₀]
        rw [← joinCoords_sub, sub_smul, one_smul]
      have hsq_xy : a ^ 2 - ‖x₀ - y₀‖ ^ 2 = ((1 - A₀) * radialProfile r x₀) ^ 2 := by
        rw [hdiff_xy, norm_sq_joinCoords hn, norm_smul, Real.norm_of_nonneg (by linarith [hA₀.2]),
          mul_pow, mul_pow, radialProfile_sq hx₀_lt.le]
        have h1A : 1 - A₀ = a / (r₀ * q₀) := by
          dsimp only [A₀, r₀, s₀, q₀]
          rw [radialFactorProfile_def]
          ring
        have htB : t₀ - B₀ = -(a * s₀ / q₀) := by
          dsimp only [B₀, s₀, q₀]
          rw [radialShiftProfile_def]
          ring
        rw [h1A, htB]
        have hr_ne : r₀ ≠ 0 := hr₀_pos.ne'
        have hq_ne : q₀ ≠ 0 := hq₀_pos.ne'
        field_simp [hr_ne, hq_ne]
        rw [hq₀_sq]
        ring
      rw [hsq_xy, Real.sqrt_sq (mul_nonneg (by linarith [hA₀.2]) hu₀_pos.le)]
    have hb_eq : b = √((A₀ * r₀) ^ 2 - ‖A₀ • spatialPart x₀‖ ^ 2) := by
      have hb1 : b = A₀ * radialProfile r x₀ := by
        dsimp only [b]
        rw [h_cost₀]
        ring
      have hb_nn : 0 ≤ b := by
        rw [hb1]
        exact mul_nonneg hA₀.1 hu₀_pos.le
      rw [← Real.sqrt_sq hb_nn]
      congr 1
      rw [hb1, mul_pow, radialProfile_sq hx₀_lt.le, norm_smul, Real.norm_of_nonneg hA₀.1, mul_pow]
      dsimp only [A₀, r₀, t₀]
      ring
    have hcost_x : √(a ^ 2 - ‖x - y₀‖ ^ 2) =
        √((√(a ^ 2 - (t - B₀) ^ 2)) ^ 2 - ‖spatialPart x - A₀ • spatialPart x₀‖ ^ 2) := by
      have hdiff_x : x - y₀ = joinCoords (spatialPart x - A₀ • spatialPart x₀) (t - B₀) := by
        rw [hy₀_eq]
        conv_lhs =>
          lhs
          rw [← joinCoords_spatialPart_timeCoord hn x]
        rw [← joinCoords_sub]
      have hrad_nn : 0 ≤ a ^ 2 - (t - B₀) ^ 2 := by
        have := three_fourth_sq_le_sq_sub_radialShiftProfile hη hbound ht ht₀
        linarith [sq_nonneg a]
      rw [hdiff_x, norm_sq_joinCoords hn, Real.sq_sqrt hrad_nn]
      ring_nf
    have h_lorentz := sqrt_add_sq_sub_norm_add_sq_ge_of_nonneg
      (p := A₀ * r₀) (q := √(a ^ 2 - (t - B₀) ^ 2))
      (mul_nonneg hA₀.1 hr₀_pos.le) (Real.sqrt_nonneg _)
      (v := A₀ • spatialPart x₀) (w := spatialPart x - A₀ • spatialPart x₀)
      (by
        rw [norm_smul, Real.norm_of_nonneg hA₀.1]
        exact mul_le_mul_of_nonneg_left hx₀_lt.le hA₀.1)
      (norm_spatialPart_sub_smul_le_sqrt ha hη hr hbound hx hx₀)
    have h1d := radialProfile_oneDim_support_le ha hη hr_c1 hr_mono hr hbound ht ht₀
    have hadd_sp : A₀ • spatialPart x₀ + (spatialPart x - A₀ • spatialPart x₀) = spatialPart x :=
      add_sub_cancel _ _
    rw [hadd_sp] at h_lorentz
    have hmon_r : √((A₀ * r₀ + √(a ^ 2 - (t - B₀) ^ 2)) ^ 2 - ‖spatialPart x‖ ^ 2) ≤
        radialProfile r x := by
      rw [radialProfile_def]
      refine Real.sqrt_le_sqrt ?_
      have hpq_nn : 0 ≤ A₀ * r₀ + √(a ^ 2 - (t - B₀) ^ 2) :=
        add_nonneg (mul_nonneg hA₀.1 hr₀_pos.le) (Real.sqrt_nonneg _)
      nlinarith
    linarith [hb_eq, hcost_x, h_lorentz, hmon_r]
  · rw [relativisticCost_of_lt hlt₀, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp only [b]
    ring

/-! ### Reparametrized Borel Slicing Engine -/

/-- Reparametrized Borel pushforward volume engine: if a map $\Phi$ on $B_\eta(0) \subset
\mathbb{R}^n$ ($n \ge 2$) agrees with $(x', \tau(s)) \mapsto (\mathcal{A}(s)x', \mathcal{B}(s))$
satisfying $\mathcal{A}(s)^{n-1}\mathcal{B}'(s) = \lambda \tau'(s)$, then
$|\Phi(E)| = \lambda |E|$ for every Borel set $E \subseteq B_\eta(0)$. -/
theorem volume_image_reparametrized_eq {n : ℕ} (hn : 2 ≤ n) {lam η s_min s_max : ℝ}
    (hlam : 0 < lam) {τ 𝒜 ℬ : ℝ → ℝ}
    (hτ_c1 : ContDiffOn ℝ 1 τ (Set.Ioo s_min s_max))
    (hℬ_c1 : ContDiffOn ℝ 1 ℬ (Set.Ioo s_min s_max))
    (h𝒜_cont : ContinuousOn 𝒜 (Set.Ioo s_min s_max))
    (hτ_mono : StrictMonoOn τ (Set.Ioo s_min s_max))
    (hτ_img : τ '' Set.Ioo s_min s_max = Set.Ioo (-η) η)
    (hℬ_mono : StrictMonoOn ℬ (Set.Ioo s_min s_max))
    (hℬ_deriv : ∀ s ∈ Set.Ioo s_min s_max, 0 < deriv ℬ s)
    (h𝒜_nonneg : ∀ s ∈ Set.Ioo s_min s_max, 0 ≤ 𝒜 s)
    (hZ_count : {s ∈ Set.Ioo s_min s_max | 𝒜 s = 0}.Countable)
    (h_ode : ∀ s ∈ Set.Ioo s_min s_max, 𝒜 s ^ (n - 1) * deriv ℬ s = lam * deriv τ s)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ s ∈ Set.Ioo s_min s_max, ∀ x' : EuclideanSpace ℝ (Fin (n - 1)),
      joinCoords x' (τ s) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η →
        Φ (joinCoords x' (τ s)) = joinCoords (𝒜 s • x') (ℬ s))
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE_sub : E ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η)
    (hE_meas : MeasurableSet E) :
    MeasureTheory.volume (Φ '' E) = ENNReal.ofReal lam * MeasureTheory.volume E := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ n - 1 := by omega
  let J : Set ℝ := Set.Ioo s_min s_max
  let Z : Set ℝ := {s ∈ J | 𝒜 s = 0}
  let J₁ : Set ℝ := J \ Z
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ joinCoords (spatialPart y) (τ (timeCoord y))
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ joinCoords (𝒜 (timeCoord y) • spatialPart y) (ℬ (timeCoord y))
  let U : Set (EuclideanSpace ℝ (Fin n)) := timeCoord ⁻¹' J
  let S : Set (EuclideanSpace ℝ (Fin n)) := U ∩ T ⁻¹' E
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := S ∩ timeCoord ⁻¹' Z
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := S \ timeCoord ⁻¹' Z
  have hJ_meas : MeasurableSet J := measurableSet_Ioo
  have hZ_meas : MeasurableSet Z := hZ_count.measurableSet
  have hJ₁_meas : MeasurableSet J₁ := hJ_meas.diff hZ_meas
  have hU_open : IsOpen U := isOpen_Ioo.preimage (contDiff_timeCoord (n := n) (k := ∞)).continuous
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hT_cont : ContinuousOn T U := by
    have hτ_comp : ContinuousOn (fun y ↦ τ (timeCoord y)) U :=
      hτ_c1.continuousOn.comp (contDiff_timeCoord (n := n) (k := ∞)).continuous.continuousOn
        (fun _ hy ↦ hy)
    exact (contDiff_joinCoords (n := n) (k := ∞)).continuous.comp_continuousOn
      ((contDiff_spatialPart (n := n) (k := ∞)).continuous.continuousOn.prodMk hτ_comp)
  have hS_meas : MeasurableSet S := by
    have hcont_res : Continuous (U.domRestrict T) :=
      continuousOn_iff_continuous_domRestrict.mp hT_cont
    have hpre : MeasurableSet ((U.domRestrict T) ⁻¹' E) := hcont_res.measurable hE_meas
    have himg : MeasurableSet (Subtype.val '' ((U.domRestrict T) ⁻¹' E)) :=
      (MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.mpr hpre
    convert himg using 1
    ext y
    simp only [S, U, mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right, domRestrict_apply]
    exact ⟨fun ⟨hyU, hyE⟩ ↦ ⟨hyU, hyE⟩, fun ⟨hyU, hyE⟩ ↦ ⟨hyU, hyE⟩⟩
  have hS₁_meas : MeasurableSet S₁ :=
    hS_meas.diff (hZ_meas.preimage (contDiff_timeCoord (n := n) (k := ∞)).continuous.measurable)
  have hTS : T '' S = E := by
    ext x
    constructor
    · rintro ⟨y, ⟨_, hyE⟩, rfl⟩
      exact hyE
    · intro hxE
      have ht_mem : timeCoord x ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball (hE_sub hxE)
      rw [← hτ_img] at ht_mem
      rcases ht_mem with ⟨s, hsJ, hτs⟩
      refine ⟨joinCoords (spatialPart x) s, ⟨?_, ?_⟩, ?_⟩
      · simpa [U, J, timeCoord_joinCoords hn1] using hsJ
      · simp [T, spatialPart_joinCoords, timeCoord_joinCoords hn1, hτs,
          joinCoords_spatialPart_timeCoord hn1, hxE]
      · simp [T, spatialPart_joinCoords, timeCoord_joinCoords hn1, hτs,
          joinCoords_spatialPart_timeCoord hn1]
  have hΦE_eq : Φ '' E = H '' S := by
    rw [← hTS, ← image_comp]
    refine image_congr fun y hy ↦ ?_
    have hyU : timeCoord y ∈ J := hy.1
    have hyE : T y ∈ E := hy.2
    have hT_mem : joinCoords (spatialPart y) (τ (timeCoord y)) ∈ B := hE_sub hyE
    exact hΦ (timeCoord y) hyU (spatialPart y) hT_mem
  have hS_union : S = S₀ ∪ S₁ := (inter_union_sdiff S (timeCoord ⁻¹' Z)).symm
  have hH_cont : ContinuousOn H S₁ := by
    have hsub : S₁ ⊆ U := sdiff_subset.trans inter_subset_left
    have h𝒜_comp : ContinuousOn (fun y ↦ 𝒜 (timeCoord y)) U :=
      h𝒜_cont.comp (contDiff_timeCoord (n := n) (k := ∞)).continuous.continuousOn (fun _ hy ↦ hy)
    have hℬ_comp : ContinuousOn (fun y ↦ ℬ (timeCoord y)) U :=
      hℬ_c1.continuousOn.comp (contDiff_timeCoord (n := n) (k := ∞)).continuous.continuousOn
        (fun _ hy ↦ hy)
    have hsmul : ContinuousOn (fun y ↦ 𝒜 (timeCoord y) • spatialPart y) U :=
      h𝒜_comp.smul (contDiff_spatialPart (n := n) (k := ∞)).continuous.continuousOn
    exact ((contDiff_joinCoords (n := n) (k := ∞)).continuous.comp_continuousOn
      (hsmul.prodMk hℬ_comp)).mono hsub
  have hH_inj : InjOn H S₁ := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁J : timeCoord y₁ ∈ J := hy₁.1.1
    have hy₂J : timeCoord y₂ ∈ J := hy₂.1.1
    have hℬ_eq : ℬ (timeCoord y₁) = ℬ (timeCoord y₂) := by
      have := congrArg timeCoord heq
      simpa [H, timeCoord_joinCoords hn1] using this
    have ht_eq : timeCoord y₁ = timeCoord y₂ := hℬ_mono.injOn hy₁J hy₂J hℬ_eq
    have h𝒜_ne : 𝒜 (timeCoord y₁) ≠ 0 := fun h0 ↦ hy₁.2 ⟨hy₁J, h0⟩
    have hsp_eq : spatialPart y₁ = spatialPart y₂ := by
      have hsp := congrArg spatialPart heq
      simp only [H, spatialPart_joinCoords, ht_eq] at hsp
      have h𝒜_ne₂ : 𝒜 (timeCoord y₂) ≠ 0 := ht_eq ▸ h𝒜_ne
      rw [← inv_smul_smul₀ h𝒜_ne₂ (spatialPart y₁), hsp, inv_smul_smul₀ h𝒜_ne₂]
    rw [← joinCoords_spatialPart_timeCoord hn1 y₁, ← joinCoords_spatialPart_timeCoord hn1 y₂,
      ht_eq, hsp_eq]
  have hHS₁_meas : MeasurableSet (H '' S₁) :=
    hS₁_meas.image_of_continuousOn_injOn hH_cont hH_inj
  have hHS₀_null : volume (H '' S₀) = 0 := by
    have hsub : H '' S₀ ⊆ (fun s ↦ joinCoords (0 : EuclideanSpace ℝ (Fin (n - 1))) (ℬ s)) '' Z := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨timeCoord y, hy.2, ?_⟩
      have h𝒜0 : 𝒜 (timeCoord y) = 0 := hy.2.2
      simp [H, h𝒜0]
    have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa [finrank_euclideanSpace] using (by omega : 0 < n)
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hfin
    exact measure_mono_null hsub ((hZ_count.image _).measure_zero volume)
  have hvol_ΦE : volume (Φ '' E) = volume (H '' S₁) := by
    rw [hΦE_eq, hS_union, image_union]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hHS₀_null, zero_add]))
      (measure_mono subset_union_right)
  have hslice_H : ∀ s ∈ J₁,
      {y' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords y' (ℬ s) ∈ H '' S₁} =
        (𝒜 s • ·) '' {x' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords x' (τ s) ∈ E} := by
    intro s hsJ₁
    ext y'
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨y, hyS₁, hy_eq⟩
      have hℬ_eq : ℬ (timeCoord y) = ℬ s := by
        have := congrArg timeCoord hy_eq
        simpa [H, timeCoord_joinCoords hn1] using this
      have hts : timeCoord y = s := hℬ_mono.injOn hyS₁.1.1 hsJ₁.1 hℬ_eq
      have hy'_eq : 𝒜 s • spatialPart y = y' := by
        have := congrArg spatialPart hy_eq
        simpa [H, spatialPart_joinCoords, hts] using this
      refine ⟨spatialPart y, ?_, hy'_eq⟩
      have hy_eq_j : joinCoords (spatialPart y) s = y := by
        rw [← hts, joinCoords_spatialPart_timeCoord hn1]
      have hyE := hyS₁.1.2
      simpa [T, hts] using hyE
    · rintro ⟨x', hx'E, rfl⟩
      refine ⟨joinCoords x' s, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp [U, timeCoord_joinCoords hn1, hsJ₁.1]
      · simpa [T, spatialPart_joinCoords, timeCoord_joinCoords hn1] using hx'E
      · simp [mem_preimage, timeCoord_joinCoords hn1, hsJ₁.2]
      · simp [H, spatialPart_joinCoords, timeCoord_joinCoords hn1]
  have hvol_slice_H : ∀ w ∉ ℬ '' J₁,
      {y' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords y' w ∈ H '' S₁} = ∅ := by
    intro w hw
    ext y'
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨y, hyS₁, hy_eq⟩
    apply hw
    refine ⟨timeCoord y, ⟨hyS₁.1.1, hyS₁.2⟩, ?_⟩
    have := congrArg timeCoord hy_eq
    simpa [H, timeCoord_joinCoords hn1] using this
  have hℬJ₁_meas : MeasurableSet (ℬ '' J₁) :=
    hJ₁_meas.image_of_monotoneOn (hℬ_mono.monotoneOn.mono sdiff_subset)
  have hℬ_deriv_within : ∀ s ∈ J₁, HasDerivWithinAt ℬ (deriv ℬ s) J₁ s := fun s hs ↦
    ((hℬ_c1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hs.1)).hasDerivAt.hasDerivWithinAt
  have hτ_deriv_within : ∀ s ∈ J, HasDerivWithinAt τ (deriv τ s) J s := fun s hs ↦
    ((hτ_c1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt.hasDerivWithinAt
  have hlhs : volume (Φ '' E) =
      ∫⁻ s in J₁, ENNReal.ofReal (𝒜 s ^ (n - 1) * deriv ℬ s) *
        volume {x' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords x' (τ s) ∈ E} := by
    rw [hvol_ΦE, volume_eq_lintegral_timeSlice hn1 hHS₁_meas,
      ← lintegral_add_compl _ hℬJ₁_meas,
      setLIntegral_eq_zero hℬJ₁_meas.compl (fun w hw ↦ by
        change volume {y' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords y' w ∈ H '' S₁} = 0
        rw [hvol_slice_H w hw, measure_empty]),
      add_zero,
      lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hJ₁_meas hℬ_deriv_within
        (hℬ_mono.monotoneOn.mono sdiff_subset)]
    refine setLIntegral_congr_fun hJ₁_meas fun s hs ↦ ?_
    rw [hslice_H s hs, volume_smul_image_of_nonneg hm1 (h𝒜_nonneg s hs.1),
      ← mul_assoc, ← ENNReal.ofReal_mul (hℬ_deriv s hs.1).le, mul_comm (deriv ℬ s)]
  have hJ₁_ae : (J₁ : Set ℝ) =ᵐ[volume] J := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have : J₁ \ J = ∅ := by ext s; simp [J₁]
      simp [this]
    · have : J \ J₁ ⊆ Z := fun s ⟨hsJ, hns⟩ ↦ by
        by_contra hnz
        exact hns ⟨hsJ, hnz⟩
      exact measure_mono_null this (hZ_count.measure_zero volume)
  have hrhs : ENNReal.ofReal lam * volume E =
      ∫⁻ s in J, ENNReal.ofReal (lam * deriv τ s) *
        volume {x' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords x' (τ s) ∈ E} := by
    rw [volume_eq_lintegral_timeSlice hn1 hE_meas]
    have hτJ_meas : MeasurableSet (τ '' J) := by rw [hτ_img]; exact measurableSet_Ioo
    have hslice_E_empty : ∀ t ∉ τ '' J,
        {x' : EuclideanSpace ℝ (Fin (n - 1)) | joinCoords x' t ∈ E} = ∅ := by
      intro t ht
      ext x'
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx'
      apply ht
      rw [hτ_img]
      have ht' := timeCoord_mem_Ioo_of_mem_ball (hE_sub hx')
      simpa [timeCoord_joinCoords hn1] using ht'
    rw [← lintegral_add_compl _ hτJ_meas,
      setLIntegral_eq_zero hτJ_meas.compl (fun t ht ↦ by simp [hslice_E_empty t ht]),
      add_zero,
      lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hJ_meas hτ_deriv_within
        hτ_mono.monotoneOn,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hJ_meas fun s hs ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le]
  rw [hlhs, hrhs, setLIntegral_congr hJ₁_ae]
  refine setLIntegral_congr_fun hJ_meas fun s hs ↦ ?_
  rw [h_ode s hs]

/-! ### Gradient Hölder Regularity Engine and Uniform $C^0$ Convergence -/

private theorem norm_le_const_mul_rpow_of_le {d M α : ℝ} (hd0 : 0 ≤ d) (hdM : d ≤ M)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    d ≤ M ^ (1 - α) * d ^ α := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · simp [hα0.ne']
  · calc
      d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ = d ^ ((1 - α) + α) := by ring_nf
      _ = d ^ (1 - α) * d ^ α := Real.rpow_add hd_pos _ _
      _ ≤ M ^ (1 - α) * d ^ α := by
        gcongr

/-- Positive $C^{1,\alpha}$ gradient Hölder regularity engine for `radialProfile r` on $B_\eta(0)$
from $C^1$ regularity, compactness bounds on $[-\eta, \eta]$, $a \le r$, and $\alpha$-Hölder
continuity of $\dot{r}$ on $[-\eta, \eta]$. -/
theorem isC1HolderOn_radialProfile {n : ℕ} (hn : 1 ≤ n) {a η α : ℝ} (hη_pos : 0 < η)
    (hη_lt : η < a) (hα_pos : 0 < α) (hα_le : α ≤ 1) {r : ℝ → ℝ}
    (hr_c1 : ContDiffOn ℝ 1 r (Set.Ioo (-η) η))
    (hr_cont : ContinuousOn r (Set.Icc (-η) η))
    (hdr_cont : ContinuousOn (deriv r) (Set.Icc (-η) η))
    (hr_lower : ∀ t ∈ Set.Icc (-η) η, a ≤ r t)
    (hdr_holder : ∃ C_s ≥ 0, ∀ t₁ ∈ Set.Icc (-η) η, ∀ t₂ ∈ Set.Icc (-η) η,
      |deriv r t₁ - deriv r t₂| ≤ C_s * |t₁ - t₂| ^ α) :
    IsC1HolderOn α (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) (radialProfile r) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η
  have hc1_u : ContDiffOn ℝ 1 (radialProfile r) B :=
    contDiffOn_radialProfile_ball hr_c1 fun t ht ↦
      hη_lt.le.trans (hr_lower t (Ioo_subset_Icc_self ht))
  rw [isC1HolderOn_def]
  refine ⟨hc1_u, ?_⟩
  rcases hdr_holder with ⟨C_s, hC_s, hs_hold⟩
  obtain ⟨M_r_raw, hM_r_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
  obtain ⟨M_s_raw, hM_s_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hdr_cont
  let M_r : ℝ := max M_r_raw a
  let M_s : ℝ := max M_s_raw 0
  have hM_r_ge : ∀ t ∈ Set.Icc (-η) η, r t ≤ M_r := fun t ht ↦
    (le_abs_self (r t)).trans ((hM_r_raw t ht).trans (le_max_left _ _))
  have hM_s_ge : ∀ t ∈ Set.Icc (-η) η, |deriv r t| ≤ M_s := fun t ht ↦
    (hM_s_raw t ht).trans (le_max_left _ _)
  have hM_r_nonneg : 0 ≤ M_r := le_trans (by linarith) (le_max_right M_r_raw a)
  have hM_s_nonneg : 0 ≤ M_s := le_max_right M_s_raw 0
  have hr_lip : ∀ t₁ ∈ Set.Ioo (-η) η, ∀ t₂ ∈ Set.Ioo (-η) η, |r t₁ - r t₂| ≤ M_s * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hsub : Set.Icc t₁ t₂ ⊆ Set.Ioo (-η) η := fun τ hτ ↦
        ⟨lt_of_lt_of_le ht₁.1 hτ.1, lt_of_le_of_lt hτ.2 ht₂.2⟩
      have hcont : ContinuousOn r (Set.Icc t₁ t₂) := hr_cont.mono (hsub.trans Ioo_subset_Icc_self)
      have hdiff : ∀ τ ∈ Set.Ioo t₁ t₂, HasDerivAt r (deriv r τ) τ := fun τ hτ ↦
        ((hr_c1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds (hsub (Ioo_subset_Icc_self hτ)))).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope r (deriv r) hlt hcont hdiff
      have hc_bound := hM_s_ge c (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hc)))
      have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
      rw [eq_div_iff hpos.ne'] at hslope
      rw [abs_sub_comm (r t₁) (r t₂), abs_sub_comm t₁ t₂, abs_of_pos hpos]
      have h1 : |r t₂ - r t₁| = |deriv r c| * (t₂ - t₁) := by
        rw [← hslope, abs_mul, abs_of_pos hpos]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hc_bound hpos.le
    · simp
    · have hsub : Set.Icc t₂ t₁ ⊆ Set.Ioo (-η) η := fun τ hτ ↦
        ⟨lt_of_lt_of_le ht₂.1 hτ.1, lt_of_le_of_lt hτ.2 ht₁.2⟩
      have hcont : ContinuousOn r (Set.Icc t₂ t₁) := hr_cont.mono (hsub.trans Ioo_subset_Icc_self)
      have hdiff : ∀ τ ∈ Set.Ioo t₂ t₁, HasDerivAt r (deriv r τ) τ := fun τ hτ ↦
        ((hr_c1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds (hsub (Ioo_subset_Icc_self hτ)))).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope r (deriv r) hgt hcont hdiff
      have hc_bound := hM_s_ge c (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hc)))
      have hpos : 0 < t₁ - t₂ := sub_pos.mpr hgt
      rw [eq_div_iff hpos.ne'] at hslope
      rw [abs_of_pos hpos]
      have h1 : |r t₁ - r t₂| = |deriv r c| * (t₁ - t₂) := by
        rw [← hslope, abs_mul, abs_of_pos hpos]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hc_bound hpos.le
  let c₀ : ℝ := √(a ^ 2 - η ^ 2)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by nlinarith)
  have hu_ge : ∀ x ∈ B, c₀ ≤ radialProfile r x := fun x hx ↦ by
    have ht := timeCoord_mem_Ioo_of_mem_ball hx
    have hsp := norm_spatialPart_lt_of_mem_ball hx
    have hrt := hr_lower _ (Ioo_subset_Icc_self ht)
    rw [radialProfile_def]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [norm_nonneg (spatialPart x)]
  let L_u : ℝ := (M_r * M_s + η) / c₀
  have hL_u_nonneg : 0 ≤ L_u := by positivity
  have hu_lip : ∀ x ∈ B, ∀ y ∈ B, |radialProfile r x - radialProfile r y| ≤ L_u * ‖x - y‖ := by
    intro x hx y hy
    have htx := timeCoord_mem_Ioo_of_mem_ball hx
    have hty := timeCoord_mem_Ioo_of_mem_ball hy
    have hspx := norm_spatialPart_lt_of_mem_ball hx
    have hspy := norm_spatialPart_lt_of_mem_ball hy
    have hrx_ge := hr_lower _ (Ioo_subset_Icc_self htx)
    have hry_ge := hr_lower _ (Ioo_subset_Icc_self hty)
    have hrx_le := hM_r_ge _ (Ioo_subset_Icc_self htx)
    have hry_le := hM_r_ge _ (Ioo_subset_Icc_self hty)
    have hux := hu_ge x hx
    have huy := hu_ge y hy
    have hu_sum : 2 * c₀ ≤ radialProfile r x + radialProfile r y := by linarith
    have hu_sq_diff : |radialProfile r x ^ 2 - radialProfile r y ^ 2| ≤
        2 * (M_r * M_s + η) * ‖x - y‖ := by
      rw [radialProfile_sq (hspx.le.trans (hη_lt.le.trans hrx_ge)),
        radialProfile_sq (hspy.le.trans (hη_lt.le.trans hry_ge))]
      have hdiff_eq : r (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2 -
          (r (timeCoord y) ^ 2 - ‖spatialPart y‖ ^ 2) =
          (r (timeCoord x) + r (timeCoord y)) * (r (timeCoord x) - r (timeCoord y)) -
            (‖spatialPart x‖ + ‖spatialPart y‖) * (‖spatialPart x‖ - ‖spatialPart y‖) := by ring
      rw [hdiff_eq]
      have h1 : |(r (timeCoord x) + r (timeCoord y)) * (r (timeCoord x) - r (timeCoord y))| ≤
          (2 * M_r) * (M_s * ‖x - y‖) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by positivity)
        exact (hr_lip _ htx _ hty).trans
          (mul_le_mul_of_nonneg_left (by rw [← timeCoord_sub]; exact abs_timeCoord_le _)
            hM_s_nonneg)
      have h2 : |(‖spatialPart x‖ + ‖spatialPart y‖) * (‖spatialPart x‖ - ‖spatialPart y‖)| ≤
          (2 * η) * ‖x - y‖ := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (spatialPart x))
          (norm_nonneg (spatialPart y)))]
        refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by positivity)
        exact (abs_norm_sub_norm_le _ _).trans
          (by rw [← spatialPart_sub]; exact norm_spatialPart_le _)
      have := (abs_sub _ _).trans (add_le_add h1 h2)
      linarith
    have hprod : |radialProfile r x - radialProfile r y| * (radialProfile r x + radialProfile r y) =
        |radialProfile r x ^ 2 - radialProfile r y ^ 2| := by
      have hsq : radialProfile r x ^ 2 - radialProfile r y ^ 2 =
          (radialProfile r x - radialProfile r y) * (radialProfile r x + radialProfile r y) := by
        ring
      have hsum_nonneg : 0 ≤ radialProfile r x + radialProfile r y := by linarith
      rw [hsq, abs_mul, abs_of_nonneg hsum_nonneg]
    have h2c : 2 * c₀ * |radialProfile r x - radialProfile r y| ≤
        |radialProfile r x ^ 2 - radialProfile r y ^ 2| := by
      calc
        2 * c₀ * |radialProfile r x - radialProfile r y|
            ≤ (radialProfile r x + radialProfile r y) * |radialProfile r x - radialProfile r y| :=
              mul_le_mul_of_nonneg_right hu_sum (abs_nonneg _)
        _ = |radialProfile r x ^ 2 - radialProfile r y ^ 2| := by rw [mul_comm, hprod]
    calc
      |radialProfile r x - radialProfile r y|
          ≤ |radialProfile r x ^ 2 - radialProfile r y ^ 2| / (2 * c₀) := by
            rw [le_div_iff₀ (by positivity), mul_comm]; exact h2c
      _ ≤ (2 * (M_r * M_s + η) * ‖x - y‖) / (2 * c₀) :=
            div_le_div_of_nonneg_right hu_sq_diff (by positivity)
      _ = L_u * ‖x - y‖ := by simp only [L_u]; ring
  let K_sp : ℝ := 1 / c₀ + η * L_u / c₀ ^ 2
  let K_tm : ℝ := M_r * C_s / c₀ + (M_s ^ 2 / c₀ + M_r * M_s * L_u / c₀ ^ 2) * (2 * η) ^ (1 - α)
  let C : ℝ := K_sp * (2 * η) ^ (1 - α) + K_tm
  have hK_sp_nonneg : 0 ≤ K_sp := by positivity
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun x hx y hy ↦ ?_⟩
  have htx := timeCoord_mem_Ioo_of_mem_ball hx
  have hty := timeCoord_mem_Ioo_of_mem_ball hy
  have hspx := norm_spatialPart_lt_of_mem_ball hx
  have hspy := norm_spatialPart_lt_of_mem_ball hy
  have hrx_ge := hr_lower _ (Ioo_subset_Icc_self htx)
  have hry_ge := hr_lower _ (Ioo_subset_Icc_self hty)
  have hrx_le := hM_r_ge _ (Ioo_subset_Icc_self htx)
  have hry_le := hM_r_ge _ (Ioo_subset_Icc_self hty)
  have hsx_le := hM_s_ge _ (Ioo_subset_Icc_self htx)
  have hsy_le := hM_s_ge _ (Ioo_subset_Icc_self hty)
  have hux := hu_ge x hx
  have huy := hu_ge y hy
  have hrx_diff : DifferentiableAt ℝ r (timeCoord x) :=
    (hr_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds htx)
  have hry_diff : DifferentiableAt ℝ r (timeCoord y) :=
    (hr_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hty)
  have hgx := gradient_radialProfile_of_differentiableAt hn (hspx.trans_le (hη_lt.le.trans hrx_ge))
    hrx_diff
  have hgy := gradient_radialProfile_of_differentiableAt hn (hspy.trans_le (hη_lt.le.trans hry_ge))
    hry_diff
  have hdiff_grad : gradient (radialProfile r) x - gradient (radialProfile r) y =
      joinCoords (-(1 / radialProfile r x) • spatialPart x -
        -(1 / radialProfile r y) • spatialPart y)
        (r (timeCoord x) * deriv r (timeCoord x) / radialProfile r x -
          r (timeCoord y) * deriv r (timeCoord y) / radialProfile r y) := by
    rw [hgx, hgy, joinCoords_sub]
  have hnorm_join : ‖gradient (radialProfile r) x - gradient (radialProfile r) y‖ ≤
      ‖-(1 / radialProfile r x) • spatialPart x - -(1 / radialProfile r y) • spatialPart y‖ +
        |r (timeCoord x) * deriv r (timeCoord x) / radialProfile r x -
          r (timeCoord y) * deriv r (timeCoord y) / radialProfile r y| := by
    rw [hdiff_grad]
    set v := -(1 / radialProfile r x) • spatialPart x - -(1 / radialProfile r y) • spatialPart y
    set w := r (timeCoord x) * deriv r (timeCoord x) / radialProfile r x -
      r (timeCoord y) * deriv r (timeCoord y) / radialProfile r y
    have hsq : ‖joinCoords v w‖ ^ 2 ≤ (‖v‖ + |w|) ^ 2 := by
      rw [norm_sq_joinCoords hn, ← sq_abs w]
      nlinarith [norm_nonneg v, abs_nonneg w]
    nlinarith [norm_nonneg (joinCoords v w), norm_nonneg v, abs_nonneg w]
  have hxy_bound : ‖x - y‖ ≤ 2 * η := by
    have h1 := norm_sub_le x y
    have hx' : ‖x‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hy' : ‖y‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hy
    linarith
  have hrpow_xy : ‖x - y‖ ≤ (2 * η) ^ (1 - α) * ‖x - y‖ ^ α :=
    norm_le_const_mul_rpow_of_le (norm_nonneg _) hxy_bound hα_pos hα_le
  have hsp_est : ‖-(1 / radialProfile r x) • spatialPart x -
      -(1 / radialProfile r y) • spatialPart y‖ ≤ K_sp * ‖x - y‖ := by
    have hsp_id : -(1 / radialProfile r x) • spatialPart x -
        -(1 / radialProfile r y) • spatialPart y =
        (1 / radialProfile r y) • (spatialPart y - spatialPart x) +
          ((radialProfile r x - radialProfile r y) /
            (radialProfile r x * radialProfile r y)) • spatialPart x := by
      have hux_ne : radialProfile r x ≠ 0 := (hc₀_pos.trans_le hux).ne'
      have huy_ne : radialProfile r y ≠ 0 := (hc₀_pos.trans_le huy).ne'
      have hx_c : -(1 / radialProfile r x) =
          ((radialProfile r x - radialProfile r y) / (radialProfile r x * radialProfile r y)) -
            1 / radialProfile r y := by
        field_simp [hux_ne, huy_ne]; ring
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hx_c]
      ring
    rw [hsp_id]
    have huy_pos : 0 < radialProfile r y := hc₀_pos.trans_le huy
    have hux_pos : 0 < radialProfile r x := hc₀_pos.trans_le hux
    have h1 : ‖(1 / radialProfile r y) • (spatialPart y - spatialPart x)‖ ≤
        (1 / c₀) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr huy_pos).le]
      refine mul_le_mul (one_div_le_one_div_of_le hc₀_pos huy) ?_ (norm_nonneg _) (by positivity)
      rw [← spatialPart_sub, norm_sub_rev x y]
      exact norm_spatialPart_le (y - x)
    have h2 : ‖((radialProfile r x - radialProfile r y) /
          (radialProfile r x * radialProfile r y)) • spatialPart x‖ ≤
        (η * L_u / c₀ ^ 2) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hux_pos huy_pos)]
      have hden : c₀ ^ 2 ≤ radialProfile r x * radialProfile r y := by nlinarith
      have hdiv : |radialProfile r x - radialProfile r y| /
          (radialProfile r x * radialProfile r y) ≤ (L_u * ‖x - y‖) / c₀ ^ 2 := by
        calc
          |radialProfile r x - radialProfile r y| / (radialProfile r x * radialProfile r y)
              ≤ (L_u * ‖x - y‖) / (radialProfile r x * radialProfile r y) :=
                div_le_div_of_nonneg_right (hu_lip x hx y hy) (mul_pos hux_pos huy_pos).le
          _ ≤ (L_u * ‖x - y‖) / c₀ ^ 2 :=
                div_le_div_of_nonneg_left (mul_nonneg hL_u_nonneg (norm_nonneg _))
                  (sq_pos_of_pos hc₀_pos) hden
      calc
        |radialProfile r x - radialProfile r y| / (radialProfile r x * radialProfile r y) *
            ‖spatialPart x‖
            ≤ ((L_u * ‖x - y‖) / c₀ ^ 2) * η :=
              mul_le_mul hdiv hspx.le (norm_nonneg _) (by positivity)
        _ = (η * L_u / c₀ ^ 2) * ‖x - y‖ := by ring
    calc
      ‖(1 / radialProfile r y) • (spatialPart y - spatialPart x) +
          ((radialProfile r x - radialProfile r y) /
            (radialProfile r x * radialProfile r y)) • spatialPart x‖
          ≤ ‖(1 / radialProfile r y) • (spatialPart y - spatialPart x)‖ +
            ‖((radialProfile r x - radialProfile r y) /
              (radialProfile r x * radialProfile r y)) • spatialPart x‖ := norm_add_le _ _
      _ ≤ (1 / c₀) * ‖x - y‖ + (η * L_u / c₀ ^ 2) * ‖x - y‖ := add_le_add h1 h2
      _ = K_sp * ‖x - y‖ := by simp only [K_sp]; ring
  have htm_est : |r (timeCoord x) * deriv r (timeCoord x) / radialProfile r x -
      r (timeCoord y) * deriv r (timeCoord y) / radialProfile r y| ≤ K_tm * ‖x - y‖ ^ α := by
    have htm_id : r (timeCoord x) * deriv r (timeCoord x) / radialProfile r x -
        r (timeCoord y) * deriv r (timeCoord y) / radialProfile r y =
        (r (timeCoord x) / radialProfile r x) * (deriv r (timeCoord x) - deriv r (timeCoord y)) +
          ((r (timeCoord x) - r (timeCoord y)) / radialProfile r x) * deriv r (timeCoord y) +
          r (timeCoord y) * deriv r (timeCoord y) *
            ((radialProfile r y - radialProfile r x) /
              (radialProfile r x * radialProfile r y)) := by
      have hux_ne : radialProfile r x ≠ 0 := (hc₀_pos.trans_le hux).ne'
      have huy_ne : radialProfile r y ≠ 0 := (hc₀_pos.trans_le huy).ne'
      field_simp [hux_ne, huy_ne]
      ring
    rw [htm_id]
    have hux_pos := hc₀_pos.trans_le hux
    have huy_pos := hc₀_pos.trans_le huy
    have ht_pow : |timeCoord x - timeCoord y| ^ α ≤ ‖x - y‖ ^ α := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hα_pos.le
      rw [← timeCoord_sub]
      exact abs_timeCoord_le (x - y)
    have ht_1 : |(r (timeCoord x) / radialProfile r x) *
        (deriv r (timeCoord x) - deriv r (timeCoord y))| ≤ (M_r * C_s / c₀) * ‖x - y‖ ^ α := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) hux_pos.le)]
      have hratio : r (timeCoord x) / radialProfile r x ≤ M_r / c₀ := by
        calc
          r (timeCoord x) / radialProfile r x ≤ M_r / radialProfile r x :=
            div_le_div_of_nonneg_right hrx_le hux_pos.le
          _ ≤ M_r / c₀ := div_le_div_of_nonneg_left hM_r_nonneg hc₀_pos hux
      have hdiff_s := (hs_hold _ (Ioo_subset_Icc_self htx) _ (Ioo_subset_Icc_self hty)).trans
        (mul_le_mul_of_nonneg_left ht_pow hC_s)
      calc
        (r (timeCoord x) / radialProfile r x) * |deriv r (timeCoord x) - deriv r (timeCoord y)|
            ≤ (M_r / c₀) * (C_s * ‖x - y‖ ^ α) :=
              mul_le_mul hratio hdiff_s (abs_nonneg _) (by positivity)
        _ = (M_r * C_s / c₀) * ‖x - y‖ ^ α := by ring
    have ht_2 : |((r (timeCoord x) - r (timeCoord y)) / radialProfile r x) *
        deriv r (timeCoord y)| ≤ (M_s ^ 2 / c₀) * ‖x - y‖ := by
      rw [abs_mul, abs_div, abs_of_pos hux_pos]
      have hdiff_r : |r (timeCoord x) - r (timeCoord y)| / radialProfile r x ≤
          (M_s * ‖x - y‖) / c₀ := by
        calc
          |r (timeCoord x) - r (timeCoord y)| / radialProfile r x
              ≤ (M_s * ‖x - y‖) / radialProfile r x := by
                refine div_le_div_of_nonneg_right ?_ hux_pos.le
                exact (hr_lip _ htx _ hty).trans
                  (mul_le_mul_of_nonneg_left (by rw [← timeCoord_sub]; exact abs_timeCoord_le _)
                    hM_s_nonneg)
          _ ≤ (M_s * ‖x - y‖) / c₀ :=
                div_le_div_of_nonneg_left (mul_nonneg hM_s_nonneg (norm_nonneg _)) hc₀_pos hux
      calc
        |r (timeCoord x) - r (timeCoord y)| / radialProfile r x * |deriv r (timeCoord y)|
            ≤ ((M_s * ‖x - y‖) / c₀) * M_s :=
              mul_le_mul hdiff_r hsy_le (abs_nonneg _) (by positivity)
        _ = (M_s ^ 2 / c₀) * ‖x - y‖ := by ring
    have ht_3 : |r (timeCoord y) * deriv r (timeCoord y) *
        ((radialProfile r y - radialProfile r x) / (radialProfile r x * radialProfile r y))| ≤
        (M_r * M_s * L_u / c₀ ^ 2) * ‖x - y‖ := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (mul_pos hux_pos huy_pos),
        abs_of_nonneg (by linarith)]
      have hden : c₀ ^ 2 ≤ radialProfile r x * radialProfile r y := by nlinarith
      have hdiv : |radialProfile r y - radialProfile r x| /
          (radialProfile r x * radialProfile r y) ≤ (L_u * ‖x - y‖) / c₀ ^ 2 := by
        rw [abs_sub_comm]
        calc
          |radialProfile r x - radialProfile r y| / (radialProfile r x * radialProfile r y)
              ≤ (L_u * ‖x - y‖) / (radialProfile r x * radialProfile r y) :=
                div_le_div_of_nonneg_right (hu_lip x hx y hy) (by positivity)
          _ ≤ (L_u * ‖x - y‖) / c₀ ^ 2 :=
                div_le_div_of_nonneg_left (mul_nonneg hL_u_nonneg (norm_nonneg _))
                  (sq_pos_of_pos hc₀_pos) hden
      calc
        r (timeCoord y) * |deriv r (timeCoord y)| *
            (|radialProfile r y - radialProfile r x| / (radialProfile r x * radialProfile r y))
            ≤ (M_r * M_s) * ((L_u * ‖x - y‖) / c₀ ^ 2) :=
              mul_le_mul (mul_le_mul hry_le hsy_le (abs_nonneg _) hM_r_nonneg) hdiv
                (by positivity) (by positivity)
        _ = (M_r * M_s * L_u / c₀ ^ 2) * ‖x - y‖ := by ring
    calc
      |(r (timeCoord x) / radialProfile r x) * (deriv r (timeCoord x) - deriv r (timeCoord y)) +
          ((r (timeCoord x) - r (timeCoord y)) / radialProfile r x) * deriv r (timeCoord y) +
          r (timeCoord y) * deriv r (timeCoord y) *
            ((radialProfile r y - radialProfile r x) / (radialProfile r x * radialProfile r y))|
          ≤ |(r (timeCoord x) / radialProfile r x) *
                (deriv r (timeCoord x) - deriv r (timeCoord y)) +
              ((r (timeCoord x) - r (timeCoord y)) / radialProfile r x) *
                deriv r (timeCoord y)| +
              |r (timeCoord y) * deriv r (timeCoord y) *
                ((radialProfile r y - radialProfile r x) /
                  (radialProfile r x * radialProfile r y))| := abs_add_le _ _
      _ ≤ |(r (timeCoord x) / radialProfile r x) *
                (deriv r (timeCoord x) - deriv r (timeCoord y))| +
              |((r (timeCoord x) - r (timeCoord y)) / radialProfile r x) *
                deriv r (timeCoord y)| +
              |r (timeCoord y) * deriv r (timeCoord y) *
                ((radialProfile r y - radialProfile r x) /
                  (radialProfile r x * radialProfile r y))| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (M_r * C_s / c₀) * ‖x - y‖ ^ α +
            ((M_s ^ 2 / c₀ + M_r * M_s * L_u / c₀ ^ 2) * ‖x - y‖) := by linarith
      _ ≤ (M_r * C_s / c₀) * ‖x - y‖ ^ α +
            ((M_s ^ 2 / c₀ + M_r * M_s * L_u / c₀ ^ 2) * ((2 * η) ^ (1 - α) * ‖x - y‖ ^ α)) := by
            gcongr
      _ = K_tm * ‖x - y‖ ^ α := by simp only [K_tm]; ring
  calc
    ‖gradient (radialProfile r) x - gradient (radialProfile r) y‖
        ≤ K_sp * ‖x - y‖ + K_tm * ‖x - y‖ ^ α := by linarith [hnorm_join, hsp_est, htm_est]
    _ ≤ K_sp * ((2 * η) ^ (1 - α) * ‖x - y‖ ^ α) + K_tm * ‖x - y‖ ^ α := by gcongr
    _ = C * ‖x - y‖ ^ α := by simp only [C]; ring

/-- Sharp negative gradient Hölder regularity criterion: if $\dot{r}(0) = 0$ and
$\dot{r}(t) = \gamma\,\mathrm{sgn}(t)|t|^\alpha + o(|t|^\alpha)$ as $t \to 0$ with $\gamma > 0$,
then `radialProfile r` does not belong to $C^{1,\beta}(B_\eta(0))$ for any $\beta > \alpha$. -/
theorem not_isC1HolderOn_radialProfile {n : ℕ} (hn : 1 ≤ n) {η α β γ : ℝ} (hη_pos : 0 < η)
    {r : ℝ → ℝ} (hr0 : 0 < r 0) (hr_cont : ContinuousAt r 0) (hr_diff0 : DifferentiableAt ℝ r 0)
    (hr0' : deriv r 0 = 0) (hγ : 0 < γ)
    (hasymp : (fun t ↦ deriv r t - γ * Real.sign t * |t| ^ α) =o[𝓝 0] (fun t ↦ |t| ^ α))
    (hαβ : α < β) :
    ¬ IsC1HolderOn β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) (radialProfile r) := by
  rw [isC1HolderOn_def]
  rintro ⟨_, C, hC, hest⟩
  have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r t := hr_cont.eventually (Ioi_mem_nhds hr0)
  obtain ⟨δ₁, hδ₁, hδ₁_pos⟩ := Metric.mem_nhds_iff.mp hpos_ev
  have hasymp_ev := Asymptotics.isLittleO_iff.mp hasymp (by positivity : 0 < γ / 2)
  obtain ⟨δ₂, hδ₂, hδ₂_ev⟩ := Metric.mem_nhds_iff.mp hasymp_ev
  have hba_pos : 0 < β - α := sub_pos.mpr hαβ
  let M : ℝ := (γ / (4 * (C + 1))) ^ (1 / (β - α))
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  let t : ℝ := min (1 / 2) (min (η / 2) (min (δ₁ / 2) (min (δ₂ / 2) M)))
  have ht_pos : 0 < t := by positivity
  have ht_lt_η : t < η := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have ht_lt_δ₁ : t < δ₁ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (by linarith)))
  have ht_lt_δ₂ : t < δ₂ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))))
  have ht_le_M : t ≤ M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hrt_pos : 0 < r t := hδ₁_pos (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ₁)
  have hbound_t : |deriv r t - γ * Real.sign t * |t| ^ α| ≤ (γ / 2) * |t| ^ α := by
    have hmem : t ∈ Metric.ball (0 : ℝ) δ₂ := by
      simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ₂
    have hle := hδ₂_ev hmem
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)] using hle
  have hsign_t : Real.sign t = 1 := Real.sign_of_pos ht_pos
  have habs_t : |t| = t := abs_of_pos ht_pos
  have hdt_ge : (γ / 2) * t ^ α ≤ deriv r t := by
    rw [hsign_t, habs_t, mul_one] at hbound_t
    linarith [(abs_le.mp hbound_t).1]
  have hdt_ne : deriv r t ≠ 0 := by
    have : 0 < (γ / 2) * t ^ α := mul_pos (by positivity) (Real.rpow_pos_of_pos ht_pos α)
    linarith
  have hrt_diff : DifferentiableAt ℝ r t := by
    by_contra hnd
    exact hdt_ne (deriv_zero_of_not_differentiableAt hnd)
  let x : EuclideanSpace ℝ (Fin n) := joinCoords 0 t
  have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η := by
    rw [joinCoords_mem_ball_iff hn hη_pos, norm_zero, zero_pow two_ne_zero, zero_add]
    nlinarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η := by
    simpa using hη_pos
  have hgrad_x : gradient (radialProfile r) x = joinCoords 0 (deriv r t) := by
    have hx_lt : ‖spatialPart x‖ < r (timeCoord x) := by
      simpa [x, timeCoord_joinCoords hn] using hrt_pos
    rw [gradient_radialProfile_of_differentiableAt hn hx_lt (by simpa [x, timeCoord_joinCoords hn]
      using hrt_diff)]
    simp only [x, spatialPart_joinCoords, timeCoord_joinCoords hn, smul_zero]
    rw [radialProfile_axis hn hrt_pos.le]
    congr 1
    field_simp [hrt_pos.ne']
  have hgrad_0 : gradient (radialProfile r) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
    have hx0_lt : ‖spatialPart (0 : EuclideanSpace ℝ (Fin n))‖ <
        r (timeCoord (0 : EuclideanSpace ℝ (Fin n))) := by
      simpa using hr0
    rw [gradient_radialProfile_of_differentiableAt hn hx0_lt (by simpa using hr_diff0)]
    simp [hr0']
  have hgrad_norm : (γ / 2) * t ^ α ≤
      ‖gradient (radialProfile r) x - gradient (radialProfile r) 0‖ := by
    rw [hgrad_x, hgrad_0, sub_zero]
    have hsq : ‖joinCoords (0 : EuclideanSpace ℝ (Fin (n - 1))) (deriv r t)‖ = |deriv r t| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_joinCoords hn, norm_zero,
        zero_pow two_ne_zero, zero_add, sq_abs]
    rw [hsq]
    exact hdt_ge.trans (le_abs_self _)
  have hx_norm : ‖x - 0‖ = t := by
    rw [sub_zero, ← sq_eq_sq₀ (norm_nonneg _) ht_pos.le, norm_sq_joinCoords hn, norm_zero,
      zero_pow two_ne_zero, zero_add]
  have hest_x := hest x hx_mem 0 h0_mem
  rw [hx_norm] at hest_x
  have ht_rpow_ba : t ^ (β - α) ≤ γ / (4 * (C + 1)) := by
    calc
      t ^ (β - α) ≤ M ^ (β - α) := Real.rpow_le_rpow ht_pos.le ht_le_M hba_pos.le
      _ = γ / (4 * (C + 1)) := by
          dsimp only [M]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hba_pos.ne', Real.rpow_one]
  have ht_rpow_β : t ^ β = t ^ (β - α) * t ^ α := by
    rw [← Real.rpow_add ht_pos, sub_add_cancel]
  have hcontra : (γ / 2) * t ^ α ≤ (γ / 4) * t ^ α := by
    calc
      (γ / 2) * t ^ α ≤ C * t ^ β := hgrad_norm.trans hest_x
      _ ≤ (C + 1) * t ^ β := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
      _ = (C + 1) * t ^ (β - α) * t ^ α := by rw [ht_rpow_β]; ring
      _ ≤ (C + 1) * (γ / (4 * (C + 1))) * t ^ α := by
            gcongr
      _ = (γ / 4) * t ^ α := by
            have hC1 : C + 1 ≠ 0 := by linarith
            field_simp [hC1]
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht_pos α
  nlinarith

/-- Corollary of `not_isC1HolderOn_radialProfile` assuming `ContDiffOn ℝ 1 r (Set.Ioo (-η) η)`
and $0 < r(0)$. -/
theorem not_isC1HolderOn_radialProfile_of_contDiffOn {n : ℕ} (hn : 1 ≤ n) {η α β γ : ℝ}
    (hη_pos : 0 < η) {r : ℝ → ℝ} (hr_c1 : ContDiffOn ℝ 1 r (Set.Ioo (-η) η)) (hr0 : 0 < r 0)
    (hr0' : deriv r 0 = 0) (hγ : 0 < γ)
    (hasymp : (fun t ↦ deriv r t - γ * Real.sign t * |t| ^ α) =o[𝓝 0] (fun t ↦ |t| ^ α))
    (hαβ : α < β) :
    ¬ IsC1HolderOn β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) (radialProfile r) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-η) η := ⟨by linarith, hη_pos⟩
  have hr_diff0 : DifferentiableAt ℝ r 0 :=
    (hr_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds h0_mem)
  exact not_isC1HolderOn_radialProfile hn hη_pos hr0 hr_diff0.continuousAt hr_diff0 hr0' hγ
    hasymp hαβ

/-- Pointwise Lipschitz comparison between radial profiles on $B_\eta(0)$ when
$r_1, r_2 \ge a > \eta$:
$|u_{r_1}(x) - u_{r_2}(x)| \le \frac{a}{\sqrt{a^2 - \eta^2}} |r_1(t) - r_2(t)|$. -/
theorem radialProfile_dist_le_of_mem_ball {n : ℕ} {a η : ℝ} (hη_pos : 0 < η) (hη_lt : η < a)
    {r₁ r₂ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η)
    (hr₁ : a ≤ r₁ (timeCoord x)) (hr₂ : a ≤ r₂ (timeCoord x)) :
    |radialProfile r₁ x - radialProfile r₂ x| ≤
      (a / √(a ^ 2 - η ^ 2)) * |r₁ (timeCoord x) - r₂ (timeCoord x)| := by
  have ha_pos : 0 < a := hη_pos.trans hη_lt
  have hrad_a : 0 < a ^ 2 - η ^ 2 := by nlinarith
  have hc_pos : 0 < √(a ^ 2 - η ^ 2) := Real.sqrt_pos.mpr hrad_a
  have hsp : ‖spatialPart x‖ < η := norm_spatialPart_lt_of_mem_ball hx
  have hu₁_ge : (√(a ^ 2 - η ^ 2) / a) * r₁ (timeCoord x) ≤ radialProfile r₁ x := by
    rw [radialProfile_def]
    refine Real.le_sqrt_of_sq_le ?_
    have hsp_sq : ‖spatialPart x‖ ^ 2 ≤ (η / a) ^ 2 * r₁ (timeCoord x) ^ 2 := by
      have h1 : ‖spatialPart x‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsp.le 2
      have h2 : η ^ 2 ≤ (η / a) ^ 2 * r₁ (timeCoord x) ^ 2 := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha_pos)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le hr₁ 2) (sq_nonneg η)
      exact h1.trans h2
    calc
      ((√(a ^ 2 - η ^ 2) / a) * r₁ (timeCoord x)) ^ 2
          = ((a ^ 2 - η ^ 2) / a ^ 2) * r₁ (timeCoord x) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hrad_a.le]
      _ = r₁ (timeCoord x) ^ 2 - (η / a) ^ 2 * r₁ (timeCoord x) ^ 2 := by
            field_simp [ha_pos.ne']
      _ ≤ r₁ (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2 := by linarith
  have hu₂_ge : (√(a ^ 2 - η ^ 2) / a) * r₂ (timeCoord x) ≤ radialProfile r₂ x := by
    rw [radialProfile_def]
    refine Real.le_sqrt_of_sq_le ?_
    have hsp_sq : ‖spatialPart x‖ ^ 2 ≤ (η / a) ^ 2 * r₂ (timeCoord x) ^ 2 := by
      have h1 : ‖spatialPart x‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsp.le 2
      have h2 : η ^ 2 ≤ (η / a) ^ 2 * r₂ (timeCoord x) ^ 2 := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha_pos)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le hr₂ 2) (sq_nonneg η)
      exact h1.trans h2
    calc
      ((√(a ^ 2 - η ^ 2) / a) * r₂ (timeCoord x)) ^ 2
          = ((a ^ 2 - η ^ 2) / a ^ 2) * r₂ (timeCoord x) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hrad_a.le]
      _ = r₂ (timeCoord x) ^ 2 - (η / a) ^ 2 * r₂ (timeCoord x) ^ 2 := by
            field_simp [ha_pos.ne']
      _ ≤ r₂ (timeCoord x) ^ 2 - ‖spatialPart x‖ ^ 2 := by linarith
  have hsum_ge : (√(a ^ 2 - η ^ 2) / a) * (r₁ (timeCoord x) + r₂ (timeCoord x)) ≤
      radialProfile r₁ x + radialProfile r₂ x := by
    linarith
  have hsum_pos : 0 < radialProfile r₁ x + radialProfile r₂ x := by
    have : 0 < (√(a ^ 2 - η ^ 2) / a) * (r₁ (timeCoord x) + r₂ (timeCoord x)) := by
      exact mul_pos (div_pos hc_pos ha_pos) (by linarith)
    linarith
  have hdiff_sq : radialProfile r₁ x ^ 2 - radialProfile r₂ x ^ 2 =
      r₁ (timeCoord x) ^ 2 - r₂ (timeCoord x) ^ 2 := by
    rw [radialProfile_sq (hsp.le.trans (hη_lt.le.trans hr₁)),
      radialProfile_sq (hsp.le.trans (hη_lt.le.trans hr₂))]
    ring
  have hr_sum_pos : 0 < r₁ (timeCoord x) + r₂ (timeCoord x) := by linarith
  have hprod :
      |radialProfile r₁ x - radialProfile r₂ x| * (radialProfile r₁ x + radialProfile r₂ x) =
      |r₁ (timeCoord x) - r₂ (timeCoord x)| * (r₁ (timeCoord x) + r₂ (timeCoord x)) := by
    calc
      |radialProfile r₁ x - radialProfile r₂ x| * (radialProfile r₁ x + radialProfile r₂ x)
          = |(radialProfile r₁ x - radialProfile r₂ x) *
              (radialProfile r₁ x + radialProfile r₂ x)| := by
              rw [abs_mul, abs_of_pos hsum_pos]
      _ = |radialProfile r₁ x ^ 2 - radialProfile r₂ x ^ 2| := by ring_nf
      _ = |r₁ (timeCoord x) ^ 2 - r₂ (timeCoord x) ^ 2| := by rw [hdiff_sq]
      _ = |(r₁ (timeCoord x) - r₂ (timeCoord x)) *
            (r₁ (timeCoord x) + r₂ (timeCoord x))| := by ring_nf
      _ = |r₁ (timeCoord x) - r₂ (timeCoord x)| * (r₁ (timeCoord x) + r₂ (timeCoord x)) := by
            rw [abs_mul, abs_of_pos hr_sum_pos]
  have hmul_le : |radialProfile r₁ x - radialProfile r₂ x| *
      ((√(a ^ 2 - η ^ 2) / a) * (r₁ (timeCoord x) + r₂ (timeCoord x))) ≤
      |r₁ (timeCoord x) - r₂ (timeCoord x)| * (r₁ (timeCoord x) + r₂ (timeCoord x)) := by
    calc
      |radialProfile r₁ x - radialProfile r₂ x| *
          ((√(a ^ 2 - η ^ 2) / a) * (r₁ (timeCoord x) + r₂ (timeCoord x)))
          ≤ |radialProfile r₁ x - radialProfile r₂ x| * (radialProfile r₁ x + radialProfile r₂ x) :=
            mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |r₁ (timeCoord x) - r₂ (timeCoord x)| * (r₁ (timeCoord x) + r₂ (timeCoord x)) := hprod
  have hmul_cancel : |radialProfile r₁ x - radialProfile r₂ x| * (√(a ^ 2 - η ^ 2) / a) ≤
      |r₁ (timeCoord x) - r₂ (timeCoord x)| :=
    le_of_mul_le_mul_right (by linarith) hr_sum_pos
  rw [← le_div_iff₀ (div_pos hc_pos ha_pos)] at hmul_cancel
  calc
    |radialProfile r₁ x - radialProfile r₂ x|
        ≤ |r₁ (timeCoord x) - r₂ (timeCoord x)| / (√(a ^ 2 - η ^ 2) / a) := hmul_cancel
    _ = (a / √(a ^ 2 - η ^ 2)) * |r₁ (timeCoord x) - r₂ (timeCoord x)| := by
          rw [div_div_eq_mul_div]; ring

/-- Uniform $C^0$ convergence of radial profiles on $B_\eta(0)$ from uniform $C^0$ convergence
of the meridians on $[-\eta, \eta]$ under $a \le r_i, r_0$ and $\eta < a$. -/
theorem tendstoUniformlyOn_radialProfile {n : ℕ} {ι : Type*} {l : Filter ι} {a η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < a) {r_fam : ι → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hr_fam : ∀ i, ∀ t ∈ Set.Icc (-η) η, a ≤ r_fam i t)
    (hr₀ : ∀ t ∈ Set.Icc (-η) η, a ≤ r₀ t)
    (htend : TendstoUniformlyOn r_fam r₀ l (Set.Icc (-η) η)) :
    TendstoUniformlyOn (fun i x ↦ radialProfile (r_fam i) x) (radialProfile r₀) l
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) := by
  rw [Metric.tendstoUniformlyOn_iff] at htend ⊢
  intro ε hε
  have ha_pos : 0 < a := hη_pos.trans hη_lt
  have hrad_a : 0 < a ^ 2 - η ^ 2 := by nlinarith
  let C : ℝ := a / √(a ^ 2 - η ^ 2)
  have hC_pos : 0 < C := div_pos ha_pos (Real.sqrt_pos.mpr hrad_a)
  filter_upwards [htend (ε / C) (div_pos hε hC_pos)] with i hi x hx
  have ht : timeCoord x ∈ Set.Icc (-η) η := timeCoord_mem_Icc_of_mem_ball hx
  have hdist := radialProfile_dist_le_of_mem_ball hη_pos hη_lt hx (hr₀ _ ht) (hr_fam i _ ht)
  have hi_t : |r₀ (timeCoord x) - r_fam i (timeCoord x)| < ε / C := by
    simpa [Real.dist_eq] using hi (timeCoord x) ht
  have hlt : C * |r₀ (timeCoord x) - r_fam i (timeCoord x)| < ε := by
    calc
      C * |r₀ (timeCoord x) - r_fam i (timeCoord x)| < C * (ε / C) :=
        mul_lt_mul_of_pos_left hi_t hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  rw [Real.dist_eq]
  exact hdist.trans_lt hlt

end Papers.arxiv_2607_26970
