module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.CausticFoliation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Arc Length, String Length Function, and Global String-Construction Billiard Tables

This module develops the arc-length integral, the string-length function on the exterior of a
closed strictly convex smooth planar caustic `γ : ClosedConvexSmoothCurve`, its exact gradient and
boundary asymptotics, the conjugate detachment parameter `stringConjugate`, and the smooth regular
simple closed billiard table `stringBilliardTable` (Grigoriy Yakovlev, *"Mathematical Billiards"*,
`arXiv:2608.07603`, Section 1–2, `main.tex` lines 64–79, 257).

## Main declarations

- `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.arcLength`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.perimeter`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.perimeter_pos`.
- `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.stringLength`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.stringLengthAt`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.contDiffOn_stringLengthAt`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.hasFDerivAt_stringLengthAt`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.hasDerivAt_stringLength_left`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.hasDerivAt_stringLength_right`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.perimeter_lt_stringLengthAt`.
- `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.existsUnique_stringConjugate`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.stringConjugate`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.contDiff_stringConjugate`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.stringBilliardTable`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.contDiff_stringBilliardTable`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.regular_stringBilliardTable`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.injOn_stringBilliardTable`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.isCausticForCurve_stringBilliardTable`.

## Source correspondence

Formalizes the string-construction calculus of `main.tex`
(lines 64–79 and Corollary 1 at line 257).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- Continuous linear functional `v ↦ Dynamics.planarDot w v` on `ℝ × ℝ`. -/
def planarDotCLM (w : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp, grind =]
lemma planarDotCLM_apply (w v : ℝ × ℝ) : planarDotCLM w v = Dynamics.planarDot w v := by
  simp [planarDotCLM, Dynamics.planarDot_apply]

lemma planarDotCLM_ne_zero_iff {w : ℝ × ℝ} : planarDotCLM w ≠ 0 ↔ w ≠ 0 := by
  refine ⟨fun h hw ↦ h ?_, fun hw h0 ↦ hw ?_⟩
  · exact ContinuousLinearMap.ext fun v ↦ by simp [hw]
  · have h1 : (planarDotCLM w) (1, 0) = 0 := by simp [h0]
    have h2 : (planarDotCLM w) (0, 1) = 0 := by simp [h0]
    simp only [planarDotCLM_apply, Dynamics.planarDot_apply, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2
    exact Prod.ext h1 h2

namespace ClosedConvexSmoothCurve

/-! ### Arc Length and Perimeter -/

section ArcLengthAndPerimeter

private lemma contDiff_speed (γ : ClosedConvexSmoothCurve) :
    ContDiff ℝ ∞ (fun t ↦ Dynamics.planarNorm (deriv γ.curve t)) :=
  contDiff_iff_contDiffAt.mpr fun t ↦
    (contDiffAt_planarNorm (γ.regular t)).comp t (contDiff_deriv_infty γ.contDiff).contDiffAt

private lemma continuous_speed (γ : ClosedConvexSmoothCurve) :
    Continuous (fun t ↦ Dynamics.planarNorm (deriv γ.curve t)) :=
  γ.contDiff_speed.continuous

private lemma periodic_speed (γ : ClosedConvexSmoothCurve) :
    Function.Periodic (fun t ↦ Dynamics.planarNorm (deriv γ.curve t)) γ.period := fun t ↦ by
  simp only [γ.periodic_deriv t]

/-- Oriented arc length `∫ t in t₁..t₂, planarNorm (deriv γ.curve t)` of `γ` from `t₁` to
`t₂`. -/
def arcLength (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, Dynamics.planarNorm (deriv γ.curve t)

/-- Definitional expansion of `arcLength`. -/
lemma arcLength_def (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    γ.arcLength t₁ t₂ = ∫ t in t₁..t₂, Dynamics.planarNorm (deriv γ.curve t) := rfl

@[simp]
lemma arcLength_self (γ : ClosedConvexSmoothCurve) (t : ℝ) : γ.arcLength t t = 0 := by
  simp [arcLength_def]

lemma arcLength_swap (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    γ.arcLength t₂ t₁ = -γ.arcLength t₁ t₂ :=
  intervalIntegral.integral_symm t₁ t₂

lemma arcLength_add_arcLength (γ : ClosedConvexSmoothCurve) (t₁ t₂ t₃ : ℝ) :
    γ.arcLength t₁ t₂ + γ.arcLength t₂ t₃ = γ.arcLength t₁ t₃ :=
  intervalIntegral.integral_add_adjacent_intervals
    (γ.continuous_speed.intervalIntegrable t₁ t₂)
    (γ.continuous_speed.intervalIntegrable t₂ t₃)

lemma hasDerivAt_arcLength_right (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    HasDerivAt (fun s ↦ γ.arcLength t₁ s) (Dynamics.planarNorm (deriv γ.curve t₂)) t₂ := by
  have hc := γ.continuous_speed
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₁ t₂)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t₂)) hc.continuousAt

lemma hasDerivAt_arcLength_left (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    HasDerivAt (fun s ↦ γ.arcLength s t₂) (-Dynamics.planarNorm (deriv γ.curve t₁)) t₁ := by
  have h := (γ.hasDerivAt_arcLength_right t₂ t₁).neg
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact γ.arcLength_swap t₂ s

lemma contDiff_arcLength_right (γ : ClosedConvexSmoothCurve) (t₁ : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ γ.arcLength t₁ s) :=
  contDiff_intervalIntegral γ.contDiff_speed t₁

lemma contDiff_arcLength (γ : ClosedConvexSmoothCurve) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ.arcLength p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ γ.arcLength p.1 p.2) =
      fun p : ℝ × ℝ ↦ γ.arcLength 0 p.2 - γ.arcLength 0 p.1 := funext fun p ↦ by
    linarith [γ.arcLength_add_arcLength 0 p.1 p.2]
  rw [heq]
  exact ((γ.contDiff_arcLength_right 0).comp contDiff_snd).sub
    ((γ.contDiff_arcLength_right 0).comp contDiff_fst)

lemma arcLength_add_period_left_right (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    γ.arcLength (t₁ + γ.period) (t₂ + γ.period) = γ.arcLength t₁ t₂ := by
  rw [arcLength_def, arcLength_def, ← intervalIntegral.integral_comp_add_right]
  simp only [γ.periodic_speed _]

lemma arcLength_add_int_mul_period_left_right (γ : ClosedConvexSmoothCurve) (k : ℤ)
    (t₁ t₂ : ℝ) :
    γ.arcLength (t₁ + (k : ℝ) * γ.period) (t₂ + (k : ℝ) * γ.period) = γ.arcLength t₁ t₂ := by
  rw [arcLength_def, arcLength_def, ← intervalIntegral.integral_comp_add_right]
  simp only [γ.periodic_speed.int_mul k _]

/-- Total perimeter `∫ t in 0..γ.period, planarNorm (deriv γ.curve t)` of `γ`. -/
def perimeter (γ : ClosedConvexSmoothCurve) : ℝ :=
  γ.arcLength 0 γ.period

/-- Definitional expansion of `perimeter`. -/
lemma perimeter_def (γ : ClosedConvexSmoothCurve) : γ.perimeter = γ.arcLength 0 γ.period := rfl

@[simp]
lemma arcLength_self_add_period (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    γ.arcLength t (t + γ.period) = γ.perimeter := by
  simpa [arcLength_def, perimeter_def] using γ.periodic_speed.intervalIntegral_add_eq t 0

lemma arcLength_nonneg_of_le (γ : ClosedConvexSmoothCurve) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    0 ≤ γ.arcLength t₁ t₂ :=
  intervalIntegral.integral_nonneg h fun _ _ ↦ Dynamics.planarNorm_nonneg _

lemma arcLength_pos_of_lt (γ : ClosedConvexSmoothCurve) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    0 < γ.arcLength t₁ t₂ := by
  rw [arcLength_def, intervalIntegral.integral_of_le h.le]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t ↦ Dynamics.planarNorm_nonneg _)
    γ.continuous_speed.integrableOn_Ioc).mpr ?_
  have hsupp : Function.support (fun t ↦ Dynamics.planarNorm (deriv γ.curve t)) ∩ Set.Ioc t₁ t₂ =
      Set.Ioc t₁ t₂ := by
    ext t
    simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioc, and_iff_right_iff_imp]
    exact fun _ ↦ (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)).ne'
  rw [hsupp, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

/-- The perimeter of a regular closed curve is strictly positive. -/
theorem perimeter_pos (γ : ClosedConvexSmoothCurve) : 0 < γ.perimeter :=
  γ.arcLength_pos_of_lt γ.period_pos

end ArcLengthAndPerimeter

/-! ### String Length on `tangentDomain` and Exterior -/

section StringLength

/-- Total string length `r₁(t₁, t₂) + r₂(t₁, t₂) + arcLength t₂ (t₁ + T)` for tangent pair
`(t₁, t₂) ∈ γ.tangentDomain`. -/
def stringLength (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) : ℝ :=
  γ.tangentRadius₁ t₁ t₂ + γ.tangentRadius₂ t₁ t₂ + γ.arcLength t₂ (t₁ + γ.period)

/-- Definitional expansion of `stringLength`. -/
lemma stringLength_def (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    γ.stringLength t₁ t₂ =
      γ.tangentRadius₁ t₁ t₂ + γ.tangentRadius₂ t₁ t₂ + γ.arcLength t₂ (t₁ + γ.period) := rfl

private lemma contDiffOn_tangentRadius₁_pub (γ : ClosedConvexSmoothCurve) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) γ.tangentDomain := by
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      Dynamics.planarDet (γ.unitTangent p.2) (γ.curve p.1 - γ.curve p.2) /
        Real.sin (γ.turningAngle p.2 - γ.turningAngle p.1)) γ.tangentDomain := by
    have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        Dynamics.planarDet (γ.unitTangent p.2) (γ.curve p.1 - γ.curve p.2)) := by
      simp_rw [Dynamics.planarDet_apply]
      have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ.unitTangent p.2) :=
        γ.contDiff_unitTangent.comp contDiff_snd
      have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ.curve p.1 - γ.curve p.2) :=
        (γ.contDiff.comp contDiff_fst).sub (γ.contDiff.comp contDiff_snd)
      exact ((contDiff_fst.comp hu).mul (contDiff_snd.comp hd)).sub
        ((contDiff_snd.comp hu).mul (contDiff_fst.comp hd))
    exact hnum.contDiffOn.div
      ((Real.contDiff_sin.of_le le_top).comp
        ((γ.contDiff_turningAngle.comp contDiff_snd).sub
          (γ.contDiff_turningAngle.comp contDiff_fst))).contDiffOn
      fun _ hp ↦ (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  refine hc.congr fun p _ ↦ (γ.tangentRadius₁_def p.1 p.2).symm

private lemma contDiffOn_tangentRadius₂_pub (γ : ClosedConvexSmoothCurve) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) γ.tangentDomain := by
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      Dynamics.planarDet (γ.unitTangent p.1) (γ.curve p.2 - γ.curve p.1) /
        Real.sin (γ.turningAngle p.2 - γ.turningAngle p.1)) γ.tangentDomain := by
    have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        Dynamics.planarDet (γ.unitTangent p.1) (γ.curve p.2 - γ.curve p.1)) := by
      simp_rw [Dynamics.planarDet_apply]
      have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ.unitTangent p.1) :=
        γ.contDiff_unitTangent.comp contDiff_fst
      have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ.curve p.2 - γ.curve p.1) :=
        (γ.contDiff.comp contDiff_snd).sub (γ.contDiff.comp contDiff_fst)
      exact ((contDiff_fst.comp hu).mul (contDiff_snd.comp hd)).sub
        ((contDiff_snd.comp hu).mul (contDiff_fst.comp hd))
    exact hnum.contDiffOn.div
      ((Real.contDiff_sin.of_le le_top).comp
        ((γ.contDiff_turningAngle.comp contDiff_snd).sub
          (γ.contDiff_turningAngle.comp contDiff_fst))).contDiffOn
      fun _ hp ↦ (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  refine hc.congr fun p _ ↦ (γ.tangentRadius₂_def p.1 p.2).symm

lemma contDiffOn_stringLength (γ : ClosedConvexSmoothCurve) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ γ.stringLength p.1 p.2) γ.tangentDomain := by
  have harc : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ.arcLength p.2 (p.1 + γ.period)) :=
    γ.contDiff_arcLength.comp (contDiff_snd.prodMk (contDiff_fst.add contDiff_const))
  refine ((γ.contDiffOn_tangentRadius₁_pub.add γ.contDiffOn_tangentRadius₂_pub).add
    harc.contDiffOn).congr fun p _ ↦ (γ.stringLength_def p.1 p.2).symm

lemma stringLength_add_int_mul_period (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (k : ℤ) (t₁ t₂ : ℝ) :
    γ.stringLength (t₁ + (k : ℝ) * γ.period) (t₂ + (k : ℝ) * γ.period) =
      γ.stringLength t₁ t₂ := by
  rw [stringLength_def, stringLength_def, tangentRadius₁_def, tangentRadius₁_def,
    tangentRadius₂_def, tangentRadius₂_def, γ.periodic.int_mul k t₁, γ.periodic.int_mul k t₂,
    γ.periodic_unitTangent.int_mul k t₁, γ.periodic_unitTangent.int_mul k t₂,
    γ.turningAngle_add_int_mul_period hpos k t₁, γ.turningAngle_add_int_mul_period hpos k t₂]
  have harc : γ.arcLength (t₂ + (k : ℝ) * γ.period) (t₁ + (k : ℝ) * γ.period + γ.period) =
      γ.arcLength t₂ (t₁ + γ.period) := by
    rw [show t₁ + (k : ℝ) * γ.period + γ.period = (t₁ + γ.period) + (k : ℝ) * γ.period by ring]
    exact γ.arcLength_add_int_mul_period_left_right k t₂ (t₁ + γ.period)
  rw [harc]; ring_nf

/-- Canonical string-length function on `(γ.region)ᶜ` (returning `0` on `γ.region`), defined by
evaluating `stringLength` on the unique exterior tangency pair modulo `γ.period`. -/
def stringLengthAt (γ : ClosedConvexSmoothCurve) (P : ℝ × ℝ) : ℝ :=
  @dite ℝ (P ∉ γ.region ∧ ∃ p ∈ γ.tangentDomain, γ.tangentIntersect p.1 p.2 = P)
    (Classical.propDecidable _)
    (fun h ↦ γ.stringLength (Classical.choose h.2).1 (Classical.choose h.2).2)
    (fun _ ↦ 0)

/-- Definitional expansion of `stringLengthAt`. -/
lemma stringLengthAt_def (γ : ClosedConvexSmoothCurve) (P : ℝ × ℝ) :
    γ.stringLengthAt P =
      @dite ℝ (P ∉ γ.region ∧ ∃ p ∈ γ.tangentDomain, γ.tangentIntersect p.1 p.2 = P)
        (Classical.propDecidable _)
        (fun h ↦ γ.stringLength (Classical.choose h.2).1 (Classical.choose h.2).2)
        (fun _ ↦ 0) := rfl

lemma stringLengthAt_of_mem_region (γ : ClosedConvexSmoothCurve) {P : ℝ × ℝ}
    (hP : P ∈ γ.region) : γ.stringLengthAt P = 0 := by
  rw [stringLengthAt_def, dite_eq_right_of_eq_false (eq_false fun h ↦ h.1 hP)]

theorem stringLengthAt_tangentIntersect (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    γ.stringLengthAt (γ.tangentIntersect t₁ t₂) = γ.stringLength t₁ t₂ := by
  have hex : (γ.tangentIntersect t₁ t₂ ∉ γ.region) ∧
      ∃ p ∈ γ.tangentDomain, γ.tangentIntersect p.1 p.2 = γ.tangentIntersect t₁ t₂ :=
    ⟨γ.tangentIntersect_notMem_region hpos h, (t₁, t₂), h, rfl⟩
  rw [stringLengthAt_def, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hp_dom, hp_eq⟩ := Classical.choose_spec hex.2
  obtain ⟨k, hk1, hk2⟩ := γ.tangentIntersect_pair_unique hpos h hp_dom hp_eq
  rw [show (Classical.choose hex.2).1 = t₁ + k * γ.period from hk1,
    show (Classical.choose hex.2).2 = t₂ + k * γ.period from hk2,
    γ.stringLength_add_int_mul_period hpos k]

private lemma stringLength_partial_derivs {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    let v₁ := fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (1, 0)
    let v₂ := fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (0, 1)
    HasDerivAt (fun s ↦ γ.stringLength s t₂)
        (Dynamics.planarDot (γ.unitTangent t₁ - γ.unitTangent t₂) v₁) t₁ ∧
      HasDerivAt (fun s ↦ γ.stringLength t₁ s)
        (Dynamics.planarDot (γ.unitTangent t₁ - γ.unitTangent t₂) v₂) t₂ := by
  intro v₁ v₂
  obtain ⟨L, hL1, hL2, hF_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos h
  have hv₁ : HasDerivAt (fun s ↦ γ.tangentIntersect s t₂) v₁ t₁ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s, t₂)) (1, (0 : ℝ)) t₁ :=
      hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂)
    simpa only [v₁, hF_fd.fderiv, Function.comp_def] using hF_fd.comp_hasDerivAt t₁ hlin
  have hv₂ : HasDerivAt (fun s ↦ γ.tangentIntersect t₁ s) v₂ t₂ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (t₁, s)) ((0 : ℝ), 1) t₂ :=
      hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂)
    simpa only [v₂, hF_fd.fderiv, Function.comp_def] using hF_fd.comp_hasDerivAt t₂ hlin
  have hr1_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) :=
    (γ.contDiffOn_tangentRadius₁_pub.contDiffAt
      (γ.isOpen_tangentDomain.mem_nhds h)).differentiableAt (by simp)
  have hr2_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) (t₁, t₂) :=
    (γ.contDiffOn_tangentRadius₂_pub.contDiffAt
      (γ.isOpen_tangentDomain.mem_nhds h)).differentiableAt (by simp)
  have hu_dot_self : ∀ t, Dynamics.planarDot (γ.unitTangent t) (γ.unitTangent t) = 1 := fun t ↦ by
    rw [γ.planarDot_unitTangent, sub_self, Real.cos_zero]
  have hu_dot_deriv : ∀ t, Dynamics.planarDot (γ.unitTangent t) (deriv γ.unitTangent t) = 0 :=
    fun t ↦ by
      rw [(γ.hasDerivAt_unitTangent t).deriv]
      simp only [Dynamics.planarDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  have hsub_dot : ∀ (u w₁ w₂ : ℝ × ℝ),
      Dynamics.planarDot (u - w₁) w₂ =
        Dynamics.planarDot u w₂ - Dynamics.planarDot w₁ w₂ := fun u w₁ w₂ ↦ by
    simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub]; ring
  constructor
  · have hlin : HasDerivAt (fun s : ℝ ↦ (s, t₂)) (1, (0 : ℝ)) t₁ :=
      hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂)
    have hr1 : HasDerivAt (fun s ↦ γ.tangentRadius₁ s t₂)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) (1, 0)) t₁ := by
      simpa only [Function.comp_def] using hr1_diff.hasFDerivAt.comp_hasDerivAt t₁ hlin
    have hr2 : HasDerivAt (fun s ↦ γ.tangentRadius₂ s t₂)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) (t₁, t₂) (1, 0)) t₁ := by
      simpa only [Function.comp_def] using hr2_diff.hasFDerivAt.comp_hasDerivAt t₁ hlin
    have hd_rhs' := ((γ.contDiff.differentiable (by simp) t₁).hasDerivAt.add
      (hr1.smul (γ.contDiff_unitTangent.differentiable (by simp) t₁).hasDerivAt)
      ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (γ.tangentIntersect_def s t₂).symm)
    have hv1_eq := hv₁.unique hd_rhs'
    have hdot1 := congrArg (Dynamics.planarDot (γ.unitTangent t₁)) hv1_eq
    rw [planarDot_add_right, planarDot_add_right, γ.deriv_eq_planarNorm_smul_unitTangent t₁,
      planarDot_smul_right, planarDot_smul_right, planarDot_smul_right, hu_dot_self,
      hu_dot_deriv t₁, mul_one, mul_one, mul_zero, zero_add] at hdot1
    have hev : (fun s ↦ γ.curve t₂ - γ.tangentRadius₂ s t₂ • γ.unitTangent t₂) =ᶠ[𝓝 t₁]
        (fun s ↦ γ.tangentIntersect s t₂) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (γ.isOpen_tangentDomain.mem_nhds h)] with s hs
      exact (γ.tangentIntersect_eq_sub (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne').symm
    have hd_sub := ((hr2.smul_const (γ.unitTangent t₂)).const_sub
      (γ.curve t₂)).congr_of_eventuallyEq hev.symm
    have hv2_eq := hv₁.unique hd_sub
    have hdot2 := congrArg (Dynamics.planarDot (γ.unitTangent t₂)) hv2_eq
    rw [← neg_smul, planarDot_smul_right, hu_dot_self, mul_one] at hdot2
    have harc : HasDerivAt (fun s ↦ γ.arcLength t₂ (s + γ.period))
        (Dynamics.planarNorm (deriv γ.curve t₁)) t₁ := by
      have ha := (γ.hasDerivAt_arcLength_right t₂ (t₁ + γ.period)).scomp t₁
        ((hasDerivAt_id' t₁).add_const γ.period)
      simpa only [Function.comp_def, smul_eq_mul, one_mul, γ.periodic_deriv t₁] using ha
    refine ((hr1.add hr2).add harc).congr_deriv ?_
    linarith [hsub_dot (γ.unitTangent t₁) (γ.unitTangent t₂) v₁]
  · have hlin : HasDerivAt (fun s : ℝ ↦ (t₁, s)) ((0 : ℝ), 1) t₂ :=
      hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂)
    have hr1 : HasDerivAt (fun s ↦ γ.tangentRadius₁ t₁ s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) (0, 1)) t₂ := by
      simpa only [Function.comp_def] using hr1_diff.hasFDerivAt.comp_hasDerivAt t₂ hlin
    have hr2 : HasDerivAt (fun s ↦ γ.tangentRadius₂ t₁ s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) (t₁, t₂) (0, 1)) t₂ := by
      simpa only [Function.comp_def] using hr2_diff.hasFDerivAt.comp_hasDerivAt t₂ hlin
    have hd_lhs := ((hr1.smul_const (γ.unitTangent t₁)).const_add
      (γ.curve t₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (γ.tangentIntersect_def t₁ s).symm)
    have hv1_eq := hv₂.unique hd_lhs
    have hdot1 := congrArg (Dynamics.planarDot (γ.unitTangent t₁)) hv1_eq
    rw [planarDot_smul_right, hu_dot_self, mul_one] at hdot1
    have hev : (fun s ↦ γ.curve s - γ.tangentRadius₂ t₁ s • γ.unitTangent s) =ᶠ[𝓝 t₂]
        (fun s ↦ γ.tangentIntersect t₁ s) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (γ.isOpen_tangentDomain.mem_nhds h)] with s hs
      exact (γ.tangentIntersect_eq_sub (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne').symm
    have hd_sub := ((γ.contDiff.differentiable (by simp) t₂).hasDerivAt.sub
      (hr2.smul (γ.contDiff_unitTangent.differentiable (by simp) t₂).hasDerivAt)
      ).congr_of_eventuallyEq hev.symm
    have hv2_eq := hv₂.unique hd_sub
    have hdot2 := congrArg (Dynamics.planarDot (γ.unitTangent t₂)) hv2_eq
    rw [planarDot_sub_right, planarDot_add_right, γ.deriv_eq_planarNorm_smul_unitTangent t₂,
      planarDot_smul_right, planarDot_smul_right, planarDot_smul_right, hu_dot_self,
      hu_dot_deriv t₂, mul_one, mul_one, mul_zero, zero_add] at hdot2
    have harc := γ.hasDerivAt_arcLength_left t₂ (t₁ + γ.period)
    refine ((hr1.add hr2).add harc).congr_deriv ?_
    linarith [hsub_dot (γ.unitTangent t₁) (γ.unitTangent t₂) v₂]

theorem hasDerivAt_stringLength_left (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    let Δ := γ.turningAngle t₂ - γ.turningAngle t₁
    let d := (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / Real.sin Δ) * (Real.cos Δ - 1)
    HasDerivAt (fun s ↦ γ.stringLength s t₂) d t₁ ∧ d < 0 := by
  intro Δ d
  obtain ⟨L, hL1, -, hF_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos h
  obtain ⟨hd, -⟩ := γ.stringLength_partial_derivs hpos h
  have hv1 : fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (1, 0) =
      (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / Real.sin Δ) • γ.unitTangent t₂ := by
    rw [hF_fd.fderiv, ContinuousLinearEquiv.coe_coe, hL1]
  rw [hv1] at hd
  have hval : Dynamics.planarDot (γ.unitTangent t₁ - γ.unitTangent t₂)
      ((γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / Real.sin Δ) • γ.unitTangent t₂) = d := by
    simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    have hdot12 : (γ.unitTangent t₁).1 * (γ.unitTangent t₂).1 +
        (γ.unitTangent t₁).2 * (γ.unitTangent t₂).2 = Real.cos Δ := γ.planarDot_unitTangent t₁ t₂
    have hdot22 : (γ.unitTangent t₂).1 * (γ.unitTangent t₂).1 +
        (γ.unitTangent t₂).2 * (γ.unitTangent t₂).2 = 1 := by
      simpa [Dynamics.planarDot_apply, sub_self] using γ.planarDot_unitTangent t₂ t₂
    linear_combination (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / Real.sin Δ) *
      (hdot12 - hdot22)
  rw [hval] at hd
  have hr1 := γ.tangentRadius₁_pos hpos h
  have hθ1 := γ.deriv_turningAngle_pos hpos t₁
  have hsin := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hcos : Real.cos Δ < 1 := by nlinarith [Real.cos_sq_add_sin_sq Δ, sq_pos_of_pos hsin]
  exact ⟨hd, mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hcos)⟩

theorem hasDerivAt_stringLength_right (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    let Δ := γ.turningAngle t₂ - γ.turningAngle t₁
    let d := (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / Real.sin Δ) * (1 - Real.cos Δ)
    HasDerivAt (fun s ↦ γ.stringLength t₁ s) d t₂ ∧ 0 < d := by
  intro Δ d
  obtain ⟨L, -, hL2, hF_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos h
  obtain ⟨-, hd⟩ := γ.stringLength_partial_derivs hpos h
  have hv2 : fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (0, 1) =
      (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / Real.sin Δ) • γ.unitTangent t₁ := by
    rw [hF_fd.fderiv, ContinuousLinearEquiv.coe_coe, hL2]
  rw [hv2] at hd
  have hval : Dynamics.planarDot (γ.unitTangent t₁ - γ.unitTangent t₂)
      ((γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / Real.sin Δ) • γ.unitTangent t₁) = d := by
    simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    have hdot11 : (γ.unitTangent t₁).1 * (γ.unitTangent t₁).1 +
        (γ.unitTangent t₁).2 * (γ.unitTangent t₁).2 = 1 := by
      simpa [Dynamics.planarDot_apply, sub_self] using γ.planarDot_unitTangent t₁ t₁
    have hdot21 : (γ.unitTangent t₂).1 * (γ.unitTangent t₁).1 +
        (γ.unitTangent t₂).2 * (γ.unitTangent t₁).2 = Real.cos Δ := by
      have h12 := γ.planarDot_unitTangent t₁ t₂
      simp only [Dynamics.planarDot_apply] at h12
      linarith
    linear_combination (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / Real.sin Δ) *
      (hdot11 - hdot21)
  rw [hval] at hd
  have hr2 := γ.tangentRadius₂_pos hpos h
  have hθ2 := γ.deriv_turningAngle_pos hpos t₂
  have hsin := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hcos : Real.cos Δ < 1 := by nlinarith [Real.cos_sq_add_sin_sq Δ, sq_pos_of_pos hsin]
  exact ⟨hd, mul_pos (by positivity) (sub_pos.mpr hcos)⟩

lemma unitTangent_sub_ne_zero (γ : ClosedConvexSmoothCurve) {t₁ t₂ : ℝ}
    (h : (t₁, t₂) ∈ γ.tangentDomain) : γ.unitTangent t₁ - γ.unitTangent t₂ ≠ 0 := by
  intro h0
  have heq : γ.unitTangent t₁ = γ.unitTangent t₂ := sub_eq_zero.mp h0
  have hsin := γ.planarDet_unitTangent t₁ t₂
  rw [heq, Dynamics.planarDet_self] at hsin
  exact (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne hsin

theorem contDiffOn_stringLengthAt (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented) :
    ContDiffOn ℝ ∞ γ.stringLengthAt (γ.region)ᶜ := by
  intro P₀ hP₀
  obtain ⟨⟨t₁, t₂⟩, hdom, hP₀_eq⟩ := γ.surjOn_tangentIntersect hpos hP₀
  obtain ⟨U, inv, hU_open, hFU, hinv_cd, -, hinv_spec⟩ :=
    γ.exists_localInverse_tangentIntersect hpos hdom
  change γ.tangentIntersect t₁ t₂ = P₀ at hP₀_eq
  rw [hP₀_eq] at hFU
  have hS_cd : ContDiffAt ℝ ∞ (fun P ↦ γ.stringLength (inv P).1 (inv P).2) P₀ :=
    (γ.contDiffOn_stringLength.contDiffAt (γ.isOpen_tangentDomain.mem_nhds
      (hinv_spec P₀ hFU).1)).comp P₀ (hinv_cd.contDiffAt (hU_open.mem_nhds hFU))
  have hev : (fun P ↦ γ.stringLength (inv P).1 (inv P).2) =ᶠ[𝓝 P₀] γ.stringLengthAt := by
    filter_upwards [hU_open.mem_nhds hFU] with P hP
    obtain ⟨hp_dom, hp_eq⟩ := hinv_spec P hP
    conv_rhs => rw [← hp_eq]
    exact (γ.stringLengthAt_tangentIntersect hpos hp_dom).symm
  exact (hS_cd.congr_of_eventuallyEq hev.symm).contDiffWithinAt

theorem hasFDerivAt_stringLengthAt (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented)
    {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    HasFDerivAt γ.stringLengthAt (planarDotCLM (γ.unitTangent t₁ - γ.unitTangent t₂))
      (γ.tangentIntersect t₁ t₂) := by
  let P₀ := γ.tangentIntersect t₁ t₂
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ γ.tangentIntersect p.1 p.2
  let G : (ℝ × ℝ) →L[ℝ] ℝ := planarDotCLM (γ.unitTangent t₁ - γ.unitTangent t₂)
  obtain ⟨L, -, -, hF_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos h
  obtain ⟨U, inv, hU_open, hFU, hinv_cd, hinv_self, hinv_spec⟩ :=
    γ.exists_localInverse_tangentIntersect hpos h
  have hinv_diff : DifferentiableAt ℝ inv P₀ :=
    (hinv_cd.contDiffAt (hU_open.mem_nhds hFU)).differentiableAt (by simp)
  have hF_inv_ev : (F ∘ inv) =ᶠ[𝓝 P₀] id := by
    filter_upwards [hU_open.mem_nhds hFU] with P hP
    exact (hinv_spec P hP).2
  have hcomp_id : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp (fderiv ℝ inv P₀) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hc := (hinv_self ▸ hF_fd).comp P₀ hinv_diff.hasFDerivAt
    exact (hc.congr_of_eventuallyEq hF_inv_ev.symm).unique (hasFDerivAt_id P₀)
  have hinv_fd : HasFDerivAt inv (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) P₀ := by
    refine hinv_diff.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (fun M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L.symm (M v)) hcomp_id
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hv
  have hS_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ γ.stringLength p.1 p.2)
      (G.comp (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (t₁, t₂) := by
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ γ.stringLength p.1 p.2) (t₁, t₂) :=
      (γ.contDiffOn_stringLength.contDiffAt
        (γ.isOpen_tangentDomain.mem_nhds h)).differentiableAt (by simp)
    obtain ⟨hd1, hd2⟩ := γ.stringLength_partial_derivs hpos h
    have hc1 := hdiff.hasFDerivAt.comp_hasDerivAt t₁
      (hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂))
    have hc2 := hdiff.hasFDerivAt.comp_hasDerivAt t₂
      (hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂))
    have hL1 : fderiv ℝ (fun p : ℝ × ℝ ↦ γ.stringLength p.1 p.2) (t₁, t₂) (1, 0) =
        G (L (1, 0)) := by
      rw [show G (L (1, 0)) = Dynamics.planarDot (γ.unitTangent t₁ - γ.unitTangent t₂)
        (fderiv ℝ F (t₁, t₂) (1, 0)) by rw [hF_fd.fderiv]; rfl]
      exact hc1.unique hd1
    have hL2 : fderiv ℝ (fun p : ℝ × ℝ ↦ γ.stringLength p.1 p.2) (t₁, t₂) (0, 1) =
        G (L (0, 1)) := by
      rw [show G (L (0, 1)) = Dynamics.planarDot (γ.unitTangent t₁ - γ.unitTangent t₂)
        (fderiv ℝ F (t₁, t₂) (0, 1)) by rw [hF_fd.fderiv]; rfl]
      exact hc2.unique hd2
    refine hdiff.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • ((0 : ℝ), 1) := by ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul, hL1, hL2]
    conv_rhs => rw [hp, map_add, map_smul, map_smul]
    rfl
  have hcomp_S := (hinv_self ▸ hS_fd).comp P₀ hinv_fd
  have hG_eq : (G.comp (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).comp
      (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = G :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rw [hG_eq] at hcomp_S
  refine hcomp_S.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hFU] with P hP
  obtain ⟨hp_dom, hp_eq⟩ := hinv_spec P hP
  change γ.stringLengthAt P = γ.stringLength (inv P).1 (inv P).2
  conv_lhs => rw [← hp_eq]
  exact γ.stringLengthAt_tangentIntersect hpos hp_dom

/-! #### Opposite turning-angle point and boundary asymptotics -/

lemma existsUnique_opposite_turningAngle (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (t₁ : ℝ) :
    ∃! t_opp : ℝ, t_opp ∈ Set.Ioo t₁ (t₁ + γ.period) ∧
      γ.turningAngle t_opp = γ.turningAngle t₁ + Real.pi := by
  have hθT := γ.turningAngle_add_period hpos t₁
  have hpi : γ.turningAngle t₁ + Real.pi ∈
      Set.Icc (γ.turningAngle t₁) (γ.turningAngle (t₁ + γ.period)) := by
    rw [hθT]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨t_opp, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by linarith [γ.period_pos])
    γ.contDiff_turningAngle.continuous.continuousOn hpi
  have ht_Ioo : t_opp ∈ Set.Ioo t₁ (t₁ + γ.period) :=
    ⟨lt_of_le_of_ne ht_Icc.1 fun h ↦ by rw [← h] at ht_eq; linarith [Real.pi_pos],
      lt_of_le_of_ne ht_Icc.2 fun h ↦ by rw [h, hθT] at ht_eq; linarith [Real.pi_pos]⟩
  refine ⟨t_opp, ⟨ht_Ioo, ht_eq⟩, fun s ⟨_, hs_eq⟩ ↦ ?_⟩
  exact (γ.strictMono_turningAngle hpos).injective (hs_eq.trans ht_eq.symm)

lemma mem_tangentDomain_iff_mem_Ioo (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t_opp t₂ : ℝ}
    (ht_opp : γ.turningAngle t_opp = γ.turningAngle t₁ + Real.pi) :
    (t₁, t₂) ∈ γ.tangentDomain ↔ t₂ ∈ Set.Ioo t₁ t_opp := by
  have hmono := γ.strictMono_turningAngle hpos
  rw [mem_tangentDomain_iff, sub_pos, sub_lt_iff_lt_add', ← ht_opp,
    hmono.lt_iff_lt, hmono.lt_iff_lt]
  rfl

private lemma tendsto_tangentRadius_zero_right (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (t₁ : ℝ) :
    Tendsto (fun s ↦ γ.tangentRadius₁ t₁ s) (nhdsWithin t₁ (Set.Ioi t₁)) (𝓝 0) ∧
      Tendsto (fun s ↦ γ.tangentRadius₂ t₁ s) (nhdsWithin t₁ (Set.Ioi t₁)) (𝓝 0) := by
  let num₁ : ℝ → ℝ := fun s ↦ Dynamics.planarDet (γ.unitTangent s) (γ.curve t₁ - γ.curve s)
  let num₂ : ℝ → ℝ := fun s ↦ Dynamics.planarDet (γ.unitTangent t₁) (γ.curve s - γ.curve t₁)
  let den : ℝ → ℝ := fun s ↦ Real.sin (γ.turningAngle s - γ.turningAngle t₁)
  have hnum1_0 : num₁ t₁ = 0 := by simp [num₁]
  have hnum2_0 : num₂ t₁ = 0 := by simp [num₂]
  have hden_0 : den t₁ = 0 := by simp [den]
  have hnum1_der : HasDerivAt num₁ 0 t₁ := by
    have hu := γ.hasDerivAt_unitTangent t₁
    have hsub := (γ.contDiff.differentiable (by simp) t₁).hasDerivAt.const_sub (γ.curve t₁)
    have hu1 : HasDerivAt (fun s ↦ (γ.unitTangent s).1)
        (deriv γ.turningAngle t₁ * -(γ.unitTangent t₁).2) t₁ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₁ hu
    have hu2 : HasDerivAt (fun s ↦ (γ.unitTangent s).2)
        (deriv γ.turningAngle t₁ * (γ.unitTangent t₁).1) t₁ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₁ hu
    have hs1 : HasDerivAt (fun s ↦ (γ.curve t₁ - γ.curve s).1) (-(deriv γ.curve t₁).1) t₁ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₁ hsub
    have hs2 : HasDerivAt (fun s ↦ (γ.curve t₁ - γ.curve s).2) (-(deriv γ.curve t₁).2) t₁ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₁ hsub
    refine ((hu1.mul hs2).sub (hu2.mul hs1)).congr_deriv ?_
    have hcross : (γ.unitTangent t₁).1 * (deriv γ.curve t₁).2 -
        (γ.unitTangent t₁).2 * (deriv γ.curve t₁).1 = 0 := by
      change Dynamics.planarDet (γ.unitTangent t₁) (deriv γ.curve t₁) = 0
      rw [γ.deriv_eq_planarNorm_smul_unitTangent t₁, planarDet_smul_right,
        Dynamics.planarDet_self, mul_zero]
    simp only [sub_self, Prod.fst_zero, Prod.snd_zero, mul_zero]
    linarith [hcross]
  have hnum2_der : HasDerivAt num₂ 0 t₁ := by
    let L : (ℝ × ℝ) →L[ℝ] ℝ :=
      (γ.unitTangent t₁).1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
      (γ.unitTangent t₁).2 • ContinuousLinearMap.fst ℝ ℝ ℝ
    have hc := L.hasFDerivAt.comp_hasDerivAt t₁
      ((γ.contDiff.differentiable (by simp) t₁).hasDerivAt.sub_const (γ.curve t₁))
    refine hc.congr_deriv ?_
    change Dynamics.planarDet (γ.unitTangent t₁) (deriv γ.curve t₁) = 0
    rw [γ.deriv_eq_planarNorm_smul_unitTangent t₁, planarDet_smul_right,
      Dynamics.planarDet_self, mul_zero]
  have hden_der : HasDerivAt den (deriv γ.turningAngle t₁) t₁ := by
    have hθ : HasDerivAt (fun s ↦ γ.turningAngle s - γ.turningAngle t₁)
        (deriv γ.turningAngle t₁) t₁ :=
      ((γ.hasDerivAt_turningAngle t₁).sub_const _).congr_deriv
        (γ.hasDerivAt_turningAngle t₁).deriv.symm
    simpa [den, sub_self, Real.cos_zero] using hθ.sin
  have hθ_pos : deriv γ.turningAngle t₁ ≠ 0 := (γ.deriv_turningAngle_pos hpos t₁).ne'
  have hslope1 := (hasDerivAt_iff_tendsto_slope.mp hnum1_der).mono_left
    (nhdsWithin_mono t₁ (show Set.Ioi t₁ ⊆ {t₁}ᶜ from fun _ hx ↦ ne_of_gt hx))
  have hslope2 := (hasDerivAt_iff_tendsto_slope.mp hnum2_der).mono_left
    (nhdsWithin_mono t₁ (show Set.Ioi t₁ ⊆ {t₁}ᶜ from fun _ hx ↦ ne_of_gt hx))
  have hsloped := (hasDerivAt_iff_tendsto_slope.mp hden_der).mono_left
    (nhdsWithin_mono t₁ (show Set.Ioi t₁ ⊆ {t₁}ᶜ from fun _ hx ↦ ne_of_gt hx))
  have hev1 : (slope num₁ t₁ / slope den t₁) =ᶠ[nhdsWithin t₁ (Set.Ioi t₁)]
      (fun s ↦ γ.tangentRadius₁ t₁ s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
    rw [Pi.div_apply, slope_def_field, slope_def_field, hnum1_0, hden_0, sub_zero, sub_zero,
      div_div_div_cancel_right₀ hne, γ.tangentRadius₁_def]
  have hev2 : (slope num₂ t₁ / slope den t₁) =ᶠ[nhdsWithin t₁ (Set.Ioi t₁)]
      (fun s ↦ γ.tangentRadius₂ t₁ s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
    rw [Pi.div_apply, slope_def_field, slope_def_field, hnum2_0, hden_0, sub_zero, sub_zero,
      div_div_div_cancel_right₀ hne, γ.tangentRadius₂_def]
  have hlim1 : Tendsto (slope num₁ t₁ / slope den t₁) (nhdsWithin t₁ (Set.Ioi t₁)) (𝓝 0) := by
    simpa only [zero_div] using hslope1.div hsloped hθ_pos
  have hlim2 : Tendsto (slope num₂ t₁ / slope den t₁) (nhdsWithin t₁ (Set.Ioi t₁)) (𝓝 0) := by
    simpa only [zero_div] using hslope2.div hsloped hθ_pos
  exact ⟨hlim1.congr' hev1, hlim2.congr' hev2⟩

theorem tendsto_stringLength_right_nhdsGT (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (t₁ : ℝ) :
    Tendsto (fun s ↦ γ.stringLength t₁ s) (nhdsWithin t₁ (Set.Ioi t₁)) (𝓝 γ.perimeter) := by
  obtain ⟨hr1, hr2⟩ := γ.tendsto_tangentRadius_zero_right hpos t₁
  have harc : Tendsto (fun s ↦ γ.arcLength s (t₁ + γ.period))
      (nhdsWithin t₁ (Set.Ioi t₁)) (𝓝 γ.perimeter) := by
    have hc : Continuous (fun s ↦ γ.arcLength s (t₁ + γ.period)) :=
      (γ.contDiff_arcLength.comp (contDiff_id.prodMk contDiff_const)).continuous
    simpa [γ.arcLength_self_add_period t₁] using
      (hc.continuousAt (x := t₁)).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [stringLength_def, zero_add] using (hr1.add hr2).add harc

theorem tendsto_stringLength_right_nhdsLT (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t_opp : ℝ}
    (ht_opp : t_opp ∈ Set.Ioo t₁ (t₁ + γ.period) ∧
      γ.turningAngle t_opp = γ.turningAngle t₁ + Real.pi) :
    Tendsto (fun s ↦ γ.stringLength t₁ s) (nhdsWithin t_opp (Set.Iio t_opp)) atTop := by
  let num₁ : ℝ → ℝ := fun s ↦ Dynamics.planarDet (γ.unitTangent s) (γ.curve t₁ - γ.curve s)
  let den : ℝ → ℝ := fun s ↦ Real.sin (γ.turningAngle s - γ.turningAngle t₁)
  have hnum_pos : 0 < num₁ t_opp := by
    dsimp only [num₁]
    rw [← γ.periodic t₁]
    exact γ.planarDet_unitTangent_sub_pos hpos t_opp
      ⟨ht_opp.1.2, by linarith [ht_opp.1.1]⟩
  have hnum_cont : Tendsto num₁ (nhdsWithin t_opp (Set.Iio t_opp)) (𝓝 (num₁ t_opp)) := by
    have hc : Continuous num₁ := by
      simp only [num₁, Dynamics.planarDet_apply]
      exact ((continuous_fst.comp γ.contDiff_unitTangent.continuous).mul
        (continuous_const.sub (continuous_snd.comp γ.contDiff.continuous))).sub
        ((continuous_snd.comp γ.contDiff_unitTangent.continuous).mul
        (continuous_const.sub (continuous_fst.comp γ.contDiff.continuous)))
    exact (hc.continuousAt (x := t_opp)).tendsto.mono_left nhdsWithin_le_nhds
  have hden_cont : Tendsto den (nhdsWithin t_opp (Set.Iio t_opp)) (𝓝 0) := by
    have hc : Continuous den := Real.continuous_sin.comp
      (γ.contDiff_turningAngle.continuous.sub continuous_const)
    have h0 : den t_opp = 0 := by simp [den, ht_opp.2]
    simpa [h0] using (hc.continuousAt (x := t_opp)).tendsto.mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ s in nhdsWithin t_opp (Set.Iio t_opp), 0 < den s := by
    filter_upwards [Ioo_mem_nhdsLT ht_opp.1.1] with s hs
    have hdom := (γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp.2).mpr hs
    exact Real.sin_pos_of_pos_of_lt_pi hdom.1 hdom.2
  have hinv_atTop : Tendsto (fun s ↦ (den s)⁻¹) (nhdsWithin t_opp (Set.Iio t_opp)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hden_cont hden_pos)
  have hr1_atTop : Tendsto (fun s ↦ γ.tangentRadius₁ t₁ s)
      (nhdsWithin t_opp (Set.Iio t_opp)) atTop := by
    have hmul := hnum_cont.pos_mul_atTop hnum_pos hinv_atTop
    simpa only [div_eq_mul_inv, γ.tangentRadius₁_def] using hmul
  refine tendsto_atTop_mono' _ ?_ hr1_atTop
  filter_upwards [Ioo_mem_nhdsLT ht_opp.1.1] with s hs
  have hdom := (γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp.2).mpr hs
  have hr2 : 0 ≤ γ.tangentRadius₂ t₁ s := (γ.tangentRadius₂_pos hpos hdom).le
  have harc : 0 ≤ γ.arcLength s (t₁ + γ.period) :=
    γ.arcLength_nonneg_of_le (γ.mem_Ioo_of_mem_tangentDomain hpos hdom).2.le
  rw [γ.stringLength_def]; linarith

private lemma strictMonoOn_stringLength_right (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) (t₁ t_opp : ℝ)
    (ht_opp : γ.turningAngle t_opp = γ.turningAngle t₁ + Real.pi) :
    StrictMonoOn (fun s ↦ γ.stringLength t₁ s) (Set.Ioo t₁ t_opp) := by
  have hcont : ContinuousOn (fun s ↦ γ.stringLength t₁ s) (Set.Ioo t₁ t_opp) := by
    intro s hs
    have hdom := (γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp).mpr hs
    exact ((γ.contDiffOn_stringLength.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx ↦ (γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp).mpr hx)).continuousOn) s hs
  refine strictMonoOn_of_deriv_pos (convex_Ioo t₁ t_opp) hcont fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  obtain ⟨hd, hpos_d⟩ := γ.hasDerivAt_stringLength_right hpos
    ((γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp).mpr hs)
  rwa [hd.deriv]

theorem perimeter_lt_stringLength (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    γ.perimeter < γ.stringLength t₁ t₂ := by
  obtain ⟨t_opp, ht_opp, -⟩ := γ.existsUnique_opposite_turningAngle hpos t₁
  have ht2 : t₂ ∈ Set.Ioo t₁ t_opp := (γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp.2).mp h
  let m := (t₁ + t₂) / 2
  have hm_Ioo : m ∈ Set.Ioo t₁ t_opp :=
    ⟨by dsimp [m]; linarith [ht2.1], by dsimp [m]; linarith [ht2.1, ht2.2]⟩
  have hmono := γ.strictMonoOn_stringLength_right hpos t₁ t_opp ht_opp.2
  have hm_lt : γ.stringLength t₁ m < γ.stringLength t₁ t₂ :=
    hmono hm_Ioo ht2 (by dsimp [m]; linarith [ht2.1])
  have hle : γ.perimeter ≤ γ.stringLength t₁ m := by
    have hmem : Set.Ioo t₁ m ∈ nhdsWithin t₁ (Set.Ioi t₁) :=
      Ioo_mem_nhdsGT (by dsimp [m]; linarith [ht2.1])
    have hev : ∀ᶠ s in nhdsWithin t₁ (Set.Ioi t₁),
        γ.stringLength t₁ s ≤ γ.stringLength t₁ m := by
      filter_upwards [hmem] with s hs
      exact (hmono ⟨hs.1, hs.2.trans hm_Ioo.2⟩ hm_Ioo hs.2).le
    exact le_of_tendsto (γ.tendsto_stringLength_right_nhdsGT hpos t₁) hev
  exact lt_of_le_of_lt hle hm_lt

theorem perimeter_lt_stringLengthAt (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {P : ℝ × ℝ} (hP : P ∉ γ.region) :
    γ.perimeter < γ.stringLengthAt P := by
  obtain ⟨⟨t₁, t₂⟩, hdom, hP_eq⟩ := γ.surjOn_tangentIntersect hpos hP
  rw [← hP_eq, γ.stringLengthAt_tangentIntersect hpos hdom]
  exact γ.perimeter_lt_stringLength hpos hdom

end StringLength

/-! ### Conjugate Parameter and Global String-Construction Billiard Table -/

section StringBilliardTable

theorem existsUnique_stringConjugate (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    ∃! t₂ : ℝ, (t₁, t₂) ∈ γ.tangentDomain ∧ γ.stringLength t₁ t₂ = L := by
  obtain ⟨t_opp, ht_opp, -⟩ := γ.existsUnique_opposite_turningAngle hpos t₁
  have hmono := γ.strictMonoOn_stringLength_right hpos t₁ t_opp ht_opp.2
  have ha_ev : ∀ᶠ s in nhdsWithin t₁ (Set.Ioi t₁),
      s ∈ Set.Ioo t₁ t_opp ∧ γ.stringLength t₁ s < L :=
    Filter.inter_mem (Ioo_mem_nhdsGT ht_opp.1.1)
      ((γ.tendsto_stringLength_right_nhdsGT hpos t₁).eventually (gt_mem_nhds hL))
  have hb_ev : ∀ᶠ s in nhdsWithin t_opp (Set.Iio t_opp),
      s ∈ Set.Ioo t₁ t_opp ∧ L < γ.stringLength t₁ s :=
    Filter.inter_mem (Ioo_mem_nhdsLT ht_opp.1.1)
      ((γ.tendsto_stringLength_right_nhdsLT hpos ht_opp).eventually (eventually_gt_atTop L))
  obtain ⟨a, ha_Ioo, ha_lt⟩ := ha_ev.exists
  obtain ⟨b, hb_Ioo, hb_gt⟩ := hb_ev.exists
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt
    have := hmono hb_Ioo ha_Ioo hlt
    linarith
  have hcont : ContinuousOn (fun s ↦ γ.stringLength t₁ s) (Set.Icc a b) := by
    have hcd := γ.contDiffOn_stringLength.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun s (hs : s ∈ Set.Icc a b) ↦ (γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp.2).mpr
        ⟨lt_of_lt_of_le ha_Ioo.1 hs.1, lt_of_le_of_lt hs.2 hb_Ioo.2⟩
    exact hcd.continuousOn
  obtain ⟨t₂, ht₂_Icc, ht₂_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  have ht₂_Ioo : t₂ ∈ Set.Ioo t₁ t_opp :=
    ⟨lt_of_lt_of_le ha_Ioo.1 ht₂_Icc.1, lt_of_le_of_lt ht₂_Icc.2 hb_Ioo.2⟩
  refine ⟨t₂, ⟨(γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp.2).mpr ht₂_Ioo, ht₂_eq⟩, ?_⟩
  rintro s ⟨hs_dom, hs_eq⟩
  exact hmono.injOn ((γ.mem_tangentDomain_iff_mem_Ioo hpos ht_opp.2).mp hs_dom) ht₂_Ioo
    (hs_eq.trans ht₂_eq.symm)

/-- Conjugate parameter `t₂ = γ.stringConjugate L t₁` determined uniquely by `(t₁, t₂) ∈ Ω` and
`γ.stringLength t₁ t₂ = L` for `L > γ.perimeter`. -/
def stringConjugate (γ : ClosedConvexSmoothCurve) (L t₁ : ℝ) : ℝ :=
  @dite ℝ (∃ t₂ : ℝ, (t₁, t₂) ∈ γ.tangentDomain ∧ γ.stringLength t₁ t₂ = L)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ t₁)

lemma mem_tangentDomain_stringConjugate (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    (t₁, γ.stringConjugate L t₁) ∈ γ.tangentDomain := by
  have hex := (γ.existsUnique_stringConjugate hpos hL t₁).exists
  rw [stringConjugate, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

lemma stringLength_stringConjugate (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    γ.stringLength t₁ (γ.stringConjugate L t₁) = L := by
  have hex := (γ.existsUnique_stringConjugate hpos hL t₁).exists
  rw [stringConjugate, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

lemma stringConjugate_eq_of_eq (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L t₁ t₂ : ℝ} (hL : γ.perimeter < L)
    (hdom : (t₁, t₂) ∈ γ.tangentDomain) (hlen : γ.stringLength t₁ t₂ = L) :
    γ.stringConjugate L t₁ = t₂ :=
  (γ.existsUnique_stringConjugate hpos hL t₁).unique
    ⟨γ.mem_tangentDomain_stringConjugate hpos hL t₁, γ.stringLength_stringConjugate hpos hL t₁⟩
    ⟨hdom, hlen⟩

lemma stringConjugate_add_period (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    γ.stringConjugate L (t₁ + γ.period) = γ.stringConjugate L t₁ + γ.period := by
  have hdom : (t₁ + γ.period, γ.stringConjugate L t₁ + γ.period) ∈ γ.tangentDomain := by
    have h := γ.mem_tangentDomain_stringConjugate hpos hL t₁
    rw [mem_tangentDomain_iff, γ.turningAngle_add_period hpos, γ.turningAngle_add_period hpos]
    simpa [mem_tangentDomain_iff] using h
  have hlen : γ.stringLength (t₁ + γ.period) (γ.stringConjugate L t₁ + γ.period) = L := by
    have h := γ.stringLength_add_int_mul_period hpos 1 t₁ (γ.stringConjugate L t₁)
    simp only [Int.cast_one, one_mul] at h
    rw [h, γ.stringLength_stringConjugate hpos hL t₁]
  exact γ.stringConjugate_eq_of_eq hpos hL hdom hlen

private lemma stringConjugate_local_implicit (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    let t₂ := γ.stringConjugate L t₁
    let g' := (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁) /
      (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂)
    ContDiffAt ℝ ∞ (γ.stringConjugate L) t₁ ∧
      HasDerivAt (γ.stringConjugate L) g' t₁ ∧ 0 < g' := by
  intro t₂ g'
  let Δ := γ.turningAngle t₂ - γ.turningAngle t₁
  have hdom := γ.mem_tangentDomain_stringConjugate hpos hL t₁
  have hlen := γ.stringLength_stringConjugate hpos hL t₁
  let f : ℝ × ℝ → ℝ := fun p ↦ γ.stringLength p.1 p.2
  have hf_cd : ContDiffAt ℝ ∞ f (t₁, t₂) :=
    γ.contDiffOn_stringLength.contDiffAt (γ.isOpen_tangentDomain.mem_nhds hdom)
  obtain ⟨hd1, hd1_neg⟩ := γ.hasDerivAt_stringLength_left hpos hdom
  obtain ⟨hd2, hd2_pos⟩ := γ.hasDerivAt_stringLength_right hpos hdom
  let c₁ := (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / Real.sin Δ) * (Real.cos Δ - 1)
  let c₂ := (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / Real.sin Δ) * (1 - Real.cos Δ)
  have hf_diff : DifferentiableAt ℝ f (t₁, t₂) := hf_cd.differentiableAt (by simp)
  have hfd1 : fderiv ℝ f (t₁, t₂) (1, 0) = c₁ := by
    have hc1 := hf_diff.hasFDerivAt.comp_hasDerivAt t₁
      (hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂))
    exact hc1.unique hd1
  have hfd2 : fderiv ℝ f (t₁, t₂) (0, 1) = c₂ := by
    have hc2 := hf_diff.hasFDerivAt.comp_hasDerivAt t₂
      (hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂))
    exact hc2.unique hd2
  have hc2_ne : c₂ ≠ 0 := hd2_pos.ne'
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun y ↦ c₂ * y
      invFun := fun y ↦ c₂⁻¹ * y
      left_inv := fun y ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc2_ne, one_mul]
      right_inv := fun y ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc2_ne, one_mul]
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ by simp [mul_left_comm]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hL2_eq : fderiv ℝ f (t₁, t₂) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ = (e : ℝ →L[ℝ] ℝ) := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hy : (0, y) = y • ((0 : ℝ), 1) := by ext <;> simp
    change fderiv ℝ f (t₁, t₂) (0, y) = e y
    rw [hy, map_smul, hfd2, smul_eq_mul, mul_comm]; rfl
  have hif₂ : (fderiv ℝ f (t₁, t₂) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨e, hL2_eq.symm⟩
  let ψ := hf_cd.implicitFunction (by simp) hif₂
  have hψ_cd : ContDiffAt ℝ ∞ ψ t₁ := hf_cd.contDiffAt_implicitFunction (by simp) hif₂
  have hψ_fd := hf_cd.hasStrictFDerivAt_implicitFunction (by simp) hif₂
  have hψ_self : ψ t₁ = t₂ := hf_cd.implicitFunction_apply_self (by simp) hif₂
  have hev_dom : ∀ᶠ x in 𝓝 t₁, (x, ψ x) ∈ γ.tangentDomain :=
    (continuousAt_id.prodMk hψ_cd.continuousAt).preimage_mem_nhds
      (by rw [hψ_self]; exact γ.isOpen_tangentDomain.mem_nhds hdom)
  have hev_eq : γ.stringConjugate L =ᶠ[𝓝 t₁] ψ := by
    filter_upwards [hev_dom, hf_cd.eventually_apply_implicitFunction (by simp) hif₂]
      with x hx_dom hx_f
    exact γ.stringConjugate_eq_of_eq hpos hL hx_dom (hx_f.trans hlen)
  have hder_val : (-(fderiv ℝ f (t₁, t₂) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
      (fderiv ℝ f (t₁, t₂) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 = g' := by
    have heq_inv : (fderiv ℝ f (t₁, t₂) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse =
        (e.symm : ℝ →L[ℝ] ℝ) := by
      rw [hL2_eq]; exact ContinuousLinearMap.inverse_equiv e
    simp only [ContinuousLinearMap.comp_apply, neg_apply, heq_inv]
    change -(c₂⁻¹ * fderiv ℝ f (t₁, t₂) (1, 0)) = g'
    rw [hfd1]
    dsimp only [c₁, c₂, g', Δ, t₂] at *
    let δ := γ.turningAngle (γ.stringConjugate L t₁) - γ.turningAngle t₁
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hdom.1 hdom.2
    have hcos_ne : 1 - Real.cos δ ≠ 0 :=
      (sub_pos.mpr (by nlinarith [Real.cos_sq_add_sin_sq δ, sq_pos_of_pos hsin_pos])).ne'
    have hr2_ne : γ.tangentRadius₂ t₁ (γ.stringConjugate L t₁) ≠ 0 :=
      (γ.tangentRadius₂_pos hpos hdom).ne'
    have hθ2_ne : deriv γ.turningAngle (γ.stringConjugate L t₁) ≠ 0 :=
      (γ.deriv_turningAngle_pos hpos _).ne'
    change -(c₂⁻¹ * c₁) = g'
    dsimp only [c₁, c₂, g', Δ, t₂, δ] at *
    field_simp [hsin_pos.ne', hcos_ne, hr2_ne, hθ2_ne]
    ring
  have hg'_pos : 0 < g' := by
    have hr1 := γ.tangentRadius₁_pos hpos hdom
    have hr2 := γ.tangentRadius₂_pos hpos hdom
    have hθ1 := γ.deriv_turningAngle_pos hpos t₁
    have hθ2 := γ.deriv_turningAngle_pos hpos t₂
    dsimp only [g']; positivity
  refine ⟨hψ_cd.congr_of_eventuallyEq hev_eq, ?_, hg'_pos⟩
  have hd_ψ : HasDerivAt ψ g' t₁ := hder_val ▸ hψ_fd.hasFDerivAt.hasDerivAt
  exact hd_ψ.congr_of_eventuallyEq hev_eq

theorem hasDerivAt_stringConjugate (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    let t₂ := γ.stringConjugate L t₁
    let g' := (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁) /
      (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂)
    HasDerivAt (γ.stringConjugate L) g' t₁ ∧ 0 < g' :=
  (γ.stringConjugate_local_implicit hpos hL t₁).2

theorem deriv_stringConjugate_pos (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    0 < deriv (γ.stringConjugate L) t₁ := by
  obtain ⟨hd, hg⟩ := γ.hasDerivAt_stringConjugate hpos hL t₁
  rwa [hd.deriv]

theorem contDiff_stringConjugate (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) :
    ContDiff ℝ ∞ (γ.stringConjugate L) :=
  contDiff_iff_contDiffAt.mpr fun t₁ ↦ (γ.stringConjugate_local_implicit hpos hL t₁).1

/-- Global string-construction billiard table `t₁ ↦ γ.tangentIntersect t₁ (γ.stringConjugate L t₁)`
for string length `L > γ.perimeter`. -/
def stringBilliardTable (γ : ClosedConvexSmoothCurve) (L t₁ : ℝ) : ℝ × ℝ :=
  γ.tangentIntersect t₁ (γ.stringConjugate L t₁)

/-- Definitional expansion of `stringBilliardTable`. -/
lemma stringBilliardTable_def (γ : ClosedConvexSmoothCurve) (L t₁ : ℝ) :
    γ.stringBilliardTable L t₁ = γ.tangentIntersect t₁ (γ.stringConjugate L t₁) := rfl

theorem contDiff_stringBilliardTable (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) :
    ContDiff ℝ ∞ (γ.stringBilliardTable L) :=
  contDiff_iff_contDiffAt.mpr fun t₁ ↦ by
    have hcd := (γ.contDiffOn_tangentIntersect.contDiffAt (γ.isOpen_tangentDomain.mem_nhds
      (γ.mem_tangentDomain_stringConjugate hpos hL t₁))).comp t₁
      ((contDiffAt_id (x := t₁)).prodMk ((γ.contDiff_stringConjugate hpos hL).contDiffAt))
    change ContDiffAt ℝ ∞ (fun x ↦ γ.tangentIntersect x (γ.stringConjugate L x)) t₁
    exact hcd

theorem periodic_stringBilliardTable (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) :
    Function.Periodic (γ.stringBilliardTable L) γ.period := fun t₁ ↦ by
  simp only [stringBilliardTable_def, γ.stringConjugate_add_period hpos hL t₁,
    tangentIntersect_def, tangentRadius₁_def, γ.periodic t₁, γ.periodic (γ.stringConjugate L t₁),
    γ.periodic_unitTangent t₁, γ.periodic_unitTangent (γ.stringConjugate L t₁),
    γ.turningAngle_add_period hpos]
  ring_nf

theorem hasDerivAt_stringBilliardTable (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    let t₂ := γ.stringConjugate L t₁
    let c := γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ /
      Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁)
    HasDerivAt (γ.stringBilliardTable L) (c • (γ.unitTangent t₁ + γ.unitTangent t₂)) t₁ ∧
      0 < c := by
  intro t₂ c
  have hdom := γ.mem_tangentDomain_stringConjugate hpos hL t₁
  obtain ⟨M, hM1, hM2, hF_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos hdom
  obtain ⟨hg_der, _⟩ := γ.hasDerivAt_stringConjugate hpos hL t₁
  have hcomp := (hF_fd.comp_hasDerivAt t₁ (hasDerivAt_prodMk (hasDerivAt_id' t₁) hg_der))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hdom.1 hdom.2
  have hr1 := γ.tangentRadius₁_pos hpos hdom
  have hr2 := γ.tangentRadius₂_pos hpos hdom
  have hθ1 := γ.deriv_turningAngle_pos hpos t₁
  have hθ2 := γ.deriv_turningAngle_pos hpos t₂
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨?_, hc_pos⟩
  refine hcomp.congr_deriv ?_
  have hp : ((1 : ℝ), (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ /
      (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂))) =
      (1 : ℝ) • (1, (0 : ℝ)) +
        (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ /
          (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂)) • ((0 : ℝ), 1) := by
    ext <;> simp
  change M (((1 : ℝ), _)) = _
  rw [hp, map_add, map_smul, map_smul, one_smul, hM1, hM2, smul_smul]
  have hcoef : (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ /
      (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂)) *
      (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ /
        Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁)) = c := by
    dsimp only [c, t₂] at *; field_simp [hr2.ne', hθ2.ne', hsin.ne']
  rw [hcoef, smul_add, add_comm (c • γ.unitTangent t₂) (c • γ.unitTangent t₁)]

lemma unitTangent_add_ne_zero (γ : ClosedConvexSmoothCurve) {t₁ t₂ : ℝ}
    (h : (t₁, t₂) ∈ γ.tangentDomain) : γ.unitTangent t₁ + γ.unitTangent t₂ ≠ 0 := by
  intro h0
  have heq : γ.unitTangent t₁ = -γ.unitTangent t₂ := eq_neg_of_add_eq_zero_left h0
  have hsin := γ.planarDet_unitTangent t₁ t₂
  rw [heq, ← neg_one_smul ℝ, planarDet_smul_left, Dynamics.planarDet_self, mul_zero] at hsin
  exact (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne hsin

theorem regular_stringBilliardTable (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    deriv (γ.stringBilliardTable L) t₁ ≠ 0 := by
  obtain ⟨hd, hc_pos⟩ := γ.hasDerivAt_stringBilliardTable hpos hL t₁
  rw [hd.deriv]
  exact smul_ne_zero hc_pos.ne'
    (γ.unitTangent_add_ne_zero (γ.mem_tangentDomain_stringConjugate hpos hL t₁))

theorem injOn_stringBilliardTable (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) :
    Set.InjOn (γ.stringBilliardTable L) (Set.Ico 0 γ.period) := by
  intro s hs t ht heq
  obtain ⟨k, hk, -⟩ := γ.tangentIntersect_pair_unique hpos
    (γ.mem_tangentDomain_stringConjugate hpos hL t)
    (γ.mem_tangentDomain_stringConjugate hpos hL s) heq
  have h1 : (-1 : ℤ) < k := Int.cast_lt.mp (by
    simpa using (show (-1 : ℝ) < k by nlinarith [γ.period_pos, hs.1, ht.2, hk]))
  have h2 : k < (1 : ℤ) := Int.cast_lt.mp (by
    simpa using (show (k : ℝ) < 1 by nlinarith [γ.period_pos, hs.2, ht.1, hk]))
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact hk

theorem stringBilliardTable_notMem_region (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    γ.stringBilliardTable L t₁ ∉ γ.region :=
  γ.tangentIntersect_notMem_region hpos (γ.mem_tangentDomain_stringConjugate hpos hL t₁)

theorem stringLengthAt_stringBilliardTable (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ) :
    γ.stringLengthAt (γ.stringBilliardTable L t₁) = L := by
  rw [stringBilliardTable_def,
    γ.stringLengthAt_tangentIntersect hpos (γ.mem_tangentDomain_stringConjugate hpos hL t₁),
    γ.stringLength_stringConjugate hpos hL t₁]

lemma planarDet_unitTangent_add_sub_pos (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain)
    {q : ℝ × ℝ} (hq : q ∈ γ.region) :
    0 < Dynamics.planarDet (γ.unitTangent t₁ + γ.unitTangent t₂)
      (q - γ.tangentIntersect t₁ t₂) := by
  let P := γ.tangentIntersect t₁ t₂
  have hsin := (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
  have hd_u : ∀ (u w : ℝ × ℝ),
      Dynamics.planarDet (u + γ.unitTangent t₂) w =
        Dynamics.planarDet u w + Dynamics.planarDet (γ.unitTangent t₂) w := fun u w ↦ by
    simp only [Dynamics.planarDet_apply, Prod.fst_add, Prod.snd_add]; ring
  have h1 : 0 ≤ Dynamics.planarDet (γ.unitTangent t₁) (q - P) := by
    have hsub : q - P = (q - γ.curve t₁) - γ.tangentRadius₁ t₁ t₂ • γ.unitTangent t₁ := by
      simp only [P, tangentIntersect_def]; abel
    rw [hsub, planarDet_sub_right, planarDet_smul_right, Dynamics.planarDet_self, mul_zero,
      sub_zero]
    have hd := γ.planarDet_deriv_sub_region_nonneg hpos t₁ hq
    rw [γ.deriv_eq_planarNorm_smul_unitTangent t₁, planarDet_smul_left] at hd
    exact nonneg_of_mul_nonneg_right hd (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t₁))
  have h2 : 0 ≤ Dynamics.planarDet (γ.unitTangent t₂) (q - P) := by
    have hsub : q - P = (q - γ.curve t₂) + γ.tangentRadius₂ t₁ t₂ • γ.unitTangent t₂ := by
      dsimp only [P]; rw [γ.tangentIntersect_eq_sub hsin]; abel
    rw [hsub, planarDet_add_right, planarDet_smul_right, Dynamics.planarDet_self, mul_zero,
      add_zero]
    have hd := γ.planarDet_deriv_sub_region_nonneg hpos t₂ hq
    rw [γ.deriv_eq_planarNorm_smul_unitTangent t₂, planarDet_smul_left] at hd
    exact nonneg_of_mul_nonneg_right hd (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t₂))
  rw [hd_u]
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 ↦ ?_
  have h1_0 : Dynamics.planarDet (γ.unitTangent t₁) (q - P) = 0 := by linarith
  have h2_0 : Dynamics.planarDet (γ.unitTangent t₂) (q - P) = 0 := by linarith
  have hsub1 : Dynamics.planarDet (deriv γ.curve t₁) (q - γ.curve t₁) = 0 := by
    rw [γ.deriv_eq_planarNorm_smul_unitTangent t₁, planarDet_smul_left]
    have : q - γ.curve t₁ = (q - P) + γ.tangentRadius₁ t₁ t₂ • γ.unitTangent t₁ := by
      simp only [P, tangentIntersect_def]; abel
    rw [this, planarDet_add_right, h1_0, zero_add, planarDet_smul_right, Dynamics.planarDet_self,
      mul_zero, mul_zero]
  have hsub2 : Dynamics.planarDet (deriv γ.curve t₂) (q - γ.curve t₂) = 0 := by
    rw [γ.deriv_eq_planarNorm_smul_unitTangent t₂, planarDet_smul_left]
    have : q - γ.curve t₂ = (q - P) - γ.tangentRadius₂ t₁ t₂ • γ.unitTangent t₂ := by
      dsimp only [P]; rw [γ.tangentIntersect_eq_sub hsin]; abel
    rw [this, planarDet_sub_right, h2_0, zero_sub, planarDet_smul_right, Dynamics.planarDet_self,
      mul_zero, neg_zero, mul_zero]
  have hq1 := (γ.planarDet_deriv_sub_region_eq_zero_iff hpos t₁ hq).mp hsub1
  have hq2 := (γ.planarDet_deriv_sub_region_eq_zero_iff hpos t₂ hq).mp hsub2
  have hIoo := γ.mem_Ioo_of_mem_tangentDomain hpos h
  obtain ⟨k, hk⟩ := γ.curve_eq_iff.mp (hq2.symm.trans hq1)
  have hk1 : (0 : ℤ) < k := by
    exact_mod_cast (by nlinarith [γ.period_pos, hIoo.1, hk] : (0 : ℝ) < k)
  have hk2 : k < (1 : ℤ) := by
    exact_mod_cast (by nlinarith [γ.period_pos, hIoo.2, hk] : (k : ℝ) < 1)
  omega

theorem planarDet_deriv_stringBilliardTable_sub_pos (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) (t₁ : ℝ)
    {q : ℝ × ℝ} (hq : q ∈ γ.region) :
    0 < Dynamics.planarDet (deriv (γ.stringBilliardTable L) t₁)
      (q - γ.stringBilliardTable L t₁) := by
  obtain ⟨hd, hc_pos⟩ := γ.hasDerivAt_stringBilliardTable hpos hL t₁
  rw [hd.deriv, planarDet_smul_left, stringBilliardTable_def]
  exact mul_pos hc_pos
    (γ.planarDet_unitTangent_add_sub_pos hpos (γ.mem_tangentDomain_stringConjugate hpos hL t₁) hq)

private lemma unitTangent_sq_sum (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    (γ.unitTangent t).1 ^ 2 + (γ.unitTangent t).2 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (γ.planarNorm_unitTangent t)
  rwa [Dynamics.sq_planarNorm, one_pow] at h

lemma planarNormRefl_unitTangent_add (γ : ClosedConvexSmoothCurve) {t₁ t₂ : ℝ}
    (h : (t₁, t₂) ∈ γ.tangentDomain) :
    Dynamics.planarNormRefl (γ.unitTangent t₁ + γ.unitTangent t₂) (γ.unitTangent t₁) =
        γ.unitTangent t₂ ∧
      Dynamics.planarNormRefl (γ.unitTangent t₁ + γ.unitTangent t₂) (γ.unitTangent t₂) =
        γ.unitTangent t₁ := by
  let u₁ := γ.unitTangent t₁
  let u₂ := γ.unitTangent t₂
  have hu1 : u₁.1 ^ 2 + u₁.2 ^ 2 = 1 := γ.unitTangent_sq_sum t₁
  have hu2 : u₂.1 ^ 2 + u₂.2 ^ 2 = 1 := γ.unitTangent_sq_sum t₂
  have hsum_ne : u₁ + u₂ ≠ 0 := γ.unitTangent_add_ne_zero h
  have hsq_ne : Dynamics.planarNormSq (u₁ + u₂) ≠ 0 :=
    Dynamics.planarNormSq_eq_zero_iff.not.mpr hsum_ne
  have hsq_eq : Dynamics.planarNormSq (u₁ + u₂) = 2 * (1 + (u₁.1 * u₂.1 + u₁.2 * u₂.2)) := by
    simp only [Dynamics.planarNormSq_apply, Prod.fst_add, Prod.snd_add]
    linear_combination hu1 + hu2
  have hrefl1 : Dynamics.planarReflVec (u₁ + u₂) u₁ =
      Dynamics.planarNormSq (u₁ + u₂) • u₂ := by
    ext <;> simp only [Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd,
      Dynamics.planarDot_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> rw [hsq_eq]
    · linear_combination (2 * u₁.1 + 2 * u₂.1) * hu1
    · linear_combination (2 * u₁.2 + 2 * u₂.2) * hu1
  have hrefl2 : Dynamics.planarReflVec (u₁ + u₂) u₂ =
      Dynamics.planarNormSq (u₁ + u₂) • u₁ := by
    ext <;> simp only [Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd,
      Dynamics.planarDot_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> rw [hsq_eq]
    · linear_combination (2 * u₁.1 + 2 * u₂.1) * hu2
    · linear_combination (2 * u₁.2 + 2 * u₂.2) * hu2
  constructor
  · rw [Dynamics.planarNormRefl_def, hrefl1, smul_smul, inv_mul_cancel₀ hsq_ne, one_smul]
  · rw [Dynamics.planarNormRefl_def, hrefl2, smul_smul, inv_mul_cancel₀ hsq_ne, one_smul]

private lemma unitTangent_decomp_of_det (γ : ClosedConvexSmoothCurve) {t : ℝ} {v : ℝ × ℝ}
    (hdet : Dynamics.planarDet (γ.unitTangent t) v = 0) :
    v = Dynamics.planarDot (γ.unitTangent t) v • γ.unitTangent t := by
  have hsq : (γ.unitTangent t).1 ^ 2 + (γ.unitTangent t).2 ^ 2 = 1 := γ.unitTangent_sq_sum t
  simp only [Dynamics.planarDet_apply] at hdet
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarDot_apply]
  · linear_combination -v.1 * hsq - (γ.unitTangent t).2 * hdet
  · linear_combination -v.2 * hsq + (γ.unitTangent t).1 * hdet

/-- Every string-construction billiard table `γ.stringBilliardTable L` (`L > γ.perimeter`) has
`γ` as a caustic. -/
theorem isCausticForCurve_stringBilliardTable (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {L : ℝ} (hL : γ.perimeter < L) :
    IsCausticForCurve (γ.stringBilliardTable L) γ.curve Set.univ Set.univ := by
  intro t₁ _ _ hreg
  refine ⟨hreg, fun v₁ hv₁ ↦ ?_⟩
  let t₂ := γ.stringConjugate L t₁
  have hdom := γ.mem_tangentDomain_stringConjugate hpos hL t₁
  obtain ⟨hd, hc_pos⟩ := γ.hasDerivAt_stringBilliardTable hpos hL t₁
  rw [stringBilliardTable_def, γ.isTangentToCurve_exterior_iff hpos hdom] at hv₁ ⊢
  rcases hv₁ with ⟨hv1_ne, h1 | h2⟩
  · have hu := γ.unitTangent_decomp_of_det h1
    have hdot_ne : Dynamics.planarDot (γ.unitTangent t₁) v₁ ≠ 0 :=
      fun h0 ↦ hv1_ne (by rw [hu, h0, zero_smul])
    have hrefl_v : Dynamics.planarNormRefl (deriv (γ.stringBilliardTable L) t₁) v₁ =
        Dynamics.planarDot (γ.unitTangent t₁) v₁ • γ.unitTangent t₂ := by
      rw [hd.deriv, planarNormRefl_smul_left hc_pos.ne']
      conv_lhs => rw [hu, Dynamics.planarNormRefl_smul, (γ.planarNormRefl_unitTangent_add hdom).1]
    rw [hrefl_v]
    refine ⟨smul_ne_zero hdot_ne (γ.unitTangent_ne_zero t₂), Or.inr ?_⟩
    rw [planarDet_smul_right, Dynamics.planarDet_self, mul_zero]
  · have hu := γ.unitTangent_decomp_of_det h2
    have hdot_ne : Dynamics.planarDot (γ.unitTangent t₂) v₁ ≠ 0 :=
      fun h0 ↦ hv1_ne (by rw [hu, h0, zero_smul])
    have hrefl_v : Dynamics.planarNormRefl (deriv (γ.stringBilliardTable L) t₁) v₁ =
        Dynamics.planarDot (γ.unitTangent t₂) v₁ • γ.unitTangent t₁ := by
      rw [hd.deriv, planarNormRefl_smul_left hc_pos.ne']
      conv_lhs => rw [hu, Dynamics.planarNormRefl_smul, (γ.planarNormRefl_unitTangent_add hdom).2]
    rw [hrefl_v]
    refine ⟨smul_ne_zero hdot_ne (γ.unitTangent_ne_zero t₁), Or.inl ?_⟩
    rw [planarDet_smul_right, Dynamics.planarDet_self, mul_zero]

end StringBilliardTable

end ClosedConvexSmoothCurve

end Papers.arxiv_2608_07603
