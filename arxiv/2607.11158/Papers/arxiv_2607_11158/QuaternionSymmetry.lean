module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl, Stephan Tillmann, "An
   Edge-Based Formulation for the Exact Computation of High-Order Zernike Moments of 2D Shapes
   and Images", arXiv:2607.11158, https://arxiv.org/abs/2607.11158. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2607_11158.QuaternionMoments

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Quaternion Conjugation Law and Non-Conjugacy of Azimuthal Modes

This module proves the exact conjugation identity for right-sided Quaternion Zernike Moments of
pure-quaternion color fields and constructs explicit smooth RGB ramp counterexamples showing that
$QZ_n^{-m} \ne \overline{QZ_n^m}$ (and $QZ_n^{-m} \ne -\overline{QZ_n^m}$) in general,
formalizing the symmetry remark in Section 4.2 of `arXiv:2607.11158v1`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_11158

open Finset Polynomial MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

private noncomputable def quatStarCLM : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q ↦ by ext <;> simp }

/-- Exact quaternion conjugation law for right-sided Quaternion Zernike Moments of a pure-quaternion
field $f(z)$ with vanishing real part: conjugation reverses the multiplication order between $f(z)$
and $\overline{V_{n,-m}^{\mathbb{H}}(z)}$ and introduces a minus sign. -/
theorem star_quaternionZernikeMoment_of_re_eq_zero (n : ℕ) (m : ℤ)
    {f : ℂ → Quaternion ℝ} (hf : ∀ z, (f z).re = 0) :
    star (quaternionZernikeMoment n m f) =
      -∫ z in Metric.closedBall (0 : ℂ) 1,
        star (quaternionZernikeBasis n (-m) z) * f z := by
  rw [quaternionZernikeMoment_def]
  change quatStarCLM (∫ z in Metric.closedBall (0 : ℂ) 1,
    f z * star (quaternionZernikeBasis n m z)) =
    -∫ z in Metric.closedBall (0 : ℂ) 1, star (quaternionZernikeBasis n (-m) z) * f z
  have hpt : ∀ z : ℂ,
      star (f z * star (quaternionZernikeBasis n m z)) =
        -(star (quaternionZernikeBasis n (-m) z) * f z) := fun z ↦ by
    have hfstar : star (f z) = -f z := by ext <;> simp [hf z]
    rw [star_mul, star_quaternionZernikeBasis, hfstar, mul_neg]
  by_cases hint : IntegrableOn (fun z : ℂ ↦ f z * star (quaternionZernikeBasis n m z))
      (Metric.closedBall (0 : ℂ) 1)
  · rw [← quatStarCLM.integral_comp_comm hint, ← MeasureTheory.integral_neg]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ hpt z
  · have hnot : ¬ IntegrableOn (fun z : ℂ ↦ star (quaternionZernikeBasis n (-m) z) * f z)
        (Metric.closedBall (0 : ℂ) 1) := by
      intro h
      refine hint (((quatStarCLM.integrable_comp h).neg).congr
        (Filter.Eventually.of_forall fun z ↦ ?_))
      change -star (star (quaternionZernikeBasis n (-m) z) * f z) =
        f z * star (quaternionZernikeBasis n m z)
      rw [star_mul, star_star, ← star_quaternionZernikeBasis n m z,
        show star (f z) = -f z by ext <;> simp [hf z], neg_mul, neg_neg]
    rw [MeasureTheory.integral_undef hint, MeasureTheory.integral_undef hnot, map_zero, neg_zero]

private lemma basis_one_one_apply (z : ℂ) :
    Zernike.basis 1 1 z = ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * z := by
  rw [Zernike.basis_apply]
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, Zernike.radialSqPart_self]
  norm_num [Complex.ofReal_div]

private lemma closedBall_zero_eq_annulus (R : ℝ) :
    Metric.closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} := by
  ext z; simp [dist_eq_norm]

private lemma integral_closedBall_circleTrig (f : ℂ → ℝ) (g : ℝ → ℝ)
    (hf : Continuous f) (hfg : ∀ r θ, f (circleMap 0 r θ) = r ^ 2 * g θ)
    (hg : (∫ θ in -Real.pi..Real.pi, g θ) = Real.pi) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, f z) = Real.pi / 4 := by
  rw [closedBall_zero_eq_annulus,
    TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one
      hf.continuousOn]
  have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      r • (∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ)) =
        (r ^ 3) * (∫ θ in -Real.pi..Real.pi, g θ) := fun r _ ↦ by
    have hθ : (fun θ : ℝ ↦ f (circleMap 0 r θ)) = fun θ : ℝ ↦ r ^ 2 * g θ := funext (hfg r)
    rw [hθ, intervalIntegral.integral_const_mul, smul_eq_mul]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
    hg, integral_pow]
  norm_num; ring

private lemma integral_closedBall_re_sq :
    (∫ z in Metric.closedBall (0 : ℂ) 1, z.re ^ 2) = Real.pi / 4 :=
  integral_closedBall_circleTrig (fun z ↦ z.re ^ 2) (fun θ ↦ Real.cos θ ^ 2)
    (Complex.continuous_re.pow 2) (fun r θ ↦ by simp [circleMap, mul_pow])
    (by rw [integral_cos_sq]; simp)

private lemma integral_closedBall_im_sq :
    (∫ z in Metric.closedBall (0 : ℂ) 1, z.im ^ 2) = Real.pi / 4 :=
  integral_closedBall_circleTrig (fun z ↦ z.im ^ 2) (fun θ ↦ Real.sin θ ^ 2)
    (Complex.continuous_im.pow 2) (fun r θ ↦ by simp [circleMap, mul_pow])
    (by rw [integral_sin_sq]; simp)

private lemma integral_closedBall_re_mul_im :
    (∫ z in Metric.closedBall (0 : ℂ) 1, z.re * z.im) = 0 := by
  rw [closedBall_zero_eq_annulus,
    TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one
      (by fun_prop : ContinuousOn (fun z : ℂ ↦ z.re * z.im) _)]
  have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      r • (∫ θ in -Real.pi..Real.pi, (circleMap 0 r θ).re * (circleMap 0 r θ).im) = 0 := by
    intro r _
    have hfun : (fun θ : ℝ ↦ (circleMap 0 r θ).re * (circleMap 0 r θ).im) =
        fun θ : ℝ ↦ (r ^ 2 / 2) * Real.sin (2 * θ) := by
      ext θ
      simp only [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re,
        Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
        zero_mul, sub_zero, Complex.mul_im, add_zero, Real.sin_two_mul]
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.sin two_ne_zero, integral_sin]
    simp [Real.cos_neg]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private lemma quaternionZernikeMoment_linear_ramp (qx qy : Quaternion ℝ) :
    quaternionZernikeMoment 1 1 (fun z : ℂ ↦ z.re • qx + z.im • qy) =
      (Real.sqrt (2 / Real.pi) * (Real.pi / 4)) • (qx - qy * rgbAxisMu) ∧
    quaternionZernikeMoment 1 (-1) (fun z : ℂ ↦ z.re • qx + z.im • qy) =
      (Real.sqrt (2 / Real.pi) * (Real.pi / 4)) • (qx + qy * rgbAxisMu) := by
  set c : ℝ := Real.sqrt (2 / Real.pi)
  have hmul_re : ∀ (r : ℝ) (q : Quaternion ℝ), q * (r : Quaternion ℝ) = r • q :=
    fun r q ↦ by ext <;> simp [mul_comm]
  have hsmul_re : ∀ (r : ℝ) (q : Quaternion ℝ), (r : Quaternion ℝ) * q = r • q :=
    fun r q ↦ by ext <;> simp
  have hint_re2 : ∀ q : Quaternion ℝ,
      IntegrableOn (fun z : ℂ ↦ (z.re ^ 2) • q) (Metric.closedBall (0 : ℂ) 1) := fun q ↦
    ((Complex.continuous_re.pow 2).smul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hint_im2 : ∀ q : Quaternion ℝ,
      IntegrableOn (fun z : ℂ ↦ (z.im ^ 2) • q) (Metric.closedBall (0 : ℂ) 1) := fun q ↦
    ((Complex.continuous_im.pow 2).smul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hint_reim : ∀ q : Quaternion ℝ,
      IntegrableOn (fun z : ℂ ↦ (z.re * z.im) • q) (Metric.closedBall (0 : ℂ) 1) := fun q ↦
    ((Complex.continuous_re.mul Complex.continuous_im).smul
      continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hstar_pos : ∀ z : ℂ,
      star (quaternionZernikeBasis 1 1 z) = c • ((z.re : Quaternion ℝ) - z.im • rgbAxisMu) := by
    intro z
    rw [quaternionZernikeBasis_apply, basis_one_one_apply, map_mul, embedComplexAlongMu_ofReal,
      hsmul_re, Quaternion.star_smul, embedComplexAlongMu_def, star_add, Quaternion.star_smul,
      star_rgbAxisMu, smul_neg, ← sub_eq_add_neg]
    simp [c]
  have hstar_neg : ∀ z : ℂ,
      star (quaternionZernikeBasis 1 (-1) z) = c • ((z.re : Quaternion ℝ) + z.im • rgbAxisMu) := by
    intro z
    rw [← star_quaternionZernikeBasis 1 1 z, hstar_pos z, Quaternion.star_smul,
      star_sub, Quaternion.star_smul, star_rgbAxisMu, smul_neg, sub_neg_eq_add]
    simp
  constructor
  · rw [quaternionZernikeMoment_def]
    have hcongr : ∀ z : ℂ,
        (z.re • qx + z.im • qy) * star (quaternionZernikeBasis 1 1 z) =
          c • (((z.re ^ 2) • qx + (z.re * z.im) • (qy - qx * rgbAxisMu)) -
            (z.im ^ 2) • (qy * rgbAxisMu)) := by
      intro z
      rw [hstar_pos z, mul_smul_comm]
      congr 1
      calc (z.re • qx + z.im • qy) * ((z.re : Quaternion ℝ) - z.im • rgbAxisMu)
          = (z.re * z.re) • qx - (z.re * z.im) • (qx * rgbAxisMu) +
              (z.im * z.re) • qy - (z.im * z.im) • (qy * rgbAxisMu) := by
              rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
                smul_mul_assoc, hmul_re, hmul_re, mul_smul_comm, mul_smul_comm,
                smul_smul, smul_smul, smul_smul, smul_smul]
              abel
        _ = ((z.re ^ 2) • qx + (z.re * z.im) • (qy - qx * rgbAxisMu)) -
              (z.im ^ 2) • (qy * rgbAxisMu) := by
              rw [← sq, ← sq, mul_comm z.im z.re, smul_sub]
              abel
    have h12 : IntegrableOn
        (fun z : ℂ ↦ (z.re ^ 2) • qx + (z.re * z.im) • (qy - qx * rgbAxisMu))
        (Metric.closedBall (0 : ℂ) 1) :=
      (hint_re2 qx).add (hint_reim (qy - qx * rgbAxisMu))
    simp_rw [hcongr]
    rw [MeasureTheory.integral_smul,
      MeasureTheory.integral_sub h12 (hint_im2 (qy * rgbAxisMu)),
      MeasureTheory.integral_add (hint_re2 qx) (hint_reim (qy - qx * rgbAxisMu)),
      integral_smul_const, integral_smul_const, integral_smul_const,
      integral_closedBall_re_sq, integral_closedBall_im_sq,
      integral_closedBall_re_mul_im, zero_smul, add_zero, smul_sub, smul_smul, smul_smul,
      ← smul_sub]
  · rw [quaternionZernikeMoment_def]
    have hcongr : ∀ z : ℂ,
        (z.re • qx + z.im • qy) * star (quaternionZernikeBasis 1 (-1) z) =
          c • (((z.re ^ 2) • qx + (z.re * z.im) • (qy + qx * rgbAxisMu)) +
            (z.im ^ 2) • (qy * rgbAxisMu)) := by
      intro z
      rw [hstar_neg z, mul_smul_comm]
      congr 1
      calc (z.re • qx + z.im • qy) * ((z.re : Quaternion ℝ) + z.im • rgbAxisMu)
          = (z.re * z.re) • qx + (z.re * z.im) • (qx * rgbAxisMu) +
              (z.im * z.re) • qy + (z.im * z.im) • (qy * rgbAxisMu) := by
              rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
                smul_mul_assoc, hmul_re, hmul_re, mul_smul_comm, mul_smul_comm,
                smul_smul, smul_smul, smul_smul, smul_smul]
              abel
        _ = ((z.re ^ 2) • qx + (z.re * z.im) • (qy + qx * rgbAxisMu)) +
              (z.im ^ 2) • (qy * rgbAxisMu) := by
              rw [← sq, ← sq, mul_comm z.im z.re, smul_add]
              abel
    have h12 : IntegrableOn
        (fun z : ℂ ↦ (z.re ^ 2) • qx + (z.re * z.im) • (qy + qx * rgbAxisMu))
        (Metric.closedBall (0 : ℂ) 1) :=
      (hint_re2 qx).add (hint_reim (qy + qx * rgbAxisMu))
    simp_rw [hcongr]
    rw [MeasureTheory.integral_smul,
      MeasureTheory.integral_add h12 (hint_im2 (qy * rgbAxisMu)),
      MeasureTheory.integral_add (hint_re2 qx) (hint_reim (qy + qx * rgbAxisMu)),
      integral_smul_const, integral_smul_const, integral_smul_const,
      integral_closedBall_re_sq, integral_closedBall_im_sq,
      integral_closedBall_re_mul_im, zero_smul, add_zero, smul_add, smul_smul, smul_smul,
      ← smul_add]

/-- Failure of conjugate symmetry $QZ_1^{-1}(f) \ne \overline{QZ_1^1(f)}$ for the smooth
single-channel red ramp $f(z) = x\,i$. -/
theorem quaternionZernikeMoment_one_neg_one_ne_star_redRamp :
    quaternionZernikeMoment 1 (-1) (fun z : ℂ ↦ rgbPureQuaternion z.re 0 0) ≠
      star (quaternionZernikeMoment 1 1 (fun z : ℂ ↦ rgbPureQuaternion z.re 0 0)) := by
  have hfun : (fun z : ℂ ↦ rgbPureQuaternion z.re 0 0) =
      fun z : ℂ ↦ z.re • rgbPureQuaternion 1 0 0 + z.im • (0 : Quaternion ℝ) := by
    ext z <;> simp
  obtain ⟨hpos, hneg⟩ := quaternionZernikeMoment_linear_ramp (rgbPureQuaternion 1 0 0) 0
  rw [hfun, hpos, hneg, zero_mul, add_zero, sub_zero, Quaternion.star_smul]
  intro heq
  have himI := congrArg QuaternionAlgebra.imI heq
  simp only [Quaternion.imI_smul, Quaternion.imI_star, rgbPureQuaternion_imI, smul_eq_mul,
    mul_one, mul_neg] at himI
  have hc : 0 < Real.sqrt (2 / Real.pi) * (Real.pi / 4) := by
    have := Real.pi_pos; positivity
  linarith

/-- For the single-channel red ramp $f(z) = x\,i$, $QZ_1^{-1}(f) = -\overline{QZ_1^1(f)}$ holds
because the cross-moment $\iint_{|z| \le 1} x y\,\mathrm{d}A$ vanishes; two non-collinear RGB
channels are required to break anti-conjugate symmetry as well. -/
theorem quaternionZernikeMoment_one_neg_one_eq_neg_star_redRamp :
    quaternionZernikeMoment 1 (-1) (fun z : ℂ ↦ rgbPureQuaternion z.re 0 0) =
      -star (quaternionZernikeMoment 1 1 (fun z : ℂ ↦ rgbPureQuaternion z.re 0 0)) := by
  have hfun : (fun z : ℂ ↦ rgbPureQuaternion z.re 0 0) =
      fun z : ℂ ↦ z.re • rgbPureQuaternion 1 0 0 + z.im • (0 : Quaternion ℝ) := by
    ext z <;> simp
  obtain ⟨hpos, hneg⟩ := quaternionZernikeMoment_linear_ramp (rgbPureQuaternion 1 0 0) 0
  rw [hfun, hpos, hneg]
  ext <;> simp

/-- Simultaneous failure of conjugate symmetry $QZ_1^{-1}(f) \ne \overline{QZ_1^1(f)}$ for the
smooth two-channel RGB ramp $f(z) = x\,i + y\,j$. -/
theorem quaternionZernikeMoment_one_neg_one_ne_star_rgRamp :
    quaternionZernikeMoment 1 (-1) (fun z : ℂ ↦ rgbPureQuaternion z.re z.im 0) ≠
      star (quaternionZernikeMoment 1 1 (fun z : ℂ ↦ rgbPureQuaternion z.re z.im 0)) := by
  have hfun : (fun z : ℂ ↦ rgbPureQuaternion z.re z.im 0) =
      fun z : ℂ ↦ z.re • rgbPureQuaternion 1 0 0 + z.im • rgbPureQuaternion 0 1 0 := by
    ext z <;> simp
  obtain ⟨hpos, hneg⟩ := quaternionZernikeMoment_linear_ramp
    (rgbPureQuaternion 1 0 0) (rgbPureQuaternion 0 1 0)
  rw [hfun, hpos, hneg]
  intro heq
  have hre := congrArg QuaternionAlgebra.re heq
  rw [Quaternion.star_smul] at hre
  simp only [Quaternion.re_smul, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_star,
    Quaternion.re_mul, rgbPureQuaternion_re, rgbPureQuaternion_imI, rgbPureQuaternion_imJ,
    rgbPureQuaternion_imK, rgbAxisMu_re, rgbAxisMu_imI, rgbAxisMu_imJ, rgbAxisMu_imK,
    smul_eq_mul, zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add,
    mul_neg, neg_neg] at hre
  have hcs : 0 < Real.sqrt (2 / Real.pi) * (Real.pi / 4) * (Real.sqrt 3)⁻¹ := by
    have := Real.pi_pos; positivity
  linarith

/-- Simultaneous failure of anti-conjugate symmetry $QZ_1^{-1}(f) \ne -\overline{QZ_1^1(f)}$ for
the smooth two-channel RGB ramp $f(z) = x\,i + y\,j$. -/
theorem quaternionZernikeMoment_one_neg_one_ne_neg_star_rgRamp :
    quaternionZernikeMoment 1 (-1) (fun z : ℂ ↦ rgbPureQuaternion z.re z.im 0) ≠
      -star (quaternionZernikeMoment 1 1 (fun z : ℂ ↦ rgbPureQuaternion z.re z.im 0)) := by
  have hfun : (fun z : ℂ ↦ rgbPureQuaternion z.re z.im 0) =
      fun z : ℂ ↦ z.re • rgbPureQuaternion 1 0 0 + z.im • rgbPureQuaternion 0 1 0 := by
    ext z <;> simp
  obtain ⟨hpos, hneg⟩ := quaternionZernikeMoment_linear_ramp
    (rgbPureQuaternion 1 0 0) (rgbPureQuaternion 0 1 0)
  rw [hfun, hpos, hneg]
  intro heq
  have himK := congrArg QuaternionAlgebra.imK heq
  rw [Quaternion.star_smul] at himK
  simp only [Quaternion.imK_smul, Quaternion.imK_add, Quaternion.imK_sub, Quaternion.imK_neg,
    Quaternion.imK_star, Quaternion.imK_mul, rgbPureQuaternion_re, rgbPureQuaternion_imI,
    rgbPureQuaternion_imJ, rgbPureQuaternion_imK, rgbAxisMu_re, rgbAxisMu_imI, rgbAxisMu_imJ,
    rgbAxisMu_imK, smul_eq_mul, zero_mul, mul_zero, one_mul, add_zero, zero_add] at himK
  have hcs : 0 < Real.sqrt (2 / Real.pi) * (Real.pi / 4) * (Real.sqrt 3)⁻¹ := by
    have := Real.pi_pos; positivity
  linarith

end Papers.arxiv_2607_11158
