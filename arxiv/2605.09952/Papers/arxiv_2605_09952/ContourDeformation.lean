module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Fast Evaluation of the
   Azimuthal Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives",
   arXiv:2605.09952, https://arxiv.org/abs/2605.09952, DOI:
   https://doi.org/10.1016/j.jcp.2026.115464. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2605_09952.ContourGeometry

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Contour Deformation, Segment Integrands, and Generalized Gaussian Quadrature

This module formalizes Sections 4.3–4.4 and Appendix B of *Fast Evaluation of the Azimuthal
Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives* (`arXiv:2605.09952`)
under standard Lean axioms:
1. Lower-half-plane Cauchy contour deformation (`chebIntegral_eq_contourDecomp`), proved
   directly via smooth homotopy invariance in the open lower half-plane.
2. Explicit steepest descent and Bernstein-ellipse segment integrals (`contourGamma1*`,
   `contourGamma2*`, `contourEllipse*`, `contourEval*`), subtraction identities `one_sub_gamma1`
   and `one_sub_gamma2`, and exact contour decompositions for $G_m$, $\partial G_m / \partial a$,
   $\partial G_m / \partial a + \partial G_m / \partial b$, $\partial^2 G_m / \partial a^2$, and
   $\partial^2 G_m / \partial a^2 + \partial^2 G_m / \partial a \partial b$.
3. Generalized Gaussian Quadrature singular basis reduction (`ggqSingularBasis`, `ggqLiftedPoly`,
   degree bounds, and exactness transfer from $j = 4$ to all $j \le 4$).

## Main declarations

* `Papers.arxiv_2605_09952.chebIntegral_eq_contourDecomp`
* `Papers.arxiv_2605_09952.contourGamma1Gm`..`Papers.arxiv_2605_09952.contourEvalD2aAddDab`
* `Papers.arxiv_2605_09952.modalGreenDimless_eq_contourDecomp`,
  `Papers.arxiv_2605_09952.modalGreen_eq_contourEvalGm`,
  `Papers.arxiv_2605_09952.modalGreenABDa_eq_contourEvalDa`,
  `Papers.arxiv_2605_09952.modalGreenABDaAddDb_eq_contourEvalDaAddDb`,
  `Papers.arxiv_2605_09952.modalGreenABD2a_eq_contourEvalD2a`,
  `Papers.arxiv_2605_09952.modalGreenABD2aAddDab_eq_contourEvalD2aAddDab`
* `Papers.arxiv_2605_09952.ggqSingularBasis`, `Papers.arxiv_2605_09952.ggqLiftedPoly`,
  `Papers.arxiv_2605_09952.ggqSingularBasis_eq_family_four`,
  `Papers.arxiv_2605_09952.natDegree_ggqLiftedPoly_le`,
  `Papers.arxiv_2605_09952.ggq_quadrature_exact_of_family_four`

## Source correspondence

`main1.tex`, Sections 4.3–4.4 and Appendix B:
* `\label{eq:contour_decomp}`: `Papers.arxiv_2605_09952.chebIntegral_eq_contourDecomp`.
* `\label{eq:gm_decomp}`, `\label{eq:iec_gm}`:
  `Papers.arxiv_2605_09952.contourGamma1Gm`, `Papers.arxiv_2605_09952.contourGamma2Gm`,
  `Papers.arxiv_2605_09952.contourEllipseGm`, `Papers.arxiv_2605_09952.contourEvalGm`,
  `Papers.arxiv_2605_09952.modalGreenDimless_eq_contourDecomp`,
  `Papers.arxiv_2605_09952.modalGreenAB_eq_contourEvalGm`,
  `Papers.arxiv_2605_09952.modalGreen_eq_contourEvalGm`.
* `\label{eq:dgda_decomp}`,
  `\label{eq:iec_dgda}`: `Papers.arxiv_2605_09952.contourGamma1Da`..
  `Papers.arxiv_2605_09952.contourEvalDa`,
  `Papers.arxiv_2605_09952.modalGreenABDa_eq_contourEvalDa`.
* `\label{eq:dgdapb_decomp}` and Appendix B subtraction identities:
  `Papers.arxiv_2605_09952.one_sub_gamma1`, `Papers.arxiv_2605_09952.one_sub_gamma2`,
  `Papers.arxiv_2605_09952.contourGamma1DaAddDb`..`Papers.arxiv_2605_09952.contourEvalDaAddDb`,
  `Papers.arxiv_2605_09952.modalGreenABDaAddDb_eq_contourEvalDaAddDb`.
* `\label{eq:d2gda2_decomp}` and combined second-derivative contour integrals:
  `Papers.arxiv_2605_09952.contourGamma1D2a`..`Papers.arxiv_2605_09952.contourEvalD2aAddDab`,
  `Papers.arxiv_2605_09952.modalGreenABD2a_eq_contourEvalD2a`,
  `Papers.arxiv_2605_09952.modalGreenABD2aAddDab_eq_contourEvalD2aAddDab`.
* `\label{eq:ggq_weights_core}` and Section 4.4 singular basis reduction:
  `Papers.arxiv_2605_09952.ggqSingularBasis`, `Papers.arxiv_2605_09952.ggqLiftedPoly`,
  `Papers.arxiv_2605_09952.ggqSingularBasis_eq_family_four`,
  `Papers.arxiv_2605_09952.natDegree_ggqLiftedPoly_le`,
  `Papers.arxiv_2605_09952.ggq_quadrature_exact_of_family_four`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology Real

namespace Papers.arxiv_2605_09952

/-! ### Part 1: Lower-half-plane Cauchy contour deformation -/

private lemma isOpen_lowerHalfPlane : IsOpen {z : ℂ | z.im < 0} :=
  isOpen_lt Complex.continuous_im continuous_const
private lemma isOpen_slitRight {α : ℝ} : IsOpen {z : ℂ | z.re < α⁻¹ ∨ z.im < 0} :=
  (isOpen_lt Complex.continuous_re continuous_const).union isOpen_lowerHalfPlane
private noncomputable def contourKernel (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  h z / ((1 - z) ^ (1 / 2 : ℂ) * (1 + z) ^ (1 / 2 : ℂ))

private lemma differentiableOn_contourKernel {α : ℝ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {z : ℂ | z.re < α⁻¹ ∨ z.im < 0}) :
    DifferentiableOn ℂ (contourKernel h) {z : ℂ | z.im < 0} := fun z hz ↦ by
  have hh_at := hh.differentiableAt (isOpen_slitRight.mem_nhds (Or.inr hz))
  have h1m := one_sub_mem_slitPlane_of_im_lt_zero hz
  have h1p := one_add_mem_slitPlane_of_im_lt_zero hz
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ (1 / 2 : ℂ)) z :=
    ((differentiableAt_const 1).sub differentiableAt_id).cpow_const h1m
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w) ^ (1 / 2 : ℂ)) z :=
    ((differentiableAt_const 1).add differentiableAt_id).cpow_const h1p
  exact (hh_at.div (hd1.mul hd2) (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero h1m)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero h1p))))).differentiableWithinAt

private noncomputable def lhpLineSeg (z : ℂ) (s : ℝ) : ℂ :=
  (1 - (s : ℂ)) * (-Complex.I) + (s : ℂ) * z
private noncomputable def lhpPrimitive (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, F (lhpLineSeg z s) * (z + Complex.I)

private lemma hasDerivAt_curve_lhpPrimitive {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) {η η' : ℝ → ℂ}
    (hη_cd : ContDiff ℝ 1 η) (hη_deriv : ∀ t, HasDerivAt η (η' t) t)
    {t₀ : ℝ} (ht₀ : (η t₀).im < 0) :
    HasDerivAt (fun t : ℝ ↦ lhpPrimitive F (η t)) (F (η t₀) * η' t₀) t₀ := by
  let U : Set ℝ := {t : ℝ | (η t).im < 0}
  have hU_nhds : U ∈ 𝓝 t₀ :=
    (isOpen_lt (Complex.continuous_im.comp hη_cd.continuous) continuous_const).mem_nhds ht₀
  have hF_cd : ContDiffOn ℝ 1 F {z : ℂ | z.im < 0} :=
    (hF.contDiffOn isOpen_lowerHalfPlane).restrict_scalars ℝ
  let K : ℝ → ℝ → ℂ := fun t s ↦ F (lhpLineSeg (η t) s) * (η t + Complex.I)
  have hc_ofReal : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hseg_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ lhpLineSeg (η q.1) q.2) :=
    (((contDiff_const.sub (hc_ofReal.comp contDiff_snd)).mul contDiff_const).add
      ((hc_ofReal.comp contDiff_snd).mul (hη_cd.comp contDiff_fst)))
  have hseg_im : ∀ q ∈ U ×ˢ uIcc (0 : ℝ) 1, (lhpLineSeg (η q.1) q.2).im < 0 := by
    intro q hq; have ht : (η q.1).im < 0 := hq.1
    have hs : q.2 ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hq.2
    rw [show (lhpLineSeg (η q.1) q.2).im = -(1 - q.2) + q.2 * (η q.1).im by
      simp [lhpLineSeg, Complex.add_im, Complex.mul_im]]
    rcases hs.1.eq_or_lt with h0 | hs0; · rw [← h0]; norm_num
    · nlinarith [sub_nonneg.mpr hs.2]
  have hK_cd : ContDiffOn ℝ 1 K.uncurry (U ×ˢ uIcc (0 : ℝ) 1) :=
    (hF_cd.comp hseg_cd.contDiffOn hseg_im).mul
      ((hη_cd.comp contDiff_fst).add contDiff_const).contDiffOn
  have hFDeriv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hU_nhds hK_cd
  let g : ℝ → ℂ := fun s ↦ deriv F (lhpLineSeg (η t₀) s) * ((s : ℂ) * η' t₀) * (η t₀ + Complex.I) +
    F (lhpLineSeg (η t₀) s) * η' t₀
  let L : ℝ → (ℝ →L[ℝ] ℂ) := fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)
  have hseg_t0_im : ∀ s ∈ Icc (0 : ℝ) 1, (lhpLineSeg (η t₀) s).im < 0 :=
    fun s hs ↦ hseg_im (t₀, s) ⟨ht₀, by simpa [uIcc_of_le zero_le_one] using hs⟩
  have h_fderiv : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun t ↦ K t s) t₀ = L s := fun s hs ↦ by
    have hF_at :=
      (hF.differentiableAt (isOpen_lowerHalfPlane.mem_nhds (hseg_t0_im s hs))).hasDerivAt
    have hseg_t : HasDerivAt (fun t : ℝ ↦ lhpLineSeg (η t) s) ((s : ℂ) * η' t₀) t₀ :=
      ((hη_deriv t₀).const_mul (s : ℂ)).const_add ((1 - (s : ℂ)) * (-Complex.I))
    have hc1 : HasDerivAt (fun t : ℝ ↦ F (lhpLineSeg (η t) s))
        (deriv F (lhpLineSeg (η t₀) s) * ((s : ℂ) * η' t₀)) t₀ :=
      (hF_at.scomp t₀ hseg_t).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hKt : HasDerivAt (fun t ↦ K t s) (g s) t₀ := hc1.mul ((hη_deriv t₀).add_const Complex.I)
    rw [hKt.hasFDerivAt.fderiv]; exact ContinuousLinearMap.ext fun v ↦ by simp [L, g]
  have hseg_t0_cont : Continuous (lhpLineSeg (η t₀)) := by unfold lhpLineSeg; fun_prop
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((((hF.deriv isOpen_lowerHalfPlane).continuousOn.comp hseg_t0_cont.continuousOn hseg_t0_im).mul
      (Complex.continuous_ofReal.mul continuous_const).continuousOn).mul continuousOn_const).add
      ((hF.continuousOn.comp hseg_t0_cont.continuousOn hseg_t0_im).mul continuousOn_const)
  have hL_cont : ContinuousOn L (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (.id ℝ ℝ)).continuous.comp_continuousOn hg_cont
  let Φ : ℝ → ℂ := fun s ↦ ((s : ℂ) * F (lhpLineSeg (η t₀) s)) * η' t₀
  have hΦ_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ (g s) s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    have hF_at :=
      (hF.differentiableAt (isOpen_lowerHalfPlane.mem_nhds (hseg_t0_im s hs))).hasDerivAt
    have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hseg_s : HasDerivAt (lhpLineSeg (η t₀)) (η t₀ + Complex.I) s :=
      ((((hasDerivAt_const s 1).sub hid).mul_const (-Complex.I)).add
        (hid.mul_const (η t₀))).congr_deriv (by ring)
    have hFs : HasDerivAt (fun r : ℝ ↦ F (lhpLineSeg (η t₀) r))
        (deriv F (lhpLineSeg (η t₀) s) * (η t₀ + Complex.I)) s :=
      (hF_at.scomp s hseg_s).congr_deriv (by rw [smul_eq_mul, mul_comm])
    exact ((hid.mul hFs).mul_const (η' t₀)).congr_deriv (by dsimp only [g]; ring)
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (by rwa [← uIcc_of_le zero_le_one] at hg_cont : ContinuousOn g (uIcc 0 1)).intervalIntegrable
  rw [hasDerivAt_iff_hasFDerivAt]; refine hFDeriv.congr_fderiv ?_
  rw [intervalIntegral.integral_congr fun s hs ↦
    h_fderiv s (by simpa [uIcc_of_le zero_le_one] using hs)]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hL_cont.intervalIntegrable]
  simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hg_int]
  simp [Φ, lhpLineSeg]

private lemma integral_curve_eq_sub_lhpPrimitive {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) {η η' : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hη_cd : ContDiff ℝ 1 η) (hη_deriv : ∀ t, HasDerivAt η (η' t) t)
    (hη_im : ∀ t ∈ Icc a b, (η t).im < 0) (hη'_cont : ContinuousOn η' (Icc a b)) :
    ∫ t in a..b, F (η t) * η' t = lhpPrimitive F (η b) - lhpPrimitive F (η a) := by
  have h_deriv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ lhpPrimitive F (η s)) (F (η t) * η' t) t := fun t ht ↦
    hasDerivAt_curve_lhpPrimitive hF hη_cd hη_deriv (hη_im t (by rwa [uIcc_of_le hab] at ht))
  have h_cont : ContinuousOn (fun t ↦ F (η t) * η' t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (hF.continuousOn.comp hη_cd.continuous.continuousOn hη_im).mul hη'_cont
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable

private lemma integral_seg_eq_sub_lhpPrimitive {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) {p q : ℂ} (hp : p.im < 0) (hq : q.im < 0) :
    (∫ s in (0 : ℝ)..1, F ((1 - (s : ℂ)) * p + (s : ℂ) * q) * (q - p)) =
      lhpPrimitive F q - lhpPrimitive F p := by
  let η : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) * p + (s : ℂ) * q
  have hc : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hid : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := fun _ ↦ Complex.ofRealCLM.hasDerivAt
  have hη_im : ∀ s ∈ Icc (0 : ℝ) 1, (η s).im < 0 := fun s hs ↦ by
    rw [show (η s).im = (1 - s) * p.im + s * q.im by simp [η, Complex.add_im, Complex.mul_im]]
    rcases hs.1.eq_or_lt with h0 | hs0; · rw [← h0]; simpa using hp
    · nlinarith [sub_nonneg.mpr hs.2]
  simpa [η] using integral_curve_eq_sub_lhpPrimitive hF zero_le_one
    (((contDiff_const.sub hc).mul contDiff_const).add (hc.mul contDiff_const))
    (fun s ↦ ((((hasDerivAt_const s 1).sub (hid s)).mul_const p).add
      ((hid s).mul_const q)).congr_deriv (by ring)) hη_im continuousOn_const

private lemma norm_cpow_half_eq_sqrt_norm {z : ℂ} (hz : z ≠ 0) :
    ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  rw [Complex.norm_cpow_of_ne_zero hz, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp [Real.sqrt_eq_rpow]

private lemma integrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹) volume (-1 : ℝ) 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-1 / 2 : ℝ)) volume (-1 : ℝ) 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2)
      (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_left 1
    rw [show (1 : ℝ) - 0 = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num] at h; exact h.symm
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ (-1 / 2 : ℝ)) volume (-1 : ℝ) 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2)
      (by norm_num : (-1 : ℝ) < -1 / 2)).comp_add_right 1
    rw [show (0 : ℝ) - 1 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at h
    simpa [add_comm] using h
  refine (h1.add h2).mono_fun
    ((continuous_const.sub (continuous_pow 2)).sqrt.measurable.inv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
      (Real.rpow_nonneg (by linarith [hx.1]) _))]
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · simp only [one_pow, sub_self, Real.sqrt_zero, inv_zero]
    exact add_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  · have h1m : 0 < 1 - x := sub_pos.mpr hx_lt
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have hinv1 : (Real.sqrt (1 - x))⁻¹ = (1 - x) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1m.le]; norm_num
    have hinv2 : (Real.sqrt (1 + x))⁻¹ = (1 + x) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1p.le]; norm_num
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.sqrt_mul h1m.le, mul_inv, hinv1, hinv2]
    rcases le_or_gt x 0 with hx0 | hx0
    · have := Real.rpow_le_one_of_one_le_of_nonpos (x := 1 - x) (z := -1 / 2) (by linarith)
        (by norm_num)
      nlinarith [Real.rpow_nonneg h1m.le (-1 / 2 : ℝ), Real.rpow_nonneg h1p.le (-1 / 2 : ℝ)]
    · have := Real.rpow_le_one_of_one_le_of_nonpos (x := 1 + x) (z := -1 / 2) (by linarith)
        (by norm_num)
      nlinarith [Real.rpow_nonneg h1m.le (-1 / 2 : ℝ), Real.rpow_nonneg h1p.le (-1 / 2 : ℝ)]

private lemma contDiff_gamma1 (α : ℝ) : ContDiff ℝ 1 (gamma1 α) := by
  rw [show gamma1 α = fun τ : ℝ ↦
    1 + (τ : ℂ) ^ 4 - 2 * Complex.I * (betaMinus α : ℂ) * (τ : ℂ) ^ 2 from funext (gamma1_def α)]
  have hc : ContDiff ℝ 1 (fun τ : ℝ ↦ (τ : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.add (hc.pow 4)).sub (contDiff_const.mul (hc.pow 2))
private lemma contDiff_gamma2 (α : ℝ) : ContDiff ℝ 1 (gamma2 α) := by
  rw [show gamma2 α = fun τ : ℝ ↦
    -1 + (τ : ℂ) ^ 4 - 2 * Complex.I * (betaPlus α : ℂ) * (τ : ℂ) ^ 2 from funext (gamma2_def α)]
  have hc : ContDiff ℝ 1 (fun τ : ℝ ↦ (τ : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.add (hc.pow 4)).sub (contDiff_const.mul (hc.pow 2))
private lemma contDiff_bernsteinContour (ρ : ℝ) : ContDiff ℝ 1 (bernsteinContour ρ) := by
  rw [show bernsteinContour ρ = fun θ : ℝ ↦
    (Complex.bernsteinSemiMajor ρ : ℂ) * (Real.cos θ : ℂ) -
      Complex.I * (Complex.bernsteinSemiMinor ρ : ℂ) * (Real.sin θ : ℂ) from
    funext (bernsteinContour_def ρ)]
  have hc : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul (hc.comp Real.contDiff_cos)).sub
    (contDiff_const.mul (hc.comp Real.contDiff_sin))
private lemma continuous_uMinus (α : ℝ) : Continuous (uMinus α) := by
  rw [show uMinus α = fun τ : ℝ ↦ (τ : ℂ) ^ 2 - Complex.I * (betaMinus α : ℂ) from
    funext (uMinus_def α)]; fun_prop
private lemma continuous_uPlus (α : ℝ) : Continuous (uPlus α) := by
  rw [show uPlus α = fun τ : ℝ ↦ (τ : ℂ) ^ 2 - Complex.I * (betaPlus α : ℂ) from
    funext (uPlus_def α)]; fun_prop

private lemma norm_contourKernel_le {h : ℂ → ℂ} {M : ℝ} {z : ℂ} (hz : z.im < 0) (hh : ‖h z‖ ≤ M) :
    ‖contourKernel h z‖ ≤ M / Real.sqrt (‖1 - z‖ * ‖1 + z‖) := by
  have h1m : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_im_lt_zero hz)
  have h1p : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_im_lt_zero hz)
  rw [contourKernel, norm_div, norm_mul, norm_cpow_half_eq_sqrt_norm h1m,
    norm_cpow_half_eq_sqrt_norm h1p, ← Real.sqrt_mul (norm_nonneg _)]
  exact div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)

private lemma delta_sq_bound_of_lt_sqrt {δ B : ℝ} (hδ0 : 0 < δ) (hB : 0 < B)
    (hlt : δ < Real.sqrt (1 / B)) : B * δ ^ 2 ≤ 1 := by
  have hsq := pow_lt_pow_left₀ hlt hδ0.le two_ne_zero
  rw [Real.sq_sqrt (by positivity)] at hsq; linarith [(lt_div_iff₀ hB).mp hsq]

private lemma tendsto_short_seg_zero {h : ℂ → ℂ} {K : Set ℂ} {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hh_bound : ∀ z ∈ K, ‖h z‖ ≤ M) {p q : ℝ → ℂ} {C : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hdiff : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖q δ - p δ‖ ≤ C * δ ^ k)
    (hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - (s : ℂ)) * p δ + (s : ℂ) * q δ ∈ K ∧
      ((1 - (s : ℂ)) * p δ + (s : ℂ) * q δ).im ≤ -c * δ ^ 2 ∧
      (1 ≤ ‖1 - ((1 - (s : ℂ)) * p δ + (s : ℂ) * q δ)‖ ∨
       1 ≤ ‖1 + ((1 - (s : ℂ)) * p δ + (s : ℂ) * q δ)‖)) :
    Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..1,
      contourKernel h ((1 - (s : ℂ)) * p δ + (s : ℂ) * q δ) * (q δ - p δ)) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖∫ s in (0 : ℝ)..1, contourKernel h ((1 - (s : ℂ)) * p δ + (s : ℂ) * q δ) * (q δ - p δ)‖ ≤
        (M * C / Real.sqrt c) * δ ^ (k - 1) := by
    filter_upwards [self_mem_nhdsWithin, hdiff, hmem] with δ hδ hd hm
    have hδ0 : 0 < δ := hδ
    have hcδ2 : 0 < c * δ ^ 2 := mul_pos hc (sq_pos_of_pos hδ0)
    have hpt : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖contourKernel h ((1 - (s : ℂ)) * p δ + (s : ℂ) * q δ) * (q δ - p δ)‖ ≤
          (M * C / Real.sqrt c) * δ ^ (k - 1) := fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      let z := (1 - (s : ℂ)) * p δ + (s : ℂ) * q δ
      obtain ⟨hzK, him_z, h1⟩ := hm s (Ioc_subset_Icc_self hs)
      have hzim : z.im < 0 := lt_of_le_of_lt him_z (by linarith)
      have hprod : c * δ ^ 2 ≤ ‖1 - z‖ * ‖1 + z‖ := by
        rcases h1 with h1 | h1
        · have him2 := (show c * δ ^ 2 ≤ |(1 + z).im| by
            rw [Complex.add_im, Complex.one_im, zero_add, abs_of_neg hzim]; linarith).trans
            (Complex.abs_im_le_norm _)
          nlinarith [norm_nonneg (1 + z)]
        · have him1 := (show c * δ ^ 2 ≤ |(1 - z).im| by
            rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, abs_of_neg hzim]; linarith).trans
            (Complex.abs_im_le_norm _)
          nlinarith [norm_nonneg (1 - z)]
      have hsq_pos : 0 < Real.sqrt c * δ := mul_pos (Real.sqrt_pos.mpr hc) hδ0
      have hsqrt_ge : Real.sqrt c * δ ≤ Real.sqrt (‖1 - z‖ * ‖1 + z‖) := by
        rw [← Real.sqrt_sq hδ0.le, ← Real.sqrt_mul hc.le]; exact Real.sqrt_le_sqrt hprod
      have hF_le := (norm_contourKernel_le hzim (hh_bound z hzK)).trans
        (div_le_div_of_nonneg_left hM hsq_pos hsqrt_ge)
      rw [norm_mul]
      refine (mul_le_mul hF_le hd (norm_nonneg _) (div_nonneg hM hsq_pos.le)).trans_eq ?_
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [show m + 2 - 1 = m + 1 by omega, pow_succ]
      field_simp [hδ0.ne', (Real.sqrt_pos.mpr hc).ne']
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (k - 1)) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (show k - 1 ≠ 0 by omega)] using
      ((continuous_pow (k - 1)).continuousAt (x := (0 : ℝ))).tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa [mul_zero] using (h0.mono_left nhdsWithin_le_nhds).const_mul (M * C / Real.sqrt c)))

private lemma tendsto_integral_from_zero {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun δ : ℝ ↦ ∫ τ in δ..T, f τ) (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..T, f τ)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf.norm
  have hsmall : Tendsto (fun δ : ℝ ↦ ∫ τ in (0 : ℝ)..δ, f τ) (𝓝[>] 0) (𝓝 0) := by
    have hbd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖∫ τ in (0 : ℝ)..δ, f τ‖ ≤ max B 0 * δ := by
      filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
      have hpt : ∀ τ ∈ uIoc (0 : ℝ) δ, ‖f τ‖ ≤ max B 0 := fun τ hτ ↦ by
        rw [uIoc_of_le hδ.1.le] at hτ
        exact (hB ⟨τ, ⟨hτ.1.le, hτ.2.trans hδ.2.le⟩, rfl⟩).trans (le_max_left _ _)
      simpa [abs_of_pos hδ.1] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
        (by simpa [mul_zero] using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul (max B 0)))
  refine (by simpa using tendsto_const_nhds.sub hsmall :
      Tendsto (fun δ ↦ (∫ τ in (0 : ℝ)..T, f τ) - (∫ τ in (0 : ℝ)..δ, f τ)) _ _).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc_right hδ.2.le)).intervalIntegrable_of_Icc hδ.1.le)
    ((hf.mono (Icc_subset_Icc_left hδ.1.le)).intervalIntegrable_of_Icc hδ.2.le)]; ring

private lemma gamma1_raw_eq_desingularized {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h : ℂ → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ τ in a..b, h (gamma1 α τ) * deriv (gamma1 α) τ /
        ((1 - gamma1 α τ) ^ (1 / 2 : ℂ) * (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) =
      ∫ τ in a..b, h (gamma1 α τ) * (-4 * Complex.I * uMinus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 + gamma1 α τ) ^ (1 / 2 : ℂ)) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := lt_of_le_of_lt ha hτ.1
  have hne : Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ_pos.ne')
  rw [deriv_gamma1, one_sub_gamma1_cpow_half hα0 hα1 hτ_pos.le,
    show h (gamma1 α τ) * (4 * (τ : ℂ) * uMinus α τ) =
      (Complex.I * (τ : ℂ)) * (h (gamma1 α τ) * (-4 * Complex.I * uMinus α τ)) by
      linear_combination 4 * h (gamma1 α τ) * (τ : ℂ) * uMinus α τ * Complex.I_sq,
    mul_assoc (Complex.I * (τ : ℂ)), mul_div_mul_left _ _ hne]

private lemma gamma2_raw_eq_desingularized (α : ℝ) (h : ℂ → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ τ in a..b, h (gamma2 α τ) * deriv (gamma2 α) τ /
        ((1 - gamma2 α τ) ^ (1 / 2 : ℂ) * (1 + gamma2 α τ) ^ (1 / 2 : ℂ))) =
      ∫ τ in a..b, h (gamma2 α τ) * (4 * uPlus α τ) /
        ((1 - gamma2 α τ) ^ (1 / 2 : ℂ) *
          ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ)) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := lt_of_le_of_lt ha hτ.1
  rw [deriv_gamma2, one_add_gamma2_cpow_half α hτ_pos.le,
    show h (gamma2 α τ) * (4 * (τ : ℂ) * uPlus α τ) =
      (τ : ℂ) * (h (gamma2 α τ) * (4 * uPlus α τ)) by ring,
    show (1 - gamma2 α τ) ^ (1 / 2 : ℂ) *
        ((τ : ℂ) * ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ)) =
      (τ : ℂ) * ((1 - gamma2 α τ) ^ (1 / 2 : ℂ) *
        ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ)) by ring,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hτ_pos.ne')]

/-- General lower-half-plane Cauchy contour deformation: for `0 < α < 1`, `1 < ρ`, and any
`h : ℂ → ℂ` holomorphic on `{z : ℂ | z.re < α⁻¹ ∨ z.im < 0}`, the Chebyshev interval integral on
`[-1, 1]` decomposes as `-∫_{γ₁} + ∫_{γ₂} - ∫_{E_c}`. -/
theorem chebIntegral_eq_contourDecomp {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {z : ℂ | z.re < α⁻¹ ∨ z.im < 0}) :
    ∫ x in (-1 : ℝ)..1, h (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) =
      -(∫ τ in (0 : ℝ)..tau1 α ρ,
          h (gamma1 α τ) * deriv (gamma1 α) τ /
            ((1 - gamma1 α τ) ^ (1 / 2 : ℂ) * (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) +
      (∫ τ in (0 : ℝ)..tau2 α ρ,
          h (gamma2 α τ) * deriv (gamma2 α) τ /
            ((1 - gamma2 α τ) ^ (1 / 2 : ℂ) * (1 + gamma2 α τ) ^ (1 / 2 : ℂ))) -
      (∫ θ in theta1 α ρ..theta2 α ρ,
          h (bernsteinContour ρ θ) * deriv (bernsteinContour ρ) θ /
            ((1 - bernsteinContour ρ θ) ^ (1 / 2 : ℂ) *
              (1 + bernsteinContour ρ θ) ^ (1 / 2 : ℂ))) := by
  let F := contourKernel h
  have hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0} := differentiableOn_contourKernel hh
  have hτ₁ : 0 < tau1 α ρ := tau1_pos hα0 hα1 hρ
  have hτ₂ : 0 < tau2 α ρ := tau2_pos hα0 hα1 hρ
  obtain ⟨_, hθ₁₂, _⟩ := theta1_lt_theta2_lt_pi hα0 hα1 hρ
  have hβm : 0 < betaMinus α := betaMinus_pos hα0 hα1
  have hβp : 0 < betaPlus α := betaPlus_pos hα0
  have hβlt : betaMinus α < betaPlus α := betaMinus_lt_betaPlus hα0 hα1.le
  have hα_inv_gt : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
  let g₁c : ℝ → ℂ := fun τ ↦ h (gamma1 α τ) * (-4 * Complex.I * uMinus α τ) /
    (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
      (1 + gamma1 α τ) ^ (1 / 2 : ℂ))
  let g₂c : ℝ → ℂ := fun τ ↦ h (gamma2 α τ) * (4 * uPlus α τ) /
    ((1 - gamma2 α τ) ^ (1 / 2 : ℂ) *
      ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ))
  have hγ₁_mem : ∀ τ ∈ Icc (0 : ℝ) (tau1 α ρ), gamma1 α τ ∈ {z : ℂ | z.re < α⁻¹ ∨ z.im < 0} :=
    fun τ hτ ↦ hτ.1.eq_or_lt.elim (fun h0 ↦ Or.inl (by rw [← h0]; simpa using hα_inv_gt))
      (fun hp ↦ Or.inr (gamma1_im_lt_zero hα0 hα1 hp))
  have hγ₂_mem : ∀ τ ∈ Icc (0 : ℝ) (tau2 α ρ), gamma2 α τ ∈ {z : ℂ | z.re < α⁻¹ ∨ z.im < 0} :=
    fun τ hτ ↦ hτ.1.eq_or_lt.elim (fun h0 ↦ Or.inl (by rw [← h0]; simpa using by linarith))
      (fun hp ↦ Or.inr (gamma2_im_lt_zero hα0 hp))
  have hg₁c_cont : ContinuousOn g₁c (Icc 0 (tau1 α ρ)) := by
    have hd1 := Continuous.cpow (by fun_prop : Continuous fun τ : ℝ ↦
      (τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) (continuous_const (y := (1 / 2 : ℂ)))
      (sq_sub_two_mul_I_mul_betaMinus_mem_slitPlane hα0 hα1)
    have hd2 := Continuous.cpow (continuous_const.add (contDiff_gamma1 α).continuous)
      (continuous_const (y := (1 / 2 : ℂ))) (one_add_gamma1_mem_slitPlane α)
    exact ((hh.continuousOn.comp (contDiff_gamma1 α).continuous.continuousOn hγ₁_mem).mul
      (continuous_const.mul (continuous_uMinus α)).continuousOn).div (hd1.mul hd2).continuousOn
      fun τ _ ↦ mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
        (sq_sub_two_mul_I_mul_betaMinus_mem_slitPlane hα0 hα1 τ))))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
          (one_add_gamma1_mem_slitPlane α τ))))
  have hg₂c_cont : ContinuousOn g₂c (Icc 0 (tau2 α ρ)) := by
    have hd1 := Continuous.cpow (continuous_const.sub (contDiff_gamma2 α).continuous)
      (continuous_const (y := (1 / 2 : ℂ))) (one_sub_gamma2_mem_slitPlane hα0)
    have hd2 := Continuous.cpow (by fun_prop : Continuous fun τ : ℝ ↦
      (τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) (continuous_const (y := (1 / 2 : ℂ)))
      (sq_sub_two_mul_I_mul_betaPlus_mem_slitPlane hα0)
    exact ((hh.continuousOn.comp (contDiff_gamma2 α).continuous.continuousOn hγ₂_mem).mul
      (continuous_const.mul (continuous_uPlus α)).continuousOn).div (hd1.mul hd2).continuousOn
      fun τ _ ↦ mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
        (one_sub_gamma2_mem_slitPlane hα0 τ))))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
          (sq_sub_two_mul_I_mul_betaPlus_mem_slitPlane hα0 τ))))
  let r₀ : ℝ := (α⁻¹ - 1) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  let K : Set ℂ := {z : ℂ | z.re ∈ Icc (-2 : ℝ) (1 + r₀) ∧ z.im ∈ Icc (-1 : ℝ) 0}
  have hK_comp : IsCompact K := by
    rw [show K = Complex.equivRealProdCLM.symm '' (Icc (-2 : ℝ) (1 + r₀) ×ˢ Icc (-1 : ℝ) 0) by
      ext z; constructor
      · intro hz; refine ⟨(z.re, z.im), hz, ?_⟩; apply Complex.ext <;> simp
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact ⟨by simpa using hxy.1, by simpa using hxy.2⟩]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK_sub : K ⊆ {z : ℂ | z.re < α⁻¹ ∨ z.im < 0} := fun z hz ↦
    Or.inl (by linarith [hz.1.2, show 1 + r₀ < α⁻¹ by dsimp [r₀]; linarith])
  obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image (hh.mono hK_sub).continuousOn.norm
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hh_K : ∀ z ∈ K, ‖h z‖ ≤ M := fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let B : ℝ → ℂ := fun δ ↦ -1 - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2
  let C : ℝ → ℂ := fun δ ↦ 1 - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2
  let δ_max : ℝ := min (min (tau1 α ρ) (tau2 α ρ))
    (min (min (Real.sqrt (Real.sqrt r₀)) ((1 : ℝ) / 2)) (Real.sqrt (1 / (2 * betaPlus α))))
  have hδ_max_pos : 0 < δ_max := by positivity
  have hseg1 : Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..1,
      F ((1 - (s : ℂ)) * gamma2 α δ + (s : ℂ) * B δ) * (B δ - gamma2 α δ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_short_seg_zero hM_nonneg (mul_pos two_pos hβm) hh_K
      (C := 1 + 2 * (betaPlus α - betaMinus α)) le_rfl ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
      rw [show B δ - gamma2 α δ = -(δ : ℂ) ^ 4 +
          ((2 * (betaPlus α - betaMinus α) * δ ^ 2 : ℝ) : ℂ) * Complex.I by
        rw [gamma2_def]; dsimp only [B]; push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hδ.1.le, Real.norm_of_nonneg (by nlinarith)]
      linarith [pow_le_pow_of_le_one hδ.1.le hδ.2.le (by norm_num : 2 ≤ 4)]
    · filter_upwards [Ioo_mem_nhdsGT hδ_max_pos] with δ hδ s hs
      have hδ0 : 0 < δ := hδ.1
      have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ.2
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hδ_sq_im : 2 * betaPlus α * δ ^ 2 ≤ 1 := delta_sq_bound_of_lt_sqrt hδ0
        (by positivity) (lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _)))
      have hre : ((1 - (s : ℂ)) * gamma2 α δ + (s : ℂ) * B δ).re = -1 + (1 - s) * δ ^ 4 := by
        simp [B, Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]; ring
      have him : ((1 - (s : ℂ)) * gamma2 α δ + (s : ℂ) * B δ).im =
          -2 * ((1 - s) * betaPlus α + s * betaMinus α) * δ ^ 2 := by
        simp [B, Complex.add_im, Complex.mul_im, ← Complex.ofReal_pow]; ring
      have hδ4_lt : δ ^ 4 < 1 := pow_lt_one₀ hδ0.le (by linarith) (by norm_num)
      have hs0 : 0 ≤ (1 - s) * δ ^ 4 := mul_nonneg (sub_nonneg.mpr hs.2) (pow_nonneg hδ0.le 4)
      have hs1 : (1 - s) * δ ^ 4 ≤ δ ^ 4 :=
        mul_le_of_le_one_left (pow_nonneg hδ0.le 4) (by linarith [hs.1])
      have him_lo : -2 * betaPlus α * δ ^ 2 ≤
          -2 * ((1 - s) * betaPlus α + s * betaMinus α) * δ ^ 2 := by
        nlinarith [hs.1, hs.2, sq_pos_of_pos hδ0]
      have him_hi : -2 * ((1 - s) * betaPlus α + s * betaMinus α) * δ ^ 2 ≤
          -(2 * betaMinus α) * δ ^ 2 := by nlinarith [hs.1, hs.2, sq_pos_of_pos hδ0]
      have him_neg : -(2 * betaMinus α) * δ ^ 2 ≤ 0 := by nlinarith [sq_pos_of_pos hδ0]
      refine ⟨⟨⟨by rw [hre]; linarith, by rw [hre]; linarith⟩,
        ⟨by rw [him]; linarith, by rw [him]; linarith⟩⟩, by rw [him]; linarith, Or.inl ?_⟩
      exact ((show 1 ≤ (1 - ((1 - (s : ℂ)) * gamma2 α δ + (s : ℂ) * B δ)).re by
        rw [Complex.sub_re, Complex.one_re, hre]; linarith).trans (le_abs_self _)).trans
        (Complex.abs_re_le_norm _)
  have hseg3 : Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..1,
      F ((1 - (s : ℂ)) * C δ + (s : ℂ) * gamma1 α δ) * (gamma1 α δ - C δ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_short_seg_zero hM_nonneg (mul_pos two_pos hβm) hh_K (C := 1)
      (by norm_num : 2 ≤ 4) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : 0 < δ := hδ
      rw [show gamma1 α δ - C δ = (δ : ℂ) ^ 4 by rw [gamma1_def]; dsimp only [C]; ring,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0.le, one_mul]
    · filter_upwards [Ioo_mem_nhdsGT hδ_max_pos] with δ hδ s hs
      have hδ0 : 0 < δ := hδ.1
      have hδ_r0 : δ < Real.sqrt (Real.sqrt r₀) := lt_of_lt_of_le hδ.2
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hδ2_r0 := pow_lt_pow_left₀ hδ_r0 hδ0.le two_ne_zero
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at hδ2_r0
      have hδ4_r0 : δ ^ 4 < r₀ := by
        have := pow_lt_pow_left₀ hδ2_r0 (sq_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt hr₀.le, ← pow_mul] at this
      have hδ_sq_im : 2 * betaPlus α * δ ^ 2 ≤ 1 := delta_sq_bound_of_lt_sqrt hδ0
        (by positivity) (lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _)))
      have hre : ((1 - (s : ℂ)) * C δ + (s : ℂ) * gamma1 α δ).re = 1 + s * δ ^ 4 := by
        simp [C, Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]; ring
      have him : ((1 - (s : ℂ)) * C δ + (s : ℂ) * gamma1 α δ).im = -2 * betaMinus α * δ ^ 2 := by
        simp [C, Complex.add_im, Complex.mul_im, ← Complex.ofReal_pow]; ring
      have hs0 : 0 ≤ s * δ ^ 4 := mul_nonneg hs.1 (pow_nonneg hδ0.le 4)
      have hs1 : s * δ ^ 4 ≤ δ ^ 4 := mul_le_of_le_one_left (pow_nonneg hδ0.le 4) hs.2
      have him_bd : 2 * betaMinus α * δ ^ 2 ≤ 1 := by nlinarith [sq_pos_of_pos hδ0]
      have him_pos : 0 ≤ 2 * betaMinus α * δ ^ 2 := by positivity
      refine ⟨⟨⟨by rw [hre]; linarith, by rw [hre]; linarith⟩,
        ⟨by rw [him]; linarith, by rw [him]; linarith⟩⟩, by rw [him]; linarith, Or.inr ?_⟩
      exact ((show 1 ≤ (1 + ((1 - (s : ℂ)) * C δ + (s : ℂ) * gamma1 α δ)).re by
        rw [Complex.add_re, Complex.one_re, hre]; linarith).trans (le_abs_self _)).trans
        (Complex.abs_re_le_norm _)
  have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
  have hseg2 : Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..1,
      F ((1 - (s : ℂ)) * B δ + (s : ℂ) * C δ) * (C δ - B δ))
      (𝓝[>] 0) (𝓝 (∫ x in (-1 : ℝ)..1, h (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ))) := by
    have hchange : ∀ δ : ℝ,
        (∫ s in (0 : ℝ)..1, F ((1 - (s : ℂ)) * B δ + (s : ℂ) * C δ) * (C δ - B δ)) =
          ∫ x in (-1 : ℝ)..1, F ((x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2) := by
      intro δ
      have hmul := intervalIntegral.integral_comp_mul_add
        (fun x : ℝ ↦ F ((x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2))
        (a := (0 : ℝ)) (b := 1) two_ne_zero (-1)
      rw [show (2 : ℝ) * 0 + -1 = -1 by norm_num, show (2 : ℝ) * 1 + -1 = 1 by norm_num] at hmul
      simp_rw [show C δ - B δ = 2 by dsimp only [B, C]; ring,
        show ∀ s : ℝ, (1 - (s : ℂ)) * B δ + (s : ℂ) * C δ =
          (((2 * s + -1 : ℝ) : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2) from
          fun s ↦ by dsimp only [B, C]; push_cast; ring]
      rw [intervalIntegral.integral_mul_const, hmul, Complex.real_smul]; push_cast; ring
    simp_rw [hchange]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun x : ℝ ↦ M * (Real.sqrt (1 - x ^ 2))⁻¹) ?_ ?_
      (integrable_inv_sqrt_one_sub_sq.const_mul M) ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ_max_pos] with δ hδ
      have hline : Continuous
          (fun x : ℝ ↦ (x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2) := by fun_prop
      have hcont : ContinuousOn
          (fun x : ℝ ↦ F ((x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2))
          (Icc (-1 : ℝ) 1) :=
        hF.continuousOn.comp hline.continuousOn fun x _ ↦ by
          change ((x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2).im < 0
          have him : ((x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2).im =
              -(2 * betaMinus α * δ ^ 2) := by
            simp [Complex.sub_im, Complex.mul_im, ← Complex.ofReal_pow]
          rw [him]; nlinarith [sq_pos_of_pos hδ.1]
      exact (hcont.mono (by rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self)
        ).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Ioo_mem_nhdsGT hδ_max_pos] with δ hδ
      filter_upwards [hne1] with x hx_ne1 hx
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx_ne1
      have hδ0 : 0 < δ := hδ.1
      have hδ_sq_im : 2 * betaPlus α * δ ^ 2 ≤ 1 := delta_sq_bound_of_lt_sqrt hδ0
        (by positivity) (lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _)))
      let z : ℂ := (x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2
      have hzre : z.re = x := by simp [z, ← Complex.ofReal_pow]
      have hzim : z.im = -(2 * betaMinus α * δ ^ 2) := by
        simp [z, Complex.sub_im, Complex.mul_im, ← Complex.ofReal_pow]
      have hzK : z ∈ K := ⟨⟨by rw [hzre]; linarith [hx.1], by rw [hzre]; linarith⟩,
        ⟨by rw [hzim]; nlinarith [sq_pos_of_pos hδ0],
         by rw [hzim]; nlinarith [sq_pos_of_pos hδ0]⟩⟩
      have h1m_ge : 1 - x ≤ ‖1 - z‖ :=
        (show 1 - x ≤ (1 - z).re by rw [Complex.sub_re, Complex.one_re, hzre]).trans
          ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have h1p_ge : 1 + x ≤ ‖1 + z‖ :=
        (show 1 + x ≤ (1 + z).re by rw [Complex.add_re, Complex.one_re, hzre]).trans
          ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hprod_ge : 1 - x ^ 2 ≤ ‖1 - z‖ * ‖1 + z‖ := by
        rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
        exact mul_le_mul h1m_ge h1p_ge (by linarith [hx.1]) (norm_nonneg _)
      simpa [div_eq_mul_inv] using
        (norm_contourKernel_le (by rw [hzim]; nlinarith [sq_pos_of_pos hδ0]) (hh_K z hzK)).trans
          (div_le_div_of_nonneg_left hM_nonneg (Real.sqrt_pos.mpr (by nlinarith [hx.1]))
            (Real.sqrt_le_sqrt hprod_ge))
    · filter_upwards [hne1] with x hx_ne1 hx
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx_ne1
      have h1m_pos : 0 < 1 - x := by linarith
      have h1p_pos : 0 < 1 + x := by linarith [hx.1]
      let φ : ℝ → ℂ := fun δ ↦ (x : ℂ) - 2 * Complex.I * (betaMinus α : ℂ) * (δ : ℂ) ^ 2
      have hφ_cont : ContinuousAt φ 0 := by dsimp [φ]; fun_prop
      have hφ0 : φ 0 = (x : ℂ) := by simp [φ]
      have hh_at : ContinuousAt h (x : ℂ) :=
        (hh.differentiableAt (isOpen_slitRight.mem_nhds (Or.inl (by simp; linarith)))).continuousAt
      have hc1 : ContinuousAt (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) (x : ℂ) :=
        (continuousAt_cpow_const (by rw [Complex.mem_slitPlane_iff]; left; simp; linarith)).comp
          (continuousAt_const.sub continuousAt_id)
      have hc2 : ContinuousAt (fun z : ℂ ↦ (1 + z) ^ (1 / 2 : ℂ)) (x : ℂ) :=
        (continuousAt_cpow_const (by rw [Complex.mem_slitPlane_iff]; left; simp; linarith)).comp
          (continuousAt_const.add continuousAt_id)
      have hval_prod : (1 - (x : ℂ)) ^ (1 / 2 : ℂ) * (1 + (x : ℂ)) ^ (1 / 2 : ℂ) =
          (Real.sqrt (1 - x ^ 2) : ℂ) := by
        rw [show (1 - (x : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (1 - x) : ℂ) by
              simpa using ofReal_cpow_half_eq_sqrt h1m_pos.le,
            show (1 + (x : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (1 + x) : ℂ) by
              simpa [Complex.ofReal_add] using ofReal_cpow_half_eq_sqrt h1p_pos.le,
            ← Complex.ofReal_mul, ← Real.sqrt_mul h1m_pos.le]
        congr 2; ring
      have hF_at : ContinuousAt F (x : ℂ) := hh_at.div (hc1.mul hc2) (by
        rw [hval_prod]
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [hx.1])).ne')
      have htend0 : Tendsto (F ∘ φ) (𝓝 0) (𝓝 (F (x : ℂ))) :=
        hF_at.tendsto.comp (hφ0 ▸ hφ_cont.tendsto)
      rw [show h (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) = F (x : ℂ) by
        dsimp only [F, contourKernel]; rw [hval_prod]]
      exact htend0.mono_left nhdsWithin_le_nhds
  let I_ec := ∫ θ in theta1 α ρ..theta2 α ρ,
    F (bernsteinContour ρ θ) * deriv (bernsteinContour ρ) θ
  have h_ec_eq : I_ec = lhpPrimitive F (bernsteinContour ρ (theta2 α ρ)) -
      lhpPrimitive F (bernsteinContour ρ (theta1 α ρ)) := by
    have hcont_b : ContinuousOn (deriv (bernsteinContour ρ)) (Icc (theta1 α ρ) (theta2 α ρ)) := by
      rw [show deriv (bernsteinContour ρ) = fun θ : ℝ ↦
          -(Complex.bernsteinSemiMajor ρ : ℂ) * (Real.sin θ : ℂ) -
            Complex.I * (Complex.bernsteinSemiMinor ρ : ℂ) * (Real.cos θ : ℂ) from
        funext (deriv_bernsteinContour ρ)]; fun_prop
    exact integral_curve_eq_sub_lhpPrimitive hF hθ₁₂.le (contDiff_bernsteinContour ρ)
      (fun θ ↦ (hasDerivAt_bernsteinContour ρ θ).congr_deriv (deriv_bernsteinContour ρ θ).symm)
      (fun _ hθ ↦ bernsteinContour_im_lt_zero hα0 hα1 hρ hθ) hcont_b
  have h_rhs_lim : Tendsto
      (fun δ : ℝ ↦ -(∫ τ in δ..tau1 α ρ, g₁c τ) + (∫ τ in δ..tau2 α ρ, g₂c τ) - I_ec) (𝓝[>] 0)
      (𝓝 (-(∫ τ in (0 : ℝ)..tau1 α ρ, g₁c τ) + (∫ τ in (0 : ℝ)..tau2 α ρ, g₂c τ) - I_ec)) :=
    (((tendsto_integral_from_zero hτ₁ hg₁c_cont).neg.add
      (tendsto_integral_from_zero hτ₂ hg₂c_cont)).sub tendsto_const_nhds)
  have h_lhs_lim : Tendsto
      (fun δ : ℝ ↦ -(∫ τ in δ..tau1 α ρ, g₁c τ) + (∫ τ in δ..tau2 α ρ, g₂c τ) - I_ec) (𝓝[>] 0)
      (𝓝 (∫ x in (-1 : ℝ)..1, h (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ))) := by
    have hsum := (hseg1.add hseg2).add hseg3
    simp only [zero_add, add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_max_pos] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ ≤ tau1 α ρ := (hδ.2.le.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hδ2 : δ ≤ tau2 α ρ := (hδ.2.le.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hc_g1 : ∫ τ in δ..tau1 α ρ, g₁c τ =
        lhpPrimitive F (bernsteinContour ρ (theta1 α ρ)) - lhpPrimitive F (gamma1 α δ) := by
      rw [← gamma1_raw_eq_desingularized hα0 hα1 h hδ0.le hδ1]
      have hcont_1 : ContinuousOn (deriv (gamma1 α)) (Icc δ (tau1 α ρ)) := by
        rw [show deriv (gamma1 α) = fun τ : ℝ ↦ 4 * (τ : ℂ) * uMinus α τ from
          funext (deriv_gamma1 α)]
        exact ((continuous_const.mul Complex.continuous_ofReal).mul
          (continuous_uMinus α)).continuousOn
      have hcurve := integral_curve_eq_sub_lhpPrimitive hF hδ1 (contDiff_gamma1 α)
        (fun τ ↦ (hasDerivAt_gamma1 α τ).congr_deriv (deriv_gamma1 α τ).symm)
        (fun τ hτ ↦ gamma1_im_lt_zero hα0 hα1 (lt_of_lt_of_le hδ0 hτ.1)) hcont_1
      rw [gamma1_tau1_eq_bernsteinContour hα0 hα1 hρ] at hcurve
      simpa only [F, contourKernel, div_mul_eq_mul_div] using hcurve
    have hc_g2 : ∫ τ in δ..tau2 α ρ, g₂c τ =
        lhpPrimitive F (bernsteinContour ρ (theta2 α ρ)) - lhpPrimitive F (gamma2 α δ) := by
      rw [← gamma2_raw_eq_desingularized α h hδ0.le hδ2]
      have hcont_2 : ContinuousOn (deriv (gamma2 α)) (Icc δ (tau2 α ρ)) := by
        rw [show deriv (gamma2 α) = fun τ : ℝ ↦ 4 * (τ : ℂ) * uPlus α τ from
          funext (deriv_gamma2 α)]
        exact ((continuous_const.mul Complex.continuous_ofReal).mul
          (continuous_uPlus α)).continuousOn
      have hcurve := integral_curve_eq_sub_lhpPrimitive hF hδ2 (contDiff_gamma2 α)
        (fun τ ↦ (hasDerivAt_gamma2 α τ).congr_deriv (deriv_gamma2 α τ).symm)
        (fun τ hτ ↦ gamma2_im_lt_zero hα0 (lt_of_lt_of_le hδ0 hτ.1)) hcont_2
      rw [gamma2_tau2_eq_bernsteinContour hα0 hα1 hρ] at hcurve
      simpa only [F, contourKernel, div_mul_eq_mul_div] using hcurve
    have hB_im : (B δ).im < 0 := by
      have : (B δ).im = -(2 * betaMinus α * δ ^ 2) := by
        simp [B, Complex.sub_im, Complex.mul_im, ← Complex.ofReal_pow]
      rw [this]; nlinarith [sq_pos_of_pos hδ0]
    have hC_im : (C δ).im < 0 := by
      have : (C δ).im = -(2 * betaMinus α * δ ^ 2) := by
        simp [C, Complex.sub_im, Complex.mul_im, ← Complex.ofReal_pow]
      rw [this]; nlinarith [sq_pos_of_pos hδ0]
    rw [integral_seg_eq_sub_lhpPrimitive hF (gamma2_im_lt_zero hα0 hδ0) hB_im,
      integral_seg_eq_sub_lhpPrimitive hF hB_im hC_im,
      integral_seg_eq_sub_lhpPrimitive hF hC_im (gamma1_im_lt_zero hα0 hα1 hδ0),
      hc_g1, hc_g2, h_ec_eq]; ring
  rw [tendsto_nhds_unique h_lhs_lim h_rhs_lim,
    gamma1_raw_eq_desingularized hα0 hα1 h le_rfl hτ₁.le,
    gamma2_raw_eq_desingularized α h le_rfl hτ₂.le]
  dsimp only [g₁c, g₂c, I_ec, F, contourKernel]; simp only [div_mul_eq_mul_div]

/-! ### Part 2: Segment integrands and exact contour decompositions -/

/-- Subtraction identity $1 - \gamma_1(\tau) = -\tau^2 (\tau^2 - 2 i \beta_-)$. -/
theorem one_sub_gamma1 (α τ : ℝ) :
    1 - gamma1 α τ = -(τ : ℂ) ^ 2 * ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) := by
  rw [gamma1_def]; ring

/-- Subtraction identity $1 - \gamma_2(\tau) = 2 - \tau^4 + 2 i \beta_+ \tau^2$. -/
theorem one_sub_gamma2 (α τ : ℝ) :
    1 - gamma2 α τ = 2 - (τ : ℂ) ^ 4 + 2 * Complex.I * (betaPlus α : ℂ) * (τ : ℂ) ^ 2 := by
  rw [gamma2_def]; ring

private lemma cpow_half_pow {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    (w ^ (1 / 2 : ℂ)) ^ n = w ^ ((n : ℂ) / 2) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma one_sub_mul_mem_slitPlane {α : ℝ} (hα0 : 0 < α) {z : ℂ}
    (hz : z.re < α⁻¹ ∨ z.im < 0) : 1 - (α : ℂ) * z ∈ Complex.slitPlane := by
  rcases hz with hre | him
  · rw [Complex.mem_slitPlane_iff]; left
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [(mul_lt_mul_of_pos_left hre hα0).trans_eq (mul_inv_cancel₀ hα0.ne')]
  · exact one_sub_mul_mem_slitPlane_of_im_lt_zero hα0.le him

private lemma chebProfile_eq_contour {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ)
    (κ : ℝ) (m : ℕ) {Φ W : ℂ → ℂ} {I₁ I₂ Iₑ : ℝ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {w : ℂ | w ≠ 0}) (hW : Differentiable ℂ W)
    (hI₁ : ∀ τ : ℝ, (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) * ((Complex.I * (Real.sqrt α : ℂ) * uMinus α τ) *
      Φ (Complex.I * (Real.sqrt α : ℂ) * uMinus α τ)) * W (gamma1 α τ) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ) = I₁ τ)
    (hI₂ : ∀ τ : ℝ, (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) * ((Complex.I * (Real.sqrt α : ℂ) * uPlus α τ) *
      Φ (Complex.I * (Real.sqrt α : ℂ) * uPlus α τ)) * W (gamma2 α τ) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ) = I₂ τ)
    (hIₑ : ∀ θ ∈ Icc (theta1 α ρ) (theta2 α ρ),
      (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
        (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
      Φ ((1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) * W (bernsteinContour ρ θ) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) *
      deriv (bernsteinContour ρ) θ = Iₑ θ) :
    (∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (κ : ℂ) * (chebWaveFactor α x : ℂ)) * Φ (chebWaveFactor α x : ℂ) *
          W (x : ℂ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) /
          (Real.sqrt (1 - x ^ 2) : ℂ)) =
      -(-((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ, I₁ τ) +
      (-((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ, I₂ τ) -
      (∫ θ in theta1 α ρ..theta2 α ρ, Iₑ θ) := by
  let h : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * z) ^ (1 / 2 : ℂ)) *
    Φ ((1 - (α : ℂ) * z) ^ (1 / 2 : ℂ)) * W z * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z
  have hh : DifferentiableOn ℂ h {z : ℂ | z.re < α⁻¹ ∨ z.im < 0} := fun z hz ↦ by
    have hs_mem := one_sub_mul_mem_slitPlane hα0 hz
    have hs_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - (α : ℂ) * w) ^ (1 / 2 : ℂ)) z :=
      ((differentiableAt_const 1).sub (differentiableAt_id.const_mul (α : ℂ))).cpow_const hs_mem
    have hs_ne : (1 - (α : ℂ) * z) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hs_mem))
    exact ((((hs_diff.const_mul _).cexp.mul
      ((hΦ.differentiableAt (isOpen_ne.mem_nhds hs_ne)).comp z hs_diff)).mul (hW z)).mul
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).differentiableAt).differentiableWithinAt
  have hlhs : (∫ x in (-1 : ℝ)..1,
      Complex.exp (Complex.I * (κ : ℂ) * (chebWaveFactor α x : ℂ)) * Φ (chebWaveFactor α x : ℂ) *
        W (x : ℂ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) /
        (Real.sqrt (1 - x ^ 2) : ℂ)) =
      ∫ x in (-1 : ℝ)..1, h (x : ℂ) / (Real.sqrt (1 - x ^ 2) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hpos := chebWaveFactor_pos (by rw [abs_of_pos hα0]; exact hα1) hx
    rw [chebWaveFactor_def, Real.sqrt_pos] at hpos
    dsimp only [h]
    rw [show 1 - (α : ℂ) * (x : ℂ) = ((1 - α * x : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_half_eq_sqrt hpos.le, chebWaveFactor_def]
  have hsα : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα0).ne'
  obtain ⟨_, hθ₁₂, _⟩ := theta1_lt_theta2_lt_pi hα0 hα1 hρ
  rw [hlhs, chebIntegral_eq_contourDecomp hα0 hα1 hρ hh,
    gamma1_raw_eq_desingularized hα0 hα1 h le_rfl (tau1_pos hα0 hα1 hρ).le,
    gamma2_raw_eq_desingularized α h le_rfl (tau2_pos hα0 hα1 hρ).le,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · congr 1
    · congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← hI₁ τ]; dsimp only [h]
      rw [exp_I_mul_sqrt_gamma1 hα0 hα1 κ τ, one_sub_mul_gamma1_cpow_half hα0 hα1 τ]
      field_simp [hsα]
    · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← hI₂ τ]; dsimp only [h]
      rw [exp_I_mul_sqrt_gamma2 hα0 κ τ, one_sub_mul_gamma2_cpow_half hα0 τ]
      have h4 : (-((4 * Complex.I) / (Real.sqrt α : ℂ))) * (Complex.I * (Real.sqrt α : ℂ)) = 4 := by
        field_simp [hsα]; rw [Complex.I_sq]; ring
      calc Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) *
              Φ (Complex.I * (Real.sqrt α : ℂ) * uPlus α τ) * W (gamma2 α τ) *
              (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ) * (4 * uPlus α τ) /
              ((1 - gamma2 α τ) ^ (1 / 2 : ℂ) *
                ((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ))
          = ((-((4 * Complex.I) / (Real.sqrt α : ℂ))) * (Complex.I * (Real.sqrt α : ℂ))) *
              ((Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
                (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
                  (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
                (uPlus α τ * Φ (Complex.I * (Real.sqrt α : ℂ) * uPlus α τ)) *
                W (gamma2 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ)) := by
            rw [h4]; ring
        _ = _ := by ring
  · refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hθ₁₂.le] at hθ
    rw [← one_sub_sq_cpow_half_of_im_lt_zero (bernsteinContour_im_lt_zero hα0 hα1 hρ hθ),
      ← hIₑ θ hθ]
    dsimp only [h]; ring

/-- Steepest descent segment integral $I_{\gamma_1}^{(0)}$ for $G_m$. -/
noncomputable def contourGamma1Gm (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ)
/-- Explicit formula for `contourGamma1Gm`. -/
theorem contourGamma1Gm_def (α κ ρ : ℝ) (m : ℕ) : contourGamma1Gm α κ ρ m =
    -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ) := by rfl

/-- Steepest descent segment integral $I_{\gamma_2}^{(0)}$ for $G_m$. -/
noncomputable def contourGamma2Gm (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ)
/-- Explicit formula for `contourGamma2Gm`. -/
theorem contourGamma2Gm_def (α κ ρ : ℝ) (m : ℕ) : contourGamma2Gm α κ ρ m =
    -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ) := by rfl

/-- Bernstein ellipse arc integral $I_{E_c}^{(0)}$ for $G_m$. -/
noncomputable def contourEllipseGm (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ∫ θ in theta1 α ρ..theta2 α ρ,
    (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
      ((1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ) *
        (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ))) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) * deriv (bernsteinContour ρ) θ
/-- Explicit formula for `contourEllipseGm`. -/
theorem contourEllipseGm_def (α κ ρ : ℝ) (m : ℕ) : contourEllipseGm α κ ρ m =
    ∫ θ in theta1 α ρ..theta2 α ρ,
      (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
        ((1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ) *
          (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ))) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) *
        deriv (bernsteinContour ρ) θ := by rfl

/-- Assembled contour evaluation of $G_m$. -/
noncomputable def contourEvalGm (R₀ α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ((4 * Real.pi ^ 2 * R₀ : ℝ) : ℂ)⁻¹ *
    (-contourGamma1Gm α κ ρ m + contourGamma2Gm α κ ρ m - contourEllipseGm α κ ρ m)
/-- Explicit formula for `contourEvalGm`. -/
theorem contourEvalGm_def (R₀ α κ ρ : ℝ) (m : ℕ) : contourEvalGm R₀ α κ ρ m =
    ((4 * Real.pi ^ 2 * R₀ : ℝ) : ℂ)⁻¹ *
      (-contourGamma1Gm α κ ρ m + contourGamma2Gm α κ ρ m - contourEllipseGm α κ ρ m) := by rfl

/-- Steepest descent segment integral $I_{\gamma_1}^{(a)}$ for $\partial G_m / \partial a$. -/
noncomputable def contourGamma1Da (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) / ((Real.sqrt α : ℂ) * uMinus α τ) + 1 / ((α : ℂ) * uMinus α τ ^ 2)) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ)
/-- Explicit formula for `contourGamma1Da`. -/
theorem contourGamma1Da_def (α κ ρ : ℝ) (m : ℕ) : contourGamma1Da α κ ρ m =
    -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) / ((Real.sqrt α : ℂ) * uMinus α τ) + 1 / ((α : ℂ) * uMinus α τ ^ 2)) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ) := by rfl

/-- Steepest descent segment integral $I_{\gamma_2}^{(a)}$ for $\partial G_m / \partial a$. -/
noncomputable def contourGamma2Da (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) / ((Real.sqrt α : ℂ) * uPlus α τ) + 1 / ((α : ℂ) * uPlus α τ ^ 2)) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ)
/-- Explicit formula for `contourGamma2Da`. -/
theorem contourGamma2Da_def (α κ ρ : ℝ) (m : ℕ) : contourGamma2Da α κ ρ m =
    -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) / ((Real.sqrt α : ℂ) * uPlus α τ) + 1 / ((α : ℂ) * uPlus α τ ^ 2)) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ) := by rfl

/-- Bernstein ellipse arc integral $I_{E_c}^{(a)}$ for $\partial G_m / \partial a$. -/
noncomputable def contourEllipseDa (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ∫ θ in theta1 α ρ..theta2 α ρ,
    (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
      (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
      (Complex.I * (κ : ℂ) / (1 - (α : ℂ) * bernsteinContour ρ θ) -
        1 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) * deriv (bernsteinContour ρ) θ
/-- Explicit formula for `contourEllipseDa`. -/
theorem contourEllipseDa_def (α κ ρ : ℝ) (m : ℕ) : contourEllipseDa α κ ρ m =
    ∫ θ in theta1 α ρ..theta2 α ρ,
      (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
        (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
        (Complex.I * (κ : ℂ) / (1 - (α : ℂ) * bernsteinContour ρ θ) -
          1 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) *
        deriv (bernsteinContour ρ) θ := by rfl

/-- Assembled contour evaluation of $\partial G_m / \partial a$. -/
noncomputable def contourEvalDa (R₀ α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ((8 * Real.pi ^ 2 * R₀ ^ 3 : ℝ) : ℂ)⁻¹ *
    (-contourGamma1Da α κ ρ m + contourGamma2Da α κ ρ m - contourEllipseDa α κ ρ m)
/-- Explicit formula for `contourEvalDa`. -/
theorem contourEvalDa_def (R₀ α κ ρ : ℝ) (m : ℕ) : contourEvalDa R₀ α κ ρ m =
    ((8 * Real.pi ^ 2 * R₀ ^ 3 : ℝ) : ℂ)⁻¹ *
      (-contourGamma1Da α κ ρ m + contourGamma2Da α κ ρ m - contourEllipseDa α κ ρ m) := by rfl

/-- Steepest descent segment integral $I_{\gamma_1}^{(a+b)}$ for
$\partial G_m / \partial a + \partial G_m / \partial b$. -/
noncomputable def contourGamma1DaAddDb (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) / ((Real.sqrt α : ℂ) * uMinus α τ) + 1 / ((α : ℂ) * uMinus α τ ^ 2)) *
      (1 - gamma1 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ)
/-- Explicit formula for `contourGamma1DaAddDb`. -/
theorem contourGamma1DaAddDb_def (α κ ρ : ℝ) (m : ℕ) : contourGamma1DaAddDb α κ ρ m =
    -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) / ((Real.sqrt α : ℂ) * uMinus α τ) + 1 / ((α : ℂ) * uMinus α τ ^ 2)) *
        (1 - gamma1 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ) := by rfl

/-- Steepest descent segment integral $I_{\gamma_2}^{(a+b)}$ for
$\partial G_m / \partial a + \partial G_m / \partial b$. -/
noncomputable def contourGamma2DaAddDb (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) / ((Real.sqrt α : ℂ) * uPlus α τ) + 1 / ((α : ℂ) * uPlus α τ ^ 2)) *
      (1 - gamma2 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ)
/-- Explicit formula for `contourGamma2DaAddDb`. -/
theorem contourGamma2DaAddDb_def (α κ ρ : ℝ) (m : ℕ) : contourGamma2DaAddDb α κ ρ m =
    -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) / ((Real.sqrt α : ℂ) * uPlus α τ) + 1 / ((α : ℂ) * uPlus α τ ^ 2)) *
        (1 - gamma2 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ) := by rfl

/-- Bernstein ellipse arc integral $I_{E_c}^{(a+b)}$ for
$\partial G_m / \partial a + \partial G_m / \partial b$. -/
noncomputable def contourEllipseDaAddDb (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ∫ θ in theta1 α ρ..theta2 α ρ,
    (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
      (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
      (Complex.I * (κ : ℂ) / (1 - (α : ℂ) * bernsteinContour ρ θ) -
        1 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) *
      (1 - bernsteinContour ρ θ) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) * deriv (bernsteinContour ρ) θ
/-- Explicit formula for `contourEllipseDaAddDb`. -/
theorem contourEllipseDaAddDb_def (α κ ρ : ℝ) (m : ℕ) : contourEllipseDaAddDb α κ ρ m =
    ∫ θ in theta1 α ρ..theta2 α ρ,
      (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
        (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
        (Complex.I * (κ : ℂ) / (1 - (α : ℂ) * bernsteinContour ρ θ) -
          1 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) *
        (1 - bernsteinContour ρ θ) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) *
        deriv (bernsteinContour ρ) θ := by rfl

/-- Assembled contour evaluation of $\partial G_m / \partial a + \partial G_m / \partial b$. -/
noncomputable def contourEvalDaAddDb (R₀ α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ((8 * Real.pi ^ 2 * R₀ ^ 3 : ℝ) : ℂ)⁻¹ *
    (-contourGamma1DaAddDb α κ ρ m + contourGamma2DaAddDb α κ ρ m - contourEllipseDaAddDb α κ ρ m)
/-- Explicit formula for `contourEvalDaAddDb`. -/
theorem contourEvalDaAddDb_def (R₀ α κ ρ : ℝ) (m : ℕ) : contourEvalDaAddDb R₀ α κ ρ m =
    ((8 * Real.pi ^ 2 * R₀ ^ 3 : ℝ) : ℂ)⁻¹ * (-contourGamma1DaAddDb α κ ρ m +
      contourGamma2DaAddDb α κ ρ m - contourEllipseDaAddDb α κ ρ m) := by rfl

/-- Steepest descent segment integral $I_{\gamma_1}^{(aa)}$ for $\partial^2 G_m / \partial a^2$. -/
noncomputable def contourGamma1D2a (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) ^ 2 / ((α : ℂ) * uMinus α τ ^ 2) +
        (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uMinus α τ ^ 3) +
        3 / ((α : ℂ) ^ 2 * uMinus α τ ^ 4)) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ)
/-- Explicit formula for `contourGamma1D2a`. -/
theorem contourGamma1D2a_def (α κ ρ : ℝ) (m : ℕ) : contourGamma1D2a α κ ρ m =
    -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) ^ 2 / ((α : ℂ) * uMinus α τ ^ 2) +
          (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uMinus α τ ^ 3) +
          3 / ((α : ℂ) ^ 2 * uMinus α τ ^ 4)) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ) := by rfl

/-- Steepest descent segment integral $I_{\gamma_2}^{(aa)}$ for $\partial^2 G_m / \partial a^2$. -/
noncomputable def contourGamma2D2a (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) ^ 2 / ((α : ℂ) * uPlus α τ ^ 2) +
        (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uPlus α τ ^ 3) +
        3 / ((α : ℂ) ^ 2 * uPlus α τ ^ 4)) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ)
/-- Explicit formula for `contourGamma2D2a`. -/
theorem contourGamma2D2a_def (α κ ρ : ℝ) (m : ℕ) : contourGamma2D2a α κ ρ m =
    -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) ^ 2 / ((α : ℂ) * uPlus α τ ^ 2) +
          (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uPlus α τ ^ 3) +
          3 / ((α : ℂ) ^ 2 * uPlus α τ ^ 4)) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ) := by rfl

/-- Bernstein ellipse arc integral $I_{E_c}^{(aa)}$ for $\partial^2 G_m / \partial a^2$. -/
noncomputable def contourEllipseD2a (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ∫ θ in theta1 α ρ..theta2 α ρ,
    (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
      (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
      (-((κ : ℂ) ^ 2 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) -
        (3 * Complex.I * (κ : ℂ)) / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ 2 +
        3 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (5 / 2 : ℂ)) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) * deriv (bernsteinContour ρ) θ
/-- Explicit formula for `contourEllipseD2a`. -/
theorem contourEllipseD2a_def (α κ ρ : ℝ) (m : ℕ) : contourEllipseD2a α κ ρ m =
    ∫ θ in theta1 α ρ..theta2 α ρ,
      (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
        (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
        (-((κ : ℂ) ^ 2 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) -
          (3 * Complex.I * (κ : ℂ)) / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ 2 +
          3 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (5 / 2 : ℂ)) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) *
        deriv (bernsteinContour ρ) θ := by rfl

/-- Assembled contour evaluation of $\partial^2 G_m / \partial a^2$. -/
noncomputable def contourEvalD2a (R₀ α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ((16 * Real.pi ^ 2 * R₀ ^ 5 : ℝ) : ℂ)⁻¹ *
    (-contourGamma1D2a α κ ρ m + contourGamma2D2a α κ ρ m - contourEllipseD2a α κ ρ m)
/-- Explicit formula for `contourEvalD2a`. -/
theorem contourEvalD2a_def (R₀ α κ ρ : ℝ) (m : ℕ) : contourEvalD2a R₀ α κ ρ m =
    ((16 * Real.pi ^ 2 * R₀ ^ 5 : ℝ) : ℂ)⁻¹ *
      (-contourGamma1D2a α κ ρ m + contourGamma2D2a α κ ρ m - contourEllipseD2a α κ ρ m) := by rfl

/-- Steepest descent segment integral $I_{\gamma_1}^{(aa+ab)}$ for
$\partial^2 G_m / \partial a^2 + \partial^2 G_m / \partial a \partial b$. -/
noncomputable def contourGamma1D2aAddDab (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) ^ 2 / ((α : ℂ) * uMinus α τ ^ 2) +
        (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uMinus α τ ^ 3) +
        3 / ((α : ℂ) ^ 2 * uMinus α τ ^ 4)) *
      (1 - gamma1 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ)
/-- Explicit formula for `contourGamma1D2aAddDab`. -/
theorem contourGamma1D2aAddDab_def (α κ ρ : ℝ) (m : ℕ) : contourGamma1D2aAddDab α κ ρ m =
    -((4 : ℂ) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau1 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uMinus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaMinus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 + gamma1 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) ^ 2 / ((α : ℂ) * uMinus α τ ^ 2) +
          (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uMinus α τ ^ 3) +
          3 / ((α : ℂ) ^ 2 * uMinus α τ ^ 4)) *
        (1 - gamma1 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma1 α τ) := by rfl

/-- Steepest descent segment integral $I_{\gamma_2}^{(aa+ab)}$ for
$\partial^2 G_m / \partial a^2 + \partial^2 G_m / \partial a \partial b$. -/
noncomputable def contourGamma2D2aAddDab (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
    (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
      (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
        (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
      ((κ : ℂ) ^ 2 / ((α : ℂ) * uPlus α τ ^ 2) +
        (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uPlus α τ ^ 3) +
        3 / ((α : ℂ) ^ 2 * uPlus α τ ^ 4)) *
      (1 - gamma2 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ)
/-- Explicit formula for `contourGamma2D2aAddDab`. -/
theorem contourGamma2D2aAddDab_def (α κ ρ : ℝ) (m : ℕ) : contourGamma2D2aAddDab α κ ρ m =
    -((4 * Complex.I) / (Real.sqrt α : ℂ)) * ∫ τ in (0 : ℝ)..tau2 α ρ,
      (Complex.exp (-(κ : ℂ) * (Real.sqrt α : ℂ) * uPlus α τ) /
        (((τ : ℂ) ^ 2 - 2 * Complex.I * (betaPlus α : ℂ)) ^ (1 / 2 : ℂ) *
          (1 - gamma2 α τ) ^ (1 / 2 : ℂ))) *
        ((κ : ℂ) ^ 2 / ((α : ℂ) * uPlus α τ ^ 2) +
          (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * uPlus α τ ^ 3) +
          3 / ((α : ℂ) ^ 2 * uPlus α τ ^ 4)) *
        (1 - gamma2 α τ) * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (gamma2 α τ) := by rfl

/-- Bernstein ellipse arc integral $I_{E_c}^{(aa+ab)}$ for
$\partial^2 G_m / \partial a^2 + \partial^2 G_m / \partial a \partial b$. -/
noncomputable def contourEllipseD2aAddDab (α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ∫ θ in theta1 α ρ..theta2 α ρ,
    (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
      (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
      (-((κ : ℂ) ^ 2 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) -
        (3 * Complex.I * (κ : ℂ)) / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ 2 +
        3 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (5 / 2 : ℂ)) *
      (1 - bernsteinContour ρ θ) *
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) * deriv (bernsteinContour ρ) θ
/-- Explicit formula for `contourEllipseD2aAddDab`. -/
theorem contourEllipseD2aAddDab_def (α κ ρ : ℝ) (m : ℕ) : contourEllipseD2aAddDab α κ ρ m =
    ∫ θ in theta1 α ρ..theta2 α ρ,
      (Complex.exp (Complex.I * (κ : ℂ) * (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (1 / 2 : ℂ)) /
        (1 - bernsteinContour ρ θ ^ 2) ^ (1 / 2 : ℂ)) *
        (-((κ : ℂ) ^ 2 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (3 / 2 : ℂ)) -
          (3 * Complex.I * (κ : ℂ)) / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ 2 +
          3 / (1 - (α : ℂ) * bernsteinContour ρ θ) ^ (5 / 2 : ℂ)) *
        (1 - bernsteinContour ρ θ) *
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (bernsteinContour ρ θ) *
        deriv (bernsteinContour ρ) θ := by rfl

/-- Assembled contour evaluation of
$\partial^2 G_m / \partial a^2 + \partial^2 G_m / \partial a \partial b$. -/
noncomputable def contourEvalD2aAddDab (R₀ α κ ρ : ℝ) (m : ℕ) : ℂ :=
  ((16 * Real.pi ^ 2 * R₀ ^ 5 : ℝ) : ℂ)⁻¹ * (-contourGamma1D2aAddDab α κ ρ m +
    contourGamma2D2aAddDab α κ ρ m - contourEllipseD2aAddDab α κ ρ m)
/-- Explicit formula for `contourEvalD2aAddDab`. -/
theorem contourEvalD2aAddDab_def (R₀ α κ ρ : ℝ) (m : ℕ) : contourEvalD2aAddDab R₀ α κ ρ m =
    ((16 * Real.pi ^ 2 * R₀ ^ 5 : ℝ) : ℂ)⁻¹ * (-contourGamma1D2aAddDab α κ ρ m +
      contourGamma2D2aAddDab α κ ρ m - contourEllipseD2aAddDab α κ ρ m) := by rfl

private noncomputable def waveProfile1 (κ : ℝ) (s : ℂ) : ℂ :=
  Complex.I * (κ : ℂ) / s ^ 2 - 1 / s ^ 3
private noncomputable def waveProfile2 (κ : ℝ) (s : ℂ) : ℂ :=
  -((κ : ℂ) ^ 2 / s ^ 3) - (3 * Complex.I * (κ : ℂ)) / s ^ 4 + 3 / s ^ 5

private lemma differentiableOn_waveProfile1 (κ : ℝ) :
    DifferentiableOn ℂ (waveProfile1 κ) {w : ℂ | w ≠ 0} := fun w hw ↦ by
  have hid : DifferentiableAt ℂ (fun z : ℂ ↦ z) w := differentiableAt_id
  exact (((differentiableAt_const _).div (hid.pow 2) (pow_ne_zero 2 hw)).sub
    ((differentiableAt_const _).div (hid.pow 3) (pow_ne_zero 3 hw))).differentiableWithinAt

private lemma differentiableOn_waveProfile2 (κ : ℝ) :
    DifferentiableOn ℂ (waveProfile2 κ) {w : ℂ | w ≠ 0} := fun w hw ↦ by
  have hid : DifferentiableAt ℂ (fun z : ℂ ↦ z) w := differentiableAt_id
  exact ((((differentiableAt_const _).div (hid.pow 3) (pow_ne_zero 3 hw)).neg.sub
    ((differentiableAt_const _).div (hid.pow 4) (pow_ne_zero 4 hw))).add
    ((differentiableAt_const _).div (hid.pow 5) (pow_ne_zero 5 hw))).differentiableWithinAt

private lemma mul_waveProfile1_contour {α : ℝ} (hα0 : 0 < α) (κ : ℝ) {u : ℂ} (hu : u ≠ 0) :
    (Complex.I * (Real.sqrt α : ℂ) * u) * waveProfile1 κ (Complex.I * (Real.sqrt α : ℂ) * u) =
      (κ : ℂ) / ((Real.sqrt α : ℂ) * u) + 1 / ((α : ℂ) * u ^ 2) := by
  have hsα : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα0).ne'
  have hsq : (α : ℂ) = (Real.sqrt α : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hα0.le).symm
  dsimp only [waveProfile1]; rw [hsq]; field_simp [hsα, hu, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

private lemma mul_waveProfile2_contour {α : ℝ} (hα0 : 0 < α) (κ : ℝ) {u : ℂ} (hu : u ≠ 0) :
    (Complex.I * (Real.sqrt α : ℂ) * u) * waveProfile2 κ (Complex.I * (Real.sqrt α : ℂ) * u) =
      (κ : ℂ) ^ 2 / ((α : ℂ) * u ^ 2) +
        (3 * (κ : ℂ)) / ((α : ℂ) ^ (3 / 2 : ℂ) * u ^ 3) + 3 / ((α : ℂ) ^ 2 * u ^ 4) := by
  have hsα : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα0).ne'
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hsq : (α : ℂ) = (Real.sqrt α : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hα0.le).symm
  have h32 : (α : ℂ) ^ (3 / 2 : ℂ) = (Real.sqrt α : ℂ) ^ 3 := by
    rw [← ofReal_cpow_half_eq_sqrt hα0.le, cpow_half_pow hα_ne 3]; norm_num
  have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  dsimp only [waveProfile2]; rw [h32, hsq]; field_simp [hsα, hu, Complex.I_ne_zero]
  rw [hI4, Complex.I_sq]; ring

private lemma waveProfile1_cpow_half (κ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    waveProfile1 κ (w ^ (1 / 2 : ℂ)) = Complex.I * (κ : ℂ) / w - 1 / w ^ (3 / 2 : ℂ) := by
  dsimp only [waveProfile1]
  rw [cpow_half_pow hw 2, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one,
    cpow_half_pow hw 3, show ((3 : ℕ) : ℂ) / 2 = (3 / 2 : ℂ) by norm_num]

private lemma waveProfile2_cpow_half (κ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    waveProfile2 κ (w ^ (1 / 2 : ℂ)) = -((κ : ℂ) ^ 2 / w ^ (3 / 2 : ℂ)) -
      (3 * Complex.I * (κ : ℂ)) / w ^ 2 + 3 / w ^ (5 / 2 : ℂ) := by
  dsimp only [waveProfile2]
  have h2 : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    rw [cpow_half_pow hw 2, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  rw [cpow_half_pow hw 3, show ((3 : ℕ) : ℂ) / 2 = (3 / 2 : ℂ) by norm_num,
    show (w ^ (1 / 2 : ℂ)) ^ 4 = ((w ^ (1 / 2 : ℂ)) ^ 2) ^ 2 by ring, h2,
    cpow_half_pow hw 5, show ((5 : ℕ) : ℂ) / 2 = (5 / 2 : ℂ) by norm_num]

/-- Exact contour decomposition of `modalGreenDimless`. -/
theorem modalGreenDimless_eq_contourDecomp {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 1 < ρ) (κ : ℝ) (m : ℕ) :
    modalGreenDimless α κ m = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
      (-contourGamma1Gm α κ ρ m + contourGamma2Gm α κ ρ m - contourEllipseGm α κ ρ m) := by
  have hsα : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα0).ne'
  rw [modalGreenDimless_eq_chebIntegral, contourGamma1Gm_def, contourGamma2Gm_def,
    contourEllipseGm_def]
  congr 1
  refine (intervalIntegral.integral_congr fun x _ ↦ by simp only [div_eq_mul_inv]; ring).trans
    (chebProfile_eq_contour hα0 hα1 hρ κ m (Φ := fun s ↦ s⁻¹) (W := fun _ ↦ 1)
      differentiableOn_inv (differentiable_const 1)
      (fun τ ↦ by rw [mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsα)
        (uMinus_ne_zero hα0 hα1 τ)), mul_one, mul_one])
      (fun τ ↦ by rw [mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsα)
        (uPlus_ne_zero hα0 τ)), mul_one, mul_one])
      (fun _ _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring))

/-- Exact contour decomposition of `modalGreenAB` in $(R_0, \alpha)$ coordinates. -/
theorem modalGreenAB_eq_contourEvalGm (k : ℝ) (m : ℕ) {R₀ α ρ : ℝ}
    (hR : 0 < R₀) (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    modalGreenAB k m (R₀ ^ 2) (α * R₀ ^ 2) = contourEvalGm R₀ α (k * R₀) ρ m := by
  have hα_abs : |α| < 1 := by rwa [abs_of_pos hα0]
  have hRne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hdim : modalGreenAB k m (R₀ ^ 2) (α * R₀ ^ 2) =
      (R₀ : ℂ)⁻¹ * modalGreenDimless α (k * R₀) m := by
    rw [modalGreenAB_def, modalGreenDimless_def,
      mul_left_comm (R₀ : ℂ)⁻¹ ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hs := chebWaveFactor_pos hα_abs (Real.cos_mem_Icc θ)
    rw [show R₀ ^ 2 - α * R₀ ^ 2 * Real.cos θ = R₀ ^ 2 * (1 - α * Real.cos θ) by ring,
      Real.sqrt_mul (sq_nonneg R₀), Real.sqrt_sq hR.le]; push_cast
    have hsne : (Real.sqrt (1 - α * Real.cos θ) : ℂ) ≠ 0 := by
      rw [← chebWaveFactor_def]; exact Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp [hRne, hsne]
  rw [hdim, modalGreenDimless_eq_contourDecomp hα0 hα1 hρ, contourEvalGm_def, ← mul_assoc]
  congr 1; push_cast; field_simp [hRne]

/-- Exact contour decomposition of $G_{k,m}(r, z, r', z')$ for off-axis separated cylindrical
points $r, r' > 0$, $(r, z) \neq (r', z')$, and $\rho > 1$. -/
theorem modalGreen_eq_contourEvalGm (k : ℝ) (m : ℤ) {r z r' z' ρ : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hρ : 1 < ρ) :
    modalGreen k m r z r' z' = contourEvalGm (refRadius r z r' z') (singularityParam r z r' z')
      (dimlessKappa k r z r' z') ρ m.natAbs := by
  have hR : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  rw [modalGreen_eq_refRadius_mul_dimless k m hr.le hr'.le hsep,
    modalGreenDimless_eq_contourDecomp (singularityParam_pos hr hr' z z')
      (singularityParam_lt_one hsep) hρ, contourEvalGm_def, ← mul_assoc]
  congr 1; push_cast; field_simp

/-- Exact contour decomposition of $\partial G_m / \partial a$. -/
theorem modalGreenABDa_eq_contourEvalDa (k : ℝ) (m : ℕ) {R₀ α ρ : ℝ}
    (hR : 0 < R₀) (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    modalGreenABDa k m (R₀ ^ 2) (α * R₀ ^ 2) = contourEvalDa R₀ α (k * R₀) ρ m := by
  rw [modalGreenABDa_eq_chebIntegral k m hR (by rwa [abs_of_pos hα0]), contourEvalDa_def,
    contourGamma1Da_def, contourGamma2Da_def, contourEllipseDa_def]; congr 1
  refine (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [waveProfile1]; push_cast; ring
    ).trans (chebProfile_eq_contour hα0 hα1 hρ (k * R₀) m (Φ := waveProfile1 (k * R₀))
      (W := fun _ ↦ 1) (differentiableOn_waveProfile1 _) (differentiable_const 1)
      (fun τ ↦ by rw [mul_waveProfile1_contour hα0 (k * R₀) (uMinus_ne_zero hα0 hα1 τ), mul_one])
      (fun τ ↦ by rw [mul_waveProfile1_contour hα0 (k * R₀) (uPlus_ne_zero hα0 τ), mul_one])
      (fun θ hθ ↦ by rw [waveProfile1_cpow_half (k * R₀) (Complex.slitPlane_ne_zero
        (one_sub_mul_mem_slitPlane_of_im_lt_zero hα0.le
          (bernsteinContour_im_lt_zero hα0 hα1 hρ hθ))), mul_one]))

/-- Exact contour decomposition of $\partial G_m / \partial a + \partial G_m / \partial b$. -/
theorem modalGreenABDaAddDb_eq_contourEvalDaAddDb (k : ℝ) (m : ℕ) {R₀ α ρ : ℝ}
    (hR : 0 < R₀) (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    modalGreenABDaAddDb k m (R₀ ^ 2) (α * R₀ ^ 2) = contourEvalDaAddDb R₀ α (k * R₀) ρ m := by
  rw [modalGreenABDaAddDb_eq_chebIntegral k m hR (by rwa [abs_of_pos hα0]), contourEvalDaAddDb_def,
    contourGamma1DaAddDb_def, contourGamma2DaAddDb_def, contourEllipseDaAddDb_def]; congr 1
  refine (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [waveProfile1]; push_cast; rfl
    ).trans (chebProfile_eq_contour hα0 hα1 hρ (k * R₀) m (Φ := waveProfile1 (k * R₀))
      (W := fun z ↦ 1 - z) (differentiableOn_waveProfile1 _)
      ((differentiable_const 1).sub differentiable_id)
      (fun τ ↦ by rw [mul_waveProfile1_contour hα0 (k * R₀) (uMinus_ne_zero hα0 hα1 τ)])
      (fun τ ↦ by rw [mul_waveProfile1_contour hα0 (k * R₀) (uPlus_ne_zero hα0 τ)])
      (fun θ hθ ↦ by rw [waveProfile1_cpow_half (k * R₀) (Complex.slitPlane_ne_zero
        (one_sub_mul_mem_slitPlane_of_im_lt_zero hα0.le
          (bernsteinContour_im_lt_zero hα0 hα1 hρ hθ)))]))

/-- Exact contour decomposition of $\partial^2 G_m / \partial a^2$. -/
theorem modalGreenABD2a_eq_contourEvalD2a (k : ℝ) (m : ℕ) {R₀ α ρ : ℝ}
    (hR : 0 < R₀) (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    modalGreenABD2a k m (R₀ ^ 2) (α * R₀ ^ 2) = contourEvalD2a R₀ α (k * R₀) ρ m := by
  rw [modalGreenABD2a_eq_chebIntegral k m hR (by rwa [abs_of_pos hα0]), contourEvalD2a_def,
    contourGamma1D2a_def, contourGamma2D2a_def, contourEllipseD2a_def]; congr 1
  refine (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [waveProfile2]; push_cast; ring
    ).trans (chebProfile_eq_contour hα0 hα1 hρ (k * R₀) m (Φ := waveProfile2 (k * R₀))
      (W := fun _ ↦ 1) (differentiableOn_waveProfile2 _) (differentiable_const 1)
      (fun τ ↦ by rw [mul_waveProfile2_contour hα0 (k * R₀) (uMinus_ne_zero hα0 hα1 τ), mul_one])
      (fun τ ↦ by rw [mul_waveProfile2_contour hα0 (k * R₀) (uPlus_ne_zero hα0 τ), mul_one])
      (fun θ hθ ↦ by rw [waveProfile2_cpow_half (k * R₀) (Complex.slitPlane_ne_zero
        (one_sub_mul_mem_slitPlane_of_im_lt_zero hα0.le
          (bernsteinContour_im_lt_zero hα0 hα1 hρ hθ))), mul_one]))

/-- Exact contour decomposition of
$\partial^2 G_m / \partial a^2 + \partial^2 G_m / \partial a \partial b$. -/
theorem modalGreenABD2aAddDab_eq_contourEvalD2aAddDab (k : ℝ) (m : ℕ) {R₀ α ρ : ℝ}
    (hR : 0 < R₀) (hα0 : 0 < α) (hα1 : α < 1) (hρ : 1 < ρ) :
    modalGreenABD2aAddDab k m (R₀ ^ 2) (α * R₀ ^ 2) = contourEvalD2aAddDab R₀ α (k * R₀) ρ m := by
  rw [modalGreenABD2aAddDab_eq_chebIntegral k m hR (by rwa [abs_of_pos hα0]),
    contourEvalD2aAddDab_def, contourGamma1D2aAddDab_def, contourGamma2D2aAddDab_def,
    contourEllipseD2aAddDab_def]; congr 1
  refine (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [waveProfile2]; push_cast; rfl
    ).trans (chebProfile_eq_contour hα0 hα1 hρ (k * R₀) m (Φ := waveProfile2 (k * R₀))
      (W := fun z ↦ 1 - z) (differentiableOn_waveProfile2 _)
      ((differentiable_const 1).sub differentiable_id)
      (fun τ ↦ by rw [mul_waveProfile2_contour hα0 (k * R₀) (uMinus_ne_zero hα0 hα1 τ)])
      (fun τ ↦ by rw [mul_waveProfile2_contour hα0 (k * R₀) (uPlus_ne_zero hα0 τ)])
      (fun θ hθ ↦ by rw [waveProfile2_cpow_half (k * R₀) (Complex.slitPlane_ne_zero
        (one_sub_mul_mem_slitPlane_of_im_lt_zero hα0.le
          (bernsteinContour_im_lt_zero hα0 hα1 hρ hθ)))]))

private lemma cyl_ab_eval (G : ℝ → ℝ → ℂ) (E : ℝ → ℝ → ℝ → ℝ → ℕ → ℂ)
    (k : ℝ) (m : ℕ) {r z r' z' ρ : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsep : (r, z) ≠ (r', z'))
    (hGE : ∀ {R₀ α : ℝ}, 0 < R₀ → 0 < α → α < 1 →
      G (R₀ ^ 2) (α * R₀ ^ 2) = E R₀ α (k * R₀) ρ m) :
    G (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') =
      E (refRadius r z r' z') (singularityParam r z r' z') (dimlessKappa k r z r' z') ρ m := by
  have hR : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  rw [← refRadius_sq, show 2 * r * r' = singularityParam r z r' z' * refRadius r z r' z' ^ 2 by
    rw [singularityParam_def, div_mul_cancel₀ _ (sq_pos_of_pos hR).ne'], dimlessKappa_def]
  exact hGE hR (singularityParam_pos hr hr' z z') (singularityParam_lt_one hsep)

/-- Exact contour decomposition of $\partial G_m / \partial a$ in cylindrical coordinates. -/
theorem modalGreenABDa_cyl_eq_contourEvalDa (k : ℝ) (m : ℕ) {r z r' z' ρ : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hρ : 1 < ρ) :
    modalGreenABDa k m (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') =
      contourEvalDa (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') ρ m :=
  cyl_ab_eval (modalGreenABDa k m) contourEvalDa k m hr hr' hsep
    fun hR hα0 hα1 ↦ modalGreenABDa_eq_contourEvalDa k m hR hα0 hα1 hρ

/-- Exact contour decomposition of $\partial G_m / \partial a + \partial G_m / \partial b$ in
cylindrical coordinates. -/
theorem modalGreenABDaAddDb_cyl_eq_contourEvalDaAddDb (k : ℝ) (m : ℕ) {r z r' z' ρ : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hρ : 1 < ρ) :
    modalGreenABDaAddDb k m (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') =
      contourEvalDaAddDb (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') ρ m :=
  cyl_ab_eval (modalGreenABDaAddDb k m) contourEvalDaAddDb k m hr hr' hsep
    fun hR hα0 hα1 ↦ modalGreenABDaAddDb_eq_contourEvalDaAddDb k m hR hα0 hα1 hρ

/-- Exact contour decomposition of $\partial^2 G_m / \partial a^2$ in cylindrical coordinates. -/
theorem modalGreenABD2a_cyl_eq_contourEvalD2a (k : ℝ) (m : ℕ) {r z r' z' ρ : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hρ : 1 < ρ) :
    modalGreenABD2a k m (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') =
      contourEvalD2a (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') ρ m :=
  cyl_ab_eval (modalGreenABD2a k m) contourEvalD2a k m hr hr' hsep
    fun hR hα0 hα1 ↦ modalGreenABD2a_eq_contourEvalD2a k m hR hα0 hα1 hρ

/-- Exact contour decomposition of
$\partial^2 G_m / \partial a^2 + \partial^2 G_m / \partial a \partial b$ in cylindrical
coordinates. -/
theorem modalGreenABD2aAddDab_cyl_eq_contourEvalD2aAddDab (k : ℝ) (m : ℕ) {r z r' z' ρ : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsep : (r, z) ≠ (r', z')) (hρ : 1 < ρ) :
    modalGreenABD2aAddDab k m (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') =
      contourEvalD2aAddDab (refRadius r z r' z') (singularityParam r z r' z')
        (dimlessKappa k r z r' z') ρ m :=
  cyl_ab_eval (modalGreenABD2aAddDab k m) contourEvalD2aAddDab k m hr hr' hsep
    fun hR hα0 hα1 ↦ modalGreenABD2aAddDab_eq_contourEvalD2aAddDab k m hR hα0 hα1 hρ

/-! ### Part 3: Generalized Gaussian Quadrature singular basis reduction -/

/-- Singular basis integrand $\frac{p(\tau)}{(\tau^2 - i\beta)^j \sqrt{\tau^2 - 2 i\beta}}$ for
Generalized Gaussian Quadrature along $\gamma_1$. -/
noncomputable def ggqSingularBasis (β : ℝ) (j : ℕ) (p : Polynomial ℂ) (τ : ℝ) : ℂ :=
  p.eval (τ : ℂ) /
    (((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) ^ j *
      ((τ : ℂ) ^ 2 - 2 * Complex.I * (β : ℂ)) ^ (1 / 2 : ℂ))
/-- Explicit formula for `ggqSingularBasis`. -/
theorem ggqSingularBasis_def (β : ℝ) (j : ℕ) (p : Polynomial ℂ) (τ : ℝ) :
    ggqSingularBasis β j p τ = p.eval (τ : ℂ) /
      (((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) ^ j *
        ((τ : ℂ) ^ 2 - 2 * Complex.I * (β : ℂ)) ^ (1 / 2 : ℂ)) := by rfl

/-- Lifted polynomial $p(\tau) (\tau^2 - i\beta)^{4 - j}$ reducing family $j \le 4$ to $j = 4$. -/
noncomputable def ggqLiftedPoly (β : ℝ) (j : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p * (Polynomial.X ^ 2 - Polynomial.C (Complex.I * (β : ℂ))) ^ (4 - j)
/-- Explicit formula for `ggqLiftedPoly`. -/
theorem ggqLiftedPoly_def (β : ℝ) (j : ℕ) (p : Polynomial ℂ) : ggqLiftedPoly β j p =
    p * (Polynomial.X ^ 2 - Polynomial.C (Complex.I * (β : ℂ))) ^ (4 - j) := by rfl

/-- Identity `ggqLiftedPoly β 4 p = p` at the top singular index $j = 4$. -/
@[simp, grind =] theorem ggqLiftedPoly_four (β : ℝ) (p : Polynomial ℂ) :
    ggqLiftedPoly β 4 p = p := by simp [ggqLiftedPoly_def]

/-- Pointwise evaluation of `ggqLiftedPoly`. -/
@[simp, grind =] theorem eval_ggqLiftedPoly (β : ℝ) (j : ℕ) (p : Polynomial ℂ) (z : ℂ) :
    (ggqLiftedPoly β j p).eval z = p.eval z * (z ^ 2 - Complex.I * (β : ℂ)) ^ (4 - j) := by
  simp [ggqLiftedPoly_def]

/-- Nonvanishing of the `ggqSingularBasis` denominator for $\beta > 0$ and $\tau \in \mathbb{R}$. -/
theorem ggqSingularBasis_denom_ne_zero {β : ℝ} (hβ : 0 < β) (j : ℕ) (τ : ℝ) :
    ((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) ^ j *
      ((τ : ℂ) ^ 2 - 2 * Complex.I * (β : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hu : (τ : ℂ) ^ 2 - Complex.I * (β : ℂ) ≠ 0 := fun h0 ↦
    hβ.ne' (by simpa [← Complex.ofReal_pow] using congr_arg Complex.im h0)
  have hv : (τ : ℂ) ^ 2 - 2 * Complex.I * (β : ℂ) ≠ 0 := fun h0 ↦
    (mul_pos two_pos hβ).ne' (by simpa [← Complex.ofReal_pow] using congr_arg Complex.im h0)
  exact mul_ne_zero (pow_ne_zero j hu) (Complex.cpow_ne_zero_iff.mpr (Or.inl hv))

/-- Polynomial-span reduction: for $\beta > 0$ and $j \le 4$, the $j$-th singular basis family
equals the $j = 4$ family evaluated at `ggqLiftedPoly β j p`. -/
theorem ggqSingularBasis_eq_family_four {β : ℝ} (hβ : 0 < β) {j : ℕ} (hj : j ≤ 4)
    (p : Polynomial ℂ) (τ : ℝ) :
    ggqSingularBasis β j p τ = ggqSingularBasis β 4 (ggqLiftedPoly β j p) τ := by
  rw [ggqSingularBasis_def, ggqSingularBasis_def, eval_ggqLiftedPoly]
  have hu : (τ : ℂ) ^ 2 - Complex.I * (β : ℂ) ≠ 0 := fun h0 ↦
    hβ.ne' (by simpa [← Complex.ofReal_pow] using congr_arg Complex.im h0)
  have hpow : ((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) ^ 4 =
      ((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) ^ (4 - j) *
        ((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hpow, mul_comm (p.eval (τ : ℂ)),
    mul_assoc (((τ : ℂ) ^ 2 - Complex.I * (β : ℂ)) ^ (4 - j))]
  exact (mul_div_mul_left _ _ (pow_ne_zero (4 - j) hu)).symm

/-- Degree bound $\deg(p(\tau)(\tau^2 - i\beta)^{4 - j}) \le N + 2(4 - j)$ when $\deg p \le N$. -/
theorem natDegree_ggqLiftedPoly_le (β : ℝ) (j : ℕ) {p : Polynomial ℂ} {N : ℕ}
    (hp : p.natDegree ≤ N) :
    (ggqLiftedPoly β j p).natDegree ≤ N + 2 * (4 - j) := by
  rw [ggqLiftedPoly_def, mul_comm 2 (4 - j)]
  exact Polynomial.natDegree_mul_le_of_le hp
    (Polynomial.natDegree_pow_le_of_le (4 - j) (Polynomial.natDegree_X_pow_sub_C _).le)

/-- Degree bound $\le 71$ for lifted polynomials when $\deg p \le 63$. -/
theorem natDegree_ggqLiftedPoly_le_seventy_one (β : ℝ) (j : ℕ) {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 63) :
    (ggqLiftedPoly β j p).natDegree ≤ 71 :=
  (natDegree_ggqLiftedPoly_le β j hp).trans (by omega)

/-- Quadrature exactness transfer: any finite quadrature rule `(nodes, weights)` on `[0, 1]` that
integrates `ggqSingularBasis β 4 q` exactly for all `q` with `q.natDegree ≤ N + 8` integrates
`ggqSingularBasis β j p` exactly for all `j ≤ 4` and all `p` with `p.natDegree ≤ N`. -/
theorem ggq_quadrature_exact_of_family_four {β : ℝ} (hβ : 0 < β) {Q N : ℕ}
    (nodes : Fin Q → ℝ) (weights : Fin Q → ℂ)
    (hexact4 : ∀ q : Polynomial ℂ, q.natDegree ≤ N + 8 →
      (∫ τ in (0 : ℝ)..1, ggqSingularBasis β 4 q τ) =
        ∑ i : Fin Q, weights i * ggqSingularBasis β 4 q (nodes i))
    {j : ℕ} (hj : j ≤ 4) {p : Polynomial ℂ} (hp : p.natDegree ≤ N) :
    (∫ τ in (0 : ℝ)..1, ggqSingularBasis β j p τ) =
      ∑ i : Fin Q, weights i * ggqSingularBasis β j p (nodes i) := by
  simp_rw [ggqSingularBasis_eq_family_four hβ hj p]
  exact hexact4 (ggqLiftedPoly β j p) ((natDegree_ggqLiftedPoly_le β j hp).trans (by omega))

end Papers.arxiv_2605_09952
