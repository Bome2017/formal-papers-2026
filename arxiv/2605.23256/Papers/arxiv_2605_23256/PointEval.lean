module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.FockBasis

import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Point Evaluation Estimates on Balls for Entire and Harmonic Functions

Local and global $L_\alpha^p$ point-evaluation estimates from Subsection 2.2 of
`Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`, L132–165):

* **Weight and $L_\alpha^p$ helpers**: `norm_mul_gaussianWeight_rpow`,
  `continuousOn_weighted_rpow_of_continuousOn`, `integrableOn_weighted_rpow_ball_of_continuousOn`,
  `integrable_weighted_rpow_of_memLp`, `integral_weighted_rpow_eq_mul_eLpNorm_rpow`,
  `setIntegral_weighted_rpow_le_eLpNorm_rpow`, `setLIntegral_weighted_rpow_le_eLpNorm_rpow`, and
  `ofReal_setIntegral_ball_weighted_rpow_eq_setLIntegral`.
* **Entire point evaluation (`\label{lm:point-evaluation-on-arbitrary-balls}`, L134–143)**:
  `pointEvalEntireConst`, `pointEval_entire_ball_le`, `exists_pointEval_entire_ball`,
  `pointEvalEntireGlobalConst`, `pointEval_entire_global_rpow_le`, `pointEval_entire_global_le`,
  `exists_pointEval_entire_global`, and `enorm_mul_gaussianWeight_rpow_le_eLpNorm_entire`.
* **Harmonic point evaluation
  (`\label{lm:local-point-evaluation-estimate-for-harmonic-functions}`, L144–165)**:
  `pointEvalHarmonicBaseConst`, `pointEvalHarmonicConst`,
  `pointEval_harmonic_ball_le_of_closedBall`, `pointEval_harmonic_ball_le`,
  `exists_pointEval_harmonic_ball`, `pointEval_harmonic_global_rpow_le`,
  `pointEval_harmonic_global_le`, `pointEval_harmonic_global_le_on_closedBall`, and
  `pointEval_harmonic_global_le_on_compact`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2605_23256

/-! ### 1. Gaussian Weight-Power and $L_\alpha^p$ Integrability Helpers -/

section WeightHelpers

/-- Power decomposition of `(|f(z)| * exp (-‖z‖^2 / (2 * α))) ^ p`. -/
theorem norm_mul_gaussianWeight_rpow (α p : ℝ) {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p =
      ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) := by
  rw [Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
  congr 2; ring

/-- Continuity of `z ↦ ‖f z‖ ^ p * exp (-p * ‖z‖ ^ 2 / (2 * α))` where `f` is continuous
(`0 < p`). -/
theorem continuousOn_weighted_rpow_of_continuousOn (α : ℝ) {p : ℝ} (hp : 0 < p) {n : ℕ}
    {s : Set (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) s :=
  (hf.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul (by fun_prop : Continuous fun z :
    EuclideanSpace ℂ (Fin n) ↦ Real.exp (-p * ‖z‖ ^ 2 / (2 * α))).continuousOn

/-- Local integrability on `ball a r` of `‖f z‖ ^ p * exp (-p * ‖z‖ ^ 2 / (2 * α))` for
`0 < p` and `ContinuousOn f (closedBall a r)`. -/
theorem integrableOn_weighted_rpow_ball_of_continuousOn (α : ℝ) {p : ℝ} (hp : 0 < p) {n : ℕ}
    (a : EuclideanSpace ℂ (Fin n)) (r : ℝ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContinuousOn f (closedBall a r)) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) (ball a r) :=
  ((continuousOn_weighted_rpow_of_continuousOn α hp hf).integrableOn_compact
    (isCompact_closedBall a r)).mono_set ball_subset_closedBall

/-- Global Lebesgue integrability of `‖f z‖ ^ p * exp (-p * ‖z‖ ^ 2 / (2 * α))` for
`f ∈ L^p(gaussianMeasure α p n)` (`0 < α`, `0 < p`). -/
theorem integrable_weighted_rpow_of_memLp {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    Integrable (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) volume := by
  have hint := ((memLp_gaussianMeasure_iff_weighted hα hp).mp hm).integrable_norm_rpow
    (by simpa using hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  exact hint.congr (ae_of_all _ fun z ↦ by
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      norm_mul_gaussianWeight_rpow])

/-- Exact Lebesgue integral of `‖f z‖ ^ p * exp (-p * ‖z‖ ^ 2 / (2 * α))` via
`eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)`. -/
theorem integral_weighted_rpow_eq_mul_eLpNorm_rpow {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    (∫ z, ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) =
      (2 * Real.pi * α / p) ^ n *
        (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ^ p := by
  have hmul := congrArg (fun t ↦ (2 * Real.pi * α / p) ^ n * t)
    (eLpNorm_toReal_rpow_gaussianMeasure hα hp hm)
  rw [← mul_assoc, ← mul_pow, show (2 * Real.pi * α / p) * (p / (2 * Real.pi * α)) = 1 by
    field_simp [hα.ne', hp.ne', Real.pi_pos.ne'], one_pow, one_mul] at hmul
  exact hmul.symm

/-- Domination of the weighted Lebesgue integral over `s` by
`(2 * π * α / p) ^ n * (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ^ p`. -/
theorem setIntegral_weighted_rpow_le_eLpNorm_rpow {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    (s : Set (EuclideanSpace ℂ (Fin n))) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    (∫ z in s, ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) ≤
      (2 * Real.pi * α / p) ^ n *
        (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ^ p :=
  (setIntegral_le_integral (integrable_weighted_rpow_of_memLp hα hp hm)
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)))
    |>.trans_eq (integral_weighted_rpow_eq_mul_eLpNorm_rpow hα hp hm)

/-- `ENNReal` set-lintegral domination of `‖f z‖ ^ p * exp (-p * ‖z‖ ^ 2 / (2 * α))` over `s` by
`eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p`. -/
theorem setLIntegral_weighted_rpow_le_eLpNorm_rpow {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    (s : Set (EuclideanSpace ℂ (Fin n))) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f (gaussianMeasure α p n)) :
    (∫⁻ z in s, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)))) ≤
      ENNReal.ofReal ((2 * Real.pi * α / p) ^ n) *
        eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by
  have hmul := congrArg (fun t ↦ ENNReal.ofReal ((2 * Real.pi * α / p) ^ n) * t)
    (eLpNorm_rpow_gaussianMeasure_eq_lintegral hα hp hf)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    show (2 * Real.pi * α / p) * (p / (2 * Real.pi * α)) = 1 by
      field_simp [hα.ne', hp.ne', Real.pi_pos.ne'],
    one_pow, ENNReal.ofReal_one, one_mul] at hmul
  exact (setLIntegral_le_lintegral _ _).trans_eq hmul.symm

/-- Bridge between the `ℝ`-valued weighted integral over `ball a r` and its `ENNReal`
`setLIntegral` when `ContinuousOn f (closedBall a r)`. -/
theorem ofReal_setIntegral_ball_weighted_rpow_eq_setLIntegral (α : ℝ) {p : ℝ} (hp : 0 < p)
    {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (r : ℝ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContinuousOn f (closedBall a r)) :
    ENNReal.ofReal (∫ z in ball a r, ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) =
      ∫⁻ z in ball a r, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) :=
  ofReal_integral_eq_lintegral_ofReal
    (integrableOn_weighted_rpow_ball_of_continuousOn α hp a r hf)
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))

private lemma le_rpow_inv_mul_of_rpow_le {x y C p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 ≤ C)
    (hp : 0 < p) (h : x ^ p ≤ C * y ^ p) : x ≤ C ^ (1 / p) * y := by
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h (one_div_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow hC (Real.rpow_nonneg hy _), ← Real.rpow_mul hy,
    mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow

end WeightHelpers

/-! ### 2. Arbitrary-Ball and Global Point Evaluation for Entire Functions -/

section EntirePointEval

/-- Constant `(harmonicLpSubMeanConst (2 * n) p / volume.real (ball 0 1)) * exp (p*R^2/(2*α))`
for arbitrary-ball entire point evaluation. -/
@[expose] def pointEvalEntireConst (n : ℕ) (p α R : ℝ) : ℝ :=
  (harmonicLpSubMeanConst (2 * n) p /
    volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) * Real.exp (p * R ^ 2 / (2 * α))

theorem pointEvalEntireConst_def (n : ℕ) (p α R : ℝ) :
    pointEvalEntireConst n p α R = (harmonicLpSubMeanConst (2 * n) p /
      volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) * Real.exp (p * R ^ 2 / (2 * α)) := rfl

/-- Strict positivity of `pointEvalEntireConst`. -/
theorem pointEvalEntireConst_pos (n : ℕ) (p α R : ℝ) : 0 < pointEvalEntireConst n p α R :=
  mul_pos (div_pos (harmonicLpSubMeanConst_pos (2 * n) p)
    (Metric.measureReal_ball_pos volume 0 one_pos)) (Real.exp_pos _)

private lemma weylShift_norm_rpow {n : ℕ} {α p : ℝ} (hα : 0 < α)
    (a w : EuclideanSpace ℂ (Fin n)) (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    Real.exp (-p * ‖a‖ ^ 2 / (2 * α)) *
        ‖g (a + w) * Complex.exp (-⟪a, w⟫_ℂ / (α : ℂ))‖ ^ p =
      (‖g (a + w)‖ ^ p * Real.exp (-p * ‖a + w‖ ^ 2 / (2 * α))) *
        Real.exp (p * ‖w‖ ^ 2 / (2 * α)) := by
  have hexp_a : Real.exp (-‖a‖ ^ 2 / (2 * α)) ^ p = Real.exp (-p * ‖a‖ ^ 2 / (2 * α)) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hre : (-⟪a, w⟫_ℂ / (α : ℂ)).re = -((⟪a, w⟫_ℂ).re / α) := by
    rw [neg_div, Complex.neg_re, Complex.div_ofReal_re]
  have hpow_exp : (Real.exp (-‖a‖ ^ 2 / (2 * α)) * Real.exp (-((⟪a, w⟫_ℂ).re / α))) ^ p =
      Real.exp (-p * ‖a + w‖ ^ 2 / (2 * α)) * Real.exp (p * ‖w‖ ^ 2 / (2 * α)) := by
    rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
    congr 1; rw [show ‖a + w‖ ^ 2 = ‖a‖ ^ 2 + 2 * (⟪a, w⟫_ℂ).re + ‖w‖ ^ 2 by
      simpa using norm_add_sq (𝕜 := ℂ) a w]
    field_simp [hα.ne']; ring
  rw [← hexp_a, ← Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), norm_mul, Complex.norm_exp,
    hre, show Real.exp (-‖a‖ ^ 2 / (2 * α)) * (‖g (a + w)‖ * Real.exp (-((⟪a, w⟫_ℂ).re / α))) =
      ‖g (a + w)‖ * (Real.exp (-‖a‖ ^ 2 / (2 * α)) * Real.exp (-((⟪a, w⟫_ℂ).re / α))) by ring,
    Real.mul_rpow (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
    hpow_exp, mul_assoc]

/-- **Point-evaluation estimate on arbitrary balls for entire functions** (explicit constant):
bounds `(|g(a)| e^{-‖a‖^2/(2α)})^p` by `(pointEvalEntireConst n p α R / r^{2n})` times the
weighted integral over `ball a r` for `0 < r ≤ R`. -/
theorem pointEval_entire_ball_le {n : ℕ} {p α R r : ℝ} (hp : 0 < p) (hα : 0 < α)
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R) (a : EuclideanSpace ℂ (Fin n))
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) :
    (‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
      (pointEvalEntireConst n p α R / r ^ (2 * n)) *
        ∫ z in ball a r, ‖g z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) := by
  let ga : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun w ↦ g (a + w) * Complex.exp (-⟪a, w⟫_ℂ / (α : ℂ))
  have hga : Differentiable ℂ ga :=
    (hg.comp ((differentiable_const a).add differentiable_id)).mul
      (((innerSL ℂ a).differentiable.neg.mul_const ((α : ℂ)⁻¹)).cexp)
  have hga_int : IntegrableOn (fun w ↦ ‖ga w‖ ^ p) (ball (0 : EuclideanSpace ℂ (Fin n)) r) :=
    (((hga.continuous.norm.rpow_const fun _ ↦ Or.inr hp.le).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hsubmean :=
    ((differentiable_complex_harmonicOnNhd hga).mono (subset_univ _))
      |>.norm_rpow_le_div_pow_finrank_mul_setIntegral_ball (μ := volume) hga_int hp hr
  simp only [ga, add_zero, inner_zero_right, neg_zero, zero_div, Complex.exp_zero, mul_one,
    finrank_real_euclideanSpace_complex] at hsubmean
  have hstep1 : (‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
      ((harmonicLpSubMeanConst (2 * n) p /
        volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) / r ^ (2 * n)) *
        ∫ w in ball (0 : EuclideanSpace ℂ (Fin n)) r,
          Real.exp (-p * ‖a‖ ^ 2 / (2 * α)) * ‖ga w‖ ^ p := by
    rw [Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul,
      show -‖a‖ ^ 2 / (2 * α) * p = -p * ‖a‖ ^ 2 / (2 * α) by ring]
    exact (mul_le_mul_of_nonneg_right hsubmean (Real.exp_nonneg _)).trans_eq
      (by rw [integral_const_mul]; ring)
  have hpt_le : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r,
      Real.exp (-p * ‖a‖ ^ 2 / (2 * α)) * ‖ga w‖ ^ p ≤
        Real.exp (p * R ^ 2 / (2 * α)) *
          (‖g (a + w)‖ ^ p * Real.exp (-p * ‖a + w‖ ^ 2 / (2 * α))) := by
    intro w hw
    have hw_sq : ‖w‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg w), abs_of_pos hR]
      exact ((mem_ball_zero_iff.mp hw).le).trans hrR)
    have hexp_le : Real.exp (p * ‖w‖ ^ 2 / (2 * α)) ≤ Real.exp (p * R ^ 2 / (2 * α)) :=
      Real.exp_le_exp.mpr (by gcongr)
    rw [show ‖ga w‖ = ‖g (a + w) * Complex.exp (-⟪a, w⟫_ℂ / (α : ℂ))‖ from rfl,
      weylShift_norm_rpow hα a w g, mul_comm (Real.exp (p * R ^ 2 / (2 * α)))]
    exact mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))
  have hg_shift_int : IntegrableOn (fun w : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (p * R ^ 2 / (2 * α)) *
        (‖g (a + w)‖ ^ p * Real.exp (-p * ‖a + w‖ ^ 2 / (2 * α)))) (ball 0 r) := by
    have hcont : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (p * R ^ 2 / (2 * α)) *
        (‖g (a + w)‖ ^ p * Real.exp (-p * ‖a + w‖ ^ 2 / (2 * α)))) :=
      continuous_const.mul
        (((hg.continuous.comp (continuous_const.add continuous_id)).norm.rpow_const
          fun _ ↦ Or.inr hp.le).mul (by fun_prop))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hint_mono :=
    setIntegral_mono_on (hga_int.const_mul _) hg_shift_int measurableSet_ball hpt_le
  conv_rhs at hint_mono => rw [integral_const_mul]
  have hshift_eq : (∫ w in ball (0 : EuclideanSpace ℂ (Fin n)) r,
      ‖g (a + w)‖ ^ p * Real.exp (-p * ‖a + w‖ ^ 2 / (2 * α))) =
      ∫ z in ball a r, ‖g z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) := by
    have hset := (measurePreserving_add_left volume a).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft a).measurableEmbedding
      (fun z ↦ ‖g z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) (ball a r)
    rwa [show (fun x : EuclideanSpace ℂ (Fin n) ↦ a + x) ⁻¹' ball a r = ball 0 r by
      ext w; simp [mem_ball]] at hset
  rw [hshift_eq] at hint_mono
  have hcoeff_nonneg : 0 ≤ (harmonicLpSubMeanConst (2 * n) p /
      volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) / r ^ (2 * n) :=
    div_nonneg (div_nonneg (harmonicLpSubMeanConst_pos (2 * n) p).le
      (Metric.measureReal_ball_pos volume 0 one_pos).le) (pow_nonneg hr.le _)
  refine hstep1.trans ((mul_le_mul_of_nonneg_left hint_mono hcoeff_nonneg).trans_eq ?_)
  rw [pointEvalEntireConst_def]; ring

/-- **Arbitrary-ball point-evaluation lemma (`lm:point-evaluation-on-arbitrary-balls`)**: for
`0 < p`, `0 < α`, `0 < R`, there exists `C > 0` (independent of `r`, `a`, and `g`) satisfying
the weighted `ball a r` bound for all `0 < r < R`, `a ∈ ℂⁿ`, and entire `g`. -/
theorem exists_pointEval_entire_ball (n : ℕ) {p α R : ℝ} (hp : 0 < p) (hα : 0 < α)
    (hR : 0 < R) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R →
      ∀ (a : EuclideanSpace ℂ (Fin n)) {g : EuclideanSpace ℂ (Fin n) → ℂ},
        Differentiable ℂ g →
        (‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
          (C / r ^ (2 * n)) *
            ∫ z in ball a r, ‖g z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) :=
  ⟨pointEvalEntireConst n p α R, pointEvalEntireConst_pos n p α R,
    fun {_} hr hrR a {_} hg ↦ pointEval_entire_ball_le hp hα hR hr hrR.le a hg⟩

/-- Global $L_\alpha^p$ point-evaluation constant for entire functions on $\mathbb{C}^n$. -/
@[expose] def pointEvalEntireGlobalConst (n : ℕ) (p α : ℝ) : ℝ :=
  pointEvalEntireConst n p α 1 * (2 * Real.pi * α / p) ^ n

theorem pointEvalEntireGlobalConst_def (n : ℕ) (p α : ℝ) :
    pointEvalEntireGlobalConst n p α = pointEvalEntireConst n p α 1 * (2 * Real.pi * α / p) ^ n :=
  rfl

/-- Strict positivity of `pointEvalEntireGlobalConst` for `0 < p` and `0 < α`. -/
theorem pointEvalEntireGlobalConst_pos (n : ℕ) {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    0 < pointEvalEntireGlobalConst n p α :=
  mul_pos (pointEvalEntireConst_pos n p α 1) (pow_pos (div_pos (by positivity) hp) n)

/-- **Global Fock-norm evaluation bound for entire functions** ($p$-th power form):
`(|g(a)| e^{-‖a‖^2/(2α)})^p ≤ pointEvalEntireGlobalConst n p α * ‖g‖_{p,α}^p`. -/
theorem pointEval_entire_global_rpow_le {n : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (a : EuclideanSpace ℂ (Fin n)) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Differentiable ℂ g) (hm : MemLp g (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    (‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
      pointEvalEntireGlobalConst n p α *
        (eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ^ p := by
  have hball := pointEval_entire_ball_le hp hα one_pos one_pos le_rfl a hg
  rw [one_pow, div_one] at hball
  refine hball.trans ((mul_le_mul_of_nonneg_left
    (setIntegral_weighted_rpow_le_eLpNorm_rpow hα hp (ball a 1) hm)
    (pointEvalEntireConst_pos n p α 1).le).trans_eq ?_)
  rw [pointEvalEntireGlobalConst_def]; ring

/-- **Global Fock-norm evaluation bound for entire functions** (`1`-power form):
`|g(a)| e^{-‖a‖^2/(2α)} ≤ pointEvalEntireGlobalConst n p α ^ (1 / p) * ‖g‖_{p,α}`. -/
theorem pointEval_entire_global_le {n : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (a : EuclideanSpace ℂ (Fin n)) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Differentiable ℂ g) (hm : MemLp g (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    ‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α)) ≤
      pointEvalEntireGlobalConst n p α ^ (1 / p) *
        (eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal :=
  le_rpow_inv_mul_of_rpow_le (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    ENNReal.toReal_nonneg (pointEvalEntireGlobalConst_pos n hp hα).le hp
    (pointEval_entire_global_rpow_le hp hα a hg hm)

/-- Existential global Fock-norm evaluation bound for entire `g ∈ L^p(gaussianMeasure α p n)`. -/
theorem exists_pointEval_entire_global (n : ℕ) {p α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    ∃ C > 0, ∀ (a : EuclideanSpace ℂ (Fin n)) {g : EuclideanSpace ℂ (Fin n) → ℂ},
      Differentiable ℂ g → MemLp g (ENNReal.ofReal p) (gaussianMeasure α p n) →
      (‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
        C * (eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ^ p :=
  ⟨pointEvalEntireGlobalConst n p α, pointEvalEntireGlobalConst_pos n hp hα,
    fun a {_} hg hm ↦ pointEval_entire_global_rpow_le hp hα a hg hm⟩

/-- `ENNReal` global Fock-norm evaluation bound for any entire function `g : ℂⁿ → ℂ`. -/
theorem enorm_mul_gaussianWeight_rpow_le_eLpNorm_entire {n : ℕ} {p α : ℝ} (hp : 0 < p)
    (hα : 0 < α) (a : EuclideanSpace ℂ (Fin n)) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Differentiable ℂ g) :
    ENNReal.ofReal ((‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p) ≤
      ENNReal.ofReal (pointEvalEntireGlobalConst n p α) *
        eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by
  have hball := pointEval_entire_ball_le hp hα one_pos one_pos le_rfl a hg
  rw [one_pow, div_one] at hball
  have hof : ENNReal.ofReal ((‖g a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p) ≤
      ENNReal.ofReal (pointEvalEntireConst n p α 1) *
        ENNReal.ofReal (∫ z in ball a 1, ‖g z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) := by
    rw [← ENNReal.ofReal_mul (pointEvalEntireConst_pos n p α 1).le]
    exact ENNReal.ofReal_le_ofReal hball
  rw [ofReal_setIntegral_ball_weighted_rpow_eq_setLIntegral α hp a 1
    hg.continuous.continuousOn] at hof
  have hlint := setLIntegral_weighted_rpow_le_eLpNorm_rpow hα hp (ball a 1)
    hg.continuous.aestronglyMeasurable
  refine hof.trans ((mul_le_mul_right hlint _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pointEvalEntireConst_pos n p α 1).le,
    pointEvalEntireGlobalConst_def]

end EntirePointEval

/-! ### 3. Local and Global Point Evaluation Estimates for Harmonic Functions -/

section HarmonicPointEval

/-- Base constant `harmonicLpSubMeanConst (2 * n) p / volume.real (ball 0 1)` in the local
Fefferman–Stein point-evaluation estimate for harmonic functions on $\mathbb{C}^n$. -/
@[expose] def pointEvalHarmonicBaseConst (n : ℕ) (p : ℝ) : ℝ :=
  harmonicLpSubMeanConst (2 * n) p / volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) 1)

theorem pointEvalHarmonicBaseConst_def (n : ℕ) (p : ℝ) : pointEvalHarmonicBaseConst n p =
    harmonicLpSubMeanConst (2 * n) p / volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := rfl

/-- Strict positivity of `pointEvalHarmonicBaseConst`. -/
theorem pointEvalHarmonicBaseConst_pos (n : ℕ) (p : ℝ) : 0 < pointEvalHarmonicBaseConst n p :=
  div_pos (harmonicLpSubMeanConst_pos (2 * n) p)
    (Metric.measureReal_ball_pos volume 0 one_pos)

/-- Center-dependent constant for harmonic point evaluation on `B(a, r)` (`0 < r ≤ R`). -/
@[expose] def pointEvalHarmonicConst (n : ℕ) (p α R : ℝ)
    (a : EuclideanSpace ℂ (Fin n)) : ℝ :=
  pointEvalHarmonicBaseConst n p * Real.exp (p * (R ^ 2 + 2 * R * ‖a‖) / (2 * α))

theorem pointEvalHarmonicConst_def (n : ℕ) (p α R : ℝ) (a : EuclideanSpace ℂ (Fin n)) :
    pointEvalHarmonicConst n p α R a =
      pointEvalHarmonicBaseConst n p * Real.exp (p * (R ^ 2 + 2 * R * ‖a‖) / (2 * α)) := rfl

/-- Strict positivity of `pointEvalHarmonicConst`. -/
theorem pointEvalHarmonicConst_pos (n : ℕ) (p α R : ℝ) (a : EuclideanSpace ℂ (Fin n)) :
    0 < pointEvalHarmonicConst n p α R a :=
  mul_pos (pointEvalHarmonicBaseConst_pos n p) (Real.exp_pos _)

/-- **Localized point-evaluation estimate for harmonic functions on a closed ball**: for
`HarmonicOnNhd f (closedBall a r)` and `0 < r ≤ R`, bounds `(|f(a)| e^{-‖a‖^2/(2α)})^p` by
`(pointEvalHarmonicConst n p α R a / r^{2n})` times the weighted integral over `ball a r`. -/
theorem pointEval_harmonic_ball_le_of_closedBall {n : ℕ} {p α R r : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R)
    {a : EuclideanSpace ℂ (Fin n)} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : HarmonicOnNhd f (closedBall a r)) :
    (‖f a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
      (pointEvalHarmonicConst n p α R a / r ^ (2 * n)) *
        ∫ z in ball a r, (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p := by
  have hi_unw : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) :=
    ((hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).integrableOn_compact
      (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have hi_w : IntegrableOn (fun z ↦ (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) (ball a r) := by
    simp_rw [norm_mul_gaussianWeight_rpow]
    exact integrableOn_weighted_rpow_ball_of_continuousOn α hp a r hf.continuousOn
  have hsubmean :=
    (hf.mono ball_subset_closedBall).norm_rpow_le_div_pow_finrank_mul_setIntegral_ball
      (μ := volume) hi_unw hp hr
  rw [finrank_real_euclideanSpace_complex n] at hsubmean
  have hpt : ∀ z ∈ ball a r,
      Real.exp (-p * (‖a‖ + R) ^ 2 / (2 * α)) * ‖f z‖ ^ p ≤
        (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p := by
    intro z hz
    have hnorm_le : ‖z‖ ≤ ‖a‖ + R := by
      have hz' : ‖z - a‖ < r := by simpa [mem_ball, dist_eq_norm_sub] using hz
      rw [← sub_add_cancel z a]; exact (norm_add_le (z - a) a).trans (by linarith)
    have hexp_le : Real.exp (-p * (‖a‖ + R) ^ 2 / (2 * α)) ≤
        Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
      simp only [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg z), abs_of_nonneg (add_nonneg (norm_nonneg a) hR.le)]
        exact hnorm_le)) hp.le)
    rw [norm_mul_gaussianWeight_rpow, mul_comm (Real.exp (-p * (‖a‖ + R) ^ 2 / (2 * α)))]
    exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_mono := setIntegral_mono_on (hi_unw.const_mul _) hi_w measurableSet_ball hpt
  rw [integral_const_mul] at hint_mono
  have hwt_int : (∫ z in ball a r, ‖f z‖ ^ p) * Real.exp (-p * ‖a‖ ^ 2 / (2 * α)) ≤
      Real.exp (p * (R ^ 2 + 2 * R * ‖a‖) / (2 * α)) *
        ∫ z in ball a r, (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p := by
    rw [show Real.exp (-p * (‖a‖ + R) ^ 2 / (2 * α)) = Real.exp (-p * ‖a‖ ^ 2 / (2 * α)) *
        Real.exp (-(p * (R ^ 2 + 2 * R * ‖a‖) / (2 * α))) by rw [← Real.exp_add]; congr 1; ring,
      mul_assoc, mul_left_comm (Real.exp (-p * ‖a‖ ^ 2 / (2 * α)))] at hint_mono
    have hmul := mul_le_mul_of_nonneg_left hint_mono
      (Real.exp_nonneg (p * (R ^ 2 + 2 * R * ‖a‖) / (2 * α)))
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      mul_comm (Real.exp (-p * ‖a‖ ^ 2 / (2 * α)))] at hmul
  rw [Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul,
    show -‖a‖ ^ 2 / (2 * α) * p = -p * ‖a‖ ^ 2 / (2 * α) by ring]
  refine (mul_le_mul_of_nonneg_right hsubmean (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hwt_int
    (div_nonneg (pointEvalHarmonicBaseConst_pos n p).le (pow_nonneg hr.le _))).trans_eq ?_
  rw [pointEvalHarmonicConst_def]; ring

/-- **Local point-evaluation estimate for globally harmonic functions**
(`lm:local-point-evaluation-estimate-for-harmonic-functions`, explicit constant) on `ball a r`
for `HarmonicOnNhd f univ` and `0 < r ≤ R`. -/
theorem pointEval_harmonic_ball_le {n : ℕ} {p α R r : ℝ} (hp : 0 < p) (hα : 0 < α)
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R) (a : EuclideanSpace ℂ (Fin n))
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hu : HarmonicOnNhd f univ) :
    (‖f a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
      (pointEvalHarmonicConst n p α R a / r ^ (2 * n)) *
        ∫ z in ball a r, (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p :=
  pointEval_harmonic_ball_le_of_closedBall hp hα hR hr hrR (hu.mono (subset_univ _))

/-- Existential form of `lm:local-point-evaluation-estimate-for-harmonic-functions`: for any
`a ∈ ℂⁿ`, `0 < p`, `0 < α`, `0 < R`, there exists `C > 0` (independent of `r` and `f`) holding
for all `0 < r ≤ R` and globally harmonic `f`. -/
theorem exists_pointEval_harmonic_ball (n : ℕ) {p α R : ℝ} (hp : 0 < p) (hα : 0 < α)
    (hR : 0 < R) (a : EuclideanSpace ℂ (Fin n)) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r ≤ R → ∀ {f : EuclideanSpace ℂ (Fin n) → ℂ},
      HarmonicOnNhd f univ →
      (‖f a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
        (C / r ^ (2 * n)) *
          ∫ z in ball a r, (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p :=
  ⟨pointEvalHarmonicConst n p α R a, pointEvalHarmonicConst_pos n p α R a,
    fun {_} hr hrR {_} hu ↦ pointEval_harmonic_ball_le hp hα hR hr hrR a hu⟩

/-- Global $L_\alpha^p$ point-evaluation bound for globally harmonic functions ($p$-th power):
`(|f(a)| e^{-‖a‖^2/(2α)})^p ≤ pointEvalHarmonicConst n p α 1 a * (2π α / p)^n * ‖f‖_{p,α}^p`. -/
theorem pointEval_harmonic_global_rpow_le {n : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (a : EuclideanSpace ℂ (Fin n)) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu : HarmonicOnNhd f univ) (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    (‖f a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α))) ^ p ≤
      (pointEvalHarmonicConst n p α 1 a * (2 * Real.pi * α / p) ^ n) *
        (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ^ p := by
  have hball := pointEval_harmonic_ball_le hp hα one_pos one_pos le_rfl a hu
  rw [one_pow, div_one] at hball
  conv_rhs at hball => simp only [norm_mul_gaussianWeight_rpow]
  refine hball.trans ((mul_le_mul_of_nonneg_left
    (setIntegral_weighted_rpow_le_eLpNorm_rpow hα hp (ball a 1) hm)
    (pointEvalHarmonicConst_pos n p α 1 a).le).trans_eq ?_)
  ring

/-- Global $L_\alpha^p$ point-evaluation bound for globally harmonic functions (`1`-power form):
`|f(a)| e^{-‖a‖^2/(2α)} ≤ (pointEvalHarmonicConst n p α 1 a * (2π α/p)^n)^(1/p) * ‖f‖_{p,α}`. -/
theorem pointEval_harmonic_global_le {n : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    (a : EuclideanSpace ℂ (Fin n)) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu : HarmonicOnNhd f univ) (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    ‖f a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α)) ≤
      (pointEvalHarmonicConst n p α 1 a * (2 * Real.pi * α / p) ^ n) ^ (1 / p) *
        (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal :=
  le_rpow_inv_mul_of_rpow_le (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    ENNReal.toReal_nonneg (mul_nonneg (pointEvalHarmonicConst_pos n p α 1 a).le
      (pow_nonneg (div_nonneg (by positivity) hp.le) n))
    hp (pointEval_harmonic_global_rpow_le hp hα a hu hm)

/-- Uniform $L_\alpha^p$ point-evaluation bound on `closedBall x₀ M`: there exists `C > 0`
depending only on `n, p, α, x₀, M` such that `|f(a)| e^{-‖a‖^2/(2α)} ≤ C * ‖f‖_{p,α}` for all
`a ∈ closedBall x₀ M` and globally harmonic `f ∈ L^p_α`. -/
theorem pointEval_harmonic_global_le_on_closedBall {n : ℕ} {p α M : ℝ}
    (hp : 0 < p) (hα : 0 < α) (x₀ : EuclideanSpace ℂ (Fin n)) :
    ∃ C > 0, ∀ {a : EuclideanSpace ℂ (Fin n)}, a ∈ closedBall x₀ M →
      ∀ {f : EuclideanSpace ℂ (Fin n) → ℂ}, HarmonicOnNhd f univ →
        MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) →
        ‖f a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α)) ≤
          C * (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal := by
  let C₀ : ℝ := pointEvalHarmonicBaseConst n p *
    Real.exp (p * (1 + 2 * (‖x₀‖ + M)) / (2 * α)) * (2 * Real.pi * α / p) ^ n
  have hC₀_pos : 0 < C₀ := mul_pos (mul_pos (pointEvalHarmonicBaseConst_pos n p) (Real.exp_pos _))
    (pow_pos (div_pos (by positivity) hp) n)
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, fun {a} ha {f} hu hm ↦ ?_⟩
  have hnorm_a : ‖a‖ ≤ ‖x₀‖ + M := by
    have ha' : ‖a - x₀‖ ≤ M := by simpa [mem_closedBall, dist_eq_norm_sub] using ha
    rw [← sub_add_cancel a x₀]; exact (norm_add_le (a - x₀) x₀).trans (by linarith)
  have hconst_le : pointEvalHarmonicConst n p α 1 a * (2 * Real.pi * α / p) ^ n ≤ C₀ := by
    rw [pointEvalHarmonicConst_def]
    have hexp_le : Real.exp (p * (1 ^ 2 + 2 * 1 * ‖a‖) / (2 * α)) ≤
        Real.exp (p * (1 + 2 * (‖x₀‖ + M)) / (2 * α)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (pointEvalHarmonicBaseConst_pos n p).le)
      (pow_nonneg (div_nonneg (by positivity) hp.le) n)
  have hrpow_le := Real.rpow_le_rpow (mul_nonneg (pointEvalHarmonicConst_pos n p α 1 a).le
    (pow_nonneg (div_nonneg (by positivity) hp.le) n)) hconst_le (one_div_nonneg.mpr hp.le)
  exact (pointEval_harmonic_global_le hp hα a hu hm).trans
    (mul_le_mul_of_nonneg_right hrpow_le ENNReal.toReal_nonneg)

/-- Uniform $L_\alpha^p$ point-evaluation bound on any compact set `K ⊆ ℂⁿ` for globally harmonic
functions in `L^p(gaussianMeasure α p n)`. -/
theorem pointEval_harmonic_global_le_on_compact {n : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < α)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) :
    ∃ C > 0, ∀ {a : EuclideanSpace ℂ (Fin n)}, a ∈ K →
      ∀ {f : EuclideanSpace ℂ (Fin n) → ℂ}, HarmonicOnNhd f univ →
        MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) →
        ‖f a‖ * Real.exp (-‖a‖ ^ 2 / (2 * α)) ≤
          C * (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal := by
  obtain ⟨M, hKM⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  obtain ⟨C, hC, hbound⟩ := pointEval_harmonic_global_le_on_closedBall (M := M) hp hα 0
  exact ⟨C, hC, fun {a} ha {f} hu hm ↦ hbound (hKM ha) hu hm⟩

end HarmonicPointEval

end Papers.arxiv_2605_23256
