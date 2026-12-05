module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "Drifting to Boltzmann:
   Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting", arXiv:2603.05527
   (v1), https://arxiv.org/abs/2603.05527. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05527.EquilibriumAnalysis
public import Papers.arxiv_2603_05527.MetricCorrection

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint-Hypothesis Non-Vacuity Witnesses on the 1D Harmonic Gaussian Model

Constructs a concrete 1D Gaussian model on `EuclideanSpace ℝ (Fin 1)` (`τ = 1`, `kBT = 1`,
`Z = √(2π)`) with harmonic potential `stdHarmonicU(y) = (1 / 2) * ‖y - 0‖² + 0`, standard normal
Boltzmann density `stdBoltz = N(0, 1)`, and shifted normal data density `shiftedData = N(1, 1)`
(`shiftedData ≠ stdBoltz`), instantiating every major headline theorem of the formalization.
-/

public section

namespace Papers.arxiv_2603_05527

open Filter MeasureTheory
open scoped Topology InnerProductSpace

section CanonicalModel

/-- Standard 1D harmonic potential `U(y) = (1 / 2) * ‖y - 0‖² + 0` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stdHarmonicU : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun y ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 + 0

/-- Definitional unfolding lemma for `stdHarmonicU`. -/
theorem stdHarmonicU_def :
    stdHarmonicU = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 + 0 := by
  unfold stdHarmonicU; rfl

/-- Standard 1D Gaussian Boltzmann density `N(0, 1)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stdBoltz : EuclideanSpace ℝ (Fin 1) → ℝ :=
  boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi))

/-- Definitional unfolding lemma for `stdBoltz`. -/
theorem stdBoltz_def :
    stdBoltz = boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) := by
  unfold stdBoltz; rfl

/-- Shifted 1D Gaussian data density `N(1, 1)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def shiftedData : EuclideanSpace ℝ (Fin 1) → ℝ :=
  boltzmannDensity (fun y ↦ (1 / 2 : ℝ) * ‖y - EuclideanSpace.single 0 1‖ ^ 2 + 0)
    1 (Real.sqrt (2 * Real.pi))

/-- Definitional unfolding lemma for `shiftedData`. -/
theorem shiftedData_def :
    shiftedData =
      boltzmannDensity (fun y ↦ (1 / 2 : ℝ) * ‖y - EuclideanSpace.single 0 1‖ ^ 2 + 0)
        1 (Real.sqrt (2 * Real.pi)) := by
  unfold shiftedData; rfl

end CanonicalModel

section GaussianModelHelpers

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def gaussU (μ : Vec1) : Vec1 → ℝ :=
  fun y ↦ (1 / 2 : ℝ) * ‖y - μ‖ ^ 2 + 0

private noncomputable def gaussDensity (μ : Vec1) : Vec1 → ℝ :=
  boltzmannDensity (gaussU μ) 1 (Real.sqrt (2 * Real.pi))

private lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity

private lemma gaussDensity_pos (μ y : Vec1) : 0 < gaussDensity μ y :=
  boltzmannDensity_pos sqrt_two_pi_pos y

private lemma gaussDensity_nonneg (μ y : Vec1) : 0 ≤ gaussDensity μ y :=
  (gaussDensity_pos μ y).le

private lemma hasGradientAt_gaussU (μ y : Vec1) : HasGradientAt (gaussU μ) (y - μ) y := by
  have hfn : gaussU μ =
      fun z : Vec1 ↦ (1 / 2 : ℝ) * ⟪z - μ, ContinuousLinearMap.id ℝ Vec1 (z - μ)⟫_ℝ + 0 :=
    funext fun z ↦ by simp only [gaussU, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hfn]
  simpa only [ContinuousLinearMap.id_apply] using
    hasGradientAt_quadratic (ContinuousLinearMap.id ℝ Vec1)
      (fun u v ↦ by simp only [ContinuousLinearMap.id_apply]) μ 0 y

private lemma differentiable_gaussU (μ : Vec1) : Differentiable ℝ (gaussU μ) :=
  fun y ↦ (hasGradientAt_gaussU μ y).differentiableAt

private lemma gradient_gaussU (μ y : Vec1) : gradient (gaussU μ) y = y - μ :=
  (hasGradientAt_gaussU μ y).gradient

private lemma differentiable_gaussDensity (μ : Vec1) : Differentiable ℝ (gaussDensity μ) :=
  differentiable_boltzmannDensity (differentiable_gaussU μ) 1 (Real.sqrt (2 * Real.pi))

private lemma continuous_gaussianKernel_left_local (x : Vec1) : Continuous (gaussianKernel 1 x) :=
  Real.continuous_exp.comp
    (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)

private lemma gaussianKernel_le_one_local (x y : Vec1) : gaussianKernel 1 x y ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma contDiff_stdHarmonicU : ContDiff ℝ 2 stdHarmonicU := by
  have hfn : stdHarmonicU = fun z : Vec1 ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ := funext fun z ↦ by
    simp only [stdHarmonicU, sub_zero, add_zero, real_inner_self_eq_norm_sq]
  rw [hfn]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

private lemma opNorm_iteratedFDeriv_two_stdHarmonicU (w : Vec1) :
    ‖iteratedFDeriv ℝ 2 stdHarmonicU w‖ ≤ 1 := by
  let T : Vec1 →L[ℝ] (Vec1 →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ Vec1).toContinuousLinearEquiv.toContinuousLinearMap
  have hfderiv_eq : fderiv ℝ stdHarmonicU = T := by
    ext z v
    have hgrad0 : HasGradientAt stdHarmonicU z z := by
      have h := hasGradientAt_gaussU 0 z; rw [sub_zero] at h; exact h
    rw [(hasGradientAt_iff_hasFDerivAt.mp hgrad0).fderiv]; simp [T]
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ ?_
  rw [iteratedFDeriv_two_apply, hfderiv_eq, T.hasFDerivAt.fderiv]
  have hT : T (m 0) (m 1) = ⟪m 0, m 1⟫_ℝ := by simp [T, InnerProductSpace.toDual_apply_apply]
  rw [hT, Real.norm_eq_abs, Fin.prod_univ_two, one_mul]
  exact abs_real_inner_le_norm (m 0) (m 1)

private noncomputable def equivVec1 : ℝ ≃ᵐ Vec1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma measurePreserving_equivVec1 : MeasurePreserving equivVec1 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma norm_sq_equivVec1_sub (μ : Vec1) (t : ℝ) :
    ‖equivVec1 t - μ‖ ^ 2 = (t - μ 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]; simp [equivVec1]

private lemma integral_gaussDensity (μ : Vec1) : ∫ y, gaussDensity μ y = 1 := by
  have hfn : gaussDensity μ = fun y : Vec1 ↦ gaussDensity 0 (y - μ) := funext fun y ↦ by
    simp only [gaussDensity, boltzmannDensity_def, gaussU, sub_zero]
  rw [hfn, integral_sub_right_eq_self (gaussDensity 0) μ,
    ← measurePreserving_equivVec1.integral_comp']
  have h1d : (fun t : ℝ ↦ gaussDensity 0 (equivVec1 t)) =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
    funext fun t ↦ by
      have hnorm0 : ‖equivVec1 t‖ ^ 2 = t ^ 2 := by simpa using norm_sq_equivVec1_sub 0 t
      simp only [gaussDensity, boltzmannDensity_def, gaussU, sub_zero, hnorm0, add_zero, div_one]
      ring_nf
  rw [h1d, integral_const_mul, integral_gaussian (1 / 2 : ℝ),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ sqrt_two_pi_pos.ne'

private lemma integrable_gaussDensity (μ : Vec1) : Integrable (gaussDensity μ) volume := by
  by_contra hnot
  have h1 := integral_gaussDensity μ; rw [integral_undef hnot] at h1; exact zero_ne_one h1

private lemma integrable_norm_sub_mul_gaussDensity (μ ν : Vec1) :
    Integrable (fun y : Vec1 ↦ ‖y - ν‖ * gaussDensity μ y) volume := by
  have h0 : Integrable (fun s : ℝ ↦ |s| * Real.exp (-(1 / 2 : ℝ) * s ^ 2)) volume := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mono'
      (continuous_abs.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * s ^ 2) := Real.exp_pos _
    have h1 : |s| ≤ Real.exp (s ^ 2 / 4) := by
      have hsq : 0 ≤ (|s| - 2) ^ 2 := sq_nonneg _
      have hexp : s ^ 2 / 4 + 1 ≤ Real.exp (s ^ 2 / 4) := Real.add_one_le_exp _
      linarith [sq_abs s]
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg s) hexp_pos.le)]
    calc |s| * Real.exp (-(1 / 2 : ℝ) * s ^ 2)
        ≤ Real.exp (s ^ 2 / 4) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hself : Integrable (fun y : Vec1 ↦ ‖y - μ‖ * gaussDensity μ y) volume := by
    rw [← measurePreserving_equivVec1.integrable_comp_emb equivVec1.measurableEmbedding]
    have h1d : (fun t : ℝ ↦ ‖equivVec1 t - μ‖ * gaussDensity μ (equivVec1 t)) = fun t : ℝ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (|t - μ 0| * Real.exp (-(1 / 2 : ℝ) * (t - μ 0) ^ 2)) := funext fun t ↦ by
      have hnt : ‖equivVec1 t - μ‖ = |t - μ 0| := by
        have hsq := norm_sq_equivVec1_sub μ t
        nlinarith [norm_nonneg (equivVec1 t - μ), abs_nonneg (t - μ 0), sq_abs (t - μ 0)]
      simp only [gaussDensity, boltzmannDensity_def, gaussU, add_zero, div_one, hnt, sq_abs]; ring
    change Integrable (fun t : ℝ ↦ ‖equivVec1 t - μ‖ * gaussDensity μ (equivVec1 t)) volume
    rw [h1d]; exact (h0.comp_sub_right (μ 0)).const_mul _
  refine (hself.add ((integrable_gaussDensity μ).const_mul ‖μ - ν‖)).mono'
    ((continuous_id.sub continuous_const).norm.mul
      (differentiable_gaussDensity μ).continuous).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hp_nn : 0 ≤ gaussDensity μ y := gaussDensity_nonneg μ y
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hp_nn)]
  change ‖y - ν‖ * gaussDensity μ y ≤ ‖y - μ‖ * gaussDensity μ y + ‖μ - ν‖ * gaussDensity μ y
  nlinarith [norm_sub_le_norm_sub_add_norm_sub y μ ν]

private lemma kernelPartition_gaussDensity_pos (μ x : Vec1) :
    0 < kernelPartition (gaussianKernel 1) (gaussDensity μ) x := by
  rw [kernelPartition_def, ← measurePreserving_equivVec1.integral_comp']
  have hint_orig : Integrable (fun y : Vec1 ↦ gaussDensity μ y * gaussianKernel 1 x y) volume := by
    simp_rw [mul_comm (gaussDensity μ _)]
    refine (integrable_gaussDensity μ).bdd_mul (c := 1)
      (continuous_gaussianKernel_left_local x).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (gaussianKernel_pos 1 x y).le]; exact gaussianKernel_le_one_local x y
  have hpos : ∀ t : ℝ, 0 < gaussDensity μ (equivVec1 t) * gaussianKernel 1 x (equivVec1 t) :=
    fun t ↦ mul_pos (gaussDensity_pos μ _) (gaussianKernel_pos 1 x _)
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ (hpos t).le)
    ((measurePreserving_equivVec1.integrable_comp_emb equivVec1.measurableEmbedding).mpr hint_orig),
    Function.support_eq_univ fun t ↦ (hpos t).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private lemma tendsto_gaussDensity_mul_kernel_cocompact (μ x : Vec1) :
    Tendsto (fun y : Vec1 ↦ gaussDensity μ y * gaussianKernel 1 x y) (cocompact Vec1) (𝓝 0) := by
  have hnorm_sub : Tendsto (fun y : Vec1 ↦ ‖y - μ‖) (cocompact Vec1) atTop := by
    refine tendsto_atTop_mono (f := fun y : Vec1 ↦ ‖y‖ + -‖μ‖) (fun y ↦ ?_)
      ((tendsto_norm_cocompact_atTop (E := Vec1)).atTop_add (tendsto_const_nhds (x := -‖μ‖)))
    linarith [show ‖y‖ ≤ ‖y - μ‖ + ‖μ‖ by simpa using norm_add_le (y - μ) μ]
  have hexp_tend :
      Tendsto (fun y : Vec1 ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ‖y - μ‖ ^ 2)) (cocompact Vec1) (𝓝 0) := by
    have hneg : Tendsto (fun y : Vec1 ↦ -(1 / 2 : ℝ) * ‖y - μ‖ ^ 2) (cocompact Vec1) atBot :=
      tendsto_const_nhds.neg_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm_sub)
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_tend
    (fun y ↦ mul_nonneg (gaussDensity_nonneg μ y) (gaussianKernel_pos 1 x y).le) (fun y ↦ ?_)
  have hle2 := mul_le_mul_of_nonneg_left (gaussianKernel_le_one_local x y) (gaussDensity_nonneg μ y)
  refine hle2.trans_eq ?_
  simp only [gaussDensity, boltzmannDensity_def, gaussU, add_zero, div_one, mul_one]; ring

private lemma gaussDensity_hbot (μ x : Vec1) (i : Fin 1) (y : Vec1) :
    Tendsto (fun t : ℝ ↦
      (gaussDensity μ * gaussianKernel 1 x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
      atBot (𝓝 0) :=
  tendsto_coord_update_atBot_of_tendsto_cocompact
    (tendsto_gaussDensity_mul_kernel_cocompact μ x) i y

private lemma gaussDensity_htop (μ x : Vec1) (i : Fin 1) (y : Vec1) :
    Tendsto (fun t : ℝ ↦
      (gaussDensity μ * gaussianKernel 1 x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
      atTop (𝓝 0) :=
  tendsto_coord_update_atTop_of_tendsto_cocompact
    (tendsto_gaussDensity_mul_kernel_cocompact μ x) i y

private lemma mul_kernel_coord_le {p k c d : ℝ}
    (hp : 0 ≤ p) (hk : k ≤ 1) (hc : 0 ≤ c) (hcd : c ≤ d) : p * k * c ≤ d * p := by
  calc p * k * c ≤ p * 1 * d :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk hp) hcd hc (mul_nonneg hp zero_le_one)
    _ = d * p := by ring

private lemma gaussDensity_hint1 (μ x : Vec1) (i : Fin 1) :
    Integrable (fun y : Vec1 ↦
      gaussDensity μ y * gradient (fun z ↦ gaussianKernel 1 x z) y i) volume := by
  have hgrad : ∀ y : Vec1,
      gradient (fun z ↦ gaussianKernel 1 x z) y i = -gaussianKernel 1 x y * (y - x) i :=
    fun y ↦ by rw [gradient_gaussianKernel_right one_ne_zero x y]; simp [mul_comm]
  simp only [hgrad]
  refine (integrable_norm_sub_mul_gaussDensity μ x).mono'
    ((differentiable_gaussDensity μ).continuous.mul
      ((continuous_gaussianKernel_left_local x).neg.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) i).comp
          (continuous_id.sub continuous_const)))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (gaussDensity_nonneg μ y),
    Real.norm_of_nonneg (gaussianKernel_pos 1 x y).le, ← mul_assoc]
  exact mul_kernel_coord_le (gaussDensity_nonneg μ y) (gaussianKernel_le_one_local x y)
    (norm_nonneg _) (PiLp.norm_apply_le (y - x) i)

private lemma gaussDensity_hint2 (μ x : Vec1) (i : Fin 1) :
    Integrable (fun y : Vec1 ↦ gaussianKernel 1 x y * gradient (gaussDensity μ) y i) volume := by
  have hp_diff := differentiable_gaussDensity μ
  have hp_nn := gaussDensity_nonneg μ
  have hgrad : ∀ y : Vec1, gradient (gaussDensity μ) y i = gaussDensity μ y * -(y - μ) i :=
    fun y ↦ by
      have hg : gradient (gaussDensity μ) y = gaussDensity μ y • (-(y - μ)) := by
        rw [← smul_gradient_log_eq_gradient hp_diff hp_nn y]; simp_rw [gaussDensity]
        rw [gradient_log_boltzmannDensity (differentiable_gaussU μ y) sqrt_two_pi_pos,
          molecularForce_def, gradient_gaussU, inv_one, one_smul]
      rw [hg, PiLp.smul_apply, smul_eq_mul]; rfl
  simp only [hgrad]
  refine (integrable_norm_sub_mul_gaussDensity μ μ).mono'
    ((continuous_gaussianKernel_left_local x).mul (hp_diff.continuous.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) i).comp
        (continuous_id.sub continuous_const)).neg)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (gaussianKernel_pos 1 x y).le,
    Real.norm_of_nonneg (hp_nn y), norm_neg, mul_left_comm, ← mul_assoc]
  exact mul_kernel_coord_le (hp_nn y) (gaussianKernel_le_one_local x y)
    (norm_nonneg _) (PiLp.norm_apply_le (y - μ) i)

private lemma gaussDensity_hIntBoltz (μ x : Vec1) :
    Integrable (fun y : Vec1 ↦
      (gaussDensity μ y * normalizedKernelWeight (gaussianKernel 1) (gaussDensity μ) x y) •
        gradient (fun z ↦ Real.log (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) z))
          y) volume := by
  let Zx := kernelPartition (gaussianKernel 1) (gaussDensity μ) x
  have hZx_pos : 0 < Zx := kernelPartition_gaussDensity_pos μ x
  have hgrad : ∀ y : Vec1,
      gradient (fun z ↦ Real.log (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) z)) y =
        -y := fun y ↦ by
    change gradient (fun z ↦ Real.log (boltzmannDensity (gaussU 0) 1 (Real.sqrt (2 * Real.pi)) z))
      y = _
    rw [gradient_log_boltzmannDensity (differentiable_gaussU 0 y) sqrt_two_pi_pos,
      molecularForce_def, gradient_gaussU, inv_one, one_smul, sub_zero]
  simp only [hgrad, normalizedKernelWeight_def]
  refine ((integrable_norm_sub_mul_gaussDensity μ 0).const_mul Zx⁻¹).mono'
    (((differentiable_gaussDensity μ).continuous.mul
      ((continuous_gaussianKernel_left_local x).div_const Zx)).smul
      continuous_id.neg).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg (gaussDensity_nonneg μ y)
    (div_nonneg (gaussianKernel_pos 1 x y).le hZx_pos.le)), div_eq_mul_inv]
  have hle := mul_kernel_coord_le (gaussDensity_nonneg μ y) (gaussianKernel_le_one_local x y)
    (norm_nonneg (y - 0)) le_rfl
  calc gaussDensity μ y * (gaussianKernel 1 x y * Zx⁻¹) * ‖y‖
      = Zx⁻¹ * (gaussDensity μ y * gaussianKernel 1 x y * ‖y - 0‖) := by rw [sub_zero]; ring
    _ ≤ Zx⁻¹ * (‖y - 0‖ * gaussDensity μ y) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hZx_pos.le)

private lemma gradient_log_stdBoltz_div_shiftedData (y : Vec1) :
    gradient (fun z ↦
      Real.log (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) z / shiftedData z)) y =
      -EuclideanSpace.single 0 1 := by
  let e₀ : Vec1 := EuclideanSpace.single 0 1
  have hfn :
      (fun z : Vec1 ↦
        Real.log (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) z / shiftedData z)) =
        gaussU e₀ - gaussU 0 := funext fun z ↦ by
    change Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-gaussU 0 z / 1) /
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-gaussU e₀ z / 1))) = gaussU e₀ z - gaussU 0 z
    rw [mul_div_mul_left _ _ (inv_ne_zero sqrt_two_pi_pos.ne'), div_one, div_one, ← Real.exp_sub,
      Real.log_exp]; ring
  rw [hfn, TauCeti.gradient_sub (differentiable_gaussU e₀ y) (differentiable_gaussU 0 y),
    gradient_gaussU e₀ y, gradient_gaussU 0 y]; abel

private lemma norm_sq_single_zero :
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : Vec1)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp

private lemma shiftedData_ne_stdBoltz : shiftedData ≠ stdBoltz := by
  intro heq; have h0 := congr_fun heq 0
  have hnorm0 : ‖(0 : Vec1) - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 = 1 := by
    rw [zero_sub, norm_neg, norm_sq_single_zero]
  simp only [shiftedData, stdBoltz, boltzmannDensity_def, stdHarmonicU, sub_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, neg_zero,
    Real.exp_zero, mul_one, hnorm0, div_one] at h0
  have hexp : Real.exp (-(1 / 2 : ℝ)) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact mul_left_cancel₀ (inv_ne_zero sqrt_two_pi_pos.ne') (h0.trans (mul_one _).symm)
  have hzero : -(1 / 2 : ℝ) = 0 := Real.exp_injective hexp
  norm_num at hzero

private lemma molecularForce_stdHarmonicU (y : Vec1) :
    molecularForce stdHarmonicU y = -y := by
  rw [molecularForce_def]
  change -gradient (gaussU 0) y = -y
  rw [gradient_gaussU, sub_zero]

private lemma integrable_gaussDensity_mul_kernel_mul_abs_force (μ : Vec1) :
    Integrable (fun y : Vec1 ↦
      gaussDensity μ y * gaussianKernel 1 0 y * |molecularForce stdHarmonicU y 0|) volume := by
  have hF : ∀ y : Vec1, |molecularForce stdHarmonicU y 0| = ‖y - 0‖ := fun y ↦ by
    rw [molecularForce_stdHarmonicU y, PiLp.neg_apply, abs_neg]
    have hsq : ‖y - 0‖ ^ 2 = |y 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, PiLp.zero_apply, sub_zero,
        Real.norm_eq_abs]
    nlinarith [norm_nonneg (y - 0), abs_nonneg (y 0)]
  simp_rw [hF]
  have hF_cont : Continuous (fun y : Vec1 ↦ ‖y - 0‖) :=
    (continuous_id.sub continuous_const).norm
  refine (integrable_norm_sub_mul_gaussDensity μ 0).mono'
    (((differentiable_gaussDensity μ).continuous.mul
      (continuous_gaussianKernel_left_local 0)).mul hF_cont).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hp_nn : 0 ≤ gaussDensity μ y := gaussDensity_nonneg μ y
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp_nn (gaussianKernel_pos 1 0 y).le)
    (norm_nonneg _))]
  exact mul_kernel_coord_le hp_nn (gaussianKernel_le_one_local 0 y) (norm_nonneg _) le_rfl

end GaussianModelHelpers

section HeadlineWitnesses

/-- Non-vacuity witness instantiating `driftingScoreIdentity` (`thm:main`) on `stdBoltz`. -/
theorem driftingScoreIdentity_nonvacuous (x : EuclideanSpace ℝ (Fin 1)) :
    populationAttraction (gaussianKernel 1) stdBoltz x =
      ((1 : ℝ) ^ 2) • ∫ y,
        (stdBoltz y * normalizedKernelWeight (gaussianKernel 1) stdBoltz x y) •
          gradient (fun z ↦ Real.log (stdBoltz z)) y :=
  driftingScoreIdentity one_ne_zero (differentiable_gaussDensity 0) (gaussDensity_nonneg 0) x
    (kernelPartition_gaussDensity_pos 0 x).ne' (gaussDensity_hbot 0 x) (gaussDensity_htop 0 x)
    (gaussDensity_hint1 0 x) (gaussDensity_hint2 0 x)

/-- Non-vacuity witness instantiating `driftingForceIdentity` (`cor:decomposition`) on
`stdHarmonicU`. -/
theorem driftingForceIdentity_nonvacuous (x : EuclideanSpace ℝ (Fin 1)) :
    populationAttraction (gaussianKernel 1)
        (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi))) x =
      ((1 : ℝ) ^ 2) • ∫ y,
        (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) y *
          normalizedKernelWeight (gaussianKernel 1)
            (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi))) x y) •
          ((1 : ℝ)⁻¹ • molecularForce stdHarmonicU y) :=
  driftingForceIdentity one_ne_zero sqrt_two_pi_pos (differentiable_gaussU 0) x
    (kernelPartition_gaussDensity_pos 0 x).ne' (gaussDensity_hbot 0 x) (gaussDensity_htop 0 x)
    (gaussDensity_hint1 0 x) (gaussDensity_hint2 0 x)

/-- Non-vacuity witness instantiating `populationForceInterpAttraction_eq_add_boltzmannCorrection`
(`prop:omega-controls`) and `forceSubstitutedDriftingField_eq_decompose` (`eq:full-decompose`). -/
theorem populationForceInterpAttraction_nonvacuous
    (ω : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    populationForceInterpAttraction (gaussianKernel 1) shiftedData stdHarmonicU 1 1 ω x =
      populationAttraction (gaussianKernel 1) shiftedData x +
        (ω * (1 : ℝ) ^ 2) • ∫ y,
          (shiftedData y * normalizedKernelWeight (gaussianKernel 1) shiftedData x y) •
            gradient (fun z ↦
              Real.log (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) z /
                shiftedData z)) y ∧
    forceSubstitutedDriftingField (gaussianKernel 1)
        shiftedData stdBoltz stdHarmonicU 1 1 x =
      populationDriftingField (gaussianKernel 1) shiftedData stdBoltz x +
        ((1 : ℝ) ^ 2) • ∫ y,
          (shiftedData y * normalizedKernelWeight (gaussianKernel 1) shiftedData x y) •
            gradient (fun z ↦
              Real.log (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) z /
                shiftedData z)) y := by
  let e₀ : Vec1 := EuclideanSpace.single 0 1
  exact ⟨populationForceInterpAttraction_eq_add_boltzmannCorrection
      one_ne_zero (differentiable_gaussU 0) sqrt_two_pi_pos
      (differentiable_gaussDensity e₀) (gaussDensity_nonneg e₀)
      (kernelPartition_gaussDensity_pos e₀ x).ne'
      (gaussDensity_hbot e₀ x) (gaussDensity_htop e₀ x)
      (gaussDensity_hint1 e₀ x) (gaussDensity_hint2 e₀ x) (gaussDensity_hIntBoltz e₀ x),
    forceSubstitutedDriftingField_eq_decompose
      one_ne_zero (differentiable_gaussU 0) sqrt_two_pi_pos
      (differentiable_gaussDensity e₀) (gaussDensity_nonneg e₀)
      (kernelPartition_gaussDensity_pos e₀ x).ne'
      (gaussDensity_hbot e₀ x) (gaussDensity_htop e₀ x)
      (gaussDensity_hint1 e₀ x) (gaussDensity_hint2 e₀ x) (gaussDensity_hIntBoltz e₀ x)⟩

/-- Non-vacuity witness instantiating `forceAlignedWeights_bounds_of_hessian_bound`
(`prop:boltzmann-reweight`) on `stdHarmonicU`. -/
theorem forceAlignedWeights_bounds_nonvacuous (j : Fin 2) :
    let s : Finset (Fin 2) := Finset.univ
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 1]
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let Z : ℝ := Real.sqrt (2 * Real.pi)
    Real.exp (-2 * (|(1 : ℝ)| * 1 * 1 ^ 2 / (2 * |(1 : ℝ)|))) *
        ((gaussianKernel 1 x (y j) * (boltzmannDensity stdHarmonicU 1 Z (y j)) ^ (1 : ℝ)) /
          ∑ i ∈ s, gaussianKernel 1 x (y i) *
            (boltzmannDensity stdHarmonicU 1 Z (y i)) ^ (1 : ℝ)) ≤
      forceAlignedWeights s (fun i ↦ forceAlignedLogits stdHarmonicU 1 1 1 x (y i)) j ∧
    forceAlignedWeights s (fun i ↦ forceAlignedLogits stdHarmonicU 1 1 1 x (y i)) j ≤
      Real.exp (2 * (|(1 : ℝ)| * 1 * 1 ^ 2 / (2 * |(1 : ℝ)|))) *
        ((gaussianKernel 1 x (y j) * (boltzmannDensity stdHarmonicU 1 Z (y j)) ^ (1 : ℝ)) /
          ∑ i ∈ s, gaussianKernel 1 x (y i) *
            (boltzmannDensity stdHarmonicU 1 Z (y i)) ^ (1 : ℝ)) := by
  intro s y x Z
  refine forceAlignedWeights_bounds_of_hessian_bound contDiff_stdHarmonicU sqrt_two_pi_pos
    1 1 1 1 1 zero_le_one zero_le_one s x y ?_ (fun _ _ _ _ ↦
      opNorm_iteratedFDeriv_two_stdHarmonicU _) (Finset.mem_univ j)
  intro i _
  fin_cases i
  · simp [x, y]
  · change ‖(0 : Vec1) - EuclideanSpace.single 0 (1 : ℝ)‖ ≤ 1
    have hsq : ‖(0 : Vec1) - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 = 1 := by
      rw [zero_sub, norm_neg, norm_sq_single_zero]
    nlinarith [norm_nonneg ((0 : Vec1) - EuclideanSpace.single 0 (1 : ℝ))]

/-- Non-vacuity witness instantiating `exists_forceSubstitutedDriftingField_at_data_ne_zero`
(`prop:equilibrium`, Part (a)) for `p_data = shiftedData` and `U = stdHarmonicU`. -/
theorem exists_forceSubstitutedDriftingField_at_data_ne_zero_nonvacuous :
    ∃ x : EuclideanSpace ℝ (Fin 1),
      forceSubstitutedDriftingField (gaussianKernel 1)
        shiftedData shiftedData stdHarmonicU 1 1 x ≠ 0 := by
  let e₀ : Vec1 := EuclideanSpace.single 0 1
  have hgrad :
      (fun y : Vec1 ↦ shiftedData y •
        gradient (fun z ↦
          Real.log (boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) z /
            shiftedData z)) y) =
        fun y : Vec1 ↦ shiftedData y • (-e₀) :=
    funext fun y ↦ by rw [gradient_log_stdBoltz_div_shiftedData y]
  exact exists_forceSubstitutedDriftingField_at_data_ne_zero
    one_ne_zero (differentiable_gaussU 0) sqrt_two_pi_pos
    (differentiable_gaussDensity e₀) (gaussDensity_pos e₀)
    (integral_gaussDensity e₀) (integral_gaussDensity 0) shiftedData_ne_stdBoltz
    (gaussDensity_hbot e₀) (gaussDensity_htop e₀)
    (fun x ↦ gaussDensity_hint1 e₀ x) (fun x ↦ gaussDensity_hint2 e₀ x)
    (fun x ↦ gaussDensity_hIntBoltz e₀ x)
    (by rw [hgrad]; exact (differentiable_gaussDensity e₀).continuous.smul continuous_const)
    (by rw [hgrad]; exact (integrable_gaussDensity e₀).smul_const (-e₀))

/-- Non-vacuity witness instantiating `equilibrium_at_boltzmann_iff_of_harmonic`
(`prop:equilibrium`, Part (b)) for `p_data = shiftedData` and `U = stdHarmonicU`. -/
theorem equilibrium_at_boltzmann_iff_nonvacuous :
    ¬ ∀ x : EuclideanSpace ℝ (Fin 1),
      forceSubstitutedDriftingField (gaussianKernel 1)
        shiftedData stdBoltz stdHarmonicU 1 1 x = 0 := by
  let e₀ : Vec1 := EuclideanSpace.single 0 1
  have hU_eq : (fun z : Vec1 ↦ (1 / 2 : ℝ) * 1 * ‖z - 0‖ ^ 2 + 0) = stdHarmonicU :=
    funext fun z ↦ by simp only [stdHarmonicU, mul_one]
  have hiff := equilibrium_at_boltzmann_iff_of_harmonic (p_data := shiftedData)
    (0 : Vec1) one_ne_zero one_ne_zero one_ne_zero sqrt_two_pi_pos
    (differentiable_gaussDensity e₀).continuous (gaussDensity_pos e₀) (integral_gaussDensity e₀)
    (by rw [hU_eq]; exact integral_gaussDensity 0)
    (fun x i y ↦ by rw [hU_eq]; exact gaussDensity_hbot 0 x i y)
    (fun x i y ↦ by rw [hU_eq]; exact gaussDensity_htop 0 x i y)
    (fun x ↦ by rw [hU_eq]; exact gaussDensity_hint1 0 x)
    (fun x ↦ by rw [hU_eq]; exact gaussDensity_hint2 0 x)
  rw [hU_eq, ← stdBoltz_def] at hiff
  exact mt hiff.mp shiftedData_ne_stdBoltz

/-- Non-vacuity witness instantiating
`equilibrium_at_boltzmann_iff_of_strictAnti_force_monotone_ratio` (`prop:equilibrium`, Part (b))
for `p_data = shiftedData` and `U = stdHarmonicU`. -/
theorem equilibrium_at_boltzmann_iff_strictAnti_nonvacuous :
    ¬ ∀ x : EuclideanSpace ℝ (Fin 1),
      forceSubstitutedDriftingField (gaussianKernel 1)
        shiftedData stdBoltz stdHarmonicU 1 1 x = 0 := by
  let e₀ : Vec1 := EuclideanSpace.single 0 1
  have hF_eq : molecularForce stdHarmonicU = fun y : Vec1 ↦ -y :=
    funext molecularForce_stdHarmonicU
  have hF_cont : Continuous (molecularForce stdHarmonicU) := by
    rw [hF_eq]; exact continuous_neg
  have hF_anti : StrictAnti (fun t : ℝ ↦ molecularForce stdHarmonicU (WithLp.toLp 2 ![t]) 0) := by
    have h1d : (fun t : ℝ ↦ molecularForce stdHarmonicU (WithLp.toLp 2 ![t]) 0) =
        fun t : ℝ ↦ -t := funext fun t ↦ by
      rw [hF_eq, PiLp.neg_apply]; rfl
    rw [h1d]; exact fun _ _ hab ↦ neg_lt_neg hab
  have hratio_mono :
      Monotone (fun t : ℝ ↦
        shiftedData (WithLp.toLp 2 ![t]) /
          boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) (WithLp.toLp 2 ![t])) := by
    have hratio_eq :
        (fun t : ℝ ↦
          shiftedData (WithLp.toLp 2 ![t]) /
            boltzmannDensity stdHarmonicU 1 (Real.sqrt (2 * Real.pi)) (WithLp.toLp 2 ![t])) =
          fun t : ℝ ↦ Real.exp (t - 1 / 2) := funext fun t ↦ by
      have hn1 : ‖WithLp.toLp 2 ![t] - e₀‖ ^ 2 = (t - 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
        simp [e₀, Real.norm_eq_abs]
      have hn0 : ‖WithLp.toLp 2 ![t] - (0 : Vec1)‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
        simp [Real.norm_eq_abs]
      change ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((1 / 2 : ℝ) * ‖WithLp.toLp 2 ![t] - e₀‖ ^ 2 + 0) / 1)) /
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((1 / 2 : ℝ) * ‖WithLp.toLp 2 ![t] - (0 : Vec1)‖ ^ 2 + 0) / 1)) =
        Real.exp (t - 1 / 2)
      rw [hn1, hn0, mul_div_mul_left _ _ (inv_ne_zero sqrt_two_pi_pos.ne'), div_one, div_one,
        ← Real.exp_sub]
      congr 1; ring
    rw [hratio_eq]
    exact fun a b hab ↦ Real.exp_le_exp.mpr (sub_le_sub_right hab _)
  have hiff := equilibrium_at_boltzmann_iff_of_strictAnti_force_monotone_ratio
    (p_data := shiftedData) (U := stdHarmonicU)
    one_ne_zero one_ne_zero sqrt_two_pi_pos (differentiable_gaussU 0) hF_cont hF_anti
    (differentiable_gaussDensity e₀).continuous (gaussDensity_pos e₀)
    (integral_gaussDensity e₀) (integral_gaussDensity 0) (Or.inl hratio_mono)
    (integrable_gaussDensity_mul_kernel_mul_abs_force e₀)
    (integrable_gaussDensity_mul_kernel_mul_abs_force 0)
    (gaussDensity_hbot 0) (gaussDensity_htop 0)
    (gaussDensity_hint1 0) (gaussDensity_hint2 0)
  rw [← stdBoltz_def] at hiff
  exact mt hiff.mp shiftedData_ne_stdBoltz

/-- Non-vacuity witness instantiating `energyReweightedPopulationAttraction_eq_tiltedAttraction`
(`rem:approx-equilibrium`) on `shiftedData` and `stdHarmonicU` with `γ = 1 / 2`. -/
theorem tiltedBoltzmannDensity_nonvacuous (x : EuclideanSpace ℝ (Fin 1)) :
    (∫ y, ((shiftedData y *
        Real.exp (energyReweightedLogits stdHarmonicU 1 1 (1 / 2) x y)) /
      ∫ z, shiftedData z *
        Real.exp (energyReweightedLogits stdHarmonicU 1 1 (1 / 2) x z)) • (y - x)) =
    populationAttraction (gaussianKernel 1)
      (tiltedBoltzmannDensity shiftedData stdHarmonicU 1 (Real.sqrt (2 * Real.pi))
        (1 / 2) 1) x :=
  energyReweightedPopulationAttraction_eq_tiltedAttraction
    shiftedData stdHarmonicU sqrt_two_pi_pos one_ne_zero 1 1 (1 / 2) x

end HeadlineWitnesses

end Papers.arxiv_2603_05527
