module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Score-Based VAMP with Fisher-Information-Based Onsager Correction", arXiv:2601.07095 (v1),
   https://arxiv.org/abs/2601.07095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07095.OnsagerDerivation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# $N$-Dimensional and Conditional de Bruijn and I–MMSE Identities (`arXiv:2601.07095v1`)

Formalizes the general $N$-dimensional Euclidean heat equation and unconditional de Bruijn
identity (Section III-C7, `\eqref{eq:de_Bruijins}`, `main.tex`
lines 760–800) for Tadashi Wadayama and Takumi Takahashi, *"Score-Based VAMP with
Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`), strictly under standard Lean
axioms (`0` megatheorems). Conditional-on-$Y$ AWGN mutual information, de Bruijn, and I–MMSE
identities are built on top of this module in `Papers.arxiv_2601_07095.ConditionalDeBruijn`.

## Main declarations

- **Heat equation bounds & integrability**: `dbContinuous_gaussKernel_uncurry`,
  `dbIntegrable_gaussKernel`, `dbHasGrad_smoothed_one`, `dbAbs_log_smoothed_le_linear`,
  `dbIntegrable_norm_sq_mul_smoothed`, `integrable_mul_log_condSmoothedJointDensity_one`,
  `hasDerivAt_condSmoothedJointDensity_one_var`.
- **Unconditional $N$-dimensional Euclidean de Bruijn identity**:
  `hasDerivAt_shannonDiffEntropy_condSmoothed_one`.

## Source correspondence

- `main.tex`:
  - Section III-C7 (`\eqref{eq:de_Bruijins}`, lines 760–800):
    `integrable_mul_log_condSmoothedJointDensity_one`,
    `hasDerivAt_condSmoothedJointDensity_one_var`,
    `hasDerivAt_shannonDiffEntropy_condSmoothed_one`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2601_07095

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### 1. Gaussian Kernel Envelopes, Moment Integrability, and Heat Equation -/

section HeatAndEntropyBounds

private lemma dbMulExpNegLeOne (u : ℝ) : u * Real.exp (-u) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u))
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private noncomputable def dbDomConst (N : ℕ) (v₁ v₂ : ℝ) : ℝ :=
  (4 / v₁ + ((N : ℝ) + 1) / v₁ + 1) * (2 * v₂ / v₁) ^ ((N : ℝ) / 2)

private lemma dbDomConst_pos {N : ℕ} {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    0 < dbDomConst N v₁ v₂ := by
  unfold dbDomConst; positivity

private noncomputable def dbUnifBound (N : ℕ) (v₁ v₂ : ℝ) : ℝ :=
  dbDomConst N v₁ v₂ * (2 * Real.pi * (2 * v₂)) ^ (-(N : ℝ) / 2)

private noncomputable def dbLogDomConst {N : ℕ} (μX : Measure (Euc N)) (v₁ v₂ : ℝ) : ℝ :=
  |Real.log ((2 * Real.pi * v₁) ^ (-(N : ℝ) / 2))| +
    |Real.log ((2 * Real.pi * v₂) ^ (-(N : ℝ) / 2))| +
    (1 + 2 * ∫ x : Euc N, ‖x‖ ^ 2 ∂μX) / v₁ + 2

private lemma dbLogDomConst_nonneg {N : ℕ} (μX : Measure (Euc N)) {v₁ : ℝ} (hv₁ : 0 < v₁)
    (v₂ : ℝ) : 0 ≤ dbLogDomConst μX v₁ v₂ := by
  dsimp only [dbLogDomConst]
  have hm2 : 0 ≤ ∫ x : Euc N, ‖x‖ ^ 2 ∂μX := integral_nonneg fun _ ↦ sq_nonneg _
  positivity

private lemma dbGaussKernel_le_const {N : ℕ} {v : ℝ} (hv : 0 < v) (u x : Euc N) :
    gaussKernel N v u x ≤ (2 * Real.pi * v) ^ (-(N : ℝ) / 2) := by
  rw [gaussKernel_of_pos hv]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)).trans_eq (mul_one _)

private lemma dbGaussKernel_dom_le {N : ℕ} {v₁ v₂ v : ℝ} (hv₁ : 0 < v₁) (h1 : v₁ ≤ v)
    (h2 : v ≤ v₂) (u x : Euc N) :
    (‖u - x‖ ^ 2 / v ^ 2 + ((N : ℝ) + 1) / v + 1) * gaussKernel N v u x ≤
      dbDomConst N v₁ v₂ * gaussKernel N (2 * v₂) u x := by
  have hv : 0 < v := hv₁.trans_le h1
  have hv₂ : 0 < v₂ := hv.trans_le h2
  have h2v₂ : 0 < 2 * v₂ := by positivity
  set z := ‖u - x‖ ^ 2
  have hexp_le : ∀ c : ℝ, 0 < c → c ≤ 4 * v₂ →
      Real.exp (-z / c) ≤ Real.exp (-z / (4 * v₂)) := fun c hc hle ↦
    Real.exp_le_exp.mpr (by rw [neg_div, neg_div, neg_le_neg_iff]
                            exact div_le_div_of_nonneg_left (sq_nonneg _) hc hle)
  have h_sq : z / v ^ 2 * Real.exp (-z / (2 * v)) ≤ (4 / v₁) * Real.exp (-z / (4 * v₂)) := by
    rw [show z / v ^ 2 * Real.exp (-z / (2 * v)) =
        (4 / v) * ((z / (4 * v)) * Real.exp (-(z / (4 * v)))) * Real.exp (-z / (4 * v)) by
      rw [show -z / (2 * v) = -(z / (4 * v)) + (-z / (4 * v)) by ring, Real.exp_add]
      field_simp [hv.ne']]
    exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hv₁ h1)
      (dbMulExpNegLeOne (z / (4 * v))) (by positivity) (by positivity))
      (hexp_le _ (by positivity) (by linarith)) (Real.exp_pos _).le (by positivity)).trans_eq
      (by ring)
  have h_cst : (((N : ℝ) + 1) / v + 1) * Real.exp (-z / (2 * v)) ≤
      (((N : ℝ) + 1) / v₁ + 1) * Real.exp (-z / (4 * v₂)) :=
    mul_le_mul (add_le_add (div_le_div_of_nonneg_left (by positivity) hv₁ h1) le_rfl)
      (hexp_le _ (by positivity) (by linarith)) (Real.exp_pos _).le (by positivity)
  have h_sum : (z / v ^ 2 + ((N : ℝ) + 1) / v + 1) * Real.exp (-z / (2 * v)) ≤
      (4 / v₁ + ((N : ℝ) + 1) / v₁ + 1) * Real.exp (-z / (4 * v₂)) := by
    rw [show (z / v ^ 2 + ((N : ℝ) + 1) / v + 1) * Real.exp (-z / (2 * v)) =
        z / v ^ 2 * Real.exp (-z / (2 * v)) +
          (((N : ℝ) + 1) / v + 1) * Real.exp (-z / (2 * v)) by ring]
    exact (add_le_add h_sq h_cst).trans_eq (by ring)
  have h_pref_le : (2 * Real.pi * v) ^ (-(N : ℝ) / 2) ≤ (2 * Real.pi * v₁) ^ (-(N : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) two_pos.le)
  have h_pref : (2 * Real.pi * v₁) ^ (-(N : ℝ) / 2) =
      (2 * v₂ / v₁) ^ ((N : ℝ) / 2) * (2 * Real.pi * (2 * v₂)) ^ (-(N : ℝ) / 2) := by
    have hmul : 2 * Real.pi * (2 * v₂) = (2 * v₂ / v₁) * (2 * Real.pi * v₁) := by
      field_simp [hv₁.ne']
    have h1 : (2 * Real.pi * (2 * v₂)) ^ (-(N : ℝ) / 2) =
        (2 * v₂ / v₁) ^ (-((N : ℝ) / 2)) * (2 * Real.pi * v₁) ^ (-((N : ℝ) / 2)) := by
      rw [hmul, show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    rw [h1, ← mul_assoc, ← Real.rpow_add (by positivity) ((N : ℝ) / 2) (-((N : ℝ) / 2)),
      add_neg_cancel, Real.rpow_zero, one_mul, show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring]
  rw [gaussKernel_of_pos hv, gaussKernel_of_pos h2v₂,
    show -z / (2 * (2 * v₂)) = -z / (4 * v₂) by ring, mul_left_comm]
  exact (mul_le_mul h_pref_le h_sum (by positivity) (by positivity)).trans_eq
    (by rw [h_pref, dbDomConst]; ring)

private lemma dbContinuous_gaussKernel_right {N : ℕ} (v : ℝ) (u : Euc N) :
    Continuous (fun x ↦ gaussKernel N v u x) := by
  simp only [gaussKernel_def]
  exact (contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
    (continuous_const.sub continuous_id)

lemma dbContinuous_gaussKernel_uncurry {N : ℕ} (v : ℝ) :
    Continuous (fun q : Euc N × Euc N ↦ gaussKernel N v q.1 q.2) := by
  simp only [gaussKernel_def]
  exact (contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
    (continuous_fst.sub continuous_snd)

lemma dbIntegrable_gaussKernel {N : ℕ} (μX : Measure (Euc N)) [IsFiniteMeasure μX]
    {v : ℝ} (hv : 0 < v) (u : Euc N) :
    Integrable (fun x ↦ gaussKernel N v u x) μX :=
  (integrable_const ((2 * Real.pi * v) ^ (-(N : ℝ) / 2))).mono'
    (dbContinuous_gaussKernel_right v u).aestronglyMeasurable
    (ae_of_all μX fun x ↦ (Real.norm_of_nonneg (gaussKernel_nonneg v u x)).trans_le
      (dbGaussKernel_le_const hv u x))

private lemma dbContinuous_smoothed_one {N : ℕ} (μX : Measure (Euc N)) [IsFiniteMeasure μX]
    {v : ℝ} (hv : 0 < v) : Continuous (condSmoothedJointDensity μX (fun _ ↦ 1) v) := by
  rw [show condSmoothedJointDensity μX (fun _ ↦ 1) v = fun w ↦ ∫ x, gaussKernel N v w x ∂μX by
    funext w; simp [condSmoothedJointDensity_apply]]
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : Euc N ↦ (2 * Real.pi * v) ^ (-(N : ℝ) / 2))
    (Eventually.of_forall fun w ↦ (dbIntegrable_gaussKernel μX hv w).aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ ae_of_all μX fun x ↦
      (Real.norm_of_nonneg (gaussKernel_nonneg v w x)).trans_le (dbGaussKernel_le_const hv w x))
    (integrable_const _)
    (ae_of_all μX fun x ↦ ?_)
  have hcont : Continuous (fun w : Euc N ↦ gaussKernel N v w x) := by
    simp only [gaussKernel_def]
    exact (contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
      (continuous_id.sub continuous_const)
  exact hcont.tendsto u

lemma dbHasGrad_smoothed_one {N : ℕ} (μX : Measure (Euc N)) [IsFiniteMeasure μX]
    {v : ℝ} (hv : 0 < v) (u : Euc N) :
    HasGradientAt (condSmoothedJointDensity μX (fun _ ↦ 1) v)
      (∫ x, gradient (fun z ↦ gaussKernel N v z x) u ∂μX) u := by
  simpa only [one_smul] using hasGradientAt_condSmoothedJointDensity μX
    (lik := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) ⟨1, fun _ ↦ le_rfl⟩ hv u

private lemma dbContinuous_grad_smoothed_one {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {v : ℝ} (hv : 0 < v) :
    Continuous (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v)) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasFDerivAt_gradient_condSmoothedJointDensity_one μX hv u).continuousAt

private lemma dbDiv_sq_le_dom_form {N : ℕ} {v : ℝ} (hv : 0 < v) {z : ℝ} (hz : 0 ≤ z) :
    |z / v ^ 2 - (N : ℝ) / v| ≤ z / v ^ 2 + ((N : ℝ) + 1) / v + 1 := by
  have hnn : 0 ≤ z / v ^ 2 := by positivity
  have h2 : 0 ≤ (N : ℝ) / v := by positivity
  have h1 : (N : ℝ) / v ≤ ((N : ℝ) + 1) / v + 1 := by
    have : 0 ≤ 1 / v + 1 := by positivity
    linarith [show ((N : ℝ) + 1) / v = (N : ℝ) / v + 1 / v by ring]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn, abs_of_nonneg h2]; linarith)

private lemma dbContinuous_vecDiv_grad_smoothed_one {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {v : ℝ} (hv : 0 < v) :
    Continuous (vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v))) := by
  rw [show vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v)) =
      fun u ↦ ∫ x, (‖u - x‖ ^ 2 / v ^ 2 - (N : ℝ) / v) * gaussKernel N v u x ∂μX from
    funext (vecDiv_gradient_condSmoothedJointDensity_one μX hv)]
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : Euc N ↦ dbUnifBound N v v)
    (Eventually.of_forall fun u ↦
      ((((continuous_const.sub continuous_id).norm.pow 2).div_const (v ^ 2)).sub
        continuous_const).mul (dbContinuous_gaussKernel_right v u) |>.aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ae_of_all μX fun x ↦ ?_)
    (integrable_const _)
    (ae_of_all μX fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg v u x)]
    exact ((mul_le_mul_of_nonneg_right (dbDiv_sq_le_dom_form hv (sq_nonneg _))
      (gaussKernel_nonneg v u x)).trans (dbGaussKernel_dom_le hv le_rfl le_rfl u x)).trans
      (mul_le_mul_of_nonneg_left (dbGaussKernel_le_const (by positivity) u x)
        (dbDomConst_pos hv hv).le)
  · have hcont : Continuous
        (fun u : Euc N ↦ (‖u - x‖ ^ 2 / v ^ 2 - (N : ℝ) / v) * gaussKernel N v u x) := by
      simp only [gaussKernel_def]
      exact ((((continuous_id.sub continuous_const).norm.pow 2).div_const (v ^ 2)).sub
        continuous_const).mul ((contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
        (continuous_id.sub continuous_const))
    exact hcont.tendsto u₀

private lemma dbAbs_grad_apply_smoothed_one_le {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {v : ℝ} (hv : 0 < v) (u : Euc N) (i : Fin N) :
    |gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v) u i| ≤
      dbDomConst N v v * condSmoothedJointDensity μX (fun _ ↦ 1) (2 * v) u := by
  have hg := dbHasGrad_smoothed_one μX hv u
  have hpi : Integrable (fun x ↦ gradient (fun z ↦ gaussKernel N v z x) u) μX := by
    have hm : Measurable (fun x ↦ gradient (fun z ↦ gaussKernel N v z x) u) := by
      simp_rw [(hasGradientAt_gaussKernel hv u _).gradient]
      exact (((dbContinuous_gaussKernel_right v u).div_const v).neg.measurable.smul
        (measurable_const.sub measurable_id))
    refine (integrable_const (dbUnifBound N v v)).mono' hm.aestronglyMeasurable
      (ae_of_all μX fun x ↦ ?_)
    rw [(hasGradientAt_gaussKernel hv u x).gradient, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_nonneg (gaussKernel_nonneg v u x), abs_of_pos hv,
      show gaussKernel N v u x / v * ‖u - x‖ = (‖u - x‖ / v) * gaussKernel N v u x by ring]
    have hle : ‖u - x‖ / v ≤ ‖u - x‖ ^ 2 / v ^ 2 + ((N : ℝ) + 1) / v + 1 := by
      nlinarith [div_pow ‖u - x‖ v 2, sq_nonneg (‖u - x‖ / v - 1 / 2),
        show (0 : ℝ) ≤ ((N : ℝ) + 1) / v by positivity]
    exact ((mul_le_mul_of_nonneg_right hle (gaussKernel_nonneg v u x)).trans
      (dbGaussKernel_dom_le hv le_rfl le_rfl u x)).trans
      (mul_le_mul_of_nonneg_left (dbGaussKernel_le_const (by positivity) u x)
        (dbDomConst_pos hv hv).le)
  let proj : Euc N →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin N ↦ ℝ) i
  have hcoord : gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v) u i =
      ∫ x, (gradient (fun z ↦ gaussKernel N v z x) u) i ∂μX := by
    rw [hg.gradient]
    exact ((proj.integral_comp_comm hpi).symm).trans rfl
  rw [hcoord]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((proj.integrable_comp hpi).abs)
    ((dbIntegrable_gaussKernel μX (by positivity : 0 < 2 * v) u).const_mul (dbDomConst N v v))
    fun x ↦ ?_).trans_eq ?_)
  · have hna : |gradient (fun z ↦ gaussKernel N v z x) u i| ≤
        ‖gradient (fun z ↦ gaussKernel N v z x) u‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (fun z ↦ gaussKernel N v z x) u) i
    refine hna.trans ?_
    rw [(hasGradientAt_gaussKernel hv u x).gradient, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_nonneg (gaussKernel_nonneg v u x), abs_of_pos hv,
      show gaussKernel N v u x / v * ‖u - x‖ = (‖u - x‖ / v) * gaussKernel N v u x by ring]
    have hle : ‖u - x‖ / v ≤ ‖u - x‖ ^ 2 / v ^ 2 + ((N : ℝ) + 1) / v + 1 := by
      nlinarith [div_pow ‖u - x‖ v 2, sq_nonneg (‖u - x‖ / v - 1 / 2),
        show (0 : ℝ) ≤ ((N : ℝ) + 1) / v by positivity]
    exact (mul_le_mul_of_nonneg_right hle (gaussKernel_nonneg v u x)).trans
      (dbGaussKernel_dom_le hv le_rfl le_rfl u x)
  · rw [integral_const_mul]
    simp [condSmoothedJointDensity_apply]

private lemma dbAbs_vecDiv_grad_smoothed_one_le {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {v₁ v₂ v : ℝ} (hv₁ : 0 < v₁) (h1 : v₁ ≤ v) (h2 : v ≤ v₂)
    (u : Euc N) :
    |vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v)) u| ≤
      dbDomConst N v₁ v₂ * condSmoothedJointDensity μX (fun _ ↦ 1) (2 * v₂) u := by
  have hv : 0 < v := hv₁.trans_le h1
  have hv₂ : 0 < v₂ := hv.trans_le h2
  rw [vecDiv_gradient_condSmoothedJointDensity_one μX hv u]
  have hint :
      Integrable (fun x ↦ (‖u - x‖ ^ 2 / v ^ 2 - (N : ℝ) / v) * gaussKernel N v u x) μX := by
    have hcont : Continuous
        (fun x : Euc N ↦ (‖u - x‖ ^ 2 / v ^ 2 - (N : ℝ) / v) * gaussKernel N v u x) :=
      ((((continuous_const.sub continuous_id).norm.pow 2).div_const (v ^ 2)).sub
        continuous_const).mul (dbContinuous_gaussKernel_right v u)
    refine (integrable_const (dbUnifBound N v₁ v₂)).mono' hcont.aestronglyMeasurable
      (ae_of_all μX fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg v u x)]
    exact ((mul_le_mul_of_nonneg_right (dbDiv_sq_le_dom_form hv (sq_nonneg _))
      (gaussKernel_nonneg v u x)).trans (dbGaussKernel_dom_le hv₁ h1 h2 u x)).trans
      (mul_le_mul_of_nonneg_left (dbGaussKernel_le_const (by positivity) u x)
        (dbDomConst_pos hv₁ hv₂).le)
  refine abs_integral_le_integral_abs.trans ((integral_mono hint.abs
    ((dbIntegrable_gaussKernel μX (by positivity : 0 < 2 * v₂) u).const_mul (dbDomConst N v₁ v₂))
    fun x ↦ ?_).trans_eq (by
      rw [integral_const_mul]
      simp [condSmoothedJointDensity_apply]))
  dsimp only; rw [abs_mul, abs_of_nonneg (gaussKernel_nonneg v u x)]
  exact (mul_le_mul_of_nonneg_right (dbDiv_sq_le_dom_form hv (sq_nonneg _))
    (gaussKernel_nonneg v u x)).trans (dbGaussKernel_dom_le hv₁ h1 h2 u x)

private lemma dbSmoothed_le_const {N : ℕ} (μX : Measure (Euc N)) [IsProbabilityMeasure μX]
    {v : ℝ} (hv : 0 < v) (u : Euc N) :
    condSmoothedJointDensity μX (fun _ ↦ 1) v u ≤ (2 * Real.pi * v) ^ (-(N : ℝ) / 2) := by
  rw [condSmoothedJointDensity_apply]
  refine (integral_mono
    ((dbIntegrable_gaussKernel μX hv u).congr (ae_of_all μX fun x ↦ (mul_one _).symm))
    (integrable_const _) fun x ↦ by
      rw [mul_one]; exact dbGaussKernel_le_const hv u x).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private lemma dbSmoothed_ge_exp {N : ℕ} (μX : Measure (Euc N)) [IsProbabilityMeasure μX]
    (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX) {v₁ v₂ v : ℝ} (hv₁ : 0 < v₁) (h1 : v₁ ≤ v)
    (h2 : v ≤ v₂) (u : Euc N) :
    (2 * Real.pi * v₂) ^ (-(N : ℝ) / 2) *
        Real.exp (-(‖u‖ ^ 2 + ∫ x : Euc N, ‖x‖ ^ 2 ∂μX) / v₁) ≤
      condSmoothedJointDensity μX (fun _ ↦ 1) v u := by
  have hv : 0 < v := hv₁.trans_le h1
  have hv₂ : 0 < v₂ := hv.trans_le h2
  have hexp_int : Integrable (fun x : Euc N ↦ Real.exp (-(‖u‖ ^ 2 + ‖x‖ ^ 2) / v₁)) μX :=
    (integrable_const (1 : ℝ)).mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      (ae_of_all μX fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hv₁.le)
  have hf_int : Integrable (fun x : Euc N ↦ -(‖u‖ ^ 2 + ‖x‖ ^ 2) / v₁) μX :=
    ((integrable_const (‖u‖ ^ 2)).add hm2).neg.div_const v₁
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μX fun _ ↦ Set.mem_univ _) hf_int (show Integrable (Real.exp ∘ _) μX from hexp_int)
  rw [integral_div, integral_neg, integral_add (integrable_const _) hm2, integral_const,
    probReal_univ, one_smul] at hjensen
  refine (mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg (by positivity) _)).trans ?_
  rw [← integral_const_mul, condSmoothedJointDensity_apply]
  refine integral_mono (hexp_int.const_mul _)
    ((dbIntegrable_gaussKernel μX hv u).congr (ae_of_all μX fun x ↦ (mul_one _).symm))
    fun x ↦ ?_
  rw [mul_one, gaussKernel_of_pos hv]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) two_pos.le))
    ?_ (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  have hnorm : ‖u - x‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖x‖ ^ 2) := by
    have htri := norm_sub_le u x
    have hnn : 0 ≤ (‖u‖ - ‖x‖) ^ 2 := sq_nonneg _
    have hle1 : ‖u - x‖ ^ 2 ≤ (‖u‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by linarith : 2 * v₁ ≤ 2 * v)).trans ((div_le_div_iff₀ (by positivity) hv₁).mpr (by
      nlinarith))

lemma dbAbs_log_smoothed_le_linear {N : ℕ} (μX : Measure (Euc N)) [IsProbabilityMeasure μX]
    (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX) {v₁ v₂ v : ℝ} (hv₁ : 0 < v₁) (h1 : v₁ ≤ v)
    (h2 : v ≤ v₂) (u : Euc N) :
    |Real.log (condSmoothedJointDensity μX (fun _ ↦ 1) v u)| ≤
      |Real.log ((2 * Real.pi * v₁) ^ (-(N : ℝ) / 2))| +
        |Real.log ((2 * Real.pi * v₂) ^ (-(N : ℝ) / 2))| +
        (‖u‖ ^ 2 + ∫ x : Euc N, ‖x‖ ^ 2 ∂μX) / v₁ := by
  have hv : 0 < v := hv₁.trans_le h1
  have hv₂ : 0 < v₂ := hv.trans_le h2
  set pval := condSmoothedJointDensity μX (fun _ ↦ 1) v u with hpval
  set c₁ := |Real.log ((2 * Real.pi * v₁) ^ (-(N : ℝ) / 2))|
  set c₂ := |Real.log ((2 * Real.pi * v₂) ^ (-(N : ℝ) / 2))|
  set m₂ := ∫ x : Euc N, ‖x‖ ^ 2 ∂μX
  have hc1_nn : 0 ≤ c₁ := abs_nonneg _
  have hc2_nn : 0 ≤ c₂ := abs_nonneg _
  have hm_nn : 0 ≤ (‖u‖ ^ 2 + m₂) / v₁ := by
    have : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  have hlog_ub : Real.log pval ≤ c₁ + c₂ + (‖u‖ ^ 2 + m₂) / v₁ := by
    have hle1 : Real.log pval ≤ c₁ :=
      (Real.log_le_log (condSmoothedJointDensity_one_pos μX hv u)
        ((dbSmoothed_le_const μX hv u).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
              two_pos.le)))).trans (le_abs_self _)
    linarith
  have hge := Real.log_le_log (by positivity) (dbSmoothed_ge_exp μX hm2 hv₁ h1 h2 u)
  rw [← hpval, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hge
  have hc2 : -c₂ ≤ Real.log ((2 * Real.pi * v₂) ^ (-((N : ℝ) / 2))) := by
    have hnorm : -(N : ℝ) / 2 = -((N : ℝ) / 2) := by ring
    dsimp only [c₂]
    rw [← hnorm]
    exact neg_abs_le _
  have hge' : Real.log ((2 * Real.pi * v₂) ^ (-((N : ℝ) / 2))) - (‖u‖ ^ 2 + m₂) / v₁ ≤
      Real.log pval := by
    refine le_trans (le_of_eq ?_) hge
    dsimp only [m₂]; ring
  have hlow : -(c₁ + c₂ + (‖u‖ ^ 2 + m₂) / v₁) ≤ Real.log pval := by linarith [hge', hc2, hc1_nn]
  exact abs_le.mpr ⟨hlow, hlog_ub⟩

private lemma dbAbs_log_smoothed_add_one_le {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v₁ v₂ v : ℝ} (hv₁ : 0 < v₁) (h1 : v₁ ≤ v) (h2 : v ≤ v₂) (u : Euc N) :
    |Real.log (condSmoothedJointDensity μX (fun _ ↦ 1) v u) + 1| ≤
      dbLogDomConst μX v₁ v₂ * (1 + ‖u‖ ^ 2) := by
  set pval := condSmoothedJointDensity μX (fun _ ↦ 1) v u
  set c₁ := |Real.log ((2 * Real.pi * v₁) ^ (-(N : ℝ) / 2))|
  set c₂ := |Real.log ((2 * Real.pi * v₂) ^ (-(N : ℝ) / 2))|
  set m₂ := ∫ x : Euc N, ‖x‖ ^ 2 ∂μX
  have hm2_nn : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have habs_log := dbAbs_log_smoothed_le_linear μX hm2 hv₁ h1 h2 u
  have hquad : (‖u‖ ^ 2 + m₂) / v₁ ≤ ((1 + 2 * m₂) / v₁) * (1 + ‖u‖ ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hv₁]
    nlinarith [sq_nonneg ‖u‖]
  have hc_le := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖u‖] : (1 : ℝ) ≤ 1 + ‖u‖ ^ 2)
    (by positivity : 0 ≤ c₁ + c₂ + 2)
  linarith [(abs_add_le (Real.log pval) 1).trans_eq (by simp : |Real.log pval| + |(1 : ℝ)| =
    |Real.log pval| + 1), show (c₁ + c₂ + 2) * (1 + ‖u‖ ^ 2) +
    ((1 + 2 * m₂) / v₁) * (1 + ‖u‖ ^ 2) = dbLogDomConst μX v₁ v₂ * (1 + ‖u‖ ^ 2) by
      dsimp only [dbLogDomConst, c₁, c₂, m₂]; ring]

lemma dbIntegrable_norm_sq_mul_smoothed {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v : ℝ} (hv : 0 < v) :
    Integrable (fun u : Euc N ↦ ‖u‖ ^ 2 * condSmoothedJointDensity μX (fun _ ↦ 1) v u) volume := by
  have hdom : Integrable (fun q : Euc N × Euc N ↦
      (2 * ‖q.1 - q.2‖ ^ 2 + 2 * ‖q.2‖ ^ 2) * gaussKernel N v q.1 q.2) (volume.prod μX) := by
    have hA : Integrable (fun q : Euc N × Euc N ↦
        ‖q.1 - q.2‖ ^ 2 * gaussKernel N v q.1 q.2) (volume.prod μX) := by
      refine (integrable_prod_iff' (((continuous_fst.sub continuous_snd).norm.pow 2).mul
        (dbContinuous_gaussKernel_uncurry v)).aestronglyMeasurable).mpr
        ⟨ae_of_all μX fun x ↦ ((integrable_norm_sq_mul_isotropicGaussianPDF v).comp_sub_right
          x).congr (ae_of_all _ fun u ↦ by simp only [gaussKernel_apply]; rfl), ?_⟩
      refine (integrable_const ((N : ℝ) * v)).congr (ae_of_all μX fun x ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
      have hnn : ∀ u, ‖‖u - x‖ ^ 2 * gaussKernel N v u x‖ =
          ‖u - x‖ ^ 2 * isotropicGaussianPDF v (u - x) := fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_nonneg v u x)),
          gaussKernel_apply]
      calc ((N : ℝ) * v)
          = ∫ z : Euc N, ‖z‖ ^ 2 * isotropicGaussianPDF v z := by
            rw [← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF hv,
              finrank_euclideanSpace, Fintype.card_fin]
        _ = ∫ u : Euc N, ‖u - x‖ ^ 2 * isotropicGaussianPDF v (u - x) :=
            (integral_sub_right_eq_self (fun z ↦ ‖z‖ ^ 2 * isotropicGaussianPDF v z) x).symm
        _ = ∫ u : Euc N, ‖‖u - x‖ ^ 2 * gaussKernel N v u x‖ :=
            integral_congr_ae (ae_of_all _ fun u ↦ (hnn u).symm)
    have hB : Integrable (fun q : Euc N × Euc N ↦
        ‖q.2‖ ^ 2 * gaussKernel N v q.1 q.2) (volume.prod μX) := by
      refine (integrable_prod_iff' (((continuous_snd.norm.pow 2).mul
        (dbContinuous_gaussKernel_uncurry v))).aestronglyMeasurable).mpr
        ⟨ae_of_all μX fun x ↦ ((integrable_isotropicGaussianPDF v).comp_sub_right x |>.const_mul
          (‖x‖ ^ 2)).congr (ae_of_all _ fun u ↦ by simp only [gaussKernel_apply]; rfl), ?_⟩
      refine hm2.congr (ae_of_all μX fun x ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.pow_apply]
      have hnn : ∀ u, ‖‖x‖ ^ 2 * gaussKernel N v u x‖ =
          ‖x‖ ^ 2 * isotropicGaussianPDF v (u - x) := fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_nonneg v u x)),
          gaussKernel_apply]
      calc ‖x‖ ^ 2
          = ‖x‖ ^ 2 * ∫ z : Euc N, isotropicGaussianPDF v z := by
            rw [integral_isotropicGaussianPDF hv, mul_one]
        _ = ∫ z : Euc N, ‖x‖ ^ 2 * isotropicGaussianPDF v z := (integral_const_mul _ _).symm
        _ = ∫ u : Euc N, ‖x‖ ^ 2 * isotropicGaussianPDF v (u - x) :=
            (integral_sub_right_eq_self (fun z ↦ ‖x‖ ^ 2 * isotropicGaussianPDF v z) x).symm
        _ = ∫ u : Euc N, ‖‖x‖ ^ 2 * gaussKernel N v u x‖ :=
            integral_congr_ae (ae_of_all _ fun u ↦ (hnn u).symm)
    exact ((hA.const_mul 2).add (hB.const_mul 2)).congr (ae_of_all _ fun q ↦ by
      simp only [Pi.add_apply]; ring)
  have hp_sm := dbContinuous_smoothed_one μX hv
  refine hdom.integral_prod_left.mono'
    ((continuous_norm.pow 2).mul hp_sm |>.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (condSmoothedJointDensity_one_pos μX hv u).le),
    condSmoothedJointDensity_apply, ← integral_const_mul]
  refine integral_mono (by
    refine (integrable_const (‖u‖ ^ 2 * (2 * Real.pi * v) ^ (-(N : ℝ) / 2))).mono'
      (((dbContinuous_gaussKernel_right v u).mul continuous_const).const_mul
        (‖u‖ ^ 2)).aestronglyMeasurable (ae_of_all μX fun x ↦ ?_)
    rw [mul_one, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_nonneg v u x))]
    exact mul_le_mul_of_nonneg_left (dbGaussKernel_le_const hv u x) (sq_nonneg _))
    (by
      refine (((integrable_const (4 * (‖u‖ ^ 2 + 1) * (2 * Real.pi * v) ^ (-(N : ℝ) / 2))).add
        (hm2.const_mul (6 * (2 * Real.pi * v) ^ (-(N : ℝ) / 2))))).mono' ?_
        (ae_of_all μX fun x ↦ ?_)
      · exact (((((continuous_const.sub continuous_id).norm.pow 2).const_mul 2).add
          ((continuous_norm.pow 2).const_mul 2)).mul
          (dbContinuous_gaussKernel_right v u)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussKernel_nonneg v u x))]
        have hsq : ‖u - x‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
          have htri := norm_sub_le u x
          have hnn : 0 ≤ (‖u‖ - ‖x‖) ^ 2 := sq_nonneg _
          have hle1 : ‖u - x‖ ^ 2 ≤ (‖u‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith
        have hk := dbGaussKernel_le_const hv u x
        have hh : 2 * ‖u - x‖ ^ 2 + 2 * ‖x‖ ^ 2 ≤ 4 * (‖u‖ ^ 2 + 1) + 6 * ‖x‖ ^ 2 := by linarith
        exact (mul_le_mul hh hk (gaussKernel_nonneg v u x) (by positivity)).trans_eq (by
          dsimp only [Pi.add_apply]; ring))
    fun x ↦ ?_
  rw [mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (gaussKernel_nonneg v u x)
  have htri : ‖u‖ ≤ ‖u - x‖ + ‖x‖ := by simpa using norm_add_le (u - x) x
  have hnn : 0 ≤ (‖u - x‖ - ‖x‖) ^ 2 := sq_nonneg _
  have hle1 : ‖u‖ ^ 2 ≤ (‖u - x‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  dsimp only
  nlinarith

private lemma dbIntegrable_one_add_norm_sq_mul_smoothed {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v : ℝ} (hv : 0 < v) :
    Integrable (fun u : Euc N ↦
      (1 + ‖u‖ ^ 2) * condSmoothedJointDensity μX (fun _ ↦ 1) v u) volume :=
  (((isProbabilityDensity_condSmoothedJointDensity_one μX hv).integrable).add
    (dbIntegrable_norm_sq_mul_smoothed μX hm2 hv)).congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Integrability of `u ↦ p(u) * Real.log (p u)` for the Gaussian-smoothed density
`p = condSmoothedJointDensity μX (fun _ ↦ 1) v` whenever `μX` has finite second moment and
`v > 0`. -/
theorem integrable_mul_log_condSmoothedJointDensity_one {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v : ℝ} (hv : 0 < v) :
    Integrable (fun u : Euc N ↦
      condSmoothedJointDensity μX (fun _ ↦ 1) v u *
        Real.log (condSmoothedJointDensity μX (fun _ ↦ 1) v u)) volume := by
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) v
  have hp_cont := dbContinuous_smoothed_one μX hv
  refine ((dbIntegrable_one_add_norm_sq_mul_smoothed μX hm2 hv).const_mul
    (dbLogDomConst μX v v + 1)).mono'
    ((hp_cont.mul (hp_cont.log fun u ↦ (condSmoothedJointDensity_one_pos μX hv u).ne')).measurable
      ).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hp_nn := (condSmoothedJointDensity_one_pos μX hv u).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
  have habs_add := dbAbs_log_smoothed_add_one_le μX hm2 hv le_rfl le_rfl u
  have habs_sub : |Real.log (p u)| ≤ |Real.log (p u) + 1| + 1 := by
    simpa using abs_sub (Real.log (p u) + 1) 1
  have hlog_le : |Real.log (p u)| ≤ (dbLogDomConst μX v v + 1) * (1 + ‖u‖ ^ 2) := by
    nlinarith [sq_nonneg ‖u‖]
  exact (mul_le_mul_of_nonneg_left hlog_le hp_nn).trans_eq (by ring)

private lemma dbHasDerivAt_gaussKernel_var {N : ℕ} {v : ℝ} (hv : 0 < v) (u x : Euc N) :
    HasDerivAt (fun s ↦ gaussKernel N s u x)
      ((1 / 2 : ℝ) * ((‖u - x‖ ^ 2 / v ^ 2 - (N : ℝ) / v) * gaussKernel N v u x)) v := by
  have h2πv : 0 < 2 * Real.pi * v := by positivity
  have hpre : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * s) ^ (-(N : ℝ) / 2))
      (-(N : ℝ) / (2 * v) * (2 * Real.pi * v) ^ (-(N : ℝ) / 2)) v := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) v := by
      simpa only [mul_one] using (hasDerivAt_id' v).const_mul (2 * Real.pi)
    refine (hlin.rpow_const (Or.inl h2πv.ne')).congr_deriv ?_
    rw [show -(N : ℝ) / 2 - 1 = (-(N : ℝ) / 2) - 1 by rfl,
      Real.rpow_sub h2πv, Real.rpow_one]
    field_simp [h2πv.ne', hv.ne', Real.pi_ne_zero]
  have harg : HasDerivAt (fun s : ℝ ↦ -‖u - x‖ ^ 2 / (2 * s))
      (‖u - x‖ ^ 2 / (2 * v ^ 2)) v :=
    ((hasDerivAt_const v (-‖u - x‖ ^ 2)).div
      (by simpa only [mul_one] using (hasDerivAt_id' v).const_mul 2)
      (by positivity)).congr_deriv (by field_simp [hv.ne']; ring)
  have hev : (fun s : ℝ ↦ (2 * Real.pi * s) ^ (-(N : ℝ) / 2) *
      Real.exp (-‖u - x‖ ^ 2 / (2 * s))) =ᶠ[nhds v] fun s ↦ gaussKernel N s u x := by
    filter_upwards [Ioi_mem_nhds hv] with s hs using (gaussKernel_of_pos hs u x).symm
  refine ((hpre.mul harg.exp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [gaussKernel_of_pos hv u x]; field_simp [hv.ne']; ring

/-- $N$-dimensional Euclidean heat equation for the Gaussian-smoothed density:
for any probability measure `μX`, `v > 0`, and `u`,
`∂/∂v (condSmoothedJointDensity μX (fun _ ↦ 1) v u) = (1/2) * vecDiv (gradient p) u`. -/
theorem hasDerivAt_condSmoothedJointDensity_one_var {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {v : ℝ} (hv : 0 < v) (u : Euc N) :
    HasDerivAt (fun s ↦ condSmoothedJointDensity μX (fun _ ↦ 1) s u)
      ((1 / 2 : ℝ) * vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v)) u) v := by
  let v₁ := v / 2; let v₂ := 2 * v
  have hv₁ : 0 < v₁ := by positivity
  have hv₂ : 0 < v₂ := by positivity
  have hs_nhds := Icc_mem_nhds (by dsimp [v₁]; linarith : v₁ < v)
    (by dsimp [v₂]; linarith : v < v₂)
  have hm_f : ∀ᶠ s in nhds v, AEStronglyMeasurable (fun x : Euc N ↦ gaussKernel N s u x) μX := by
    filter_upwards [Ioi_mem_nhds hv] with s hs
    exact (dbIntegrable_gaussKernel μX hs u).aestronglyMeasurable
  have hF' : Integrable
      (fun x : Euc N ↦ (1 / 2 : ℝ) * ((‖u - x‖ ^ 2 / v ^ 2 - (N : ℝ) / v) *
        gaussKernel N v u x)) μX := by
    refine (integrable_const (dbUnifBound N v₁ v₂ / 2)).mono'
      ((((((continuous_const.sub continuous_id).norm.pow 2).div_const (v ^ 2)).sub
        continuous_const).mul (dbContinuous_gaussKernel_right v u)).const_mul
        (1 / 2 : ℝ)).aestronglyMeasurable (ae_of_all μX fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_mul,
      abs_of_nonneg (gaussKernel_nonneg v u x)]
    have hdom := ((mul_le_mul_of_nonneg_right (dbDiv_sq_le_dom_form hv (sq_nonneg _))
      (gaussKernel_nonneg v u x)).trans (dbGaussKernel_dom_le hv₁ (by dsimp [v₁]; linarith)
      (by dsimp [v₂]; linarith) u x)).trans (mul_le_mul_of_nonneg_left
      (dbGaussKernel_le_const (by positivity) u x) (dbDomConst_pos hv₁ hv₂).le)
    rw [dbUnifBound]; linarith
  have hdom : ∀ x : Euc N, ∀ s : ℝ, s ∈ Set.Icc v₁ v₂ →
      ‖(1 / 2 : ℝ) * ((‖u - x‖ ^ 2 / s ^ 2 - (N : ℝ) / s) * gaussKernel N s u x)‖ ≤
        dbUnifBound N v₁ v₂ / 2 := fun x s hs ↦ by
    have hs_pos := hv₁.trans_le hs.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_mul,
      abs_of_nonneg (gaussKernel_nonneg s u x)]
    have hle := ((mul_le_mul_of_nonneg_right (dbDiv_sq_le_dom_form hs_pos (sq_nonneg _))
      (gaussKernel_nonneg s u x)).trans (dbGaussKernel_dom_le hv₁ hs.1 hs.2 u x)).trans
      (mul_le_mul_of_nonneg_left (dbGaussKernel_le_const (by positivity) u x)
        (dbDomConst_pos hv₁ hv₂).le)
    rw [dbUnifBound]; linarith
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hm_f
    (dbIntegrable_gaussKernel μX hv u) hF'.aestronglyMeasurable (ae_of_all μX hdom)
    (integrable_const _)
    (ae_of_all μX fun x s hs ↦ dbHasDerivAt_gaussKernel_var (hv₁.trans_le hs.1) u x)).2
  have heq : (fun s ↦ ∫ x, gaussKernel N s u x ∂μX) =
      fun s ↦ condSmoothedJointDensity μX (fun _ ↦ 1) s u := by
    ext s; simp [condSmoothedJointDensity_apply]
  rw [heq] at hd
  refine hd.congr_deriv ?_
  rw [integral_const_mul, vecDiv_gradient_condSmoothedJointDensity_one μX hv u]

end HeatAndEntropyBounds

/-! ### 2. $N$-Dimensional Integration by Parts and Euclidean de Bruijn Identity -/

section EuclideanDeBruijn

private lemma dbTendsto_one_add_sq_mul_smoothed_slice {n : ℕ} (μX : Measure (Euc (n + 1)))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc (n + 1) ↦ ‖x‖ ^ 2) μX)
    (i : Fin (n + 1)) (w : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ ↦ (1 + ‖WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t w)‖ ^ 2) *
        condSmoothedJointDensity μX (fun _ ↦ 1) σ
          (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t w)))
      atTop (nhds 0) ∧
    Tendsto (fun t : ℝ ↦ (1 + ‖WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t w)‖ ^ 2) *
        condSmoothedJointDensity μX (fun _ ↦ 1) σ
          (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t w)))
      atBot (nhds 0) := by
  let u : ℝ → Euc (n + 1) := fun t ↦ WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t w)
  have hcore : ∀ (l : Filter ℝ) [l.IsCountablyGenerated],
      (∀ x : Euc (n + 1), Tendsto (fun t : ℝ ↦ ‖u t - x‖ ^ 2 / (2 * σ)) l atTop) →
      Tendsto (fun t : ℝ ↦ (1 + ‖u t‖ ^ 2) *
        condSmoothedJointDensity μX (fun _ ↦ 1) σ (u t)) l (nhds 0) := by
    intro l _ hl
    have hpt_lim : ∀ x : Euc (n + 1),
        Tendsto (fun t : ℝ ↦ (1 + ‖u t‖ ^ 2) * gaussKernel (n + 1) σ (u t) x) l (nhds 0) := by
      intro x
      refine squeeze_zero (g := fun t : ℝ ↦ (2 * Real.pi * σ) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          ((1 + 2 * ‖x‖ ^ 2) * Real.exp (-(‖u t - x‖ ^ 2 / (2 * σ))) +
            4 * σ * ((‖u t - x‖ ^ 2 / (2 * σ)) * Real.exp (-(‖u t - x‖ ^ 2 / (2 * σ))))))
        (fun _ ↦ mul_nonneg (by positivity) (gaussKernel_nonneg σ _ x)) (fun t ↦ ?_) ?_
      · rw [gaussKernel_of_pos hσ, show -‖u t - x‖ ^ 2 / (2 * σ) = -(‖u t - x‖ ^ 2 / (2 * σ)) by
          ring, mul_left_comm]
        have hu2 : 1 + ‖u t‖ ^ 2 ≤ (1 + 2 * ‖x‖ ^ 2) + 4 * σ * (‖u t - x‖ ^ 2 / (2 * σ)) := by
          have hmul4 : 4 * σ * (‖u t - x‖ ^ 2 / (2 * σ)) = 2 * ‖u t - x‖ ^ 2 := by
            field_simp [hσ.ne']; ring
          rw [hmul4]
          have htri : ‖u t‖ ≤ ‖u t - x‖ + ‖x‖ := by simpa using norm_add_le (u t - x) x
          have hnn : 0 ≤ (‖u t - x‖ - ‖x‖) ^ 2 := sq_nonneg _
          have hle1 : ‖u t‖ ^ 2 ≤ (‖u t - x‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 (Real.exp_pos _).le)
          (by positivity)).trans_eq (by ring)
      · have h1 : Tendsto (fun z : ℝ ↦ z * Real.exp (-z)) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simpa [Function.comp_def] using
          ((((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
            (hl x)).const_mul (1 + 2 * ‖x‖ ^ 2)).add
            ((h1.comp (hl x)).const_mul (4 * σ))).const_mul
            ((2 * Real.pi * σ) ^ (-((n + 1 : ℕ) : ℝ) / 2))
    have hlim : Tendsto (fun t : ℝ ↦ ∫ x, (1 + ‖u t‖ ^ 2) *
          gaussKernel (n + 1) σ (u t) x ∂μX) l (nhds (∫ _ : Euc (n + 1), (0 : ℝ) ∂μX)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x : Euc (n + 1) ↦ (2 * Real.pi * σ) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          (1 + 2 * ‖x‖ ^ 2 + 4 * σ))
        (Eventually.of_forall fun t ↦
          ((dbIntegrable_gaussKernel μX hσ (u t)).const_mul (1 + ‖u t‖ ^ 2)).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ae_of_all μX fun x ↦ ?_)
        ((((integrable_const (1 : ℝ)).add (hm2.const_mul 2)).add
          (integrable_const (4 * σ))).const_mul _)
        (ae_of_all μX hpt_lim)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussKernel_nonneg σ (u t) x)),
        gaussKernel_of_pos hσ]
      have hexp1 : Real.exp (-‖u t - x‖ ^ 2 / (2 * σ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have h2z : 2 * ‖u t - x‖ ^ 2 * Real.exp (-‖u t - x‖ ^ 2 / (2 * σ)) ≤ 4 * σ := by
        rw [show 2 * ‖u t - x‖ ^ 2 * Real.exp (-‖u t - x‖ ^ 2 / (2 * σ)) =
            (4 * σ) * ((‖u t - x‖ ^ 2 / (2 * σ)) * Real.exp (-(‖u t - x‖ ^ 2 / (2 * σ)))) by
          field_simp [hσ.ne']; ring]
        exact mul_le_of_le_one_right (by positivity)
          (dbMulExpNegLeOne (‖u t - x‖ ^ 2 / (2 * σ)))
      have hu2 : 1 + ‖u t‖ ^ 2 ≤ (1 + 2 * ‖x‖ ^ 2) + 2 * ‖u t - x‖ ^ 2 := by
        have htri : ‖u t‖ ≤ ‖u t - x‖ + ‖x‖ := by simpa using norm_add_le (u t - x) x
        have hnn : 0 ≤ (‖u t - x‖ - ‖x‖) ^ 2 := sq_nonneg _
        have hle1 : ‖u t‖ ^ 2 ≤ (‖u t - x‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith
      have h1 := mul_le_mul_of_nonneg_right hu2 (Real.exp_pos (-‖u t - x‖ ^ 2 / (2 * σ))).le
      have hbound : (1 + ‖u t‖ ^ 2) * Real.exp (-‖u t - x‖ ^ 2 / (2 * σ)) ≤
          1 + 2 * ‖x‖ ^ 2 + 4 * σ := by
        linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 1 + 2 * ‖x‖ ^ 2) hexp1]
      exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq' (by ring)
    simp only [integral_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [integral_const_mul]
    have hsm : condSmoothedJointDensity μX (fun _ ↦ 1) σ (u t) =
        ∫ x, gaussKernel (n + 1) σ (u t) x ∂μX := by simp [condSmoothedJointDensity_apply]
    rw [hsm]
  have hlow : ∀ x : Euc (n + 1), ∀ t : ℝ,
      (t - x i) ^ 2 / (2 * σ) ≤ ‖u t - x‖ ^ 2 / (2 * σ) := fun x t ↦ by
    have hcoord := PiLp.norm_apply_le (u t - x) i
    simp only [PiLp.sub_apply, u, Fin.insertNth_apply_same, Real.norm_eq_abs] at hcoord
    exact div_le_div_of_nonneg_right (by nlinarith [sq_abs (t - x i), abs_nonneg (t - x i)])
      (by positivity)
  refine ⟨hcore atTop fun x ↦ tendsto_atTop_mono (hlow x) ?_,
      hcore atBot fun x ↦ tendsto_atTop_mono (hlow x) ?_⟩
  · exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (-(x i)) tendsto_id)).congr
      fun t ↦ by dsimp [Function.comp_def]; ring).atTop_div_const (by positivity)
  · exact (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_left atBot (x i) tendsto_neg_atBot_atTop)).congr
      fun t ↦ by dsimp [Function.comp_def]; ring).atTop_div_const (by positivity)

private lemma dbHessCoord_abs_le {n : ℕ} {v : ℝ} (hv : 0 < v) (u x : Euc (n + 1))
    (i : Fin (n + 1)) :
    |gaussKernel (n + 1) v u x / v ^ 2 * ((u - x) i) ^ 2 - gaussKernel (n + 1) v u x / v| ≤
      dbDomConst (n + 1) v v * gaussKernel (n + 1) (2 * v) u x := by
  have hcoord : ((u - x) i) ^ 2 ≤ ‖u - x‖ ^ 2 := by
    have := PiLp.norm_apply_le (u - x) i
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_abs ((u - x) i), abs_nonneg ((u - x) i)]
  have hgk_nn := gaussKernel_nonneg v u x
  have habs : |gaussKernel (n + 1) v u x / v ^ 2 * ((u - x) i) ^ 2 -
        gaussKernel (n + 1) v u x / v| ≤
      (‖u - x‖ ^ 2 / v ^ 2 + 1 / v) * gaussKernel (n + 1) v u x := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_nonneg hgk_nn, abs_of_pos (sq_pos_of_pos hv),
      abs_of_nonneg (sq_nonneg _), abs_div, abs_of_nonneg hgk_nn, abs_of_pos hv]
    have hmul : gaussKernel (n + 1) v u x / v ^ 2 * ((u - x) i) ^ 2 ≤
        gaussKernel (n + 1) v u x / v ^ 2 * ‖u - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hcoord (div_nonneg hgk_nn (sq_nonneg v))
    linarith [show (‖u - x‖ ^ 2 / v ^ 2 + 1 / v) * gaussKernel (n + 1) v u x =
      gaussKernel (n + 1) v u x / v ^ 2 * ‖u - x‖ ^ 2 + gaussKernel (n + 1) v u x / v by ring]
  have h1 : ‖u - x‖ ^ 2 / v ^ 2 + 1 / v ≤
      ‖u - x‖ ^ 2 / v ^ 2 + (((n + 1 : ℕ) : ℝ) + 1) / v + 1 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) / v + 1 := by positivity
    push_cast
    linarith [show ((n : ℝ) + 1 + 1) / v = (n : ℝ) / v + 1 / v + 1 / v by ring,
      show (0 : ℝ) ≤ 1 / v by positivity]
  exact (habs.trans (mul_le_mul_of_nonneg_right h1 hgk_nn)).trans (dbGaussKernel_dom_le hv le_rfl
    le_rfl u x)

private lemma dbHessCoord_integrable {n : ℕ} (μX : Measure (Euc (n + 1))) [IsFiniteMeasure μX]
    {v : ℝ} (hv : 0 < v) (u : Euc (n + 1)) (i : Fin (n + 1)) :
    Integrable (fun x : Euc (n + 1) ↦
      gaussKernel (n + 1) v u x / v ^ 2 * ((u - x) i) ^ 2 - gaussKernel (n + 1) v u x / v) μX := by
  let proj : Euc (n + 1) →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin (n + 1) ↦ ℝ) i
  refine (integrable_const (dbUnifBound (n + 1) v v)).mono'
    ((((dbContinuous_gaussKernel_right v u).div_const (v ^ 2)).mul
      ((proj.continuous.comp (continuous_const.sub continuous_id)).pow 2)).sub
      ((dbContinuous_gaussKernel_right v u).div_const v)).aestronglyMeasurable
    (ae_of_all μX fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (dbHessCoord_abs_le hv u x i).trans (mul_le_mul_of_nonneg_left
    (dbGaussKernel_le_const (by positivity) u x) (dbDomConst_pos hv hv).le)

private lemma dbIntegral_log_add_one_mul_vecDiv_grad_smoothed {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v : ℝ} (hv : 0 < v) :
    ∫ u : Euc N, (Real.log (condSmoothedJointDensity μX (fun _ ↦ 1) v u) + 1) *
        vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v)) u =
      -densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) v) := by
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) v
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hfish0 : densityFisherInfo p = 0 := by
      rw [densityFisherInfo_eq_integral_norm_scoreFn_sq]
      refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hs0 : scoreFn p u = 0 := Subsingleton.elim _ _
      rw [hs0, norm_zero, zero_pow two_ne_zero, zero_mul]
    have hdiv0 : ∀ u : Euc 0, vecDiv (gradient p) u = 0 := fun u ↦ by
      rw [vecDiv_eq_sum]; simp
    simp_rw [hdiv0, mul_zero, integral_zero, hfish0, neg_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h2v : 0 < 2 * v := by positivity
  have h_log_mul_int : Integrable (fun u : Euc (n + 1) ↦
      (Real.log (p u) + 1) * vecDiv (gradient p) u) volume := by
    refine ((dbIntegrable_one_add_norm_sq_mul_smoothed μX hm2 h2v).const_mul
      (dbLogDomConst μX v v * dbDomConst (n + 1) v v)).mono'
      ((((dbContinuous_smoothed_one μX hv).log
        fun u ↦ (condSmoothedJointDensity_one_pos μX hv u).ne').add continuous_const).mul
        (dbContinuous_vecDiv_grad_smoothed_one μX hv)).measurable.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (dbAbs_log_smoothed_add_one_le μX hm2 hv le_rfl le_rfl u)
      (dbAbs_vecDiv_grad_smoothed_one_le μX hv le_rfl le_rfl u) (abs_nonneg _)
      (mul_nonneg (dbLogDomConst_nonneg μX hv v) (by positivity))).trans_eq (by ring)
  have h_fish_int : Integrable (fun u : Euc (n + 1) ↦ ‖scoreFn p u‖ ^ 2 * p u) volume :=
    integrable_norm_scoreFn_sq_mul_condSmoothed_one μX hv
  have h_prod_int : Integrable (fun u : Euc (n + 1) ↦
      ‖scoreFn p u‖ ^ 2 * p u + (Real.log (p u) + 1) * vecDiv (gradient p) u) volume :=
    h_fish_int.add h_log_mul_int
  have h_coord_fun : ∀ u : Euc (n + 1),
      ‖scoreFn p u‖ ^ 2 * p u + (Real.log (p u) + 1) * vecDiv (gradient p) u =
      ∑ i : Fin (n + 1), ((gradient p u i) ^ 2 / p u +
        (Real.log (p u) + 1) * (fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i)) := by
    intro u
    have hp_pos := condSmoothedJointDensity_one_pos μX hv u
    have hp_grad := dbHasGrad_smoothed_one μX hv u
    have hnorm_sq : ‖scoreFn p u‖ ^ 2 * p u = ∑ i : Fin (n + 1), (gradient p u i) ^ 2 / p u := by
      rw [scoreFn_eq_inv_smul_gradient hp_grad.differentiableAt hp_pos, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, mul_pow, ← Finset.sum_div,
        show (p u)⁻¹ ^ 2 * ‖gradient p u‖ ^ 2 * p u = ‖gradient p u‖ ^ 2 / p u by
          field_simp [hp_pos.ne'], PiLp.norm_sq_eq_of_L2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, vecDiv_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h_coord_int : ∀ i : Fin (n + 1), Integrable (fun u : Euc (n + 1) ↦
      (gradient p u i) ^ 2 / p u +
        (Real.log (p u) + 1) * (fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i)) volume := by
    intro i
    let proj : Euc (n + 1) →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin (n + 1) ↦ ℝ) i
    have h1 : Integrable (fun u : Euc (n + 1) ↦ (gradient p u i) ^ 2 / p u) volume := by
      refine h_fish_int.mono'
        (((proj.continuous.comp (dbContinuous_grad_smoothed_one μX hv)).pow 2).div
          (dbContinuous_smoothed_one μX hv)
          (fun u ↦ (condSmoothedJointDensity_one_pos μX hv u).ne')).measurable.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      have hp_pos := condSmoothedJointDensity_one_pos μX hv u
      have hp_grad := dbHasGrad_smoothed_one μX hv u
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hp_pos.le),
        scoreFn_eq_inv_smul_gradient hp_grad.differentiableAt hp_pos, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, mul_pow,
        show (p u)⁻¹ ^ 2 * ‖gradient p u‖ ^ 2 * p u = ‖gradient p u‖ ^ 2 / p u by
          field_simp [hp_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      have hna := PiLp.norm_apply_le (gradient p u) i
      rw [Real.norm_eq_abs] at hna
      nlinarith [sq_abs (gradient p u i), abs_nonneg (gradient p u i)]
    have h2 : Integrable (fun u : Euc (n + 1) ↦
        (Real.log (p u) + 1) * (fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i)) volume := by
      have hhess_eq : ∀ u : Euc (n + 1),
          fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i =
            ∫ x, (gaussKernel (n + 1) v u x / v ^ 2 * ((u - x) i) ^ 2 -
              gaussKernel (n + 1) v u x / v) ∂μX := fun u ↦ by
        rw [(hasFDerivAt_gradient_condSmoothedJointDensity_one μX hv u).fderiv]
        have hH_int : Integrable (fun x : Euc (n + 1) ↦
            (((gaussKernel (n + 1) v u x / v ^ 2) • innerSL ℝ (u - x)).smulRight (u - x) -
              (gaussKernel (n + 1) v u x / v) •
                ContinuousLinearMap.id ℝ (Euc (n + 1)))) μX := by
          refine (integrable_const (dbUnifBound (n + 1) v v)).mono' ?_ (ae_of_all μX fun x ↦ ?_)
          · let E := Euc (n + 1)
            exact ((((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
              (((dbContinuous_gaussKernel_right v u).div_const (v ^ 2)).smul
                ((innerSL ℝ (E := E)).continuous.comp
                  (continuous_const.sub continuous_id)))).clm_apply
              (continuous_const.sub continuous_id))).sub
              (((dbContinuous_gaussKernel_right v u).div_const v).smul continuous_const)
              |>.aestronglyMeasurable
          · refine ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg (dbDomConst_pos hv hv).le
                (by positivity : 0 ≤ (2 * Real.pi * (2 * v)) ^ (-((n + 1 : ℕ) : ℝ) / 2)))
              fun w ↦ ?_
            rw [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
              ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (div_nonneg (gaussKernel_nonneg v u x) (sq_nonneg v)),
              abs_of_nonneg (div_nonneg (gaussKernel_nonneg v u x) hv.le)]
            have h1 : ‖u - x‖ ^ 2 / v ^ 2 + 1 / v ≤
                ‖u - x‖ ^ 2 / v ^ 2 + (((n + 1 : ℕ) : ℝ) + 1) / v + 1 := by
              have hnn : (0 : ℝ) ≤ (n : ℝ) / v + 1 := by positivity
              push_cast
              linarith [show ((n : ℝ) + 1 + 1) / v = (n : ℝ) / v + 1 / v + 1 / v by ring,
                show (0 : ℝ) ≤ 1 / v by positivity]
            have hb : (‖u - x‖ ^ 2 / v ^ 2 + 1 / v) * gaussKernel (n + 1) v u x ≤
                dbUnifBound (n + 1) v v :=
              ((mul_le_mul_of_nonneg_right h1 (gaussKernel_nonneg v u x)).trans
                (dbGaussKernel_dom_le hv le_rfl le_rfl u x)).trans
                (mul_le_mul_of_nonneg_left (dbGaussKernel_le_const (by positivity) u x)
                  (dbDomConst_pos hv hv).le)
            exact (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (abs_real_inner_le_norm (u - x) w) (div_nonneg (gaussKernel_nonneg v u x)
                (sq_nonneg v))) (norm_nonneg _)) _).trans
              ((le_of_eq (by ring : _ =
                ((‖u - x‖ ^ 2 / v ^ 2 + 1 / v) * gaussKernel (n + 1) v u x) * ‖w‖)).trans
                (mul_le_mul_of_nonneg_right hb (norm_nonneg w)))
        rw [ContinuousLinearMap.integral_apply hH_int]
        have happ :
            proj (∫ x, ((ContinuousLinearMap.apply ℝ (Euc (n + 1)) (EuclideanSpace.single i 1))
              (((gaussKernel (n + 1) v u x / v ^ 2) • innerSL ℝ (u - x)).smulRight (u - x) -
                (gaussKernel (n + 1) v u x / v) •
                  ContinuousLinearMap.id ℝ (Euc (n + 1)))) ∂μX) =
            ∫ x, proj (((ContinuousLinearMap.apply ℝ (Euc (n + 1)) (EuclideanSpace.single i 1))
              (((gaussKernel (n + 1) v u x / v ^ 2) • innerSL ℝ (u - x)).smulRight (u - x) -
                (gaussKernel (n + 1) v u x / v) •
                  ContinuousLinearMap.id ℝ (Euc (n + 1))))) ∂μX :=
          (proj.integral_comp_comm ((ContinuousLinearMap.apply ℝ (Euc (n + 1))
            (EuclideanSpace.single i 1)).integrable_comp hH_int)).symm
        change proj (∫ x, ((ContinuousLinearMap.apply ℝ (Euc (n + 1)) (EuclideanSpace.single i 1))
          (((gaussKernel (n + 1) v u x / v ^ 2) • innerSL ℝ (u - x)).smulRight (u - x) -
            (gaussKernel (n + 1) v u x / v) •
              ContinuousLinearMap.id ℝ (Euc (n + 1)))) ∂μX) = _
        rw [happ]
        refine integral_congr_ae (ae_of_all μX fun x ↦ ?_)
        change ((((gaussKernel (n + 1) v u x / v ^ 2) • innerSL ℝ (u - x)).smulRight (u - x) -
          (gaussKernel (n + 1) v u x / v) •
            ContinuousLinearMap.id ℝ (Euc (n + 1))) (EuclideanSpace.single i 1)) i = _
        simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        have hsingle : (EuclideanSpace.single i (1 : ℝ) : Euc (n + 1)) i = 1 := by simp
        have hsub : (u - x) i = u i - x i := rfl
        rw [hsingle, mul_one, show ⟪u - x, EuclideanSpace.single i (1 : ℝ)⟫ = (u - x) i by
          rw [real_inner_comm, ← EuclideanSpace.basisFun_apply]
          exact EuclideanSpace.basisFun_inner (Fin (n + 1)) ℝ (u - x) i, hsub]
        ring
      have hcont_hess : Continuous (fun u : Euc (n + 1) ↦
          fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i) := by
        rw [show (fun u : Euc (n + 1) ↦ fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i) =
            fun u ↦ ∫ x, (gaussKernel (n + 1) v u x / v ^ 2 * ((u - x) i) ^ 2 -
              gaussKernel (n + 1) v u x / v) ∂μX from funext hhess_eq]
        refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
        refine tendsto_integral_filter_of_dominated_convergence
          (fun _ : Euc (n + 1) ↦ dbUnifBound (n + 1) v v)
          (Eventually.of_forall fun u ↦ (dbHessCoord_integrable μX hv u i).aestronglyMeasurable)
          (Eventually.of_forall fun u ↦ ae_of_all μX fun x ↦ by
            rw [Real.norm_eq_abs]
            exact (dbHessCoord_abs_le hv u x i).trans (mul_le_mul_of_nonneg_left
              (dbGaussKernel_le_const (by positivity) u x) (dbDomConst_pos hv hv).le))
          (integrable_const _)
          (ae_of_all μX fun x ↦ ?_)
        have hcont_x : Continuous (fun u : Euc (n + 1) ↦
            gaussKernel (n + 1) v u x / v ^ 2 * ((u - x) i) ^ 2 -
              gaussKernel (n + 1) v u x / v) := by
          simp only [gaussKernel_def]
          exact ((((contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
            (continuous_id.sub continuous_const)).div_const (v ^ 2)).mul
            ((proj.continuous.comp (continuous_id.sub continuous_const)).pow 2)).sub
            (((contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
              (continuous_id.sub continuous_const)).div_const v)
        exact hcont_x.tendsto u₀
      refine ((dbIntegrable_one_add_norm_sq_mul_smoothed μX hm2 h2v).const_mul
        (dbLogDomConst μX v v * dbDomConst (n + 1) v v)).mono'
        ((((dbContinuous_smoothed_one μX hv).log
          fun u ↦ (condSmoothedJointDensity_one_pos μX hv u).ne').add continuous_const).mul
          hcont_hess).measurable.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hhess_le : |fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i| ≤
          dbDomConst (n + 1) v v * condSmoothedJointDensity μX (fun _ ↦ 1) (2 * v) u := by
        rw [hhess_eq u]
        refine abs_integral_le_integral_abs.trans ((integral_mono
          (dbHessCoord_integrable μX hv u i).abs
          ((dbIntegrable_gaussKernel μX h2v u).const_mul (dbDomConst (n + 1) v v))
          fun x ↦ dbHessCoord_abs_le hv u x i).trans_eq (by
            rw [integral_const_mul]; simp [condSmoothedJointDensity_apply]))
      exact (mul_le_mul (dbAbs_log_smoothed_add_one_le μX hm2 hv le_rfl le_rfl u) hhess_le
        (abs_nonneg _) (mul_nonneg (dbLogDomConst_nonneg μX hv v) (by positivity))).trans_eq
        (by ring)
    exact h1.add h2
  have h_coord_zero : ∀ i : Fin (n + 1), ∫ u : Euc (n + 1),
      ((gradient p u i) ^ 2 / p u +
        (Real.log (p u) + 1) * (fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i)) = 0 := by
    intro i
    let g : Euc (n + 1) → ℝ := fun u ↦ (gradient p u i) ^ 2 / p u +
      (Real.log (p u) + 1) * (fderiv ℝ (gradient p) u (EuclideanSpace.single i 1) i)
    let e₁ := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    let mp := (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hg_pi : Integrable (fun q : ℝ × (Fin n → ℝ) ↦
        g (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) q.1 q.2))) (volume.prod volume) := by
      have hmp := (mp.integrable_comp_emb
        (e₁.measurableEmbedding.comp e₂.measurableEmbedding)).mpr (h_coord_int i)
      refine hmp.congr (ae_of_all _ fun q ↦ rfl)
    rw [← mp.integral_comp (e₁.measurableEmbedding.comp e₂.measurableEmbedding) g,
      show (fun q : ℝ × (Fin n → ℝ) ↦ g ((WithLp.toLp 2 ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm) q)) =
        fun q ↦ g (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) q.1 q.2)) from funext fun _ ↦ rfl,
      Measure.volume_eq_prod, integral_prod_symm _ hg_pi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg_pi.prod_left_ae] with w hw
    dsimp only [Pi.zero_apply]
    let u : ℝ → Euc (n + 1) := fun t ↦ WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t w)
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (EuclideanSpace.single i 1) t := fun t ↦ by
      have heq : u = fun s ↦ WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) 0 w) +
          s • EuclideanSpace.single i 1 := by
        funext s; ext k
        rcases eq_or_ne k i with rfl | hne
        · simp [u]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
          subst hj; simp [u, Fin.succAbove_ne]
      rw [heq]
      have hd := (hasDerivAt_id' t).smul_const (EuclideanSpace.single i (1 : ℝ))
      simpa using hd.const_add (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) 0 w))
    let B : ℝ → ℝ := fun t ↦ (Real.log (p (u t)) + 1) * gradient p (u t) i
    have hB_deriv : ∀ t : ℝ, HasDerivAt B (g (u t)) t := fun t ↦ by
      have hp_pos := condSmoothedJointDensity_one_pos μX hv (u t)
      have hp_grad := dbHasGrad_smoothed_one μX hv (u t)
      have hlog_d : HasDerivAt (fun s ↦ Real.log (p (u s)) + 1)
          ((p (u t))⁻¹ * gradient p (u t) i) t := by
        have hcomp := (hp_grad.hasFDerivAt.comp_hasDerivAt t (hu_deriv t)).log hp_pos.ne'
        have hd_eq : (InnerProductSpace.toDual ℝ (Euc (n + 1))
            (∫ x, gradient (fun z ↦ gaussKernel (n + 1) v z x) (u t) ∂μX))
            (EuclideanSpace.single i (1 : ℝ)) /
            (condSmoothedJointDensity μX (fun _ ↦ 1) v ∘ u) t =
            (p (u t))⁻¹ * gradient p (u t) i := by
          rw [InnerProductSpace.toDual_apply_apply, ← hp_grad.gradient,
            real_inner_comm, show EuclideanSpace.single i (1 : ℝ) =
              EuclideanSpace.basisFun (Fin (n + 1)) ℝ i from
              (EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ i).symm,
            EuclideanSpace.basisFun_inner, Function.comp_apply, div_eq_inv_mul]
        exact (hcomp.add_const 1).congr_deriv hd_eq
      let proj : Euc (n + 1) →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin (n + 1) ↦ ℝ) i
      have hgrad_d : HasDerivAt (fun s ↦ gradient p (u s) i)
          (fderiv ℝ (gradient p) (u t) (EuclideanSpace.single i 1) i) t := by
        have hcomp := ((hasFDerivAt_gradient_condSmoothedJointDensity_one μX hv
          (u t)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hu_deriv t)
        exact proj.hasFDerivAt.comp_hasDerivAt t hcomp
      exact (hlog_d.mul hgrad_d).congr_deriv (by dsimp only [g]; ring)
    obtain ⟨htop, hbot⟩ := dbTendsto_one_add_sq_mul_smoothed_slice μX hm2 i w h2v
    have hB_lim : ∀ {l : Filter ℝ},
        Tendsto (fun t : ℝ ↦ (1 + ‖u t‖ ^ 2) *
          condSmoothedJointDensity μX (fun _ ↦ 1) (2 * v) (u t)) l (nhds 0) →
        Tendsto B l (nhds 0) := by
      intro l hl
      refine squeeze_zero_norm
        (a := fun t ↦ (dbLogDomConst μX v v * dbDomConst (n + 1) v v) *
          ((1 + ‖u t‖ ^ 2) * condSmoothedJointDensity μX (fun _ ↦ 1) (2 * v) (u t)))
        (fun t ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (dbAbs_log_smoothed_add_one_le μX hm2 hv le_rfl le_rfl (u t))
          (dbAbs_grad_apply_smoothed_one_le μX hv (u t) i) (abs_nonneg _)
          (mul_nonneg (dbLogDomConst_nonneg μX hv v) (by positivity))).trans_eq (by ring)
      · simpa only [mul_zero] using hl.const_mul (dbLogDomConst μX v v * dbDomConst (n + 1) v v)
    have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hB_deriv hw
      (hB_lim hbot) (hB_lim htop)
    rwa [sub_zero] at hibp
  have hsum_zero : ∫ u : Euc (n + 1),
      (‖scoreFn p u‖ ^ 2 * p u + (Real.log (p u) + 1) * vecDiv (gradient p) u) = 0 := by
    simp_rw [h_coord_fun]
    rw [integral_finsetSum Finset.univ fun i _ ↦ h_coord_int i]
    simp [h_coord_zero]
  rw [integral_add h_fish_int h_log_mul_int, ← densityFisherInfo_eq_integral_norm_scoreFn_sq]
    at hsum_zero
  linarith

/-- General $N$-dimensional Euclidean de Bruijn identity: for any probability measure `μX` on
`EuclideanSpace ℝ (Fin N)` with finite second moment and `v > 0`,
`d/dv h(p_v) = (1/2) J(p_v)`. -/
theorem hasDerivAt_shannonDiffEntropy_condSmoothed_one {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (hm2 : Integrable (fun x : Euc N ↦ ‖x‖ ^ 2) μX)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun s ↦ shannonDiffEntropy (condSmoothedJointDensity μX (fun _ ↦ 1) s))
      ((1 / 2 : ℝ) * densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) v)) v := by
  rcases Nat.eq_zero_or_pos N with rfl | _
  · have hconst : ∀ s : ℝ, 0 < s →
        shannonDiffEntropy (condSmoothedJointDensity μX (fun _ ↦ 1) s) = 0 := fun s hs ↦ by
      have hp : condSmoothedJointDensity μX (fun _ ↦ 1) s = fun _ ↦ 1 := by
        ext u
        have hker : ∀ x : Euc 0, gaussKernel 0 s u x = 1 := fun x ↦ by
          rw [gaussKernel_of_pos hs]; simp [Subsingleton.elim (u - x) 0]
        rw [condSmoothedJointDensity_apply]
        simp_rw [mul_one, hker]
        rw [integral_const, probReal_univ, one_smul]
      rw [shannonDiffEntropy_def, hp]; simp
    have hfish0 : densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) v) = 0 := by
      rw [densityFisherInfo_eq_integral_norm_scoreFn_sq]
      refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hs0 : scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) v) u = 0 := Subsingleton.elim _ _
      rw [hs0, norm_zero, zero_pow two_ne_zero, zero_mul]
    rw [hfish0, mul_zero]
    refine (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv] with s hs
    exact hconst s hs
  let v₁ := v / 2; let v₂ := 2 * v
  have hv₁ : 0 < v₁ := by positivity
  have hv₂ : 0 < v₂ := by positivity
  have hs_nhds := Icc_mem_nhds (by dsimp [v₁]; linarith : v₁ < v)
    (by dsimp [v₂]; linarith : v < v₂)
  set F : ℝ → Euc N → ℝ := fun s u ↦
    condSmoothedJointDensity μX (fun _ ↦ 1) s u *
      Real.log (condSmoothedJointDensity μX (fun _ ↦ 1) s u)
  set F' : ℝ → Euc N → ℝ := fun s u ↦
    (Real.log (condSmoothedJointDensity μX (fun _ ↦ 1) s u) + 1) *
      ((1 / 2 : ℝ) * vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) s)) u)
  set C : ℝ := dbLogDomConst μX v₁ v₂ * dbDomConst N v₁ v₂ / 2
  have hm_F : ∀ᶠ s in nhds v, AEStronglyMeasurable (F s) volume := by
    filter_upwards [Ioi_mem_nhds hv] with s hs
    exact (integrable_mul_log_condSmoothedJointDensity_one μX hm2 hs).aestronglyMeasurable
  have hm_F' : AEStronglyMeasurable (F' v) volume :=
    ((((dbContinuous_smoothed_one μX hv).log
      fun u ↦ (condSmoothedJointDensity_one_pos μX hv u).ne').add continuous_const).mul
      ((dbContinuous_vecDiv_grad_smoothed_one μX hv).const_mul (1 / 2 : ℝ))).measurable
      |>.aestronglyMeasurable
  have hdom : ∀ u : Euc N, ∀ s : ℝ, s ∈ Set.Icc v₁ v₂ →
      ‖F' s u‖ ≤ C * ((1 + ‖u‖ ^ 2) *
        condSmoothedJointDensity μX (fun _ ↦ 1) (2 * v₂) u) := fun u s hs ↦ by
    dsimp only [F', C]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hvd := mul_le_mul_of_nonneg_left (dbAbs_vecDiv_grad_smoothed_one_le μX hv₁ hs.1 hs.2 u)
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hlog := dbAbs_log_smoothed_add_one_le μX hm2 hv₁ hs.1 hs.2 u
    have hmul := mul_le_mul hlog hvd (by positivity) (by
      exact mul_nonneg (dbLogDomConst_nonneg μX hv₁ v₂) (by positivity))
    exact hmul.trans_eq (by ring)
  have hderiv : ∀ u : Euc N, ∀ s : ℝ, s ∈ Set.Icc v₁ v₂ →
      HasDerivAt (fun r ↦ F r u) (F' s u) s := fun u s hs ↦ by
    have hs_pos := hv₁.trans_le hs.1
    have hp_pos := condSmoothedJointDensity_one_pos μX hs_pos u
    exact ((hasDerivAt_condSmoothedJointDensity_one_var μX hs_pos u).mul
      ((hasDerivAt_condSmoothedJointDensity_one_var μX hs_pos u).log hp_pos.ne')).congr_deriv
      (by dsimp only [F']; field_simp [hp_pos.ne'])
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hm_F
    (integrable_mul_log_condSmoothedJointDensity_one μX hm2 hv) hm_F'
    (ae_of_all _ hdom)
    ((dbIntegrable_one_add_norm_sq_mul_smoothed μX hm2 (by positivity : 0 < 2 * v₂)).const_mul C)
    (ae_of_all _ hderiv)).2
  have hneg := hd_int.neg
  have hfun : (-fun s ↦ ∫ u, F s u) =
      fun s ↦ shannonDiffEntropy (condSmoothedJointDensity μX (fun _ ↦ 1) s) := by
    funext s; simp only [Pi.neg_apply, F]; rfl
  rw [hfun] at hneg
  refine hneg.congr_deriv ?_
  rw [show ∫ u, F' v u = (1 / 2 : ℝ) * ∫ u,
      (Real.log (condSmoothedJointDensity μX (fun _ ↦ 1) v u) + 1) *
        vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) v)) u by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp [F']; ring),
    dbIntegral_log_add_one_mul_vecDiv_grad_smoothed μX hm2 hv]
  ring

end EuclideanDeBruijn

end Papers.arxiv_2601_07095
