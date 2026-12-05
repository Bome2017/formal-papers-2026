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

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import Papers.arxiv_2601_07095.SisoDerivation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fisher-Information-Based Onsager Correction Derivations (`arXiv:2601.07095v1`)

Formalization of the Fisher-information-based Onsager correction derivations—both via Stein's
score-divergence identity (unconditional and conditional on $Y$) and via the MMSE–Fisher, de Bruijn,
and I–MMSE relations—for Tadashi Wadayama and Takumi Takahashi, *"Score-Based VAMP with
Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`,
`main.tex` lines 737–800).

## Main declarations

- **Stein divergence Onsager route**:
  `vecDiv_sisoPosteriorMean`, `integral_vecDiv_sisoPosteriorMean_mul`,
  `hasFDerivAt_gradient_condSmoothedJointDensity_one`,
  `vecDiv_gradient_condSmoothedJointDensity_one`,
  `integrable_norm_scoreFn_sq_mul_condSmoothed_one`,
  `integral_vecDiv_scoreFn_mul_eq_neg_densityFisherInfo`,
  `divergence_onsager_eq_onsagerCoeff`, `condSmoothedSliceDensity`,
  `cond_divergence_onsager_eq_onsagerCoeff`.
- **Information-theoretic MMSE–Fisher, de Bruijn, and I–MMSE Onsager route**:
  `densityFisherInfo_condSmoothed_le`, `onsagerCoeff_condSmoothed_nonneg`,
  `mmse_condSmoothed_eq`, `perSymbol_mmse_condSmoothed_eq`,
  `cond_mmse_eq_and_perSymbol_onsager`, `scalarAwgnMI`,
  `hasDerivAt_scalarAwgnMI_deBruijn`, `hasDerivAt_scalarAwgnMI_immse`,
  `scalarAwgnMI_deBruijn_immse_onsager`, `productAwgnMI`,
  `hasDerivAt_productAwgnMI_deBruijn`, `hasDerivAt_productAwgnMI_immse`,
  `productAwgnMI_deBruijn_immse_onsager`.

## Source correspondence

- `main.tex`:
  - Section III-C6 (lines 737–759, `\eqref{eq:onsager}`, `\eqref{eq:score_Onsager}`):
    `vecDiv_sisoPosteriorMean`, `integral_vecDiv_sisoPosteriorMean_mul`,
    `integral_vecDiv_scoreFn_mul_eq_neg_densityFisherInfo`, `divergence_onsager_eq_onsagerCoeff`,
    `condSmoothedSliceDensity`, `cond_divergence_onsager_eq_onsagerCoeff`.
  - Section III-C7 (lines 760–800, `\eqref{eq:de_Bruijins}`–`\eqref{eq:Onsager_correction}`):
    `densityFisherInfo_condSmoothed_le`, `onsagerCoeff_condSmoothed_nonneg`,
    `mmse_condSmoothed_eq`, `perSymbol_mmse_condSmoothed_eq`,
    `cond_mmse_eq_and_perSymbol_onsager`, `scalarAwgnMI`, `hasDerivAt_scalarAwgnMI_deBruijn`,
    `hasDerivAt_scalarAwgnMI_immse`, `scalarAwgnMI_deBruijn_immse_onsager`, `productAwgnMI`,
    `hasDerivAt_productAwgnMI_deBruijn`, `hasDerivAt_productAwgnMI_immse`,
    `productAwgnMI_deBruijn_immse_onsager`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2601_07095

/-! ### 1. Onsager Coefficient via Divergence and Stein's Identity -/

section SteinDivergenceOnsager

private lemma mul_exp_neg_le_one' (u : ℝ) : u * Real.exp (-u) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u))
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private noncomputable def gaussDomConst' (N : ℕ) (v : ℝ) : ℝ :=
  (4 / v + ((N : ℝ) + 1) / v + 1) * (2 : ℝ) ^ ((N : ℝ) / 2)

private noncomputable def gaussUnifBound' (N : ℕ) (v : ℝ) : ℝ :=
  gaussDomConst' N v * (2 * Real.pi * (2 * v)) ^ (-(N : ℝ) / 2)

private lemma gaussDomConst_pos' {N : ℕ} {v : ℝ} (hv : 0 < v) : 0 < gaussDomConst' N v := by
  unfold gaussDomConst'; positivity

private lemma gaussKernel_le_const' {N : ℕ} {v : ℝ} (hv : 0 < v)
    (u x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v u x ≤ (2 * Real.pi * v) ^ (-(N : ℝ) / 2) := by
  rw [gaussKernel_of_pos hv]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)).trans_eq (mul_one _)

private lemma gaussKernel_dom_le' {N : ℕ} {v : ℝ} (hv : 0 < v)
    (u x : EuclideanSpace ℝ (Fin N)) :
    (‖u - x‖ ^ 2 / v ^ 2 + ((N : ℝ) + 1) / v + 1) * gaussKernel N v u x ≤
      gaussDomConst' N v * gaussKernel N (2 * v) u x := by
  have h2v : 0 < 2 * v := by positivity
  set z := ‖u - x‖ ^ 2
  have hexp : Real.exp (-z / (2 * v)) ≤ Real.exp (-z / (4 * v)) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have h_sq : z / v ^ 2 * Real.exp (-z / (2 * v)) ≤ (4 / v) * Real.exp (-z / (4 * v)) := by
    rw [show z / v ^ 2 * Real.exp (-z / (2 * v)) =
        (4 / v) * ((z / (4 * v)) * Real.exp (-(z / (4 * v)))) * Real.exp (-z / (4 * v)) by
      rw [show -z / (2 * v) = -(z / (4 * v)) + (-z / (4 * v)) by ring, Real.exp_add]
      field_simp [hv.ne']]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_exp_neg_le_one' (z / (4 * v))) (by positivity))
      (Real.exp_pos _).le).trans_eq (by ring)
  have h_sum : (z / v ^ 2 + ((N : ℝ) + 1) / v + 1) * Real.exp (-z / (2 * v)) ≤
      (4 / v + ((N : ℝ) + 1) / v + 1) * Real.exp (-z / (4 * v)) := by
    linarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) / v + 1)]
  have h_pref : (2 * Real.pi * v) ^ (-(N : ℝ) / 2) =
      (2 : ℝ) ^ ((N : ℝ) / 2) * (2 * Real.pi * (2 * v)) ^ (-(N : ℝ) / 2) := by
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2 * Real.pi * v),
      ← mul_assoc, ← Real.rpow_add two_pos, show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [gaussKernel_of_pos hv, gaussKernel_of_pos h2v,
    show -z / (2 * (2 * v)) = -z / (4 * v) by ring, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h_sum (by positivity)).trans_eq
    (by rw [h_pref, gaussDomConst']; ring)

private lemma continuous_gaussKernel_right' {N : ℕ} (v : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun x ↦ gaussKernel N v u x) := by
  simp only [gaussKernel_def]
  exact (contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
    (continuous_const.sub continuous_id)

private lemma continuous_gaussKernel_uncurry' {N : ℕ} (v : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gaussKernel N v q.1 q.2) := by
  simp only [gaussKernel_def]
  exact (contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
    (continuous_fst.sub continuous_snd)

private lemma inner_single_one {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ⟪v, EuclideanSpace.single i 1⟫ = v i := by
  rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]

private lemma integral_gaussKernel_left {N : ℕ} {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin N)) : ∫ u, gaussKernel N v u x = 1 := by
  simp_rw [gaussKernel_apply]
  rw [integral_sub_right_eq_self (isotropicGaussianPDF v) x, integral_isotropicGaussianPDF hv]

private lemma integral_norm_sq_mul_gaussKernel {N : ℕ} {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin N)) : ∫ u, ‖u - x‖ ^ 2 * gaussKernel N v u x = (N : ℝ) * v := by
  simp_rw [gaussKernel_apply]
  rw [integral_sub_right_eq_self (fun z ↦ ‖z‖ ^ 2 * isotropicGaussianPDF v z) x,
    ← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF hv, finrank_euclideanSpace,
    Fintype.card_fin]

/-- Pointwise divergence of `u ↦ sisoPosteriorMean u vIn (s u)` equals `N + vIn * vecDiv s xIn` at
any differentiability point of `s`. -/
theorem vecDiv_sisoPosteriorMean {N : ℕ} {s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xIn : EuclideanSpace ℝ (Fin N)} (hs : DifferentiableAt ℝ s xIn) (vIn : ℝ) :
    vecDiv (fun u ↦ sisoPosteriorMean u vIn (s u)) xIn = (N : ℝ) + vIn * vecDiv s xIn := by
  simp_rw [sisoPosteriorMean_apply]
  have hfd : HasFDerivAt (fun u ↦ u + vIn • s u)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + vIn • fderiv ℝ s xIn) xIn :=
    (hasFDerivAt_id (𝕜 := ℝ) xIn).add (hs.hasFDerivAt.const_smul vIn)
  rw [vecDiv_eq_sum, hfd.fderiv, vecDiv_eq_sum, Finset.mul_sum,
    show ∑ i : Fin N, ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + vIn • fderiv ℝ s xIn)
      (EuclideanSpace.single i 1)) i = ∑ i : Fin N,
        (1 + vIn * (fderiv ℝ s xIn (EuclideanSpace.single i 1)) i) from
      Finset.sum_congr rfl fun i _ ↦ by simp [add_apply, smul_apply],
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]

/-- Average divergence of the Tweedie posterior mean estimator under any unit-mass density `p`
equals `1 + (vIn / N) * ∫ vecDiv s x * p x`. -/
theorem integral_vecDiv_sisoPosteriorMean_mul {N : ℕ} (hN : 0 < N)
    {s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hs : Differentiable ℝ s)
    {p : EuclideanSpace ℝ (Fin N) → ℝ} (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1)
    (hdiv_int : Integrable (fun x ↦ vecDiv s x * p x) volume) (vIn : ℝ) :
    (N : ℝ)⁻¹ * ∫ x, vecDiv (fun u ↦ sisoPosteriorMean u vIn (s u)) x * p x =
      1 + (vIn / (N : ℝ)) * ∫ x, vecDiv s x * p x := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [show (fun x ↦ vecDiv (fun u ↦ sisoPosteriorMean u vIn (s u)) x * p x) =
      fun x ↦ (N : ℝ) * p x + vIn * (vecDiv s x * p x) from
      funext fun x ↦ by rw [vecDiv_sisoPosteriorMean (hs x) vIn]; ring,
    integral_add (hp_int.const_mul (N : ℝ)) (hdiv_int.const_mul vIn), integral_const_mul,
    integral_const_mul, hp_one, mul_one]
  field_simp [hN_ne]

private lemma integrable_gaussKernel_one {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μX] {v : ℝ} (hv : 0 < v) (u : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ gaussKernel N v u x) μX :=
  (integrable_const ((2 * Real.pi * v) ^ (-(N : ℝ) / 2))).mono'
    (continuous_gaussKernel_right' v u).aestronglyMeasurable
    (ae_of_all μX fun x ↦ (Real.norm_of_nonneg (gaussKernel_nonneg v u x)).trans_le
      (gaussKernel_le_const' hv u x))

private lemma integrable_prod_gaussKernel {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μX] {w : ℝ} (hw : 0 < w) :
    Integrable (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gaussKernel N w q.1 q.2) (volume.prod μX) := by
  refine (integrable_prod_iff' (continuous_gaussKernel_uncurry' w).aestronglyMeasurable).mpr
    ⟨ae_of_all μX fun x ↦ ((integrable_isotropicGaussianPDF w).comp_sub_right x).congr
      (ae_of_all _ fun u ↦ (gaussKernel_apply N w u x).symm), ?_⟩
  refine (integrable_const (1 : ℝ)).congr (ae_of_all μX fun x ↦ ?_)
  dsimp only; simp_rw [Real.norm_of_nonneg (gaussKernel_nonneg w _ x)]
  exact (integral_gaussKernel_left hw x).symm

private lemma integrable_prod_div_sq_mul_gaussKernel {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μX] {v : ℝ} (hv : 0 < v) :
    Integrable (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      (‖q.1 - q.2‖ ^ 2 / v ^ 2) * gaussKernel N v q.1 q.2) (volume.prod μX) := by
  refine ((integrable_prod_gaussKernel μX (by positivity : 0 < 2 * v)).const_mul
    (gaussDomConst' N v)).mono'
    ((((continuous_fst.sub continuous_snd).norm.pow 2).div_const (v ^ 2)).mul
      (continuous_gaussKernel_uncurry' v)).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussKernel_nonneg v q.1 q.2))]
  exact (mul_le_mul_of_nonneg_right
    (by linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1) / v + 1 by positivity])
    (gaussKernel_nonneg v q.1 q.2)).trans (gaussKernel_dom_le' hv q.1 q.2)

private lemma hasGrad_smoothed_one {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)
      (∫ x, gradient (fun z ↦ gaussKernel N vIn z x) u ∂μX) u := by
  simpa only [one_smul] using hasGradientAt_condSmoothedJointDensity μX
    (lik := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) ⟨1, fun _ ↦ le_rfl⟩ hv u

private lemma integrable_sq_mul_gaussKernel {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ (‖u - x‖ ^ 2 / vIn ^ 2) * gaussKernel N vIn u x) μX := by
  refine (integrable_const (gaussUnifBound' N vIn)).mono'
    ((((continuous_const.sub continuous_id).norm.pow 2).div_const (vIn ^ 2)).mul
      (continuous_gaussKernel_right' vIn u)).aestronglyMeasurable (ae_of_all μX fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussKernel_nonneg vIn u x))]
  exact ((mul_le_mul_of_nonneg_right
    (by linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1) / vIn + 1 by positivity])
    (gaussKernel_nonneg vIn u x)).trans (gaussKernel_dom_le' hv u x)).trans
    (mul_le_mul_of_nonneg_left (gaussKernel_le_const' (by positivity) u x)
      (gaussDomConst_pos' hv).le)

private lemma integrable_grad_gaussKernel_one {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ gradient (fun z ↦ gaussKernel N vIn z x) u) μX := by
  have hm : Measurable (fun x ↦ gradient (fun z ↦ gaussKernel N vIn z x) u) := by
    simp_rw [(hasGradientAt_gaussKernel hv u _).gradient]
    exact (((continuous_gaussKernel_right' vIn u).div_const vIn).neg.measurable.smul
      (measurable_const.sub measurable_id))
  refine ((integrable_sq_mul_gaussKernel μX hv u).add (integrable_gaussKernel_one μX hv u)).mono'
    hm.aestronglyMeasurable (ae_of_all μX fun x ↦ ?_)
  rw [(hasGradientAt_gaussKernel hv u x).gradient, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_nonneg (gaussKernel_nonneg vIn u x), abs_of_pos hv, Pi.add_apply]
  have hle : ‖u - x‖ / vIn ≤ ‖u - x‖ ^ 2 / vIn ^ 2 + 1 := by
    nlinarith [div_pow ‖u - x‖ vIn 2, sq_nonneg (‖u - x‖ / vIn - 1 / 2)]
  exact (le_of_eq (by ring : gaussKernel N vIn u x / vIn * ‖u - x‖ =
      (‖u - x‖ / vIn) * gaussKernel N vIn u x)).trans
    ((mul_le_mul_of_nonneg_right hle (gaussKernel_nonneg vIn u x)).trans_eq (by ring))

private noncomputable def gaussHessMap {N : ℕ} (v : ℝ) (u x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((gaussKernel N v u x / v ^ 2) • innerSL ℝ (u - x)).smulRight (u - x) -
    (gaussKernel N v u x / v) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))

private lemma continuous_gaussHessMap {N : ℕ} (v : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun x ↦ gaussHessMap v w x) := by
  let E := EuclideanSpace ℝ (Fin N)
  exact ((((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    (((continuous_gaussKernel_right' v w).div_const (v ^ 2)).smul
      ((innerSL ℝ (E := E)).continuous.comp (continuous_const.sub continuous_id)))).clm_apply
    (continuous_const.sub continuous_id))).sub
    (((continuous_gaussKernel_right' v w).div_const v).smul continuous_const)

private lemma hasFDerivAt_grad_gaussKernel {N : ℕ} {v : ℝ} (hv : 0 < v)
    (u x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun w ↦ gradient (fun z ↦ gaussKernel N v z x) w) (gaussHessMap v u x) u := by
  rw [show (fun w ↦ gradient (fun z ↦ gaussKernel N v z x) w) =
      fun w ↦ (-v⁻¹ * gaussKernel N v w x) • (w - x) from
    funext fun w ↦ by rw [(hasGradientAt_gaussKernel hv w x).gradient]; congr 1; ring]
  refine (((hasGradientAt_gaussKernel hv u x).hasFDerivAt.const_mul (-v⁻¹)).smul
    ((hasFDerivAt_id (𝕜 := ℝ) u).sub_const x)).congr_fderiv ?_
  ext w i; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gaussHessMap, id_eq,
    real_inner_smul_left]
  field_simp [hv.ne']; ring

private lemma norm_gaussHessMap_le_dom {N : ℕ} {v : ℝ} (hv : 0 < v)
    (u x : EuclideanSpace ℝ (Fin N)) :
    ‖gaussHessMap v u x‖ ≤ gaussDomConst' N v * gaussKernel N (2 * v) u x := by
  have hb : (‖u - x‖ ^ 2 / v ^ 2 + 1 / v) * gaussKernel N v u x ≤
      gaussDomConst' N v * gaussKernel N (2 * v) u x :=
    (mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (N : ℝ) / v + 1 by positivity,
      show ((N : ℝ) + 1) / v = (N : ℝ) / v + 1 / v by ring])
      (gaussKernel_nonneg v u x)).trans (gaussKernel_dom_le' hv u x)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (gaussDomConst_pos' hv).le (gaussKernel_nonneg (2 * v) u x)) fun w ↦ ?_
  dsimp only [gaussHessMap]
  rw [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (gaussKernel_nonneg v u x) (sq_nonneg v)),
    abs_of_nonneg (div_nonneg (gaussKernel_nonneg v u x) hv.le)]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm (u - x) w) (div_nonneg (gaussKernel_nonneg v u x) (sq_nonneg v)))
    (norm_nonneg _)) _).trans ((le_of_eq (by ring : _ =
      ((‖u - x‖ ^ 2 / v ^ 2 + 1 / v) * gaussKernel N v u x) * ‖w‖)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg w)))

/-- Differentiability of the spatial gradient of the Gaussian-smoothed density
`condSmoothedJointDensity μX (fun _ ↦ 1) vIn` for any probability measure `μX` and `vIn > 0`. -/
theorem hasFDerivAt_gradient_condSmoothedJointDensity_one {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX]
    {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) vIn))
      (∫ x, (((gaussKernel N vIn u x / vIn ^ 2) • innerSL ℝ (u - x)).smulRight (u - x) -
        (gaussKernel N vIn u x / vIn) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
        ∂μX) u := by
  change HasFDerivAt (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) vIn))
    (∫ x, gaussHessMap vIn u x ∂μX) u
  rw [show gradient (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) =
      fun w ↦ ∫ x, gradient (fun z ↦ gaussKernel N vIn z x) w ∂μX from
    funext fun w ↦ (hasGrad_smoothed_one μX hv w).gradient]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun w ↦ (integrable_grad_gaussKernel_one μX hv w).aestronglyMeasurable)
    (integrable_grad_gaussKernel_one μX hv u) (continuous_gaussHessMap vIn u).aestronglyMeasurable
    (ae_of_all μX fun x w _ ↦ (norm_gaussHessMap_le_dom hv w x).trans
      (mul_le_mul_of_nonneg_left (gaussKernel_le_const' (by positivity) w x)
        (gaussDomConst_pos' hv).le))
    (integrable_const (gaussUnifBound' N vIn))
    (ae_of_all μX fun x w _ ↦ hasFDerivAt_grad_gaussKernel hv w x)

/-- Exact Laplacian (divergence of gradient) representation of the Gaussian-smoothed density
`condSmoothedJointDensity μX (fun _ ↦ 1) vIn` for any probability measure `μX` and `vIn > 0`. -/
theorem vecDiv_gradient_condSmoothedJointDensity_one {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX]
    {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    vecDiv (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)) u =
      ∫ x, (‖u - x‖ ^ 2 / vIn ^ 2 - (N : ℝ) / vIn) * gaussKernel N vIn u x ∂μX := by
  have hH_int : Integrable (fun x ↦ gaussHessMap vIn u x) μX :=
    (integrable_const (gaussUnifBound' N vIn)).mono'
      (continuous_gaussHessMap vIn u).aestronglyMeasurable (ae_of_all μX fun x ↦
        (norm_gaussHessMap_le_dom hv u x).trans (mul_le_mul_of_nonneg_left
          (gaussKernel_le_const' (by positivity) u x) (gaussDomConst_pos' hv).le))
  have hfd : HasFDerivAt (gradient (condSmoothedJointDensity μX (fun _ ↦ 1) vIn))
      (∫ x, gaussHessMap vIn u x ∂μX) u :=
    hasFDerivAt_gradient_condSmoothedJointDensity_one μX hv u
  rw [vecDiv_eq_sum, hfd.fderiv]
  have hci : ∀ i : Fin N, Integrable (fun x ↦ gaussHessMap vIn u x (EuclideanSpace.single i 1))
      μX := fun i ↦
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace.single i 1)).integrable_comp hH_int
  have hcoord : ∀ i : Fin N, ((∫ x, gaussHessMap vIn u x ∂μX) (EuclideanSpace.single i 1)) i =
      ∫ x, (gaussHessMap vIn u x (EuclideanSpace.single i 1)) i ∂μX := fun i ↦ by
    rw [ContinuousLinearMap.integral_apply hH_int, ← inner_single_one,
      real_inner_comm (EuclideanSpace.single i 1), ← integral_inner (hci i)]
    exact integral_congr_ae (ae_of_all μX fun x ↦
      (real_inner_comm (gaussHessMap vIn u x (EuclideanSpace.single i 1)) _).trans
        (inner_single_one _ i))
  simp_rw [hcoord]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ by
    simpa only [inner_single_one] using (hci i).inner_const (𝕜 := ℝ) (EuclideanSpace.single i 1)]
  refine integral_congr_ae (ae_of_all μX fun x ↦ ?_); dsimp only
  rw [show ∑ i : Fin N, (gaussHessMap vIn u x (EuclideanSpace.single i 1)) i =
      ∑ i : Fin N, (gaussKernel N vIn u x / vIn ^ 2 * ((u - x) i) ^ 2 -
        gaussKernel N vIn u x / vIn) from Finset.sum_congr rfl fun i _ ↦ by
      simp only [gaussHessMap, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_single_one, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply, ite_true, mul_one]; ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, show ∑ i : Fin N, ((u - x) i) ^ 2 = ‖u - x‖ ^ 2 by
      rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]]
  ring

private lemma norm_scoreFn_sq_mul_le {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    ‖scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) u‖ ^ 2 *
        condSmoothedJointDensity μX (fun _ ↦ 1) vIn u ≤
      ∫ x, (‖u - x‖ ^ 2 / vIn ^ 2) * gaussKernel N vIn u x ∂μX := by
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) vIn
  have hp_pos := condSmoothedJointDensity_one_pos μX hv u
  have hgrad := hasGrad_smoothed_one μX hv u
  have hlhs : ‖scoreFn p u‖ ^ 2 * p u = ⟪scoreFn p u, gradient p u⟫ := by
    have hs_eq : p u • scoreFn p u = gradient p u := by
      rw [scoreFn_eq_inv_smul_gradient hgrad.differentiableAt hp_pos, smul_smul,
        mul_inv_cancel₀ hp_pos.ne', one_smul]
    rw [← hs_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hint_g := integrable_grad_gaussKernel_one μX hv u
  have hint_sq := integrable_sq_mul_gaussKernel μX hv u
  have hint_k := integrable_gaussKernel_one μX hv u
  have hle : ∫ x, ⟪scoreFn p u, gradient (fun w ↦ gaussKernel N vIn w x) u⟫ ∂μX ≤
      ∫ x, (2⁻¹ * ‖scoreFn p u‖ ^ 2 * gaussKernel N vIn u x +
        2⁻¹ * ((‖u - x‖ ^ 2 / vIn ^ 2) * gaussKernel N vIn u x)) ∂μX := by
    refine integral_mono (hint_g.const_inner (𝕜 := ℝ) (scoreFn p u))
      ((hint_k.const_mul (2⁻¹ * ‖scoreFn p u‖ ^ 2)).add (hint_sq.const_mul 2⁻¹)) fun x ↦ ?_
    dsimp only; rw [(hasGradientAt_gaussKernel hv u x).gradient, real_inner_smul_right]
    set a := ‖scoreFn p u‖
    set b := vIn⁻¹ * ‖u - x‖
    have hcs : -vIn⁻¹ * ⟪scoreFn p u, u - x⟫ ≤ 2⁻¹ * a ^ 2 + 2⁻¹ * b ^ 2 := by
      have hab : |⟪scoreFn p u, u - x⟫| ≤ a * ‖u - x‖ := abs_real_inner_le_norm _ _
      have h1 : -⟪scoreFn p u, u - x⟫ ≤ a * ‖u - x‖ := (neg_le_abs _).trans hab
      have h2 : -vIn⁻¹ * ⟪scoreFn p u, u - x⟫ ≤ a * b := by
        have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv.le)
        dsimp only [b]; linarith
      nlinarith [sq_nonneg (a - b)]
    have hb2 : b ^ 2 = ‖u - x‖ ^ 2 / vIn ^ 2 := by dsimp [b]; ring
    rw [show -(gaussKernel N vIn u x / vIn) * ⟪scoreFn p u, u - x⟫ =
      gaussKernel N vIn u x * (-vIn⁻¹ * ⟪scoreFn p u, u - x⟫) by ring, ← hb2]
    exact (mul_le_mul_of_nonneg_left hcs (gaussKernel_nonneg vIn u x)).trans_eq (by ring)
  rw [integral_inner hint_g (scoreFn p u), ← hgrad.gradient, ← hlhs,
    integral_add (hint_k.const_mul _) (hint_sq.const_mul _), integral_const_mul,
    integral_const_mul, show ∫ x, gaussKernel N vIn u x ∂μX = p u by
      simp [p, condSmoothedJointDensity_apply]] at hle
  linarith

private lemma differentiable_scoreFn_smoothed_one {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    Differentiable ℝ (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)) := by
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) vIn
  rw [show scoreFn p = fun w ↦ (p w)⁻¹ • gradient p w from funext fun w ↦
    scoreFn_eq_inv_smul_gradient (hasGrad_smoothed_one μX hv w).differentiableAt
      (condSmoothedJointDensity_one_pos μX hv w)]
  intro u
  exact ((hasGrad_smoothed_one μX hv u).differentiableAt.inv
    (condSmoothedJointDensity_one_pos μX hv u).ne').smul
    (hasFDerivAt_gradient_condSmoothedJointDensity_one μX hv u).differentiableAt

/-- Integrability of `u ↦ ‖scoreFn p u‖^2 * p u` for any Gaussian-smoothed probability density
`p = condSmoothedJointDensity μX (fun _ ↦ 1) vIn` with `vIn > 0`. -/
theorem integrable_norm_scoreFn_sq_mul_condSmoothed_one {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    Integrable (fun u ↦ ‖scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) u‖ ^ 2 *
      condSmoothedJointDensity μX (fun _ ↦ 1) vIn u) volume := by
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) vIn
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun u ↦
    (hasGrad_smoothed_one μX hv u).differentiableAt.continuousAt
  refine ((integrable_prod_gaussKernel μX (by positivity : 0 < 2 * vIn)).const_mul
    (gaussDomConst' N vIn)).integral_prod_left.mono'
    ((((differentiable_scoreFn_smoothed_one μX hv).continuous.norm.pow 2).mul
      hp_cont)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (condSmoothedJointDensity_one_pos μX hv u).le)]
  exact (norm_scoreFn_sq_mul_le μX hv u).trans (integral_mono
    (integrable_sq_mul_gaussKernel μX hv u)
    ((integrable_gaussKernel_one μX (by positivity : 0 < 2 * vIn) u).const_mul
      (gaussDomConst' N vIn))
    fun x ↦ (mul_le_mul_of_nonneg_right
      (by linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1) / vIn + 1 by positivity])
      (gaussKernel_nonneg vIn u x)).trans (gaussKernel_dom_le' hv u x))

/-- Stein's score-divergence identity for Gaussian-smoothed densities: for any probability measure
`μX` on `EuclideanSpace ℝ (Fin N)` and `vIn > 0`, `u ↦ vecDiv (scoreFn p) u * p u` is integrable
and integrates to `-densityFisherInfo p`. -/
theorem integral_vecDiv_scoreFn_mul_eq_neg_densityFisherInfo {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    Integrable (fun u ↦ vecDiv (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)) u *
        condSmoothedJointDensity μX (fun _ ↦ 1) vIn u) volume ∧
      ∫ u, vecDiv (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)) u *
          condSmoothedJointDensity μX (fun _ ↦ 1) vIn u =
        -densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) := by
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) vIn
  have hpt : ∀ u : EuclideanSpace ℝ (Fin N), vecDiv (scoreFn p) u * p u =
      vecDiv (gradient p) u - ‖scoreFn p u‖ ^ 2 * p u := fun u ↦ by
    have hp_pos := condSmoothedJointDensity_one_pos μX hv u
    have hgrad_p := hasGrad_smoothed_one μX hv u
    have hscore_eq : scoreFn p = fun w ↦ (p w)⁻¹ • gradient p w := funext fun w ↦
      scoreFn_eq_inv_smul_gradient (hasGrad_smoothed_one μX hv w).differentiableAt
        (condSmoothedJointDensity_one_pos μX hv w)
    have hfd_inv : HasFDerivAt (fun w ↦ (p w)⁻¹)
        ((-(p u ^ 2)⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (gradient p u)) u := by
      have hc := (hasDerivAt_inv hp_pos.ne').comp_hasFDerivAt u hgrad_p.hasFDerivAt
      rwa [← hgrad_p.gradient] at hc
    have hfd_s : HasFDerivAt (scoreFn p) ((p u)⁻¹ • fderiv ℝ (gradient p) u +
        ((-(p u ^ 2)⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (gradient p u)).smulRight (gradient p u)) u :=
      hscore_eq ▸ hfd_inv.smul
        (hasFDerivAt_gradient_condSmoothedJointDensity_one μX hv u).differentiableAt.hasFDerivAt
    rw [vecDiv_eq_sum, hfd_s.fderiv]
    have hterm : ∀ i : Fin N, (((p u)⁻¹ • fderiv ℝ (gradient p) u +
        ((-(p u ^ 2)⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (gradient p u)).smulRight (gradient p u)) (EuclideanSpace.single i 1)) i =
        (p u)⁻¹ * (fderiv ℝ (gradient p) u (EuclideanSpace.single i 1)) i -
          (p u ^ 2)⁻¹ * (gradient p u i) ^ 2 := fun i ↦ by
      rw [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, inner_single_one, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← vecDiv_eq_sum,
      show ∑ i : Fin N, (gradient p u i) ^ 2 = ‖gradient p u‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs],
      scoreFn_eq_inv_smul_gradient hgrad_p.differentiableAt hp_pos, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hp_pos]
    dsimp only [p]; field_simp [hp_pos.ne']
  have hK_prod : Integrable
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        (‖q.1 - q.2‖ ^ 2 / vIn ^ 2 - (N : ℝ) / vIn) * gaussKernel N vIn q.1 q.2)
      (volume.prod μX) :=
    ((integrable_prod_div_sq_mul_gaussKernel μX hv).sub
      ((integrable_prod_gaussKernel μX hv).const_mul ((N : ℝ) / vIn))).congr
      (ae_of_all _ fun q ↦ by simp only [Pi.sub_apply]; ring)
  have hdiv_grad_eq : vecDiv (gradient p) = fun u ↦
      ∫ x, (‖u - x‖ ^ 2 / vIn ^ 2 - (N : ℝ) / vIn) * gaussKernel N vIn u x ∂μX :=
    funext (vecDiv_gradient_condSmoothedJointDensity_one μX hv)
  have hint_div_grad : Integrable (vecDiv (gradient p)) volume :=
    hdiv_grad_eq ▸ hK_prod.integral_prod_left
  have hint_fisher := integrable_norm_scoreFn_sq_mul_condSmoothed_one μX hv
  refine ⟨(funext hpt) ▸ hint_div_grad.sub hint_fisher, ?_⟩
  have hzero : ∫ u, vecDiv (gradient p) u = 0 := by
    rw [hdiv_grad_eq, integral_integral_swap hK_prod]
    refine integral_eq_zero_of_ae (ae_of_all μX fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hi1 : Integrable
        (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - x‖ ^ 2 * gaussKernel N vIn u x) volume :=
      ((integrable_norm_sq_mul_isotropicGaussianPDF vIn).comp_sub_right x).congr
        (ae_of_all _ fun u ↦ by simp only [gaussKernel_apply])
    have hi2 : Integrable
        (fun u : EuclideanSpace ℝ (Fin N) ↦ gaussKernel N vIn u x) volume :=
      ((integrable_isotropicGaussianPDF vIn).comp_sub_right x).congr
        (ae_of_all _ fun u ↦ (gaussKernel_apply N vIn u x).symm)
    rw [show (fun u : EuclideanSpace ℝ (Fin N) ↦
          (‖u - x‖ ^ 2 / vIn ^ 2 - (N : ℝ) / vIn) * gaussKernel N vIn u x) =
        fun u ↦ (vIn ^ 2)⁻¹ * (‖u - x‖ ^ 2 * gaussKernel N vIn u x) -
          ((N : ℝ) / vIn) * gaussKernel N vIn u x from funext fun _ ↦ by ring,
      integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      integral_norm_sq_mul_gaussKernel hv x, integral_gaussKernel_left hv x]
    field_simp [hv.ne']; ring
  rw [funext hpt, integral_sub hint_div_grad hint_fisher, hzero, zero_sub,
    densityFisherInfo_eq_integral_norm_scoreFn_sq]

/-- Combining average score divergence with Stein's identity yields
`1 + (vIn / N) * ∫ vecDiv (scoreFn p) u * p u = onsagerCoeff N vIn (densityFisherInfo p)`. -/
theorem divergence_onsager_eq_onsagerCoeff {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    1 + (vIn / (N : ℝ)) * ∫ u,
        vecDiv (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)) u *
          condSmoothedJointDensity μX (fun _ ↦ 1) vIn u =
      onsagerCoeff N vIn (densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)) := by
  rw [(integral_vecDiv_scoreFn_mul_eq_neg_densityFisherInfo μX hv).2, onsagerCoeff_apply]; ring

/-- Conditional Gaussian-smoothed slice density $p(\bm{x}_{\mathrm{in}} \mid \bm{y}) =
\int p(\bm{x}_{\mathrm{in}} \mid \bm{x})\,\mathrm{d}\mu_{X \mid Y = \bm{y}}(\bm{x})$ induced by a
conditional prior family `μXGivenY` and input variance `vIn`. -/
noncomputable def condSmoothedSliceDensity {N M : ℕ}
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N)))
    (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn xIn

theorem condSmoothedSliceDensity_def {N M : ℕ}
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N))) (vIn : ℝ) :
    condSmoothedSliceDensity μXGivenY vIn =
      fun xIn y ↦ condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn xIn := by rfl

@[simp, grind =]
theorem condSmoothedSliceDensity_apply {N M : ℕ}
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N)))
    (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    condSmoothedSliceDensity μXGivenY vIn xIn y =
      condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn xIn := by rfl

/-- Conditional-on-$Y$ Stein divergence Onsager identity: for a conditional prior family `μXGivenY`
and observation probability density `pY`, the expected normalized divergence of the conditional
Tweedie estimator equals `1 + (vIn / N) * 𝔼[∇ · s(X_in | Y)]` and coincides with
`onsagerCoeff N vIn (condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY)`. -/
theorem cond_divergence_onsager_eq_onsagerCoeff {N M : ℕ} (hN : 0 < N)
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N)))
    (hμ : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {pY : EuclideanSpace ℝ (Fin M) → ℝ} (hpY : IsProbabilityDensity pY)
    {vIn : ℝ} (hv : 0 < vIn)
    (hJ_int : Integrable (fun y ↦
      densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) * pY y) volume) :
    (N : ℝ)⁻¹ * (∫ y, (∫ u,
        vecDiv (fun w ↦ sisoPosteriorMean w vIn
          (condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y)) u *
          condSmoothedSliceDensity μXGivenY vIn u y) * pY y) =
      1 + (vIn / (N : ℝ)) *
        ∫ y, (∫ u, vecDiv (fun w ↦ condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y) u *
          condSmoothedSliceDensity μXGivenY vIn u y) * pY y ∧
    1 + (vIn / (N : ℝ)) *
        (∫ y, (∫ u, vecDiv (fun w ↦ condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y) u *
          condSmoothedSliceDensity μXGivenY vIn u y) * pY y) =
      onsagerCoeff N vIn (condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY) ∧
    0 ≤ condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hslice_fn : ∀ y, (fun u ↦ condSmoothedSliceDensity μXGivenY vIn u y) =
      condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn :=
    fun y ↦ funext fun u ↦ condSmoothedSliceDensity_apply μXGivenY vIn u y
  have hscore_fn : ∀ y, (fun w ↦ condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y) =
      scoreFn (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) :=
    fun y ↦ funext fun w ↦ by rw [condScoreFn_apply, hslice_fn y]
  have hdiv_slice : ∀ y,
      ∫ u, vecDiv (fun w ↦ condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y) u *
        condSmoothedSliceDensity μXGivenY vIn u y =
      -densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) := fun y ↦ by
    let _ := hμ y
    simp_rw [hscore_fn y, condSmoothedSliceDensity_apply]
    exact (integral_vecDiv_scoreFn_mul_eq_neg_densityFisherInfo (μXGivenY y) hv).2
  have hpost_slice : ∀ y, ∫ u,
      vecDiv (fun w ↦ sisoPosteriorMean w vIn
        (condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y)) u *
        condSmoothedSliceDensity μXGivenY vIn u y =
      (N : ℝ) - vIn * densityFisherInfo
        (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) := fun y ↦ by
    let _ := hμ y
    have hpd := isProbabilityDensity_condSmoothedJointDensity_one (μXGivenY y) hv
    have hm := integral_vecDiv_sisoPosteriorMean_mul hN
      (differentiable_scoreFn_smoothed_one (μXGivenY y) hv) hpd.integrable hpd.integral_eq_one
      (integral_vecDiv_scoreFn_mul_eq_neg_densityFisherInfo (μXGivenY y) hv).1 vIn
    have hmul := congr_arg ((N : ℝ) * ·) hm
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hmul
    have hcongr : (fun w ↦ sisoPosteriorMean w vIn
        (condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y)) =
        fun w ↦ sisoPosteriorMean w vIn
          (scoreFn (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) w) :=
      funext fun w ↦ by rw [condScoreFn_apply, hslice_fn y]
    simp_rw [hcongr, condSmoothedSliceDensity_apply]
    rw [hmul, (integral_vecDiv_scoreFn_mul_eq_neg_densityFisherInfo (μXGivenY y) hv).2]
    field_simp [hN_ne]; ring
  have hJ_eq : condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY =
      ∫ y, densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) * pY y := by
    rw [condFisherInfo_apply]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hslice_fn y])
  have hdiv_eq : ∫ y, (∫ u,
      vecDiv (fun w ↦ condScoreFn (condSmoothedSliceDensity μXGivenY vIn) w y) u *
        condSmoothedSliceDensity μXGivenY vIn u y) * pY y =
      -condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY := by
    simp_rw [hdiv_slice, neg_mul]
    rw [integral_neg, hJ_eq]
  refine ⟨?_, ?_, condFisherInfo_nonneg
    (fun x y ↦ by
      let _ := hμ y
      rw [condSmoothedSliceDensity_apply]
      exact (condSmoothedJointDensity_one_pos (μXGivenY y) hv x).le) hpY.nonneg⟩
  · simp_rw [hpost_slice]
    rw [show (fun y ↦ ((N : ℝ) - vIn *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn)) * pY y) =
        fun y ↦ (N : ℝ) * pY y - vIn *
          (densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) * pY y)
        from funext fun _ ↦ by ring,
      integral_sub (hpY.integrable.const_mul (N : ℝ)) (hJ_int.const_mul vIn),
      integral_const_mul, integral_const_mul, hpY.integral_eq_one, mul_one, hdiv_eq, hJ_eq]
    field_simp [hN_ne]; ring
  · rw [hdiv_eq, onsagerCoeff_apply]; ring

end SteinDivergenceOnsager

/-! ### 2. Onsager Coefficient via Information Theory: MMSE, de Bruijn, and I–MMSE -/

section InfoTheoreticOnsager

/-- Convolution Fisher upper bound: for any probability measure `μX` on `EuclideanSpace ℝ (Fin N)`
and `vIn > 0`, `densityFisherInfo p ≤ N / vIn`. -/
theorem densityFisherInfo_condSmoothed_le {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) ≤ (N : ℝ) / vIn := by
  have hprod := integrable_prod_div_sq_mul_gaussKernel μX hv
  rw [densityFisherInfo_eq_integral_norm_scoreFn_sq]
  refine (integral_mono (integrable_norm_scoreFn_sq_mul_condSmoothed_one μX hv)
    hprod.integral_prod_left (norm_scoreFn_sq_mul_le μX hv)).trans_eq ?_
  rw [integral_integral_swap hprod]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin N),
      ∫ u, (‖u - x‖ ^ 2 / vIn ^ 2) * gaussKernel N vIn u x = (N : ℝ) / vIn := fun x ↦ by
    rw [show (fun u ↦ (‖u - x‖ ^ 2 / vIn ^ 2) * gaussKernel N vIn u x) =
      fun u ↦ (vIn ^ 2)⁻¹ * (‖u - x‖ ^ 2 * gaussKernel N vIn u x) from funext fun _ ↦ by ring,
      integral_const_mul, integral_norm_sq_mul_gaussKernel hv x]
    field_simp [hv.ne']
  simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]

/-- Nonnegativity `0 ≤ onsagerCoeff N vIn (densityFisherInfo p)` for any Gaussian-smoothed
probability density `p` with `vIn > 0`. -/
theorem onsagerCoeff_condSmoothed_nonneg {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    0 ≤ onsagerCoeff N vIn (densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) vIn)) := by
  rw [onsagerCoeff_apply]
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    linarith [mul_le_mul_of_nonneg_left (densityFisherInfo_condSmoothed_le μX hv)
      (by positivity : (0 : ℝ) ≤ vIn / (N : ℝ)),
      show (vIn / (N : ℝ)) * ((N : ℝ) / vIn) = 1 by field_simp [hv.ne', hN_pos.ne']]

/-- Exact $N$-dimensional Gaussian-smoothed MMSE–Fisher identity: for any probability measure `μX`
on `EuclideanSpace ℝ (Fin N)` and `vIn > 0`, the mean-squared error of the Tweedie posterior mean
estimator equals `N * vIn - vIn ^ 2 * densityFisherInfo p`. -/
theorem mmse_condSmoothed_eq {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    (∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) vIn
        (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) (x + z))‖ ^ 2 *
      isotropicGaussianPDF vIn z) ∂μX) =
      (N : ℝ) * vIn - vIn ^ 2 * densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) :=
    by
  set p := condSmoothedJointDensity μX (fun _ ↦ 1) vIn
  have hshift : ∀ x : EuclideanSpace ℝ (Fin N),
      (∫ z, ‖x - sisoPosteriorMean (x + z) vIn (scoreFn p (x + z))‖ ^ 2 *
        isotropicGaussianPDF vIn z) =
      ∫ u, ‖(u - x) + vIn • scoreFn p u‖ ^ 2 * gaussKernel N vIn u x := fun x ↦ by
    rw [← integral_add_left_eq_self
      (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖(u - x) + vIn • scoreFn p u‖ ^ 2 *
        gaussKernel N vIn u x) x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [gaussKernel_apply, show x + z - x = z by abel, sisoPosteriorMean_apply,
        show x - (x + z + vIn • scoreFn p (x + z)) = -(z + vIn • scoreFn p (x + z)) by abel,
        norm_neg])
  simp_rw [hshift]
  have hs_cont := (differentiable_scoreFn_smoothed_one μX hv).continuous
  have h1 : Integrable
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ‖q.1 - q.2‖ ^ 2 * gaussKernel N vIn q.1 q.2) (volume.prod μX) :=
    ((integrable_prod_div_sq_mul_gaussKernel μX hv).const_mul (vIn ^ 2)).congr
      (ae_of_all _ fun q ↦ by dsimp only; field_simp [hv.ne'])
  have h3 : Integrable
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ‖scoreFn p q.1‖ ^ 2 * gaussKernel N vIn q.1 q.2) (volume.prod μX) := by
    have hm3 : Continuous
        (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          ‖scoreFn p q.1‖ ^ 2 * gaussKernel N vIn q.1 q.2) :=
      ((hs_cont.comp continuous_fst).norm.pow 2).mul (continuous_gaussKernel_uncurry' vIn)
    refine (integrable_prod_iff hm3.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun u ↦ by dsimp only; exact (integrable_gaussKernel_one μX hv u).const_mul _,
        (integrable_norm_scoreFn_sq_mul_condSmoothed_one μX hv).congr (ae_of_all _ fun u ↦ ?_)⟩
    dsimp only
    have hnn : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖‖scoreFn p u‖ ^ 2 * gaussKernel N vIn u x‖) =
        fun x ↦ ‖scoreFn p u‖ ^ 2 * gaussKernel N vIn u x :=
      funext fun x ↦ Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_nonneg vIn u x))
    rw [hnn, integral_const_mul]; simp only [p, condSmoothedJointDensity_apply, mul_one]
  have h2 : Integrable
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ⟪q.1 - q.2, scoreFn p q.1⟫ * gaussKernel N vIn q.1 q.2) (volume.prod μX) := by
    refine ((h1.const_mul 2⁻¹).add (h3.const_mul 2⁻¹)).mono'
      (((continuous_fst.sub continuous_snd).inner (hs_cont.comp continuous_fst)).mul
        (continuous_gaussKernel_uncurry' vIn)).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg vIn q.1 q.2)]
    have hcs : |⟪q.1 - q.2, scoreFn p q.1⟫| ≤
        2⁻¹ * ‖q.1 - q.2‖ ^ 2 + 2⁻¹ * ‖scoreFn p q.1‖ ^ 2 := by
      nlinarith [abs_real_inner_le_norm (q.1 - q.2) (scoreFn p q.1),
        sq_nonneg (‖q.1 - q.2‖ - ‖scoreFn p q.1‖)]
    exact (mul_le_mul_of_nonneg_right hcs (gaussKernel_nonneg vIn q.1 q.2)).trans_eq
      (by simp only [Pi.add_apply]; ring)
  have htot : Integrable
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ‖(q.1 - q.2) + vIn • scoreFn p q.1‖ ^ 2 * gaussKernel N vIn q.1 q.2) (volume.prod μX) :=
    (((h1.add (h2.const_mul (2 * vIn))).add (h3.const_mul (vIn ^ 2)))).congr
      (ae_of_all _ fun q ↦ by
        simp only [Pi.add_apply]; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hv,
          mul_pow, real_inner_smul_right]; ring)
  rw [← integral_integral_swap htot]
  have hu : ∀ u : EuclideanSpace ℝ (Fin N),
      (∫ x, ‖(u - x) + vIn • scoreFn p u‖ ^ 2 * gaussKernel N vIn u x ∂μX) =
      (∫ x, ‖u - x‖ ^ 2 * gaussKernel N vIn u x ∂μX) - vIn ^ 2 * (‖scoreFn p u‖ ^ 2 * p u) := by
    intro u
    have hi1 : Integrable (fun x ↦ ‖u - x‖ ^ 2 * gaussKernel N vIn u x) μX :=
      ((integrable_sq_mul_gaussKernel μX hv u).const_mul (vIn ^ 2)).congr
        (ae_of_all μX fun x ↦ by dsimp only; field_simp [hv.ne'])
    have hik := integrable_gaussKernel_one μX hv u
    have hig := integrable_grad_gaussKernel_one μX hv u
    have hi_g2 : Integrable
        (fun x ↦ (-2 * vIn ^ 2) * ⟪scoreFn p u, gradient (fun w ↦ gaussKernel N vIn w x) u⟫) μX :=
      (hig.const_inner (𝕜 := ℝ) (scoreFn p u)).const_mul (-2 * vIn ^ 2)
    have hi_k2 := hik.const_mul (vIn ^ 2 * ‖scoreFn p u‖ ^ 2)
    have hi_gk : Integrable (fun x ↦
        (-2 * vIn ^ 2) * ⟪scoreFn p u, gradient (fun w ↦ gaussKernel N vIn w x) u⟫ +
          (vIn ^ 2 * ‖scoreFn p u‖ ^ 2) * gaussKernel N vIn u x) μX := hi_g2.add hi_k2
    rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦
          ‖(u - x) + vIn • scoreFn p u‖ ^ 2 * gaussKernel N vIn u x) = fun x ↦
        ‖u - x‖ ^ 2 * gaussKernel N vIn u x +
          ((-2 * vIn ^ 2) * ⟪scoreFn p u, gradient (fun w ↦ gaussKernel N vIn w x) u⟫ +
            (vIn ^ 2 * ‖scoreFn p u‖ ^ 2) * gaussKernel N vIn u x) from funext fun x ↦ by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hv, mul_pow,
          real_inner_smul_right, (hasGradientAt_gaussKernel hv u x).gradient, real_inner_smul_right,
          real_inner_comm (u - x)]; field_simp [hv.ne']; ring]
    rw [integral_add hi1 hi_gk, integral_add hi_g2 hi_k2, integral_const_mul,
      integral_const_mul, integral_inner hig (scoreFn p u),
      ← (hasGrad_smoothed_one μX hv u).gradient,
      show ∫ x, gaussKernel N vIn u x ∂μX = p u by simp [p, condSmoothedJointDensity_apply]]
    have hp_pos := condSmoothedJointDensity_one_pos μX hv u
    rw [scoreFn_eq_inv_smul_gradient (hasGrad_smoothed_one μX hv u).differentiableAt hp_pos,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hp_pos]
    field_simp [hp_pos.ne']; ring
  simp_rw [hu]
  rw [integral_sub h1.integral_prod_left
    ((integrable_norm_scoreFn_sq_mul_condSmoothed_one μX hv).const_mul (vIn ^ 2)),
    integral_integral_swap h1, integral_const_mul,
    ← densityFisherInfo_eq_integral_norm_scoreFn_sq p]
  simp_rw [integral_norm_sq_mul_gaussKernel hv]
  rw [integral_const, probReal_univ, one_smul]

/-- Per-symbol MMSE identity (`vPost = mmse / N = vIn * alpha`) for Gaussian-smoothed priors
when `N > 0` and `vIn > 0`. -/
theorem perSymbol_mmse_condSmoothed_eq {N : ℕ} (hN : 0 < N)
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    (N : ℝ)⁻¹ * (∫ x, (∫ z, ‖x - sisoPosteriorMean (x + z) vIn
        (scoreFn (condSmoothedJointDensity μX (fun _ ↦ 1) vIn) (x + z))‖ ^ 2 *
      isotropicGaussianPDF vIn z) ∂μX) = sisoPosteriorVar vIn (onsagerCoeff N vIn
        (densityFisherInfo (condSmoothedJointDensity μX (fun _ ↦ 1) vIn))) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [mmse_condSmoothed_eq μX hv, sisoPosteriorVar_apply, onsagerCoeff_apply]; field_simp [hN_ne]

/-- Conditional-on-$Y$ MMSE–Fisher and per-symbol posterior variance identity: integrating
slice-wise conditional MMSE against the observation probability density `pY` yields
`N * vIn - vIn ^ 2 * condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY` and per-symbol
posterior variance `sisoPosteriorVar vIn (onsagerCoeff N vIn J)` where
`J = condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY`. -/
theorem cond_mmse_eq_and_perSymbol_onsager {N M : ℕ} (hN : 0 < N)
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N)))
    (hμ : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {pY : EuclideanSpace ℝ (Fin M) → ℝ} (hpY : IsProbabilityDensity pY)
    {vIn : ℝ} (hv : 0 < vIn)
    (hJ_int : Integrable (fun y ↦
      densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) * pY y) volume) :
    (∫ y, (∫ x, (∫ z,
        ‖x - sisoPosteriorMean (x + z) vIn
          (condScoreFn (condSmoothedSliceDensity μXGivenY vIn) (x + z) y)‖ ^ 2 *
          isotropicGaussianPDF vIn z) ∂(μXGivenY y)) * pY y) =
      (N : ℝ) * vIn - vIn ^ 2 * condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY ∧
    (N : ℝ)⁻¹ * (∫ y, (∫ x, (∫ z,
        ‖x - sisoPosteriorMean (x + z) vIn
          (condScoreFn (condSmoothedSliceDensity μXGivenY vIn) (x + z) y)‖ ^ 2 *
          isotropicGaussianPDF vIn z) ∂(μXGivenY y)) * pY y) =
      sisoPosteriorVar vIn
        (onsagerCoeff N vIn (condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY)) ∧
    0 ≤ onsagerCoeff N vIn (condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hslice_fn : ∀ y, (fun u ↦ condSmoothedSliceDensity μXGivenY vIn u y) =
      condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn :=
    fun y ↦ funext fun u ↦ condSmoothedSliceDensity_apply μXGivenY vIn u y
  have hJ_eq : condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY =
      ∫ y, densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) * pY y := by
    rw [condFisherInfo_apply]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hslice_fn y])
  have hslice : ∀ y, (∫ x, (∫ z,
      ‖x - sisoPosteriorMean (x + z) vIn
        (condScoreFn (condSmoothedSliceDensity μXGivenY vIn) (x + z) y)‖ ^ 2 *
        isotropicGaussianPDF vIn z) ∂(μXGivenY y)) =
      (N : ℝ) * vIn - vIn ^ 2 *
        densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) := fun y ↦ by
    let _ := hμ y
    have hscore : ∀ u, condScoreFn (condSmoothedSliceDensity μXGivenY vIn) u y =
        scoreFn (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) u :=
      fun u ↦ by rw [condScoreFn_apply, hslice_fn y]
    simp_rw [hscore]
    exact mmse_condSmoothed_eq (μXGivenY y) hv
  have hmmse_eq : (∫ y, (∫ x, (∫ z,
      ‖x - sisoPosteriorMean (x + z) vIn
        (condScoreFn (condSmoothedSliceDensity μXGivenY vIn) (x + z) y)‖ ^ 2 *
        isotropicGaussianPDF vIn z) ∂(μXGivenY y)) * pY y) =
      (N : ℝ) * vIn - vIn ^ 2 * condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY := by
    simp_rw [hslice]
    rw [show (fun y ↦ ((N : ℝ) * vIn - vIn ^ 2 *
          densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn)) * pY y) =
        fun y ↦ ((N : ℝ) * vIn) * pY y - vIn ^ 2 *
          (densityFisherInfo (condSmoothedJointDensity (μXGivenY y) (fun _ ↦ 1) vIn) * pY y)
        from funext fun _ ↦ by ring,
      integral_sub (hpY.integrable.const_mul ((N : ℝ) * vIn)) (hJ_int.const_mul (vIn ^ 2)),
      integral_const_mul, integral_const_mul, hpY.integral_eq_one, mul_one, hJ_eq]
  have hJ_le : condFisherInfo (condSmoothedSliceDensity μXGivenY vIn) pY ≤ (N : ℝ) / vIn := by
    rw [hJ_eq]
    refine (integral_mono hJ_int (hpY.integrable.const_mul ((N : ℝ) / vIn)) fun y ↦ ?_).trans_eq ?_
    · let _ := hμ y
      exact mul_le_mul_of_nonneg_right (densityFisherInfo_condSmoothed_le (μXGivenY y) hv)
        (hpY.nonneg y)
    · rw [integral_const_mul, hpY.integral_eq_one, mul_one]
  refine ⟨hmmse_eq, ?_, ?_⟩
  · rw [hmmse_eq, sisoPosteriorVar_apply, onsagerCoeff_apply]; field_simp [hN_ne]
  · rw [onsagerCoeff_apply]
    linarith [mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ vIn / (N : ℝ)),
      show (vIn / (N : ℝ)) * ((N : ℝ) / vIn) = 1 by field_simp [hv.ne', hN_ne]]

/-- Mutual information curve $I(X; X + Z) = h(P_0 * \mathcal{N}(0, v)) - \frac{1}{2}\log(2\pi e v)$
of a scalar additive Gaussian channel with prior `P₀ : Measure ℝ` and noise variance `v`. -/
noncomputable def scalarAwgnMI (P₀ : Measure ℝ) (v : ℝ) : ℝ :=
  (diffEntropy (P₀ ∗ gaussianReal 0 v.toNNReal)).toReal -
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)

theorem scalarAwgnMI_def (P₀ : Measure ℝ) :
    scalarAwgnMI P₀ = fun v ↦ (diffEntropy (P₀ ∗ gaussianReal 0 v.toNNReal)).toReal -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) := by rfl

@[simp, grind =]
theorem scalarAwgnMI_apply (P₀ : Measure ℝ) (v : ℝ) :
    scalarAwgnMI P₀ v = (diffEntropy (P₀ ∗ gaussianReal 0 v.toNNReal)).toReal -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) := by rfl

/-- Scalar de Bruijn identity for the AWGN mutual information curve: for any probability measure
`P₀` with finite second moment and `v > 0`, `d/dv I(X; X + Z) = (1/2) J(X + Z) - 1 / (2v)`. -/
theorem hasDerivAt_scalarAwgnMI_deBruijn {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (scalarAwgnMI P₀)
      (2⁻¹ * (locationFisherInfo (P₀ ∗ gaussianReal 0 v.toNNReal)).toReal - (2 * v)⁻¹) v := by
  rw [scalarAwgnMI_def]
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Real.exp 1 * s)
      (2 * Real.pi * Real.exp 1) v := by
    simpa only [mul_one] using (hasDerivAt_id' v).const_mul (2 * Real.pi * Real.exp 1)
  exact (hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 hv).sub
    (((hd_lin.log (mul_pos hc hv).ne').const_mul 2⁻¹).congr_deriv (by field_simp [hc.ne', hv.ne']))

/-- Scalar I–MMSE identity for the AWGN mutual information curve: for any probability measure `P₀`
with finite second moment and `v > 0`, `d/dv I(X; X + Z) = -mmse(v) / (2 v^2)`. -/
theorem hasDerivAt_scalarAwgnMI_immse {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (scalarAwgnMI P₀)
      (-(2 * v ^ 2)⁻¹ * gaussianMMSE P₀ h2 (Real.toNNReal_pos.mpr hv).ne') v := by
  have hvn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  refine (hasDerivAt_scalarAwgnMI_deBruijn h2 hv).congr_deriv ?_
  rw [gaussianMMSE_eq_sub_sq_mul_locationFisherInfo P₀ h2 hvn, Real.coe_toNNReal v hv.le]
  field_simp [hv.ne']; ring

/-- Concrete scalar de Bruijn and I–MMSE Onsager consistency: equating the derivatives
`hasDerivAt_scalarAwgnMI_deBruijn` and `hasDerivAt_scalarAwgnMI_immse` of `scalarAwgnMI P₀` via
`HasDerivAt.unique` recovers `gaussianMMSE = sisoPosteriorVar vIn (onsagerCoeff 1 vIn J)`. -/
theorem scalarAwgnMI_deBruijn_immse_onsager {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {vIn : ℝ} (hv : 0 < vIn) :
    gaussianMMSE P₀ h2 (Real.toNNReal_pos.mpr hv).ne' =
      sisoPosteriorVar vIn
        (onsagerCoeff 1 vIn (locationFisherInfo (P₀ ∗ gaussianReal 0 vIn.toNNReal)).toReal) := by
  have heq := (hasDerivAt_scalarAwgnMI_deBruijn h2 hv).unique (hasDerivAt_scalarAwgnMI_immse h2 hv)
  have hmul := congr_arg (fun t ↦ -(2 * vIn ^ 2) * t) heq
  rw [sisoPosteriorVar_apply, onsagerCoeff_apply, Nat.cast_one, div_one]
  have h1 : -(2 * vIn ^ 2) *
      (-(2 * vIn ^ 2)⁻¹ * gaussianMMSE P₀ h2 (Real.toNNReal_pos.mpr hv).ne') =
      gaussianMMSE P₀ h2 (Real.toNNReal_pos.mpr hv).ne' := by field_simp [hv.ne']
  have h2' : -(2 * vIn ^ 2) *
      (2⁻¹ * (locationFisherInfo (P₀ ∗ gaussianReal 0 vIn.toNNReal)).toReal - (2 * vIn)⁻¹) =
      vIn * (1 - vIn * (locationFisherInfo (P₀ ∗ gaussianReal 0 vIn.toNNReal)).toReal) := by
    field_simp [hv.ne']; ring
  linarith

/-- Mutual information curve $I(X; X + Z) = \sum_{i=1}^N I(X_i; X_i + Z_i)$ of an $N$-dimensional
product-prior AWGN channel with coordinate priors `P : Fin N → Measure ℝ` and noise variance `v`. -/
noncomputable def productAwgnMI {N : ℕ} (P : Fin N → Measure ℝ) (v : ℝ) : ℝ :=
  ∑ i : Fin N, scalarAwgnMI (P i) v

theorem productAwgnMI_def {N : ℕ} (P : Fin N → Measure ℝ) :
    productAwgnMI P = fun v ↦ ∑ i : Fin N, scalarAwgnMI (P i) v := by rfl

@[simp, grind =]
theorem productAwgnMI_apply {N : ℕ} (P : Fin N → Measure ℝ) (v : ℝ) :
    productAwgnMI P v = ∑ i : Fin N, scalarAwgnMI (P i) v := by rfl

/-- $N$-dimensional product-prior de Bruijn identity:
`d/dv I(X; X + Z) = (1/2) ∑_i J(X_i + Z_i) - N / (2v)`. -/
theorem hasDerivAt_productAwgnMI_deBruijn {N : ℕ} (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (h2 : ∀ i, MemLp id 2 (P i)) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (productAwgnMI P)
      (2⁻¹ * (∑ i : Fin N, (locationFisherInfo (P i ∗ gaussianReal 0 v.toNNReal)).toReal) -
        (N : ℝ) / (2 * v)) v := by
  rw [productAwgnMI_def]
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasDerivAt_scalarAwgnMI_deBruijn (h2 i) hv).congr_deriv ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

/-- $N$-dimensional product-prior I–MMSE identity:
`d/dv I(X; X + Z) = -(2 v^2)⁻¹ * ∑_i mmse_i(v)`. -/
theorem hasDerivAt_productAwgnMI_immse {N : ℕ} (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (h2 : ∀ i, MemLp id 2 (P i)) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (productAwgnMI P)
      (-(2 * v ^ 2)⁻¹ *
        ∑ i : Fin N, gaussianMMSE (P i) (h2 i) (Real.toNNReal_pos.mpr hv).ne') v := by
  rw [productAwgnMI_def]
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasDerivAt_scalarAwgnMI_immse (h2 i) hv).congr_deriv (Finset.mul_sum _ _ _).symm

/-- $N$-dimensional product-prior de Bruijn and I–MMSE Onsager derivation: equating the two
derivatives of `productAwgnMI P` via `HasDerivAt.unique` yields `mmse = N * vIn - vIn^2 * J` and
per-symbol `mmse / N = sisoPosteriorVar vIn (onsagerCoeff N vIn J)`. -/
theorem productAwgnMI_deBruijn_immse_onsager {N : ℕ} (hN : 0 < N) (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (h2 : ∀ i, MemLp id 2 (P i)) {vIn : ℝ} (hv : 0 < vIn) :
    (∑ i : Fin N, gaussianMMSE (P i) (h2 i) (Real.toNNReal_pos.mpr hv).ne') =
      (N : ℝ) * vIn - vIn ^ 2 *
        (∑ i : Fin N, (locationFisherInfo (P i ∗ gaussianReal 0 vIn.toNNReal)).toReal) ∧
    (N : ℝ)⁻¹ * (∑ i : Fin N, gaussianMMSE (P i) (h2 i) (Real.toNNReal_pos.mpr hv).ne') =
      sisoPosteriorVar vIn (onsagerCoeff N vIn
        (∑ i : Fin N, (locationFisherInfo (P i ∗ gaussianReal 0 vIn.toNNReal)).toReal)) := by
  set J := ∑ i : Fin N, (locationFisherInfo (P i ∗ gaussianReal 0 vIn.toNNReal)).toReal
  set mmse := ∑ i : Fin N, gaussianMMSE (P i) (h2 i) (Real.toNNReal_pos.mpr hv).ne'
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have heq := (hasDerivAt_productAwgnMI_deBruijn P h2 hv).unique
    (hasDerivAt_productAwgnMI_immse P h2 hv)
  have hmul := congr_arg (fun t ↦ -(2 * vIn ^ 2) * t) heq
  have hmmse : mmse = (N : ℝ) * vIn - vIn ^ 2 * J := by
    have h1 : -(2 * vIn ^ 2) * (-(2 * vIn ^ 2)⁻¹ * mmse) = mmse := by field_simp [hv.ne']
    have h2' : -(2 * vIn ^ 2) * (2⁻¹ * J - (N : ℝ) / (2 * vIn)) =
        (N : ℝ) * vIn - vIn ^ 2 * J := by field_simp [hv.ne']; ring
    dsimp only [J, mmse] at h1 h2' ⊢
    linarith
  exact ⟨hmmse, by rw [hmmse, sisoPosteriorVar_apply, onsagerCoeff_apply]; field_simp [hN_ne]⟩

end InfoTheoreticOnsager

end Papers.arxiv_2601_07095
