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

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2601_07095.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Data-Driven Score Estimation, Implicit Scores, and Denoising Score Matching (`arXiv:2601.07095v1`)

Mini-batch Fisher-information and Onsager estimation, pre-trained denoiser implicit scores via
reverse Tweedie inversion, unconditional Denoising Score Matching (DSM) and Vincent's equivalence
to Explicit Score Matching (ESM), conditional DSM, and multi-noise-scale DSM training for Tadashi
Wadayama and Takumi Takahashi, *"Score-Based VAMP with Fisher-Information-Based Onsager Correction"*
(`arXiv:2601.07095v1`, `main.tex`).

## Main declarations and source correspondence (`main.tex`)

- Sections III-E & V-B (lines 864–897, 1115–1140, `\eqref{eq:lscore}`): `empiricalFisher`,
  `empiricalFisher_nonneg`, `empiricalOnsager`, `integral_empiricalFisher`,
  `integral_empiricalOnsager`, `mse_empiricalFisher`.
- Section III-F (lines 898–923, `\eqref{eq:reverse_tweedie}`): `implicitScore`,
  `sisoPosteriorMean_implicitScore`, `implicitScore_sisoPosteriorMean`,
  `empiricalFisher_implicitScore`, `norm_implicitScore_sub`.
- Section V-A (lines 1075–1114): `dsmSmoothedDensity`, `dsmSmoothedDensity_pos`,
  `hasGradientAt_dsmSmoothedDensity`, `dsmKernelLoss`, `dsmTractableLoss`,
  `explicitScoreMatchingLoss`, `dsmKernelLoss_eq_dsmTractableLoss`,
  `dsmTractableLoss_eq_explicitScoreMatchingLoss_add_const`, `explicitScoreMatchingLoss_scoreFn`,
  `dsmTractableLoss_scoreFn_le`, `dsmKernelLoss_scoreFn_le`.
- Section V-A conditional DSM & Section VII-B3 multi-scale DSM (lines 1110, 1495–1503):
  `condDsmKernelLoss`, `condDsmTractableLoss`, `condDsmKernelLoss_eq_condDsmTractableLoss`,
  `dsmTractableLoss_condScoreFn_le`, `condDsmTractableLoss_scoreFn_le`,
  `condDsmKernelLoss_scoreFn_le`, `multiScaleDsmLoss`, `multiScaleDsmLoss_trueScore_le`,
  `multiScaleDsmLoss_trueScore_le_of_ae_ge`.

## Formalization Notes: None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_07095

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### 1. Mini-Batch Fisher Information and Onsager Estimation -/

section EmpiricalFisher

/-- Mini-batch Fisher estimator $\hat{J} = B^{-1} \sum_{i=1}^B \|s(z_i)\|^2$. -/
noncomputable def empiricalFisher {α : Type*} {N B : ℕ}
    (s : α → EuclideanSpace ℝ (Fin N)) (batch : Fin B → α) : ℝ :=
  (B : ℝ)⁻¹ * ∑ i : Fin B, ‖s (batch i)‖ ^ 2
theorem empiricalFisher_def {α : Type*} {N B : ℕ} (s : α → Euc N) (batch : Fin B → α) :
    empiricalFisher s batch = (B : ℝ)⁻¹ * ∑ i, ‖s (batch i)‖ ^ 2 := by rfl
@[simp, grind =] theorem empiricalFisher_apply {α : Type*} {N B : ℕ} (s : α → Euc N)
    (batch : Fin B → α) : empiricalFisher s batch = (B : ℝ)⁻¹ * ∑ i, ‖s (batch i)‖ ^ 2 := by rfl

/-- Nonnegativity of the mini-batch Fisher information estimator `empiricalFisher`. -/
theorem empiricalFisher_nonneg {α : Type*} {N B : ℕ}
    (s : α → EuclideanSpace ℝ (Fin N)) (batch : Fin B → α) : 0 ≤ empiricalFisher s batch :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Mini-batch plug-in Onsager estimator `1 - (vIn / N) * empiricalFisher`. -/
noncomputable def empiricalOnsager {α : Type*} (N B : ℕ) (vIn : ℝ)
    (s : α → EuclideanSpace ℝ (Fin N)) (batch : Fin B → α) : ℝ :=
  onsagerCoeff N vIn (empiricalFisher s batch)
theorem empiricalOnsager_def {α : Type*} (N B : ℕ) (vIn : ℝ) (s : α → Euc N) (batch : Fin B → α) :
    empiricalOnsager N B vIn s batch = onsagerCoeff N vIn (empiricalFisher s batch) := by rfl
@[simp, grind =] theorem empiricalOnsager_apply {α : Type*} (N B : ℕ) (vIn : ℝ) (s : α → Euc N)
    (batch : Fin B → α) :
    empiricalOnsager N B vIn s batch = onsagerCoeff N vIn (empiricalFisher s batch) := by rfl

/-- Unbiasedness of `empiricalFisher` for `B > 0` samples `Z i` with common law `ν`. -/
theorem integral_empiricalFisher {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} {N B : ℕ} (hB : 0 < B)
    {s : α → EuclideanSpace ℝ (Fin N)} {Z : Fin B → Ω → α}
    (hZ : ∀ i, HasLaw (Z i) ν μ) (hs : Integrable (fun a ↦ ‖s a‖ ^ 2) ν) :
    ∫ ω, empiricalFisher s (fun i ↦ Z i ω) ∂μ = ∫ a, ‖s a‖ ^ 2 ∂ν := by
  have hint (i : Fin B) : Integrable (fun ω ↦ ‖s (Z i ω)‖ ^ 2) μ := (hZ i).integrable_fun_comp hs
  have hexp (i : Fin B) : ∫ ω, ‖s (Z i ω)‖ ^ 2 ∂μ = ∫ a, ‖s a‖ ^ 2 ∂ν :=
    (hZ i).integral_comp (f := fun a ↦ ‖s a‖ ^ 2) hs.aestronglyMeasurable
  simp_rw [empiricalFisher_apply]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hB.ne') _

/-- Unbiasedness of `empiricalOnsager` on a probability space `(Ω, μ)` for `B > 0` samples `Z i`. -/
theorem integral_empiricalOnsager {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α} {N B : ℕ} (hB : 0 < B) (vIn : ℝ)
    {s : α → EuclideanSpace ℝ (Fin N)} {Z : Fin B → Ω → α}
    (hZ : ∀ i, HasLaw (Z i) ν μ) (hs : Integrable (fun a ↦ ‖s a‖ ^ 2) ν) :
    ∫ ω, empiricalOnsager N B vIn s (fun i ↦ Z i ω) ∂μ =
      onsagerCoeff N vIn (∫ a, ‖s a‖ ^ 2 ∂ν) := by
  have hEF : Integrable (fun ω ↦ empiricalFisher s (fun i ↦ Z i ω)) μ := by
    simp_rw [empiricalFisher_apply]
    exact (integrable_finsetSum _ fun i _ ↦ (hZ i).integrable_fun_comp hs).const_mul _
  simp_rw [empiricalOnsager_apply, onsagerCoeff_apply]
  rw [integral_sub (integrable_const (1 : ℝ)) (hEF.const_mul (vIn / N)), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_empiricalFisher hB hZ hs]

/-- Exact $O(1 / B)$ mean-squared error of `empiricalFisher` for `B > 0` i.i.d. samples `Z i`. -/
theorem mse_empiricalFisher {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α} {N B : ℕ} (hB : 0 < B)
    {s : α → EuclideanSpace ℝ (Fin N)} {Z : Fin B → Ω → α}
    (hZ : ∀ i, HasLaw (Z i) ν μ) (hindep : iIndepFun Z μ) (hLp : MemLp (fun a ↦ ‖s a‖ ^ 2) 2 ν) :
    ∫ ω, (empiricalFisher s (fun i ↦ Z i ω) - ∫ a, ‖s a‖ ^ 2 ∂ν) ^ 2 ∂μ =
      (B : ℝ)⁻¹ * variance (fun a ↦ ‖s a‖ ^ 2) ν := by
  have : IsProbabilityMeasure ν := (hZ ⟨0, hB⟩).isProbabilityMeasure_iff.mp inferInstance
  have hpi : HasLaw (fun ω (i : Fin B) ↦ Z i ω) (Measure.pi fun _ : Fin B ↦ ν) μ :=
    hindep.hasLaw_pi hZ
  let G : (Fin B → α) → ℝ := fun b ↦ ∑ i : Fin B, ‖s (b i)‖ ^ 2
  have hG_lp : MemLp G 2 (Measure.pi fun _ : Fin B ↦ ν) := memLp_finsetSum Finset.univ fun i _ ↦
    hLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin B ↦ ν) i)
  have hEF_eq : (fun ω ↦ empiricalFisher s (fun i ↦ Z i ω)) =
      fun ω ↦ (B : ℝ)⁻¹ * G (fun i ↦ Z i ω) := rfl
  have hEF_aem : AEMeasurable (fun ω ↦ empiricalFisher s (fun i ↦ Z i ω)) μ :=
    hEF_eq ▸ (hpi.memLp_fun_comp hG_lp).aemeasurable.const_mul _
  rw [← integral_empiricalFisher hB hZ (hLp.integrable one_le_two),
    ← variance_eq_integral hEF_aem, hEF_eq, variance_const_mul]
  have hvar_G : variance (fun ω ↦ G (fun i ↦ Z i ω)) μ =
      variance G (Measure.pi fun _ : Fin B ↦ ν) := by
    have hlawG := (hasLaw_map hG_lp.aemeasurable).fun_comp hpi
    rw [hlawG.variance_eq, variance_map aemeasurable_id hG_lp.aemeasurable, Function.id_comp]
  rw [hvar_G, show G = ∑ i : Fin B, fun b : Fin B → α ↦ ‖s (b i)‖ ^ 2 by
      ext b; simp [G, Finset.sum_apply],
    variance_sum_pi (fun _ ↦ hLp), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hB.ne']

end EmpiricalFisher

/-! ### 2. Pre-Trained Denoiser Implicit Score -/

section ImplicitScore

/-- Implicit score $\hat{s}(x_{\mathrm{in}}) = v_{\mathrm{in}}^{-1}(\eta(x_{\mathrm{in}}) -
x_{\mathrm{in}})$ extracted from a denoiser `eta` via the inverse Tweedie relation. -/
noncomputable def implicitScore {N : ℕ}
    (eta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  vIn⁻¹ • (eta xIn - xIn)
theorem implicitScore_def {N : ℕ} (eta : Euc N → Euc N) (vIn : ℝ) :
    implicitScore eta vIn = fun xIn ↦ vIn⁻¹ • (eta xIn - xIn) := by rfl
@[simp, grind =] theorem implicitScore_apply {N : ℕ} (eta : Euc N → Euc N) (vIn : ℝ)
    (xIn : Euc N) : implicitScore eta vIn xIn = vIn⁻¹ • (eta xIn - xIn) := by rfl

/-- Applying `sisoPosteriorMean` to `implicitScore eta vIn` recovers `eta xIn` when `vIn ≠ 0`. -/
theorem sisoPosteriorMean_implicitScore {N : ℕ}
    (eta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {vIn : ℝ} (hv : vIn ≠ 0)
    (xIn : EuclideanSpace ℝ (Fin N)) :
    sisoPosteriorMean xIn vIn (implicitScore eta vIn xIn) = eta xIn := by
  rw [sisoPosteriorMean_apply, implicitScore_apply, smul_inv_smul₀ hv, add_sub_cancel]

/-- Extracting `implicitScore` from `x ↦ sisoPosteriorMean x vIn (s x)` recovers `s` (`vIn ≠ 0`). -/
theorem implicitScore_sisoPosteriorMean {N : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {vIn : ℝ} (hv : vIn ≠ 0)
    (xIn : EuclideanSpace ℝ (Fin N)) :
    implicitScore (fun x ↦ sisoPosteriorMean x vIn (s x)) vIn xIn = s xIn := by
  rw [implicitScore_apply, sisoPosteriorMean_apply, add_sub_cancel_left, inv_smul_smul₀ hv]

/-- Plug-in mini-batch Fisher estimator for `implicitScore` via residual norms (`vIn ≠ 0`). -/
theorem empiricalFisher_implicitScore {N B : ℕ}
    (eta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {vIn : ℝ} (hv : vIn ≠ 0)
    (batch : Fin B → EuclideanSpace ℝ (Fin N)) :
    empiricalFisher (implicitScore eta vIn) batch =
      (B : ℝ)⁻¹ * ∑ i : Fin B, ‖eta (batch i) - batch i‖ ^ 2 / vIn ^ 2 := by
  rw [empiricalFisher_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eq_div_iff (pow_ne_zero 2 hv), implicitScore_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inv_pow, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hv), one_mul]

/-- Pointwise error between `implicitScore eta vIn` and any score `s` for `vIn > 0`. -/
theorem norm_implicitScore_sub {N : ℕ}
    (eta s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) {vIn : ℝ} (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) :
    ‖implicitScore eta vIn xIn - s xIn‖ =
      vIn⁻¹ * ‖eta xIn - sisoPosteriorMean xIn vIn (s xIn)‖ := by
  have hdiff : implicitScore eta vIn xIn - s xIn =
      vIn⁻¹ • (eta xIn - sisoPosteriorMean xIn vIn (s xIn)) := by
    symm
    rw [sisoPosteriorMean_apply, show eta xIn - (xIn + vIn • s xIn) =
      (eta xIn - xIn) - vIn • s xIn by abel, smul_sub, inv_smul_smul₀ hv.ne', implicitScore_apply]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]

end ImplicitScore

/-! ### 3. Denoising Score Matching and Vincent's Equivalence -/

section DenoisingScoreMatching

/-- Gaussian-smoothed marginal density $p(u) = \int p(u \mid x)\,\mathrm{d}\mu_X(x)$ at `vIn`. -/
noncomputable def dsmSmoothedDensity {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (vIn : ℝ) (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ x, gaussKernel N vIn u x ∂μX
theorem dsmSmoothedDensity_def {N : ℕ} (μX : Measure (Euc N)) (vIn : ℝ) :
    dsmSmoothedDensity μX vIn = fun u ↦ ∫ x, gaussKernel N vIn u x ∂μX := by rfl
@[simp, grind =] theorem dsmSmoothedDensity_apply {N : ℕ} (μX : Measure (Euc N)) (vIn : ℝ)
    (u : Euc N) : dsmSmoothedDensity μX vIn u = ∫ x, gaussKernel N vIn u x ∂μX := by rfl

private lemma gaussKernel_le_const {N : ℕ} {vIn : ℝ} (hv : 0 < vIn) (u x : Euc N) :
    gaussKernel N vIn u x ≤ (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) := by
  rw [gaussKernel_of_pos hv]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma norm_sq_mul_gaussKernel_le {N : ℕ} {vIn : ℝ} (hv : 0 < vIn) (u x : Euc N) :
    ‖u - x‖ ^ 2 * gaussKernel N vIn u x ≤ (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (2 * vIn) := by
  set y := ‖u - x‖ ^ 2 / (2 * vIn)
  have hy_le : y * Real.exp (-y) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp y] : y ≤ Real.exp y)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have h2 : ‖u - x‖ ^ 2 * Real.exp (-y) ≤ 2 * vIn := by
    have hrew : ‖u - x‖ ^ 2 * Real.exp (-y) = 2 * vIn * (y * Real.exp (-y)) := by
      dsimp only [y]; field_simp [hv.ne']
    nlinarith
  rw [gaussKernel_of_pos hv, show -‖u - x‖ ^ 2 / (2 * vIn) = -y by ring, ← mul_assoc,
    mul_comm (‖u - x‖ ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma norm_sub_mul_gaussKernel_le {N : ℕ} {vIn : ℝ} (hv : 0 < vIn) (u x : Euc N) :
    ‖u - x‖ * gaussKernel N vIn u x ≤ (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (vIn + 1 / 2) := by
  have ht : ‖u - x‖ ≤ (‖u - x‖ ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (‖u - x‖ - 1)]
  have hm := mul_le_mul_of_nonneg_right ht (gaussKernel_nonneg vIn u x)
  rw [show (‖u - x‖ ^ 2 + 1) / 2 * gaussKernel N vIn u x =
    (‖u - x‖ ^ 2 * gaussKernel N vIn u x + gaussKernel N vIn u x) / 2 by ring] at hm
  linarith [gaussKernel_le_const hv u x, norm_sq_mul_gaussKernel_le hv u x]

private lemma continuous_uncurry_gaussKernel (N : ℕ) (vIn : ℝ) :
    Continuous (fun p : Euc N × Euc N ↦ gaussKernel N vIn p.1 p.2) :=
  (funext fun p : Euc N × Euc N ↦ gaussKernel_apply N vIn p.1 p.2) ▸
    (contDiff_isotropicGaussianPDF vIn (k := 1)).continuous.comp (continuous_fst.sub continuous_snd)

private lemma continuous_swap_gaussKernel (N : ℕ) (vIn : ℝ) :
    Continuous (fun p : Euc N × Euc N ↦ gaussKernel N vIn p.2 p.1) :=
  (continuous_uncurry_gaussKernel N vIn).comp continuous_swap

private lemma integrable_gaussKernel_right {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : Euc N) :
    Integrable (fun x ↦ gaussKernel N vIn u x) μX :=
  (integrable_const ((2 * Real.pi * vIn) ^ (-(N : ℝ) / 2))).mono'
    ((continuous_uncurry_gaussKernel N vIn).comp (Continuous.prodMk_right u)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (gaussKernel_nonneg vIn u x)]; exact gaussKernel_le_const hv u x)

private lemma integrable_vec_gaussKernel {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : Euc N) :
    Integrable (fun x ↦ gaussKernel N vIn u x • (u - x)) μX :=
  (integrable_const ((2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (vIn + 1 / 2))).mono'
    (((continuous_uncurry_gaussKernel N vIn).comp (Continuous.prodMk_right u)).smul
      (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (gaussKernel_nonneg vIn u x), mul_comm]
      exact norm_sub_mul_gaussKernel_le hv u x)

/-- Positivity of `dsmSmoothedDensity μX vIn u` for any probability measure `μX` (`0 < vIn`). -/
theorem dsmSmoothedDensity_pos {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    0 < dsmSmoothedDensity μX vIn u := by
  have hsupp : Function.support (fun x ↦ gaussKernel N vIn u x) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (gaussKernel_pos hv u x).ne'
  rw [dsmSmoothedDensity_apply, integral_pos_iff_support_of_nonneg (gaussKernel_nonneg vIn u)
    (integrable_gaussKernel_right μX hv u), hsupp]; simp

/-- Spatial gradient of `dsmSmoothedDensity μX vIn` under any prior probability measure `μX`
(`vIn > 0`). -/
theorem hasGradientAt_dsmSmoothedDensity {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (dsmSmoothedDensity μX vIn)
      (-vIn⁻¹ • ∫ x, gaussKernel N vIn u x • (u - x) ∂μX) u := by
  let L : Euc N →L[ℝ] StrongDual ℝ (Euc N) :=
    (InnerProductSpace.toDual ℝ (Euc N)).toContinuousLinearEquiv.toContinuousLinearMap
  let F' : Euc N → Euc N → Euc N →L[ℝ] ℝ := fun w x ↦
    InnerProductSpace.toDual ℝ (Euc N) (-(gaussKernel N vIn w x / vIn) • (w - x))
  let M : ℝ := (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (vIn + 1 / 2) / vIn
  have hF'_meas : AEStronglyMeasurable (F' u) μX :=
    ((InnerProductSpace.toDual ℝ (Euc N)).continuous.comp
      ((((continuous_uncurry_gaussKernel N vIn).comp (Continuous.prodMk_right u)).div_const
        vIn).neg.smul (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hfderiv : HasFDerivAt (dsmSmoothedDensity μX vIn) (∫ x, F' u x ∂μX) u := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun w ↦ ((continuous_uncurry_gaussKernel N vIn).comp
        (Continuous.prodMk_right w)).aestronglyMeasurable)
      (integrable_gaussKernel_right μX hv u) hF'_meas ?_ (integrable_const M)
      (Filter.Eventually.of_forall fun x w _ ↦ (hasGradientAt_gaussKernel hv w x).hasFDerivAt)
    refine Filter.Eventually.of_forall fun x w _ ↦ ?_; dsimp only [F', M]
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos (gaussKernel_pos hv w x) hv), div_mul_eq_mul_div, mul_comm _ ‖w - x‖]
    exact div_le_div_of_nonneg_right (norm_sub_mul_gaussKernel_le hv w x) hv.le
  let gVec : Euc N → Euc N := fun x ↦ (-vIn⁻¹) • (gaussKernel N vIn u x • (u - x))
  have hgVec : Integrable gVec μX := (integrable_vec_gaussKernel μX hv u).smul (-vIn⁻¹)
  have hlin : (fun x ↦ F' u x) = fun x ↦ L (gVec x) := by
    ext x v; simp only [F', L, gVec, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, map_smul, InnerProductSpace.toDual_apply_apply, smul_apply,
      smul_eq_mul]; ring
  have hdual_eq : (∫ x, F' u x ∂μX) = InnerProductSpace.toDual ℝ (Euc N)
      (-vIn⁻¹ • ∫ x, gaussKernel N vIn u x • (u - x) ∂μX) := by
    rw [hlin, L.integral_comp_comm hgVec]; simp only [gVec, integral_smul]; rfl
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hfderiv.congr_fderiv hdual_eq).hasGradientAt

/-- Denoising Score Matching objective
$\mathbb{E}_{x, z}[\|s_\theta(x + z) - \nabla \log p(x + z \mid x)\|^2]$. -/
noncomputable def dsmKernelLoss {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N))) (vIn : ℝ)
    (sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ x, (∫ z, ‖sTheta (x + z) - scoreFn (fun u ↦ gaussKernel N vIn u x) (x + z)‖ ^ 2 *
    isotropicGaussianPDF vIn z) ∂μX
theorem dsmKernelLoss_def {N : ℕ} (μX : Measure (Euc N)) (vIn : ℝ) (sTheta : Euc N → Euc N) :
    dsmKernelLoss μX vIn sTheta = ∫ x, (∫ z, ‖sTheta (x + z) -
      scoreFn (fun u ↦ gaussKernel N vIn u x) (x + z)‖ ^ 2 * isotropicGaussianPDF vIn z) ∂μX := by
  rfl
@[simp, grind =] theorem dsmKernelLoss_apply {N : ℕ} (μX : Measure (Euc N)) (vIn : ℝ)
    (sTheta : Euc N → Euc N) : dsmKernelLoss μX vIn sTheta = ∫ x, (∫ z, ‖sTheta (x + z) -
      scoreFn (fun u ↦ gaussKernel N vIn u x) (x + z)‖ ^ 2 * isotropicGaussianPDF vIn z) ∂μX := by
  rfl

/-- Computationally tractable DSM loss
$\mathbb{E}_{x, z}[\|s_\theta(x + z) + v_{\mathrm{in}}^{-1} z\|^2]$. -/
noncomputable def dsmTractableLoss {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N))) (vIn : ℝ)
    (sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ x, (∫ z, ‖sTheta (x + z) + vIn⁻¹ • z‖ ^ 2 * isotropicGaussianPDF vIn z) ∂μX
theorem dsmTractableLoss_def {N : ℕ} (μX : Measure (Euc N)) (vIn : ℝ) (sTheta : Euc N → Euc N) :
    dsmTractableLoss μX vIn sTheta =
      ∫ x, (∫ z, ‖sTheta (x + z) + vIn⁻¹ • z‖ ^ 2 * isotropicGaussianPDF vIn z) ∂μX := by rfl
@[simp, grind =] theorem dsmTractableLoss_apply {N : ℕ} (μX : Measure (Euc N)) (vIn : ℝ)
    (sTheta : Euc N → Euc N) : dsmTractableLoss μX vIn sTheta =
      ∫ x, (∫ z, ‖sTheta (x + z) + vIn⁻¹ • z‖ ^ 2 * isotropicGaussianPDF vIn z) ∂μX := by rfl

/-- Explicit Score Matching loss $\int \|s_\theta(u) - s_p(u)\|^2 p(u)\,\mathrm{d}u$. -/
noncomputable def explicitScoreMatchingLoss {N : ℕ} (pXIn : EuclideanSpace ℝ (Fin N) → ℝ)
    (sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ u, ‖sTheta u - scoreFn pXIn u‖ ^ 2 * pXIn u
theorem explicitScoreMatchingLoss_def {N : ℕ} (pXIn : Euc N → ℝ) (sTheta : Euc N → Euc N) :
    explicitScoreMatchingLoss pXIn sTheta = ∫ u, ‖sTheta u - scoreFn pXIn u‖ ^ 2 * pXIn u := by rfl
@[simp, grind =] theorem explicitScoreMatchingLoss_apply {N : ℕ} (pXIn : Euc N → ℝ)
    (sTheta : Euc N → Euc N) :
    explicitScoreMatchingLoss pXIn sTheta = ∫ u, ‖sTheta u - scoreFn pXIn u‖ ^ 2 * pXIn u := by rfl

/-- Exact equality between `dsmKernelLoss` and `dsmTractableLoss` for `vIn > 0`. -/
theorem dsmKernelLoss_eq_dsmTractableLoss {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    {vIn : ℝ} (hv : 0 < vIn) (sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    dsmKernelLoss μX vIn sTheta = dsmTractableLoss μX vIn sTheta := by
  rw [dsmKernelLoss_apply, dsmTractableLoss_apply]; congr 1; ext x; congr 1; ext z
  rw [scoreFn_gaussKernel hv (x + z) x, add_sub_cancel_left, neg_smul, sub_neg_eq_add]

private noncomputable def shearAddEquiv (N : ℕ) : Euc N × Euc N ≃ᵐ Euc N × Euc N where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_left p.1 p.2)
  right_inv p := Prod.ext rfl (add_sub_cancel p.1 p.2)
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private lemma scoreFn_dsmSmoothedDensity_eq {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) (u : Euc N) :
    scoreFn (dsmSmoothedDensity μX vIn) u =
      (dsmSmoothedDensity μX vIn u)⁻¹ • (-vIn⁻¹ • ∫ x, gaussKernel N vIn u x • (u - x) ∂μX) := by
  have hg := hasGradientAt_dsmSmoothedDensity μX hv u
  rw [scoreFn_eq_inv_smul_gradient hg.differentiableAt (dsmSmoothedDensity_pos μX hv u),
    hg.gradient]

private lemma measurable_dsmSmoothedDensity {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] (vIn : ℝ) : Measurable (dsmSmoothedDensity μX vIn) := by
  have hs : StronglyMeasurable (fun u ↦ ∫ x, gaussKernel N vIn u x ∂μX) := by
    simpa only [] using
      (continuous_uncurry_gaussKernel N vIn).stronglyMeasurable.integral_prod_right' (ν := μX)
  rw [dsmSmoothedDensity_def]; exact hs.measurable

private lemma measurable_scoreFn_dsmSmoothedDensity {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    Measurable (scoreFn (dsmSmoothedDensity μX vIn)) := by
  have hc : Continuous (fun p : Euc N × Euc N ↦ gaussKernel N vIn p.1 p.2 • (p.1 - p.2)) :=
    (continuous_uncurry_gaussKernel N vIn).smul (continuous_fst.sub continuous_snd)
  have hs : StronglyMeasurable (fun u ↦ ∫ x, gaussKernel N vIn u x • (u - x) ∂μX) := by
    simpa only [] using hc.stronglyMeasurable.integral_prod_right' (ν := μX)
  rw [funext (scoreFn_dsmSmoothedDensity_eq μX hv)]
  exact (measurable_dsmSmoothedDensity μX vIn).inv.smul (hs.measurable.const_smul (-vIn⁻¹))

private lemma slice_cross_dsm {N : ℕ} (μX : Measure (Euc N)) [IsProbabilityMeasure μX]
    {vIn : ℝ} (hv : 0 < vIn) (w u : Euc N) :
    Integrable (fun x ↦ 2 * vIn⁻¹ * ⟪w, u - x⟫ * gaussKernel N vIn u x) μX ∧
    (∫ x, 2 * vIn⁻¹ * ⟪w, u - x⟫ * gaussKernel N vIn u x ∂μX) =
      -2 * ⟪w, scoreFn (dsmSmoothedDensity μX vIn) u⟫ * dsmSmoothedDensity μX vIn u := by
  have hv_int := integrable_vec_gaussKernel μX hv u
  have hp_pos := dsmSmoothedDensity_pos μX hv u
  have hrew : (fun x ↦ 2 * vIn⁻¹ * ⟪w, u - x⟫ * gaussKernel N vIn u x) =
      fun x ↦ 2 * vIn⁻¹ * ⟪w, gaussKernel N vIn u x • (u - x)⟫ := by
    ext x; rw [inner_smul_right]; ring
  have hin_int : Integrable (fun x ↦ ⟪w, gaussKernel N vIn u x • (u - x)⟫) μX :=
    (hv_int.inner_const w).congr (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  refine ⟨hrew ▸ hin_int.const_mul (2 * vIn⁻¹), ?_⟩
  have hscore_id : vIn⁻¹ • ∫ x, gaussKernel N vIn u x • (u - x) ∂μX =
      -(dsmSmoothedDensity μX vIn u • scoreFn (dsmSmoothedDensity μX vIn) u) := by
    rw [scoreFn_dsmSmoothedDensity_eq μX hv u, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul,
      neg_smul, neg_neg]
  rw [hrew, integral_const_mul, integral_inner hv_int w,
    show 2 * vIn⁻¹ * ⟪w, ∫ x, gaussKernel N vIn u x • (u - x) ∂μX⟫ =
      2 * ⟪w, vIn⁻¹ • ∫ x, gaussKernel N vIn u x • (u - x) ∂μX⟫ by rw [inner_smul_right]; ring,
    hscore_id, inner_neg_right, inner_smul_right]; ring

private lemma integrable_psi3_dsm {N : ℕ} (μX : Measure (Euc N)) [IsProbabilityMeasure μX]
    {vIn : ℝ} (hv : 0 < vIn) :
    Integrable (fun q : Euc N × Euc N ↦
      vIn⁻¹ ^ 2 * ‖q.2 - q.1‖ ^ 2 * gaussKernel N vIn q.2 q.1) (μX.prod volume) ∧
    (∫ q, vIn⁻¹ ^ 2 * ‖q.2 - q.1‖ ^ 2 * gaussKernel N vIn q.2 q.1 ∂(μX.prod volume)) =
      (N : ℝ) / vIn := by
  let S := shearAddEquiv N; have hmp := measurePreserving_prod_add μX (volume : Measure (Euc N))
  let Ψ₃ : Euc N × Euc N → ℝ := fun q ↦ vIn⁻¹ ^ 2 * ‖q.2 - q.1‖ ^ 2 * gaussKernel N vIn q.2 q.1
  let φ₁ : Euc N → ℝ := fun _ ↦ 1
  let φ₂ : Euc N → ℝ := fun z ↦ vIn⁻¹ ^ 2 * (‖z‖ ^ 2 * isotropicGaussianPDF vIn z)
  have hcomp (p : Euc N × Euc N) : (Ψ₃ ∘ S) p = φ₁ p.1 * φ₂ p.2 := by
    rcases p with ⟨x, z⟩; simp only [Function.comp_apply, S, shearAddEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Ψ₃, φ₁, φ₂, gaussKernel_apply, add_sub_cancel_left]; ring
  have hintS : Integrable (Ψ₃ ∘ S) (μX.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod
      ((integrable_norm_sq_mul_isotropicGaussianPDF vIn).const_mul (vIn⁻¹ ^ 2))).congr
      (Filter.Eventually.of_forall fun p ↦ (hcomp p).symm)
  refine ⟨(hmp.integrable_comp_emb S.measurableEmbedding).mp hintS, ?_⟩
  rw [← hmp.integral_comp S.measurableEmbedding Ψ₃]
  change ∫ p, (Ψ₃ ∘ S) p ∂(μX.prod volume) = _; simp_rw [hcomp]
  rw [integral_prod_mul, integral_const, probReal_univ, one_smul, one_mul,
    integral_const_mul, ← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF hv,
    finrank_euclideanSpace, Fintype.card_fin]; field_simp [hv.ne']

private lemma integrable_norm_scoreFn_sq_dsmSmoothedDensity {N : ℕ} (μX : Measure (Euc N))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn) :
    Integrable (fun u ↦ ‖scoreFn (dsmSmoothedDensity μX vIn) u‖ ^ 2 *
      dsmSmoothedDensity μX vIn u) volume := by
  let pXIn := dsmSmoothedDensity μX vIn
  let Ψ₃ : Euc N × Euc N → ℝ := fun q ↦ vIn⁻¹ ^ 2 * ‖q.2 - q.1‖ ^ 2 * gaussKernel N vIn q.2 q.1
  have hm : Measurable (fun u ↦ ‖scoreFn pXIn u‖ ^ 2 * pXIn u) :=
    ((measurable_scoreFn_dsmSmoothedDensity μX hv).norm.pow_const 2).mul
      (measurable_dsmSmoothedDensity μX vIn)
  refine (integrable_psi3_dsm μX hv).1.integral_prod_right.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (dsmSmoothedDensity_pos μX hv u).le)]
  have hsq_int : Integrable (fun x ↦ Ψ₃ (x, u)) μX := by
    have hc_sq : Continuous (fun x ↦ Ψ₃ (x, u)) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).mul
        ((continuous_uncurry_gaussKernel N vIn).comp (Continuous.prodMk_right u))
    refine (integrable_const
        (vIn⁻¹ ^ 2 * ((2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (2 * vIn)))).mono'
      hc_sq.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Ψ₃]; rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (gaussKernel_nonneg vIn u x)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sq_mul_gaussKernel_le hv u x) (sq_nonneg _)
  obtain ⟨hcross_int, hcross_val⟩ := slice_cross_dsm μX hv (scoreFn pXIn u) u
  have h3_int : Integrable (fun x ↦ ‖scoreFn pXIn u‖ ^ 2 * gaussKernel N vIn u x) μX :=
    (integrable_gaussKernel_right μX hv u).const_mul (‖scoreFn pXIn u‖ ^ 2)
  have h23_int : Integrable (fun x ↦ 2 * vIn⁻¹ * ⟪scoreFn pXIn u, u - x⟫ * gaussKernel N vIn u x +
      ‖scoreFn pXIn u‖ ^ 2 * gaussKernel N vIn u x) μX := hcross_int.add h3_int
  have hquad_nn : 0 ≤ ∫ x, ‖vIn⁻¹ • (u - x) + scoreFn pXIn u‖ ^ 2 * gaussKernel N vIn u x ∂μX :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (gaussKernel_nonneg vIn u x)
  have hexpand : (fun x ↦ ‖vIn⁻¹ • (u - x) + scoreFn pXIn u‖ ^ 2 * gaussKernel N vIn u x) =
      fun x ↦ Ψ₃ (x, u) + (2 * vIn⁻¹ * ⟪scoreFn pXIn u, u - x⟫ * gaussKernel N vIn u x +
        ‖scoreFn pXIn u‖ ^ 2 * gaussKernel N vIn u x) := by
    ext x; dsimp only [Ψ₃]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), mul_pow,
      inner_smul_left, conj_trivial, real_inner_comm]; ring
  rw [hexpand, integral_add hsq_int h23_int, integral_add hcross_int h3_int, hcross_val,
    integral_const_mul, real_inner_self_eq_norm_sq] at hquad_nn
  change 0 ≤ (∫ x, Ψ₃ (x, u) ∂μX) +
    (-2 * ‖scoreFn pXIn u‖ ^ 2 * pXIn u + ‖scoreFn pXIn u‖ ^ 2 * pXIn u) at hquad_nn
  linarith

/-- Vincent's Denoising Score Matching equivalence: for any prior probability measure `μX`,
`vIn > 0`, and measurable score model `sTheta` square-integrable against `dsmSmoothedDensity`,
`dsmTractableLoss` equals `explicitScoreMatchingLoss` plus `(N / vIn) - densityFisherInfo`. -/
theorem dsmTractableLoss_eq_explicitScoreMatchingLoss_add_const {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn)
    {sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hs_meas : Measurable sTheta)
    (hs_int : Integrable (fun u ↦ ‖sTheta u‖ ^ 2 * dsmSmoothedDensity μX vIn u) volume) :
    dsmTractableLoss μX vIn sTheta =
      explicitScoreMatchingLoss (dsmSmoothedDensity μX vIn) sTheta +
        ((N : ℝ) / vIn - densityFisherInfo (dsmSmoothedDensity μX vIn)) := by
  let pXIn := dsmSmoothedDensity μX vIn; let S := shearAddEquiv N
  have hmp : MeasurePreserving S (μX.prod volume) (μX.prod volume) :=
    measurePreserving_prod_add μX (volume : Measure (Euc N))
  let Ψ₁ : Euc N × Euc N → ℝ := fun q ↦ ‖sTheta q.2‖ ^ 2 * gaussKernel N vIn q.2 q.1
  let Ψ₂ : Euc N × Euc N → ℝ :=
    fun q ↦ 2 * vIn⁻¹ * ⟪sTheta q.2, q.2 - q.1⟫ * gaussKernel N vIn q.2 q.1
  let Ψ₃ : Euc N × Euc N → ℝ := fun q ↦ vIn⁻¹ ^ 2 * ‖q.2 - q.1‖ ^ 2 * gaussKernel N vIn q.2 q.1
  let Ψ : Euc N × Euc N → ℝ :=
    fun q ↦ ‖sTheta q.2 + vIn⁻¹ • (q.2 - q.1)‖ ^ 2 * gaussKernel N vIn q.2 q.1
  have hgk_meas := (continuous_swap_gaussKernel N vIn).measurable
  have hΨ₁_meas : Measurable Ψ₁ := ((hs_meas.comp measurable_snd).norm.pow_const 2).mul hgk_meas
  have hΨ₁ : Integrable Ψ₁ (μX.prod volume) := by
    refine (integrable_prod_iff' hΨ₁_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun u ↦
        (integrable_gaussKernel_right μX hv u).const_mul (‖sTheta u‖ ^ 2), ?_⟩
    refine hs_int.congr (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only [Ψ₁, pXIn]
    simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussKernel_nonneg vIn u _))]
    rw [integral_const_mul, dsmSmoothedDensity_apply]
  obtain ⟨hΨ₃, hI₃⟩ := integrable_psi3_dsm μX hv
  have hΨ₂_meas : Measurable Ψ₂ := (measurable_const.mul (continuous_inner.measurable.comp
    ((hs_meas.comp measurable_snd).prodMk (measurable_snd.sub measurable_fst)))).mul hgk_meas
  have hΨ₂ : Integrable Ψ₂ (μX.prod volume) := by
    refine (hΨ₁.add hΨ₃).mono' hΨ₂_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Ψ₁, Ψ₂, Ψ₃, Pi.add_apply]; have hgk_nn := gaussKernel_nonneg vIn q.2 q.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgk_nn, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hgk_nn
    have hcs : |2 * vIn⁻¹ * ⟪sTheta q.2, q.2 - q.1⟫| ≤
        2 * ‖sTheta q.2‖ * (vIn⁻¹ * ‖q.2 - q.1‖) := by
      rw [show 2 * vIn⁻¹ * ⟪sTheta q.2, q.2 - q.1⟫ =
          2 * ⟪sTheta q.2, vIn⁻¹ • (q.2 - q.1)⟫ by rw [inner_smul_right]; ring,
        abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)])) two_pos.le
    nlinarith [sq_nonneg (‖sTheta q.2‖ - vIn⁻¹ * ‖q.2 - q.1‖)]
  have hΨ_eq : Ψ = fun q ↦ Ψ₁ q + (Ψ₂ q + Ψ₃ q) := by
    ext q; dsimp only [Ψ, Ψ₁, Ψ₂, Ψ₃]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), mul_pow,
      inner_smul_right]; ring
  have hΨ₂₃ : Integrable (fun q ↦ Ψ₂ q + Ψ₃ q) (μX.prod volume) := hΨ₂.add hΨ₃
  have hΨ : Integrable Ψ (μX.prod volume) := hΨ_eq ▸ hΨ₁.add hΨ₂₃
  have hdsm : dsmTractableLoss μX vIn sTheta = ∫ q, Ψ q ∂(μX.prod volume) := by
    calc dsmTractableLoss μX vIn sTheta
        = ∫ x, (∫ z, (Ψ ∘ S) (x, z)) ∂μX := by
          rw [dsmTractableLoss_apply]; congr 1; ext x; congr 1; ext z
          simp [Function.comp_apply, S, shearAddEquiv, Ψ, gaussKernel_apply]
      _ = ∫ p, (Ψ ∘ S) p ∂(μX.prod volume) :=
          (integral_prod (Ψ ∘ S) ((hmp.integrable_comp_emb S.measurableEmbedding).mpr hΨ)).symm
      _ = ∫ q, Ψ q ∂(μX.prod volume) := hmp.integral_comp S.measurableEmbedding Ψ
  have hI₁ : ∫ q, Ψ₁ q ∂(μX.prod volume) = ∫ u, ‖sTheta u‖ ^ 2 * pXIn u := by
    rw [integral_prod_symm Ψ₁ hΨ₁]; exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      dsimp only [Ψ₁, pXIn]; rw [integral_const_mul, dsmSmoothedDensity_apply])
  have hslice₂ (u : Euc N) : ∫ x, Ψ₂ (x, u) ∂μX = -2 * ⟪sTheta u, scoreFn pXIn u⟫ * pXIn u :=
    (slice_cross_dsm μX hv (sTheta u) u).2
  have hcross_vol : Integrable (fun u ↦ -2 * ⟪sTheta u, scoreFn pXIn u⟫ * pXIn u) volume :=
    hΨ₂.integral_prod_right.congr (Filter.Eventually.of_forall hslice₂)
  have hI₂ : ∫ q, Ψ₂ q ∂(μX.prod volume) = ∫ u, -2 * ⟪sTheta u, scoreFn pXIn u⟫ * pXIn u := by
    rw [integral_prod_symm Ψ₂ hΨ₂]; exact integral_congr_ae (Filter.Eventually.of_forall hslice₂)
  have hJ_int := integrable_norm_scoreFn_sq_dsmSmoothedDensity μX hv
  have h12_int : Integrable
      (fun u ↦ ‖sTheta u‖ ^ 2 * pXIn u + -2 * ⟪sTheta u, scoreFn pXIn u⟫ * pXIn u) volume :=
    hs_int.add hcross_vol
  have hesm_eq : explicitScoreMatchingLoss pXIn sTheta =
      (∫ u, ‖sTheta u‖ ^ 2 * pXIn u) + (∫ u, -2 * ⟪sTheta u, scoreFn pXIn u⟫ * pXIn u) +
        densityFisherInfo pXIn := by
    have hpt : (fun u ↦ ‖sTheta u - scoreFn pXIn u‖ ^ 2 * pXIn u) = fun u ↦
        (‖sTheta u‖ ^ 2 * pXIn u + -2 * ⟪sTheta u, scoreFn pXIn u⟫ * pXIn u) +
          ‖scoreFn pXIn u‖ ^ 2 * pXIn u := by ext u; rw [norm_sub_sq_real]; ring
    rw [explicitScoreMatchingLoss_apply, hpt, integral_add h12_int hJ_int,
      integral_add hs_int hcross_vol, densityFisherInfo_eq_integral_norm_scoreFn_sq]
  rw [hdsm]; simp_rw [congrFun hΨ_eq]
  rw [integral_add hΨ₁ hΨ₂₃, integral_add hΨ₂ hΨ₃, hI₁, hI₂, hI₃, hesm_eq]; ring

/-- The Explicit Score Matching loss vanishes identically at the true score `scoreFn pXIn`. -/
theorem explicitScoreMatchingLoss_scoreFn {N : ℕ}
    (pXIn : EuclideanSpace ℝ (Fin N) → ℝ) : explicitScoreMatchingLoss pXIn (scoreFn pXIn) = 0 := by
  simp [explicitScoreMatchingLoss_apply]

/-- Global optimality of `scoreFn (dsmSmoothedDensity μX vIn)` for `dsmTractableLoss`. -/
theorem dsmTractableLoss_scoreFn_le {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn)
    {sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hs_meas : Measurable sTheta)
    (hs_int : Integrable (fun u ↦ ‖sTheta u‖ ^ 2 * dsmSmoothedDensity μX vIn u) volume) :
    dsmTractableLoss μX vIn (scoreFn (dsmSmoothedDensity μX vIn)) ≤
      dsmTractableLoss μX vIn sTheta := by
  rw [dsmTractableLoss_eq_explicitScoreMatchingLoss_add_const μX hv
      (measurable_scoreFn_dsmSmoothedDensity μX hv)
      (integrable_norm_scoreFn_sq_dsmSmoothedDensity μX hv),
    dsmTractableLoss_eq_explicitScoreMatchingLoss_add_const μX hv hs_meas hs_int,
    explicitScoreMatchingLoss_scoreFn, zero_add]
  have hnn : 0 ≤ explicitScoreMatchingLoss (dsmSmoothedDensity μX vIn) sTheta :=
    integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (dsmSmoothedDensity_pos μX hv u).le
  linarith

/-- Global optimality of `scoreFn (dsmSmoothedDensity μX vIn)` for `dsmKernelLoss`. -/
theorem dsmKernelLoss_scoreFn_le {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μX] {vIn : ℝ} (hv : 0 < vIn)
    {sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hs_meas : Measurable sTheta)
    (hs_int : Integrable (fun u ↦ ‖sTheta u‖ ^ 2 * dsmSmoothedDensity μX vIn u) volume) :
    dsmKernelLoss μX vIn (scoreFn (dsmSmoothedDensity μX vIn)) ≤ dsmKernelLoss μX vIn sTheta := by
  rw [dsmKernelLoss_eq_dsmTractableLoss μX hv, dsmKernelLoss_eq_dsmTractableLoss μX hv]
  exact dsmTractableLoss_scoreFn_le μX hv hs_meas hs_int

end DenoisingScoreMatching

/-! ### 4. Conditional DSM and Multi-Noise-Scale DSM -/

section ConditionalAndMultiScaleDSM

private lemma measurable_joint_gaussKernel (N : ℕ) :
    Measurable (fun q : (ℝ × Euc N) × Euc N ↦ gaussKernel N q.1.1 q.1.2 q.2) := by
  let Q := (ℝ × Euc N) × Euc N; let posSet : Set Q := {q | 0 < q.1.1}
  have hpos_meas : MeasurableSet posSet :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).measurableSet
  have hm_v : Measurable (fun q : Q ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hm_d : Measurable (fun q : Q ↦ q.1.2 - q.2) :=
    (measurable_snd.comp measurable_fst).sub measurable_snd
  let fPos : Q → ℝ := fun q ↦
    (2 * Real.pi * q.1.1) ^ (-(N : ℝ) / 2) * Real.exp (-‖q.1.2 - q.2‖ ^ 2 / (2 * q.1.1))
  have hfPos_meas : Measurable fPos :=
    ((measurable_const.mul hm_v).pow_const (-(N : ℝ) / 2)).mul
      (Real.continuous_exp.measurable.comp
        ((hm_d.norm.pow_const 2).neg.div (measurable_const.mul hm_v)))
  have hpw : (fun q : Q ↦ gaussKernel N q.1.1 q.1.2 q.2) = posSet.piecewise fPos (fun _ ↦ 0) := by
    ext q; by_cases hq : 0 < q.1.1
    · rw [Set.piecewise_eq_of_mem _ _ _ hq, gaussKernel_of_pos hq]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hq, gaussKernel_of_nonpos (le_of_not_gt hq)]
  exact hpw ▸ Measurable.piecewise hpos_meas hfPos_meas measurable_const

private lemma integrable_dsmTractableLoss_trueScore_family {α : Type*} [MeasurableSpace α]
    {N : ℕ} {μA : Measure α} {μFam : α → Measure (Euc N)} (hμFam : Measurable μFam)
    (hprob : ∀ a, IsProbabilityMeasure (μFam a)) {v : α → ℝ} (hv_meas : Measurable v)
    (hv_pos : ∀ᵐ a ∂μA, 0 < v a) (hv_int : Integrable (fun a ↦ (N : ℝ) / v a) μA) :
    Integrable (fun a ↦ dsmTractableLoss (μFam a) (v a)
      (scoreFn (dsmSmoothedDensity (μFam a) (v a)))) μA := by
  let κ' : Kernel (α × Euc N) (Euc N) := ⟨fun p ↦ μFam p.1, hμFam.comp measurable_fst⟩
  have : IsMarkovKernel κ' := ⟨fun p ↦ hprob p.1⟩
  have hgk_sm : StronglyMeasurable (fun q : (α × Euc N) × Euc N ↦
      gaussKernel N (v q.1.1) q.1.2 q.2) :=
    (measurable_joint_gaussKernel N).stronglyMeasurable.comp_measurable
      (((hv_meas.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hvec_sm : StronglyMeasurable
      (fun q : (α × Euc N) × Euc N ↦ gaussKernel N (v q.1.1) q.1.2 q.2 • (q.1.2 - q.2)) :=
    hgk_sm.smul (((measurable_snd.comp measurable_fst).sub measurable_snd).stronglyMeasurable)
  have hp_sm : StronglyMeasurable (fun p : α × Euc N ↦ dsmSmoothedDensity (μFam p.1) (v p.1) p.2) :=
    hgk_sm.integral_kernel_prod_right' (κ := κ')
  have hgrad_sm : StronglyMeasurable
      (fun p : α × Euc N ↦ ∫ x, gaussKernel N (v p.1) p.2 x • (p.2 - x) ∂(μFam p.1)) :=
    hvec_sm.integral_kernel_prod_right' (κ := κ')
  let gScore : α × Euc N → Euc N := fun p ↦ (dsmSmoothedDensity (μFam p.1) (v p.1) p.2)⁻¹ •
    (-(v p.1)⁻¹ • ∫ x, gaussKernel N (v p.1) p.2 x • (p.2 - x) ∂(μFam p.1))
  have hgScore_sm : StronglyMeasurable gScore :=
    hp_sm.measurable.inv.stronglyMeasurable.smul
      ((hv_meas.comp measurable_fst).inv.neg.stronglyMeasurable.smul hgrad_sm)
  let Jfn : α → ℝ := fun a ↦ ∫ u, ‖gScore (a, u)‖ ^ 2 * dsmSmoothedDensity (μFam a) (v a) u
  have hJ_sm : StronglyMeasurable Jfn := by
    have hprod_sm : StronglyMeasurable
        (fun p : α × Euc N ↦ ‖gScore p‖ ^ 2 * dsmSmoothedDensity (μFam p.1) (v p.1) p.2) :=
      (hgScore_sm.norm.pow 2).mul hp_sm
    exact hprod_sm.integral_prod_right' (ν := volume)
  let optFn : α → ℝ := fun a ↦ (N : ℝ) / v a - Jfn a
  have hopt_ae : optFn =ᵐ[μA] fun a ↦
      dsmTractableLoss (μFam a) (v a) (scoreFn (dsmSmoothedDensity (μFam a) (v a))) := by
    filter_upwards [hv_pos] with a ha; have : IsProbabilityMeasure (μFam a) := hprob a
    have hJ_eq : Jfn a = densityFisherInfo (dsmSmoothedDensity (μFam a) (v a)) := by
      rw [densityFisherInfo_eq_integral_norm_scoreFn_sq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only [gScore]; rw [scoreFn_dsmSmoothedDensity_eq (μFam a) ha u])
    rw [dsmTractableLoss_eq_explicitScoreMatchingLoss_add_const (μFam a) ha
        (measurable_scoreFn_dsmSmoothedDensity (μFam a) ha)
        (integrable_norm_scoreFn_sq_dsmSmoothedDensity (μFam a) ha),
      explicitScoreMatchingLoss_scoreFn, zero_add, ← hJ_eq]
  refine hv_int.mono'
    ((hv_int.aestronglyMeasurable.sub hJ_sm.aestronglyMeasurable).congr hopt_ae) ?_
  filter_upwards [hv_pos] with a ha; have : IsProbabilityMeasure (μFam a) := hprob a
  have hnn : 0 ≤ dsmTractableLoss (μFam a) (v a) (scoreFn (dsmSmoothedDensity (μFam a) (v a))) :=
    integral_nonneg fun x ↦ integral_nonneg fun z ↦
      mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg (v a) z)
  rw [Real.norm_of_nonneg hnn, dsmTractableLoss_eq_explicitScoreMatchingLoss_add_const (μFam a) ha
      (measurable_scoreFn_dsmSmoothedDensity (μFam a) ha)
      (integrable_norm_scoreFn_sq_dsmSmoothedDensity (μFam a) ha),
    explicitScoreMatchingLoss_scoreFn, zero_add]
  linarith [fisherInfo_nonneg fun u ↦ (dsmSmoothedDensity_pos (μFam a) ha u).le]

/-- Conditional DSM kernel loss integrating `dsmKernelLoss` against `μXGivenY y` over `y ~ μY`. -/
noncomputable def condDsmKernelLoss {N M : ℕ} (μY : Measure (EuclideanSpace ℝ (Fin M)))
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N))) (vIn : ℝ)
    (sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, dsmKernelLoss (μXGivenY y) vIn (fun u ↦ sTheta u y) ∂μY
theorem condDsmKernelLoss_def {N M : ℕ} (μY : Measure (Euc M)) (μXGivenY : Euc M → Measure (Euc N))
    (vIn : ℝ) (sTheta : Euc N → Euc M → Euc N) :
    condDsmKernelLoss μY μXGivenY vIn sTheta =
      ∫ y, dsmKernelLoss (μXGivenY y) vIn (fun u ↦ sTheta u y) ∂μY := by rfl
@[simp, grind =] theorem condDsmKernelLoss_apply {N M : ℕ} (μY : Measure (Euc M))
    (μXGivenY : Euc M → Measure (Euc N)) (vIn : ℝ) (sTheta : Euc N → Euc M → Euc N) :
    condDsmKernelLoss μY μXGivenY vIn sTheta =
      ∫ y, dsmKernelLoss (μXGivenY y) vIn (fun u ↦ sTheta u y) ∂μY := by rfl

/-- Computationally tractable conditional DSM loss over `y ~ μY` and `x ~ μXGivenY y`. -/
noncomputable def condDsmTractableLoss {N M : ℕ} (μY : Measure (EuclideanSpace ℝ (Fin M)))
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N))) (vIn : ℝ)
    (sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, dsmTractableLoss (μXGivenY y) vIn (fun u ↦ sTheta u y) ∂μY
theorem condDsmTractableLoss_def {N M : ℕ} (μY : Measure (Euc M))
    (μXGivenY : Euc M → Measure (Euc N)) (vIn : ℝ) (sTheta : Euc N → Euc M → Euc N) :
    condDsmTractableLoss μY μXGivenY vIn sTheta =
      ∫ y, dsmTractableLoss (μXGivenY y) vIn (fun u ↦ sTheta u y) ∂μY := by rfl
@[simp, grind =] theorem condDsmTractableLoss_apply {N M : ℕ} (μY : Measure (Euc M))
    (μXGivenY : Euc M → Measure (Euc N)) (vIn : ℝ) (sTheta : Euc N → Euc M → Euc N) :
    condDsmTractableLoss μY μXGivenY vIn sTheta =
      ∫ y, dsmTractableLoss (μXGivenY y) vIn (fun u ↦ sTheta u y) ∂μY := by rfl

/-- Exact equality between `condDsmKernelLoss` and `condDsmTractableLoss` for `0 < vIn`. -/
theorem condDsmKernelLoss_eq_condDsmTractableLoss {N M : ℕ}
    (μY : Measure (EuclideanSpace ℝ (Fin M)))
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N)))
    {vIn : ℝ} (hv : 0 < vIn)
    (sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) :
    condDsmKernelLoss μY μXGivenY vIn sTheta = condDsmTractableLoss μY μXGivenY vIn sTheta := by
  simp_rw [condDsmKernelLoss_apply, condDsmTractableLoss_apply,
    dsmKernelLoss_eq_dsmTractableLoss _ hv]

/-- Slice-wise optimality of `condScoreFn (fun xIn y ↦ dsmSmoothedDensity (μXGivenY y) vIn xIn)`
at each observation `y`. -/
theorem dsmTractableLoss_condScoreFn_le {N M : ℕ}
    (μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin M)) [IsProbabilityMeasure (μXGivenY y)] {vIn : ℝ} (hv : 0 < vIn)
    {sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    (hs_meas : Measurable (fun u ↦ sTheta u y))
    (hs_int : Integrable
      (fun u ↦ ‖sTheta u y‖ ^ 2 * dsmSmoothedDensity (μXGivenY y) vIn u) volume) :
    dsmTractableLoss (μXGivenY y) vIn
        (fun xIn ↦ condScoreFn (fun u y' ↦ dsmSmoothedDensity (μXGivenY y') vIn u) xIn y) ≤
      dsmTractableLoss (μXGivenY y) vIn (fun u ↦ sTheta u y) := by
  simpa only [condScoreFn_apply] using dsmTractableLoss_scoreFn_le (μXGivenY y) hv hs_meas hs_int

/-- Integrated optimality of `fun xIn y ↦ scoreFn (dsmSmoothedDensity (μXGivenY y) vIn) xIn`
for `condDsmTractableLoss` under any finite observation measure `μY` and measurable Markov family
`μXGivenY`. -/
theorem condDsmTractableLoss_scoreFn_le {N M : ℕ}
    (μY : Measure (EuclideanSpace ℝ (Fin M))) [IsFiniteMeasure μY]
    {μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N))}
    (hμX_meas : Measurable μXGivenY) (hprob : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {vIn : ℝ} (hv : 0 < vIn)
    {sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    (hs_meas : ∀ y, Measurable (fun u ↦ sTheta u y))
    (hs_int : ∀ y, Integrable
      (fun u ↦ ‖sTheta u y‖ ^ 2 * dsmSmoothedDensity (μXGivenY y) vIn u) volume)
    (hLoss_int : Integrable (fun y ↦ dsmTractableLoss (μXGivenY y) vIn (fun u ↦ sTheta u y)) μY) :
    condDsmTractableLoss μY μXGivenY vIn
        (fun xIn y ↦ scoreFn (dsmSmoothedDensity (μXGivenY y) vIn) xIn) ≤
      condDsmTractableLoss μY μXGivenY vIn sTheta := by
  have hTrue_int := integrable_dsmTractableLoss_trueScore_family hμX_meas hprob measurable_const
    (Filter.Eventually.of_forall fun _ ↦ hv) (integrable_const ((N : ℝ) / vIn) : Integrable _ μY)
  rw [condDsmTractableLoss_apply, condDsmTractableLoss_apply]
  refine integral_mono hTrue_int hLoss_int fun y ↦ ?_
  have : IsProbabilityMeasure (μXGivenY y) := hprob y
  exact dsmTractableLoss_scoreFn_le (μXGivenY y) hv (hs_meas y) (hs_int y)

/-- Integrated optimality of `fun xIn y ↦ scoreFn (dsmSmoothedDensity (μXGivenY y) vIn) xIn`
for `condDsmKernelLoss`. -/
theorem condDsmKernelLoss_scoreFn_le {N M : ℕ}
    (μY : Measure (EuclideanSpace ℝ (Fin M))) [IsFiniteMeasure μY]
    {μXGivenY : EuclideanSpace ℝ (Fin M) → Measure (EuclideanSpace ℝ (Fin N))}
    (hμX_meas : Measurable μXGivenY) (hprob : ∀ y, IsProbabilityMeasure (μXGivenY y))
    {vIn : ℝ} (hv : 0 < vIn)
    {sTheta : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    (hs_meas : ∀ y, Measurable (fun u ↦ sTheta u y))
    (hs_int : ∀ y, Integrable
      (fun u ↦ ‖sTheta u y‖ ^ 2 * dsmSmoothedDensity (μXGivenY y) vIn u) volume)
    (hLoss_int : Integrable (fun y ↦ dsmKernelLoss (μXGivenY y) vIn (fun u ↦ sTheta u y)) μY) :
    condDsmKernelLoss μY μXGivenY vIn
        (fun xIn y ↦ scoreFn (dsmSmoothedDensity (μXGivenY y) vIn) xIn) ≤
      condDsmKernelLoss μY μXGivenY vIn sTheta := by
  rw [condDsmKernelLoss_eq_condDsmTractableLoss μY μXGivenY hv,
    condDsmKernelLoss_eq_condDsmTractableLoss μY μXGivenY hv]
  exact condDsmTractableLoss_scoreFn_le μY hμX_meas hprob hv hs_meas hs_int
    (hLoss_int.congr (Filter.Eventually.of_forall fun y ↦
      dsmKernelLoss_eq_dsmTractableLoss (μXGivenY y) hv _))

/-- Multi-noise-scale DSM objective
$\mathcal{L}_{\mathrm{DSM}}(\theta) =
\mathbb{E}_{x_0, \sigma, z}[\|s_\theta(x_0 + z, \sigma) + z / \sigma^2\|^2]$. -/
noncomputable def multiScaleDsmLoss {N : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin N)))
    (μSigma : Measure ℝ) (sTheta : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ σ, dsmTractableLoss μX (σ ^ 2) (fun u ↦ sTheta u σ) ∂μSigma
theorem multiScaleDsmLoss_def {N : ℕ} (μX : Measure (Euc N)) (μSigma : Measure ℝ)
    (sTheta : Euc N → ℝ → Euc N) : multiScaleDsmLoss μX μSigma sTheta =
      ∫ σ, dsmTractableLoss μX (σ ^ 2) (fun u ↦ sTheta u σ) ∂μSigma := by rfl
@[simp, grind =] theorem multiScaleDsmLoss_apply {N : ℕ} (μX : Measure (Euc N)) (μSigma : Measure ℝ)
    (sTheta : Euc N → ℝ → Euc N) : multiScaleDsmLoss μX μSigma sTheta =
      ∫ σ, dsmTractableLoss μX (σ ^ 2) (fun u ↦ sTheta u σ) ∂μSigma := by rfl

/-- Global optimality of `fun u σ ↦ scoreFn (dsmSmoothedDensity μX (σ ^ 2)) u` for
`multiScaleDsmLoss` under any measure `μSigma` on `(0, ∞)` with integrable `N / σ ^ 2`. -/
theorem multiScaleDsmLoss_trueScore_le {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX]
    (μSigma : Measure ℝ) (hσ_pos : ∀ᵐ σ ∂μSigma, 0 < σ)
    (hσ_int : Integrable (fun σ ↦ (N : ℝ) / σ ^ 2) μSigma)
    {sTheta : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hs_meas : ∀ᵐ σ ∂μSigma, Measurable (fun u ↦ sTheta u σ))
    (hs_int : ∀ᵐ σ ∂μSigma, Integrable
      (fun u ↦ ‖sTheta u σ‖ ^ 2 * dsmSmoothedDensity μX (σ ^ 2) u) volume)
    (hLoss_int : Integrable (fun σ ↦ dsmTractableLoss μX (σ ^ 2) (fun u ↦ sTheta u σ)) μSigma) :
    multiScaleDsmLoss μX μSigma (fun u σ ↦ scoreFn (dsmSmoothedDensity μX (σ ^ 2)) u) ≤
      multiScaleDsmLoss μX μSigma sTheta := by
  have hTrue_int := integrable_dsmTractableLoss_trueScore_family (μFam := fun _ : ℝ ↦ μX)
    measurable_const (fun _ ↦ inferInstance) (measurable_id.pow_const 2)
    (hσ_pos.mono fun _ hσ ↦ sq_pos_of_pos hσ) hσ_int
  rw [multiScaleDsmLoss_apply, multiScaleDsmLoss_apply]
  refine integral_mono_ae hTrue_int hLoss_int ?_
  filter_upwards [hσ_pos, hs_meas, hs_int] with σ hσ hsm hsi
  exact dsmTractableLoss_scoreFn_le μX (sq_pos_of_pos hσ) hsm hsi

/-- Specialization of `multiScaleDsmLoss_trueScore_le` to any finite noise-level measure `μSigma`
supported on `[σMin, ∞)` with `0 < σMin` (e.g., uniform sampling on `[σMin, σMax]`). -/
theorem multiScaleDsmLoss_trueScore_le_of_ae_ge {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX]
    (μSigma : Measure ℝ) [IsFiniteMeasure μSigma] {σMin : ℝ} (hσMin : 0 < σMin)
    (hσ_ge : ∀ᵐ σ ∂μSigma, σMin ≤ σ)
    {sTheta : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hs_meas : ∀ᵐ σ ∂μSigma, Measurable (fun u ↦ sTheta u σ))
    (hs_int : ∀ᵐ σ ∂μSigma, Integrable
      (fun u ↦ ‖sTheta u σ‖ ^ 2 * dsmSmoothedDensity μX (σ ^ 2) u) volume)
    (hLoss_int : Integrable (fun σ ↦ dsmTractableLoss μX (σ ^ 2) (fun u ↦ sTheta u σ)) μSigma) :
    multiScaleDsmLoss μX μSigma (fun u σ ↦ scoreFn (dsmSmoothedDensity μX (σ ^ 2)) u) ≤
      multiScaleDsmLoss μX μSigma sTheta := by
  have hσ_int : Integrable (fun σ ↦ (N : ℝ) / σ ^ 2) μSigma := by
    refine (integrable_const ((N : ℝ) / σMin ^ 2)).mono'
      (measurable_const.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hσ_ge] with σ hσ
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) (sq_nonneg σ))]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (sq_pos_of_pos hσMin)
      (pow_le_pow_left₀ hσMin.le hσ 2)
  exact multiScaleDsmLoss_trueScore_le μX μSigma (hσ_ge.mono fun _ hσ ↦ hσMin.trans_le hσ)
    hσ_int hs_meas hs_int hLoss_int

end ConditionalAndMultiScaleDSM

end Papers.arxiv_2601_07095
