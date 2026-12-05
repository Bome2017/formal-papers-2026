module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels", arXiv:2604.19061 (v1),
   https://arxiv.org/abs/2604.19061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19061.ChannelModel
public import Papers.arxiv_2604_19061.GaussHermite
public import Papers.arxiv_2604_19061.ScoreTweedieOnsager

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Module A: Nonlinear Likelihood Module for Three-Module SC-VAMP

This module formalizes the nonlinear observation likelihood module (Module A) of Three-Module
Score-Based Vector Approximate Message Passing (SC-VAMP) under standard Lean axioms, based on
Tadashi Wadayama and Takumi Takahashi, *Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels*
(`arXiv:2604.19061v1`).

## Main declarations

- **General Nonlinear Likelihood Module A**: `moduleALikelihood`, `moduleAPartitionZ`,
  `moduleAPostMean`, `moduleAPostSecondMoment`, `moduleAPostVar`, `moduleAAlpha`,
  `moduleAExtrinsic`, `moduleAExtrinsicClipped`, `moduleAPartitionZ_pos`, `moduleAPostVar_nonneg`,
  `moduleAExtrinsicClipped_var_pos`, and `moduleAPostMean_eq_tweedie` (Tweedie's formula for
  Module A).
- **Component-Wise Channel Factorization**: `scalarLikelihoodPartitionZ`,
  `scalarLikelihoodPostMean`, `scalarLikelihoodPostSecondMoment`, `scalarLikelihoodPostVar`,
  `scalarLikelihoodPartitionZ_pos`, `scalarLikelihoodPostVar_nonneg`,
  `scalarLikelihoodPostVar_pos`, `moduleAPartitionZ_componentwise`,
  `moduleAPostMean_componentwise`, `moduleAScore_componentwise`, and
  `moduleAPostVar_componentwise`.
- **Gauss--Hermite Quadrature Module A Approximation & Convergence**: `ghScalarPartitionZ`,
  `ghScalarPostMean`, `ghScalarPostSecondMoment`, `ghScalarPostVar`, `ghModuleAPostMean`,
  `ghModuleAPostVar`, `ghModuleAAlpha`, `ghModuleAExtrinsic`, `ghModuleAExtrinsicClipped`,
  `ghScalarPartitionZ_pos`, `ghScalarPostVar_nonneg`, `ghModuleAExtrinsicClipped_var_pos`,
  `tendsto_ghScalarPostMean`, `tendsto_ghScalarPostVar`, `tendsto_ghModuleAPostMean`,
  `tendsto_ghModuleAPostVar`, and `tendsto_ghModuleAExtrinsicClipped` (using the quadrature rule
  and `tendsto_ghQuadrature` from `Papers.arxiv_2604_19061.GaussHermite`).
- **Exact Linear Channel Specialization ($f = \mathrm{id}$)**: `scalarLikelihoodPostMean_id`,
  `scalarLikelihoodPostVar_id`, `moduleAPostVar_id`, `moduleAAlpha_id`, and
  `moduleAExtrinsic_id`.

## Source correspondence

From `main.tex` (`arXiv:2604.19061v1`):
- Section III-A2 (`\label{sec:generic_modules}`, Eq. (12)) and Section III-B2
  (`\label{sec:modA}`, Eq. (19)): general Module A tilted distribution, Tweedie posterior mean,
  scalar posterior variance, Onsager coefficient, and extrinsic updates.
- Section III-B2 (`\label{sec:modA}`, Eqs. (20)--(22)): component-wise channel factorization
  into 1D scalar scores, posterior means, and posterior variances.
- Section III-B2 and Section IV-B (`\label{sec:exp_tanh}`, line 429):
  Gauss--Hermite quadrature approximation and convergence as $Q \to \infty$.
- Section III-B2 (`\label{sec:modA}`, lines 352--355): exact linear reduction for $f = \mathrm{id}$
  yielding $\alpha^A = \sigma^2 / (v_w^{\mathrm{in}} + \sigma^2)$ and
  $(\bm{r}_w^{A,\mathrm{out}}, v_w^{A,\mathrm{out}}) = (\bm{y}, \sigma^2)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2604_19061

/-! ### Helper Lemmas -/

private lemma gaussianPDFReal_le_inv_sqrt {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    ProbabilityTheory.gaussianPDFReal x v.toNNReal y ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv x y]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private lemma prod_fin_le_pow {M : ℕ} (f : Fin M → ℝ) (B : ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hfB : ∀ i, f i ≤ B) :
    ∏ i : Fin M, f i ≤ B ^ M := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hfB 0)
      (ih (fun i ↦ f i.succ) (fun i ↦ hf0 i.succ) (fun i ↦ hfB i.succ))
      (Finset.prod_nonneg fun i _ ↦ hf0 i.succ) ((hf0 0).trans (hfB 0))

private lemma integrable_poly_mul_gaussianPDFReal (r : ℝ) {v : ℝ} (hv : 0 < v) (p : ℝ[X]) :
    Integrable (fun w : ℝ ↦ p.eval w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w) := by
  set s : ℝ := Real.sqrt (2 * v)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let q : ℝ[X] := (Real.sqrt (2 * Real.pi * v))⁻¹ •
    (p.comp (Polynomial.C r + Polynomial.C s * Polynomial.X))
  have hq : Integrable (fun t : ℝ ↦ q.eval t * Real.exp (-t ^ 2)) :=
    Polynomial.integrable_eval_mul_exp_neg_sq q
  have hmul : Integrable (fun u : ℝ ↦ q.eval (s⁻¹ * u) * Real.exp (-(s⁻¹ * u) ^ 2)) :=
    hq.comp_mul_left' (inv_ne_zero hs.ne')
  have hadd : Integrable (fun w : ℝ ↦
      q.eval (s⁻¹ * (-r + w)) * Real.exp (-(s⁻¹ * (-r + w)) ^ 2)) :=
    (MeasureTheory.measurePreserving_add_left volume (-r)).integrable_comp_emb
      (Homeomorph.addLeft (-r)).measurableEmbedding |>.mpr hmul
  refine hadd.congr (ae_of_all volume fun w ↦ ?_)
  dsimp only [q]
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv r w]
  have h1 : r + s * (s⁻¹ * (-r + w)) = w := by field_simp [hs.ne']; ring
  have h2 : -(s⁻¹ * (-r + w)) ^ 2 = -(w - r) ^ 2 / (2 * v) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * v)]
    field_simp [hv.ne']
    ring
  rw [h1, h2]
  ring

private lemma integrable_gaussianKernel_vol {M : ℕ} (r : Fin M → ℝ) (v : ℝ) :
    Integrable (fun w : Fin M → ℝ ↦ gaussianKernel r w v) := by
  refine (Integrable.fin_nat_prod fun j ↦
    ProbabilityTheory.integrable_gaussianPDFReal (r j) v.toNNReal).congr
      (ae_of_all volume fun w ↦ ?_)
  dsimp only
  simp only [gaussianKernel_def, ProbabilityTheory.gaussianPDFReal_def, sub_sq_comm]

private lemma integrable_coord_pow_mul_gaussianKernel {M : ℕ} (r : Fin M → ℝ) {v : ℝ}
    (hv : 0 < v) (m : Fin M) (k : ℕ) :
    Integrable (fun w : Fin M → ℝ ↦ (w m) ^ k * gaussianKernel r w v) := by
  classical
  have hfac : ∀ j : Fin M, Integrable (fun x : ℝ ↦
      (if j = m then x ^ k else (1 : ℝ)) *
        ProbabilityTheory.gaussianPDFReal (r j) v.toNNReal x) := by
    intro j
    by_cases hj : j = m
    · subst hj
      simpa using integrable_poly_mul_gaussianPDFReal (r j) hv (Polynomial.X ^ k)
    · simp only [hj, ↓reduceIte, one_mul]
      exact ProbabilityTheory.integrable_gaussianPDFReal (r j) v.toNNReal
  refine (Integrable.fin_nat_prod hfac).congr (ae_of_all volume fun w ↦ ?_)
  dsimp only
  have hkern : gaussianKernel r w v =
      ∏ j : Fin M, ProbabilityTheory.gaussianPDFReal (r j) v.toNNReal (w j) := by
    simp only [gaussianKernel_def, ProbabilityTheory.gaussianPDFReal_def, sub_sq_comm]
  rw [hkern, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [↓reduceIte]
  rw [← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, one_mul]

private lemma integrable_mul_of_le_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hh_nn : ∀ x, 0 ≤ h x)
    {B : ℝ} (h_le : ∀ x, f x ≤ B * h x)
    (φ : α → ℝ) (hφ_meas : AEStronglyMeasurable (fun x ↦ φ x * f x) μ)
    (hφh_int : Integrable (fun x ↦ φ x * h x) μ) :
    Integrable (fun x ↦ φ x * f x) μ := by
  refine (hφh_int.abs.const_mul B).mono' hφ_meas (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nn x), abs_of_nonneg (hh_nn x)]
  calc |φ x| * f x ≤ |φ x| * (B * h x) := mul_le_mul_of_nonneg_left (h_le x) (abs_nonneg _)
    _ = B * (|φ x| * h x) := by ring

private lemma integral_sq_sub_div_sq_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (φ g : α → ℝ) (hg_nn : ∀ x, 0 ≤ g x)
    (h0 : Integrable g μ) (h1 : Integrable (fun x ↦ φ x * g x) μ)
    (h2 : Integrable (fun x ↦ φ x ^ 2 * g x) μ) :
    0 ≤ (∫ x, φ x ^ 2 * g x ∂μ) / (∫ x, g x ∂μ) -
      ((∫ x, φ x * g x ∂μ) / (∫ x, g x ∂μ)) ^ 2 := by
  set Z : ℝ := ∫ x, g x ∂μ
  by_cases hZ0 : Z = 0
  · simp [Z, hZ0]
  · have hZ_pos : 0 < Z := lt_of_le_of_ne (integral_nonneg hg_nn) (Ne.symm hZ0)
    set m : ℝ := (∫ x, φ x * g x ∂μ) / Z
    have hmZ : ∫ x, φ x * g x ∂μ = m * Z := by
      dsimp only [m]
      rw [div_mul_cancel₀ _ hZ_pos.ne']
    have hdiff : Integrable (fun x ↦ φ x ^ 2 * g x - 2 * m * (φ x * g x)) μ :=
      h2.sub (h1.const_mul (2 * m))
    have hexp : ∫ x, (φ x - m) ^ 2 * g x ∂μ =
        (∫ x, φ x ^ 2 * g x ∂μ) - 2 * m * (∫ x, φ x * g x ∂μ) + m ^ 2 * Z := by
      rw [show (fun x ↦ (φ x - m) ^ 2 * g x) =
          fun x ↦ (φ x ^ 2 * g x - 2 * m * (φ x * g x)) + m ^ 2 * g x from
            funext fun x ↦ by ring,
        integral_add hdiff (h0.const_mul (m ^ 2)),
        integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const_mul]
    have hvar_eq : (∫ x, φ x ^ 2 * g x ∂μ) / Z - m ^ 2 =
        (∫ x, (φ x - m) ^ 2 * g x ∂μ) / Z := by
      rw [hexp, hmZ]
      field_simp [hZ_pos.ne']
      ring
    rw [hvar_eq]
    exact div_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hg_nn x)) hZ_pos.le

/-! ### 1. General Nonlinear Likelihood Module A (Eq. 19) -/

section GeneralModuleA

/-- Channel observation likelihood `p_{Y|W}(y | w)` for Module A. -/
noncomputable def moduleALikelihood {M : ℕ} (ch : NonlinearChannel M)
    (w y : Fin M → ℝ) : ℝ :=
  channelLikelihoodPDF ch y w

/-- Unfolding equation for `moduleALikelihood`. -/
theorem moduleALikelihood_def {M : ℕ} (ch : NonlinearChannel M) (w y : Fin M → ℝ) :
    moduleALikelihood ch w y = channelLikelihoodPDF ch y w := rfl

/-- Evaluation equation for `moduleALikelihood`. -/
@[simp, grind =]
theorem moduleALikelihood_apply {M : ℕ} (ch : NonlinearChannel M) (w y : Fin M → ℝ) :
    moduleALikelihood ch w y = channelLikelihoodPDF ch y w := rfl

/-- Normalization partition function $Z_A(\bm{r}_w^{\mathrm{in}}, \bm{y})$ of Module A. -/
noncomputable def moduleAPartitionZ {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : ℝ :=
  tiltedPartitionZA (moduleALikelihood ch) vwIn rwIn y

/-- Unfolding equation for `moduleAPartitionZ`. -/
@[grind =]
theorem moduleAPartitionZ_def {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    moduleAPartitionZ ch rwIn y vwIn =
      tiltedPartitionZA (moduleALikelihood ch) vwIn rwIn y := rfl

/-- Posterior mean $\hat{\bm{w}}_{\mathrm{post}}^A$ of Module A. -/
noncomputable def moduleAPostMean {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : Fin M → ℝ :=
  tiltedPostMeanAW (moduleALikelihood ch) vwIn rwIn y

/-- Unfolding equation for `moduleAPostMean`. -/
@[grind =]
theorem moduleAPostMean_def {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    moduleAPostMean ch rwIn y vwIn =
      tiltedPostMeanAW (moduleALikelihood ch) vwIn rwIn y := rfl

/-- Coordinate evaluation of `moduleAPostMean`. -/
@[simp]
theorem moduleAPostMean_apply {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) (m : Fin M) :
    moduleAPostMean ch rwIn y vwIn m =
      (∫ w : Fin M → ℝ, w m * moduleALikelihood ch w y * gaussianKernel rwIn w vwIn) /
        moduleAPartitionZ ch rwIn y vwIn := rfl

/-- Coordinate posterior second moment $\mathbb{E}_{\tilde{p}^A}[w_m^2]$ of Module A. -/
noncomputable def moduleAPostSecondMoment {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) (m : Fin M) : ℝ :=
  (∫ w : Fin M → ℝ, (w m) ^ 2 * moduleALikelihood ch w y * gaussianKernel rwIn w vwIn) /
    moduleAPartitionZ ch rwIn y vwIn

/-- Unfolding equation for `moduleAPostSecondMoment`. -/
@[grind =]
theorem moduleAPostSecondMoment_def {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) (m : Fin M) :
    moduleAPostSecondMoment ch rwIn y vwIn m =
      (∫ w : Fin M → ℝ, (w m) ^ 2 * moduleALikelihood ch w y * gaussianKernel rwIn w vwIn) /
        moduleAPartitionZ ch rwIn y vwIn := rfl

/-- Scalar posterior variance
$v_{\mathrm{post}}^A = \frac{1}{M} \mathrm{Tr}(\mathrm{Cov}_{\tilde{p}^A}(\bm{w}))$ of Module A. -/
noncomputable def moduleAPostVar {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : ℝ :=
  (∑ m : Fin M, (moduleAPostSecondMoment ch rwIn y vwIn m -
    (moduleAPostMean ch rwIn y vwIn m) ^ 2)) / M

/-- Unfolding equation for `moduleAPostVar`. -/
@[grind =]
theorem moduleAPostVar_def {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    moduleAPostVar ch rwIn y vwIn =
      (∑ m : Fin M, (moduleAPostSecondMoment ch rwIn y vwIn m -
        (moduleAPostMean ch rwIn y vwIn m) ^ 2)) / M := rfl

/-- Onsager coefficient $\alpha^A = v_{\mathrm{post}}^A / v_w^{\mathrm{in}}$ of Module A. -/
noncomputable def moduleAAlpha {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : ℝ :=
  onsagerCoeff (moduleAPostVar ch rwIn y vwIn) vwIn

/-- Unfolding equation for `moduleAAlpha`. -/
@[grind =]
theorem moduleAAlpha_def {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    moduleAAlpha ch rwIn y vwIn = onsagerCoeff (moduleAPostVar ch rwIn y vwIn) vwIn := rfl

/-- Unclipped extrinsic mean--variance output $(\bm{r}_w^{A,\mathrm{out}}, v_w^{A,\mathrm{out}})$
of Module A. -/
noncomputable def moduleAExtrinsic {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : (Fin M → ℝ) × ℝ :=
  let α := moduleAAlpha ch rwIn y vwIn
  (extrinsicMean (moduleAPostMean ch rwIn y vwIn) rwIn α, extrinsicVar vwIn α)

/-- Unfolding equation for `moduleAExtrinsic`. -/
@[grind =]
theorem moduleAExtrinsic_def {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    moduleAExtrinsic ch rwIn y vwIn =
      let α := moduleAAlpha ch rwIn y vwIn
      (extrinsicMean (moduleAPostMean ch rwIn y vwIn) rwIn α, extrinsicVar vwIn α) := rfl

/-- Clipped extrinsic mean--variance output of Module A with Onsager coefficient restricted to
$[\varepsilon, 1 - \varepsilon]$. -/
noncomputable def moduleAExtrinsicClipped {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn eps : ℝ) : (Fin M → ℝ) × ℝ :=
  let α := clipOnsager (moduleAAlpha ch rwIn y vwIn) eps
  (extrinsicMean (moduleAPostMean ch rwIn y vwIn) rwIn α, extrinsicVar vwIn α)

/-- Unfolding equation for `moduleAExtrinsicClipped`. -/
@[grind =]
theorem moduleAExtrinsicClipped_def {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn eps : ℝ) :
    moduleAExtrinsicClipped ch rwIn y vwIn eps =
      let α := clipOnsager (moduleAAlpha ch rwIn y vwIn) eps
      (extrinsicMean (moduleAPostMean ch rwIn y vwIn) rwIn α, extrinsicVar vwIn α) := rfl

private lemma measurable_moduleALikelihood {M : ℕ} (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) (y : Fin M → ℝ) :
    Measurable (fun w ↦ moduleALikelihood ch w y) := by
  simp_rw [moduleALikelihood_apply, channelLikelihoodPDF_def, isotropicGaussianPDF_def,
    ProbabilityTheory.gaussianPDFReal_def]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hi : Measurable (fun w ↦ ch.nonlinearity w i) := (measurable_pi_apply i).comp hf
  fun_prop

private lemma moduleALikelihood_le_const {M : ℕ} (ch : NonlinearChannel M)
    {v : ℝ} (hv : 0 < v) (hv_eq : ch.noiseStd ^ 2 = v) (w y : Fin M → ℝ) :
    moduleALikelihood ch w y ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ ^ M := by
  rw [moduleALikelihood_apply, channelLikelihoodPDF_def, hv_eq, isotropicGaussianPDF_def]
  exact prod_fin_le_pow
    (fun i ↦ ProbabilityTheory.gaussianPDFReal (ch.nonlinearity w i) v.toNNReal (y i))
    (Real.sqrt (2 * Real.pi * v))⁻¹
    (fun _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    (fun i ↦ gaussianPDFReal_le_inv_sqrt hv (ch.nonlinearity w i) (y i))

/-- Strict positivity of the Module A partition function $Z_A$ for any measurable channel
nonlinearity, positive channel noise standard deviation `0 < ch.noiseStd`, and positive input
pseudo-variance `0 < vwIn`. -/
theorem moduleAPartitionZ_pos {M : ℕ} (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) (hσ : 0 < ch.noiseStd)
    (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    0 < moduleAPartitionZ ch rwIn y vwIn := by
  rw [moduleAPartitionZ_def, tiltedPartitionZA_def]
  set B : ℝ := (Real.sqrt (2 * Real.pi * ch.noiseStd ^ 2))⁻¹ ^ M
  have hnn : ∀ w : Fin M → ℝ, 0 ≤ moduleALikelihood ch w y * gaussianKernel rwIn w vwIn :=
    fun w ↦ mul_nonneg (channelLikelihoodPDF_nonneg ch y w) (gaussianKernel_nonneg rwIn w vwIn)
  have hint : Integrable (fun w : Fin M → ℝ ↦
      moduleALikelihood ch w y * gaussianKernel rwIn w vwIn) := by
    refine ((integrable_gaussianKernel_vol rwIn vwIn).const_mul B).mono'
      ((measurable_moduleALikelihood ch hf y).mul
        (continuous_gaussianKernel_right rwIn hvw).measurable).aestronglyMeasurable
      (ae_of_all volume fun w ↦ ?_)
    rw [Real.norm_of_nonneg (hnn w)]
    exact mul_le_mul_of_nonneg_right
      (moduleALikelihood_le_const ch (sq_pos_of_pos hσ) rfl w y)
      (gaussianKernel_nonneg rwIn w vwIn)
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support (fun w : Fin M → ℝ ↦
      moduleALikelihood ch w y * gaussianKernel rwIn w vwIn) = Set.univ := by
    ext w
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true, moduleALikelihood_apply]
    exact (mul_pos (channelLikelihoodPDF_pos ch hσ) (gaussianKernel_pos rwIn w hvw)).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

/-- Nonnegativity of the Module A scalar posterior variance `moduleAPostVar`. -/
theorem moduleAPostVar_nonneg {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    0 ≤ moduleAPostVar ch rwIn y vwIn := by
  by_cases hM : M = 0
  · subst hM
    simp [moduleAPostVar_def]
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  rw [moduleAPostVar_def]
  refine div_nonneg (Finset.sum_nonneg fun m _ ↦ ?_) (Nat.cast_nonneg M)
  rw [moduleAPostSecondMoment_def, moduleAPostMean_apply, moduleAPartitionZ_def,
    tiltedPartitionZA_def]
  set g : (Fin M → ℝ) → ℝ := fun w ↦ moduleALikelihood ch w y * gaussianKernel rwIn w vwIn
  have hg_nn : ∀ w, 0 ≤ g w := fun w ↦
    mul_nonneg (channelLikelihoodPDF_nonneg ch y w) (gaussianKernel_nonneg rwIn w vwIn)
  rw [show (fun w : Fin M → ℝ ↦ w m * moduleALikelihood ch w y * gaussianKernel rwIn w vwIn) =
      fun w ↦ w m * g w from funext fun w ↦ by dsimp only [g]; ring,
    show (fun w : Fin M → ℝ ↦ (w m) ^ 2 * moduleALikelihood ch w y * gaussianKernel rwIn w vwIn) =
      fun w ↦ (w m) ^ 2 * g w from funext fun w ↦ by dsimp only [g]; ring]
  by_cases hg_int : Integrable g
  swap
  · simp [integral_undef hg_int]
  by_cases hvw : 0 < vwIn
  swap
  · have hv0 : vwIn.toNNReal = 0 := Real.toNNReal_eq_zero.mpr (not_lt.mp hvw)
    have hg0 : g = 0 := by
      ext w
      simp [g, gaussianKernel_def, hv0,
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, hM_pos⟩ : Fin M))]
    simp [hg0]
  by_cases hσ : ch.noiseStd = 0
  · have hσ0 : (ch.noiseStd ^ 2).toNNReal = 0 := by simp [hσ]
    have hg0 : g = 0 := by
      ext w
      simp [g, moduleALikelihood_apply, channelLikelihoodPDF_def, isotropicGaussianPDF_def, hσ0,
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, hM_pos⟩ : Fin M))]
    simp [hg0]
  · set B : ℝ := (Real.sqrt (2 * Real.pi * ch.noiseStd ^ 2))⁻¹ ^ M
    have hg_le : ∀ w, g w ≤ B * gaussianKernel rwIn w vwIn := fun w ↦
      mul_le_mul_of_nonneg_right
        (moduleALikelihood_le_const ch (sq_pos_of_ne_zero hσ) rfl w y)
        (gaussianKernel_nonneg rwIn w vwIn)
    have h1 := integrable_mul_of_le_const_mul hg_nn
      (fun w ↦ gaussianKernel_nonneg rwIn w vwIn) hg_le (fun w ↦ w m)
      ((continuous_apply m).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (by simpa using integrable_coord_pow_mul_gaussianKernel rwIn hvw m 1)
    have h2 := integrable_mul_of_le_const_mul hg_nn
      (fun w ↦ gaussianKernel_nonneg rwIn w vwIn) hg_le (fun w ↦ (w m) ^ 2)
      (((continuous_apply m).pow 2).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (integrable_coord_pow_mul_gaussianKernel rwIn hvw m 2)
    exact integral_sq_sub_div_sq_nonneg volume (fun w ↦ w m) g hg_nn hg_int h1 h2

/-- Strict positivity of the clipped Module A extrinsic variance when `0 < vwIn`, `0 < eps`,
and `eps < 1 / 2`. -/
theorem moduleAExtrinsicClipped_var_pos {M : ℕ} (ch : NonlinearChannel M)
    (rwIn y : Fin M → ℝ) {vwIn eps : ℝ} (hvw : 0 < vwIn)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    0 < (moduleAExtrinsicClipped ch rwIn y vwIn eps).2 := by
  rw [moduleAExtrinsicClipped_def]
  exact extrinsicVar_pos hvw (clipOnsager_pos _ heps0) (clipOnsager_lt_one _ heps0 heps1)

/-- **Tweedie's formula for Module A (Eq. 19)**: for any measurable channel nonlinearity,
`0 < ch.noiseStd`, `0 < vwIn`, and coordinate `m : Fin M`,
`moduleAPostMean ch rwIn y vwIn m = rwIn m + vwIn * ∂_{r_{w,m}^{in}} log Z_A(r_w^{in}, y)`. -/
theorem moduleAPostMean_eq_tweedie {M : ℕ} (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) (hσ : 0 < ch.noiseStd)
    (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) (m : Fin M) :
    moduleAPostMean ch rwIn y vwIn m =
      rwIn m + vwIn * deriv (fun t ↦
        Real.log (moduleAPartitionZ ch (Function.update rwIn m t) y vwIn)) (rwIn m) := by
  simpa [moduleAPostMean_def, moduleAPartitionZ_def] using
    tiltedPostMeanAW_eq_tweedie_of_bdd (moduleALikelihood ch) y
      (measurable_moduleALikelihood ch hf y) (fun w ↦ channelLikelihoodPDF_nonneg ch y w)
      (fun w ↦ moduleALikelihood_le_const ch (sq_pos_of_pos hσ) rfl w y) hvw rwIn
      (moduleAPartitionZ_pos ch hf hσ rwIn y hvw) m

end GeneralModuleA

/-! ### 2. Component-Wise Channel Factorization (Eqs. 20--22) -/

section ComponentwiseFactorization

/-- One-dimensional tilted normalization partition function for scalar channel nonlinearity `f`,
noise standard deviation `σ`, pseudo-observation `(r, v)`, and channel output `y`. -/
noncomputable def scalarLikelihoodPartitionZ (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  ∫ w : ℝ, ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
    ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y

/-- Unfolding equation for `scalarLikelihoodPartitionZ`. -/
@[grind =]
theorem scalarLikelihoodPartitionZ_def (f : ℝ → ℝ) (σ r y v : ℝ) :
    scalarLikelihoodPartitionZ f σ r y v =
      ∫ w : ℝ, ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y := rfl

/-- One-dimensional tilted posterior mean $\mathbb{E}[W \mid r, y]$ for component-wise Module A. -/
noncomputable def scalarLikelihoodPostMean (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  (∫ w : ℝ, w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
    ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) /
    scalarLikelihoodPartitionZ f σ r y v

/-- Unfolding equation for `scalarLikelihoodPostMean`. -/
@[grind =]
theorem scalarLikelihoodPostMean_def (f : ℝ → ℝ) (σ r y v : ℝ) :
    scalarLikelihoodPostMean f σ r y v =
      (∫ w : ℝ, w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) /
        scalarLikelihoodPartitionZ f σ r y v := rfl

/-- One-dimensional tilted posterior second moment $\mathbb{E}[W^2 \mid r, y]$ for component-wise
Module A. -/
noncomputable def scalarLikelihoodPostSecondMoment (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  (∫ w : ℝ, w ^ 2 * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
    ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) /
    scalarLikelihoodPartitionZ f σ r y v

/-- Unfolding equation for `scalarLikelihoodPostSecondMoment`. -/
@[grind =]
theorem scalarLikelihoodPostSecondMoment_def (f : ℝ → ℝ) (σ r y v : ℝ) :
    scalarLikelihoodPostSecondMoment f σ r y v =
      (∫ w : ℝ, w ^ 2 * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) /
        scalarLikelihoodPartitionZ f σ r y v := rfl

/-- One-dimensional tilted posterior variance $\mathrm{Var}(W \mid r, y)$ for component-wise
Module A. -/
noncomputable def scalarLikelihoodPostVar (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  scalarLikelihoodPostSecondMoment f σ r y v - (scalarLikelihoodPostMean f σ r y v) ^ 2

/-- Unfolding equation for `scalarLikelihoodPostVar`. -/
@[grind =]
theorem scalarLikelihoodPostVar_def (f : ℝ → ℝ) (σ r y v : ℝ) :
    scalarLikelihoodPostVar f σ r y v =
      scalarLikelihoodPostSecondMoment f σ r y v - (scalarLikelihoodPostMean f σ r y v) ^ 2 := rfl

private lemma measurable_scalarLikelihoodIntegrand {f : ℝ → ℝ} (hf : Measurable f)
    (σ r y v : ℝ) :
    Measurable (fun w : ℝ ↦ ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) := by
  refine (ProbabilityTheory.measurable_gaussianPDFReal r v.toNNReal).mul ?_
  simp only [ProbabilityTheory.gaussianPDFReal_def]
  fun_prop

private lemma integrable_scalarLikelihoodIntegrand {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (r y v : ℝ) :
    Integrable (fun w : ℝ ↦ ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) := by
  set B : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  refine ((ProbabilityTheory.integrable_gaussianPDFReal r v.toNNReal).const_mul B).mono'
    (measurable_scalarLikelihoodIntegrand hf σ r y v).aestronglyMeasurable
    (ae_of_all volume fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)), mul_comm B]
  exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_inv_sqrt (sq_pos_of_pos hσ) (f w) y)
    (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)

private lemma integrable_pow_mul_scalarLikelihoodIntegrand {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) {v : ℝ} (hv : 0 < v) (k : ℕ) :
    Integrable (fun w : ℝ ↦ w ^ k * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) := by
  have hmeas_y : Measurable (fun w : ℝ ↦
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def]
    fun_prop
  exact integrable_mul_of_le_const_mul
    (fun w ↦ ProbabilityTheory.gaussianPDFReal_nonneg (f w) (σ ^ 2).toNNReal y)
    (fun _ ↦ zero_le_one)
    (fun w ↦ by rw [mul_one]; exact gaussianPDFReal_le_inv_sqrt (sq_pos_of_pos hσ) (f w) y)
    (fun w ↦ w ^ k * ProbabilityTheory.gaussianPDFReal r v.toNNReal w)
    (((continuous_pow k).measurable.mul
      (ProbabilityTheory.measurable_gaussianPDFReal r v.toNNReal)).aestronglyMeasurable.mul
      hmeas_y.aestronglyMeasurable)
    (by simpa using integrable_poly_mul_gaussianPDFReal r hv (Polynomial.X ^ k))

/-- Strict positivity of the 1D scalar partition function `scalarLikelihoodPartitionZ` when
`Measurable f`, `0 < σ`, and `0 < v`. -/
theorem scalarLikelihoodPartitionZ_pos {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < scalarLikelihoodPartitionZ f σ r y v := by
  rw [scalarLikelihoodPartitionZ_def, integral_pos_iff_support_of_nonneg
    (fun w ↦ mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))
    (integrable_scalarLikelihoodIntegrand hf hσ r y v)]
  have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hσ' : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hsupp : Function.support (fun w : ℝ ↦ ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) = Set.univ := by
    ext w
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    exact (mul_pos (ProbabilityTheory.gaussianPDFReal_pos r v.toNNReal w hv')
      (ProbabilityTheory.gaussianPDFReal_pos (f w) (σ ^ 2).toNNReal y hσ')).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

/-- Nonnegativity of the 1D scalar posterior variance `scalarLikelihoodPostVar`. -/
theorem scalarLikelihoodPostVar_nonneg (f : ℝ → ℝ) (σ r y v : ℝ) :
    0 ≤ scalarLikelihoodPostVar f σ r y v := by
  rw [scalarLikelihoodPostVar_def, scalarLikelihoodPostSecondMoment_def,
    scalarLikelihoodPostMean_def, scalarLikelihoodPartitionZ_def]
  set g : ℝ → ℝ := fun w ↦ ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
    ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y
  have hg_nn : ∀ w, 0 ≤ g w := fun w ↦
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
  rw [show (fun w : ℝ ↦ w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) = fun w ↦ w * g w from
      funext fun w ↦ by dsimp only [g]; ring,
    show (fun w : ℝ ↦ w ^ 2 * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) = fun w ↦ w ^ 2 * g w from
      funext fun w ↦ by dsimp only [g]; ring]
  by_cases hg_int : Integrable g
  swap
  · simp [integral_undef hg_int]
  by_cases hv : 0 < v
  swap
  · have hv0 : v.toNNReal = 0 := Real.toNNReal_eq_zero.mpr (not_lt.mp hv)
    have hg0 : g = 0 := by ext w; simp [g, hv0]
    simp [hg0]
  by_cases hσ : σ = 0
  · have hσ0 : (σ ^ 2).toNNReal = 0 := by simp [hσ]
    have hg0 : g = 0 := by ext w; simp [g, hσ0]
    simp [hg0]
  · set B : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
    have hg_le : ∀ w, g w ≤ B * ProbabilityTheory.gaussianPDFReal r v.toNNReal w := fun w ↦ by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left
        (gaussianPDFReal_le_inv_sqrt (sq_pos_of_ne_zero hσ) (f w) y)
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    have h1 := integrable_mul_of_le_const_mul hg_nn
      (fun w ↦ ProbabilityTheory.gaussianPDFReal_nonneg r v.toNNReal w) hg_le id
      (continuous_id.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (by simpa using integrable_poly_mul_gaussianPDFReal r hv Polynomial.X)
    have h2 := integrable_mul_of_le_const_mul hg_nn
      (fun w ↦ ProbabilityTheory.gaussianPDFReal_nonneg r v.toNNReal w) hg_le (fun w ↦ w ^ 2)
      (((continuous_pow 2).aestronglyMeasurable).mul hg_int.aestronglyMeasurable)
      ((integrable_poly_mul_gaussianPDFReal r hv (Polynomial.X ^ 2)).congr
        (ae_of_all volume fun w ↦ by simp))
    exact integral_sq_sub_div_sq_nonneg volume id g hg_nn hg_int h1 h2

/-- Strict positivity of the 1D scalar posterior variance `scalarLikelihoodPostVar` when
`Measurable f`, `0 < σ`, and `0 < v`. -/
theorem scalarLikelihoodPostVar_pos {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < scalarLikelihoodPostVar f σ r y v := by
  set Z : ℝ := scalarLikelihoodPartitionZ f σ r y v
  set μ : ℝ := scalarLikelihoodPostMean f σ r y v
  set g : ℝ → ℝ := fun w ↦ ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
    ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y
  have hZ_pos : 0 < Z := scalarLikelihoodPartitionZ_pos hf hσ r y hv
  have h0 : Integrable g := integrable_scalarLikelihoodIntegrand hf hσ r y v
  have h1 : Integrable (fun w ↦ w * g w) := by
    simpa [g, mul_assoc] using integrable_pow_mul_scalarLikelihoodIntegrand hf hσ r y hv 1
  have h2 : Integrable (fun w ↦ w ^ 2 * g w) := by
    simpa [g, mul_assoc] using integrable_pow_mul_scalarLikelihoodIntegrand hf hσ r y hv 2
  have hdiff : Integrable (fun w ↦ w ^ 2 * g w - 2 * μ * (w * g w)) :=
    h2.sub (h1.const_mul (2 * μ))
  have hsq_int : Integrable (fun w ↦ (w - μ) ^ 2 * g w) := by
    refine (hdiff.add (h0.const_mul (μ ^ 2))).congr (ae_of_all volume fun w ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hμZ : ∫ w, w * g w = μ * Z := by
    dsimp only [μ, Z, scalarLikelihoodPostMean]
    rw [show (fun w ↦ w * g w) = fun w ↦ w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y from funext fun w ↦ by
      dsimp only [g]; ring, div_mul_cancel₀ _ hZ_pos.ne']
  have hvar_eq : scalarLikelihoodPostVar f σ r y v = (∫ w, (w - μ) ^ 2 * g w) / Z := by
    rw [scalarLikelihoodPostVar_def, scalarLikelihoodPostSecondMoment_def]
    have hexp : ∫ w, (w - μ) ^ 2 * g w =
        (∫ w, w ^ 2 * g w) - 2 * μ * (∫ w, w * g w) + μ ^ 2 * Z := by
      rw [show (fun w ↦ (w - μ) ^ 2 * g w) =
          fun w ↦ (w ^ 2 * g w - 2 * μ * (w * g w)) + μ ^ 2 * g w from
            funext fun w ↦ by ring,
        integral_add hdiff (h0.const_mul (μ ^ 2)),
        integral_sub h2 (h1.const_mul (2 * μ)), integral_const_mul, integral_const_mul,
        show ∫ a, g a = Z from rfl]
    rw [show (fun w ↦ w ^ 2 * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) = fun w ↦ w ^ 2 * g w from
      funext fun w ↦ by dsimp only [g]; ring, hexp, hμZ]
    change _ / Z - μ ^ 2 = _
    field_simp [hZ_pos.ne']
    ring
  rw [hvar_eq]
  refine div_pos ?_ hZ_pos
  rw [integral_pos_iff_support_of_nonneg (fun w ↦ mul_nonneg (sq_nonneg _)
    (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))) hsq_int]
  have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hσ' : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hsub : Set.Ioo μ (μ + 1) ⊆ Function.support (fun w ↦ (w - μ) ^ 2 * g w) := by
    intro w hw
    simp only [Function.mem_support, ne_eq]
    exact (mul_pos (sq_pos_of_pos (sub_pos.mpr hw.1))
      (mul_pos (ProbabilityTheory.gaussianPDFReal_pos r v.toNNReal w hv')
        (ProbabilityTheory.gaussianPDFReal_pos (f w) (σ ^ 2).toNNReal y hσ'))).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma moduleALikelihood_componentwise_mul_kernel {M : ℕ} (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y w : Fin M → ℝ) (vwIn : ℝ) :
    moduleALikelihood (componentwiseChannel f σ) w y * gaussianKernel rwIn w vwIn =
      ∏ m : Fin M, ProbabilityTheory.gaussianPDFReal (rwIn m) vwIn.toNNReal (w m) *
        ProbabilityTheory.gaussianPDFReal (f (w m)) (σ ^ 2).toNNReal (y m) := by
  rw [moduleALikelihood_apply, channelLikelihoodPDF_def, isotropicGaussianPDF_def,
    gaussianKernel_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [componentwiseChannel_nonlinearity, componentwiseChannel_noiseStd]
  simp only [ProbabilityTheory.gaussianPDFReal_def, sub_sq_comm]
  ring

/-- Component-wise factorization of the Module A partition function:
`moduleAPartitionZ (componentwiseChannel f σ) rwIn y vwIn =`
`∏ m, scalarLikelihoodPartitionZ f σ (rwIn m) (y m) vwIn`. -/
theorem moduleAPartitionZ_componentwise {M : ℕ} (f : ℝ → ℝ)
    (σ : ℝ) (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    moduleAPartitionZ (componentwiseChannel f σ) rwIn y vwIn =
      ∏ m : Fin M, scalarLikelihoodPartitionZ f σ (rwIn m) (y m) vwIn := by
  rw [moduleAPartitionZ_def, tiltedPartitionZA_def,
    show (fun w : Fin M → ℝ ↦ moduleALikelihood (componentwiseChannel f σ) w y *
        gaussianKernel rwIn w vwIn) =
      fun w : Fin M → ℝ ↦ ∏ m : Fin M,
        ProbabilityTheory.gaussianPDFReal (rwIn m) vwIn.toNNReal (w m) *
        ProbabilityTheory.gaussianPDFReal (f (w m)) (σ ^ 2).toNNReal (y m) from
      funext fun w ↦ moduleALikelihood_componentwise_mul_kernel f σ rwIn y w vwIn]
  simp_rw [scalarLikelihoodPartitionZ_def]
  exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod fun m (w : ℝ) ↦
    ProbabilityTheory.gaussianPDFReal (rwIn m) vwIn.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal (y m)

private lemma moduleAPostMoment_componentwise {M : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn)
    (m : Fin M) (k : ℕ) :
    (∫ w : Fin M → ℝ, (w m) ^ k * moduleALikelihood (componentwiseChannel f σ) w y *
        gaussianKernel rwIn w vwIn) /
      moduleAPartitionZ (componentwiseChannel f σ) rwIn y vwIn =
      (∫ w : ℝ, w ^ k * ProbabilityTheory.gaussianPDFReal (rwIn m) vwIn.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal (y m)) /
        scalarLikelihoodPartitionZ f σ (rwIn m) (y m) vwIn := by
  classical
  let g : Fin M → ℝ → ℝ := fun j x ↦
    (if j = m then x ^ k else 1) * ProbabilityTheory.gaussianPDFReal (rwIn j) vwIn.toNNReal x *
      ProbabilityTheory.gaussianPDFReal (f x) (σ ^ 2).toNNReal (y j)
  have hnum_eq : (fun w : Fin M → ℝ ↦ (w m) ^ k *
      moduleALikelihood (componentwiseChannel f σ) w y * gaussianKernel rwIn w vwIn) =
      fun w ↦ ∏ j : Fin M, g j (w j) := by
    ext w
    have hL := (Finset.mul_prod_erase Finset.univ
      (fun j ↦ ProbabilityTheory.gaussianPDFReal (rwIn j) vwIn.toNNReal (w j) *
        ProbabilityTheory.gaussianPDFReal (f (w j)) (σ ^ 2).toNNReal (y j))
      (Finset.mem_univ m)).symm
    have hR := (Finset.mul_prod_erase Finset.univ (fun j ↦ g j (w j)) (Finset.mem_univ m)).symm
    rw [mul_assoc, moduleALikelihood_componentwise_mul_kernel f σ rwIn y w vwIn, hL, hR]
    simp only [g, ↓reduceIte]
    have herase : ∏ j ∈ Finset.univ.erase m,
        ProbabilityTheory.gaussianPDFReal (rwIn j) vwIn.toNNReal (w j) *
          ProbabilityTheory.gaussianPDFReal (f (w j)) (σ ^ 2).toNNReal (y j) =
        ∏ j ∈ Finset.univ.erase m,
          (if j = m then w j ^ k else 1) *
            ProbabilityTheory.gaussianPDFReal (rwIn j) vwIn.toNNReal (w j) *
            ProbabilityTheory.gaussianPDFReal (f (w j)) (σ ^ 2).toNNReal (y j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hj).1, one_mul]
    rw [herase]
    ring
  rw [hnum_eq, MeasureTheory.integral_fin_nat_prod_volume_eq_prod g,
    moduleAPartitionZ_componentwise f σ rwIn y vwIn,
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ∫ x : ℝ, g j x) (Finset.mem_univ m)).symm,
    (Finset.mul_prod_erase Finset.univ
      (fun j ↦ scalarLikelihoodPartitionZ f σ (rwIn j) (y j) vwIn) (Finset.mem_univ m)).symm]
  have hm_eq : ∫ x : ℝ, g m x = ∫ w : ℝ, w ^ k *
      ProbabilityTheory.gaussianPDFReal (rwIn m) vwIn.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal (y m) := by simp [g]
  have herase_eq : ∏ j ∈ Finset.univ.erase m, ∫ x : ℝ, g j x =
      ∏ j ∈ Finset.univ.erase m, scalarLikelihoodPartitionZ f σ (rwIn j) (y j) vwIn :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [g, (Finset.mem_erase.mp hj).1, scalarLikelihoodPartitionZ_def]
  have hprod_ne : ∏ j ∈ Finset.univ.erase m,
      scalarLikelihoodPartitionZ f σ (rwIn j) (y j) vwIn ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (scalarLikelihoodPartitionZ_pos hf hσ (rwIn j) (y j) hvw).ne'
  rw [hm_eq, herase_eq, mul_div_mul_right _ _ hprod_ne]

/-- **Component-wise posterior mean factorization (Eq. 21)**: for `Measurable f`, `0 < σ`, and
`0 < vwIn`, the `m`-th coordinate of `moduleAPostMean (componentwiseChannel f σ) rwIn y vwIn` equals
`scalarLikelihoodPostMean f σ (rwIn m) (y m) vwIn`. -/
theorem moduleAPostMean_componentwise {M : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) (m : Fin M) :
    moduleAPostMean (componentwiseChannel f σ) rwIn y vwIn m =
      scalarLikelihoodPostMean f σ (rwIn m) (y m) vwIn := by
  simpa [moduleAPostMean_apply, scalarLikelihoodPostMean_def] using
    moduleAPostMoment_componentwise hf hσ rwIn y hvw m 1

/-- **Component-wise score factorization (Eq. 20)**: for `Measurable f`, `0 < σ`, and `0 < vwIn`,
`∂_{r_{w,m}^{in}} log Z_{A,m}(r_{w,m}^{in}, y_m) =`
`(E[W_m | r_{w,m}^{in}, y_m] - r_{w,m}^{in}) / v_w^{in}`. -/
theorem moduleAScore_componentwise {M : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) (m : Fin M) :
    deriv (fun t ↦ Real.log (scalarLikelihoodPartitionZ f σ t (y m) vwIn)) (rwIn m) =
      (scalarLikelihoodPostMean f σ (rwIn m) (y m) vwIn - rwIn m) / vwIn := by
  let ch1 : NonlinearChannel 1 := componentwiseChannel f σ
  have hmeas1 : Measurable ch1.nonlinearity :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact hf.comp (measurable_pi_apply 0)
  have htw := moduleAPostMean_eq_tweedie ch1 hmeas1 hσ (fun _ ↦ rwIn m) (fun _ ↦ y m) hvw 0
  have hmean1 : moduleAPostMean ch1 (fun _ ↦ rwIn m) (fun _ ↦ y m) vwIn 0 =
      scalarLikelihoodPostMean f σ (rwIn m) (y m) vwIn :=
    moduleAPostMean_componentwise hf hσ (fun _ ↦ rwIn m) (fun _ ↦ y m) hvw 0
  have hpart1 : ∀ t : ℝ, moduleAPartitionZ ch1
      (Function.update (fun _ : Fin 1 ↦ rwIn m) 0 t) (fun _ ↦ y m) vwIn =
      scalarLikelihoodPartitionZ f σ t (y m) vwIn := fun t ↦ by
    rw [moduleAPartitionZ_componentwise f σ _ _ vwIn, Fintype.prod_unique]
    have h0 : (default : Fin 1) = 0 := rfl
    rw [h0, Function.update_self]
  simp_rw [hpart1] at htw
  rw [hmean1] at htw
  have hvw0 : vwIn ≠ 0 := hvw.ne'
  linear_combination (norm := (field_simp [hvw0]; ring)) -htw / vwIn

/-- **Component-wise posterior variance factorization (Eq. 22)**: for `Measurable f`, `0 < σ`, and
`0 < vwIn`, `moduleAPostVar (componentwiseChannel f σ) rwIn y vwIn =`
`(∑ m, scalarLikelihoodPostVar f σ (rwIn m) (y m) vwIn) / M`. -/
theorem moduleAPostVar_componentwise {M : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    {σ : ℝ} (hσ : 0 < σ) (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    moduleAPostVar (componentwiseChannel f σ) rwIn y vwIn =
      (∑ m : Fin M, scalarLikelihoodPostVar f σ (rwIn m) (y m) vwIn) / M := by
  rw [moduleAPostVar_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h2 : moduleAPostSecondMoment (componentwiseChannel f σ) rwIn y vwIn m =
      scalarLikelihoodPostSecondMoment f σ (rwIn m) (y m) vwIn := by
    simpa [moduleAPostSecondMoment_def, scalarLikelihoodPostSecondMoment_def] using
      moduleAPostMoment_componentwise hf hσ rwIn y hvw m 2
  rw [h2, moduleAPostMean_componentwise hf hσ rwIn y hvw m, scalarLikelihoodPostVar_def]

end ComponentwiseFactorization

/-! ### 3. Gauss--Hermite Quadrature Approximation for Module A -/

section GaussHermiteModuleA

/-- `Q`-point Gauss--Hermite quadrature approximation to the 1D partition function
`scalarLikelihoodPartitionZ` (up to the constant normalization factor
$(\sqrt{2\pi\sigma^2 \pi})^{-1}$ that cancels in posterior moments). -/
noncomputable def ghScalarPartitionZ (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  ∑ q : Fin Q, ghWeight Q q *
    Real.exp (-((y - f (r + Real.sqrt (2 * v) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))

/-- Unfolding equation for `ghScalarPartitionZ`. -/
@[grind =]
theorem ghScalarPartitionZ_def (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) :
    ghScalarPartitionZ Q f σ r y v =
      ∑ q : Fin Q, ghWeight Q q *
        Real.exp (-((y - f (r + Real.sqrt (2 * v) * ghNode Q q)) ^ 2) / (2 * σ ^ 2)) := rfl

/-- `Q`-point Gauss--Hermite quadrature approximation to the 1D posterior mean
`scalarLikelihoodPostMean`. -/
noncomputable def ghScalarPostMean (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  (∑ q : Fin Q, ghWeight Q q * (r + Real.sqrt (2 * v) * ghNode Q q) *
    Real.exp (-((y - f (r + Real.sqrt (2 * v) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))) /
    ghScalarPartitionZ Q f σ r y v

/-- Unfolding equation for `ghScalarPostMean`. -/
@[grind =]
theorem ghScalarPostMean_def (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) :
    ghScalarPostMean Q f σ r y v =
      (∑ q : Fin Q, ghWeight Q q * (r + Real.sqrt (2 * v) * ghNode Q q) *
        Real.exp (-((y - f (r + Real.sqrt (2 * v) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))) /
        ghScalarPartitionZ Q f σ r y v := rfl

/-- `Q`-point Gauss--Hermite quadrature approximation to the 1D posterior second moment
`scalarLikelihoodPostSecondMoment`. -/
noncomputable def ghScalarPostSecondMoment (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  (∑ q : Fin Q, ghWeight Q q * (r + Real.sqrt (2 * v) * ghNode Q q) ^ 2 *
    Real.exp (-((y - f (r + Real.sqrt (2 * v) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))) /
    ghScalarPartitionZ Q f σ r y v

/-- Unfolding equation for `ghScalarPostSecondMoment`. -/
@[grind =]
theorem ghScalarPostSecondMoment_def (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) :
    ghScalarPostSecondMoment Q f σ r y v =
      (∑ q : Fin Q, ghWeight Q q * (r + Real.sqrt (2 * v) * ghNode Q q) ^ 2 *
        Real.exp (-((y - f (r + Real.sqrt (2 * v) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))) /
        ghScalarPartitionZ Q f σ r y v := rfl

/-- `Q`-point Gauss--Hermite quadrature approximation to the 1D posterior variance
`scalarLikelihoodPostVar`. -/
noncomputable def ghScalarPostVar (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) : ℝ :=
  ghScalarPostSecondMoment Q f σ r y v - (ghScalarPostMean Q f σ r y v) ^ 2

/-- Unfolding equation for `ghScalarPostVar`. -/
@[grind =]
theorem ghScalarPostVar_def (Q : ℕ) (f : ℝ → ℝ) (σ r y v : ℝ) :
    ghScalarPostVar Q f σ r y v =
      ghScalarPostSecondMoment Q f σ r y v - (ghScalarPostMean Q f σ r y v) ^ 2 := rfl

/-- `Q`-point Gauss--Hermite quadrature posterior mean vector for component-wise Module A. -/
noncomputable def ghModuleAPostMean {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : Fin M → ℝ :=
  fun m ↦ ghScalarPostMean Q f σ (rwIn m) (y m) vwIn

/-- Unfolding equation for `ghModuleAPostMean`. -/
@[grind =]
theorem ghModuleAPostMean_def {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    ghModuleAPostMean Q f σ rwIn y vwIn =
      fun m ↦ ghScalarPostMean Q f σ (rwIn m) (y m) vwIn := rfl

/-- Coordinate evaluation of `ghModuleAPostMean`. -/
@[simp]
theorem ghModuleAPostMean_apply {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) (m : Fin M) :
    ghModuleAPostMean Q f σ rwIn y vwIn m = ghScalarPostMean Q f σ (rwIn m) (y m) vwIn := rfl

/-- `Q`-point Gauss--Hermite quadrature scalar posterior variance for component-wise Module A. -/
noncomputable def ghModuleAPostVar {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : ℝ :=
  (∑ m : Fin M, ghScalarPostVar Q f σ (rwIn m) (y m) vwIn) / M

/-- Unfolding equation for `ghModuleAPostVar`. -/
@[grind =]
theorem ghModuleAPostVar_def {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    ghModuleAPostVar Q f σ rwIn y vwIn =
      (∑ m : Fin M, ghScalarPostVar Q f σ (rwIn m) (y m) vwIn) / M := rfl

/-- `Q`-point Gauss--Hermite quadrature Onsager coefficient for component-wise Module A. -/
noncomputable def ghModuleAAlpha {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : ℝ :=
  onsagerCoeff (ghModuleAPostVar Q f σ rwIn y vwIn) vwIn

/-- Unfolding equation for `ghModuleAAlpha`. -/
@[grind =]
theorem ghModuleAAlpha_def {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    ghModuleAAlpha Q f σ rwIn y vwIn =
      onsagerCoeff (ghModuleAPostVar Q f σ rwIn y vwIn) vwIn := rfl

/-- `Q`-point Gauss--Hermite quadrature unclipped extrinsic output for component-wise Module A. -/
noncomputable def ghModuleAExtrinsic {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) : (Fin M → ℝ) × ℝ :=
  let α := ghModuleAAlpha Q f σ rwIn y vwIn
  (extrinsicMean (ghModuleAPostMean Q f σ rwIn y vwIn) rwIn α, extrinsicVar vwIn α)

/-- Unfolding equation for `ghModuleAExtrinsic`. -/
@[grind =]
theorem ghModuleAExtrinsic_def {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn : ℝ) :
    ghModuleAExtrinsic Q f σ rwIn y vwIn =
      let α := ghModuleAAlpha Q f σ rwIn y vwIn
      (extrinsicMean (ghModuleAPostMean Q f σ rwIn y vwIn) rwIn α, extrinsicVar vwIn α) := rfl

/-- `Q`-point Gauss--Hermite quadrature clipped extrinsic output for component-wise Module A. -/
noncomputable def ghModuleAExtrinsicClipped {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn eps : ℝ) : (Fin M → ℝ) × ℝ :=
  let α := clipOnsager (ghModuleAAlpha Q f σ rwIn y vwIn) eps
  (extrinsicMean (ghModuleAPostMean Q f σ rwIn y vwIn) rwIn α, extrinsicVar vwIn α)

/-- Unfolding equation for `ghModuleAExtrinsicClipped`. -/
@[grind =]
theorem ghModuleAExtrinsicClipped_def {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) (vwIn eps : ℝ) :
    ghModuleAExtrinsicClipped Q f σ rwIn y vwIn eps =
      let α := clipOnsager (ghModuleAAlpha Q f σ rwIn y vwIn) eps
      (extrinsicMean (ghModuleAPostMean Q f σ rwIn y vwIn) rwIn α, extrinsicVar vwIn α) := rfl

/-- Strict positivity of the `Q`-point Gauss--Hermite partition function for `0 < Q`. -/
theorem ghScalarPartitionZ_pos {Q : ℕ} (hQ : 0 < Q) (f : ℝ → ℝ) (σ r y v : ℝ) :
    0 < ghScalarPartitionZ Q f σ r y v := by
  rw [ghScalarPartitionZ_def]
  exact Finset.sum_pos (fun q _ ↦ mul_pos (ghWeight_pos Q q) (Real.exp_pos _))
    ⟨⟨0, hQ⟩, Finset.mem_univ _⟩

/-- Nonnegativity of the `Q`-point Gauss--Hermite scalar posterior variance for `0 < Q`. -/
theorem ghScalarPostVar_nonneg {Q : ℕ} (hQ : 0 < Q) (f : ℝ → ℝ) (σ r y v : ℝ) :
    0 ≤ ghScalarPostVar Q f σ r y v := by
  rw [ghScalarPostVar_def, ghScalarPostSecondMoment_def, ghScalarPostMean_def]
  set Z : ℝ := ghScalarPartitionZ Q f σ r y v
  have hZ_pos : 0 < Z := ghScalarPartitionZ_pos hQ f σ r y v
  set w : Fin Q → ℝ := fun q ↦ ghWeight Q q *
    Real.exp (-((y - f (r + Real.sqrt (2 * v) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))
  set x : Fin Q → ℝ := fun q ↦ r + Real.sqrt (2 * v) * ghNode Q q
  have hZ_eq : ∑ q : Fin Q, w q = Z := (ghScalarPartitionZ_def Q f σ r y v).symm
  set μ : ℝ := (∑ q : Fin Q, w q * x q) / Z
  have hμZ : ∑ q : Fin Q, w q * x q = μ * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
  have hexp : ∑ q : Fin Q, w q * (x q - μ) ^ 2 =
      (∑ q : Fin Q, w q * x q ^ 2) - 2 * μ * (∑ q : Fin Q, w q * x q) + μ ^ 2 * Z := by
    calc ∑ q : Fin Q, w q * (x q - μ) ^ 2
        = ∑ q : Fin Q, (w q * x q ^ 2 - 2 * μ * (w q * x q) + μ ^ 2 * w q) :=
          Finset.sum_congr rfl fun q _ ↦ by ring
      _ = (∑ q : Fin Q, w q * x q ^ 2) - 2 * μ * (∑ q : Fin Q, w q * x q) + μ ^ 2 * Z := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hZ_eq]
  rw [show ∑ q : Fin Q, ghWeight Q q * x q * Real.exp (-((y - f (x q)) ^ 2) / (2 * σ ^ 2)) =
      ∑ q : Fin Q, w q * x q from Finset.sum_congr rfl fun q _ ↦ by dsimp only [w, x]; ring,
    show ∑ q : Fin Q, ghWeight Q q * x q ^ 2 * Real.exp (-((y - f (x q)) ^ 2) / (2 * σ ^ 2)) =
      ∑ q : Fin Q, w q * x q ^ 2 from Finset.sum_congr rfl fun q _ ↦ by dsimp only [w, x]; ring]
  have hvar : (∑ q : Fin Q, w q * x q ^ 2) / Z - μ ^ 2 =
      (∑ q : Fin Q, w q * (x q - μ) ^ 2) / Z := by
    rw [hexp, hμZ]
    field_simp [hZ_pos.ne']
    ring
  change (∑ q : Fin Q, w q * x q ^ 2) / Z - μ ^ 2 ≥ 0
  rw [hvar]
  exact div_nonneg (Finset.sum_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg (ghWeight_pos Q q).le (Real.exp_pos _).le) (sq_nonneg _)) hZ_pos.le

/-- Strict positivity of the clipped `Q`-point Gauss--Hermite extrinsic variance when `0 < vwIn`,
`0 < eps`, and `eps < 1 / 2`. -/
theorem ghModuleAExtrinsicClipped_var_pos {M : ℕ} (Q : ℕ) (f : ℝ → ℝ) (σ : ℝ)
    (rwIn y : Fin M → ℝ) {vwIn eps : ℝ} (hvw : 0 < vwIn)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    0 < (ghModuleAExtrinsicClipped Q f σ rwIn y vwIn eps).2 := by
  rw [ghModuleAExtrinsicClipped_def]
  exact extrinsicVar_pos hvw (clipOnsager_pos _ heps0) (clipOnsager_lt_one _ heps0 heps1)

private lemma scalarLikelihood_integral_eq_gh_integral (f : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (r y : ℝ) {v : ℝ} (hv : 0 < v) (φ : ℝ → ℝ) :
    ∫ w : ℝ, φ w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y =
      (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        ∫ t : ℝ, φ (r + Real.sqrt (2 * v) * t) *
          Real.exp (-((y - f (r + Real.sqrt (2 * v) * t)) ^ 2) / (2 * σ ^ 2)) *
          Real.exp (-t ^ 2) := by
  set s : ℝ := Real.sqrt (2 * v)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have h1 : ∫ w : ℝ, φ w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y =
      ∫ u : ℝ, φ (r + u) * ProbabilityTheory.gaussianPDFReal r v.toNNReal (r + u) *
        ProbabilityTheory.gaussianPDFReal (f (r + u)) (σ ^ 2).toNNReal y :=
    (integral_add_left_eq_self (fun w : ℝ ↦ φ w * ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y) r).symm
  have h2 : ∫ u : ℝ, φ (r + u) * ProbabilityTheory.gaussianPDFReal r v.toNNReal (r + u) *
      ProbabilityTheory.gaussianPDFReal (f (r + u)) (σ ^ 2).toNNReal y =
      s * ∫ t : ℝ, φ (r + s * t) * ProbabilityTheory.gaussianPDFReal r v.toNNReal (r + s * t) *
        ProbabilityTheory.gaussianPDFReal (f (r + s * t)) (σ ^ 2).toNNReal y := by
    rw [MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ φ (r + u) *
      ProbabilityTheory.gaussianPDFReal r v.toNNReal (r + u) *
      ProbabilityTheory.gaussianPDFReal (f (r + u)) (σ ^ 2).toNNReal y) s,
      smul_eq_mul, abs_inv, abs_of_pos hs, mul_inv_cancel_left₀ hs.ne']
  rw [h1, h2, ← integral_const_mul s]
  conv_rhs => rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv r (r + s * t),
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos (sq_pos_of_pos hσ) (f (r + s * t)) y]
  have hexp : -(r + s * t - r) ^ 2 / (2 * v) = -t ^ 2 := by
    rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * v)]
    field_simp [hv.ne']
  have hpref : s * (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ =
      (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
    have hsqrt : Real.sqrt (2 * Real.pi * v) = Real.sqrt Real.pi * s := by
      rw [← Real.sqrt_mul Real.pi_pos.le (2 * v)]
      ring_nf
    rw [hsqrt, mul_inv, mul_inv]
    field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * σ ^ 2)).ne']
  rw [hexp]
  linear_combination (φ (r + s * t) * Real.exp (-t ^ 2) *
    Real.exp (-(y - f (r + s * t)) ^ 2 / (2 * σ ^ 2))) * hpref

private lemma exp_neg_sq_div_abs_le_one (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    |Real.exp (-(a - b) ^ 2 / c)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hc.le)

private lemma tendsto_gh_denom {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    Filter.Tendsto (fun Q : ℕ ↦ ∑ q : Fin Q, ghWeight Q q *
      Real.exp (-((y - f (r + Real.sqrt (2 * vwIn) * ghNode Q q)) ^ 2) / (2 * σ ^ 2)))
      Filter.atTop (nhds ((Real.sqrt Real.pi * Real.sqrt (2 * Real.pi * σ ^ 2)) *
        scalarLikelihoodPartitionZ f σ r y vwIn)) ∧
    0 < (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi * σ ^ 2)) *
      scalarLikelihoodPartitionZ f σ r y vwIn := by
  set s : ℝ := Real.sqrt (2 * vwIn)
  let g₀ : ℝ → ℝ := fun t ↦ Real.exp (-((y - f (r + s * t)) ^ 2) / (2 * σ ^ 2))
  have hg₀_cont : Continuous g₀ := by fun_prop
  have hg₀_bdd : ∃ C k, ∀ t, |g₀ t| ≤ C * (1 + t ^ (2 * k)) :=
    ⟨1, 0, fun t ↦ (exp_neg_sq_div_abs_le_one y (f (r + s * t)) (by positivity)).trans
      (le_mul_of_one_le_right zero_le_one (by simp))⟩
  have ht0 := tendsto_ghQuadrature hg₀_cont hg₀_bdd
  set C : ℝ := Real.sqrt Real.pi * Real.sqrt (2 * Real.pi * σ ^ 2)
  have hC_pos : 0 < C := by positivity
  have hI0_eq : C * scalarLikelihoodPartitionZ f σ r y vwIn =
      ∫ t : ℝ, g₀ t * Real.exp (-t ^ 2) := by
    have h : ∫ w : ℝ, ProbabilityTheory.gaussianPDFReal r vwIn.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y =
        C⁻¹ * ∫ t : ℝ, g₀ t * Real.exp (-t ^ 2) := by
      simpa [g₀, s, C] using scalarLikelihood_integral_eq_gh_integral f hσ r y hvw (fun _ ↦ 1)
    rw [scalarLikelihoodPartitionZ_def, h, mul_inv_cancel_left₀ hC_pos.ne']
  exact ⟨hI0_eq ▸ ht0, mul_pos hC_pos (scalarLikelihoodPartitionZ_pos hf.measurable hσ r y hvw)⟩

private lemma tendsto_ghScalarPostSecondMoment {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    Filter.Tendsto (fun Q : ℕ ↦ ghScalarPostSecondMoment Q f σ r y vwIn)
      Filter.atTop (nhds (scalarLikelihoodPostSecondMoment f σ r y vwIn)) := by
  set s : ℝ := Real.sqrt (2 * vwIn)
  let g₂ : ℝ → ℝ := fun t ↦
    (r + s * t) ^ 2 * Real.exp (-((y - f (r + s * t)) ^ 2) / (2 * σ ^ 2))
  have hg₂_cont : Continuous g₂ := by fun_prop
  have hg₂_bdd : ∃ C k, ∀ t, |g₂ t| ≤ C * (1 + t ^ (2 * k)) := by
    refine ⟨2 * r ^ 2 + 2 * s ^ 2, 1, fun t ↦ ?_⟩
    rw [abs_mul, abs_sq, mul_one]
    have h1 : (r + s * t) ^ 2 ≤ (2 * r ^ 2 + 2 * s ^ 2) * (1 + t ^ 2) := by
      have hsq : 0 ≤ (r - s * t) ^ 2 := sq_nonneg _
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith [sq_nonneg r, sq_nonneg s]
    calc (r + s * t) ^ 2 * |Real.exp (-((y - f (r + s * t)) ^ 2) / (2 * σ ^ 2))|
        ≤ (r + s * t) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left
            (exp_neg_sq_div_abs_le_one y (f (r + s * t)) (by positivity)) (sq_nonneg _)
      _ = (r + s * t) ^ 2 := mul_one _
      _ ≤ (2 * r ^ 2 + 2 * s ^ 2) * (1 + t ^ 2) := h1
  obtain ⟨ht0, hden_pos⟩ := tendsto_gh_denom hf hσ r y hvw
  have ht2 := tendsto_ghQuadrature hg₂_cont hg₂_bdd
  set C : ℝ := Real.sqrt Real.pi * Real.sqrt (2 * Real.pi * σ ^ 2)
  have hC_pos : 0 < C := by positivity
  have hZ_pos : 0 < scalarLikelihoodPartitionZ f σ r y vwIn :=
    scalarLikelihoodPartitionZ_pos hf.measurable hσ r y hvw
  have hI2_eq : ∫ t : ℝ, g₂ t * Real.exp (-t ^ 2) =
      C * (scalarLikelihoodPostSecondMoment f σ r y vwIn *
        scalarLikelihoodPartitionZ f σ r y vwIn) := by
    have h := scalarLikelihood_integral_eq_gh_integral f hσ r y hvw (fun w ↦ w ^ 2)
    have hM2 : ∫ w : ℝ, w ^ 2 * ProbabilityTheory.gaussianPDFReal r vwIn.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y =
        scalarLikelihoodPostSecondMoment f σ r y vwIn *
          scalarLikelihoodPartitionZ f σ r y vwIn := by
      rw [scalarLikelihoodPostSecondMoment_def, div_mul_cancel₀ _ hZ_pos.ne']
    rw [hM2] at h
    exact ((eq_inv_mul_iff_mul_eq₀ hC_pos.ne').mp h).symm
  have hlim_eq : (∫ t : ℝ, g₂ t * Real.exp (-t ^ 2)) /
      (C * scalarLikelihoodPartitionZ f σ r y vwIn) =
      scalarLikelihoodPostSecondMoment f σ r y vwIn := by
    rw [hI2_eq, mul_div_mul_left _ _ hC_pos.ne', mul_div_cancel_right₀ _ hZ_pos.ne']
  rw [← hlim_eq]
  have hdiv : (fun Q : ℕ ↦ ghScalarPostSecondMoment Q f σ r y vwIn) =
      fun Q : ℕ ↦ (∑ q : Fin Q, ghWeight Q q * g₂ (ghNode Q q)) /
        (∑ q : Fin Q, ghWeight Q q *
          Real.exp (-((y - f (r + Real.sqrt (2 * vwIn) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))) := by
    ext Q
    rw [ghScalarPostSecondMoment_def, ghScalarPartitionZ_def]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [g₂, s]
    ring
  rw [hdiv]
  exact ht2.div ht0 hden_pos.ne'

/-- **Convergence of Gauss--Hermite scalar posterior mean**: for any continuous `f : ℝ → ℝ`,
`0 < σ`, and `0 < vwIn`, `ghScalarPostMean Q f σ r y vwIn` converges to
`scalarLikelihoodPostMean f σ r y vwIn` as `Q → ∞`. -/
theorem tendsto_ghScalarPostMean {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    Filter.Tendsto (fun Q : ℕ ↦ ghScalarPostMean Q f σ r y vwIn)
      Filter.atTop (nhds (scalarLikelihoodPostMean f σ r y vwIn)) := by
  set s : ℝ := Real.sqrt (2 * vwIn)
  let g₁ : ℝ → ℝ := fun t ↦
    (r + s * t) * Real.exp (-((y - f (r + s * t)) ^ 2) / (2 * σ ^ 2))
  have hg₁_cont : Continuous g₁ := by fun_prop
  have hg₁_bdd : ∃ C k, ∀ t, |g₁ t| ≤ C * (1 + t ^ (2 * k)) := by
    refine ⟨|r| + s, 1, fun t ↦ ?_⟩
    rw [abs_mul, mul_one]
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have h1 : |r + s * t| ≤ (|r| + s) * (1 + t ^ 2) := by
      have ht_le : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      calc |r + s * t| ≤ |r| + |s * t| := abs_add_le _ _
        _ = |r| + s * |t| := by rw [abs_mul, abs_of_nonneg hs_nn]
        _ ≤ |r| * (1 + t ^ 2) + s * (1 + t ^ 2) :=
            add_le_add (le_mul_of_one_le_right (abs_nonneg r) (by linarith [sq_nonneg t]))
              (mul_le_mul_of_nonneg_left ht_le hs_nn)
        _ = (|r| + s) * (1 + t ^ 2) := by ring
    calc |r + s * t| * |Real.exp (-((y - f (r + s * t)) ^ 2) / (2 * σ ^ 2))|
        ≤ |r + s * t| * 1 :=
          mul_le_mul_of_nonneg_left
            (exp_neg_sq_div_abs_le_one y (f (r + s * t)) (by positivity)) (abs_nonneg _)
      _ = |r + s * t| := mul_one _
      _ ≤ (|r| + s) * (1 + t ^ 2) := h1
  obtain ⟨ht0, hden_pos⟩ := tendsto_gh_denom hf hσ r y hvw
  have ht1 := tendsto_ghQuadrature hg₁_cont hg₁_bdd
  set C : ℝ := Real.sqrt Real.pi * Real.sqrt (2 * Real.pi * σ ^ 2)
  have hC_pos : 0 < C := by positivity
  have hZ_pos : 0 < scalarLikelihoodPartitionZ f σ r y vwIn :=
    scalarLikelihoodPartitionZ_pos hf.measurable hσ r y hvw
  have hI1_eq : ∫ t : ℝ, g₁ t * Real.exp (-t ^ 2) =
      C * (scalarLikelihoodPostMean f σ r y vwIn *
        scalarLikelihoodPartitionZ f σ r y vwIn) := by
    have h := scalarLikelihood_integral_eq_gh_integral f hσ r y hvw id
    simp only [id_eq] at h
    have hM1 : ∫ w : ℝ, w * ProbabilityTheory.gaussianPDFReal r vwIn.toNNReal w *
        ProbabilityTheory.gaussianPDFReal (f w) (σ ^ 2).toNNReal y =
        scalarLikelihoodPostMean f σ r y vwIn *
          scalarLikelihoodPartitionZ f σ r y vwIn := by
      rw [scalarLikelihoodPostMean_def, div_mul_cancel₀ _ hZ_pos.ne']
    rw [hM1] at h
    exact ((eq_inv_mul_iff_mul_eq₀ hC_pos.ne').mp h).symm
  have hlim_eq : (∫ t : ℝ, g₁ t * Real.exp (-t ^ 2)) /
      (C * scalarLikelihoodPartitionZ f σ r y vwIn) =
      scalarLikelihoodPostMean f σ r y vwIn := by
    rw [hI1_eq, mul_div_mul_left _ _ hC_pos.ne', mul_div_cancel_right₀ _ hZ_pos.ne']
  rw [← hlim_eq]
  have hdiv : (fun Q : ℕ ↦ ghScalarPostMean Q f σ r y vwIn) =
      fun Q : ℕ ↦ (∑ q : Fin Q, ghWeight Q q * g₁ (ghNode Q q)) /
        (∑ q : Fin Q, ghWeight Q q *
          Real.exp (-((y - f (r + Real.sqrt (2 * vwIn) * ghNode Q q)) ^ 2) / (2 * σ ^ 2))) := by
    ext Q
    rw [ghScalarPostMean_def, ghScalarPartitionZ_def]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [g₁, s]
    ring
  rw [hdiv]
  exact ht1.div ht0 hden_pos.ne'

/-- **Convergence of Gauss--Hermite scalar posterior variance**: for any continuous `f : ℝ → ℝ`,
`0 < σ`, and `0 < vwIn`, `ghScalarPostVar Q f σ r y vwIn` converges to
`scalarLikelihoodPostVar f σ r y vwIn` as `Q → ∞`. -/
theorem tendsto_ghScalarPostVar {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (r y : ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    Filter.Tendsto (fun Q : ℕ ↦ ghScalarPostVar Q f σ r y vwIn)
      Filter.atTop (nhds (scalarLikelihoodPostVar f σ r y vwIn)) := by
  simp_rw [ghScalarPostVar_def, scalarLikelihoodPostVar_def]
  exact (tendsto_ghScalarPostSecondMoment hf hσ r y hvw).sub
    ((tendsto_ghScalarPostMean hf hσ r y hvw).pow 2)

/-- **Convergence of Gauss--Hermite Module A posterior mean**: for any continuous `f : ℝ → ℝ`,
`0 < σ`, and `0 < vwIn`, `ghModuleAPostMean Q f σ rwIn y vwIn` converges to
`moduleAPostMean (componentwiseChannel f σ) rwIn y vwIn` as `Q → ∞`. -/
theorem tendsto_ghModuleAPostMean {M : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    Filter.Tendsto (fun Q : ℕ ↦ ghModuleAPostMean Q f σ rwIn y vwIn)
      Filter.atTop (nhds (moduleAPostMean (componentwiseChannel f σ) rwIn y vwIn)) := by
  rw [tendsto_pi_nhds]
  intro m
  rw [moduleAPostMean_componentwise hf.measurable hσ rwIn y hvw m]
  exact tendsto_ghScalarPostMean hf hσ (rwIn m) (y m) hvw

/-- **Convergence of Gauss--Hermite Module A posterior variance**: for any continuous `f : ℝ → ℝ`,
`0 < σ`, and `0 < vwIn`, `ghModuleAPostVar Q f σ rwIn y vwIn` converges to
`moduleAPostVar (componentwiseChannel f σ) rwIn y vwIn` as `Q → ∞`. -/
theorem tendsto_ghModuleAPostVar {M : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    Filter.Tendsto (fun Q : ℕ ↦ ghModuleAPostVar Q f σ rwIn y vwIn)
      Filter.atTop (nhds (moduleAPostVar (componentwiseChannel f σ) rwIn y vwIn)) := by
  rw [moduleAPostVar_componentwise hf.measurable hσ rwIn y hvw]
  simp_rw [ghModuleAPostVar_def]
  refine Filter.Tendsto.div_const ?_ (M : ℝ)
  classical
  generalize (Finset.univ : Finset (Fin M)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    simp_rw [Finset.sum_insert hm]
    exact (tendsto_ghScalarPostVar hf hσ (rwIn m) (y m) hvw).add ih

/-- **Convergence of Gauss--Hermite clipped Module A extrinsic output**: for any continuous
`f : ℝ → ℝ`, `0 < σ`, `0 < vwIn`, `0 < eps`, and `eps < 1 / 2`,
`ghModuleAExtrinsicClipped Q f σ rwIn y vwIn eps` converges to
`moduleAExtrinsicClipped (componentwiseChannel f σ) rwIn y vwIn eps` as `Q → ∞`. -/
theorem tendsto_ghModuleAExtrinsicClipped {M : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (rwIn y : Fin M → ℝ) {vwIn eps : ℝ} (hvw : 0 < vwIn)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    Filter.Tendsto (fun Q : ℕ ↦ ghModuleAExtrinsicClipped Q f σ rwIn y vwIn eps)
      Filter.atTop (nhds (moduleAExtrinsicClipped (componentwiseChannel f σ) rwIn y vwIn eps)) := by
  let αQ : ℕ → ℝ := fun Q ↦ clipOnsager (ghModuleAAlpha Q f σ rwIn y vwIn) eps
  let α : ℝ := clipOnsager (moduleAAlpha (componentwiseChannel f σ) rwIn y vwIn) eps
  have hα_tendsto : Tendsto αQ atTop (nhds α) := by
    have hcont : Continuous (fun x : ℝ ↦ clipOnsager x eps) := by
      simp_rw [clipOnsager_def]
      fun_prop
    exact hcont.continuousAt.tendsto.comp
      ((tendsto_ghModuleAPostVar hf hσ rwIn y hvw).div_const vwIn)
  have h1α_ne : 1 - α ≠ 0 := (one_sub_clipOnsager_pos _ heps0 heps1).ne'
  have h1 : Tendsto
      (fun Q : ℕ ↦ extrinsicMean (ghModuleAPostMean Q f σ rwIn y vwIn) rwIn (αQ Q))
      atTop
      (nhds (extrinsicMean (moduleAPostMean (componentwiseChannel f σ) rwIn y vwIn) rwIn α)) := by
    rw [tendsto_pi_nhds]
    intro m
    simp_rw [extrinsicMean_apply]
    have hm := (tendsto_pi_nhds.mp (tendsto_ghModuleAPostMean hf hσ rwIn y hvw)) m
    exact (hm.sub (hα_tendsto.mul_const (rwIn m))).div (tendsto_const_nhds.sub hα_tendsto) h1α_ne
  have h2 : Tendsto (fun Q : ℕ ↦ extrinsicVar vwIn (αQ Q))
      atTop (nhds (extrinsicVar vwIn α)) := by
    simp_rw [extrinsicVar_def]
    exact (hα_tendsto.div (tendsto_const_nhds.sub hα_tendsto) h1α_ne).mul_const vwIn
  change Tendsto (fun Q : ℕ ↦
      (extrinsicMean (ghModuleAPostMean Q f σ rwIn y vwIn) rwIn (αQ Q),
        extrinsicVar vwIn (αQ Q)))
    atTop (nhds (extrinsicMean (moduleAPostMean (componentwiseChannel f σ) rwIn y vwIn) rwIn α,
      extrinsicVar vwIn α))
  rw [nhds_prod_eq]
  exact h1.prodMk h2

end GaussHermiteModuleA

/-! ### 4. Exact Linear Channel Specialization $f = \mathrm{id}$ -/

section LinearChannelSpecialization

private lemma gaussianPDFReal_mul_gaussianPDFReal_id (r y : ℝ) {v σ : ℝ}
    (hv : 0 < v) (hσ : 0 < σ) (w : ℝ) :
    ProbabilityTheory.gaussianPDFReal r v.toNNReal w *
      ProbabilityTheory.gaussianPDFReal w (σ ^ 2).toNNReal y =
      ProbabilityTheory.gaussianPDFReal r (v + σ ^ 2).toNNReal y *
        ProbabilityTheory.gaussianPDFReal ((σ ^ 2 * r + v * y) / (v + σ ^ 2))
          ((v * σ ^ 2) / (v + σ ^ 2)).toNNReal w := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hvσ : 0 < v + σ ^ 2 := by positivity
  have hvPost : 0 < (v * σ ^ 2) / (v + σ ^ 2) := by positivity
  set μPost : ℝ := (σ ^ 2 * r + v * y) / (v + σ ^ 2)
  set vPost : ℝ := (v * σ ^ 2) / (v + σ ^ 2)
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv r w,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hσ2 w y,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hvσ r y,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hvPost μPost w]
  have hpref : (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ =
      (Real.sqrt (2 * Real.pi * (v + σ ^ 2)))⁻¹ * (Real.sqrt (2 * Real.pi * vPost))⁻¹ := by
    rw [← mul_inv, ← mul_inv]
    congr 1
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [vPost]
    field_simp [hvσ.ne']
  have hexp : Real.exp (-(w - r) ^ 2 / (2 * v)) * Real.exp (-(y - w) ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-(y - r) ^ 2 / (2 * (v + σ ^ 2))) * Real.exp (-(w - μPost) ^ 2 / (2 * vPost)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [μPost, vPost]
    field_simp [hv.ne', hσ2.ne', hvσ.ne']
    ring
  calc ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w - r) ^ 2 / (2 * v))) *
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y - w) ^ 2 / (2 * σ ^ 2)))
      = ((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) *
          (Real.exp (-(w - r) ^ 2 / (2 * v)) * Real.exp (-(y - w) ^ 2 / (2 * σ ^ 2))) := by ring
    _ = ((Real.sqrt (2 * Real.pi * (v + σ ^ 2)))⁻¹ * (Real.sqrt (2 * Real.pi * vPost))⁻¹) *
          (Real.exp (-(y - r) ^ 2 / (2 * (v + σ ^ 2))) *
            Real.exp (-(w - μPost) ^ 2 / (2 * vPost))) := by rw [hpref, hexp]
    _ = ((Real.sqrt (2 * Real.pi * (v + σ ^ 2)))⁻¹ * Real.exp (-(y - r) ^ 2 / (2 * (v + σ ^ 2)))) *
          ((Real.sqrt (2 * Real.pi * vPost))⁻¹ * Real.exp (-(w - μPost) ^ 2 / (2 * vPost))) := by
        ring

private lemma integral_pow_mul_gaussianPDFReal_shift (k : ℕ) (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ w : ℝ, w ^ k * ProbabilityTheory.gaussianPDFReal μ τ.toNNReal w =
      ∫ u : ℝ, (μ + u) ^ k * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u := by
  rw [← integral_add_left_eq_self (fun w : ℝ ↦
    w ^ k * ProbabilityTheory.gaussianPDFReal μ τ.toNNReal w) μ]
  refine integral_congr_ae (ae_of_all volume fun u ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hτ μ (μ + u),
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hτ 0 u]
  simp

private lemma integral_mul_gaussianPDFReal (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ w : ℝ, w * ProbabilityTheory.gaussianPDFReal μ τ.toNNReal w = μ := by
  have hshift := integral_pow_mul_gaussianPDFReal_shift 1 μ hτ
  simp only [pow_one] at hshift
  have h1 : Integrable (fun u : ℝ ↦ μ * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 τ.toNNReal).const_mul μ
  have h2 : Integrable (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) :=
    (integrable_poly_mul_gaussianPDFReal 0 hτ Polynomial.X).congr
      (ae_of_all volume fun u ↦ by simp)
  have hodd : ∫ u : ℝ, u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u = 0 := by
    have hneg : ∫ u : ℝ, (-u) * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal (-u) =
        ∫ u : ℝ, u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u :=
      integral_neg_eq_self (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) volume
    have hsym : (fun u : ℝ ↦ (-u) * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal (-u)) =
        fun u : ℝ ↦ -(u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) := by
      ext u
      rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hτ 0 (-u),
        ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hτ 0 u]
      simp
    rw [hsym, integral_neg] at hneg
    linarith
  rw [hshift, show (fun u : ℝ ↦ (μ + u) * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) =
      fun u ↦ μ * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u +
        u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u from funext fun u ↦ by ring,
    integral_add h1 h2, integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hτ).ne',
    hodd, mul_one, add_zero]

private lemma integral_sq_mul_gaussianPDFReal (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ w : ℝ, w ^ 2 * ProbabilityTheory.gaussianPDFReal μ τ.toNNReal w = μ ^ 2 + τ := by
  have hshift := integral_pow_mul_gaussianPDFReal_shift 2 μ hτ
  have h0 : Integrable (fun u : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 τ.toNNReal
  have h1 : Integrable (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) :=
    (integrable_poly_mul_gaussianPDFReal 0 hτ Polynomial.X).congr
      (ae_of_all volume fun u ↦ by simp)
  have h2 : Integrable (fun u : ℝ ↦ u ^ 2 * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) :=
    (integrable_poly_mul_gaussianPDFReal 0 hτ (Polynomial.X ^ 2)).congr
      (ae_of_all volume fun u ↦ by simp)
  have h0_val : ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hτ).ne'
  have h1_val : ∫ u : ℝ, u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u = 0 :=
    integral_mul_gaussianPDFReal 0 hτ
  have h2_val : ∫ u : ℝ, u ^ 2 * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u = τ := by
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ ↦ x * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal x)
          (ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u -
            (u ^ 2 * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) / τ) u := by
      intro u
      have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 τ.toNNReal u
      rw [Real.coe_toNNReal τ hτ.le] at hd
      refine ((hasDerivAt_id u).mul hd).congr_deriv ?_
      simp only [id_eq, one_mul]
      ring
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (h0.sub (h2.div_const τ)) h1
    rw [integral_sub h0 (h2.div_const τ), integral_div, h0_val] at hzero
    exact (div_eq_one_iff_eq hτ.ne').mp (by linarith)
  have hadd := integral_add ((h0.const_mul (μ ^ 2)).add (h1.const_mul (2 * μ))) h2
  simp only [Pi.add_apply, integral_add (h0.const_mul (μ ^ 2)) (h1.const_mul (2 * μ)),
    integral_const_mul] at hadd
  rw [hshift, show (fun u : ℝ ↦ (μ + u) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) =
      fun u ↦ μ ^ 2 * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u +
        2 * μ * (u * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u) +
        u ^ 2 * ProbabilityTheory.gaussianPDFReal 0 τ.toNNReal u from funext fun u ↦ by ring,
    hadd, h0_val, h1_val, h2_val]
  ring

private lemma scalarLikelihoodMoment_id (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (r y : ℝ)
    {vwIn : ℝ} (hvw : 0 < vwIn) :
    ∫ w : ℝ, w ^ k * ProbabilityTheory.gaussianPDFReal r vwIn.toNNReal w *
      ProbabilityTheory.gaussianPDFReal (id w) (σ ^ 2).toNNReal y =
      ProbabilityTheory.gaussianPDFReal r (vwIn + σ ^ 2).toNNReal y *
        ∫ w : ℝ, w ^ k * ProbabilityTheory.gaussianPDFReal ((σ ^ 2 * r + vwIn * y) / (vwIn + σ ^ 2))
          ((vwIn * σ ^ 2) / (vwIn + σ ^ 2)).toNNReal w := by
  simp only [id_eq]
  rw [show (fun w : ℝ ↦ w ^ k * ProbabilityTheory.gaussianPDFReal r vwIn.toNNReal w *
      ProbabilityTheory.gaussianPDFReal w (σ ^ 2).toNNReal y) =
      fun w : ℝ ↦ ProbabilityTheory.gaussianPDFReal r (vwIn + σ ^ 2).toNNReal y *
        (w ^ k * ProbabilityTheory.gaussianPDFReal ((σ ^ 2 * r + vwIn * y) / (vwIn + σ ^ 2))
          ((vwIn * σ ^ 2) / (vwIn + σ ^ 2)).toNNReal w) from funext fun w ↦ by
      rw [mul_assoc, gaussianPDFReal_mul_gaussianPDFReal_id r y hvw hσ w]
      ring,
    integral_const_mul]

private lemma scalarLikelihoodPartitionZ_id {σ : ℝ} (hσ : 0 < σ) (r y : ℝ)
    {vwIn : ℝ} (hvw : 0 < vwIn) :
    scalarLikelihoodPartitionZ id σ r y vwIn =
      ProbabilityTheory.gaussianPDFReal r (vwIn + σ ^ 2).toNNReal y := by
  have hvPost : 0 < (vwIn * σ ^ 2) / (vwIn + σ ^ 2) := by positivity
  have h0 := scalarLikelihoodMoment_id 0 hσ r y hvw
  simp only [pow_zero, one_mul, id_eq,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr hvPost).ne',
    mul_one] at h0
  exact h0

/-- **Exact scalar posterior mean for linear channel $f = \mathrm{id}$**: for `0 < σ` and
`0 < vwIn`, `scalarLikelihoodPostMean id σ r y vwIn = (σ ^ 2 * r + vwIn * y) / (vwIn + σ ^ 2)`. -/
theorem scalarLikelihoodPostMean_id {σ : ℝ} (hσ : 0 < σ) (r y : ℝ)
    {vwIn : ℝ} (hvw : 0 < vwIn) :
    scalarLikelihoodPostMean id σ r y vwIn = (σ ^ 2 * r + vwIn * y) / (vwIn + σ ^ 2) := by
  have hvσ : 0 < vwIn + σ ^ 2 := by positivity
  have hvPost : 0 < (vwIn * σ ^ 2) / (vwIn + σ ^ 2) := by positivity
  have hC_pos : 0 < ProbabilityTheory.gaussianPDFReal r (vwIn + σ ^ 2).toNNReal y :=
    ProbabilityTheory.gaussianPDFReal_pos r (vwIn + σ ^ 2).toNNReal y
      (Real.toNNReal_pos.mpr hvσ).ne'
  have h1 := scalarLikelihoodMoment_id 1 hσ r y hvw
  simp only [pow_one] at h1
  rw [integral_mul_gaussianPDFReal _ hvPost] at h1
  rw [scalarLikelihoodPostMean_def, h1, scalarLikelihoodPartitionZ_id hσ r y hvw,
    mul_div_cancel_left₀ _ hC_pos.ne']

/-- **Exact scalar posterior variance for linear channel $f = \mathrm{id}$**: for `0 < σ` and
`0 < vwIn`, `scalarLikelihoodPostVar id σ r y vwIn = (vwIn * σ ^ 2) / (vwIn + σ ^ 2)`. -/
theorem scalarLikelihoodPostVar_id {σ : ℝ} (hσ : 0 < σ) (r y : ℝ)
    {vwIn : ℝ} (hvw : 0 < vwIn) :
    scalarLikelihoodPostVar id σ r y vwIn = (vwIn * σ ^ 2) / (vwIn + σ ^ 2) := by
  have hvσ : 0 < vwIn + σ ^ 2 := by positivity
  have hvPost : 0 < (vwIn * σ ^ 2) / (vwIn + σ ^ 2) := by positivity
  have hC_pos : 0 < ProbabilityTheory.gaussianPDFReal r (vwIn + σ ^ 2).toNNReal y :=
    ProbabilityTheory.gaussianPDFReal_pos r (vwIn + σ ^ 2).toNNReal y
      (Real.toNNReal_pos.mpr hvσ).ne'
  have h2 := scalarLikelihoodMoment_id 2 hσ r y hvw
  rw [integral_sq_mul_gaussianPDFReal _ hvPost] at h2
  rw [scalarLikelihoodPostVar_def, scalarLikelihoodPostSecondMoment_def, h2,
    scalarLikelihoodPartitionZ_id hσ r y hvw, mul_div_cancel_left₀ _ hC_pos.ne',
    scalarLikelihoodPostMean_id hσ r y hvw]
  ring

/-- **Exact Module A posterior variance for linear channel $f = \mathrm{id}$**: for `0 < M`,
`0 < σ`, and `0 < vwIn`,
`moduleAPostVar (componentwiseChannel id σ) rwIn y vwIn = (vwIn * σ ^ 2) / (vwIn + σ ^ 2)`. -/
theorem moduleAPostVar_id {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    moduleAPostVar (componentwiseChannel id σ) rwIn y vwIn =
      (vwIn * σ ^ 2) / (vwIn + σ ^ 2) := by
  rw [moduleAPostVar_componentwise measurable_id hσ rwIn y hvw]
  simp_rw [scalarLikelihoodPostVar_id hσ _ _ hvw, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')

/-- **Exact Module A Onsager coefficient for linear channel $f = \mathrm{id}$**: for `0 < M`,
`0 < σ`, and `0 < vwIn`,
`moduleAAlpha (componentwiseChannel id σ) rwIn y vwIn = σ ^ 2 / (vwIn + σ ^ 2)`. -/
theorem moduleAAlpha_id {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    moduleAAlpha (componentwiseChannel id σ) rwIn y vwIn = σ ^ 2 / (vwIn + σ ^ 2) := by
  rw [moduleAAlpha_def, onsagerCoeff_def, moduleAPostVar_id hM hσ rwIn y hvw]
  field_simp [hvw.ne', (by positivity : vwIn + σ ^ 2 ≠ 0)]

/-- **Exact Module A extrinsic output for linear channel $f = \mathrm{id}$**: for `0 < M`,
`0 < σ`, and `0 < vwIn`,
`moduleAExtrinsic (componentwiseChannel id σ) rwIn y vwIn = (y, σ ^ 2)`. -/
theorem moduleAExtrinsic_id {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (rwIn y : Fin M → ℝ) {vwIn : ℝ} (hvw : 0 < vwIn) :
    moduleAExtrinsic (componentwiseChannel id σ) rwIn y vwIn = (y, σ ^ 2) := by
  rw [moduleAExtrinsic_def, moduleAAlpha_id hM hσ rwIn y hvw]
  have hden : vwIn + σ ^ 2 ≠ 0 := by positivity
  ext m
  · simp only [extrinsicMean_apply, moduleAPostMean_componentwise measurable_id hσ rwIn y hvw m,
      scalarLikelihoodPostMean_id hσ (rwIn m) (y m) hvw]
    field_simp [hvw.ne', hden]
    ring
  · simp only [extrinsicVar_def]
    field_simp [hvw.ne', hden]
    ring

end LinearChannelSpecialization

end Papers.arxiv_2604_19061
