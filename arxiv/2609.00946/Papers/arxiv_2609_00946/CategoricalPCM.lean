module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2609_00946.CategoricalPCMCov
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Matrix.PosDef

/-!
# Precision-Weighted Optimal Direction and Evaluation-Half Orthogonality for Categorical PCM

Subsections D.3 and D.4 (`\label{app:catpcm:optimal}`, L1386–1430) of
`cit_for_llms.tex`: Proposition 22 signal-to-noise ratio supremum (`catPCMSNR_sSup_eq`),
attainment characterizations (`catPCMSNR_eq_sup_iff`, `catPCMSNR_eq_sup_and_nonneg_iff`), and
evaluation-half orthogonality (`sum_inner_residuals_eq_of_orth`) plus conditional bias bounds.

## Main declarations

* `Papers.arxiv_2609_00946.CatPCMDirectionClass`, `catPCMSNR`, `optCatPCMDirection`,
  `catPCMSNR_sSup_eq`, `catPCMSNR_eq_sup_iff`, `catPCMSNR_eq_sup_and_nonneg_iff`,
  `neg_optCatPCMDirection_attains_and_not_pos_smul`, `exists_neg_optimal_catPCMDirection`
* `Papers.arxiv_2609_00946.sum_inner_residuals_eq_of_orth`, `sum_inner_residuals_decomp`,
  `condExp_abs_scaled_bias_le_sqrt_mul_errors`, `tendstoInMeasure_scaled_bias_of_oP`,
  `tendstoInMeasure_scaled_bias_of_condExp_bound`,
  `evaluationHalf_condMeanZero_and_bias_tendstoInMeasure`

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Subsections D.3–D.4 (`\label{app:catpcm:optimal}`,
  L1386–1430): Proposition 22 (`prop:catpcm`), Equation (23)
  (`eq:catpcm:snr`), `eq:catpcm:cs`, and Equation (25) (`eq:catpcm:orth`).

## Formalization Notes

* In Proposition 22 (`\label{prop:catpcm}`, `cit_for_llms.tex` L1398), attainment is stated with
  "for some $\kappa > 0$", whereas $(\mathbb{E}\langle h, f\rangle)^2 / \mathbb{E}[f^\top \Sigma f]$
  is invariant under $f \mapsto -f$, so $\kappa < 0$ also attains the supremum. We prove the exact
  $\kappa \neq 0$ characterization (`catPCMSNR_eq_sup_iff`), the sign-restricted $\kappa > 0$
  equivalence under $\mathbb{E}\langle h, f\rangle \ge 0$ (`catPCMSNR_eq_sup_and_nonneg_iff`), and
  counterexamples at $\kappa = -1$ (`neg_optCatPCMDirection_attains_and_not_pos_smul` and
  `exists_neg_optimal_catPCMDirection`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_00946

/-! ### 4. Proposition 22: Precision-Weighted Direction Maximizing SNR (`L1389–1410`) -/

section OptimalDirection

/-- Admissible direction class $\mathcal{F}$ (`cit_for_llms.tex` L1393): measurable maps
`f : α → EuclideanSpace ℝ (Fin K)` with `0 < ∫ x, f(x)ᵀ SigmaMat(x) f(x) ∂μ < ∞`. -/
@[expose] def CatPCMDirectionClass {α : Type*} [MeasurableSpace α] (μ : Measure α) {K : ℕ}
    (SigmaMat : α → Matrix (Fin K) (Fin K) ℝ) : Set (α → EuclideanSpace ℝ (Fin K)) :=
  {f | Measurable f ∧ 0 < ∫ x, catQuadForm (SigmaMat x) (f x) ∂μ ∧
    Integrable (fun x ↦ catQuadForm (SigmaMat x) (f x)) μ}

/-- Population signal-to-noise ratio functional
$\mathrm{SNR}(f) = (\int \langle h, f\rangle\,d\mu)^2 / \int f^\top \Sigma f\,d\mu$
(`eq:catpcm:snr`, `cit_for_llms.tex` L1396). -/
@[expose] noncomputable def catPCMSNR {α : Type*} [MeasurableSpace α] (μ : Measure α) {K : ℕ}
    (SigmaMat : α → Matrix (Fin K) (Fin K) ℝ) (h f : α → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (∫ x, inner ℝ (h x) (f x) ∂μ) ^ 2 / (∫ x, catQuadForm (SigmaMat x) (f x) ∂μ)

/-- Precision-weighted optimal direction $f_{\mathrm{opt}}(x) = \Sigma(x)^{-1} h(x)$
(`cit_for_llms.tex` L1398, L1407). -/
@[expose] noncomputable def optCatPCMDirection {α : Type*} {K : ℕ}
    (SigmaMat : α → Matrix (Fin K) (Fin K) ℝ) (h : α → EuclideanSpace ℝ (Fin K)) (x : α) :
    EuclideanSpace ℝ (Fin K) := Matrix.toEuclideanLin (SigmaMat x)⁻¹ (h x)

/-- Applying `Matrix.toEuclideanLin (A x) (v x)` preserves Borel measurability. -/
lemma measurable_toEuclideanLin_apply {α : Type*} [MeasurableSpace α] {K : ℕ}
    {A : α → Matrix (Fin K) (Fin K) ℝ} (hA : Measurable A)
    {v : α → EuclideanSpace ℝ (Fin K)} (hv : Measurable v) :
    Measurable fun x ↦ Matrix.toEuclideanLin (A x) (v x) := by
  rw [show (fun x ↦ Matrix.toEuclideanLin (A x) (v x)) =
      WithLp.toLp 2 ∘ fun x (i : Fin K) ↦ ∑ j : Fin K, A x i j * v x j by
    ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  have hv_ofLp : Measurable (fun x ↦ (v x).ofLp) :=
    (WithLp.measurable_ofLp (p := 2) (X := Fin K → ℝ)).comp hv
  exact (WithLp.measurable_toLp (p := 2) (X := Fin K → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
        ((measurable_pi_apply j).comp hv_ofLp))

private lemma measurable_cfc_sqrt_inv {α : Type*} [MeasurableSpace α] {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} (hSigma : Measurable SigmaMat) :
    Measurable fun x ↦ (CFC.sqrt (SigmaMat x))⁻¹ :=
  TauCeti.measurable_matrix_inv.comp (Matrix.measurable_cfc_sqrt.comp hSigma)

private lemma mulVec_dotProduct_mulVec_of_symm {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℝ}
    (hA : Aᵀ = A) (u v : Fin K → ℝ) : (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ ((A * B) *ᵥ v) := by
  rw [← Matrix.vecMul_transpose, hA, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma norm_sq_cfc_sqrt_toEuclideanLin {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin K)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt M) v‖ ^ 2 = catQuadForm M v := by
  have hsymm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, catQuadForm_eq_dotProduct, Matrix.toLpLin_apply]
  rw [show (∑ i : Fin K, (CFC.sqrt M *ᵥ v.ofLp) i ^ 2) =
      (CFC.sqrt M *ᵥ v.ofLp) ⬝ᵥ (CFC.sqrt M *ᵥ v.ofLp) by simp [dotProduct, sq],
    mulVec_dotProduct_mulVec_of_symm hsymm, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]

lemma norm_sq_inv_cfc_sqrt_toEuclideanLin {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin K)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt M)⁻¹ v‖ ^ 2 = catQuadForm M⁻¹ v := by
  have hsymm : (CFC.sqrt M)⁻¹ᵀ = (CFC.sqrt M)⁻¹ := hM.invSqrt_def ▸ hM.isSymm_invSqrt
  have hsq : (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := hM.invSqrt_def ▸ hM.invSqrt_mul_invSqrt
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, catQuadForm_eq_dotProduct, Matrix.toLpLin_apply]
  rw [show (∑ i : Fin K, ((CFC.sqrt M)⁻¹ *ᵥ v.ofLp) i ^ 2) =
      ((CFC.sqrt M)⁻¹ *ᵥ v.ofLp) ⬝ᵥ ((CFC.sqrt M)⁻¹ *ᵥ v.ofLp) by simp [dotProduct, sq],
    mulVec_dotProduct_mulVec_of_symm hsymm, hsq]

lemma inner_inv_cfc_sqrt_cfc_sqrt {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosDef) (h f : EuclideanSpace ℝ (Fin K)) :
    inner ℝ (Matrix.toEuclideanLin (CFC.sqrt M)⁻¹ h) (Matrix.toEuclideanLin (CFC.sqrt M) f) =
      inner ℝ h f := by
  have hsymm : (CFC.sqrt M)⁻¹ᵀ = (CFC.sqrt M)⁻¹ := hM.invSqrt_def ▸ hM.isSymm_invSqrt
  have hmul : (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 := hM.invSqrt_def ▸ hM.invSqrt_mul_sqrt
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm _ ((CFC.sqrt M)⁻¹ *ᵥ h.ofLp), mulVec_dotProduct_mulVec_of_symm hsymm,
    hmul, Matrix.one_mulVec, dotProduct_comm]

lemma catQuadForm_inv_optCatPCMDirection {α : Type*} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h : α → EuclideanSpace ℝ (Fin K)}
    {x : α} (hSigma : (SigmaMat x).PosDef) :
    catQuadForm (SigmaMat x) (optCatPCMDirection SigmaMat h x) =
      catQuadForm (SigmaMat x)⁻¹ (h x) := by
  simp only [optCatPCMDirection, catQuadForm_eq_dotProduct, Matrix.toLpLin_apply]
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'),
    Matrix.one_mulVec, dotProduct_comm]

lemma inner_self_optCatPCMDirection {α : Type*} {K : ℕ}
    (SigmaMat : α → Matrix (Fin K) (Fin K) ℝ) (h : α → EuclideanSpace ℝ (Fin K)) (x : α) :
    inner ℝ (h x) (optCatPCMDirection SigmaMat h x) = catQuadForm (SigmaMat x)⁻¹ (h x) := by
  rw [catQuadForm_apply, optCatPCMDirection]

private lemma whitened_quad_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h f : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h) (hf_meas : Measurable f)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ)
    (hf_int : Integrable (fun x ↦ catQuadForm (SigmaMat x) (f x)) μ) :
    Measurable (fun x ↦ Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)) ∧
      Measurable (fun x ↦ Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)) ∧
      ((fun x ↦ ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)‖ ^ 2) =ᵐ[μ]
        fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) ∧
      ((fun x ↦ ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)‖ ^ 2) =ᵐ[μ]
        fun x ↦ catQuadForm (SigmaMat x) (f x)) ∧
      Integrable (fun x ↦ ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)‖ ^ 2) μ ∧
      Integrable (fun x ↦ ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)‖ ^ 2) μ ∧
      Integrable (fun x ↦ ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)‖ *
        ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)‖) μ ∧
      ((fun x ↦ inner ℝ (h x) (f x)) =ᵐ[μ] fun x ↦
        inner ℝ (Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x))
          (Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x))) ∧
      Integrable (fun x ↦ inner ℝ (h x) (f x)) μ ∧
      Integrable (fun x ↦
        inner ℝ (Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x))
          (Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x))) μ := by
  let u : α → EuclideanSpace ℝ (Fin K) := fun x ↦
    Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)
  let w : α → EuclideanSpace ℝ (Fin K) := fun x ↦
    Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)
  have hu_meas : Measurable u :=
    measurable_toEuclideanLin_apply (measurable_cfc_sqrt_inv hSigma_meas) hh_meas
  have hw_meas : Measurable w :=
    measurable_toEuclideanLin_apply (Matrix.measurable_cfc_sqrt.comp hSigma_meas) hf_meas
  have hu_sq : (fun x ↦ ‖u x‖ ^ 2) =ᵐ[μ] fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x) := by
    filter_upwards [hSigma_pd] with x hx; exact norm_sq_inv_cfc_sqrt_toEuclideanLin hx (h x)
  have hw_sq : (fun x ↦ ‖w x‖ ^ 2) =ᵐ[μ] fun x ↦ catQuadForm (SigmaMat x) (f x) := by
    filter_upwards [hSigma_pd] with x hx; exact norm_sq_cfc_sqrt_toEuclideanLin hx (f x)
  have hu_int : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := hh_int.congr hu_sq.symm
  have hw_int : Integrable (fun x ↦ ‖w x‖ ^ 2) μ := hf_int.congr hw_sq.symm
  have huw_int : Integrable (fun x ↦ ‖u x‖ * ‖w x‖) μ := by
    refine Integrable.mono' ((hu_int.add hw_int).const_mul (1 / 2))
      (hu_meas.norm.mul hw_meas.norm).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)]
  have hinner_ae : (fun x ↦ inner ℝ (h x) (f x)) =ᵐ[μ] fun x ↦ inner ℝ (u x) (w x) := by
    filter_upwards [hSigma_pd] with x hx; exact (inner_inv_cfc_sqrt_cfc_sqrt hx (h x) (f x)).symm
  have hinner_uw : Integrable (fun x ↦ inner ℝ (u x) (w x)) μ :=
    Integrable.mono' huw_int
      (Continuous.measurable2 continuous_inner hu_meas hw_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  exact ⟨hu_meas, hw_meas, hu_sq, hw_sq, hu_int, hw_int, huw_int, hinner_ae,
    hinner_uw.congr hinner_ae.symm, hinner_uw⟩

/-- **Cauchy–Schwarz chain in Proposition 22 (`eq:catpcm:cs`, `cit_for_llms.tex` L1404–1405)**:
for every `f ∈ CatPCMDirectionClass μ SigmaMat`, `x ↦ ⟪h x, f x⟫` is integrable and
`∫ ⟪h, f⟫ dμ ≤ ∫ ‖Σ^{-1/2} h‖ ‖Σ^{1/2} f‖ dμ ≤ (∫ hᵀ Σ^{-1} h dμ)^{1/2} (∫ fᵀ Σ f dμ)^{1/2}`. -/
theorem catPCMSNR_cauchy_schwarz_chain {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h f : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ)
    (hf : f ∈ CatPCMDirectionClass μ SigmaMat) :
    Integrable (fun x ↦ inner ℝ (h x) (f x)) μ ∧
      ∫ x, inner ℝ (h x) (f x) ∂μ ≤
        ∫ x, ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)‖ *
          ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)‖ ∂μ ∧
      ∫ x, ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)‖ *
          ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)‖ ∂μ ≤
        Real.sqrt (∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ) *
          Real.sqrt (∫ x, catQuadForm (SigmaMat x) (f x) ∂μ) := by
  rcases hf with ⟨hf_meas, hf_pos, hf_int⟩
  rcases whitened_quad_integrable hSigma_meas hh_meas hf_meas hSigma_pd hh_int hf_int with
    ⟨_, _, hu_norm_sq, hw_norm_sq, hu_sq_int, hw_sq_int, huw_norm_int, hinner_ae, hinner_int, _⟩
  let u : α → EuclideanSpace ℝ (Fin K) := fun x ↦
    Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)
  let w : α → EuclideanSpace ℝ (Fin K) := fun x ↦
    Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)
  have hstep1 : ∫ x, inner ℝ (h x) (f x) ∂μ ≤ ∫ x, ‖u x‖ * ‖w x‖ ∂μ := by
    rw [integral_congr_ae hinner_ae]
    exact integral_mono (hinner_int.congr hinner_ae) huw_norm_int fun x ↦ real_inner_le_norm _ _
  set A : ℝ := ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ
  set B : ℝ := ∫ x, catQuadForm (SigmaMat x) (f x) ∂μ
  have hA_eq : ∫ x, ‖u x‖ ^ 2 ∂μ = A := integral_congr_ae hu_norm_sq
  have hB_eq : ∫ x, ‖w x‖ ^ 2 ∂μ = B := integral_congr_ae hw_norm_sq
  have hA_nonneg : 0 ≤ A := hA_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨hinner_int, hstep1, ?_⟩
  by_cases hA0 : A = 0
  · have hu0 : (fun x ↦ ‖u x‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu_sq_int).mp (hA_eq.trans hA0)
    have huw0 : (fun x ↦ ‖u x‖ * ‖w x‖) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hu0] with x hx
      simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx; simp [hx]
    change ∫ x, ‖u x‖ * ‖w x‖ ∂μ ≤ Real.sqrt A * Real.sqrt B
    rw [integral_congr_ae huw0, integral_zero, hA0, Real.sqrt_zero, zero_mul]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    let t : ℝ := Real.sqrt B / Real.sqrt A
    have hquad : 0 ≤ ∫ x, (t * ‖u x‖ - ‖w x‖) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ x, (t * ‖u x‖ - ‖w x‖) ^ 2 ∂μ =
        t ^ 2 * A - 2 * t * (∫ x, ‖u x‖ * ‖w x‖ ∂μ) + B := by
      have h1 : Integrable (fun x ↦ t ^ 2 * ‖u x‖ ^ 2) μ := hu_sq_int.const_mul (t ^ 2)
      have h2 : Integrable (fun x ↦ 2 * t * (‖u x‖ * ‖w x‖)) μ := huw_norm_int.const_mul (2 * t)
      have h12 : Integrable (fun x ↦ t ^ 2 * ‖u x‖ ^ 2 - 2 * t * (‖u x‖ * ‖w x‖)) μ := h1.sub h2
      rw [show (fun x ↦ (t * ‖u x‖ - ‖w x‖) ^ 2) =
            fun x ↦ (t ^ 2 * ‖u x‖ ^ 2 - 2 * t * (‖u x‖ * ‖w x‖)) + ‖w x‖ ^ 2 by ext; ring,
        integral_add h12 hw_sq_int, integral_sub h1 h2, integral_const_mul, integral_const_mul,
        hA_eq, hB_eq]
    have ht_sq : t ^ 2 * A = B := by
      simp only [t, div_pow, Real.sq_sqrt hf_pos.le, Real.sq_sqrt hA_pos.le]
      field_simp [hA_pos.ne']
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hf_pos) (Real.sqrt_pos.mpr hA_pos)
    have h_le_div : ∫ x, ‖u x‖ * ‖w x‖ ∂μ ≤ B / t := by rw [le_div_iff₀ ht_pos]; linarith
    have hB_div_t : B / t = Real.sqrt A * Real.sqrt B := by
      simp only [t, div_div_eq_mul_div]; rw [div_eq_iff (Real.sqrt_pos.mpr hf_pos).ne']
      rw [mul_assoc, Real.mul_self_sqrt hf_pos.le]; ring
    rwa [hB_div_t] at h_le_div

/-- Upper bound `catPCMSNR μ SigmaMat h f ≤ ∫ hᵀ Σ⁻¹ h dμ` for all
`f ∈ CatPCMDirectionClass μ SigmaMat`. -/
theorem catPCMSNR_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h f : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ)
    (hf : f ∈ CatPCMDirectionClass μ SigmaMat) :
    catPCMSNR μ SigmaMat h f ≤ ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ := by
  rcases catPCMSNR_cauchy_schwarz_chain hSigma_meas hh_meas hSigma_pd hh_int hf with ⟨_, h1, h2⟩
  rcases hf with ⟨hf_meas, hf_pos, hf_int⟩
  have hqneg : (fun x ↦ catQuadForm (SigmaMat x) ((-f) x)) =
      fun x ↦ catQuadForm (SigmaMat x) (f x) := by ext x; simp [Matrix.mulVec_neg, dotProduct_neg]
  have hneg_mem : (-f) ∈ CatPCMDirectionClass μ SigmaMat :=
    ⟨hf_meas.neg, by rwa [hqneg], by rwa [hqneg]⟩
  rcases catPCMSNR_cauchy_schwarz_chain hSigma_meas hh_meas hSigma_pd hh_int hneg_mem with
    ⟨_, h1_neg, h2_neg⟩
  have h_neg_norm : (fun x ↦ ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)‖ *
      ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) ((-f) x)‖) =
      fun x ↦ ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)‖ *
        ‖Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)‖ := by ext x; simp [map_neg, norm_neg]
  rw [show (∫ x, inner ℝ (h x) ((-f) x) ∂μ) = -∫ x, inner ℝ (h x) (f x) ∂μ by
      rw [show (fun x ↦ inner ℝ (h x) ((-f) x)) = fun x ↦ -inner ℝ (h x) (f x) by
        ext x; simp [inner_neg_right], integral_neg], h_neg_norm] at h1_neg
  rw [h_neg_norm] at h2_neg
  set R : ℝ := Real.sqrt (∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ) *
    Real.sqrt (∫ x, catQuadForm (SigmaMat x) (f x) ∂μ)
  have habs : |∫ x, inner ℝ (h x) (f x) ∂μ| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
  have hR_nonneg : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (∫ x, inner ℝ (h x) (f x) ∂μ) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hR_nonneg])
  have hA_nonneg : 0 ≤ ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ :=
    integral_nonneg_of_ae (hSigma_pd.mono fun x hx ↦
      catQuadForm_nonneg_of_posSemidef hx.inv.posSemidef (h x))
  have hR_sq : R ^ 2 = (∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ) *
      (∫ x, catQuadForm (SigmaMat x) (f x) ∂μ) := by
    simp only [R, mul_pow, Real.sq_sqrt hA_nonneg, Real.sq_sqrt hf_pos.le]
  rw [hR_sq] at hsq; unfold catPCMSNR; rw [div_le_iff₀ hf_pos]; exact hsq

/-- `optCatPCMDirection SigmaMat h = Σ⁻¹ h` belongs to `CatPCMDirectionClass μ SigmaMat`
whenever `0 < ∫ hᵀ Σ⁻¹ h dμ < ∞` (`L1407`). -/
theorem optCatPCMDirection_mem_class {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_pos : 0 < ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ) :
    optCatPCMDirection SigmaMat h ∈ CatPCMDirectionClass μ SigmaMat := by
  have hae : (fun x ↦ catQuadForm (SigmaMat x) (optCatPCMDirection SigmaMat h x)) =ᵐ[μ]
      fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x) := by
    filter_upwards [hSigma_pd] with x hx; exact catQuadForm_inv_optCatPCMDirection hx
  exact ⟨measurable_toEuclideanLin_apply (TauCeti.measurable_matrix_inv.comp hSigma_meas) hh_meas,
    by rwa [integral_congr_ae hae], hh_int.congr hae.symm⟩

/-- `optCatPCMDirection SigmaMat h` achieves `catPCMSNR = ∫ hᵀ Σ⁻¹ h dμ` (`L1407`). -/
theorem catPCMSNR_optCatPCMDirection {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_pos : 0 < ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ) :
    catPCMSNR μ SigmaMat h (optCatPCMDirection SigmaMat h) =
      ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ := by
  have hae2 : (fun x ↦ catQuadForm (SigmaMat x) (optCatPCMDirection SigmaMat h x)) =ᵐ[μ]
      fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x) := by
    filter_upwards [hSigma_pd] with x hx; exact catQuadForm_inv_optCatPCMDirection hx
  unfold catPCMSNR
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ inner_self_optCatPCMDirection SigmaMat h x),
    integral_congr_ae hae2, sq, mul_div_cancel_right₀ _ hh_pos.ne']

/-- **Proposition 22, Equation (23) (`prop:catpcm`, `eq:catpcm:snr`, `cit_for_llms.tex` L1396)**:
$$\sup_{f \in \mathcal{F}} \frac{(\mathbb{E}\langle h, f\rangle)^2}{\mathbb{E}[f^\top \Sigma f]}
  = \mathbb{E}[h^\top \Sigma^{-1} h].$$ -/
theorem catPCMSNR_sSup_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_pos : 0 < ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ) :
    sSup (catPCMSNR μ SigmaMat h '' CatPCMDirectionClass μ SigmaMat) =
      ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ := by
  have hmem := optCatPCMDirection_mem_class hSigma_meas hh_meas hSigma_pd hh_pos hh_int
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨optCatPCMDirection SigmaMat h, hmem, rfl⟩⟩
    (by rintro _ ⟨f, hf, rfl⟩; exact catPCMSNR_le_integral hSigma_meas hh_meas hSigma_pd hh_int hf)
    (fun w hw ↦ ⟨_, ⟨optCatPCMDirection SigmaMat h, hmem, rfl⟩,
      by rwa [catPCMSNR_optCatPCMDirection hSigma_pd hh_pos]⟩)

/-- **Repaired attainment characterization for Proposition 22 (`prop:catpcm`, `L1398`)**:
an admissible direction `f ∈ CatPCMDirectionClass μ SigmaMat` attains
`catPCMSNR μ SigmaMat h f = ∫ hᵀ Σ⁻¹ h dμ` if and only if `f =ᵐ[μ] κ • Σ⁻¹ h` for some `κ ≠ 0`
(note that `f` and `-f` share the same SNR). -/
theorem catPCMSNR_eq_sup_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h f : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_pos : 0 < ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ)
    (hf : f ∈ CatPCMDirectionClass μ SigmaMat) :
    catPCMSNR μ SigmaMat h f = ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ ↔
      ∃ κ : ℝ, κ ≠ 0 ∧ f =ᵐ[μ] fun x ↦ κ • optCatPCMDirection SigmaMat h x := by
  set A : ℝ := ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ
  constructor
  · intro hatt
    rcases hf with ⟨hf_meas, hf_pos, hf_int⟩
    rcases whitened_quad_integrable hSigma_meas hh_meas hf_meas hSigma_pd hh_int hf_int with
      ⟨hu_meas, hw_meas, hu_norm_sq, hw_norm_sq, hu_sq_int, hw_sq_int, _, hinner_ae, _, hinner_int⟩
    let u : α → EuclideanSpace ℝ (Fin K) := fun x ↦
      Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (h x)
    let w : α → EuclideanSpace ℝ (Fin K) := fun x ↦
      Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x)) (f x)
    set B : ℝ := ∫ x, catQuadForm (SigmaMat x) (f x) ∂μ
    set C : ℝ := ∫ x, inner ℝ (u x) (w x) ∂μ
    have hC_sq : C ^ 2 = A * B := by
      unfold catPCMSNR at hatt; rwa [integral_congr_ae hinner_ae, div_eq_iff hf_pos.ne'] at hatt
    have hC_ne : C ≠ 0 := fun hC0 ↦ by
      rcases mul_eq_zero.mp (show A * B = 0 by rw [← hC_sq, hC0]; norm_num) with hA0 | hB0
      · exact hh_pos.ne' hA0
      · exact hf_pos.ne' hB0
    let κ : ℝ := C / A
    have h_diff_sq_int : Integrable (fun x ↦ ‖w x - κ • u x‖ ^ 2) μ := by
      refine Integrable.mono' ((hw_sq_int.const_mul 2).add (hu_sq_int.const_mul (2 * κ ^ 2)))
        ((hw_meas.sub (hu_meas.const_smul κ)).norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : -(κ * inner ℝ (w x) (u x)) ≤ |κ| * (‖w x‖ * ‖u x‖) :=
        (neg_le_abs _).trans <| (abs_mul _ _).le.trans <|
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      nlinarith [sq_nonneg (‖w x‖ - |κ| * ‖u x‖), sq_abs κ]
    have h_diff_int_zero : ∫ x, ‖w x - κ • u x‖ ^ 2 ∂μ = 0 := by
      have h1 : Integrable (fun x ↦ 2 * κ * inner ℝ (u x) (w x)) μ :=
        hinner_int.const_mul (2 * κ)
      have h2 : Integrable (fun x ↦ κ ^ 2 * ‖u x‖ ^ 2) μ := hu_sq_int.const_mul (κ ^ 2)
      have h12 : Integrable (fun x ↦ ‖w x‖ ^ 2 - 2 * κ * inner ℝ (u x) (w x)) μ :=
        hw_sq_int.sub h1
      rw [show (fun x ↦ ‖w x - κ • u x‖ ^ 2) =
            fun x ↦ (‖w x‖ ^ 2 - 2 * κ * inner ℝ (u x) (w x)) + κ ^ 2 * ‖u x‖ ^ 2 by
          ext x; simp only [norm_sub_sq_real, inner_smul_right, real_inner_comm (w x) (u x),
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring,
        integral_add h12 h2, integral_sub hw_sq_int h1, integral_const_mul, integral_const_mul,
        integral_congr_ae hu_norm_sq, integral_congr_ae hw_norm_sq]
      change B - 2 * κ * C + κ ^ 2 * A = 0; simp only [κ]; field_simp [hh_pos.ne']; linarith
    refine ⟨κ, div_ne_zero hC_ne hh_pos.ne', ?_⟩
    filter_upwards [hSigma_pd,
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h_diff_sq_int).mp h_diff_int_zero]
      with x hx hwx
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hwx
    have hmul1 : (CFC.sqrt (SigmaMat x))⁻¹ * CFC.sqrt (SigmaMat x) = 1 :=
      hx.invSqrt_def ▸ hx.invSqrt_mul_sqrt
    have hmul2 : (CFC.sqrt (SigmaMat x))⁻¹ * (CFC.sqrt (SigmaMat x))⁻¹ = (SigmaMat x)⁻¹ :=
      hx.invSqrt_def ▸ hx.invSqrt_mul_invSqrt
    have h_lhs : Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (w x) = f x := by
      simp only [w, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul1,
        Matrix.one_mulVec, WithLp.toLp_ofLp]
    have h_rhs : Matrix.toEuclideanLin (CFC.sqrt (SigmaMat x))⁻¹ (κ • u x) =
        κ • optCatPCMDirection SigmaMat h x := by
      rw [map_smul]; congr 1
      simp only [u, optCatPCMDirection, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul2]
    rw [← h_lhs, hwx, h_rhs]
  · rintro ⟨κ, hκ, hae⟩
    have hae_inner : (fun x ↦ inner ℝ (h x) (f x)) =ᵐ[μ]
        fun x ↦ κ * inner ℝ (h x) (optCatPCMDirection SigmaMat h x) := by
      filter_upwards [hae] with x hx; rw [hx, inner_smul_right]
    have hae_quad : (fun x ↦ catQuadForm (SigmaMat x) (f x)) =ᵐ[μ]
        fun x ↦ κ ^ 2 * catQuadForm (SigmaMat x) (optCatPCMDirection SigmaMat h x) := by
      filter_upwards [hae] with x hx; rw [hx, catQuadForm_smul_right]
    unfold catPCMSNR
    rw [integral_congr_ae hae_inner, integral_congr_ae hae_quad,
      integral_const_mul, integral_const_mul, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 hκ)]
    exact catPCMSNR_optCatPCMDirection hSigma_pd hh_pos

/-- Sign-restricted attainment equivalence for Proposition 22: with `0 ≤ ∫ ⟪h, f⟫ dμ`, the
supremum is attained if and only if `f =ᵐ[μ] κ • Σ⁻¹ h` for some `κ > 0`. -/
theorem catPCMSNR_eq_sup_and_nonneg_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ} {h f : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_pos : 0 < ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ)
    (hf : f ∈ CatPCMDirectionClass μ SigmaMat) :
    catPCMSNR μ SigmaMat h f = ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ ∧
      0 ≤ ∫ x, inner ℝ (h x) (f x) ∂μ ↔
        ∃ κ : ℝ, 0 < κ ∧ f =ᵐ[μ] fun x ↦ κ • optCatPCMDirection SigmaMat h x := by
  have hint_eq : ∀ {κ : ℝ}, (f =ᵐ[μ] fun x ↦ κ • optCatPCMDirection SigmaMat h x) →
      ∫ x, inner ℝ (h x) (f x) ∂μ = κ * ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ := fun hae ↦ by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx, inner_smul_right, inner_self_optCatPCMDirection]
  constructor
  · rintro ⟨hatt, hnonneg⟩
    rcases (catPCMSNR_eq_sup_iff hSigma_meas hh_meas hSigma_pd hh_pos hh_int hf).mp hatt with
      ⟨κ, hκ_ne, hae⟩
    rw [hint_eq hae] at hnonneg
    exact ⟨κ, lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnonneg hh_pos) (Ne.symm hκ_ne), hae⟩
  · rintro ⟨κ, hκ_pos, hae⟩
    exact ⟨(catPCMSNR_eq_sup_iff hSigma_meas hh_meas hSigma_pd hh_pos hh_int hf).mpr
      ⟨κ, hκ_pos.ne', hae⟩, by rw [hint_eq hae]; exact mul_nonneg hκ_pos.le hh_pos.le⟩

/-- For **every** instance `(μ, SigmaMat, h)` satisfying the hypotheses of Proposition 22, the
negated direction `-optCatPCMDirection SigmaMat h = -Σ⁻¹ h` belongs to `CatPCMDirectionClass`,
attains the supremum `∫ hᵀ Σ⁻¹ h dμ`, and satisfies `¬ ∃ κ > 0, -Σ⁻¹ h =ᵐ[μ] κ • Σ⁻¹ h`. -/
theorem neg_optCatPCMDirection_attains_and_not_pos_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K : ℕ} {SigmaMat : α → Matrix (Fin K) (Fin K) ℝ}
    {h : α → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ x ∂μ, (SigmaMat x).PosDef)
    (hh_pos : 0 < ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ)
    (hh_int : Integrable (fun x ↦ catQuadForm (SigmaMat x)⁻¹ (h x)) μ) :
    let f := fun x ↦ (-1 : ℝ) • optCatPCMDirection SigmaMat h x
    f ∈ CatPCMDirectionClass μ SigmaMat ∧
      catPCMSNR μ SigmaMat h f = ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧ f =ᵐ[μ] fun x ↦ κ • optCatPCMDirection SigmaMat h x := by
  intro f
  rcases optCatPCMDirection_mem_class hSigma_meas hh_meas hSigma_pd hh_pos hh_int with ⟨hm, hp, hi⟩
  have heq : (fun x ↦ catQuadForm (SigmaMat x) (f x)) =
      fun x ↦ catQuadForm (SigmaMat x) (optCatPCMDirection SigmaMat h x) := by
    ext x; simp [f, Matrix.mulVec_neg, dotProduct_neg]
  have hf_mem : f ∈ CatPCMDirectionClass μ SigmaMat :=
    ⟨hm.const_smul (-1 : ℝ), heq ▸ hp, heq ▸ hi⟩
  refine ⟨hf_mem, (catPCMSNR_eq_sup_iff hSigma_meas hh_meas hSigma_pd hh_pos hh_int hf_mem).mpr
    ⟨-1, by norm_num, Eventually.of_forall fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨κ, hκ_pos, hae⟩
  have hint_eq : ∫ x, inner ℝ (h x) (f x) ∂μ =
      κ * ∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx, inner_smul_right, inner_self_optCatPCMDirection]
  have hint_neg : ∫ x, inner ℝ (h x) (f x) ∂μ =
      -∫ x, catQuadForm (SigmaMat x)⁻¹ (h x) ∂μ := by
    rw [show (fun x ↦ inner ℝ (h x) (f x)) = fun x ↦ -catQuadForm (SigmaMat x)⁻¹ (h x) by
      ext x; simp [f, inner_self_optCatPCMDirection], integral_neg]
  nlinarith [mul_pos hκ_pos hh_pos]

/-- **Non-degenerate counterexample to literal `κ > 0`-only necessity (`cit_for_llms.tex` L1398)**:
on `Bool` with uniform probability law `P`, `K = 1`, non-constant `g(false) = 1/3`,
`g(true) = 2/3` (`SigmaMat = catCovMatrix g = 2/9 > 0`), and non-constant `h(false) = 1`,
`h(true) = 2`, the negated optimal direction `f = -Σ⁻¹ h` attains the supremum while violating
`∃ κ > 0, f =ᵐ[P] κ • Σ⁻¹ h`. -/
theorem exists_neg_optimal_catPCMDirection :
    ∃ (P : Measure Bool) (g h f : Bool → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ g false ≠ g true ∧ h false ≠ h true ∧
      (∀ b, (catCovMatrix (g b)).PosDef) ∧
      0 < ∫ b, catQuadForm (catCovMatrix (g b))⁻¹ (h b) ∂P ∧
      f ∈ CatPCMDirectionClass P (fun b ↦ catCovMatrix (g b)) ∧
      catPCMSNR P (fun b ↦ catCovMatrix (g b)) h f =
        ∫ b, catQuadForm (catCovMatrix (g b))⁻¹ (h b) ∂P ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧
        f =ᵐ[P] fun b ↦ κ • optCatPCMDirection (fun b' ↦ catCovMatrix (g b')) h b := by
  let P : Measure Bool := (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.coe_add]; norm_num⟩
  let g : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ WithLp.toLp 2 fun _ ↦ cond b (2 / 3) (1 / 3)
  let h : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ WithLp.toLp 2 fun _ ↦ cond b 2 1
  let S : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun b ↦ catCovMatrix (g b)
  have hS_pd : ∀ b, (S b).PosDef := fun b ↦
    posDef_catCovMatrix (fun _ ↦ by cases b <;> norm_num [g]) (by cases b <;> norm_num [g])
  have hS_inv : ∀ b, (S b)⁻¹ = (9 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun b ↦ by
    rw [show S b = (2 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; fin_cases i; fin_cases j; cases b <;> simp [S, catCovMatrix_apply, g] <;> norm_num]
    apply Matrix.inv_eq_left_inv; ext i j; fin_cases i; fin_cases j; norm_num
  have hquad_pos : 0 < ∫ b, catQuadForm (S b)⁻¹ (h b) ∂P := by
    simp only [P]; rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac,
      hS_inv true, hS_inv false]
    simp [catQuadForm_eq_dotProduct, dotProduct, Matrix.mulVec, h, NNReal.smul_def]; norm_num
  rcases neg_optCatPCMDirection_attains_and_not_pos_smul (measurable_of_countable S)
    (measurable_of_countable h) (Eventually.of_forall hS_pd) hquad_pos Integrable.of_finite with
    ⟨hf_mem, hatt, hnot_pos⟩
  exact ⟨P, g, h, _, hP, fun heq ↦ by have := congrArg (fun v ↦ v 0) heq; norm_num [g] at this,
    fun heq ↦ by have := congrArg (fun v ↦ v 0) heq; norm_num [h] at this,
    hS_pd, hquad_pos, hf_mem, hatt, hnot_pos⟩

/-- **Proposition 22 stated directly on random variables `(X, Z) : Ω → 𝒳 × 𝒵`** (`cit_for_llms.tex`
L1393–1396), obtained by pushing forward along `(X, Z)`. -/
theorem catPCMSNR_eval_sSup {Ω 𝒳 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {P : Measure Ω} {K : ℕ}
    {X : Ω → 𝒳} {Z : Ω → 𝒵} (hX : Measurable X) (hZ : Measurable Z)
    {SigmaMat : 𝒳 × 𝒵 → Matrix (Fin K) (Fin K) ℝ} {h : 𝒳 × 𝒵 → EuclideanSpace ℝ (Fin K)}
    (hSigma_meas : Measurable SigmaMat) (hh_meas : Measurable h)
    (hSigma_pd : ∀ᵐ ω ∂P, (SigmaMat (X ω, Z ω)).PosDef)
    (hh_pos : 0 < ∫ ω, catQuadForm (SigmaMat (X ω, Z ω))⁻¹ (h (X ω, Z ω)) ∂P)
    (hh_int : Integrable (fun ω ↦ catQuadForm (SigmaMat (X ω, Z ω))⁻¹ (h (X ω, Z ω))) P) :
    sSup {r : ℝ | ∃ f : 𝒳 × 𝒵 → EuclideanSpace ℝ (Fin K),
      Measurable f ∧ 0 < ∫ ω, catQuadForm (SigmaMat (X ω, Z ω)) (f (X ω, Z ω)) ∂P ∧
      Integrable (fun ω ↦ catQuadForm (SigmaMat (X ω, Z ω)) (f (X ω, Z ω))) P ∧
      r = (∫ ω, inner ℝ (h (X ω, Z ω)) (f (X ω, Z ω)) ∂P) ^ 2 /
        (∫ ω, catQuadForm (SigmaMat (X ω, Z ω)) (f (X ω, Z ω)) ∂P)} =
      ∫ ω, catQuadForm (SigmaMat (X ω, Z ω))⁻¹ (h (X ω, Z ω)) ∂P := by
  let μ : Measure (𝒳 × 𝒵) := P.map (fun ω ↦ (X ω, Z ω))
  have hXZ : Measurable fun ω ↦ (X ω, Z ω) := hX.prodMk hZ
  have hSigma_pd_μ : ∀ᵐ p ∂μ, (SigmaMat p).PosDef :=
    (ae_map_iff hXZ.aemeasurable (hSigma_meas TauCeti.measurableSet_setOfPred_posDef)).mpr hSigma_pd
  have h_quad_meas : Measurable fun p : 𝒳 × 𝒵 ↦ catQuadForm (SigmaMat p)⁻¹ (h p) := by
    have hinv_meas : Measurable fun p : 𝒳 × 𝒵 ↦ (SigmaMat p)⁻¹ :=
      TauCeti.measurable_matrix_inv.comp hSigma_meas
    simpa only [catQuadForm_apply] using Continuous.measurable2 continuous_inner hh_meas
      (measurable_toEuclideanLin_apply hinv_meas hh_meas)
  have hh_int_μ :=
    (integrable_map_measure h_quad_meas.aestronglyMeasurable hXZ.aemeasurable).mpr hh_int
  have hh_pos_μ : 0 < ∫ p, catQuadForm (SigmaMat p)⁻¹ (h p) ∂μ := by
    rwa [integral_map hXZ.aemeasurable h_quad_meas.aestronglyMeasurable]
  have hqf_m : ∀ {f : 𝒳 × 𝒵 → EuclideanSpace ℝ (Fin K)}, Measurable f →
      Measurable fun p ↦ catQuadForm (SigmaMat p) (f p) := fun hf_m ↦ by
    simpa only [catQuadForm_apply] using Continuous.measurable2 continuous_inner hf_m
      (measurable_toEuclideanLin_apply hSigma_meas hf_m)
  have hhf_m : ∀ {f : 𝒳 × 𝒵 → EuclideanSpace ℝ (Fin K)}, Measurable f →
      Measurable fun p ↦ inner ℝ (h p) (f p) := fun hf_m ↦
    Continuous.measurable2 continuous_inner hh_meas hf_m
  have hset_eq : {r : ℝ | ∃ f : 𝒳 × 𝒵 → EuclideanSpace ℝ (Fin K),
      Measurable f ∧ 0 < ∫ ω, catQuadForm (SigmaMat (X ω, Z ω)) (f (X ω, Z ω)) ∂P ∧
      Integrable (fun ω ↦ catQuadForm (SigmaMat (X ω, Z ω)) (f (X ω, Z ω))) P ∧
      r = (∫ ω, inner ℝ (h (X ω, Z ω)) (f (X ω, Z ω)) ∂P) ^ 2 /
        (∫ ω, catQuadForm (SigmaMat (X ω, Z ω)) (f (X ω, Z ω)) ∂P)} =
      catPCMSNR μ SigmaMat h '' CatPCMDirectionClass μ SigmaMat := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, CatPCMDirectionClass, catPCMSNR]
    constructor
    · rintro ⟨f, hf_m, hf_pos, hf_int, rfl⟩
      have hqm := (hqf_m hf_m).aestronglyMeasurable (μ := μ)
      exact ⟨f, ⟨hf_m, by rwa [integral_map hXZ.aemeasurable hqm],
        (integrable_map_measure hqm hXZ.aemeasurable).mpr hf_int⟩,
        by rw [integral_map hXZ.aemeasurable (hhf_m hf_m).aestronglyMeasurable,
          integral_map hXZ.aemeasurable hqm]⟩
    · rintro ⟨f, ⟨hf_m, hf_pos, hf_int⟩, rfl⟩
      have hqm := (hqf_m hf_m).aestronglyMeasurable (μ := μ)
      exact ⟨f, hf_m, by rwa [integral_map hXZ.aemeasurable hqm] at hf_pos,
        (integrable_map_measure hqm hXZ.aemeasurable).mp hf_int,
        by rw [integral_map hXZ.aemeasurable (hhf_m hf_m).aestronglyMeasurable,
          integral_map hXZ.aemeasurable hqm]⟩
  rw [hset_eq, catPCMSNR_sSup_eq hSigma_meas hh_meas hSigma_pd_μ hh_pos_μ hh_int_μ,
    integral_map hXZ.aemeasurable h_quad_meas.aestronglyMeasurable]

/-- **Scalar specialization at $K = 1$ (`cit_for_llms.tex` L1389–1390)**:
$\Sigma(g)_{0,0} = g_0(1 - g_0)$ and $(\Sigma(g)^{-1} h)_0 = h_0 / (g_0 (1 - g_0))$. -/
lemma catCovMatrix_one_apply (g : EuclideanSpace ℝ (Fin 1)) :
    catCovMatrix g 0 0 = g 0 * (1 - g 0) := by
  simp only [catCovMatrix_apply, ↓reduceIte]; ring

lemma optCatPCMDirection_one_apply {α : Type*}
    (g h : α → EuclideanSpace ℝ (Fin 1)) (x : α)
    (hg0 : g x 0 ≠ 0) (hg1 : 1 - g x 0 ≠ 0) :
    optCatPCMDirection (fun y ↦ catCovMatrix (g y)) h x 0 =
      h x 0 / (g x 0 * (1 - g x 0)) := by
  have hinv : (catCovMatrix (g x))⁻¹ =
      (g x 0 * (1 - g x 0))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_left_inv; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Fin.zero_eta]
    rw [catCovMatrix_one_apply]; field_simp [hg0, hg1]
  simp only [optCatPCMDirection, hinv, Matrix.toLpLin_apply, div_eq_inv_mul]
  simp [Matrix.mulVec, dotProduct, mul_comm]

end OptimalDirection

/-! ### 5. Finite-Sample Orthogonality & Null Bias Bound (`app:catpcm:rates`, L1420–1427) -/

section EvaluationHalfOrthogonality

/-- If `Wᵀ * R = 0` for `W : Matrix (Fin n₂) ιW ℝ` and `R : Matrix (Fin n₂) (Fin K) ℝ`, then
for any coefficient matrix `B : Matrix ιW (Fin K) ℝ`,
$\sum_{i=1}^{n_2} \langle R_{i,\cdot}, (W B)_{i,\cdot} \rangle = 0$. -/
lemma sum_inner_orth_design {n₂ K : ℕ} {ιW : Type*} [Fintype ιW]
    (W : Matrix (Fin n₂) ιW ℝ) (R : Matrix (Fin n₂) (Fin K) ℝ)
    (horth : Wᵀ * R = 0) (B : Matrix ιW (Fin K) ℝ) :
    ∑ i : Fin n₂,
      inner ℝ (WithLp.toLp 2 (R i) : EuclideanSpace ℝ (Fin K))
        (WithLp.toLp 2 ((W * B) i)) = 0 := by
  have hcoord : ∀ j : ιW, ∀ k : Fin K, ∑ i : Fin n₂, W i j * R i k = 0 := fun j k ↦ by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun horth j) k
  calc ∑ i : Fin n₂,
        inner ℝ (WithLp.toLp 2 (R i) : EuclideanSpace ℝ (Fin K))
          (WithLp.toLp 2 ((W * B) i))
      = ∑ i : Fin n₂, ∑ k : Fin K, R i k * ∑ j : ιW, W i j * B j k :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
            Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ k : Fin K, ∑ j : ιW, (∑ i : Fin n₂, W i j * R i k) * B j k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hcoord j k, zero_mul]

/-- **Exact finite-sample orthogonality (Eq. (25), `eq:catpcm:orth`, `cit_for_llms.tex` L1423)**:
when `Wᵀ * R_Y = 0` and $\hat{m}_f(Z_i) = (W \hat{B})_{i,\cdot}$, $\hat{m}_f$ drops out. -/
theorem sum_inner_residuals_eq_of_orth {n₂ K : ℕ} {ιW : Type*} [Fintype ιW]
    (W : Matrix (Fin n₂) ιW ℝ) (rY fHat : Fin n₂ → EuclideanSpace ℝ (Fin K))
    (horth : Wᵀ * (Matrix.of fun i k ↦ rY i k) = 0) (BHat : Matrix ιW (Fin K) ℝ) :
    let mfHat : Fin n₂ → EuclideanSpace ℝ (Fin K) := fun i ↦ WithLp.toLp 2 ((W * BHat) i)
    let rf : Fin n₂ → EuclideanSpace ℝ (Fin K) := fun i ↦ fHat i - mfHat i
    ∑ i : Fin n₂, inner ℝ (rY i) (rf i) = ∑ i : Fin n₂, inner ℝ (rY i) (fHat i) := by
  dsimp only
  have h_orth_sum := sum_inner_orth_design W (Matrix.of fun i k ↦ rY i k) horth BHat
  simp only [show ∀ i : Fin n₂,
    (WithLp.toLp 2 ((Matrix.of fun i' k ↦ rY i' k) i) : EuclideanSpace ℝ (Fin K)) = rY i from
      fun _ ↦ by ext; rfl] at h_orth_sum
  simp only [inner_sub_right, Finset.sum_sub_distrib, h_orth_sum, sub_zero]

/-- **Numerator decomposition under the null (`cit_for_llms.tex` L1425)**. -/
theorem sum_inner_residuals_decomp {n₂ K : ℕ}
    (ε M rf : Fin n₂ → EuclideanSpace ℝ (Fin K)) :
    ∑ i : Fin n₂, inner ℝ (ε i - M i) (rf i) =
      (∑ i : Fin n₂, inner ℝ (ε i) (rf i)) - ∑ i : Fin n₂, inner ℝ (M i) (rf i) := by
  simp only [inner_sub_left, Finset.sum_sub_distrib]

/-- **Empirical Cauchy–Schwarz bound on the cross-nuisance bias (`cit_for_llms.tex` L1427)**. -/
theorem abs_bias_term_le_sqrt_mul_errors {n₂ K : ℕ}
    (M Δf : Fin n₂ → EuclideanSpace ℝ (Fin K)) {σ : ℝ} (hσ : 0 < σ) :
    ((Real.sqrt n₂ * σ)⁻¹) * |∑ i : Fin n₂, inner ℝ (M i) (Δf i)| ≤
      Real.sqrt n₂ * Real.sqrt ((n₂ : ℝ)⁻¹ * ∑ i : Fin n₂, ‖M i‖ ^ 2) *
        Real.sqrt (((n₂ : ℝ) * σ ^ 2)⁻¹ * ∑ i : Fin n₂, ‖Δf i‖ ^ 2) := by
  by_cases hn : n₂ = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcs : |∑ i : Fin n₂, inner ℝ (M i) (Δf i)| ≤
        Real.sqrt (∑ i : Fin n₂, ‖M i‖ ^ 2) * Real.sqrt (∑ i : Fin n₂, ‖Δf i‖ ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (M i) (Δf i)).trans <|
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖M i‖) (fun i ↦ ‖Δf i‖)
    rw [show Real.sqrt n₂ * Real.sqrt ((n₂ : ℝ)⁻¹ * ∑ i : Fin n₂, ‖M i‖ ^ 2) *
          Real.sqrt (((n₂ : ℝ) * σ ^ 2)⁻¹ * ∑ i : Fin n₂, ‖Δf i‖ ^ 2) =
        (Real.sqrt n₂ * σ)⁻¹ *
          (Real.sqrt (∑ i : Fin n₂, ‖M i‖ ^ 2) * Real.sqrt (∑ i : Fin n₂, ‖Δf i‖ ^ 2)) by
      rw [Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_mul (by positivity),
        Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_mul hn_pos.le, Real.sqrt_sq hσ.le]
      field_simp [hn_pos.ne', hσ.ne']]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)

private lemma integrable_norm_mul_of_sq_int {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {K : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin K)}
    (hu_sm : AEStronglyMeasurable[mΩ] u P) (hv_sm : AEStronglyMeasurable[mΩ] v P)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P) (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖u ω‖ * ‖v ω‖) P := by
  refine Integrable.mono' ((hu_sq.add hv_sq).const_mul (1 / 2)) (hu_sm.norm.mul hv_sm.norm)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma integrable_abs_sum_inner_of_sq_int {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {n₂ K : ℕ} (M Δf : Fin n₂ → Ω → EuclideanSpace ℝ (Fin K))
    (hM_sm : ∀ i, AEStronglyMeasurable[mΩ] (M i) P)
    (hΔf_sm : ∀ i, AEStronglyMeasurable[mΩ] (Δf i) P)
    (hM_sq : ∀ i, Integrable (fun ω ↦ ‖M i ω‖ ^ 2) P)
    (hΔf_sq : ∀ i, Integrable (fun ω ↦ ‖Δf i ω‖ ^ 2) P) :
    Integrable (fun ω ↦ |∑ i : Fin n₂, inner ℝ (M i ω) (Δf i ω)|) P := by
  have hprod : ∀ i : Fin n₂, Integrable (fun ω ↦ ‖M i ω‖ * ‖Δf i ω‖) P := fun i ↦
    integrable_norm_mul_of_sq_int (hM_sm i) (hΔf_sm i) (hM_sq i) (hΔf_sq i)
  have hsum_asm : AEStronglyMeasurable[mΩ]
      (fun ω ↦ ∑ i : Fin n₂, inner ℝ (M i ω) (Δf i ω)) P :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hM_sm i).inner (hΔf_sm i)
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ ↦ hprod i)
    (continuous_abs.comp_aestronglyMeasurable hsum_asm) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (M i ω) (Δf i ω)

/-- **Conditional $L^1(P)$ Cauchy–Schwarz bound (`cit_for_llms.tex` L1427)**:
the normalized conditional $L^1$ norm of the cross-nuisance bias
`(√n₂ * σ)⁻¹ * P[|∑ i, ⟨M i, Δf i⟩| | mD₁]` is bounded by `√n₂ * (E₁ * E₂)^{1/2}`
almost surely. -/
theorem condExp_abs_scaled_bias_le_sqrt_mul_errors {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {n₂ K : ℕ} {mD₁ : MeasurableSpace Ω}
    (hmD₁ : mD₁ ≤ mΩ)
    (M Δf : Fin n₂ → Ω → EuclideanSpace ℝ (Fin K))
    {σ E₁ E₂ : Ω → ℝ}
    (hσ_pos : ∀ᵐ ω ∂P, 0 < σ ω) (hE₁_nonneg : ∀ᵐ ω ∂P, 0 ≤ E₁ ω)
    (hM_sm : ∀ i, AEStronglyMeasurable[mΩ] (M i) P)
    (hΔf_sm : ∀ i, AEStronglyMeasurable[mΩ] (Δf i) P)
    (hM_sq_int : ∀ i, Integrable (fun ω ↦ ‖M i ω‖ ^ 2) P)
    (hΔf_sq_int : ∀ i, Integrable (fun ω ↦ ‖Δf i ω‖ ^ 2) P)
    (hM_bound : ∀ i, P[fun ω ↦ ‖M i ω‖ ^ 2 | mD₁] ≤ᵐ[P] E₁)
    (hΔf_bound : ∀ i, (fun ω ↦ (σ ω)⁻¹ ^ 2 * P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω) ≤ᵐ[P] E₂) :
    ∀ᵐ ω ∂P,
      (Real.sqrt n₂ * σ ω)⁻¹ *
        P[fun ω' ↦ |∑ i : Fin n₂, inner ℝ (M i ω') (Δf i ω')| | mD₁] ω ≤
          Real.sqrt n₂ * Real.sqrt (E₁ ω * E₂ ω) := by
  by_cases hn : n₂ = 0
  · subst hn; exact Eventually.of_forall fun ω ↦ by simp
  · by_cases hsig : SigmaFinite (P.trim hmD₁)
    · have hn_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnorm_prod_int : ∀ i : Fin n₂, Integrable (fun ω ↦ ‖M i ω‖ * ‖Δf i ω‖) P := fun i ↦
        integrable_norm_mul_of_sq_int (hM_sm i) (hΔf_sm i) (hM_sq_int i) (hΔf_sq_int i)
      have habs_sum_int : Integrable (fun ω ↦ |∑ i : Fin n₂, inner ℝ (M i ω) (Δf i ω)|) P :=
        integrable_abs_sum_inner_of_sq_int M Δf hM_sm hΔf_sm hM_sq_int hΔf_sq_int
      have h_cs_i : ∀ i : Fin n₂, ∀ᵐ ω ∂P,
          P[fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω ≤
            Real.sqrt (P[fun ω' ↦ ‖M i ω'‖ ^ 2 | mD₁] ω) *
              Real.sqrt (P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω) := fun i ↦ by
        have h_rat : ∀ q : ℚ, ∀ᵐ ω ∂P,
            0 ≤ (q : ℝ) ^ 2 * P[fun ω' ↦ ‖M i ω'‖ ^ 2 | mD₁] ω -
              2 * (q : ℝ) * P[fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω +
              P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω := fun q ↦ by
          let r : ℝ := (q : ℝ)
          have h_nonneg : 0 ≤ᵐ[P] P[fun ω' ↦ (r ^ 2 * ‖M i ω'‖ ^ 2 -
              2 * r * (‖M i ω'‖ * ‖Δf i ω'‖)) + ‖Δf i ω'‖ ^ 2 | mD₁] :=
            condExp_nonneg (Eventually.of_forall fun ω' ↦ by
              dsimp only [Pi.zero_apply]
              nlinarith [sq_nonneg (r * ‖M i ω'‖ - ‖Δf i ω'‖)])
          have hsmul1 : (fun ω' ↦ r ^ 2 * ‖M i ω'‖ ^ 2) =
              (r ^ 2) • fun ω' ↦ ‖M i ω'‖ ^ 2 := rfl
          have hsmul2 : (fun ω' ↦ 2 * r * (‖M i ω'‖ * ‖Δf i ω'‖)) =
              (2 * r) • fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ := rfl
          filter_upwards [h_nonneg,
            condExp_add (((hM_sq_int i).const_mul (r ^ 2)).sub
              ((hnorm_prod_int i).const_mul (2 * r))) (hΔf_sq_int i) mD₁,
            condExp_sub ((hM_sq_int i).const_mul (r ^ 2))
              ((hnorm_prod_int i).const_mul (2 * r)) mD₁,
            condExp_smul (r ^ 2) (fun ω' ↦ ‖M i ω'‖ ^ 2) mD₁,
            condExp_smul (2 * r) (fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖) mD₁] with ω h1 h3 h4 h5 h6
          have h1' : 0 ≤ P[fun ω' ↦ (r ^ 2 * ‖M i ω'‖ ^ 2 -
              2 * r * (‖M i ω'‖ * ‖Δf i ω'‖)) + ‖Δf i ω'‖ ^ 2 | mD₁] ω := h1
          have h3' : P[fun ω' ↦ (r ^ 2 * ‖M i ω'‖ ^ 2 -
              2 * r * (‖M i ω'‖ * ‖Δf i ω'‖)) + ‖Δf i ω'‖ ^ 2 | mD₁] ω =
              P[fun ω' ↦ r ^ 2 * ‖M i ω'‖ ^ 2 - 2 * r * (‖M i ω'‖ * ‖Δf i ω'‖) | mD₁] ω +
              P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω := h3
          have h4' : P[fun ω' ↦ r ^ 2 * ‖M i ω'‖ ^ 2 -
              2 * r * (‖M i ω'‖ * ‖Δf i ω'‖) | mD₁] ω =
              P[fun ω' ↦ r ^ 2 * ‖M i ω'‖ ^ 2 | mD₁] ω -
              P[fun ω' ↦ 2 * r * (‖M i ω'‖ * ‖Δf i ω'‖) | mD₁] ω := h4
          rw [h3', h4', hsmul1, hsmul2, h5, h6] at h1'; simpa [smul_eq_mul] using h1'
        filter_upwards [ae_all_iff.mpr h_rat,
          condExp_nonneg (m := mD₁) (Eventually.of_forall fun (_ : Ω) ↦ sq_nonneg ‖M i _‖),
          condExp_nonneg (m := mD₁) (Eventually.of_forall fun (_ : Ω) ↦ sq_nonneg ‖Δf i _‖),
          condExp_nonneg (m := mD₁) (Eventually.of_forall fun (ω : Ω) ↦
            mul_nonneg (norm_nonneg (M i ω)) (norm_nonneg (Δf i ω)))]
          with ω hq_all hA hB hC
        set A : ℝ := P[fun ω' ↦ ‖M i ω'‖ ^ 2 | mD₁] ω
        set B : ℝ := P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω
        set C : ℝ := P[fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω
        have h_real : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B := fun r ↦ by
          have hsub := (isClosed_le continuous_const (by fun_prop : Continuous fun x : ℝ ↦
            x ^ 2 * A - 2 * x * C + B)).closure_subset_iff.mpr (Set.range_subset_iff.mpr hq_all)
          rw [Rat.denseRange_cast.closure_eq] at hsub; exact hsub (Set.mem_univ r)
        have hC_sq : C ^ 2 ≤ A * B := by
          by_cases hA0 : A = 0
          · have hC0 : C = 0 := by
              by_contra hCne; have h1 := h_real ((B + 1) / (2 * C))
              rw [show ((B + 1) / (2 * C)) ^ 2 * A - 2 * ((B + 1) / (2 * C)) * C + B = -1 by
                rw [hA0]; field_simp [hCne]; ring] at h1; linarith
            simp [hA0, hC0]
          · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
            have h1 := h_real (C / A)
            rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A by
              field_simp [hA_pos.ne']; ring, div_nonneg_iff] at h1
            rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
          _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC_sq
          _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
      have hce_mono : P[fun ω' ↦ |∑ i : Fin n₂, inner ℝ (M i ω') (Δf i ω')| | mD₁] ≤ᵐ[P]
          P[fun ω' ↦ ∑ i : Fin n₂, ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] :=
        condExp_mono habs_sum_int (integrable_finsetSum Finset.univ fun i _ ↦ hnorm_prod_int i)
          (Eventually.of_forall fun ω' ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (M i ω') (Δf i ω'))
      filter_upwards [hσ_pos, hE₁_nonneg, hce_mono,
        condExp_finsetSum (μ := P) (s := Finset.univ)
          (f := fun i ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖) (fun i _ ↦ hnorm_prod_int i) mD₁,
        ae_all_iff.mpr h_cs_i, ae_all_iff.mpr hM_bound, ae_all_iff.mpr hΔf_bound]
        with ω hσω hE₁ω hmono hsum hcs hMb hΔfb
      have h_term_le : ∀ i : Fin n₂,
          P[fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω ≤ σ ω * Real.sqrt (E₁ ω * E₂ ω) :=
        fun i ↦ by
          have h2_sq : P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω ≤ σ ω ^ 2 * E₂ ω := by
            have h := hΔfb i; rwa [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hσω)] at h
          have h2 : Real.sqrt (P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω) ≤ σ ω * Real.sqrt (E₂ ω) :=
            (Real.sqrt_le_sqrt h2_sq).trans <| by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσω.le]
          calc P[fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω
              ≤ Real.sqrt (P[fun ω' ↦ ‖M i ω'‖ ^ 2 | mD₁] ω) *
                  Real.sqrt (P[fun ω' ↦ ‖Δf i ω'‖ ^ 2 | mD₁] ω) := hcs i
            _ ≤ Real.sqrt (E₁ ω) * (σ ω * Real.sqrt (E₂ ω)) :=
              mul_le_mul (Real.sqrt_le_sqrt (hMb i)) h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = σ ω * Real.sqrt (E₁ ω * E₂ ω) := by rw [Real.sqrt_mul hE₁ω]; ring
      have h_ce_sum_le : P[fun ω' ↦ |∑ i : Fin n₂, inner ℝ (M i ω') (Δf i ω')| | mD₁] ω ≤
          (n₂ : ℝ) * (σ ω * Real.sqrt (E₁ ω * E₂ ω)) := by
        have h1 : P[fun ω' ↦ |∑ i : Fin n₂, inner ℝ (M i ω') (Δf i ω')| | mD₁] ω ≤
            ∑ i : Fin n₂, P[fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω := by
          have hmono' : P[fun ω' ↦ |∑ i : Fin n₂, inner ℝ (M i ω') (Δf i ω')| | mD₁] ω ≤
              P[fun ω' ↦ ∑ i : Fin n₂, ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω := hmono
          have hsum' : P[∑ i : Fin n₂, fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁] ω =
              (∑ i : Fin n₂, P[fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ | mD₁]) ω := hsum
          rw [show (fun ω' ↦ ∑ i : Fin n₂, ‖M i ω'‖ * ‖Δf i ω'‖) =
              ∑ i : Fin n₂, fun ω' ↦ ‖M i ω'‖ * ‖Δf i ω'‖ by ext; simp] at hmono'
          rw [hsum', Finset.sum_apply] at hmono'; exact hmono'
        exact h1.trans ((Finset.sum_le_sum fun i _ ↦ h_term_le i).trans (by simp))
      calc (Real.sqrt n₂ * σ ω)⁻¹ *
              P[fun ω' ↦ |∑ i : Fin n₂, inner ℝ (M i ω') (Δf i ω')| | mD₁] ω
          ≤ (Real.sqrt n₂ * σ ω)⁻¹ * ((n₂ : ℝ) * (σ ω * Real.sqrt (E₁ ω * E₂ ω))) :=
            mul_le_mul_of_nonneg_left h_ce_sum_le
              (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) hσω.le))
        _ = Real.sqrt n₂ * Real.sqrt (E₁ ω * E₂ ω) := by
            field_simp [hn_pos.ne', hσω.ne']; rw [Real.sq_sqrt hn_pos.le]
    · have h0 := condExp_of_not_sigmaFinite (μ := P)
        (f := fun ω' ↦ |∑ i : Fin n₂, inner ℝ (M i ω') (Δf i ω')|) hmD₁ hsig
      exact Eventually.of_forall fun ω ↦ by
        rw [h0, Pi.zero_apply, mul_zero]; positivity

/-- **Negligibility of $\sqrt{n_2}(E_1 E_2)^{1/2}$ under Assumption 21(a) (`L1427`)**:
whenever $n_2(m) E_1(m) E_2(m) \to 0$ in probability and $E_1(m), E_2(m) \ge 0$ almost surely,
we have $\sqrt{n_2(m)}\,(E_1(m) E_2(m))^{1/2} \to 0$ in probability. -/
theorem tendstoInMeasure_scaled_bias_of_oP {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {n₂ : ℕ → ℕ} {E₁ E₂ : ℕ → Ω → ℝ}
    (hE₁ : ∀ m, ∀ᵐ ω ∂P, 0 ≤ E₁ m ω) (hE₂ : ∀ m, ∀ᵐ ω ∂P, 0 ≤ E₂ m ω)
    (hoP : TendstoInMeasure P (fun m ω ↦ (n₂ m : ℝ) * (E₁ m ω * E₂ m ω)) atTop 0) :
    TendstoInMeasure P (fun m ω ↦ Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hoP ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hoP (ε ^ 2) (sq_pos_of_pos hε)) (fun _ ↦ bot_le) fun m ↦ measure_mono_ae ?_
  filter_upwards [hE₁ m, hE₂ m] with ω h1 h2 hω
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) := by positivity
  rw [abs_of_nonneg hsqrt_nonneg] at hω
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h1 h2))]
  calc ε ^ 2 ≤ (Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω)) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hε.le, abs_of_nonneg hsqrt_nonneg])
    _ = (n₂ m : ℝ) * (E₁ m ω * E₂ m ω) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (mul_nonneg h1 h2)]

/-- **Conditional Markov convergence to zero in probability (`cit_for_llms.tex` L1427)**:
if the normalized conditional $L^1$ bias `(√(n₂ m) * σ m)⁻¹ * P[|∑ i, ⟨M m i, Δf m i⟩| | mD₁ m]`
is bounded almost surely by `√(n₂ m) * (E₁ m * E₂ m)^{1/2}` with `σ m` `mD₁ m`-measurable and
`> 0` a.s., and `n₂ m * E₁ m * E₂ m → 0` in probability, then
`(√(n₂ m) * σ m)⁻¹ * |∑ i, ⟨M m i, Δf m i⟩| → 0` in probability. -/
theorem tendstoInMeasure_scaled_bias_of_condExp_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {n₂ : ℕ → ℕ} {K : ℕ} {mD₁ : ℕ → MeasurableSpace Ω}
    (hmD₁ : ∀ m, mD₁ m ≤ mΩ)
    (M Δf : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K))
    {σ E₁ E₂ : ℕ → Ω → ℝ}
    (σ_meas : ∀ m, Measurable[mD₁ m] (σ m))
    (σ_pos : ∀ m, ∀ᵐ ω ∂P, 0 < σ m ω)
    (hS_int : ∀ m, Integrable (fun ω ↦ |∑ i : Fin (n₂ m), inner ℝ (M m i ω) (Δf m i ω)|) P)
    (h_ce_le : ∀ m, ∀ᵐ ω ∂P,
      (Real.sqrt (n₂ m) * σ m ω)⁻¹ *
        P[fun ω' ↦ |∑ i : Fin (n₂ m), inner ℝ (M m i ω') (Δf m i ω')| | mD₁ m] ω ≤
          Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω))
    (hE₁ : ∀ m, ∀ᵐ ω ∂P, 0 ≤ E₁ m ω) (hE₂ : ∀ m, ∀ᵐ ω ∂P, 0 ≤ E₂ m ω)
    (hoP : TendstoInMeasure P (fun m ω ↦ (n₂ m : ℝ) * (E₁ m ω * E₂ m ω)) atTop 0) :
    TendstoInMeasure P
      (fun m ω ↦ (Real.sqrt (n₂ m) * σ m ω)⁻¹ *
        |∑ i : Fin (n₂ m), inner ℝ (M m i ω) (Δf m i ω)|) atTop 0 := by
  have hoP_sqrt := tendstoInMeasure_scaled_bias_of_oP hE₁ hE₂ hoP
  rw [tendstoInMeasure_iff_norm] at hoP_sqrt ⊢
  intro ε hε
  rw [← ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)]
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := (ε * η) / (2 * (P.real Set.univ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hoP_real : Tendsto (fun m ↦ P.real {ω |
      δ ≤ ‖Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) - (0 : Ω → ℝ) ω‖}) atTop (𝓝 0) := by
    simpa only [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)]
      using hoP_sqrt δ hδ_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hoP_real) (η / 2) (half_pos hη)
  refine ⟨N, fun m hm ↦ ?_⟩
  let S : Ω → ℝ := fun ω ↦ |∑ i : Fin (n₂ m), inner ℝ (M m i ω) (Δf m i ω)|
  let A : Set Ω := {ω | ε ≤ ‖(Real.sqrt (n₂ m) * σ m ω)⁻¹ * S ω - (0 : Ω → ℝ) ω‖}
  let B : Set Ω := {ω | δ ≤ ‖Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) - (0 : Ω → ℝ) ω‖}
  have hBm : P.real B < η / 2 := by
    have h := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  have hAm_le : P.real A ≤ δ * P.real Set.univ / ε + P.real B := by
    by_cases hn : n₂ m = 0
    · have hS0 : ∀ ω, S ω = 0 := fun ω ↦ by
        dsimp only [S]
        rw [Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega), abs_zero]
      have hA_empty : A = ∅ := by
        ext ω; simp only [A, hS0, mul_zero, Pi.zero_apply, sub_zero, norm_zero,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt hε
      rw [hA_empty, measureReal_empty]
      exact add_nonneg (div_nonneg (mul_nonneg hδ_pos.le measureReal_nonneg) hε.le)
        measureReal_nonneg
    · have hn_pos : (0 : ℝ) < Real.sqrt (n₂ m) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hσ_m : Measurable[mD₁ m] (σ m) := σ_meas m
      have hce_m : Measurable[mD₁ m] (P[S | mD₁ m]) :=
        (stronglyMeasurable_condExp (m := mD₁ m) (μ := P)).measurable
      let C : Set Ω := {ω | (Real.sqrt (n₂ m) * σ m ω)⁻¹ * P[S | mD₁ m] ω ≤ δ}
      have hC_meas : MeasurableSet[mD₁ m] C :=
        ((measurable_const.mul hσ_m).inv.mul hce_m) measurableSet_Iic
      let H : ℕ → Set Ω := fun k ↦ C ∩ {ω | 1 / ((k : ℝ) + 1) ≤ Real.sqrt (n₂ m) * σ m ω}
      have hH_meas : ∀ k, MeasurableSet[mD₁ m] (H k) := fun k ↦
        hC_meas.inter ((measurable_const.mul hσ_m) measurableSet_Ici)
      have hH_mono : Monotone fun k ↦ A ∩ H k := fun k₁ k₂ hk ω ⟨hAω, hCω, hlow⟩ ↦
        ⟨hAω, hCω, (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k₁ : ℝ) + 1)
          (by gcongr : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1)).trans hlow⟩
      have h_union_le : P (⋃ k : ℕ, A ∩ H k) ≤ ENNReal.ofReal (δ * P.real Set.univ / ε) := by
        rw [hH_mono.measure_iUnion]
        refine iSup_le fun k ↦ ?_
        let w : Ω → ℝ := (H k).indicator (fun ω ↦ (Real.sqrt (n₂ m) * σ m ω)⁻¹)
        have hw_sm : StronglyMeasurable[mD₁ m] w :=
          ((measurable_const.mul hσ_m).inv.indicator (hH_meas k)).stronglyMeasurable
        have hw_nonneg : ∀ ω, 0 ≤ w ω := fun ω ↦ by
          dsimp only [w]
          by_cases hω : ω ∈ H k
          · rw [Set.indicator_of_mem hω]
            have hlow : (0 : ℝ) < Real.sqrt (n₂ m) * σ m ω :=
              lt_of_lt_of_le (by positivity) hω.2
            exact inv_nonneg.mpr hlow.le
          · rw [Set.indicator_of_notMem hω]
        have hw_le : ∀ ω, w ω ≤ (k : ℝ) + 1 := fun ω ↦ by
          dsimp only [w]
          by_cases hω : ω ∈ H k
          · rw [Set.indicator_of_mem hω]
            have hlow : ((k : ℝ) + 1)⁻¹ ≤ Real.sqrt (n₂ m) * σ m ω := by
              simpa [one_div] using hω.2
            calc (Real.sqrt (n₂ m) * σ m ω)⁻¹ ≤ (((k : ℝ) + 1)⁻¹)⁻¹ :=
                  inv_anti₀ (by positivity) hlow
              _ = (k : ℝ) + 1 := inv_inv _
          · rw [Set.indicator_of_notMem hω]; positivity
        have hwS_int : Integrable (fun ω ↦ w ω * S ω) P := by
          refine Integrable.mono' ((hS_int m).norm.const_mul ((k : ℝ) + 1))
            ((hw_sm.mono (hmD₁ m)).aestronglyMeasurable.mul (hS_int m).aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg ω)]
          exact mul_le_mul_of_nonneg_right (hw_le ω) (abs_nonneg _)
        have hw_ce_int : Integrable (fun ω ↦ w ω * P[S | mD₁ m] ω) P := by
          refine Integrable.mono'
            ((integrable_condExp (m := mD₁ m) (μ := P) (f := S)).norm.const_mul ((k : ℝ) + 1))
            ((hw_sm.mono (hmD₁ m)).aestronglyMeasurable.mul
              (integrable_condExp (m := mD₁ m) (μ := P) (f := S)).aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg ω)]
          exact mul_le_mul_of_nonneg_right (hw_le ω) (abs_nonneg _)
        have hpull : P[fun ω ↦ w ω * S ω | mD₁ m] =ᵐ[P] fun ω ↦ w ω * P[S | mD₁ m] ω :=
          condExp_mul_of_stronglyMeasurable_left (mΩ := mΩ) hw_sm hwS_int (hS_int m)
        have hint_wS : ∫ ω, w ω * S ω ∂P ≤ δ * P.real Set.univ := by
          calc ∫ ω, w ω * S ω ∂P
              = ∫ ω, P[fun ω' ↦ w ω' * S ω' | mD₁ m] ω ∂P := (integral_condExp (hmD₁ m)).symm
            _ = ∫ ω, w ω * P[S | mD₁ m] ω ∂P := integral_congr_ae hpull
            _ ≤ ∫ _ : Ω, δ ∂P := integral_mono hw_ce_int (integrable_const δ) fun ω ↦ by
                dsimp only [w]
                by_cases hω : ω ∈ H k
                · rw [Set.indicator_of_mem hω]; exact hω.1
                · rw [Set.indicator_of_notMem hω, zero_mul]; exact hδ_pos.le
            _ = δ * P.real Set.univ := by simp [mul_comm]
        let S_mk : Ω → ℝ := (hS_int m).aestronglyMeasurable.mk S
        let S' : Ω → ℝ := fun ω ↦ |S_mk ω|
        have hS'_meas : Measurable[mΩ] S' :=
          continuous_abs.measurable.comp
            (hS_int m).aestronglyMeasurable.stronglyMeasurable_mk.measurable
        have hS'_ae : S =ᵐ[P] S' := by
          filter_upwards [(hS_int m).aestronglyMeasurable.ae_eq_mk] with ω hω
          change S ω = S_mk ω at hω
          change S ω = |S_mk ω|
          rw [← hω, abs_of_nonneg (abs_nonneg _)]
        let A' : Set Ω := {ω | ε ≤ w ω * S' ω}
        have hA'_meas : MeasurableSet[mΩ] A' :=
          ((hw_sm.measurable.mono (hmD₁ m) le_rfl).mul hS'_meas) measurableSet_Ici
        have hsub_ae : ∀ᵐ ω ∂P, ω ∈ A ∩ H k → ω ∈ A' := by
          filter_upwards [hS'_ae] with ω hSω ⟨hAω, hHω⟩
          have hlow : 0 < Real.sqrt (n₂ m) * σ m ω := lt_of_lt_of_le (by positivity) hHω.2
          have hnonneg : 0 ≤ (Real.sqrt (n₂ m) * σ m ω)⁻¹ * S ω :=
            mul_nonneg (inv_nonneg.mpr hlow.le) (abs_nonneg _)
          have hnorm : ‖(Real.sqrt (n₂ m) * σ m ω)⁻¹ * S ω - (0 : Ω → ℝ) ω‖ =
              (Real.sqrt (n₂ m) * σ m ω)⁻¹ * S ω := by
            simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg hnonneg]
          change ε ≤ w ω * S' ω
          rw [← hSω]
          have hw_eq : w ω = (Real.sqrt (n₂ m) * σ m ω)⁻¹ := Set.indicator_of_mem hHω _
          rw [hw_eq, ← hnorm]
          exact hAω
        have hwS'_int : Integrable (fun ω ↦ w ω * S' ω) P :=
          hwS_int.congr (by filter_upwards [hS'_ae] with ω hω; rw [hω])
        have h_real_A' : P.real A' ≤ δ * P.real Set.univ / ε := by
          rw [le_div_iff₀ hε, mul_comm (P.real A') ε]
          calc ε * P.real A'
              = ∫ _ in A', ε ∂P := by simp [mul_comm]
            _ ≤ ∫ ω in A', w ω * S' ω ∂P :=
              setIntegral_mono_on (integrable_const ε).integrableOn hwS'_int.integrableOn hA'_meas
                fun ω hω ↦ hω
            _ ≤ ∫ ω, w ω * S' ω ∂P :=
              setIntegral_le_integral hwS'_int
                (Eventually.of_forall fun ω ↦ mul_nonneg (hw_nonneg ω) (abs_nonneg _))
            _ = ∫ ω, w ω * S ω ∂P :=
              integral_congr_ae (by filter_upwards [hS'_ae] with ω hω; rw [← hω])
            _ ≤ δ * P.real Set.univ := hint_wS
        calc P (A ∩ H k) ≤ P A' := measure_mono_ae hsub_ae
          _ = ENNReal.ofReal (P.real A') := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P A')]
          _ ≤ ENNReal.ofReal (δ * P.real Set.univ / ε) := ENNReal.ofReal_le_ofReal h_real_A'
      have h_cover : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ (⋃ k : ℕ, A ∩ H k) ∪ B := by
        filter_upwards [σ_pos m, h_ce_le m] with ω hσω hceω hAω
        by_cases hCω : ω ∈ C
        · left
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (mul_pos hn_pos hσω)
          exact Set.mem_iUnion.mpr ⟨k, hAω, hCω, hk.le⟩
        · right
          have hnotC : δ < (Real.sqrt (n₂ m) * σ m ω)⁻¹ * P[S | mD₁ m] ω :=
            lt_of_not_ge hCω
          have hbound : δ ≤ Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) :=
            (hnotC.le).trans hceω
          have hnn : 0 ≤ Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) := by positivity
          have hnorm : ‖Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) - (0 : Ω → ℝ) ω‖ =
              Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) := by
            simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg hnn]
          change δ ≤ ‖Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) - (0 : Ω → ℝ) ω‖
          rwa [hnorm]
      have hPA_le : P A ≤ ENNReal.ofReal (δ * P.real Set.univ / ε) + P B :=
        (measure_mono_ae h_cover).trans ((measure_union_le _ _).trans (by gcongr))
      calc P.real A = (P A).toReal := measureReal_def P A
        _ ≤ (ENNReal.ofReal (δ * P.real Set.univ / ε) + P B).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top P B⟩)
            hPA_le
        _ = δ * P.real Set.univ / ε + P.real B := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top P B),
            ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hδ_pos.le measureReal_nonneg) hε.le),
            ← measureReal_def P B]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  change P.real A < η
  have h1 : δ * P.real Set.univ / ε < η / 2 := by
    have hpos_den : 0 < P.real Set.univ + 1 := by positivity
    calc δ * P.real Set.univ / ε
        = (η / 2) * (P.real Set.univ / (P.real Set.univ + 1)) := by
          dsimp only [δ]; field_simp [hε.ne', hpos_den.ne']
      _ < (η / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos_den).mpr (by linarith))
          (half_pos hη)
      _ = η / 2 := mul_one _
  linarith

/-- **Bridge from Assumption 21 (`CatPCMAssumption`) to Appendix D.4 (`cit_for_llms.tex`
L1425–1427)**: on an evaluation-half sample `D₂` of size `n₂ m` with `mXZ_eval m i ≤ mXZ_D₂ m ≤ mΩ`,
`mZ_eval m i ≤ mXZ_eval m i`, `(mXZ_D₂ m ⊔ mD₁)`-measurable and integrable evaluation-half
residuals `rf m i = fHat_eval m i - mfHat_eval m i`, evaluation-half conditional independence
`P[Ỹ_eval m i | mXZ_D₂ m ⊔ mD₁] =ᵐ[P] P[Ỹ_eval m i | mXZ_eval m i]`, the null hypothesis
`P[Ỹ_eval m i | mXZ_eval m i] =ᵐ[P] P[Ỹ_eval m i | mZ_eval m i]`, and rowwise nuisance MSE
dominations matching `CatPCMAssumption`:
1. Numerator decomposition: `∑ i, ⟨rY m i, rf m i⟩ = ∑ i, ⟨ε m i, rf m i⟩ - ∑ i, ⟨M m i, rf m i⟩`
   almost surely;
2. The first term has conditional expectation zero given `mXZ_D₂ m ⊔ mD₁` and given `mD₁`;
3. The conditional $L^1$ bias of `(M m, mf_eval m - mfHat_eval m)` given `mD₁` is bounded a.s. by
   `√(n₂ m) * (E₁ m * E₂ m)^{1/2}`;
4. Normalized bias `(√(n₂ m) * σ m)⁻¹ * |∑ i, ⟨M m i, mf_eval m i - mfHat_eval m i⟩|`
   converges to `0` in probability under `h.nuisance_rate_oP`;
5. The empirical Cauchy–Schwarz bound holds a.s. on `(M m, rf m)`. -/
theorem evaluationHalf_condMeanZero_and_bias_tendstoInMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {K : ℕ} {n₂ : ℕ → ℕ} {mD₁ mXZ mZ : MeasurableSpace Ω}
    {Y : Ω → Fin (K + 1)}
    {fHat mYHat mfHat : ℕ → Ω → EuclideanSpace ℝ (Fin K)}
    (h : CatPCMAssumption P K n₂ mD₁ mXZ mZ Y fHat mYHat mfHat)
    (mXZ_eval mZ_eval : (m : ℕ) → Fin (n₂ m) → MeasurableSpace Ω)
    (mXZ_D₂ : ℕ → MeasurableSpace Ω)
    (hmXZ_eval_le : ∀ m i, mXZ_eval m i ≤ mXZ_D₂ m)
    (hmZ_eval_le : ∀ m i, mZ_eval m i ≤ mXZ_eval m i)
    (hmXZ_D₂_le : ∀ m, mXZ_D₂ m ≤ mΩ)
    (Y_eval : (m : ℕ) → Fin (n₂ m) → Ω → Fin (K + 1))
    (hY_eval_meas : ∀ m i, Measurable[mΩ] (Y_eval m i))
    (mYHat_eval fHat_eval mf_eval mfHat_eval :
      (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K))
    (hmYHat_eval_meas : ∀ m i, Measurable[mΩ] (mYHat_eval m i))
    (hmf_eval_meas : ∀ m i, Measurable[mΩ] (mf_eval m i))
    (hmfHat_eval_meas : ∀ m i, Measurable[mΩ] (mfHat_eval m i))
    (hrf_meas : ∀ m i,
      Measurable[mXZ_D₂ m ⊔ mD₁] (fun ω ↦ fHat_eval m i ω - mfHat_eval m i ω))
    (hrf_int : ∀ m i,
      Integrable[mΩ] (fun ω ↦ fHat_eval m i ω - mfHat_eval m i ω) P)
    (h_ci_eval : ∀ m i,
      P[fun ω' ↦ catIndicatorVec K (Y_eval m i ω') | mXZ_D₂ m ⊔ mD₁] =ᵐ[P]
        P[fun ω' ↦ catIndicatorVec K (Y_eval m i ω') | mXZ_eval m i])
    (h_null : ∀ m i,
      P[fun ω' ↦ catIndicatorVec K (Y_eval m i ω') | mXZ_eval m i] =ᵐ[P]
        P[fun ω' ↦ catIndicatorVec K (Y_eval m i ω') | mZ_eval m i])
    (hmYHat_eval_sq_int : ∀ m i,
      Integrable[mΩ] (fun ω ↦ ‖mYHat_eval m i ω -
        P[fun ω' ↦ catIndicatorVec K (Y_eval m i ω') | mZ_eval m i] ω‖ ^ 2) P)
    (hmfHat_eval_sq_int : ∀ m i,
      Integrable[mΩ] (fun ω ↦ ‖mfHat_eval m i ω - mf_eval m i ω‖ ^ 2) P)
    (hE₁_eval_le : ∀ m i,
      P[fun ω ↦ ‖mYHat_eval m i ω -
          P[fun ω' ↦ catIndicatorVec K (Y_eval m i ω') | mZ_eval m i] ω‖ ^ 2 | mD₁] ≤ᵐ[P]
        P[fun ω ↦ ‖mYHat m ω - P[fun ω' ↦ catIndicatorVec K (Y ω') | mZ] ω‖ ^ 2 | mD₁])
    (hE₂_eval_le : ∀ m i,
      P[fun ω ↦ ‖mfHat_eval m i ω - mf_eval m i ω‖ ^ 2 | mD₁] ≤ᵐ[P]
        P[fun ω ↦ ‖mfHat m ω - P[fHat m | mZ ⊔ mD₁] ω‖ ^ 2 | mD₁]) :
    let Yt_eval : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
      fun m i ω ↦ catIndicatorVec K (Y_eval m i ω)
    let mY_eval : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
      fun m i ↦ P[Yt_eval m i | mZ_eval m i]
    let ε : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
      fun m i ω ↦ Yt_eval m i ω - P[Yt_eval m i | mXZ_eval m i] ω
    let M : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
      fun m i ω ↦ mYHat_eval m i ω - mY_eval m i ω
    let rY : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
      fun m i ω ↦ Yt_eval m i ω - mYHat_eval m i ω
    let rf : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
      fun m i ω ↦ fHat_eval m i ω - mfHat_eval m i ω
    let σ : ℕ → Ω → ℝ := fun m ω ↦ Real.sqrt (catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω)
    let E₁ : ℕ → Ω → ℝ := fun m ↦
      P[fun ω' ↦ ‖mYHat m ω' - P[fun ω'' ↦ catIndicatorVec K (Y ω'') | mZ] ω'‖ ^ 2 | mD₁]
    let E₂ : ℕ → Ω → ℝ := fun m ω ↦
      (catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω)⁻¹ *
        P[fun ω' ↦ ‖mfHat m ω' - P[fHat m | mZ ⊔ mD₁] ω'‖ ^ 2 | mD₁] ω
    (∀ m, ∀ᵐ ω ∂P,
      ∑ i : Fin (n₂ m), inner ℝ (rY m i ω) (rf m i ω) =
        (∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω)) -
          ∑ i : Fin (n₂ m), inner ℝ (M m i ω) (rf m i ω)) ∧
    (∀ m, P[fun ω ↦ ∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω) | mXZ_D₂ m ⊔ mD₁] =ᵐ[P] 0) ∧
    (∀ m, P[fun ω ↦ ∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω) | mD₁] =ᵐ[P] 0) ∧
    (∀ m, ∀ᵐ ω ∂P,
      (Real.sqrt (n₂ m) * σ m ω)⁻¹ *
        P[fun ω' ↦ |∑ i : Fin (n₂ m), inner ℝ (M m i ω') (mf_eval m i ω' - mfHat_eval m i ω')| |
          mD₁] ω ≤
        Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω)) ∧
    TendstoInMeasure P
      (fun m ω ↦ (Real.sqrt (n₂ m) * σ m ω)⁻¹ *
        |∑ i : Fin (n₂ m), inner ℝ (M m i ω) (mf_eval m i ω - mfHat_eval m i ω)|) atTop 0 ∧
    (∀ m, ∀ᵐ ω ∂P,
      (Real.sqrt (n₂ m) * σ m ω)⁻¹ * |∑ i : Fin (n₂ m), inner ℝ (M m i ω) (rf m i ω)| ≤
        Real.sqrt (n₂ m) * Real.sqrt ((n₂ m : ℝ)⁻¹ * ∑ i : Fin (n₂ m), ‖M m i ω‖ ^ 2) *
          Real.sqrt (((n₂ m : ℝ) * catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω)⁻¹ *
            ∑ i : Fin (n₂ m), ‖rf m i ω‖ ^ 2)) := by
  have : @IsProbabilityMeasure Ω mΩ P := h.P_prob
  let Yt_eval : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
    fun m i ω ↦ catIndicatorVec K (Y_eval m i ω)
  let mY_eval : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
    fun m i ↦ P[Yt_eval m i | mZ_eval m i]
  let ε : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
    fun m i ω ↦ Yt_eval m i ω - P[Yt_eval m i | mXZ_eval m i] ω
  let M : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
    fun m i ω ↦ mYHat_eval m i ω - mY_eval m i ω
  let rY : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
    fun m i ω ↦ Yt_eval m i ω - mYHat_eval m i ω
  let rf : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
    fun m i ω ↦ fHat_eval m i ω - mfHat_eval m i ω
  let Δf : (m : ℕ) → Fin (n₂ m) → Ω → EuclideanSpace ℝ (Fin K) :=
    fun m i ω ↦ mf_eval m i ω - mfHat_eval m i ω
  let σ : ℕ → Ω → ℝ := fun m ω ↦ Real.sqrt (catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω)
  let E₁ : ℕ → Ω → ℝ := fun m ↦
    P[fun ω' ↦ ‖mYHat m ω' - P[fun ω'' ↦ catIndicatorVec K (Y ω'') | mZ] ω'‖ ^ 2 | mD₁]
  let E₂ : ℕ → Ω → ℝ := fun m ω ↦
    (catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω)⁻¹ *
      P[fun ω' ↦ ‖mfHat m ω' - P[fHat m | mZ ⊔ mD₁] ω'‖ ^ 2 | mD₁] ω
  have h1 : ∀ m, ∀ᵐ ω ∂P,
      ∑ i : Fin (n₂ m), inner ℝ (rY m i ω) (rf m i ω) =
        (∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω)) -
          ∑ i : Fin (n₂ m), inner ℝ (M m i ω) (rf m i ω) := fun m ↦ by
    filter_upwards [ae_all_iff.mpr (h_null m)] with ω hω
    have hrY_eq : ∀ i : Fin (n₂ m), rY m i ω = ε m i ω - M m i ω := fun i ↦ by
      dsimp only [rY, ε, M, mY_eval]
      rw [hω i]; abel
    simp_rw [hrY_eq]
    exact sum_inner_residuals_decomp (fun i ↦ ε m i ω) (fun i ↦ M m i ω) (fun i ↦ rf m i ω)
  have h2_term : ∀ m (i : Fin (n₂ m)),
      Integrable (fun ω ↦ inner ℝ (ε m i ω) (rf m i ω)) P ∧
      P[fun ω ↦ inner ℝ (ε m i ω) (rf m i ω) | mXZ_D₂ m ⊔ mD₁] =ᵐ[P] 0 := fun m i ↦ by
    let m₂ : MeasurableSpace Ω := mXZ_D₂ m ⊔ mD₁
    have hm₂ : m₂ ≤ mΩ := sup_le (hmXZ_D₂_le m) h.mD₁_le
    have hYt_int : Integrable (Yt_eval m i) P :=
      @integrable_catIndicatorVec_comp Ω mΩ P _ K (Y_eval m i) (hY_eval_meas m i)
    let g_eval : Ω → EuclideanSpace ℝ (Fin K) := P[Yt_eval m i | mXZ_eval m i]
    have hg_int : Integrable g_eval P := integrable_condExp
    have hε_int : Integrable (ε m i) P := hYt_int.sub hg_int
    have hε_ce : P[ε m i | m₂] =ᵐ[P] 0 := by
      have hg_sm : StronglyMeasurable[m₂] g_eval :=
        (stronglyMeasurable_condExp (m := mXZ_eval m i) (μ := P)).mono
          ((hmXZ_eval_le m i).trans le_sup_left)
      have hg_ce : P[g_eval | m₂] = g_eval :=
        condExp_of_stronglyMeasurable (m₀ := mΩ) hm₂ hg_sm hg_int
      filter_upwards [condExp_sub hYt_int hg_int m₂, h_ci_eval m i] with ω hsub hci
      change P[Yt_eval m i - g_eval | m₂] ω = 0
      rw [hsub, Pi.sub_apply, hg_ce]
      have hci' : P[Yt_eval m i | m₂] ω = g_eval ω := hci
      rw [hci', sub_self]
    have hε_coord_bdd : ∀ k : Fin K, ∀ᵐ ω ∂P, |ε m i ω k| ≤ 2 := fun k ↦ by
      have hg_k_ae : (fun ω ↦ g_eval ω k) =ᵐ[P] P[fun ω ↦ Yt_eval m i ω k | mXZ_eval m i] :=
        ContinuousLinearMap.comp_condExp_comm (m := mXZ_eval m i) hYt_int
          (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)
      filter_upwards [hg_k_ae,
        ae_bdd_abs_condExp_of_ae_bdd_abs (m := mXZ_eval m i) (m0 := mΩ) (μ := P) (R := (1 : ℝ))
          (f := fun ω ↦ Yt_eval m i ω k) (Eventually.of_forall fun ω ↦ by
            simp only [Yt_eval, catIndicatorVec_apply]; split_ifs <;> norm_num)] with ω hω1 hω2
      have hg1 : |g_eval ω k| ≤ 1 := by rwa [hω1]
      have hYt_k : |Yt_eval m i ω k| ≤ 1 := by
        simp only [Yt_eval, catIndicatorVec_apply]; split_ifs <;> norm_num
      change |Yt_eval m i ω k - g_eval ω k| ≤ 2
      exact (abs_sub _ _).trans (by linarith)
    have hprod_int : ∀ k : Fin K, Integrable (fun ω ↦ ε m i ω k * rf m i ω k) P := fun k ↦ by
      have hrf_k_int : Integrable (fun ω ↦ rf m i ω k) P :=
        (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).integrable_comp
          (hrf_int m i)
      refine Integrable.mono' (hrf_k_int.norm.const_mul 2)
        (((EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).integrable_comp
          hε_int).aestronglyMeasurable.mul hrf_k_int.aestronglyMeasurable) ?_
      filter_upwards [hε_coord_bdd k] with ω hω
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
    have hε_bdd : ∀ᵐ ω ∂P, ‖ε m i ω‖ ≤ 2 := by
      filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := mXZ_eval m i) (m0 := mΩ)
        (μ := P) (R := (1 : ℝ)) (Eventually.of_forall fun ω ↦
          norm_catIndicatorVec_le_one K (Y_eval m i ω))] with ω hω
      exact (norm_sub_le _ _).trans (by linarith [norm_catIndicatorVec_le_one K (Y_eval m i ω)])
    have hinner_int : Integrable (fun ω ↦ inner ℝ (ε m i ω) (rf m i ω)) P := by
      refine Integrable.mono' ((hrf_int m i).norm.const_mul 2)
        (hε_int.aestronglyMeasurable.inner (hrf_int m i).aestronglyMeasurable) ?_
      filter_upwards [hε_bdd] with ω hω
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
    exact ⟨hinner_int, condExp_inner_eq_zero_of_condExp_eq_zero hε_int hε_ce
      (hrf_meas m i).stronglyMeasurable hprod_int⟩
  have h2 : ∀ m, P[fun ω ↦ ∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω) | mXZ_D₂ m ⊔ mD₁] =ᵐ[P]
      0 := fun m ↦ by
    rw [show (fun ω ↦ ∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω)) =
        ∑ i : Fin (n₂ m), fun ω ↦ inner ℝ (ε m i ω) (rf m i ω) by ext; simp]
    filter_upwards [condExp_finsetSum (μ := P) (s := Finset.univ)
      (f := fun i ω ↦ inner ℝ (ε m i ω) (rf m i ω)) (fun i _ ↦ (h2_term m i).1)
      (mXZ_D₂ m ⊔ mD₁),
      ae_all_iff.mpr fun i ↦ (h2_term m i).2] with ω hsum hzero
    simp only [Pi.zero_apply] at hzero ⊢
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hzero i
  have h3 : ∀ m, P[fun ω ↦ ∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω) | mD₁] =ᵐ[P] 0 :=
    fun m ↦ by
      have h_tower : P[fun ω ↦ ∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω) | mD₁] =ᵐ[P]
          P[P[fun ω ↦ ∑ i : Fin (n₂ m), inner ℝ (ε m i ω) (rf m i ω) | mXZ_D₂ m ⊔ mD₁] | mD₁] :=
        (condExp_condExp_of_le (le_sup_right : mD₁ ≤ mXZ_D₂ m ⊔ mD₁)
          (sup_le (hmXZ_D₂_le m) h.mD₁_le)).symm
      refine h_tower.trans ((condExp_congr_ae (h2 m)).trans ?_)
      rw [condExp_zero]
  have hσ_pos : ∀ m, ∀ᵐ ω ∂P, 0 < σ m ω := fun m ↦ by
    filter_upwards [h.σSq_pos m] with ω hω; exact Real.sqrt_pos.mpr hω
  have hE₁_nn : ∀ m, ∀ᵐ ω ∂P, 0 ≤ E₁ m ω := fun m ↦
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hE₂_nn : ∀ m, ∀ᵐ ω ∂P, 0 ≤ E₂ m ω := fun m ↦ by
    filter_upwards [h.σSq_pos m,
      condExp_nonneg (m := mD₁) (μ := P)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Pi.zero_apply]; exact sq_nonneg (‖mfHat m ω - P[fHat m | mZ ⊔ mD₁] ω‖))]
      with ω hpos hce
    exact mul_nonneg (inv_nonneg.mpr hpos.le) hce
  have hM_sm : ∀ m i, AEStronglyMeasurable[mΩ] (M m i) P := fun m i ↦
    (hmYHat_eval_meas m i).stronglyMeasurable.aestronglyMeasurable.sub
      ((stronglyMeasurable_condExp (m := mZ_eval m i) (μ := P)).mono
        ((hmZ_eval_le m i).trans ((hmXZ_eval_le m i).trans (hmXZ_D₂_le m)))).aestronglyMeasurable
  have hΔf_sm : ∀ m i, AEStronglyMeasurable[mΩ] (Δf m i) P := fun m i ↦
    (hmf_eval_meas m i).stronglyMeasurable.aestronglyMeasurable.sub
      (hmfHat_eval_meas m i).stronglyMeasurable.aestronglyMeasurable
  have hΔf_sq : ∀ m i, Integrable (fun ω ↦ ‖Δf m i ω‖ ^ 2) P := fun m i ↦ by
    simpa only [Δf, norm_sub_rev] using hmfHat_eval_sq_int m i
  have hΔf_bound : ∀ m i,
      (fun ω ↦ (σ m ω)⁻¹ ^ 2 * P[fun ω' ↦ ‖Δf m i ω'‖ ^ 2 | mD₁] ω) ≤ᵐ[P] E₂ m := fun m i ↦ by
    have hnorm_eq : (fun ω' ↦ ‖Δf m i ω'‖ ^ 2) =
        fun ω' ↦ ‖mfHat_eval m i ω' - mf_eval m i ω'‖ ^ 2 := by
      ext ω'; simp only [Δf, norm_sub_rev]
    rw [hnorm_eq]
    filter_upwards [h.σSq_pos m, hE₂_eval_le m i] with ω hpos hle
    have hsq : (σ m ω) ^ 2 = catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω :=
      Real.sq_sqrt hpos.le
    rw [inv_pow, hsq]
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
  have h4 : ∀ m, ∀ᵐ ω ∂P,
      (Real.sqrt (n₂ m) * σ m ω)⁻¹ *
        P[fun ω' ↦ |∑ i : Fin (n₂ m), inner ℝ (M m i ω') (Δf m i ω')| | mD₁] ω ≤
        Real.sqrt (n₂ m) * Real.sqrt (E₁ m ω * E₂ m ω) := fun m ↦
    condExp_abs_scaled_bias_le_sqrt_mul_errors h.mD₁_le (M m) (Δf m)
      (hσ_pos m) (hE₁_nn m) (hM_sm m) (hΔf_sm m) (hmYHat_eval_sq_int m) (hΔf_sq m)
      (hE₁_eval_le m) (hΔf_bound m)
  have h5 : TendstoInMeasure P
      (fun m ω ↦ (Real.sqrt (n₂ m) * σ m ω)⁻¹ *
        |∑ i : Fin (n₂ m), inner ℝ (M m i ω) (Δf m i ω)|) atTop 0 :=
    tendstoInMeasure_scaled_bias_of_condExp_bound (fun _ ↦ h.mD₁_le) M Δf
      (fun m ↦ (stronglyMeasurable_catPCMCondVar P K mD₁ mXZ mZ Y (fHat m)).measurable.sqrt)
      hσ_pos (fun m ↦ integrable_abs_sum_inner_of_sq_int (M m) (Δf m) (hM_sm m) (hΔf_sm m)
        (hmYHat_eval_sq_int m) (hΔf_sq m))
      h4 hE₁_nn hE₂_nn h.nuisance_rate_oP
  have h6 : ∀ m, ∀ᵐ ω ∂P,
      (Real.sqrt (n₂ m) * σ m ω)⁻¹ * |∑ i : Fin (n₂ m), inner ℝ (M m i ω) (rf m i ω)| ≤
        Real.sqrt (n₂ m) * Real.sqrt ((n₂ m : ℝ)⁻¹ * ∑ i : Fin (n₂ m), ‖M m i ω‖ ^ 2) *
          Real.sqrt (((n₂ m : ℝ) * catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω)⁻¹ *
            ∑ i : Fin (n₂ m), ‖rf m i ω‖ ^ 2) := fun m ↦ by
    filter_upwards [h.σSq_pos m, hσ_pos m] with ω hsq_pos hσω
    simpa only [σ, Real.sq_sqrt hsq_pos.le] using
      abs_bias_term_le_sqrt_mul_errors (fun i ↦ M m i ω) (fun i ↦ rf m i ω) hσω
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end EvaluationHalfOrthogonality

end Papers.arxiv_2609_00946
