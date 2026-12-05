module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Francis Dixon, "Schur-Riesz
   Variational Enrichment: A Generalized Refinement Framework for Finite Elements",
   arXiv:2608.11764, https://arxiv.org/abs/2608.11764. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11764.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Error Control, Safe Automatic Transfer, and Flux Majorants (`arXiv:2608.11764`)

This module formalizes the error-control, safe automatic-transfer selection, residual-majorant,
and equilibrated-flux results of Matthew Francis Dixon, *Schur--Riesz Refinement for Variational
Approximation* (`arXiv:2608.11764`), under standard Lean axioms.

## Main definitions
- `Papers.arxiv_2608_11764.expectedError`: population mean-squared residual
  `𝔼 ‖g - P_Z g‖²`.
- `Papers.arxiv_2608_11764.capturedEnergy`: pointwise captured energy `‖P_Z y‖²`.
- `Papers.arxiv_2608_11764.empiricalGainDiff`: empirical average gain difference `Δ̂_n`.
- `Papers.arxiv_2608_11764.hoeffdingMargin`: one-sided Hoeffding margin `τ_{n,α}`.
- `Papers.arxiv_2608_11764.safeTransferSpace`: safe automatic-transfer selection rule.
- `Papers.arxiv_2608_11764.equilibratedFluxNullspace`: divergence-free flux subspace `𝒩`.
- `Papers.arxiv_2608_11764.w1p0GradientL`: continuous gradient map on `W^{1,2}_0(Ω)`.

## Main results
- `Papers.arxiv_2608_11764.safe_automatic_transfer` and
  `Papers.arxiv_2608_11764.safe_transfer_rejection_recovery` (Theorem 2.4 / Appendix C):
  safe automatic-transfer non-regression, certified improvement, and exact incumbent recovery.
- `Papers.arxiv_2608_11764.discrete_continuum_enclosure`,
  `Papers.arxiv_2608_11764.residual_continuum_enclosure`, and
  `Papers.arxiv_2608_11764.certified_improvement_of_enclosure` (Theorem 2.5):
  discrete-to-continuum error enclosure and certified strict improvement.
- `Papers.arxiv_2608_11764.factorized_residual_majorant` and
  `Papers.arxiv_2608_11764.factorized_residual_majorant_perturbed` (Theorem 2.6):
  exact and perturbed factorized residual majorants.
- `Papers.arxiv_2608_11764.equilibrated_flux_identity_abstract`,
  `Papers.arxiv_2608_11764.equilibrated_flux_upper_bound_abstract`,
  `Papers.arxiv_2608_11764.equilibrated_flux_identity_w1p0`, and
  `Papers.arxiv_2608_11764.equilibrated_flux_upper_bound_w1p0` (Theorem 3.3):
  abstract Hilbert-space and concrete `W^{1,2}_0(Ω)` equilibrated-flux identities.
-/

public section

namespace Papers.arxiv_2608_11764

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace NNReal

/-! ### Section 1: Safe automatic-transfer selection (Theorem 2.4 / Appendix C) -/

section SafeAutomaticTransfer

variable {Ω Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Population mean-squared minimum-residual error `𝔼 ‖g - P_Z g‖²` for a subspace `Z ⊆ Y`. -/
noncomputable def expectedError [MeasurableSpace Ω] (μ : Measure Ω) (Z : Submodule ℝ Y)
    [Z.HasOrthogonalProjection] (g : Ω → Y) : ℝ :=
  ∫ ω, ‖minresResidual Z (g ω)‖ ^ 2 ∂μ

theorem expectedError_def [MeasurableSpace Ω] (μ : Measure Ω) (Z : Submodule ℝ Y)
    [Z.HasOrthogonalProjection] (g : Ω → Y) :
    expectedError μ Z g = ∫ ω, ‖minresResidual Z (g ω)‖ ^ 2 ∂μ := by
  rfl

/-- Captured projection energy `J_Z(y) = ‖P_Z y‖²` of a vector `y ∈ Y` in a subspace `Z ⊆ Y`. -/
noncomputable def capturedEnergy (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (y : Y) : ℝ :=
  ‖Z.starProjection y‖ ^ 2

theorem capturedEnergy_def (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (y : Y) :
    capturedEnergy Z y = ‖Z.starProjection y‖ ^ 2 := by
  rfl

/-- Empirical gain difference `Δ̂_n = (1/n) ∑ᵢ (J_{Z_A}(gᵢ) - J_{Z_I}(gᵢ))` comparing a candidate
subspace `Z_A` against an incumbent subspace `Z_I` on `n` marking samples. -/
noncomputable def empiricalGainDiff {n : ℕ} (Z_I Z_A : Submodule ℝ Y)
    [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (g_samp : Fin n → Ω → Y) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (capturedEnergy Z_A (g_samp i ω) - capturedEnergy Z_I (g_samp i ω))

theorem empiricalGainDiff_def {n : ℕ} (Z_I Z_A : Submodule ℝ Y)
    [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (g_samp : Fin n → Ω → Y) (ω : Ω) :
    empiricalGainDiff Z_I Z_A g_samp ω =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, (capturedEnergy Z_A (g_samp i ω) - capturedEnergy Z_I (g_samp i ω)) := by
  rfl

/-- One-sided Hoeffding margin `τ_{n,α} = M √(2 log(1/α) / n)`. -/
noncomputable def hoeffdingMargin (M : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  M * Real.sqrt (2 * Real.log (1 / α) / n)

theorem hoeffdingMargin_def (M : ℝ) (n : ℕ) (α : ℝ) :
    hoeffdingMargin M n α = M * Real.sqrt (2 * Real.log (1 / α) / n) := by
  rfl

/-- Safe automatic-transfer selection rule returning `Z_A` when accepted and `Z_I` otherwise. -/
noncomputable def safeTransferSpace (Z_I Z_A : Submodule ℝ Y) (accept : Prop) :
    Submodule ℝ Y :=
  @ite _ accept (Classical.propDecidable accept) Z_A Z_I

theorem safeTransferSpace_def (Z_I Z_A : Submodule ℝ Y) (accept : Prop) :
    safeTransferSpace Z_I Z_A accept =
      @ite _ accept (Classical.propDecidable accept) Z_A Z_I := by
  rfl

@[simp]
theorem safeTransferSpace_pos (Z_I Z_A : Submodule ℝ Y) {accept : Prop} (h : accept) :
    safeTransferSpace Z_I Z_A accept = Z_A := by
  classical
  rw [safeTransferSpace_def, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]

@[simp]
theorem safeTransferSpace_neg (Z_I Z_A : Submodule ℝ Y) {accept : Prop} (h : ¬accept) :
    safeTransferSpace Z_I Z_A accept = Z_I := by
  classical
  rw [safeTransferSpace_def, ite_eq_right_iff.mpr (fun hp => (h hp).elim)]

scoped instance instHasOrthogonalProjectionSafeTransferSpace (Z_I Z_A : Submodule ℝ Y)
    [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (accept : Prop) :
    (safeTransferSpace Z_I Z_A accept).HasOrthogonalProjection := by
  by_cases h : accept
  · rw [safeTransferSpace_pos Z_I Z_A h]
    infer_instance
  · rw [safeTransferSpace_neg Z_I Z_A h]
    infer_instance

/-- Acceptance predicate for safe automatic-transfer selection: empirical gain strictly exceeds
the Hoeffding margin and the candidate passes the quotient-Riesz admissibility gate. -/
def safeTransferAccept {n : ℕ} (Z_I Z_A : Submodule ℝ Y)
    [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (g_samp : Fin n → Ω → Y) (M α : ℝ) (rieszAdmissible : Prop) (ω : Ω) : Prop :=
  hoeffdingMargin M n α < empiricalGainDiff Z_I Z_A g_samp ω ∧ rieszAdmissible

theorem safeTransferAccept_def {n : ℕ} (Z_I Z_A : Submodule ℝ Y)
    [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (g_samp : Fin n → Ω → Y) (M α : ℝ) (rieszAdmissible : Prop) (ω : Ω) :
    safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω ↔
      hoeffdingMargin M n α < empiricalGainDiff Z_I Z_A g_samp ω ∧ rieszAdmissible := by
  rfl

private theorem starProjection_congr {Z₁ Z₂ : Submodule ℝ Y}
    [Z₁.HasOrthogonalProjection] [Z₂.HasOrthogonalProjection] (h : Z₁ = Z₂) (y : Y) :
    Z₁.starProjection y = Z₂.starProjection y := by
  subst h
  rfl

private theorem expectedError_congr [MeasurableSpace Ω] (μ : Measure Ω) {Z₁ Z₂ : Submodule ℝ Y}
    [Z₁.HasOrthogonalProjection] [Z₂.HasOrthogonalProjection] (h : Z₁ = Z₂) (g : Ω → Y) :
    expectedError μ Z₁ g = expectedError μ Z₂ g := by
  subst h
  rfl

/-- Exact incumbent recovery upon rejection: both the selected subspace and its orthogonal
projection approximant coincide identically with the incumbent `Z_I`. -/
theorem safe_transfer_rejection_recovery (Z_I Z_A : Submodule ℝ Y)
    [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    {accept : Prop} (hrej : ¬accept) (y : Y) :
    safeTransferSpace Z_I Z_A accept = Z_I ∧
      (safeTransferSpace Z_I Z_A accept).starProjection y = Z_I.starProjection y := by
  have hEq : safeTransferSpace Z_I Z_A accept = Z_I := safeTransferSpace_neg Z_I Z_A hrej
  exact ⟨hEq, starProjection_congr hEq y⟩

/-- Step 2 pointwise bounds: `0 ≤ J_Z(y) ≤ ‖y‖²`. -/
theorem capturedEnergy_nonneg (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (y : Y) :
    0 ≤ capturedEnergy Z y := by
  rw [capturedEnergy_def]
  exact sq_nonneg _

theorem capturedEnergy_le_norm_sq (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (y : Y) :
    capturedEnergy Z y ≤ ‖y‖ ^ 2 := by
  have hpyth := norm_minresResidual_sq Z y
  rw [capturedEnergy_def]
  nlinarith [sq_nonneg ‖minresResidual Z y‖]

/-- Step 2 range bound: if `‖y‖² ≤ M`, then `J_{Z_A}(y) - J_{Z_I}(y) ∈ [-M, M]`. -/
theorem capturedEnergy_sub_mem_Icc (Z_I Z_A : Submodule ℝ Y)
    [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    {y : Y} {M : ℝ} (hM : ‖y‖ ^ 2 ≤ M) :
    capturedEnergy Z_A y - capturedEnergy Z_I y ∈ Set.Icc (-M) M := by
  have hA0 := capturedEnergy_nonneg Z_A y
  have hI0 := capturedEnergy_nonneg Z_I y
  have hAM := (capturedEnergy_le_norm_sq Z_A y).trans hM
  have hIM := (capturedEnergy_le_norm_sq Z_I y).trans hM
  exact ⟨by linarith, by linarith⟩

private theorem continuous_capturedEnergy (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] :
    Continuous (capturedEnergy Z) := by
  change Continuous (fun y : Y => ‖Z.starProjection y‖ ^ 2)
  exact (Z.starProjection.continuous.norm).pow 2

private theorem continuous_norm_sq_minresResidual (Z : Submodule ℝ Y)
    [Z.HasOrthogonalProjection] :
    Continuous (fun y : Y => ‖minresResidual Z y‖ ^ 2) := by
  have hEq : (fun y : Y => ‖minresResidual Z y‖ ^ 2) = fun y => ‖Zᗮ.starProjection y‖ ^ 2 := by
    ext y
    rw [minresResidual_eq_orthogonal_starProjection]
  rw [hEq]
  exact (Zᗮ.starProjection.continuous.norm).pow 2

private theorem integrable_norm_sq_minresResidual [MeasurableSpace Ω] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : Submodule ℝ Y)
    [Z.HasOrthogonalProjection] {g : Ω → Y} {M : ℝ} (hg : AEMeasurable g μ)
    (hbound : ∀ᵐ ω ∂μ, ‖g ω‖ ^ 2 ≤ M) :
    Integrable (fun ω => ‖minresResidual Z (g ω)‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => ‖minresResidual Z (g ω)‖ ^ 2) μ :=
    ((continuous_norm_sq_minresResidual Z).measurable.comp_aemeasurable hg).aestronglyMeasurable
  refine Integrable.of_bound hmeas M ?_
  filter_upwards [hbound] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpyth := norm_minresResidual_sq Z (g ω)
  nlinarith [sq_nonneg ‖Z.starProjection (g ω)‖]

private theorem integrable_capturedEnergy [MeasurableSpace Ω] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    {g : Ω → Y} {M : ℝ} (hg : AEMeasurable g μ) (hbound : ∀ᵐ ω ∂μ, ‖g ω‖ ^ 2 ≤ M) :
    Integrable (fun ω => capturedEnergy Z (g ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => capturedEnergy Z (g ω)) μ :=
    ((continuous_capturedEnergy Z).measurable.comp_aemeasurable hg).aestronglyMeasurable
  refine Integrable.of_bound hmeas M ?_
  filter_upwards [hbound] with ω hω
  rw [Real.norm_of_nonneg (capturedEnergy_nonneg Z (g ω))]
  exact (capturedEnergy_le_norm_sq Z (g ω)).trans hω

/-- Step 1 of Appendix C: expected squared residual difference equals minus the expected captured
energy gain. -/
theorem expectedError_sub_eq_neg_integral_capturedEnergy_sub [MeasurableSpace Ω]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z_I Z_A : Submodule ℝ Y) [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (g : Ω → Y) {M : ℝ} (hg : AEMeasurable g μ) (hbound : ∀ᵐ ω ∂μ, ‖g ω‖ ^ 2 ≤ M) :
    expectedError μ Z_A g - expectedError μ Z_I g =
      -(∫ ω, (capturedEnergy Z_A (g ω) - capturedEnergy Z_I (g ω)) ∂μ) := by
  rw [expectedError_def, expectedError_def]
  rw [← integral_sub (integrable_norm_sq_minresResidual Z_A hg hbound)
    (integrable_norm_sq_minresResidual Z_I hg hbound)]
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [norm_minresResidual_sq, norm_minresResidual_sq, capturedEnergy_def, capturedEnergy_def]
  ring

omit [InnerProductSpace ℝ Y] in
private theorem ae_norm_sq_le_of_identDistrib [MeasurableSpace Ω] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Ω} {f g : Ω → Y} {M : ℝ}
    (hident : IdentDistrib f g μ μ) (hbound : ∀ᵐ ω ∂μ, ‖g ω‖ ^ 2 ≤ M) :
    ∀ᵐ ω ∂μ, ‖f ω‖ ^ 2 ≤ M := by
  have hcont : Continuous (fun y : Y => ‖y‖ ^ 2) := continuous_norm.pow 2
  have hset : MeasurableSet {y : Y | ¬ (‖y‖ ^ 2 ≤ M)} :=
    (isClosed_le hcont continuous_const).measurableSet.compl
  rw [ae_iff] at hbound ⊢
  have hf : μ {ω | ¬ (‖f ω‖ ^ 2 ≤ M)} = (μ.map f) {y | ¬ (‖y‖ ^ 2 ≤ M)} :=
    (Measure.map_apply_of_aemeasurable hident.aemeasurable_fst hset).symm
  have hg : μ {ω | ¬ (‖g ω‖ ^ 2 ≤ M)} = (μ.map g) {y | ¬ (‖y‖ ^ 2 ≤ M)} :=
    (Measure.map_apply_of_aemeasurable hident.aemeasurable_snd hset).symm
  rw [hf, hident.map_eq, ← hg, hbound]

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] in
private theorem iIndepFun_comp_measurable [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {n : ℕ} {g_samp : Fin n → Ω → Y}
    (hindep : iIndepFun g_samp μ) {φ : Y → ℝ} (hφ : Measurable φ) :
    iIndepFun (fun i ω => φ (g_samp i ω)) μ := by
  rw [iIndepFun_iff_iIndep] at hindep ⊢
  refine iIndep_of_iIndep_of_le hindep (fun i => ?_)
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact ⟨φ ⁻¹' t, hφ ht, rfl⟩

/-- Step 3 of Appendix C: one-sided Hoeffding tail bound for the empirical gain difference. -/
theorem hoeffding_tail_empiricalGainDiff [MeasurableSpace Ω] [MeasurableSpace Y] [BorelSpace Y]
    {n : ℕ} (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z_I Z_A : Submodule ℝ Y) [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (g : Ω → Y) (g_samp : Fin n → Ω → Y) {M α : ℝ}
    (hM_pos : 0 < M) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hbound : ∀ᵐ ω ∂μ, ‖g ω‖ ^ 2 ≤ M)
    (hindep : iIndepFun g_samp μ)
    (hident : ∀ i : Fin n, IdentDistrib (g_samp i) g μ μ) :
    μ.real {ω |
      ∫ ω', (capturedEnergy Z_A (g ω') - capturedEnergy Z_I (g ω')) ∂μ <
        empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α} ≤ α := by
  set Δ : ℝ := ∫ ω', (capturedEnergy Z_A (g ω') - capturedEnergy Z_I (g ω')) ∂μ
  set φ : Y → ℝ := fun y => capturedEnergy Z_A y - capturedEnergy Z_I y
  have hφ_cont : Continuous φ :=
    (continuous_capturedEnergy Z_A).sub (continuous_capturedEnergy Z_I)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  set ψ : Y → ℝ := fun y => φ y - Δ
  have hψ_meas : Measurable ψ := hφ_meas.sub measurable_const
  set X : Fin n → Ω → ℝ := fun i ω => φ (g_samp i ω)
  set Yc : Fin n → Ω → ℝ := fun i ω => ψ (g_samp i ω)
  have hYc_indep : iIndepFun Yc μ := iIndepFun_comp_measurable hindep hψ_meas
  set cM : ℝ≥0 := ⟨M ^ 2, sq_nonneg M⟩
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Yc i) cM μ := by
    intro i _
    have hXi_meas : AEMeasurable (X i) μ :=
      hφ_cont.measurable.comp_aemeasurable (hident i).aemeasurable_fst
    have hbi : ∀ᵐ ω ∂μ, ‖g_samp i ω‖ ^ 2 ≤ M := ae_norm_sq_le_of_identDistrib (hident i) hbound
    have hIcc : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-M) M := by
      filter_upwards [hbi] with ω hω
      exact capturedEnergy_sub_mem_Icc Z_I Z_A hω
    have hmean : ∫ ω, X i ω ∂μ = Δ := ((hident i).comp hφ_meas).integral_eq
    have hsg := hasSubgaussianMGF_of_mem_Icc hXi_meas hIcc
    have hcEq : ((‖M - -M‖₊ / 2) ^ 2 : ℝ≥0) = cM := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm]
      change (‖M - -M‖ / 2) ^ 2 = M ^ 2
      have h2M : M - -M = 2 * M := by ring
      rw [h2M, Real.norm_of_nonneg (by positivity)]
      ring
    rw [hcEq] at hsg
    refine hsg.congr (Filter.Eventually.of_forall fun ω => ?_)
    change X i ω - ∫ ω', X i ω' ∂μ = φ (g_samp i ω) - Δ
    rw [hmean]
  have hlog_nonneg : 0 ≤ Real.log (1 / α) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hα_pos, one_mul]
    exact hα_le
  have hτ_nonneg : 0 ≤ hoeffdingMargin M n α := by
    rw [hoeffdingMargin_def]
    exact mul_nonneg hM_pos.le (Real.sqrt_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε_nonneg : 0 ≤ (n : ℝ) * hoeffdingMargin M n α := mul_nonneg hn_pos.le hτ_nonneg
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYc_indep hsubG hε_nonneg
  have hsubset :
      {ω | Δ < empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α} ⊆
        {ω | (n : ℝ) * hoeffdingMargin M n α ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), Yc i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin n)), Yc i ω =
        (∑ i : Fin n, φ (g_samp i ω)) - (n : ℝ) * Δ := by
      simp [Yc, ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum]
    rw [empiricalGainDiff_def] at hω
    have hmul : (n : ℝ) * (Δ + hoeffdingMargin M n α) <
        (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, φ (g_samp i ω)) := by
      have : Δ + hoeffdingMargin M n α <
          (1 / (n : ℝ)) * ∑ i : Fin n, φ (g_samp i ω) := by
        linarith
      exact mul_lt_mul_of_pos_left this hn_pos
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, φ (g_samp i ω)) =
        ∑ i : Fin n, φ (g_samp i ω) := by
      field_simp [hn_pos.ne']
    rw [hcancel] at hmul
    linarith
  have hmono := measureReal_mono (μ := μ) hsubset
  have hexp :
      Real.exp (-((n : ℝ) * hoeffdingMargin M n α) ^ 2 /
          (2 * (∑ _i ∈ (Finset.univ : Finset (Fin n)), (cM : ℝ)))) = α := by
    have hsum_c : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (cM : ℝ) = (n : ℝ) * M ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    rw [hsum_c, hoeffdingMargin_def]
    have hrad_nonneg : 0 ≤ 2 * Real.log (1 / α) / (n : ℝ) := by positivity
    have hsq : (M * Real.sqrt (2 * Real.log (1 / α) / (n : ℝ))) ^ 2 =
        M ^ 2 * (2 * Real.log (1 / α) / (n : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have harg :
        -((n : ℝ) * (M * Real.sqrt (2 * Real.log (1 / α) / (n : ℝ)))) ^ 2 /
            (2 * ((n : ℝ) * M ^ 2)) = Real.log α := by
      rw [mul_pow, hsq]
      have hlog_inv : Real.log (1 / α) = -Real.log α := by
        rw [one_div, Real.log_inv]
      rw [hlog_inv]
      field_simp [hn_pos.ne', hM_pos.ne']
    rw [harg, Real.exp_log hα_pos]
  have htail' :
      μ.real {ω | (n : ℝ) * hoeffdingMargin M n α ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), Yc i ω}
        ≤ α := by
    refine htail.trans_eq ?_
    simpa [NNReal.coe_sum] using hexp
  exact hmono.trans htail'

/-- Theorem 2.4 (`thm:safe-automatic-transfer`, Appendix C): Safe automatic-transfer selection.
With probability at least `1 - α`, the safely selected space never regresses in expected squared
residual error relative to the incumbent `Z_I`, and whenever `Z_A` is accepted it certifies an
expected error reduction of at least `Δ̂_n - τ_{n,α}`. -/
theorem safe_automatic_transfer [MeasurableSpace Ω] [MeasurableSpace Y] [BorelSpace Y]
    {n : ℕ} (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z_I Z_A : Submodule ℝ Y) [Z_I.HasOrthogonalProjection] [Z_A.HasOrthogonalProjection]
    (g : Ω → Y) (g_samp : Fin n → Ω → Y) {M α : ℝ} (rieszAdmissible : Prop)
    (hM_pos : 0 < M) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hbound : ∀ᵐ ω ∂μ, ‖g ω‖ ^ 2 ≤ M)
    (hindep : iIndepFun g_samp μ)
    (hident : ∀ i : Fin n, IdentDistrib (g_samp i) g μ μ) :
    1 - α ≤
      μ.real {ω |
        expectedError μ
            (safeTransferSpace Z_I Z_A
              (safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω)) g ≤
          expectedError μ Z_I g ∧
        (safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω →
          expectedError μ Z_A g ≤
            expectedError μ Z_I g -
              (empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α))} := by
  set Δ : ℝ := ∫ ω', (capturedEnergy Z_A (g ω') - capturedEnergy Z_I (g ω')) ∂μ
  have hg_meas : AEMeasurable g μ := (hident ⟨0, hn⟩).aemeasurable_snd
  have hstep1 : expectedError μ Z_A g - expectedError μ Z_I g = -Δ :=
    expectedError_sub_eq_neg_integral_capturedEnergy_sub μ Z_I Z_A g hg_meas hbound
  set bad : Set Ω := {ω | Δ < empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α}
  set good : Set Ω := {ω | empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α ≤ Δ}
  have hbad : μ.real bad ≤ α :=
    hoeffding_tail_empiricalGainDiff hn μ Z_I Z_A g g_samp hM_pos hα_pos hα_le hbound hindep hident
  have huniv : (Set.univ : Set Ω) ⊆ good ∪ bad := by
    intro ω _
    by_cases h : empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α ≤ Δ
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge h)
  have hgood_prob : 1 - α ≤ μ.real good := by
    have h1 : (1 : ℝ) ≤ μ.real good + μ.real bad := by
      have huniv_meas : μ.real (Set.univ : Set Ω) = 1 := by simp [measureReal_def]
      calc
        (1 : ℝ) = μ.real (Set.univ : Set Ω) := huniv_meas.symm
        _ ≤ μ.real (good ∪ bad) := measureReal_mono huniv
        _ ≤ μ.real good + μ.real bad := measureReal_union_le good bad
    linarith
  have hgood_sub :
      good ⊆
        {ω |
          expectedError μ
              (safeTransferSpace Z_I Z_A
                (safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω)) g ≤
            expectedError μ Z_I g ∧
          (safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω →
            expectedError μ Z_A g ≤
              expectedError μ Z_I g -
                (empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α))} := by
    intro ω hω
    change empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α ≤ Δ at hω
    simp only [Set.mem_ofPred_eq]
    by_cases hacc : safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω
    · have hgt : hoeffdingMargin M n α < empiricalGainDiff Z_I Z_A g_samp ω :=
        ((safeTransferAccept_def Z_I Z_A g_samp M α rieszAdmissible ω).1 hacc).1
      have himp :
          expectedError μ Z_A g ≤
            expectedError μ Z_I g -
              (empiricalGainDiff Z_I Z_A g_samp ω - hoeffdingMargin M n α) := by
        linarith
      have hEq :
          safeTransferSpace Z_I Z_A
            (safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω) = Z_A :=
        safeTransferSpace_pos Z_I Z_A hacc
      have hEeq := expectedError_congr μ hEq g
      refine ⟨?_, fun _ => himp⟩
      rw [hEeq]
      linarith
    · have hEq :
          safeTransferSpace Z_I Z_A
            (safeTransferAccept Z_I Z_A g_samp M α rieszAdmissible ω) = Z_I :=
        safeTransferSpace_neg Z_I Z_A hacc
      have hEeq := expectedError_congr μ hEq g
      exact ⟨le_of_eq hEeq, fun h => (hacc h).elim⟩
  exact hgood_prob.trans (measureReal_mono hgood_sub)

end SafeAutomaticTransfer

/-! ### Section 2: Discrete-to-continuum enclosure (Theorem 2.5) -/

section DiscreteContinuumEnclosure

variable {X Y' : Type*}
  [NormedAddCommGroup X]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Theorem 2.5 (`thm:discrete-continuum-enclosure`, part 1): Triangle-inequality enclosure of
the continuum error `‖u - v‖` from a discrete-to-continuum bound `‖u - u_h‖ ≤ η_disc` and a
certified reduced-to-discrete interval `d_lo ≤ ‖u_h - v‖ ≤ d_hi`. -/
theorem discrete_continuum_enclosure {u u_h v : X} {η_disc d_lo d_hi : ℝ}
    (hdisc : ‖u - u_h‖ ≤ η_disc) (hd_lo : d_lo ≤ ‖u_h - v‖) (hd_hi : ‖u_h - v‖ ≤ d_hi) :
    max 0 (d_lo - η_disc) ≤ ‖u - v‖ ∧ ‖u - v‖ ≤ d_hi + η_disc := by
  have htri_lo : ‖u_h - v‖ ≤ ‖u - u_h‖ + ‖u - v‖ := by
    calc
      ‖u_h - v‖ = ‖(u_h - u) + (u - v)‖ := by abel_nf
      _ ≤ ‖u_h - u‖ + ‖u - v‖ := norm_add_le _ _
      _ = ‖u - u_h‖ + ‖u - v‖ := by rw [norm_sub_rev]
  have htri_hi : ‖u - v‖ ≤ ‖u - u_h‖ + ‖u_h - v‖ := by
    calc
      ‖u - v‖ = ‖(u - u_h) + (u_h - v)‖ := by abel_nf
      _ ≤ ‖u - u_h‖ + ‖u_h - v‖ := norm_add_le _ _
  refine ⟨max_le (norm_nonneg _) ?_, ?_⟩
  · linarith
  · linarith

/-- Theorem 2.5 (`thm:discrete-continuum-enclosure`, part 2): Continuum error enclosure from a
two-sided inf--sup and continuity estimate `β ‖w‖ ≤ ‖B w‖ ≤ M ‖w‖` and a residual enclosure
`r_lo ≤ ‖F - B v‖ ≤ r_hi`. -/
theorem residual_continuum_enclosure [NormedSpace ℝ X] (B : X →L[ℝ] Y') {β M : ℝ}
    (hβ : 0 < β) (hβM : β ≤ M)
    (hlow : ∀ w : X, β * ‖w‖ ≤ ‖B w‖) (hup : ∀ w : X, ‖B w‖ ≤ M * ‖w‖)
    {u v : X} {F : Y'} (hBu : B u = F) {r_lo r_hi : ℝ}
    (hr_lo : r_lo ≤ ‖F - B v‖) (hr_hi : ‖F - B v‖ ≤ r_hi) :
    r_lo / M ≤ ‖u - v‖ ∧ ‖u - v‖ ≤ r_hi / β := by
  have hres : F - B v = B (u - v) := by
    rw [← hBu, map_sub]
  rw [hres] at hr_lo hr_hi
  have hM : 0 < M := lt_of_lt_of_le hβ hβM
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hM]
    linarith [hup (u - v)]
  · rw [le_div_iff₀ hβ]
    linarith [hlow (u - v)]

/-- Theorem 2.5 (`thm:discrete-continuum-enclosure`, part 3): Candidate `v₁` is certified to
strictly improve upon `v₀` whenever its upper error endpoint lies strictly below the lower
endpoint for `v₀`. -/
theorem certified_improvement_of_enclosure {u v₀ v₁ : X} {u_lo₀ u_hi₁ : ℝ}
    (hlo : u_lo₀ ≤ ‖u - v₀‖) (hhi : ‖u - v₁‖ ≤ u_hi₁) (hlt : u_hi₁ < u_lo₀) :
    ‖u - v₁‖ < ‖u - v₀‖ :=
  lt_of_le_of_lt hhi (lt_of_lt_of_le hlt hlo)

end DiscreteContinuumEnclosure

/-! ### Section 3: Factorized residual majorant (Theorem 2.6) -/

section FactorizedResidualMajorant

variable {V Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Theorem 2.6 (`thm:factorized-residual-majorant`, perturbed form): Two-sided residual bound
for a functional `R ∈ V'` whose Galerkin residual satisfies a factorized reconstruction up to a
perturbation `Δ ∈ V'` of dual norm at most `δ_h`. -/
theorem factorized_residual_majorant_perturbed (C : V →ₗᵢ[ℝ] Z) (R : StrongDual ℝ V)
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] (g_h : Z) {δ_h : ℝ} (hδ : 0 ≤ δ_h)
    (hrec : ∃ Δ : StrongDual ℝ V, ‖Δ‖ ≤ δ_h ∧
      ∀ v : V,
        R v - ⟪W.starProjection ((InnerProductSpace.toDual ℝ V).symm R), v⟫_ℝ =
          ⟪g_h, C v⟫_ℝ + Δ v) :
    ‖W.starProjection ((InnerProductSpace.toDual ℝ V).symm R)‖ ≤ ‖R‖ ∧
      ‖R‖ ≤
        Real.sqrt
          (‖W.starProjection ((InnerProductSpace.toDual ℝ V).symm R)‖ ^ 2 +
            (‖g_h‖ + δ_h) ^ 2) := by
  set z : V := (InnerProductSpace.toDual ℝ V).symm R
  set z_h : V := W.starProjection z
  have hR_norm : ‖z‖ = ‖R‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map R
  have hpyth : ‖R‖ ^ 2 = ‖z_h‖ ^ 2 + ‖z - z_h‖ ^ 2 := by
    have h := norm_minresResidual_sq W z
    rw [minresResidual_def, hR_norm] at h
    linarith
  have hlower : ‖z_h‖ ≤ ‖R‖ := by
    have hsq : ‖z_h‖ ^ 2 ≤ ‖R‖ ^ 2 := by
      linarith [sq_nonneg ‖z - z_h‖]
    nlinarith [norm_nonneg z_h, norm_nonneg R]
  rcases hrec with ⟨Δ, hΔ_norm, hΔ_eq⟩
  have hdiff_le : ‖z - z_h‖ ≤ ‖g_h‖ + δ_h := by
    have hinner : ‖z - z_h‖ ^ 2 = ⟪g_h, C (z - z_h)⟫_ℝ + Δ (z - z_h) := by
      have h1 := hΔ_eq (z - z_h)
      have hR_app : R (z - z_h) = ⟪z, z - z_h⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := V) (x := z - z_h) (y := R)).symm
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, ← hR_app]
      exact h1
    have hcs : ⟪g_h, C (z - z_h)⟫_ℝ ≤ ‖g_h‖ * ‖z - z_h‖ := by
      calc
        ⟪g_h, C (z - z_h)⟫_ℝ ≤ ‖g_h‖ * ‖C (z - z_h)‖ := real_inner_le_norm _ _
        _ = ‖g_h‖ * ‖z - z_h‖ := by rw [C.norm_map]
    have hΔ_le : Δ (z - z_h) ≤ δ_h * ‖z - z_h‖ := by
      calc
        Δ (z - z_h) ≤ ‖Δ (z - z_h)‖ := le_abs_self _
        _ ≤ ‖Δ‖ * ‖z - z_h‖ := Δ.le_opNorm _
        _ ≤ δ_h * ‖z - z_h‖ := mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg _)
    have hsq_le : ‖z - z_h‖ ^ 2 ≤ (‖g_h‖ + δ_h) * ‖z - z_h‖ := by
      linarith
    rcases eq_or_lt_of_le (norm_nonneg (z - z_h)) with hzero | hpos
    · rw [← hzero]
      linarith [norm_nonneg g_h]
    · nlinarith
  have hsq_upper : ‖R‖ ^ 2 ≤ ‖z_h‖ ^ 2 + (‖g_h‖ + δ_h) ^ 2 := by
    have hsq_diff : ‖z - z_h‖ ^ 2 ≤ (‖g_h‖ + δ_h) ^ 2 := by
      nlinarith [norm_nonneg (z - z_h), norm_nonneg g_h]
    linarith
  refine ⟨hlower, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg R)]
  exact Real.sqrt_le_sqrt hsq_upper

/-- Theorem 2.6 (`thm:factorized-residual-majorant`, exact form): Two-sided residual bound
`‖z_h‖ ≤ ‖R‖ ≤ √(‖z_h‖² + ‖g_h‖²)` from an exact factorized reconstruction
`R(v) - ⟪z_h, v⟫ = ⟪g_h, C v⟫`. -/
theorem factorized_residual_majorant (C : V →ₗᵢ[ℝ] Z) (R : StrongDual ℝ V)
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] (g_h : Z)
    (hrec : ∀ v : V,
      R v - ⟪W.starProjection ((InnerProductSpace.toDual ℝ V).symm R), v⟫_ℝ =
        ⟪g_h, C v⟫_ℝ) :
    ‖W.starProjection ((InnerProductSpace.toDual ℝ V).symm R)‖ ≤ ‖R‖ ∧
      ‖R‖ ≤
        Real.sqrt
          (‖W.starProjection ((InnerProductSpace.toDual ℝ V).symm R)‖ ^ 2 + ‖g_h‖ ^ 2) := by
  have h := factorized_residual_majorant_perturbed C R W g_h (le_refl (0 : ℝ))
    ⟨0, by simp, fun v => by simpa using hrec v⟩
  simpa using h

end FactorizedResidualMajorant

/-! ### Section 4: Equilibrated-flux identity (Theorem 3.3) -/

section EquilibratedFluxAbstract

variable {V H : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nullspace `𝒩 = {s ∈ H | ∀ v ∈ V, ⟪s, G v⟫ = 0}` of flux fields invisible to the gradient
map `G : V →L[ℝ] H`. -/
def equilibratedFluxNullspace (G : V →L[ℝ] H) : Set H :=
  {s : H | ∀ v : V, ⟪s, G v⟫_ℝ = 0}

theorem equilibratedFluxNullspace_def (G : V →L[ℝ] H) :
    equilibratedFluxNullspace G = {s : H | ∀ v : V, ⟪s, G v⟫_ℝ = 0} := by
  rfl

theorem mem_equilibratedFluxNullspace_iff (G : V →L[ℝ] H) (s : H) :
    s ∈ equilibratedFluxNullspace G ↔ ∀ v : V, ⟪s, G v⟫_ℝ = 0 := by
  rfl

/-- Theorem 3.3 (`thm:main-flux-bound`, abstract guaranteed upper bound): every equilibrated
flux `s_h ∈ 𝒩` gives the saturation-free upper bound `‖G (u - u_h)‖ ≤ ‖q - G u_h - s_h‖`. -/
theorem equilibrated_flux_upper_bound_abstract (G : V →L[ℝ] H) {q : H} {u : V}
    (hu : ∀ v : V, ⟪G u, G v⟫_ℝ = ⟪q, G v⟫_ℝ) (u_h : V)
    {s_h : H} (hs : s_h ∈ equilibratedFluxNullspace G) :
    ‖G (u - u_h)‖ ≤ ‖q - G u_h - s_h‖ := by
  have hsplit : q - G u_h - s_h = G (u - u_h) + (q - G u - s_h) := by
    rw [map_sub]
    abel
  have horth : ⟪G (u - u_h), q - G u - s_h⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_left, inner_sub_left,
      (mem_equilibratedFluxNullspace_iff G s_h).1 hs (u - u_h),
      hu (u - u_h)]
    ring
  have hsq : ‖G (u - u_h)‖ ^ 2 ≤ ‖q - G u_h - s_h‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖q - G u - s_h‖]
  nlinarith [norm_nonneg (G (u - u_h)), norm_nonneg (q - G u_h - s_h)]

/-- Theorem 3.3 (`thm:main-flux-bound`, abstract Hilbert-space hypercircle identity):
`‖G (u - u_h)‖ = inf_{s ∈ 𝒩} ‖q - G u_h - s‖`, with the infimum attained at `s = q - G u`. -/
theorem equilibrated_flux_identity_abstract (G : V →L[ℝ] H) {q : H} {u : V}
    (hu : ∀ v : V, ⟪G u, G v⟫_ℝ = ⟪q, G v⟫_ℝ) (u_h : V) :
    ‖G (u - u_h)‖ = sInf ((fun s => ‖q - G u_h - s‖) '' equilibratedFluxNullspace G) := by
  set S : Set ℝ := (fun s => ‖q - G u_h - s‖) '' equilibratedFluxNullspace G
  have hmem_null : q - G u ∈ equilibratedFluxNullspace G := by
    rw [mem_equilibratedFluxNullspace_iff]
    intro v
    rw [inner_sub_left, hu v, sub_self]
  have hmem_S : ‖G (u - u_h)‖ ∈ S := by
    refine ⟨q - G u, hmem_null, ?_⟩
    dsimp only
    have hsub : q - G u_h - (q - G u) = G (u - u_h) := by
      rw [map_sub]
      abel
    rw [hsub]
  have hlb : ∀ y ∈ S, ‖G (u - u_h)‖ ≤ y := by
    rintro y ⟨s, hs, rfl⟩
    exact equilibrated_flux_upper_bound_abstract G hu u_h hs
  have hbdd : BddBelow S := ⟨‖G (u - u_h)‖, hlb⟩
  exact le_antisymm (le_csInf ⟨‖G (u - u_h)‖, hmem_S⟩ hlb) (csInf_le hbdd hmem_S)

end EquilibratedFluxAbstract

section EquilibratedFluxSobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Continuous gradient operator `∇ : W^{1,2}_0(Ω) →L[ℝ] L²(Ω; E)` on the canonical zero-boundary
Sobolev space `TauCeti.W1p0 mu Omega 2`. -/
noncomputable def w1p0GradientL (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp E 2 (mu.restrict Omega) :=
  (TauCeti.W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).comp
    (TauCeti.w1p0Submodule mu Omega 2).toSubmodule.subtypeL

theorem w1p0GradientL_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    w1p0GradientL mu Omega =
      (TauCeti.W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).comp
        (TauCeti.w1p0Submodule mu Omega 2).toSubmodule.subtypeL := by
  rfl

@[simp]
theorem w1p0GradientL_apply (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (u : TauCeti.W1p0 mu Omega 2) :
    w1p0GradientL mu Omega u = TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) := by
  rw [w1p0GradientL_def, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, TauCeti.W1p.gradientL_apply]

/-- Theorem 3.3 (`thm:main-flux-bound`, concrete `W^{1,2}_0(Ω)` identity): For the weak Poisson
problem `⟪∇u, ∇v⟫_{L²} = ⟪q, ∇v⟫_{L²}` on `TauCeti.W1p0 mu Omega 2`, every conforming
approximation `u_h ∈ W^{1,2}_0(Ω)` satisfies
`‖∇(u - u_h)‖_{L²} = inf_{s ∈ 𝒩} ‖q - ∇u_h - s‖_{L²}`. -/
theorem equilibrated_flux_identity_w1p0 (mu : Measure E) [mu.IsAddHaarMeasure]
    (Omega : Opens E) {q : Lp E 2 (mu.restrict Omega)} {u : TauCeti.W1p0 mu Omega 2}
    (hu : ∀ v : TauCeti.W1p0 mu Omega 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ =
      ⟪q, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ)
    (u_h : TauCeti.W1p0 mu Omega 2) :
    ‖TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2)‖ =
      sInf
        ((fun s =>
          ‖q - TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Omega 2) - s‖) ''
            {s : Lp E 2 (mu.restrict Omega) |
              ∀ v : TauCeti.W1p0 mu Omega 2,
                ⟪s, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ = 0}) := by
  have hu' : ∀ v : TauCeti.W1p0 mu Omega 2,
      ⟪w1p0GradientL mu Omega u, w1p0GradientL mu Omega v⟫_ℝ =
        ⟪q, w1p0GradientL mu Omega v⟫_ℝ := by
    intro v
    simpa [w1p0GradientL_apply] using hu v
  have h := equilibrated_flux_identity_abstract (w1p0GradientL mu Omega) hu' u_h
  have hN :
      equilibratedFluxNullspace (w1p0GradientL mu Omega) =
        {s : Lp E 2 (mu.restrict Omega) |
          ∀ v : TauCeti.W1p0 mu Omega 2,
            ⟪s, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ = 0} := by
    ext s
    simp [mem_equilibratedFluxNullspace_iff, w1p0GradientL_apply]
  simpa [w1p0GradientL_apply, hN] using h

/-- Theorem 3.3 (`thm:main-flux-bound`, concrete `W^{1,2}_0(Ω)` upper bound): Every
equilibrated flux `s_h ∈ L²(Ω; E)` orthogonal to all `W^{1,2}_0(Ω)` gradients yields the
guaranteed upper bound `‖∇(u - u_h)‖_{L²} ≤ ‖q - ∇u_h - s_h‖_{L²}`. -/
theorem equilibrated_flux_upper_bound_w1p0 (mu : Measure E) [mu.IsAddHaarMeasure]
    (Omega : Opens E) {q : Lp E 2 (mu.restrict Omega)} {u : TauCeti.W1p0 mu Omega 2}
    (hu : ∀ v : TauCeti.W1p0 mu Omega 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ =
      ⟪q, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ)
    (u_h : TauCeti.W1p0 mu Omega 2)
    {s_h : Lp E 2 (mu.restrict Omega)}
    (hs : ∀ v : TauCeti.W1p0 mu Omega 2,
      ⟪s_h, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ = 0) :
    ‖TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2)‖ ≤
      ‖q - TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Omega 2) - s_h‖ := by
  have hu' : ∀ v : TauCeti.W1p0 mu Omega 2,
      ⟪w1p0GradientL mu Omega u, w1p0GradientL mu Omega v⟫_ℝ =
        ⟪q, w1p0GradientL mu Omega v⟫_ℝ := by
    intro v
    simpa [w1p0GradientL_apply] using hu v
  have hs' : s_h ∈ equilibratedFluxNullspace (w1p0GradientL mu Omega) := by
    rw [mem_equilibratedFluxNullspace_iff]
    intro v
    simpa [w1p0GradientL_apply] using hs v
  simpa [w1p0GradientL_apply] using
    equilibrated_flux_upper_bound_abstract (w1p0GradientL mu Omega) hu' u_h hs'

end EquilibratedFluxSobolev

end Papers.arxiv_2608_11764
