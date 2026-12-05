module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.ExistingResults
public import Papers.arxiv_2604_07153.DeterministicBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preliminary Covariance Concentration and Eigenvector Perturbation (Appendix B.3.2–B.3.4)

Formalizes under standard Lean axioms the exponential concentration inequalities and spectral
perturbation corollaries of Appendix B.3 in `arXiv:2604.07153v1`: `covariance_term_sharp`,
`covariance_term_sharp_eight`, `covariance_term`;
`num_den_term_sharp`, `num_den_term`;
`lemma_norm_Z_bar_of_meanEmbedding_eq`, `lemma_norm_Z_bar`;
`blanchard_centered_covOp_tail`, `blanchard_centered_covOp_tail_compl`;
`blanchard_withinGroupCovOp_tail`,
`blanchard_withinGroupCovOp_tail_of_covOp_eq`, `blanchard_withinGroupCovOp_balanced_tail`; and
`spectralHalfGap_pos_of_norm_sub_lt`,
`opEigenvalue_pos_of_norm_sub_lt`, `opEigenvalue_empiricalWithinGroupCovOp_pos`,
`projector_perturbation_of_isSymmNonnegHS`, `eigenvec_perturbation_of_isSymmNonnegHS`,
`projector_perturbation_withinGroupCovOp`, `eigenvec_perturbation_withinGroupCovOp`.

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Appendix B.3
  (lines 895–1185).
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace InnerProductSpace
open TauCeti.OperatorGauge (Carrier)
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Private Measurability, Norm, Integral, and Rank-One Tensor Helpers -/

section PrivateHelpers

variable {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma featureMap_eq_zero_of_mk_zero [RKHS ℝ H Z ℝ] (hMk : IsBoundedKernel H 0) (z : Z) :
    featureMap H z = 0 :=
  norm_le_zero_iff.mp <| (norm_featureMap_le_sqrt H hMk z).trans_eq Real.sqrt_zero

private lemma stronglyMeasurable_empiricalAvg {E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : Z → E} (hψ : StronglyMeasurable ψ) (n : ℕ) :
    StronglyMeasurable fun X : Fin n → Z ↦ (n : ℝ)⁻¹ • ∑ i, ψ (X i) :=
  (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    hψ.comp_measurable (measurable_pi_apply i)).fun_const_smul _

private lemma norm_empiricalAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : Z → E} {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ z, ‖ψ z‖ ≤ B) {n : ℕ} (X : Fin n → Z) :
    ‖(n : ℝ)⁻¹ • ∑ i, ψ (X i)‖ ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hB]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * ‖∑ i, ψ (X i)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ψ (X i)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, B := by gcongr with i; exact hbd (X i)
      _ = B := by simp [Finset.sum_const]; field_simp [hn_ne]

private lemma stronglyMeasurable_empiricalMeanEmbedding [MeasurableSpace Z] [RKHS ℝ H Z ℝ]
    (hφ : StronglyMeasurable (featureMap H)) (n : ℕ) :
    StronglyMeasurable (empiricalMeanEmbedding H (Z := Z) (n := n)) := by
  rw [show (empiricalMeanEmbedding H (Z := Z) (n := n)) =
      fun X ↦ (n : ℝ)⁻¹ • ∑ i, featureMap H (X i) from funext (empiricalMeanEmbedding_def H)]
  exact stronglyMeasurable_empiricalAvg hφ n

private lemma norm_empiricalMeanEmbedding_le [RKHS ℝ H Z ℝ] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    {n : ℕ} (X : Fin n → Z) : ‖empiricalMeanEmbedding H X‖ ≤ √Mk := by
  rw [empiricalMeanEmbedding_def]
  exact norm_empiricalAvg_le (Real.sqrt_nonneg Mk) (norm_featureMap_le_sqrt H hMk) X

private lemma norm_outerSq_featureMap_le [RKHS ℝ H Z ℝ] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (z : Z) : ‖outerSq (featureMap H z)‖ ≤ Mk := by
  rw [norm_outerSq, norm_featureMap_sq]; exact ((isBoundedKernel_iff H).mp hMk).2 z

private lemma stronglyMeasurable_empiricalCovOp [MeasurableSpace Z] [RKHS ℝ H Z ℝ]
    (hφ : StronglyMeasurable (featureMap H)) (n : ℕ) :
    StronglyMeasurable (empiricalCovOp H (Z := Z) (n := n)) := by
  have hm := stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n
  rw [show (empiricalCovOp H (Z := Z) (n := n)) =
      fun X ↦ (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i) - empiricalMeanEmbedding H X) from
    funext (empiricalCovOp_def H)]
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ continuous_outerSq.comp_stronglyMeasurable
    ((hφ.comp_measurable (measurable_pi_apply i)).fun_sub hm)).fun_const_smul _

private lemma integrable_real_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : StronglyMeasurable g) (C : ℝ)
    (hbd : ∀ ω, |g ω| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C <| Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hbd ω

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let c : ℝ := ∫ ω, f ω ∂μ
  have h0 : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - (2 * c) * f ω) μ := hf2.sub (hf.const_mul _)
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦
        (by ring : (f ω - c) ^ 2 = (f ω ^ 2 - (2 * c) * f ω) + c ^ 2)),
    integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at h0; linarith

private lemma integral_eval_pi {E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Z) [IsProbabilityMeasure P] {n : ℕ} (i : Fin n)
    {ψ : Z → E} (hψ : StronglyMeasurable ψ) :
    ∫ x : Fin n → Z, ψ (x i) ∂sampleMeasure P n = ∫ z, ψ z ∂P := by
  have h := integral_map_of_stronglyMeasurable (μ := sampleMeasure P n) (measurable_pi_apply i) hψ
  rw [show (sampleMeasure P n).map (fun x : Fin n → Z ↦ x i) = P by
    rw [sampleMeasure_def]; exact (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq] at h
  exact h.symm

private lemma integral_twoSample_fst [MeasurableSpace Z] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_Y] {nX nY : ℕ}
    {g : (Fin nX → Z) → ℝ} (hg : StronglyMeasurable g) :
    ∫ p : (Fin nX → Z) × (Fin nY → Z), g p.1 ∂twoSampleMeasure P_X P_Y nX nY =
      ∫ x, g x ∂sampleMeasure P_X nX := by
  rw [twoSampleMeasure_def, ← integral_map_of_stronglyMeasurable measurable_fst hg,
    (measurePreserving_fst (μ := sampleMeasure P_X nX) (ν := sampleMeasure P_Y nY)).map_eq]

private lemma integral_twoSample_snd [MeasurableSpace Z] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {nX nY : ℕ}
    {g : (Fin nY → Z) → ℝ} (hg : StronglyMeasurable g) :
    ∫ p : (Fin nX → Z) × (Fin nY → Z), g p.2 ∂twoSampleMeasure P_X P_Y nX nY =
      ∫ y, g y ∂sampleMeasure P_Y nY := by
  rw [twoSampleMeasure_def, ← integral_map_of_stronglyMeasurable measurable_snd hg,
    (measurePreserving_snd (μ := sampleMeasure P_X nX) (ν := sampleMeasure P_Y nY)).map_eq]

private lemma integrable_empiricalMeanEmbedding [MeasurableSpace Z] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) (n : ℕ) :
    Integrable (empiricalMeanEmbedding H (Z := Z) (n := n)) (sampleMeasure P n) :=
  Integrable.of_bound
    (stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).aestronglyMeasurable √Mk
    (Eventually.of_forall fun X ↦ norm_empiricalMeanEmbedding_le hMk X)

private lemma integral_empiricalMeanEmbedding_eq [MeasurableSpace Z] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) :
    ∫ x : Fin n → Z, empiricalMeanEmbedding H x ∂sampleMeasure P n = meanEmbedding H P := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hi : ∀ i : Fin n, Integrable (fun x : Fin n → Z ↦ featureMap H (x i))
      (sampleMeasure P n) := fun i ↦ Integrable.of_bound
    (hφ.comp_measurable (measurable_pi_apply i)).aestronglyMeasurable √Mk
    (Eventually.of_forall fun x ↦ norm_featureMap_le_sqrt H hMk (x i))
  rw [show (empiricalMeanEmbedding H (Z := Z) (n := n)) =
      fun x ↦ (n : ℝ)⁻¹ • ∑ i, featureMap H (x i) from funext (empiricalMeanEmbedding_def H),
    integral_smul, integral_finsetSum _ fun i _ ↦ hi i]
  simp_rw [integral_eval_pi P _ hφ, ← meanEmbedding_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

private lemma rankOneTensor_sum_left {ι : Type*} (s : Finset ι) (f : ι → H) (g : H) :
    rankOneTensor (∑ i ∈ s, f i) g = ∑ i ∈ s, rankOneTensor (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => ext h; simp [Carrier.toContinuousLinearMap_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext h; simp [Carrier.toContinuousLinearMap_add, smul_add]

private lemma rankOneTensor_sum_right {ι : Type*} (s : Finset ι) (f : H) (g : ι → H) :
    rankOneTensor f (∑ i ∈ s, g i) = ∑ i ∈ s, rankOneTensor f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext h; simp [Carrier.toContinuousLinearMap_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext h; simp [Carrier.toContinuousLinearMap_add, inner_add_left, add_smul]

private lemma outerSq_sub (u v : H) :
    outerSq (u - v) = outerSq u - rankOneTensor u v - rankOneTensor v u + outerSq v := by
  ext h
  simp only [Carrier.toContinuousLinearMap_add, Carrier.toContinuousLinearMap_sub, add_apply,
    sub_apply, toContinuousLinearMap_outerSq_apply, toContinuousLinearMap_rankOneTensor_apply,
    inner_sub_left, sub_smul, smul_sub]
  abel

private lemma norm_outerSq_sub_outerSq_le (p q : H) :
    ‖outerSq p - outerSq q‖ ≤ ‖p - q‖ * ‖p + q‖ := by
  have h2_id : (2 : ℝ) • (outerSq p - outerSq q) =
      rankOneTensor (p - q) (p + q) + rankOneTensor (p + q) (p - q) := by
    ext h
    simp only [Carrier.toContinuousLinearMap_add, Carrier.toContinuousLinearMap_sub, add_apply,
      sub_apply, toContinuousLinearMap_outerSq_apply, toContinuousLinearMap_rankOneTensor_apply,
      inner_add_left, inner_sub_left, add_smul, sub_smul, smul_add, smul_sub, two_smul]
    abel
  have h2 : 2 * ‖outerSq p - outerSq q‖ ≤ 2 * (‖p - q‖ * ‖p + q‖) := by
    calc 2 * ‖outerSq p - outerSq q‖
        = ‖(2 : ℝ) • (outerSq p - outerSq q)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = ‖rankOneTensor (p - q) (p + q) + rankOneTensor (p + q) (p - q)‖ := by rw [h2_id]
      _ ≤ ‖rankOneTensor (p - q) (p + q)‖ + ‖rankOneTensor (p + q) (p - q)‖ := norm_add_le _ _
      _ = 2 * (‖p - q‖ * ‖p + q‖) := by rw [norm_rankOneTensor, norm_rankOneTensor]; ring
  linarith

end PrivateHelpers

/-! ### 2. Cross-Covariance Concentration -/

section CovarianceTerm

private noncomputable def covCrossTerm {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (f : H) {n : ℕ}
    (p : (Fin n → Z) × (Fin n → Z)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ⟪f, empiricalMeanEmbedding H p.1 - featureMap H (p.1 i)⟫_ℝ *
      ⟪f, featureMap H (p.2 i) - empiricalMeanEmbedding H p.2⟫_ℝ

private lemma stronglyMeasurable_covCrossTerm {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (hφ : StronglyMeasurable (featureMap H)) (f : H) (n : ℕ) :
    StronglyMeasurable (covCrossTerm H (Z := Z) f (n := n)) := by
  have hm1 : StronglyMeasurable fun p : (Fin n → Z) × (Fin n → Z) ↦
      empiricalMeanEmbedding H p.1 :=
    (stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).comp_measurable measurable_fst
  have hm2 : StronglyMeasurable fun p : (Fin n → Z) × (Fin n → Z) ↦
      empiricalMeanEmbedding H p.2 :=
    (stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).comp_measurable measurable_snd
  refine (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_).const_mul _
  exact ((innerSL ℝ f).continuous.comp_stronglyMeasurable
    (hm1.fun_sub (hφ.comp_measurable ((measurable_pi_apply i).comp measurable_fst)))).mul
    ((innerSL ℝ f).continuous.comp_stronglyMeasurable
      ((hφ.comp_measurable ((measurable_pi_apply i).comp measurable_snd)).fun_sub hm2))

private lemma integral_covCrossTerm_eq_zero {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    {n : ℕ} (hn : 0 < n) (f : H) (hf : ‖f‖ ≤ 1) :
    ∫ p, covCrossTerm H f p ∂twoSampleMeasure P_X P_Y n n = 0 := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  let u : Fin n → (Fin n → Z) → ℝ := fun i x ↦
    ⟪f, empiricalMeanEmbedding H x - featureMap H (x i)⟫_ℝ
  let v : Fin n → (Fin n → Z) → ℝ := fun i y ↦
    ⟪f, featureMap H (y i) - empiricalMeanEmbedding H y⟫_ℝ
  have hu_sm : ∀ i, StronglyMeasurable (u i) := fun i ↦
    (innerSL ℝ f).continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).fun_sub
        (hφ.comp_measurable (measurable_pi_apply i)))
  have hv_sm : ∀ i, StronglyMeasurable (v i) := fun i ↦
    (innerSL ℝ f).continuous.comp_stronglyMeasurable
      ((hφ.comp_measurable (measurable_pi_apply i)).fun_sub
        (stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n))
  have huv_int : ∀ i : Fin n, Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ u i p.1 * v i p.2)
      (twoSampleMeasure P_X P_Y n n) := fun i ↦ by
    refine integrable_real_of_abs_le (((hu_sm i).comp_measurable measurable_fst).mul
      ((hv_sm i).comp_measurable measurable_snd)) (4 * Mk) fun p ↦ ?_
    have hux : |u i p.1| ≤ 2 * √Mk := (abs_real_inner_le_norm _ _).trans (by
      rw [norm_sub_rev]; exact (mul_le_mul hf
        (norm_featureMap_sub_empiricalMeanEmbedding_le H hMk p.1 i)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hvy : |v i p.2| ≤ 2 * √Mk := (abs_real_inner_le_norm _ _).trans ((mul_le_mul hf
      (norm_featureMap_sub_empiricalMeanEmbedding_le H hMk p.2 i) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _))
    rw [abs_mul]; exact (mul_le_mul hux hvy (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← sq, mul_pow, Real.sq_sqrt hMk0]; ring)
  have hv_int : ∀ i : Fin n, ∫ y, v i y ∂sampleMeasure P_Y n = 0 := fun i ↦ by
    have hi : Integrable (fun y : Fin n → Z ↦ featureMap H (y i)) (sampleMeasure P_Y n) :=
      Integrable.of_bound (hφ.comp_measurable (measurable_pi_apply i)).aestronglyMeasurable √Mk
        (Eventually.of_forall fun y ↦ norm_featureMap_le_sqrt H hMk (y i))
    have hemp := integrable_empiricalMeanEmbedding P_Y hMk hφ n
    have hd : Integrable (fun y : Fin n → Z ↦
        featureMap H (y i) - empiricalMeanEmbedding H y) (sampleMeasure P_Y n) := hi.sub hemp
    change ∫ y, (innerSL ℝ f) (featureMap H (y i) - empiricalMeanEmbedding H y)
      ∂sampleMeasure P_Y n = 0
    rw [(innerSL ℝ f).integral_comp_comm hd, integral_sub hi hemp, integral_eval_pi P_Y i hφ,
      ← meanEmbedding_def, integral_empiricalMeanEmbedding_eq P_Y hMk hφ hn, sub_self, map_zero]
  have hterm0 : ∀ i : Fin n, ∫ p, u i p.1 * v i p.2 ∂twoSampleMeasure P_X P_Y n n = 0 := fun i ↦ by
    rw [twoSampleMeasure_def, integral_prod _ (by simpa [twoSampleMeasure_def] using huv_int i)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    change ∫ y, u i x * v i y ∂sampleMeasure P_Y n = 0
    rw [integral_const_mul, hv_int i, mul_zero]
  change ∫ p, (n : ℝ)⁻¹ * ∑ i : Fin n, u i p.1 * v i p.2 ∂twoSampleMeasure P_X P_Y n n = 0
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ huv_int i]; simp [hterm0]

private lemma covCrossTerm_bd_left {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) {n : ℕ} (hn : 0 < n) (f : H) (hf : ‖f‖ ≤ 1)
    (i : Fin n) (x x' y : Fin n → Z) (hxx' : ∀ j, j ≠ i → x j = x' j) :
    |covCrossTerm H f (x, y) - covCrossTerm H f (x', y)| ≤
      4 * (((n : ℝ) - 1) / (n : ℝ)) * Mk / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let a : Fin n → ℝ := fun j ↦ ⟪f, featureMap H (y j) - empiricalMeanEmbedding H y⟫_ℝ
  have hsum_a : ∑ j : Fin n, a j = 0 := by
    have hvec : ∑ j : Fin n, (featureMap H (y j) - empiricalMeanEmbedding H y) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        empiricalMeanEmbedding_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hnR.ne', one_smul, sub_self]
    simp only [a, ← inner_sum, hvec, inner_zero_right]
  let dμ : H := empiricalMeanEmbedding H x - empiricalMeanEmbedding H x'
  have hterm_diff : ∀ j : Fin n,
      ⟪f, empiricalMeanEmbedding H x - featureMap H (x j)⟫_ℝ * a j -
        ⟪f, empiricalMeanEmbedding H x' - featureMap H (x' j)⟫_ℝ * a j =
      ⟪f, dμ⟫_ℝ * a j +
        if j = i then ⟪f, featureMap H (x' i) - featureMap H (x i)⟫_ℝ * a i else 0 := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      have hvec : (empiricalMeanEmbedding H x - featureMap H (x j)) -
          (empiricalMeanEmbedding H x' - featureMap H (x' j)) =
          dμ + (featureMap H (x' j) - featureMap H (x j)) := by dsimp [dμ]; abel
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← sub_mul, ← inner_sub_right, hvec,
        inner_add_right, add_mul]
    · have hvec : (empiricalMeanEmbedding H x - featureMap H (x j)) -
          (empiricalMeanEmbedding H x' - featureMap H (x' j)) = dμ := by
        dsimp [dμ]; rw [hxx' j hj]; abel
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), add_zero, ← sub_mul, ← inner_sub_right, hvec]
  have hdiff : covCrossTerm H f (x, y) - covCrossTerm H f (x', y) =
      (n : ℝ)⁻¹ * (⟪f, featureMap H (x' i) - featureMap H (x i)⟫_ℝ * a i) := by
    rw [covCrossTerm, covCrossTerm, ← mul_sub, ← Finset.sum_sub_distrib]
    change (n : ℝ)⁻¹ * ∑ j : Fin n,
        (⟪f, empiricalMeanEmbedding H x - featureMap H (x j)⟫_ℝ * a j -
          ⟪f, empiricalMeanEmbedding H x' - featureMap H (x' j)⟫_ℝ * a j) = _
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_diff j, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_a, mul_zero, zero_add, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le), abs_mul]
  have h1 : |⟪f, featureMap H (x' i) - featureMap H (x i)⟫_ℝ| ≤ 2 * √Mk :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hf ((norm_sub_le _ _).trans (add_le_add
      (norm_featureMap_le_sqrt H hMk (x' i)) (norm_featureMap_le_sqrt H hMk (x i))))
      (norm_nonneg _) zero_le_one).trans_eq (by ring))
  have h2 : |a i| ≤ 2 * (((n : ℝ) - 1) / (n : ℝ)) * √Mk := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hf (norm_featureMap_sub_empiricalMeanEmbedding_le_sharp H hMk y i)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  calc (n : ℝ)⁻¹ * (|⟪f, featureMap H (x' i) - featureMap H (x i)⟫_ℝ| * |a i|)
      ≤ (n : ℝ)⁻¹ * ((2 * √Mk) * (2 * (((n : ℝ) - 1) / (n : ℝ)) * √Mk)) := by gcongr
    _ = 4 * (((n : ℝ) - 1) / (n : ℝ)) * (√Mk) ^ 2 / (n : ℝ) := by ring
    _ = 4 * (((n : ℝ) - 1) / (n : ℝ)) * Mk / (n : ℝ) := by
          rw [Real.sq_sqrt ((isBoundedKernel_iff H).mp hMk).1]

private lemma covCrossTerm_bd_right {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) {n : ℕ} (hn : 0 < n) (f : H) (hf : ‖f‖ ≤ 1)
    (j : Fin n) (x y y' : Fin n → Z) (hyy' : ∀ l, l ≠ j → y l = y' l) :
    |covCrossTerm H f (x, y) - covCrossTerm H f (x, y')| ≤
      4 * (((n : ℝ) - 1) / (n : ℝ)) * Mk / (n : ℝ) := by
  have hsym : ∀ a b : Fin n → Z, covCrossTerm H f (a, b) = covCrossTerm H f (b, a) := fun a b ↦ by
    simp only [covCrossTerm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show empiricalMeanEmbedding H a - featureMap H (a i) =
        -(featureMap H (a i) - empiricalMeanEmbedding H a) by abel,
      show featureMap H (b i) - empiricalMeanEmbedding H b =
        -(empiricalMeanEmbedding H b - featureMap H (b i)) by abel,
      inner_neg_right, inner_neg_right, neg_mul_neg, mul_comm]
  rw [hsym x y, hsym x y']; exact covCrossTerm_bd_left hMk hn f hf j y y' x hyy'

/-- Sharp cross-covariance concentration bound (`\label{covariance_term}` with optimal constant
`4 ((n - 1) / n)`), holding unconditionally for any `P_X, P_Y`. -/
theorem covariance_term_sharp {Z : Type*} (H : Type*) [MeasurableSpace Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (f : H) (hf : ‖f‖ ≤ 1) :
    (twoSampleMeasure P_X P_Y n n).real
        {p | 4 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) <
          (n : ℝ)⁻¹ *
            ∑ i : Fin n,
              ⟪f, empiricalMeanEmbedding H p.1 - featureMap H (p.1 i)⟫_ℝ *
                ⟪f, featureMap H (p.2 i) - empiricalMeanEmbedding H p.2⟫_ℝ} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases eq_or_lt_of_le hMk0 with rfl | hMk_pos
  · have hzero := featureMap_eq_zero_of_mk_zero (H := H) hMk
    exact (measureReal_mono (s₂ := ∅) fun p hp ↦ by
      simp [empiricalMeanEmbedding_def, hzero] at hp).trans
      (by rw [measureReal_empty]; exact Real.exp_nonneg _)
  · rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · exact (measureReal_mono (s₂ := ∅) fun p hp ↦ by
        simp [empiricalMeanEmbedding_def] at hp).trans
        (by rw [measureReal_empty]; exact Real.exp_nonneg _)
    · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hr1 : (n : ℝ) - 1 ≠ 0 := by linarith
      let c : ℝ := 4 * (((n : ℝ) - 1) / (n : ℝ)) * Mk / (n : ℝ)
      let ε : ℝ := 4 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ))
      have hε : 0 ≤ ε :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by linarith) hnR.le)) hMk0)
          (Real.sqrt_nonneg _)
      have hsub : {p : (Fin n → Z) × (Fin n → Z) | ε < covCrossTerm H f p} ⊆
          {p | ε < covCrossTerm H f p - ∫ q, covCrossTerm H f q ∂twoSampleMeasure P_X P_Y n n} :=
        fun p hp ↦ by
          dsimp only [Set.mem_ofPred_eq] at hp ⊢
          rwa [integral_covCrossTerm_eq_zero P_X P_Y hMk hφ hn f hf, sub_zero]
      have htail := (measureReal_mono hsub).trans (mcdiarmid_twoSample_upper_lt P_X P_Y
        (stronglyMeasurable_covCrossTerm hφ f n).measurable
        (covCrossTerm_bd_left hMk hn f hf) (covCrossTerm_bd_right hMk hn f hf) hε)
      have hexp : -2 * ε ^ 2 / ((n : ℝ) * c ^ 2 + (n : ℝ) * c ^ 2) = -δ := by
        have hε_sq : ε ^ 2 = 16 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk ^ 2 * (δ / (n : ℝ)) := by
          dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hc_sum : (n : ℝ) * c ^ 2 + (n : ℝ) * c ^ 2 =
            32 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk ^ 2 / (n : ℝ) := by
          dsimp [c]; field_simp [hnR.ne']; ring
        rw [hε_sq, hc_sum]; field_simp [hnR.ne', hMk_pos.ne', hr1]; ring
      dsimp [covCrossTerm, ε] at htail; rwa [hexp] at htail

/-- Sharp `8 ((n - 1) / n)` cross-covariance concentration bound used in `quantileTermK1`. -/
theorem covariance_term_sharp_eight {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (f : H) (hf : ‖f‖ ≤ 1) :
    (twoSampleMeasure P_X P_Y n n).real
        {p | 8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) <
          (n : ℝ)⁻¹ *
            ∑ i : Fin n,
              ⟪f, empiricalMeanEmbedding H p.1 - featureMap H (p.1 i)⟫_ℝ *
                ⟪f, featureMap H (p.2 i) - empiricalMeanEmbedding H p.2⟫_ℝ} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg n)) hMk0) (by positivity)
  refine (measureReal_mono fun _ hp ↦ Set.mem_ofPred_eq.mpr ?_).trans
    (covariance_term_sharp H P_X P_Y hMk hφ hn hδ f hf)
  linarith [Set.mem_ofPred_eq.mp hp]

/-- Cross-covariance concentration bound (Lemma `covariance_term`, line 896). -/
theorem covariance_term {Z : Type*} (H : Type*) [MeasurableSpace Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (P_X P_Y : Measure Z)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (f : H) (hf : ‖f‖ ≤ 1) :
    (twoSampleMeasure P_X P_Y n n).real
        {p | 8 * Mk * √(δ / (n : ℝ)) <
          (n : ℝ)⁻¹ *
            ∑ i : Fin n,
              ⟪f, empiricalMeanEmbedding H p.1 - featureMap H (p.1 i)⟫_ℝ *
                ⟪f, featureMap H (p.2 i) - empiricalMeanEmbedding H p.2⟫_ℝ} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hratio : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (by linarith)
  have hnn : 0 ≤ Mk * √(δ / (n : ℝ)) := by positivity
  have hle : 4 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) ≤ 8 * Mk * √(δ / (n : ℝ)) := by
    nlinarith
  refine (measureReal_mono fun _ hp ↦ Set.mem_ofPred_eq.mpr ?_).trans
    (covariance_term_sharp H P_X P_Y hMk hφ hn hδ f hf)
  exact lt_of_le_of_lt hle (Set.mem_ofPred_eq.mp hp)

end CovarianceTerm

/-! ### 3. Projected Squared-Difference Concentration -/

section NumDenTerm

private noncomputable def projDiffSqAvg {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (f : H) {n : ℕ}
    (p : (Fin n → Z) × (Fin n → Z)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪f, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2

private lemma stronglyMeasurable_projDiffSqAvg {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (hφ : StronglyMeasurable (featureMap H)) (f : H) (n : ℕ) :
    StronglyMeasurable (projDiffSqAvg H (Z := Z) f (n := n)) :=
  (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    ((innerSL ℝ f).continuous.comp_stronglyMeasurable
      ((hφ.comp_measurable ((measurable_pi_apply i).comp measurable_fst)).fun_sub
        (hφ.comp_measurable ((measurable_pi_apply i).comp measurable_snd)))).pow 2).const_mul _

private lemma projDiffSqAvg_bd_left {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) {n : ℕ} (hn : 0 < n) (f : H) (hf : ‖f‖ ≤ 1)
    (i : Fin n) (x x' y : Fin n → Z) (hxx' : ∀ j, j ≠ i → x j = x' j) :
    |projDiffSqAvg H f (x, y) - projDiffSqAvg H f (x', y)| ≤ 4 * Mk / (n : ℝ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff : projDiffSqAvg H f (x, y) - projDiffSqAvg H f (x', y) =
      (n : ℝ)⁻¹ * (⟪f, featureMap H (x i) - featureMap H (y i)⟫_ℝ ^ 2 -
        ⟪f, featureMap H (x' i) - featureMap H (y i)⟫_ℝ ^ 2) := by
    rw [projDiffSqAvg, projDiffSqAvg, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_eq_single i (fun j _ hji ↦ by dsimp only; rw [hxx' j hji, sub_self])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  have hterm_le : ∀ z₁ z₂ : Z, ⟪f, featureMap H z₁ - featureMap H z₂⟫_ℝ ^ 2 ≤ 4 * Mk :=
    fun z₁ z₂ ↦ by
      have h1 : |⟪f, featureMap H z₁ - featureMap H z₂⟫_ℝ| ≤ 2 * √Mk :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul hf ((norm_sub_le _ _).trans (add_le_add
          (norm_featureMap_le_sqrt H hMk z₁) (norm_featureMap_le_sqrt H hMk z₂)))
          (norm_nonneg _) zero_le_one).trans_eq (by ring))
      calc ⟪f, featureMap H z₁ - featureMap H z₂⟫_ℝ ^ 2
          = |⟪f, featureMap H z₁ - featureMap H z₂⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * √Mk) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * Mk := by rw [mul_pow, Real.sq_sqrt hMk0]; ring
  have habs : |⟪f, featureMap H (x i) - featureMap H (y i)⟫_ℝ ^ 2 -
      ⟪f, featureMap H (x' i) - featureMap H (y i)⟫_ℝ ^ 2| ≤ 4 * Mk := by
    have h1 := hterm_le (x i) (y i)
    have h2 := hterm_le (x' i) (y i)
    have hs1 : 0 ≤ ⟪f, featureMap H (x i) - featureMap H (y i)⟫_ℝ ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ ⟪f, featureMap H (x' i) - featureMap H (y i)⟫_ℝ ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
  exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hnR.le)).trans_eq (by ring)

private lemma projDiffSqAvg_bd_right {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) {n : ℕ} (hn : 0 < n) (f : H) (hf : ‖f‖ ≤ 1)
    (j : Fin n) (x y y' : Fin n → Z) (hyy' : ∀ l, l ≠ j → y l = y' l) :
    |projDiffSqAvg H f (x, y) - projDiffSqAvg H f (x, y')| ≤ 4 * Mk / (n : ℝ) := by
  have hswap : ∀ a b : Fin n → Z,
      projDiffSqAvg H f (a, b) = projDiffSqAvg H f (b, a) := fun a b ↦ by
    simp only [projDiffSqAvg]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show featureMap H (a i) - featureMap H (b i) =
        -(featureMap H (b i) - featureMap H (a i)) by abel, inner_neg_right, neg_sq]
  rw [hswap x y, hswap x y']; exact projDiffSqAvg_bd_left hMk hn f hf j y y' x hyy'

private lemma integral_projDiffSqAvg_eq {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) (t : ℕ) :
    ∫ p, projDiffSqAvg H (opEigenvec (covOp H P) t) p ∂twoSampleMeasure P P n n =
      2 * opEigenvalue (covOp H P) t := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let f : H := opEigenvec (covOp H P) t
  have hf : ‖f‖ ≤ 1 := norm_opEigenvec_le_one (covOp H P) t
  let μ := meanEmbedding H P
  let u : Z → ℝ := fun z ↦ ⟪f, featureMap H z - μ⟫_ℝ
  have hu_meas : StronglyMeasurable u :=
    (innerSL ℝ f).continuous.comp_stronglyMeasurable (hφ.sub stronglyMeasurable_const)
  have hu_sq_meas : StronglyMeasurable fun z ↦ u z ^ 2 := hu_meas.pow 2
  have hu_bd : ∀ z, |u z| ≤ 2 * √Mk := fun z ↦ (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hf ((norm_sub_le _ _).trans (add_le_add (norm_featureMap_le_sqrt H hMk z)
      (norm_meanEmbedding_le_sqrt H P hMk))) (norm_nonneg _) zero_le_one).trans_eq (by ring))
  have hu_mean : ∫ z, u z ∂P = 0 := by
    have hd : Integrable (fun z ↦ featureMap H z - μ) P :=
      (integrable_featureMap H P hMk hφ).sub (integrable_const μ)
    rw [show u = fun z ↦ (innerSL ℝ f) (featureMap H z - μ) from rfl,
      (innerSL ℝ f).integral_comp_comm hd,
      integral_sub (integrable_featureMap H P hMk hφ) (integrable_const μ),
      ← meanEmbedding_def, integral_const]
    simp [μ]
  have hu_sq_exp : ∫ z, u z ^ 2 ∂P = opEigenvalue (covOp H P) t := by
    rw [← inner_opEigenvec_apply_self (isSymmNonnegHS_covOp H P hMk hφ) t,
      inner_covOp_self H P hMk hφ]
  have h4mk : (2 * √Mk) ^ 2 = 4 * Mk := by rw [mul_pow, Real.sq_sqrt hMk0]; ring
  have hterm_val : ∀ i : Fin n,
      Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦
          ⟪f, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2) (twoSampleMeasure P P n n) ∧
        ∫ p, ⟪f, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2 ∂twoSampleMeasure P P n n =
          2 * opEigenvalue (covOp H P) t := fun i ↦ by
    have hsplit : ∀ p : (Fin n → Z) × (Fin n → Z),
        ⟪f, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2 =
          u (p.1 i) ^ 2 + u (p.2 i) ^ 2 - 2 * (u (p.1 i) * u (p.2 i)) := fun p ↦ by
      have hsub : ⟪f, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ = u (p.1 i) - u (p.2 i) := by
        simp only [u, ← inner_sub_right]; congr 1; abel
      rw [hsub]; ring
    have hui_meas : StronglyMeasurable fun x : Fin n → Z ↦ u (x i) ^ 2 :=
      hu_sq_meas.comp_measurable (measurable_pi_apply i)
    have hui_int : Integrable (fun x : Fin n → Z ↦ u (x i) ^ 2) (sampleMeasure P n) :=
      integrable_real_of_abs_le hui_meas (4 * Mk) fun _ ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hu_bd _) 2).trans_eq h4mk
    have hi1 : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ u (p.1 i) ^ 2)
        (twoSampleMeasure P P n n) := by rw [twoSampleMeasure_def]; exact hui_int.comp_fst _
    have hi2 : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ u (p.2 i) ^ 2)
        (twoSampleMeasure P P n n) := by rw [twoSampleMeasure_def]; exact hui_int.comp_snd _
    have hi_sum : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ u (p.1 i) ^ 2 + u (p.2 i) ^ 2)
        (twoSampleMeasure P P n n) := hi1.add hi2
    have hi12 : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ u (p.1 i) * u (p.2 i))
        (twoSampleMeasure P P n n) :=
      integrable_real_of_abs_le
        ((hu_meas.comp_measurable ((measurable_pi_apply i).comp measurable_fst)).mul
          (hu_meas.comp_measurable ((measurable_pi_apply i).comp measurable_snd)))
        (4 * Mk) fun p ↦ by
          rw [abs_mul]; exact (mul_le_mul (hu_bd _) (hu_bd _) (abs_nonneg _)
            (by positivity)).trans_eq (by rw [← sq, h4mk])
    refine ⟨(hi_sum.sub (hi12.const_mul 2)).congr (Eventually.of_forall fun p ↦
        (hsplit p).symm), ?_⟩
    have hev1 : ∫ p, u (p.1 i) ^ 2 ∂twoSampleMeasure P P n n = opEigenvalue (covOp H P) t := by
      rw [integral_twoSample_fst P P (nX := n) (nY := n) hui_meas,
        integral_eval_pi P i hu_sq_meas, hu_sq_exp]
    have hev2 : ∫ p, u (p.2 i) ^ 2 ∂twoSampleMeasure P P n n = opEigenvalue (covOp H P) t := by
      rw [integral_twoSample_snd P P (nX := n) (nY := n) hui_meas,
        integral_eval_pi P i hu_sq_meas, hu_sq_exp]
    have hev12 : ∫ p, u (p.1 i) * u (p.2 i) ∂twoSampleMeasure P P n n = 0 := by
      rw [twoSampleMeasure_def, integral_prod _ (by simpa [twoSampleMeasure_def] using hi12)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
      change ∫ y, u (x i) * u (y i) ∂sampleMeasure P n = 0
      rw [integral_const_mul, integral_eval_pi P i hu_meas, hu_mean, mul_zero]
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_sub hi_sum (hi12.const_mul 2),
      integral_add hi1 hi2, integral_const_mul, hev1, hev2, hev12]; ring
  change ∫ p, (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪f, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2
    ∂twoSampleMeasure P P n n = _
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hterm_val i).1]
  simp_rw [fun i ↦ (hterm_val i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn_ne]

/-- Sharp lower-tail concentration for the denominator empirical average
`\label{num_den_term}` with constant `4 M_k`. -/
theorem num_den_term_sharp {Z : Type*} (H : Type*) [MeasurableSpace Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (t : ℕ) :
    (twoSampleMeasure P P n n).real
        {p | (n : ℝ)⁻¹ *
              ∑ i : Fin n,
                ⟪opEigenvec (covOp H P) t, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2 -
            2 * opEigenvalue (covOp H P) t <
          -(4 * Mk * √(δ / (n : ℝ)))} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases eq_or_lt_of_le hMk0 with rfl | hMk_pos
  · have hzero := featureMap_eq_zero_of_mk_zero (H := H) hMk
    have hlam : opEigenvalue (covOp H P) t = 0 :=
      le_antisymm (opEigenvalue_covOp_le H P hMk hφ t) (opEigenvalue_nonneg _ t)
    exact (measureReal_mono (s₂ := ∅) fun p hp ↦ by simp [hzero, hlam] at hp).trans
      (by rw [measureReal_empty]; exact Real.exp_nonneg _)
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let f : H := opEigenvec (covOp H P) t
    let c : ℝ := 4 * Mk / (n : ℝ)
    let ε : ℝ := 4 * Mk * √(δ / (n : ℝ))
    have htail := mcdiarmid_twoSample_lower_lt P P
      (stronglyMeasurable_projDiffSqAvg hφ f n).measurable
      (projDiffSqAvg_bd_left hMk hn f (norm_opEigenvec_le_one (covOp H P) t))
      (projDiffSqAvg_bd_right hMk hn f (norm_opEigenvec_le_one (covOp H P) t))
      (by positivity : 0 ≤ ε)
    have hexp : -2 * ε ^ 2 / ((n : ℝ) * c ^ 2 + (n : ℝ) * c ^ 2) = -δ := by
      have hε_sq : ε ^ 2 = 16 * Mk ^ 2 * (δ / (n : ℝ)) := by
        dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hc_sum : (n : ℝ) * c ^ 2 + (n : ℝ) * c ^ 2 = 32 * Mk ^ 2 / (n : ℝ) := by
        dsimp [c]; field_simp [hnR.ne']; ring
      rw [hε_sq, hc_sum]; field_simp [hnR.ne', hMk_pos.ne']; ring
    rwa [integral_projDiffSqAvg_eq P hMk hφ hn t, hexp] at htail

/-- Lower-tail concentration for the denominator empirical average (Lemma `num_den_term`,
line 930). -/
theorem num_den_term {Z : Type*} (H : Type*) [MeasurableSpace Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (t : ℕ) :
    (twoSampleMeasure P P n n).real
        {p | (n : ℝ)⁻¹ *
              ∑ i : Fin n,
                ⟪opEigenvec (covOp H P) t, featureMap H (p.1 i) - featureMap H (p.2 i)⟫_ℝ ^ 2 -
            2 * opEigenvalue (covOp H P) t <
          -(8 * Mk * √(δ / (n : ℝ)))} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hle : -(8 * Mk * √(δ / (n : ℝ))) ≤ -(4 * Mk * √(δ / (n : ℝ))) := by
    have : 0 ≤ Mk * √(δ / (n : ℝ)) := by positivity
    linarith
  refine (measureReal_mono fun _ hp ↦ Set.mem_ofPred_eq.mpr ?_).trans
    (num_den_term_sharp H P hMk hφ hn hδ t)
  exact lt_of_lt_of_le (Set.mem_ofPred_eq.mp hp) hle

end NumDenTerm

/-! ### 4. Empirical Mean Difference Norm Concentration -/

section NormZBar

/-- General `H₀` (`μ_X = μ_Y`) exponential tail for `‖n⁻¹ ∑ (φ(X_i) - φ(Y_i))‖`. -/
theorem lemma_norm_Z_bar_of_meanEmbedding_eq {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hmean : meanEmbedding H P_X = meanEmbedding H P_Y) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) :
    (twoSampleMeasure P_X P_Y n n).real
        {p | √(2 * Mk / (n : ℝ)) * (1 + √(2 * δ)) <
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (p.1 i) - featureMap H (p.2 i))‖} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases eq_or_lt_of_le hMk0 with rfl | hMk_pos
  · have hzero := featureMap_eq_zero_of_mk_zero (H := H) hMk
    exact (measureReal_mono (s₂ := ∅) fun p hp ↦ by simp [hzero] at hp).trans
      (by rw [measureReal_empty]; exact Real.exp_nonneg _)
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let v : (Fin n → Z) × (Fin n → Z) → ℝ := fun p ↦
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (p.1 i) - featureMap H (p.2 i))‖
    have hv_eq : ∀ p : (Fin n → Z) × (Fin n → Z),
        v p = ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖ := fun p ↦ by
      dsimp [v]; rw [Finset.sum_sub_distrib, smul_sub]; simp [empiricalMeanEmbedding_def]
    have hv_meas : StronglyMeasurable v := by
      rw [show v = fun p ↦ ‖empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2‖ from
        funext hv_eq]
      exact (((stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).comp_measurable
        measurable_fst).fun_sub
        ((stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).comp_measurable
          measurable_snd)).norm
    have hbdX : ∀ (i : Fin n) (x x' y : Fin n → Z),
        (∀ j, j ≠ i → x j = x' j) → |v (x, y) - v (x', y)| ≤ 2 * √Mk / (n : ℝ) := by
      intro i x x' y hxx'; rw [hv_eq, hv_eq]
      have hdiff : empiricalMeanEmbedding H x - empiricalMeanEmbedding H x' =
          (n : ℝ)⁻¹ • (featureMap H (x i) - featureMap H (x' i)) := by
        simp only [empiricalMeanEmbedding_def, ← smul_sub, ← Finset.sum_sub_distrib]; congr 1
        exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [hxx' j hji, sub_self])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      calc |‖empiricalMeanEmbedding H x - empiricalMeanEmbedding H y‖ -
              ‖empiricalMeanEmbedding H x' - empiricalMeanEmbedding H y‖|
          ≤ ‖(empiricalMeanEmbedding H x - empiricalMeanEmbedding H y) -
              (empiricalMeanEmbedding H x' - empiricalMeanEmbedding H y)‖ :=
              abs_norm_sub_norm_le _ _
        _ = (n : ℝ)⁻¹ * ‖featureMap H (x i) - featureMap H (x' i)‖ := by
              rw [show (empiricalMeanEmbedding H x - empiricalMeanEmbedding H y) -
                  (empiricalMeanEmbedding H x' - empiricalMeanEmbedding H y) =
                  empiricalMeanEmbedding H x - empiricalMeanEmbedding H x' by abel,
                hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnR.le)]
        _ ≤ (n : ℝ)⁻¹ * (√Mk + √Mk) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (add_le_add (norm_featureMap_le_sqrt H hMk (x i))
                (norm_featureMap_le_sqrt H hMk (x' i)))) (inv_nonneg.mpr hnR.le)
        _ = 2 * √Mk / (n : ℝ) := by ring
    have hbdY : ∀ (j : Fin n) (x y y' : Fin n → Z),
        (∀ l, l ≠ j → y l = y' l) → |v (x, y) - v (x, y')| ≤ 2 * √Mk / (n : ℝ) := by
      intro j x y y' hyy'
      have hsym : ∀ a b : Fin n → Z, v (a, b) = v (b, a) := fun a b ↦ by
        rw [hv_eq, hv_eq, norm_sub_rev]
      rw [hsym x y, hsym x y']; exact hbdX j y y' x hyy'
    let μ := meanEmbedding H P_X
    let U : (Fin n → Z) → H := fun x ↦ empiricalMeanEmbedding H x - μ
    have hU_meas : StronglyMeasurable U :=
      (stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).fun_sub stronglyMeasurable_const
    have hU2_meas : StronglyMeasurable fun x : Fin n → Z ↦ ‖U x‖ ^ 2 := hU_meas.norm.pow 2
    have hU_bd : ∀ x, ‖U x‖ ≤ 2 * √Mk := fun x ↦ (norm_sub_le _ _).trans (by
      linarith [norm_empiricalMeanEmbedding_le hMk x, norm_meanEmbedding_le_sqrt H P_X hMk])
    have hv_bd : ∀ p, |v p| ≤ 4 * √Mk := fun p ↦ by
      rw [abs_of_nonneg (by exact norm_nonneg _ : 0 ≤ v p), hv_eq,
        show empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2 = U p.1 - U p.2 by
          dsimp [U]; abel]
      exact (norm_sub_le _ _).trans (by linarith [hU_bd p.1, hU_bd p.2])
    have h4mk : (4 * √Mk) ^ 2 = 16 * Mk := by rw [mul_pow, Real.sq_sqrt hMk0]; ring
    have h4mk_u : (2 * √Mk) ^ 2 = 4 * Mk := by rw [mul_pow, Real.sq_sqrt hMk0]; ring
    have hv_int := integrable_real_of_abs_le (μ := twoSampleMeasure P_X P_Y n n) hv_meas
      (4 * √Mk) hv_bd
    have hv2_int : Integrable (fun p ↦ v p ^ 2) (twoSampleMeasure P_X P_Y n n) :=
      integrable_real_of_abs_le (hv_meas.pow 2) (16 * Mk) fun p ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hv_bd p) 2).trans_eq h4mk
    have hU2_of : ∀ Q : Measure Z, [IsProbabilityMeasure Q] →
        Integrable (fun x : Fin n → Z ↦ ‖U x‖ ^ 2) (sampleMeasure Q n) := fun Q _ ↦
      integrable_real_of_abs_le hU2_meas (4 * Mk) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hU_bd x) 2).trans_eq h4mk_u
    have hU2_int : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ ‖U p.1‖ ^ 2)
        (twoSampleMeasure P_X P_Y n n) := by
      rw [twoSampleMeasure_def]; exact (hU2_of P_X).comp_fst (sampleMeasure P_Y n)
    have hV2_int : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ ‖U p.2‖ ^ 2)
        (twoSampleMeasure P_X P_Y n n) := by
      rw [twoSampleMeasure_def]; exact (hU2_of P_Y).comp_snd (sampleMeasure P_X n)
    have hUV_int : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ ⟪U p.1, U p.2⟫_ℝ)
        (twoSampleMeasure P_X P_Y n n) :=
      integrable_real_of_abs_le (continuous_inner.comp_stronglyMeasurable
        ((hU_meas.comp_measurable measurable_fst).prodMk (hU_meas.comp_measurable measurable_snd)))
        (4 * Mk) fun p ↦ (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hU_bd _) (hU_bd _) (norm_nonneg _) (by positivity)).trans_eq
            (by rw [← sq, h4mk_u]))
    have hV_mean : ∫ y, U y ∂sampleMeasure P_Y n = 0 := by
      rw [show U = fun y ↦ empiricalMeanEmbedding H y - μ from rfl,
        integral_sub (integrable_empiricalMeanEmbedding P_Y hMk hφ n) (integrable_const μ),
        integral_empiricalMeanEmbedding_eq P_Y hMk hφ hn, integral_const, probReal_univ,
        one_smul, ← hmean, sub_self]
    have hcross0 : ∫ p, ⟪U p.1, U p.2⟫_ℝ ∂twoSampleMeasure P_X P_Y n n = 0 := by
      have hU_int : Integrable U (sampleMeasure P_Y n) :=
        Integrable.of_bound hU_meas.aestronglyMeasurable (2 * √Mk) (Eventually.of_forall hU_bd)
      rw [twoSampleMeasure_def, integral_prod _ (by simpa [twoSampleMeasure_def] using hUV_int)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
      change ∫ y, (innerSL ℝ (U x)) (U y) ∂sampleMeasure P_Y n = 0
      rw [(innerSL ℝ (U x)).integral_comp_comm hU_int, hV_mean, _root_.map_zero]
    have hU2_le : ∫ p, ‖U p.1‖ ^ 2 ∂twoSampleMeasure P_X P_Y n n ≤ Mk / (n : ℝ) := by
      rw [integral_twoSample_fst P_X P_Y (nX := n) (nY := n) hU2_meas]
      exact integral_norm_empiricalMeanEmbedding_sub_sq_le H P_X hMk hφ hn
    have hV2_le : ∫ p, ‖U p.2‖ ^ 2 ∂twoSampleMeasure P_X P_Y n n ≤ Mk / (n : ℝ) := by
      rw [integral_twoSample_snd P_X P_Y (nX := n) (nY := n) hU2_meas]
      simpa [U, μ, hmean] using integral_norm_empiricalMeanEmbedding_sub_sq_le H P_Y hMk hφ hn
    have hUVsum : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ ‖U p.1‖ ^ 2 + ‖U p.2‖ ^ 2)
        (twoSampleMeasure P_X P_Y n n) := hU2_int.add hV2_int
    have hv2_exp : ∫ p, v p ^ 2 ∂twoSampleMeasure P_X P_Y n n ≤ 2 * Mk / (n : ℝ) := by
      have hexpand : ∀ p : (Fin n → Z) × (Fin n → Z),
          v p ^ 2 = ‖U p.1‖ ^ 2 + ‖U p.2‖ ^ 2 - 2 * ⟪U p.1, U p.2⟫_ℝ := fun p ↦ by
        rw [hv_eq p, show empiricalMeanEmbedding H p.1 - empiricalMeanEmbedding H p.2 =
          U p.1 - U p.2 by dsimp [U]; abel, norm_sub_sq_real]; ring
      rw [integral_congr_ae (Eventually.of_forall hexpand),
        integral_sub hUVsum (hUV_int.const_mul 2), integral_add hU2_int hV2_int,
        integral_const_mul, hcross0]
      linarith [show 2 * Mk / (n : ℝ) = Mk / (n : ℝ) + Mk / (n : ℝ) by ring]
    have hmean_v : ∫ p, v p ∂twoSampleMeasure P_X P_Y n n ≤ √(2 * Mk / (n : ℝ)) := by
      have hsqrt := Real.sqrt_le_sqrt ((sq_integral_le_integral_sq hv_int hv2_int).trans hv2_exp)
      rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)] at hsqrt
    let ε : ℝ := √(2 * Mk / (n : ℝ)) * √(2 * δ)
    have hsub : {p : (Fin n → Z) × (Fin n → Z) |
          √(2 * Mk / (n : ℝ)) * (1 + √(2 * δ)) < v p} ⊆
        {p | ε < v p - ∫ q, v q ∂twoSampleMeasure P_X P_Y n n} := fun p hp ↦ by
      dsimp only [Set.mem_ofPred_eq] at hp ⊢
      have hexp : √(2 * Mk / (n : ℝ)) * (1 + √(2 * δ)) = √(2 * Mk / (n : ℝ)) + ε := by
        dsimp [ε]; ring
      linarith
    have htail := (measureReal_mono hsub).trans
      (mcdiarmid_twoSample_upper_lt P_X P_Y hv_meas.measurable hbdX hbdY (by positivity : 0 ≤ ε))
    have hexp : -2 * ε ^ 2 / ((n : ℝ) * (2 * √Mk / (n : ℝ)) ^ 2 +
        (n : ℝ) * (2 * √Mk / (n : ℝ)) ^ 2) = -δ := by
      have hε_sq : ε ^ 2 = (2 * Mk / (n : ℝ)) * (2 * δ) := by
        dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hc_sum : (n : ℝ) * (2 * √Mk / (n : ℝ)) ^ 2 + (n : ℝ) * (2 * √Mk / (n : ℝ)) ^ 2 =
          8 * Mk / (n : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hMk0]; field_simp [hnR.ne']; ring
      rw [hε_sq, hc_sum]; field_simp [hnR.ne', hMk_pos.ne']; ring
    rwa [hexp] at htail

/-- Balanced `H₀` exponential tail for `‖n⁻¹ ∑ (φ(X_i) - φ(Y_i))‖`
(Lemma `lemma_norm_Z_bar`, line 971). -/
theorem lemma_norm_Z_bar {Z : Type*} (H : Type*) [MeasurableSpace Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] (P : Measure Z)
    [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (twoSampleMeasure P P n n).real
        {p | √(2 * Mk / (n : ℝ)) * (1 + √(2 * δ)) <
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (featureMap H (p.1 i) - featureMap H (p.2 i))‖} ≤
      Real.exp (-δ) :=
  lemma_norm_Z_bar_of_meanEmbedding_eq H P P hMk hφ rfl hn hδ

end NormZBar

/-! ### 5. Centered Covariance Operator Concentration -/

section CenteredCovOp

private lemma covOp_eq_nonCenteredCovOp_sub_outerSq {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) :
    covOp H P = nonCenteredCovOp H P - outerSq (meanEmbedding H P) := by
  let μ := meanEmbedding H P
  let rankL : H →L[ℝ] TauCeti.HilbertSchmidtOp ℝ H H := LinearMap.mkContinuous
    { toFun := fun f ↦ rankOneTensor f μ
      map_add' := fun f₁ f₂ ↦ by ext h; simp [Carrier.toContinuousLinearMap_add, smul_add]
      map_smul' := fun c f ↦ by
        ext h; simp [Carrier.toContinuousLinearMap_smul, smul_comm c] }
    ‖μ‖ (fun f ↦ by change ‖rankOneTensor f μ‖ ≤ ‖μ‖ * ‖f‖; rw [norm_rankOneTensor, mul_comm])
  let rankR : H →L[ℝ] TauCeti.HilbertSchmidtOp ℝ H H := LinearMap.mkContinuous
    { toFun := fun g ↦ rankOneTensor μ g
      map_add' := fun g₁ g₂ ↦ by
        ext h; simp [Carrier.toContinuousLinearMap_add, inner_add_left, add_smul]
      map_smul' := fun c g ↦ by
        ext h; simp [Carrier.toContinuousLinearMap_smul, inner_smul_left, smul_smul] }
    ‖μ‖ (fun g ↦ by change ‖rankOneTensor μ g‖ ≤ ‖μ‖ * ‖g‖; rw [norm_rankOneTensor])
  have hint_φ : Integrable (featureMap H) P := integrable_featureMap H P hMk hφ
  have hint_nc : Integrable (fun z ↦ outerSq (featureMap H z)) P :=
    Integrable.of_bound (continuous_outerSq.comp_stronglyMeasurable hφ).aestronglyMeasurable Mk
      (Eventually.of_forall fun z ↦ norm_outerSq_featureMap_le hMk z)
  have hint_L : Integrable (fun z ↦ rankOneTensor (featureMap H z) μ) P :=
    rankL.integrable_comp hint_φ
  have hint_R : Integrable (fun z ↦ rankOneTensor μ (featureMap H z)) P :=
    rankR.integrable_comp hint_φ
  have hsub1 : Integrable (fun z ↦ outerSq (featureMap H z) -
      rankOneTensor (featureMap H z) μ) P := hint_nc.sub hint_L
  have hsub2 : Integrable (fun z ↦ outerSq (featureMap H z) -
      rankOneTensor (featureMap H z) μ - rankOneTensor μ (featureMap H z)) P := hsub1.sub hint_R
  have hL : ∫ z, rankOneTensor (featureMap H z) μ ∂P = outerSq μ := by
    have hcomm := rankL.integral_comp_comm hint_φ; rw [← meanEmbedding_def] at hcomm
    exact hcomm.trans (rankOneTensor_self μ)
  have hR : ∫ z, rankOneTensor μ (featureMap H z) ∂P = outerSq μ := by
    have hcomm := rankR.integral_comp_comm hint_φ; rw [← meanEmbedding_def] at hcomm
    exact hcomm.trans (rankOneTensor_self μ)
  rw [covOp_def, nonCenteredCovOp_def,
    integral_congr_ae (Eventually.of_forall fun z ↦ outerSq_sub (featureMap H z) μ),
    integral_add hsub2 (integrable_const _), integral_sub hsub1 hint_R,
    integral_sub hint_nc hint_L, hL, hR, integral_const, probReal_univ, one_smul]
  abel

private lemma empiricalCovOp_eq_nonCentered_sub_outerSq {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Z) :
    empiricalCovOp H X =
      empiricalNonCenteredCovOp H X - outerSq (empiricalMeanEmbedding H X) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let μ := empiricalMeanEmbedding H X
  have hsum_φ : ∑ i : Fin n, featureMap H (X i) = (n : ℝ) • μ := by
    dsimp [μ]; rw [empiricalMeanEmbedding_def, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have hsum_eq : ∑ i : Fin n, outerSq (featureMap H (X i) - μ) =
      (∑ i : Fin n, outerSq (featureMap H (X i))) -
        rankOneTensor (∑ i : Fin n, featureMap H (X i)) μ -
        rankOneTensor μ (∑ i : Fin n, featureMap H (X i)) + n • outerSq μ := by
    simp_rw [outerSq_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← rankOneTensor_sum_left, ← rankOneTensor_sum_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
  have hL : rankOneTensor ((n : ℝ) • μ) μ = (n : ℝ) • outerSq μ := by
    ext h; simp [Carrier.toContinuousLinearMap_smul, smul_comm (n : ℝ)]
  have hR : rankOneTensor μ ((n : ℝ) • μ) = (n : ℝ) • outerSq μ := by
    ext h; simp [Carrier.toContinuousLinearMap_smul, inner_smul_left, smul_smul]
  rw [empiricalCovOp_def, hsum_eq, hsum_φ, ← Nat.cast_smul_eq_nsmul ℝ, hL, hR, smul_add,
    smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hn_ne, one_smul,
    ← empiricalNonCenteredCovOp_def]
  abel

private lemma empiricalCovOp_leaveOneOut_decomp {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → Z) (i : Fin n) :
    empiricalCovOp H X =
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, outerSq (featureMap H (X j) -
        (((n : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.erase i, featureMap H (X k))) +
        (((n : ℝ) - 1) / (n : ℝ) ^ 2) • outerSq (featureMap H (X i) -
          (((n : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.erase i, featureMap H (X k))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  let g : Fin n → H := fun j ↦ featureMap H (X j)
  let μ₀ : H := ((n : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.erase i, g k
  let μ : H := empiricalMeanEmbedding H X
  let d : H := g i - μ₀
  have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, g j = ((n : ℝ) - 1) • μ₀ := by
    dsimp [μ₀, g]; rw [smul_smul, mul_inv_cancel₀ hn1_ne, one_smul]
  have hμ_sub : μ - μ₀ = (n : ℝ)⁻¹ • d := by
    have hn_mul : (n : ℝ) • μ = g i + ((n : ℝ) - 1) • μ₀ := by
      dsimp [μ]; rw [empiricalMeanEmbedding_def, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul,
        ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i), hsum_erase]
    have hnd : (n : ℝ) • (μ - μ₀) = d := by
      rw [smul_sub, hn_mul]; dsimp [d]; rw [sub_smul, one_smul]; abel
    rw [← hnd, smul_smul, inv_mul_cancel₀ hnR.ne', one_smul]
  have hi_term : outerSq (g i - μ) = (((n : ℝ) - 1) / (n : ℝ)) ^ 2 • outerSq d := by
    have hcoeff : 1 - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hnR.ne']
    have hgi : g i - μ = (((n : ℝ) - 1) / (n : ℝ)) • d := by
      rw [show g i - μ = d - (μ - μ₀) by dsimp [d]; abel, hμ_sub, ← hcoeff, sub_smul, one_smul]
    rw [hgi, outerSq_smul]
  have herase_zero : ∑ j ∈ Finset.univ.erase i, (g j - μ₀) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_erase, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard,
      sub_self]
  have herase_sum : ∑ j ∈ Finset.univ.erase i, outerSq (g j - μ) =
      ∑ j ∈ Finset.univ.erase i, outerSq (g j - μ₀) +
        (((n : ℝ) - 1) / (n : ℝ) ^ 2) • outerSq d := by
    have hpt : ∀ j ∈ Finset.univ.erase i, outerSq (g j - μ) =
        outerSq (g j - μ₀) - rankOneTensor (g j - μ₀) ((n : ℝ)⁻¹ • d) -
          rankOneTensor ((n : ℝ)⁻¹ • d) (g j - μ₀) + outerSq ((n : ℝ)⁻¹ • d) := fun j _ ↦ by
      rw [show g j - μ = (g j - μ₀) - (n : ℝ)⁻¹ • d by rw [← hμ_sub]; abel]; exact outerSq_sub _ _
    have hzero_L : rankOneTensor (0 : H) ((n : ℝ)⁻¹ • d) = 0 := by
      ext h; simp [Carrier.toContinuousLinearMap_zero]
    have hzero_R : rankOneTensor ((n : ℝ)⁻¹ • d) (0 : H) = 0 := by
      ext h; simp [Carrier.toContinuousLinearMap_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← rankOneTensor_sum_left, ← rankOneTensor_sum_right, herase_zero,
      hzero_L, hzero_R, sub_zero, sub_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard,
      outerSq_smul, smul_smul]
    congr 2; ring
  have hfull : ∑ j : Fin n, outerSq (g j - μ) =
      ∑ j ∈ Finset.univ.erase i, outerSq (g j - μ₀) +
        ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 + ((n : ℝ) - 1) / (n : ℝ) ^ 2) • outerSq d := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ outerSq (g j - μ)) (Finset.mem_univ i),
      hi_term, herase_sum, add_smul]
    abel
  rw [empiricalCovOp_def]
  change (n : ℝ)⁻¹ • ∑ j : Fin n, outerSq (g j - μ) = _
  rw [hfull, smul_add, smul_smul]; congr 2; field_simp [hnR.ne']; ring

private lemma empiricalCovOp_bd {Z H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (hMk_pos : 0 < Mk) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin n) (X X' : Fin n → Z) (hXX' : ∀ j, j ≠ i → X j = X' j) :
    ‖empiricalCovOp H X - empiricalCovOp H X'‖ ≤ 6 * Mk / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let μ₀ : H := ((n : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i, featureMap H (X j)
  have hμ₀_eq : μ₀ = ((n : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i, featureMap H (X' j) := by
    dsimp [μ₀]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hXX' j (Finset.mem_erase.mp hj).1]
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, outerSq (featureMap H (X j) - μ₀) =
      ∑ j ∈ Finset.univ.erase i, outerSq (featureMap H (X' j) - μ₀) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hXX' j (Finset.mem_erase.mp hj).1]
  have hdecompX := empiricalCovOp_leaveOneOut_decomp (H := H) hn X i
  have hdecompX' : empiricalCovOp H X' =
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, outerSq (featureMap H (X j) - μ₀) +
        (((n : ℝ) - 1) / (n : ℝ) ^ 2) • outerSq (featureMap H (X' i) - μ₀) := by
    simpa only [← hμ₀_eq, ← hsum_eq] using empiricalCovOp_leaveOneOut_decomp (H := H) hn X' i
  let u := featureMap H (X i)
  let v := featureMap H (X' i)
  have hdiff : empiricalCovOp H X - empiricalCovOp H X' =
      (((n : ℝ) - 1) / (n : ℝ) ^ 2) • (outerSq (u - μ₀) - outerSq (v - μ₀)) := by
    rw [hdecompX, hdecompX', add_sub_add_left_eq_sub, ← smul_sub]
  have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hμ₀_norm : ‖μ₀‖ ≤ √Mk := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    dsimp [μ₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1_pos.le)]
    calc ((n : ℝ) - 1)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, featureMap H (X j)‖
        ≤ ((n : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖featureMap H (X j)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn1_pos.le)
      _ ≤ ((n : ℝ) - 1)⁻¹ * ∑ _ ∈ Finset.univ.erase i, √Mk :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              norm_featureMap_le_sqrt H hMk (X j)) (inv_nonneg.mpr hn1_pos.le)
      _ = √Mk := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hn1_pos.ne']
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≤ 4 * Mk := by
    have h1 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have h2 : ‖u‖ ^ 2 ≤ Mk := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_featureMap_le_sqrt H hMk (X i)) 2).trans_eq (Real.sq_sqrt hMk_pos.le)
    have h3 : ‖v‖ ^ 2 ≤ Mk := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_featureMap_le_sqrt H hMk (X' i)) 2).trans_eq (Real.sq_sqrt hMk_pos.le)
    linarith
  have hsqrt_pos : 0 < √Mk := Real.sqrt_pos.mpr hMk_pos
  let c : ℝ := ‖u + v‖ / (2 * √Mk)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).mpr ((norm_add_le u v).trans (by
    linarith [norm_featureMap_le_sqrt H hMk (X i), norm_featureMap_le_sqrt H hMk (X' i)]))
  have huv_eq : ‖u + v‖ = 2 * √Mk * c := by dsimp [c]; field_simp [hsqrt_pos.ne']
  have hsub_sq : ‖u - v‖ ^ 2 ≤ 4 * Mk * (1 - c ^ 2) := by
    have hsq : ‖u + v‖ ^ 2 = 4 * Mk * c ^ 2 := by
      rw [huv_eq, mul_pow, mul_pow, Real.sq_sqrt hMk_pos.le]; ring
    linarith
  have hsum_sq : ‖u + v - 2 • μ₀‖ ^ 2 ≤ 4 * Mk * (c + 1) ^ 2 := by
    have hsum_le : ‖u + v - 2 • μ₀‖ ≤ 2 * √Mk * (c + 1) := by
      calc ‖u + v - 2 • μ₀‖ ≤ ‖u + v‖ + ‖(2 : ℝ) • μ₀‖ := by
              rw [← Nat.cast_smul_eq_nsmul ℝ 2 μ₀]; exact norm_sub_le _ _
        _ = 2 * √Mk * c + 2 * ‖μ₀‖ := by
              rw [huv_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ 2 * √Mk * (c + 1) := by linarith
    calc ‖u + v - 2 • μ₀‖ ^ 2 ≤ (2 * √Mk * (c + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ = 4 * Mk * (c + 1) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hMk_pos.le]; ring
  have hprod_le : ‖u - v‖ * ‖u + v - 2 • μ₀‖ ≤ 6 * Mk := by
    have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hpoly : (1 - c ^ 2) * (c + 1) ^ 2 ≤ 9 / 4 := by
      nlinarith [sq_nonneg (c ^ 2 + c - 1 / 2), sub_nonneg.mpr hc1]
    have hprod_sq : (‖u - v‖ * ‖u + v - 2 • μ₀‖) ^ 2 ≤ (6 * Mk) ^ 2 := by
      calc (‖u - v‖ * ‖u + v - 2 • μ₀‖) ^ 2 = ‖u - v‖ ^ 2 * ‖u + v - 2 • μ₀‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (4 * Mk * (1 - c ^ 2)) * (4 * Mk * (c + 1) ^ 2) :=
              mul_le_mul hsub_sq hsum_sq (sq_nonneg _) (mul_nonneg (by positivity) h1mc2)
        _ = 16 * Mk ^ 2 * ((1 - c ^ 2) * (c + 1) ^ 2) := by ring
        _ ≤ 16 * Mk ^ 2 * (9 / 4) := by gcongr
        _ = (6 * Mk) ^ 2 := by ring
    have hsqrt := Real.sqrt_le_sqrt hprod_sq
    rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_sq (by positivity)] at hsqrt
  have houter_le : ‖outerSq (u - μ₀) - outerSq (v - μ₀)‖ ≤ 6 * Mk := by
    have h1 := norm_outerSq_sub_outerSq_le (u - μ₀) (v - μ₀)
    rw [show (u - μ₀) - (v - μ₀) = u - v by abel,
      show (u - μ₀) + (v - μ₀) = u + v - 2 • μ₀ by rw [two_smul]; abel] at h1
    exact h1.trans hprod_le
  have hcoeff_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  rw [hdiff, norm_smul, Real.norm_of_nonneg hcoeff_nn]
  calc (((n : ℝ) - 1) / (n : ℝ) ^ 2) * ‖outerSq (u - μ₀) - outerSq (v - μ₀)‖
      ≤ (((n : ℝ) - 1) / (n : ℝ) ^ 2) * (6 * Mk) := mul_le_mul_of_nonneg_left houter_le hcoeff_nn
    _ ≤ ((n : ℝ) / (n : ℝ) ^ 2) * (6 * Mk) := by gcongr; linarith
    _ = 6 * Mk / (n : ℝ) := by field_simp [hnR.ne']

/-- **Centered covariance operator exponential concentration inequality**
(Lemma `Blanchard_centered_C`, line 1084), proved directly via McDiarmid's inequality on the
empirical centered covariance operator with exact `exp (-δ)` upper tail and without assuming
`HasSimpleEigenvalues`. -/
theorem blanchard_centered_covOp_tail {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (sampleMeasure P n).real
        {X | (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < ‖empiricalCovOp H X - covOp H P‖} ≤
      Real.exp (-δ) := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases eq_or_lt_of_le hMk0 with rfl | hMk_pos
  · have hzero := featureMap_eq_zero_of_mk_zero (H := H) hMk
    exact (measureReal_mono (s₂ := ∅) fun X hX ↦ by
      simp [empiricalCovOp_def, empiricalMeanEmbedding_def, covOp_def, meanEmbedding_def, hzero]
        at hX).trans (by rw [measureReal_empty]; exact Real.exp_nonneg _)
  · rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · have hcov_le : ‖covOp H P‖ ≤ 4 * Mk := by
        rw [covOp_def]
        refine (norm_integral_le_of_norm_le_const (C := 4 * Mk) (Eventually.of_forall fun z ↦ ?_)
          ).trans (by simp)
        rw [norm_outerSq]
        have h1 : ‖featureMap H z - meanEmbedding H P‖ ≤ 2 * √Mk := (norm_sub_le _ _).trans
          (by linarith [norm_featureMap_le_sqrt H hMk z, norm_meanEmbedding_le_sqrt H P hMk])
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt hMk0]; ring)
      refine (measureReal_mono (s₂ := ∅) fun X hX ↦ ?_).trans
        (by rw [measureReal_empty]; exact Real.exp_nonneg _)
      have hemp0 : empiricalCovOp H X = 0 := by
        simp [empiricalCovOp_def, empiricalMeanEmbedding_def]
      have hsqrt_pos : 0 < √(δ / 2) := Real.sqrt_pos.mpr (by positivity)
      simp only [Set.mem_ofPred_eq, hemp0, zero_sub, norm_neg, Nat.cast_one, Real.sqrt_one,
        div_one] at hX
      exact absurd hX (by nlinarith)
    · have hnR : (0 : ℝ) < (n : ℝ) := by positivity
      let f : (Fin n → Z) → ℝ := fun X ↦ ‖empiricalCovOp H X - covOp H P‖
      have hf_meas : StronglyMeasurable f :=
        ((stronglyMeasurable_empiricalCovOp (H := H) hφ n).fun_sub stronglyMeasurable_const).norm
      have hbd : HasBoundedDifferences f (fun _ : Fin n ↦ 6 * Mk / (n : ℝ)) := by
        rw [hasBoundedDifferences_iff]; intro i X X' hXX'
        calc |f X - f X'|
            ≤ ‖(empiricalCovOp H X - covOp H P) - (empiricalCovOp H X' - covOp H P)‖ :=
                abs_norm_sub_norm_le _ _
          _ = ‖empiricalCovOp H X - empiricalCovOp H X'‖ := by congr 1; abel
          _ ≤ 6 * Mk / (n : ℝ) := empiricalCovOp_bd hMk hMk_pos hn2 i X X' hXX'
      let ψ : Z → TauCeti.HilbertSchmidtOp ℝ H H := fun z ↦ outerSq (featureMap H z)
      have hψ_meas : StronglyMeasurable ψ := continuous_outerSq.comp_stronglyMeasurable hφ
      have hψ_bd : ∀ z, ‖ψ z‖ ≤ Mk := fun z ↦ norm_outerSq_featureMap_le hMk z
      let g1 : (Fin n → Z) → ℝ := fun X ↦ ‖empiricalNonCenteredCovOp H X - nonCenteredCovOp H P‖
      let g2 : (Fin n → Z) → ℝ := fun X ↦ ‖empiricalMeanEmbedding H X - meanEmbedding H P‖
      have hg1_meas : StronglyMeasurable g1 := by
        have hnc : StronglyMeasurable (empiricalNonCenteredCovOp H (Z := Z) (n := n)) := by
          rw [show (empiricalNonCenteredCovOp H (Z := Z) (n := n)) =
              fun X ↦ (n : ℝ)⁻¹ • ∑ i, outerSq (featureMap H (X i)) from
            funext (empiricalNonCenteredCovOp_def H)]
          exact stronglyMeasurable_empiricalAvg hψ_meas n
        exact (hnc.fun_sub stronglyMeasurable_const).norm
      have hg2_meas : StronglyMeasurable g2 :=
        ((stronglyMeasurable_empiricalMeanEmbedding (H := H) hφ n).fun_sub
          stronglyMeasurable_const).norm
      have hg1_bd : ∀ X, |g1 X| ≤ 2 * Mk := fun X ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        have hX : ‖empiricalNonCenteredCovOp H X‖ ≤ Mk := by
          rw [empiricalNonCenteredCovOp_def]; exact norm_empiricalAvg_le hMk0 hψ_bd X
        have hP : ‖nonCenteredCovOp H P‖ ≤ Mk := by
          rw [nonCenteredCovOp_def]
          exact (norm_integral_le_of_norm_le_const (C := Mk)
            (Eventually.of_forall hψ_bd)).trans (by simp)
        exact (norm_sub_le _ _).trans (by linarith)
      have hg2_bd : ∀ X, |g2 X| ≤ 2 * √Mk := fun X ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans
          (by linarith [norm_empiricalMeanEmbedding_le hMk X, norm_meanEmbedding_le_sqrt H P hMk])
      have hg1_int := integrable_real_of_abs_le (μ := sampleMeasure P n) hg1_meas (2 * Mk) hg1_bd
      have hg2_int := integrable_real_of_abs_le (μ := sampleMeasure P n) hg2_meas (2 * √Mk) hg2_bd
      have hpt : ∀ X : Fin n → Z, f X ≤ g1 X + (2 * √Mk) * g2 X := fun X ↦ by
        rw [show f X = ‖(empiricalNonCenteredCovOp H X - nonCenteredCovOp H P) -
            (outerSq (empiricalMeanEmbedding H X) - outerSq (meanEmbedding H P))‖ by
          dsimp [f]
          rw [empiricalCovOp_eq_nonCentered_sub_outerSq hn X,
            covOp_eq_nonCenteredCovOp_sub_outerSq P hMk hφ]
          congr 1; abel]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        calc ‖outerSq (empiricalMeanEmbedding H X) - outerSq (meanEmbedding H P)‖
            ≤ g2 X * ‖empiricalMeanEmbedding H X + meanEmbedding H P‖ :=
                norm_outerSq_sub_outerSq_le _ _
          _ ≤ g2 X * (2 * √Mk) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by
              linarith [norm_empiricalMeanEmbedding_le hMk X,
                norm_meanEmbedding_le_sqrt H P hMk])) (norm_nonneg _)
          _ = (2 * √Mk) * g2 X := mul_comm _ _
      have hf_int := integrable_real_of_abs_le (μ := sampleMeasure P n) hf_meas (6 * Mk) fun X ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        have h1 : g1 X ≤ 2 * Mk := (le_abs_self _).trans (hg1_bd X)
        have h2 : g2 X ≤ 2 * √Mk := (le_abs_self _).trans (hg2_bd X)
        have hsq : (2 * √Mk) * (2 * √Mk) = 4 * Mk := by
          calc (2 * √Mk) * (2 * √Mk) = 4 * (√Mk) ^ 2 := by ring
            _ = 4 * Mk := by rw [Real.sq_sqrt hMk0]
        nlinarith [hpt X, Real.sqrt_nonneg Mk]
      have hg1_exp : ∫ X, g1 X ∂sampleMeasure P n ≤ Mk / √(n : ℝ) := by
        simpa [g1, empiricalNonCenteredCovOp_def, nonCenteredCovOp_def, ψ] using
          integral_norm_empiricalAvg_sub_le P hψ_meas hMk0 hψ_bd hn
      have hg2_exp : ∫ X, g2 X ∂sampleMeasure P n ≤ √(Mk / (n : ℝ)) :=
        integral_norm_empiricalMeanEmbedding_sub_le H P hMk hφ hn
      have hmean_f : ∫ X, f X ∂sampleMeasure P n ≤ 6 * Mk / √(n : ℝ) := by
        have hint_sum : ∫ X, f X ∂sampleMeasure P n ≤
            (∫ X, g1 X ∂sampleMeasure P n) + (2 * √Mk) * ∫ X, g2 X ∂sampleMeasure P n := by
          rw [← integral_const_mul, ← integral_add hg1_int (hg2_int.const_mul (2 * √Mk))]
          exact integral_mono hf_int (hg1_int.add (hg2_int.const_mul (2 * √Mk))) hpt
        have h2mk : (2 * √Mk) * √(Mk / (n : ℝ)) = 2 * Mk / √(n : ℝ) := by
          rw [Real.sqrt_div hMk0]
          calc (2 * √Mk) * (√Mk / √(n : ℝ)) = 2 * (√Mk) ^ 2 / √(n : ℝ) := by ring
            _ = 2 * Mk / √(n : ℝ) := by rw [Real.sq_sqrt hMk0]
        have h3 : ∫ X, f X ∂sampleMeasure P n ≤ 3 * (Mk / √(n : ℝ)) :=
          (hint_sum.trans (add_le_add hg1_exp (mul_le_mul_of_nonneg_left hg2_exp
            (by positivity)))).trans_eq (by rw [h2mk]; ring)
        have hnn : 0 ≤ Mk / √(n : ℝ) := by positivity
        rw [mul_div_assoc]; linarith
      let ε : ℝ := (6 * Mk / √(n : ℝ)) * √(δ / 2)
      have hsub : {X : Fin n → Z | (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < f X} ⊆
          {X | ε < f X - ∫ X', f X' ∂sampleMeasure P n} := fun X hX ↦ by
        dsimp only [Set.mem_ofPred_eq] at hX ⊢
        have hexp : (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) = 6 * Mk / √(n : ℝ) + ε := by
          dsimp [ε]; ring
        linarith
      have htail := mcdiarmid_upper_tail (fun _ : Fin n ↦ P) hf_meas.measurable hbd
        (by positivity : 0 < ε)
      rw [← sampleMeasure_def] at htail
      have hbound := (measureReal_mono hsub).trans htail
      have hexp : -2 * ε ^ 2 / (∑ _ : Fin n, (6 * Mk / (n : ℝ)) ^ 2) = -δ := by
        have hε_sq : ε ^ 2 = (36 * Mk ^ 2 / (n : ℝ)) * (δ / 2) := by
          dsimp [ε]
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
            Real.sq_sqrt (by positivity)]
          ring
        have hc_sum : (∑ _ : Fin n, (6 * Mk / (n : ℝ)) ^ 2) = 36 * Mk ^ 2 / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            mul_pow]
          field_simp [hnR.ne']; ring
        rw [hε_sq, hc_sum]; field_simp [hnR.ne', hMk_pos.ne']
      rwa [hexp] at hbound

/-- Complement (high-probability) form of `blanchard_centered_covOp_tail`. -/
theorem blanchard_centered_covOp_tail_compl {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - Real.exp (-δ) ≤
      (sampleMeasure P n).real
        {X | ‖empiricalCovOp H X - covOp H P‖ ≤ (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2))} := by
  have hs_meas : MeasurableSet {X : Fin n → Z |
      (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < ‖empiricalCovOp H X - covOp H P‖} :=
    measurableSet_lt measurable_const ((stronglyMeasurable_empiricalCovOp (H := H) hφ n).fun_sub
      stronglyMeasurable_const).norm.measurable
  have hcompl : {X : Fin n → Z |
      ‖empiricalCovOp H X - covOp H P‖ ≤ (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2))} =
      {X : Fin n → Z |
        (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < ‖empiricalCovOp H X - covOp H P‖}ᶜ := by
    ext X; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hs_meas]
  linarith [blanchard_centered_covOp_tail H P hMk hφ hn hδ]

end CenteredCovOp

/-! ### 6. Within-Group Covariance Concentration -/

section WithinGroupCovOp

/-- General two-sample concentration inequality for `empiricalWithinGroupCovOp`
(Corollary `Blanchard_for_SigmaW`, line 1147). -/
theorem blanchard_withinGroupCovOp_tail {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    {nX nY : ℕ} (hnX : 0 < nX) (hnY : 0 < nY) {δ : ℝ} (hδ : 0 < δ) :
    (twoSampleMeasure P_X P_Y nX nY).real
        {p | 6 * Mk * (1 + √(δ / 2)) *
              ((√(nX : ℝ) + √(nY : ℝ)) / ((nX : ℝ) + (nY : ℝ))) <
            ‖empiricalWithinGroupCovOp H p.1 p.2 -
              withinGroupCovOp H ((nY : ℝ) / ((nX : ℝ) + (nY : ℝ))) P_X P_Y‖} ≤
      2 * Real.exp (-δ) := by
  have hnX_pos : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr hnX
  have hnY_pos : (0 : ℝ) < (nY : ℝ) := Nat.cast_pos.mpr hnY
  have hden_pos : (0 : ℝ) < (nX : ℝ) + (nY : ℝ) := by positivity
  let pX : ℝ := (nX : ℝ) / ((nX : ℝ) + (nY : ℝ))
  let pY : ℝ := (nY : ℝ) / ((nX : ℝ) + (nY : ℝ))
  have hpX_pos : 0 < pX := div_pos hnX_pos hden_pos
  have hpY_pos : 0 < pY := div_pos hnY_pos hden_pos
  have hp_one : 1 - pY = pX := by dsimp [pX, pY]; field_simp [hden_pos.ne']; ring
  let E_X : Set (Fin nX → Z) :=
    {x | (6 * Mk / √(nX : ℝ)) * (1 + √(δ / 2)) < ‖empiricalCovOp H x - covOp H P_X‖}
  let E_Y : Set (Fin nY → Z) :=
    {y | (6 * Mk / √(nY : ℝ)) * (1 + √(δ / 2)) < ‖empiricalCovOp H y - covOp H P_Y‖}
  have hEX_meas : MeasurableSet E_X := measurableSet_lt measurable_const
    ((stronglyMeasurable_empiricalCovOp (H := H) hφ nX).fun_sub
      stronglyMeasurable_const).norm.measurable
  have hEY_meas : MeasurableSet E_Y := measurableSet_lt measurable_const
    ((stronglyMeasurable_empiricalCovOp (H := H) hφ nY).fun_sub
      stronglyMeasurable_const).norm.measurable
  have hsub : {p : (Fin nX → Z) × (Fin nY → Z) |
        6 * Mk * (1 + √(δ / 2)) * ((√(nX : ℝ) + √(nY : ℝ)) / ((nX : ℝ) + (nY : ℝ))) <
          ‖empiricalWithinGroupCovOp H p.1 p.2 - withinGroupCovOp H pY P_X P_Y‖} ⊆
      (Prod.fst ⁻¹' E_X) ∪ (Prod.snd ⁻¹' E_Y) := by
    intro ⟨x, y⟩ hmem; dsimp only [Set.mem_ofPred_eq] at hmem
    have htri : ‖empiricalWithinGroupCovOp H x y - withinGroupCovOp H pY P_X P_Y‖ ≤
        pX * ‖empiricalCovOp H x - covOp H P_X‖ + pY * ‖empiricalCovOp H y - covOp H P_Y‖ := by
      rw [show empiricalWithinGroupCovOp H x y - withinGroupCovOp H pY P_X P_Y =
          pX • (empiricalCovOp H x - covOp H P_X) + pY • (empiricalCovOp H y - covOp H P_Y) by
        rw [empiricalWithinGroupCovOp_def, withinGroupCovOp_def, hp_one]
        dsimp [pX, pY]; rw [smul_sub, smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hpX_pos.le, Real.norm_of_nonneg hpY_pos.le]
    have hsplit : 6 * Mk * (1 + √(δ / 2)) *
          ((√(nX : ℝ) + √(nY : ℝ)) / ((nX : ℝ) + (nY : ℝ))) =
        pX * ((6 * Mk / √(nX : ℝ)) * (1 + √(δ / 2))) +
          pY * ((6 * Mk / √(nY : ℝ)) * (1 + √(δ / 2))) := by
      have hsqX : (nX : ℝ) / √(nX : ℝ) = √(nX : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hnX_pos).ne', Real.mul_self_sqrt hnX_pos.le]
      have hsqY : (nY : ℝ) / √(nY : ℝ) = √(nY : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hnY_pos).ne', Real.mul_self_sqrt hnY_pos.le]
      dsimp [pX, pY]
      calc 6 * Mk * (1 + √(δ / 2)) * ((√(nX : ℝ) + √(nY : ℝ)) / ((nX : ℝ) + (nY : ℝ)))
          = 6 * Mk * (1 + √(δ / 2)) * ((nX : ℝ) / √(nX : ℝ) + (nY : ℝ) / √(nY : ℝ)) /
              ((nX : ℝ) + (nY : ℝ)) := by rw [hsqX, hsqY]; ring
        _ = ((nX : ℝ) / ((nX : ℝ) + (nY : ℝ))) * ((6 * Mk / √(nX : ℝ)) * (1 + √(δ / 2))) +
            ((nY : ℝ) / ((nX : ℝ) + (nY : ℝ))) * ((6 * Mk / √(nY : ℝ)) * (1 + √(δ / 2))) := by
              ring
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, E_X, E_Y, Set.mem_ofPred_eq, not_or, not_lt]
      at hnot
    have hsum_le : pX * ‖empiricalCovOp H x - covOp H P_X‖ +
        pY * ‖empiricalCovOp H y - covOp H P_Y‖ ≤
        6 * Mk * (1 + √(δ / 2)) * ((√(nX : ℝ) + √(nY : ℝ)) / ((nX : ℝ) + (nY : ℝ))) := by
      rw [hsplit]; exact add_le_add (mul_le_mul_of_nonneg_left hnot.1 hpX_pos.le)
        (mul_le_mul_of_nonneg_left hnot.2 hpY_pos.le)
    linarith
  have hfst : (twoSampleMeasure P_X P_Y nX nY).real (Prod.fst ⁻¹' E_X) =
      (sampleMeasure P_X nX).real E_X := by
    rw [twoSampleMeasure_def]
    exact (measurePreserving_fst (μ := sampleMeasure P_X nX)
      (ν := sampleMeasure P_Y nY)).measureReal_preimage hEX_meas.nullMeasurableSet
  have hsnd : (twoSampleMeasure P_X P_Y nX nY).real (Prod.snd ⁻¹' E_Y) =
      (sampleMeasure P_Y nY).real E_Y := by
    rw [twoSampleMeasure_def]
    exact (measurePreserving_snd (μ := sampleMeasure P_X nX)
      (ν := sampleMeasure P_Y nY)).measureReal_preimage hEY_meas.nullMeasurableSet
  calc (twoSampleMeasure P_X P_Y nX nY).real _
      ≤ (twoSampleMeasure P_X P_Y nX nY).real ((Prod.fst ⁻¹' E_X) ∪ (Prod.snd ⁻¹' E_Y)) :=
          measureReal_mono hsub
    _ ≤ (twoSampleMeasure P_X P_Y nX nY).real (Prod.fst ⁻¹' E_X) +
          (twoSampleMeasure P_X P_Y nX nY).real (Prod.snd ⁻¹' E_Y) := measureReal_union_le _ _
    _ = (sampleMeasure P_X nX).real E_X + (sampleMeasure P_Y nY).real E_Y := by rw [hfst, hsnd]
    _ ≤ Real.exp (-δ) + Real.exp (-δ) :=
          add_le_add (blanchard_centered_covOp_tail H P_X hMk hφ hnX hδ)
            (blanchard_centered_covOp_tail H P_Y hMk hφ hnY hδ)
    _ = 2 * Real.exp (-δ) := by ring

/-- Homoscedastic (`Σ_X = Σ_Y`) form of `blanchard_withinGroupCovOp_tail` for any weight `p`
(Corollary `Blanchard_for_SigmaW`). -/
theorem blanchard_withinGroupCovOp_tail_of_covOp_eq {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P_X P_Y : Measure Z) [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (hφ : StronglyMeasurable (featureMap H))
    (hcov : covOp H P_X = covOp H P_Y) (p : ℝ) {nX nY : ℕ} (hnX : 0 < nX) (hnY : 0 < nY)
    {δ : ℝ} (hδ : 0 < δ) :
    (twoSampleMeasure P_X P_Y nX nY).real
        {q | 6 * Mk * (1 + √(δ / 2)) *
              ((√(nX : ℝ) + √(nY : ℝ)) / ((nX : ℝ) + (nY : ℝ))) <
            ‖empiricalWithinGroupCovOp H q.1 q.2 - withinGroupCovOp H p P_X P_Y‖} ≤
      2 * Real.exp (-δ) := by
  have heq : withinGroupCovOp H p P_X P_Y =
      withinGroupCovOp H ((nY : ℝ) / ((nX : ℝ) + (nY : ℝ))) P_X P_Y := by
    rw [withinGroupCovOp_of_covOp_eq H p hcov,
      withinGroupCovOp_of_covOp_eq H ((nY : ℝ) / ((nX : ℝ) + (nY : ℝ))) hcov]
  simpa only [heq] using blanchard_withinGroupCovOp_tail H P_X P_Y hMk hφ hnX hnY hδ

/-- Balanced (`n_X = n_Y = n`, `P_X = P_Y = P`) within-group covariance concentration bound
(event `E_2` in Theorem `the_theorem`, line 720). -/
theorem blanchard_withinGroupCovOp_balanced_tail {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (twoSampleMeasure P P n n).real
        {p | (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) <
          ‖empiricalWithinGroupCovOp H p.1 p.2 - covOp H P‖} ≤
      2 * Real.exp (-δ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : √(n : ℝ) / (n : ℝ) = (√(n : ℝ))⁻¹ := by
    calc √(n : ℝ) / (n : ℝ) = √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by
            rw [Real.mul_self_sqrt hnR.le]
      _ = (√(n : ℝ))⁻¹ := by field_simp [(Real.sqrt_pos.mpr hnR).ne']
  have hcoeff : 6 * Mk * (1 + √(δ / 2)) * ((√(n : ℝ) + √(n : ℝ)) / ((n : ℝ) + (n : ℝ))) =
      (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) := by
    calc 6 * Mk * (1 + √(δ / 2)) * ((√(n : ℝ) + √(n : ℝ)) / ((n : ℝ) + (n : ℝ)))
        = 6 * Mk * (1 + √(δ / 2)) * (√(n : ℝ) / (n : ℝ)) := by ring
      _ = 6 * Mk * (1 + √(δ / 2)) * (√(n : ℝ))⁻¹ := by rw [hsq]
      _ = (6 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) := by ring
  simpa only [hcoeff, withinGroupCovOp_self] using
    blanchard_withinGroupCovOp_tail H P P hMk hφ hn hn hδ

end WithinGroupCovOp

/-! ### 7. Within-Group Spectral Perturbation -/

section WithinGroupPerturbation

/-- Positive half-gap from `‖B - A‖ < spectralHalfGap A t / 2`. -/
theorem spectralHalfGap_pos_of_norm_sub_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : TauCeti.HilbertSchmidtOp ℝ H H} {t : ℕ}
    (hgap : ‖B - A‖ < spectralHalfGap A t / 2) : 0 < spectralHalfGap A t := by
  linarith [norm_nonneg (B - A)]

/-- Positive eigenvalues `0 < λ_t(A)` and `0 < λ_t(B)` under
`‖B - A‖ < spectralHalfGap A t / 2`. -/
theorem opEigenvalue_pos_of_norm_sub_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : TauCeti.HilbertSchmidtOp ℝ H H} {t : ℕ}
    (hgap : ‖B - A‖ < spectralHalfGap A t / 2) :
    0 < opEigenvalue A t ∧ 0 < opEigenvalue B t := by
  have hΔ : 0 < spectralHalfGap A t := spectralHalfGap_pos_of_norm_sub_lt hgap
  have hA_pos : 0 < opEigenvalue A t := opEigenvalue_pos_of_spectralHalfGap_pos hΔ
  have htwo : 2 * spectralHalfGap A t ≤ opEigenvalue A t := by
    cases t with
    | zero =>
        rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero]; linarith [opEigenvalue_nonneg A 1]
    | succ k =>
        rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ]
        have hmin := min_le_left (opEigenvalue A (k + 1) - opEigenvalue A (k + 2))
          (opEigenvalue A k - opEigenvalue A (k + 1))
        linarith [opEigenvalue_nonneg A (k + 2)]
  have hhoff : |opEigenvalue A t - opEigenvalue B t| ≤ ‖B - A‖ := by
    simpa [norm_sub_rev] using hoffman_wielandt_hs_sub A B t
  exact ⟨hA_pos, by linarith [(abs_sub_le_iff.mp hhoff).1]⟩

/-- Positive empirical eigenvalue `0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) t` on the
gap event `‖Σ̂ - Σ‖ < Δ_t / 2`. -/
theorem opEigenvalue_empiricalWithinGroupCovOp_pos {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) {n_X n_Y : ℕ} (X : Fin n_X → Z) (Y : Fin n_Y → Z) (t : ℕ)
    (hgap : ‖empiricalWithinGroupCovOp H X Y - covOp H P‖ <
      spectralHalfGap (covOp H P) t / 2) :
    0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) t :=
  (opEigenvalue_pos_of_norm_sub_lt hgap).2

/-- Rank-one projector perturbation bound for arbitrary symmetric positive semidefinite
Hilbert–Schmidt operators `A, B`. -/
theorem projector_perturbation_of_isSymmNonnegHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : TauCeti.HilbertSchmidtOp ℝ H H}
    (hA : IsSymmNonnegHS A) (hB : IsSymmNonnegHS B) {t : ℕ}
    (hgap : ‖B - A‖ < spectralHalfGap A t / 2) :
    ‖outerSq (opEigenvec A t) - outerSq (opEigenvec B t)‖ ≤
      2 * ‖B - A‖ / spectralHalfGap A t := by
  obtain ⟨htA, htB⟩ := opEigenvalue_pos_of_norm_sub_lt hgap
  have hzw := zwald_blanchard_projector_perturbation hA (B := B - A)
    (by simpa [add_sub_cancel] using hB) htA (by simpa [add_sub_cancel] using htB) hgap
  simpa [add_sub_cancel] using hzw

/-- Sign-aligned eigenvector perturbation bound for arbitrary symmetric positive semidefinite
Hilbert–Schmidt operators `A, B`. -/
theorem eigenvec_perturbation_of_isSymmNonnegHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : TauCeti.HilbertSchmidtOp ℝ H H}
    (hA : IsSymmNonnegHS A) (hB : IsSymmNonnegHS B) {t : ℕ}
    (hgap : ‖B - A‖ < spectralHalfGap A t / 2) :
    ‖unitSign ⟪opEigenvec A t, opEigenvec B t⟫_ℝ • opEigenvec A t - opEigenvec B t‖ ≤
      2 * ‖B - A‖ / spectralHalfGap A t := by
  obtain ⟨htA, htB⟩ := opEigenvalue_pos_of_norm_sub_lt hgap
  exact (eigenvector_signed_norm_le_projector_hs_norm (opEigenvec_spec hA htA).1
    (opEigenvec_spec hB htB).1).trans (projector_perturbation_of_isSymmNonnegHS hA hB hgap)

/-- Rank-one projector perturbation bound for `empiricalWithinGroupCovOp H X Y` relative to
`covOp H P` (Corollary `P_V_theo`, line 1164). -/
theorem projector_perturbation_withinGroupCovOp {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n_X n_Y : ℕ} (X : Fin n_X → Z)
    (Y : Fin n_Y → Z) (t : ℕ)
    (hgap : ‖empiricalWithinGroupCovOp H X Y - covOp H P‖ <
      spectralHalfGap (covOp H P) t / 2) :
    ‖outerSq (opEigenvec (covOp H P) t) -
        outerSq (opEigenvec (empiricalWithinGroupCovOp H X Y) t)‖ ≤
      2 * ‖empiricalWithinGroupCovOp H X Y - covOp H P‖ / spectralHalfGap (covOp H P) t :=
  projector_perturbation_of_isSymmNonnegHS (isSymmNonnegHS_covOp H P hMk hφ)
    (isSymmNonnegHS_empiricalWithinGroupCovOp H X Y) hgap

/-- Sign-aligned eigenvector perturbation bound for `empiricalWithinGroupCovOp H X Y` relative to
`covOp H P` (Corollary `P_V_theo`, line 1164). -/
theorem eigenvec_perturbation_withinGroupCovOp {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n_X n_Y : ℕ} (X : Fin n_X → Z)
    (Y : Fin n_Y → Z) (t : ℕ)
    (hgap : ‖empiricalWithinGroupCovOp H X Y - covOp H P‖ <
      spectralHalfGap (covOp H P) t / 2) :
    ‖unitSign ⟪opEigenvec (covOp H P) t,
          opEigenvec (empiricalWithinGroupCovOp H X Y) t⟫_ℝ •
          opEigenvec (covOp H P) t -
        opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ ≤
      2 * ‖empiricalWithinGroupCovOp H X Y - covOp H P‖ / spectralHalfGap (covOp H P) t :=
  eigenvec_perturbation_of_isSymmNonnegHS (isSymmNonnegHS_covOp H P hMk hφ)
    (isSymmNonnegHS_empiricalWithinGroupCovOp H X Y) hgap

end WithinGroupPerturbation

end Papers.arxiv_2604_07153
