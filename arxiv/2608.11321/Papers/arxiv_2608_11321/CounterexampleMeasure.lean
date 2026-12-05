module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.CounterexampleModel
public import Papers.arxiv_2608_11321.SpectralConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Sample Eigenmatrix Match, Scale WLLN, and Limiting Profile on `propRowsCounterModel`

Measure-theoretic and weak-law foundations for the proportional-rows counterexample
`propRowsCounterModel` (`arXiv:2608.11321v1`, Appendix A), proved under standard Lean axioms:

* `alpha0` (`√(54 / 91)`), `counterIdx0`, `isSpectralEmbedding_congr`, and
  `propRowsCounterModel_sampleEigenMat_col`: exact identification of the single column of
  `propRowsCounterModel.sampleEigenMat` on `B_counter = (1/4, 1)` with `± counterNormVec`.
* `empiricalCount`, `tendstoInProb_empiricalAvg_of_bound`, `tendstoInProb_empiricalSet`,
  `integral_counterRawCoord_sq`, and `tendstoInProb_sqrt_n_inv_norm_counterRawCoord`: Chebyshev
  weak law of large numbers and convergence `√n / ‖counterRawCoord ∘ Z‖₂ → α₀` in probability.
* `rawIntervalMass`, `propRowsCounterModel_latentClusterMeasure_label_rawIcc`, and
  `propRowsCounterModel_latentClusterMeasure_preimage_Icc`: exact limiting cumulative distribution
  of `counterRawCoord` on `[2/3, 2]` and within each cluster.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Limiting Scale `alpha0` and Single-Column Sample Eigenmatrix Match -/

/-- Limiting normalization ratio `α₀ = √(54 / 91)` of `√n / ‖counterRawCoord ∘ Z‖₂`. -/
noncomputable def alpha0 : ℝ := Real.sqrt (54 / 91 : ℝ)

lemma alpha0_def : alpha0 = Real.sqrt (54 / 91 : ℝ) := by rfl

lemma alpha0_pos : 0 < alpha0 := by
  rw [alpha0_def]
  exact Real.sqrt_pos.mpr (by norm_num)

lemma alpha0_sq : alpha0 ^ 2 = 54 / 91 := by
  rw [alpha0_def]
  exact Real.sq_sqrt (by norm_num)

/-- Sole column index `0` in `Fin (propRowsCounterModel.spectralCount B_counter)`. -/
def counterIdx0 : Fin (propRowsCounterModel.spectralCount B_counter) :=
  ⟨0, by rw [propRowsCounterModel_spectralCount_B_counter]; decide⟩

lemma isSpectralEmbedding_congr {n m m' : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {hA : A.IsSymm}
    {Λ : Set ℝ} {V_hat : Fin n → EuclideanSpace ℝ (Fin m)}
    (hV : IsSpectralEmbedding A hA Λ m V_hat) (e : Fin m' ≃ Fin m) :
    IsSpectralEmbedding A hA Λ m' (fun v ↦ WithLp.toLp 2 fun j : Fin m' ↦ V_hat v (e j)) := by
  rcases isSpectralEmbedding_iff.mp hV with ⟨e₀, u, hr, ho, heig, hVu⟩
  refine isSpectralEmbedding_iff.mpr ⟨e.toEmbedding.trans e₀, fun j ↦ u (e j), ?_,
    ho.comp e e.injective, fun j ↦ heig (e j), fun w j ↦ ?_⟩
  · ext k
    rw [← hr]
    simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  · simp [hVu]

theorem propRowsCounterModel_sampleEigenMat_col :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (z : Fin n → propRowsCounterModel.X × Fin 2) (v : Fin n),
        propRowsCounterModel.sampleEigenMat measurableSet_B_counter
          zero_notMem_closure_B_counter n z v counterIdx0 = sgn * counterNormVec z v 0 := by
  let p₀ := (propRowsCounterModel.blockEigenData.eigPairIdx measurableSet_B_counter
    zero_notMem_closure_B_counter counterIdx0).1
  have hp₀_mem : propRowsCounterModel.blockEigenData.eigPair p₀ ∈ B_counter :=
    propRowsCounterModel.blockEigenData.eigPairIdx_mem measurableSet_B_counter
      zero_notMem_closure_B_counter counterIdx0
  have hp₀B : propRowsCounterModel.blockEigenvaluePair p₀ ∈ B_counter := by
    rw [BlockEigenData.eigPair_apply, MultiClusterModel.blockEigenData_τ] at hp₀_mem
    rwa [MultiClusterModel.blockEigenvaluePair_apply]
  have hp₀_ne : propRowsCounterModel.blockEigenvaluePair p₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mem_B_counter] at hp₀B; linarith
  rw [MultiClusterModel.blockEigenvaluePair_apply] at hp₀_ne
  have hτ_ne : propRowsCounterModel.blockEigenvalues p₀.1 ≠ 0 := left_ne_zero_of_mul hp₀_ne
  have hκ_ne : propRowsCounterModel.toLatentSpaceModel.kernelEigenvalues p₀.2 ≠ 0 :=
    right_ne_zero_of_mul hp₀_ne
  obtain ⟨_, hr0_ne, hr_eq⟩ := propRowsCounterModel_blockRightEigenvec_of_nonzero hτ_ne
  obtain ⟨c, hc_ne, hc_eq⟩ := propRowsCounterModel_contRep_of_nonzero hκ_ne
  let α : ℝ := propRowsCounterModel.blockRightEigenvec p₀.1 0 * c * √(3 / 7 : ℝ)
  have hα_ne : α ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr0_ne hc_ne) (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hprop : ∀ z : propRowsCounterModel.X × Fin 2,
      propRowsCounterModel.blockEigenData.contEigenfun p₀ z = α * counterRawCoord z := fun z ↦ by
    rw [BlockEigenData.contEigenfun_apply, MultiClusterModel.blockEigenData_v, hr_eq z.2,
      hc_eq z.1, u_star_apply, counterRawCoord_def]
    dsimp only [α]
    ring
  let sgn : ℝ := α / |α|
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    rcases lt_or_gt_of_ne hα_ne with hlt | hgt
    · right; dsimp only [sgn]; rw [abs_of_neg hlt, div_neg, div_self hlt.ne]
    · left; dsimp only [sgn]; rw [abs_of_pos hgt, div_self hgt.ne']
  refine ⟨sgn, hsgn, fun {n} hn z v ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  let raw : Fin n → ℝ := fun w ↦ counterRawCoord (z w)
  let rawLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 raw
  have hraw_pos : 0 < ‖rawLp‖ := by
    have hsq : 0 < ‖rawLp‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine lt_of_lt_of_le (by simp [hn_pos] : (0 : ℝ) < ∑ _ : Fin n, (2 / 3 : ℝ) ^ 2)
        (Finset.sum_le_sum fun w _ ↦ ?_)
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [(counterRawCoord_mem (z w)).1]
    by_contra hle
    have h0 : ‖rawLp‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq; norm_num at hsq
  have hraw_ne : rawLp ≠ 0 := norm_ne_zero_iff.mp hraw_pos.ne'
  have hcont : (WithLp.toLp 2 fun w : Fin n ↦
      propRowsCounterModel.blockEigenData.contEigenfun p₀ (z w)) = α • rawLp := by
    ext w
    change propRowsCounterModel.blockEigenData.contEigenfun p₀ (z w) = α * raw w
    exact hprop (z w)
  have hcol_ne : α • rawLp ≠ 0 := smul_ne_zero hα_ne hraw_ne
  rw [MultiClusterModel.sampleEigenMat_apply, BlockEigenData.sampleEigenMat_apply,
    BlockEigenData.sampleEigenCol_apply]
  change (unitNormCol (WithLp.toLp 2 fun w ↦
      propRowsCounterModel.blockEigenData.contEigenfun p₀ (z w))) v =
    sgn * counterNormVec z v 0
  rw [hcont, unitNormCol_of_ne_zero hcol_ne]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    counterNormVec_apply, normalizedCol_apply]
  have hnorm_ne : ‖rawLp‖ ≠ 0 := hraw_pos.ne'
  have habs_ne : |α| ≠ 0 := abs_ne_zero.mpr hα_ne
  change (|α| * ‖rawLp‖)⁻¹ * (α * raw v) = (α / |α|) * (‖rawLp‖⁻¹ * raw v)
  field_simp [habs_ne, hnorm_ne]

/-! ### 2. Empirical Counts, Chebyshev WLLN, and Limiting Scale Ratio -/

/-- Number of indices `v : Fin n` with `z v ∈ E` (using classical decidability). -/
noncomputable def empiricalCount {α : Type*} {n : ℕ} (z : Fin n → α) (E : Set α) : ℕ := by
  classical
  exact (Finset.univ.filter fun v ↦ z v ∈ E).card

lemma empiricalCount_def {α : Type*} {n : ℕ} (z : Fin n → α) (E : Set α) :
    empiricalCount z E = by classical exact (Finset.univ.filter fun v ↦ z v ∈ E).card := by rfl

@[simp]
lemma empiricalCount_eq_card {α : Type*} {n : ℕ} (z : Fin n → α) (E : Set α)
    [DecidablePred fun v : Fin n ↦ z v ∈ E] :
    empiricalCount z E = (Finset.univ.filter fun v ↦ z v ∈ E).card := by
  classical
  rw [empiricalCount_def]
  congr 1; ext v; simp

lemma empiricalCount_le {α : Type*} {n : ℕ} (z : Fin n → α) (E : Set α) :
    empiricalCount z E ≤ n := by
  classical
  rw [empiricalCount_eq_card]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

lemma empiricalCount_mono {α : Type*} {n : ℕ} (z : Fin n → α) {E F : Set α} (h : E ⊆ F) :
    empiricalCount z E ≤ empiricalCount z F := by
  classical
  simp only [empiricalCount_eq_card]
  exact Finset.card_le_card fun v hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact h hv

lemma empiricalCount_sdiff {α : Type*} {n : ℕ} (z : Fin n → α) {E F : Set α} (h : F ⊆ E) :
    empiricalCount z (E \ F) = empiricalCount z E - empiricalCount z F := by
  classical
  simp only [empiricalCount_eq_card]
  have hsub : (Finset.univ.filter fun v ↦ z v ∈ F) ⊆ Finset.univ.filter fun v ↦ z v ∈ E := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact h hv
  have hset : (Finset.univ.filter fun v ↦ z v ∈ E \ F) =
      (Finset.univ.filter fun v ↦ z v ∈ E) \ (Finset.univ.filter fun v ↦ z v ∈ F) := by
    ext v; simp
  rw [hset, Finset.card_sdiff_of_subset hsub]

lemma empiricalCount_eq_sum_indicator {α : Type*} {n : ℕ} (z : Fin n → α) (E : Set α) :
    (empiricalCount z E : ℝ) = ∑ v : Fin n, E.indicator (fun _ ↦ (1 : ℝ)) (z v) := by
  classical
  rw [empiricalCount_eq_card]
  simp [Set.indicator_apply]

theorem tendstoInProb_empiricalAvg_of_bound {d k : ℕ} (M : MultiClusterModel d k)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    (f : M.X × Fin k → ℝ) (hf_meas : Measurable f) {B : ℝ} (_hB : 0 ≤ B)
    (hf_bd : ∀ z : M.X × Fin k, |f z| ≤ B) :
    TendstoInProb S.prob
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v))
      (∫ z, f z ∂M.latentClusterMeasure) := by
  have : IsProbabilityMeasure M.latentClusterMeasure :=
    M.isProbabilityMeasure_latentClusterMeasure
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  let L : ℝ := ∫ z, f z ∂M.latentClusterMeasure
  have hf_mem : MemLp f 2 M.latentClusterMeasure :=
    MemLp.of_bound hf_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bd z)
  have hf_var : variance f M.latentClusterMeasure ≤ B ^ 2 := by
    have hIcc : ∀ᵐ z ∂M.latentClusterMeasure, f z ∈ Set.Icc (-B) B :=
      Filter.Eventually.of_forall fun z ↦ abs_le.mp (hf_bd z)
    have hbd := ProbabilityTheory.variance_le_sub_mul_sub hIcc hf_meas.aemeasurable
    nlinarith [sq_nonneg (L : ℝ)]
  rw [tendstoInProb_iff]
  intro ε hε
  have htend0 : Tendsto (fun n : ℕ ↦ B ^ 2 / ((n : ℝ) * ε ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  let N : (Fin n → M.X × Fin k) → ℝ := ∑ v : Fin n, fun z ↦ f (z v)
  have hN_meas : Measurable N := by
    have heq : N = fun z : Fin n → M.X × Fin k ↦ ∑ v : Fin n, f (z v) := by
      ext z; simp [N]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun v _ ↦ hf_meas.comp (measurable_pi_apply v)
  have hN_mem : MemLp N 2 (latentClusterPiMeasure M n) :=
    MemLp.of_bound hN_meas.aestronglyMeasurable ((n : ℝ) * B)
      (Filter.Eventually.of_forall fun z ↦ by
        have hsum : N z = ∑ v : Fin n, f (z v) := by simp [N]
        rw [hsum, Real.norm_eq_abs]
        calc |∑ v : Fin n, f (z v)| ≤ ∑ v : Fin n, |f (z v)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, B := Finset.sum_le_sum fun v _ ↦ hf_bd (z v)
          _ = (n : ℝ) * B := by simp)
  have hN_exp : (latentClusterPiMeasure M n)[N] = (n : ℝ) * L := by
    have hint : ∀ v : Fin n, Integrable (fun z : Fin n → M.X × Fin k ↦ f (z v))
        (latentClusterPiMeasure M n) := fun v ↦ by
      rw [latentClusterPiMeasure_def]
      exact (hf_mem.comp_measurePreserving (measurePreserving_eval _ v)).integrable one_le_two
    have hsum_eq : (latentClusterPiMeasure M n)[N] =
        ∫ z : Fin n → M.X × Fin k, ∑ v : Fin n, f (z v) ∂(latentClusterPiMeasure M n) := by
      simp [N]
    rw [hsum_eq, integral_finsetSum Finset.univ fun v _ ↦ hint v]
    have hcomp : ∀ v : Fin n,
        ∫ z : Fin n → M.X × Fin k, f (z v) ∂(latentClusterPiMeasure M n) = L := fun v ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ M.latentClusterMeasure) v
      rw [latentClusterPiMeasure_def,
        ← integral_map (measurable_pi_apply v).aemeasurable hf_meas.aestronglyMeasurable,
        hmp.map_eq]
    simp [hcomp]
  have hN_var : variance N (latentClusterPiMeasure M n) ≤ (n : ℝ) * B ^ 2 := by
    rw [show N = ∑ v : Fin n, fun z ↦ f (z v) from rfl, latentClusterPiMeasure_def,
      ProbabilityTheory.variance_sum_pi (fun _ ↦ hf_mem)]
    calc ∑ _ : Fin n, variance f M.latentClusterMeasure
        ≤ ∑ _ : Fin n, B ^ 2 := Finset.sum_le_sum fun _ _ ↦ hf_var
      _ = (n : ℝ) * B ^ 2 := by simp
  have hsub : {ω : Ω n | ε ≤ |(n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L|} ⊆
      (S.Z n) ⁻¹' {z : Fin n → M.X × Fin k |
        (n : ℝ) * ε ≤ |N z - (latentClusterPiMeasure M n)[N]|} := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    have hsum : N (S.Z n ω) = ∑ v : Fin n, f (S.Z n ω v) := by simp [N]
    rw [hsum, hN_exp]
    have hmul : (n : ℝ) * |(n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L| =
        |∑ v : Fin n, f (S.Z n ω v) - (n : ℝ) * L| := by
      calc (n : ℝ) * |(n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L|
          = |(n : ℝ)| * |(n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L| := by
              rw [abs_of_pos hn_pos]
        _ = |(n : ℝ) * ((n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L)| := (abs_mul _ _).symm
        _ = |∑ v : Fin n, f (S.Z n ω v) - (n : ℝ) * L| := by
              congr 1; field_simp [hn_pos.ne']
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hω hn_pos.le
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hN_mem (mul_pos hn_pos hε)
  have hmeas_dev : MeasurableSet
      {z : Fin n → M.X × Fin k | (n : ℝ) * ε ≤ |N z - (latentClusterPiMeasure M n)[N]|} :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp (hN_meas.sub measurable_const))
  have hpre_eq : (S.prob n) ((S.Z n) ⁻¹'
      {z : Fin n → M.X × Fin k | (n : ℝ) * ε ≤ |N z - (latentClusterPiMeasure M n)[N]|}) =
      (latentClusterPiMeasure M n)
        {z : Fin n → M.X × Fin k | (n : ℝ) * ε ≤ |N z - (latentClusterPiMeasure M n)[N]|} := by
    rw [← Measure.map_apply (S.measurable_Z n) hmeas_dev, S.map_Z_eq n]
  have hle1 : (S.prob n) {ω : Ω n | ε ≤ |(n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L|} ≤
      ENNReal.ofReal (variance N (latentClusterPiMeasure M n) / ((n : ℝ) * ε) ^ 2) :=
    (measure_mono hsub).trans (hpre_eq ▸ hcheb)
  have hle2 : (S.prob n).real {ω : Ω n | ε ≤ |(n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L|} ≤
      variance N (latentClusterPiMeasure M n) / ((n : ℝ) * ε) ^ 2 := by
    rw [measureReal_def]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hle1).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)))
  calc (S.prob n).real {ω : Ω n | ε ≤ |(n : ℝ)⁻¹ * ∑ v : Fin n, f (S.Z n ω v) - L|}
      ≤ variance N (latentClusterPiMeasure M n) / ((n : ℝ) * ε) ^ 2 := hle2
    _ ≤ ((n : ℝ) * B ^ 2) / ((n : ℝ) * ε) ^ 2 := div_le_div_of_nonneg_right hN_var (sq_nonneg _)
    _ = B ^ 2 / ((n : ℝ) * ε ^ 2) := by field_simp [hn_pos.ne', hε.ne']

lemma tendstoInProb_empiricalSet {d k : ℕ} (M : MultiClusterModel d k)
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (S : BlockLatentSpaceSample M ρ hρ Ω)
    {E : Set (M.X × Fin k)} (hEm : MeasurableSet E) :
    TendstoInProb S.prob
      (fun n ω ↦ (empiricalCount (S.Z n ω) E : ℝ) / n)
      (M.latentClusterMeasure.real E) := by
  have : IsProbabilityMeasure M.latentClusterMeasure :=
    M.isProbabilityMeasure_latentClusterMeasure
  let f : M.X × Fin k → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hEm
  have hf_bd : ∀ z, |f z| ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ E <;> simp [f, hz]
  have hf_int : ∫ z, f z ∂M.latentClusterMeasure = M.latentClusterMeasure.real E := by
    simp [f, integral_indicator_const (1 : ℝ) hEm]
  have h := tendstoInProb_empiricalAvg_of_bound M S f hf_meas zero_le_one hf_bd
  rw [hf_int, tendstoInProb_iff] at h
  rw [tendstoInProb_iff]
  intro ε hε
  refine (h ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, empiricalCount_eq_sum_indicator, f, div_eq_inv_mul]

lemma measurable_counterRawCoord : Measurable counterRawCoord := by
  have hx : Measurable fun z : propRowsCounterModel.X × Fin 2 ↦ z.1.1 0 :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
      continuous_subtype_val).measurable.comp measurable_fst
  have hs : Measurable fun z : propRowsCounterModel.X × Fin 2 ↦
      (if z.2 = 0 then (1 : ℝ) else 2 / 3) :=
    (measurable_of_finite (fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 2 / 3)).comp measurable_snd
  have heq : counterRawCoord = fun z ↦ (1 + z.1.1 0) * (if z.2 = 0 then (1 : ℝ) else 2 / 3) := by
    ext z; exact counterRawCoord_def z
  rw [heq]
  exact (measurable_const.add hx).mul hs

private lemma map_propRowsCounterModel_mu :
    Measure.map (fun x : propRowsCounterModel.X ↦ (x.1 0 : ℝ)) propRowsCounterModel.μ =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have he : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).measurable
  have hmap : propRowsCounterModel.toLatentSpaceModel.μ.map Subtype.val =
      counterLatentMeasure.map Subtype.val := by
    rw [propRowsCounterModel_toLatentSpaceModel, counterLatentSpace_μ_map]
  have hL := congrArg (Measure.map (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)) hmap
  rw [Measure.map_map he continuous_subtype_val.measurable,
    Measure.map_map he continuous_subtype_val.measurable] at hL
  exact hL.trans map_counterLatentMeasure

theorem integral_counterRawCoord_sq :
    ∫ z : propRowsCounterModel.X × Fin 2, counterRawCoord z ^ 2
      ∂propRowsCounterModel.latentClusterMeasure = 91 / 54 := by
  have : IsProbabilityMeasure propRowsCounterModel.μ := propRowsCounterModel.hμ_prob
  have : IsProbabilityMeasure propRowsCounterModel.clusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_clusterMeasure
  have : IsProbabilityMeasure propRowsCounterModel.latentClusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_latentClusterMeasure
  have hint : Integrable (fun z : propRowsCounterModel.X × Fin 2 ↦ counterRawCoord z ^ 2)
      (propRowsCounterModel.μ.prod propRowsCounterModel.clusterMeasure) := by
    refine Integrable.of_mem_Icc (0 : ℝ) 4 (measurable_counterRawCoord.pow_const 2).aemeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz := counterRawCoord_mem z
    exact ⟨sq_nonneg _, by nlinarith [hz.1, hz.2]⟩
  rw [propRowsCounterModel.latentClusterMeasure_def, integral_prod _ hint]
  have hinner : ∀ x : propRowsCounterModel.X,
      (∫ s : Fin 2, counterRawCoord (x, s) ^ 2 ∂propRowsCounterModel.clusterMeasure) =
        (13 / 18 : ℝ) * (1 + x.1 0) ^ 2 := fun x ↦ by
    rw [propRowsCounterModel.integral_clusterMeasure]
    simp only [Fin.sum_univ_two, smul_eq_mul, propRowsCounterModel_q, counterRawCoord_apply]
    norm_num
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  have hm : AEMeasurable (fun x : propRowsCounterModel.X ↦ (x.1 0 : ℝ))
      propRowsCounterModel.μ :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
      continuous_subtype_val).measurable.aemeasurable
  have hf : Continuous fun t : ℝ ↦ (1 + t) ^ 2 := by fun_prop
  have hint_sq : ∫ x : propRowsCounterModel.X, (1 + x.1 0) ^ 2 ∂propRowsCounterModel.μ = 7 / 3 := by
    rw [← integral_map hm hf.aestronglyMeasurable, map_propRowsCounterModel_mu,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [add_comm (1 : ℝ)]
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ 2) (1 : ℝ), integral_pow]
    norm_num
  rw [hint_sq]
  norm_num

theorem tendstoInProb_sqrt_n_inv_norm_counterRawCoord {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample propRowsCounterModel ρ hρ Ω) :
    TendstoInProb S.prob
      (fun n ω ↦ √(n : ℝ) / ‖WithLp.toLp 2 (fun v ↦ counterRawCoord (S.Z n ω v))‖)
      alpha0 := by
  have : ∀ n, IsProbabilityMeasure (S.prob n) := S.instProb
  let S2 : ∀ n, Ω n → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, counterRawCoord (S.Z n ω v) ^ 2
  have hS2 : TendstoInProb S.prob S2 (91 / 54 : ℝ) := by
    have h := tendstoInProb_empiricalAvg_of_bound propRowsCounterModel S
      (fun z ↦ counterRawCoord z ^ 2) (measurable_counterRawCoord.pow_const 2)
      (by norm_num : (0 : ℝ) ≤ 4) (fun z ↦ by
        have hz := counterRawCoord_mem z
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [hz.1, hz.2])
    rwa [integral_counterRawCoord_sq] at h
  rw [tendstoInProb_iff] at hS2 ⊢
  intro ε hε
  let K : ℝ := (2 / 3 : ℝ) * √(91 / 54 : ℝ) * (2 / 3 + √(91 / 54 : ℝ))
  have hK_pos : 0 < K := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hS2 (K * ε) (by positivity))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hn_pos : (0 : ℝ) < n := by positivity
  have hS2_ge : (4 / 9 : ℝ) ≤ S2 n ω := by
    have hsum : ∑ _ : Fin n, (4 / 9 : ℝ) ≤ ∑ v : Fin n, counterRawCoord (S.Z n ω v) ^ 2 :=
      Finset.sum_le_sum fun v _ ↦ by
        have hz := (counterRawCoord_mem (S.Z n ω v)).1
        nlinarith
    have h49 : (n : ℝ) * (4 / 9 : ℝ) ≤ ∑ v : Fin n, counterRawCoord (S.Z n ω v) ^ 2 := by
      simpa using hsum
    calc (4 / 9 : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) * (4 / 9 : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ S2 n ω := mul_le_mul_of_nonneg_left h49 (by positivity)
  have hnorm_eq : ‖WithLp.toLp 2 (fun v ↦ counterRawCoord (S.Z n ω v))‖ =
      √(n : ℝ) * Real.sqrt (S2 n ω) := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ v : Fin n, ‖counterRawCoord (S.Z n ω v)‖ ^ 2 = (n : ℝ) * S2 n ω := by
      simp only [S2, Real.norm_eq_abs, sq_abs]
      field_simp [hn_pos.ne']
    rw [hsq, Real.sqrt_mul hn_pos.le]
  have hsqrt_ge : (2 / 3 : ℝ) ≤ Real.sqrt (S2 n ω) := by
    have h23 : (2 / 3 : ℝ) = Real.sqrt (4 / 9 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      norm_num
    rw [h23]
    exact Real.sqrt_le_sqrt hS2_ge
  have hsqrt_pos : 0 < Real.sqrt (S2 n ω) := by linarith
  have hL_pos : 0 < √(91 / 54 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < Real.sqrt (S2 n ω) * √(91 / 54 : ℝ) *
      (Real.sqrt (S2 n ω) + √(91 / 54 : ℝ)) :=
    mul_pos (mul_pos hsqrt_pos hL_pos) (add_pos hsqrt_pos hL_pos)
  have hden_ge : K ≤ Real.sqrt (S2 n ω) * √(91 / 54 : ℝ) *
      (Real.sqrt (S2 n ω) + √(91 / 54 : ℝ)) := by
    dsimp only [K]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_ge hL_pos.le)
      (by linarith) (by positivity) (by positivity)
  have hdiff : √(n : ℝ) / ‖WithLp.toLp 2 (fun v ↦ counterRawCoord (S.Z n ω v))‖ - alpha0 =
      ((91 / 54 : ℝ) - S2 n ω) /
        (Real.sqrt (S2 n ω) * √(91 / 54 : ℝ) * (Real.sqrt (S2 n ω) + √(91 / 54 : ℝ))) := by
    rw [hnorm_eq, alpha0_def]
    have hsqn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq_s2 : Real.sqrt (S2 n ω) ^ 2 = S2 n ω := Real.sq_sqrt (by linarith)
    have hsq_91 : √(91 / 54 : ℝ) ^ 2 = 91 / 54 := Real.sq_sqrt (by norm_num)
    have h_inv_sq : √(54 / 91 : ℝ) = (√(91 / 54 : ℝ))⁻¹ := by
      rw [← Real.sqrt_inv (91 / 54 : ℝ)]; norm_num
    rw [h_inv_sq]
    field_simp [hsqn, hsqrt_pos.ne', hL_pos.ne']
    nlinarith [hsq_s2, hsq_91]
  rw [hdiff, abs_div, abs_sub_comm (91 / 54 : ℝ) (S2 n ω), abs_of_pos hden_pos] at hω
  have hle : |S2 n ω - 91 / 54| /
      (Real.sqrt (S2 n ω) * √(91 / 54 : ℝ) * (Real.sqrt (S2 n ω) + √(91 / 54 : ℝ))) ≤
      |S2 n ω - 91 / 54| / K :=
    div_le_div_of_nonneg_left (abs_nonneg _) hK_pos hden_ge
  have hle' := (le_div_iff₀ hK_pos).mp (hω.trans hle)
  linarith

/-! ### 3. Limiting Interval Profile `rawIntervalMass` and Cluster Marginals -/

/-- Exact limiting cumulative probability mass of `counterRawCoord` in `[a, b]`. -/
noncomputable def rawIntervalMass (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max 0 (min b 2 - max a 1) +
    (3 / 4 : ℝ) * max 0 (min b (4 / 3) - max a (2 / 3))

lemma rawIntervalMass_def (a b : ℝ) :
    rawIntervalMass a b =
      (1 / 2 : ℝ) * max 0 (min b 2 - max a 1) +
        (3 / 4 : ℝ) * max 0 (min b (4 / 3) - max a (2 / 3)) := by rfl

@[simp]
lemma rawIntervalMass_apply (a b : ℝ) :
    rawIntervalMass a b =
      (1 / 2 : ℝ) * max 0 (min b 2 - max a 1) +
        (3 / 4 : ℝ) * max 0 (min b (4 / 3) - max a (2 / 3)) := by rfl

lemma rawIntervalMass_nonneg (a b : ℝ) : 0 ≤ rawIntervalMass a b := by
  rw [rawIntervalMass_def]; positivity

lemma rawIntervalMass_eq_zero_of_le {a b : ℝ} (hab : b ≤ a) :
    rawIntervalMass a b = 0 := by
  rw [rawIntervalMass_def]
  have h1 : min b 2 - max a 1 ≤ 0 := by linarith [min_le_left b 2, le_max_left a 1]
  have h2 : min b (4 / 3) - max a (2 / 3) ≤ 0 := by
    linarith [min_le_left b (4 / 3), le_max_left a (2 / 3)]
  rw [max_eq_left h1, max_eq_left h2]
  norm_num

lemma rawIntervalMass_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    rawIntervalMass a₁ b₁ ≤ rawIntervalMass a₂ b₂ := by
  rw [rawIntervalMass_def, rawIntervalMass_def]
  have h1 : min b₁ 2 - max a₁ 1 ≤ min b₂ 2 - max a₂ 1 :=
    sub_le_sub (min_le_min_right 2 hb) (max_le_max_right 1 ha)
  have h2 : min b₁ (4 / 3) - max a₁ (2 / 3) ≤ min b₂ (4 / 3) - max a₂ (2 / 3) :=
    sub_le_sub (min_le_min_right (4 / 3) hb) (max_le_max_right (2 / 3) ha)
  gcongr

lemma rawIntervalMass_le_one (a b : ℝ) : rawIntervalMass a b ≤ 1 := by
  rw [rawIntervalMass_def]
  have h1 : max 0 (min b 2 - max a 1) ≤ 1 :=
    max_le (by norm_num) (by linarith [min_le_right b 2, le_max_right a 1])
  have h2 : max 0 (min b (4 / 3) - max a (2 / 3)) ≤ 2 / 3 :=
    max_le (by norm_num) (by linarith [min_le_right b (4 / 3), le_max_right a (2 / 3)])
  linarith

lemma rawIntervalMass_le_right_two (a b : ℝ) :
    rawIntervalMass a b ≤ rawIntervalMass a 2 := by
  rw [rawIntervalMass_def, rawIntervalMass_def]
  have h1 : min b 2 ≤ min (2 : ℝ) 2 := by norm_num
  have h2 : min b (4 / 3) ≤ min (2 : ℝ) (4 / 3) := by
    rw [min_eq_right (by norm_num : (4 / 3 : ℝ) ≤ 2)]
    exact min_le_right _ _
  gcongr

lemma rawIntervalMass_twoThirds_sub {a b : ℝ} (hab : a ≤ b) :
    rawIntervalMass (2 / 3) b - rawIntervalMass (2 / 3) a = rawIntervalMass a b := by
  have hsplit : ∀ α β : ℝ, α ≤ β →
      max (0 : ℝ) (min b β - α) - max 0 (min a β - α) = max 0 (min b β - max a α) := by
    intro α β hαβ
    rcases le_or_gt a α with ha | ha
    · have hu : min a β ≤ α := (min_le_left a β).trans ha
      rw [max_eq_left (sub_nonpos.mpr hu), max_eq_right ha, sub_zero]
    · rcases le_or_gt b β with hb | hb
      · rw [min_eq_left hb, min_eq_left (hab.trans hb), max_eq_left ha.le,
          max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [min_eq_right hb.le, max_eq_left ha.le]
        rcases le_or_gt a β with haβ | haβ
        · rw [min_eq_left haβ, max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith)]
          ring
        · rw [min_eq_right haβ.le, sub_self, eq_comm, max_eq_left (by linarith)]
  rw [rawIntervalMass_def, rawIntervalMass_def, rawIntervalMass_def]
  have h1 := hsplit 1 2 (by norm_num)
  have h2 := hsplit (2 / 3) (4 / 3) (by norm_num)
  rw [show max (2 / 3 : ℝ) 1 = 1 by norm_num, show max (2 / 3 : ℝ) (2 / 3) = 2 / 3 by norm_num]
  linarith

private lemma map_propRowsCounterModel_mu_real_Icc (u v : ℝ) :
    propRowsCounterModel.μ.real {x : propRowsCounterModel.X | x.1 0 ∈ Set.Icc u v} =
      max 0 (min v 1 - max u 0) := by
  have hm : Measurable fun x : propRowsCounterModel.X ↦ (x.1 0 : ℝ) :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
      continuous_subtype_val).measurable
  change propRowsCounterModel.μ.real ((fun x : propRowsCounterModel.X ↦ (x.1 0 : ℝ)) ⁻¹'
      Set.Icc u v) = max 0 (min v 1 - max u 0)
  rw [measureReal_def, ← Measure.map_apply hm measurableSet_Icc, map_propRowsCounterModel_mu,
    Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal']
  simp [max_comm u 0, min_comm v 1, max_comm _ (0 : ℝ)]

lemma propRowsCounterModel_latentClusterMeasure_label_rawIcc (s : Fin 2) (a b : ℝ) :
    propRowsCounterModel.latentClusterMeasure.real
      {z : propRowsCounterModel.X × Fin 2 | z.2 = s ∧ counterRawCoord z ∈ Set.Icc a b} =
      if s = 0 then (1 / 2 : ℝ) * max 0 (min b 2 - max a 1)
      else (3 / 4 : ℝ) * max 0 (min b (4 / 3) - max a (2 / 3)) := by
  have : IsProbabilityMeasure propRowsCounterModel.μ := propRowsCounterModel.hμ_prob
  have : IsProbabilityMeasure propRowsCounterModel.clusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_clusterMeasure
  have : IsProbabilityMeasure propRowsCounterModel.latentClusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_latentClusterMeasure
  let E : Set (propRowsCounterModel.X × Fin 2) := {z | z.2 = s ∧ counterRawCoord z ∈ Set.Icc a b}
  have hEm : MeasurableSet E :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_Icc.preimage measurable_counterRawCoord)
  let S_s : Set propRowsCounterModel.X :=
    if s = 0 then {x | x.1 0 ∈ Set.Icc (a - 1) (b - 1)}
    else {x | x.1 0 ∈ Set.Icc ((3 / 2 : ℝ) * a - 1) ((3 / 2 : ℝ) * b - 1)}
  have hm_coord : Measurable fun x : propRowsCounterModel.X ↦ (x.1 0 : ℝ) :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
      continuous_subtype_val).measurable
  have hm_s : MeasurableSet S_s := by
    dsimp only [S_s]; split_ifs <;> exact measurableSet_Icc.preimage hm_coord
  have hLHS : propRowsCounterModel.latentClusterMeasure.real E =
      ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) z ∂propRowsCounterModel.latentClusterMeasure := by
    simp [integral_indicator_const (1 : ℝ) hEm]
  change propRowsCounterModel.latentClusterMeasure.real E = _
  rw [hLHS, propRowsCounterModel.latentClusterMeasure_def]
  have hint : Integrable (E.indicator (fun _ ↦ (1 : ℝ)))
      (propRowsCounterModel.μ.prod propRowsCounterModel.clusterMeasure) :=
    Integrable.of_mem_Icc (0 : ℝ) 1 (measurable_const.indicator hEm).aemeasurable
      (Filter.Eventually.of_forall fun z ↦ by by_cases hz : z ∈ E <;> simp [hz])
  rw [integral_prod _ hint]
  have hs01 : s = 0 ∨ s = 1 := by
    cases s with | mk v hv => interval_cases v <;> [left; right] <;> rfl
  have hslice : ∀ x : propRowsCounterModel.X,
      (∫ t : Fin 2, E.indicator (fun _ ↦ (1 : ℝ)) (x, t) ∂propRowsCounterModel.clusterMeasure) =
        (1 / 2 : ℝ) * S_s.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    rw [propRowsCounterModel.integral_clusterMeasure]
    rcases hs01 with rfl | rfl
    · have hiff : (a ≤ (1 + x.1 0) * (1 : ℝ) ∧ (1 + x.1 0) * (1 : ℝ) ≤ b) ↔
          (a - 1 ≤ x.1 0 ∧ x.1 0 ≤ b - 1) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [E, S_s, Fin.sum_univ_two, smul_eq_mul, propRowsCounterModel_q,
        Set.indicator_apply, Set.mem_ofPred_eq, counterRawCoord_apply, Set.mem_Icc,
        ↓reduceIte, Fin.isValue, one_ne_zero, false_and, true_and, mul_zero, add_zero, hiff]
    · have hiff : (a ≤ (1 + x.1 0) * (2 / 3 : ℝ) ∧ (1 + x.1 0) * (2 / 3 : ℝ) ≤ b) ↔
          ((3 / 2 : ℝ) * a - 1 ≤ x.1 0 ∧ x.1 0 ≤ (3 / 2 : ℝ) * b - 1) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [E, S_s, Fin.sum_univ_two, smul_eq_mul, propRowsCounterModel_q,
        Set.indicator_apply, Set.mem_ofPred_eq, counterRawCoord_apply, Set.mem_Icc,
        Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, false_and, true_and, mul_zero,
        zero_add, hiff]
  simp_rw [hslice]
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) hm_s, smul_eq_mul, mul_one]
  rcases hs01 with rfl | rfl
  · simp only [S_s, ↓reduceIte, map_propRowsCounterModel_mu_real_Icc]
    have ha : max (a - 1) 0 = max a 1 - 1 := by
      rcases le_total a 1 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; norm_num
      · rw [max_eq_left h, max_eq_left (by linarith)]
    have hb : min (b - 1) 1 = min b 2 - 1 := by
      rcases le_total b 2 with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]; norm_num
    rw [ha, hb]; ring_nf
  · simp only [S_s, one_ne_zero, ↓reduceIte, map_propRowsCounterModel_mu_real_Icc]
    have hmul : (3 / 2 : ℝ) * max 0 (min b (4 / 3) - max a (2 / 3)) =
        max 0 ((3 / 2 : ℝ) * (min b (4 / 3) - max a (2 / 3))) := by
      rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    have ha : max ((3 / 2 : ℝ) * a - 1) 0 = (3 / 2 : ℝ) * max a (2 / 3) - 1 := by
      rcases le_total a (2 / 3 : ℝ) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; norm_num
      · rw [max_eq_left h, max_eq_left (by linarith)]
    have hb : min ((3 / 2 : ℝ) * b - 1) 1 = (3 / 2 : ℝ) * min b (4 / 3) - 1 := by
      rcases le_total b (4 / 3 : ℝ) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]; norm_num
    rw [ha, hb, show ((3 / 2 : ℝ) * min b (4 / 3) - 1) - ((3 / 2 : ℝ) * max a (2 / 3) - 1) =
        (3 / 2 : ℝ) * (min b (4 / 3) - max a (2 / 3)) by ring, ← hmul]
    ring

theorem propRowsCounterModel_latentClusterMeasure_preimage_Icc (a b : ℝ) :
    propRowsCounterModel.latentClusterMeasure.real
      {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z ∈ Set.Icc a b} =
      rawIntervalMass a b := by
  have : IsProbabilityMeasure propRowsCounterModel.latentClusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_latentClusterMeasure
  let E₀ : Set (propRowsCounterModel.X × Fin 2) :=
    {z | z.2 = 0 ∧ counterRawCoord z ∈ Set.Icc a b}
  let E₁ : Set (propRowsCounterModel.X × Fin 2) :=
    {z | z.2 = 1 ∧ counterRawCoord z ∈ Set.Icc a b}
  have hE₀m : MeasurableSet E₀ :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_Icc.preimage measurable_counterRawCoord)
  have hE₁m : MeasurableSet E₁ :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_Icc.preimage measurable_counterRawCoord)
  have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    have : (0 : Fin 2) = 1 := h0.1.symm.trans h1.1
    exact absurd this (by decide)
  have hunion : {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z ∈ Set.Icc a b} =
      E₀ ∪ E₁ := by
    ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, E₀, E₁]
    constructor
    · intro h; fin_cases s <;> [left; right] <;> exact ⟨rfl, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  rw [hunion, measureReal_union hdisj hE₁m,
    propRowsCounterModel_latentClusterMeasure_label_rawIcc 0 a b,
    propRowsCounterModel_latentClusterMeasure_label_rawIcc 1 a b, rawIntervalMass_def]
  simp

lemma propRowsCounterModel_latentClusterMeasure_preimage_singleton (t : ℝ) :
    propRowsCounterModel.latentClusterMeasure.real
      {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z = t} = 0 := by
  have heq : {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z = t} =
      {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z ∈ Set.Icc t t} := by
    ext z; simp [le_antisymm_iff]
  rw [heq, propRowsCounterModel_latentClusterMeasure_preimage_Icc,
    rawIntervalMass_eq_zero_of_le le_rfl]

lemma propRowsCounterModel_latentClusterMeasure_preimage_Iic (b : ℝ) :
    propRowsCounterModel.latentClusterMeasure.real
      {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z ≤ b} =
      rawIntervalMass (2 / 3) b := by
  have heq : {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z ≤ b} =
      {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z ∈ Set.Icc (2 / 3) b} := by
    ext z
    exact ⟨fun h ↦ ⟨(counterRawCoord_mem z).1, h⟩, fun h ↦ h.2⟩
  rw [heq, propRowsCounterModel_latentClusterMeasure_preimage_Icc]

lemma propRowsCounterModel_latentClusterMeasure_preimage_Iio (b : ℝ) :
    propRowsCounterModel.latentClusterMeasure.real
      {z : propRowsCounterModel.X × Fin 2 | counterRawCoord z < b} =
      rawIntervalMass (2 / 3) b := by
  have : IsProbabilityMeasure propRowsCounterModel.latentClusterMeasure :=
    propRowsCounterModel.isProbabilityMeasure_latentClusterMeasure
  let E_lt : Set (propRowsCounterModel.X × Fin 2) := {z | counterRawCoord z < b}
  let E_le : Set (propRowsCounterModel.X × Fin 2) := {z | counterRawCoord z ≤ b}
  let E_b : Set (propRowsCounterModel.X × Fin 2) := {z | counterRawCoord z = b}
  have hsub1 : E_lt ⊆ E_le := fun _ (h : counterRawCoord _ < b) ↦ h.le
  have hsub2 : E_le ⊆ E_lt ∪ E_b := fun _ (h : counterRawCoord _ ≤ b) ↦ lt_or_eq_of_le h
  have hle : propRowsCounterModel.latentClusterMeasure.real E_lt ≤ rawIntervalMass (2 / 3) b :=
    (measureReal_mono hsub1).trans_eq (propRowsCounterModel_latentClusterMeasure_preimage_Iic b)
  have hge : rawIntervalMass (2 / 3) b ≤ propRowsCounterModel.latentClusterMeasure.real E_lt := by
    rw [← propRowsCounterModel_latentClusterMeasure_preimage_Iic b]
    calc propRowsCounterModel.latentClusterMeasure.real E_le
        ≤ propRowsCounterModel.latentClusterMeasure.real (E_lt ∪ E_b) := measureReal_mono hsub2
      _ ≤ propRowsCounterModel.latentClusterMeasure.real E_lt +
            propRowsCounterModel.latentClusterMeasure.real E_b := measureReal_union_le _ _
      _ = propRowsCounterModel.latentClusterMeasure.real E_lt := by
          rw [propRowsCounterModel_latentClusterMeasure_preimage_singleton b, add_zero]
  exact le_antisymm hle hge

lemma propRowsCounterModel_latentClusterMeasure_label (s : Fin 2) :
    propRowsCounterModel.latentClusterMeasure.real
      {z : propRowsCounterModel.X × Fin 2 | z.2 = s} = 1 / 2 := by
  have heq : {z : propRowsCounterModel.X × Fin 2 | z.2 = s} =
      (Set.univ : Set propRowsCounterModel.X) ×ˢ ({s} : Set (Fin 2)) := by
    ext ⟨x, t⟩; simp
  have : IsProbabilityMeasure propRowsCounterModel.μ := propRowsCounterModel.hμ_prob
  rw [heq, propRowsCounterModel.latentClusterMeasure_def, measureReal_def, Measure.prod_prod,
    measure_univ, one_mul, propRowsCounterModel.clusterMeasure_singleton s,
    ENNReal.toReal_ofReal (propRowsCounterModel.q_nonneg s), propRowsCounterModel_q]

end Papers.arxiv_2608_11321
