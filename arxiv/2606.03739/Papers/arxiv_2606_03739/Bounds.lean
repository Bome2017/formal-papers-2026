module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justice Owusu Agyemang, Jerry John Kponyo,
   Kwame Opuni-Boachie Obour Agyekum, Francisca Adoma Acheampong, Kwame Agyeman-Prempeh Agyekum,
   James Dzisi Gadze, "Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in
   LLM Pipelines", arXiv:2606.03739 (v1), https://arxiv.org/abs/2606.03739v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Integration

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Theoretic Compression Bounds, Asymptotic Limits, and Deduplication

Formalization of the information-theoretic compression bounds, quenching step-size resolution
limits, zero-temperature Boltzmann and Fermi–Dirac convergence, output-side quenching accuracy
under brevity constraints, block-level deduplication savings, and minimum token compression
thresholds from *Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in LLM
Pipelines* (`arXiv:2606.03739v1`).

## Main declarations

- **Compression ratio bounds**: `entropyCompressionRatio`, `entropyCompressionRatio_def`,
  `tokenCompressionRatio`, `tokenCompressionRatio_def`,
  `mutualInfoRV_toReal_le_shannonEntropyRVReal`, `mutualInfoRV_comp_le`,
  `entropy_compressionRatio_le`, `token_compressionRatio_le_of_iIndepFun`,
  `tendsto_compressionBound_one`.
- **Quenching step-size resolution**: `survivalFractionAt`, `survivalFractionAt_def`,
  `survivalFractionAt_zero`, `survivalFractionAt_step_diff`,
  `survivalFractionAt_step_diff_le_first`, `quenchingRate_step_resolution_bound`,
  `quenchingRate_single_token_resolution`.
- **Zero-temperature Boltzmann and Fermi–Dirac limits**: `boltzmannWeight`, `boltzmannWeight_def`,
  `tendsto_boltzmannWeight_ratio_zero`, `fermiDiracProb`, `fermiDiracProb_def`,
  `fermiDiracProb_nonneg`, `fermiDiracProb_le_one`, `tendsto_fermiDiracProb_one_of_gt`,
  `tendsto_fermiDiracProb_zero_of_lt`, `fermiDiracProductPMF`, `fermiDiracProductPMF_def`,
  `fermiDiracProductPMF_apply`, `tendsto_fermiDirac_exact_topK`,
  `tendsto_fermiDirac_symmDiff_gt_zero`, `exists_temp_fermiDirac_symmDiff_lt`.
- **Output-side quenching**: `outputQuenchingRate`, `outputQuenchingRate_def`,
  `outputQuenchingRate_ge_six_tenths`, `le_outputQuenchingRate`, `BrusseeBrevityModel`,
  `brusseeBrevityModel_def`, `brusseeBrevityModel_iff`, `output_quenching_accuracy`,
  `brusseeBrevity_fin20_witness`.
- **Block deduplication**: `isDuplicateBlock`, `isDuplicateBlock_def`, `isDuplicateBlock_zero`,
  `dedupSavedTokens`, `dedupSavedTokens_def`, `dedupSavedTokens_uniform`,
  `expected_dedup_saved_eq`.
- **Minimum compression threshold**: `infoDensity`, `infoDensity_def`, `infoDensity_mem_Icc`,
  `infoDensity_sublinear_redundancy`, `minThresholdTokens`, `minThresholdTokens_def`,
  `min_compression_threshold_repaired`, `threshold_values_corollary`.

## Source correspondence

In `arXiv:2606.03739v1`:
- Section on Compression Ratio Bounds (Compression Ratio Bound): `entropyCompressionRatio`,
  `tokenCompressionRatio`, `mutualInfoRV_toReal_le_shannonEntropyRVReal`,
  `mutualInfoRV_comp_le`, `entropy_compressionRatio_le`,
  `token_compressionRatio_le_of_iIndepFun`, `tendsto_compressionBound_one`.
- Section on Compression Ratio Bounds (Optimal Quenching Rate and Appendix derivation):
  `survivalFractionAt`, `survivalFractionAt_step_diff`, `survivalFractionAt_step_diff_le_first`,
  `quenchingRate_step_resolution_bound`, `quenchingRate_single_token_resolution`.
- Section on Compression Ratio Bounds (Boltzmann-Deterministic Convergence and Appendix proof):
  `boltzmannWeight`, `tendsto_boltzmannWeight_ratio_zero`, `fermiDiracProb`,
  `fermiDiracProductPMF`, `tendsto_fermiDirac_exact_topK`,
  `tendsto_fermiDirac_symmDiff_gt_zero`, `exists_temp_fermiDirac_symmDiff_lt`.
- Section on Output-Side Quenching (Output Quenching and Output Quenching Accuracy):
  `outputQuenchingRate`, `BrusseeBrevityModel`, `output_quenching_accuracy`,
  `brusseeBrevity_fin20_witness`.
- Section on Context Deduplication (Block Deduplication and Dedup Compression):
  `isDuplicateBlock`, `dedupSavedTokens`, `isDuplicateBlock_zero`, `dedupSavedTokens_uniform`,
  `expected_dedup_saved_eq`.
- Section on Minimum Compression Threshold (Information Density, Minimum Compression Threshold,
  and Empirical Threshold Values): `infoDensity`, `infoDensity_mem_Icc`,
  `infoDensity_sublinear_redundancy`, `minThresholdTokens`, `min_compression_threshold_repaired`,
  `threshold_values_corollary`.

## Formalization Notes

1. In the Minimum Compression Threshold result, the source states that
   $n < n_{\min} = \lceil c^2 / (1 - \theta)^2 \rceil$ implies $\mathrm{CR}(n) < 1 - \theta$.
   Because the upper bound $\mathrm{CR}(n) \leq c / \sqrt{n}$ decreases with $n$, it forces
   $\mathrm{CR}(n) < 1 - \theta$ in the opposite regime $n > n_{\min}$ (whereas for
   $1 \leq n < c^2 / (1 - \theta)^2$, the lower bound $1 - \rho \geq c / \sqrt{n}$ implies
   $\rho < \theta$). Both repaired implications are proved in `min_compression_threshold_repaired`.
2. In the Empirical Threshold Values corollary, for $c = 0.8$ and $\theta = 0.85$,
   $c^2 / (1 - \theta)^2 = 256 / 9 \approx 28.44$, whose ceiling is $29$ rather than $28$
   (which is its floor), verified in `threshold_values_corollary`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2606_03739

section CompressionBounds

/-- Information-theoretic entropy compression ratio
$\mathrm{CR}(P, \tilde{P}) = 1 - H_{\mathbb{R}}(\tilde{P}) / H_{\mathbb{R}}(P)$. -/
noncomputable def entropyCompressionRatio {Ω α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Ω → α) (Ptilde : Ω → β) (μ : Measure Ω) : ℝ :=
  1 - InformationTheory.shannonEntropyRVReal Ptilde μ /
    InformationTheory.shannonEntropyRVReal P μ

/-- Definitional unfolding of `entropyCompressionRatio`. -/
lemma entropyCompressionRatio_def {Ω α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Ω → α) (Ptilde : Ω → β) (μ : Measure Ω) :
    entropyCompressionRatio P Ptilde μ =
      1 - InformationTheory.shannonEntropyRVReal Ptilde μ /
        InformationTheory.shannonEntropyRVReal P μ :=
  rfl

/-- Token-count compression ratio $1 - k / n$ when retaining $k$ out of $n$ tokens. -/
noncomputable def tokenCompressionRatio (n k : ℕ) : ℝ :=
  1 - (k : ℝ) / (n : ℝ)

/-- Definitional unfolding of `tokenCompressionRatio`. -/
lemma tokenCompressionRatio_def (n k : ℕ) :
    tokenCompressionRatio n k = 1 - (k : ℝ) / (n : ℝ) :=
  rfl

/-- Mutual information between two random variables into finite measurable singleton spaces never
exceeds the Shannon entropy of the second variable. -/
theorem mutualInfoRV_toReal_le_shannonEntropyRVReal {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (InformationTheory.mutualInfoRV X Y μ).toReal ≤ InformationTheory.shannonEntropyRVReal Y μ := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [InformationTheory.mutualInfoRV_comm hX hY,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hX]
  linarith [InformationTheory.condEntropyRVReal_nonneg Y X μ]

/-- **Data Processing Inequality** for a deterministic compressor $f : \alpha \to \beta$:
post-processing prompt $P$ by $f$ cannot increase mutual information with downstream task $T$. -/
theorem mutualInfoRV_comp_le {Ω α β γ : Type*} [MeasurableSpace Ω] [Finite α] [Finite γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {P : Ω → α} {T : Ω → γ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hP : AEMeasurable P μ) (hT : AEMeasurable T μ) {f : α → β} (hf : Measurable f) :
    (InformationTheory.mutualInfoRV T (f ∘ P) μ).toReal ≤
      (InformationTheory.mutualInfoRV T P μ).toReal :=
  ENNReal.toReal_mono (InformationTheory.mutualInfoRV_ne_top_of_fintype T P μ)
    (InformationTheory.mutualInfoRV_comp_le hT hP measurable_id hf)

/-- **Shannon Compression Ratio Bound**: any deterministic compressor $f : \alpha \to \beta$
preserving task mutual information $I(T; f \circ P) = I(T; P)$ satisfies
$\mathrm{CR}(P, f \circ P) \le 1 - I(T; P) / H(P)$. -/
theorem entropy_compressionRatio_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Finite γ]
    [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Ω → α} {T : Ω → γ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hP : AEMeasurable P μ) (hT : AEMeasurable T μ) {f : α → β} (hf : Measurable f)
    (hpres : (InformationTheory.mutualInfoRV T (f ∘ P) μ).toReal =
      (InformationTheory.mutualInfoRV T P μ).toReal)
    (hH : 0 < InformationTheory.shannonEntropyRVReal P μ) :
    entropyCompressionRatio P (f ∘ P) μ ≤
      1 - (InformationTheory.mutualInfoRV T P μ).toReal /
        InformationTheory.shannonEntropyRVReal P μ := by
  rw [entropyCompressionRatio_def]
  have hmi : (InformationTheory.mutualInfoRV T P μ).toReal ≤
      InformationTheory.shannonEntropyRVReal (f ∘ P) μ := by
    rw [← hpres]
    exact mutualInfoRV_toReal_le_shannonEntropyRVReal hT (hf.comp_aemeasurable hP)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hmi hH.le) 1

private lemma shannonEntropyRVReal_pi_fin_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {β : Fin m → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {U : ∀ i : Fin m, Ω → β i} (hU : ∀ i, AEMeasurable (U i) μ)
    (hind : ProbabilityTheory.iIndepFun U μ) :
    InformationTheory.shannonEntropyRVReal (fun ω i ↦ U i ω) μ =
      ∑ i : Fin m, InformationTheory.shannonEntropyRVReal (U i) μ := by
  rw [InformationTheory.shannonEntropyRVReal_pi_fin hU]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let S : Finset (Fin m) := {i}
  let T : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.val < i.val
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    exact fun h ↦ Nat.lt_irrefl i.val h.2
  have hindST := hind.indepFun_finset₀ S T hdisj hU
  have hind_pair : ProbabilityTheory.IndepFun (U i)
      (fun ω (j : Fin i.val) ↦ U ⟨j.val, j.isLt.trans i.isLt⟩ ω) μ :=
    hindST.comp
      (φ := fun f : ∀ x : S, β x.1 ↦ f ⟨i, Finset.mem_singleton_self i⟩)
      (ψ := fun (g : ∀ y : T, β y.1) (j : Fin i.val) ↦
        g ⟨⟨j.val, j.isLt.trans i.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩⟩)
      Measurable.of_discrete Measurable.of_discrete
  exact (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff (hU i)
    (AEMeasurable.of_eval fun j ↦ hU ⟨j.val, j.isLt.trans i.isLt⟩)).2 hind_pair

/-- **Token-Count Compression Bound for Independent Tokens**: for $n \ge 1$ mutually independent
tokens with common positive marginal entropy $H_1 > 0$, selecting $k$ distinct token positions via
$\iota : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ while preserving task mutual information
yields $1 - k / n \le 1 - I(T; P) / H(P)$. -/
theorem token_compressionRatio_le_of_iIndepFun {Ω α γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Finite γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {n k : ℕ} (hn : 1 ≤ n) (ι : Fin k ↪ Fin n)
    {P : Ω → (Fin n → α)} {T : Ω → γ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hP : AEMeasurable P μ) (hT : AEMeasurable T μ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ P ω i) μ)
    {H₁ : ℝ} (hH₁_pos : 0 < H₁)
    (hH₁ : ∀ i : Fin n, InformationTheory.shannonEntropyRVReal (fun ω ↦ P ω i) μ = H₁)
    (hpres : (InformationTheory.mutualInfoRV T (fun ω (j : Fin k) ↦ P ω (ι j)) μ).toReal =
      (InformationTheory.mutualInfoRV T P μ).toReal) :
    tokenCompressionRatio n k ≤
      1 - (InformationTheory.mutualInfoRV T P μ).toReal /
        InformationTheory.shannonEntropyRVReal P μ := by
  have hPi : ∀ i : Fin n, AEMeasurable (fun ω ↦ P ω i) μ :=
    fun i ↦ (measurable_pi_apply i).comp_aemeasurable hP
  have hHP : InformationTheory.shannonEntropyRVReal P μ = (n : ℝ) * H₁ := by
    rw [show P = fun ω i ↦ P ω i from rfl,
      shannonEntropyRVReal_pi_fin_of_iIndepFun hPi hindep]
    simp [hH₁]
  let f : (Fin n → α) → (Fin k → α) := fun x j ↦ x (ι j)
  have hf : Measurable f := Measurable.of_eval fun j ↦ measurable_pi_apply (ι j)
  have hHfP : InformationTheory.shannonEntropyRVReal (f ∘ P) μ = (k : ℝ) * H₁ := by
    rw [show (f ∘ P) = fun ω (j : Fin k) ↦ P ω (ι j) from rfl,
      shannonEntropyRVReal_pi_fin_of_iIndepFun (fun j ↦ hPi (ι j)) (hindep.precomp ι.injective)]
    simp [hH₁]
  have hCR : tokenCompressionRatio n k = entropyCompressionRatio P (f ∘ P) μ := by
    rw [tokenCompressionRatio_def, entropyCompressionRatio_def, hHP, hHfP,
      mul_div_mul_right _ _ hH₁_pos.ne']
  rw [hCR]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact entropy_compressionRatio_le hP hT hf hpres (hHP ▸ mul_pos hn_pos hH₁_pos)

/-- As the task-information ratio $r = I(P; T) / H(P)$ tends to $0$, the upper bound $1 - r$ on
the achievable compression ratio tends to $1$. -/
theorem tendsto_compressionBound_one :
    Filter.Tendsto (fun r : ℝ ↦ 1 - r) (nhds 0) (nhds 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := nhds (0 : ℝ)))

end CompressionBounds

section OptimalQuenchingRate

/-- Normalized temperature and deterministic survival fraction $f(\tau) = 1 / (1 + \alpha \tau)$ at
quenching step $\tau \in \mathbb{N}$. -/
noncomputable def survivalFractionAt (α : ℝ) (τ : ℕ) : ℝ :=
  1 / (1 + α * (τ : ℝ))

/-- Definitional unfolding of `survivalFractionAt`. -/
lemma survivalFractionAt_def (α : ℝ) (τ : ℕ) :
    survivalFractionAt α τ = 1 / (1 + α * (τ : ℝ)) :=
  rfl

/-- At step $\tau = 0$, the survival fraction equals $1$. -/
@[simp]
lemma survivalFractionAt_zero (α : ℝ) : survivalFractionAt α 0 = 1 := by
  simp [survivalFractionAt_def]

/-- Exact single-step change in survival fraction from $\tau - 1$ to $\tau$ for $\tau \ge 1$ and
$\alpha \ge 0$. -/
theorem survivalFractionAt_step_diff {α : ℝ} {τ : ℕ} (hα : 0 ≤ α) (hτ : 1 ≤ τ) :
    survivalFractionAt α (τ - 1) - survivalFractionAt α τ =
      α / ((1 + α * ((τ - 1 : ℕ) : ℝ)) * (1 + α * (τ : ℝ))) := by
  rw [survivalFractionAt_def, survivalFractionAt_def, Nat.cast_sub hτ, Nat.cast_one]
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hτ)
  have h1 : (0 : ℝ) < 1 + α * ((τ : ℝ) - 1) := by positivity
  have h2 : (0 : ℝ) < 1 + α * (τ : ℝ) := by positivity
  field_simp
  ring

/-- For `0 ≤ α` and `1 ≤ τ`, the single-step drop
`survivalFractionAt α (τ - 1) - survivalFractionAt α τ` is maximized at step `τ = 1`. -/
theorem survivalFractionAt_step_diff_le_first {α : ℝ} {τ : ℕ} (hα : 0 ≤ α) (hτ : 1 ≤ τ) :
    survivalFractionAt α (τ - 1) - survivalFractionAt α τ ≤
      survivalFractionAt α 0 - survivalFractionAt α 1 := by
  rw [survivalFractionAt_step_diff hα hτ, survivalFractionAt_step_diff hα le_rfl]
  simp only [Nat.sub_self, CharP.cast_eq_zero, mul_zero, add_zero, Nat.cast_one, mul_one, one_mul]
  have h1 : (0 : ℝ) < 1 + α := by positivity
  have hτ1 : (0 : ℝ) ≤ ((τ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hτ' : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hden : 1 + α ≤ (1 + α * ((τ - 1 : ℕ) : ℝ)) * (1 + α * (τ : ℝ)) := by
    have ha : (1 : ℝ) ≤ 1 + α * ((τ - 1 : ℕ) : ℝ) := by nlinarith
    have hb : 1 + α ≤ 1 + α * (τ : ℝ) := by nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left hα h1 hden

/-- **Step-Resolution Quenching Rate Bound**: if the first quenching step reduces the survival
fraction by at most $\delta \in (0, 1)$, then the quenching rate satisfies
$\alpha \le \delta / (1 - \delta)$. -/
theorem quenchingRate_step_resolution_bound {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hstep : survivalFractionAt α 0 - survivalFractionAt α 1 ≤ δ) :
    α ≤ δ / (1 - δ) := by
  rw [survivalFractionAt_zero, survivalFractionAt_def, Nat.cast_one, mul_one] at hstep
  have h1α : 0 < 1 + α := by positivity
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hstep' : α / (1 + α) ≤ δ := by
    have heq : 1 - 1 / (1 + α) = α / (1 + α) := by field_simp; ring
    rwa [← heq]
  have hinv : δ⁻¹ ≤ (α / (1 + α))⁻¹ := inv_anti₀ (div_pos hα h1α) hstep'
  have hsub_le : (1 - δ) / δ ≤ α⁻¹ := by
    have h1 : (1 - δ) / δ = δ⁻¹ - 1 := by field_simp [hδ0.ne']
    have h2 : (α / (1 + α))⁻¹ = α⁻¹ + 1 := by field_simp [hα.ne', h1α.ne']
    linarith
  have hfinal : (α⁻¹)⁻¹ ≤ ((1 - δ) / δ)⁻¹ := inv_anti₀ (div_pos h1δ hδ0) hsub_le
  simpa using hfinal

/-- **Single-Token Step Resolution Corollary**: for a prompt of $n \ge 2$ tokens, requiring the
first step to drop at most $1 / n$ of tokens bounds the quenching rate by
$\alpha \le 1 / (n - 1)$. -/
theorem quenchingRate_single_token_resolution {α : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hstep : survivalFractionAt α 0 - survivalFractionAt α 1 ≤ 1 / (n : ℝ)) :
    α ≤ 1 / ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rcases le_or_gt α 0 with hα | hα
  · exact hα.trans (by positivity)
  · have hδ1 : (1 : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      exact Nat.one_lt_cast.mpr (by omega)
    have hbound := quenchingRate_step_resolution_bound hα (by positivity) hδ1 hstep
    have heq : (1 / (n : ℝ)) / (1 - 1 / (n : ℝ)) = 1 / ((n : ℝ) - 1) := by
      field_simp
    rwa [heq] at hbound

end OptimalQuenchingRate

section BoltzmannConvergence

/-- Unnormalized Boltzmann survival weight $\exp(-E / (k_B T))$. -/
noncomputable def boltzmannWeight (kB T E : ℝ) : ℝ :=
  Real.exp (-E / (kB * T))

/-- Definitional unfolding of `boltzmannWeight`. -/
lemma boltzmannWeight_def (kB T E : ℝ) :
    boltzmannWeight kB T E = Real.exp (-E / (kB * T)) :=
  rfl

/-- For two tokens with $E_j < E_i$ and $k_B > 0$, the ratio of Boltzmann weights
$\exp(-E_i / (k_B T)) / \exp(-E_j / (k_B T))$ vanishes as $T \to 0^+$. -/
theorem tendsto_boltzmannWeight_ratio_zero {kB E_i E_j : ℝ} (hE : E_j < E_i) (hkB : 0 < kB) :
    Filter.Tendsto
      (fun T : ℝ ↦ boltzmannWeight kB T E_i / boltzmannWeight kB T E_j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp_eq : (fun T : ℝ ↦ boltzmannWeight kB T E_i / boltzmannWeight kB T E_j) =
      fun T : ℝ ↦ Real.exp (-((E_i - E_j) / kB) * T⁻¹) := by
    ext T
    rw [boltzmannWeight_def, boltzmannWeight_def, ← Real.exp_sub]
    congr 1
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hexp_eq]
  have hc_neg : -((E_i - E_j) / kB) < 0 := neg_neg_of_pos (div_pos (sub_pos.mpr hE) hkB)
  exact Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg hc_neg tendsto_inv_nhdsGT_zero)

/-- Fermi–Dirac survival probability $p(E; T, \mu) = (1 + \exp(-(E - \mu) / (k_B T)))^{-1}$. -/
noncomputable def fermiDiracProb (kB T μ E : ℝ) : ℝ :=
  (1 + Real.exp (-(E - μ) / (kB * T)))⁻¹

/-- Definitional unfolding of `fermiDiracProb`. -/
lemma fermiDiracProb_def (kB T μ E : ℝ) :
    fermiDiracProb kB T μ E = (1 + Real.exp (-(E - μ) / (kB * T)))⁻¹ :=
  rfl

/-- Fermi–Dirac survival probabilities are always nonnegative. -/
lemma fermiDiracProb_nonneg (kB T μ E : ℝ) : 0 ≤ fermiDiracProb kB T μ E := by
  rw [fermiDiracProb_def]
  positivity

/-- Fermi–Dirac survival probabilities never exceed $1$. -/
lemma fermiDiracProb_le_one (kB T μ E : ℝ) : fermiDiracProb kB T μ E ≤ 1 := by
  rw [fermiDiracProb_def]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- For energies above the chemical potential ($\mu < E$) and $k_B > 0$, the Fermi–Dirac survival
probability converges to $1$ as $T \to 0^+$. -/
theorem tendsto_fermiDiracProb_one_of_gt {kB μ E : ℝ} (hμE : μ < E) (hkB : 0 < kB) :
    Filter.Tendsto (fun T : ℝ ↦ fermiDiracProb kB T μ E) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hexp_eq : (fun T : ℝ ↦ fermiDiracProb kB T μ E) =
      fun T : ℝ ↦ (1 + Real.exp (-((E - μ) / kB) * T⁻¹))⁻¹ := by
    ext T
    rw [fermiDiracProb_def]
    congr 3
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hexp_eq]
  have hc_neg : -((E - μ) / kB) < 0 := neg_neg_of_pos (div_pos (sub_pos.mpr hμE) hkB)
  have hexp_zero : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-((E - μ) / kB) * T⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg hc_neg tendsto_inv_nhdsGT_zero)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_zero).inv₀ (by norm_num)

/-- For energies below the chemical potential ($E < \mu$) and $k_B > 0$, the Fermi–Dirac survival
probability converges to $0$ as $T \to 0^+$. -/
theorem tendsto_fermiDiracProb_zero_of_lt {kB μ E : ℝ} (hEμ : E < μ) (hkB : 0 < kB) :
    Filter.Tendsto (fun T : ℝ ↦ fermiDiracProb kB T μ E) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp_eq : (fun T : ℝ ↦ fermiDiracProb kB T μ E) =
      fun T : ℝ ↦ (1 + Real.exp (((μ - E) / kB) * T⁻¹))⁻¹ := by
    ext T
    rw [fermiDiracProb_def]
    congr 3
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hexp_eq]
  have hc_pos : 0 < (μ - E) / kB := div_pos (sub_pos.mpr hEμ) hkB
  have hexp_top : Filter.Tendsto (fun T : ℝ ↦ Real.exp (((μ - E) / kB) * T⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop hc_pos tendsto_inv_nhdsGT_zero)
  exact tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hexp_top)

/-- Product Bernoulli probability mass function on `Fin n → Bool` with independent Fermi–Dirac
token survival probabilities `fermiDiracProb kB T μ (E i)`. -/
noncomputable def fermiDiracProductPMF {n : ℕ} (E : Fin n → ℝ) (kB T μ : ℝ) :
    PMF (Fin n → Bool) :=
  ProbabilityTheory.prodPMF fun i : Fin n ↦
    PMF.ofFintype
      (fun b : Bool ↦
        ENNReal.ofReal (if b then fermiDiracProb kB T μ (E i) else
          1 - fermiDiracProb kB T μ (E i)))
      (by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (fermiDiracProb_nonneg kB T μ (E i))
          (sub_nonneg.2 (fermiDiracProb_le_one kB T μ (E i))),
          add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `fermiDiracProductPMF`. -/
lemma fermiDiracProductPMF_def {n : ℕ} (E : Fin n → ℝ) (kB T μ : ℝ) :
    fermiDiracProductPMF E kB T μ =
      ProbabilityTheory.prodPMF fun i : Fin n ↦
        PMF.ofFintype
          (fun b : Bool ↦
            ENNReal.ofReal (if b then fermiDiracProb kB T μ (E i) else
              1 - fermiDiracProb kB T μ (E i)))
          (by
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
            rw [← ENNReal.ofReal_add (fermiDiracProb_nonneg kB T μ (E i))
              (sub_nonneg.2 (fermiDiracProb_le_one kB T μ (E i))),
              add_sub_cancel, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise evaluation of `fermiDiracProductPMF` on a survival mask `s : Fin n → Bool`. -/
@[simp]
lemma fermiDiracProductPMF_apply {n : ℕ} (E : Fin n → ℝ) (kB T μ : ℝ) (s : Fin n → Bool) :
    fermiDiracProductPMF E kB T μ s =
      ∏ i : Fin n, ENNReal.ofReal
        (if s i then fermiDiracProb kB T μ (E i) else 1 - fermiDiracProb kB T μ (E i)) := by
  rw [fermiDiracProductPMF_def, ProbabilityTheory.prodPMF_apply]
  rfl

/-- **Boltzmann / Fermi–Dirac Zero-Temperature Convergence to Exact Top-K Mask**: if chemical
potential $\mu$ strictly separates the top set $S_{\mathrm{top}}$ from its complement, then as
$T \to 0^+$, the probability under `fermiDiracProductPMF` of drawing the exact indicator
`fun i ↦ decide (i ∈ S_top)` converges to $1$. -/
theorem tendsto_fermiDirac_exact_topK {n : ℕ} (E : Fin n → ℝ) (S_top : Finset (Fin n))
    {kB μ : ℝ} (hkB : 0 < kB)
    (h_above : ∀ i ∈ S_top, μ < E i) (h_below : ∀ j ∉ S_top, E j < μ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (fermiDiracProductPMF E kB T μ (fun i ↦ decide (i ∈ S_top))).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hreal : (fun T : ℝ ↦
      (fermiDiracProductPMF E kB T μ (fun i ↦ decide (i ∈ S_top))).toReal) =
      fun T : ℝ ↦ ∏ i : Fin n,
        if i ∈ S_top then fermiDiracProb kB T μ (E i) else 1 - fermiDiracProb kB T μ (E i) := by
    ext T
    rw [fermiDiracProductPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S_top
    · simp [hi, ENNReal.toReal_ofReal (fermiDiracProb_nonneg kB T μ (E i))]
    · simp [hi, ENNReal.toReal_ofReal (sub_nonneg.2 (fermiDiracProb_le_one kB T μ (E i)))]
  rw [hreal]
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)), Filter.Tendsto
      (fun T : ℝ ↦
        if i ∈ S_top then fermiDiracProb kB T μ (E i) else 1 - fermiDiracProb kB T μ (E i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    intro i _
    by_cases hi : i ∈ S_top
    · simp only [hi, ↓reduceIte]
      exact tendsto_fermiDiracProb_one_of_gt (h_above i hi) hkB
    · simp only [hi, ↓reduceIte]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_fermiDiracProb_zero_of_lt (h_below i hi) hkB)
  simpa using tendsto_finsetProd Finset.univ hcoord

/-- **Symmetric-Difference Concentration at $T \to 0^+$**: under the separation hypotheses of
`tendsto_fermiDirac_exact_topK`, for every $\varepsilon > 0$, the probability that the symmetric
difference between the surviving token set and $S_{\mathrm{top}}$ has cardinality exceeding
$\varepsilon n$ converges to $0$ as $T \to 0^+$. -/
theorem tendsto_fermiDirac_symmDiff_gt_zero {n : ℕ} (E : Fin n → ℝ) (S_top : Finset (Fin n))
    {kB μ : ℝ} (hkB : 0 < kB)
    (h_above : ∀ i ∈ S_top, μ < E i) (h_below : ∀ j ∉ S_top, E j < μ)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun T : ℝ ↦ ∑ s : Fin n → Bool with
        ε * (n : ℝ) < ((symmDiff (Finset.univ.filter fun i ↦ s i) S_top).card : ℝ),
        (fermiDiracProductPMF E kB T μ s).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let sTop : Fin n → Bool := fun i ↦ decide (i ∈ S_top)
  let bad : (Fin n → Bool) → Prop :=
    fun s ↦ ε * (n : ℝ) < ((symmDiff (Finset.univ.filter fun i ↦ s i) S_top).card : ℝ)
  have hsTop_not_bad : ¬ bad sTop := by
    have hset : (Finset.univ.filter fun i ↦ sTop i) = S_top := by
      ext i
      simp [sTop]
    simp [bad, hset, mul_nonneg hε.le (Nat.cast_nonneg n)]
  have hle : ∀ T : ℝ,
      (∑ s : Fin n → Bool with bad s, (fermiDiracProductPMF E kB T μ s).toReal) ≤
        1 - (fermiDiracProductPMF E kB T μ sTop).toReal := by
    intro T
    have hsum1 : (∑ s : Fin n → Bool, (fermiDiracProductPMF E kB T μ s).toReal) = 1 :=
      PMF.sum_toReal_eq_one (fermiDiracProductPMF E kB T μ)
    have hsub : (Finset.univ.filter bad) ⊆ Finset.univ.erase sTop := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_erase]
      refine ⟨fun heq ↦ hsTop_not_bad (heq ▸ hs.2), Finset.mem_univ s⟩
    have hle_erase : (∑ s : Fin n → Bool with bad s, (fermiDiracProductPMF E kB T μ s).toReal) ≤
        ∑ s ∈ Finset.univ.erase sTop, (fermiDiracProductPMF E kB T μ s).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have herase : (∑ s ∈ Finset.univ.erase sTop, (fermiDiracProductPMF E kB T μ s).toReal) =
        1 - (fermiDiracProductPMF E kB T μ sTop).toReal := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun s ↦ (fermiDiracProductPMF E kB T μ s).toReal) (Finset.mem_univ sTop)
      linarith
    exact hle_erase.trans_eq herase
  have hnonneg : ∀ T : ℝ,
      0 ≤ ∑ s : Fin n → Bool with bad s, (fermiDiracProductPMF E kB T μ s).toReal :=
    fun T ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hlim_top : Filter.Tendsto
      (fun T : ℝ ↦ 1 - (fermiDiracProductPMF E kB T μ sTop).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_fermiDirac_exact_topK E S_top hkB h_above h_below)
    rwa [sub_self] at hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_top hnonneg hle

/-- Explicit $(\varepsilon, T_\varepsilon)$ formulation of `tendsto_fermiDirac_symmDiff_gt_zero`:
for every $\varepsilon > 0$, there exists $T_\varepsilon > 0$ such that for all
$0 < T < T_\varepsilon$, the probability of
$|\mathcal{S} \triangle S_{\mathrm{top}}| > \varepsilon n$ is strictly less than $\varepsilon$. -/
theorem exists_temp_fermiDirac_symmDiff_lt {n : ℕ} (E : Fin n → ℝ) (S_top : Finset (Fin n))
    {kB μ : ℝ} (hkB : 0 < kB)
    (h_above : ∀ i ∈ S_top, μ < E i) (h_below : ∀ j ∉ S_top, E j < μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T_eps > 0, ∀ T : ℝ, 0 < T → T < T_eps →
      (∑ s : Fin n → Bool with
        ε * (n : ℝ) < ((symmDiff (Finset.univ.filter fun i ↦ s i) S_top).card : ℝ),
        (fermiDiracProductPMF E kB T μ s).toReal) < ε := by
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_fermiDirac_symmDiff_gt_zero E S_top hkB h_above h_below hε) ε hε
  obtain ⟨δ, hδ, hball⟩ := hlim
  refine ⟨δ, hδ, fun T hT0 hTδ ↦ ?_⟩
  have hmem : T ∈ Set.Ioi (0 : ℝ) := hT0
  have hdist : dist T 0 < δ := by simpa [Real.dist_eq, abs_of_pos hT0] using hTδ
  have hres := hball hmem hdist
  rw [Real.dist_eq, sub_zero] at hres
  exact (le_abs_self _).trans_lt hres

end BoltzmannConvergence

section OutputQuenching

/-- Output-side quenching rate $\alpha_{\mathrm{out}} = \max(\alpha, 0.6)$. -/
def outputQuenchingRate (α : ℝ) : ℝ :=
  max α 0.6

/-- Definitional unfolding of `outputQuenchingRate`. -/
lemma outputQuenchingRate_def (α : ℝ) :
    outputQuenchingRate α = max α 0.6 :=
  rfl

/-- The output quenching rate is always at least $0.6$. -/
lemma outputQuenchingRate_ge_six_tenths (α : ℝ) : 0.6 ≤ outputQuenchingRate α :=
  le_max_right α 0.6

/-- The output quenching rate is at least the base quenching rate $\alpha$. -/
lemma le_outputQuenchingRate (α : ℝ) : α ≤ outputQuenchingRate α :=
  le_max_left α 0.6

/-- Brevity constraint model for output-side quenching: a core token set `core` strictly dominates
non-core fluff tokens in energy, removes $75\% \pm 5\%$ of output tokens, and preserves or
improves downstream accuracy relative to the full response. -/
def BrusseeBrevityModel {m : ℕ} (E : Fin m → ℝ) (core : Finset (Fin m))
    (acc : Finset (Fin m) → ℝ) : Prop :=
  (∀ i ∈ core, ∀ j ∉ core, E j < E i) ∧
    |((1 : ℝ) - (core.card : ℝ) / (m : ℝ)) - 0.75| ≤ 0.05 ∧
    (∀ S : Finset (Fin m), core ⊆ S → acc Finset.univ ≤ acc S)

/-- Definitional unfolding of `BrusseeBrevityModel`. -/
lemma brusseeBrevityModel_def {m : ℕ} (E : Fin m → ℝ) (core : Finset (Fin m))
    (acc : Finset (Fin m) → ℝ) :
    BrusseeBrevityModel E core acc =
      ((∀ i ∈ core, ∀ j ∉ core, E j < E i) ∧
        |((1 : ℝ) - (core.card : ℝ) / (m : ℝ)) - 0.75| ≤ 0.05 ∧
        (∀ S : Finset (Fin m), core ⊆ S → acc Finset.univ ≤ acc S)) :=
  rfl

/-- Characterization of `BrusseeBrevityModel`. -/
@[simp]
lemma brusseeBrevityModel_iff {m : ℕ} (E : Fin m → ℝ) (core : Finset (Fin m))
    (acc : Finset (Fin m) → ℝ) :
    BrusseeBrevityModel E core acc ↔
      (∀ i ∈ core, ∀ j ∉ core, E j < E i) ∧
        |((1 : ℝ) - (core.card : ℝ) / (m : ℝ)) - 0.75| ≤ 0.05 ∧
        (∀ S : Finset (Fin m), core ⊆ S → acc Finset.univ ≤ acc S) :=
  Iff.rfl

/-- **Output Quenching Accuracy**: for any base rate $\alpha$, `outputQuenchingRate α ≥ 0.6`, and
under `BrusseeBrevityModel`, any top-`core.card` subset $S$ selected by descending energy equals
`core`, achieves $75\% \pm 5\%$ token reduction, and preserves or improves accuracy. -/
theorem output_quenching_accuracy (α : ℝ) {m : ℕ} {E : Fin m → ℝ} {core : Finset (Fin m)}
    {acc : Finset (Fin m) → ℝ} (hmodel : BrusseeBrevityModel E core acc)
    {S : Finset (Fin m)} (hcard : S.card = core.card)
    (htop : ∀ i ∈ S, ∀ j ∉ S, E j ≤ E i) :
    0.6 ≤ outputQuenchingRate α ∧ S = core ∧
      |((1 : ℝ) - (S.card : ℝ) / (m : ℝ)) - 0.75| ≤ 0.05 ∧ acc Finset.univ ≤ acc S := by
  have hSeq : S = core := by
    suffices hsub : core ⊆ S from (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    by_contra hnot
    obtain ⟨i₀, hi₀_core, hi₀_notS⟩ := Finset.not_subset.mp hnot
    have hnotS : ¬ S ⊆ core := fun hSsub ↦
      hi₀_notS (Finset.eq_of_subset_of_card_le hSsub hcard.symm.le ▸ hi₀_core)
    obtain ⟨j₀, hj₀_S, hj₀_notCore⟩ := Finset.not_subset.mp hnotS
    have hlt : E j₀ < E i₀ := hmodel.1 i₀ hi₀_core j₀ hj₀_notCore
    have hle : E i₀ ≤ E j₀ := htop j₀ hj₀_S i₀ hi₀_notS
    linarith
  subst hSeq
  exact ⟨outputQuenchingRate_ge_six_tenths α, rfl, hmodel.2.1,
    hmodel.2.2 S Finset.Subset.rfl⟩

/-- Concrete $20$-token witness for `BrusseeBrevityModel` with $5$ core tokens ($75\%$ compression)
where pruning verbosity strictly increases accuracy from $0.85$ to $1.00$. -/
theorem brusseeBrevity_fin20_witness :
    ∃ (E : Fin 20 → ℝ) (core : Finset (Fin 20)) (acc : Finset (Fin 20) → ℝ),
      BrusseeBrevityModel E core acc ∧ core.card = 5 ∧
        (1 : ℝ) - (core.card : ℝ) / (20 : ℝ) = 0.75 ∧
        acc Finset.univ = 0.85 ∧ acc core = 1 ∧ acc Finset.univ < acc core := by
  let core : Finset (Fin 20) := Finset.univ.filter fun i : Fin 20 ↦ i.1 < 5
  let E : Fin 20 → ℝ := fun i ↦ if i.1 < 5 then 1 else 0
  let acc : Finset (Fin 20) → ℝ :=
    fun S ↦ if core ⊆ S then 1 - 0.15 * (((S \ core).card : ℝ) / 15) else 0
  have hcore_card : core.card = 5 := by decide
  have huniv_diff : (Finset.univ \ core).card = 15 := by decide
  have hacc_univ : acc Finset.univ = 0.85 := by
    simp only [acc, Finset.subset_univ, ↓reduceIte, huniv_diff]
    norm_num
  have hacc_core : acc core = 1 := by
    simp only [acc, Finset.Subset.rfl, ↓reduceIte, Finset.sdiff_self, Finset.card_empty]
    norm_num
  refine ⟨E, core, acc, ⟨?_, ?_, ?_⟩, hcore_card, ?_, hacc_univ, hacc_core, ?_⟩
  · intro i hi j hj
    have hi' : i.1 < 5 := (Finset.mem_filter.mp hi).2
    have hj' : ¬ j.1 < 5 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    simp only [E, hi', ↓reduceIte, hj']
    norm_num
  · rw [hcore_card]
    norm_num
  · intro S hS
    rw [hacc_univ]
    simp only [acc, hS, ↓reduceIte]
    have hcard_le : ((S \ core).card : ℝ) ≤ 15 := by
      have hsub : S \ core ⊆ Finset.univ \ core :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl
      have hnat : (S \ core).card ≤ 15 := (Finset.card_le_card hsub).trans_eq huniv_diff
      exact Nat.cast_le.mpr hnat
    linarith
  · rw [hcore_card]
    norm_num
  · linarith

end OutputQuenching

section BlockDeduplication

/-- Indicator returning `true` iff block $j$ matches an earlier block $i < j$ under hash `hash`. -/
def isDuplicateBlock {M : ℕ} {H : Type*} [DecidableEq H] (hash : Fin M → H) (j : Fin M) : Bool :=
  decide (∃ i : Fin M, i.1 < j.1 ∧ hash i = hash j)

/-- Definitional unfolding of `isDuplicateBlock`. -/
lemma isDuplicateBlock_def {M : ℕ} {H : Type*} [DecidableEq H] (hash : Fin M → H) (j : Fin M) :
    isDuplicateBlock hash j = decide (∃ i : Fin M, i.1 < j.1 ∧ hash i = hash j) :=
  rfl

/-- The initial block $j = 0$ is never marked as a duplicate. -/
@[simp]
lemma isDuplicateBlock_zero {M : ℕ} {H : Type*} [DecidableEq H] (hash : Fin M → H) (hM : 0 < M) :
    isDuplicateBlock hash ⟨0, hM⟩ = false := by
  simp [isDuplicateBlock_def]

/-- Total token count saved across $M$ blocks by replacing duplicate blocks with references. -/
def dedupSavedTokens {M : ℕ} {H : Type*} [DecidableEq H] (hash : Fin M → H)
    (len : Fin M → ℕ) : ℕ :=
  ∑ j : Fin M, if isDuplicateBlock hash j then len j else 0

/-- Definitional unfolding of `dedupSavedTokens`. -/
lemma dedupSavedTokens_def {M : ℕ} {H : Type*} [DecidableEq H] (hash : Fin M → H)
    (len : Fin M → ℕ) :
    dedupSavedTokens hash len = ∑ j : Fin M, if isDuplicateBlock hash j then len j else 0 :=
  rfl

/-- When all blocks have uniform token length $\ell$, the saved token count equals the number of
duplicate blocks multiplied by $\ell$. -/
theorem dedupSavedTokens_uniform {M : ℕ} {H : Type*} [DecidableEq H] (hash : Fin M → H) (ℓ : ℕ) :
    dedupSavedTokens hash (fun _ ↦ ℓ) =
      (Finset.univ.filter fun j : Fin M ↦ isDuplicateBlock hash j = true).card * ℓ := by
  rw [dedupSavedTokens_def, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- **Expected Deduplication Savings**: across the $M - 1$ potentially duplicate blocks after the
first block, if duplicate indicators $I_j$ and block lengths $L_j$ are independent and integrable
with $\mathbb{E}[I_j] = p_{\mathrm{rep}}$ and $\mathbb{E}[L_j] = \bar{\ell}$, then
$\mathbb{E}[\sum_{j=0}^{M-2} I_j L_j] = p_{\mathrm{rep}} \cdot (M - 1) \cdot \bar{\ell}$. -/
theorem expected_dedup_saved_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ) (I L : Fin (M - 1) → Ω → ℝ)
    (hI_int : ∀ j, Integrable (I j) P) (hL_int : ∀ j, Integrable (L j) P)
    (hindep : ∀ j, ProbabilityTheory.IndepFun (I j) (L j) P)
    {p_rep l_bar : ℝ} (hI_mean : ∀ j, ∫ ω, I j ω ∂P = p_rep)
    (hL_mean : ∀ j, ∫ ω, L j ω ∂P = l_bar) :
    ∫ ω, (∑ j : Fin (M - 1), I j ω * L j ω) ∂P = p_rep * ((M - 1 : ℕ) : ℝ) * l_bar := by
  have hprod_int : ∀ j ∈ (Finset.univ : Finset (Fin (M - 1))),
      Integrable (fun ω ↦ I j ω * L j ω) P :=
    fun j _ ↦ (hindep j).integrable_mul (hI_int j) (hL_int j)
  rw [integral_finsetSum Finset.univ hprod_int]
  have hterm : ∀ j : Fin (M - 1), ∫ ω, I j ω * L j ω ∂P = p_rep * l_bar := fun j ↦ by
    rw [(hindep j).integral_fun_mul_eq_mul_integral
      (hI_int j).aestronglyMeasurable (hL_int j).aestronglyMeasurable, hI_mean j, hL_mean j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end BlockDeduplication

section MinimumThreshold

/-- Task-relevant information density $\rho(P; T) = I(P; T) / H(P)$. -/
noncomputable def infoDensity {Ω α β : Type*} [Fintype α]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Ω → α) (T : Ω → β) (μ : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV P T μ).toReal / InformationTheory.shannonEntropyRVReal P μ

/-- Definitional unfolding of `infoDensity`. -/
lemma infoDensity_def {Ω α β : Type*} [Fintype α]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Ω → α) (T : Ω → β) (μ : Measure Ω) :
    infoDensity P T μ =
      (InformationTheory.mutualInfoRV P T μ).toReal / InformationTheory.shannonEntropyRVReal P μ :=
  rfl

/-- Under a probability measure, the information density $\rho(P; T)$ always lies in $[0, 1]$. -/
theorem infoDensity_mem_Icc {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Ω → α} {T : Ω → β} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hP : AEMeasurable P μ) (hT : AEMeasurable T μ) :
    infoDensity P T μ ∈ Set.Icc 0 1 := by
  rw [infoDensity_def, Set.mem_Icc]
  have hH_nn : 0 ≤ InformationTheory.shannonEntropyRVReal P μ :=
    InformationTheory.shannonEntropyReal_nonneg _
  refine ⟨div_nonneg ENNReal.toReal_nonneg hH_nn, ?_⟩
  rw [InformationTheory.mutualInfoRV_comm hP hT]
  exact div_le_one_of_le₀ (mutualInfoRV_toReal_le_shannonEntropyRVReal hT hP) hH_nn

/-- Sublinear redundancy decomposition for information density: when total entropy is $n H_1$
and task mutual information is $n I_1 - \alpha \sqrt{n}$ ($n \ge 1, H_1 > 0$), the ratio equals
$I_1 / H_1 - (\alpha / H_1) / \sqrt{n}$. -/
theorem infoDensity_sublinear_redundancy {n : ℕ} (hn : 1 ≤ n) {H₁ I₁ α : ℝ}
    (hH₁ : 0 < H₁) :
    ((n : ℝ) * I₁ - α * Real.sqrt n) / ((n : ℝ) * H₁) =
      I₁ / H₁ - (α / H₁) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  field_simp [hn_pos.ne', hH₁.ne', hsqrt_pos.ne']
  calc
    Real.sqrt n * ((n : ℝ) * I₁ - α * Real.sqrt n)
        = (n : ℝ) * (I₁ * Real.sqrt n) - α * (Real.sqrt n * Real.sqrt n) := by ring
    _ = (n : ℝ) * (I₁ * Real.sqrt n - α) := by rw [hsq]; ring

/-- Minimum token threshold $n_{\min}(c, \theta) = \lceil c^2 / (1 - \theta)^2 \rceil$. -/
noncomputable def minThresholdTokens (c θ : ℝ) : ℕ :=
  Nat.ceil (c ^ 2 / (1 - θ) ^ 2)

/-- Definitional unfolding of `minThresholdTokens`. -/
lemma minThresholdTokens_def (c θ : ℝ) :
    minThresholdTokens c θ = Nat.ceil (c ^ 2 / (1 - θ) ^ 2) :=
  rfl

/-- **Minimum Compression Threshold (Repaired)**: for $c > 0$ and $\theta < 1$:
(1) above the threshold ($n_{\min}(c, \theta) < n$), the asymptotic bound
$\mathrm{CR} \le c / \sqrt{n}$ guarantees $\mathrm{CR} < 1 - \theta$;
(2) below the threshold ($1 \le n < c^2 / (1 - \theta)^2$), the redundancy bound
$1 - \rho \ge c / \sqrt{n}$ forces $\rho < \theta$. -/
theorem min_compression_threshold_repaired {c θ : ℝ} (hc : 0 < c) (hθ : θ < 1) :
    (∀ {n : ℕ} {CR : ℝ}, CR ≤ c / Real.sqrt n → minThresholdTokens c θ < n → CR < 1 - θ) ∧
      (∀ {n : ℕ} {ρ : ℝ}, 1 ≤ n → (n : ℝ) < c ^ 2 / (1 - θ) ^ 2 →
        1 - ρ ≥ c / Real.sqrt n → ρ < θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hratio_pos : 0 < c / (1 - θ) := div_pos hc h1θ
  refine ⟨?_, ?_⟩
  · intro n CR hCR hn
    have hlt_n : c ^ 2 / (1 - θ) ^ 2 < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)
    have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hlt_n
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsq_lt : (c / (1 - θ)) ^ 2 < (Real.sqrt n) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      exact hlt_n
    have hdiv_lt : c / (1 - θ) < Real.sqrt n :=
      lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le hsq_lt
    have hcr_lt : c / Real.sqrt n < 1 - θ := by
      rw [div_lt_iff₀ hsqrt_pos]
      rw [div_lt_iff₀ h1θ] at hdiv_lt
      linarith
    exact hCR.trans_lt hcr_lt
  · intro n ρ hn1 hn_lt hρ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsq_lt : (Real.sqrt n) ^ 2 < (c / (1 - θ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      exact hn_lt
    have hsqrt_lt : Real.sqrt n < c / (1 - θ) :=
      lt_of_pow_lt_pow_left₀ 2 hratio_pos.le hsq_lt
    have h1θ_lt : 1 - θ < c / Real.sqrt n := by
      rw [lt_div_iff₀ hsqrt_pos]
      rw [lt_div_iff₀ h1θ] at hsqrt_lt
      linarith
    linarith

/-- **Empirical Threshold Values Corollary**: for $c = 0.8$,
$\lceil 0.8^2 / (1 - 0.85)^2 \rceil = 29$ (while $\lfloor 0.8^2 / (1 - 0.85)^2 \rfloor = 28$),
$\lceil 0.8^2 / (1 - 0.90)^2 \rceil = 64$, and $\lceil 0.8^2 / (1 - 0.95)^2 \rceil = 256$. -/
theorem threshold_values_corollary :
    minThresholdTokens 0.8 0.85 = 29 ∧
      Nat.floor ((0.8 : ℝ) ^ 2 / (1 - 0.85) ^ 2) = 28 ∧
      minThresholdTokens 0.8 0.90 = 64 ∧
      minThresholdTokens 0.8 0.95 = 256 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minThresholdTokens_def, Nat.ceil_eq_iff (R := ℝ) (by norm_num)]
    norm_num
  · rw [Nat.floor_eq_iff (R := ℝ) (by norm_num)]
    norm_num
  · rw [minThresholdTokens_def, Nat.ceil_eq_iff (R := ℝ) (by norm_num)]
    norm_num
  · rw [minThresholdTokens_def, Nat.ceil_eq_iff (R := ℝ) (by norm_num)]
    norm_num

end MinimumThreshold

end Papers.arxiv_2606_03739

end
