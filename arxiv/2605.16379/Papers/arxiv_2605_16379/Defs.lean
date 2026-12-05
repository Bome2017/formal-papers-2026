module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Li, Zhengqi Sun, Xiaotie Deng, "An
   Information-Theoretic Criterion for Efficient Data Synthesis", arXiv:2605.16379 (v1),
   https://arxiv.org/abs/2605.16379v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo

/-!
# Definitions for Information-Theoretic Synthetic Data Analysis

Core definitions and definitional APIs for Hanyu Li, Zhengqi Sun, and Xiaotie Deng,
*An Information-Theoretic Criterion for Efficient Data Synthesis* (`arXiv:2605.16379v1`).

## Main declarations

- Section 3 (Data Processing Inequality framework, `sections/theory.tex`):
  - `Papers.arxiv_2605_16379.IsInformationClosed`: Markov chain $X \to D \to Z$ expressed via
    vanishing conditional mutual information $I(X; Z \mid D) = 0$.
  - `Papers.arxiv_2605_16379.IsClosedSelfTrainingChain`: iterative closed-loop Markov chain
    $X \to Z_t \to D^{\mathrm{syn}}_t \to Z_{t+1}$.
  - `Papers.arxiv_2605_16379.IsInformationOpen`: positive residual conditional mutual information
    $I(X; S \mid D) > 0$.
  - `Papers.arxiv_2605_16379.IsOpenPipelineMarkov`: Markov chain $X \to (D, S) \to Z$ for training
    with an external signal $S$.
  - `Papers.arxiv_2605_16379.rftAcceptedPMF`, `Papers.arxiv_2605_16379.rlvrAdvantage`:
    rejection-sampling filtered output distribution and RLVR advantage function.
- Section 4 (Information Injection Efficiency, `sections/efficiency.tex`):
  - `Papers.arxiv_2605_16379.TaskRelevantPartition`: measurable finite partition
    $\pi = \{C_1, \dots, C_K\}$ of the output space $\mathcal{Y}$, with induced quotient map
    `quotientIndex` ($[Y]_\pi$).
  - `Papers.arxiv_2605_16379.IsPiMeasurableSignal`: $\pi$-measurability of a supervision signal
    $S = g(Q, [Y]_\pi)$.
  - `Papers.arxiv_2605_16379.taskRelevantEfficiency`: task-relevant efficiency ratio
    $\eta_\pi(S) = I([Y]_\pi; S \mid Q) / I(Y; S \mid Q)$.
  - `Papers.arxiv_2605_16379.acceptRejectPartition`,
    `Papers.arxiv_2605_16379.highMetaSignal`,
    `Papers.arxiv_2605_16379.lowMetaSignal`: binary accept/reject partition and high vs. low
    meta-level indicator signals.

## Source correspondence

- `sections/theory.tex` (lines 16–20, 43–46, 61, 69–75, 106–115):
  `IsInformationClosed`, `IsClosedSelfTrainingChain`, `IsInformationOpen`, `IsOpenPipelineMarkov`,
  `rftAcceptedPMF`, `rlvrAdvantage`.
- `sections/efficiency.tex` (lines 18, 29, 53–58, 69; `\label{def:partition}`):
  `TaskRelevantPartition`, `TaskRelevantPartition.quotientIndex`,
  `TaskRelevantPartition.quotientRV`, `IsPiMeasurableSignal`, `taskRelevantEfficiency`,
  `acceptRejectPartition`, `highMetaSignal`, `lowMetaSignal`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_16379

section TheoryDefinitions

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- A training pipeline mapping observations `D` to learned model state `Z` is
**information-closed** with respect to the underlying source `X` under `P` if `X → D → Z` forms a
Markov chain, captured by vanishing conditional mutual information $I_P(X; Z \mid D) = 0$. -/
def IsInformationClosed (X : Ω → α) (Z : Ω → β) (D : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  condMutualInfoRV X Z D P = 0

/-- Definitional unfolding of `IsInformationClosed`. -/
theorem isInformationClosed_def (X : Ω → α) (Z : Ω → β) (D : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsInformationClosed X Z D P = (condMutualInfoRV X Z D P = 0) :=
  (rfl)

/-- Characterization of `IsInformationClosed` as vanishing conditional mutual information. -/
@[simp, grind =]
theorem isInformationClosed_iff (X : Ω → α) (Z : Ω → β) (D : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsInformationClosed X Z D P ↔ condMutualInfoRV X Z D P = 0 :=
  Iff.rfl

/-- On a standard Borel probability space, `IsInformationClosed X Z D P` holds if and only if
`X` and `Z` are conditionally independent given `D` (`P(Z | X, D) = P(Z | D)`). -/
theorem isInformationClosed_iff_condIndepFun [StandardBorelSpace Ω]
    {X : Ω → α} {Z : Ω → β} {D : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : Measurable X) (hZ : Measurable Z) (hD : Measurable D) :
    IsInformationClosed X Z D P ↔ X ⟂ᵢ[D, hD; P] Z :=
  condMutualInfoRV_eq_zero_iff_condIndepFun hX hZ hD

/-- An iterative self-training loop $(Z_t, D^{\mathrm{syn}}_t)_{t \in \mathbb{N}}$ is an
**information-closed self-training chain** for `X` under `P` if at every step `t`,
$X \to Z_t \to D^{\mathrm{syn}}_t \to Z_{t+1}$ forms a Markov chain, i.e., both
$I_P(X; D^{\mathrm{syn}}_t \mid Z_t) = 0$ and $I_P(X; Z_{t+1} \mid D^{\mathrm{syn}}_t) = 0$. -/
def IsClosedSelfTrainingChain (X : Ω → α) (Z : ℕ → Ω → β) (D_syn : ℕ → Ω → δ)
    [StandardBorelSpace δ] [Nonempty δ] (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∀ t : ℕ, condMutualInfoRV X (D_syn t) (Z t) P = 0 ∧
    condMutualInfoRV X (Z (t + 1)) (D_syn t) P = 0

/-- Definitional unfolding of `IsClosedSelfTrainingChain`. -/
theorem isClosedSelfTrainingChain_def (X : Ω → α) (Z : ℕ → Ω → β) (D_syn : ℕ → Ω → δ)
    [StandardBorelSpace δ] [Nonempty δ] (P : Measure Ω) [IsFiniteMeasure P] :
    IsClosedSelfTrainingChain X Z D_syn P =
      ∀ t : ℕ, condMutualInfoRV X (D_syn t) (Z t) P = 0 ∧
        condMutualInfoRV X (Z (t + 1)) (D_syn t) P = 0 :=
  (rfl)

/-- Characterization of `IsClosedSelfTrainingChain`. -/
@[simp, grind =]
theorem isClosedSelfTrainingChain_iff (X : Ω → α) (Z : ℕ → Ω → β) (D_syn : ℕ → Ω → δ)
    [StandardBorelSpace δ] [Nonempty δ] (P : Measure Ω) [IsFiniteMeasure P] :
    IsClosedSelfTrainingChain X Z D_syn P ↔
      ∀ t : ℕ, condMutualInfoRV X (D_syn t) (Z t) P = 0 ∧
        condMutualInfoRV X (Z (t + 1)) (D_syn t) P = 0 :=
  Iff.rfl

/-- A synthetic-data pipeline incorporating an external signal `S` beyond observations `D` is
**information-open** with respect to `X` under `P` if $I_P(X; S \mid D) > 0$. -/
def IsInformationOpen (X : Ω → α) (S : Ω → β) (D : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  0 < condMutualInfoRV X S D P

/-- Definitional unfolding of `IsInformationOpen`. -/
theorem isInformationOpen_def (X : Ω → α) (S : Ω → β) (D : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsInformationOpen X S D P = (0 < condMutualInfoRV X S D P) :=
  (rfl)

/-- Characterization of `IsInformationOpen` via positive conditional mutual information. -/
@[simp, grind =]
theorem isInformationOpen_iff (X : Ω → α) (S : Ω → β) (D : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsInformationOpen X S D P ↔ 0 < condMutualInfoRV X S D P :=
  Iff.rfl

/-- `IsInformationOpen X S D P` is the negation of `IsInformationClosed X S D P`. -/
theorem isInformationOpen_iff_not_isInformationClosed (X : Ω → α) (S : Ω → β) (D : Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    IsInformationOpen X S D P ↔ ¬ IsInformationClosed X S D P := by
  rw [isInformationOpen_iff, isInformationClosed_iff, pos_iff_ne_zero]

/-- When $I_P(X; S \mid D) < \infty$, `IsInformationOpen X S D P` holds if and only if its
real value is strictly positive. -/
theorem isInformationOpen_iff_toReal_pos {X : Ω → α} {S : Ω → β} {D : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hfin : condMutualInfoRV X S D P ≠ ∞) :
    IsInformationOpen X S D P ↔ 0 < (condMutualInfoRV X S D P).toReal := by
  rw [isInformationOpen_iff, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ⟨h, hfin.lt_top⟩, fun h ↦ h.1⟩

/-- A pipeline using observations `D` and external signal `S` to produce `Z` satisfies the
**open-pipeline Markov condition** $X \to (D, S) \to Z$ when $I_P(X; Z \mid (D, S)) = 0$. -/
def IsOpenPipelineMarkov (X : Ω → α) (D : Ω → γ) (S : Ω → δ) (Z : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  condMutualInfoRV X Z (fun ω ↦ (D ω, S ω)) P = 0

/-- Definitional unfolding of `IsOpenPipelineMarkov`. -/
theorem isOpenPipelineMarkov_def (X : Ω → α) (D : Ω → γ) (S : Ω → δ) (Z : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsOpenPipelineMarkov X D S Z P = (condMutualInfoRV X Z (fun ω ↦ (D ω, S ω)) P = 0) :=
  (rfl)

/-- Characterization of `IsOpenPipelineMarkov`. -/
@[simp, grind =]
theorem isOpenPipelineMarkov_iff (X : Ω → α) (D : Ω → γ) (S : Ω → δ) (Z : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsOpenPipelineMarkov X D S Z P ↔ condMutualInfoRV X Z (fun ω ↦ (D ω, S ω)) P = 0 :=
  Iff.rfl

end TheoryDefinitions

section TrainingSignals

/-- Rejection-sampling fine-tuning (RFT) filtered output distribution
$\pi^{\mathrm{acc}}(y \mid x, S) \propto \pi(y \mid x) \, a(x, y; S)$ obtained by conditioning a
model proposal `π : PMF 𝒴` on the binary acceptance set `{y | accept y = true}`. -/
noncomputable def rftAcceptedPMF {𝒴 : Type*} (π : PMF 𝒴) (accept : 𝒴 → Bool)
    (hne : ∃ y ∈ π.support, accept y = true) : PMF 𝒴 :=
  π.filter {y : 𝒴 | accept y = true} (let ⟨y, hy, ha⟩ := hne; ⟨y, ha, hy⟩)

/-- Definitional unfolding of `rftAcceptedPMF`. -/
theorem rftAcceptedPMF_def {𝒴 : Type*} (π : PMF 𝒴) (accept : 𝒴 → Bool)
    (hne : ∃ y ∈ π.support, accept y = true) :
    rftAcceptedPMF π accept hne =
      π.filter {y : 𝒴 | accept y = true} (let ⟨y, hy, ha⟩ := hne; ⟨y, ha, hy⟩) :=
  (rfl)

/-- Evaluation of `rftAcceptedPMF` at any candidate output `y`: rejected outputs receive mass `0`,
and accepted outputs are reweighted proportionally to `π y`. -/
@[simp]
theorem rftAcceptedPMF_apply {𝒴 : Type*} (π : PMF 𝒴) (accept : 𝒴 → Bool)
    (hne : ∃ y ∈ π.support, accept y = true) (y : 𝒴) :
    rftAcceptedPMF π accept hne y =
      (if accept y = true then π y else 0) * (∑' y', if accept y' = true then π y' else 0)⁻¹ := by
  classical
  rw [rftAcceptedPMF_def, PMF.filter_apply]
  simp [Set.indicator_apply]

/-- Advantage function $A(x, y; S) := r(x, y; S) - b(x)$ relative to a prompt baseline `b x` in
reinforcement learning with verifiable rewards (RLVR). -/
def rlvrAdvantage {𝓧 𝒴 𝒮 : Type*} (r : 𝓧 → 𝒴 → 𝒮 → ℝ) (b : 𝓧 → ℝ)
    (x : 𝓧) (y : 𝒴) (s : 𝒮) : ℝ :=
  r x y s - b x

/-- Definitional unfolding of `rlvrAdvantage`. -/
theorem rlvrAdvantage_def {𝓧 𝒴 𝒮 : Type*} (r : 𝓧 → 𝒴 → 𝒮 → ℝ) (b : 𝓧 → ℝ)
    (x : 𝓧) (y : 𝒴) (s : 𝒮) :
    rlvrAdvantage r b x y s = r x y s - b x :=
  (rfl)

/-- Pointwise evaluation of `rlvrAdvantage`. -/
@[simp, grind =]
theorem rlvrAdvantage_apply {𝓧 𝒴 𝒮 : Type*} (r : 𝓧 → 𝒴 → 𝒮 → ℝ) (b : 𝓧 → ℝ)
    (x : 𝓧) (y : 𝒴) (s : 𝒮) :
    rlvrAdvantage r b x y s = r x y s - b x :=
  (rfl)

end TrainingSignals

section EfficiencyDefinitions

/-- A finite measurable **partition** $\pi = \{C_1, \dots, C_K\}$ of an output space `𝒴` into
`K` pairwise-disjoint measurable blocks covering `Set.univ`. -/
@[ext]
structure TaskRelevantPartition (𝒴 : Type*) [MeasurableSpace 𝒴] (K : ℕ) where
  /-- The `K` partition blocks `C_k ⊆ 𝒴`. -/
  blocks : Fin K → Set 𝒴
  /-- Each partition block `C_k` is measurable. -/
  measurable_blocks : ∀ k : Fin K, MeasurableSet (blocks k)
  /-- Distinct blocks are pairwise disjoint. -/
  disjoint_blocks : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j)
  /-- The blocks cover the entire output space `𝒴`. -/
  union_blocks : (⋃ k : Fin K, blocks k) = Set.univ

/-- A partition `π` is **compatible with an external evaluation criterion** `eval : 𝒴 → E` when
`eval` assigns the same judgment to all outputs within each block of `π`. -/
def TaskRelevantPartition.IsCompatibleWith {𝒴 E : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (eval : 𝒴 → E) : Prop :=
  ∀ k : Fin K, ∀ y₁ ∈ π.blocks k, ∀ y₂ ∈ π.blocks k, eval y₁ = eval y₂

/-- Definitional unfolding of `TaskRelevantPartition.IsCompatibleWith`. -/
theorem TaskRelevantPartition.isCompatibleWith_def {𝒴 E : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (eval : 𝒴 → E) :
    π.IsCompatibleWith eval =
      (∀ k : Fin K, ∀ y₁ ∈ π.blocks k, ∀ y₂ ∈ π.blocks k, eval y₁ = eval y₂) :=
  (rfl)

/-- Canonical task-relevant partition induced by the fibers of a measurable criterion
`eval : 𝒴 → Fin K`. -/
def TaskRelevantPartition.ofMeasurableCriterion {𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (eval : 𝒴 → Fin K) (heval : Measurable eval) : TaskRelevantPartition 𝒴 K where
  blocks k := eval ⁻¹' {k}
  measurable_blocks k := heval (measurableSet_singleton k)
  disjoint_blocks k₁ k₂ hne := by
    dsimp only
    rw [Set.disjoint_left]
    intro y h₁ h₂
    exact hne (h₁.symm.trans h₂)
  union_blocks := by
    ext y
    simp

/-- Evaluation of the fiber partition blocks induced by `ofMeasurableCriterion`. -/
@[simp, grind =]
theorem TaskRelevantPartition.ofMeasurableCriterion_blocks {𝒴 : Type*} [MeasurableSpace 𝒴]
    {K : ℕ} (eval : 𝒴 → Fin K) (heval : Measurable eval) (k : Fin K) :
    (TaskRelevantPartition.ofMeasurableCriterion eval heval).blocks k = eval ⁻¹' {k} :=
  (rfl)

/-- Any fiber partition induced by `eval` is compatible with `eval`. -/
theorem TaskRelevantPartition.isCompatibleWith_ofMeasurableCriterion {𝒴 : Type*}
    [MeasurableSpace 𝒴] {K : ℕ} (eval : 𝒴 → Fin K) (heval : Measurable eval) :
    (TaskRelevantPartition.ofMeasurableCriterion eval heval).IsCompatibleWith eval := by
  intro k y₁ hy₁ y₂ hy₂
  exact hy₁.trans hy₂.symm

/-- Every `y : 𝒴` belongs to some block of a `TaskRelevantPartition`. -/
theorem TaskRelevantPartition.exists_mem_block {𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (y : 𝒴) : ∃ k : Fin K, y ∈ π.blocks k := by
  have hy : y ∈ ⋃ k : Fin K, π.blocks k := π.union_blocks ▸ Set.mem_univ y
  exact Set.mem_iUnion.mp hy

/-- Uniqueness of the block index containing `y : 𝒴`. -/
theorem TaskRelevantPartition.eq_of_mem_blocks {𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) {y : 𝒴} {k₁ k₂ : Fin K}
    (h₁ : y ∈ π.blocks k₁) (h₂ : y ∈ π.blocks k₂) : k₁ = k₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (π.disjoint_blocks hne) h₁ h₂

/-- A `TaskRelevantPartition` on a nonempty output space `𝒴` necessarily has `0 < K`. -/
theorem TaskRelevantPartition.pos_of_nonempty {𝒴 : Type*} [MeasurableSpace 𝒴] [Nonempty 𝒴]
    {K : ℕ} (π : TaskRelevantPartition 𝒴 K) : 0 < K := by
  obtain ⟨k, _⟩ := π.exists_mem_block (Classical.arbitrary 𝒴)
  exact Fin.pos k

/-- The induced quotient index map `y ↦ [y]_π ∈ Fin K` sending `y` to the unique block
index `k` such that `y ∈ π.blocks k`. -/
noncomputable def TaskRelevantPartition.quotientIndex {𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (y : 𝒴) : Fin K :=
  (π.exists_mem_block y).choose

/-- Every element `y` lies in the block indexed by `π.quotientIndex y`. -/
theorem TaskRelevantPartition.mem_block_quotientIndex {𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (y : 𝒴) : y ∈ π.blocks (π.quotientIndex y) :=
  (π.exists_mem_block y).choose_spec

/-- Characterization of `π.quotientIndex y = k` as `y ∈ π.blocks k`. -/
@[simp]
theorem TaskRelevantPartition.quotientIndex_eq_iff {𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (y : 𝒴) (k : Fin K) :
    π.quotientIndex y = k ↔ y ∈ π.blocks k :=
  ⟨fun h ↦ h ▸ π.mem_block_quotientIndex y,
   fun hk ↦ π.eq_of_mem_blocks (π.mem_block_quotientIndex y) hk⟩

/-- The quotient index map `π.quotientIndex` of a measurable partition is measurable. -/
@[fun_prop]
theorem TaskRelevantPartition.measurable_quotientIndex {𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) : Measurable π.quotientIndex := by
  intro s _
  have hpre : π.quotientIndex ⁻¹' s = ⋃ k ∈ s, π.blocks k := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨fun hy ↦ ⟨π.quotientIndex y, hy, π.mem_block_quotientIndex y⟩,
      fun ⟨k, hk, hyk⟩ ↦ ((π.quotientIndex_eq_iff y k).mpr hyk).symm ▸ hk⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ π.measurable_blocks k

/-- The induced quotient random variable $[Y]_\pi := \pi.\mathrm{quotientIndex} \circ Y$. -/
noncomputable def TaskRelevantPartition.quotientRV {Ω 𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (Y : Ω → 𝒴) (ω : Ω) : Fin K :=
  π.quotientIndex (Y ω)

/-- Definitional unfolding of `TaskRelevantPartition.quotientRV`. -/
theorem TaskRelevantPartition.quotientRV_def {Ω 𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (Y : Ω → 𝒴) :
    π.quotientRV Y = π.quotientIndex ∘ Y :=
  (rfl)

/-- Evaluation of `π.quotientRV Y` at `ω`. -/
@[simp, grind =]
theorem TaskRelevantPartition.quotientRV_apply {Ω 𝒴 : Type*} [MeasurableSpace 𝒴] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) (Y : Ω → 𝒴) (ω : Ω) :
    π.quotientRV Y ω = π.quotientIndex (Y ω) :=
  (rfl)

/-- Measurability of `π.quotientRV Y` whenever `Y` is measurable. -/
@[fun_prop]
theorem TaskRelevantPartition.measurable_quotientRV {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {K : ℕ} (π : TaskRelevantPartition 𝒴 K) {Y : Ω → 𝒴}
    (hY : Measurable Y) : Measurable (π.quotientRV Y) :=
  π.measurable_quotientIndex.comp hY

/-- A.e.-measurability of `π.quotientRV Y` whenever `Y` is a.e.-measurable. -/
theorem TaskRelevantPartition.aemeasurable_quotientRV {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {K : ℕ} (π : TaskRelevantPartition 𝒴 K) {Y : Ω → 𝒴} {P : Measure Ω}
    (hY : AEMeasurable Y P) : AEMeasurable (π.quotientRV Y) P :=
  π.measurable_quotientIndex.comp_aemeasurable hY

/-- A supervision signal `S` is **$\pi$-measurable** (with respect to prompt `Q` and output `Y`)
if `S` factors through `(Q, [Y]_π)` via a measurable function `g : 𝒬 × Fin K → 𝒮`. -/
def IsPiMeasurableSignal {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace 𝒬] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒮] {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    (Q : Ω → 𝒬) (Y : Ω → 𝒴) (S : Ω → 𝒮) : Prop :=
  ∃ g : 𝒬 × Fin K → 𝒮, Measurable g ∧ ∀ ω : Ω, S ω = g (Q ω, π.quotientRV Y ω)

/-- Definitional unfolding of `IsPiMeasurableSignal`. -/
theorem isPiMeasurableSignal_def {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace 𝒬] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒮] {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    (Q : Ω → 𝒬) (Y : Ω → 𝒴) (S : Ω → 𝒮) :
    IsPiMeasurableSignal π Q Y S =
      (∃ g : 𝒬 × Fin K → 𝒮, Measurable g ∧ ∀ ω : Ω, S ω = g (Q ω, π.quotientRV Y ω)) :=
  (rfl)

/-- Characterization of `IsPiMeasurableSignal`. -/
@[simp, grind =]
theorem isPiMeasurableSignal_iff {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace 𝒬] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒮] {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    (Q : Ω → 𝒬) (Y : Ω → 𝒴) (S : Ω → 𝒮) :
    IsPiMeasurableSignal π Q Y S ↔
      ∃ g : 𝒬 × Fin K → 𝒮, Measurable g ∧ ∀ ω : Ω, S ω = g (Q ω, π.quotientRV Y ω) :=
  Iff.rfl

/-- **Task-relevant efficiency** $\eta_\pi(S) := I([Y]_\pi; S \mid Q) / I(Y; S \mid Q)$ of a
supervision signal `S` relative to task-relevant partition `π` and prompt `Q` under `P`. -/
noncomputable def taskRelevantEfficiency {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    {K : ℕ} (π : TaskRelevantPartition 𝒴 K) (Y : Ω → 𝒴) (S : Ω → 𝒮) (Q : Ω → 𝒬)
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  have : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
  (condMutualInfoRV (π.quotientRV Y) S Q P).toReal / (condMutualInfoRV Y S Q P).toReal

/-- Definitional unfolding of `taskRelevantEfficiency`. -/
theorem taskRelevantEfficiency_def {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    {K : ℕ} (π : TaskRelevantPartition 𝒴 K) (Y : Ω → 𝒴) (S : Ω → 𝒮) (Q : Ω → 𝒬)
    (P : Measure Ω) [IsFiniteMeasure P] :
    have : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    taskRelevantEfficiency π Y S Q P =
      (condMutualInfoRV (π.quotientRV Y) S Q P).toReal / (condMutualInfoRV Y S Q P).toReal :=
  (rfl)

/-- Binary accept/reject task-relevant partition `π = {𝒜, 𝒴 \ 𝒜}` (`Fin 2`) associated with a
measurable acceptable set `𝒜 ⊆ 𝒴`. -/
def acceptRejectPartition {𝒴 : Type*} [MeasurableSpace 𝒴] (𝒜 : Set 𝒴)
    (h𝒜 : MeasurableSet 𝒜) : TaskRelevantPartition 𝒴 2 where
  blocks k := if k = 0 then 𝒜 else 𝒜ᶜ
  measurable_blocks k := by fin_cases k <;> simp [h𝒜, h𝒜.compl]
  disjoint_blocks k₁ k₂ hne := by
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all [disjoint_compl_right, disjoint_compl_left]
  union_blocks := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hy : y ∈ 𝒜
    · exact ⟨0, by simp [hy]⟩
    · exact ⟨1, by simp [hy]⟩

/-- Block evaluation for `acceptRejectPartition`. -/
@[simp, grind =]
theorem acceptRejectPartition_blocks_zero {𝒴 : Type*} [MeasurableSpace 𝒴]
    (𝒜 : Set 𝒴) (h𝒜 : MeasurableSet 𝒜) :
    (acceptRejectPartition 𝒜 h𝒜).blocks 0 = 𝒜 :=
  (rfl)

/-- Complement block evaluation for `acceptRejectPartition`. -/
@[simp, grind =]
theorem acceptRejectPartition_blocks_one {𝒴 : Type*} [MeasurableSpace 𝒴]
    (𝒜 : Set 𝒴) (h𝒜 : MeasurableSet 𝒜) :
    (acceptRejectPartition 𝒜 h𝒜).blocks 1 = 𝒜ᶜ :=
  (rfl)

/-- High meta-level class-level supervision signal
$S_{\mathrm{high}}(q, y) = \mathbf{1}\{y \in \mathcal{A}\}$ returning `true` iff `y ∈ 𝒜`. -/
noncomputable def highMetaSignal {𝒴 : Type*} (𝒜 : Set 𝒴) (y : 𝒴) : Bool :=
  by classical exact decide (y ∈ 𝒜)

/-- Characterization of `highMetaSignal 𝒜 y = true`. -/
@[simp, grind =]
theorem highMetaSignal_eq_true {𝒴 : Type*} (𝒜 : Set 𝒴) (y : 𝒴) :
    highMetaSignal 𝒜 y = true ↔ y ∈ 𝒜 := by
  classical
  simp [highMetaSignal]

private lemma measurable_bool_of_preimage_true {𝒴 : Type*} [MeasurableSpace 𝒴]
    {f : 𝒴 → Bool} (hf : MeasurableSet (f ⁻¹' {true})) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ b ∈ s, f ⁻¹' {b} := by
    ext y
    simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
  cases b
  · have hfalse : f ⁻¹' {false} = (f ⁻¹' {true})ᶜ := by
      ext y
      cases f y <;> simp
    rw [hfalse]
    exact hf.compl
  · exact hf

/-- Measurability of `highMetaSignal 𝒜` whenever `𝒜` is measurable. -/
@[fun_prop]
theorem measurable_highMetaSignal {𝒴 : Type*} [MeasurableSpace 𝒴] {𝒜 : Set 𝒴}
    (h𝒜 : MeasurableSet 𝒜) : Measurable (highMetaSignal 𝒜) :=
  measurable_bool_of_preimage_true (by simpa [Set.preimage, highMetaSignal] using h𝒜)

/-- Low meta-level instance-level supervision signal
$S_{\mathrm{low}}(q, y) = \mathbf{1}\{y = y^\star\}$ returning `true` iff `y = y⋆`. -/
noncomputable def lowMetaSignal {𝒴 : Type*} (yStar : 𝒴) (y : 𝒴) : Bool :=
  by classical exact decide (y = yStar)

/-- Characterization of `lowMetaSignal yStar y = true`. -/
@[simp, grind =]
theorem lowMetaSignal_eq_true {𝒴 : Type*} (yStar y : 𝒴) :
    lowMetaSignal yStar y = true ↔ y = yStar := by
  classical
  simp [lowMetaSignal]

/-- Measurability of `lowMetaSignal yStar` when singletons in `𝒴` are measurable. -/
@[fun_prop]
theorem measurable_lowMetaSignal {𝒴 : Type*} [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (yStar : 𝒴) : Measurable (lowMetaSignal yStar) :=
  measurable_bool_of_preimage_true (by simp [Set.preimage, lowMetaSignal])

end EfficiencyDefinitions

end Papers.arxiv_2605_16379

end
