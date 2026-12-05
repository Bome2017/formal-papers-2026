module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import Papers.arxiv_2605_08871.Protocol.Core

import Mathlib.MeasureTheory.Constructions.Projective
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sample-Pool Protocol Reduction and Minimax Time Complexity

Sequential sample-pool execution, distributional coupling between per-worker product noise and a
shared i.i.d. sample pool, finite-budget query-point extraction, function and oracle classes,
minimax time complexity, and measurable-retraction invariance.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871` (re-exporting
`Papers.arxiv_2605_08871.Protocol.Core`):

* `protocolHistoryFromPool`, `protocolUsedFromPool`, `protocolPoolSamples`,
  `protocolReplyFromPool`, `fullHistoryFromPool`, `infGradNormSqByTimeFromPool`, `poolTrunc`,
  `poolQueryPoint`, `poolQueryPointProd`: sequential sample-pool execution and finite-budget
  query-point extraction.
* `map_protocolHistory_eq_fromPool`, `map_fullHistory_eq_fromPool`,
  `lintegral_infGradNormSqByTime_eq_fromPool`, `prob_fullHistory_eq_fromPool`: exact
  distributional equivalence between per-worker i.i.d. noise and a single sequential sample pool.
* `InFuncClass`, `InOracleClass`, `algTimeToEps`, `mixtureTimeToEps`, `minimaxTime`,
  `le_minimaxTime_of_single`, `le_minimaxTime_of_finite_uniform`,
  `le_minimaxTime_of_retract_single`, `le_minimaxTime_of_retract_finite_uniform`: function/oracle
  classes, minimax time complexity, and measurable-retraction reduction.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{def:function_class}`, `\label{def:time_complexity}`
  (`paper.tex` lines 800–834): `InFuncClass`, `InOracleClass`, `algTimeToEps`, `mixtureTimeToEps`,
  `minimaxTime`.
* Section 6 and Appendix D (`paper.tex` lines 658–834, 2400–2820): sequential sample-pool
  coupling and finite-budget reduction for information-theoretic lower bounds.

## Formalization Notes

None in this module; see `Papers/arxiv_2605_08871/Protocol/Core.lean` for the `\label{def:zr}`
erratum.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2605_08871

private lemma measurable_apply_fin {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {m : ℕ}
    {f : Fin m → Ω → α} (hf : ∀ j, Measurable (f j)) {idx : Ω → Fin m} (hi : Measurable idx) :
    Measurable (fun ω ↦ f (idx ω) ω) := by
  intro s hs
  have hset : (fun ω ↦ f (idx ω) ω) ⁻¹' s = ⋃ j : Fin m, idx ⁻¹' {j} ∩ f j ⁻¹' s := by
    ext ω; simp
  rw [hset]; exact MeasurableSet.iUnion fun j ↦ (hi (measurableSet_singleton j)).inter (hf j hs)

private lemma measurable_eval_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : Ω → ℕ → α} (hf : ∀ k, Measurable (fun ω ↦ f ω k)) {idx : Ω → ℕ} (hi : Measurable idx) :
    Measurable (fun ω ↦ f ω (idx ω)) := by
  intro s hs
  have hset : (fun ω ↦ f ω (idx ω)) ⁻¹' s = ⋃ k : ℕ, idx ⁻¹' {k} ∩ (fun ω ↦ f ω k) ⁻¹' s := by
    ext ω; simp
  rw [hset]; exact MeasurableSet.iUnion fun k ↦ (hi (measurableSet_singleton k)).inter (hf k hs)

private lemma measurable_decide {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop} [DecidablePred P]
    (hP : MeasurableSet {ω | P ω}) : Measurable (fun ω ↦ decide (P ω)) := by
  intro s _; by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · convert MeasurableSet.univ; ext ω
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]; cases decide (P ω) <;> assumption
  · convert hP; ext ω; by_cases h : P ω <;> simp [h, ht, hf]
  · convert hP.compl; ext ω; by_cases h : P ω <;> simp [h, ht, hf]
  · convert MeasurableSet.empty; ext ω
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    cases decide (P ω) <;> assumption

private lemma measurable_snoc_of_measurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k : ℕ} {f : Ω → Fin k → α} {g : Ω → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (f ω) (g ω)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  cases r using Fin.lastCases with
  | last => simpa [Fin.snoc_last] using hg
  | cast r => simpa [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply r).comp hf

/-! ### Sample-Pool Execution and Distributional Coupling -/

section SamplePoolExecution

variable {d n B : ℕ} {Ξ : Type*}

/-- Prefix history produced by consuming samples sequentially from `pool : ℕ → Ξ`. -/
def protocolHistoryFromPool (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) : (k : ℕ) → Fin k → Fin B → EuclideanSpace ℝ (Fin d)
  | 0 => Fin.elim0
  | k + 1 =>
    let h := protocolHistoryFromPool alg τ sg pool k
    Fin.snoc h (histReply alg τ sg k h (pool (usedAtHistory alg τ k h)))

/-- Number of pool samples consumed strictly before step `k`. -/
def protocolUsedFromPool (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : ℕ :=
  usedAtHistory alg τ k (protocolHistoryFromPool alg τ sg pool k)

/-- Per-step sample array realizing sequential sample-pool consumption. -/
def protocolPoolSamples (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) (_ : Fin n) : Ξ :=
  pool (protocolUsedFromPool alg τ sg pool k)

/-- Gradient reply batch returned at step `k` under sample-pool execution. -/
def protocolReplyFromPool (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  protocolHistoryFromPool alg τ sg pool (k + 1) (Fin.last k)

/-- Infinite sequence of reply batches under sample-pool execution. -/
def fullHistoryFromPool (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  protocolReplyFromPool alg τ sg pool k

/-- Infimal squared gradient norm by time `t` under sample-pool execution. -/
def infGradNormSqByTimeFromPool (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (t : ℝ) : ℝ≥0∞ :=
  infGradNormSqByTime alg τ gradF sg (protocolPoolSamples alg τ sg pool) t

@[simp, grind =] theorem protocolHistoryFromPool_zero (alg : ProtocolAlg d n B)
    (τ : Fin n → ℕ → ℝ) (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) : protocolHistoryFromPool alg τ sg pool 0 = Fin.elim0 := rfl

theorem protocolHistoryFromPool_succ (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : protocolHistoryFromPool alg τ sg pool (k + 1) =
    Fin.snoc (protocolHistoryFromPool alg τ sg pool k)
      (histReply alg τ sg k (protocolHistoryFromPool alg τ sg pool k)
        (pool (usedAtHistory alg τ k (protocolHistoryFromPool alg τ sg pool k)))) := rfl

theorem protocolUsedFromPool_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : protocolUsedFromPool alg τ sg pool k =
    usedAtHistory alg τ k (protocolHistoryFromPool alg τ sg pool k) := rfl

theorem protocolPoolSamples_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) (i : Fin n) : protocolPoolSamples alg τ sg pool k i =
    pool (protocolUsedFromPool alg τ sg pool k) := rfl

theorem protocolReplyFromPool_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : protocolReplyFromPool alg τ sg pool k =
    protocolHistoryFromPool alg τ sg pool (k + 1) (Fin.last k) := rfl

@[simp, grind =] theorem fullHistoryFromPool_apply (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) :
    fullHistoryFromPool alg τ sg pool k = protocolReplyFromPool alg τ sg pool k := rfl

theorem infGradNormSqByTimeFromPool_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (t : ℝ) : infGradNormSqByTimeFromPool alg τ gradF sg pool t =
    infGradNormSqByTime alg τ gradF sg (protocolPoolSamples alg τ sg pool) t := rfl

theorem protocolHistoryFromPool_eq_protocolHistory (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : protocolHistoryFromPool alg τ sg pool k =
      protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) k := by
  induction k with
  | zero => simp [protocolHistoryFromPool]
  | succ k ih =>
    rw [protocolHistory_succ]
    dsimp only [protocolHistoryFromPool, protocolPoolSamples, protocolUsedFromPool]
    rw [ih]

theorem protocolHistoryFromPool_snoc (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : protocolHistoryFromPool alg τ sg pool (k + 1) =
      Fin.snoc (protocolHistoryFromPool alg τ sg pool k)
        (protocolReplyFromPool alg τ sg pool k) := by
  simp [protocolReplyFromPool, protocolHistoryFromPool]

theorem protocolUsedFromPool_succ (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : protocolUsedFromPool alg τ sg pool (k + 1) =
      protocolUsedFromPool alg τ sg pool k +
        if isCompAtHistory alg τ k (protocolHistoryFromPool alg τ sg pool k) then 1 else 0 := by
  have hprev : (fun r : Fin k ↦ protocolHistoryFromPool alg τ sg pool (k + 1) r.castSucc) =
      protocolHistoryFromPool alg τ sg pool k := funext fun r ↦ by
    rw [protocolHistoryFromPool_snoc, Fin.snoc_castSucc]
  dsimp only [protocolUsedFromPool]; rw [usedAtHistory_succ, hprev]

theorem protocolUsedFromPool_eq_card (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (k : ℕ) : protocolUsedFromPool alg τ sg pool k =
      ((Finset.range k).filter fun r ↦
        protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg pool) r = true).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [protocolUsedFromPool_succ, ih, Finset.range_add_one, Finset.filter_insert,
      protocolHistoryFromPool_eq_protocolHistory]
    by_cases hc : protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg pool) k = true
    · have hnot : k ∉ (Finset.range k).filter fun r ↦
          protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg pool) r = true := by simp
      have hc' : isCompAtHistory alg τ k
          (protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) k) = true := by
        rwa [← protocolIsCompletion_def]
      rw [ite_eq_left hc', ite_eq_left hc, Finset.card_insert_of_notMem hnot]
    · have hc' : ¬ isCompAtHistory alg τ k
          (protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) k) = true := by
        rwa [← protocolIsCompletion_def]
      rw [ite_eq_right hc', ite_eq_right hc, add_zero]

theorem protocolHistoryFromPool_congr_lt (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {pool₁ pool₂ : ℕ → Ξ} {M : ℕ} (hagree : ∀ m < M, pool₁ m = pool₂ m) {k : ℕ}
    (hused : protocolUsedFromPool alg τ sg pool₁ k ≤ M) :
    protocolHistoryFromPool alg τ sg pool₁ k = protocolHistoryFromPool alg τ sg pool₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [protocolUsedFromPool_succ] at hused
    have ihk := ih (by omega)
    dsimp only [protocolHistoryFromPool]; rw [← ihk]
    by_cases hc : isCompAtHistory alg τ k (protocolHistoryFromPool alg τ sg pool₁ k) = true
    · have hlt : protocolUsedFromPool alg τ sg pool₁ k < M := by
        simp only [hc, ↓reduceIte] at hused; omega
      change Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) _
          (histReply alg τ sg k _ (pool₁ (protocolUsedFromPool alg τ sg pool₁ k))) =
        Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) _
          (histReply alg τ sg k _ (pool₂ (protocolUsedFromPool alg τ sg pool₁ k)))
      rw [hagree _ hlt]
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [histReply_eq_zero_of_not_isComp alg τ sg k _ _ hcf,
        histReply_eq_zero_of_not_isComp alg τ sg k _ _ hcf]

theorem protocolUsedFromPool_lt_budget {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (pool : ℕ → Ξ) (t : ℝ) {k : ℕ}
    (hc : protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg pool) k = true)
    (ht : protocolQueryTime alg τ sg (protocolPoolSamples alg τ sg pool) k ≤ t) :
    protocolUsedFromPool alg τ sg pool k < completedSampleBudget (fun i ↦ τ i 1) t := by
  rw [protocolUsedFromPool_eq_card]
  have hsub : insert k ((Finset.range k).filter fun r ↦
      protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg pool) r = true) ⊆
      (Finset.range (k + 1)).filter fun r ↦
        protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg pool) r = true ∧
          protocolQueryTime alg τ sg (protocolPoolSamples alg τ sg pool) r ≤ t := by
    intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self r), hc, ht⟩
    · have hrp := Finset.mem_filter.mp hr'; have hrk := Finset.mem_range.mp hrp.1
      have hm := halg.queryTime_mono_of_le hrk.le
        (protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) k)
      have heq : (fun i : Fin r ↦ protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) k
          ⟨i.1, lt_of_lt_of_le i.2 hrk.le⟩) =
          protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) r := by
        ext i j c; simp [← histPrefix_fullHistory]
      rw [heq] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrp.2, hm.trans ht⟩
  have hnot : k ∉ (Finset.range k).filter (fun r ↦
      protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg pool) r = true) := by simp
  have hcard := (Finset.card_insert_of_notMem hnot).symm.trans_le ((Finset.card_le_card hsub).trans
    (card_total_completions_range_le halg hτ sg (protocolPoolSamples alg τ sg pool) t (k + 1)))
  omega

/-- Infinite sample pool padded by `x₀` beyond a finite prefix `z : Fin N → Ξ`. -/
def poolTrunc (N : ℕ) (x₀ : Ξ) (z : Fin N → Ξ) : ℕ → Ξ :=
  fun m ↦ if hm : m < N then z ⟨m, hm⟩ else x₀

@[simp, grind =] theorem poolTrunc_apply (N : ℕ) (x₀ : Ξ) (z : Fin N → Ξ) (m : ℕ) :
    poolTrunc N x₀ z m = if hm : m < N then z ⟨m, hm⟩ else x₀ := rfl

theorem infGradNormSqByTimeFromPool_congr_budget {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {pool₁ pool₂ : ℕ → Ξ} (t : ℝ)
    (hagree : ∀ m < completedSampleBudget (fun i ↦ τ i 1) t, pool₁ m = pool₂ m) :
    infGradNormSqByTimeFromPool alg τ gradF sg pool₁ t =
      infGradNormSqByTimeFromPool alg τ gradF sg pool₂ t := by
  suffices hle : ∀ p₁ p₂ : ℕ → Ξ,
      (∀ m < completedSampleBudget (fun i ↦ τ i 1) t, p₁ m = p₂ m) →
      infGradNormSqByTimeFromPool alg τ gradF sg p₂ t ≤
        infGradNormSqByTimeFromPool alg τ gradF sg p₁ t from
    le_antisymm (hle pool₂ pool₁ fun m hm ↦ (hagree m hm).symm) (hle pool₁ pool₂ hagree)
  intro p₁ p₂ h12
  refine (le_infGradNormSqByTime_iff alg τ gradF sg (protocolPoolSamples alg τ sg p₁) t).mpr
    fun k j hkj ↦ ?_
  have hlt := protocolUsedFromPool_lt_budget halg hτ sg p₁ t hkj.1 hkj.2.1
  have hhist : protocolHistory alg τ sg (protocolPoolSamples alg τ sg p₁) k =
      protocolHistory alg τ sg (protocolPoolSamples alg τ sg p₂) k := by
    rw [← protocolHistoryFromPool_eq_protocolHistory, ← protocolHistoryFromPool_eq_protocolHistory]
    exact protocolHistoryFromPool_congr_lt alg τ sg h12 hlt.le
  have h1 := hkj.1; have h2 := hkj.2.1; have h3 := hkj.2.2
  have h1' : protocolIsCompletion alg τ sg (protocolPoolSamples alg τ sg p₂) k = true := by
    rw [protocolIsCompletion_def] at h1 ⊢; rwa [← hhist]
  have h2' : protocolQueryTime alg τ sg (protocolPoolSamples alg τ sg p₂) k ≤ t := by
    rw [protocolQueryTime_def] at h2 ⊢; rwa [← hhist]
  have hmem : (k, j) ∈ completedPointsByTime alg τ sg (protocolPoolSamples alg τ sg p₂) t := by
    refine ⟨h1', h2', ?_⟩
    simp only [protocolCompletedBatchSize_def, h1, ↓reduceIte] at h3
    simp only [protocolCompletedBatchSize_def, h1', ↓reduceIte, protocolWorkerStates_def,
      protocolWorker_def]
    simpa only [protocolWorkerStates_def, protocolWorker_def, hhist] using h3
  have hpt : protocolCompletedPoints alg τ sg (protocolPoolSamples alg τ sg p₁) k j =
      protocolCompletedPoints alg τ sg (protocolPoolSamples alg τ sg p₂) k j := by
    simp only [protocolCompletedPoints_def, h1, h1', ↓reduceIte, protocolWorkerStates_def,
      protocolWorker_def, hhist]
  rw [hpt]; exact infGradNormSqByTime_le_of_mem alg τ gradF sg (protocolPoolSamples alg τ sg p₂) t
    hmem

theorem infGradNormSqByTimeFromPool_eq_trunc {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (x₀ : Ξ) (pool : ℕ → Ξ) (t : ℝ) :
    infGradNormSqByTimeFromPool alg τ gradF sg pool t =
      infGradNormSqByTimeFromPool alg τ gradF sg
        (poolTrunc (completedSampleBudget (fun i ↦ τ i 1) t) x₀ (fun m ↦ pool m.1)) t :=
  infGradNormSqByTimeFromPool_congr_budget halg hτ gradF sg t fun m hm ↦ by
    dsimp only [poolTrunc]; rw [dite_eq_left hm]

/-- Query point `(active, x)` extracted from pool consumption slot `u` and batch slot `j`. -/
def poolQueryPoint (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x₀ : Ξ) (N : ℕ) (u : Fin N) (j : Fin B) (z : Fin N → Ξ) :
    Bool × EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  let ξ := protocolPoolSamples alg τ sg (poolTrunc N x₀ z)
  if h : ∃ k : ℕ, protocolIsCompletion alg τ sg ξ k = true ∧
      protocolQueryTime alg τ sg ξ k ≤ t ∧
      protocolUsedFromPool alg τ sg (poolTrunc N x₀ z) k = u.1 ∧
      (j : ℕ) < protocolCompletedBatchSize alg τ sg ξ k then
    (true, protocolCompletedPoints alg τ sg ξ (Nat.find h) j)
  else (false, 0)

/-- Product-indexed query point extracted from a finite sample prefix `z : Fin N → Ξ`. -/
def poolQueryPointProd (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x₀ : Ξ) (N : ℕ) (idx : Fin (N * B)) (z : Fin N → Ξ) :
    Bool × EuclideanSpace ℝ (Fin d) :=
  let p := finProdFinEquiv.symm idx; poolQueryPoint alg τ sg t x₀ N p.1 p.2 z

theorem measurable_protocolHistoryFromPool [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (k : ℕ) :
    Measurable (fun pool : ℕ → Ξ ↦ protocolHistoryFromPool alg τ sg pool k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hpool_u := measurable_eval_nat (fun m ↦ measurable_pi_apply m)
      ((measurable_usedAtHistory halg τ k).comp ih)
    exact measurable_snoc_of_measurable ih
      ((measurable_histReply halg τ hsg k).comp (ih.prodMk hpool_u))

private lemma measurable_natFind_bool_prod {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : ℕ → Ω → Prop} [∀ k, DecidablePred (P k)] [DecidablePred (fun ω ↦ ∃ k, P k ω)]
    (hP : ∀ k, MeasurableSet {ω | P k ω}) {f : ℕ → Ω → α} (hf : ∀ k, Measurable (f k))
    (x₀ : α) : Measurable (fun ω ↦
      if h : ∃ k, P k ω then (true, f (Nat.find h) ω) else (false, x₀)) := by
  let E : ℕ → Set Ω := fun k ↦ {ω | P k ω} ∩ ⋂ m ∈ Finset.range k, {ω | P m ω}ᶜ
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦
    (hP k).inter (MeasurableSet.biInter (Finset.range k).countable_toSet fun m _ ↦ (hP m).compl)
  have hsplit : (fun ω ↦ if h : ∃ k, P k ω then (true, f (Nat.find h) ω) else (false, x₀)) =
      fun ω ↦ (decide (∃ k, P k ω), if h : ∃ k, P k ω then f (Nat.find h) ω else x₀) := by
    ext ω <;> by_cases hex : ∃ k, P k ω <;> simp [hex]
  rw [hsplit]
  refine Measurable.prodMk
    (measurable_decide (by simpa [Set.ofPred_exists] using MeasurableSet.iUnion hP)) ?_
  intro s hs; let N₀ : Set Ω := (⋃ k, {ω | P k ω})ᶜ
  have hU : MeasurableSet (⋃ k, E k ∩ f k ⁻¹' s) :=
    MeasurableSet.iUnion fun k ↦ (hE k).inter (hf k hs)
  have hfind_mem : ∀ ω (hex : ∃ k, P k ω), f (Nat.find hex) ω ∈ s ↔
      ω ∈ ⋃ k, E k ∩ f k ⁻¹' s := fun ω hex ↦ by
    simp only [Set.mem_iUnion, Set.mem_inter_iff, E, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun hs' ↦ ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm ↦
        Nat.find_min hex (Finset.mem_range.mp hm)⟩, hs'⟩,
      fun ⟨k, ⟨hk1, hk2⟩, hs'⟩ ↦ by
        have hfk : Nat.find hex = k := le_antisymm (Nat.find_min' hex hk1)
          (le_of_not_gt fun hlt ↦ hk2 (Nat.find hex) (Finset.mem_range.mpr hlt) (Nat.find_spec hex))
        rwa [hfk]⟩
  have hno_mem : ∀ ω, ¬ (∃ k, P k ω) → ω ∉ ⋃ k, E k ∩ f k ⁻¹' s := fun ω hex hmem ↦ by
    simp only [Set.mem_iUnion, Set.mem_inter_iff, E, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨k, ⟨hk, _⟩, _⟩; exact hex ⟨k, hk⟩
  by_cases hx : x₀ ∈ s
  · have hset : (fun ω ↦ if h : ∃ k, P k ω then f (Nat.find h) ω else x₀) ⁻¹' s =
        N₀ ∪ ⋃ k, E k ∩ f k ⁻¹' s := by
      ext ω; by_cases hex : ∃ k, P k ω
      · have hnot : ω ∉ N₀ := by simp [N₀, hex]
        simp only [Set.mem_preimage, hex, ↓reduceDIte, Set.mem_union, hnot, false_or]
        exact hfind_mem ω hex
      · have hmem0 : ω ∈ N₀ := by
          simp only [N₀, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]; exact hex
        simp [hex, hx, hmem0]
    rw [hset]; exact (MeasurableSet.iUnion hP).compl.union hU
  · have hset : (fun ω ↦ if h : ∃ k, P k ω then f (Nat.find h) ω else x₀) ⁻¹' s =
        ⋃ k, E k ∩ f k ⁻¹' s := by
      ext ω; by_cases hex : ∃ k, P k ω
      · simp only [Set.mem_preimage, hex, ↓reduceDIte]; exact hfind_mem ω hex
      · simp [hex, hx, hno_mem ω hex]
    rw [hset]; exact hU

theorem measurable_poolQueryPoint [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (t : ℝ) (x₀ : Ξ) (N : ℕ)
    (u : Fin N) (j : Fin B) : Measurable (poolQueryPoint alg τ sg t x₀ N u j) := by
  have htrunc : Measurable (poolTrunc N x₀) := measurable_pi_iff.mpr fun m ↦ by
    by_cases hm : m < N
    · simpa [poolTrunc, hm] using measurable_pi_apply (⟨m, hm⟩ : Fin N)
    · simp [poolTrunc, hm, measurable_const]
  have hhist : ∀ k, Measurable (fun z : Fin N → Ξ ↦
      protocolHistory alg τ sg (protocolPoolSamples alg τ sg (poolTrunc N x₀ z)) k) := fun k ↦ by
    simp_rw [← protocolHistoryFromPool_eq_protocolHistory]
    exact (measurable_protocolHistoryFromPool halg τ hsg k).comp htrunc
  have hcomp : ∀ k, MeasurableSet {z : Fin N → Ξ | protocolIsCompletion alg τ sg
      (protocolPoolSamples alg τ sg (poolTrunc N x₀ z)) k = true} := fun k ↦
    ((measurable_isCompAtHistory halg τ k).comp (hhist k)) (measurableSet_singleton true)
  have hqt : ∀ k, MeasurableSet {z : Fin N → Ξ | protocolQueryTime alg τ sg
      (protocolPoolSamples alg τ sg (poolTrunc N x₀ z)) k ≤ t} := fun k ↦
    measurableSet_le ((halg.measurable_queryTime k).comp (hhist k)) (measurable_const (a := t))
  have hused : ∀ k, Measurable (fun z : Fin N → Ξ ↦
      protocolUsedFromPool alg τ sg (poolTrunc N x₀ z) k) := fun k ↦ by
    simp_rw [protocolUsedFromPool, protocolHistoryFromPool_eq_protocolHistory]
    exact (measurable_usedAtHistory halg τ k).comp (hhist k)
  have hbs : ∀ k, Measurable (fun z : Fin N → Ξ ↦ protocolCompletedBatchSize alg τ sg
      (protocolPoolSamples alg τ sg (poolTrunc N x₀ z)) k) := fun k ↦
    Measurable.ite (hcomp k)
      (measurable_apply_fin
        (fun m ↦ (measurable_replayWorkerStates_batchSize halg τ k m).comp (hhist k))
        ((halg.measurable_worker k).comp (hhist k))) measurable_const
  have hpts : ∀ k, Measurable (fun z : Fin N → Ξ ↦ protocolCompletedPoints alg τ sg
      (protocolPoolSamples alg τ sg (poolTrunc N x₀ z)) k j) := fun k ↦
    (measurable_pi_apply j).comp (Measurable.ite (hcomp k)
      (measurable_apply_fin
        (fun m ↦ (measurable_replayWorkerStates_queryPoints halg τ k m).comp (hhist k))
        ((halg.measurable_worker k).comp (hhist k))) measurable_const)
  unfold poolQueryPoint
  let _ := Classical.propDecidable
  exact measurable_natFind_bool_prod (fun k ↦ (hcomp k).inter ((hqt k).inter
    (((hused k) (measurableSet_singleton u.1)).inter
      (measurableSet_lt (measurable_const (a := (j : ℕ))) (hbs k))))) hpts 0

theorem measurable_poolQueryPointProd [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (t : ℝ) (x₀ : Ξ) (N : ℕ)
    (idx : Fin (N * B)) : Measurable (poolQueryPointProd alg τ sg t x₀ N idx) :=
  measurable_poolQueryPoint halg τ hsg t x₀ N _ _

theorem infGradNormSqByTimeFromPool_eq_iInf_poolQueryPoint {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (x₀ : Ξ) (pool : ℕ → Ξ) (t : ℝ) :
    infGradNormSqByTimeFromPool alg τ gradF sg pool t =
      ⨅ (idx : Fin (completedSampleBudget (fun i ↦ τ i 1) t * B)),
        let p := poolQueryPointProd alg τ sg t x₀
          (completedSampleBudget (fun i ↦ τ i 1) t) idx (fun m ↦ pool m.1)
        if p.1 then ENNReal.ofReal (‖gradF p.2‖ ^ 2) else ⊤ := by
  set N := completedSampleBudget (fun i ↦ τ i 1) t
  set z : Fin N → Ξ := fun m ↦ pool m.1
  rw [infGradNormSqByTimeFromPool_eq_trunc halg hτ gradF sg x₀ pool t]
  set ξ := protocolPoolSamples alg τ sg (poolTrunc N x₀ z)
  refine le_antisymm (le_iInf fun idx ↦ ?_) ((le_infGradNormSqByTime_iff alg τ gradF sg ξ t).mpr
    fun k j hkj ↦ ?_)
  · dsimp only [poolQueryPointProd, poolQueryPoint]
    set p := finProdFinEquiv.symm idx
    by_cases h : ∃ k : ℕ, protocolIsCompletion alg τ sg ξ k = true ∧
        protocolQueryTime alg τ sg ξ k ≤ t ∧
        protocolUsedFromPool alg τ sg (poolTrunc N x₀ z) k = p.1.1 ∧
        (p.2 : ℕ) < protocolCompletedBatchSize alg τ sg ξ k
    · rw [dite_eq_left h]; simp only [↓reduceIte]
      have hk := @Nat.find_spec _ (Classical.decPred _) h
      exact infGradNormSqByTime_le_of_mem alg τ gradF sg ξ t ⟨hk.1, hk.2.1, hk.2.2.2⟩
    · rw [dite_eq_right h]; simp only [Bool.false_eq_true, ↓reduceIte]; exact le_top
  · have hu_lt := protocolUsedFromPool_lt_budget halg hτ sg (poolTrunc N x₀ z) t hkj.1 hkj.2.1
    let u : Fin N := ⟨protocolUsedFromPool alg τ sg (poolTrunc N x₀ z) k, hu_lt⟩
    refine iInf_le_of_le (finProdFinEquiv (u, j)) ?_
    have hspec : ∃ k', protocolIsCompletion alg τ sg ξ k' = true ∧
        protocolQueryTime alg τ sg ξ k' ≤ t ∧
        protocolUsedFromPool alg τ sg (poolTrunc N x₀ z) k' = u.1 ∧
        (j : ℕ) < protocolCompletedBatchSize alg τ sg ξ k' := ⟨k, hkj.1, hkj.2.1, rfl, hkj.2.2⟩
    have huniq : ∀ k₁ k₂, k₁ < k₂ → protocolIsCompletion alg τ sg ξ k₁ = true →
        protocolUsedFromPool alg τ sg (poolTrunc N x₀ z) k₁ <
          protocolUsedFromPool alg τ sg (poolTrunc N x₀ z) k₂ := fun k₁ k₂ h12 hc1 ↦ by
      rw [protocolUsedFromPool_eq_card, protocolUsedFromPool_eq_card]
      refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
      · have hrp := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hrp.1).trans h12),
          hrp.2⟩
      · exact absurd (hsub (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h12, hc1⟩)) (by simp)
    dsimp only [poolQueryPointProd, poolQueryPoint]; rw [finProdFinEquiv.symm_apply_apply]
    rw [dite_eq_left hspec]; simp only [↓reduceIte]
    have hk' := @Nat.find_spec _ (Classical.decPred _) hspec
    have heq : @Nat.find _ (Classical.decPred _) hspec = k := by
      rcases lt_trichotomy (@Nat.find _ (Classical.decPred _) hspec) k with hlt | he | hgt
      · exact absurd hk'.2.2.1 (ne_of_lt (huniq _ k hlt hk'.1))
      · exact he
      · exact absurd hk'.2.2.1 (ne_of_gt (huniq k _ hgt hkj.1))
    rw [heq]

section Coupling

private lemma infinitePi_shift_law [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] :
    (Measure.infinitePi fun _ : ℕ ↦ μ₀).map
        (fun tail : ℕ → Ξ ↦ (tail 0, fun m : ℕ ↦ tail (m + 1))) =
      μ₀.prod (Measure.infinitePi fun _ : ℕ ↦ μ₀) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μ₀)
    (e := fun _ : Unit ↦ (0 : ℕ)) (g := Nat.succ) Nat.succ_injective
    (Set.disjoint_left.mpr fun x ⟨_, hx⟩ ⟨m, hm⟩ ↦ by
      subst hx; simp only [Nat.succ_eq_add_one] at hm; omega)
  let eqU := MeasurableEquiv.funUnique Unit Ξ
  have hm_const : Measurable (fun z : Ξ ↦ fun _ : Unit ↦ z) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hm1 : Measurable (fun x : ℕ → Ξ ↦ (fun _ : Unit ↦ x 0, fun m : ℕ ↦ x (m + 1))) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + 1))
  have hQ0 : Q.map (fun x : ℕ → Ξ ↦ fun _ : Unit ↦ x 0) =
      μ₀.map (fun z : Ξ ↦ fun _ : Unit ↦ z) := by
    rw [show (fun x : ℕ → Ξ ↦ fun _ : Unit ↦ x 0) = (fun z : Ξ ↦ fun _ : Unit ↦ z) ∘
        (Function.eval 0) from rfl,
      ← Measure.map_map hm_const (measurable_pi_apply 0), Measure.infinitePi_map_eval]
  rw [show (fun tail : ℕ → Ξ ↦ (tail 0, fun m : ℕ ↦ tail (m + 1))) = (Prod.map eqU id) ∘
      (fun x : ℕ → Ξ ↦ (fun _ : Unit ↦ x 0, fun m : ℕ ↦ x (m + 1))) from rfl,
    ← Measure.map_map (eqU.measurable.prodMap measurable_id) hm1, hpair, hQ0,
    ← Measure.map_prod_map _ _ eqU.measurable measurable_id,
    Measure.map_map eqU.measurable hm_const]
  have hid : (⇑eqU ∘ fun (z : Ξ) (_ : Unit) ↦ z) = id := by ext z; rfl
  rw [hid, Measure.map_id, Measure.map_id]

private lemma map_poolStep_fst [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] (m : ℕ) (ρ : Measure (Fin m → Fin B → EuclideanSpace ℝ (Fin d))) :
    let Q := Measure.infinitePi fun _ : ℕ ↦ μ₀
    (ρ.prod Q).map (fun p ↦ Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
        (histReply alg τ sg m p.1 (p.2 0))) =
      (ρ.prod μ₀).map (fun p ↦ Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
        (histReply alg τ sg m p.1 p.2)) := by
  intro Q
  have hm1 : Measurable (fun p : (Fin m → Fin B → EuclideanSpace ℝ (Fin d)) × (ℕ → Ξ) ↦
      Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
        (histReply alg τ sg m p.1 (p.2 0))) :=
    measurable_snoc_of_measurable measurable_fst ((measurable_histReply halg τ hsg m).comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
  have hm2 : Measurable (fun p : (Fin m → Fin B → EuclideanSpace ℝ (Fin d)) × Ξ ↦
      Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
        (histReply alg τ sg m p.1 p.2)) :=
    measurable_snoc_of_measurable measurable_fst (measurable_histReply halg τ hsg m)
  ext S hS
  rw [Measure.map_apply hm1 hS, Measure.map_apply hm2 hS,
    ← lintegral_indicator_one (hm1 hS), ← lintegral_indicator_one (hm2 hS),
    lintegral_prod _ (measurable_one.indicator (hm1 hS) |>.aemeasurable),
    lintegral_prod _ (measurable_one.indicator (hm2 hS) |>.aemeasurable)]
  refine lintegral_congr fun h ↦ ?_
  let g : Ξ → ℝ≥0∞ := fun z ↦ S.indicator 1
    (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) h (histReply alg τ sg m h z))
  have hg : Measurable g :=
    (measurable_one.indicator hS).comp (hm2.comp (measurable_const.prodMk measurable_id))
  change ∫⁻ t, g (t 0) ∂Q = ∫⁻ y, g y ∂μ₀
  rw [← lintegral_map hg (measurable_pi_apply 0), Measure.infinitePi_map_eval]

private lemma map_histFromPool_tail [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ₀).map (fun pool ↦ (protocolHistoryFromPool alg τ sg pool k,
        fun m : ℕ ↦ pool (protocolUsedFromPool alg τ sg pool k + m))) =
      ((Measure.infinitePi fun _ : ℕ ↦ μ₀).map
        (fun pool ↦ protocolHistoryFromPool alg τ sg pool k)).prod
        (Measure.infinitePi fun _ : ℕ ↦ μ₀) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ μ₀
  induction k with
  | zero =>
    have hQ0 : (Q.map fun pool : ℕ → Ξ ↦ protocolHistoryFromPool alg τ sg pool 0) =
        Measure.dirac (Fin.elim0 : Fin 0 → Fin B → EuclideanSpace ℝ (Fin d)) := by
      rw [show (fun pool : ℕ → Ξ ↦ protocolHistoryFromPool alg τ sg pool 0) = fun _ ↦ Fin.elim0
        from rfl, Measure.map_const, measure_univ, one_smul]
    change Q.map (fun pool ↦ (Fin.elim0, fun m : ℕ ↦ pool (0 + m))) =
      (Q.map fun pool : ℕ → Ξ ↦ protocolHistoryFromPool alg τ sg pool 0).prod Q
    rw [hQ0, Measure.dirac_prod]
    congr 1; funext pool; exact Prod.ext rfl (funext fun m ↦ by simp)
  | succ m ihm =>
    let H_m := Fin m → Fin B → EuclideanSpace ℝ (Fin d)
    let H_m1 := Fin (m + 1) → Fin B → EuclideanSpace ℝ (Fin d)
    let stepHist : H_m × Ξ → H_m1 := fun p ↦
      Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1 (histReply alg τ sg m p.1 p.2)
    let stepTail : H_m × (ℕ → Ξ) → H_m1 × (ℕ → Ξ) := fun p ↦
      (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
          (histReply alg τ sg m p.1 (p.2 0)),
        if isCompAtHistory alg τ m p.1 then fun r ↦ p.2 (r + 1) else p.2)
    have hm_sh : Measurable stepHist :=
      measurable_snoc_of_measurable measurable_fst (measurable_histReply halg τ hsg m)
    have hm_st1 : Measurable (fun p : H_m × (ℕ → Ξ) ↦ (stepTail p).1) :=
      measurable_snoc_of_measurable measurable_fst ((measurable_histReply halg τ hsg m).comp
        (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
    have hm_st : Measurable stepTail := hm_st1.prodMk (Measurable.ite
      (((measurable_isCompAtHistory halg τ m).comp measurable_fst) (measurableSet_singleton true))
      (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (r + 1)).comp measurable_snd)
      measurable_snd)
    have hm_pair : Measurable (fun pool : ℕ → Ξ ↦ (protocolHistoryFromPool alg τ sg pool m,
        fun r : ℕ ↦ pool (protocolUsedFromPool alg τ sg pool m + r))) :=
      (measurable_protocolHistoryFromPool halg τ hsg m).prodMk (measurable_pi_iff.mpr fun r ↦
        measurable_eval_nat (f := fun (pool : ℕ → Ξ) u ↦ pool (u + r))
          (fun u ↦ measurable_pi_apply (u + r))
          ((measurable_usedAtHistory halg τ m).comp
            (measurable_protocolHistoryFromPool halg τ hsg m)))
    have hcomp_tail : (fun pool : ℕ → Ξ ↦ (protocolHistoryFromPool alg τ sg pool (m + 1),
        fun r : ℕ ↦ pool (protocolUsedFromPool alg τ sg pool (m + 1) + r))) =
        stepTail ∘ (fun pool ↦ (protocolHistoryFromPool alg τ sg pool m,
          fun r : ℕ ↦ pool (protocolUsedFromPool alg τ sg pool m + r))) := by
      funext pool; refine Prod.ext ?_ (funext fun r ↦ ?_)
      · simp [stepTail, protocolHistoryFromPool, protocolUsedFromPool]
      · dsimp only [Function.comp_apply, stepTail]; rw [protocolUsedFromPool_succ]
        split_ifs <;> simp [add_assoc, add_comm]
    let ρ := Q.map (fun pool ↦ protocolHistoryFromPool alg τ sg pool m)
    have hsucc_m : Q.map (fun pool ↦ protocolHistoryFromPool alg τ sg pool (m + 1)) =
        (ρ.prod μ₀).map stepHist := by
      have hfst : (fun pool ↦ protocolHistoryFromPool alg τ sg pool (m + 1)) =
          (fun p : H_m × (ℕ → Ξ) ↦ (stepTail p).1) ∘ (fun pool ↦ (protocolHistoryFromPool alg τ sg
            pool m, fun r : ℕ ↦ pool (protocolUsedFromPool alg τ sg pool m + r))) :=
        funext fun pool ↦ congrArg Prod.fst (congrFun hcomp_tail pool)
      rw [hfst, ← Measure.map_map hm_st1 hm_pair, ihm]
      exact map_poolStep_fst halg τ hsg μ₀ m ρ
    rw [hcomp_tail, ← Measure.map_map hm_st hm_pair, ihm]
    ext S hS
    rw [Measure.map_apply hm_st hS, ← lintegral_indicator_one (hm_st hS),
      lintegral_prod _ (measurable_one.indicator (hm_st hS) |>.aemeasurable)]
    have hinner : ∀ h : H_m, ∫⁻ t, S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepTail (h, t)) ∂Q =
        ∫⁻ z, ∫⁻ t', S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepHist (h, z), t') ∂Q ∂μ₀ :=
        fun h ↦ by
      by_cases hc : isCompAtHistory alg τ m h = true
      · let g : Ξ × (ℕ → Ξ) → ℝ≥0∞ :=
          fun q ↦ S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepHist (h, q.1), q.2)
        have hm_q : Measurable g := (measurable_one.indicator hS).comp
          ((hm_sh.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
        have hst_eq : ∀ t : ℕ → Ξ,
            S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepTail (h, t)) =
              g (t 0, fun r ↦ t (r + 1)) := fun t ↦ by simp [g, stepTail, stepHist, hc]
        simp_rw [hst_eq]
        rw [← lintegral_map hm_q ((measurable_pi_apply 0).prodMk
          (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1))), infinitePi_shift_law μ₀,
          lintegral_prod _ hm_q.aemeasurable]
      · have hcf := Bool.eq_false_iff.mpr hc
        have h1 : ∀ t : ℕ → Ξ, S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepTail (h, t)) =
            S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞)
              (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) h 0, t) := fun t ↦ by
          dsimp only [stepTail]
          rw [histReply_eq_zero_of_not_isComp alg τ sg m h _ hcf, ite_eq_right hc]
        have h2 : ∀ z : Ξ,
            (∫⁻ t', S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepHist (h, z), t') ∂Q) =
            ∫⁻ t', S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞)
              (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) h 0, t') ∂Q := fun z ↦ by
          dsimp only [stepHist]; rw [histReply_eq_zero_of_not_isComp alg τ sg m h z hcf]
        simp_rw [h1, h2, lintegral_const, measure_univ, mul_one]
    change ∫⁻ h, ∫⁻ t, S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepTail (h, t)) ∂Q ∂ρ = _
    simp_rw [hinner]
    have hm_all : Measurable (fun p : (H_m × Ξ) × (ℕ → Ξ) ↦
        S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepHist p.1, p.2)) :=
      (measurable_one.indicator hS).comp ((hm_sh.comp measurable_fst).prodMk measurable_snd)
    rw [← lintegral_prod (fun p : H_m × Ξ ↦
          ∫⁻ t', S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepHist p, t') ∂Q)
        (hm_all.lintegral_prod_right'.aemeasurable), lintegral_lintegral_swap hm_all.aemeasurable]
    have hswap : ∀ t', (∫⁻ q : H_m × Ξ,
          S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (stepHist q, t') ∂(ρ.prod μ₀)) =
        ∫⁻ h', S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (h', t')
          ∂(Q.map fun pool ↦ protocolHistoryFromPool alg τ sg pool (m + 1)) := fun t' ↦ by
      let f_t : H_m1 → ℝ≥0∞ := fun h' ↦ S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) (h', t')
      have hf_t : Measurable f_t :=
        (measurable_one.indicator hS).comp (measurable_id.prodMk measurable_const)
      change ∫⁻ q, f_t (stepHist q) ∂(ρ.prod μ₀) =
        ∫⁻ h', f_t h' ∂(Q.map fun pool ↦ protocolHistoryFromPool alg τ sg pool (m + 1))
      rw [hsucc_m, lintegral_map hf_t hm_sh]
    simp_rw [hswap]
    rw [← lintegral_prod_symm (fun p : H_m1 × (ℕ → Ξ) ↦ S.indicator (1 : H_m1 × (ℕ → Ξ) → ℝ≥0∞) p)
        (measurable_one.indicator hS |>.aemeasurable), lintegral_indicator_one hS]

private lemma map_histFromPool_succ [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] (k : ℕ) :
    let Q := Measure.infinitePi fun _ : ℕ ↦ μ₀
    Q.map (fun pool ↦ protocolHistoryFromPool alg τ sg pool (k + 1)) =
      ((Q.map (fun pool ↦ protocolHistoryFromPool alg τ sg pool k)).prod μ₀).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
          (histReply alg τ sg k p.1 p.2)) := by
  intro Q
  have hm1 : Measurable (fun p : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × (ℕ → Ξ) ↦
      Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
        (histReply alg τ sg k p.1 (p.2 0))) :=
    measurable_snoc_of_measurable measurable_fst ((measurable_histReply halg τ hsg k).comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
  have hm_pair : Measurable (fun pool : ℕ → Ξ ↦ (protocolHistoryFromPool alg τ sg pool k,
      fun r : ℕ ↦ pool (protocolUsedFromPool alg τ sg pool k + r))) :=
    (measurable_protocolHistoryFromPool halg τ hsg k).prodMk (measurable_pi_iff.mpr fun r ↦
      measurable_eval_nat (f := fun (pool : ℕ → Ξ) u ↦ pool (u + r))
        (fun u ↦ measurable_pi_apply (u + r))
        ((measurable_usedAtHistory halg τ k).comp
          (measurable_protocolHistoryFromPool halg τ hsg k)))
  have hpool_eq : (fun pool ↦ protocolHistoryFromPool alg τ sg pool (k + 1)) =
      (fun p : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × (ℕ → Ξ) ↦
        Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
          (histReply alg τ sg k p.1 (p.2 0))) ∘
      (fun pool ↦ (protocolHistoryFromPool alg τ sg pool k,
        fun r : ℕ ↦ pool (protocolUsedFromPool alg τ sg pool k + r))) := by
    ext pool r j c; simp [protocolHistoryFromPool, protocolUsedFromPool]
  rw [hpool_eq, ← Measure.map_map hm1 hm_pair, map_histFromPool_tail halg τ hsg μ₀ k]
  exact map_poolStep_fst halg τ hsg μ₀ k _

theorem map_protocolHistory_eq_fromPool [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀).map
        (fun ξ ↦ protocolHistory alg τ sg ξ k) =
      (Measure.infinitePi fun _ : ℕ ↦ μ₀).map
        (fun pool ↦ protocolHistoryFromPool alg τ sg pool k) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀
  induction k with
  | zero =>
    rw [show (fun ξ : ℕ → Fin n → Ξ ↦ protocolHistory alg τ sg ξ 0) = fun _ ↦ Fin.elim0 from rfl,
      show (fun pool : ℕ → Ξ ↦ protocolHistoryFromPool alg τ sg pool 0) = fun _ ↦ Fin.elim0
        from rfl,
      Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ k ih =>
    classical
    have hΞ : Nonempty Ξ := ⟨(nonempty_of_measure_ne_zero (by simp : μ₀ Set.univ ≠ 0)).some⟩
    let x₀ : Ξ := Classical.arbitrary Ξ
    let extendPrefix (v : Fin k → Fin n → Ξ) : ℕ → Fin n → Ξ :=
      fun r ↦ if hr : r < k then v ⟨r, hr⟩ else fun _ ↦ x₀
    have hpre_eq : ∀ ξ, protocolHistory alg τ sg ξ k =
        protocolHistory alg τ sg (extendPrefix (fun r : Fin k ↦ ξ r)) k := by
      intro ξ
      suffices h : ∀ m ≤ k, ∀ ξ₁ ξ₂ : ℕ → Fin n → Ξ, (∀ r < m, ξ₁ r = ξ₂ r) →
          protocolHistory alg τ sg ξ₁ m = protocolHistory alg τ sg ξ₂ m from
        h k le_rfl ξ _ fun r hr ↦ by simp [extendPrefix, hr]
      intro m hmk ξ₁ ξ₂ h12; induction m with
      | zero => rfl
      | succ m ihm' =>
        have hp := ihm' (Nat.le_of_succ_le hmk) (fun r hr ↦ h12 r (hr.trans (Nat.lt_succ_self m)))
        rw [protocolHistory_succ, protocolHistory_succ, hp, h12 m (Nat.lt_succ_self m)]
    have hmeas_ext : Measurable extendPrefix := measurable_pi_iff.mpr fun r ↦ by
      by_cases hr : r < k
      · simpa [extendPrefix, hr] using measurable_pi_apply (⟨r, hr⟩ : Fin k)
      · simp [extendPrefix, hr, measurable_const]
    have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀)).indepFun_prefix
      (fun r ↦ measurable_pi_apply r) k
    have hind' : IndepFun (fun ξ : ℕ → Fin n → Ξ ↦ protocolHistory alg τ sg ξ k)
        (fun ξ : ℕ → Fin n → Ξ ↦ ξ k) P := by
      rw [show (fun ξ : ℕ → Fin n → Ξ ↦ protocolHistory alg τ sg ξ k) =
          (fun v : Fin k → Fin n → Ξ ↦ protocolHistory alg τ sg (extendPrefix v) k) ∘
            (fun ξ (r : Fin k) ↦ ξ r) from funext hpre_eq]
      exact hind.comp ((measurable_protocolHistory halg τ hsg k).comp hmeas_ext) measurable_id
    have hpair : P.map (fun ξ ↦ (protocolHistory alg τ sg ξ k, ξ k)) =
        (P.map (fun ξ ↦ protocolHistory alg τ sg ξ k)).prod (Measure.pi fun _ : Fin n ↦ μ₀) := by
      rw [hind'.map_prod_eq_prod_map_map (measurable_protocolHistory halg τ hsg k).aemeasurable
        (measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval]
    let stepP : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × (Fin n → Ξ) →
        Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d) := fun p ↦
      Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
        (histReply alg τ sg k p.1 (p.2 (alg.worker k p.1)))
    have hm_stepP : Measurable stepP := measurable_snoc_of_measurable measurable_fst
      ((measurable_histReply halg τ hsg k).comp (measurable_fst.prodMk
        (measurable_apply_fin (f := fun m (p : _ × (Fin n → Ξ)) ↦ p.2 m)
          (fun m ↦ (measurable_pi_apply m).comp measurable_snd)
          ((halg.measurable_worker k).comp measurable_fst))))
    have hm_step2 : Measurable (fun p : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × Ξ ↦
        Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
          (histReply alg τ sg k p.1 p.2)) :=
      measurable_snoc_of_measurable measurable_fst (measurable_histReply halg τ hsg k)
    have hstep_eq : (fun ξ : ℕ → Fin n → Ξ ↦ protocolHistory alg τ sg ξ (k + 1)) =
        stepP ∘ (fun ξ ↦ (protocolHistory alg τ sg ξ k, ξ k)) := rfl
    rw [hstep_eq, ← Measure.map_map hm_stepP
      ((measurable_protocolHistory halg τ hsg k).prodMk (measurable_pi_apply k)), hpair, ih,
      map_histFromPool_succ halg τ hsg μ₀ k]
    ext S hS
    rw [Measure.map_apply hm_stepP hS, Measure.map_apply hm_step2 hS,
      ← lintegral_indicator_one (hm_stepP hS), ← lintegral_indicator_one (hm_step2 hS),
      lintegral_prod _ (measurable_one.indicator (hm_stepP hS) |>.aemeasurable),
      lintegral_prod _ (measurable_one.indicator (hm_step2 hS) |>.aemeasurable)]
    refine lintegral_congr fun h ↦ ?_
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦ μ₀) (alg.worker k h)).map_eq
    let g : Ξ → ℝ≥0∞ := fun z ↦ S.indicator 1
      (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) h (histReply alg τ sg k h z))
    have hg : Measurable g :=
      (measurable_one.indicator hS).comp (hm_step2.comp (measurable_const.prodMk measurable_id))
    change ∫⁻ v, g (v (alg.worker k h)) ∂(Measure.pi fun _ : Fin n ↦ μ₀) = ∫⁻ y, g y ∂μ₀
    rw [← lintegral_map hg (measurable_pi_apply (alg.worker k h)), hmp]

theorem map_fullHistory_eq_fromPool [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀).map (fullHistory alg τ sg) =
      (Measure.infinitePi fun _ : ℕ ↦ μ₀).map (fullHistoryFromPool alg τ sg) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀
  let Q := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hm_full := measurable_fullHistory halg τ hsg
  have hm_pool : Measurable (fullHistoryFromPool alg τ sg) := measurable_pi_iff.mpr fun k ↦
    (measurable_pi_apply (Fin.last k)).comp (measurable_protocolHistoryFromPool halg τ hsg (k + 1))
  let M₁ := P.map (fullHistory alg τ sg); let M₂ := Q.map (fullHistoryFromPool alg τ sg)
  let P_fam : ∀ I : Finset ℕ, Measure (∀ i : I, Fin B → EuclideanSpace ℝ (Fin d)) :=
    fun I ↦ M₁.map I.restrict
  have h1 : IsProjectiveLimit M₁ P_fam := fun _ ↦ rfl
  have h2 : IsProjectiveLimit M₂ P_fam := fun I ↦ by
    let K := I.sup id + 1
    let proj : (Fin K → Fin B → EuclideanSpace ℝ (Fin d)) →
        (∀ i : I, Fin B → EuclideanSpace ℝ (Fin d)) :=
      fun h i ↦ h ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    have hm_proj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hm_pre : Measurable (fun H : ℕ → Fin B → EuclideanSpace ℝ (Fin d) ↦ histPrefix H K) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
    have hhp : (fun pool ↦ histPrefix (fullHistoryFromPool alg τ sg pool) K) =
        fun pool ↦ protocolHistoryFromPool alg τ sg pool K := funext fun pool ↦ by
      rw [protocolHistoryFromPool_eq_protocolHistory, ← histPrefix_fullHistory]
      ext r j c; simp [fullHistoryFromPool, protocolReplyFromPool,
        protocolReply_def, protocolHistoryFromPool_eq_protocolHistory]
    dsimp only [P_fam]
    rw [show I.restrict = proj ∘ (fun H ↦ histPrefix H K) from rfl,
      ← Measure.map_map hm_proj hm_pre, ← Measure.map_map hm_proj hm_pre]
    dsimp only [M₁, M₂]; rw [Measure.map_map hm_pre hm_full, Measure.map_map hm_pre hm_pool]
    simp_rw [Function.comp_def, histPrefix_fullHistory, hhp]
    rw [map_protocolHistory_eq_fromPool halg τ hsg μ₀ K]
  exact h1.unique h2

theorem lintegral_infGradNormSqByTime_eq_fromPool [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Measurable gradF)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] (t : ℝ) :
    ∫⁻ ξ, infGradNormSqByTime alg τ gradF sg ξ t
        ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀) =
      ∫⁻ pool, infGradNormSqByTimeFromPool alg τ gradF sg pool t
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀) := by
  have heq : ∀ pool, infGradNormSqByTimeFromPool alg τ gradF sg pool t =
      histInfGradNormSqByTime alg τ gradF (fullHistoryFromPool alg τ sg pool) t := fun pool ↦ by
    rw [infGradNormSqByTimeFromPool, infGradNormSqByTime_eq_hist]; congr 1; ext k j c
    simp [protocolReply_def, fullHistoryFromPool, protocolReplyFromPool,
      protocolHistoryFromPool_eq_protocolHistory]
  simp_rw [infGradNormSqByTime_eq_hist, heq]
  have hm_pool : Measurable (fullHistoryFromPool alg τ sg) := measurable_pi_iff.mpr fun k ↦
    (measurable_pi_apply (Fin.last k)).comp (measurable_protocolHistoryFromPool halg τ hsg (k + 1))
  rw [← lintegral_map (measurable_histInfGradNormSqByTime halg τ hg t)
      (measurable_fullHistory halg τ hsg),
    ← lintegral_map (measurable_histInfGradNormSqByTime halg τ hg t) hm_pool,
    map_fullHistory_eq_fromPool halg τ hsg μ₀]

theorem prob_fullHistory_eq_fromPool [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {E : Set (ℕ → Fin B → EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀)
        (fullHistory alg τ sg ⁻¹' E) =
      (Measure.infinitePi fun _ : ℕ ↦ μ₀) (fullHistoryFromPool alg τ sg ⁻¹' E) := by
  have hm_pool : Measurable (fullHistoryFromPool alg τ sg) := measurable_pi_iff.mpr fun k ↦
    (measurable_pi_apply (Fin.last k)).comp (measurable_protocolHistoryFromPool halg τ hsg (k + 1))
  rw [← Measure.map_apply (measurable_fullHistory halg τ hsg) hE,
    ← Measure.map_apply hm_pool hE, map_fullHistory_eq_fromPool halg τ hsg μ₀]

end Coupling
end SamplePoolExecution

/-! ### Function Class, Oracle Class, and Minimax Time Complexity -/

section ClassesAndMinimaxTime

/-- Smooth lower-bounded function class with gap at most `Δ` and `Lbar`-Lipschitz gradient. -/
def InFuncClass (d : ℕ) (Δ Lbar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  TauCeti.HasLipschitzGrad Lbar f gradF ∧ ∃ fStar, HasLowerBound f fStar ∧ f 0 - fStar ≤ Δ

theorem inFuncClass_def (d : ℕ) (Δ Lbar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : InFuncClass d Δ Lbar f gradF =
    (TauCeti.HasLipschitzGrad Lbar f gradF ∧ ∃ fStar, HasLowerBound f fStar ∧ f 0 - fStar ≤ Δ) :=
  rfl

@[simp, grind =] theorem inFuncClass_iff {d : ℕ} {Δ Lbar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} : InFuncClass d Δ Lbar f gradF ↔
    TauCeti.HasLipschitzGrad Lbar f gradF ∧ ∃ fStar, HasLowerBound f fStar ∧ f 0 - fStar ≤ Δ :=
  Iff.rfl

theorem inFuncClass_iff_sInf {d : ℕ} {Δ Lbar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} : InFuncClass d Δ Lbar f gradF ↔
    TauCeti.HasLipschitzGrad Lbar f gradF ∧ BddBelow (Set.range f) ∧
      f 0 - sInf (Set.range f) ≤ Δ :=
  ⟨fun ⟨hl, fStar, hlb, hle⟩ ↦ ⟨hl, ⟨fStar, fun _ ⟨x, hx⟩ ↦ hx ▸ hlb x⟩, by
    linarith [le_csInf (Set.range_nonempty f) fun _ ⟨x, hx⟩ ↦ hx ▸ hlb x]⟩,
    fun ⟨hl, hbdd, hle⟩ ↦ ⟨hl, sInf (Set.range f), fun x ↦ csInf_le hbdd ⟨x, rfl⟩, hle⟩⟩

namespace InFuncClass
variable {d : ℕ} {Δ Lbar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
theorem hasLipschitzGrad (h : InFuncClass d Δ Lbar f gradF) :
    TauCeti.HasLipschitzGrad Lbar f gradF := h.1
theorem continuous_grad (h : InFuncClass d Δ Lbar f gradF) : Continuous gradF := h.1.continuous_grad
theorem measurable_grad (h : InFuncClass d Δ Lbar f gradF) : Measurable gradF :=
  h.continuous_grad.measurable
end InFuncClass

/-- Mean-squared smooth unbiased bounded-variance variable-batch stochastic oracle class. -/
def InOracleClass (d n B : ℕ) (τ : Fin n → ℕ → ℝ) (σ Lbar : ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Fin n → Measure Ξ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ B ∧ IsBatchTimeModel τ ∧ (∀ i, IsUnbiasedBoundedVar (μ i) gradF (sg i) σ) ∧
    (∀ i, IsMeanSquaredSmooth (μ i) (sg i) Lbar)

theorem inOracleClass_def (d n B : ℕ) (τ : Fin n → ℕ → ℝ) (σ Lbar : ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Fin n → Measure Ξ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) :
    InOracleClass d n B τ σ Lbar gradF μ sg = (1 ≤ B ∧ IsBatchTimeModel τ ∧
      (∀ i, IsUnbiasedBoundedVar (μ i) gradF (sg i) σ) ∧
      (∀ i, IsMeanSquaredSmooth (μ i) (sg i) Lbar)) := rfl

@[simp, grind =] theorem inOracleClass_iff {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {σ Lbar : ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : Fin n → Measure Ξ}
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} :
    InOracleClass d n B τ σ Lbar gradF μ sg ↔ 1 ≤ B ∧ IsBatchTimeModel τ ∧
      (∀ i, IsUnbiasedBoundedVar (μ i) gradF (sg i) σ) ∧
      (∀ i, IsMeanSquaredSmooth (μ i) (sg i) Lbar) := Iff.rfl

/-- Minimum time `t` for `alg` to achieve expected infimal squared gradient norm at most `ε`. -/
def algTimeToEps {d n B : ℕ} (τ : Fin n → ℕ → ℝ) (ε : ℝ) {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0∞) (gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : ι → Fin n → Measure Ξ)
    (sg : ι → Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (alg : ProtocolAlg d n B) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ ∑ s : ι, w s *
    ∫⁻ ξ, infGradNormSqByTime alg τ (gradF s) (sg s) ξ t.toReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ s)) ≤ ENNReal.ofReal ε}

/-- Infimal time to accuracy `ε` over all valid deterministic zero-respecting protocol
algorithms (`\mathcal{A}_{\mathrm{zr}}` in Definition `def:time_complexity`). -/
def mixtureTimeToEps {d n : ℕ} (B : ℕ) (τ : Fin n → ℕ → ℝ) (ε : ℝ) {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0∞) (gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : ι → Fin n → Measure Ξ)
    (sg : ι → Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ (alg : ProtocolAlg d n B) (_ : IsProtocolAlg alg) (_ : IsZeroRespecting alg),
    algTimeToEps τ ε w gradF μ sg alg

/-- Minimax time complexity (`def:time_complexity`) over finite probability mixtures of valid
function-oracle instances and valid deterministic zero-respecting protocol algorithms. -/
def minimaxTime (d n B : ℕ) (τ : Fin n → ℕ → ℝ) (Δ Lbar σ ε : ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : 1 ≤ m) (w : Fin m → ℝ≥0∞) (_ : ∑ s : Fin m, w s = 1)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Fin m → Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (sg : Fin m → Fin n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_ : ∀ s : Fin m, InFuncClass d Δ Lbar (f s) (gradF s) ∧
      InOracleClass d n B τ σ Lbar (gradF s) (μ s) (sg s)),
    mixtureTimeToEps B τ ε w gradF μ sg

theorem le_algTimeToEps_of_lt {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {ε : ℝ} {ι : Type*} [Fintype ι]
    {w : ι → ℝ≥0∞} {gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : ι → Fin n → Measure Ξ}
    {sg : ι → Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {alg : ProtocolAlg d n B} {T₀ : ℝ≥0∞}
    (hlt : ∀ t : ℝ≥0∞, t ≠ ⊤ → t < T₀ → ENNReal.ofReal ε < ∑ s : ι, w s *
      ∫⁻ ξ, infGradNormSqByTime alg τ (gradF s) (sg s) ξ t.toReal
        ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ s))) :
    T₀ ≤ algTimeToEps τ ε w gradF μ sg alg :=
  le_sInf fun t ⟨ht_top, ht_le⟩ ↦ not_lt.mp fun ht_lt ↦ (hlt t ht_top ht_lt).not_ge ht_le

theorem le_mixtureTimeToEps {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {ε : ℝ} {ι : Type*} [Fintype ι]
    {w : ι → ℝ≥0∞} {gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : ι → Fin n → Measure Ξ}
    {sg : ι → Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {T₀ : ℝ≥0∞}
    (h : ∀ alg : ProtocolAlg d n B, IsProtocolAlg alg → IsZeroRespecting alg →
      T₀ ≤ algTimeToEps τ ε w gradF μ sg alg) :
    T₀ ≤ mixtureTimeToEps B τ ε w gradF μ sg := le_iInf fun alg ↦ le_iInf₂ (h alg)

theorem le_minimaxTime_of_finite_mixture {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε : ℝ}
    {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ≥0∞} (hw : ∑ s : Fin m, w s = 1)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Fin m → Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (sg : Fin m → Fin n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hcl : ∀ s : Fin m, InFuncClass d Δ Lbar (f s) (gradF s) ∧
      InOracleClass d n B τ σ Lbar (gradF s) (μ s) (sg s)) {T₀ : ℝ≥0∞}
    (hT : T₀ ≤ mixtureTimeToEps B τ ε w gradF μ sg) : T₀ ≤ minimaxTime d n B τ Δ Lbar σ ε :=
  hT.trans (le_iSup₂_of_le m hm (le_iSup₂_of_le w hw
    (le_iSup_of_le f (le_iSup_of_le gradF (le_iSup_of_le μ (le_iSup₂_of_le sg hcl le_rfl))))))

theorem le_minimaxTime_of_finite_uniform {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε : ℝ}
    {m : ℕ} (hm : 1 ≤ m) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Fin m → Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (sg : Fin m → Fin n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hcl : ∀ s : Fin m, InFuncClass d Δ Lbar (f s) (gradF s) ∧
      InOracleClass d n B τ σ Lbar (gradF s) (μ s) (sg s)) {T₀ : ℝ≥0∞}
    (hT : T₀ ≤ mixtureTimeToEps B τ ε (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹) gradF μ sg) :
    T₀ ≤ minimaxTime d n B τ Δ Lbar σ ε := by
  have hw : ∑ _ : Fin m, (m : ℝ≥0∞)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top m)
  exact le_minimaxTime_of_finite_mixture hm hw f gradF μ sg hcl hT

theorem le_minimaxTime_of_single {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : InFuncClass d Δ Lbar f gradF) (ho : InOracleClass d n B τ σ Lbar gradF μ sg)
    {T₀ : ℝ≥0∞} (hT : T₀ ≤ mixtureTimeToEps B τ ε (fun _ : Fin 1 ↦ 1) (fun _ ↦ gradF)
      (fun _ ↦ μ) (fun _ ↦ sg)) : T₀ ≤ minimaxTime d n B τ Δ Lbar σ ε :=
  le_minimaxTime_of_finite_mixture le_rfl (by simp) _ _ _ _ (fun _ ↦ ⟨hf, ho⟩) hT

theorem isUnbiasedBoundedVar_map_retract {d : ℕ} {Ξ₁ Ξ₂ : Type*} [MeasurableSpace Ξ₁]
    [MeasurableSpace Ξ₂] {μ : Measure Ξ₁}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : EuclideanSpace ℝ (Fin d) → Ξ₁ → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (h : IsUnbiasedBoundedVar μ gradF sg σ) {e : Ξ₁ → Ξ₂} {g : Ξ₂ → Ξ₁}
    (he : Measurable e) (hg : Measurable g) (hge : ∀ z, g (e z) = z) :
    IsUnbiasedBoundedVar (μ.map e) gradF (fun x z ↦ sg x (g z)) σ := by
  have := h.isProbabilityMeasure
  have hsm : StronglyMeasurable (Function.uncurry fun x z ↦ sg x (g z)) :=
    h.stronglyMeasurable_uncurry.comp_measurable (measurable_fst.prodMk (hg.comp measurable_snd))
  refine ⟨inferInstance, h.sigma_nonneg, hsm, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (memLp_map_measure_iff (hsm.of_uncurry_left (x := x)).aestronglyMeasurable
      he.aemeasurable).mpr (by simpa [Function.comp_def, hge] using h.memLp x)
  · rw [integral_map he.aemeasurable (hsm.of_uncurry_left (x := x)).aestronglyMeasurable]
    simpa [hge] using h.unbiased x
  · have hv : StronglyMeasurable (fun z ↦ ‖sg x (g z) - gradF x‖ ^ 2) :=
      ((hsm.of_uncurry_left (x := x)).sub stronglyMeasurable_const).norm.pow 2
    rw [integral_map he.aemeasurable hv.aestronglyMeasurable]
    simpa [hge] using h.variance_le x

theorem isMeanSquaredSmooth_map_retract {d : ℕ} {Ξ₁ Ξ₂ : Type*} [MeasurableSpace Ξ₁]
    [MeasurableSpace Ξ₂] {μ : Measure Ξ₁}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : EuclideanSpace ℝ (Fin d) → Ξ₁ → EuclideanSpace ℝ (Fin d)} {σ Lbar : ℝ}
    (hub : IsUnbiasedBoundedVar μ gradF sg σ) (hmss : IsMeanSquaredSmooth μ sg Lbar)
    {e : Ξ₁ → Ξ₂} {g : Ξ₂ → Ξ₁} (he : Measurable e) (hg : Measurable g) (hge : ∀ z, g (e z) = z) :
    IsMeanSquaredSmooth (μ.map e) (fun x z ↦ sg x (g z)) Lbar := by
  have hsm : ∀ x y, StronglyMeasurable (fun z ↦ ‖sg x (g z) - sg y (g z)‖ ^ 2) := fun x y ↦
    (((hub.stronglyMeasurable_apply x).comp_measurable hg).sub
      ((hub.stronglyMeasurable_apply y).comp_measurable hg)).norm.pow 2
  refine ⟨hmss.pos, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · exact (integrable_map_measure (hsm x y).aestronglyMeasurable he.aemeasurable).mpr
      (by simpa [Function.comp_def, hge] using hmss.integrable_norm_sub_sq x y)
  · rw [integral_map he.aemeasurable (hsm x y).aestronglyMeasurable]
    simpa [hge] using hmss.integral_norm_sub_sq_le x y

theorem algTimeToEps_map_retract {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {ε : ℝ} {ι : Type*}
    [Fintype ι] {w : ι → ℝ≥0∞} {gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgf : ∀ s, Measurable (gradF s)) {Ξ₁ Ξ₂ : Type*} [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    {μ : ι → Fin n → Measure Ξ₁} (hprob : ∀ s i, IsProbabilityMeasure (μ s i))
    {sg : ι → Fin n → EuclideanSpace ℝ (Fin d) → Ξ₁ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ s i, StronglyMeasurable (Function.uncurry (sg s i)))
    {e : Ξ₁ → Ξ₂} {g : Ξ₂ → Ξ₁} (he : Measurable e) (hg : Measurable g) (hge : ∀ z, g (e z) = z)
    {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg) :
    algTimeToEps τ ε w gradF (fun s i ↦ (μ s i).map e) (fun s i x z ↦ sg s i x (g z)) alg =
      algTimeToEps τ ε w gradF μ sg alg := by
  have hsg' : ∀ s i, StronglyMeasurable (Function.uncurry fun x z ↦ sg s i x (g z)) := fun s i ↦
    (hsg s i).comp_measurable (measurable_fst.prodMk (hg.comp measurable_snd))
  have hm_v : Measurable (fun (v : Fin n → Ξ₁) i ↦ e (v i)) :=
    measurable_pi_iff.mpr fun i ↦ he.comp (measurable_pi_apply i)
  have hm_ξ : Measurable (fun (ξ : ℕ → Fin n → Ξ₁) k i ↦ e (ξ k i)) :=
    measurable_pi_iff.mpr fun k ↦ hm_v.comp (measurable_pi_apply k)
  have hpi : ∀ s, (Measure.pi (μ s)).map (fun (v : Fin n → Ξ₁) i ↦ e (v i)) =
      Measure.pi (fun i ↦ (μ s i).map e) := fun s ↦ by
    have := hprob s
    symm; refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply hm_v (MeasurableSet.univ_pi hA)]
    have hpre : (fun (v : Fin n → Ξ₁) i ↦ e (v i)) ⁻¹' Set.univ.pi A =
        Set.univ.pi fun i ↦ e ⁻¹' A i := by ext v; simp
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply he (hA i)).symm
  have hinf : ∀ s, (Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ s)).map
      (fun (ξ : ℕ → Fin n → Ξ₁) k i ↦ e (ξ k i)) =
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi (fun i ↦ (μ s i).map e) := fun s ↦ by
    have := hprob s
    rw [Measure.infinitePi_map_pi (f := fun _ (v : Fin n → Ξ₁) i ↦ e (v i)) _ (fun _ ↦ hm_v)]
    simp_rw [hpi s]
  have hhist : ∀ s (ξ : ℕ → Fin n → Ξ₁) k,
      protocolHistory alg τ (fun i x z ↦ sg s i x (g z)) (fun k i ↦ e (ξ k i)) k =
        protocolHistory alg τ (sg s) ξ k := fun s ξ k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [protocolHistory_succ, protocolHistory_succ, ih]; simp [histReply_def, hge]
  have hint : ∀ s t, ∫⁻ ξ', infGradNormSqByTime alg τ (gradF s) (fun i x z ↦ sg s i x (g z)) ξ' t
      ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun i ↦ (μ s i).map e) =
      ∫⁻ ξ, infGradNormSqByTime alg τ (gradF s) (sg s) ξ t
        ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ s)) := fun s t ↦ by
    rw [← hinf s, lintegral_map (measurable_infGradNormSqByTime halg τ (hgf s) (hsg' s) t) hm_ξ]
    simp only [infGradNormSqByTime_def, protocolIsCompletion_def, protocolQueryTime_def,
      protocolCompletedBatchSize_def, protocolCompletedPoints_def, protocolWorkerStates_def,
      protocolWorker_def, hhist]
    rfl
  dsimp only [algTimeToEps]; simp_rw [hint]

theorem le_minimaxTime_of_retract_finite_uniform {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε : ℝ}
    {m : ℕ} (hm : 1 ≤ m) {Ξ : Type*} [MeasurableSpace Ξ]
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Fin m → Fin n → Measure Ξ)
    (sg : Fin m → Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (hcl : ∀ s : Fin m, InFuncClass d Δ Lbar (f s) (gradF s) ∧
      InOracleClass d n B τ σ Lbar (gradF s) (μ s) (sg s))
    {e : Ξ → EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → Ξ}
    (he : Measurable e) (hg : Measurable g) (hge : ∀ z, g (e z) = z) {T₀ : ℝ≥0∞}
    (hT : T₀ ≤ mixtureTimeToEps B τ ε (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹) gradF μ sg) :
    T₀ ≤ minimaxTime d n B τ Δ Lbar σ ε := by
  refine le_minimaxTime_of_finite_uniform hm f gradF (fun s i ↦ (μ s i).map e)
    (fun s i x z ↦ sg s i x (g z)) (fun s ↦ ⟨(hcl s).1, (hcl s).2.1, (hcl s).2.2.1,
      fun i ↦ isUnbiasedBoundedVar_map_retract ((hcl s).2.2.2.1 i) he hg hge,
      fun i ↦ isMeanSquaredSmooth_map_retract ((hcl s).2.2.2.1 i) ((hcl s).2.2.2.2 i) he hg hge⟩)
    (le_mixtureTimeToEps fun alg halg hzr ↦ ?_)
  rw [algTimeToEps_map_retract (fun s ↦ (hcl s).1.measurable_grad)
    (fun s i ↦ ((hcl s).2.2.2.1 i).isProbabilityMeasure)
    (fun s i ↦ ((hcl s).2.2.2.1 i).stronglyMeasurable_uncurry) he hg hge halg]
  exact hT.trans ((iInf_le _ alg).trans (iInf₂_le halg hzr))

theorem le_minimaxTime_of_retract_single {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε : ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Fin n → Measure Ξ) (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (hf : InFuncClass d Δ Lbar f gradF) (ho : InOracleClass d n B τ σ Lbar gradF μ sg)
    {e : Ξ → EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → Ξ}
    (he : Measurable e) (hg : Measurable g) (hge : ∀ z, g (e z) = z) {T₀ : ℝ≥0∞}
    (hT : T₀ ≤ mixtureTimeToEps B τ ε (fun _ : Fin 1 ↦ 1) (fun _ ↦ gradF) (fun _ ↦ μ)
      (fun _ ↦ sg)) :
    T₀ ≤ minimaxTime d n B τ Δ Lbar σ ε := by
  refine le_minimaxTime_of_single f gradF (fun i ↦ (μ i).map e) (fun i x z ↦ sg i x (g z)) hf
    ⟨ho.1, ho.2.1, fun i ↦ isUnbiasedBoundedVar_map_retract (ho.2.2.1 i) he hg hge,
      fun i ↦ isMeanSquaredSmooth_map_retract (ho.2.2.1 i) (ho.2.2.2 i) he hg hge⟩
    (le_mixtureTimeToEps fun alg halg hzr ↦ ?_)
  rw [algTimeToEps_map_retract (fun _ ↦ hf.measurable_grad)
    (fun _ i ↦ (ho.2.2.1 i).isProbabilityMeasure)
    (fun _ i ↦ (ho.2.2.1 i).stronglyMeasurable_uncurry) he hg hge halg]
  exact hT.trans ((iInf_le _ alg).trans (iInf₂_le halg hzr))

end ClassesAndMinimaxTime

end Papers.arxiv_2605_08871
