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

public import PaperLib.Optimization.FirstOrder.ZeroChain.ChainFunction
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2605_08871.Defs
public import Papers.arxiv_2605_08871.Timing

/-!
# Variable-Batch Time-Multiple-Oracles Protocol Core

Batch-time computation assumption, variable-batch worker oracle state and transition, measurable
deterministic algorithm class, protocol execution and measurability, causal and literal
zero-respecting predicates, and worker/total/post-step completion-count upper bounds.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871`:

* `IsBatchTimeModel`, `OracleState`, `oracleStateInit`, `variableBatchOracleStep`: variable-batch
  computation time assumption, worker internal state `(s_t, s_X, s_b, s_q)`, and oracle transition.
* `ProtocolAlg`, `IsProtocolAlg`, `constZeroProtocolAlg`: measurable deterministic algorithm class.
* `replayWorkerStates`, `isCompAtHistory`, `histReply`, `usedAtHistory`, `protocolHistory`,
  `protocolWorkerStates`, `protocolWorkerSubmitStep`, `protocolQueryTime`, `protocolWorker`,
  `protocolBatchSize`, `protocolQueryPoints`, `protocolReply`, `protocolIsCompletion`,
  `protocolCompletedBatchSize`, `protocolCompletedPoints`, `protocolCompletedSubmitStep`,
  `fullHistory`, `completedPointsByTime`, `infGradNormSqByTime`, `protocolStep_eq_oracleStep`:
  protocol execution, completed-point set $S_t$, infimal squared gradient norm, and measurability.
* `IsZeroRespecting`, `IsLiteralZeroRespecting`, `isLiteralZeroRespecting_of_isZeroRespecting`:
  causal received-reply and literal source zero-respecting conditions.
* `card_worker_completions_le`, `card_total_completions_le`, `completedPointsByTime_ncard_le`,
  `card_post_completions_le`: total and post-step completion-count upper bounds.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{protocol}`, `\label{ass:batch-time}`
  (`paper.tex` lines 658–754): `OracleState`, `variableBatchOracleStep`, `IsBatchTimeModel`,
  `protocolHistory`, `protocolReply`, `protocolIsCompletion`, `protocolStep_eq_oracleStep`.
* `\label{def:alg_class}`, `\label{def:zr}` (`paper.tex` lines 761–796): `ProtocolAlg`,
  `IsProtocolAlg`, `IsZeroRespecting`, `IsLiteralZeroRespecting`.
* `\label{def:time_complexity}` (`paper.tex` lines 817–834): `completedPointsByTime`,
  `infGradNormSqByTime`.

## Formalization Notes

* `\label{def:zr}` (`arXiv:2605.08871v1`, `paper.tex` lines 774–796): the literal phrasing
  (`IsLiteralZeroRespecting`) refers to eventual completed batch gradients `G_{\mathrm{comp}}^s`
  for `s < r` rather than replies received before step `r`; `IsZeroRespecting` encodes the causal
  received-reply condition, while `IsLiteralZeroRespecting` is retained separately.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2605_08871

/-! ### Batch-Time Model (`ass:batch-time`) -/

section BatchTimeModel

/-- Variable-batch computation time assumption for `n` heterogeneous parallel workers. -/
def IsBatchTimeModel {n : ℕ} (τ : Fin n → ℕ → ℝ) : Prop :=
  (∀ i k l, 1 ≤ k → k ≤ l → τ i k ≤ τ i l) ∧ IsFixedComputationModel (fun i ↦ τ i 1)

theorem isBatchTimeModel_def {n : ℕ} (τ : Fin n → ℕ → ℝ) : IsBatchTimeModel τ =
    ((∀ i k l, 1 ≤ k → k ≤ l → τ i k ≤ τ i l) ∧ IsFixedComputationModel (fun i ↦ τ i 1)) := rfl

@[simp, grind =] theorem isBatchTimeModel_iff {n : ℕ} {τ : Fin n → ℕ → ℝ} : IsBatchTimeModel τ ↔
    (∀ i k l, 1 ≤ k → k ≤ l → τ i k ≤ τ i l) ∧ IsFixedComputationModel (fun i ↦ τ i 1) := Iff.rfl

namespace IsBatchTimeModel
variable {n : ℕ} {τ : Fin n → ℕ → ℝ}
theorem mono (h : IsBatchTimeModel τ) {i : Fin n} {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    τ i k ≤ τ i l := h.1 i k l hk hkl
theorem fixedComputationModel (h : IsBatchTimeModel τ) :
    IsFixedComputationModel (fun i ↦ τ i 1) := h.2
theorem unitTime_pos (h : IsBatchTimeModel τ) (i : Fin n) : 0 < τ i 1 :=
  h.fixedComputationModel.pos i
theorem unitTime_nonneg (h : IsBatchTimeModel τ) (i : Fin n) : 0 ≤ τ i 1 :=
  h.fixedComputationModel.nonneg i
theorem unitTime_mono (h : IsBatchTimeModel τ) : Monotone (fun i ↦ τ i 1) :=
  h.fixedComputationModel.monotone
theorem le_of_one_le (h : IsBatchTimeModel τ) (i : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    τ i 1 ≤ τ i k := h.mono le_rfl hk
theorem pos_of_one_le (h : IsBatchTimeModel τ) (i : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    0 < τ i k := lt_of_lt_of_le (h.unitTime_pos i) (h.le_of_one_le i hk)
end IsBatchTimeModel

theorem isBatchTimeModel_const {n : ℕ} {τ₀ : Fin n → ℝ} (hτ : IsFixedComputationModel τ₀) :
    IsBatchTimeModel (fun i _ ↦ τ₀ i) := ⟨fun _ _ _ _ _ ↦ le_rfl, hτ⟩

end BatchTimeModel

/-! ### Variable-Batch Time Oracle (`eq:time_k-batch-oracle-variable`) -/

section VariableBatchOracle

/-- Internal state `(s_t, s_X, s_b, s_q)` of a variable-batch worker oracle. -/
@[ext]
structure OracleState (d B : ℕ) where
  /-- Time at which the currently active batch was submitted. -/
  startTime : ℝ
  /-- Query points of the currently active batch (padded by `0` past `batchSize`). -/
  queryPoints : Fin B → EuclideanSpace ℝ (Fin d)
  /-- Size of the currently active batch. -/
  batchSize : ℕ
  /-- Busy indicator (`true` iff a batch computation is in progress). -/
  busy : Bool

/-- Initial idle state `(0, 0, 0, false)` of a worker oracle. -/
def oracleStateInit (d B : ℕ) : OracleState d B := ⟨0, 0, 0, false⟩
theorem oracleStateInit_def (d B : ℕ) : oracleStateInit d B = ⟨0, 0, 0, false⟩ := rfl
@[simp, grind =] theorem oracleStateInit_startTime (d B : ℕ) :
    (oracleStateInit d B).startTime = 0 := rfl
@[simp, grind =] theorem oracleStateInit_queryPoints (d B : ℕ) :
    (oracleStateInit d B).queryPoints = 0 := rfl
@[simp, grind =] theorem oracleStateInit_batchSize (d B : ℕ) :
    (oracleStateInit d B).batchSize = 0 := rfl
@[simp, grind =] theorem oracleStateInit_busy (d B : ℕ) :
    (oracleStateInit d B).busy = false := rfl
instance instInhabitedOracleState (d B : ℕ) : Inhabited (OracleState d B) := ⟨oracleStateInit d B⟩

/-- One interaction with a variable-batch time-multiple oracle. -/
def variableBatchOracleStep {d B : ℕ} {Ξ : Type*} (τ : ℕ → ℝ)
    (sg : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (b : ℕ) (X : Fin B → EuclideanSpace ℝ (Fin d)) (s : OracleState d B) (ξ : Ξ) :
    OracleState d B × (Fin B → EuclideanSpace ℝ (Fin d)) :=
  if !s.busy then (⟨t, X, b, true⟩, 0)
  else if t < s.startTime + τ s.batchSize then (s, 0)
  else (oracleStateInit d B,
    fun j : Fin B ↦ if (j : ℕ) < s.batchSize then sg (s.queryPoints j) ξ else 0)

theorem variableBatchOracleStep_def {d B : ℕ} {Ξ : Type*} (τ : ℕ → ℝ)
    (sg : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (b : ℕ) (X : Fin B → EuclideanSpace ℝ (Fin d)) (s : OracleState d B) (ξ : Ξ) :
    variableBatchOracleStep τ sg t b X s ξ = if !s.busy then (⟨t, X, b, true⟩, 0)
      else if t < s.startTime + τ s.batchSize then (s, 0)
      else (oracleStateInit d B,
        fun j : Fin B ↦ if (j : ℕ) < s.batchSize then sg (s.queryPoints j) ξ else 0) := rfl

theorem variableBatchOracleStep_idle {d B : ℕ} {Ξ : Type*} (τ : ℕ → ℝ)
    (sg : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (b : ℕ) (X : Fin B → EuclideanSpace ℝ (Fin d)) {s : OracleState d B} (ξ : Ξ)
    (hs : s.busy = false) : variableBatchOracleStep τ sg t b X s ξ = (⟨t, X, b, true⟩, 0) := by
  rw [variableBatchOracleStep_def, hs]; simp

theorem variableBatchOracleStep_busy_lt {d B : ℕ} {Ξ : Type*} (τ : ℕ → ℝ)
    (sg : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (b : ℕ) (X : Fin B → EuclideanSpace ℝ (Fin d)) {s : OracleState d B} (ξ : Ξ)
    (hs : s.busy = true) (ht : t < s.startTime + τ s.batchSize) :
    variableBatchOracleStep τ sg t b X s ξ = (s, 0) := by
  rw [variableBatchOracleStep_def, hs]; simp [ht]

theorem variableBatchOracleStep_busy_ge {d B : ℕ} {Ξ : Type*} (τ : ℕ → ℝ)
    (sg : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (b : ℕ) (X : Fin B → EuclideanSpace ℝ (Fin d)) {s : OracleState d B} (ξ : Ξ)
    (hs : s.busy = true) (ht : s.startTime + τ s.batchSize ≤ t) :
    variableBatchOracleStep τ sg t b X s ξ = (oracleStateInit d B,
      fun j : Fin B ↦ if (j : ℕ) < s.batchSize then sg (s.queryPoints j) ξ else 0) := by
  rw [variableBatchOracleStep_def, hs]; simp [not_lt.mpr ht]

end VariableBatchOracle

/-! ### Algorithm Class (`def:alg_class`) -/

section AlgorithmClass

/-- Deterministic time-multiple-oracle algorithm selecting query time, worker, batch size, and
batch query points from previously received gradient replies. -/
@[ext]
structure ProtocolAlg (d n B : ℕ) where
  /-- Query timestamp `t_k` chosen from the previous `k` received replies. -/
  queryTime : (k : ℕ) → (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) → ℝ
  /-- Worker index `i_k` queried at step `k`. -/
  worker : (k : ℕ) → (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) → Fin n
  /-- Batch size `b_k ∈ {1, ..., B}` submitted at step `k`. -/
  batchSize : (k : ℕ) → (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) → ℕ
  /-- Padded tuple of query points submitted at step `k`. -/
  queryPoints : (k : ℕ) → (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) →
    Fin B → EuclideanSpace ℝ (Fin d)

/-- Measurability, monotonicity, and batch-size validity of a protocol algorithm. -/
def IsProtocolAlg {d n B : ℕ} (alg : ProtocolAlg d n B) : Prop :=
  (∀ k, Measurable (alg.queryTime k)) ∧ (∀ k, Measurable (alg.worker k)) ∧
    (∀ k, Measurable (alg.batchSize k)) ∧ (∀ k, Measurable (alg.queryPoints k)) ∧
    (∀ k hist, 0 ≤ alg.queryTime k hist) ∧
    (∀ k hist, alg.queryTime k (fun i ↦ hist i.castSucc) ≤ alg.queryTime (k + 1) hist) ∧
    (∀ k hist, 1 ≤ alg.batchSize k hist) ∧ (∀ k hist, alg.batchSize k hist ≤ B) ∧
    (∀ k hist (j : Fin B), alg.batchSize k hist ≤ (j : ℕ) → alg.queryPoints k hist j = 0)

theorem isProtocolAlg_def {d n B : ℕ} (alg : ProtocolAlg d n B) : IsProtocolAlg alg =
    ((∀ k, Measurable (alg.queryTime k)) ∧ (∀ k, Measurable (alg.worker k)) ∧
      (∀ k, Measurable (alg.batchSize k)) ∧ (∀ k, Measurable (alg.queryPoints k)) ∧
      (∀ k hist, 0 ≤ alg.queryTime k hist) ∧
      (∀ k hist, alg.queryTime k (fun i ↦ hist i.castSucc) ≤ alg.queryTime (k + 1) hist) ∧
      (∀ k hist, 1 ≤ alg.batchSize k hist) ∧ (∀ k hist, alg.batchSize k hist ≤ B) ∧
      (∀ k hist (j : Fin B),
        alg.batchSize k hist ≤ (j : ℕ) → alg.queryPoints k hist j = 0)) := rfl

@[simp, grind =] theorem isProtocolAlg_iff {d n B : ℕ} {alg : ProtocolAlg d n B} :
    IsProtocolAlg alg ↔ (∀ k, Measurable (alg.queryTime k)) ∧ (∀ k, Measurable (alg.worker k)) ∧
      (∀ k, Measurable (alg.batchSize k)) ∧ (∀ k, Measurable (alg.queryPoints k)) ∧
      (∀ k hist, 0 ≤ alg.queryTime k hist) ∧
      (∀ k hist, alg.queryTime k (fun i ↦ hist i.castSucc) ≤ alg.queryTime (k + 1) hist) ∧
      (∀ k hist, 1 ≤ alg.batchSize k hist) ∧ (∀ k hist, alg.batchSize k hist ≤ B) ∧
      (∀ k hist (j : Fin B),
        alg.batchSize k hist ≤ (j : ℕ) → alg.queryPoints k hist j = 0) := Iff.rfl

namespace IsProtocolAlg
variable {d n B : ℕ} {alg : ProtocolAlg d n B}
theorem measurable_queryTime (h : IsProtocolAlg alg) (k : ℕ) : Measurable (alg.queryTime k) := h.1 k
theorem measurable_worker (h : IsProtocolAlg alg) (k : ℕ) : Measurable (alg.worker k) := h.2.1 k
theorem measurable_batchSize (h : IsProtocolAlg alg) (k : ℕ) : Measurable (alg.batchSize k) :=
  h.2.2.1 k
theorem measurable_queryPoints (h : IsProtocolAlg alg) (k : ℕ) :
    Measurable (alg.queryPoints k) := h.2.2.2.1 k
theorem queryTime_nonneg (h : IsProtocolAlg alg) (k : ℕ)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) : 0 ≤ alg.queryTime k hist :=
  h.2.2.2.2.1 k hist
theorem queryTime_mono (h : IsProtocolAlg alg) (k : ℕ)
    (hist : Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) :
    alg.queryTime k (fun i ↦ hist i.castSucc) ≤ alg.queryTime (k + 1) hist := h.2.2.2.2.2.1 k hist
theorem one_le_batchSize (h : IsProtocolAlg alg) (k : ℕ)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) : 1 ≤ alg.batchSize k hist :=
  h.2.2.2.2.2.2.1 k hist
theorem batchSize_le (h : IsProtocolAlg alg) (k : ℕ)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) : alg.batchSize k hist ≤ B :=
  h.2.2.2.2.2.2.2.1 k hist
theorem queryPoints_eq_zero_of_ge (h : IsProtocolAlg alg) (k : ℕ)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (j : Fin B)
    (hj : alg.batchSize k hist ≤ (j : ℕ)) : alg.queryPoints k hist j = 0 :=
  h.2.2.2.2.2.2.2.2 k hist j hj

theorem queryTime_mono_of_le (h : IsProtocolAlg alg) {r k : ℕ} (hrk : r ≤ k)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) :
    alg.queryTime r (fun i ↦ hist ⟨i.1, lt_of_lt_of_le i.2 hrk⟩) ≤ alg.queryTime k hist := by
  induction k with
  | zero => obtain rfl : r = 0 := Nat.le_zero.mp hrk; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hrk with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) fun i ↦ hist i.castSucc).trans (h.queryTime_mono k hist)
end IsProtocolAlg

/-- Constant zero-query protocol algorithm witnessing non-vacuity of `IsProtocolAlg`. -/
def constZeroProtocolAlg (d n B : ℕ) [NeZero n] : ProtocolAlg d n B where
  queryTime k _ := (k : ℝ); worker _ _ := 0; batchSize _ _ := 1; queryPoints _ _ := 0

theorem isProtocolAlg_constZeroProtocolAlg {d n B : ℕ} [NeZero n] (hB : 1 ≤ B) :
    IsProtocolAlg (constZeroProtocolAlg d n B) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun _ ↦ measurable_const, fun k _ ↦ Nat.cast_nonneg k,
    fun k _ ↦ by dsimp [constZeroProtocolAlg]; exact_mod_cast Nat.le_succ k,
    fun _ _ ↦ le_rfl, fun _ _ ↦ hB, fun _ _ _ _ ↦ rfl⟩

end AlgorithmClass

/-! ### Protocol Execution (`protocol`) -/

section ProtocolExecution

variable {d n B : ℕ} {Ξ : Type*}

/-- Deterministic worker-state and submission-step replay from prefix reply history `hist`. -/
def replayWorkerStates (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) :
    (k : ℕ) → (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) →
      (Fin n → OracleState d B) × (Fin n → ℕ)
  | 0, _ => (fun _ ↦ oracleStateInit d B, fun _ ↦ 0)
  | k + 1, hist =>
    let histPrev : Fin k → Fin B → EuclideanSpace ℝ (Fin d) := fun r ↦ hist r.castSucc
    let st := replayWorkerStates alg τ k histPrev
    let t := alg.queryTime k histPrev; let i := alg.worker k histPrev
    let b := alg.batchSize k histPrev; let X := alg.queryPoints k histPrev; let s := st.1 i
    if !s.busy then (Function.update st.1 i ⟨t, X, b, true⟩, Function.update st.2 i k)
    else if t < s.startTime + τ i s.batchSize then st
    else (Function.update st.1 i (oracleStateInit d B), Function.update st.2 i 0)

/-- Indicator that step `k` completes an active worker computation given prefix history `hist`. -/
def isCompAtHistory (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (k : ℕ)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) : Bool :=
  let i := alg.worker k hist; let s := (replayWorkerStates alg τ k hist).1 i
  s.busy && decide (s.startTime + τ i s.batchSize ≤ alg.queryTime k hist)

/-- Stochastic gradient reply vector at step `k` given prefix history `hist` and sample `z`. -/
def histReply (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    Fin B → EuclideanSpace ℝ (Fin d) :=
  let i := alg.worker k hist; let s := (replayWorkerStates alg τ k hist).1 i
  if isCompAtHistory alg τ k hist then
    fun j : Fin B ↦ if (j : ℕ) < s.batchSize then sg i (s.queryPoints j) z else 0
  else 0

/-- Number of completed oracle computations occurring strictly before step `k`. -/
def usedAtHistory (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) :
    (k : ℕ) → (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) → ℕ
  | 0, _ => 0
  | k + 1, hist =>
    let histPrev : Fin k → Fin B → EuclideanSpace ℝ (Fin d) := fun r ↦ hist r.castSucc
    usedAtHistory alg τ k histPrev + if isCompAtHistory alg τ k histPrev then 1 else 0

theorem histReply_eq_zero_of_not_isComp (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (z : Ξ)
    (hc : isCompAtHistory alg τ k hist = false) : histReply alg τ sg k hist z = 0 := by
  simp [histReply, hc]

/-- Prefix history `Fin k → Fin B → ℝ^d` produced by the protocol driven by `ξ : ℕ → Fin n → Ξ`. -/
def protocolHistory (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) : (k : ℕ) → Fin k → Fin B → EuclideanSpace ℝ (Fin d)
  | 0 => Fin.elim0
  | k + 1 =>
    let h := protocolHistory alg τ sg ξ k
    Fin.snoc h (histReply alg τ sg k h (ξ k (alg.worker k h)))

/-- Worker oracle states immediately before protocol step `k`. -/
def protocolWorkerStates (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Fin n → OracleState d B :=
  (replayWorkerStates alg τ k (protocolHistory alg τ sg ξ k)).1

/-- Step index at which each worker's currently active batch was submitted before step `k`. -/
def protocolWorkerSubmitStep (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Fin n → ℕ :=
  (replayWorkerStates alg τ k (protocolHistory alg τ sg ξ k)).2

/-- Query timestamp chosen by `alg` at step `k`. -/
def protocolQueryTime (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : ℝ := alg.queryTime k (protocolHistory alg τ sg ξ k)

/-- Worker index queried by `alg` at step `k`. -/
def protocolWorker (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Fin n := alg.worker k (protocolHistory alg τ sg ξ k)

/-- Batch size requested by `alg` at step `k`. -/
def protocolBatchSize (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : ℕ := alg.batchSize k (protocolHistory alg τ sg ξ k)

/-- Padded batch query points requested by `alg` at step `k`. -/
def protocolQueryPoints (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  alg.queryPoints k (protocolHistory alg τ sg ξ k)

/-- Gradient reply batch returned at step `k` (`0` if step `k` is not a completion). -/
def protocolReply (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  protocolHistory alg τ sg ξ (k + 1) (Fin.last k)

/-- Boolean indicator that step `k` completes a worker batch computation. -/
def protocolIsCompletion (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Bool :=
  isCompAtHistory alg τ k (protocolHistory alg τ sg ξ k)

/-- Size of the batch completed at step `k` (`0` if step `k` is not a completion). -/
def protocolCompletedBatchSize (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : ℕ :=
  if protocolIsCompletion alg τ sg ξ k then
    (protocolWorkerStates alg τ sg ξ k (protocolWorker alg τ sg ξ k)).batchSize else 0

/-- Query points of the batch completed at step `k` (`0` if step `k` is not a completion). -/
def protocolCompletedPoints (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  if protocolIsCompletion alg τ sg ξ k then
    (protocolWorkerStates alg τ sg ξ k (protocolWorker alg τ sg ξ k)).queryPoints else 0

/-- Submission step of the batch completed at step `k` (`0` if step `k` is not a completion). -/
def protocolCompletedSubmitStep (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : ℕ :=
  if protocolIsCompletion alg τ sg ξ k then
    protocolWorkerSubmitStep alg τ sg ξ k (protocolWorker alg τ sg ξ k) else 0

/-- Full infinite sequence of protocol reply batches across all steps `k : ℕ`. -/
def fullHistory (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  protocolReply alg τ sg ξ k

/-- Prefix of length `k` extracted from an infinite reply sequence `H`. -/
def histPrefix (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Fin k → Fin B → EuclideanSpace ℝ (Fin d) := fun r ↦ H r

theorem histReply_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    histReply alg τ sg k hist z =
      if isCompAtHistory alg τ k hist then
        fun j : Fin B ↦
          if (j : ℕ) < ((replayWorkerStates alg τ k hist).1 (alg.worker k hist)).batchSize then
            sg (alg.worker k hist)
              (((replayWorkerStates alg τ k hist).1 (alg.worker k hist)).queryPoints j) z
          else 0
      else 0 := rfl

@[simp, grind =] theorem usedAtHistory_zero (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (hist : Fin 0 → Fin B → EuclideanSpace ℝ (Fin d)) : usedAtHistory alg τ 0 hist = 0 := rfl

theorem usedAtHistory_succ (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (k : ℕ)
    (hist : Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) :
    usedAtHistory alg τ (k + 1) hist =
      usedAtHistory alg τ k (fun r ↦ hist r.castSucc) +
        if isCompAtHistory alg τ k (fun r ↦ hist r.castSucc) then 1 else 0 := rfl

@[simp, grind =] theorem protocolHistory_zero (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) : protocolHistory alg τ sg ξ 0 = Fin.elim0 := rfl

theorem protocolHistory_succ (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolHistory alg τ sg ξ (k + 1) =
    Fin.snoc (protocolHistory alg τ sg ξ k) (histReply alg τ sg k (protocolHistory alg τ sg ξ k)
      (ξ k (alg.worker k (protocolHistory alg τ sg ξ k)))) := rfl

theorem protocolWorkerStates_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolWorkerStates alg τ sg ξ k =
      (replayWorkerStates alg τ k (protocolHistory alg τ sg ξ k)).1 := rfl

theorem protocolQueryTime_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolQueryTime alg τ sg ξ k =
      alg.queryTime k (protocolHistory alg τ sg ξ k) := rfl

theorem protocolWorker_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolWorker alg τ sg ξ k =
      alg.worker k (protocolHistory alg τ sg ξ k) := rfl

theorem protocolBatchSize_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolBatchSize alg τ sg ξ k =
      alg.batchSize k (protocolHistory alg τ sg ξ k) := rfl

theorem protocolQueryPoints_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolQueryPoints alg τ sg ξ k =
      alg.queryPoints k (protocolHistory alg τ sg ξ k) := rfl

theorem protocolReply_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolReply alg τ sg ξ k =
      protocolHistory alg τ sg ξ (k + 1) (Fin.last k) := rfl

theorem protocolIsCompletion_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolIsCompletion alg τ sg ξ k =
      isCompAtHistory alg τ k (protocolHistory alg τ sg ξ k) := rfl

theorem protocolCompletedBatchSize_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolCompletedBatchSize alg τ sg ξ k =
      if protocolIsCompletion alg τ sg ξ k then
        (protocolWorkerStates alg τ sg ξ k (protocolWorker alg τ sg ξ k)).batchSize else 0 := rfl

theorem protocolCompletedPoints_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolCompletedPoints alg τ sg ξ k =
      if protocolIsCompletion alg τ sg ξ k then
        (protocolWorkerStates alg τ sg ξ k (protocolWorker alg τ sg ξ k)).queryPoints else 0 := rfl

@[simp, grind =] theorem fullHistory_apply (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : fullHistory alg τ sg ξ k = protocolReply alg τ sg ξ k := rfl

@[simp, grind =] theorem histPrefix_apply (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (r : Fin k) : histPrefix H k r = H r := rfl

theorem protocolReply_eq (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolReply alg τ sg ξ k =
    histReply alg τ sg k (protocolHistory alg τ sg ξ k) (ξ k (protocolWorker alg τ sg ξ k)) := by
  simp [protocolReply, protocolHistory, protocolWorker]

theorem protocolHistory_snoc (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolHistory alg τ sg ξ (k + 1) =
    Fin.snoc (protocolHistory alg τ sg ξ k) (protocolReply alg τ sg ξ k) := by
  rw [protocolReply_eq]; rfl

theorem protocolHistory_castSucc (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) (r : Fin k) :
    protocolHistory alg τ sg ξ (k + 1) r.castSucc = protocolHistory alg τ sg ξ k r := by
  rw [protocolHistory_snoc, Fin.snoc_castSucc]

/-- Exact step equivalence with the variable-batch time-multiple oracle transition. -/
theorem protocolStep_eq_oracleStep (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) :
    let i := protocolWorker alg τ sg ξ k
    (protocolWorkerStates alg τ sg ξ (k + 1) i, protocolReply alg τ sg ξ k) =
      variableBatchOracleStep (τ i) (sg i) (protocolQueryTime alg τ sg ξ k)
        (protocolBatchSize alg τ sg ξ k) (protocolQueryPoints alg τ sg ξ k)
        (protocolWorkerStates alg τ sg ξ k i) (ξ k i) := by
  have hprev : (fun r : Fin k ↦ protocolHistory alg τ sg ξ (k + 1) r.castSucc) =
      protocolHistory alg τ sg ξ k := funext (protocolHistory_castSucc alg τ sg ξ k)
  dsimp only [protocolWorkerStates, protocolWorker, protocolQueryTime, protocolBatchSize,
    protocolQueryPoints]
  rw [protocolReply_eq, replayWorkerStates, hprev, variableBatchOracleStep_def]
  set i := alg.worker k (protocolHistory alg τ sg ξ k)
  set s := (replayWorkerStates alg τ k (protocolHistory alg τ sg ξ k)).1 i
  set t := alg.queryTime k (protocolHistory alg τ sg ξ k)
  by_cases hb : s.busy = true
  · by_cases hlt : t < s.startTime + τ i s.batchSize
    · simp [hb, hlt, histReply, isCompAtHistory, not_le.mpr hlt, s, i, t]
    · simp [hb, hlt, histReply, isCompAtHistory, protocolWorker, le_of_not_gt hlt, s, i, t,
        Function.update_self]
  · have hbf := Bool.eq_false_iff.mpr hb
    simp [hbf, histReply, isCompAtHistory, s, i]

theorem protocolIsCompletion_iff (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolIsCompletion alg τ sg ξ k = true ↔
    let s := protocolWorkerStates alg τ sg ξ k (protocolWorker alg τ sg ξ k)
    s.busy = true ∧ s.startTime + τ (protocolWorker alg τ sg ξ k) s.batchSize ≤
      protocolQueryTime alg τ sg ξ k := by
  simp [protocolIsCompletion, isCompAtHistory, protocolWorkerStates, protocolWorker,
    protocolQueryTime]

@[simp] theorem protocolIsCompletion_zero (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) : protocolIsCompletion alg τ sg ξ 0 = false := by
  simp [protocolIsCompletion, isCompAtHistory, replayWorkerStates]

theorem protocolReply_eq_zero_of_not_completion (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {k : ℕ} (hc : protocolIsCompletion alg τ sg ξ k = false) :
    protocolReply alg τ sg ξ k = 0 := by
  rw [protocolReply_eq]; exact histReply_eq_zero_of_not_isComp alg τ sg k _ _ hc

theorem histPrefix_fullHistory (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) :
    histPrefix (fullHistory alg τ sg ξ) k = protocolHistory alg τ sg ξ k := by
  induction k with
  | zero => ext r; exact Fin.elim0 r
  | succ k ih =>
    ext r j c; rw [protocolHistory_snoc]
    cases r using Fin.lastCases with
    | last => simp [histPrefix, fullHistory]
    | cast r => simp [histPrefix, ← ih]

/-- Set of completed step-slot pairs `(k, j)` finished by wall-clock time `t`. -/
def completedPointsByTime (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) : Set (ℕ × Fin B) :=
  {p | protocolIsCompletion alg τ sg ξ p.1 = true ∧ protocolQueryTime alg τ sg ξ p.1 ≤ t ∧
    (p.2 : ℕ) < protocolCompletedBatchSize alg τ sg ξ p.1}

theorem completedPointsByTime_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) : completedPointsByTime alg τ sg ξ t =
    {p | protocolIsCompletion alg τ sg ξ p.1 = true ∧ protocolQueryTime alg τ sg ξ p.1 ≤ t ∧
      (p.2 : ℕ) < protocolCompletedBatchSize alg τ sg ξ p.1} := rfl

@[simp, grind =] theorem mem_completedPointsByTime_iff (alg : ProtocolAlg d n B)
    (τ : Fin n → ℕ → ℝ) (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) (p : ℕ × Fin B) :
    p ∈ completedPointsByTime alg τ sg ξ t ↔ protocolIsCompletion alg τ sg ξ p.1 = true ∧
      protocolQueryTime alg τ sg ξ p.1 ≤ t ∧
        (p.2 : ℕ) < protocolCompletedBatchSize alg τ sg ξ p.1 := Iff.rfl

theorem completedPointsByTime_mono (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    completedPointsByTime alg τ sg ξ t₁ ⊆ completedPointsByTime alg τ sg ξ t₂ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1.trans ht, hp.2.2⟩

/-- Infimal squared gradient norm over all query points completed by wall-clock time `t`. -/
def infGradNormSqByTime (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (_ : protocolIsCompletion alg τ sg ξ k = true)
    (_ : protocolQueryTime alg τ sg ξ k ≤ t) (j : Fin B)
    (_ : (j : ℕ) < protocolCompletedBatchSize alg τ sg ξ k),
    ENNReal.ofReal (‖gradF (protocolCompletedPoints alg τ sg ξ k j)‖ ^ 2)

theorem infGradNormSqByTime_def (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) : infGradNormSqByTime alg τ gradF sg ξ t =
    ⨅ (k : ℕ) (_ : protocolIsCompletion alg τ sg ξ k = true)
      (_ : protocolQueryTime alg τ sg ξ k ≤ t) (j : Fin B)
      (_ : (j : ℕ) < protocolCompletedBatchSize alg τ sg ξ k),
      ENNReal.ofReal (‖gradF (protocolCompletedPoints alg τ sg ξ k j)‖ ^ 2) := rfl

theorem infGradNormSqByTime_le_of_mem (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) {k : ℕ} {j : Fin B}
    (hkj : (k, j) ∈ completedPointsByTime alg τ sg ξ t) :
    infGradNormSqByTime alg τ gradF sg ξ t ≤
      ENNReal.ofReal (‖gradF (protocolCompletedPoints alg τ sg ξ k j)‖ ^ 2) :=
  iInf₂_le_of_le k hkj.1 (iInf_le_of_le hkj.2.1 (iInf₂_le j hkj.2.2))

theorem le_infGradNormSqByTime_iff (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) {c : ℝ≥0∞} :
    c ≤ infGradNormSqByTime alg τ gradF sg ξ t ↔
      ∀ k j, (k, j) ∈ completedPointsByTime alg τ sg ξ t →
        c ≤ ENNReal.ofReal (‖gradF (protocolCompletedPoints alg τ sg ξ k j)‖ ^ 2) := by
  rw [infGradNormSqByTime_def]; simp only [le_iInf_iff]
  exact ⟨fun h k j hp ↦ h k hp.1 hp.2.1 j hp.2.2, fun h k h1 h2 j h3 ↦ h k j ⟨h1, h2, h3⟩⟩

theorem infGradNormSqByTime_eq_top_of_empty (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) (hemp : completedPointsByTime alg τ sg ξ t = ∅) :
    infGradNormSqByTime alg τ gradF sg ξ t = ⊤ :=
  top_le_iff.mp ((le_infGradNormSqByTime_iff alg τ gradF sg ξ t).mpr fun _ _ hp ↦ by
    rw [hemp] at hp; exact False.elim hp)

theorem infGradNormSqByTime_antitone (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    infGradNormSqByTime alg τ gradF sg ξ t₂ ≤ infGradNormSqByTime alg τ gradF sg ξ t₁ :=
  (le_infGradNormSqByTime_iff alg τ gradF sg ξ t₁).mpr fun _ _ hp ↦
    infGradNormSqByTime_le_of_mem alg τ gradF sg ξ t₂
      (completedPointsByTime_mono alg τ sg ξ ht hp)

/-- Infimal squared gradient norm by time `t` expressed directly as a function of reply history. -/
def histInfGradNormSqByTime (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (_ : isCompAtHistory alg τ k (histPrefix H k) = true)
    (_ : alg.queryTime k (histPrefix H k) ≤ t) (j : Fin B)
    (_ : (j : ℕ) <
      ((replayWorkerStates alg τ k (histPrefix H k)).1 (alg.worker k (histPrefix H k))).batchSize),
    ENNReal.ofReal (‖gradF (((replayWorkerStates alg τ k (histPrefix H k)).1
      (alg.worker k (histPrefix H k))).queryPoints j)‖ ^ 2)

theorem infGradNormSqByTime_eq_hist (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) : infGradNormSqByTime alg τ gradF sg ξ t =
      histInfGradNormSqByTime alg τ gradF (fullHistory alg τ sg ξ) t := by
  rw [infGradNormSqByTime_def, histInfGradNormSqByTime]; refine iInf_congr fun k ↦ ?_
  rw [histPrefix_fullHistory]
  refine iInf_congr fun hc ↦ iInf_congr fun _ ↦ iInf_congr fun j ↦ ?_
  simp [protocolCompletedBatchSize, protocolCompletedPoints, protocolWorkerStates, protocolWorker,
    hc]

/-! ### Measurability -/

section Measurability

private lemma measurable_apply_fin {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} {f : Fin m → Ω → α} (hf : ∀ i, Measurable (f i)) {ι : Ω → Fin m}
    (hι : Measurable ι) : Measurable (fun ω ↦ f (ι ω) ω) := by
  intro s hs
  have hset : (fun ω ↦ f (ι ω) ω) ⁻¹' s = ⋃ i : Fin m, {ω | ι ω = i} ∩ f i ⁻¹' s := by ext ω; simp
  rw [hset]; exact MeasurableSet.iUnion fun i ↦ (hι (measurableSet_singleton i)).inter (hf i hs)

private lemma measurable_eval_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : Ω → ℕ → α} (hf : ∀ m, Measurable (fun ω ↦ f ω m)) {m : Ω → ℕ} (hm : Measurable m) :
    Measurable (fun ω ↦ f ω (m ω)) := by
  intro s hs
  have hset : (fun ω ↦ f ω (m ω)) ⁻¹' s = ⋃ u : ℕ, {ω | m ω = u} ∩ (fun ω ↦ f ω u) ⁻¹' s := by
    ext ω; simp
  rw [hset]; exact MeasurableSet.iUnion fun u ↦ (hm (measurableSet_singleton u)).inter (hf u hs)

private lemma measurable_fin_nat {m : ℕ} {α : Type*} [MeasurableSpace α] (f : Fin m → ℕ → α) :
    Measurable (fun p : Fin m × ℕ ↦ f p.1 p.2) := by
  classical
  intro s _
  have hset : (fun p : Fin m × ℕ ↦ f p.1 p.2) ⁻¹' s =
      ⋃ i : Fin m, ⋃ k : ℕ, if f i k ∈ s then {(i, k)} else ∅ := by ext ⟨i, k⟩; simp
  rw [hset]; exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun k ↦ by
    split_ifs <;> simp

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

private lemma measurable_bool_and {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω ↦ f ω && g ω) := by
  have heq : (fun ω ↦ f ω && g ω) = fun ω ↦ decide (f ω = true ∧ g ω = true) := by
    ext ω; cases f ω <;> cases g ω <;> rfl
  rw [heq]; exact measurable_decide ((hf (measurableSet_singleton true)).inter
    (hg (measurableSet_singleton true)))

private lemma measurable_branch_update {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {p₁ p₂ peq : Ω → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred peq]
    (hp₁ : MeasurableSet {ω | p₁ ω}) (hp₂ : MeasurableSet {ω | p₂ ω})
    (hpeq : MeasurableSet {ω | peq ω}) {a b old : Ω → α}
    (ha : Measurable a) (hb : Measurable b) (hold : Measurable old) :
    Measurable (fun ω ↦ if p₁ ω then (if peq ω then a ω else old ω)
      else if p₂ ω then old ω else (if peq ω then b ω else old ω)) :=
  Measurable.ite hp₁ (Measurable.ite hpeq ha hold)
    (Measurable.ite hp₂ hold (Measurable.ite hpeq hb hold))

private lemma iInf_prop_eq_ite {α : Type*} [CompleteLattice α] (P : Prop) [Decidable P] (x : α) :
    (⨅ (_ : P), x) = if P then x else ⊤ := by by_cases h : P <;> simp [h]

private lemma measurable_snoc_of_measurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k : ℕ} {f : Ω → Fin k → α} (hf : Measurable f) {g : Ω → α} (hg : Measurable g) :
    Measurable (fun ω ↦ Fin.snoc (α := fun _ ↦ α) (f ω) (g ω)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  cases r using Fin.lastCases with
  | last => simpa using hg
  | cast r => simpa [Function.comp_def] using (measurable_pi_apply r).comp hf

private lemma measurable_replay_all {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (k : ℕ) : ∀ j : Fin n,
      Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 j).startTime) ∧
      Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 j).queryPoints) ∧
      Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 j).batchSize) ∧
      Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 j).busy) ∧
      Measurable (fun h ↦ (replayWorkerStates alg τ k h).2 j) := by
  induction k with
  | zero => intro j; exact ⟨measurable_const, measurable_const, measurable_const,
      measurable_const, measurable_const⟩
  | succ k ih =>
    intro j
    let hprev : (Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) →
        (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) := fun h r ↦ h r.castSucc
    have hhprev : Measurable hprev := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.castSucc
    have ht := (halg.measurable_queryTime k).comp hhprev
    have hi := (halg.measurable_worker k).comp hhprev
    have hb := (halg.measurable_batchSize k).comp hhprev
    have hX := (halg.measurable_queryPoints k).comp hhprev
    have hs_t := measurable_apply_fin (fun m ↦ (ih m).1.comp hhprev) hi
    have hs_b := measurable_apply_fin (fun m ↦ (ih m).2.2.1.comp hhprev) hi
    have hs_q := measurable_apply_fin (fun m ↦ (ih m).2.2.2.1.comp hhprev) hi
    have hp₁ : MeasurableSet {h | (!((replayWorkerStates alg τ k (hprev h)).1
        (alg.worker k (hprev h))).busy) = true} := by
      have : {h | (!((replayWorkerStates alg τ k (hprev h)).1
          (alg.worker k (hprev h))).busy) = true} = (fun h ↦ ((replayWorkerStates alg τ k
          (hprev h)).1 (alg.worker k (hprev h))).busy) ⁻¹' {false} := by ext h; simp
      rw [this]; exact hs_q (measurableSet_singleton false)
    have hp₂ : MeasurableSet {h | alg.queryTime k (hprev h) < ((replayWorkerStates alg τ k
        (hprev h)).1 (alg.worker k (hprev h))).startTime + τ (alg.worker k (hprev h))
        ((replayWorkerStates alg τ k (hprev h)).1 (alg.worker k (hprev h))).batchSize} :=
      measurableSet_lt ht (hs_t.add ((measurable_fin_nat τ).comp (hi.prodMk hs_b)))
    have hpeq : MeasurableSet {h | j = alg.worker k (hprev h)} := by
      have : {h | j = alg.worker k (hprev h)} = (fun h ↦ alg.worker k (hprev h)) ⁻¹' {j} := by
        ext h; simp [eq_comm]
      rw [this]; exact hi (measurableSet_singleton j)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simpa only [replayWorkerStates, apply_ite Prod.fst, apply_ite Prod.snd,
        apply_ite (fun f : Fin n → _ ↦ f j), Function.update_apply,
        apply_ite OracleState.startTime, apply_ite OracleState.queryPoints,
        apply_ite OracleState.batchSize, apply_ite OracleState.busy,
        oracleStateInit_startTime, oracleStateInit_queryPoints, oracleStateInit_batchSize,
        oracleStateInit_busy] using
        measurable_branch_update hp₁ hp₂ hpeq
          (by first | exact ht | exact hX | exact hb | exact measurable_const) measurable_const
          (by first | exact (ih j).1.comp hhprev | exact (ih j).2.1.comp hhprev |
            exact (ih j).2.2.1.comp hhprev | exact (ih j).2.2.2.1.comp hhprev |
            exact (ih j).2.2.2.2.comp hhprev)

theorem measurable_replayWorkerStates_queryPoints {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ) (k : ℕ) (i : Fin n) :
    Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 i).queryPoints) :=
  (measurable_replay_all halg τ k i).2.1

theorem measurable_replayWorkerStates_batchSize {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ) (k : ℕ) (i : Fin n) :
    Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 i).batchSize) :=
  (measurable_replay_all halg τ k i).2.2.1

theorem measurable_isCompAtHistory {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (k : ℕ) : Measurable (isCompAtHistory alg τ k) := by
  have hrep := measurable_replay_all halg τ k; have hi := halg.measurable_worker k
  exact measurable_bool_and (measurable_apply_fin (fun m ↦ (hrep m).2.2.2.1) hi) (measurable_decide
    (measurableSet_le ((measurable_apply_fin (fun m ↦ (hrep m).1) hi).add
      ((measurable_fin_nat τ).comp (hi.prodMk
        (measurable_apply_fin (fun m ↦ (hrep m).2.2.1) hi)))) (halg.measurable_queryTime k)))

theorem measurable_histReply [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (k : ℕ) :
    Measurable (fun p : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × Ξ ↦
      histReply alg τ sg k p.1 p.2) := by
  have hrep := measurable_replay_all halg τ k
  have hfst : Measurable (Prod.fst : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × Ξ → _) :=
    measurable_fst
  have hi := (halg.measurable_worker k).comp hfst
  have hc := (measurable_isCompAtHistory halg τ k).comp hfst
  have hsb := (measurable_apply_fin (fun m ↦ (hrep m).2.2.1) (halg.measurable_worker k)).comp hfst
  have hsX := (measurable_apply_fin (fun m ↦ (hrep m).2.1) (halg.measurable_worker k)).comp hfst
  exact Measurable.ite (hc (measurableSet_singleton true)) (measurable_pi_iff.mpr fun j ↦
    Measurable.ite (measurableSet_lt (measurable_const (a := (j : ℕ))) hsb)
      (measurable_apply_fin (fun m ↦ (hsg m).measurable.comp
        (((measurable_pi_apply j).comp hsX).prodMk measurable_snd)) hi)
      measurable_const) measurable_const

theorem measurable_usedAtHistory {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (k : ℕ) : Measurable (usedAtHistory alg τ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hprev : Measurable (fun (h : Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) (r : Fin k) ↦
        h r.castSucc) := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.castSucc
    exact (ih.comp hprev).add (Measurable.ite
      (((measurable_isCompAtHistory halg τ k).comp hprev) (measurableSet_singleton true))
      measurable_const measurable_const)

theorem measurable_protocolHistory [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (k : ℕ) :
    Measurable (fun ξ : ℕ → Fin n → Ξ ↦ protocolHistory alg τ sg ξ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hξw : Measurable (fun ξ : ℕ → Fin n → Ξ ↦
        ξ k (alg.worker k (protocolHistory alg τ sg ξ k))) :=
      measurable_apply_fin (f := fun m (ξ : ℕ → Fin n → Ξ) ↦ ξ k m)
        (fun m ↦ (measurable_pi_apply m).comp (measurable_pi_apply k))
        ((halg.measurable_worker k).comp ih)
    exact measurable_snoc_of_measurable ih
      ((measurable_histReply halg τ hsg k).comp (ih.prodMk hξw))

theorem measurable_fullHistory [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) :
    Measurable (fun ξ : ℕ → Fin n → Ξ ↦ fullHistory alg τ sg ξ) :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_pi_apply (Fin.last k)).comp (measurable_protocolHistory halg τ hsg (k + 1))

private lemma measurable_iInf_prop {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop}
    (hP : MeasurableSet {ω | P ω}) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun ω ↦ ⨅ (_ : P ω), f ω) := by
  classical
  have heq : (fun ω ↦ ⨅ (_ : P ω), f ω) = fun ω ↦ if P ω then f ω else ⊤ := by
    ext ω; by_cases h : P ω <;> simp [h]
  rw [heq]; exact Measurable.ite hP hf measurable_const

theorem measurable_histInfGradNormSqByTime {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : Measurable gradF) (t : ℝ) :
    Measurable (fun H ↦ histInfGradNormSqByTime alg τ gradF H t) := by
  unfold histInfGradNormSqByTime; refine Measurable.iInf fun k ↦ ?_
  have hpre : Measurable (fun (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) ↦ histPrefix H k) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hcomp : MeasurableSet {H : ℕ → Fin B → EuclideanSpace ℝ (Fin d) |
      isCompAtHistory alg τ k (histPrefix H k) = true} :=
    ((measurable_isCompAtHistory halg τ k).comp hpre) (measurableSet_singleton true)
  have ht : MeasurableSet {H : ℕ → Fin B → EuclideanSpace ℝ (Fin d) |
      alg.queryTime k (histPrefix H k) ≤ t} :=
    measurableSet_le ((halg.measurable_queryTime k).comp hpre) (measurable_const (a := t))
  have hrep := measurable_replay_all halg τ k
  have hsb := (measurable_apply_fin (fun m ↦ (hrep m).2.2.1) (halg.measurable_worker k)).comp hpre
  have hsX := (measurable_apply_fin (fun m ↦ (hrep m).2.1) (halg.measurable_worker k)).comp hpre
  refine measurable_iInf_prop hcomp (measurable_iInf_prop ht (Measurable.iInf fun j ↦ ?_))
  exact measurable_iInf_prop (measurableSet_lt (measurable_const (a := (j : ℕ))) hsb)
    (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.measurable.comp
      (hg.comp ((measurable_pi_apply j).comp hsX))).pow_const 2))

theorem measurable_infGradNormSqByTime [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Measurable gradF)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (t : ℝ) :
    Measurable (fun ξ : ℕ → Fin n → Ξ ↦ infGradNormSqByTime alg τ gradF sg ξ t) := by
  simp_rw [infGradNormSqByTime_eq_hist]
  exact (measurable_histInfGradNormSqByTime halg τ hg t).comp (measurable_fullHistory halg τ hsg)

end Measurability
end ProtocolExecution

/-! ### Zero-Respecting Predicates (`def:zr`) -/

section ZeroRespecting

/-- Causal received-reply zero-respecting condition on a protocol algorithm. -/
def IsZeroRespecting {d n B : ℕ} (alg : ProtocolAlg d n B) : Prop :=
  ∀ k (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (j : Fin B) (c : Fin d),
    alg.queryPoints k hist j c ≠ 0 → ∃ s : Fin k, ∃ j' : Fin B, hist s j' c ≠ 0

theorem isZeroRespecting_def {d n B : ℕ} (alg : ProtocolAlg d n B) : IsZeroRespecting alg =
    (∀ k (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (j : Fin B) (c : Fin d),
      alg.queryPoints k hist j c ≠ 0 → ∃ s : Fin k, ∃ j' : Fin B, hist s j' c ≠ 0) := rfl

@[simp, grind =] theorem isZeroRespecting_iff {d n B : ℕ} {alg : ProtocolAlg d n B} :
    IsZeroRespecting alg ↔ ∀ k (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (j : Fin B)
      (c : Fin d), alg.queryPoints k hist j c ≠ 0 → ∃ s : Fin k, ∃ j' : Fin B, hist s j' c ≠ 0 :=
  Iff.rfl

theorem queryPoints_zero_of_isZeroRespecting {d n B : ℕ} {alg : ProtocolAlg d n B}
    (hzr : IsZeroRespecting alg) (hist : Fin 0 → Fin B → EuclideanSpace ℝ (Fin d)) (j : Fin B) :
    alg.queryPoints 0 hist j = 0 := by
  ext c; by_contra hc; obtain ⟨s, _⟩ := hzr 0 hist j c hc; exact Fin.elim0 s

theorem coordProg_queryPoints_le_of_isZeroRespecting {d n B : ℕ} {alg : ProtocolAlg d n B}
    (hzr : IsZeroRespecting alg) (k : ℕ) (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d))
    (j : Fin B) : Optimization.zeroChainProg 0 (alg.queryPoints k hist j) ≤
      Finset.sup Finset.univ (fun p : Fin k × Fin B ↦ Optimization.zeroChainProg 0 (hist p.1 p.2))
        := by
  by_cases hpos : 0 < Optimization.zeroChainProg 0 (alg.queryPoints k hist j)
  · obtain ⟨c, hc_eq, hc_gt⟩ := Optimization.exists_abs_gt_of_zeroChainProg_pos hpos
    obtain ⟨s, j', hsj⟩ := hzr k hist j c (abs_pos.mp hc_gt)
    have hlt : (c : ℕ) < Optimization.zeroChainProg 0 (hist s j') :=
      Optimization.lt_zeroChainProg_of_lt_abs (α := 0) (abs_pos.mpr hsj)
    let g : Fin k × Fin B → ℕ := fun p ↦ Optimization.zeroChainProg 0 (hist p.1 p.2)
    have hsup : g (s, j') ≤ Finset.univ.sup g := Finset.le_sup (Finset.mem_univ (s, j'))
    change Optimization.zeroChainProg 0 (alg.queryPoints k hist j) ≤ Finset.univ.sup g
    change (c : ℕ) < g (s, j') at hlt
    omega
  · rw [Nat.eq_zero_of_not_pos hpos]; exact Nat.zero_le _

theorem isZeroRespecting_constZeroProtocolAlg (d n B : ℕ) [NeZero n] :
    IsZeroRespecting (constZeroProtocolAlg d n B) := fun _ _ _ _ h ↦ False.elim (h rfl)

/-- Eventual completed batch gradient for submission step `r` (`0` if never completed). -/
def protocolSubmittedBatchGrad {d n B : ℕ} {Ξ : Type*} (alg : ProtocolAlg d n B)
    (τ : Fin n → ℕ → ℝ) (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (r : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℕ, protocolIsCompletion alg τ sg ξ k = true ∧
      protocolCompletedSubmitStep alg τ sg ξ k = r then
    protocolReply alg τ sg ξ (Nat.find h)
  else 0

/-- Literal source zero-respecting condition referencing eventual completed batch gradients. -/
def IsLiteralZeroRespecting {d n B : ℕ} {Ξ : Type*} (alg : ProtocolAlg d n B)
    (τ : Fin n → ℕ → ℝ) (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) : Prop :=
  ∀ r (j : Fin B) (c : Fin d), protocolQueryPoints alg τ sg ξ r j c ≠ 0 →
    ∃ s < r, ∃ j' : Fin B, protocolSubmittedBatchGrad alg τ sg ξ s j' c ≠ 0

theorem isLiteralZeroRespecting_def {d n B : ℕ} {Ξ : Type*} (alg : ProtocolAlg d n B)
    (τ : Fin n → ℕ → ℝ) (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) : IsLiteralZeroRespecting alg τ sg ξ =
      (∀ r (j : Fin B) (c : Fin d), protocolQueryPoints alg τ sg ξ r j c ≠ 0 →
        ∃ s < r, ∃ j' : Fin B, protocolSubmittedBatchGrad alg τ sg ξ s j' c ≠ 0) := rfl

end ZeroRespecting

/-! ### Completion-Count Bounds -/

section CompletionBounds

variable {d n B : ℕ} {Ξ : Type*}

private lemma replay_busy_props {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (i : Fin n) (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ((replayWorkerStates alg τ k (histPrefix H k)).1 i).busy = true →
      1 ≤ ((replayWorkerStates alg τ k (histPrefix H k)).1 i).batchSize ∧
      ((replayWorkerStates alg τ k (histPrefix H k)).1 i).batchSize ≤ B ∧
      (replayWorkerStates alg τ k (histPrefix H k)).2 i < k ∧
      alg.worker ((replayWorkerStates alg τ k (histPrefix H k)).2 i)
        (histPrefix H ((replayWorkerStates alg τ k (histPrefix H k)).2 i)) = i ∧
      isCompAtHistory alg τ ((replayWorkerStates alg τ k (histPrefix H k)).2 i)
        (histPrefix H ((replayWorkerStates alg τ k (histPrefix H k)).2 i)) = false ∧
      ((replayWorkerStates alg τ k (histPrefix H k)).1 i).startTime =
        alg.queryTime ((replayWorkerStates alg τ k (histPrefix H k)).2 i)
          (histPrefix H ((replayWorkerStates alg τ k (histPrefix H k)).2 i)) ∧
      (∀ j : Fin B, ((replayWorkerStates alg τ k (histPrefix H k)).1 i).batchSize ≤ (j : ℕ) →
        ((replayWorkerStates alg τ k (histPrefix H k)).1 i).queryPoints j = 0) ∧
      ∀ r, (replayWorkerStates alg τ k (histPrefix H k)).2 i < r → r < k →
        !(isCompAtHistory alg τ r (histPrefix H r) &&
          decide (alg.worker r (histPrefix H r) = i)) := by
  induction k with
  | zero => intro h; simp [replayWorkerStates] at h
  | succ k ih =>
    set st := replayWorkerStates alg τ k (histPrefix H k)
    set t := alg.queryTime k (histPrefix H k); set w := alg.worker k (histPrefix H k)
    set b := alg.batchSize k (histPrefix H k); set X := alg.queryPoints k (histPrefix H k)
    set s := st.1 w
    have hstep : replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1)) =
        if !s.busy then (Function.update st.1 w ⟨t, X, b, true⟩, Function.update st.2 w k)
        else if t < s.startTime + τ w s.batchSize then st
        else (Function.update st.1 w (oracleStateInit d B), Function.update st.2 w 0) := rfl
    by_cases hwi : w = i
    · by_cases hsb : s.busy = false
      · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i =
            ⟨t, X, b, true⟩ := by rw [hstep]; simp [hsb, hwi]
        have h2 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).2 i = k := by
          rw [hstep]; simp [hsb, hwi]
        rw [h1, h2]; intro _
        refine ⟨halg.one_le_batchSize k _, halg.batchSize_le k _, Nat.lt_succ_self k, hwi, ?_,
          rfl, fun j hj ↦ halg.queryPoints_eq_zero_of_ge k _ j hj, fun r hr1 hr2 ↦ by omega⟩
        change (s.busy && decide (s.startTime + τ w s.batchSize ≤ t)) = false; simp [hsb]
      · have hst := Bool.eq_true_of_not_eq_false hsb
        by_cases hlt : t < s.startTime + τ w s.batchSize
        · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i = st.1 i := by
            rw [hstep]; simp [hst, hlt]
          have h2 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).2 i = st.2 i := by
            rw [hstep]; simp [hst, hlt]
          rw [h1, h2]; intro h; rcases ih h with ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
          refine ⟨p1, p2, p3.trans (Nat.lt_succ_self k), p4, p5, p6, p7, fun r hr1 hr2 ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hrk | rfl
          · exact p8 r hr1 hrk
          · change (!(s.busy && decide (s.startTime + τ w s.batchSize ≤ t) &&
              decide (w = i))) = true
            simp [hst, not_le.mpr hlt]
        · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i =
              oracleStateInit d B := by rw [hstep]; simp [hst, hlt, ← hwi]
          rw [h1]; intro h; cases h
    · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i = st.1 i := by
        rw [hstep]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hwi)]
      have h2 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).2 i = st.2 i := by
        rw [hstep]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hwi)]
      rw [h1, h2]; intro h; rcases ih h with ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
      refine ⟨p1, p2, p3.trans (Nat.lt_succ_self k), p4, p5, p6, p7, fun r hr1 hr2 ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hrk | rfl
      · exact p8 r hr1 hrk
      · change (!(isCompAtHistory alg τ r (histPrefix H r) && decide (w = i))) = true
        simp [hwi]

private lemma step_lt_submitStep_of_worker_comp {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (i : Fin n) (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℕ}
    (h12 : r₁ < r₂) (hc₁ : isCompAtHistory alg τ r₁ (histPrefix H r₁) = true)
    (hw₁ : alg.worker r₁ (histPrefix H r₁) = i)
    (hc₂ : isCompAtHistory alg τ r₂ (histPrefix H r₂) = true)
    (hw₂ : alg.worker r₂ (histPrefix H r₂) = i) :
    r₁ < (replayWorkerStates alg τ r₂ (histPrefix H r₂)).2 i := by
  have hst₂ : ((replayWorkerStates alg τ r₂ (histPrefix H r₂)).1 i).busy = true := by
    dsimp [isCompAtHistory] at hc₂; rw [hw₂] at hc₂; exact (Bool.and_eq_true _ _ ▸ hc₂).1
  rcases replay_busy_props halg τ i H r₂ hst₂ with ⟨_, _, _, _, hc_sub, _, _, hno⟩
  by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
  · have hbad := hno r₁ hlt h12; simp [hc₁, hw₁] at hbad
  · rw [heq, hc₁] at hc_sub; cases hc_sub

private lemma protocol_busy_props_at {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {k : ℕ} (hc : protocolIsCompletion alg τ sg ξ k = true) :
    let i := protocolWorker alg τ sg ξ k; let s := protocolWorkerStates alg τ sg ξ k i
    let sub := protocolCompletedSubmitStep alg τ sg ξ k
    1 ≤ s.batchSize ∧ s.batchSize ≤ B ∧ sub < k ∧ protocolWorker alg τ sg ξ sub = i ∧
      s.startTime = protocolQueryTime alg τ sg ξ sub ∧
      (∀ j : Fin B, s.batchSize ≤ (j : ℕ) → s.queryPoints j = 0) := by
  have hb := ((protocolIsCompletion_iff alg τ sg ξ k).mp hc).1
  have hbp := replay_busy_props halg τ (protocolWorker alg τ sg ξ k) (fullHistory alg τ sg ξ) k
    (by simpa [histPrefix_fullHistory, protocolWorkerStates] using hb)
  have hsub : (replayWorkerStates alg τ k (histPrefix (fullHistory alg τ sg ξ) k)).2
      (protocolWorker alg τ sg ξ k) = protocolCompletedSubmitStep alg τ sg ξ k := by
    simp [protocolCompletedSubmitStep, protocolWorkerSubmitStep, histPrefix_fullHistory, hc]
  rw [hsub] at hbp
  simp only [histPrefix_fullHistory] at hbp
  exact ⟨hbp.1, hbp.2.1, hbp.2.2.1, hbp.2.2.2.1, hbp.2.2.2.2.2.1, hbp.2.2.2.2.2.2.1⟩

private lemma worker_completions_time_gap {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (i : Fin n) {t₀ t₁ : ℝ} {F : Finset ℕ}
    (hF : ∀ r ∈ F, protocolIsCompletion alg τ sg ξ r = true ∧ protocolWorker alg τ sg ξ r = i ∧
      t₀ ≤ protocolQueryTime alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ r) ∧
      protocolQueryTime alg τ sg ξ r ≤ t₁) : F.Nonempty → t₀ + (F.card : ℝ) * τ i 1 ≤ t₁ := by
  suffices hgen : ∀ m (t₁' : ℝ) (G : Finset ℕ), G.card = m →
      (∀ r ∈ G, protocolIsCompletion alg τ sg ξ r = true ∧ protocolWorker alg τ sg ξ r = i ∧
        t₀ ≤ protocolQueryTime alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ r) ∧
        protocolQueryTime alg τ sg ξ r ≤ t₁') →
      G.Nonempty → t₀ + (G.card : ℝ) * τ i 1 ≤ t₁' from hgen F.card t₁ F rfl hF
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t₁' G hGm hG hGne
    let r := G.max' hGne; have hr := hG r (G.max'_mem hGne); let H := fullHistory alg τ sg ξ
    have hbp := protocol_busy_props_at halg τ sg ξ hr.1
    have hgap : τ i 1 ≤ protocolQueryTime alg τ sg ξ r -
        protocolQueryTime alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ r) := by
      have hle := ((protocolIsCompletion_iff alg τ sg ξ r).mp hr.1).2
      have hb1 : 1 ≤ (protocolWorkerStates alg τ sg ξ r i).batchSize := by
        simpa [hr.2.1] using hbp.1
      rw [hbp.2.2.2.2.1, hr.2.1] at hle; linarith [hτ.le_of_one_le i hb1]
    let G' := G.erase r
    have hGcard : G'.card + 1 = G.card := Finset.card_erase_add_one (G.max'_mem hGne)
    by_cases hG'ne : G'.Nonempty
    · have hG't : ∀ r' ∈ G', protocolIsCompletion alg τ sg ξ r' = true ∧
          protocolWorker alg τ sg ξ r' = i ∧
          t₀ ≤ protocolQueryTime alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ r') ∧
          protocolQueryTime alg τ sg ξ r' ≤
            protocolQueryTime alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ r) := by
        intro r' hr'; have hr'G := hG r' (Finset.mem_of_mem_erase hr')
        have hlt_sub : r' < protocolCompletedSubmitStep alg τ sg ξ r := by
          have := step_lt_submitStep_of_worker_comp halg τ i H
            (lt_of_le_of_ne (G.le_max' r' (Finset.mem_of_mem_erase hr'))
              (Finset.ne_of_mem_erase hr'))
            (by simpa [H, protocolIsCompletion, histPrefix_fullHistory] using hr'G.1)
            (by simpa [H, protocolWorker, histPrefix_fullHistory] using hr'G.2.1)
            (by simpa [H, protocolIsCompletion, histPrefix_fullHistory] using hr.1)
            (by simpa [H, protocolWorker, histPrefix_fullHistory] using hr.2.1)
          simpa [protocolCompletedSubmitStep, protocolWorkerSubmitStep, hr.1, hr.2.1, H,
            histPrefix_fullHistory] using this
        refine ⟨hr'G.1, hr'G.2.1, hr'G.2.2.1, ?_⟩
        have hm := halg.queryTime_mono_of_le hlt_sub.le
          (protocolHistory alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ r))
        have heq : (fun a : Fin r' ↦ protocolHistory alg τ sg ξ
            (protocolCompletedSubmitStep alg τ sg ξ r) ⟨a.1, lt_of_lt_of_le a.2 hlt_sub.le⟩) =
            protocolHistory alg τ sg ξ r' := by
          ext a j c; simp [← histPrefix_fullHistory, histPrefix]
        simpa [protocolQueryTime, heq] using hm
      have hih := ih G'.card (by omega) _ G' rfl hG't hG'ne
      have hcard_cast : (G.card : ℝ) = (G'.card : ℝ) + 1 := by exact_mod_cast hGcard.symm
      rw [hcard_cast]; linarith [hr.2.2.2]
    · have he : G'.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hG'ne)
      rw [← hGcard, he, zero_add, Nat.cast_one, one_mul]; linarith [hr.2.2.1, hr.2.2.2]

private lemma finite_and_ncard_le_of_range_filter_card_le {P : ℕ → Prop} [DecidablePred P]
    {M : ℕ} (hbound : ∀ K : ℕ, ((Finset.range K).filter P).card ≤ M) :
    {k : ℕ | P k}.Finite ∧ {k : ℕ | P k}.ncard ≤ M := by
  have hfin : {k : ℕ | P k}.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
    have hF' : F ⊆ (Finset.range (F.sup id + 1)).filter P := fun k hk ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)), hFsub hk⟩
    have := (Finset.card_le_card hF').trans (hbound (F.sup id + 1)); omega
  refine ⟨hfin, ?_⟩; let K := hfin.toFinset.sup id + 1
  have hsub : hfin.toFinset ⊆ (Finset.range K).filter P := fun k hk ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)),
        hfin.mem_toFinset.mp hk⟩
  rw [show {k | P k} = (hfin.toFinset : Set ℕ) by ext k; simp, Set.ncard_coe_finset]
  exact (Finset.card_le_card hsub).trans (hbound K)

theorem protocolCompletedSubmitStep_lt {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (_ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {k : ℕ} (hc : protocolIsCompletion alg τ sg ξ k = true) :
    protocolCompletedSubmitStep alg τ sg ξ k < k := (protocol_busy_props_at halg τ sg ξ hc).2.2.1

theorem one_le_protocolCompletedBatchSize {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (_ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {k : ℕ} (hc : protocolIsCompletion alg τ sg ξ k = true) :
    1 ≤ protocolCompletedBatchSize alg τ sg ξ k := by
  simpa [protocolCompletedBatchSize, hc] using (protocol_busy_props_at halg τ sg ξ hc).1

theorem protocolCompletedBatchSize_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (_ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) : protocolCompletedBatchSize alg τ sg ξ k ≤ B := by
  by_cases hc : protocolIsCompletion alg τ sg ξ k = true
  · simpa [protocolCompletedBatchSize, hc] using (protocol_busy_props_at halg τ sg ξ hc).2.1
  · simp [protocolCompletedBatchSize, hc]

theorem protocolCompletedPoints_eq_zero_of_ge {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (_ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) (j : Fin B)
    (hj : protocolCompletedBatchSize alg τ sg ξ k ≤ (j : ℕ)) :
    protocolCompletedPoints alg τ sg ξ k j = 0 := by
  by_cases hc : protocolIsCompletion alg τ sg ξ k = true
  · simp only [protocolCompletedBatchSize, hc, ↓reduceIte] at hj
    simpa [protocolCompletedPoints, hc] using (protocol_busy_props_at halg τ sg ξ hc).2.2.2.2.2 j hj
  · simp [protocolCompletedPoints, hc]

theorem injOn_protocolCompletedSubmitStep {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (_ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) : Set.InjOn (protocolCompletedSubmitStep alg τ sg ξ)
      {k : ℕ | protocolIsCompletion alg τ sg ξ k = true} := by
  suffices hlt : ∀ k₁ k₂, protocolIsCompletion alg τ sg ξ k₁ = true →
      protocolIsCompletion alg τ sg ξ k₂ = true →
      protocolCompletedSubmitStep alg τ sg ξ k₁ = protocolCompletedSubmitStep alg τ sg ξ k₂ →
      k₁ < k₂ → False by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · exact False.elim (hlt k₁ k₂ hk₁ hk₂ heq h)
    · rfl
    · exact False.elim (hlt k₂ k₁ hk₂ hk₁ heq.symm h)
  intro k₁ k₂ hk₁' hk₂' heq hlt
  have hp1 := protocol_busy_props_at halg τ sg ξ hk₁'
  have hp2 := protocol_busy_props_at halg τ sg ξ hk₂'
  have hw_eq : protocolWorker alg τ sg ξ k₁ = protocolWorker alg τ sg ξ k₂ := by
    rw [← hp1.2.2.2.1, heq, hp2.2.2.2.1]
  have hlt_sub := step_lt_submitStep_of_worker_comp halg τ (protocolWorker alg τ sg ξ k₁)
    (fullHistory alg τ sg ξ) hlt
    (by simpa [protocolIsCompletion, histPrefix_fullHistory] using hk₁')
    (by simp [protocolWorker, histPrefix_fullHistory])
    (by simpa [protocolIsCompletion, histPrefix_fullHistory] using hk₂')
    (by rw [histPrefix_fullHistory]; exact hw_eq.symm)
  have hlt' : k₁ < protocolCompletedSubmitStep alg τ sg ξ k₂ := by
    simpa [protocolCompletedSubmitStep, protocolWorkerSubmitStep, hk₂', ← hw_eq,
      histPrefix_fullHistory] using hlt_sub
  exact absurd (hp1.2.2.1.trans' (heq ▸ hlt')) (lt_irrefl _)

theorem isLiteralZeroRespecting_of_isZeroRespecting {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (hzr : IsZeroRespecting alg)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) : IsLiteralZeroRespecting alg τ sg ξ := by
  intro r j c hnz; obtain ⟨s, j', hsj⟩ := hzr r (protocolHistory alg τ sg ξ r) j c hnz
  have hrep : protocolReply alg τ sg ξ s.1 j' c ≠ 0 := by
    simpa [← histPrefix_fullHistory, histPrefix, fullHistory] using hsj
  have hcomp : protocolIsCompletion alg τ sg ξ s.1 = true := by
    by_contra hf; exact hrep (by simp [protocolReply_eq_zero_of_not_completion alg τ sg ξ
      (Bool.eq_false_iff.mpr hf)])
  let u := protocolCompletedSubmitStep alg τ sg ξ s.1
  have hex : ∃ k, protocolIsCompletion alg τ sg ξ k = true ∧
      protocolCompletedSubmitStep alg τ sg ξ k = u := ⟨s.1, hcomp, rfl⟩
  have hfind := injOn_protocolCompletedSubmitStep halg hτ sg ξ
    (@Nat.find_spec _ (Classical.decPred _) hex).1 hcomp
    (@Nat.find_spec _ (Classical.decPred _) hex).2
  refine ⟨u, (protocolCompletedSubmitStep_lt halg hτ sg ξ hcomp).trans s.2, j', ?_⟩
  dsimp [protocolSubmittedBatchGrad]; rw [dite_eq_left hex]; simpa [hfind] using hrep

private lemma card_worker_filter_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (i : Fin n) {t₀ Δt : ℝ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ k, P k → protocolIsCompletion alg τ sg ξ k = true ∧ protocolWorker alg τ sg ξ k = i ∧
      t₀ ≤ protocolQueryTime alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ k) ∧
      protocolQueryTime alg τ sg ξ k ≤ t₀ + Δt) (K : ℕ) :
    ((Finset.range K).filter P).card ≤ ⌊Δt / τ i 1⌋₊ := by
  by_cases hne : ((Finset.range K).filter P).Nonempty
  · have hgap := worker_completions_time_gap halg hτ sg ξ i
      (fun r hr ↦ hP r (Finset.mem_filter.mp hr).2) hne
    exact Nat.le_floor ((le_div_iff₀ (hτ.unitTime_pos i)).mpr (by linarith))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

theorem card_worker_completions_range_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (i : Fin n) (t : ℝ) (K : ℕ) :
    ((Finset.range K).filter fun k ↦ protocolIsCompletion alg τ sg ξ k = true ∧
      protocolWorker alg τ sg ξ k = i ∧ protocolQueryTime alg τ sg ξ k ≤ t).card ≤ ⌊t / τ i 1⌋₊ :=
  card_worker_filter_le halg hτ sg ξ i (t₀ := 0) (Δt := t) (fun _ h ↦
    ⟨h.1, h.2.1, halg.queryTime_nonneg _ _, by simpa using h.2.2⟩) K

theorem card_worker_completions_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (i : Fin n) (t : ℝ) :
    let S := {k : ℕ | protocolIsCompletion alg τ sg ξ k = true ∧
      protocolWorker alg τ sg ξ k = i ∧ protocolQueryTime alg τ sg ξ k ≤ t}
    S.Finite ∧ S.ncard ≤ ⌊t / τ i 1⌋₊ := by
  classical
  exact finite_and_ncard_le_of_range_filter_card_le
    (card_worker_completions_range_le halg hτ sg ξ i t)

theorem card_total_completions_range_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) (K : ℕ) :
    ((Finset.range K).filter fun k ↦ protocolIsCompletion alg τ sg ξ k = true ∧
      protocolQueryTime alg τ sg ξ k ≤ t).card ≤ completedSampleBudget (fun i ↦ τ i 1) t := by
  rw [completedSampleBudget_def]
  have hpart : (Finset.range K).filter (fun k ↦ protocolIsCompletion alg τ sg ξ k = true ∧
      protocolQueryTime alg τ sg ξ k ≤ t) = Finset.univ.biUnion fun i : Fin n ↦
      (Finset.range K).filter fun k ↦ protocolIsCompletion alg τ sg ξ k = true ∧
        protocolWorker alg τ sg ξ k = i ∧ protocolQueryTime alg τ sg ξ k ≤ t := by
    ext k; simp
  rw [hpart]; exact (Finset.card_biUnion_le).trans
    (Finset.sum_le_sum fun i _ ↦ card_worker_completions_range_le halg hτ sg ξ i t K)

theorem card_total_completions_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) :
    let S := {k : ℕ | protocolIsCompletion alg τ sg ξ k = true ∧
      protocolQueryTime alg τ sg ξ k ≤ t}
    S.Finite ∧ S.ncard ≤ completedSampleBudget (fun i ↦ τ i 1) t := by
  classical
  exact finite_and_ncard_le_of_range_filter_card_le (card_total_completions_range_le halg hτ sg ξ t)

theorem completedPointsByTime_finite {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) : (completedPointsByTime alg τ sg ξ t).Finite :=
  ((card_total_completions_le halg hτ sg ξ t).1.prod Set.finite_univ).subset
    fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, Set.mem_univ _⟩

theorem completedPointsByTime_ncard_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (t : ℝ) :
    (completedPointsByTime alg τ sg ξ t).ncard ≤ completedSampleBudget (fun i ↦ τ i 1) t * B := by
  have htot := card_total_completions_le halg hτ sg ξ t
  have hsub : completedPointsByTime alg τ sg ξ t ⊆
      {k : ℕ | protocolIsCompletion alg τ sg ξ k = true ∧
        protocolQueryTime alg τ sg ξ k ≤ t} ×ˢ (Set.univ : Set (Fin B)) :=
    fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, Set.mem_univ _⟩
  calc (completedPointsByTime alg τ sg ξ t).ncard
      ≤ ({k : ℕ | protocolIsCompletion alg τ sg ξ k = true ∧
          protocolQueryTime alg τ sg ξ k ≤ t} ×ˢ (Set.univ : Set (Fin B))).ncard :=
        Set.ncard_le_ncard hsub (htot.1.prod Set.finite_univ)
    _ = {k : ℕ | protocolIsCompletion alg τ sg ξ k = true ∧
          protocolQueryTime alg τ sg ξ k ≤ t}.ncard * (Set.univ : Set (Fin B)).ncard :=
        Set.ncard_prod
    _ ≤ completedSampleBudget (fun i ↦ τ i 1) t * B := by
        simpa [Set.ncard_univ] using Nat.mul_le_mul_right B htot.2

theorem card_post_worker_completions_range_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k₀ : ℕ) (i : Fin n) (Δt : ℝ) (K : ℕ) :
    ((Finset.range K).filter fun k ↦ k₀ < k ∧ protocolIsCompletion alg τ sg ξ k = true ∧
      protocolWorker alg τ sg ξ k = i ∧ k₀ < protocolCompletedSubmitStep alg τ sg ξ k ∧
      protocolQueryTime alg τ sg ξ k ≤ protocolQueryTime alg τ sg ξ k₀ + Δt).card ≤ ⌊Δt / τ i 1⌋₊ :=
  card_worker_filter_le halg hτ sg ξ i (t₀ := protocolQueryTime alg τ sg ξ k₀) (Δt := Δt)
    (fun r hrp ↦ by
      have hm := halg.queryTime_mono_of_le hrp.2.2.2.1.le
        (protocolHistory alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ r))
      have heq : (fun a : Fin k₀ ↦ protocolHistory alg τ sg ξ
          (protocolCompletedSubmitStep alg τ sg ξ r)
          ⟨a.1, lt_of_lt_of_le a.2 hrp.2.2.2.1.le⟩) = protocolHistory alg τ sg ξ k₀ := by
        ext a j c; simp [← histPrefix_fullHistory, histPrefix]
      exact ⟨hrp.2.1, hrp.2.2.1, by simpa [protocolQueryTime, heq] using hm, hrp.2.2.2.2⟩) K

theorem card_post_completions_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k₀ : ℕ) (Δt : ℝ) :
    let S := {k : ℕ | k₀ < k ∧ protocolIsCompletion alg τ sg ξ k = true ∧
      k₀ < protocolCompletedSubmitStep alg τ sg ξ k ∧
      protocolQueryTime alg τ sg ξ k ≤ protocolQueryTime alg τ sg ξ k₀ + Δt}
    S.Finite ∧ S.ncard ≤ completedSampleBudget (fun i ↦ τ i 1) Δt := by
  classical
  refine finite_and_ncard_le_of_range_filter_card_le fun K ↦ ?_
  rw [completedSampleBudget_def]
  have hpart : (Finset.range K).filter (fun k ↦ k₀ < k ∧ protocolIsCompletion alg τ sg ξ k = true ∧
      k₀ < protocolCompletedSubmitStep alg τ sg ξ k ∧
      protocolQueryTime alg τ sg ξ k ≤ protocolQueryTime alg τ sg ξ k₀ + Δt) =
      Finset.univ.biUnion fun i : Fin n ↦ (Finset.range K).filter fun k ↦
        k₀ < k ∧ protocolIsCompletion alg τ sg ξ k = true ∧
          protocolWorker alg τ sg ξ k = i ∧ k₀ < protocolCompletedSubmitStep alg τ sg ξ k ∧
          protocolQueryTime alg τ sg ξ k ≤ protocolQueryTime alg τ sg ξ k₀ + Δt := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ ⟨protocolWorker alg τ sg ξ k, h.1, h.2.1, h.2.2.1, rfl, h.2.2.2⟩,
      fun ⟨_, h1, h2, h3, _, h5, h6⟩ ↦ ⟨h1, h2, h3, h5, h6⟩⟩
  rw [hpart]; exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ ↦
    card_post_worker_completions_range_le halg hτ sg ξ k₀ i Δt K)

end CompletionBounds


end Papers.arxiv_2605_08871
