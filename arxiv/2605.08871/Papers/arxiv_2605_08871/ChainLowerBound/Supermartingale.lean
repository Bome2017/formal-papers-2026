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

public import Papers.arxiv_2605_08871.ChainLowerBound.Instance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Zero-Chain Epoch Supermartingale and Repaired Tail Bound

Discrete epoch state machine, potential function, supermartingale induction, and repaired
Tyurin–Richtárik epoch-hitting tail bound for zero-respecting algorithms interacting with
mean-squared smooth Bernoulli-$p$ zero-chain oracles under variable-batch asynchronous workers.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871` (re-exporting
`Papers.arxiv_2605_08871.ChainLowerBound.Instance`):

* `replayWorkerStates_zero`, `replayWorkerStates_succ`, `isCompAtHistory_eq`,
  `protocolWorkerSubmitStep_eq`, `protocolCompletedSubmitStep_eq`,
  `protocolSubmittedBatchGrad_eq`: replay-state and submission-step definitional equations.
* `prob_exists_completedPoint_coordProg_ge_le`: repaired tail bound with
  $\frac{T}{2} - \log \frac{1}{\delta}$ proved via a discrete step-by-step supermartingale
  coupled with post-milestone completion budgets.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{eq:lb-time-raw}` (`paper.tex` lines 2607–2625):
  `prob_exists_completedPoint_coordProg_ge_le`.

## Formalization Notes

* `\label{eq:lb-time-raw}` (`arXiv:2605.08871v1`, `paper.tex` lines 2617–2623): the displayed
  bound prints $\frac{T}{2} + \log\frac{1}{\delta}$ instead of
  $\frac{T}{2} - \log\frac{1}{\delta}$. `prob_exists_completedPoint_coordProg_ge_le` proves
  the repaired `-` form (the companion counterexample to the printed `+` form is proved in
  `Papers.arxiv_2605_08871.ChainLowerBound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_08871

/-! ### Protocol Replay, Progress, and One-Step Conditioning Helpers -/

section ProtocolHelpers

variable {d n B : ℕ} {Ξ : Type*}

/-- Replay worker states and submission steps at step `0`. -/
theorem replayWorkerStates_zero (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (hist : Fin 0 → Fin B → EuclideanSpace ℝ (Fin d)) :
    replayWorkerStates alg τ 0 hist = (fun _ ↦ oracleStateInit d B, fun _ ↦ 0) := rfl

/-- One-step recursion for replayed worker states and submission steps. -/
theorem replayWorkerStates_succ (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (k : ℕ)
    (hist : Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) :
    replayWorkerStates alg τ (k + 1) hist =
      let histPrev : Fin k → Fin B → EuclideanSpace ℝ (Fin d) := fun r ↦ hist r.castSucc
      let st := replayWorkerStates alg τ k histPrev
      let t := alg.queryTime k histPrev
      let i := alg.worker k histPrev
      let b := alg.batchSize k histPrev
      let X := alg.queryPoints k histPrev
      let s := st.1 i
      if !s.busy then (Function.update st.1 i ⟨t, X, b, true⟩, Function.update st.2 i k)
      else if t < s.startTime + τ i s.batchSize then st
      else (Function.update st.1 i (oracleStateInit d B), Function.update st.2 i 0) := rfl

/-- Definitional formula for `isCompAtHistory`. -/
theorem isCompAtHistory_eq (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (k : ℕ)
    (hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) :
    isCompAtHistory alg τ k hist =
      let i := alg.worker k hist
      let s := (replayWorkerStates alg τ k hist).1 i
      s.busy && decide (s.startTime + τ i s.batchSize ≤ alg.queryTime k hist) := rfl

/-- Definitional formula for `protocolWorkerSubmitStep`. -/
theorem protocolWorkerSubmitStep_eq (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) :
    protocolWorkerSubmitStep alg τ sg ξ k =
      (replayWorkerStates alg τ k (protocolHistory alg τ sg ξ k)).2 := rfl

/-- Definitional formula for `protocolCompletedSubmitStep`. -/
theorem protocolCompletedSubmitStep_eq (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) :
    protocolCompletedSubmitStep alg τ sg ξ k =
      if protocolIsCompletion alg τ sg ξ k then
        protocolWorkerSubmitStep alg τ sg ξ k (protocolWorker alg τ sg ξ k)
      else 0 := rfl

/-- Definitional formula for `protocolSubmittedBatchGrad`. -/
theorem protocolSubmittedBatchGrad_eq (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) (r : ℕ) :
    protocolSubmittedBatchGrad alg τ sg ξ r =
      let _ := Classical.propDecidable
      if h : ∃ k : ℕ, protocolIsCompletion alg τ sg ξ k = true ∧
          protocolCompletedSubmitStep alg τ sg ξ k = r then
        protocolReply alg τ sg ξ (Nat.find h)
      else 0 := rfl

private def batchMaxProg (v : Fin B → EuclideanSpace ℝ (Fin d)) : ℕ :=
  Finset.univ.sup fun j : Fin B ↦ Optimization.zeroChainProg 0 (v j)

private def histMaxProg {k : ℕ} (h : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) : ℕ :=
  Finset.univ.sup fun p : Fin k × Fin B ↦ Optimization.zeroChainProg 0 (h p.1 p.2)

private lemma coordProg_le_batchMaxProg (v : Fin B → EuclideanSpace ℝ (Fin d)) (j : Fin B) :
    Optimization.zeroChainProg 0 (v j) ≤ batchMaxProg v :=
  Finset.le_sup (f := fun j : Fin B ↦ Optimization.zeroChainProg 0 (v j)) (Finset.mem_univ j)

private lemma coordProg_le_histMaxProg {k : ℕ}
    (h : Fin k → Fin B → EuclideanSpace ℝ (Fin d)) (r : Fin k) (j : Fin B) :
    Optimization.zeroChainProg 0 (h r j) ≤ histMaxProg h := by
  have hle : histMaxProg h ≤ histMaxProg h := le_rfl
  exact (Finset.sup_le_iff.mp hle) (r, j) (Finset.mem_univ (r, j))

private lemma batchMaxProg_zero : batchMaxProg (0 : Fin B → EuclideanSpace ℝ (Fin d)) = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ ?_)
  simp [Optimization.zeroChainProg_zero_right le_rfl]

private lemma histMaxProg_zero (h : Fin 0 → Fin B → EuclideanSpace ℝ (Fin d)) :
    histMaxProg h = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun p _ ↦ Fin.elim0 p.1)

private lemma histMaxProg_snoc {k : ℕ} (h : Fin k → Fin B → EuclideanSpace ℝ (Fin d))
    (v : Fin B → EuclideanSpace ℝ (Fin d)) :
    histMaxProg (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) h v) =
      max (histMaxProg h) (batchMaxProg v) := by
  set hv := Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) h v
  have hlast : hv (Fin.last k) = v := by simp [hv]
  have hcast : ∀ r : Fin k, hv r.castSucc = h r := fun r ↦ by simp [hv]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p _ ↦ ?_
    cases p.1 using Fin.lastCases with
    | last =>
      rw [show hv (Fin.last k) p.2 = v p.2 from congrFun hlast p.2]
      exact (coordProg_le_batchMaxProg v p.2).trans (le_max_right _ _)
    | cast r =>
      rw [show hv r.castSucc p.2 = h r p.2 from congrFun (hcast r) p.2]
      exact (coordProg_le_histMaxProg h r p.2).trans (le_max_left _ _)
  · refine max_le (Finset.sup_le fun q _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
    · have hle := coordProg_le_histMaxProg hv q.1.castSucc q.2
      rwa [show hv q.1.castSucc q.2 = h q.1 q.2 from congrFun (hcast q.1) q.2] at hle
    · have hle := coordProg_le_histMaxProg hv (Fin.last k) j
      rwa [show hv (Fin.last k) j = v j from congrFun hlast j] at hle

private lemma histMaxProg_prefix_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) :
    histMaxProg (histPrefix H k₁) ≤ histMaxProg (histPrefix H k₂) :=
  Finset.sup_le fun p _ ↦
    coordProg_le_histMaxProg (histPrefix H k₂) ⟨p.1.1, lt_of_lt_of_le p.1.2 hle⟩ p.2

private lemma protocolHistory_prefix_eq (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {r k : ℕ} (hrk : r ≤ k) :
    (fun i : Fin r ↦ protocolHistory alg τ sg ξ k ⟨i.1, lt_of_lt_of_le i.2 hrk⟩) =
      protocolHistory alg τ sg ξ r := by
  ext i j c
  simp [← histPrefix_fullHistory, histPrefix_apply]

private lemma protocolQueryTime_mono_of_le {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {r k : ℕ} (hrk : r ≤ k) :
    protocolQueryTime alg τ sg ξ r ≤ protocolQueryTime alg τ sg ξ k := by
  rw [protocolQueryTime_def, protocolQueryTime_def]
  have hm := halg.queryTime_mono_of_le hrk (protocolHistory alg τ sg ξ k)
  rwa [protocolHistory_prefix_eq alg τ sg ξ hrk] at hm

private lemma histMaxProg_protocolHistory_mono (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    histMaxProg (protocolHistory alg τ sg ξ k₁) ≤ histMaxProg (protocolHistory alg τ sg ξ k₂) := by
  rw [← histPrefix_fullHistory, ← histPrefix_fullHistory]
  exact histMaxProg_prefix_mono hle (fullHistory alg τ sg ξ)

private lemma coordProg_workerQueryPoints_le {alg : ProtocolAlg d n B} (hzr : IsZeroRespecting alg)
    (τ : Fin n → ℕ → ℝ) (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin n) :
    ((replayWorkerStates alg τ k (histPrefix H k)).1 i).busy = true →
      (replayWorkerStates alg τ k (histPrefix H k)).2 i < k ∧
      ∀ j : Fin B,
        Optimization.zeroChainProg 0
            (((replayWorkerStates alg τ k (histPrefix H k)).1 i).queryPoints j) ≤
          histMaxProg (histPrefix H ((replayWorkerStates alg τ k (histPrefix H k)).2 i)) := by
  induction k with
  | zero =>
    intro h
    rw [replayWorkerStates_zero] at h
    simp at h
  | succ k ih =>
    have hprev : (fun r : Fin k ↦ histPrefix H (k + 1) r.castSucc) = histPrefix H k := by
      ext r j c; simp [histPrefix_apply]
    have hstep := replayWorkerStates_succ alg τ k (histPrefix H (k + 1))
    dsimp only at hstep
    rw [hprev] at hstep
    set st := replayWorkerStates alg τ k (histPrefix H k)
    set t := alg.queryTime k (histPrefix H k)
    set w := alg.worker k (histPrefix H k)
    set b := alg.batchSize k (histPrefix H k)
    set X := alg.queryPoints k (histPrefix H k)
    set s := st.1 w
    by_cases hwi : w = i
    · by_cases hsb : s.busy = false
      · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i =
            ⟨t, X, b, true⟩ := by rw [hstep]; simp [hsb, hwi]
        have h2 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).2 i = k := by
          rw [hstep]; simp [hsb, hwi]
        rw [h1, h2]
        intro _
        exact ⟨Nat.lt_succ_self k, fun j ↦
          coordProg_queryPoints_le_of_isZeroRespecting hzr k (histPrefix H k) j⟩
      · have hst := Bool.eq_true_of_not_eq_false hsb
        by_cases hlt : t < s.startTime + τ w s.batchSize
        · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i = st.1 i := by
            rw [hstep]; simp [hst, hlt]
          have h2 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).2 i = st.2 i := by
            rw [hstep]; simp [hst, hlt]
          rw [h1, h2]
          intro h
          obtain ⟨hlt_k, hprog⟩ := ih h
          exact ⟨hlt_k.trans (Nat.lt_succ_self k), hprog⟩
        · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i =
              oracleStateInit d B := by rw [hstep]; simp [hst, hlt, ← hwi]
          rw [h1]; intro h; cases h
    · have h1 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).1 i = st.1 i := by
        rw [hstep]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hwi)]
      have h2 : (replayWorkerStates alg τ (k + 1) (histPrefix H (k + 1))).2 i = st.2 i := by
        rw [hstep]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hwi)]
      rw [h1, h2]
      intro h
      obtain ⟨hlt_k, hprog⟩ := ih h
      exact ⟨hlt_k.trans (Nat.lt_succ_self k), hprog⟩

private lemma coordProg_completedPoints_le_submit {alg : ProtocolAlg d n B}
    (hzr : IsZeroRespecting alg) (τ : Fin n → ℕ → ℝ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {k : ℕ} (hc : protocolIsCompletion alg τ sg ξ k = true) (j : Fin B) :
    Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j) ≤
      histMaxProg (protocolHistory alg τ sg ξ (protocolCompletedSubmitStep alg τ sg ξ k)) := by
  have hb := ((protocolIsCompletion_iff alg τ sg ξ k).mp hc).1
  have hbp := coordProg_workerQueryPoints_le hzr τ (fullHistory alg τ sg ξ) k
    (protocolWorker alg τ sg ξ k)
    (by simpa [histPrefix_fullHistory, protocolWorkerStates_def] using hb)
  have hsub : (replayWorkerStates alg τ k (histPrefix (fullHistory alg τ sg ξ) k)).2
      (protocolWorker alg τ sg ξ k) = protocolCompletedSubmitStep alg τ sg ξ k := by
    simp only [protocolCompletedSubmitStep_eq, hc, ↓reduceIte, protocolWorkerSubmitStep_eq,
      histPrefix_fullHistory]
  have hpt : protocolCompletedPoints alg τ sg ξ k j =
      ((replayWorkerStates alg τ k (histPrefix (fullHistory alg τ sg ξ) k)).1
        (protocolWorker alg τ sg ξ k)).queryPoints j := by
    simp only [protocolCompletedPoints_def, hc, ↓reduceIte, protocolWorkerStates_def,
      histPrefix_fullHistory]
  rw [hpt, ← histPrefix_fullHistory, ← hsub]
  exact hbp.2 j

/-! #### Measurability of Replay Submission Steps and `zeroChainProg` -/

private lemma measurable_apply_fin' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ} {f : Fin m → Ω → α} (hf : ∀ i, Measurable (f i)) {ι : Ω → Fin m}
    (hι : Measurable ι) : Measurable (fun ω ↦ f (ι ω) ω) := by
  intro s hs
  have hset : (fun ω ↦ f (ι ω) ω) ⁻¹' s = ⋃ i : Fin m, {ω | ι ω = i} ∩ f i ⁻¹' s := by
    ext ω; simp
  rw [hset]
  exact MeasurableSet.iUnion fun i ↦ (hι (measurableSet_singleton i)).inter (hf i hs)

private lemma measurable_fin_nat' {m : ℕ} {α : Type*} [MeasurableSpace α]
    (f : Fin m → ℕ → α) : Measurable (fun p : Fin m × ℕ ↦ f p.1 p.2) := by
  classical
  intro s _
  have hset : (fun p : Fin m × ℕ ↦ f p.1 p.2) ⁻¹' s =
      ⋃ i : Fin m, ⋃ k : ℕ, if f i k ∈ s then {(i, k)} else ∅ := by ext ⟨i, k⟩; simp
  rw [hset]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun k ↦ by split_ifs <;> simp

private lemma measurable_branch_update' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {p₁ p₂ peq : Ω → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred peq]
    (hp₁ : MeasurableSet {ω | p₁ ω}) (hp₂ : MeasurableSet {ω | p₂ ω})
    (hpeq : MeasurableSet {ω | peq ω}) {a b old : Ω → α}
    (ha : Measurable a) (hb : Measurable b) (hold : Measurable old) :
    Measurable (fun ω ↦ if p₁ ω then (if peq ω then a ω else old ω)
      else if p₂ ω then old ω else (if peq ω then b ω else old ω)) :=
  Measurable.ite hp₁ (Measurable.ite hpeq ha hold)
    (Measurable.ite hp₂ hold (Measurable.ite hpeq hb hold))

private lemma measurable_replay_submitStep_all {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (k : ℕ) : ∀ j : Fin n,
      Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 j).startTime) ∧
      Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 j).batchSize) ∧
      Measurable (fun h ↦ ((replayWorkerStates alg τ k h).1 j).busy) ∧
      Measurable (fun h ↦ (replayWorkerStates alg τ k h).2 j) := by
  induction k with
  | zero =>
    intro j
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simpa only [replayWorkerStates_zero] using measurable_const
  | succ k ih =>
    intro j
    let hprev : (Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) →
        (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) := fun h r ↦ h r.castSucc
    have hhprev : Measurable hprev :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.castSucc
    have ht := (halg.measurable_queryTime k).comp hhprev
    have hi := (halg.measurable_worker k).comp hhprev
    have hb := (halg.measurable_batchSize k).comp hhprev
    have hs_t := measurable_apply_fin' (fun m ↦ (ih m).1.comp hhprev) hi
    have hs_b := measurable_apply_fin' (fun m ↦ (ih m).2.1.comp hhprev) hi
    have hs_q := measurable_apply_fin' (fun m ↦ (ih m).2.2.1.comp hhprev) hi
    have hp₁ : MeasurableSet {h | (!((replayWorkerStates alg τ k (hprev h)).1
        (alg.worker k (hprev h))).busy) = true} := by
      have : {h | (!((replayWorkerStates alg τ k (hprev h)).1
          (alg.worker k (hprev h))).busy) = true} =
          (fun h ↦ ((replayWorkerStates alg τ k (hprev h)).1
            (alg.worker k (hprev h))).busy) ⁻¹' {false} := by ext h; simp
      rw [this]; exact hs_q (measurableSet_singleton false)
    have hp₂ : MeasurableSet {h | alg.queryTime k (hprev h) <
        ((replayWorkerStates alg τ k (hprev h)).1 (alg.worker k (hprev h))).startTime +
          τ (alg.worker k (hprev h))
            ((replayWorkerStates alg τ k (hprev h)).1 (alg.worker k (hprev h))).batchSize} :=
      measurableSet_lt ht (hs_t.add ((measurable_fin_nat' τ).comp (hi.prodMk hs_b)))
    have hpeq : MeasurableSet {h | j = alg.worker k (hprev h)} := by
      have : {h | j = alg.worker k (hprev h)} = (fun h ↦ alg.worker k (hprev h)) ⁻¹' {j} := by
        ext h; simp [eq_comm]
      rw [this]; exact hi (measurableSet_singleton j)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simpa only [replayWorkerStates_succ, apply_ite Prod.fst, apply_ite Prod.snd,
        apply_ite (fun f : Fin n → _ ↦ f j), Function.update_apply,
        apply_ite OracleState.startTime, apply_ite OracleState.batchSize,
        apply_ite OracleState.busy, oracleStateInit_startTime,
        oracleStateInit_batchSize, oracleStateInit_busy] using
        measurable_branch_update' hp₁ hp₂ hpeq
          (by first | exact ht | exact hb | exact measurable_const) measurable_const
          (by first | exact (ih j).1.comp hhprev | exact (ih j).2.1.comp hhprev |
            exact (ih j).2.2.1.comp hhprev | exact (ih j).2.2.2.comp hhprev)

private lemma measurable_coordProg_zero :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Optimization.zeroChainProg 0 x) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hset : (fun x : EuclideanSpace ℝ (Fin d) ↦ Optimization.zeroChainProg 0 x) ⁻¹' {k} =
      (⋂ i : Fin d, if k ≤ i.1 then {x : EuclideanSpace ℝ (Fin d) | x i = 0} else Set.univ) ∩
      (if hk : 0 < k ∧ k ≤ d then
        {x : EuclideanSpace ℝ (Fin d) | x ⟨k - 1, by omega⟩ ≠ 0}
      else if k = 0 then Set.univ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hkx
      refine ⟨fun i ↦ ?_, ?_⟩
      · split_ifs with hki
        · change x i = 0
          have hle := Optimization.abs_le_of_zeroChainProg_le (α := 0) (x := x) (i := i) (hkx ▸ hki)
          exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
        · trivial
      · split_ifs with hk1 hk0
        · change x ⟨k - 1, by omega⟩ ≠ 0
          have hgt := Optimization.lt_abs_zeroChainProg_sub_one (α := 0) (x := x) (hkx ▸ hk1.1)
          have hgt' : (0 : ℝ) < |x ⟨k - 1, by omega⟩| := by
            convert hgt using 3; exact Fin.ext (by simp [hkx])
          exact abs_pos.mp hgt'
        · trivial
        · have hle : Optimization.zeroChainProg 0 x ≤ d := Optimization.zeroChainProg_le 0 x
          omega
    · rintro ⟨hzero, hpos⟩
      have hle : Optimization.zeroChainProg 0 x ≤ k := by
        by_contra hgt; push Not at hgt
        have hpos_x : 0 < Optimization.zeroChainProg 0 x := by omega
        obtain ⟨i, hi_eq, hi_gt⟩ := Optimization.exists_abs_gt_of_zeroChainProg_pos hpos_x
        have hki : k ≤ i.1 := by omega
        have hi0 := hzero i
        simp only [hki, ↓reduceIte] at hi0
        have hi0' : x i = 0 := hi0
        simp [hi0'] at hi_gt
      have hge : k ≤ Optimization.zeroChainProg 0 x := by
        split_ifs at hpos with hk1 hk0
        · have hpos' : x ⟨k - 1, by omega⟩ ≠ 0 := hpos
          have hlt := Optimization.lt_zeroChainProg_of_lt_abs (α := 0) (x := x)
            (i := ⟨k - 1, by omega⟩) (abs_pos.mpr hpos')
          dsimp at hlt; omega
        · omega
        · exact False.elim hpos
      exact le_antisymm hle hge
  rw [hset]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter ?_
  · split_ifs
    · exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable
        (measurableSet_singleton 0)
    · exact MeasurableSet.univ
  · split_ifs
    · exact (((continuous_apply _).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable
        (measurableSet_singleton 0)).compl
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty

private lemma measurable_batchMaxProg :
    Measurable (batchMaxProg (d := d) (B := B)) := by
  have h1 : ∀ j : Fin B,
      Measurable (fun v : Fin B → EuclideanSpace ℝ (Fin d) ↦ Optimization.zeroChainProg 0 (v j)) :=
    fun j ↦ measurable_coordProg_zero.comp (measurable_pi_apply j)
  classical
  have : batchMaxProg (d := d) (B := B) =
      fun v ↦ Finset.univ.sup fun j : Fin B ↦ Optimization.zeroChainProg 0 (v j) := rfl
  rw [this]
  refine Finset.induction_on (Finset.univ : Finset (Fin B))
    (by simp [measurable_const]) fun a s _ ih ↦ ?_
  have heq : (fun v : Fin B → EuclideanSpace ℝ (Fin d) ↦
      (insert a s).sup fun j ↦ Optimization.zeroChainProg 0 (v j)) =
      fun v ↦ max (Optimization.zeroChainProg 0 (v a))
        (s.sup fun j ↦ Optimization.zeroChainProg 0 (v j)) := by
    ext v; rw [Finset.sup_insert]
  rw [heq]
  exact (h1 a).max ih

private lemma lintegral_protocolHistory_succ [MeasurableSpace Ξ] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (τ : Fin n → ℕ → ℝ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ i, StronglyMeasurable (Function.uncurry (sg i))) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] (k : ℕ)
    {f : (Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) :
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μ₀
    ∫⁻ ξ, f (protocolHistory alg τ sg ξ (k + 1)) ∂P =
      ∫⁻ ξ, (∫⁻ z, f (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d))
        (protocolHistory alg τ sg ξ k)
        (histReply alg τ sg k (protocolHistory alg τ sg ξ k) z)) ∂μ₀) ∂P := by
  intro P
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
    intro m hmk ξ₁ ξ₂ h12
    induction m with
    | zero => rfl
    | succ m ihm =>
      have hp := ihm (Nat.le_of_succ_le hmk)
        (fun r hr ↦ h12 r (hr.trans (Nat.lt_succ_self m)))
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
  let snocStep : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × Ξ →
      Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d) := fun p ↦
    Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) p.1
      (histReply alg τ sg k p.1 p.2)
  have hm_snocStep : Measurable snocStep := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    cases r using Fin.lastCases with
    | last => simpa [snocStep] using measurable_histReply halg τ hsg k
    | cast r =>
      simpa [snocStep, Function.comp_def] using (measurable_pi_apply r).comp measurable_fst
  let stepP : (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) × (Fin n → Ξ) →
      Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d) := fun p ↦
    snocStep (p.1, p.2 (alg.worker k p.1))
  have hm_stepP : Measurable stepP :=
    hm_snocStep.comp (measurable_fst.prodMk
      (measurable_apply_fin' (f := fun m (p : _ × (Fin n → Ξ)) ↦ p.2 m)
        (fun m ↦ (measurable_pi_apply m).comp measurable_snd)
        ((halg.measurable_worker k).comp measurable_fst)))
  change ∫⁻ ξ, (f ∘ stepP) (protocolHistory alg τ sg ξ k, ξ k) ∂P = _
  rw [← lintegral_map (hf.comp hm_stepP)
    ((measurable_protocolHistory halg τ hsg k).prodMk (measurable_pi_apply k)), hpair,
    lintegral_prod _ (hf.comp hm_stepP).aemeasurable]
  have hinner : ∀ h : Fin k → Fin B → EuclideanSpace ℝ (Fin d),
      ∫⁻ v, f (stepP (h, v)) ∂(Measure.pi fun _ : Fin n ↦ μ₀) =
        ∫⁻ z, f (snocStep (h, z)) ∂μ₀ := fun h ↦ by
    have hg : Measurable (fun z : Ξ ↦ f (snocStep (h, z))) :=
      hf.comp (hm_snocStep.comp (measurable_const.prodMk measurable_id))
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦ μ₀) (alg.worker k h)).map_eq
    change ∫⁻ v, (fun z ↦ f (snocStep (h, z))) (v (alg.worker k h))
      ∂(Measure.pi fun _ : Fin n ↦ μ₀) = _
    rw [← lintegral_map hg (measurable_pi_apply (alg.worker k h)), hmp]
  have hm_inner : Measurable (fun h ↦ ∫⁻ z, f (snocStep (h, z)) ∂μ₀) :=
    (hf.comp hm_snocStep).lintegral_prod_right'
  exact (lintegral_congr fun h ↦ hinner h).trans
    (lintegral_map hm_inner (measurable_protocolHistory halg τ hsg k))

end ProtocolHelpers

/-! ### Repaired Tyurin–Richtárik Lemma D.2 Tail Bound -/

section EpochSupermartingale

variable {d n B : ℕ}

private lemma exp_half_add_exp_neg_three_halves_le_two :
    Real.exp (1 / 2 : ℝ) + Real.exp (-(3 / 2 : ℝ)) ≤ 2 := by
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hhalf_lt : Real.exp (1 / 2 : ℝ) < 1.65 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), hhalf_sq, he_lt]
  have h32_sq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
    rw [sq, ← Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have h32_gt : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by
    have hcube : (16 : ℝ) < Real.exp 1 ^ 3 := calc
      (16 : ℝ) < (2.71 : ℝ) ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := by gcongr
    nlinarith [Real.exp_pos (3 / 2 : ℝ), h32_sq, hcube]
  have hneg32_lt : Real.exp (-(3 / 2 : ℝ)) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

private def epochWeightRaw (m : ℕ) (p : ℝ) (c : ℕ) : ℝ :=
  Real.exp (1 / 2 : ℝ) * (1 - (1 - Real.exp (-2 : ℝ)) * (1 - p) ^ (m - c))

private def epochWeight (m : ℕ) (p : ℝ) (c : ℕ) : ℝ :=
  epochWeightRaw m p c / epochWeightRaw m p 0

private def epochPotential (m : ℕ) (p : ℝ) (st : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  Real.exp ((st.1 : ℝ) / 2 - 2 * (st.2.2.2 : ℝ)) * epochWeight m p st.2.2.1

private lemma epochWeightRaw_pos {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (c : ℕ) :
    0 < epochWeightRaw m p c := by
  have hpow : (1 - p) ^ (m - c) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hβ_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hβ_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have h1 : 0 < 1 - (1 - Real.exp (-2 : ℝ)) * (1 - p) ^ (m - c) := by nlinarith
  exact mul_pos (Real.exp_pos _) h1

private lemma epochWeightRaw_zero_le_one {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    epochWeightRaw ⌊1 / (2 * p)⌋₊ p 0 ≤ 1 := by
  set m := ⌊1 / (2 * p)⌋₊
  have hm_le : (m : ℝ) ≤ 1 / (2 * p) := Nat.floor_le (by positivity)
  have hmp : (m : ℝ) * p ≤ 1 / 2 := calc
    (m : ℝ) * p ≤ (1 / (2 * p)) * p := by gcongr
    _ = 1 / 2 := by field_simp [hp0.ne']
  have hbern : 1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
    have := one_add_mul_le_pow (a := -p) (by linarith) m
    simpa [sub_eq_add_neg, mul_neg] using this
  have hpow_ge : (1 / 2 : ℝ) ≤ (1 - p) ^ m := by linarith
  have hβ_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : 1 - (1 - Real.exp (-2 : ℝ)) * (1 - p) ^ m ≤ (1 + Real.exp (-2 : ℝ)) / 2 := by
    nlinarith
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-2 : ℝ) = Real.exp (-(3 / 2 : ℝ)) := by
    rw [← Real.exp_add]; norm_num
  have hcomb : Real.exp (1 / 2 : ℝ) * (1 - (1 - Real.exp (-2 : ℝ)) * (1 - p) ^ m) ≤
      (Real.exp (1 / 2 : ℝ) + Real.exp (-(3 / 2 : ℝ))) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
    linarith
  calc epochWeightRaw m p 0
      = Real.exp (1 / 2 : ℝ) * (1 - (1 - Real.exp (-2 : ℝ)) * (1 - p) ^ m) := by
        simp [epochWeightRaw]
    _ ≤ (Real.exp (1 / 2 : ℝ) + Real.exp (-(3 / 2 : ℝ))) / 2 := hcomb
    _ ≤ 1 := by linarith [exp_half_add_exp_neg_three_halves_le_two]

private lemma epochWeight_zero {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    epochWeight m p 0 = 1 :=
  div_self (epochWeightRaw_pos hp0 hp1 0).ne'

private lemma epochWeight_pos {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (c : ℕ) :
    0 < epochWeight m p c :=
  div_pos (epochWeightRaw_pos hp0 hp1 c) (epochWeightRaw_pos hp0 hp1 0)

private lemma epochPotential_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (st : ℕ × ℕ × ℕ × ℕ) : 0 ≤ epochPotential m p st :=
  mul_nonneg (Real.exp_pos _).le (epochWeight_pos hp0 hp1 st.2.2.1).le

private lemma epochWeight_step_lt {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) {c : ℕ}
    (hc : c < ⌊1 / (2 * p)⌋₊) :
    (1 - p) * epochWeight ⌊1 / (2 * p)⌋₊ p (c + 1) + p * Real.exp (1 / 2 : ℝ) ≤
      epochWeight ⌊1 / (2 * p)⌋₊ p c := by
  set m := ⌊1 / (2 * p)⌋₊
  have hw0_pos : 0 < epochWeightRaw m p 0 := epochWeightRaw_pos hp0 (by linarith) 0
  have hw0_le : epochWeightRaw m p 0 ≤ 1 := epochWeightRaw_zero_le_one hp0 hp_half
  have hsub : m - c = (m - (c + 1)) + 1 := by omega
  have hrec : (1 - p) * epochWeightRaw m p (c + 1) + p * Real.exp (1 / 2 : ℝ) =
      epochWeightRaw m p c := by
    dsimp only [epochWeightRaw]
    rw [hsub, pow_succ]
    ring
  dsimp only [epochWeight]
  rw [← mul_div_assoc, ← hrec]
  have hterm : p * Real.exp (1 / 2 : ℝ) * epochWeightRaw m p 0 ≤ p * Real.exp (1 / 2 : ℝ) := by
    have hpe : 0 ≤ p * Real.exp (1 / 2 : ℝ) := by positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw0_le hpe
  have hnum : (1 - p) * epochWeightRaw m p (c + 1) +
      p * Real.exp (1 / 2 : ℝ) * epochWeightRaw m p 0 ≤
      (1 - p) * epochWeightRaw m p (c + 1) + p * Real.exp (1 / 2 : ℝ) := by
    linarith
  calc (1 - p) * epochWeightRaw m p (c + 1) / epochWeightRaw m p 0 + p * Real.exp (1 / 2 : ℝ)
      = ((1 - p) * epochWeightRaw m p (c + 1) +
          p * Real.exp (1 / 2 : ℝ) * epochWeightRaw m p 0) / epochWeightRaw m p 0 := by
        field_simp [hw0_pos.ne']
    _ ≤ ((1 - p) * epochWeightRaw m p (c + 1) + p * Real.exp (1 / 2 : ℝ)) /
          epochWeightRaw m p 0 :=
        div_le_div_of_nonneg_right hnum hw0_pos.le

private lemma epochWeight_le_exp_half {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (c : ℕ) : epochWeight m p c ≤ Real.exp (1 / 2 : ℝ) := by
  have hw0_pos : 0 < epochWeightRaw m p 0 := epochWeightRaw_pos hp0 (by linarith) 0
  have hβ_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpow : (1 - p) ^ m ≤ (1 - p) ^ (m - c) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le m c)
  have h1 : 1 - (1 - Real.exp (-2 : ℝ)) * (1 - p) ^ (m - c) ≤
      1 - (1 - Real.exp (-2 : ℝ)) * (1 - p) ^ m := by
    nlinarith
  have hle : epochWeightRaw m p c ≤ epochWeightRaw m p 0 := by
    dsimp only [epochWeightRaw]
    simp only [Nat.sub_zero]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
  have hdiv : epochWeight m p c ≤ 1 := (div_le_one hw0_pos).mpr hle
  have h1_lt : (1 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
  exact hdiv.trans h1_lt

private lemma exp_neg_three_halves_le_epochWeight_self {p : ℝ} (hp0 : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    Real.exp (-(3 / 2 : ℝ)) ≤ epochWeight ⌊1 / (2 * p)⌋₊ p ⌊1 / (2 * p)⌋₊ := by
  set m := ⌊1 / (2 * p)⌋₊
  have hw0_pos : 0 < epochWeightRaw m p 0 := epochWeightRaw_pos hp0 (by linarith) 0
  have hw0_le : epochWeightRaw m p 0 ≤ 1 := epochWeightRaw_zero_le_one hp0 hp_half
  have hwm : epochWeightRaw m p m = Real.exp (-(3 / 2 : ℝ)) := by
    dsimp only [epochWeightRaw]
    rw [Nat.sub_self, pow_zero, mul_one, sub_sub_cancel, ← Real.exp_add]
    norm_num
  dsimp only [epochWeight]
  rw [hwm]
  exact le_div_iff₀ hw0_pos |>.mpr (by nlinarith [Real.exp_pos (-(3 / 2 : ℝ))])

/-- Discrete epoch state transition tracking `(lvl, minSub, freshCnt, slowCnt)`. -/
private def epochTransition (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (T m k : ℕ)
    (hprev : Fin k → Fin B → EuclideanSpace ℝ (Fin d))
    (reply : Fin B → EuclideanSpace ℝ (Fin d)) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (lvl, minSub, c, slowCnt) := st
  if T ≤ lvl then st
  else if isCompAtHistory alg τ k hprev &&
      decide (minSub ≤ (replayWorkerStates alg τ k hprev).2 (alg.worker k hprev)) then
    if lvl < batchMaxProg reply then
      (lvl + 1, k + 1, 0, slowCnt + if m ≤ c then 1 else 0)
    else (lvl, minSub, min (c + 1) m, slowCnt)
  else st

private lemma epochTransition_eq (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (T m k : ℕ)
    (hprev : Fin k → Fin B → EuclideanSpace ℝ (Fin d))
    (reply : Fin B → EuclideanSpace ℝ (Fin d)) (lvl minSub c slowCnt : ℕ) :
    epochTransition alg τ T m k hprev reply (lvl, minSub, c, slowCnt) =
      if T ≤ lvl then (lvl, minSub, c, slowCnt)
      else if isCompAtHistory alg τ k hprev &&
          decide (minSub ≤ (replayWorkerStates alg τ k hprev).2 (alg.worker k hprev)) then
        if lvl < batchMaxProg reply then
          (lvl + 1, k + 1, 0, slowCnt + if m ≤ c then 1 else 0)
        else (lvl, minSub, min (c + 1) m, slowCnt)
      else (lvl, minSub, c, slowCnt) := rfl

/-- Recursive discrete epoch state `(lvl, minSub, freshCnt, slowCnt)` along a prefix history. -/
private def epochState (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (T m : ℕ) :
    (k : ℕ) → (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (0, 0, 0, 0)
  | k + 1, h =>
    let hprev : Fin k → Fin B → EuclideanSpace ℝ (Fin d) := fun r ↦ h r.castSucc
    epochTransition alg τ T m k hprev (h (Fin.last k)) (epochState alg τ T m k hprev)

private lemma epochState_snoc (alg : ProtocolAlg d n B) (τ : Fin n → ℕ → ℝ) (T m k : ℕ)
    (hprev : Fin k → Fin B → EuclideanSpace ℝ (Fin d))
    (reply : Fin B → EuclideanSpace ℝ (Fin d)) :
    epochState alg τ T m (k + 1)
        (Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) hprev reply) =
      epochTransition alg τ T m k hprev reply (epochState alg τ T m k hprev) := by
  have hp : (fun r : Fin k ↦
      Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) hprev reply r.castSucc) = hprev :=
    funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) reply hprev r
  change epochTransition alg τ T m k _ _ (epochState alg τ T m k _) = _
  rw [hp, Fin.snoc_last]

private lemma measurable_epochState {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (τ : Fin n → ℕ → ℝ) (T m k : ℕ) : Measurable (epochState alg τ T m k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let hprev : (Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) →
        (Fin k → Fin B → EuclideanSpace ℝ (Fin d)) := fun h r ↦ h r.castSucc
    have hhprev : Measurable hprev :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.castSucc
    have hcomp : Measurable (fun h ↦ isCompAtHistory alg τ k (hprev h)) :=
      (measurable_isCompAtHistory halg τ k).comp hhprev
    have hsub : Measurable (fun h ↦
        (replayWorkerStates alg τ k (hprev h)).2 (alg.worker k (hprev h))) :=
      measurable_apply_fin'
        (fun i ↦ (measurable_replay_submitStep_all halg τ k i).2.2.2.comp hhprev)
        ((halg.measurable_worker k).comp hhprev)
    have hbp : Measurable (fun h : Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d) ↦
        batchMaxProg (h (Fin.last k))) :=
      measurable_batchMaxProg.comp (measurable_pi_apply (Fin.last k))
    have hst : Measurable (fun h ↦ epochState alg τ T m k (hprev h)) := ih.comp hhprev
    let comb : (Bool × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ)) → ℕ × ℕ × ℕ × ℕ :=
      fun ⟨comp, sub, bp, lvl, minSub, c, slowCnt⟩ ↦
        if T ≤ lvl then (lvl, minSub, c, slowCnt)
        else if comp && decide (minSub ≤ sub) then
          if lvl < bp then (lvl + 1, k + 1, 0, slowCnt + if m ≤ c then 1 else 0)
          else (lvl, minSub, min (c + 1) m, slowCnt)
        else (lvl, minSub, c, slowCnt)
    have hcomb : Measurable comb := measurable_of_countable comb
    have heq : epochState alg τ T m (k + 1) =
        fun h ↦ comb (isCompAtHistory alg τ k (hprev h),
          (replayWorkerStates alg τ k (hprev h)).2 (alg.worker k (hprev h)),
          batchMaxProg (h (Fin.last k)), epochState alg τ T m k (hprev h)) := rfl
    rw [heq]
    exact hcomb.comp (hcomp.prodMk (hsub.prodMk (hbp.prodMk hst)))

private lemma epochState_invariants [NeZero n] {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) (hzr : IsZeroRespecting alg)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsg_step : ∀ i x z, Optimization.zeroChainProg 0 (sg i x z) ≤
      Optimization.zeroChainProg 0 x + 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (T : ℕ) (ξ : ℕ → Fin n → ℝ) (k : ℕ) :
    let m := if 1 / 2 < p then 0 else ⌊1 / (2 * p)⌋₊
    let st := epochState alg τ T m k (protocolHistory alg τ sg ξ k)
    let lvl := st.1
    let minSub := st.2.1
    let c := st.2.2.1
    let slowCnt := st.2.2.2
    let Δ₀ := (1 / 12 : ℝ) * parallelBatchTime (fun i ↦ τ i 1) p⁻¹
    let freshSet := (Finset.range k).filter fun r ↦
      minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
        minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r
    lvl ≤ T ∧
    (lvl < T → histMaxProg (protocolHistory alg τ sg ξ k) = lvl) ∧
    (lvl = T → T ≤ histMaxProg (protocolHistory alg τ sg ξ k) ∧ c = 0) ∧
    c ≤ m ∧
    c ≤ freshSet.card ∧
    minSub ≤ k ∧
    (minSub = 0 → lvl = 0 ∧ slowCnt = 0) ∧
    (0 < minSub →
      histMaxProg (protocolHistory alg τ sg ξ (minSub - 1)) < lvl ∧
      (slowCnt : ℝ) * Δ₀ ≤ protocolQueryTime alg τ sg ξ (minSub - 1)) := by
  intro m
  set Δ₀ := (1 / 12 : ℝ) * parallelBatchTime (fun i ↦ τ i 1) p⁻¹
  induction k with
  | zero =>
    refine ⟨Nat.zero_le T, fun _ ↦ histMaxProg_zero _, fun hT ↦ ?_,
      Nat.zero_le m, Nat.zero_le _, le_rfl, fun _ ↦ ⟨rfl, rfl⟩, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
    have hT0 : T = 0 := hT.symm
    rw [hT0]
    exact ⟨Nat.zero_le _, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hlvl_le, hlvl_lt, hlvl_eq, hc_le, hc_card, hmin_le, hmin0, hminpos⟩
    set h_k := protocolHistory alg τ sg ξ k
    set st := epochState alg τ T m k h_k
    set lvl := st.1
    set minSub := st.2.1
    set c := st.2.2.1
    set slowCnt := st.2.2.2
    have hst_eq : st = (lvl, minSub, c, slowCnt) := rfl
    have hsnoc : protocolHistory alg τ sg ξ (k + 1) =
        Fin.snoc (α := fun _ ↦ Fin B → EuclideanSpace ℝ (Fin d)) h_k
          (protocolReply alg τ sg ξ k) := protocolHistory_snoc alg τ sg ξ k
    have hst_succ : epochState alg τ T m (k + 1) (protocolHistory alg τ sg ξ (k + 1)) =
        epochTransition alg τ T m k h_k (protocolReply alg τ sg ξ k) st := by
      rw [hsnoc, epochState_snoc]
    have hM_succ : histMaxProg (protocolHistory alg τ sg ξ (k + 1)) =
        max (histMaxProg h_k) (batchMaxProg (protocolReply alg τ sg ξ k)) := by
      rw [hsnoc, histMaxProg_snoc]
    have hfresh_sub : ∀ ms,
        (Finset.range k).filter (fun r ↦ ms ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
            ms ≤ protocolCompletedSubmitStep alg τ sg ξ r) ⊆
        (Finset.range (k + 1)).filter (fun r ↦ ms ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
            ms ≤ protocolCompletedSubmitStep alg τ sg ξ r) := fun ms r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hrk, hrest⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hrk)), hrest⟩
    by_cases hdone : T ≤ lvl
    · have htr : epochTransition alg τ T m k h_k (protocolReply alg τ sg ξ k) st = st := by
        rw [hst_eq, epochTransition_eq]; simp only [hdone, ↓reduceIte]
      rw [hst_succ, htr]
      refine ⟨hlvl_le, fun hlt ↦ by omega, fun heq ↦ ?_, hc_le,
        hc_card.trans (Finset.card_le_card (hfresh_sub minSub)), hmin_le.trans (Nat.le_succ k),
        hmin0, hminpos⟩
      have ⟨hT_M, hc0⟩ := hlvl_eq heq
      exact ⟨hT_M.trans (by rw [hM_succ]; exact le_max_left _ _), hc0⟩
    · have hlvl_lt_T : lvl < T := Nat.lt_of_not_ge hdone
      have hM_eq : histMaxProg h_k = lvl := hlvl_lt hlvl_lt_T
      by_cases hcomp : protocolIsCompletion alg τ sg ξ k = true
      · have hcomp' : isCompAtHistory alg τ k h_k = true := by
          rwa [← protocolIsCompletion_def]
        set sub := protocolCompletedSubmitStep alg τ sg ξ k
        have hsub_eq : (replayWorkerStates alg τ k h_k).2 (alg.worker k h_k) = sub := by
          dsimp only [sub]
          change (replayWorkerStates alg τ k (protocolHistory alg τ sg ξ k)).2
              (protocolWorker alg τ sg ξ k) = _
          simp only [protocolCompletedSubmitStep_eq, hcomp, ↓reduceIte, protocolWorkerSubmitStep_eq]
        have hreply_le : batchMaxProg (protocolReply alg τ sg ξ k) ≤
            histMaxProg (protocolHistory alg τ sg ξ sub) + 1 := by
          refine Finset.sup_le fun j _ ↦ ?_
          rw [protocolReply_eq, histReply_def]
          have hcomp_raw : isCompAtHistory alg τ k (protocolHistory alg τ sg ξ k) = true := hcomp'
          simp only [hcomp_raw, ↓reduceIte]
          split_ifs with hjb
          · refine (hsg_step _ _ _).trans (Nat.add_le_add_right ?_ 1)
            have hpt := coordProg_completedPoints_le_submit hzr τ sg ξ hcomp j
            simpa only [protocolCompletedPoints_def, hcomp, ↓reduceIte,
              protocolWorkerStates_def, protocolWorker_def] using hpt
          · simp [Optimization.zeroChainProg_zero_right le_rfl]
        have hsub_lt_k : sub < k := protocolCompletedSubmitStep_lt halg hτ sg ξ hcomp
        by_cases hfresh : minSub ≤ sub
        · have hcond : (isCompAtHistory alg τ k h_k &&
              decide (minSub ≤ (replayWorkerStates alg τ k h_k).2 (alg.worker k h_k))) = true := by
            simp [hcomp', hsub_eq, hfresh]
          have hreply_le_succ : batchMaxProg (protocolReply alg τ sg ξ k) ≤ lvl + 1 :=
            hreply_le.trans (Nat.add_le_add_right
              ((histMaxProg_protocolHistory_mono alg τ sg ξ hsub_lt_k.le).trans_eq hM_eq) 1)
          by_cases hadv : lvl < batchMaxProg (protocolReply alg τ sg ξ k)
          · have htr : epochTransition alg τ T m k h_k (protocolReply alg τ sg ξ k) st =
                (lvl + 1, k + 1, 0, slowCnt + if m ≤ c then 1 else 0) := by
              rw [hst_eq, epochTransition_eq]; simp only [hdone, hcond, hadv, ↓reduceIte]
            have hM_new : histMaxProg (protocolHistory alg τ sg ξ (k + 1)) = lvl + 1 := by
              rw [hM_succ, hM_eq]
              omega
            rw [hst_succ, htr]
            refine ⟨by omega, fun _ ↦ hM_new, fun heq ↦ ⟨by omega, rfl⟩,
              Nat.zero_le m, Nat.zero_le _, le_rfl, fun h0 ↦ absurd h0 (Nat.succ_ne_zero k),
              fun _ ↦ ?_⟩
            simp only [Nat.add_sub_cancel]
            refine ⟨by change histMaxProg h_k < lvl + 1; omega, ?_⟩
            split_ifs with hmc
            · have hΔ_step : (slowCnt : ℝ) * Δ₀ + Δ₀ ≤ protocolQueryTime alg τ sg ξ k := by
                have hcard_ins : m + 1 ≤ ((insert k ((Finset.range k).filter fun r ↦
                    minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                      minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r))).card := by
                  have hnot : k ∉ (Finset.range k).filter fun r ↦
                      minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                        minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r := by simp
                  rw [Finset.card_insert_of_notMem hnot]; omega
                by_cases hms0 : minSub = 0
                · have hsc0 : slowCnt = 0 := (hmin0 hms0).2
                  rw [hsc0, Nat.cast_zero, zero_mul, zero_add]
                  have hsub_tot : insert k ((Finset.range k).filter fun r ↦
                      minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                        minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r) ⊆
                      (Finset.range (k + 1)).filter fun r ↦
                        protocolIsCompletion alg τ sg ξ r = true ∧
                          protocolQueryTime alg τ sg ξ r ≤ protocolQueryTime alg τ sg ξ k := by
                    intro r hr
                    rcases Finset.mem_insert.mp hr with rfl | hr'
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
                        hcomp, le_rfl⟩
                    · rcases Finset.mem_filter.mp hr' with ⟨hrk, _, hrc, _⟩
                      have hrk' := Finset.mem_range.mp hrk
                      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrc,
                        protocolQueryTime_mono_of_le halg τ sg ξ hrk'.le⟩
                  have hbud : m + 1 ≤ completedSampleBudget (fun i ↦ τ i 1)
                      (protocolQueryTime alg τ sg ξ k) :=
                    hcard_ins.trans ((Finset.card_le_card hsub_tot).trans
                      (card_total_completions_range_le halg hτ sg ξ _ (k + 1)))
                  refine parallelBatchTime_inv_le_of_completedSampleBudget_epoch
                    hτ.unitTime_pos hτ.unitTime_mono hp0 hp1
                    (halg.queryTime_nonneg k (protocolHistory alg τ sg ξ k)) ?_
                  by_cases hp_gt : 1 / 2 < p
                  · left; exact ⟨hp_gt, by omega⟩
                  · right
                    have hm_eq : m = ⌊1 / (2 * p)⌋₊ := by simp only [m, hp_gt, ↓reduceIte]
                    exact ⟨not_lt.mp hp_gt, by rwa [← hm_eq]⟩
                · have hms_pos : 0 < minSub := Nat.pos_of_ne_zero hms0
                  set k₀ := minSub - 1
                  have hprev_t := (hminpos hms_pos).2
                  have hk₀_le_k : k₀ ≤ k := by omega
                  have hqt_le : protocolQueryTime alg τ sg ξ k₀ ≤
                      protocolQueryTime alg τ sg ξ k :=
                    protocolQueryTime_mono_of_le halg τ sg ξ hk₀_le_k
                  set Δt := protocolQueryTime alg τ sg ξ k - protocolQueryTime alg τ sg ξ k₀
                  have hΔt_nn : 0 ≤ Δt := sub_nonneg.mpr hqt_le
                  have hpost := card_post_completions_le halg hτ sg ξ k₀ Δt
                  have hsub_post : ((insert k ((Finset.range k).filter fun r ↦
                      minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                        minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r) : Finset ℕ) : Set ℕ) ⊆
                      {r : ℕ | k₀ < r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                        k₀ < protocolCompletedSubmitStep alg τ sg ξ r ∧
                        protocolQueryTime alg τ sg ξ r ≤
                          protocolQueryTime alg τ sg ξ k₀ + Δt} := by
                    intro r hr
                    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter,
                      Finset.mem_range] at hr
                    rcases hr with rfl | ⟨hrk, hminr, hrc, hminsub⟩
                    · exact ⟨by omega, hcomp, by omega, by dsimp [Δt]; linarith⟩
                    · exact ⟨by omega, hrc, by omega, by
                        dsimp [Δt]
                        linarith [protocolQueryTime_mono_of_le halg τ sg ξ hrk.le]⟩
                  have hbud : m + 1 ≤ completedSampleBudget (fun i ↦ τ i 1) Δt := by
                    have hnc := Set.ncard_le_ncard hsub_post hpost.1
                    rw [Set.ncard_coe_finset] at hnc
                    exact hcard_ins.trans (hnc.trans hpost.2)
                  have hΔ0_le : Δ₀ ≤ Δt := by
                    refine parallelBatchTime_inv_le_of_completedSampleBudget_epoch
                      hτ.unitTime_pos hτ.unitTime_mono hp0 hp1 hΔt_nn ?_
                    by_cases hp_gt : 1 / 2 < p
                    · left; exact ⟨hp_gt, by omega⟩
                    · right
                      have hm_eq : m = ⌊1 / (2 * p)⌋₊ := by simp only [m, hp_gt, ↓reduceIte]
                      exact ⟨not_lt.mp hp_gt, by rwa [← hm_eq]⟩
                  dsimp only [Δt] at hΔ0_le
                  linarith
              push_cast; linarith
            · by_cases hms0 : minSub = 0
              · have hsc0 : slowCnt = 0 := (hmin0 hms0).2
                rw [hsc0, add_zero, Nat.cast_zero, zero_mul]
                exact halg.queryTime_nonneg k (protocolHistory alg τ sg ξ k)
              · have hprev_t := (hminpos (Nat.pos_of_ne_zero hms0)).2
                have hqt_le := protocolQueryTime_mono_of_le halg τ sg ξ
                  (show minSub - 1 ≤ k by omega)
                rw [add_zero]; linarith
          · have htr : epochTransition alg τ T m k h_k (protocolReply alg τ sg ξ k) st =
                (lvl, minSub, min (c + 1) m, slowCnt) := by
              rw [hst_eq, epochTransition_eq]; simp only [hdone, hcond, hadv, ↓reduceIte]
            have hM_same : histMaxProg (protocolHistory alg τ sg ξ (k + 1)) = lvl := by
              rw [hM_succ, hM_eq]; omega
            rw [hst_succ, htr]
            have hins : insert k ((Finset.range k).filter fun r ↦
                minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                  minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r) ⊆
                (Finset.range (k + 1)).filter fun r ↦
                  minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                    minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r := by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
                  hmin_le, hcomp, hfresh⟩
              · exact hfresh_sub minSub hr'
            have hnot : k ∉ (Finset.range k).filter fun r ↦
                minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                  minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r := by simp
            have hcard_new : min (c + 1) m ≤ ((Finset.range (k + 1)).filter fun r ↦
                minSub ≤ r ∧ protocolIsCompletion alg τ sg ξ r = true ∧
                  minSub ≤ protocolCompletedSubmitStep alg τ sg ξ r).card := by
              have h1 :=
                (Finset.card_insert_of_notMem hnot).symm.trans_le (Finset.card_le_card hins)
              exact (Nat.min_le_left _ _).trans (by omega)
            refine ⟨hlvl_le, fun _ ↦ hM_same, fun heq ↦ by omega, Nat.min_le_right _ _,
              hcard_new, hmin_le.trans (Nat.le_succ k), hmin0, hminpos⟩
        · have hcond : (isCompAtHistory alg τ k h_k &&
              decide (minSub ≤ (replayWorkerStates alg τ k h_k).2 (alg.worker k h_k))) = false := by
            simp [hcomp', hsub_eq, hfresh]
          have htr : epochTransition alg τ T m k h_k (protocolReply alg τ sg ξ k) st = st := by
            rw [hst_eq, epochTransition_eq]
            simp only [hdone, hcond, ↓reduceIte, Bool.false_eq_true]
          have hms_pos : 0 < minSub := by omega
          have hsub_le_prev : sub ≤ minSub - 1 := by omega
          have hM_sub_lt : histMaxProg (protocolHistory alg τ sg ξ sub) < lvl :=
            lt_of_le_of_lt (histMaxProg_protocolHistory_mono alg τ sg ξ hsub_le_prev)
              (hminpos hms_pos).1
          have hM_same : histMaxProg (protocolHistory alg τ sg ξ (k + 1)) = lvl := by
            rw [hM_succ, hM_eq]; omega
          rw [hst_succ, htr]
          exact ⟨hlvl_le, fun _ ↦ hM_same, fun heq ↦ by omega, hc_le,
            hc_card.trans (Finset.card_le_card (hfresh_sub minSub)),
            hmin_le.trans (Nat.le_succ k), hmin0, hminpos⟩
      · have hcompf := Bool.eq_false_iff.mpr hcomp
        have hcompf' : isCompAtHistory alg τ k h_k = false := by
          rwa [← protocolIsCompletion_def]
        have htr : epochTransition alg τ T m k h_k (protocolReply alg τ sg ξ k) st = st := by
          rw [hst_eq, epochTransition_eq]
          simp only [hdone, hcompf', ↓reduceIte, Bool.false_and, Bool.false_eq_true]
        have hrep0 : protocolReply alg τ sg ξ k = 0 :=
          protocolReply_eq_zero_of_not_completion alg τ sg ξ hcompf
        have hM_same : histMaxProg (protocolHistory alg τ sg ξ (k + 1)) = lvl := by
          rw [hM_succ, hM_eq, hrep0, batchMaxProg_zero, max_eq_left (Nat.zero_le _)]
        rw [hst_succ, htr]
        exact ⟨hlvl_le, fun _ ↦ hM_same, fun heq ↦ by omega, hc_le,
          hc_card.trans (Finset.card_le_card (hfresh_sub minSub)),
          hmin_le.trans (Nat.le_succ k), hmin0, hminpos⟩

private lemma lintegral_epochPotential_le_one [NeZero n] {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    (hzr : IsZeroRespecting alg)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsg_meas : ∀ i, StronglyMeasurable (Function.uncurry (sg i)))
    (hsg_step : ∀ i x z, Optimization.zeroChainProg 0 (sg i x z) ≤
      Optimization.zeroChainProg 0 x + 1)
    (hsg_zero : ∀ i x, Optimization.zeroChainProg 0 (sg i x 0) ≤ Optimization.zeroChainProg 0 x)
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (T K : ℕ) :
    let m := ⌊1 / (2 * p)⌋₊
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
      Optimization.zeroChainBernoulliMeasure p
    ∫⁻ ξ, ENNReal.ofReal
      (epochPotential m p (epochState alg τ T m K (protocolHistory alg τ sg ξ K))) ∂P ≤ 1 := by
  intro m P
  have hp1 : p ≤ 1 := by linarith
  have : IsProbabilityMeasure (Optimization.zeroChainBernoulliMeasure p) :=
    Optimization.isProbabilityMeasure_zeroChainBernoulliMeasure hp0.le hp1
  induction K with
  | zero =>
    have h0 : ∀ ξ, epochPotential m p
        (epochState alg τ T m 0 (protocolHistory alg τ sg ξ 0)) = 1 := fun ξ ↦ by
      dsimp only [epochState, epochPotential]
      rw [epochWeight_zero hp0 hp1]; norm_num
    simp_rw [h0, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul, le_rfl]
  | succ k ih =>
    let Φ : (Fin (k + 1) → Fin B → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun h ↦ ENNReal.ofReal (epochPotential m p (epochState alg τ T m (k + 1) h))
    have hΦ_meas : Measurable Φ :=
      (ENNReal.continuous_ofReal.measurable.comp (measurable_of_countable _)).comp
        (measurable_epochState halg τ T m (k + 1))
    rw [show (∫⁻ ξ, ENNReal.ofReal (epochPotential m p
          (epochState alg τ T m (k + 1) (protocolHistory alg τ sg ξ (k + 1)))) ∂P) =
        ∫⁻ ξ, Φ (protocolHistory alg τ sg ξ (k + 1)) ∂P from rfl,
      lintegral_protocolHistory_succ halg τ hsg_meas (Optimization.zeroChainBernoulliMeasure p)
        k hΦ_meas]
    refine (lintegral_mono fun ξ ↦ ?_).trans ih
    set h_k := protocolHistory alg τ sg ξ k
    set st := epochState alg τ T m k h_k
    have hinv := epochState_invariants halg hτ hzr hsg_step hp0 hp1 T ξ k
    have hm_if : (if 1 / 2 < p then 0 else ⌊1 / (2 * p)⌋₊) = m := by
      simp only [m, not_lt.mpr hp_half, ↓reduceIte]
    simp only [hm_if] at hinv
    rcases hinv with ⟨_, hlvl_lt, _, hc_le, _, _, _, _⟩
    have hbern : ∀ g : ℝ → ℝ≥0∞,
        ∫⁻ z, g z ∂Optimization.zeroChainBernoulliMeasure p =
          ENNReal.ofReal (1 - p) * g 0 + ENNReal.ofReal p * g 1 := fun g ↦ by
      rw [Optimization.zeroChainBernoulliMeasure_def, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
        smul_eq_mul, smul_eq_mul]
    rw [hbern]
    dsimp only [Φ]
    simp_rw [epochState_snoc]
    set v0 := epochPotential m p (epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 0) st)
    set v1 := epochPotential m p (epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 1) st)
    have hv0_nn : 0 ≤ v0 := epochPotential_nonneg hp0 hp1 _
    have hv1_nn : 0 ≤ v1 := epochPotential_nonneg hp0 hp1 _
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hp0.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) hv0_nn) (mul_nonneg hp0.le hv1_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    set lvl := st.1; set minSub := st.2.1; set c := st.2.2.1; set slowCnt := st.2.2.2
    have hst_eq : st = (lvl, minSub, c, slowCnt) := rfl
    by_cases hdone : T ≤ lvl
    · have ht0 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 0) st = st := by
        rw [hst_eq, epochTransition_eq]; simp only [hdone, ↓reduceIte]
      have ht1 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 1) st = st := by
        rw [hst_eq, epochTransition_eq]; simp only [hdone, ↓reduceIte]
      dsimp only [v0, v1]; rw [ht0, ht1]; ring_nf; exact le_rfl
    · have hlvl_lt_T : lvl < T := Nat.lt_of_not_ge hdone
      have hM_eq : histMaxProg h_k = lvl := hlvl_lt hlvl_lt_T
      by_cases hcond : (isCompAtHistory alg τ k h_k &&
          decide (minSub ≤ (replayWorkerStates alg τ k h_k).2 (alg.worker k h_k))) = true
      · have hcomp : isCompAtHistory alg τ k h_k = true := (Bool.and_eq_true _ _ ▸ hcond).1
        have hcomp_p : protocolIsCompletion alg τ sg ξ k = true := by
          rwa [protocolIsCompletion_def]
        have hsub_lt : protocolCompletedSubmitStep alg τ sg ξ k < k :=
          protocolCompletedSubmitStep_lt halg hτ sg ξ hcomp_p
        have hbp0_le : batchMaxProg (histReply alg τ sg k h_k 0) ≤ lvl := by
          refine Finset.sup_le fun j _ ↦ ?_
          rw [histReply_def]
          simp only [hcomp, ↓reduceIte]
          split_ifs with hjb
          · refine (hsg_zero _ _).trans ?_
            have hpt := coordProg_completedPoints_le_submit hzr τ sg ξ hcomp_p j
            have hpt' : Optimization.zeroChainProg 0
                (((replayWorkerStates alg τ k h_k).1 (alg.worker k h_k)).queryPoints j) ≤
                histMaxProg (protocolHistory alg τ sg ξ
                  (protocolCompletedSubmitStep alg τ sg ξ k)) := by
              simpa only [protocolCompletedPoints_def, hcomp_p, ↓reduceIte,
                protocolWorkerStates_def, protocolWorker_def] using hpt
            exact hpt'.trans
              ((histMaxProg_protocolHistory_mono alg τ sg ξ hsub_lt.le).trans_eq hM_eq)
          · simp [Optimization.zeroChainProg_zero_right le_rfl]
        have hno0 : ¬ lvl < batchMaxProg (histReply alg τ sg k h_k 0) := not_lt.mpr hbp0_le
        have ht0 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 0) st =
            (lvl, minSub, min (c + 1) m, slowCnt) := by
          rw [hst_eq, epochTransition_eq]; simp only [hdone, hcond, hno0, ↓reduceIte]
        set Ebase := Real.exp ((lvl : ℝ) / 2 - 2 * (slowCnt : ℝ))
        have hEbase_pos : 0 < Ebase := Real.exp_pos _
        by_cases hcm : c < m
        · have hmin_eq : min (c + 1) m = c + 1 := Nat.min_eq_left hcm
          have hv0_eq : v0 = Ebase * epochWeight m p (c + 1) := by
            dsimp only [v0]; rw [ht0, hmin_eq]; rfl
          have hv1_le : v1 ≤ Ebase * Real.exp (1 / 2 : ℝ) := by
            dsimp only [v1]
            by_cases h1 : lvl < batchMaxProg (histReply alg τ sg k h_k 1)
            · have hmc : ¬ m ≤ c := not_le.mpr hcm
              have ht1 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 1) st =
                  (lvl + 1, k + 1, 0, slowCnt) := by
                rw [hst_eq, epochTransition_eq]
                simp only [hdone, hcond, h1, hmc, ↓reduceIte, add_zero]
              rw [ht1]
              dsimp only [epochPotential]
              rw [epochWeight_zero hp0 hp1, mul_one]
              have hexp : Real.exp (((lvl + 1 : ℕ) : ℝ) / 2 - 2 * (slowCnt : ℝ)) =
                  Ebase * Real.exp (1 / 2 : ℝ) := by
                push_cast; rw [← Real.exp_add]; congr 1; ring
              rw [hexp]
            · have ht1 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 1) st =
                  (lvl, minSub, min (c + 1) m, slowCnt) := by
                rw [hst_eq, epochTransition_eq]; simp only [hdone, hcond, h1, ↓reduceIte]
              rw [ht1]
              dsimp only [epochPotential]
              exact mul_le_mul_of_nonneg_left (epochWeight_le_exp_half hp0 hp_half _) hEbase_pos.le
          have hstep := epochWeight_step_lt hp0 hp_half hcm
          have hpot_eq : epochPotential m p st = Ebase * epochWeight m p c := rfl
          rw [hpot_eq, hv0_eq]
          nlinarith
        · have hceqm : c = m := le_antisymm hc_le (not_lt.mp hcm)
          have hmin_eq : min (c + 1) m = m := Nat.min_eq_right (by omega)
          have hpot_eq : epochPotential m p st = Ebase * epochWeight m p m := by
            change Ebase * epochWeight m p c = _
            rw [hceqm]
          have hv0_eq : v0 = epochPotential m p st := by
            dsimp only [v0]; rw [ht0, hmin_eq, hpot_eq]; rfl
          have hv1_le : v1 ≤ epochPotential m p st := by
            dsimp only [v1]
            by_cases h1 : lvl < batchMaxProg (histReply alg τ sg k h_k 1)
            · have hmc : m ≤ c := le_of_eq hceqm.symm
              have ht1 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 1) st =
                  (lvl + 1, k + 1, 0, slowCnt + 1) := by
                rw [hst_eq, epochTransition_eq]; simp only [hdone, hcond, h1, hmc, ↓reduceIte]
              rw [ht1, hpot_eq]
              dsimp only [epochPotential]
              rw [epochWeight_zero hp0 hp1, mul_one]
              have hexp : Real.exp (((lvl + 1 : ℕ) : ℝ) / 2 - 2 * ((slowCnt + 1 : ℕ) : ℝ)) =
                  Ebase * Real.exp (-(3 / 2 : ℝ)) := by
                push_cast; rw [← Real.exp_add]; congr 1; ring
              rw [hexp]
              exact mul_le_mul_of_nonneg_left
                (exp_neg_three_halves_le_epochWeight_self hp0 hp_half) hEbase_pos.le
            · have ht1 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 1) st =
                  (lvl, minSub, min (c + 1) m, slowCnt) := by
                rw [hst_eq, epochTransition_eq]; simp only [hdone, hcond, h1, ↓reduceIte]
              rw [ht1, hmin_eq, hpot_eq]; rfl
          nlinarith
      · have hcondf := Bool.eq_false_iff.mpr hcond
        have ht0 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 0) st = st := by
          rw [hst_eq, epochTransition_eq]
          simp only [hdone, hcondf, ↓reduceIte, Bool.false_eq_true]
        have ht1 : epochTransition alg τ T m k h_k (histReply alg τ sg k h_k 1) st = st := by
          rw [hst_eq, epochTransition_eq]
          simp only [hdone, hcondf, ↓reduceIte, Bool.false_eq_true]
        dsimp only [v0, v1]; rw [ht0, ht1]; ring_nf; exact le_rfl

private theorem prob_exists_completedPoint_coordProg_ge_le_general [NeZero n]
    {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg) (hzr : IsZeroRespecting alg)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ)
    {sg : Fin n → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsg_meas : ∀ i, StronglyMeasurable (Function.uncurry (sg i)))
    (hsg_step : ∀ i x z, Optimization.zeroChainProg 0 (sg i x z) ≤
      Optimization.zeroChainProg 0 x + 1)
    (hsg_zero : ∀ i x, Optimization.zeroChainProg 0 (sg i x 0) ≤ Optimization.zeroChainProg 0 x)
    {p δ t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht0 : 0 ≤ t)
    (T : ℕ)
    (ht : t ≤ (1 / 24 : ℝ) * ((T : ℝ) / 2 - Real.log (1 / δ)) *
      parallelBatchTime (fun i ↦ τ i 1) (1 / p)) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
        Optimization.zeroChainBernoulliMeasure p)
      {ξ | ∃ k : ℕ, ∃ j : Fin B,
        (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
          T ≤ Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)} ≤
      ENNReal.ofReal δ := by
  let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
    Optimization.zeroChainBernoulliMeasure p
  have : IsProbabilityMeasure (Optimization.zeroChainBernoulliMeasure p) :=
    Optimization.isProbabilityMeasure_zeroChainBernoulliMeasure hp0.le hp1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hT_pos_time : 0 < parallelBatchTime (fun i ↦ τ i 1) p⁻¹ :=
    parallelBatchTime_pos hτ.unitTime_pos (inv_nonneg.mpr hp0.le)
  have ht' : t ≤ (1 / 24 : ℝ) * ((T : ℝ) / 2 - Real.log (1 / δ)) *
      parallelBatchTime (fun i ↦ τ i 1) p⁻¹ := by
    simpa [one_div] using ht
  have hT_ne_zero : 0 < T := by
    by_contra h0; push Not at h0
    have hT0 : T = 0 := Nat.eq_zero_of_le_zero h0
    rw [hT0, Nat.cast_zero, zero_div, zero_sub] at ht'
    nlinarith
  set Δ₀ := (1 / 12 : ℝ) * parallelBatchTime (fun i ↦ τ i 1) p⁻¹
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  let E : ℕ → Set (ℕ → Fin n → ℝ) := fun K ↦
    {ξ | ∃ k < K, ∃ j : Fin B,
      (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
        T ≤ Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)}
  have hUnion : {ξ | ∃ k : ℕ, ∃ j : Fin B,
      (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
        T ≤ Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)} =
          ⋃ K : ℕ, E K := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨k, j, hmem, hp⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, j, hmem, hp⟩,
      fun ⟨_, k, _, j, hmem, hp⟩ ↦ ⟨k, j, hmem, hp⟩⟩
  have hMono : Monotone E := fun K₁ K₂ h12 ξ ⟨k, hk, j, hmem, hp⟩ ↦
    ⟨k, lt_of_lt_of_le hk h12, j, hmem, hp⟩
  rw [hUnion, hMono.measure_iUnion]
  refine iSup_le fun K ↦ ?_
  have hreach_props : ∀ ξ ∈ E K,
      let m := if 1 / 2 < p then 0 else ⌊1 / (2 * p)⌋₊
      let st := epochState alg τ T m K (protocolHistory alg τ sg ξ K)
      st.1 = T ∧ st.2.2.1 = 0 ∧ (st.2.2.2 : ℝ) * Δ₀ ≤ t := by
    intro ξ ⟨k, hkK, j, hkj, hprog⟩
    dsimp only
    have hinv := epochState_invariants halg hτ hzr hsg_step hp0 hp1 T ξ K
    dsimp only at hinv
    set st := epochState alg τ T (if 1 / 2 < p then 0 else ⌊1 / (2 * p)⌋₊) K
      (protocolHistory alg τ sg ξ K)
    rcases hinv with ⟨hlvl_le, hlvl_lt, hlvl_eq, _, _, hmin_le, hmin0, hminpos⟩
    set sub := protocolCompletedSubmitStep alg τ sg ξ k
    have hsub_lt_k : sub < k := protocolCompletedSubmitStep_lt halg hτ sg ξ hkj.1
    have hT_le_Msub : T ≤ histMaxProg (protocolHistory alg τ sg ξ sub) :=
      hprog.trans (coordProg_completedPoints_le_submit hzr τ sg ξ hkj.1 j)
    have hT_le_MK : T ≤ histMaxProg (protocolHistory alg τ sg ξ K) :=
      hT_le_Msub.trans (histMaxProg_protocolHistory_mono alg τ sg ξ (by omega))
    have hlvl_T : st.1 = T := by
      by_contra hne
      have hMeq : histMaxProg (protocolHistory alg τ sg ξ K) = st.1 :=
        hlvl_lt (lt_of_le_of_ne hlvl_le hne)
      omega
    have hc0 : st.2.2.1 = 0 := (hlvl_eq hlvl_T).2
    have hms_pos : 0 < st.2.1 := by
      by_contra h0; push Not at h0
      have := (hmin0 (Nat.eq_zero_of_le_zero h0)).1
      omega
    obtain ⟨hM_prev_lt, hslow_le⟩ := hminpos hms_pos
    have hprev_lt_sub : st.2.1 - 1 < sub := by
      by_contra hle; push Not at hle
      have hM_le : histMaxProg (protocolHistory alg τ sg ξ sub) ≤
          histMaxProg (protocolHistory alg τ sg ξ (st.2.1 - 1)) :=
        histMaxProg_protocolHistory_mono alg τ sg ξ hle
      omega
    have hqt_le : protocolQueryTime alg τ sg ξ (st.2.1 - 1) ≤ t :=
      (protocolQueryTime_mono_of_le halg τ sg ξ (by omega)).trans hkj.2.1
    exact ⟨hlvl_T, hc0, hslow_le.trans hqt_le⟩
  by_cases hp_gt : 1 / 2 < p
  · suffices hemp : E K = ∅ by simp [hemp]
    ext ξ; simp only [Set.mem_empty_iff_false, iff_false]
    intro hξ
    have hpr := hreach_props ξ hξ
    simp only [hp_gt, ↓reduceIte] at hpr
    have hslow_eq : ∀ r, (epochState alg τ T 0 r (protocolHistory alg τ sg ξ r)).2.2.2 =
        (epochState alg τ T 0 r (protocolHistory alg τ sg ξ r)).1 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [protocolHistory_snoc, epochState_snoc]
        dsimp only [epochTransition]
        split_ifs
        · exact ihr
        · exact congrArg (· + 1) ihr
        · omega
        · exact ihr
        · exact ihr
    have hscT : (epochState alg τ T 0 K (protocolHistory alg τ sg ξ K)).2.2.2 = T := by
      rw [hslow_eq K, hpr.1]
    have hTΔ : (T : ℝ) * Δ₀ ≤ t := by simpa [hscT] using hpr.2.2
    have ht_rew : t ≤ ((T : ℝ) / 4 - (1 / 2 : ℝ) * Real.log (1 / δ)) * Δ₀ := by
      dsimp only [Δ₀]; linarith
    nlinarith
  · have hp_half : p ≤ 1 / 2 := not_lt.mp hp_gt
    set m := ⌊1 / (2 * p)⌋₊
    let f : (ℕ → Fin n → ℝ) → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (epochPotential m p (epochState alg τ T m K (protocolHistory alg τ sg ξ K)))
    have hf_meas : Measurable f :=
      (ENNReal.continuous_ofReal.measurable.comp (measurable_of_countable _)).comp
        ((measurable_epochState halg τ T m K).comp
          (measurable_protocolHistory halg τ hsg_meas K))
    have hsub : E K ⊆ {ξ | ENNReal.ofReal (1 / δ) ≤ f ξ} := by
      intro ξ hξ
      have hpr := hreach_props ξ hξ
      simp only [hp_gt, ↓reduceIte] at hpr
      rcases hpr with ⟨hlvl, hc0, hslow⟩
      change ENNReal.ofReal (1 / δ) ≤ f ξ
      dsimp only [f, epochPotential]
      rw [hlvl, hc0, epochWeight_zero hp0 hp1, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2slow : 2 * ((epochState alg τ T m K (protocolHistory alg τ sg ξ K)).2.2.2 : ℝ) ≤
          (T : ℝ) / 2 - Real.log (1 / δ) := by
        have ht_rew : t ≤ (1 / 2 : ℝ) * ((T : ℝ) / 2 - Real.log (1 / δ)) * Δ₀ := by
          dsimp only [Δ₀]; linarith
        nlinarith
      calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (div_pos one_pos hδ0)).symm
        _ ≤ Real.exp ((T : ℝ) / 2 -
              2 * ((epochState alg τ T m K (protocolHistory alg τ sg ξ K)).2.2.2 : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
    have hmarkov :=
      mul_meas_ge_le_lintegral₀ (μ := P) hf_meas.aemeasurable (ENNReal.ofReal (1 / δ))
    have hle1 : ENNReal.ofReal (1 / δ) * P (E K) ≤ 1 :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        (hmarkov.trans (lintegral_epochPotential_le_one halg hτ hzr hsg_meas hsg_step hsg_zero
          hp0 hp_half T K))
    have hinv_ne0 : ENNReal.ofReal (1 / δ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos one_pos hδ0)).ne'
    have hinv_top : ENNReal.ofReal (1 / δ) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc P (E K)
        = (ENNReal.ofReal (1 / δ))⁻¹ * (ENNReal.ofReal (1 / δ) * P (E K)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hinv_ne0 hinv_top, one_mul]
      _ ≤ (ENNReal.ofReal (1 / δ))⁻¹ * 1 := mul_le_mul_right hle1 _
      _ = ENNReal.ofReal δ := by
          rw [mul_one, ← ENNReal.ofReal_inv_of_pos (div_pos one_pos hδ0), one_div, inv_inv]

/-- Repaired time-complexity tail bound for zero-respecting algorithms interacting with the
rescaled smoothed Bernoulli-`p` zero-chain oracle under variable-batch asynchronous workers. -/
theorem prob_exists_completedPoint_coordProg_ge_le {d n B : ℕ} [NeZero n]
    {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε δ t : ℝ}
    (_hB : 1 ≤ B) (hτ : IsBatchTimeModel τ) (hLbar : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε)
    (hTd : chainDim Δ Lbar σ ε ≤ d) {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (hzr : IsZeroRespecting alg)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht0 : 0 ≤ t)
    (ht : t ≤ (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - Real.log (1 / δ)) *
      parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε)) :
    let sg := fun _ : Fin n ↦
      rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε) (chainProb σ ε)
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
        Optimization.zeroChainBernoulliMeasure (chainProb σ ε))
      {ξ | ∃ k : ℕ, ∃ j : Fin B,
        (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
          chainDim Δ Lbar σ ε ≤
            Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)} ≤
      ENNReal.ofReal δ := by
  have hp0 : 0 < chainProb σ ε := chainProb_pos hσ hε
  have hp1 : chainProb σ ε ≤ 1 := chainProb_le_one σ ε
  have hlam : 0 < chainLambda Lbar σ ε := chainLambda_pos hLbar hσ hε
  have ho := inOracleClass_rescaledChain _hB hτ hLbar hσ hε hTd
  exact prob_exists_completedPoint_coordProg_ge_le_general halg hzr hτ
    (fun i ↦ (ho.2.2.1 i).stronglyMeasurable_uncurry)
    (fun _ x z ↦ coordProg_rescaledChainStochGrad_le hTd hlam x z)
    (fun _ x ↦ coordProg_rescaledChainStochGrad_zero_le hTd hlam x)
    hp0 hp1 hδ0 hδ1 ht0 (chainDim Δ Lbar σ ε) ht

end EpochSupermartingale

end Papers.arxiv_2605_08871
