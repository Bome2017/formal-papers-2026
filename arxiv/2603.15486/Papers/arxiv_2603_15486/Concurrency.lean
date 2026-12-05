module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dortmann, Markus Vieth, Bertil Schmidt,
   "Cuckoo-GPU: Accelerating Cuckoo Filters on Modern GPUs", arXiv:2603.15486,
   https://arxiv.org/abs/2603.15486. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15486.Defs
public import Papers.arxiv_2603_15486.SWAR
public import Papers.arxiv_2603_15486.Operations
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Lock-Free Atomic-CAS Concurrency, Progress, and Torn-Read Analysis

Formalizes the concurrent lock-free architecture of *Cuckoo-GPU* (`arXiv:2603.15486`,
Sections 1, 4.1, and 4.3–4.6.1) on top of `Cslib.Distributed.ConcurrentObjects.ProgressSystem`:

- **Atomic word Compare-And-Swap (`atomicCAS`, `main.tex:331, 358, 470`)**: exact specification
  of hardware 64-bit word CAS used by Algorithms 1 and 3.
- **Lock-free concurrent transition system (`cuckooProgressSystem`)**: models arbitrarily
  interleaved GPU threads `P` concurrently executing `TryInsert` (Algorithm 1, `main.tex:347-367`)
  and `TryRemove` (Algorithm 3, `main.tex:457-480`) with SWAR lane selection, atomic CAS commit,
  and reload-on-CAS-failure retry loops (`main.tex:362, 475`).
- **Lock-freedom (`cuckooProgressSystem_isLockFree`) & obstruction-freedom**: proves
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsLockFree` for any finite set of GPU
  threads `[Finite P]`, using a strict per-thread termination measure under frozen memory.
- **Concurrent multiset conservation (`cuckooProgressSystem_multiset_conservation`)**: proves
  across every reachable interleaving that committed atomic CAS insertions and removals conserve
  `filterItemMultiset` exactly.
- **BFS two-step concurrent rollback (`bfsConcurrentRollback_safety`, Section 4.6.1,
  `main.tex:492-495`)**: proves that when a concurrent thread modifies the source slot before Step 2
  CAS, the CAS fails and rollback removes the speculative duplicate cleanly.
- **Non-atomic query torn-read hazard (`concurrent_query_false_negative_hazard`, Section 4.4,
  `main.tex:385`)**: constructs a concrete interleaved execution showing why non-atomic queries
  cannot execute concurrently with relocating insertions without risking false negatives.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_15486

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ## Atomic Word Compare-And-Swap (`AtomicCAS`) -/

/-- Hardware atomic word Compare-And-Swap (`main.tex:331, 358, 470`): if `cur = expected`,
atomically writes `desired` and returns `(desired, true)`; otherwise leaves `cur` unchanged and
returns `(cur, false)`. -/
@[expose] def atomicCAS {W : ℕ} (cur expected desired : BitVec W) : BitVec W × Bool :=
  if cur = expected then (desired, true) else (cur, false)

/-- `atomicCAS` succeeds iff `cur = expected`. -/
theorem atomicCAS_snd_eq_true_iff {W : ℕ} (cur expected desired : BitVec W) :
    (atomicCAS cur expected desired).2 = true ↔ cur = expected := by
  simp only [atomicCAS]
  split_ifs with h <;> simp [h]

/-- On CAS failure, memory is unchanged (`cur`). -/
theorem atomicCAS_fst_of_false {W : ℕ} {cur expected desired : BitVec W}
    (h : (atomicCAS cur expected desired).2 = false) :
    (atomicCAS cur expected desired).1 = cur := by
  by_cases heq : cur = expected
  · simp [atomicCAS, heq] at h
  · simp [atomicCAS, heq]

/-! ## Concurrent Lock-Free GPU State Machine (`ProgressSystem`) -/

/-- A single bucket-level concurrent lock-free operation executed by a GPU thread:
either `TryInsert` (Algorithm 1, `main.tex:347-367`) or `TryRemove`
(Algorithm 3, `main.tex:457-480`). -/
inductive ThreadOp (p : LayoutParams) (m : ℕ) : Type where
  /-- Attempt to insert non-zero `tag` into an empty slot of `bucket`. -/
  | tryInsert (bucket : Fin m) (tag : BitVec p.fpBits)
  /-- Attempt to remove `tag` from `bucket` by writing `0` (`EMPTY`). -/
  | tryRemove (bucket : Fin m) (tag : BitVec p.fpBits)
  deriving DecidableEq

namespace ThreadOp

/-- Target bucket of a thread operation. -/
@[expose] def bucket {p : LayoutParams} {m : ℕ} : ThreadOp p m → Fin m
  | .tryInsert b _ => b
  | .tryRemove b _ => b

/-- Target fingerprint tag of a thread operation. -/
@[expose] def tag {p : LayoutParams} {m : ℕ} : ThreadOp p m → BitVec p.fpBits
  | .tryInsert _ t => t
  | .tryRemove _ t => t

end ThreadOp

/-- Per-thread program counter for concurrent `TryInsert` / `TryRemove` execution. -/
inductive ThreadPhase (p : LayoutParams) (m : ℕ) : Type where
  /-- Thread has no pending operation. -/
  | idle
  /-- Thread is executing `op` at scan iteration `step`, with optional cached word `loaded`. -/
  | running (op : ThreadOp p m) (step : ℕ) (loaded : Option (BitVec p.wordBits))
  deriving DecidableEq

/-- Global configuration of the concurrent lock-free Cuckoo-GPU bucket filter across thread set
`P`, recording shared packed memory, per-thread phases, and committed CAS audit multisets. -/
@[ext]
structure ConcurrentState (p : LayoutParams) (m : ℕ) (P : Type u) : Type u where
  /-- Shared GPU global memory holding all packed buckets. -/
  filter : PackedFilter p m
  /-- Per-thread local execution phase. -/
  threads : P → ThreadPhase p m
  /-- Audit multiset of `(bucket, tag)` pairs committed by successful `TryInsert` CAS steps. -/
  inserted : Multiset (Fin m × BitVec p.fpBits)
  /-- Audit multiset of `(bucket, tag)` pairs committed by successful `TryRemove` CAS steps. -/
  removed : Multiset (Fin m × BitVec p.fpBits)

/-- Outcome of one deterministic atomic step of an active thread on shared filter `flt`. -/
structure StepOutcome (p : LayoutParams) (m : ℕ) : Type where
  /-- Next shared filter state. -/
  nextFilter : PackedFilter p m
  /-- Next local phase of the stepping thread. -/
  nextPhase : ThreadPhase p m
  /-- Whether the thread's pending operation completed on this step. -/
  done : Bool
  /-- Optional committed `(bucket, tag)` insertion. -/
  insLog : Option (Fin m × BitVec p.fpBits)
  /-- Optional committed `(bucket, tag)` removal. -/
  remLog : Option (Fin m × BitVec p.fpBits)

/-- Execute one atomic implementation step of a single thread according to Algorithms 1 & 3
(`main.tex:347-367, 457-480`): load word → SWAR mask + `FindFirstSet` → `AtomicCAS` → reload on
CAS failure or advance scan index when mask is zero. -/
@[expose] def stepThread (p : LayoutParams) (m : ℕ) (flt : PackedFilter p m)
    (phase : ThreadPhase p m) : StepOutcome p m :=
  match phase with
  | .idle => ⟨flt, .idle, false, none, none⟩
  | .running op step loaded =>
    if hstep : step < p.wordsPerBucket then
      let wIdx := wrapWordIdx p (startWordIdx p op.tag) ⟨step, hstep⟩
      match loaded with
      | none =>
        -- Load `bucket[idx]` from global memory (`main.tex:352, 463`).
        ⟨flt, .running op step (some (flt op.bucket wIdx)), false, none, none⟩
      | some w =>
        let laneOpt :=
          match op with
          | .tryInsert _ _ => findFirstSetLane p (zeroMask p w)
          | .tryRemove _ t => findFirstSetLane p (zeroMask p (w ^^^ broadcastTag p t))
        match laneOpt with
        | none =>
          -- Mask is 0: advance to next word, or complete with Failure if bucket scan ended.
          if step + 1 < p.wordsPerBucket then
            ⟨flt, .running op (step + 1) none, false, none, none⟩
          else
            ⟨flt, .idle, true, none, none⟩
        | some lane =>
          let desired :=
            match op with
            | .tryInsert _ t => replaceTag p w lane t
            | .tryRemove _ _ => replaceTag p w lane 0
          let casRes := atomicCAS (flt op.bucket wIdx) w desired
          if casRes.2 then
            -- Atomic CAS succeeded: commit updated word and complete immediately.
            let b' := Function.update (flt op.bucket) wIdx casRes.1
            let flt' := Function.update flt op.bucket b'
            match op with
            | .tryInsert b t => ⟨flt', .idle, true, some (b, t), none⟩
            | .tryRemove b t => ⟨flt', .idle, true, none, some (b, t)⟩
          else
            -- Atomic CAS failed: reload fresh word from global memory (`main.tex:362, 475`).
            ⟨flt, .running op step (some (flt op.bucket wIdx)), false, none, none⟩
    else
      ⟨flt, .idle, true, none, none⟩

/-- Transition step on `ConcurrentState` lifting `stepThread` for thread `q`. -/
@[expose] def stepConcurrent {p : LayoutParams} {m : ℕ} {P : Type u} [DecidableEq P]
    (s : ConcurrentState p m P) (q : P) : ConcurrentState p m P × Bool :=
  let out := stepThread p m s.filter (s.threads q)
  let s' : ConcurrentState p m P :=
    { filter := out.nextFilter
      threads := Function.update s.threads q out.nextPhase
      inserted := match out.insLog with | some e => e ::ₘ s.inserted | none => s.inserted
      removed := match out.remLog with | some e => e ::ₘ s.removed | none => s.removed }
  (s', out.done)

/-- Invocation relation: an idle thread `q` may invoke any `TryInsert` or `TryRemove` with a
non-zero fingerprint tag `op.tag ≠ 0`. -/
@[expose] def invokeConcurrent {p : LayoutParams} {m : ℕ} {P : Type u} [DecidableEq P]
    (s : ConcurrentState p m P) (q : P) (s' : ConcurrentState p m P) : Prop :=
  s.threads q = .idle ∧
    ∃ op : ThreadOp p m, op.tag ≠ 0 ∧
      s' = { s with threads := Function.update s.threads q (.running op 0 none) }

/-- Strict per-thread termination measure under a frozen shared filter `flt`:
- `idle` has measure `0`;
- `running op step loaded` with `step < wordsPerBucket` has measure
  `3 * (wordsPerBucket - step) + phaseBonus`, where `phaseBonus` is `0` when `loaded` matches
  `flt`, `1` when `loaded = none`, and `2` when `loaded` is stale (`≠ flt`);
- `step ≥ wordsPerBucket` has measure `1`. -/
private def threadMeasure (p : LayoutParams) {m : ℕ} (flt : PackedFilter p m) :
    ThreadPhase p m → ℕ
  | .idle => 0
  | .running op step loaded =>
    if hstep : step < p.wordsPerBucket then
      let wIdx := wrapWordIdx p (startWordIdx p op.tag) ⟨step, hstep⟩
      let bonus :=
        match loaded with
        | none => 1
        | some w => if w = flt op.bucket wIdx then 0 else 2
      3 * (p.wordsPerBucket - step) + bonus
    else
      1

/-- Unified step specification for an active thread:
- when `done = false`, the thread remains active, leaves `flt` unchanged, and strictly decreases
  `threadMeasure`;
- when `done = true`, the thread returns to `.idle`. -/
private theorem stepThread_spec {p : LayoutParams} {m : ℕ}
    {flt : PackedFilter p m} {phase : ThreadPhase p m} (hact : phase ≠ .idle) :
    ((stepThread p m flt phase).done = false →
      (stepThread p m flt phase).nextPhase ≠ .idle ∧
      (stepThread p m flt phase).nextFilter = flt ∧
      threadMeasure p flt (stepThread p m flt phase).nextPhase < threadMeasure p flt phase) ∧
    ((stepThread p m flt phase).done = true →
      (stepThread p m flt phase).nextPhase = .idle) := by
  cases phase with
  | idle => exact absurd rfl hact
  | running op step loaded =>
    unfold stepThread
    dsimp only
    by_cases hstep : step < p.wordsPerBucket
    · simp only [hstep, ↓reduceDIte]
      cases loaded with
      | none =>
        refine ⟨fun _ => ⟨by simp, rfl, ?_⟩, fun h => by simp at h⟩
        simp only [threadMeasure, hstep, ↓reduceDIte, ↓reduceIte]
        omega
      | some w =>
        dsimp only
        cases hlane : (match op with
          | .tryInsert _ _ => findFirstSetLane p (zeroMask p w)
          | .tryRemove _ t => findFirstSetLane p (zeroMask p (w ^^^ broadcastTag p t))) with
        | none =>
          dsimp only
          by_cases hnext : step + 1 < p.wordsPerBucket
          · simp only [hnext, ↓reduceIte]
            refine ⟨fun _ => ⟨by simp, trivial, ?_⟩, fun h => Bool.noConfusion h⟩
            simp only [threadMeasure, hstep, hnext, ↓reduceDIte]
            split_ifs <;> omega
          · simp only [hnext, ↓reduceIte]
            exact ⟨fun h => Bool.noConfusion h, fun _ => trivial⟩
        | some lane =>
          dsimp only
          split_ifs with hcas
          · cases op <;> exact ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩
          · have hne : w ≠ flt op.bucket (wrapWordIdx p (startWordIdx p op.tag) ⟨step, hstep⟩) := by
              intro heq
              apply hcas
              rw [atomicCAS_snd_eq_true_iff]
              exact heq.symm
            refine ⟨fun _ => ⟨by simp, rfl, ?_⟩, fun h => False.elim h⟩
            simp only [threadMeasure, hstep, ↓reduceDIte, hne, ↓reduceIte]
            omega
    · simp only [hstep, ↓reduceDIte]
      exact ⟨fun h => Bool.noConfusion h, fun _ => trivial⟩

/-- Helper: whenever `stepThread` returns `done = false` on a non-idle phase, `nextPhase` is
still non-idle and `nextFilter` is unchanged. -/
private theorem stepThread_of_done_false {p : LayoutParams} {m : ℕ}
    {flt : PackedFilter p m} {phase : ThreadPhase p m}
    (hact : phase ≠ .idle) (hdone : (stepThread p m flt phase).done = false) :
    (stepThread p m flt phase).nextPhase ≠ .idle ∧
    (stepThread p m flt phase).nextFilter = flt :=
  let h := (stepThread_spec hact).1 hdone
  ⟨h.1, h.2.1⟩

/-- Helper: whenever `stepThread` returns `done = true`, `nextPhase = .idle`. -/
private theorem stepThread_of_done_true {p : LayoutParams} {m : ℕ}
    {flt : PackedFilter p m} {phase : ThreadPhase p m}
    (hdone : (stepThread p m flt phase).done = true) :
    (stepThread p m flt phase).nextPhase = .idle := by
  by_cases hact : phase = .idle
  · subst hact; simp [stepThread] at hdone
  · exact (stepThread_spec hact).2 hdone

/-- Concurrent Cuckoo-GPU lock-free `ProgressSystem` over thread set `P` (using
`Cslib.Distributed.ConcurrentObjects.ProgressSystem`), initialized at filter `flt₀`. -/
@[expose] def cuckooProgressSystem (p : LayoutParams) (m : ℕ) (P : Type u) [DecidableEq P]
    (flt₀ : PackedFilter p m) : ProgressSystem P where
  State := ConcurrentState p m P
  init := ⟨flt₀, fun _ => .idle, 0, 0⟩
  Active s q := s.threads q ≠ .idle
  Invoke := invokeConcurrent
  step := stepConcurrent
  invoke_only_idle := fun ⟨hidle, _⟩ hact => hact hidle
  active_after_invoke := by
    intro s q s' ⟨_, op, _, hs'⟩
    subst hs'
    simp
  invoke_frame_active := by
    intro s q r s' ⟨_, op, _, hs'⟩ hrq
    subst hs'
    simp [Function.update_of_ne hrq]
  active_after_step_false := by
    intro s q hact hdone
    simp only [stepConcurrent] at hdone ⊢
    simpa only [Function.update_self] using (stepThread_of_done_false hact hdone).1
  idle_after_step_true := by
    intro s q _ hdone
    simp only [stepConcurrent] at hdone ⊢
    simp [stepThread_of_done_true hdone]
  step_frame_active := by
    intro s q r _ hrq
    simp [stepConcurrent, Function.update_of_ne hrq]

/-! ## Lock-Freedom and Obstruction-Freedom (`IsLockFree`, `IsObstructionFree`) -/

/-- Every non-completing execution step strictly decreases `threadMeasure` while leaving `flt`
unchanged. -/
private theorem threadMeasure_step_lt {p : LayoutParams} {m : ℕ}
    {flt : PackedFilter p m} {phase : ThreadPhase p m}
    (hact : phase ≠ .idle) (hdone : (stepThread p m flt phase).done = false) :
    threadMeasure p flt (stepThread p m flt phase).nextPhase < threadMeasure p flt phase :=
  ((stepThread_spec hact).1 hdone).2.2

/-- **Lock-Freedom Theorem** (Sections 1, 4.1, 4.3, 4.5, `main.tex:71, 131, 250, 358, 438, 470`):
for any finite set of GPU threads `[Finite P]`, the atomic-CAS `TryInsert`/`TryRemove` system
`cuckooProgressSystem` satisfies `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsLockFree`. -/
theorem cuckooProgressSystem_isLockFree (p : LayoutParams) (m : ℕ) (P : Type u)
    [Finite P] [DecidableEq P] (flt₀ : PackedFilter p m) :
    (cuckooProgressSystem p m P flt₀).IsLockFree := by
  classical
  have : Fintype P := Fintype.ofFinite P
  set sys := cuckooProgressSystem p m P flt₀
  intro exec _ M
  by_contra hnone
  have hno : ∀ n ≥ M, (exec.labels n).isCompleted = false := fun n hn =>
    Bool.of_not_eq_true fun ht => hnone ⟨n, hn, ht⟩
  obtain ⟨N₁, hN₁, hallExec⟩ := exec.eventually_isExec_of_no_completion hno
  -- From `N₁` onward, every step is `.exec q false`, freezing `filter` and dropping total measure.
  let fltFreeze := (exec.states N₁).filter
  let totalMeasure : ConcurrentState p m P → ℕ :=
    fun s => ∑ q : P, threadMeasure p fltFreeze (s.threads q)
  have hstep_drop : ∀ k : ℕ,
      (exec.states (N₁ + k)).filter = fltFreeze ∧
      totalMeasure (exec.states (N₁ + k)) + k ≤ totalMeasure (exec.states N₁) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, by simp⟩
    | succ k ih =>
      obtain ⟨hflt_k, hmeas_k⟩ := ih
      have htr := exec.valid (N₁ + k)
      have hex := hallExec (N₁ + k) (by omega)
      have hnc := hno (N₁ + k) (by omega)
      cases hlbl : exec.labels (N₁ + k) with
      | invoke q =>
        rw [hlbl, StepLabel.isExec_invoke] at hex
        cases hex
      | exec q done =>
        rw [hlbl, StepLabel.isCompleted_exec] at hnc
        subst hnc
        rw [hlbl] at htr
        obtain ⟨hq_act, hstep_eq⟩ := htr
        have hstate_eq : (stepConcurrent (exec.states (N₁ + k)) q).1 =
            exec.states (N₁ + k + 1) := congrArg Prod.fst hstep_eq
        have hdone_false : (stepThread p m (exec.states (N₁ + k)).filter
            ((exec.states (N₁ + k)).threads q)).done = false := congrArg Prod.snd hstep_eq
        have hsf := stepThread_of_done_false hq_act hdone_false
        have hflt_succ : (exec.states (N₁ + k + 1)).filter = fltFreeze := by
          rw [← hstate_eq]
          simpa only [stepConcurrent, hflt_k] using hsf.2
        have hdrop_q : threadMeasure p fltFreeze ((exec.states (N₁ + k + 1)).threads q) <
            threadMeasure p fltFreeze ((exec.states (N₁ + k)).threads q) := by
          rw [← hstate_eq]
          simp only [stepConcurrent, Function.update_self]
          rw [← hflt_k]
          exact threadMeasure_step_lt hq_act hdone_false
        have htotal_lt : totalMeasure (exec.states (N₁ + k + 1)) <
            totalMeasure (exec.states (N₁ + k)) := by
          refine Finset.sum_lt_sum ?_ ⟨q, Finset.mem_univ q, hdrop_q⟩
          intro r _
          by_cases hrq : r = q
          · subst hrq; exact Nat.le_of_lt hdrop_q
          · rw [← hstate_eq]
            simp [stepConcurrent, Function.update_of_ne hrq]
        have hadd : N₁ + (k + 1) = N₁ + k + 1 := by omega
        rw [hadd]
        exact ⟨hflt_succ, by omega⟩
  have hbad := (hstep_drop (totalMeasure (exec.states N₁) + 1)).2
  omega

/-- **Obstruction-Freedom Corollary**: `cuckooProgressSystem` is also obstruction-free
(`ProgressSystem.IsObstructionFree`). -/
theorem cuckooProgressSystem_isObstructionFree (p : LayoutParams) (m : ℕ) (P : Type u)
    [Finite P] [DecidableEq P] (flt₀ : PackedFilter p m) :
    (cuckooProgressSystem p m P flt₀).IsObstructionFree :=
  (cuckooProgressSystem_isLockFree p m P flt₀).isObstructionFree

/-! ## Concurrent Multiset Conservation Invariant -/

/-- Helper invariant: every running thread carries a non-zero target tag. -/
private def allRunningTagsNonzero {p : LayoutParams} {m : ℕ} {P : Type u}
    (s : ConcurrentState p m P) : Prop :=
  ∀ q op step loaded, s.threads q = .running op step loaded → op.tag ≠ 0

/-- **Concurrent Multiset Conservation Theorem**: across every reachable interleaving of
concurrent `TryInsert` and `TryRemove` threads on `cuckooProgressSystem`, the stored orbit
multiset satisfies the exact global accounting equation
`filterItemMultiset(s) + removed(s) = filterItemMultiset(flt₀) + inserted(s)`. -/
theorem cuckooProgressSystem_multiset_conservation (p : LayoutParams) {m : ℕ} (P : Type u)
    [DecidableEq P] (pol : BucketPolicy m (BitVec p.fpBits)) (flt₀ : PackedFilter p m)
    {s : ConcurrentState p m P}
    (hreach : (cuckooProgressSystem p m P flt₀).Reachable s) :
    filterItemMultiset p pol s.filter +
        s.removed.map (fun e => pol.entryOrbit e.1 e.2) =
      filterItemMultiset p pol flt₀ +
        s.inserted.map (fun e => pol.entryOrbit e.1 e.2) := by
  have hboth : allRunningTagsNonzero s ∧
      filterItemMultiset p pol s.filter +
        s.removed.map (fun e => pol.entryOrbit e.1 e.2) =
      filterItemMultiset p pol flt₀ +
        s.inserted.map (fun e => pol.entryOrbit e.1 e.2) := by
    refine ProgressSystem.Reachable.induction
      (motive := fun (u : ConcurrentState p m P) =>
        allRunningTagsNonzero u ∧
        filterItemMultiset p pol u.filter +
          u.removed.map (fun e => pol.entryOrbit e.1 e.2) =
        filterItemMultiset p pol flt₀ +
          u.inserted.map (fun e => pol.entryOrbit e.1 e.2))
      ?_ ?_ hreach
    · refine ⟨?_, by simp [cuckooProgressSystem]⟩
      intro q op step loaded h
      simp [cuckooProgressSystem] at h
    · intro u lbl v _ htr ⟨htags, hcons⟩
      cases lbl with
      | invoke q =>
        obtain ⟨_, op, hop_nz, rfl⟩ := htr
        refine ⟨?_, hcons⟩
        intro r op' step' loaded' hr
        by_cases hrq : r = q
        · subst hrq
          simp only [Function.update_self, ThreadPhase.running.injEq] at hr
          exact hr.1 ▸ hop_nz
        · simp only [Function.update_of_ne hrq] at hr
          exact htags r op' step' loaded' hr
      | exec q done =>
        obtain ⟨hq_act, hstep_eq⟩ := htr
        have hv_eq : (stepConcurrent u q).1 = v := congrArg Prod.fst hstep_eq
        subst hv_eq
        cases hq_phase : u.threads q with
        | idle => exact absurd hq_phase hq_act
        | running op step loaded =>
          have hop_nz : op.tag ≠ 0 := htags q op step loaded hq_phase
          -- Prove tag invariant preserved across all branches of `stepThread`.
          have htags' : allRunningTagsNonzero (stepConcurrent u q).1 := by
            intro r op' step' loaded' hr
            by_cases hrq : r = q
            · subst hrq
              simp only [stepConcurrent, Function.update_self, hq_phase] at hr
              unfold stepThread at hr
              dsimp only at hr
              by_cases hstep : step < p.wordsPerBucket
              · simp only [hstep, ↓reduceDIte] at hr
                cases loaded with
                | none =>
                  simp only [ThreadPhase.running.injEq] at hr
                  exact hr.1 ▸ hop_nz
                | some w =>
                  dsimp only at hr
                  cases hlane : (match op with
                    | .tryInsert _ _ => findFirstSetLane p (zeroMask p w)
                    | .tryRemove _ t =>
                        findFirstSetLane p (zeroMask p (w ^^^ broadcastTag p t))) with
                  | none =>
                    simp only [hlane] at hr
                    split_ifs at hr with hnext
                    simp only [ThreadPhase.running.injEq] at hr
                    exact hr.1 ▸ hop_nz
                  | some lane =>
                    simp only [hlane] at hr
                    split_ifs at hr with hcas
                    · cases op <;> simp at hr
                    · simp only [ThreadPhase.running.injEq] at hr
                      exact hr.1 ▸ hop_nz
              · simp only [hstep, ↓reduceDIte] at hr
                cases hr
            · simp only [stepConcurrent, Function.update_of_ne hrq] at hr
              exact htags r op' step' loaded' hr
          refine ⟨htags', ?_⟩
          -- Prove multiset conservation on every branch of `stepThread`.
          simp only [stepConcurrent, hq_phase]
          unfold stepThread
          dsimp only
          by_cases hstep : step < p.wordsPerBucket
          · simp only [hstep, ↓reduceDIte]
            cases loaded with
            | none => exact hcons
            | some w =>
              dsimp only
              cases hlane : (match op with
                | .tryInsert _ _ => findFirstSetLane p (zeroMask p w)
                | .tryRemove _ t =>
                    findFirstSetLane p (zeroMask p (w ^^^ broadcastTag p t))) with
              | none =>
                dsimp only
                split_ifs <;> exact hcons
              | some lane =>
                dsimp only
                split_ifs with hcas
                · have hweq : u.filter op.bucket
                      (wrapWordIdx p (startWordIdx p op.tag) ⟨step, hstep⟩) = w :=
                    (atomicCAS_snd_eq_true_iff _ _ _).mp hcas
                  cases op with
                  | tryInsert b t =>
                    simp only [ThreadOp.bucket, ThreadOp.tag] at hweq ⊢
                    have hlane' : findFirstSetLane p (zeroMask p w) = some lane := hlane
                    have hempty_lane := (findFirstSetLane_zeroMask_eq_some_iff p w lane).mp hlane'
                    set wIdx := wrapWordIdx p (startWordIdx p t) ⟨step, hstep⟩
                    have hcas_fst : (atomicCAS (u.filter b wIdx) w (replaceTag p w lane t)).1 =
                        replaceTag p (u.filter b wIdx) lane t := by
                      simp only [atomicCAS, hweq, ↓reduceIte]
                    have hupd : Function.update (u.filter b) wIdx
                        (atomicCAS (u.filter b wIdx) w (replaceTag p w lane t)).1 =
                        writeSlot p (u.filter b) (mkSlotIdx p wIdx lane) t := by
                      rw [hcas_fst, update_replaceTag_eq_writeSlot]
                    have hslot_empty : readSlot p (u.filter b) (mkSlotIdx p wIdx lane) = 0 := by
                      rw [readSlot_mkSlotIdx, hweq]
                      exact hempty_lane.1
                    rw [hupd, filterItemMultiset_writeSlot_empty p pol u.filter b
                      (mkSlotIdx p wIdx lane) t hslot_empty hop_nz,
                      Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, hcons]
                  | tryRemove b t =>
                    simp only [ThreadOp.bucket, ThreadOp.tag] at hweq ⊢
                    have hlane' : findFirstSetLane p (zeroMask p (w ^^^ broadcastTag p t)) =
                        some lane := hlane
                    have hmatch :=
                      (findFirstSetLane_xor_broadcast_eq_some_iff p w t lane).mp hlane'
                    set wIdx := wrapWordIdx p (startWordIdx p t) ⟨step, hstep⟩
                    have hcas_fst : (atomicCAS (u.filter b wIdx) w (replaceTag p w lane 0)).1 =
                        replaceTag p (u.filter b wIdx) lane 0 := by
                      simp only [atomicCAS, hweq, ↓reduceIte]
                    have hupd : Function.update (u.filter b) wIdx
                        (atomicCAS (u.filter b wIdx) w (replaceTag p w lane 0)).1 =
                        writeSlot p (u.filter b) (mkSlotIdx p wIdx lane) 0 := by
                      rw [hcas_fst, update_replaceTag_eq_writeSlot]
                    have hslot_eq : readSlot p (u.filter b) (mkSlotIdx p wIdx lane) = t := by
                      rw [readSlot_mkSlotIdx, hweq]
                      exact hmatch.1
                    have hclr := filterItemMultiset_writeSlot_clear p pol u.filter b
                      (mkSlotIdx p wIdx lane) t hslot_eq hop_nz
                    rw [hupd, Multiset.map_cons, Multiset.add_cons, ← Multiset.cons_add, hclr,
                      hcons]
                · exact hcons
          · simp only [hstep, ↓reduceDIte]
            exact hcons
  exact hboth.2

/-! ## Section 4.6.1: Concurrent BFS Two-Step Relocation Rollback Safety -/

/-- **Concurrent BFS Rollback Safety Theorem** (Section 4.6.1, `main.tex:492-495`):
Suppose Thread A executes Step 1 of BFS relocation (speculatively inserting `cand` from `(b, s)`
into `bAlt`), producing `flt₁`. Before Thread A's Step 2 CAS, a concurrent Thread B modifies
`(b, s)` from `cand` to `other ≠ cand` (with `other ≠ 0`), producing `flt₂`. Then:
1. Thread A's Step 2 `atomicCAS` on `(b, s)` **fails** (`cas.2 = false`);
2. Thread A's rollback (`bfsStep2Rollback`) succeeds on `flt₂` and leaves `filterItemMultiset`
   identically equal to what Thread B's modification alone would have produced on `flt₀` —
   guaranteeing **zero phantom duplicate** of `cand`. -/
theorem bfsConcurrentRollback_safety (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt₀ flt₁ : PackedFilter p m)
    (b : Fin m) (s : Fin p.bucketSize) (other newTag : BitVec p.fpBits)
    (hcand_nz : readSlot p (flt₀ b) s ≠ 0)
    (halt_nz : pol.altTag (readSlot p (flt₀ b) s) ≠ 0)
    (hother_nz : other ≠ 0)
    (hother_ne : other ≠ readSlot p (flt₀ b) s)
    (hstep1 : bfsStep1SpeculativeInsert p pol flt₀ b s = some flt₁) :
    let cand := readSlot p (flt₀ b) s
    let flt₂ := Function.update flt₁ b (writeSlot p (flt₁ b) s other)
    let wIdx := slotWordIdx p s
    let lIdx := slotLaneIdx p s
    let expectedWord := flt₁ b wIdx
    let desiredWord := replaceTag p expectedWord lIdx newTag
    (atomicCAS (flt₂ b wIdx) expectedWord desiredWord).2 = false ∧
    ∃ flt₃, bfsStep2Rollback p pol flt₂ b cand = some flt₃ ∧
      filterItemMultiset p pol flt₃ =
        filterItemMultiset p pol (Function.update flt₀ b (writeSlot p (flt₀ b) s other)) := by
  dsimp only
  set cand := readSlot p (flt₀ b) s
  set bAlt := pol.altBucket b cand
  set candAlt := pol.altTag cand
  rw [bfsStep1SpeculativeInsert_eq_some_iff] at hstep1
  obtain ⟨bAlt', htry, rfl⟩ := hstep1
  obtain ⟨sAlt, hsAlt_empty, hbAlt'⟩ := (tryInsertBucket_spec p (flt₀ bAlt) candAlt).1 bAlt' htry
  set flt₁ := Function.update flt₀ bAlt bAlt'
  set flt₂ := Function.update flt₁ b (writeSlot p (flt₁ b) s other)
  have hslot_flt₁ : readSlot p (flt₁ b) s = cand := by
    by_cases hbb : b = bAlt
    · rw [hbb]
      simp only [flt₁, Function.update_self, hbAlt']
      have hsne : s ≠ sAlt := fun heq => hcand_nz (by
        change readSlot p (flt₀ b) s = 0
        rw [heq, hbb]
        exact hsAlt_empty)
      rw [readSlot_writeSlot_ne p (flt₀ bAlt) hsne candAlt, ← hbb]
    · simp [flt₁, Function.update_of_ne hbb, cand]
  have hmid_ms : filterItemMultiset p pol flt₁ =
      pol.entryOrbit b cand ::ₘ filterItemMultiset p pol flt₀ := by
    simp only [flt₁, hbAlt']
    rw [filterItemMultiset_writeSlot_empty p pol flt₀ bAlt sAlt candAlt hsAlt_empty halt_nz,
      pol.entryOrbit_alt]
  constructor
  · -- Step 2 CAS must fail because lane `lIdx` of `flt₂ b wIdx` is `other ≠ cand`.
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, atomicCAS_snd_eq_true_iff]
    intro hweq
    have hlane := congrArg (fun w => extractTag p w (slotLaneIdx p s)) hweq
    have hlhs : extractTag p (flt₂ b (slotWordIdx p s)) (slotLaneIdx p s) = other := by
      rw [extractTag_slotWordIdx_slotLaneIdx]
      simp only [flt₂, Function.update_self, readSlot_writeSlot_self]
    have hrhs : extractTag p (flt₁ b (slotWordIdx p s)) (slotLaneIdx p s) = cand := hslot_flt₁
    rw [hlhs, hrhs] at hlane
    exact hother_ne hlane
  · -- Rollback finds `candAlt` in `flt₂ bAlt` (at `sAlt`, distinct from `(b, s)`!) and removes it.
    have hcandAlt_present : readSlot p (flt₂ bAlt) sAlt = candAlt := by
      by_cases hbb : bAlt = b
      · rw [hbb]
        have hsne : sAlt ≠ s := fun heq => hcand_nz (by
          change readSlot p (flt₀ b) s = 0
          rw [← hbb, ← heq]
          exact hsAlt_empty)
        simp only [flt₂, Function.update_self]
        rw [readSlot_writeSlot_ne p (flt₁ b) hsne other, ← hbb]
        simp only [flt₁, Function.update_self, hbAlt', readSlot_writeSlot_self]
      · simp only [flt₂, Function.update_of_ne hbb, flt₁, Function.update_self, hbAlt',
          readSlot_writeSlot_self]
    cases hrem : tryRemoveBucket p (flt₂ bAlt) candAlt with
    | none =>
      exfalso
      exact (tryRemoveBucket_spec p (flt₂ bAlt) candAlt).2.mp hrem sAlt hcandAlt_present
    | some bRb =>
      refine ⟨Function.update flt₂ bAlt bRb, ?_, ?_⟩
      · rw [bfsStep2Rollback_eq_some_iff]
        exact ⟨bRb, hrem, rfl⟩
      · obtain ⟨u, hu, hbRb⟩ := (tryRemoveBucket_spec p (flt₂ bAlt) candAlt).1 bRb hrem
        have hclr := filterItemMultiset_writeSlot_clear p pol flt₂ bAlt u candAlt hu halt_nz
        rw [← hbRb, pol.entryOrbit_alt] at hclr
        have hswp_flt₂ := filterItemMultiset_writeSlot_swap p pol flt₁ b s cand other
          hslot_flt₁ hcand_nz hother_nz
        have hswp_flt₀ := filterItemMultiset_writeSlot_swap p pol flt₀ b s cand other
          rfl hcand_nz hother_nz
        -- Combine: `cand ::ₘ flt₃ = flt₂` and `cand ::ₘ flt₂ = other ::ₘ cand ::ₘ flt₀`.
        have h1 : pol.entryOrbit b cand ::ₘ pol.entryOrbit b cand ::ₘ
            filterItemMultiset p pol (Function.update flt₂ bAlt bRb) =
            pol.entryOrbit b cand ::ₘ pol.entryOrbit b cand ::ₘ
            filterItemMultiset p pol (Function.update flt₀ b (writeSlot p (flt₀ b) s other)) := by
          rw [hclr, hswp_flt₂, hmid_ms, Multiset.cons_swap, ← hswp_flt₀]
        exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h1)

/-! ## Section 4.4: Non-Atomic Query Torn-Read / Concurrent-Relocation Hazard (`main.tex:385`) -/

/-- **Non-Atomic Query Torn-Read Hazard** (Section 4.4, `main.tex:385`):
Exhibits a concrete `evalLayout` (`W = 64, f = 16, b = 16`, 256-bit `loadWidth = 4`) filter with
`xorPolicy` over `m = 4` buckets and key tag `fp = 1` (candidate buckets `i₁ = 0`, `i₂ = 1`)
where:
- initially (`fltBefore`) `fp` is stored in `i₂ = 1`, so `pol.entryOrbit 0 fp ∈ fltBefore`;
- a non-atomic query scans `i₁ = 0` on `fltBefore` and observes `false`;
- a concurrent relocation moves `fp` from `i₂ = 1` to `i₁ = 0`, producing `fltAfter` with
  identical `filterItemMultiset` (the key is NEVER deleted);
- the non-atomic query then scans `i₂ = 1` on `fltAfter` and observes `false`;
- hence the interleaved non-atomic query returns `false || false = false` despite uninterrupted
  membership, formally validating Section 4.4's non-concurrency caveat (`main.tex:385`). -/
theorem concurrent_query_false_negative_hazard :
    let p := LayoutParams.evalLayout
    let pol := xorPolicy 2 p.fpBits (fun _ => ⟨1, by decide⟩)
    let i₁ : Fin 4 := ⟨0, by decide⟩
    let i₂ : Fin 4 := pol.altBucket i₁ (BitVec.ofNat p.fpBits 1)
    let fp : BitVec p.fpBits := BitVec.ofNat p.fpBits 1
    let s₀ : Fin p.bucketSize := ⟨0, by decide⟩
    let fltBefore : PackedFilter p 4 :=
      Function.update (emptyFilter p 4) i₂ (writeSlot p (emptyBucket p) s₀ fp)
    let fltAfter : PackedFilter p 4 :=
      Function.update (emptyFilter p 4) i₁ (writeSlot p (emptyBucket p) s₀ fp)
    pol.entryOrbit i₁ fp ∈ filterItemMultiset p pol fltBefore ∧
    filterItemMultiset p pol fltAfter = filterItemMultiset p pol fltBefore ∧
    (findInBucket p 4 (by omega) (by decide : 4 ∣ p.wordsPerBucket) (fltBefore i₁) fp ||
      findInBucket p 4 (by omega) (by decide : 4 ∣ p.wordsPerBucket) (fltAfter i₂) fp) = false := by
  dsimp only
  set p := LayoutParams.evalLayout
  set pol := xorPolicy 2 p.fpBits (fun _ => ⟨1, by decide⟩)
  set i₁ : Fin 4 := ⟨0, by decide⟩
  set fp : BitVec p.fpBits := BitVec.ofNat p.fpBits 1
  set i₂ : Fin 4 := pol.altBucket i₁ fp
  set s₀ : Fin p.bucketSize := ⟨0, by decide⟩
  set fltBefore : PackedFilter p 4 :=
    Function.update (emptyFilter p 4) i₂ (writeSlot p (emptyBucket p) s₀ fp)
  set fltAfter : PackedFilter p 4 :=
    Function.update (emptyFilter p 4) i₁ (writeSlot p (emptyBucket p) s₀ fp)
  have hfp_nz : fp ≠ 0 := by decide
  have hi_ne : i₁ ≠ i₂ :=
    ((xorPolicy_alt_ne_self_iff (k := 2) (fun _ => ⟨1, by decide⟩) i₁ fp).mpr
      (by decide : (1 : ℕ) ≠ 0)).symm
  have hemp : filterItemMultiset p pol (emptyFilter p 4) = 0 :=
    filterItemMultiset_emptyFilter p pol
  have hms_before : filterItemMultiset p pol fltBefore = {pol.entryOrbit i₁ fp} := by
    have h := filterItemMultiset_writeSlot_empty p pol (emptyFilter p 4) i₂ s₀ fp
      (readSlot_emptyBucket p s₀) hfp_nz
    have h2 : pol.entryOrbit i₂ fp = pol.entryOrbit i₁ fp := pol.entryOrbit_alt i₁ fp
    rw [hemp, h2] at h
    exact h
  have hms_after : filterItemMultiset p pol fltAfter = {pol.entryOrbit i₁ fp} := by
    have h := filterItemMultiset_writeSlot_empty p pol (emptyFilter p 4) i₁ s₀ fp
      (readSlot_emptyBucket p s₀) hfp_nz
    rw [hemp] at h
    exact h
  have hdvd4 : 4 ∣ p.wordsPerBucket := by decide
  have hfind1 : findInBucket p 4 (by omega) hdvd4 (fltBefore i₁) fp = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, findInBucket_eq_true_iff]
    rintro ⟨s, hs⟩
    have hb1 : fltBefore i₁ = emptyBucket p := by
      dsimp only [fltBefore]
      rw [Function.update_of_ne hi_ne, emptyFilter_apply]
    rw [hb1, readSlot_emptyBucket] at hs
    exact hfp_nz hs.symm
  have hfind2 : findInBucket p 4 (by omega) hdvd4 (fltAfter i₂) fp = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, findInBucket_eq_true_iff]
    rintro ⟨s, hs⟩
    have hb2 : fltAfter i₂ = emptyBucket p := by
      dsimp only [fltAfter]
      rw [Function.update_of_ne hi_ne.symm, emptyFilter_apply]
    rw [hb2, readSlot_emptyBucket] at hs
    exact hfp_nz hs.symm
  refine ⟨by rw [hms_before]; simp, by rw [hms_before, hms_after], by rw [hfind1, hfind2]; rfl⟩

end Papers.arxiv_2603_15486
