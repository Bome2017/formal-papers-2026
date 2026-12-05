module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Kuznetsov, Pierre Sutra, Guillermo
   Toyos-Marfurt, "Pending Conflicts Make Progress Impossible", arXiv:2602.04013,
   https://arxiv.org/abs/2602.04013, DOI: https://doi.org/10.1016/j.ipl.2026.106668. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.SharedMemory.Basic
public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
import Mathlib.Logic.Function.Basic

/-!
# Pending Conflicts Make Progress Impossible — Core Definitions

Core definitions for the Lean 4 formalization of Petr Kuznetsov, Pierre Sutra, and Guillermo
Toyos-Marfurt, *"Pending Conflicts Make Progress Impossible"* (`arXiv:2602.04013`,
Sections 2–4, `main.tex`).

We reuse the upstream `Cslib.Distributed.SharedMemory` carriers (`ObjSpec`, `RegOp`,
`registerObj`, `Protocol`, `Config`) and `Cslib.Distributed.ConcurrentObjects` linearizability
carriers (`Event`, `History`, `OpId`, `SeqSpec`, `SeqSpec.ofMachine`, `IsLinearizable`).

## Main definitions

* `Papers.arxiv_2602_04013.applySeq`, `Papers.arxiv_2602_04013.CommutesAt`,
  `Papers.arxiv_2602_04013.Conflicts`: sequential operation replay, state-wise commutativity,
  and the induced symmetric conflict relation `≍` on an `ObjSpec` (`main.tex`, Section 2).
* `Papers.arxiv_2602_04013.counterObj`, `Papers.arxiv_2602_04013.consensusObj`: the shared
  counter (`read`, `inc`, Figure 1) and binary consensus (`propose(0)`, `propose(1)`, Section 4.1)
  sequential objects.
* `Papers.arxiv_2602_04013.RWImpl`, `Papers.arxiv_2602_04013.RWImpl.FinExec`,
  `Papers.arxiv_2602_04013.RWImpl.InfiniteExec`,
  `Papers.arxiv_2602_04013.RWImpl.IsLinearizable`: deterministic asynchronous read-write
  shared-memory implementations of sequential objects and Herlihy–Wing linearizability.
* `Papers.arxiv_2602_04013.RWImpl.IsWaitFree`,
  `Papers.arxiv_2602_04013.RWImpl.EventuallyStepContentionFree`,
  `Papers.arxiv_2602_04013.RWImpl.IsObstructionFree`,
  `Papers.arxiv_2602_04013.RWImpl.EventuallyConflictStepContentionFree` (Definition 1),
  `Papers.arxiv_2602_04013.RWImpl.IsConflictObstructionFree` (Definition 2): progress
  conditions on read-write shared-memory implementations (`main.tex`, Sections 2–3).
* `Papers.arxiv_2602_04013.RWUniversalConstruction`: read-write universal construction
  interface (`main.tex`, Section 4.2).
-/

public section

namespace Papers.arxiv_2602_04013

open Cslib.Distributed.SharedMemory
open Cslib.Distributed.ConcurrentObjects

/-! ### Sequential objects, commutativity, and conflict relations (Section 2) -/

section SequentialObjects

variable {O R Q : Type*}

/-- Sequential state obtained by applying a finite sequence `s : List O` of operations starting
from state `q : Q` of sequential object `obj` (`s(q)` in `main.tex`, Section 2). -/
@[expose]
def applySeq (obj : ObjSpec O R Q) (s : List O) (q : Q) : Q :=
  s.foldl (fun st o => (obj.step o st).1) q

@[simp]
theorem applySeq_nil (obj : ObjSpec O R Q) (q : Q) : applySeq obj [] q = q :=
  rfl

@[simp]
theorem applySeq_cons (obj : ObjSpec O R Q) (o : O) (s : List O) (q : Q) :
    applySeq obj (o :: s) q = applySeq obj s (obj.step o q).1 :=
  rfl

theorem applySeq_append (obj : ObjSpec O R Q) (s₁ s₂ : List O) (q : Q) :
    applySeq obj (s₁ ++ s₂) q = applySeq obj s₂ (applySeq obj s₁ q) := by
  simp only [applySeq, List.foldl_append]

/-- Operations `o` and `o'` *commute* in state `q` of `obj` if applying `o · o'` and `o' · o`
from `q` yields the same final state and returns the same response for each operation
(`main.tex`, Section 2). -/
@[expose]
def CommutesAt (obj : ObjSpec O R Q) (q : Q) (o o' : O) : Prop :=
  applySeq obj [o, o'] q = applySeq obj [o', o] q ∧
    (obj.step o q).2 = (obj.step o (obj.step o' q).1).2 ∧
    (obj.step o' (obj.step o q).1).2 = (obj.step o' q).2

theorem commutesAt_iff (obj : ObjSpec O R Q) (q : Q) (o o' : O) :
    CommutesAt obj q o o' ↔
      (obj.step o' (obj.step o q).1).1 = (obj.step o (obj.step o' q).1).1 ∧
      (obj.step o q).2 = (obj.step o (obj.step o' q).1).2 ∧
      (obj.step o' (obj.step o q).1).2 = (obj.step o' q).2 :=
  Iff.rfl

theorem CommutesAt.symm {obj : ObjSpec O R Q} {q : Q} {o o' : O}
    (h : CommutesAt obj q o o') : CommutesAt obj q o' o :=
  ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩

theorem commutesAt_comm (obj : ObjSpec O R Q) (q : Q) (o o' : O) :
    CommutesAt obj q o o' ↔ CommutesAt obj q o' o :=
  ⟨CommutesAt.symm, CommutesAt.symm⟩

/-- Induced conflict relation `o ≍ o'` of sequential object `obj`: `o` and `o'` conflict if there
exists a state `q` in which they do not commute (`main.tex`, Section 2). -/
@[expose]
def Conflicts (obj : ObjSpec O R Q) (o o' : O) : Prop :=
  ∃ q : Q, ¬ CommutesAt obj q o o'

theorem conflicts_iff (obj : ObjSpec O R Q) (o o' : O) :
    Conflicts obj o o' ↔ ∃ q : Q, ¬ CommutesAt obj q o o' :=
  Iff.rfl

theorem Conflicts.symm {obj : ObjSpec O R Q} {o o' : O}
    (h : Conflicts obj o o') : Conflicts obj o' o :=
  let ⟨q, hq⟩ := h
  ⟨q, fun hc => hq hc.symm⟩

theorem conflicts_comm (obj : ObjSpec O R Q) (o o' : O) :
    Conflicts obj o o' ↔ Conflicts obj o' o :=
  ⟨Conflicts.symm, Conflicts.symm⟩

/-- Every sequential object `obj : ObjSpec O R Q` induces a single-object Herlihy–Wing
`SeqSpec` over process type `P` via `SeqSpec.ofMachine`. -/
@[expose]
def toSeqSpec (P : Type*) (obj : ObjSpec O R Q) :
    ∀ _ : Unit, SeqSpec P (fun _ : Unit => O) (fun _ : Unit => R) () :=
  fun _ => SeqSpec.ofMachine () obj.init (fun q o => obj.step o q)

/-- Characterization of sequential histories allowed by `toSeqSpec P obj`. -/
theorem mem_toSeqSpec_allowed {P : Type*} (obj : ObjSpec O R Q)
    (S : History P (fun _ : Unit => O) (fun _ : Unit => R)) :
    S ∈ (toSeqSpec P obj ()).allowed ↔
      SeqSpec.evalMachine () (fun q o => obj.step o q) obj.init S := by
  rw [toSeqSpec]
  exact SeqSpec.mem_ofMachine_allowed () obj.init (fun q o => obj.step o q) S

end SequentialObjects

/-! ### Concrete sequential objects: shared counter (Figure 1) and binary consensus (§4.1) -/

/-- Operations of the shared counter object (`main.tex`, Section 3 & Figure 1). -/
inductive CounterOp where
  /-- Read the current counter value. -/
  | read
  /-- Increment the counter by one. -/
  | inc
  deriving @[expose] DecidableEq

/-- Responses of the shared counter object (`main.tex`, Section 3 & Figure 1). -/
inductive CounterResp where
  /-- Current natural-number counter value returned by `read`. -/
  | val (n : ℕ)
  /-- Acknowledgement returned by `inc`. -/
  | ack
  deriving @[expose] DecidableEq

/-- Shared counter sequential object `(ℕ, 0, {read, inc}, CounterResp, σ)` (`main.tex`, Section 3
& Figure 1). -/
@[expose]
def counterObj : ObjSpec CounterOp CounterResp ℕ where
  init := 0
  step
    | .read, n => (n, .val n)
    | .inc, n => (n + 1, .ack)

/-- Two `read` operations on the shared counter commute in every state (`main.tex`, Section 3). -/
theorem not_conflicts_counterObj_read_read : ¬ Conflicts counterObj .read .read := by
  rintro ⟨q, hq⟩
  exact hq ⟨rfl, rfl, rfl⟩

/-- Two `inc` operations on the shared counter commute in every state (`main.tex`, Section 3). -/
theorem not_conflicts_counterObj_inc_inc : ¬ Conflicts counterObj .inc .inc := by
  rintro ⟨q, hq⟩
  exact hq ⟨rfl, rfl, rfl⟩

/-- `read` and `inc` conflict on the shared counter (`main.tex`, Section 3). -/
theorem conflicts_counterObj_read_inc : Conflicts counterObj .read .inc := by
  refine ⟨0, fun h => ?_⟩
  have hresp := h.2.1
  simp only [counterObj] at hresp
  nomatch hresp

/-- Binary consensus sequential object (`main.tex`, Section 4.1): state space `Option Bool`
(`none` represents undecided `⊥`, `some v` represents decided value `v`), operations `Bool`
(representing `propose(0)` / `propose(1)`), and transition fixing the state to the first proposed
value and returning the decided value thereafter. -/
@[expose]
def consensusObj : ObjSpec Bool Bool (Option Bool) where
  init := none
  step
    | v, none => (some v, v)
    | _, some d => (some d, d)

/-- In `consensusObj`, any two proposals commute in every decided state `some d`
(`main.tex`, Section 4.1). -/
theorem commutesAt_consensusObj_some (d v v' : Bool) :
    CommutesAt consensusObj (some d) v v' :=
  ⟨rfl, rfl, rfl⟩

/-- In `consensusObj`, two proposals `v, v'` commute in the initial state `none` iff `v = v'`
(`main.tex`, Section 4.1). -/
theorem commutesAt_consensusObj_none_iff (v v' : Bool) :
    CommutesAt consensusObj none v v' ↔ v = v' := by
  constructor
  · intro h
    simpa only [consensusObj] using h.2.1
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

/-- In `consensusObj`, two proposals `v, v'` conflict iff they propose different values
(`main.tex`, Section 4.1). -/
theorem conflicts_consensusObj_iff (v v' : Bool) :
    Conflicts consensusObj v v' ↔ v ≠ v' := by
  constructor
  · rintro ⟨q, hq⟩
    cases q with
    | none => exact fun h => hq ((commutesAt_consensusObj_none_iff v v').mpr h)
    | some d => exact absurd (commutesAt_consensusObj_some d v v') hq
  · intro hne
    exact ⟨none, fun hc => hne ((commutesAt_consensusObj_none_iff v v').mp hc)⟩

/-- In `Cslib.Distributed.SharedMemory.testAndSetObj`, every pair of operations conflicts
(providing a canonical non-vacuous witness for `∀ o o', Conflicts obj o o'`). -/
theorem conflicts_testAndSetObj (o o' : Unit) : Conflicts testAndSetObj o o' := by
  refine ⟨false, fun h => ?_⟩
  have hresp := h.2.1
  simp only [testAndSetObj] at hresp
  exact Bool.noConfusion hresp

/-! ### Read-write shared-memory implementations (Sections 2–3) -/

/-- Per-process runtime state in a multi-shot read-write implementation: internal automaton state
`localState`, currently pending operation `pending` (`none` when idle), and zero-based count
`opCount` of completed operations by this process (matching `OpId.idx`). -/
@[ext]
structure ImplProcState (O S : Type*) where
  /-- Current local automaton state of the process. -/
  localState : S
  /-- Pending high-level operation (`none` when the process is idle). -/
  pending : Option O
  /-- Number of operations already completed by this process. -/
  opCount : ℕ
  deriving @[expose] DecidableEq

/-- Global configuration of a read-write shared-memory implementation over processes `P` and
atomic read-write registers indexed by `I` with value types `Val : I → Type*`. -/
@[ext]
structure ImplConfig (P : Type*) {I : Type*} (Val : I → Type*) (O S : Type*) where
  /-- Current contents of every atomic shared register. -/
  mem : ∀ i, Val i
  /-- Current local runtime state of every process. -/
  proc : P → ImplProcState O S

/-- Transition label of a read-write implementation execution: either an idle process `p` invokes
high-level operation `o`, or an active process `p` takes one atomic read-write register step. -/
inductive ImplLabel (P O : Type*) where
  /-- Idle process `p` invokes operation `o`. -/
  | invoke (p : P) (o : O)
  /-- Active process `p` executes one atomic read-write step. -/
  | step (p : P)
  deriving @[expose] DecidableEq

/-- Deterministic asynchronous read-write shared-memory algorithm implementing a sequential object
with operations `O` and responses `R` over processes `P` using atomic read-write registers
`fun i => registerObj (initMem i)` (`main.tex`, Section 2). -/
structure RWImpl (P : Type*) {I : Type*} (Val : I → Type*) (initMem : ∀ i, Val i)
    (O R S : Type*) where
  /-- Initial local state of each process when idle. -/
  initLocal : P → S
  /-- Local state update when idle process `p` invokes operation `o`. -/
  onInvoke : P → S → O → S
  /-- Shared register targeted by active process `p` in local state `s`. -/
  target : P → S → I
  /-- Read or write operation performed on `target p s`. -/
  regOp : ∀ (p : P) (s : S), RegOp (Val (target p s))
  /-- Next local state of `p` after observing the atomic register response. -/
  next : ∀ (p : P) (s : S), Option (Val (target p s)) → S
  /-- Optional high-level response returned at the end of the step (`some r` completes the
  currently pending operation with response `r`). -/
  ret : ∀ (p : P) (s : S), Option (Val (target p s)) → Option R

namespace RWImpl

section Semantics

variable {P I O R S : Type*} {Val : I → Type*} {initMem : ∀ i, Val i}

/-- Initial global configuration of `impl`: every register holds `initMem i`, and every process
is idle at `initLocal p` with `opCount = 0`. -/
@[expose]
def initConfig (impl : RWImpl P Val initMem O R S) : ImplConfig P Val O S where
  mem := initMem
  proc p := { localState := impl.initLocal p, pending := none, opCount := 0 }

@[simp]
theorem initConfig_mem (impl : RWImpl P Val initMem O R S) (i : I) :
    impl.initConfig.mem i = initMem i :=
  rfl

@[simp]
theorem initConfig_proc (impl : RWImpl P Val initMem O R S) (p : P) :
    impl.initConfig.proc p = { localState := impl.initLocal p, pending := none, opCount := 0 } :=
  rfl

variable [DecidableEq P] [DecidableEq I]

/-- Execute one atomic register step of process `p` from configuration `c`, returning the updated
configuration together with the optional high-level response emitted (assuming `p` has a pending
operation; no-op returning `none` if `p` is idle). -/
@[expose]
def applyStep (impl : RWImpl P Val initMem O R S) (p : P) (c : ImplConfig P Val O S) :
    ImplConfig P Val O S × Option R :=
  match (c.proc p).pending with
  | none => (c, none)
  | some o =>
    let s := (c.proc p).localState
    let i := impl.target p s
    let res := (registerObj (initMem i)).step (impl.regOp p s) (c.mem i)
    let mem' := Function.update c.mem i res.1
    let s' := impl.next p s res.2
    let rOpt := impl.ret p s res.2
    let ps' : ImplProcState O S :=
      match rOpt with
      | none => { localState := s', pending := some o, opCount := (c.proc p).opCount }
      | some _ => { localState := s', pending := none, opCount := (c.proc p).opCount + 1 }
    ({ mem := mem', proc := Function.update c.proc p ps' }, rOpt)

/-- An atomic step of an idle process is a no-op returning `none`. -/
theorem applyStep_of_pending_none (impl : RWImpl P Val initMem O R S) (p : P)
    {c : ImplConfig P Val O S} (hp : (c.proc p).pending = none) :
    impl.applyStep p c = (c, none) := by
  simp only [applyStep, hp]

/-- Explicit transition formula for `applyStep` when process `p` has a pending operation `o`. -/
theorem applyStep_of_pending_some (impl : RWImpl P Val initMem O R S) (p : P)
    {c : ImplConfig P Val O S} {o : O} (hp : (c.proc p).pending = some o) :
    let s := (c.proc p).localState
    let i := impl.target p s
    let res := (registerObj (initMem i)).step (impl.regOp p s) (c.mem i)
    let s' := impl.next p s res.2
    let rOpt := impl.ret p s res.2
    impl.applyStep p c =
      ({ mem := Function.update c.mem i res.1
         proc := Function.update c.proc p
           (match rOpt with
            | none => { localState := s', pending := some o, opCount := (c.proc p).opCount }
            | some _ => { localState := s', pending := none, opCount := (c.proc p).opCount + 1 }) },
       rOpt) := by
  simp only [applyStep, hp]

/-- A step of process `q` leaves every other process `p ≠ q`'s state unchanged. -/
theorem applyStep_fst_proc_of_ne (impl : RWImpl P Val initMem O R S) {p q : P} (hpq : p ≠ q)
    (c : ImplConfig P Val O S) :
    (impl.applyStep q c).1.proc p = c.proc p := by
  simp only [applyStep]
  cases (c.proc q).pending with
  | none => rfl
  | some _ => exact Function.update_of_ne hpq _ _

/-- Single-step transition relation `StepTr c lbl c'` of `impl`:
* `invoke p o` is enabled when `p` is idle, setting `pending := some o` and updating `localState`;
* `step p` is enabled when `p` has a pending operation, applying `applyStep impl p c`. -/
@[expose]
def StepTr (impl : RWImpl P Val initMem O R S)
    (c : ImplConfig P Val O S) (lbl : ImplLabel P O) (c' : ImplConfig P Val O S) : Prop :=
  match lbl with
  | .invoke p o =>
    (c.proc p).pending = none ∧
      c' = { mem := c.mem
             proc := Function.update c.proc p
               { localState := impl.onInvoke p (c.proc p).localState o
                 pending := some o
                 opCount := (c.proc p).opCount } }
  | .step p =>
    (c.proc p).pending.isSome = true ∧ c' = (impl.applyStep p c).1

/-- High-level history event(s) emitted by transition `(c, lbl)`: `invoke p o` emits
`[Event.inv p () o]`, while `step p` emits `[Event.resp p () r]` iff the step returns `some r`. -/
@[expose]
def labelEvents (impl : RWImpl P Val initMem O R S)
    (c : ImplConfig P Val O S) (lbl : ImplLabel P O) :
    History P (fun _ : Unit => O) (fun _ : Unit => R) :=
  match lbl with
  | .invoke p o => [.inv p () o]
  | .step p =>
    match (impl.applyStep p c).2 with
    | none => []
    | some r => [.resp p () r]

@[simp]
theorem labelEvents_invoke (impl : RWImpl P Val initMem O R S)
    (c : ImplConfig P Val O S) (p : P) (o : O) :
    impl.labelEvents c (.invoke p o) = [.inv p () o] :=
  rfl

theorem labelEvents_step_none (impl : RWImpl P Val initMem O R S)
    (c : ImplConfig P Val O S) (p : P) (h : (impl.applyStep p c).2 = none) :
    impl.labelEvents c (.step p) = [] := by
  simp only [labelEvents, h]

theorem labelEvents_step_some (impl : RWImpl P Val initMem O R S)
    (c : ImplConfig P Val O S) (p : P) {r : R} (h : (impl.applyStep p c).2 = some r) :
    impl.labelEvents c (.step p) = [.resp p () r] := by
  simp only [labelEvents, h]

/-- A shared-memory step transition never emits an invocation event. -/
theorem not_inv_mem_labelEvents_step (impl : RWImpl P Val initMem O R S)
    (c : ImplConfig P Val O S) (p q : P) (o : O) :
    Event.inv q () o ∉ impl.labelEvents c (.step p) := by
  simp only [labelEvents]
  cases (impl.applyStep p c).2 with
  | none => exact List.not_mem_nil
  | some r =>
    simp only [List.mem_singleton]
    intro h
    nomatch h

/-- Finite execution of `impl` of length `len` starting from `impl.initConfig`. -/
structure FinExec (impl : RWImpl P Val initMem O R S) where
  /-- Number of transitions in the finite execution. -/
  len : ℕ
  /-- Configuration at each index `0 ≤ k ≤ len`. -/
  configs : Fin (len + 1) → ImplConfig P Val O S
  /-- Transition label at each step `0 ≤ k < len`. -/
  labels : Fin len → ImplLabel P O
  /-- Execution starts at `impl.initConfig`. -/
  init_eq : configs ⟨0, Nat.zero_lt_succ len⟩ = impl.initConfig
  /-- Every step `k` is a valid transition of `impl`. -/
  valid : ∀ k : Fin len,
    impl.StepTr (configs k.castSucc) (labels k) (configs k.succ)

/-- High-level invocation/response history induced by a finite execution `α`. -/
@[expose]
def FinExec.history {impl : RWImpl P Val initMem O R S} (α : impl.FinExec) :
    History P (fun _ : Unit => O) (fun _ : Unit => R) :=
  (List.finRange α.len).flatMap fun k => impl.labelEvents (α.configs k.castSucc) (α.labels k)

/-- A length-0 finite execution induces the empty history. -/
theorem FinExec.history_of_len_zero {impl : RWImpl P Val initMem O R S} (α : impl.FinExec)
    (h : α.len = 0) : α.history = [] := by
  cases α with
  | mk len _ _ _ _ =>
    dsimp only at h
    subst h
    simp only [FinExec.history, List.finRange_zero, List.flatMap_nil]

/-- Taking all `α.len` steps reproduces `α.history`. -/
theorem FinExec.take_history_eq {impl : RWImpl P Val initMem O R S} (α : impl.FinExec) :
    ((List.finRange α.len).take α.len).flatMap
      (fun k => impl.labelEvents (α.configs k.castSucc) (α.labels k)) = α.history := by
  simp only [FinExec.history, List.take_of_length_le (by rw [List.length_finRange])]

/-- Appending one transition to `α` appends that transition's `labelEvents` to `α.history`. -/
theorem FinExec.history_snoc {impl : RWImpl P Val initMem O R S} (α β : impl.FinExec)
    (hlen : β.len = α.len + 1)
    (hcfg : ∀ j : Fin α.len, β.configs ⟨j.val, by omega⟩ = α.configs j.castSucc)
    (hlbl : ∀ j : Fin α.len, β.labels ⟨j.val, by omega⟩ = α.labels j) :
    β.history = α.history ++
      impl.labelEvents (β.configs ⟨α.len, by omega⟩) (β.labels ⟨α.len, by omega⟩) := by
  simp only [FinExec.history]
  cases β with
  | mk len cfgs lbls hinit hval =>
    dsimp only at hlen hcfg hlbl ⊢
    subst hlen
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    congr 1
    refine List.flatMap_congr fun j _ => ?_
    change impl.labelEvents (cfgs ⟨j.val, _⟩) (lbls ⟨j.val, _⟩) = _
    rw [hcfg j, hlbl j]

/-- Linearizability of `impl` with respect to sequential object `obj`: the high-level history of
every finite execution of `impl` is Herlihy–Wing linearizable with respect to `toSeqSpec P obj`
(`main.tex`, Sections 1–2). -/
@[expose]
def IsLinearizable {Q : Type*} (impl : RWImpl P Val initMem O R S) (obj : ObjSpec O R Q) : Prop :=
  ∀ α : impl.FinExec, Cslib.Distributed.ConcurrentObjects.IsLinearizable (toSeqSpec P obj) α.history

/-- Infinite execution of `impl` starting from `impl.initConfig` (`main.tex`, Section 2). -/
structure InfiniteExec (impl : RWImpl P Val initMem O R S) where
  /-- Configuration at each time step `n : ℕ`. -/
  configs : ℕ → ImplConfig P Val O S
  /-- Transition label at each time step `n : ℕ`. -/
  labels : ℕ → ImplLabel P O
  /-- Execution starts at `impl.initConfig`. -/
  init_eq : configs 0 = impl.initConfig
  /-- Every step `n` is a valid transition of `impl`. -/
  valid : ∀ n : ℕ, impl.StepTr (configs n) (labels n) (configs (n + 1))

/-! ### Operation instances, completion, correctness, and progress conditions (§§2–3) -/

/-- Operation instance `id : OpId P` invokes operation `o : O` at step `n` of `α`. -/
@[expose]
def InvokedAt {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (n : ℕ) (id : OpId P) (o : O) : Prop :=
  α.labels n = .invoke id.proc o ∧ ((α.configs n).proc id.proc).opCount = id.idx

/-- Operation instance `id : OpId P` is invoked with operation `o : O` in `α`. -/
@[expose]
def InvokedIn {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (id : OpId P) (o : O) : Prop :=
  ∃ n, InvokedAt α n id o

/-- Operation instance `id : OpId P`, currently executing operation `o : O`, takes a shared-memory
step at index `n` of `α` (`main.tex`, Section 2). -/
@[expose]
def TakesOpStepAt {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (n : ℕ) (id : OpId P) (o : O) : Prop :=
  α.labels n = .step id.proc ∧
    ((α.configs n).proc id.proc).pending = some o ∧
    ((α.configs n).proc id.proc).opCount = id.idx

/-- Operation instance `id : OpId P` takes a shared-memory step at index `n` of `α`. -/
@[expose]
def TakesStepAt {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (n : ℕ) (id : OpId P) : Prop :=
  ∃ o, TakesOpStepAt α n id o

/-- Operation instance `id : OpId P` completes (returns a response) at step `n` of `α`. -/
@[expose]
def CompletesAt {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (n : ℕ) (id : OpId P) : Prop :=
  TakesStepAt α n id ∧ ((α.configs (n + 1)).proc id.proc).pending = none

/-- Operation instance `id : OpId P` completes in `α` (`main.tex`, Section 2). -/
@[expose]
def CompletesIn {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (id : OpId P) : Prop :=
  ∃ n, CompletesAt α n id

/-- Operation instance `id : OpId P` is pending (invoked and never completed) in `α`. -/
@[expose]
def PendingIn {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (id : OpId P) : Prop :=
  (∃ o, InvokedIn α id o) ∧ ¬ CompletesIn α id

/-- Process `p` has a pending operation in `α`. -/
@[expose]
def HasPendingIn {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec) (p : P) : Prop :=
  ∃ k : ℕ, PendingIn α ⟨p, k⟩

/-- Process `p` takes a shared-memory step at index `n` of `α`. -/
@[expose]
def ProcTakesStepAt {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec)
    (n : ℕ) (p : P) : Prop :=
  α.labels n = .step p

/-- In an infinite execution `α`, process `p` is *correct* if it takes infinitely many steps or
has no pending operation; otherwise it is *faulty* (`main.tex`, Section 2). -/
@[expose]
def IsCorrect {impl : RWImpl P Val initMem O R S} (α : impl.InfiniteExec) (p : P) : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, ProcTakesStepAt α n p) ∨ ¬ HasPendingIn α p

/-- Operation instance `id` is *eventually step-contention free* in `α` if either `id` completes
in `α`, or there exists a suffix of `α` in which only `id` takes steps (`main.tex`, Section 2). -/
@[expose]
def EventuallyStepContentionFree {impl : RWImpl P Val initMem O R S}
    (α : impl.InfiniteExec) (id : OpId P) : Prop :=
  CompletesIn α id ∨ ∃ N : ℕ, ∀ n ≥ N, ∀ id', TakesStepAt α n id' → id' = id

/-- **Definition 1** (`main.tex`, Section 3): operation instance `(id, o)` is *eventually
conflict-step-contention free* in `α` with respect to sequential object `obj` if either `id`
completes in `α`, or there exists a suffix of `α` in which no other operation `(id', o')` with
`Conflicts obj o o'` takes steps. -/
@[expose]
def EventuallyConflictStepContentionFree {Q : Type*} {impl : RWImpl P Val initMem O R S}
    (obj : ObjSpec O R Q) (α : impl.InfiniteExec) (id : OpId P) (o : O) : Prop :=
  CompletesIn α id ∨
    ∃ N : ℕ, ∀ n ≥ N, ∀ id' o', TakesOpStepAt α n id' o' → id' ≠ id → ¬ Conflicts obj o o'

/-- **Wait-freedom** (`main.tex`, Section 2): in every infinite execution `α`, every operation
instance invoked by a correct process completes in `α`. -/
@[expose]
def IsWaitFree (impl : RWImpl P Val initMem O R S) : Prop :=
  ∀ (α : impl.InfiniteExec) (id : OpId P) (o : O),
    InvokedIn α id o → IsCorrect α id.proc → CompletesIn α id

/-- **Obstruction-freedom (OF)** (`main.tex`, Section 2): in every infinite execution `α`, every
operation instance invoked by a correct process completes in `α` whenever it is eventually
step-contention free in `α`. -/
@[expose]
def IsObstructionFree (impl : RWImpl P Val initMem O R S) : Prop :=
  ∀ (α : impl.InfiniteExec) (id : OpId P) (o : O),
    InvokedIn α id o → IsCorrect α id.proc → EventuallyStepContentionFree α id → CompletesIn α id

/-- **Definition 2 (Conflict-obstruction-freedom, COF)** (`main.tex`, Section 3): in every
infinite execution `α`, every operation instance invoked by a correct process completes in `α`
whenever it is eventually conflict-step-contention free in `α`. -/
@[expose]
def IsConflictObstructionFree {Q : Type*} (obj : ObjSpec O R Q)
    (impl : RWImpl P Val initMem O R S) : Prop :=
  ∀ (α : impl.InfiniteExec) (id : OpId P) (o : O),
    InvokedIn α id o →
    IsCorrect α id.proc →
    EventuallyConflictStepContentionFree obj α id o →
    CompletesIn α id

end Semantics

end RWImpl

/-! ### Universal constructions in read-write shared memory (Section 4.2) -/

/-- Universe-lifted copy of a sequential object specification `obj : ObjSpec O R Q`. -/
@[expose]
def uliftObj.{u, v} {O R Q : Type v} (obj : ObjSpec O R Q) :
    ObjSpec (ULift.{u} O) (ULift.{u} R) (ULift.{u} Q) where
  init := ULift.up obj.init
  step o q :=
    let res := obj.step o.down q.down
    (ULift.up res.1, ULift.up res.2)

theorem commutesAt_uliftObj_iff.{u, v} {O R Q : Type v} (obj : ObjSpec O R Q)
    (q : ULift.{u} Q) (o o' : ULift.{u} O) :
    CommutesAt (uliftObj.{u} obj) q o o' ↔ CommutesAt obj q.down o.down o'.down := by
  simp only [commutesAt_iff, uliftObj, ULift.up.injEq]

theorem conflicts_uliftObj_iff.{u, v} {O R Q : Type v} (obj : ObjSpec O R Q)
    (o o' : ULift.{u} O) :
    Conflicts (uliftObj.{u} obj) o o' ↔ Conflicts obj o.down o'.down := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.down, fun hc => hq ((commutesAt_uliftObj_iff obj q o o').mpr hc)⟩
  · rintro ⟨q, hq⟩
    exact ⟨ULift.up q, fun hc => hq ((commutesAt_uliftObj_iff obj (ULift.up q) o o').mp hc)⟩

/-- A read-write shared-memory *universal construction* over processes `P` maps every sequential
object specification `obj : ObjSpec O R Q` (in universe `u`) to a read-write shared-memory
implementation of `obj` (with registers and local states in universe `w`) that is linearizable
(`main.tex`, Section 4.2). -/
structure RWUniversalConstruction.{u, v, w} (P : Type v) [DecidableEq P] where
  /-- Register index type chosen for object `obj`. -/
  RegIdx : ∀ {O R Q : Type u}, ObjSpec O R Q → Type w
  /-- Decidable equality on register indices. -/
  decRegIdx : ∀ {O R Q : Type u} (obj : ObjSpec O R Q), DecidableEq (RegIdx obj)
  /-- Value type of each register. -/
  RegVal : ∀ {O R Q : Type u} (obj : ObjSpec O R Q), RegIdx obj → Type w
  /-- Initial contents of each register. -/
  initMem : ∀ {O R Q : Type u} (obj : ObjSpec O R Q) (i : RegIdx obj), RegVal obj i
  /-- Process local state type. -/
  LocalState : ∀ {O R Q : Type u}, ObjSpec O R Q → Type w
  /-- Constructed read-write implementation of `obj`. -/
  impl : ∀ {O R Q : Type u} (obj : ObjSpec O R Q),
    RWImpl P (RegVal obj) (initMem obj) O R (LocalState obj)
  /-- Every constructed implementation is linearizable with respect to `obj`. -/
  linearizable : ∀ {O R Q : Type u} (obj : ObjSpec O R Q),
    let _ := decRegIdx obj
    (impl obj).IsLinearizable obj

/-- A universal construction is *conflict-obstruction-free* if every sequential object
implementation it produces satisfies conflict-obstruction-freedom (`main.tex`, Section 4.2). -/
@[expose]
def RWUniversalConstruction.IsConflictObstructionFree.{u, v, w} {P : Type v} [DecidableEq P]
    (U : RWUniversalConstruction.{u, v, w} P) : Prop :=
  ∀ {O R Q : Type u} (obj : ObjSpec O R Q),
    let _ := U.decRegIdx obj
    (U.impl obj).IsConflictObstructionFree obj

end Papers.arxiv_2602_04013
