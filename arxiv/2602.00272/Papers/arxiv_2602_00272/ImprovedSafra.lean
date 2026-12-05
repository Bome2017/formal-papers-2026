module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wan Fokkink, Georgios Karlos, Andy S.
   Tatman, "A Fault-Tolerant Version of Safra's Termination Detection Algorithm",
   arXiv:2602.00272, https://arxiv.org/abs/2602.00272. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2602_00272.RingOrder
import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Function.Basic

/-!
# Improved Failure-Sensitive Safra Termination Detection Algorithm

This module formalizes the system model (Section 3) and the improved failure-sensitive version of
Safra's termination detection algorithm (Section 4, Algorithms 1–4, `main.tex:171-228`) from
Wan Fokkink, Georgios Karlos, and Andy S. Tatman, *A Fault-Tolerant Version of Safra's Termination
Detection Algorithm* (`arXiv:2602.00272`), together with the concrete 3-node execution of Example 1
(, `main.tex:230-256`).

The transition system is instantiated as a deterministic `Cslib.LTS` over unordered basic-message
multisets (`Multiset (BasicMsg N)`), supporting decentralized basic computations with arbitrary
initial active node sets (`initActive : Fin N → Bool`).

## Main definitions

* `Papers.arxiv_2602_00272.BasicMsg`: in-flight basic message carrying sender, receiver, and
  piggybacked sequence number `seq_m` (shared with the fault-tolerant algorithm).
* `Papers.arxiv_2602_00272.SafraToken`, `Papers.arxiv_2602_00272.SafraNodeState`,
  `Papers.arxiv_2602_00272.SafraState`: token, local node state, and global network
  configuration for Algorithms 1–4.
* `Papers.arxiv_2602_00272.safraInitState`: initial configuration (`Algorithm 1`,
  `main.tex:171-187`) parameterized by `initActive`.
* `Papers.arxiv_2602_00272.SafraAction`, `Papers.arxiv_2602_00272.safraStep?`,
  `Papers.arxiv_2602_00272.safraRunTrace?`, `Papers.arxiv_2602_00272.safraLTS`,
  `Papers.arxiv_2602_00272.SafraReachable`: executable transition function, `Cslib.LTS`, and
  reachability predicate.
* `Papers.arxiv_2602_00272.SafraState.Terminated`: basic-algorithm termination predicate
  (`main.tex:143`: all nodes passive and no basic messages in transit).

## Main results

* `Papers.arxiv_2602_00272.safraLTS_mtr_iff_runTrace?`: multistep transitions in `safraLTS`
  coincide with `safraRunTrace?`.
* `Papers.arxiv_2602_00272.SafraState.Terminated.step`: termination is a stable property.
* `Papers.arxiv_2602_00272.example1_fs_run`: certified 3-node trace reproducing Example 1
  (, `main.tex:230-256`).
-/

public section

namespace Papers.arxiv_2602_00272

open Cslib

/-- An in-flight basic message carrying sender `src`, recipient `dst`, and piggybacked sequence
number `seq` (`seq_m` in Algorithms 2–3 and 6–7, `main.tex:193,347`). -/
@[ext]
structure BasicMsg (N : ℕ) where
  /-- Sender node ID. -/
  src : Fin N
  /-- Recipient node ID. -/
  dst : Fin N
  /-- Sequence number `seq_m` attached by the sender. -/
  seq : ℕ
  deriving @[expose] DecidableEq, Repr

/-- Control token in the improved failure-sensitive Safra algorithm (Section 4,
`main.tex:154-166`). -/
@[ext]
structure SafraToken (N : ℕ) where
  /-- Accumulated message count `count_t`. -/
  count : ℤ
  /-- Furthest black boundary node `black_t`. -/
  black : Fin N
  deriving @[expose] DecidableEq, Repr

/-- Local state of a node in the improved failure-sensitive Safra algorithm (Algorithms 1–4,
`main.tex:171-227`). -/
@[ext]
structure SafraNodeState (N : ℕ) where
  /-- Whether the node is active (`¬ passive_i`). -/
  active : Bool
  /-- Outgoing minus incoming basic messages since the last token forwarding (`count_i`). -/
  count : ℤ
  /-- Local black boundary node (`black_i`). -/
  black : Fin N
  /-- Number of times this node has forwarded the token (`seq_i`). -/
  seq : ℕ
  deriving @[expose] DecidableEq, Repr

/-- Global configuration of an asynchronous ring running the improved failure-sensitive Safra
algorithm (Section 4, Algorithms 1–4). -/
@[ext]
structure SafraState (N : ℕ) where
  /-- Local state of each node `i : Fin N`. -/
  node : Fin N → SafraNodeState N
  /-- Unordered multiset of basic messages currently in transit. -/
  basicMsgs : Multiset (BasicMsg N)
  /-- In-transit token paired with its target node `dst`, or `none` before `initSend` / after
  termination announcement. -/
  token : Option (Fin N × SafraToken N)
  /-- Whether initiator node `0` has completed the initial token dispatch of `Initialization_0`. -/
  initDone : Bool
  /-- Node that has called `Announce`, if any. -/
  announced : Option (Fin N)

/-- Initial configuration for Algorithms 1–4 (`Initialization_i`, `main.tex:173-175`) with
arbitrary initial activity `initActive` (supporting decentralized basic algorithms). -/
@[expose]
def safraInitState {N : ℕ} (initActive : Fin N → Bool) : SafraState N where
  node i := { active := initActive i, count := 0, black := i, seq := 0 }
  basicMsgs := 0
  token := none
  initDone := false
  announced := none

@[simp]
theorem safraInitState_node {N : ℕ} (initActive : Fin N → Bool) (i : Fin N) :
    (safraInitState initActive).node i =
      { active := initActive i, count := 0, black := i, seq := 0 } := rfl

@[simp]
theorem safraInitState_basicMsgs {N : ℕ} (initActive : Fin N → Bool) :
    (safraInitState initActive).basicMsgs = 0 := rfl

@[simp]
theorem safraInitState_token {N : ℕ} (initActive : Fin N → Bool) :
    (safraInitState initActive).token = none := rfl

@[simp]
theorem safraInitState_initDone {N : ℕ} (initActive : Fin N → Bool) :
    (safraInitState initActive).initDone = false := rfl

@[simp]
theorem safraInitState_announced {N : ℕ} (initActive : Fin N → Bool) :
    (safraInitState initActive).announced = none := rfl

/-- Transition labels for the improved failure-sensitive Safra algorithm (Section 3 & Algorithms
1–4). -/
inductive SafraAction (N : ℕ) where
  /-- Initiator `0` finishes `Initialization_0` once passive (`main.tex:176-185`). -/
  | initSend
  /-- Active node `src` sends a basic message to distinct node `dst` (`Algorithm 2`,
  `main.tex:191-196`). -/
  | sendBasic (src dst : Fin N)
  /-- Node `dst` receives in-flight basic message `⟨src, dst, mSeq⟩` (`Algorithm 3`,
  `main.tex:200-207`). -/
  | recvBasic (src dst : Fin N) (mSeq : ℕ)
  /-- Active node `i` performs an internal basic-algorithm event (`main.tex:139`). -/
  | internal (i : Fin N)
  /-- Active node `i` terminates locally and becomes passive (`main.tex:139`). -/
  | becomePassive (i : Fin N)
  /-- Passive node `i` processes the arriving token (`Algorithm 4`, `main.tex:211-227`). -/
  | recvToken (i : Fin N)
  deriving @[expose] DecidableEq, Repr

namespace SafraState

variable {N : ℕ}

/-- Post-state of `SafraAction.initSend` (`Algorithm 1`, lines 4–5, `main.tex:178-185`). Note that
`black_0` is left unchanged, matching the pseudocode verbatim. -/
@[expose]
def initSendState [NeZero N] (s : SafraState N) : SafraState N where
  node := Function.update s.node 0 { s.node 0 with count := 0, seq := 1 }
  basicMsgs := s.basicMsgs
  token := some (ringNext (0 : Fin N), { count := (s.node 0).count, black := lastNode })
  initDone := true
  announced := s.announced

@[simp]
theorem initSendState_node [NeZero N] (s : SafraState N) :
    s.initSendState.node = Function.update s.node 0 { s.node 0 with count := 0, seq := 1 } := rfl

@[simp]
theorem initSendState_basicMsgs [NeZero N] (s : SafraState N) :
    s.initSendState.basicMsgs = s.basicMsgs := rfl

@[simp]
theorem initSendState_token [NeZero N] (s : SafraState N) :
    s.initSendState.token =
      some (ringNext (0 : Fin N), { count := (s.node 0).count, black := lastNode }) := rfl

@[simp]
theorem initSendState_initDone [NeZero N] (s : SafraState N) :
    s.initSendState.initDone = true := rfl

@[simp]
theorem initSendState_announced [NeZero N] (s : SafraState N) :
    s.initSendState.announced = s.announced := rfl

/-- Post-state of `SafraAction.sendBasic src dst` (`Algorithm 2`, `main.tex:193-195`). -/
@[expose]
def sendBasicState (s : SafraState N) (src dst : Fin N) : SafraState N where
  node := Function.update s.node src { s.node src with count := (s.node src).count + 1 }
  basicMsgs := ⟨src, dst, (s.node src).seq⟩ ::ₘ s.basicMsgs
  token := s.token
  initDone := s.initDone
  announced := s.announced

@[simp]
theorem sendBasicState_node (s : SafraState N) (src dst : Fin N) :
    (s.sendBasicState src dst).node =
      Function.update s.node src { s.node src with count := (s.node src).count + 1 } := rfl

@[simp]
theorem sendBasicState_basicMsgs (s : SafraState N) (src dst : Fin N) :
    (s.sendBasicState src dst).basicMsgs = ⟨src, dst, (s.node src).seq⟩ ::ₘ s.basicMsgs := rfl

@[simp]
theorem sendBasicState_token (s : SafraState N) (src dst : Fin N) :
    (s.sendBasicState src dst).token = s.token := rfl

@[simp]
theorem sendBasicState_initDone (s : SafraState N) (src dst : Fin N) :
    (s.sendBasicState src dst).initDone = s.initDone := rfl

@[simp]
theorem sendBasicState_announced (s : SafraState N) (src dst : Fin N) :
    (s.sendBasicState src dst).announced = s.announced := rfl

/-- Offending-message test of `ReceiveBasicMessage_i` (`Algorithm 3`, line 1,
`main.tex:202-204`). -/
@[expose]
def isOffending (dst src : Fin N) (dstSeq mSeq : ℕ) : Bool :=
  decide (mSeq = dstSeq + 1 ∨ (src > dst ∧ mSeq = dstSeq))

theorem isOffending_eq_true_iff (dst src : Fin N) (dstSeq mSeq : ℕ) :
    isOffending dst src dstSeq mSeq = true ↔ mSeq = dstSeq + 1 ∨ (src > dst ∧ mSeq = dstSeq) := by
  simp [isOffending]

/-- Post-state of `SafraAction.recvBasic src dst mSeq` (`Algorithm 3`, `main.tex:202-206`). -/
@[expose]
def recvBasicState (s : SafraState N) (src dst : Fin N) (mSeq : ℕ) : SafraState N :=
  let nd := s.node dst
  let newBlack :=
    if isOffending dst src nd.seq mSeq then furthest dst nd.black src else nd.black
  { node := Function.update s.node dst
      { nd with active := true, black := newBlack, count := nd.count - 1 }
    basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩
    token := s.token
    initDone := s.initDone
    announced := s.announced }

@[simp]
theorem recvBasicState_node (s : SafraState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).node =
      Function.update s.node dst
        { s.node dst with
          active := true,
          black := if isOffending dst src (s.node dst).seq mSeq then
            furthest dst (s.node dst).black src else (s.node dst).black,
          count := (s.node dst).count - 1 } := rfl

@[simp]
theorem recvBasicState_basicMsgs (s : SafraState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).basicMsgs = s.basicMsgs.erase ⟨src, dst, mSeq⟩ := rfl

@[simp]
theorem recvBasicState_token (s : SafraState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).token = s.token := rfl

@[simp]
theorem recvBasicState_initDone (s : SafraState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).initDone = s.initDone := rfl

@[simp]
theorem recvBasicState_announced (s : SafraState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).announced = s.announced := rfl

/-- Post-state of `SafraAction.becomePassive i`. -/
@[expose]
def becomePassiveState (s : SafraState N) (i : Fin N) : SafraState N where
  node := Function.update s.node i { s.node i with active := false }
  basicMsgs := s.basicMsgs
  token := s.token
  initDone := s.initDone
  announced := s.announced

@[simp]
theorem becomePassiveState_node (s : SafraState N) (i : Fin N) :
    (s.becomePassiveState i).node = Function.update s.node i { s.node i with active := false } :=
  rfl

@[simp]
theorem becomePassiveState_basicMsgs (s : SafraState N) (i : Fin N) :
    (s.becomePassiveState i).basicMsgs = s.basicMsgs := rfl

@[simp]
theorem becomePassiveState_token (s : SafraState N) (i : Fin N) :
    (s.becomePassiveState i).token = s.token := rfl

@[simp]
theorem becomePassiveState_initDone (s : SafraState N) (i : Fin N) :
    (s.becomePassiveState i).initDone = s.initDone := rfl

@[simp]
theorem becomePassiveState_announced (s : SafraState N) (i : Fin N) :
    (s.becomePassiveState i).announced = s.announced := rfl

/-- Post-state of `SafraAction.recvToken i` on arriving token `tok` (`Algorithm 4`,
`main.tex:214-226`). -/
@[expose]
def recvTokenState [NeZero N] (s : SafraState N) (i : Fin N) (tok : SafraToken N) :
    SafraState N :=
  let nd := s.node i
  let newCount := tok.count + nd.count
  let newBlack := furthest i nd.black tok.black
  if newCount = 0 ∧ newBlack = i then
    { node := Function.update s.node i { nd with black := newBlack }
      basicMsgs := s.basicMsgs
      token := none
      initDone := s.initDone
      announced := some i }
  else
    { node := Function.update s.node i
        { nd with count := 0, black := i, seq := nd.seq + 1 }
      basicMsgs := s.basicMsgs
      token := some (ringNext i, { count := newCount, black := furthest i newBlack (ringNext i) })
      initDone := s.initDone
      announced := s.announced }

theorem recvTokenState_of_announce [NeZero N] (s : SafraState N) (i : Fin N) (tok : SafraToken N)
    (h : tok.count + (s.node i).count = 0 ∧ furthest i (s.node i).black tok.black = i) :
    s.recvTokenState i tok =
      { node := Function.update s.node i { s.node i with black := i }
        basicMsgs := s.basicMsgs
        token := none
        initDone := s.initDone
        announced := some i } := by
  unfold recvTokenState
  simp [h]

theorem recvTokenState_of_forward [NeZero N] (s : SafraState N) (i : Fin N) (tok : SafraToken N)
    (h : ¬ (tok.count + (s.node i).count = 0 ∧ furthest i (s.node i).black tok.black = i)) :
    s.recvTokenState i tok =
      { node := Function.update s.node i
          { s.node i with count := 0, black := i, seq := (s.node i).seq + 1 }
        basicMsgs := s.basicMsgs
        token := some (ringNext i,
          { count := tok.count + (s.node i).count,
            black := furthest i (furthest i (s.node i).black tok.black) (ringNext i) })
        initDone := s.initDone
        announced := s.announced } := by
  unfold recvTokenState
  simp [h]

/-- Termination of the basic algorithm in the failure-free model (`main.tex:81,143`): every node is
passive and no basic messages are in transit. -/
@[expose]
def Terminated (s : SafraState N) : Prop :=
  (∀ i : Fin N, (s.node i).active = false) ∧ s.basicMsgs = 0

instance instDecidableTerminated (s : SafraState N) : Decidable s.Terminated :=
  inferInstanceAs (Decidable ((∀ i : Fin N, (s.node i).active = false) ∧ s.basicMsgs = 0))

end SafraState

/-- Executable single-step transition evaluator for the improved failure-sensitive Safra algorithm
(`Algorithms 1–4`, `main.tex:171-227`). -/
@[expose]
def safraStep? {N : ℕ} [NeZero N] (s : SafraState N) : SafraAction N → Option (SafraState N)
  | .initSend =>
    if s.initDone = false ∧ (s.node 0).active = false ∧ s.announced = none then
      some s.initSendState
    else
      none
  | .sendBasic src dst =>
    if (s.node src).active = true ∧ src ≠ dst then
      some (s.sendBasicState src dst)
    else
      none
  | .recvBasic src dst mSeq =>
    if ⟨src, dst, mSeq⟩ ∈ s.basicMsgs then
      some (s.recvBasicState src dst mSeq)
    else
      none
  | .internal i =>
    if (s.node i).active = true then some s else none
  | .becomePassive i =>
    if (s.node i).active = true then some (s.becomePassiveState i) else none
  | .recvToken i =>
    match s.token with
    | some (dst, tok) =>
      if dst = i ∧ (s.node i).active = false ∧ s.announced = none then
        some (s.recvTokenState i tok)
      else
        none
    | none => none

/-- Execute a finite action trace `tr` from `s` under `safraStep?`. -/
@[expose]
def safraRunTrace? {N : ℕ} [NeZero N] (s : SafraState N) (tr : List (SafraAction N)) :
    Option (SafraState N) :=
  tr.foldlM safraStep? s

/-- Labelled transition system (`Cslib.LTS`) for the improved failure-sensitive Safra algorithm. -/
@[expose]
def safraLTS (N : ℕ) [NeZero N] : LTS (SafraState N) (SafraAction N) where
  Tr s a s' := safraStep? s a = some s'

/-- Determinism of `safraLTS`: every action at a state has at most one successor. -/
instance instDeterministicSafraLTS (N : ℕ) [NeZero N] : (safraLTS N).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)

/-- Reachability from `safraInitState initActive` in `safraLTS N`. -/
@[expose]
def SafraReachable {N : ℕ} [NeZero N] (initActive : Fin N → Bool) (s : SafraState N) : Prop :=
  (safraLTS N).CanReach (safraInitState initActive) s

theorem SafraReachable.init {N : ℕ} [NeZero N] (initActive : Fin N → Bool) :
    SafraReachable initActive (safraInitState initActive) :=
  LTS.CanReach.refl (safraLTS N) (safraInitState initActive)

theorem SafraReachable.step {N : ℕ} [NeZero N] {initActive : Fin N → Bool}
    {s s' : SafraState N} {a : SafraAction N}
    (hr : SafraReachable initActive s) (htr : (safraLTS N).Tr s a s') :
    SafraReachable initActive s' := by
  obtain ⟨tr, hmtr⟩ := hr
  exact ⟨tr ++ [a], hmtr.stepR (safraLTS N) htr⟩

theorem SafraReachable.mtr {N : ℕ} [NeZero N] {initActive : Fin N → Bool}
    {s s' : SafraState N} {tr : List (SafraAction N)}
    (hr : SafraReachable initActive s) (hmtr : (safraLTS N).MTr s tr s') :
    SafraReachable initActive s' := by
  obtain ⟨tr₀, hmtr₀⟩ := hr
  exact ⟨tr₀ ++ tr, hmtr₀.comp (safraLTS N) hmtr⟩

/-- Multi-step transitions in `safraLTS N` coincide with executable `safraRunTrace?` evaluation. -/
theorem safraLTS_mtr_iff_runTrace? {N : ℕ} [NeZero N] {s s' : SafraState N}
    {tr : List (SafraAction N)} :
    (safraLTS N).MTr s tr s' ↔ safraRunTrace? s tr = some s' := by
  induction tr generalizing s with
  | nil => simp [safraRunTrace?, eq_comm]
  | cons a tr ih =>
    simp only [LTS.MTr.cons_iff, ih]
    simp only [safraRunTrace?, safraLTS, List.foldlM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff]

/-- Transition characterization for `SafraAction.initSend`. -/
theorem safraTr_initSend_iff {N : ℕ} [NeZero N] {s s' : SafraState N} :
    (safraLTS N).Tr s .initSend s' ↔
      (s.initDone = false ∧ (s.node 0).active = false ∧ s.announced = none) ∧
        s.initSendState = s' := by
  simp [safraLTS, safraStep?]

/-- Transition characterization for `SafraAction.sendBasic`. -/
theorem safraTr_sendBasic_iff {N : ℕ} [NeZero N] {s s' : SafraState N} {src dst : Fin N} :
    (safraLTS N).Tr s (.sendBasic src dst) s' ↔
      ((s.node src).active = true ∧ src ≠ dst) ∧ s.sendBasicState src dst = s' := by
  simp [safraLTS, safraStep?]

/-- Transition characterization for `SafraAction.recvBasic`. -/
theorem safraTr_recvBasic_iff {N : ℕ} [NeZero N] {s s' : SafraState N} {src dst : Fin N}
    {mSeq : ℕ} :
    (safraLTS N).Tr s (.recvBasic src dst mSeq) s' ↔
      ⟨src, dst, mSeq⟩ ∈ s.basicMsgs ∧ s.recvBasicState src dst mSeq = s' := by
  simp [safraLTS, safraStep?]

/-- Transition characterization for `SafraAction.internal`. -/
theorem safraTr_internal_iff {N : ℕ} [NeZero N] {s s' : SafraState N} {i : Fin N} :
    (safraLTS N).Tr s (.internal i) s' ↔ (s.node i).active = true ∧ s = s' := by
  simp [safraLTS, safraStep?]

/-- Transition characterization for `SafraAction.becomePassive`. -/
theorem safraTr_becomePassive_iff {N : ℕ} [NeZero N] {s s' : SafraState N} {i : Fin N} :
    (safraLTS N).Tr s (.becomePassive i) s' ↔
      (s.node i).active = true ∧ s.becomePassiveState i = s' := by
  simp [safraLTS, safraStep?]

/-- Transition characterization for `SafraAction.recvToken`. -/
theorem safraTr_recvToken_iff {N : ℕ} [NeZero N] {s s' : SafraState N} {i : Fin N} :
    (safraLTS N).Tr s (.recvToken i) s' ↔
      ∃ tok : SafraToken N,
        s.token = some (i, tok) ∧ (s.node i).active = false ∧ s.announced = none ∧
          s.recvTokenState i tok = s' := by
  simp only [safraLTS, safraStep?]
  cases htok : s.token with
  | none => simp
  | some p =>
    rcases p with ⟨dst, tok⟩
    by_cases hcond : dst = i ∧ (s.node i).active = false ∧ s.announced = none
    · rcases hcond with ⟨rfl, hact, hann⟩
      simp [hact, hann]
    · simp only [hcond, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
      rintro tok' ⟨hpair, hact, hann, _⟩
      have hdst : dst = i := (Prod.mk.inj (Option.some.inj hpair)).1
      exact hcond ⟨hdst, hact, hann⟩

/-- Stability of basic-algorithm termination: once `s.Terminated` holds, every enabled transition
is a control step (`initSend` or `recvToken`) and preserves `Terminated`. -/
theorem SafraState.Terminated.step {N : ℕ} [NeZero N] {s s' : SafraState N} {a : SafraAction N}
    (hterm : s.Terminated) (htr : (safraLTS N).Tr s a s') :
    (a = .initSend ∨ ∃ i, a = .recvToken i) ∧ s'.Terminated := by
  cases a with
  | initSend =>
    obtain ⟨_, rfl⟩ := safraTr_initSend_iff.mp htr
    refine ⟨Or.inl rfl, fun j => ?_, hterm.2⟩
    by_cases hj : j = 0 <;> simp [SafraState.initSendState, hj, hterm.1]
  | sendBasic src dst =>
    obtain ⟨⟨hact, _⟩, _⟩ := safraTr_sendBasic_iff.mp htr
    simp [hterm.1 src] at hact
  | recvBasic src dst mSeq =>
    obtain ⟨hmem, _⟩ := safraTr_recvBasic_iff.mp htr
    simp [hterm.2] at hmem
  | internal i =>
    obtain ⟨hact, _⟩ := safraTr_internal_iff.mp htr
    simp [hterm.1 i] at hact
  | becomePassive i =>
    obtain ⟨hact, _⟩ := safraTr_becomePassive_iff.mp htr
    simp [hterm.1 i] at hact
  | recvToken i =>
    obtain ⟨tok, _, _, _, rfl⟩ := safraTr_recvToken_iff.mp htr
    refine ⟨Or.inr ⟨i, rfl⟩, fun j => ?_, ?_⟩
    · simp only [SafraState.recvTokenState]
      split_ifs <;> by_cases hj : j = i <;> simp [hj, hterm.1]
    · simp only [SafraState.recvTokenState]
      split_ifs <;> exact hterm.2

/-- Stability of `SafraState.Terminated` across multi-step transitions. -/
theorem SafraState.Terminated.mtr {N : ℕ} [NeZero N] {s s' : SafraState N}
    {tr : List (SafraAction N)} (hterm : s.Terminated) (hmtr : (safraLTS N).MTr s tr s') :
    s'.Terminated := by
  induction hmtr with
  | refl => exact hterm
  | stepL htr _ ih => exact ih (hterm.step htr).2

/-! ### Example 1 (, `main.tex:230-256`) -/

/-- Exact 12-step action trace of Example 1 (, `main.tex:230-256`) on a ring of
3 nodes where initially only node `2` is active. -/
@[expose]
def example1Trace : List (SafraAction 3) :=
  [ .sendBasic 2 1,
    .becomePassive 2,
    .initSend,
    .recvToken 1,
    .recvToken 2,
    .recvBasic 2 1 0,
    .sendBasic 1 0,
    .recvBasic 1 0 1,
    .becomePassive 0,
    .recvToken 0,
    .becomePassive 1,
    .recvToken 1 ]

/-- Certified execution of Example 1 (, `main.tex:230-256`): starting from only
node `2` active on a 3-node ring, executing the paper's trace reaches a terminated state where node
`1` announces termination (with `count_t = 0` and `black_1 = black_t = 1`). -/
theorem example1_fs_run :
    ∃ s : SafraState 3,
      (safraLTS 3).MTr (safraInitState (fun i => decide (i = 2))) example1Trace s ∧
        s.announced = some 1 ∧ s.Terminated := by
  let s₀ : SafraState 3 := safraInitState (fun i => decide (i = 2))
  have hrun : (safraRunTrace? s₀ example1Trace).isSome := by decide
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrun
  refine ⟨s, safraLTS_mtr_iff_runTrace?.mpr hs, ?_, ?_⟩
  · have hcheck : (safraRunTrace? s₀ example1Trace).map (fun st => st.announced) = some (some 1) :=
      by decide
    rw [hs] at hcheck
    exact Option.some.inj hcheck
  · have hcheck : (safraRunTrace? s₀ example1Trace).map
        (fun st => decide st.Terminated) = some true := by decide
    rw [hs] at hcheck
    exact of_decide_eq_true (Option.some.inj hcheck)

end Papers.arxiv_2602_00272
