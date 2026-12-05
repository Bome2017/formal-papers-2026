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

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import CslibFrontier.Computability.Distributed.FailureDetectors.Hierarchy
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2602_00272.ImprovedSafra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Function.Basic

/-!
# Fault-Tolerant Version of Safra's Termination Detection Algorithm

This module formalizes the fault-tolerant version of Safra's termination detection algorithm
(Section 5, Algorithms 5–10, `main.tex:317-463`) from Wan Fokkink, Georgios Karlos, and
Andy S. Tatman, *A Fault-Tolerant Version of Safra's Termination Detection Algorithm*
(`arXiv:2602.00272`), together with:

1. Direct connection from infinite executions (`Cslib.LTS.OmegaExecution`) to Chandra–Toueg
   failure patterns and perfect failure detector histories
   (`Cslib.Distributed.FailureDetectors.FailurePattern`, `DetectorHistory`, `IsPerfect`).
2. Certified execution of **Example 2** (, `main.tex:507-517`) on a faulty
   3-node ring where node `0` crashes and node `2` announces termination while a stale message
   from node `0` remains in transit and is subsequently ignored by node `1`.
3. Certified counterexample reproducing the `[KFF21]` corner-case bug found via model checking in
   Section 6 (`main.tex:556-558`): omitting line 6 of `NewSuccessor_i`
   (`Crashed_i ← Crashed_i ∪ Report_i; Report_i ← ∅`) allows a sole surviving node on a 2-node
   ring to announce termination and then become active again upon receiving a message from the
   crashed node.

## Main definitions

* `Papers.arxiv_2602_00272.FTToken`, `Papers.arxiv_2602_00272.FTNodeState`,
  `Papers.arxiv_2602_00272.FTState`: token, local node state (including per-peer counters
  `count_i^j`, `Crashed_i`, `Report_i`, `next_i`, and stored last forwarded token), and global
  configuration for Algorithms 5–10.
* `Papers.arxiv_2602_00272.ftInitState`: initial configuration (`Algorithm 5`,
  `main.tex:317-338`) parameterized by `initActive`.
* `Papers.arxiv_2602_00272.FTAction`, `Papers.arxiv_2602_00272.ftStep?`,
  `Papers.arxiv_2602_00272.ftRunTrace?`, `Papers.arxiv_2602_00272.ftLTS`,
  `Papers.arxiv_2602_00272.FTReachable`: executable transition system, `Cslib.LTS`, and
  reachability predicate.
* `Papers.arxiv_2602_00272.FTState.Terminated`: fault-tolerant termination predicate
  (`main.tex:143`): all alive nodes are passive and for every basic message in transit, the
  destination has crashed or knows that the sender has crashed (`m.src ∈ Crashed_{m.dst}`).
* `Papers.arxiv_2602_00272.ftFailurePattern`, `Papers.arxiv_2602_00272.ftDetectorHistory`:
  Chandra–Toueg `FailurePattern (Fin N)` and `DetectorHistory (Fin N)` induced by an
  `OmegaExecution` of `ftLTS N`.

## Main results

* `Papers.arxiv_2602_00272.ftLTS_mtr_iff_runTrace?`: multi-step transitions in `ftLTS N`
  coincide with `ftRunTrace?`.
* `Papers.arxiv_2602_00272.FTState.Terminated.step`: fault-tolerant termination is stable under
  all transitions.
* `Papers.arxiv_2602_00272.example2_ft_run`: certified execution reproducing Example 2
  (, `main.tex:507-517`).
* `Papers.arxiv_2602_00272.kff21_omission_counterexample`: certified 2-node execution
  reproducing the Section 6 bug (`main.tex:556-558`) when line 6 of `NewSuccessor_i` is omitted.
-/

public section

namespace Papers.arxiv_2602_00272

open Cslib Cslib.Distributed.FailureDetectors

/-- Control token in the fault-tolerant version of Safra's algorithm (Section 5,
`main.tex:284-298`). -/
@[ext]
structure FTToken (N : ℕ) where
  /-- Per-node accumulated message counts `[count_t^0, …, count_t^{N-1}]`. -/
  count : Fin N → ℤ
  /-- Furthest black boundary node `black_t`. -/
  black : Fin N
  /-- Round sequence number `seq_t`. -/
  seq : ℕ
  /-- Set of crashed nodes currently being propagated by the token (`Crashed_t`). -/
  crashed : Finset (Fin N)

/-- Computable decidable equality for `FTToken N`. -/
instance instDecidableEqFTToken {N : ℕ} : DecidableEq (FTToken N) :=
  fun t₁ t₂ =>
    decidable_of_iff
      ((∀ j : Fin N, t₁.count j = t₂.count j) ∧ t₁.black = t₂.black ∧
        t₁.seq = t₂.seq ∧ t₁.crashed = t₂.crashed)
      ⟨fun ⟨hc, hb, hs, hcr⟩ => FTToken.ext (funext hc) hb hs hcr,
        fun h => h ▸ ⟨fun _ => rfl, rfl, rfl, rfl⟩⟩

/-- Local state of node `i` in the fault-tolerant Safra algorithm (Algorithms 5–10,
`main.tex:317-463`). -/
@[ext]
structure FTNodeState (N : ℕ) where
  /-- Whether the node is active (`¬ passive_i`). -/
  active : Bool
  /-- Per-peer message counters `count_i^j` (messages sent to `j` minus received from `j`). -/
  count : Fin N → ℤ
  /-- Local black boundary node (`black_i`). -/
  black : Fin N
  /-- Highest token sequence number forwarded so far (`seq_i`). -/
  seq : ℕ
  /-- Current clockwise ring successor (`next_i`). -/
  next : Fin N
  /-- Set of crashed nodes already processed and reported via the token (`Crashed_i`). -/
  knownCrashed : Finset (Fin N)
  /-- Set of crashed nodes detected locally but not yet reported via the token (`Report_i`). -/
  report : Finset (Fin N)
  /-- Stored local copy of the last token forwarded by this node (`main.tex:291-292`). -/
  lastTok : FTToken N

/-- Computable decidable equality for `FTNodeState N`. -/
instance instDecidableEqFTNodeState {N : ℕ} : DecidableEq (FTNodeState N) :=
  fun n₁ n₂ =>
    decidable_of_iff
      (n₁.active = n₂.active ∧ (∀ j : Fin N, n₁.count j = n₂.count j) ∧
        n₁.black = n₂.black ∧ n₁.seq = n₂.seq ∧ n₁.next = n₂.next ∧
        n₁.knownCrashed = n₂.knownCrashed ∧ n₁.report = n₂.report ∧ n₁.lastTok = n₂.lastTok)
      ⟨fun ⟨ha, hc, hb, hs, hnx, hkc, hrp, hlt⟩ =>
          FTNodeState.ext ha (funext hc) hb hs hnx hkc hrp hlt,
        fun h => h ▸ ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Global configuration of an asynchronous crash-prone network running the fault-tolerant Safra
algorithm (Section 5, Algorithms 5–10). -/
@[ext]
structure FTState (N : ℕ) where
  /-- Set of nodes that have permanently crashed. -/
  crashed : Finset (Fin N)
  /-- Local state of each node `i : Fin N` (frozen once `i ∈ crashed`). -/
  node : Fin N → FTNodeState N
  /-- Unordered multiset of basic messages currently in transit. -/
  basicMsgs : Multiset (BasicMsg N)
  /-- Unordered multiset of control tokens in transit, each paired with its recipient node ID. -/
  tokens : Multiset (Fin N × FTToken N)
  /-- Node that has announced termination, if any. -/
  announced : Option (Fin N)

/-- Initial token created by initiator node `0` in `Initialization_0` (`Algorithm 5`,
`main.tex:331-335`). -/
@[expose]
def ftInitToken (N : ℕ) [NeZero N] : FTToken N where
  count := fun _ => 0
  black := lastNode
  seq := 1
  crashed := ∅

@[simp]
theorem ftInitToken_count (N : ℕ) [NeZero N] : (ftInitToken N).count = fun _ => 0 := rfl

@[simp]
theorem ftInitToken_black (N : ℕ) [NeZero N] : (ftInitToken N).black = lastNode := rfl

@[simp]
theorem ftInitToken_seq (N : ℕ) [NeZero N] : (ftInitToken N).seq = 1 := rfl

@[simp]
theorem ftInitToken_crashed (N : ℕ) [NeZero N] : (ftInitToken N).crashed = ∅ := rfl

/-- Initial configuration for Algorithms 5–10 (`Algorithm 5`, `main.tex:317-338`) parameterized by
arbitrary initial active node set `initActive`. Initiator `0` holds the initial token `ftInitToken`
ready for `ReceiveToken_0` once passive. -/
@[expose]
def ftInitState {N : ℕ} [NeZero N] (initActive : Fin N → Bool) : FTState N where
  crashed := ∅
  node i :=
    { active := initActive i
      count := fun _ => 0
      black := i
      seq := 0
      next := ringNext i
      knownCrashed := ∅
      report := ∅
      lastTok :=
        { count := fun _ => 0
          black := if i = 0 then lastNode else i
          seq := if i = 0 then 1 else 0
          crashed := ∅ } }
  basicMsgs := 0
  tokens := {(0, ftInitToken N)}
  announced := none

@[simp]
theorem ftInitState_crashed {N : ℕ} [NeZero N] (initActive : Fin N → Bool) :
    (ftInitState initActive).crashed = ∅ := rfl

@[simp]
theorem ftInitState_node {N : ℕ} [NeZero N] (initActive : Fin N → Bool) (i : Fin N) :
    (ftInitState initActive).node i =
      { active := initActive i, count := fun _ => 0, black := i, seq := 0, next := ringNext i,
        knownCrashed := ∅, report := ∅,
        lastTok :=
          { count := fun _ => 0, black := if i = 0 then lastNode else i,
            seq := if i = 0 then 1 else 0, crashed := ∅ } } := rfl

@[simp]
theorem ftInitState_basicMsgs {N : ℕ} [NeZero N] (initActive : Fin N → Bool) :
    (ftInitState initActive).basicMsgs = 0 := rfl

@[simp]
theorem ftInitState_tokens {N : ℕ} [NeZero N] (initActive : Fin N → Bool) :
    (ftInitState initActive).tokens = {(0, ftInitToken N)} := rfl

@[simp]
theorem ftInitState_announced {N : ℕ} [NeZero N] (initActive : Fin N → Bool) :
    (ftInitState initActive).announced = none := rfl

/-- Transition labels for the fault-tolerant Safra algorithm (Section 3 & Algorithms 5–10). -/
inductive FTAction (N : ℕ) where
  /-- Alive active node `src` sends a basic message to distinct node `dst` (`Algorithm 6`,
  `main.tex:344-351`). -/
  | sendBasic (src dst : Fin N)
  /-- Alive node `dst` receives in-flight basic message `⟨src, dst, mSeq⟩` (`Algorithm 7`,
  `main.tex:357-367`). Messages from `Crashed_dst` are ignored (`main.tex:141-142`). -/
  | recvBasic (src dst : Fin N) (mSeq : ℕ)
  /-- Alive active node `i` performs an internal basic-algorithm event (`main.tex:139`). -/
  | internal (i : Fin N)
  /-- Alive active node `i` terminates locally and becomes passive (`main.tex:139`). -/
  | becomePassive (i : Fin N)
  /-- Alive node `i` permanently crashes (`main.tex:135,274`). -/
  | crash (i : Fin N)
  /-- Alive node `i` discards a stale/duplicate incoming token with `tok.seq ≠ seq_i + 1`
  (`Algorithm 8`, line 1 false branch, `main.tex:375`). -/
  | discardToken (i : Fin N) (tok : FTToken N)
  /-- Alive passive node `i` processes an incoming token with `tok.seq = seq_i + 1`
  (`Algorithm 8`, lines 1–25, `main.tex:374-412`). -/
  | recvToken (i : Fin N) (tok : FTToken N)
  /-- Alive node `i`'s failure detector reports that crashed node `j` has crashed (`Algorithm 9`
  and `Algorithm 10`, `main.tex:422-462`). -/
  | failureDetector (i j : Fin N)
  /-- Sole surviving alive node `i` (`next_i = i`) finishes waiting to become passive in
  `NewSuccessor_i` lines 4–7 (`main.tex:451-457`), updates `Crashed_i`, and calls `Announce`. -/
  | soleSurvivorAnnounce (i : Fin N)
  /-- Post-announcement idle tick (enabled only after `announced.isSome`), allowing completed runs
  to extend to infinite `Cslib.LTS.OmegaExecution` traces without distorting pre-announcement
  behavior. -/
  | postAnnounceIdle

namespace FTState

variable {N : ℕ}

/-- Post-state of `FTAction.sendBasic src dst` (`Algorithm 6`, `main.tex:346-350`). -/
@[expose]
def sendBasicState (s : FTState N) (src dst : Fin N) : FTState N :=
  let nd := s.node src
  { s with
    node := Function.update s.node src
      { nd with count := Function.update nd.count dst (nd.count dst + 1) }
    basicMsgs := ⟨src, dst, nd.seq⟩ ::ₘ s.basicMsgs }

@[simp]
theorem sendBasicState_crashed (s : FTState N) (src dst : Fin N) :
    (s.sendBasicState src dst).crashed = s.crashed := rfl

@[simp]
theorem sendBasicState_node (s : FTState N) (src dst : Fin N) :
    (s.sendBasicState src dst).node =
      Function.update s.node src
        { s.node src with
          count := Function.update (s.node src).count dst ((s.node src).count dst + 1) } := rfl

@[simp]
theorem sendBasicState_basicMsgs (s : FTState N) (src dst : Fin N) :
    (s.sendBasicState src dst).basicMsgs = ⟨src, dst, (s.node src).seq⟩ ::ₘ s.basicMsgs := rfl

@[simp]
theorem sendBasicState_tokens (s : FTState N) (src dst : Fin N) :
    (s.sendBasicState src dst).tokens = s.tokens := rfl

@[simp]
theorem sendBasicState_announced (s : FTState N) (src dst : Fin N) :
    (s.sendBasicState src dst).announced = s.announced := rfl

/-- Post-state of `FTAction.recvBasic src dst mSeq` (`Algorithm 7`, `main.tex:359-366` and
`main.tex:141-142`). Messages from senders already in `knownCrashed` (`Crashed_dst`) are removed
from the channel and ignored without activating `dst` or updating counters. -/
@[expose]
def recvBasicState (s : FTState N) (src dst : Fin N) (mSeq : ℕ) : FTState N :=
  let nd := s.node dst
  if src ∈ nd.knownCrashed then
    { s with basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ }
  else
    let newBlack :=
      if SafraState.isOffending dst src nd.seq mSeq then furthest dst nd.black src else nd.black
    { s with
      node := Function.update s.node dst
        { nd with
          active := true
          black := newBlack
          count := Function.update nd.count src (nd.count src - 1) }
      basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ }

theorem recvBasicState_of_known (s : FTState N) (src dst : Fin N) (mSeq : ℕ)
    (h : src ∈ (s.node dst).knownCrashed) :
    s.recvBasicState src dst mSeq =
      { s with basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ } := by
  unfold recvBasicState; simp [h]

theorem recvBasicState_of_not_known (s : FTState N) (src dst : Fin N) (mSeq : ℕ)
    (h : src ∉ (s.node dst).knownCrashed) :
    s.recvBasicState src dst mSeq =
      { s with
        node := Function.update s.node dst
          { s.node dst with
            active := true
            black := if SafraState.isOffending dst src (s.node dst).seq mSeq then
              furthest dst (s.node dst).black src else (s.node dst).black
            count := Function.update (s.node dst).count src ((s.node dst).count src - 1) }
        basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ } := by
  unfold recvBasicState; simp [h]

@[simp]
theorem recvBasicState_crashed (s : FTState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).crashed = s.crashed := by
  unfold recvBasicState; dsimp only; split_ifs <;> rfl

@[simp]
theorem recvBasicState_basicMsgs (s : FTState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).basicMsgs = s.basicMsgs.erase ⟨src, dst, mSeq⟩ := by
  unfold recvBasicState; dsimp only; split_ifs <;> rfl

@[simp]
theorem recvBasicState_tokens (s : FTState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).tokens = s.tokens := by
  unfold recvBasicState; dsimp only; split_ifs <;> rfl

@[simp]
theorem recvBasicState_announced (s : FTState N) (src dst : Fin N) (mSeq : ℕ) :
    (s.recvBasicState src dst mSeq).announced = s.announced := by
  unfold recvBasicState; dsimp only; split_ifs <;> rfl

@[simp]
theorem recvBasicState_node_seq (s : FTState N) (src dst : Fin N) (mSeq : ℕ) (k : Fin N) :
    ((s.recvBasicState src dst mSeq).node k).seq = (s.node k).seq := by
  unfold recvBasicState; dsimp only; split_ifs
  · rfl
  · by_cases hkd : k = dst <;> simp [hkd]
  · by_cases hkd : k = dst <;> simp [hkd]

/-- Post-state of `FTAction.becomePassive i`. -/
@[expose]
def becomePassiveState (s : FTState N) (i : Fin N) : FTState N :=
  { s with node := Function.update s.node i { s.node i with active := false } }

@[simp]
theorem becomePassiveState_crashed (s : FTState N) (i : Fin N) :
    (s.becomePassiveState i).crashed = s.crashed := rfl

@[simp]
theorem becomePassiveState_node (s : FTState N) (i : Fin N) :
    (s.becomePassiveState i).node = Function.update s.node i { s.node i with active := false } :=
  rfl

@[simp]
theorem becomePassiveState_basicMsgs (s : FTState N) (i : Fin N) :
    (s.becomePassiveState i).basicMsgs = s.basicMsgs := rfl

@[simp]
theorem becomePassiveState_tokens (s : FTState N) (i : Fin N) :
    (s.becomePassiveState i).tokens = s.tokens := rfl

@[simp]
theorem becomePassiveState_announced (s : FTState N) (i : Fin N) :
    (s.becomePassiveState i).announced = s.announced := rfl

/-- Post-state of `FTAction.crash i`. -/
@[expose]
def crashState (s : FTState N) (i : Fin N) : FTState N :=
  { s with crashed := insert i s.crashed }

@[simp]
theorem crashState_crashed (s : FTState N) (i : Fin N) :
    (s.crashState i).crashed = insert i s.crashed := rfl

@[simp]
theorem crashState_node (s : FTState N) (i : Fin N) : (s.crashState i).node = s.node := rfl

@[simp]
theorem crashState_basicMsgs (s : FTState N) (i : Fin N) :
    (s.crashState i).basicMsgs = s.basicMsgs := rfl

@[simp]
theorem crashState_tokens (s : FTState N) (i : Fin N) :
    (s.crashState i).tokens = s.tokens := rfl

@[simp]
theorem crashState_announced (s : FTState N) (i : Fin N) :
    (s.crashState i).announced = s.announced := rfl

/-- Post-state of `FTAction.discardToken i tok`. -/
@[expose]
def discardTokenState (s : FTState N) (i : Fin N) (tok : FTToken N) : FTState N :=
  { s with tokens := s.tokens.erase (i, tok) }

@[simp]
theorem discardTokenState_crashed (s : FTState N) (i : Fin N) (tok : FTToken N) :
    (s.discardTokenState i tok).crashed = s.crashed := rfl

@[simp]
theorem discardTokenState_node (s : FTState N) (i : Fin N) (tok : FTToken N) :
    (s.discardTokenState i tok).node = s.node := rfl

@[simp]
theorem discardTokenState_basicMsgs (s : FTState N) (i : Fin N) (tok : FTToken N) :
    (s.discardTokenState i tok).basicMsgs = s.basicMsgs := rfl

@[simp]
theorem discardTokenState_tokens (s : FTState N) (i : Fin N) (tok : FTToken N) :
    (s.discardTokenState i tok).tokens = s.tokens.erase (i, tok) := rfl

@[simp]
theorem discardTokenState_announced (s : FTState N) (i : Fin N) (tok : FTToken N) :
    (s.discardTokenState i tok).announced = s.announced := rfl

/-- Post-state of `FTAction.recvToken i tok` (`Algorithm 8`, lines 2–25, `main.tex:377-410`,
incorporating the call to `NewSuccessor_i` at lines 16–17). -/
@[expose]
def recvTokenState [NeZero N] (s : FTState N) (i : Fin N) (tok : FTToken N) : FTState N :=
  let nd := s.node i
  let blk1 := furthest i nd.black tok.black
  let ct1 := tok.crashed \ nd.knownCrashed
  let ci1 := nd.knownCrashed ∪ ct1
  let rep1 := nd.report \ ct1
  let tokCount1 :=
    if blk1 = i ∨ rep1 = ∅ then
      Function.update tok.count i (∑ j ∈ Finset.univ \ ci1, nd.count j)
    else
      tok.count
  let sumI := ∑ j ∈ Finset.univ \ ci1, tokCount1 j
  if blk1 = i ∧ sumI = 0 then
    { s with
      node := Function.update s.node i
        { nd with black := blk1, knownCrashed := ci1, report := rep1 }
      tokens := s.tokens.erase (i, tok)
      announced := some i }
  else
    let needNS := decide (nd.next ∈ ct1)
    let nxt1 := if needNS then nextAliveFrom nd.next (ci1 ∪ rep1) else nd.next
    if needNS ∧ nxt1 = i then
      { s with
        node := Function.update s.node i
          { nd with
            black := blk1
            next := i
            knownCrashed := ci1 ∪ rep1
            report := ∅ }
        tokens := s.tokens.erase (i, tok)
        announced := some i }
    else
      let blk2 :=
        if needNS ∧ blk1 ≠ i then furthest i blk1 nxt1 else blk1
      let seqT1 := if nxt1 < i then tok.seq + 1 else tok.seq
      let newTok : FTToken N :=
        if rep1 ≠ ∅ then
          { count := tokCount1, black := i, seq := seqT1, crashed := ct1 ∪ rep1 }
        else
          { count := tokCount1, black := furthest i blk2 nxt1, seq := seqT1, crashed := ct1 }
      let ci2 := if rep1 ≠ ∅ then ci1 ∪ rep1 else ci1
      let rep2 := if rep1 ≠ ∅ then ∅ else rep1
      { s with
        node := Function.update s.node i
          { nd with
            black := i
            seq := nd.seq + 1
            next := nxt1
            knownCrashed := ci2
            report := rep2
            lastTok := newTok }
        tokens := (nxt1, newTok) ::ₘ (s.tokens.erase (i, tok)) }

@[simp]
theorem recvTokenState_crashed [NeZero N] (s : FTState N) (i : Fin N) (tok : FTToken N) :
    (s.recvTokenState i tok).crashed = s.crashed := by
  unfold recvTokenState; extract_lets
  split
  · rfl
  · split <;> rfl

@[simp]
theorem recvTokenState_basicMsgs [NeZero N] (s : FTState N) (i : Fin N) (tok : FTToken N) :
    (s.recvTokenState i tok).basicMsgs = s.basicMsgs := by
  unfold recvTokenState; extract_lets
  split
  · rfl
  · split <;> rfl

theorem recvTokenState_node_ne [NeZero N] (s : FTState N) (i : Fin N) (tok : FTToken N)
    {k : Fin N} (hki : k ≠ i) :
    (s.recvTokenState i tok).node k = s.node k := by
  unfold recvTokenState; extract_lets
  split
  · simp [hki]
  · split <;> simp [hki]

theorem recvTokenState_of_announce1 [NeZero N] (s : FTState N) (i : Fin N) (tok : FTToken N)
    (h :
      let nd := s.node i
      let blk1 := furthest i nd.black tok.black
      let ct1 := tok.crashed \ nd.knownCrashed
      let ci1 := nd.knownCrashed ∪ ct1
      let rep1 := nd.report \ ct1
      let tokCount1 :=
        if blk1 = i ∨ rep1 = ∅ then
          Function.update tok.count i (∑ j ∈ Finset.univ \ ci1, nd.count j)
        else tok.count
      blk1 = i ∧ (∑ j ∈ Finset.univ \ ci1, tokCount1 j) = 0) :
    let nd := s.node i
    let blk1 := furthest i nd.black tok.black
    let ct1 := tok.crashed \ nd.knownCrashed
    let ci1 := nd.knownCrashed ∪ ct1
    let rep1 := nd.report \ ct1
    s.recvTokenState i tok =
      { s with
        node := Function.update s.node i
          { nd with black := blk1, knownCrashed := ci1, report := rep1 }
        tokens := s.tokens.erase (i, tok)
        announced := some i } := by
  unfold recvTokenState; extract_lets; split
  · rfl
  · exact absurd h ‹_›

theorem recvTokenState_of_announce2 [NeZero N] (s : FTState N) (i : Fin N) (tok : FTToken N)
    (h1 :
      let nd := s.node i
      let blk1 := furthest i nd.black tok.black
      let ct1 := tok.crashed \ nd.knownCrashed
      let ci1 := nd.knownCrashed ∪ ct1
      let rep1 := nd.report \ ct1
      let tokCount1 :=
        if blk1 = i ∨ rep1 = ∅ then
          Function.update tok.count i (∑ j ∈ Finset.univ \ ci1, nd.count j)
        else tok.count
      ¬ (blk1 = i ∧ (∑ j ∈ Finset.univ \ ci1, tokCount1 j) = 0))
    (h2 :
      let nd := s.node i
      let ct1 := tok.crashed \ nd.knownCrashed
      let ci1 := nd.knownCrashed ∪ ct1
      let rep1 := nd.report \ ct1
      let needNS := decide (nd.next ∈ ct1)
      let nxt1 := if needNS then nextAliveFrom nd.next (ci1 ∪ rep1) else nd.next
      needNS = true ∧ nxt1 = i) :
    let nd := s.node i
    let blk1 := furthest i nd.black tok.black
    let ct1 := tok.crashed \ nd.knownCrashed
    let ci1 := nd.knownCrashed ∪ ct1
    let rep1 := nd.report \ ct1
    s.recvTokenState i tok =
      { s with
        node := Function.update s.node i
          { nd with black := blk1, next := i, knownCrashed := ci1 ∪ rep1, report := ∅ }
        tokens := s.tokens.erase (i, tok)
        announced := some i } := by
  unfold recvTokenState; extract_lets; split
  · exact absurd ‹_› h1
  · rfl

theorem recvTokenState_of_forward [NeZero N] (s : FTState N) (i : Fin N) (tok : FTToken N)
    (h1 :
      let nd := s.node i
      let blk1 := furthest i nd.black tok.black
      let ct1 := tok.crashed \ nd.knownCrashed
      let ci1 := nd.knownCrashed ∪ ct1
      let rep1 := nd.report \ ct1
      let tokCount1 :=
        if blk1 = i ∨ rep1 = ∅ then
          Function.update tok.count i (∑ j ∈ Finset.univ \ ci1, nd.count j)
        else tok.count
      ¬ (blk1 = i ∧ (∑ j ∈ Finset.univ \ ci1, tokCount1 j) = 0))
    (h2 :
      let nd := s.node i
      let ct1 := tok.crashed \ nd.knownCrashed
      let ci1 := nd.knownCrashed ∪ ct1
      let rep1 := nd.report \ ct1
      let needNS := decide (nd.next ∈ ct1)
      let nxt1 := if needNS then nextAliveFrom nd.next (ci1 ∪ rep1) else nd.next
      ¬ (needNS = true ∧ nxt1 = i)) :
    let nd := s.node i
    let blk1 := furthest i nd.black tok.black
    let ct1 := tok.crashed \ nd.knownCrashed
    let ci1 := nd.knownCrashed ∪ ct1
    let rep1 := nd.report \ ct1
    let tokCount1 :=
      if blk1 = i ∨ rep1 = ∅ then
        Function.update tok.count i (∑ j ∈ Finset.univ \ ci1, nd.count j)
      else tok.count
    let needNS := decide (nd.next ∈ ct1)
    let nxt1 := if needNS then nextAliveFrom nd.next (ci1 ∪ rep1) else nd.next
    let blk2 := if needNS ∧ blk1 ≠ i then furthest i blk1 nxt1 else blk1
    let seqT1 := if nxt1 < i then tok.seq + 1 else tok.seq
    let newTok : FTToken N :=
      if rep1 ≠ ∅ then
        { count := tokCount1, black := i, seq := seqT1, crashed := ct1 ∪ rep1 }
      else
        { count := tokCount1, black := furthest i blk2 nxt1, seq := seqT1, crashed := ct1 }
    let ci2 := if rep1 ≠ ∅ then ci1 ∪ rep1 else ci1
    let rep2 := if rep1 ≠ ∅ then ∅ else rep1
    s.recvTokenState i tok =
      { s with
        node := Function.update s.node i
          { nd with
            black := i, seq := nd.seq + 1, next := nxt1, knownCrashed := ci2, report := rep2,
            lastTok := newTok }
        tokens := (nxt1, newTok) ::ₘ (s.tokens.erase (i, tok)) } := by
  unfold recvTokenState; extract_lets; split
  · exact absurd ‹_› h1
  · rfl

/-- Post-state of `FTAction.failureDetector i j` (`Algorithm 9`, lines 2–11, `main.tex:425-439`,
calling `NewSuccessor_i` at lines 4–5). When `NewSuccessor_i` discovers `next_i = i` (sole
surviving node), `i` records `next := i` and awaits `soleSurvivorAnnounce i` once passive. -/
@[expose]
def failureDetectorState [NeZero N] (s : FTState N) (i j : Fin N) : FTState N :=
  let nd := s.node i
  let rep1 := insert j nd.report
  if j = nd.next then
    let nxt1 := nextAliveFrom nd.next (nd.knownCrashed ∪ rep1)
    if nxt1 = i then
      { s with
        node := Function.update s.node i { nd with next := i, report := rep1 } }
    else
      let blk1 := if nd.black ≠ i then furthest i nd.black nxt1 else nd.black
      if nd.seq > 0 ∨ nxt1 < i then
        let newTok : FTToken N :=
          { count := nd.lastTok.count
            black := i
            seq := if nxt1 < i then nd.seq + 1 else nd.lastTok.seq
            crashed := nd.lastTok.crashed ∪ rep1 }
        { s with
          node := Function.update s.node i
            { nd with black := blk1, next := nxt1, report := rep1, lastTok := newTok }
          tokens := (nxt1, newTok) ::ₘ s.tokens }
      else
        { s with
          node := Function.update s.node i
            { nd with black := blk1, next := nxt1, report := rep1 } }
  else
    { s with node := Function.update s.node i { nd with report := rep1 } }

@[simp]
theorem failureDetectorState_crashed [NeZero N] (s : FTState N) (i j : Fin N) :
    (s.failureDetectorState i j).crashed = s.crashed := by
  unfold failureDetectorState; extract_lets
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

@[simp]
theorem failureDetectorState_basicMsgs [NeZero N] (s : FTState N) (i j : Fin N) :
    (s.failureDetectorState i j).basicMsgs = s.basicMsgs := by
  unfold failureDetectorState; extract_lets
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

@[simp]
theorem failureDetectorState_announced [NeZero N] (s : FTState N) (i j : Fin N) :
    (s.failureDetectorState i j).announced = s.announced := by
  unfold failureDetectorState; extract_lets
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

@[simp]
theorem failureDetectorState_node_seq [NeZero N] (s : FTState N) (i j k : Fin N) :
    ((s.failureDetectorState i j).node k).seq = (s.node k).seq := by
  unfold failureDetectorState; extract_lets nd
  split
  · split
    · by_cases hki : k = i <;> simp [hki, nd]
    · split <;> (by_cases hki : k = i <;> simp [hki, nd])
  · by_cases hki : k = i <;> simp [hki, nd]

theorem failureDetectorState_of_ne_next [NeZero N] (s : FTState N) (i j : Fin N)
    (hne : j ≠ (s.node i).next) :
    s.failureDetectorState i j =
      { s with
        node := Function.update s.node i
          { s.node i with report := insert j (s.node i).report } } := by
  unfold failureDetectorState; extract_lets; split
  · exact absurd ‹_› hne
  · rfl

theorem failureDetectorState_of_sole [NeZero N] (s : FTState N) (i j : Fin N)
    (heq : j = (s.node i).next)
    (hsole : nextAliveFrom (s.node i).next
      ((s.node i).knownCrashed ∪ insert j (s.node i).report) = i) :
    s.failureDetectorState i j =
      { s with
        node := Function.update s.node i
          { s.node i with next := i, report := insert j (s.node i).report } } := by
  unfold failureDetectorState; extract_lets; split
  · rfl
  · exact absurd heq ‹_›

theorem failureDetectorState_of_resend [NeZero N] (s : FTState N) (i j : Fin N)
    (heq : j = (s.node i).next)
    (hns : nextAliveFrom (s.node i).next
      ((s.node i).knownCrashed ∪ insert j (s.node i).report) ≠ i)
    (hres : (s.node i).seq > 0 ∨
      nextAliveFrom (s.node i).next
        ((s.node i).knownCrashed ∪ insert j (s.node i).report) < i) :
    let nd := s.node i
    let rep1 := insert j nd.report
    let nxt1 := nextAliveFrom nd.next (nd.knownCrashed ∪ rep1)
    let blk1 := if nd.black ≠ i then furthest i nd.black nxt1 else nd.black
    let newTok : FTToken N :=
      { count := nd.lastTok.count, black := i,
        seq := if nxt1 < i then nd.seq + 1 else nd.lastTok.seq,
        crashed := nd.lastTok.crashed ∪ rep1 }
    s.failureDetectorState i j =
      { s with
        node := Function.update s.node i
          { nd with black := blk1, next := nxt1, report := rep1, lastTok := newTok }
        tokens := (nxt1, newTok) ::ₘ s.tokens } := by
  unfold failureDetectorState; extract_lets; split
  · rfl
  · exact absurd heq ‹_›

theorem failureDetectorState_of_no_resend [NeZero N] (s : FTState N) (i j : Fin N)
    (heq : j = (s.node i).next)
    (hns : nextAliveFrom (s.node i).next
      ((s.node i).knownCrashed ∪ insert j (s.node i).report) ≠ i)
    (hno : ¬ ((s.node i).seq > 0 ∨
      nextAliveFrom (s.node i).next
        ((s.node i).knownCrashed ∪ insert j (s.node i).report) < i)) :
    let nd := s.node i
    let rep1 := insert j nd.report
    let nxt1 := nextAliveFrom nd.next (nd.knownCrashed ∪ rep1)
    let blk1 := if nd.black ≠ i then furthest i nd.black nxt1 else nd.black
    s.failureDetectorState i j =
      { s with
        node := Function.update s.node i
          { nd with black := blk1, next := nxt1, report := rep1 } } := by
  unfold failureDetectorState; extract_lets; split
  · rfl
  · exact absurd heq ‹_›

/-- Post-state of `FTAction.soleSurvivorAnnounce i` (`Algorithm 10`, lines 5–7,
`main.tex:453-456`): moves `Report_i` into `Crashed_i` right before announcing termination. -/
@[expose]
def soleSurvivorAnnounceState (s : FTState N) (i : Fin N) : FTState N :=
  let nd := s.node i
  { s with
    node := Function.update s.node i
      { nd with knownCrashed := nd.knownCrashed ∪ nd.report, report := ∅ }
    announced := some i }

@[simp]
theorem soleSurvivorAnnounceState_crashed (s : FTState N) (i : Fin N) :
    (s.soleSurvivorAnnounceState i).crashed = s.crashed := rfl

@[simp]
theorem soleSurvivorAnnounceState_node (s : FTState N) (i : Fin N) :
    (s.soleSurvivorAnnounceState i).node =
      Function.update s.node i
        { s.node i with
          knownCrashed := (s.node i).knownCrashed ∪ (s.node i).report, report := ∅ } := rfl

@[simp]
theorem soleSurvivorAnnounceState_basicMsgs (s : FTState N) (i : Fin N) :
    (s.soleSurvivorAnnounceState i).basicMsgs = s.basicMsgs := rfl

@[simp]
theorem soleSurvivorAnnounceState_tokens (s : FTState N) (i : Fin N) :
    (s.soleSurvivorAnnounceState i).tokens = s.tokens := rfl

@[simp]
theorem soleSurvivorAnnounceState_announced (s : FTState N) (i : Fin N) :
    (s.soleSurvivorAnnounceState i).announced = some i := rfl

/-- Fault-tolerant basic-algorithm termination (`main.tex:143`):
1. Every alive node is passive (`∀ i ∉ s.crashed, (s.node i).active = false`).
2. For every basic message `m` currently in transit, either its destination has crashed
   (`m.dst ∈ s.crashed`) or its destination knows that the sender has crashed
   (`m.src ∈ (s.node m.dst).knownCrashed`). -/
@[expose]
def Terminated (s : FTState N) : Prop :=
  (∀ i : Fin N, i ∉ s.crashed → (s.node i).active = false) ∧
    (∀ m ∈ s.basicMsgs, m.dst ∈ s.crashed ∨ m.src ∈ (s.node m.dst).knownCrashed)

instance instDecidableTerminated (s : FTState N) : Decidable s.Terminated :=
  inferInstanceAs (Decidable
    ((∀ i : Fin N, i ∉ s.crashed → (s.node i).active = false) ∧
      (∀ m ∈ s.basicMsgs, m.dst ∈ s.crashed ∨ m.src ∈ (s.node m.dst).knownCrashed)))

end FTState

/-- Executable single-step transition evaluator for the fault-tolerant Safra algorithm
(`Algorithms 5–10`, `main.tex:317-462`). -/
@[expose]
def ftStep? {N : ℕ} [NeZero N] (s : FTState N) : FTAction N → Option (FTState N)
  | .sendBasic src dst =>
    let nd := s.node src
    if src ∉ s.crashed ∧ nd.active = true ∧ src ≠ dst ∧
        dst ∉ nd.knownCrashed ∪ nd.report ∪ nd.lastTok.crashed then
      some (s.sendBasicState src dst)
    else
      none
  | .recvBasic src dst mSeq =>
    if dst ∉ s.crashed ∧ ⟨src, dst, mSeq⟩ ∈ s.basicMsgs then
      some (s.recvBasicState src dst mSeq)
    else
      none
  | .internal i =>
    if i ∉ s.crashed ∧ (s.node i).active = true then some s else none
  | .becomePassive i =>
    if i ∉ s.crashed ∧ (s.node i).active = true then some (s.becomePassiveState i) else none
  | .crash i =>
    if i ∉ s.crashed then some (s.crashState i) else none
  | .discardToken i tok =>
    if i ∉ s.crashed ∧ (i, tok) ∈ s.tokens ∧ tok.seq ≠ (s.node i).seq + 1 then
      some (s.discardTokenState i tok)
    else
      none
  | .recvToken i tok =>
    if i ∉ s.crashed ∧ (i, tok) ∈ s.tokens ∧ tok.seq = (s.node i).seq + 1 ∧
        (s.node i).active = false ∧ s.announced = none then
      some (s.recvTokenState i tok)
    else
      none
  | .failureDetector i j =>
    let nd := s.node i
    if i ∉ s.crashed ∧ j ∈ s.crashed ∧ j ∉ nd.knownCrashed ∪ nd.report then
      some (s.failureDetectorState i j)
    else
      none
  | .soleSurvivorAnnounce i =>
    if i ∉ s.crashed ∧ (s.node i).next = i ∧ (s.node i).active = false ∧ s.announced = none then
      some (s.soleSurvivorAnnounceState i)
    else
      none
  | .postAnnounceIdle =>
    if s.announced.isSome then some s else none

/-- Execute a finite action trace `tr` from `s` under `ftStep?`. -/
@[expose]
def ftRunTrace? {N : ℕ} [NeZero N] (s : FTState N) (tr : List (FTAction N)) :
    Option (FTState N) :=
  tr.foldlM ftStep? s

@[simp]
theorem ftRunTrace?_nil {N : ℕ} [NeZero N] (s : FTState N) :
    ftRunTrace? s [] = some s := rfl

@[simp]
theorem ftRunTrace?_cons {N : ℕ} [NeZero N] (s : FTState N) (a : FTAction N)
    (tr : List (FTAction N)) :
    ftRunTrace? s (a :: tr) = (ftStep? s a).bind (fun s' => ftRunTrace? s' tr) := rfl

/-- Labelled transition system (`Cslib.LTS`) for the fault-tolerant Safra algorithm. -/
@[expose]
def ftLTS (N : ℕ) [NeZero N] : LTS (FTState N) (FTAction N) where
  Tr s a s' := ftStep? s a = some s'

/-- Determinism of `ftLTS`: every action at a state has at most one successor. -/
instance instDeterministicFTLTS (N : ℕ) [NeZero N] : (ftLTS N).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)

/-- Reachability from `ftInitState initActive` in `ftLTS N`. -/
@[expose]
def FTReachable {N : ℕ} [NeZero N] (initActive : Fin N → Bool) (s : FTState N) : Prop :=
  (ftLTS N).CanReach (ftInitState initActive) s

theorem FTReachable.init {N : ℕ} [NeZero N] (initActive : Fin N → Bool) :
    FTReachable initActive (ftInitState initActive) :=
  LTS.CanReach.refl (ftLTS N) (ftInitState initActive)

theorem FTReachable.step {N : ℕ} [NeZero N] {initActive : Fin N → Bool}
    {s s' : FTState N} {a : FTAction N}
    (hr : FTReachable initActive s) (htr : (ftLTS N).Tr s a s') :
    FTReachable initActive s' := by
  obtain ⟨tr, hmtr⟩ := hr
  exact ⟨tr ++ [a], hmtr.stepR (ftLTS N) htr⟩

theorem FTReachable.mtr {N : ℕ} [NeZero N] {initActive : Fin N → Bool}
    {s s' : FTState N} {tr : List (FTAction N)}
    (hr : FTReachable initActive s) (hmtr : (ftLTS N).MTr s tr s') :
    FTReachable initActive s' := by
  obtain ⟨tr₀, hmtr₀⟩ := hr
  exact ⟨tr₀ ++ tr, hmtr₀.comp (ftLTS N) hmtr⟩

/-- Multi-step transitions in `ftLTS N` coincide with executable `ftRunTrace?` evaluation. -/
theorem ftLTS_mtr_iff_runTrace? {N : ℕ} [NeZero N] {s s' : FTState N} {tr : List (FTAction N)} :
    (ftLTS N).MTr s tr s' ↔ ftRunTrace? s tr = some s' := by
  induction tr generalizing s with
  | nil => simp [ftRunTrace?, eq_comm]
  | cons a tr ih =>
    simp only [LTS.MTr.cons_iff, ih]
    simp only [ftRunTrace?, ftLTS, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff]

/-! ### Transition characterizations -/

theorem ftTr_sendBasic_iff {N : ℕ} [NeZero N] {s s' : FTState N} {src dst : Fin N} :
    (ftLTS N).Tr s (.sendBasic src dst) s' ↔
      (src ∉ s.crashed ∧ (s.node src).active = true ∧ src ≠ dst ∧
        dst ∉ (s.node src).knownCrashed ∪ (s.node src).report ∪
          (s.node src).lastTok.crashed) ∧
        s.sendBasicState src dst = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_recvBasic_iff {N : ℕ} [NeZero N] {s s' : FTState N} {src dst : Fin N} {mSeq : ℕ} :
    (ftLTS N).Tr s (.recvBasic src dst mSeq) s' ↔
      (dst ∉ s.crashed ∧ ⟨src, dst, mSeq⟩ ∈ s.basicMsgs) ∧
        s.recvBasicState src dst mSeq = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_internal_iff {N : ℕ} [NeZero N] {s s' : FTState N} {i : Fin N} :
    (ftLTS N).Tr s (.internal i) s' ↔
      (i ∉ s.crashed ∧ (s.node i).active = true) ∧ s = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_becomePassive_iff {N : ℕ} [NeZero N] {s s' : FTState N} {i : Fin N} :
    (ftLTS N).Tr s (.becomePassive i) s' ↔
      (i ∉ s.crashed ∧ (s.node i).active = true) ∧ s.becomePassiveState i = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_crash_iff {N : ℕ} [NeZero N] {s s' : FTState N} {i : Fin N} :
    (ftLTS N).Tr s (.crash i) s' ↔ i ∉ s.crashed ∧ s.crashState i = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_discardToken_iff {N : ℕ} [NeZero N] {s s' : FTState N} {i : Fin N}
    {tok : FTToken N} :
    (ftLTS N).Tr s (.discardToken i tok) s' ↔
      (i ∉ s.crashed ∧ (i, tok) ∈ s.tokens ∧ tok.seq ≠ (s.node i).seq + 1) ∧
        s.discardTokenState i tok = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_recvToken_iff {N : ℕ} [NeZero N] {s s' : FTState N} {i : Fin N} {tok : FTToken N} :
    (ftLTS N).Tr s (.recvToken i tok) s' ↔
      (i ∉ s.crashed ∧ (i, tok) ∈ s.tokens ∧ tok.seq = (s.node i).seq + 1 ∧
        (s.node i).active = false ∧ s.announced = none) ∧
        s.recvTokenState i tok = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_failureDetector_iff {N : ℕ} [NeZero N] {s s' : FTState N} {i j : Fin N} :
    (ftLTS N).Tr s (.failureDetector i j) s' ↔
      (i ∉ s.crashed ∧ j ∈ s.crashed ∧ j ∉ (s.node i).knownCrashed ∪ (s.node i).report) ∧
        s.failureDetectorState i j = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_soleSurvivorAnnounce_iff {N : ℕ} [NeZero N] {s s' : FTState N} {i : Fin N} :
    (ftLTS N).Tr s (.soleSurvivorAnnounce i) s' ↔
      (i ∉ s.crashed ∧ (s.node i).next = i ∧ (s.node i).active = false ∧ s.announced = none) ∧
        s.soleSurvivorAnnounceState i = s' := by
  simp [ftLTS, ftStep?]

theorem ftTr_postAnnounceIdle_iff {N : ℕ} [NeZero N] {s s' : FTState N} :
    (ftLTS N).Tr s .postAnnounceIdle s' ↔ s.announced.isSome = true ∧ s = s' := by
  simp [ftLTS, ftStep?]

/-! ### Frame lemmas and monotonicity of `crashed` and `knownCrashed` -/

private theorem recvTokenState_crashed {N : ℕ} [NeZero N] (s : FTState N) (i : Fin N)
    (tok : FTToken N) : (s.recvTokenState i tok).crashed = s.crashed := by
  unfold FTState.recvTokenState
  extract_lets
  split
  · rfl
  · split <;> rfl

private theorem recvTokenState_basicMsgs {N : ℕ} [NeZero N] (s : FTState N) (i : Fin N)
    (tok : FTToken N) : (s.recvTokenState i tok).basicMsgs = s.basicMsgs := by
  unfold FTState.recvTokenState
  extract_lets
  split
  · rfl
  · split <;> rfl

private theorem recvTokenState_active {N : ℕ} [NeZero N] (s : FTState N) (i : Fin N)
    (tok : FTToken N) (k : Fin N) :
    ((s.recvTokenState i tok).node k).active = (s.node k).active := by
  unfold FTState.recvTokenState
  extract_lets nd
  split
  · by_cases hki : k = i <;> simp [hki, nd]
  · split
    · by_cases hki : k = i <;> simp [hki, nd]
    · by_cases hki : k = i <;> simp [hki, nd]

private theorem recvTokenState_knownCrashed_subset {N : ℕ} [NeZero N] (s : FTState N) (i : Fin N)
    (tok : FTToken N) (k : Fin N) :
    (s.node k).knownCrashed ⊆ ((s.recvTokenState i tok).node k).knownCrashed := by
  unfold FTState.recvTokenState
  extract_lets nd blk1 ct1 ci1 rep1 tokCount1 sumI needNS nxt1 blk2 seqT1 newTok ci2 rep2
  split
  · by_cases hki : k = i
    · subst hki; simp only [Function.update_self]; exact Finset.subset_union_left
    · simp only [Function.update_of_ne hki]; exact Finset.Subset.rfl
  · split
    · by_cases hki : k = i
      · subst hki; simp only [Function.update_self]
        exact Finset.subset_union_left.trans Finset.subset_union_left
      · simp only [Function.update_of_ne hki]; exact Finset.Subset.rfl
    · by_cases hki : k = i
      · subst hki; simp only [Function.update_self, ci2]
        split
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · exact Finset.subset_union_left
      · simp only [Function.update_of_ne hki]; exact Finset.Subset.rfl

private theorem failureDetectorState_crashed {N : ℕ} [NeZero N] (s : FTState N) (i j : Fin N) :
    (s.failureDetectorState i j).crashed = s.crashed := by
  unfold FTState.failureDetectorState
  extract_lets
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

private theorem failureDetectorState_basicMsgs {N : ℕ} [NeZero N] (s : FTState N) (i j : Fin N) :
    (s.failureDetectorState i j).basicMsgs = s.basicMsgs := by
  unfold FTState.failureDetectorState
  extract_lets
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

private theorem failureDetectorState_active {N : ℕ} [NeZero N] (s : FTState N) (i j k : Fin N) :
    ((s.failureDetectorState i j).node k).active = (s.node k).active := by
  unfold FTState.failureDetectorState
  extract_lets nd
  split
  · split
    · by_cases hki : k = i <;> simp [hki, nd]
    · split <;> (by_cases hki : k = i <;> simp [hki, nd])
  · by_cases hki : k = i <;> simp [hki, nd]

private theorem failureDetectorState_knownCrashed {N : ℕ} [NeZero N] (s : FTState N)
    (i j k : Fin N) :
    ((s.failureDetectorState i j).node k).knownCrashed = (s.node k).knownCrashed := by
  unfold FTState.failureDetectorState
  extract_lets nd
  split
  · split
    · by_cases hki : k = i <;> simp [hki, nd]
    · split <;> (by_cases hki : k = i <;> simp [hki, nd])
  · by_cases hki : k = i <;> simp [hki, nd]

/-- Crashes are permanent: `s.crashed ⊆ s'.crashed` across every transition in `ftLTS N`. -/
theorem ftTr_crashed_subset {N : ℕ} [NeZero N] {s s' : FTState N} {a : FTAction N}
    (htr : (ftLTS N).Tr s a s') : s.crashed ⊆ s'.crashed := by
  cases a with
  | sendBasic src dst => obtain ⟨_, rfl⟩ := ftTr_sendBasic_iff.mp htr; exact Finset.Subset.rfl
  | recvBasic src dst mSeq =>
    obtain ⟨_, rfl⟩ := ftTr_recvBasic_iff.mp htr
    unfold FTState.recvBasicState; dsimp only
    by_cases h : src ∈ (s.node dst).knownCrashed <;> simp [h]
  | internal i => obtain ⟨_, rfl⟩ := ftTr_internal_iff.mp htr; exact Finset.Subset.rfl
  | becomePassive i => obtain ⟨_, rfl⟩ := ftTr_becomePassive_iff.mp htr; exact Finset.Subset.rfl
  | crash i =>
    obtain ⟨_, rfl⟩ := ftTr_crash_iff.mp htr
    exact Finset.subset_insert i s.crashed
  | discardToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_discardToken_iff.mp htr; exact Finset.Subset.rfl
  | recvToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_recvToken_iff.mp htr
    rw [recvTokenState_crashed]
  | failureDetector i j =>
    obtain ⟨_, rfl⟩ := ftTr_failureDetector_iff.mp htr
    rw [failureDetectorState_crashed]
  | soleSurvivorAnnounce i =>
    obtain ⟨_, rfl⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr; exact Finset.Subset.rfl
  | postAnnounceIdle => obtain ⟨_, rfl⟩ := ftTr_postAnnounceIdle_iff.mp htr; exact Finset.Subset.rfl

/-- `Crashed_k` (`knownCrashed`) is monotonically non-decreasing at every node `k` across every
transition in `ftLTS N`. -/
theorem ftTr_knownCrashed_subset {N : ℕ} [NeZero N] {s s' : FTState N} {a : FTAction N}
    (htr : (ftLTS N).Tr s a s') (k : Fin N) :
    (s.node k).knownCrashed ⊆ (s'.node k).knownCrashed := by
  cases a with
  | sendBasic src dst =>
    obtain ⟨_, rfl⟩ := ftTr_sendBasic_iff.mp htr
    by_cases hk : k = src <;> simp [FTState.sendBasicState, hk]
  | recvBasic src dst mSeq =>
    obtain ⟨_, rfl⟩ := ftTr_recvBasic_iff.mp htr
    unfold FTState.recvBasicState; dsimp only
    by_cases h : src ∈ (s.node dst).knownCrashed
    · simp [h]
    · simp only [h, ↓reduceIte]; by_cases hk : k = dst <;> simp [hk]
  | internal i => obtain ⟨_, rfl⟩ := ftTr_internal_iff.mp htr; exact Finset.Subset.rfl
  | becomePassive i =>
    obtain ⟨_, rfl⟩ := ftTr_becomePassive_iff.mp htr
    by_cases hk : k = i <;> simp [FTState.becomePassiveState, hk]
  | crash i => obtain ⟨_, rfl⟩ := ftTr_crash_iff.mp htr; exact Finset.Subset.rfl
  | discardToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_discardToken_iff.mp htr; exact Finset.Subset.rfl
  | recvToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_recvToken_iff.mp htr
    exact recvTokenState_knownCrashed_subset s i tok k
  | failureDetector i j =>
    obtain ⟨_, rfl⟩ := ftTr_failureDetector_iff.mp htr
    rw [failureDetectorState_knownCrashed]
  | soleSurvivorAnnounce i =>
    obtain ⟨_, rfl⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
    by_cases hk : k = i
    · subst hk; simp [FTState.soleSurvivorAnnounceState]
    · simp [FTState.soleSurvivorAnnounceState, hk]
  | postAnnounceIdle => obtain ⟨_, rfl⟩ := ftTr_postAnnounceIdle_iff.mp htr; exact Finset.Subset.rfl

/-- Stability of fault-tolerant termination (`main.tex:141-144`): once `s.Terminated` holds, every
transition in `ftLTS N` preserves `Terminated` (in particular, passive nodes cannot be reactivated
by messages from crashed senders in `Crashed_i`, and no alive node can send basic messages). -/
theorem FTState.Terminated.step {N : ℕ} [NeZero N] {s s' : FTState N} {a : FTAction N}
    (hterm : s.Terminated) (htr : (ftLTS N).Tr s a s') : s'.Terminated := by
  have hcr_sub := ftTr_crashed_subset htr
  have hkc_sub := ftTr_knownCrashed_subset htr
  have hmsg_of_eq : s'.basicMsgs = s.basicMsgs →
      ∀ m ∈ s'.basicMsgs, m.dst ∈ s'.crashed ∨ m.src ∈ (s'.node m.dst).knownCrashed :=
    fun heq m hm => (hterm.2 m (heq ▸ hm)).imp (fun hc => hcr_sub hc) (fun hk => hkc_sub _ hk)
  cases a with
  | sendBasic src dst =>
    obtain ⟨⟨halive, hact, _, _⟩, _⟩ := ftTr_sendBasic_iff.mp htr
    exact absurd (hterm.1 src halive) (by simp [hact])
  | recvBasic src dst mSeq =>
    obtain ⟨⟨hdst_alive, hmem⟩, rfl⟩ := ftTr_recvBasic_iff.mp htr
    have hknown : src ∈ (s.node dst).knownCrashed := by
      rcases hterm.2 ⟨src, dst, mSeq⟩ hmem with hcr | hk
      · exact absurd hcr hdst_alive
      · exact hk
    have hstate : s.recvBasicState src dst mSeq =
        { s with basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ } := by
      simp [FTState.recvBasicState, hknown]
    rw [hstate]
    exact ⟨hterm.1, fun m hm => hterm.2 m (Multiset.mem_of_mem_erase hm)⟩
  | internal i =>
    obtain ⟨⟨halive, hact⟩, _⟩ := ftTr_internal_iff.mp htr
    exact absurd (hterm.1 i halive) (by simp [hact])
  | becomePassive i =>
    obtain ⟨⟨halive, hact⟩, _⟩ := ftTr_becomePassive_iff.mp htr
    exact absurd (hterm.1 i halive) (by simp [hact])
  | crash i =>
    obtain ⟨_, rfl⟩ := ftTr_crash_iff.mp htr
    exact ⟨fun k hk => hterm.1 k (fun hc => hk (hcr_sub hc)), hmsg_of_eq rfl⟩
  | discardToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_discardToken_iff.mp htr
    exact hterm
  | recvToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_recvToken_iff.mp htr
    refine ⟨fun k hk => ?_, hmsg_of_eq (recvTokenState_basicMsgs s i tok)⟩
    rw [recvTokenState_active]
    exact hterm.1 k (by simpa [recvTokenState_crashed] using hk)
  | failureDetector i j =>
    obtain ⟨_, rfl⟩ := ftTr_failureDetector_iff.mp htr
    refine ⟨fun k hk => ?_, hmsg_of_eq (failureDetectorState_basicMsgs s i j)⟩
    rw [failureDetectorState_active]
    exact hterm.1 k (by simpa [failureDetectorState_crashed] using hk)
  | soleSurvivorAnnounce i =>
    obtain ⟨_, rfl⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
    refine ⟨fun k hk => ?_, hmsg_of_eq rfl⟩
    have hk_old := hterm.1 k hk
    by_cases hki : k = i
    · subst hki; simpa [FTState.soleSurvivorAnnounceState] using hk_old
    · simpa [FTState.soleSurvivorAnnounceState, hki] using hk_old
  | postAnnounceIdle =>
    obtain ⟨_, rfl⟩ := ftTr_postAnnounceIdle_iff.mp htr
    exact hterm

/-- Stability of `FTState.Terminated` across multi-step transitions. -/
theorem FTState.Terminated.mtr {N : ℕ} [NeZero N] {s s' : FTState N} {tr : List (FTAction N)}
    (hterm : s.Terminated) (hmtr : (ftLTS N).MTr s tr s') : s'.Terminated := by
  induction hmtr with
  | refl => exact hterm
  | stepL htr _ ih => exact ih (hterm.step htr)

/-! ### Connection to Chandra–Toueg Failure Patterns and Perfect Failure Detectors -/

/-- Chandra–Toueg `FailurePattern (Fin N)` induced by an infinite execution `ss` of `ftLTS N`:
at tick `t`, the crashed set is `(ss t).crashed` (`main.tex:135,146`). -/
@[expose]
def ftFailurePattern {N : ℕ} [NeZero N] {ss : ωSequence (FTState N)} {μs : ωSequence (FTAction N)}
    (hexec : (ftLTS N).OmegaExecution ss μs) : FailurePattern (Fin N) :=
  FailurePattern.ofSucc (fun t => (ss t).crashed) fun t => ftTr_crashed_subset (hexec t)

/-- Chandra–Toueg `DetectorHistory (Fin N)` induced by an infinite execution `ss` of `ftLTS N`:
at tick `t`, node `p`'s suspect set is `Crashed_p ∪ Report_p` (`main.tex:146,281`). -/
@[expose]
def ftDetectorHistory {N : ℕ} (ss : ωSequence (FTState N)) : DetectorHistory (Fin N) :=
  fun p t => ((ss t).node p).knownCrashed ∪ ((ss t).node p).report

/-! ### Example 2 (, `main.tex:507-517`) -/

/-- Exact 20-step action trace of Example 2 (, `main.tex:507-517`) on a faulty
3-node ring where node `0` crashes, node `2` announces termination while message `m'` from node `0`
remains in transit, and node `1` then ignores `m'` without becoming active. -/
@[expose]
def example2Trace : List (FTAction 3) :=
  let tok0 : FTToken 3 :=
    { count := fun j => if j = 0 then 2 else 0, black := 2, seq := 1, crashed := ∅ }
  let tokBackup : FTToken 3 :=
    { count := fun _ => 0, black := 2, seq := 1, crashed := {0} }
  let tokR2 : FTToken 3 :=
    { count := fun j => if j = 2 then 1 else 0, black := 1, seq := 2, crashed := {0} }
  let tokR2b : FTToken 3 :=
    { count := fun j => if j = 2 then 1 else 0, black := 2, seq := 2, crashed := ∅ }
  [ .sendBasic 0 1,
    .sendBasic 0 1,
    .sendBasic 1 2,
    .sendBasic 2 1,
    .becomePassive 0,
    .becomePassive 2,
    .recvToken 0 (ftInitToken 3),
    .crash 0,
    .failureDetector 2 0,
    .recvBasic 0 1 0,
    .recvBasic 2 1 0,
    .becomePassive 1,
    .recvToken 1 tokBackup,
    .discardToken 1 tok0,
    .recvToken 2 tokBackup,
    .recvToken 1 tokR2,
    .recvBasic 1 2 0,
    .becomePassive 2,
    .recvToken 2 tokR2b,
    .recvBasic 0 1 0 ]

/-- Certified execution of Example 2 (, `main.tex:507-517`): executing the
paper's faulty 3-node run reaches a terminated state where node `0` has crashed, node `2` has
announced termination, and node `1` ignores the delayed message `m'` from node `0` while remaining
passive. -/
theorem example2_ft_run :
    ∃ s : FTState 3,
      (ftLTS 3).MTr (ftInitState (fun _ => true)) example2Trace s ∧
        s.announced = some 2 ∧ s.crashed = {0} ∧ s.Terminated ∧
        (s.node 1).active = false := by
  let s₀ : FTState 3 := ftInitState (fun _ => true)
  have hrun : (ftRunTrace? s₀ example2Trace).isSome := by decide
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrun
  refine ⟨s, ftLTS_mtr_iff_runTrace?.mpr hs, ?_, ?_, ?_, ?_⟩
  · have hcheck : (ftRunTrace? s₀ example2Trace).map (fun st => st.announced) = some (some 2) := by
      decide
    rw [hs] at hcheck
    exact Option.some.inj hcheck
  · have hcheck : (ftRunTrace? s₀ example2Trace).map (fun st => st.crashed) = some {0} := by
      decide
    rw [hs] at hcheck
    exact Option.some.inj hcheck
  · have hcheck : (ftRunTrace? s₀ example2Trace).map (fun st => decide st.Terminated) =
        some true := by decide
    rw [hs] at hcheck
    exact of_decide_eq_true (Option.some.inj hcheck)
  · have hcheck : (ftRunTrace? s₀ example2Trace).map (fun st => (st.node 1).active) =
        some false := by decide
    rw [hs] at hcheck
    exact Option.some.inj hcheck

/-! ### Section 6 `[KFF21]` Bug Counterexample (`main.tex:556-558`) -/

/-- Unfixed `soleSurvivorAnnounce` from `[KFF21]` omitting line 6 of `NewSuccessor_i`
(`Crashed_i ← Crashed_i ∪ Report_i; Report_i ← ∅`), leaving `knownCrashed` stale (`main.tex:556`).
-/
@[expose]
def kff21SoleSurvivorAnnounceState {N : ℕ} (s : FTState N) (i : Fin N) : FTState N :=
  { s with announced := some i }

/-- Single-step evaluator for the unfixed `[KFF21]` variant omitting line 6 of `NewSuccessor_i`. -/
@[expose]
def kff21Step? {N : ℕ} [NeZero N] (s : FTState N) : FTAction N → Option (FTState N)
  | .soleSurvivorAnnounce i =>
    if i ∉ s.crashed ∧ (s.node i).next = i ∧ (s.node i).active = false ∧ s.announced = none then
      some (kff21SoleSurvivorAnnounceState s i)
    else
      none
  | a => ftStep? s a

/-- Certified 2-node counterexample reproducing the Section 6 model-checking discovery
(`main.tex:556-558`): in the unfixed `[KFF21]` variant omitting line 6 of `NewSuccessor_i`, node
`1` sends a basic message `m` to node `0` and crashes; node `0` becomes passive, forwards the
token, detects node `1`'s crash (`Report_0 = {1}`), becomes sole survivor (`next_0 = 0`), and
announces termination while `¬ s.Terminated`; delivering `m` then reactivates node `0`. -/
theorem kff21_omission_counterexample :
    ∃ sAnn sAfter : FTState 2,
      ([ FTAction.sendBasic 1 0,
         .crash 1,
         .becomePassive 0,
         .recvToken 0 (ftInitToken 2),
         .failureDetector 0 1,
         .soleSurvivorAnnounce 0 ].foldlM kff21Step? (ftInitState (fun _ => true))) = some sAnn ∧
        sAnn.announced = some 0 ∧ ¬ sAnn.Terminated ∧
        kff21Step? sAnn (.recvBasic 1 0 0) = some sAfter ∧
        (sAfter.node 0).active = true := by
  let s₀ : FTState 2 := ftInitState (fun _ => true)
  let tr : List (FTAction 2) :=
    [ .sendBasic 1 0, .crash 1, .becomePassive 0, .recvToken 0 (ftInitToken 2),
      .failureDetector 0 1, .soleSurvivorAnnounce 0 ]
  have hrun : (tr.foldlM kff21Step? s₀).isSome := by decide
  obtain ⟨sAnn, hsAnn⟩ := Option.isSome_iff_exists.mp hrun
  have hrun2 :
      ((tr.foldlM kff21Step? s₀).bind (fun st => kff21Step? st (.recvBasic 1 0 0))).isSome := by
    decide
  rw [hsAnn, Option.bind_some] at hrun2
  obtain ⟨sAfter, hsAfter⟩ := Option.isSome_iff_exists.mp hrun2
  refine ⟨sAnn, sAfter, hsAnn, ?_, ?_, hsAfter, ?_⟩
  · have hcheck : (tr.foldlM kff21Step? s₀).map (fun st => st.announced) = some (some 0) := by
      decide
    rw [hsAnn] at hcheck
    exact Option.some.inj hcheck
  · have hcheck : (tr.foldlM kff21Step? s₀).map (fun st => decide st.Terminated) = some false := by
      decide
    rw [hsAnn] at hcheck
    exact of_decide_eq_false (Option.some.inj hcheck)
  · have hcheck : ((tr.foldlM kff21Step? s₀).bind
        (fun st => kff21Step? st (.recvBasic 1 0 0))).map (fun st => (st.node 0).active) =
        some true := by decide
    rw [hsAnn, Option.bind_some, hsAfter] at hcheck
    exact Option.some.inj hcheck

end Papers.arxiv_2602_00272
