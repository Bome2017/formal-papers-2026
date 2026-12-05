module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwook Kim, "The Cross-Domain State
   Preservation Functor: A Mechanized Theory of Regulatory State Synchronization in
   Isabelle/HOL", arXiv:2604.03844, https://arxiv.org/abs/2604.03844. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.OrderDual
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2604_03844.PriorityResolution
public import Papers.arxiv_2604_03844.RegulatoryInstance
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Decentralized Sequencer (D-Quencer) Regulatory Instance and Combined Safety--Liveness

This module formalizes Sections 5.2 and 6 (`DQuencer_Instance.thy`) of Jinwook Kim's paper
*The Cross-Domain State Preservation Functor: A Mechanized Theory of Regulatory State
Synchronization in Isabelle/HOL* (`arXiv:2604.03844`, compiled `main.tex:879-1046`), joining
`RegulatoryInstance` (Property 1) and `PriorityResolution` (Property 2) as in Figure 6
(`main.tex:1259-1281`).

## Main definitions

* `Papers.arxiv_2604_03844.AuthorityLevel`, `Papers.arxiv_2604_03844.authorityRank`,
  `Papers.arxiv_2604_03844.actionSeverity`: regulatory authority hierarchy (`Regional`,
  `National`, `International`, `main.tex:887-888`) and action severity ranking (`main.tex:897`).
* `Papers.arxiv_2604_03844.RegMessage`, `Papers.arxiv_2604_03844.PriorityKey`,
  `Papers.arxiv_2604_03844.msgPriority`: regulatory action messages and lexicographic 4-tuple
  priority keys (`main.tex:891-898`), using `OrderDual ℕ` for inverted timestamp and inverted node
  ID so that global injectivity holds without truncated-subtraction overflow (together with a
  bounded `ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ` equivalence `natMsgPriority`).
* `Papers.arxiv_2604_03844.NodeInfo`, `Papers.arxiv_2604_03844.byzantineNodes`,
  `Papers.arxiv_2604_03844.honestNodes`, `Papers.arxiv_2604_03844.DQuencerSystem`,
  `Papers.arxiv_2604_03844.DQuencerLiveness`: BFT sequencer system and liveness locales under
  $n \ge 3 f + 1$ (`dquencer_system`, `dquencer_liveness`, `main.tex:902-932`).

## Main results

* `Papers.arxiv_2604_03844.priority_key_injectivity` (`main.tex:897`): distinct regulatory
  messages have distinct priority keys.
* `Papers.arxiv_2604_03844.DQuencerSystem.honest_majority` (`main.tex:919-921`): under
  $n \ge 3 f + 1$ and at most $f$ Byzantine nodes, strictly more than $2f$ nodes are honest.
* `Papers.arxiv_2604_03844.DQuencerSystem.bft_quorum_intersection`: any two $(n - f)$-quorums
  intersect in an honest node.
* `Papers.arxiv_2604_03844.combined_safety_liveness` (`main.tex:997-1009`): from a valid global
  state and valid regulatory transition, `sync` succeeds and preserves `validState`.
* `Papers.arxiv_2604_03844.DQuencerLiveness.dquencer_full_guarantee` (`main.tex:1014-1022`):
  unified safety, determinism, deadlock freedom, honest majority, and starvation freedom.
-/

public section

namespace Papers.arxiv_2604_03844

universe u v w

/-- Regulatory jurisdictional authority hierarchy (`authority_level`, `main.tex:887-888`). -/
inductive AuthorityLevel : Type
  /-- Regional regulatory authority (lowest rank). -/
  | regional
  /-- National regulatory authority (middle rank). -/
  | national
  /-- International regulatory authority (highest rank). -/
  | international
  deriving DecidableEq, Repr

/-- Canonical `Fintype` instance for the 3 authority levels. -/
instance instFintypeAuthorityLevel : Fintype AuthorityLevel where
  elems := {.regional, .national, .international}
  complete a := by cases a <;> simp

/-- Numeric priority rank of a regulatory authority (`authority_rank`, `main.tex:897`):
`regional < national < international`. -/
def authorityRank : AuthorityLevel → ℕ
  | .regional => 0
  | .national => 1
  | .international => 2

/-- `authorityRank` is injective on `AuthorityLevel`. -/
theorem authorityRank_injective : Function.Injective authorityRank := by
  intro a₁ a₂ h
  cases a₁ <;> cases a₂ <;> simp [authorityRank] at h ⊢

/-- Numeric severity ranking of regulatory actions (`action_severity`, `main.tex:897`), strictly
respecting the legal constraint hierarchy (`unrestrict < unfreeze < release < restrict < freeze <
seize < confiscate`, cf. `main.tex:357`). -/
def actionSeverity : RegAction → ℕ
  | .unrestrict => 0
  | .unfreeze => 1
  | .release => 2
  | .restrict => 3
  | .freeze => 4
  | .seize => 5
  | .confiscate => 6

/-- `actionSeverity` is injective on `RegAction`. -/
theorem actionSeverity_injective : Function.Injective actionSeverity := by
  intro a₁ a₂ h
  cases a₁ <;> cases a₂ <;> simp [actionSeverity] at h ⊢

/-- Regulatory action message participating in conflict priority resolution (`main.tex:897`). -/
@[ext]
structure RegMessage : Type where
  /-- Jurisdictional authority issuing the message. -/
  authority : AuthorityLevel
  /-- Timestamp at which the message was issued (earlier timestamp = higher priority). -/
  timestamp : ℕ
  /-- Regulatory action requested. -/
  action : RegAction
  /-- Originating node identifier (smaller node ID = higher priority tiebreaker). -/
  nodeId : ℕ
  deriving DecidableEq, Repr

/-- Lexicographic 4-tuple priority key (`priority_key`, `main.tex:891-898`).
Uses `OrderDual ℕ` in coordinates 2 and 4 so that inverted timestamp (earlier = higher) and
inverted node ID (smaller = higher) are order-reversing bijections on all of `ℕ` without
truncated-subtraction collisions. -/
abbrev PriorityKey : Type := ℕ ×ₗ ℕᵒᵈ ×ₗ ℕ ×ₗ ℕᵒᵈ

/-- Maps a regulatory message to its lexicographic 4-tuple `PriorityKey` (`main.tex:897`):
`(authorityRank, inverted timestamp, actionSeverity, inverted nodeId)`. -/
def msgPriority (m : RegMessage) : PriorityKey :=
  toLex (authorityRank m.authority,
    toLex (OrderDual.toDual m.timestamp,
      toLex (actionSeverity m.action, OrderDual.toDual m.nodeId)))

/-- Priority key injectivity (`priority_key_injectivity`, `main.tex:897`): distinct regulatory
messages always map to distinct priority keys. -/
theorem priority_key_injectivity : Function.Injective msgPriority := by
  intro m₁ m₂ h
  have h₁ : authorityRank m₁.authority = authorityRank m₂.authority := by
    have := congrArg (fun k ↦ (ofLex k).1) h
    simpa [msgPriority] using this
  have h₂ : m₁.timestamp = m₂.timestamp := by
    have := congrArg (fun k ↦ OrderDual.ofDual (ofLex (ofLex k).2).1) h
    simpa [msgPriority] using this
  have h₃ : actionSeverity m₁.action = actionSeverity m₂.action := by
    have := congrArg (fun k ↦ (ofLex (ofLex (ofLex k).2).2).1) h
    simpa [msgPriority] using this
  have h₄ : m₁.nodeId = m₂.nodeId := by
    have := congrArg (fun k ↦ OrderDual.ofDual (ofLex (ofLex (ofLex k).2).2).2) h
    simpa [msgPriority] using this
  ext
  · exact authorityRank_injective h₁
  · exact h₂
  · exact actionSeverity_injective h₃
  · exact h₄

/-- Higher regulatory authority strictly dominates regardless of timestamp, action, or node ID. -/
theorem msgPriority_lt_of_authorityRank_lt {m₁ m₂ : RegMessage}
    (h : authorityRank m₁.authority < authorityRank m₂.authority) :
    msgPriority m₁ < msgPriority m₂ := by
  simp only [msgPriority, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

/-- Equal authority breaks ties in favor of the earlier timestamp. -/
theorem msgPriority_lt_of_timestamp_gt {m₁ m₂ : RegMessage}
    (ha : m₁.authority = m₂.authority) (ht : m₂.timestamp < m₁.timestamp) :
    msgPriority m₁ < msgPriority m₂ := by
  simp [msgPriority, ha, Prod.Lex.toLex_lt_toLex, ht]

/-- Equal authority and timestamp break ties in favor of higher action severity. -/
theorem msgPriority_lt_of_actionSeverity_lt {m₁ m₂ : RegMessage}
    (ha : m₁.authority = m₂.authority) (ht : m₁.timestamp = m₂.timestamp)
    (hs : actionSeverity m₁.action < actionSeverity m₂.action) :
    msgPriority m₁ < msgPriority m₂ := by
  simp [msgPriority, ha, ht, Prod.Lex.toLex_lt_toLex, hs]

/-- Equal authority, timestamp, and action break ties in favor of the smaller node ID. -/
theorem msgPriority_lt_of_nodeId_gt {m₁ m₂ : RegMessage}
    (ha : m₁.authority = m₂.authority) (ht : m₁.timestamp = m₂.timestamp)
    (hs : m₁.action = m₂.action) (hn : m₂.nodeId < m₁.nodeId) :
    msgPriority m₁ < msgPriority m₂ := by
  simp [msgPriority, ha, ht, hs, Prod.Lex.toLex_lt_toLex, hn]

/-- Bounded natural-number 4-tuple priority key matching Isabelle's `nat × nat × nat × nat`
(`main.tex:894`) via subtraction from explicit upper bounds `maxTime` and `maxNodeId`. -/
abbrev NatPriorityKey : Type := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- Bounded natural-number encoding of `msgPriority` using `maxTime - timestamp` and
`maxNodeId - nodeId`. -/
def natMsgPriority (maxTime maxNodeId : ℕ) (m : RegMessage) : NatPriorityKey :=
  toLex (authorityRank m.authority,
    toLex (maxTime - m.timestamp,
      toLex (actionSeverity m.action, maxNodeId - m.nodeId)))

/-- On messages with `timestamp ≤ maxTime` and `nodeId ≤ maxNodeId`, `natMsgPriority` agrees
with `msgPriority` in strict order (and is therefore injective on the bounded domain). -/
theorem natMsgPriority_lt_iff_msgPriority_lt {maxTime maxNodeId : ℕ} {m₁ m₂ : RegMessage}
    (ht₁ : m₁.timestamp ≤ maxTime) (ht₂ : m₂.timestamp ≤ maxTime)
    (hn₁ : m₁.nodeId ≤ maxNodeId) (hn₂ : m₂.nodeId ≤ maxNodeId) :
    natMsgPriority maxTime maxNodeId m₁ < natMsgPriority maxTime maxNodeId m₂ ↔
      msgPriority m₁ < msgPriority m₂ := by
  have htsub_lt :
      maxTime - m₁.timestamp < maxTime - m₂.timestamp ↔ m₂.timestamp < m₁.timestamp := by
    omega
  have htsub_eq :
      maxTime - m₁.timestamp = maxTime - m₂.timestamp ↔ m₁.timestamp = m₂.timestamp := by
    omega
  have hnsub_lt :
      maxNodeId - m₁.nodeId < maxNodeId - m₂.nodeId ↔ m₂.nodeId < m₁.nodeId := by
    omega
  simp only [natMsgPriority, msgPriority, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, htsub_lt, htsub_eq, hnsub_lt]

/-- Instantiation of the generic `PrioritySystem` locale for regulatory messages
(`main.tex:923`). -/
def regPrioritySystem : PrioritySystem RegMessage PriorityKey where
  priority := msgPriority
  priority_injective := priority_key_injectivity

/-- Node metadata record for D-Quencer BFT participants (`node_info`, `main.tex:903`). -/
@[ext]
structure NodeInfo : Type where
  /-- Unique numeric node identifier. -/
  nodeId : ℕ
  /-- `true` if the node follows the protocol honestly, `false` if Byzantine. -/
  isHonest : Bool
  deriving DecidableEq, Repr

/-- Set of Byzantine nodes in `nodes` (`byzantine_nodes`, `main.tex:911`). -/
def byzantineNodes (nodes : Set NodeInfo) : Set NodeInfo :=
  {n ∈ nodes | n.isHonest = false}

/-- Set of honest nodes in `nodes` (`honest_nodes`, `main.tex:920`). -/
def honestNodes (nodes : Set NodeInfo) : Set NodeInfo :=
  {n ∈ nodes | n.isHonest = true}

/-- Membership characterization for `byzantineNodes`. -/
theorem mem_byzantineNodes_iff {nodes : Set NodeInfo} {n : NodeInfo} :
    n ∈ byzantineNodes nodes ↔ n ∈ nodes ∧ n.isHonest = false := by
  rfl

/-- Membership characterization for `honestNodes`. -/
theorem mem_honestNodes_iff {nodes : Set NodeInfo} {n : NodeInfo} :
    n ∈ honestNodes nodes ↔ n ∈ nodes ∧ n.isHonest = true := by
  rfl

/-- `honestNodes` and `byzantineNodes` are disjoint. -/
theorem disjoint_honestNodes_byzantineNodes (nodes : Set NodeInfo) :
    Disjoint (honestNodes nodes) (byzantineNodes nodes) := by
  rw [Set.disjoint_left]
  intro n hhon hbyz
  have h₁ : n.isHonest = true := hhon.2
  have h₂ : n.isHonest = false := hbyz.2
  rw [h₁] at h₂
  exact Bool.noConfusion h₂

/-- `nodes` is the union of `honestNodes nodes` and `byzantineNodes nodes`. -/
theorem honestNodes_union_byzantineNodes (nodes : Set NodeInfo) :
    honestNodes nodes ∪ byzantineNodes nodes = nodes := by
  ext n
  simp only [Set.mem_union, honestNodes, byzantineNodes, Set.mem_ofPred_eq]
  cases h : n.isHonest <;> simp

/-- For any finite node set, total node cardinality equals honest count plus Byzantine count. -/
theorem ncard_nodes_eq_honest_add_byzantine {nodes : Set NodeInfo} (hfin : nodes.Finite) :
    nodes.ncard = (honestNodes nodes).ncard + (byzantineNodes nodes).ncard := by
  have hhon : (honestNodes nodes).Finite := hfin.subset (fun _ h ↦ h.1)
  have hbyz : (byzantineNodes nodes).Finite := hfin.subset (fun _ h ↦ h.1)
  calc
    nodes.ncard = (honestNodes nodes ∪ byzantineNodes nodes).ncard := by
      rw [honestNodes_union_byzantineNodes]
    _ = (honestNodes nodes).ncard + (byzantineNodes nodes).ncard :=
      Set.ncard_union_eq (disjoint_honestNodes_byzantineNodes nodes) hhon hbyz

/-- Byzantine fault-tolerant D-Quencer system locale, formalizing Isabelle locale
`dquencer_system` (`main.tex:902-914`). -/
@[ext]
structure DQuencerSystem : Type where
  /-- Participating sequencer nodes. -/
  nodes : Set NodeInfo
  /-- Maximum number of Byzantine nodes tolerated ($f_{\max}$). -/
  fMax : ℕ
  /-- Positive lock expiration timeout. -/
  lockTimeout : ℕ
  /-- Positive fairness bound for honest leader election. -/
  fairnessBound : ℕ
  /-- The node set is finite. -/
  finite_nodes : nodes.Finite
  /-- BFT resilience threshold $n \ge 3 f_{\max} + 1$. -/
  bft_threshold : 3 * fMax + 1 ≤ nodes.ncard
  /-- At most $f_{\max}$ nodes are Byzantine. -/
  byzantine_bound : (byzantineNodes nodes).ncard ≤ fMax
  /-- Lock timeout is strictly positive. -/
  timeout_positive : 0 < lockTimeout
  /-- Fairness bound is strictly positive. -/
  fairness_positive : 0 < fairnessBound

namespace DQuencerSystem

/-- Lemma `honest_majority` (`main.tex:919-921`): strictly more than $2 f_{\max}$ nodes are honest.
-/
theorem honest_majority (dq : DQuencerSystem) :
    2 * dq.fMax < (honestNodes dq.nodes).ncard := by
  have hpart := ncard_nodes_eq_honest_add_byzantine dq.finite_nodes
  have hbft := dq.bft_threshold
  have hbyz := dq.byzantine_bound
  omega

/-- BFT quorum intersection: any two quorums `Q₁, Q₂ ⊆ dq.nodes` of size at least
`dq.nodes.ncard - dq.fMax` intersect in at least one honest node. -/
theorem bft_quorum_intersection (dq : DQuencerSystem) {Q₁ Q₂ : Set NodeInfo}
    (hQ₁ : Q₁ ⊆ dq.nodes) (hQ₂ : Q₂ ⊆ dq.nodes)
    (hcard₁ : dq.nodes.ncard - dq.fMax ≤ Q₁.ncard)
    (hcard₂ : dq.nodes.ncard - dq.fMax ≤ Q₂.ncard) :
    ∃ n ∈ Q₁ ∩ Q₂, n ∈ honestNodes dq.nodes := by
  have hfin₁ : Q₁.Finite := dq.finite_nodes.subset hQ₁
  have hfin₂ : Q₂.Finite := dq.finite_nodes.subset hQ₂
  have hunion : (Q₁ ∪ Q₂).ncard ≤ dq.nodes.ncard :=
    Set.ncard_le_ncard (Set.union_subset hQ₁ hQ₂) dq.finite_nodes
  have hadd := Set.ncard_union_add_ncard_inter Q₁ Q₂ hfin₁ hfin₂
  have hinter : dq.fMax + 1 ≤ (Q₁ ∩ Q₂).ncard := by
    have hbft := dq.bft_threshold
    omega
  by_contra hno
  push Not at hno
  have hsub : Q₁ ∩ Q₂ ⊆ byzantineNodes dq.nodes := by
    intro n hn
    have hmem : n ∈ dq.nodes := hQ₁ hn.1
    refine ⟨hmem, ?_⟩
    cases h : n.isHonest
    · rfl
    · exact absurd ⟨hmem, h⟩ (hno n hn)
  have hle : (Q₁ ∩ Q₂).ncard ≤ (byzantineNodes dq.nodes).ncard :=
    Set.ncard_le_ncard hsub (dq.finite_nodes.subset fun _ h ↦ h.1)
  have hbyz := dq.byzantine_bound
  omega

/-- Instantiation of `DeadlockFreeLocking` (`dq_locking`, `main.tex:926-928`). -/
def toDeadlockFreeLocking (dq : DQuencerSystem) : DeadlockFreeLocking where
  timeout := dq.lockTimeout
  timeout_positive := dq.timeout_positive

/-- Instantiation of `PrioritySystem` (`main.tex:923`). -/
def toPrioritySystem (_dq : DQuencerSystem) : PrioritySystem RegMessage PriorityKey :=
  regPrioritySystem

/-- Deadlock freedom instantiated for `DQuencerSystem`. -/
theorem dq_deadlock_freedom (dq : DQuencerSystem) {lockTime currentTime : ℕ}
    (heff : dq.toDeadlockFreeLocking.lockEffective lockTime currentTime) :
    ∃ t', currentTime < t' ∧ t' ≤ lockTime + dq.lockTimeout ∧
      ¬ dq.toDeadlockFreeLocking.lockEffective lockTime t' :=
  dq.toDeadlockFreeLocking.deadlock_freedom heff

/-- Deterministic priority resolution instantiated for `DQuencerSystem`. -/
theorem dq_highest_priority_exists (dq : DQuencerSystem) {S : Set RegMessage}
    (hfin : S.Finite) (hne : S.Nonempty) :
    ∃! m, m ∈ S ∧
      ∀ m' ∈ S, dq.toPrioritySystem.priority m' ≤ dq.toPrioritySystem.priority m :=
  dq.toPrioritySystem.highest_priority_exists hfin hne

end DQuencerSystem

/-- Extended BFT sequencer locale adding leader schedule and pending request count to instantiate
`FairLeaderSystem` (`dquencer_liveness`, `main.tex:931`). -/
@[ext]
structure DQuencerLiveness : Type extends DQuencerSystem where
  /-- Leader node elected at each epoch. -/
  leaderAt : ℕ → NodeInfo
  /-- Number of pending regulatory synchronization requests at each epoch. -/
  pending : ℕ → ℕ
  /-- Every elected leader belongs to `nodes`. -/
  leader_mem : ∀ e, leaderAt e ∈ nodes
  /-- Within any `fairnessBound` consecutive epochs, at least one honest leader is elected. -/
  fair_leader :
    ∀ epoch, ∃ e, epoch ≤ e ∧ e < epoch + fairnessBound ∧ (leaderAt e).isHonest = true
  /-- An honest leader strictly decreases any positive pending count. -/
  honest_progress :
    ∀ {e}, (leaderAt e).isHonest = true → 0 < pending e → pending (e + 1) < pending e
  /-- Pending count never increases (closed-system assumption). -/
  non_honest_bounded : ∀ e, pending (e + 1) ≤ pending e

namespace DQuencerLiveness

/-- Instantiation of `FairLeaderSystem` inside `DQuencerLiveness` (`main.tex:931`). -/
def toFairLeaderSystem (dl : DQuencerLiveness) : FairLeaderSystem NodeInfo where
  leaderAt := dl.leaderAt
  isHonest n := n.isHonest = true
  pending := dl.pending
  fairnessBound := dl.fairnessBound
  fairness_bound_positive := dl.fairness_positive
  fair_leader := dl.fair_leader
  honest_progress := dl.honest_progress
  non_honest_bounded := dl.non_honest_bounded

/-- Starvation bound instantiated for `DQuencerLiveness`. -/
theorem dq_starvation_bound (dl : DQuencerLiveness) {epoch : ℕ} (hp : 0 < dl.pending epoch) :
    ∃ e, epoch ≤ e ∧ e < epoch + dl.fairnessBound ∧ dl.pending (e + 1) < dl.pending e :=
  dl.toFairLeaderSystem.starvation_bound hp

/-- Bounded eventual completion instantiated for `DQuencerLiveness`. -/
theorem dq_eventual_completion_bounded (dl : DQuencerLiveness) (epoch : ℕ) :
    ∃ eFinal, epoch ≤ eFinal ∧
      eFinal ≤ epoch + dl.pending epoch * dl.fairnessBound ∧
      dl.pending eFinal = 0 :=
  dl.toFairLeaderSystem.eventual_completion_bounded epoch

/-- Eventual completion instantiated for `DQuencerLiveness`. -/
theorem dq_eventual_completion (dl : DQuencerLiveness) :
    ∃ eFinal, dl.pending eFinal = 0 :=
  dl.toFairLeaderSystem.eventual_completion

end DQuencerLiveness

section CombinedTheorem

variable {C : Type u} {A : Type v} {O : Type w}

/-- Theorem `combined_safety_liveness` (`main.tex:997-1009`):
from a valid global state, if a valid regulatory transition `s → s'` is requested on `source` for
asset `aid`, then `sync` necessarily succeeds and produces a valid global state `gs'`.
Follows `main.tex:1011` by invoking `lock_acquire_success` and `valid_state_preservation`, and
strictly generalizes `main.tex:997-1009` by discharging the redundant hypotheses
`assetExists gs source aid` (implied by `hcur`), `¬ isLocked gs aid` (implied by `hvalid`), and
`finite (connectedChains gs aid)` (unneeded under pointwise update). -/
theorem combined_safety_liveness
    {gs : GlobalState C A O} {source : C} {action : RegAction}
    {aid : A} {s s' : RegState}
    (hvalid : validState gs)
    (hcur : getRegState gs source aid = some s)
    (htrans : regTransition s action = some s') :
    ∃ gs', sync source action aid gs = some gs' ∧ validState gs' := by
  obtain ⟨gsLocked, hacq, _, _, _⟩ :=
    lock_acquire_success (not_isLocked_of_validState hvalid aid)
  have hsync := sync_eq_some_of_acquireLock hcur htrans hacq
  exact ⟨_, hsync, valid_state_preservation hvalid hsync⟩

/-- Combined safety--liveness theorem additionally returning cross-chain agreement on every
connected chain and per-asset isolation. -/
theorem combined_safety_liveness_full
    {gs : GlobalState C A O} {source : C} {action : RegAction}
    {aid : A} {s s' : RegState}
    (hvalid : validState gs)
    (hcur : getRegState gs source aid = some s)
    (htrans : regTransition s action = some s') :
    ∃ gs', sync source action aid gs = some gs' ∧
      validState gs' ∧
      (∀ c ∈ connectedChains gs aid, getRegState gs' c aid = some s') ∧
      (∀ c aid', aid' ≠ aid → getRegState gs' c aid' = getRegState gs c aid') := by
  obtain ⟨gs', hsync, hvalid'⟩ := combined_safety_liveness hvalid hcur htrans
  exact ⟨gs', hsync, hvalid',
    fun _ hc ↦ regulatory_homomorphism hcur htrans hsync hc,
    fun _ _ hne ↦ sync_isolation_reg hsync hne⟩

/-- Unified four-part guarantee for a `DQuencerLiveness` system (Section 6.3,
`main.tex:1014-1022`): (1) cross-domain safety and validity preservation, (2) deterministic
priority selection on any nonempty finite set of conflicting `RegMessage`s, (3) deadlock-free
bounded lock expiration, and (4) honest majority (`> 2 fMax`) together with bounded-epoch
starvation freedom. -/
theorem DQuencerLiveness.dquencer_full_guarantee (dl : DQuencerLiveness)
    {gs : GlobalState C A O} {source : C} {action : RegAction}
    {aid : A} {s s' : RegState}
    (hvalid : validState gs)
    (hcur : getRegState gs source aid = some s)
    (htrans : regTransition s action = some s')
    {S : Set RegMessage} (hfinS : S.Finite) (hneS : S.Nonempty)
    {lockTime currentTime : ℕ}
    (heff : dl.toDeadlockFreeLocking.lockEffective lockTime currentTime) :
    (∃ gs', sync source action aid gs = some gs' ∧ validState gs' ∧
      ∀ c ∈ connectedChains gs aid, getRegState gs' c aid = some s') ∧
    (∃! m, m ∈ S ∧
      ∀ m' ∈ S, dl.toPrioritySystem.priority m' ≤ dl.toPrioritySystem.priority m) ∧
    (∃ t', currentTime < t' ∧ t' ≤ lockTime + dl.lockTimeout ∧
      ¬ dl.toDeadlockFreeLocking.lockEffective lockTime t') ∧
    (2 * dl.fMax < (honestNodes dl.nodes).ncard ∧
      ∃ eFinal, eFinal ≤ dl.pending 0 * dl.fairnessBound ∧ dl.pending eFinal = 0) := by
  refine ⟨?_, dl.dq_highest_priority_exists hfinS hneS, dl.dq_deadlock_freedom heff, ?_⟩
  · obtain ⟨gs', hsync, hvalid', hhom, _⟩ := combined_safety_liveness_full hvalid hcur htrans
    exact ⟨gs', hsync, hvalid', hhom⟩
  · refine ⟨dl.honest_majority, ?_⟩
    obtain ⟨eFinal, _, hbound, hdone⟩ := dl.dq_eventual_completion_bounded 0
    exact ⟨eFinal, by simpa using hbound, hdone⟩

end CombinedTheorem

/-! ### Non-Degenerate Intended-Domain Witness (Table 3: 20 Nodes, 6 Byzantine) -/

/-- Unconditional non-degenerate intended-domain witness matching Table 3 (`main.tex:1039`,
`20 nodes ⇒ max 6 Byzantine`): constructs a 20-node `DQuencerLiveness` system with 6 Byzantine
nodes (`0..5`) and 14 honest nodes (`6..19`), `fMax = 6`, `lockTimeout = 10`, `fairnessBound = 7`,
cyclic leader schedule, and 5 initial pending requests, together with three conflicting regulatory
messages (`regional freeze`, `national seize`, `international confiscate`) where the international
confiscation deterministically wins. -/
theorem dquencer_n20_f6_nonvacuous :
    ∃ dl : DQuencerLiveness,
      dl.nodes.ncard = 20 ∧
      dl.fMax = 6 ∧
      (honestNodes dl.nodes).ncard = 14 ∧
      dl.toPrioritySystem.selectHighest
        ({⟨.regional, 10, .freeze, 1⟩,
          ⟨.national, 5, .seize, 2⟩,
          ⟨.international, 20, .confiscate, 3⟩} : Set RegMessage) =
        some ⟨.international, 20, .confiscate, 3⟩ ∧
      ∃ eFinal, dl.pending eFinal = 0 := by
  let nodeOf : Fin 20 → NodeInfo := fun i ↦ ⟨i.val, decide (6 ≤ i.val)⟩
  have hinj : Function.Injective nodeOf := by
    intro i j h
    have hv : i.val = j.val := congrArg NodeInfo.nodeId h
    exact Fin.ext hv
  let nodeSet : Set NodeInfo := Set.range nodeOf
  have hfin : nodeSet.Finite := by
    rw [show nodeSet = nodeOf '' Set.univ by simp [nodeSet]]
    exact Set.finite_univ.image nodeOf
  have hcard : nodeSet.ncard = 20 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbyzEq : byzantineNodes nodeSet = nodeOf '' {i : Fin 20 | i.val < 6} := by
    ext n
    simp only [byzantineNodes, nodeSet, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨i, rfl⟩, hfalse⟩
      refine ⟨i, ?_, rfl⟩
      simp only [nodeOf, decide_eq_false_iff_not, not_le] at hfalse
      exact hfalse
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      simp only [nodeOf, decide_eq_false_iff_not, not_le]
      exact hi
  have hbyzCard : (byzantineNodes nodeSet).ncard = 6 := by
    rw [hbyzEq, Set.ncard_image_of_injective _ hinj]
    have hfin6 : ({i : Fin 20 | i.val < 6} : Set (Fin 20)) =
        ((Finset.univ.filter fun i : Fin 20 ↦ i.val < 6) : Set (Fin 20)) := by
      ext i
      simp
    rw [hfin6, Set.ncard_coe_finset]
    decide
  let leader : ℕ → NodeInfo := fun e ↦ nodeOf ⟨e % 20, Nat.mod_lt e (by decide)⟩
  let pend : ℕ → ℕ := fun e ↦ 5 - (e / 20 * 14 + (e % 20 - 6))
  let dl : DQuencerLiveness :=
    { nodes := nodeSet
      fMax := 6
      lockTimeout := 10
      fairnessBound := 7
      finite_nodes := hfin
      bft_threshold := by omega
      byzantine_bound := by omega
      timeout_positive := by decide
      fairness_positive := by decide
      leaderAt := leader
      pending := pend
      leader_mem := fun e ↦ ⟨⟨e % 20, Nat.mod_lt e (by decide)⟩, rfl⟩
      fair_leader := by
        intro epoch
        by_cases h6 : 6 ≤ epoch % 20
        · refine ⟨epoch, le_rfl, by omega, ?_⟩
          simp only [leader, nodeOf, decide_eq_true_eq]
          exact h6
        · refine ⟨epoch + (6 - epoch % 20), by omega, by omega, ?_⟩
          simp only [leader, nodeOf, decide_eq_true_eq]
          omega
      honest_progress := by
        intro e hhon hpos
        simp only [leader, nodeOf, decide_eq_true_eq] at hhon
        simp only [pend] at hpos ⊢
        have hstep : (e + 1) / 20 * 14 + ((e + 1) % 20 - 6) =
            e / 20 * 14 + (e % 20 - 6) + 1 := by
          omega
        omega
      non_honest_bounded := by
        intro e
        simp only [pend]
        have hmono : e / 20 * 14 + (e % 20 - 6) ≤
            (e + 1) / 20 * 14 + ((e + 1) % 20 - 6) := by
          omega
        omega }
  have hhonCard : (honestNodes dl.nodes).ncard = 14 := by
    have hpart := ncard_nodes_eq_honest_add_byzantine dl.finite_nodes
    have hdl : dl.nodes = nodeSet := rfl
    rw [hdl] at hpart ⊢
    omega
  let m₁ : RegMessage := ⟨.regional, 10, .freeze, 1⟩
  let m₂ : RegMessage := ⟨.national, 5, .seize, 2⟩
  let m₃ : RegMessage := ⟨.international, 20, .confiscate, 3⟩
  have hsel :
      dl.toPrioritySystem.selectHighest ({m₁, m₂, m₃} : Set RegMessage) = some m₃ := by
    apply dl.toPrioritySystem.select_highest_deterministic
    · exact (Set.finite_singleton m₃).insert m₂ |>.insert m₁
    · simp
    · intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · exact le_of_lt (msgPriority_lt_of_authorityRank_lt (by decide))
      · exact le_of_lt (msgPriority_lt_of_authorityRank_lt (by decide))
      · exact le_rfl
  exact ⟨dl, hcard, rfl, hhonCard, hsel, dl.dq_eventual_completion⟩

end Papers.arxiv_2604_03844
