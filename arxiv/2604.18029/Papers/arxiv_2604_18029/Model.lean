module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Sadhukhan, Adri Bhattacharya,
   Anisur Rahaman Molla, "Toward Optimality: A Tighter Analysis of Message Complexity for Leader
   Election in Diameter-Two Networks", arXiv:2604.18029, https://arxiv.org/abs/2604.18029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Synchronous CONGEST Model, Leader Election, and Algorithm 1

This module formalizes Section 2 (`main.tex:334-351`) and Algorithm 1
(`alg:degree_based_leader_election`, `main.tex:386-409`) of Sadhukhan, Bhattacharya, and Molla,
*Toward Optimality: A Tighter Analysis of Message Complexity for Leader Election in Diameter-Two
Networks* (`arXiv:2604.18029`).

## Main definitions

* `Papers.arxiv_2604_18029.LeaderStatus`: node status values `{⊥, ELECTED, NON-ELECTED}`
  (Definition 1, `def:le`).
* `Papers.arxiv_2604_18029.SolvesLeaderElectionIn`: implicit leader election specification in
  `T` synchronous rounds (Definition 1, `def:le`), bridged to
  `Cslib.Distributed.LocalGraph.ElectsUniqueLeader`.
* `Papers.arxiv_2604_18029.PointToPointProtocol`: synchronous point-to-point message-passing
  protocol on a simple graph `G`, tracking per-round local states and exact message counts across
  edges.
* `Papers.arxiv_2604_18029.leaderElectionProtocol`: the 2-round randomized leader election
  protocol of Chatterjee–Pandurangan–Robinson (Algorithm 1, `alg:degree_based_leader_election`).
* `Papers.arxiv_2604_18029.candidateProb`, `Papers.arxiv_2604_18029.candidatePMF`: independent
  candidate sampling probability `p_v = (1 + log₂ d_v) / d_v` and product `PMF` via
  `Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.coin`.
* `Papers.arxiv_2604_18029.nodeMessages`, `Papers.arxiv_2604_18029.totalMessages`: candidate
  message variables `M_v = 2 d_v X_v` and total messages `M^{entire} = ∑ v, M_v`.

## Main results

* `Papers.arxiv_2604_18029.edge_bounds_of_diam_eq_two`: diameter-two graphs satisfy
  `n - 1 ≤ m < n (n - 1) / 2` (`main.tex:345`).
* `Papers.arxiv_2604_18029.leaderElectionProtocol_totalMessages`: exact round-by-round message
  count of Algorithm 1 equals `M^{entire} = ∑ v, 2 d_v X_v` (`main.tex:449-452`).
* `Papers.arxiv_2604_18029.leaderElectionProtocol_solves_iff`: on a diameter-two network with
  unique node IDs, Algorithm 1 solves leader election in `2` rounds if and only if at least one
  candidate is selected.
-/

public section

namespace Papers.arxiv_2604_18029

open SimpleGraph Finset

/-! ### Diameter-Two Graph Properties (`main.tex:344-345`) -/

section DiamTwoGeneral

variable {V : Type*} {G : SimpleGraph V}

/-- Every graph of diameter `2` is connected. -/
theorem connected_of_diam_eq_two (hG : G.diam = 2) : G.Connected := by
  have hne : G.diam ≠ 0 := by omega
  have : Nontrivial V := G.nontrivial_of_diam_ne_zero hne
  exact G.connected_of_ediam_ne_top (G.ediam_ne_top_of_diam_ne_zero hne)

/-- Every graph of diameter `2` has extended diameter `2`. -/
theorem ediam_eq_two_of_diam_eq_two (hG : G.diam = 2) : G.ediam = 2 := by
  have hne : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hcast : (G.diam : ENat) = G.ediam := G.natCast_diam_eq_ediam_iff.mpr hne
  rw [← hcast, hG]
  rfl

/-- Every pair of distinct vertices in a diameter-two graph is either adjacent or shares a common
neighbor. -/
theorem adj_or_exists_common_neighbor_of_diam_eq_two (hG : G.diam = 2) {u v : V} (hne : u ≠ v) :
    G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  have hconn : G.Connected := connected_of_diam_eq_two hG
  have hediam : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hle : G.dist u v ≤ 2 := hG ▸ G.dist_le_diam hediam
  have hpos : 0 < G.dist u v :=
    Nat.pos_of_ne_zero fun h0 =>
      hne ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr (hconn u v)))
  have hcases : G.dist u v = 1 ∨ G.dist u v = 2 := by omega
  rcases hcases with h1 | h2
  · exact Or.inl (G.dist_eq_one_iff_adj.mp h1)
  · right
    obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    rw [h2] at hp
    cases p with
    | nil => simp at hp
    | cons hadj₁ p₁ =>
      cases p₁ with
      | nil => simp at hp
      | cons hadj₂ p₂ =>
        cases p₂ with
        | nil => exact ⟨_, hadj₁, hadj₂⟩
        | cons _ _ => simp at hp

end DiamTwoGeneral

section DiamTwoFinite

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every finite graph of diameter `2` has at least `3` vertices. -/
theorem three_le_card_of_diam_eq_two (hG : G.diam = 2) : 3 ≤ Fintype.card V := by
  have hconn : G.Connected := connected_of_diam_eq_two hG
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [hG] at huv
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [huv] at hp
  cases p with
  | nil => simp at hp
  | @cons _ w _ hadj₁ p₁ =>
    cases p₁ with
    | nil => simp at hp
    | cons hadj₂ p₂ =>
      cases p₂ with
      | nil =>
        have huv_ne : u ≠ v := by
          intro h
          subst h
          simp at huv
        have huw : u ≠ w := hadj₁.ne
        have hwv : w ≠ v := hadj₂.ne
        classical
        have hcard : ({u, w, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hwv]
          · simp [huw, huv_ne]
        calc
          3 = ({u, w, v} : Finset V).card := hcard.symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = Fintype.card V := Finset.card_univ
      | cons _ _ => simp at hp

/-- In a finite diameter-two graph, every vertex has positive degree (`d_v ≥ 1`). -/
theorem degree_pos_of_diam_eq_two [DecidableRel G.Adj] (hG : G.diam = 2) (v : V) :
    0 < G.degree v := by
  have hconn : G.Connected := connected_of_diam_eq_two hG
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p, _⟩ := (hconn v w).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- In any finite simple graph, every vertex has degree strictly less than `|V|`. -/
theorem degree_lt_card [DecidableRel G.Adj] (v : V) : G.degree v < Fintype.card V := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub =>
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (hsub (Finset.mem_univ v)))⟩

/-- Edge-count bounds for diameter-two graphs (`main.tex:345`): `n - 1 ≤ m < n (n - 1) / 2`. -/
theorem edge_bounds_of_diam_eq_two [Fintype G.edgeSet] (hG : G.diam = 2) :
    Fintype.card V - 1 ≤ G.edgeFinset.card ∧
      G.edgeFinset.card < Fintype.card V * (Fintype.card V - 1) / 2 := by
  classical
  have hconn : G.Connected := connected_of_diam_eq_two hG
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    have hTcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hle : T.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG)
    omega
  · have hne_top : G ≠ ⊤ := by
      intro htop
      have h1 : G.diam = 1 := (G.diam_eq_one).mpr htop
      omega
    have hlt_top : G < ⊤ := lt_top_iff_ne_top.mpr hne_top
    have hlt_edges : G.edgeFinset.card < (⊤ : SimpleGraph V).edgeFinset.card :=
      Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hlt_top)
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right] at hlt_edges
    exact hlt_edges

end DiamTwoFinite

/-! ### Definition 1: Implicit Leader Election (`def:le`, `main.tex:346-350`) -/

/-- Node status variable in the implicit leader election problem (Definition 1, `def:le`,
`main.tex:347`): `{⊥, ELECTED, NON-ELECTED}`. -/
inductive LeaderStatus where
  /-- Initial undecided status `⊥`. -/
  | undecided
  /-- Elected leader status `ELECTED`. -/
  | elected
  /-- Non-elected status `NON-ELECTED`. -/
  | nonElected
  deriving DecidableEq, Repr

namespace LeaderStatus

/-- Boolean indicator of whether a node status is `ELECTED`. -/
@[expose] def isElected : LeaderStatus → Bool
  | .elected => true
  | .undecided => false
  | .nonElected => false

@[simp] theorem isElected_undecided : isElected .undecided = false := rfl
@[simp] theorem isElected_elected : isElected .elected = true := rfl
@[simp] theorem isElected_nonElected : isElected .nonElected = false := rfl

@[simp] theorem isElected_eq_true_iff (s : LeaderStatus) :
    s.isElected = true ↔ s = .elected := by
  cases s <;> simp

end LeaderStatus

/-- Definition 1 (`def:le`, `main.tex:346-350`): a round-indexed status trajectory
`status : ℕ → V → LeaderStatus` solves implicit leader election in `T` rounds if every node starts
in `.undecided` at round `0`, and from round `T` onward a unique node sets its status to `.elected`
while every other node sets its status to `.nonElected`. -/
def SolvesLeaderElectionIn {V : Type*} (status : ℕ → V → LeaderStatus) (T : ℕ) : Prop :=
  (∀ u, status 0 u = .undecided) ∧
    ∃ u : V, ∀ r, T ≤ r → status r u = .elected ∧ ∀ v : V, v ≠ u → status r v = .nonElected

/-- If `status` solves implicit leader election in `T` rounds, then in every round `r ≥ T` the
elected indicator satisfies `Cslib.Distributed.LocalGraph.ElectsUniqueLeader`. -/
theorem solvesLeaderElectionIn_imp_electsUniqueLeader {V : Type*}
    {status : ℕ → V → LeaderStatus} {T : ℕ} (h : SolvesLeaderElectionIn status T)
    {r : ℕ} (hr : T ≤ r) :
    Cslib.Distributed.LocalGraph.ElectsUniqueLeader (fun u => (status r u).isElected) := by
  obtain ⟨_, u, hu⟩ := h
  obtain ⟨hue, hother⟩ := hu r hr
  refine ⟨u, by simp [hue], fun v hv => ?_⟩
  by_contra hne
  have hvne : status r v = .nonElected := hother v hne
  simp [hvne] at hv

/-! ### Synchronous Point-to-Point Message-Passing Model (`main.tex:335-343`) -/

/-- A deterministic synchronous point-to-point message-passing protocol on vertex set `V`.

In each synchronous round `r`, each node `u` may selectively send an optional message
`send r (state r u) w : Option M` to each neighbor `w` along its incident edge, receives messages
sent along incident edges in the same round, updates its local state via `recv`, and exposes its
current `LeaderStatus` via `status`. -/
structure PointToPointProtocol (V I S M : Type*) where
  /-- Initial local state from a node's local input (ID and local random choice). -/
  init : I → S
  /-- Optional message sent in round `r` from local state `s` toward neighbor `w`. -/
  send : ℕ → S → V → Option M
  /-- Local state update after round `r` from own state and incoming neighbor messages. -/
  recv : ℕ → S → (V → Option M) → S
  /-- Current leader-election status of a node in local state `s`. -/
  status : S → LeaderStatus

namespace PointToPointProtocol

variable {V I S M : Type*} (P : PointToPointProtocol V I S M)

/-- Local state of node `u` after `r` synchronous rounds on `G` with local inputs `x`. -/
def state (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I) : ℕ → V → S
  | 0, u => P.init (x u)
  | r + 1, u =>
    P.recv r (state G x r u) (fun w => if G.Adj u w then P.send r (state G x r w) u else none)

@[simp] theorem state_zero (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I) (u : V) :
    P.state G x 0 u = P.init (x u) := by
  rfl

theorem state_succ (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I) (r : ℕ) (u : V) :
    P.state G x (r + 1) u =
      P.recv r (P.state G x r u)
        (fun w => if G.Adj u w then P.send r (P.state G x r w) u else none) := by
  rfl

/-- Leader-election status trajectory of protocol `P` on `G` with inputs `x`. -/
def statusAt (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I) (r : ℕ) (u : V) : LeaderStatus :=
  P.status (P.state G x r u)

theorem statusAt_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I) (r : ℕ) (u : V) :
    P.statusAt G x r u = P.status (P.state G x r u) := by
  rfl

/-- Exact number of messages transmitted across all directed edges in round `r`. -/
def roundMessages [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I) (r : ℕ) : ℕ :=
  ∑ u : V, ((G.neighborFinset u).filter (fun w => (P.send r (P.state G x r u) w).isSome)).card

/-- Total number of messages transmitted during the first `R` rounds (`0, 1, ..., R - 1`). -/
def totalMessagesUpTo [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I)
    (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, P.roundMessages G x r

theorem roundMessages_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I)
    (r : ℕ) :
    P.roundMessages G x r =
      ∑ u : V,
        ((G.neighborFinset u).filter (fun w => (P.send r (P.state G x r u) w).isSome)).card := by
  rfl

theorem totalMessagesUpTo_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → I)
    (R : ℕ) :
    P.totalMessagesUpTo G x R = ∑ r ∈ Finset.range R, P.roundMessages G x r := by
  rfl

end PointToPointProtocol

/-! ### Algorithm 1: Randomized Leader Election (`alg:degree_based_leader_election`) -/

/-- Local state of a node during Algorithm 1 (`main.tex:386-409`). -/
structure LeaderElectionState (V : Type*) where
  /-- The node's unique identifier. -/
  nodeId : ℕ
  /-- Whether the node became a candidate in Line 1. -/
  isCandidate : Bool
  /-- Minimum ID observed as referee in Round 1 (Lines 5–6), or `none` if no candidate lies in the
  closed neighborhood. -/
  refereeMinId : Option ℕ
  /-- Indicator of neighbors from which this node received a candidate ID in Round 1. -/
  receivedFrom : V → Bool
  /-- Current leader-election status (`⊥`, `ELECTED`, `NON-ELECTED`). -/
  nodeStatus : LeaderStatus

/-- Minimum ID computed by a referee node `w` in Lines 5–6 of Algorithm 1 from received neighbor
candidate IDs `incoming` and its own ID `ownId` (if `isCand = true`). -/
def computeRefereeMinId {V : Type*} [Fintype V] (ownId : ℕ) (isCand : Bool)
    (incoming : V → Option ℕ) : Option ℕ :=
  let received : Finset ℕ := Finset.univ.biUnion (fun v => (incoming v).toFinset)
  let allIds : Finset ℕ := if isCand then insert ownId received else received
  if h : allIds.Nonempty then some (allIds.min' h) else none

private theorem mem_received_iff {V : Type*} [Fintype V] (incoming : V → Option ℕ) (x : ℕ) :
    x ∈ Finset.univ.biUnion (fun v => (incoming v).toFinset) ↔ ∃ v : V, incoming v = some x := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def]

/-- Characterization of `computeRefereeMinId`: it returns `some m` iff `m` is the minimum ID among
all received neighbor IDs and (when `isCand = true`) `ownId`. -/
theorem computeRefereeMinId_eq_some_iff {V : Type*} [Fintype V] (ownId : ℕ) (isCand : Bool)
    (incoming : V → Option ℕ) (m : ℕ) :
    computeRefereeMinId ownId isCand incoming = some m ↔
      ((isCand = true ∧ m = ownId) ∨ ∃ v : V, incoming v = some m) ∧
        (isCand = true → m ≤ ownId) ∧
        (∀ v : V, ∀ x : ℕ, incoming v = some x → m ≤ x) := by
  let received : Finset ℕ := Finset.univ.biUnion (fun v => (incoming v).toFinset)
  let allIds : Finset ℕ := if isCand then insert ownId received else received
  change (if h : allIds.Nonempty then some (allIds.min' h) else none) = some m ↔ _
  have hmem_all : ∀ x, x ∈ allIds ↔ (isCand = true ∧ x = ownId) ∨ ∃ v : V, incoming v = some x := by
    intro x
    cases isCand <;> simp [allIds, received]
  by_cases hne : allIds.Nonempty
  · rw [dite_eq_left hne]
    simp only [Option.some.injEq]
    constructor
    · intro hmin
      subst hmin
      have hkm : allIds.min' hne ∈ allIds := Finset.min'_mem allIds hne
      have hkle : ∀ x ∈ allIds, allIds.min' hne ≤ x := fun x hx => Finset.min'_le allIds x hx
      refine ⟨(hmem_all _).mp hkm, ?_, ?_⟩
      · intro hc
        exact hkle ownId ((hmem_all ownId).mpr (Or.inl ⟨hc, rfl⟩))
      · intro v x hvx
        exact hkle x ((hmem_all x).mpr (Or.inr ⟨v, hvx⟩))
    · rintro ⟨hm_mem, hm_own, hm_inc⟩
      have hm_in : m ∈ allIds := (hmem_all m).mpr hm_mem
      have hle1 : allIds.min' hne ≤ m := Finset.min'_le allIds m hm_in
      have hle2 : m ≤ allIds.min' hne := Finset.le_min' allIds hne m fun x hx => by
        rcases (hmem_all x).mp hx with ⟨hc, rfl⟩ | ⟨v, hv⟩
        · exact hm_own hc
        · exact hm_inc v x hv
      exact le_antisymm hle1 hle2
  · rw [dite_eq_right hne]
    simp only [reduceCtorEq, false_iff, not_and]
    intro hmem
    exact False.elim (hne ⟨m, (hmem_all m).mpr hmem⟩)

/-- Algorithm 1 (`alg:degree_based_leader_election`, `main.tex:386-409`) as a synchronous
point-to-point message-passing protocol on vertex set `V`.

Each node `v` receives local input `(id v, cand v) : ℕ × Bool` (where `cand v` is sampled
independently with probability `p_v = (1 + log₂ d_v) / d_v`).
* Round 0 (Lines 1–4): candidate nodes send their ID to all neighbors; non-candidates send nothing.
  Each node acts as referee (Lines 5–6), recording the minimum candidate ID in its closed
  neighborhood and which neighbors sent candidate IDs.
* Round 1 (Lines 7–9): each referee sends its computed minimum ID back to every neighbor that sent
  it a candidate ID in Round 0. Each candidate declares `.elected` iff every received reply equals
  its own ID; otherwise (and for non-candidates) it declares `.nonElected`.
* Rounds `r ≥ 2`: no messages are sent and states remain fixed. -/
def leaderElectionProtocol (V : Type*) [Fintype V] :
    PointToPointProtocol V (ℕ × Bool) (LeaderElectionState V) ℕ where
  init inp :=
    { nodeId := inp.1
      isCandidate := inp.2
      refereeMinId := none
      receivedFrom := fun _ => false
      nodeStatus := .undecided }
  send r st w :=
    match r with
    | 0 => if st.isCandidate then some st.nodeId else none
    | 1 => if st.receivedFrom w then st.refereeMinId else none
    | _ + 2 => none
  recv r st incoming :=
    match r with
    | 0 =>
      { st with
        refereeMinId := computeRefereeMinId st.nodeId st.isCandidate incoming
        receivedFrom := fun w => (incoming w).isSome }
    | 1 =>
      let allMatch : Bool :=
        decide (∀ w : V, incoming w = none ∨ incoming w = some st.nodeId)
      { st with
        nodeStatus := if st.isCandidate && allMatch then .elected else .nonElected }
    | _ + 2 => st
  status st := st.nodeStatus

/-- Candidate-charged message variable `M_v = 2 d_v X_v` (`main.tex:450`). -/
def nodeMessages {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cand : V → Bool) (v : V) : ℝ :=
  if cand v then 2 * (G.degree v : ℝ) else 0

/-- Total message variable `M^{entire} = ∑ v, M_v = ∑ v, 2 d_v X_v` (`main.tex:445,452`). -/
def totalMessages {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cand : V → Bool) : ℝ :=
  ∑ v : V, nodeMessages G cand v

@[simp] theorem nodeMessages_true {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {cand : V → Bool} {v : V} (hv : cand v = true) :
    nodeMessages G cand v = 2 * (G.degree v : ℝ) := by
  simp [nodeMessages, hv]

@[simp] theorem nodeMessages_false {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {cand : V → Bool} {v : V} (hv : cand v = false) :
    nodeMessages G cand v = 0 := by
  simp [nodeMessages, hv]

theorem nodeMessages_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cand : V → Bool) (v : V) :
    0 ≤ nodeMessages G cand v := by
  unfold nodeMessages
  split_ifs <;> positivity

theorem totalMessages_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cand : V → Bool) :
    totalMessages G cand = ∑ v : V, nodeMessages G cand v := by
  rfl

section AlgorithmAnalysis

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (id : V → ℕ) (cand : V → Bool)

private theorem state_one_fields (w : V) :
    let st1 := (leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w
    st1.nodeId = id w ∧
      st1.isCandidate = cand w ∧
      st1.refereeMinId = computeRefereeMinId (id w) (cand w)
        (fun v => if G.Adj w v ∧ cand v = true then some (id v) else none) ∧
      (∀ v, st1.receivedFrom v = decide (G.Adj w v ∧ cand v = true)) := by
  have hinc :
      (fun v => if G.Adj w v then
          (leaderElectionProtocol V).send 0
            ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 0 v) w
        else none) =
      (fun v => if G.Adj w v ∧ cand v = true then some (id v) else none) := by
    funext v
    by_cases hadj : G.Adj w v <;> cases hcv : cand v <;>
      simp [leaderElectionProtocol, hadj, hcv]
  have h1 : (leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w =
      { nodeId := id w
        isCandidate := cand w
        refereeMinId := computeRefereeMinId (id w) (cand w)
          (fun v => if G.Adj w v ∧ cand v = true then some (id v) else none)
        receivedFrom := fun v =>
          (if G.Adj w v ∧ cand v = true then some (id v) else none).isSome
        nodeStatus := .undecided } := by
    rw [PointToPointProtocol.state_succ, hinc]
    rfl
  rw [h1]
  refine ⟨rfl, rfl, rfl, fun v => ?_⟩
  by_cases h : G.Adj w v ∧ cand v = true <;> simp [h]

private theorem state_ge_two_eq (r : ℕ) (hr : 2 ≤ r) (u : V) :
    (leaderElectionProtocol V).state G (fun v => (id v, cand v)) r u =
      (leaderElectionProtocol V).state G (fun v => (id v, cand v)) 2 u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, PointToPointProtocol.state_succ, ih]
    rw [show 2 + k = k + 2 by omega]
    rfl

/-- Exact message count in Round 1 (index `0`) of Algorithm 1: every candidate sends its ID to all
neighbors. -/
theorem leaderElectionProtocol_roundMessages_zero :
    (leaderElectionProtocol V).roundMessages G (fun v => (id v, cand v)) 0 =
      ∑ v : V, if cand v then G.degree v else 0 := by
  rw [PointToPointProtocol.roundMessages_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hcv : cand v
  · simp [leaderElectionProtocol, hcv]
  · simp [leaderElectionProtocol, hcv, G.card_neighborFinset_eq_degree]

/-- Exact message count in Round 2 (index `1`) of Algorithm 1: every referee sends its minimum ID
back to each candidate neighbor, matching `∑ v, d_v X_v` by edge symmetry. -/
theorem leaderElectionProtocol_roundMessages_one :
    (leaderElectionProtocol V).roundMessages G (fun v => (id v, cand v)) 1 =
      ∑ v : V, if cand v then G.degree v else 0 := by
  classical
  rw [PointToPointProtocol.roundMessages_eq]
  have hterm : ∀ w : V,
      ((G.neighborFinset w).filter (fun v =>
        ((leaderElectionProtocol V).send 1
          ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v).isSome)).card =
        ∑ v : V, if G.Adj w v ∧ cand v = true then 1 else 0 := by
    intro w
    obtain ⟨_, _, href, hrec⟩ := state_one_fields G id cand w
    have hfilt : ∀ v ∈ G.neighborFinset w,
        ((leaderElectionProtocol V).send 1
          ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v).isSome =
          cand v := by
      intro v hv
      have hadj : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      have hsend :
          (leaderElectionProtocol V).send 1
            ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v =
          if ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w).receivedFrom v
          then ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w).refereeMinId
          else none := rfl
      rw [hsend, hrec v, href]
      cases hcv : cand v
      · simp [hadj]
      · simp only [hadj, and_self, decide_true, ↓reduceIte]
        have hne :
            (let received : Finset ℕ :=
                Finset.univ.biUnion fun u =>
                  (if G.Adj w u ∧ cand u = true then some (id u) else none).toFinset
              if cand w then insert (id w) received else received).Nonempty := by
          refine ⟨id v, ?_⟩
          have hv_rec : id v ∈ Finset.univ.biUnion fun u =>
              (if G.Adj w u ∧ cand u = true then some (id u) else none).toFinset := by
            rw [mem_received_iff]
            exact ⟨v, by simp [hadj, hcv]⟩
          cases cand w <;> simp [hv_rec]
        unfold computeRefereeMinId
        simp only [hne, ↓reduceDIte, Option.isSome_some]
    have hcard_eq :
        ((G.neighborFinset w).filter (fun v =>
          ((leaderElectionProtocol V).send 1
            ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v).isSome)).card =
        ((G.neighborFinset w).filter (fun v => cand v = true)).card := by
      congr 1
      refine Finset.filter_congr fun v hv => ?_
      rw [hfilt v hv]
    have hsub : (G.neighborFinset w).filter (fun v => cand v = true) =
        Finset.univ.filter (fun v => G.Adj w v ∧ cand v = true) := by
      ext v
      simp [G.mem_neighborFinset]
    rw [hcard_eq, hsub, Finset.card_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hcv : cand v
  · simp
  · simp only [and_true, ↓reduceIte]
    have hdeg : (∑ w : V, if G.Adj w v then 1 else 0) = (G.neighborFinset v).card := by
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [G.mem_neighborFinset, adj_comm]
    rw [hdeg, G.card_neighborFinset_eq_degree]

/-- Algorithm 1 sends `0` messages in every round `r ≥ 2`. -/
theorem leaderElectionProtocol_roundMessages_of_ge_two {r : ℕ} (hr : 2 ≤ r) :
    (leaderElectionProtocol V).roundMessages G (fun v => (id v, cand v)) r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [PointToPointProtocol.roundMessages_eq]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [show 2 + k = k + 2 by omega]
  simp [leaderElectionProtocol]

/-- Exact total message count of Algorithm 1 across all `R ≥ 2` rounds (`main.tex:449-452`):
`((leaderElectionProtocol V).totalMessagesUpTo G (fun v ↦ (id v, cand v)) R : ℝ) = M^{entire}`. -/
theorem leaderElectionProtocol_totalMessages {R : ℕ} (hR : 2 ≤ R) :
    ((leaderElectionProtocol V).totalMessagesUpTo G (fun v => (id v, cand v)) R : ℝ) =
      totalMessages G cand := by
  have hsum_nat :
      (leaderElectionProtocol V).totalMessagesUpTo G (fun v => (id v, cand v)) R =
        (leaderElectionProtocol V).roundMessages G (fun v => (id v, cand v)) 0 +
          (leaderElectionProtocol V).roundMessages G (fun v => (id v, cand v)) 1 := by
    rw [PointToPointProtocol.totalMessagesUpTo_eq]
    have hsplit : Finset.range R =
        insert 0 (insert 1 ((Finset.range R).filter (fun r => 2 ≤ r))) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · have hzero : ∑ r ∈ (Finset.range R).filter (fun r => 2 ≤ r),
          (leaderElectionProtocol V).roundMessages G (fun v => (id v, cand v)) r = 0 :=
        Finset.sum_eq_zero fun r hr =>
          leaderElectionProtocol_roundMessages_of_ge_two G id cand (Finset.mem_filter.mp hr).2
      rw [hzero, add_zero]
    · simp
    · simp
  rw [hsum_nat, leaderElectionProtocol_roundMessages_zero,
    leaderElectionProtocol_roundMessages_one, totalMessages_eq_sum]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hcv : cand v <;> simp [nodeMessages, hcv]
  ring

/-- Deterministic 2-round correctness of Algorithm 1 (`alg:degree_based_leader_election`,
`main.tex:386-409`) on any diameter-two network with injective node IDs: Algorithm 1 solves
implicit leader election in `2` rounds if and only if at least one node becomes a candidate. -/
theorem leaderElectionProtocol_solves_iff (hG : G.diam = 2) (hid : Function.Injective id) :
    SolvesLeaderElectionIn
      ((leaderElectionProtocol V).statusAt G (fun v => (id v, cand v))) 2 ↔
      ∃ v : V, cand v = true := by
  classical
  have hsend1 : ∀ w v : V,
      (leaderElectionProtocol V).send 1
        ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v =
      if G.Adj w v ∧ cand v = true then
        computeRefereeMinId (id w) (cand w)
          (fun u => if G.Adj w u ∧ cand u = true then some (id u) else none)
      else none := by
    intro w v
    obtain ⟨_, _, href, hrec⟩ := state_one_fields G id cand w
    change (if ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w).receivedFrom v
      then ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w).refereeMinId
      else none) = _
    rw [hrec v, href]
    by_cases h : G.Adj w v ∧ cand v = true <;> simp [h]
  have hstatus2 : ∀ v : V,
      (leaderElectionProtocol V).statusAt G (fun v => (id v, cand v)) 2 v =
        if cand v = true ∧ ∀ w : V, G.Adj v w →
            computeRefereeMinId (id w) (cand w)
              (fun u => if G.Adj w u ∧ cand u = true then some (id u) else none) = some (id v)
        then LeaderStatus.elected else LeaderStatus.nonElected := by
    intro v
    obtain ⟨hid1, hcand1, _, _⟩ := state_one_fields G id cand v
    have h2 : (leaderElectionProtocol V).statusAt G (fun v => (id v, cand v)) 2 v =
        if cand v &&
          decide (∀ w : V,
            (if G.Adj v w then
                (leaderElectionProtocol V).send 1
                  ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v
              else none) = none ∨
            (if G.Adj v w then
                (leaderElectionProtocol V).send 1
                  ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v
              else none) = some (id v))
        then LeaderStatus.elected else LeaderStatus.nonElected := by
      rw [PointToPointProtocol.statusAt_eq, PointToPointProtocol.state_succ]
      change (if ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 v).isCandidate &&
          decide (∀ w : V,
            (if G.Adj v w then
                (leaderElectionProtocol V).send 1
                  ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v
              else none) = none ∨
            (if G.Adj v w then
                (leaderElectionProtocol V).send 1
                  ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v
              else none) =
              some ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 v).nodeId)
        then LeaderStatus.elected else LeaderStatus.nonElected) = _
      rw [hcand1, hid1]
    rw [h2]
    cases hcv : cand v
    · simp
    · simp only [Bool.true_and, true_and]
      have hall_iff :
          (decide (∀ w : V,
            (if G.Adj v w then
                (leaderElectionProtocol V).send 1
                  ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v
              else none) = none ∨
            (if G.Adj v w then
                (leaderElectionProtocol V).send 1
                  ((leaderElectionProtocol V).state G (fun v => (id v, cand v)) 1 w) v
              else none) = some (id v)) = true) ↔
          ∀ w : V, G.Adj v w →
            computeRefereeMinId (id w) (cand w)
              (fun u => if G.Adj w u ∧ cand u = true then some (id u) else none) = some (id v) := by
        rw [decide_eq_true_iff]
        constructor
        · intro h w hvw
          have hw := h w
          rw [hsend1 w v] at hw
          have hwv : G.Adj w v := hvw.symm
          simp only [hvw, hwv, hcv, and_self, ↓reduceIte] at hw
          have hne : (let received : Finset ℕ :=
              Finset.univ.biUnion fun u =>
                (if G.Adj w u ∧ cand u = true then some (id u) else none).toFinset
            if cand w then insert (id w) received else received).Nonempty := by
            refine ⟨id v, ?_⟩
            have hv_rec : id v ∈ Finset.univ.biUnion fun u =>
                (if G.Adj w u ∧ cand u = true then some (id u) else none).toFinset := by
              rw [mem_received_iff]
              exact ⟨v, by simp [hwv, hcv]⟩
            cases cand w <;> simp [hv_rec]
          have hnotnone :
              computeRefereeMinId (id w) (cand w)
                (fun u => if G.Adj w u ∧ cand u = true then some (id u) else none) ≠ none := by
            unfold computeRefereeMinId
            simp [hne]
          exact hw.resolve_left hnotnone
        · intro h w
          by_cases hvw : G.Adj v w
          · right
            rw [hsend1 w v]
            have hwv : G.Adj w v := hvw.symm
            simp only [hvw, hwv, hcv, and_self, ↓reduceIte]
            exact h w hvw
          · left
            simp [hvw]
      by_cases hcond : ∀ w : V, G.Adj v w →
          computeRefereeMinId (id w) (cand w)
            (fun u => if G.Adj w u ∧ cand u = true then some (id u) else none) = some (id v)
      · rw [ite_eq_left hcond, ite_eq_left (hall_iff.mpr hcond)]
      · rw [ite_eq_right hcond, ite_eq_right (mt hall_iff.mp hcond)]
  constructor
  · rintro ⟨_, u, hu⟩
    have hue : (leaderElectionProtocol V).statusAt G (fun v => (id v, cand v)) 2 u = .elected :=
      (hu 2 le_rfl).1
    rw [hstatus2 u] at hue
    by_cases hc : cand u = true ∧ ∀ w : V, G.Adj u w →
        computeRefereeMinId (id w) (cand w)
          (fun z => if G.Adj w z ∧ cand z = true then some (id z) else none) = some (id u)
    · exact ⟨u, hc.1⟩
    · simp [hc] at hue
  · rintro ⟨v₀, hv₀⟩
    refine ⟨fun _ => rfl, ?_⟩
    set C : Finset V := Finset.univ.filter (fun v => cand v = true)
    have hCne : C.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
    obtain ⟨vstar, hvstar_mem, hvstar_min⟩ := C.exists_min_image id hCne
    have hvstar_cand : cand vstar = true := (Finset.mem_filter.mp hvstar_mem).2
    have hmin_le : ∀ u : V, cand u = true → id vstar ≤ id u := fun u hu =>
      hvstar_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    refine ⟨vstar, fun r hr => ?_⟩
    have hst_eq : ∀ v : V,
        (leaderElectionProtocol V).statusAt G (fun v => (id v, cand v)) r v =
          (leaderElectionProtocol V).statusAt G (fun v => (id v, cand v)) 2 v := fun v =>
      congrArg (leaderElectionProtocol V).status (state_ge_two_eq G id cand r hr v)
    constructor
    · rw [hst_eq vstar, hstatus2 vstar, ite_eq_left]
      refine ⟨hvstar_cand, fun w hvw => ?_⟩
      rw [computeRefereeMinId_eq_some_iff]
      refine ⟨Or.inr ⟨vstar, by simp [hvw.symm, hvstar_cand]⟩,
        fun hcw => hmin_le w hcw, fun u x hux => ?_⟩
      by_cases hu : G.Adj w u ∧ cand u = true
      · simp only [hu.1, hu.2, and_self, ↓reduceIte, Option.some.injEq] at hux
        rw [← hux]
        exact hmin_le u hu.2
      · simp [hu] at hux
    · intro v hne
      rw [hst_eq v, hstatus2 v, ite_eq_right]
      rintro ⟨hcv, hall⟩
      have hlt : id vstar < id v :=
        lt_of_le_of_ne (hmin_le v hcv) (fun heq => hne (hid heq).symm)
      rcases adj_or_exists_common_neighbor_of_diam_eq_two hG hne with hadj | ⟨w, hvw, hwvstar⟩
      · have href := (computeRefereeMinId_eq_some_iff (id vstar) (cand vstar) _ (id v)).mp
          (hall vstar hadj)
        have hle : id v ≤ id vstar := href.2.1 hvstar_cand
        omega
      · have href := (computeRefereeMinId_eq_some_iff (id w) (cand w) _ (id v)).mp (hall w hvw)
        have hle : id v ≤ id vstar :=
          href.2.2 vstar (id vstar) (by simp [hwvstar, hvstar_cand])
        omega

end AlgorithmAnalysis

/-! ### Candidate Sampling Distribution (`main.tex:391,430-440`) -/

section CandidateDistribution

open scoped unitInterval

/-- Candidate selection probability `p_v = (1 + log₂ d_v) / d_v` for `d ≥ 1` (`main.tex:391,430`),
and `0` for `d = 0`. -/
noncomputable def candidateProb (d : ℕ) : ℝ :=
  if d = 0 then 0 else (1 + Real.logb 2 (d : ℝ)) / (d : ℝ)

theorem candidateProb_of_pos {d : ℕ} (hd : 0 < d) :
    candidateProb d = (1 + Real.logb 2 (d : ℝ)) / (d : ℝ) := by
  simp [candidateProb, hd.ne']

private theorem nat_le_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) : d ≤ 2 ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : k + 1 + 1 ≤ 2 * (k + 1) := by omega
    calc
      k + 1 + 1 ≤ 2 * (k + 1) := hstep
      _ ≤ 2 * 2 ^ (k + 1 - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 1 - 1) := by
        rw [show k + 1 - 1 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega, pow_succ']

/-- `0 ≤ candidateProb d` for every natural number `d`. -/
theorem candidateProb_nonneg (d : ℕ) : 0 ≤ candidateProb d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [candidateProb]
  · rw [candidateProb_of_pos hd]
    have hlog : 0 ≤ Real.logb 2 (d : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
    positivity

/-- `candidateProb d ≤ 1` for every natural number `d` (using `d ≤ 2 ^ (d - 1)` for `d ≥ 1`). -/
theorem candidateProb_le_one (d : ℕ) : candidateProb d ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [candidateProb]
  · rw [candidateProb_of_pos hd, div_le_one (by positivity)]
    have hpow : (d : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast nat_le_two_pow_sub_one hd
    have hlog : Real.logb 2 (d : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact hpow
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    linarith

/-- Unit-interval version of `candidateProb d` for `Cslib.Probability.PMF.coin`. -/
noncomputable def candidateProbUnit (d : ℕ) : I :=
  ⟨candidateProb d, candidateProb_nonneg d, candidateProb_le_one d⟩

@[simp] theorem coe_candidateProbUnit (d : ℕ) :
    (candidateProbUnit d : ℝ) = candidateProb d := by
  rfl

/-- Independent Bernoulli product distribution for Algorithm 1's candidate choices (`main.tex:391,
430-438`), constructed with `Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.coin`. -/
noncomputable def candidatePMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : PMF (V → Bool) :=
  Cslib.Probability.PMF.pi fun v =>
    Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v))

/-- The product structure of `candidatePMF G`. -/
theorem candidatePMF_eq_pi {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    candidatePMF G =
      Cslib.Probability.PMF.pi fun v =>
        Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v)) := by
  rfl

/-- Under each node's marginal coin, node `v` becomes a candidate with exact probability
`candidateProb (G.degree v)`. -/
theorem coin_candidateProbUnit_toReal (d : ℕ) (b : Bool) :
    (Cslib.Probability.PMF.coin (candidateProbUnit d) b).toReal =
      if b then candidateProb d else 1 - candidateProb d := by
  rw [Cslib.Probability.PMF.coin_apply_toReal, coe_candidateProbUnit]

end CandidateDistribution

end Papers.arxiv_2604_18029
