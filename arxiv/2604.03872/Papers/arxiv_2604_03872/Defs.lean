module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gierasimczuk, Katrine B. P. Thoft,
   "Strategies in Sabotage Games: Temporal and Epistemic Perspectives", arXiv:2604.03872,
   https://arxiv.org/abs/2604.03872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Set
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-!
# Sabotage Games and Sabotage Modal Logic: Core Definitions

Core definitions for Section 2 of *Strategies in Sabotage Games:
Temporal and Epistemic Perspectives* (`arXiv:2604.03872`), built on Mathlib's `Digraph`.

## Main definitions

- `edgeSet`, `outEdges`, `HasOutgoing`, `delEdgeDigraph`: edge-set helpers on `Digraph V`.
- `GameState`: sabotage game-states `(E', v)` with `E' ⊆ E` (Definition 2.1, `def:states`).
- `TBPlay`: strictly turn-based sabotage `v₀`-plays (Definition 2.2, `def:play`).
- `IsRSGMatch`, `IsLSGMatch`, `IsLiteralLSGMatch`: reachability and liveness sabotage matches
  (Definition 2.3, `def:match`).
- `RunnerStrategy`, `HasWinningStrategyRSG`, `HasWinningStrategyLSG`: history-dependent runner
  strategies and winning-strategy predicates for turn-based RSG and LSG.
- `SMLFormula`, `SabotageModel`, `SMLFormula.Sat`, `gameStateModel`, `rho`, `gamma`: syntax,
  semantics, and winning-strategy formulas of Sabotage Modal Logic (Section 2).
-/

public section

namespace Papers.arxiv_2604_03872

/-! ### Directed graph edge helpers -/

/-- The directed edge set `E = {(u, v) | G.Adj u v}` of a Mathlib `Digraph V`. -/
def edgeSet {V : Type*} (G : Digraph V) : Set (V × V) :=
  { e | G.Adj e.1 e.2 }

/-- Membership in `edgeSet G` is adjacency in `G`. -/
@[simp]
theorem mem_edgeSet {V : Type*} (G : Digraph V) (e : V × V) :
    e ∈ edgeSet G ↔ G.Adj e.1 e.2 := by
  rw [edgeSet]
  rfl

/-- Outgoing edges from `v` within an edge set `E'`: `E'(v) = {e ∈ E' | π₁(e) = v}`. -/
def outEdges {V : Type*} (E' : Set (V × V)) (v : V) : Set (V × V) :=
  { e ∈ E' | e.1 = v }

/-- Membership in `outEdges E' v`. -/
theorem mem_outEdges {V : Type*} (E' : Set (V × V)) (v : V) (e : V × V) :
    e ∈ outEdges E' v ↔ e ∈ E' ∧ e.1 = v := by
  rw [outEdges]
  rfl

/-- Vertex `v` has at least one outgoing edge in `E'`. -/
def HasOutgoing {V : Type*} (E' : Set (V × V)) (v : V) : Prop :=
  ∃ u : V, (v, u) ∈ E'

/-- Semantic characterization of `HasOutgoing`. -/
theorem hasOutgoing_iff {V : Type*} (E' : Set (V × V)) (v : V) :
    HasOutgoing E' v ↔ ∃ u : V, (v, u) ∈ E' :=
  Iff.rfl

/-- Characterization of `HasOutgoing` in terms of nonemptiness of `outEdges`. -/
theorem hasOutgoing_iff_outEdges_nonempty {V : Type*} (E' : Set (V × V)) (v : V) :
    HasOutgoing E' v ↔ (outEdges E' v).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(v, u), hu, rfl⟩
  · rintro ⟨⟨x, y⟩, hmem, hfst⟩
    dsimp at hfst
    subst hfst
    exact ⟨y, hmem⟩

/-- Monotonicity of `HasOutgoing` with respect to edge inclusion. -/
theorem HasOutgoing.mono {V : Type*} {E₁ E₂ : Set (V × V)} {v : V}
    (hsub : E₁ ⊆ E₂) (h : HasOutgoing E₁ v) : HasOutgoing E₂ v := by
  rcases h with ⟨u, hu⟩
  exact ⟨u, hsub hu⟩

/-- The directed graph obtained from `G` by deleting a single directed edge `e`. -/
def delEdgeDigraph {V : Type*} (G : Digraph V) (e : V × V) : Digraph V where
  Adj x y := G.Adj x y ∧ (x, y) ≠ e

/-- The edge set of `delEdgeDigraph G e` is `edgeSet G \ {e}`. -/
@[simp]
theorem edgeSet_delEdgeDigraph {V : Type*} (G : Digraph V) (e : V × V) :
    edgeSet (delEdgeDigraph G e) = edgeSet G \ {e} := by
  ext ⟨x, y⟩
  simp [edgeSet, delEdgeDigraph]

/-- Deleting an edge produces a subgraph of `G`. -/
theorem delEdgeDigraph_le {V : Type*} (G : Digraph V) (e : V × V) :
    delEdgeDigraph G e ≤ G :=
  fun _ _ h => h.1

/-! ### Definition 2.1: Sabotage game-states (`def:states`) -/

/-- A sabotage game-state `(E', v) ∈ S(G)` consisting of remaining edges `E' ⊆ E` and runner
position `v ∈ V` (Definition 2.1, `def:states`). -/
@[ext]
structure GameState {V : Type*} (G : Digraph V) where
  /-- Set of remaining edges `E' ⊆ E`. -/
  edges : Set (V × V)
  /-- Remaining edges form a subset of `edgeSet G`. -/
  edges_subset : edges ⊆ edgeSet G
  /-- Current vertex `v ∈ V` occupied by the runner. -/
  pos : V

/-- The initial sabotage game-state `(E, v₀)`. -/
def initState {V : Type*} (G : Digraph V) (v₀ : V) : GameState G where
  edges := edgeSet G
  edges_subset := Set.Subset.rfl
  pos := v₀

/-- Remaining edges of `initState G v₀`. -/
@[simp]
theorem initState_edges {V : Type*} (G : Digraph V) (v₀ : V) :
    (initState G v₀).edges = edgeSet G := by
  rw [initState]

/-- Runner position in `initState G v₀`. -/
@[simp]
theorem initState_pos {V : Type*} (G : Digraph V) (v₀ : V) :
    (initState G v₀).pos = v₀ := by
  rw [initState]

/-- Update runner position to `v` while keeping remaining edges unchanged. -/
def GameState.moveTo {V : Type*} {G : Digraph V} (s : GameState G) (v : V) : GameState G where
  edges := s.edges
  edges_subset := s.edges_subset
  pos := v

/-- Edges are unchanged under `moveTo`. -/
@[simp]
theorem GameState.moveTo_edges {V : Type*} {G : Digraph V} (s : GameState G) (v : V) :
    (s.moveTo v).edges = s.edges := by
  cases s
  rw [GameState.moveTo]

/-- Position after `moveTo v` is `v`. -/
@[simp]
theorem GameState.moveTo_pos {V : Type*} {G : Digraph V} (s : GameState G) (v : V) :
    (s.moveTo v).pos = v := by
  cases s
  rw [GameState.moveTo]

/-- Update remaining edges by removing `e` while keeping runner position unchanged. -/
def GameState.deleteEdge {V : Type*} {G : Digraph V} (s : GameState G) (e : V × V) :
    GameState G where
  edges := s.edges \ {e}
  edges_subset := Set.sdiff_subset.trans s.edges_subset
  pos := s.pos

/-- Remaining edges after `deleteEdge e`. -/
@[simp]
theorem GameState.deleteEdge_edges {V : Type*} {G : Digraph V} (s : GameState G) (e : V × V) :
    (s.deleteEdge e).edges = s.edges \ {e} := by
  cases s
  rw [GameState.deleteEdge]

/-- Runner position is unchanged under `deleteEdge e`. -/
@[simp]
theorem GameState.deleteEdge_pos {V : Type*} {G : Digraph V} (s : GameState G) (e : V × V) :
    (s.deleteEdge e).pos = s.pos := by
  cases s
  rw [GameState.deleteEdge]

/-- Lift a game-state of a subgraph `H ≤ G` to a game-state of `G`. -/
def GameState.liftSub {V : Type*} {H G : Digraph V} (hle : H ≤ G) (s : GameState H) :
    GameState G where
  edges := s.edges
  edges_subset := s.edges_subset.trans (fun _ he => hle he)
  pos := s.pos

/-- Edges are preserved under `liftSub`. -/
@[simp]
theorem GameState.liftSub_edges {V : Type*} {H G : Digraph V} (hle : H ≤ G) (s : GameState H) :
    (s.liftSub hle).edges = s.edges := by
  cases s
  rw [GameState.liftSub]

/-- Runner position is preserved under `liftSub`. -/
@[simp]
theorem GameState.liftSub_pos {V : Type*} {H G : Digraph V} (hle : H ≤ G) (s : GameState H) :
    (s.liftSub hle).pos = s.pos := by
  cases s
  rw [GameState.liftSub]

/-- `GameState G` is finite whenever `V` is finite. -/
instance GameState.instFinite {V : Type*} [Finite V] {G : Digraph V} : Finite (GameState G) := by
  have : Finite (Set.powerset (Set.univ : Set (V × V))) := Set.finite_univ.powerset.to_subtype
  refine Finite.of_injective
    (fun s : GameState G => ((⟨s.edges, Set.subset_univ _⟩ : Set.powerset Set.univ), s.pos)) ?_
  intro s₁ s₂ h
  rcases Prod.mk.inj h with ⟨he, hp⟩
  exact GameState.ext (congrArg Subtype.val he) hp

/-! ### Definition 2.2: Strictly turn-based sabotage plays (`def:play`) -/

/-- A strictly turn-based sabotage `v₀`-play `s⁰, ..., sⁿ` (Definition 2.2, `def:play`):
`s⁰ = (E, v₀)`, odd steps `k` move the runner along an edge `(v^{k-1}, v^k) ∈ E^{k-1}`, and
even steps `k` delete an arbitrary edge `(x, y) ∈ E^{k-1}`. -/
@[ext]
structure TBPlay {V : Type*} (G : Digraph V) (v₀ : V) where
  /-- Nonempty list of game-states `[s⁰, ..., sⁿ]`. -/
  states : List (GameState G)
  /-- The play has at least its initial state `s⁰`. -/
  nonempty : states ≠ []
  /-- Initial state is `(E, v₀)`. -/
  start_eq : states.head nonempty = initState G v₀
  /-- Step validity for every `0 < k + 1 < states.length`: even `k` is runner's move (step `k + 1`
  odd) and odd `k` is demon's move (step `k + 1` even). -/
  step_valid : ∀ (k : ℕ) (hk : k + 1 < states.length),
    let prev := states[k]'(Nat.lt_of_succ_lt hk)
    let curr := states[k + 1]'hk
    if Even k then
      curr.edges = prev.edges ∧ (prev.pos, curr.pos) ∈ prev.edges
    else
      curr.pos = prev.pos ∧ ∃ e ∈ prev.edges, curr.edges = prev.edges \ {e}

/-- Transition length `n` of a turn-based play `s⁰, ..., sⁿ`. -/
def TBPlay.len {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) : ℕ :=
  p.states.length - 1

/-- Length identity relating `p.states.length` and `p.len`. -/
theorem TBPlay.length_states {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) :
    p.states.length = p.len + 1 := by
  have hpos : 0 < p.states.length := List.length_pos_of_ne_nil p.nonempty
  unfold TBPlay.len
  omega

/-- The `k`-th game-state `s^k` of a turn-based play (`k ≤ p.len`). -/
def TBPlay.get {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (k : ℕ) (hk : k ≤ p.len) : GameState G :=
  p.states[k]'(by rw [p.length_states]; omega)

/-- The initial state `s⁰` of a turn-based play is `(E, v₀)`. -/
@[simp]
theorem TBPlay.get_zero {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) :
    p.get 0 (Nat.zero_le _) = initState G v₀ := by
  unfold TBPlay.get
  have h := p.start_eq
  rw [List.head_eq_getElem] at h
  exact h

/-- The final game-state `sⁿ` of a turn-based play. -/
def TBPlay.last {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) : GameState G :=
  p.states.getLast p.nonempty

/-- `p.last` equals `p.get p.len le_rfl`. -/
theorem TBPlay.last_eq_get {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) :
    p.last = p.get p.len le_rfl := by
  dsimp [TBPlay.last, TBPlay.get]
  rw [List.getLast_eq_getElem (l := p.states)]
  congr 1

/-- If a play has length `0`, its last state is `initState G v₀`. -/
theorem TBPlay.last_eq_initState_of_len_zero {V : Type*} {G : Digraph V} {v₀ : V}
    (p : TBPlay G v₀) (h0 : p.len = 0) : p.last = initState G v₀ := by
  rw [p.last_eq_get]
  have heq : p.get p.len le_rfl = p.get 0 (Nat.zero_le _) := by
    unfold TBPlay.get
    congr 1
  rw [heq, p.get_zero]

/-- Step validity expressed directly in terms of `TBPlay.get`. -/
theorem TBPlay.step_valid_get {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (k : ℕ) (hk : k + 1 ≤ p.len) :
    if Even k then
      (p.get (k + 1) hk).edges = (p.get k (Nat.le_of_succ_le hk)).edges ∧
        ((p.get k (Nat.le_of_succ_le hk)).pos, (p.get (k + 1) hk).pos) ∈
          (p.get k (Nat.le_of_succ_le hk)).edges
    else
      (p.get (k + 1) hk).pos = (p.get k (Nat.le_of_succ_le hk)).pos ∧
        ∃ e ∈ (p.get k (Nat.le_of_succ_le hk)).edges,
          (p.get (k + 1) hk).edges = (p.get k (Nat.le_of_succ_le hk)).edges \ {e} := by
  unfold TBPlay.get
  exact p.step_valid k (by rw [p.length_states]; omega)

/-- Indexing at `k` equals `p.last` when `k = p.len`. -/
theorem TBPlay.get_eq_last {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    {k : ℕ} (hk : k ≤ p.len) (heq : k = p.len) : p.get k hk = p.last := by
  rw [p.last_eq_get]
  unfold TBPlay.get
  congr 1

/-- Two `TBPlay.get` lookups at equal indices agree. -/
theorem TBPlay.get_congr {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    {i j : ℕ} (hi : i ≤ p.len) (hj : j ≤ p.len) (hij : i = j) :
    p.get i hi = p.get j hj := by
  subst hij
  cases p
  rfl

/-- The singleton play `[initState G v₀]` of transition length `0`. -/
def TBPlay.singleton {V : Type*} (G : Digraph V) (v₀ : V) : TBPlay G v₀ where
  states := [initState G v₀]
  nonempty := List.cons_ne_nil _ _
  start_eq := rfl
  step_valid k hk := by simp at hk

/-- Transition length of `TBPlay.singleton` is `0`. -/
@[simp]
theorem TBPlay.singleton_len {V : Type*} (G : Digraph V) (v₀ : V) :
    (TBPlay.singleton G v₀).len = 0 := by
  rw [TBPlay.len, TBPlay.singleton]
  rfl

/-- Last state of `TBPlay.singleton` is `initState G v₀`. -/
@[simp]
theorem TBPlay.singleton_last {V : Type*} (G : Digraph V) (v₀ : V) :
    (TBPlay.singleton G v₀).last = initState G v₀ := by
  rw [TBPlay.last, TBPlay.singleton]
  rfl

/-- Initial prefix `s⁰, ..., s^m` of a turn-based play (`m ≤ p.len`). -/
def TBPlay.takePrefix {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (m : ℕ) (hm : m ≤ p.len) : TBPlay G v₀ where
  states := p.states.take (m + 1)
  nonempty := by
    intro hnil
    have hlen : (p.states.take (m + 1)).length = 0 := by simp [hnil]
    rw [List.length_take, p.length_states] at hlen
    omega
  start_eq := by
    rw [List.head_eq_getElem]
    simp only [List.getElem_take]
    have h := p.start_eq
    rw [List.head_eq_getElem] at h
    exact h
  step_valid k hk := by
    have hk' : k + 1 < m + 1 := by
      rw [List.length_take, p.length_states] at hk
      omega
    have hklen : k + 1 < p.states.length := by
      rw [p.length_states]
      omega
    have hv := p.step_valid k hklen
    simpa [List.getElem_take] using hv

/-- Transition length of `takePrefix m hm` is `m`. -/
@[simp]
theorem TBPlay.takePrefix_len {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (m : ℕ) (hm : m ≤ p.len) : (p.takePrefix m hm).len = m := by
  unfold TBPlay.len TBPlay.takePrefix
  rw [List.length_take, p.length_states]
  omega

/-- Indexing into `takePrefix` agrees with the original play. -/
theorem TBPlay.takePrefix_get {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (m : ℕ) (hm : m ≤ p.len) (k : ℕ) (hk : k ≤ m) :
    (p.takePrefix m hm).get k (by simp [hk]) = p.get k (hk.trans hm) := by
  cases p
  unfold TBPlay.get TBPlay.takePrefix
  simp

/-- Taking the length-`0` prefix of any play yields `TBPlay.singleton`. -/
@[simp]
theorem TBPlay.takePrefix_zero {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) :
    p.takePrefix 0 (Nat.zero_le _) = TBPlay.singleton G v₀ := by
  ext1
  simp only [TBPlay.takePrefix, TBPlay.singleton]
  have hpos : 0 < p.states.length := List.length_pos_of_ne_nil p.nonempty
  match hs : p.states with
  | [] => exact absurd hs p.nonempty
  | s :: rest =>
    have h0 : s = initState G v₀ := by
      have h := p.start_eq
      simp only [hs, List.head_cons] at h
      exact h
    simp [h0]

/-- Last state of `takePrefix m hm` is `p.get m hm`. -/
theorem TBPlay.takePrefix_last {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (m : ℕ) (hm : m ≤ p.len) :
    (p.takePrefix m hm).last = p.get m hm := by
  rw [TBPlay.last_eq_get]
  have h := p.takePrefix_get m hm m le_rfl
  convert h using 1
  unfold TBPlay.get
  congr 1
  exact p.takePrefix_len m hm

/-- Extend an even-length turn-based play by a legal runner move `(v, v') ∈ E'`. -/
def TBPlay.snocRunner {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (heven : Even p.len) (v' : V) (hmove : (p.last.pos, v') ∈ p.last.edges) :
    TBPlay G v₀ where
  states := p.states ++ [p.last.moveTo v']
  nonempty := by simp
  start_eq := by
    rw [List.head_eq_getElem]
    have hpos : 0 < p.states.length := List.length_pos_of_ne_nil p.nonempty
    rw [List.getElem_append_left hpos]
    have h := p.start_eq
    rw [List.head_eq_getElem] at h
    exact h
  step_valid k hk := by
    rw [List.length_append, List.length_singleton] at hk
    by_cases hlt : k + 1 < p.states.length
    · have hklt : k < p.states.length := Nat.lt_of_succ_lt hlt
      simpa [List.getElem_append_left hklt, List.getElem_append_left hlt] using p.step_valid k hlt
    · have hk_eq : k = p.len := by rw [p.length_states] at hlt hk; omega
      have hklt : k < p.states.length := by rw [p.length_states]; omega
      have hk_len : k + 1 = p.states.length := by rw [p.length_states]; omega
      have hlast : p.states[k]'hklt = p.last := by
        rw [p.last_eq_get]
        unfold TBPlay.get
        congr 1
      have hevenk : Even k := hk_eq ▸ heven
      dsimp only
      rw [List.getElem_append_left hklt, List.getElem_append_right (Nat.le_of_eq hk_len.symm)]
      rw [hlast]
      simp only [List.getElem_singleton, hevenk, ↓reduceIte,
        GameState.moveTo_edges, GameState.moveTo_pos, true_and]
      exact hmove

/-- Length of `snocRunner` increases by `1`. -/
@[simp]
theorem TBPlay.snocRunner_len {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (heven : Even p.len) (v' : V) (hmove : (p.last.pos, v') ∈ p.last.edges) :
    (p.snocRunner heven v' hmove).len = p.len + 1 := by
  unfold TBPlay.len TBPlay.snocRunner
  rw [List.length_append, List.length_singleton, p.length_states]
  omega

/-- Last state of `snocRunner` is `p.last.moveTo v'`. -/
@[simp]
theorem TBPlay.snocRunner_last {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (heven : Even p.len) (v' : V) (hmove : (p.last.pos, v') ∈ p.last.edges) :
    (p.snocRunner heven v' hmove).last = p.last.moveTo v' := by
  rw [TBPlay.last, TBPlay.snocRunner]
  exact List.getLast_append_singleton p.states

/-- Prefix entries of `snocRunner` agree with `p`. -/
theorem TBPlay.snocRunner_get_of_le {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (heven : Even p.len) (v' : V) (hmove : (p.last.pos, v') ∈ p.last.edges)
    {k : ℕ} (hk : k ≤ p.len) :
    (p.snocRunner heven v' hmove).get k (by rw [snocRunner_len]; omega) = p.get k hk := by
  unfold TBPlay.get TBPlay.snocRunner
  have h1 : k < p.states.length := by rw [p.length_states]; omega
  simp [List.getElem_append_left h1]

/-- Extend an odd-length turn-based play by a legal demon deletion `e ∈ E'`. -/
def TBPlay.snocDemon {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hodd : Odd p.len) (e : V × V) (he : e ∈ p.last.edges) :
    TBPlay G v₀ where
  states := p.states ++ [p.last.deleteEdge e]
  nonempty := by simp
  start_eq := by
    rw [List.head_eq_getElem]
    have hpos : 0 < p.states.length := List.length_pos_of_ne_nil p.nonempty
    rw [List.getElem_append_left hpos]
    have h := p.start_eq
    rw [List.head_eq_getElem] at h
    exact h
  step_valid k hk := by
    rw [List.length_append, List.length_singleton] at hk
    by_cases hlt : k + 1 < p.states.length
    · have hklt : k < p.states.length := Nat.lt_of_succ_lt hlt
      simpa [List.getElem_append_left hklt, List.getElem_append_left hlt] using p.step_valid k hlt
    · have hk_eq : k = p.len := by rw [p.length_states] at hlt hk; omega
      have hklt : k < p.states.length := by rw [p.length_states]; omega
      have hk_len : k + 1 = p.states.length := by rw [p.length_states]; omega
      have hlast : p.states[k]'hklt = p.last := by
        rw [p.last_eq_get]
        unfold TBPlay.get
        congr 1
      have hneven : ¬ Even k := by
        rw [hk_eq]
        exact Nat.not_even_iff_odd.mpr hodd
      dsimp only
      rw [List.getElem_append_left hklt, List.getElem_append_right (Nat.le_of_eq hk_len.symm)]
      rw [hlast]
      simp only [List.getElem_singleton, hneven, ↓reduceIte,
        GameState.deleteEdge_pos, GameState.deleteEdge_edges, true_and]
      exact ⟨e, he, rfl⟩

/-- Length of `snocDemon` increases by `1`. -/
@[simp]
theorem TBPlay.snocDemon_len {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hodd : Odd p.len) (e : V × V) (he : e ∈ p.last.edges) :
    (p.snocDemon hodd e he).len = p.len + 1 := by
  unfold TBPlay.len TBPlay.snocDemon
  rw [List.length_append, List.length_singleton, p.length_states]
  omega

/-- Last state of `snocDemon` is `p.last.deleteEdge e`. -/
@[simp]
theorem TBPlay.snocDemon_last {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hodd : Odd p.len) (e : V × V) (he : e ∈ p.last.edges) :
    (p.snocDemon hodd e he).last = p.last.deleteEdge e := by
  rw [TBPlay.last, TBPlay.snocDemon]
  exact List.getLast_append_singleton p.states

/-- Prefix entries of `snocDemon` agree with `p`. -/
theorem TBPlay.snocDemon_get_of_le {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hodd : Odd p.len) (e : V × V) (he : e ∈ p.last.edges)
    {k : ℕ} (hk : k ≤ p.len) :
    (p.snocDemon hodd e he).get k (by rw [snocDemon_len]; omega) = p.get k hk := by
  unfold TBPlay.get TBPlay.snocDemon
  have h1 : k < p.states.length := by rw [p.length_states]; omega
  simp [List.getElem_append_left h1]

/-- Prepend one full round (runner move `v₀ → v₁`, then demon deletion of `e`) to a play in the
reduced digraph `delEdgeDigraph G e`. -/
def TBPlay.prependRound {V : Type*} {G : Digraph V} {v₀ v₁ : V} {e : V × V}
    (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G)
    (q : TBPlay (delEdgeDigraph G e) v₁) : TBPlay G v₀ where
  states :=
    initState G v₀ :: (initState G v₀).moveTo v₁ ::
      q.states.map (GameState.liftSub (delEdgeDigraph_le G e))
  nonempty := List.cons_ne_nil _ _
  start_eq := rfl
  step_valid k hk := by
    match k with
    | 0 =>
      simp only [Even.zero, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
        GameState.moveTo_edges, GameState.moveTo_pos, initState_edges, initState_pos, true_and]
      exact hmove
    | 1 =>
      have hneven : ¬ Even (1 : ℕ) := by decide
      have hqpos : 0 < q.states.length := List.length_pos_of_ne_nil q.nonempty
      have hq0 : q.states[0]'hqpos = initState (delEdgeDigraph G e) v₁ := by
        have h := q.start_eq
        rw [List.head_eq_getElem] at h
        exact h
      simp only [hneven, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero,
        List.getElem_map, hq0, GameState.liftSub_pos, GameState.liftSub_edges,
        initState_pos, initState_edges, edgeSet_delEdgeDigraph, GameState.moveTo_pos,
        GameState.moveTo_edges, true_and]
      exact ⟨e, he, rfl⟩
    | k' + 2 =>
      have hpar : Even (k' + 2) ↔ Even k' := by
        simp [Nat.even_add]
      have hk' : k' + 1 < q.states.length := by
        simp only [List.length_cons, List.length_map] at hk
        omega
      have hv := q.step_valid k' hk'
      simp only [List.getElem_cons_succ, List.getElem_map, hpar]
      split_ifs at hv ⊢ with hev
      · simpa using hv
      · simpa using hv

/-- Length of `prependRound` equals `q.len + 2`. -/
@[simp]
theorem TBPlay.prependRound_len {V : Type*} {G : Digraph V} {v₀ v₁ : V} {e : V × V}
    (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G)
    (q : TBPlay (delEdgeDigraph G e) v₁) :
    (q.prependRound hmove he).len = q.len + 2 := by
  unfold TBPlay.len TBPlay.prependRound
  simp only [List.length_cons, List.length_map, q.length_states]
  omega

/-- Last state of `prependRound` is the lifted last state of `q`. -/
theorem TBPlay.prependRound_last {V : Type*} {G : Digraph V} {v₀ v₁ : V} {e : V × V}
    (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G)
    (q : TBPlay (delEdgeDigraph G e) v₁) :
    (q.prependRound hmove he).last = q.last.liftSub (delEdgeDigraph_le G e) := by
  unfold TBPlay.last TBPlay.prependRound
  have hmap_ne : q.states.map (GameState.liftSub (delEdgeDigraph_le G e)) ≠ [] := by
    simp [q.nonempty]
  rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hmap_ne, List.getLast_map]

/-- Index `1` of `prependRound` is `(initState G v₀).moveTo v₁`. -/
theorem TBPlay.prependRound_get_one {V : Type*} {G : Digraph V} {v₀ v₁ : V} {e : V × V}
    (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G)
    (q : TBPlay (delEdgeDigraph G e) v₁) :
    (q.prependRound hmove he).get 1 (by simp) = (initState G v₀).moveTo v₁ := by
  cases q
  unfold TBPlay.get TBPlay.prependRound
  rfl

/-- Index `k + 2` of `prependRound` is the lifted `k`-th state of `q`. -/
theorem TBPlay.prependRound_get_add_two {V : Type*} {G : Digraph V} {v₀ v₁ : V} {e : V × V}
    (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G)
    (q : TBPlay (delEdgeDigraph G e) v₁) (k : ℕ) (hk : k ≤ q.len) :
    (q.prependRound hmove he).get (k + 2) (by simp [hk]) =
      (q.get k hk).liftSub (delEdgeDigraph_le G e) := by
  cases q
  unfold TBPlay.get TBPlay.prependRound
  simp

/-- Taking a prefix of length `k + 2` of `prependRound` commutes with `prependRound`. -/
theorem TBPlay.takePrefix_prependRound_add_two {V : Type*} {G : Digraph V} {v₀ v₁ : V}
    {e : V × V} (hmove : (v₀, v₁) ∈ edgeSet G) (he : e ∈ edgeSet G)
    (q : TBPlay (delEdgeDigraph G e) v₁) (k : ℕ) (hk : k ≤ q.len) :
    (q.prependRound hmove he).takePrefix (k + 2) (by simp [hk]) =
      (q.takePrefix k hk).prependRound hmove he := by
  cases q
  ext1
  simp only [TBPlay.takePrefix, TBPlay.prependRound, List.take_succ_cons, List.map_take]

/-- Edge sets are antitone along every turn-based play. -/
theorem TBPlay.edges_antitone {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ p.len) :
    (p.get k hk).edges ⊆ (p.get j (hjk.trans hk)).edges := by
  induction k, hjk using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m hjm ih =>
    have hm : m ≤ p.len := Nat.le_of_succ_le hk
    have hstep := p.step_valid m (by rw [p.length_states]; omega)
    have hsub : (p.get (m + 1) hk).edges ⊆ (p.get m hm).edges := by
      unfold TBPlay.get
      split_ifs at hstep with hev
      · rw [hstep.1]
      · rcases hstep.2 with ⟨_, _, heq⟩
        rw [heq]
        exact Set.sdiff_subset
    exact hsub.trans (ih hm)

/-- Drop the first two states of a play of length `≥ 2` to obtain a play in the reduced graph after
the demon's first deletion, starting at vertex `v₁`. -/
def TBPlay.dropRound {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hlen : 2 ≤ p.len) {v₁ : V} (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e}) :
    TBPlay (delEdgeDigraph G e) v₁ where
  states :=
    (p.states.drop 2).attach.map (fun x : { s // s ∈ p.states.drop 2 } =>
      ({ edges := x.1.edges
         edges_subset := by
           rw [edgeSet_delEdgeDigraph, ← hdel]
           obtain ⟨k, hk, hget⟩ := List.getElem_of_mem x.2
           rw [List.getElem_drop] at hget
           rw [List.length_drop] at hk
           have hidx : 2 + k ≤ p.len := by rw [p.length_states] at hk; omega
           have hsub := p.edges_antitone (j := 2) (k := 2 + k) (by omega) hidx
           simpa [TBPlay.get, hget] using hsub
         pos := x.1.pos } : GameState (delEdgeDigraph G e)))
  nonempty := by
    have hlen' : 2 < p.states.length := by rw [p.length_states]; omega
    have hne : p.states.drop 2 ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    simp [hne]
  start_eq := by
    rw [List.head_eq_getElem]
    have h1 : (p.get 2 hlen).pos = v₁ := by
      have hstep := p.step_valid 1 (by rw [p.length_states]; omega)
      have hneven : ¬ Even (1 : ℕ) := by decide
      simp only [hneven, ↓reduceIte] at hstep
      exact hstep.1.trans hpos
    apply GameState.ext
    · simp only [List.getElem_map, List.getElem_attach, List.getElem_drop, Nat.add_zero,
        initState_edges, edgeSet_delEdgeDigraph]
      exact hdel
    · simp only [List.getElem_map, List.getElem_attach, List.getElem_drop, Nat.add_zero,
        initState_pos]
      exact h1
  step_valid k hk := by
    simp only [List.length_map, List.length_attach, List.length_drop] at hk
    have hk2 : (k + 2) + 1 < p.states.length := by omega
    have hstep := p.step_valid (k + 2) hk2
    have hpar : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    simp only [hpar] at hstep
    simp only [List.getElem_map, List.getElem_attach, List.getElem_drop]
    have hadd1 : 2 + k = k + 2 := by omega
    have hadd2 : 2 + (k + 1) = k + 2 + 1 := by omega
    split_ifs at hstep ⊢ with hev
    · simpa [hadd1, hadd2] using hstep
    · simpa [hadd1, hadd2] using hstep

/-- Length of `dropRound` equals `p.len - 2`. -/
@[simp]
theorem TBPlay.dropRound_len {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hlen : 2 ≤ p.len) {v₁ : V} (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e}) :
    (p.dropRound hlen hpos e hdel).len = p.len - 2 := by
  unfold TBPlay.len TBPlay.dropRound
  simp only [List.length_map, List.length_attach, List.length_drop, p.length_states]
  omega

/-- Indexing into `dropRound` agrees with `p.get (k + 2)` on position. -/
theorem TBPlay.dropRound_get_pos {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hlen : 2 ≤ p.len) {v₁ : V} (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e})
    (k : ℕ) (hk : k ≤ (p.dropRound hlen hpos e hdel).len) :
    ((p.dropRound hlen hpos e hdel).get k hk).pos =
      (p.get (k + 2) (by rw [dropRound_len] at hk; omega)).pos := by
  have _ := p.states
  unfold TBPlay.get TBPlay.dropRound
  simp only [List.getElem_map, List.getElem_attach, List.getElem_drop]
  congr 2
  omega

/-- Indexing into `dropRound` agrees with `p.get (k + 2)` on edges. -/
theorem TBPlay.dropRound_get_edges {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hlen : 2 ≤ p.len) {v₁ : V} (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e})
    (k : ℕ) (hk : k ≤ (p.dropRound hlen hpos e hdel).len) :
    ((p.dropRound hlen hpos e hdel).get k hk).edges =
      (p.get (k + 2) (by rw [dropRound_len] at hk; omega)).edges := by
  have _ := p.states
  unfold TBPlay.get TBPlay.dropRound
  simp only [List.getElem_map, List.getElem_attach, List.getElem_drop]
  congr 2
  omega

/-- Last position of `dropRound` equals `p.last.pos`. -/
theorem TBPlay.dropRound_last_pos {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hlen : 2 ≤ p.len) {v₁ : V} (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e}) :
    (p.dropRound hlen hpos e hdel).last.pos = p.last.pos := by
  rw [TBPlay.last_eq_get, TBPlay.dropRound_get_pos, p.last_eq_get]
  congr 1
  exact p.get_congr _ _ (by rw [dropRound_len]; omega)

/-- Last edge set of `dropRound` equals `p.last.edges`. -/
theorem TBPlay.dropRound_last_edges {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hlen : 2 ≤ p.len) {v₁ : V} (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e}) :
    (p.dropRound hlen hpos e hdel).last.edges = p.last.edges := by
  rw [TBPlay.last_eq_get, TBPlay.dropRound_get_edges, p.last_eq_get]
  congr 1
  exact p.get_congr _ _ (by rw [dropRound_len]; omega)

/-- Taking a prefix of `dropRound` equals applying `dropRound` to the corresponding prefix
of `p`. -/
theorem TBPlay.dropRound_takePrefix {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀)
    (hlen : 2 ≤ p.len) {v₁ : V} (hpos : (p.get 1 (by omega)).pos = v₁)
    (e : V × V) (hdel : (p.get 2 hlen).edges = edgeSet G \ {e})
    (k : ℕ) (hk : k ≤ (p.dropRound hlen hpos e hdel).len) :
    (p.dropRound hlen hpos e hdel).takePrefix k hk =
      (p.takePrefix (k + 2) (by rw [dropRound_len] at hk; omega)).dropRound
        (by simp)
        (by
          have h1 := p.takePrefix_get (k + 2) (by rw [dropRound_len] at hk; omega) 1 (by omega)
          simpa [h1] using hpos)
        e
        (by
          have h2 := p.takePrefix_get (k + 2) (by rw [dropRound_len] at hk; omega) 2 (by omega)
          simpa [h2] using hdel) := by
  ext1
  have hlen_p : k + 2 ≤ p.len := by rw [dropRound_len] at hk; omega
  apply List.ext_getElem
  · simp only [TBPlay.takePrefix, TBPlay.dropRound, List.length_take, List.length_map,
      List.length_attach, List.length_drop, p.length_states]
    omega
  · intro i hi₁ hi₂
    simp only [TBPlay.takePrefix, TBPlay.dropRound, List.getElem_take, List.getElem_map,
      List.getElem_attach, List.getElem_drop]

/-! ### Definition 2.3: Reachability and Liveness Sabotage Matches (`def:match`) -/

/-- Number of moves made by the runner in a strictly turn-based play `s⁰, ..., sⁿ` of transition
length `n` (runner moves at odd transitions `1, 3, ..., 2k - 1`). -/
def runnerMoves (n : ℕ) : ℕ :=
  (n + 1) / 2

/-- Runner moves at length `0` is `0`. -/
@[simp]
theorem runnerMoves_zero : runnerMoves 0 = 0 := by
  rw [runnerMoves]

/-- Runner moves at length `1` is `1`. -/
@[simp]
theorem runnerMoves_one : runnerMoves 1 = 1 := by
  rw [runnerMoves]

/-- Adding one full round (2 transitions) adds `1` runner move. -/
@[simp]
theorem runnerMoves_add_two (n : ℕ) : runnerMoves (n + 2) = runnerMoves n + 1 := by
  unfold runnerMoves
  omega

/-- Any positive transition length has at least one runner move. -/
theorem one_le_runnerMoves_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ runnerMoves n := by
  unfold runnerMoves
  omega

/-- Definition 2.3(1) (`def:match`): a turn-based play `s⁰, ..., sⁿ` is an RSG match for
`(G, v₀, v_g)` if `v^k ≠ v_g` for all `k < n`, and either `v^n = v_g` (runner wins) or
`v^n ≠ v_g` and `v^n` has no outgoing edges in `E^n` (demon wins). -/
def IsRSGMatch {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (v_g : V) : Prop :=
  (∀ (k : ℕ) (hk : k < p.len), (p.get k (Nat.le_of_lt hk)).pos ≠ v_g) ∧
    (p.last.pos = v_g ∨ (p.last.pos ≠ v_g ∧ ¬ HasOutgoing p.last.edges p.last.pos))

/-- Semantic characterization of `IsRSGMatch`. -/
theorem isRSGMatch_iff {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (v_g : V) :
    IsRSGMatch p v_g ↔
      (∀ (k : ℕ) (hk : k < p.len), (p.get k (Nat.le_of_lt hk)).pos ≠ v_g) ∧
        (p.last.pos = v_g ∨ (p.last.pos ≠ v_g ∧ ¬ HasOutgoing p.last.edges p.last.pos)) := by
  cases p
  exact Iff.rfl

/-- Runner winning condition on an RSG match (`v^n = v_g`). -/
def RunnerWinsRSGMatch {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (v_g : V) : Prop :=
  p.last.pos = v_g

/-- Semantic characterization of `RunnerWinsRSGMatch`. -/
theorem runnerWinsRSGMatch_iff {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (v_g : V) :
    RunnerWinsRSGMatch p v_g ↔ p.last.pos = v_g := by
  cases p
  exact Iff.rfl

/-- Turn-based LSG match with liveness parameter `b` counting runner moves (Section 2 prose L123
and Proposition 2.5 proof L428-440): the final state is the first state where runner has completed
at least `b` moves (runner wins) or is blocked with fewer than `b` moves (demon wins). -/
def IsLSGMatch {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (b : ℕ) : Prop :=
  (∀ (k : ℕ), k < p.len → runnerMoves k < b) ∧
    (b ≤ runnerMoves p.len ∨ (runnerMoves p.len < b ∧ ¬ HasOutgoing p.last.edges p.last.pos))

/-- Semantic characterization of `IsLSGMatch`. -/
theorem isLSGMatch_iff {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (b : ℕ) :
    IsLSGMatch p b ↔
      (∀ (k : ℕ), k < p.len → runnerMoves k < b) ∧
        (b ≤ runnerMoves p.len ∨
          (runnerMoves p.len < b ∧ ¬ HasOutgoing p.last.edges p.last.pos)) := by
  cases p
  exact Iff.rfl

/-- Runner winning condition on an LSG match (runner completes at least `b` moves). -/
def RunnerWinsLSGMatch {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (b : ℕ) : Prop :=
  b ≤ runnerMoves p.len

/-- Semantic characterization of `RunnerWinsLSGMatch`. -/
theorem runnerWinsLSGMatch_iff {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (b : ℕ) :
    RunnerWinsLSGMatch p b ↔ b ≤ runnerMoves p.len := by
  cases p
  exact Iff.rfl

/-- Literal transition-count reading of Definition 2.3(2) (`n ≥ b` counting both players' moves),
retained to exhibit the discrepancy with Proposition 2.5 (`prop:livenessWin`) at `b = 2`. -/
def IsLiteralLSGMatch {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (b : ℕ) : Prop :=
  (∀ (k : ℕ), k < p.len → k < b) ∧
    (b ≤ p.len ∨ (p.len < b ∧ ¬ HasOutgoing p.last.edges p.last.pos))

/-- Semantic characterization of `IsLiteralLSGMatch`. -/
theorem isLiteralLSGMatch_iff {V : Type*} {G : Digraph V} {v₀ : V} (p : TBPlay G v₀) (b : ℕ) :
    IsLiteralLSGMatch p b ↔
      (∀ (k : ℕ), k < p.len → k < b) ∧
        (b ≤ p.len ∨ (p.len < b ∧ ¬ HasOutgoing p.last.edges p.last.pos)) := by
  cases p
  exact Iff.rfl

/-! ### Runner strategies and winning strategies -/

/-- A history-dependent runner strategy in a turn-based sabotage game on `(G, v₀)`. -/
structure RunnerStrategy {V : Type*} (G : Digraph V) (v₀ : V) where
  /-- Runner's chosen next vertex after a finite play. -/
  move : TBPlay G v₀ → V
  /-- Whenever it is runner's turn (`Even p.len`) and an outgoing edge exists, `move p` is legal. -/
  legal : ∀ p : TBPlay G v₀, Even p.len → HasOutgoing p.last.edges p.last.pos →
    (p.last.pos, move p) ∈ p.last.edges

/-- A play `p` is consistent with runner strategy `σ` if every runner step (`Even k`) moves to
the vertex prescribed by `σ` on the prefix `s⁰, ..., s^k`. -/
def TBPlay.ConsistentWith {V : Type*} {G : Digraph V} {v₀ : V}
    (p : TBPlay G v₀) (σ : RunnerStrategy G v₀) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 ≤ p.len), Even k →
    (p.get (k + 1) hk).pos = σ.move (p.takePrefix k (Nat.le_of_succ_le hk))

/-- Semantic characterization of `TBPlay.ConsistentWith`. -/
theorem TBPlay.consistentWith_iff {V : Type*} {G : Digraph V} {v₀ : V}
    (p : TBPlay G v₀) (σ : RunnerStrategy G v₀) :
    p.ConsistentWith σ ↔
      ∀ (k : ℕ) (hk : k + 1 ≤ p.len), Even k →
        (p.get (k + 1) hk).pos = σ.move (p.takePrefix k (Nat.le_of_succ_le hk)) := by
  cases p
  exact Iff.rfl

/-- Every singleton play is vacuously consistent with any runner strategy. -/
theorem TBPlay.singleton_consistentWith {V : Type*} {G : Digraph V} {v₀ : V}
    (σ : RunnerStrategy G v₀) : (TBPlay.singleton G v₀).ConsistentWith σ := by
  intro k hk
  simp at hk

/-- A prefix of a play consistent with `σ` is consistent with `σ`. -/
theorem TBPlay.takePrefix_consistentWith {V : Type*} {G : Digraph V} {v₀ : V}
    {p : TBPlay G v₀} {σ : RunnerStrategy G v₀} (hc : p.ConsistentWith σ)
    (m : ℕ) (hm : m ≤ p.len) : (p.takePrefix m hm).ConsistentWith σ := by
  intro k hk hev
  have hkm : k + 1 ≤ m := by simpa using hk
  have hget : (p.takePrefix m hm).get (k + 1) hk = p.get (k + 1) (hkm.trans hm) := by
    have h := p.takePrefix_get m hm (k + 1) hkm
    convert h using 1
  rw [hget, hc k (hkm.trans hm) hev]
  congr 1
  ext1
  simp only [TBPlay.takePrefix]
  rw [List.take_take, Nat.min_eq_left (by omega)]

/-- Extending a consistent even-length play by `σ.move p` preserves consistency. -/
theorem TBPlay.snocRunner_consistentWith {V : Type*} {G : Digraph V} {v₀ : V}
    {p : TBPlay G v₀} {σ : RunnerStrategy G v₀} (hc : p.ConsistentWith σ)
    (heven : Even p.len) (hmove : (p.last.pos, σ.move p) ∈ p.last.edges) :
    (p.snocRunner heven (σ.move p) hmove).ConsistentWith σ := by
  intro k hk hev
  rw [TBPlay.snocRunner_len] at hk
  by_cases hlt : k + 1 ≤ p.len
  · have hget :
        (p.snocRunner heven (σ.move p) hmove).get (k + 1) (by rw [snocRunner_len]; omega) =
          p.get (k + 1) hlt := by
      unfold TBPlay.get TBPlay.snocRunner
      have h1 : k + 1 < p.states.length := by rw [p.length_states]; omega
      simp [List.getElem_append_left h1]
    have hpre :
        (p.snocRunner heven (σ.move p) hmove).takePrefix k (by rw [snocRunner_len]; omega) =
          p.takePrefix k (Nat.le_of_succ_le hlt) := by
      ext1
      simp only [TBPlay.takePrefix, TBPlay.snocRunner]
      rw [List.take_append_of_le_length (by rw [p.length_states]; omega)]
    rw [hget, hpre]
    exact hc k hlt hev
  · have hkeq : k = p.len := by omega
    have hget :
        (p.snocRunner heven (σ.move p) hmove).get (k + 1) (by rw [snocRunner_len]; omega) =
          p.last.moveTo (σ.move p) := by
      have hlast := (p.snocRunner heven (σ.move p) hmove).last_eq_get
      rw [TBPlay.snocRunner_last] at hlast
      rw [hlast]
      unfold TBPlay.get
      congr 1
      rw [TBPlay.snocRunner_len, hkeq]
    have hpre :
        (p.snocRunner heven (σ.move p) hmove).takePrefix k (by rw [snocRunner_len]; omega) = p := by
      ext1
      simp only [TBPlay.takePrefix, TBPlay.snocRunner]
      rw [hkeq, ← p.length_states, List.take_left]
    rw [hget, hpre, GameState.moveTo_pos]

/-- Extending a consistent odd-length play by any demon edge deletion preserves consistency. -/
theorem TBPlay.snocDemon_consistentWith {V : Type*} {G : Digraph V} {v₀ : V}
    {p : TBPlay G v₀} {σ : RunnerStrategy G v₀} (hc : p.ConsistentWith σ)
    (hodd : Odd p.len) (e : V × V) (he : e ∈ p.last.edges) :
    (p.snocDemon hodd e he).ConsistentWith σ := by
  intro k hk hev
  rw [TBPlay.snocDemon_len] at hk
  have hne : k ≠ p.len := by
    intro heq
    rw [heq] at hev
    exact Nat.not_even_iff_odd.mpr hodd hev
  have hlt : k + 1 ≤ p.len := by omega
  have hget :
      (p.snocDemon hodd e he).get (k + 1) (by rw [snocDemon_len]; omega) = p.get (k + 1) hlt := by
    unfold TBPlay.get TBPlay.snocDemon
    have h1 : k + 1 < p.states.length := by rw [p.length_states]; omega
    simp [List.getElem_append_left h1]
  have hpre :
      (p.snocDemon hodd e he).takePrefix k (by rw [snocDemon_len]; omega) =
        p.takePrefix k (Nat.le_of_succ_le hlt) := by
    ext1
    simp only [TBPlay.takePrefix, TBPlay.snocDemon]
    rw [List.take_append_of_le_length (by rw [p.length_states]; omega)]
  rw [hget, hpre]
  exact hc k hlt hev

/-- Runner has a winning strategy in the turn-based RSG `(G, v₀, v_g)`. -/
def HasWinningStrategyRSG {V : Type*} (G : Digraph V) (v₀ v_g : V) : Prop :=
  ∃ σ : RunnerStrategy G v₀,
    ∀ p : TBPlay G v₀, p.ConsistentWith σ → IsRSGMatch p v_g → RunnerWinsRSGMatch p v_g

/-- Semantic characterization of `HasWinningStrategyRSG`. -/
theorem hasWinningStrategyRSG_iff {V : Type*} (G : Digraph V) (v₀ v_g : V) :
    HasWinningStrategyRSG G v₀ v_g ↔
      ∃ σ : RunnerStrategy G v₀,
        ∀ p : TBPlay G v₀, p.ConsistentWith σ → IsRSGMatch p v_g → RunnerWinsRSGMatch p v_g :=
  Iff.rfl

/-- Runner has a winning strategy in the turn-based LSG `(G, v₀, b)` (runner-move count `b`). -/
def HasWinningStrategyLSG {V : Type*} (G : Digraph V) (v₀ : V) (b : ℕ) : Prop :=
  ∃ σ : RunnerStrategy G v₀,
    ∀ p : TBPlay G v₀, p.ConsistentWith σ → IsLSGMatch p b → RunnerWinsLSGMatch p b

/-- Semantic characterization of `HasWinningStrategyLSG`. -/
theorem hasWinningStrategyLSG_iff {V : Type*} (G : Digraph V) (v₀ : V) (b : ℕ) :
    HasWinningStrategyLSG G v₀ b ↔
      ∃ σ : RunnerStrategy G v₀,
        ∀ p : TBPlay G v₀, p.ConsistentWith σ → IsLSGMatch p b → RunnerWinsLSGMatch p b :=
  Iff.rfl

/-- Runner has a winning strategy under the literal transition-count reading `n ≥ b` of
Definition 2.3(2). -/
def HasWinningStrategyLiteralLSG {V : Type*} (G : Digraph V) (v₀ : V) (b : ℕ) : Prop :=
  ∃ σ : RunnerStrategy G v₀,
    ∀ p : TBPlay G v₀, p.ConsistentWith σ → IsLiteralLSGMatch p b → b ≤ p.len

/-- Semantic characterization of `HasWinningStrategyLiteralLSG`. -/
theorem hasWinningStrategyLiteralLSG_iff {V : Type*} (G : Digraph V) (v₀ : V) (b : ℕ) :
    HasWinningStrategyLiteralLSG G v₀ b ↔
      ∃ σ : RunnerStrategy G v₀,
        ∀ p : TBPlay G v₀, p.ConsistentWith σ → IsLiteralLSGMatch p b → b ≤ p.len :=
  Iff.rfl

/-- A legal runner strategy always exists for any directed graph `G` and start vertex `v₀`. -/
theorem nonempty_runnerStrategy {V : Type*} (G : Digraph V) (v₀ : V) :
    Nonempty (RunnerStrategy G v₀) := by
  classical
  refine ⟨⟨fun p => if h : HasOutgoing p.last.edges p.last.pos then h.choose else p.last.pos, ?_⟩⟩
  intro p _ h
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-! ### Sabotage Modal Logic (SML): Syntax and Semantics (Section 2) -/

/-- Atomic propositions `Φ = {r, g}` used to represent sabotage games in SML. -/
inductive SMLGameAtom : Type
  /-- Proposition `r` marking the runner's current vertex. -/
  | runner
  /-- Proposition `g` marking the goal vertex `v_g`. -/
  | goal
  deriving DecidableEq

/-- Formulas of Sabotage Modal Logic (SML) over atomic proposition type `Φ` (Section 2). -/
inductive SMLFormula (Φ : Type*) : Type _
  /-- Truth constant `⊤`. -/
  | top : SMLFormula Φ
  /-- Atomic proposition `p ∈ Φ`. -/
  | atom (p : Φ) : SMLFormula Φ
  /-- Negation `¬φ`. -/
  | neg (φ : SMLFormula Φ) : SMLFormula Φ
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : SMLFormula Φ) : SMLFormula Φ
  /-- Standard transition diamond `◇φ`. -/
  | diamond (φ : SMLFormula Φ) : SMLFormula Φ
  /-- Sabotage modality `◆φ` (after deleting some edge, `φ` holds). -/
  | sabotage (φ : SMLFormula Φ) : SMLFormula Φ

/-- Falsity `⊥ := ¬⊤`. -/
def SMLFormula.bot {Φ : Type*} : SMLFormula Φ :=
  .neg .top

/-- Disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
def SMLFormula.or {Φ : Type*} (φ ψ : SMLFormula Φ) : SMLFormula Φ :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Standard box modality `□φ := ¬◇¬φ`. -/
def SMLFormula.box {Φ : Type*} (φ : SMLFormula Φ) : SMLFormula Φ :=
  .neg (.diamond (.neg φ))

/-- Dual sabotage box modality `■φ := ¬◆¬φ`. -/
def SMLFormula.sabotageBox {Φ : Type*} (φ : SMLFormula Φ) : SMLFormula Φ :=
  .neg (.sabotage (.neg φ))

/-- A sabotage model `M = (W, R, Val)` where `R ⊆ W × W` and `Val : Φ → P(W)` (Section 2). -/
@[ext]
structure SabotageModel (W : Type*) (Φ : Type*) where
  /-- Binary accessibility relation `R ⊆ W × W`. -/
  rel : Set (W × W)
  /-- Valuation `Val : Φ → Set W`. -/
  val : Φ → Set W

/-- The updated sabotage model `M⁻_{(x, y)} = (W, R \ {(x, y)}, Val)`. -/
def SabotageModel.deleteEdge {W Φ : Type*} (M : SabotageModel W Φ) (e : W × W) :
    SabotageModel W Φ where
  rel := M.rel \ {e}
  val := M.val

/-- Relation of `M.deleteEdge e`. -/
@[simp]
theorem SabotageModel.deleteEdge_rel {W Φ : Type*} (M : SabotageModel W Φ) (e : W × W) :
    (M.deleteEdge e).rel = M.rel \ {e} := by
  cases M
  rw [SabotageModel.deleteEdge]

/-- Valuation is unchanged under `M.deleteEdge e`. -/
@[simp]
theorem SabotageModel.deleteEdge_val {W Φ : Type*} (M : SabotageModel W Φ) (e : W × W) :
    (M.deleteEdge e).val = M.val := by
  cases M
  rw [SabotageModel.deleteEdge]

/-- SML satisfaction relation `M, v ⊨ φ` (Section 2). -/
def SMLFormula.Sat {W Φ : Type*} : SabotageModel W Φ → W → SMLFormula Φ → Prop
  | _, _, .top => True
  | M, v, .atom p => v ∈ M.val p
  | M, v, .neg φ => ¬ φ.Sat M v
  | M, v, .and φ ψ => φ.Sat M v ∧ ψ.Sat M v
  | M, v, .diamond φ => ∃ u, (v, u) ∈ M.rel ∧ φ.Sat M u
  | M, v, .sabotage φ => ∃ e ∈ M.rel, φ.Sat (M.deleteEdge e) v

/-- `⊤` holds at every world. -/
@[simp]
theorem SMLFormula.sat_top {W Φ : Type*} (M : SabotageModel W Φ) (v : W) :
    (SMLFormula.top : SMLFormula Φ).Sat M v := by
  cases M
  rw [SMLFormula.Sat]
  trivial

/-- `⊥` is always false. -/
@[simp]
theorem SMLFormula.sat_bot {W Φ : Type*} (M : SabotageModel W Φ) (v : W) :
    ¬ (SMLFormula.bot : SMLFormula Φ).Sat M v := by
  cases M
  rw [SMLFormula.bot, SMLFormula.Sat, SMLFormula.Sat]
  exact not_not.mpr trivial

/-- Satisfaction of atomic propositions. -/
@[simp]
theorem SMLFormula.sat_atom {W Φ : Type*} (M : SabotageModel W Φ) (v : W) (p : Φ) :
    (SMLFormula.atom p).Sat M v ↔ v ∈ M.val p := by
  cases M
  rw [SMLFormula.Sat]

/-- Satisfaction of negation. -/
@[simp]
theorem SMLFormula.sat_neg {W Φ : Type*} (M : SabotageModel W Φ) (v : W) (φ : SMLFormula Φ) :
    (SMLFormula.neg φ).Sat M v ↔ ¬ φ.Sat M v := by
  cases M
  rw [SMLFormula.Sat]

/-- Satisfaction of conjunction. -/
theorem SMLFormula.sat_and_iff {W Φ : Type*} (M : SabotageModel W Φ) (v : W)
    (φ ψ : SMLFormula Φ) :
    (SMLFormula.and φ ψ).Sat M v ↔ φ.Sat M v ∧ ψ.Sat M v := by
  cases M
  rw [SMLFormula.Sat]

/-- Satisfaction of disjunction `φ ∨ ψ`. -/
theorem SMLFormula.sat_or_iff {W Φ : Type*} (M : SabotageModel W Φ) (v : W)
    (φ ψ : SMLFormula Φ) :
    (SMLFormula.or φ ψ).Sat M v ↔ φ.Sat M v ∨ ψ.Sat M v := by
  cases M
  rw [SMLFormula.or, SMLFormula.sat_neg, SMLFormula.sat_and_iff,
    SMLFormula.sat_neg, SMLFormula.sat_neg]
  tauto

/-- Satisfaction of diamond `◇φ`. -/
theorem SMLFormula.sat_diamond_iff {W Φ : Type*} (M : SabotageModel W Φ) (v : W)
    (φ : SMLFormula Φ) :
    (SMLFormula.diamond φ).Sat M v ↔ ∃ u, (v, u) ∈ M.rel ∧ φ.Sat M u := by
  cases M
  rw [SMLFormula.Sat]

/-- Satisfaction of box `□φ`. -/
theorem SMLFormula.sat_box_iff {W Φ : Type*} (M : SabotageModel W Φ) (v : W)
    (φ : SMLFormula Φ) :
    (SMLFormula.box φ).Sat M v ↔ ∀ u, (v, u) ∈ M.rel → φ.Sat M u := by
  cases M
  rw [SMLFormula.box, SMLFormula.sat_neg, SMLFormula.sat_diamond_iff]
  simp only [SMLFormula.sat_neg]
  push Not
  rfl

/-- Satisfaction of sabotage diamond `◆φ`. -/
theorem SMLFormula.sat_sabotage_iff {W Φ : Type*} (M : SabotageModel W Φ) (v : W)
    (φ : SMLFormula Φ) :
    (SMLFormula.sabotage φ).Sat M v ↔ ∃ e ∈ M.rel, φ.Sat (M.deleteEdge e) v := by
  cases M
  rw [SMLFormula.Sat]

/-- Satisfaction of sabotage box `■φ`. -/
theorem SMLFormula.sat_sabotageBox_iff {W Φ : Type*} (M : SabotageModel W Φ) (v : W)
    (φ : SMLFormula Φ) :
    (SMLFormula.sabotageBox φ).Sat M v ↔ ∀ e ∈ M.rel, φ.Sat (M.deleteEdge e) v := by
  cases M
  rw [SMLFormula.sabotageBox, SMLFormula.sat_neg, SMLFormula.sat_sabotage_iff]
  simp only [SMLFormula.sat_neg]
  push Not
  rfl

/-- The sabotage model `M(s) = (V, E', Val)` induced by a game-state `s = (E', v)` and goal vertex
`v_g` (Section 2, L257): `Val(r) = {v}` and `Val(g) = {v_g}`. -/
def gameStateModel {V : Type*} {G : Digraph V} (s : GameState G) (v_g : V) :
    SabotageModel V SMLGameAtom where
  rel := s.edges
  val
    | .runner => {s.pos}
    | .goal => {v_g}

/-- Relation of `gameStateModel s v_g` is `s.edges`. -/
@[simp]
theorem gameStateModel_rel {V : Type*} {G : Digraph V} (s : GameState G) (v_g : V) :
    (gameStateModel s v_g).rel = s.edges := by
  cases s
  rw [gameStateModel]

/-- Goal valuation set of `gameStateModel s v_g` is `{v_g}`. -/
@[simp]
theorem gameStateModel_val_goal_eq {V : Type*} {G : Digraph V} (s : GameState G) (v_g : V) :
    (gameStateModel s v_g).val .goal = {v_g} := by
  cases s
  rw [gameStateModel]

/-- Goal atom holds at `v` in `gameStateModel s v_g` iff `v = v_g`. -/
theorem gameStateModel_val_goal {V : Type*} {G : Digraph V} (s : GameState G) (v_g v : V) :
    v ∈ (gameStateModel s v_g).val .goal ↔ v = v_g := by
  cases s
  rw [gameStateModel]
  rfl

/-- Runner atom holds at `v` in `gameStateModel s v_g` iff `v = s.pos`. -/
@[simp]
theorem gameStateModel_val_runner {V : Type*} {G : Digraph V} (s : GameState G) (v_g v : V) :
    v ∈ (gameStateModel s v_g).val .runner ↔ v = s.pos := by
  cases s
  rw [gameStateModel]
  rfl

/-- Inductive SML reachability winning-strategy formulas `ρ_n` (Proposition 2.4,
`prop:reachabilityWin`): `ρ₀ := g`, `ρ_{n+1} := g ∨ ◇■ρ_n`. -/
def rho : ℕ → SMLFormula SMLGameAtom
  | 0 => .atom .goal
  | n + 1 => .or (.atom .goal) (.diamond (.sabotageBox (rho n)))

/-- Base case `ρ₀ = g`. -/
@[simp]
theorem rho_zero : rho 0 = .atom .goal := by
  rw [rho]

/-- Inductive step `ρ_{n+1} = g ∨ ◇■ρ_n`. -/
@[simp]
theorem rho_succ (n : ℕ) : rho (n + 1) = .or (.atom .goal) (.diamond (.sabotageBox (rho n))) := by
  rw [rho]

/-- Inductive SML liveness winning-strategy formulas `γ_b` (Proposition 2.5, `prop:livenessWin`):
`γ₁ := ◇⊤`, `γ_{n+1} := ◇■γ_n` for `n ≥ 1` (with `γ₀ := ⊤`). -/
def gamma : ℕ → SMLFormula SMLGameAtom
  | 0 => .top
  | 1 => .diamond .top
  | n + 2 => .diamond (.sabotageBox (gamma (n + 1)))

/-- Base case `γ₀ = ⊤`. -/
@[simp]
theorem gamma_zero : gamma 0 = .top := by
  rw [gamma]

/-- Base case `γ₁ = ◇⊤`. -/
@[simp]
theorem gamma_one : gamma 1 = .diamond .top := by
  rw [gamma]

/-- Inductive step `γ_{n+1} = ◇■γ_n` for `n ≥ 1`. -/
theorem gamma_succ {n : ℕ} (hn : 1 ≤ n) :
    gamma (n + 1) = .diamond (.sabotageBox (gamma n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [gamma]

end Papers.arxiv_2604_03872
