module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heitor Melo de Lucas Brandão, Hebert Coelho
   da Silva, Julliano Rosa Nascimento, "Greedy approaches for Gold Grabbing on subclasses of
   split graphs", arXiv:2608.12053, https://arxiv.org/abs/2608.12053. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Gold Grabbing Game: Core Definitions and Graph Classes

This module formalizes the core definitions of the Gold Grabbing (GG) combinatorial game on
vertex-weighted finite simple graphs from Section 2 of Brandão, Coelho da Silva, and Nascimento,
*Greedy approaches for Gold Grabbing on subclasses of split graphs* (`arXiv:2608.12053`).

## Main definitions

- `IsFeasibleMove`: a vertex `v ∈ S` is feasible if removing it preserves preconnectivity of the
  induced subgraph on `S`, matching non-cut vertices (and single-vertex graphs).
- `ggVal` / `gameVal`: the minimax game value `val(G)` defined by the recurrence of Equation (1)
  (`eq:val`).
- `playValue`, `IsFeasiblePlay`, `IsOptimalMove`, `IsOptimalPlay`, `IsGreedyMove`, `IsGreedyPlay`,
  `IsGreedyOptimal`: play sequences, optimal play, greedy play, and optimality of the greedy
  strategy.
- `completeSplitGraph`, `completeSplitTwo`, `starGraphN`: canonical complete split graphs
  `CS_{(p,n)}`, `CS_{(2,n)}`, and star graphs `K_{1,n}` built on Mathlib's `SimpleGraph.starGraph`
  and PaperLib's `SimpleGraph.CoreOps.graphJoin`.

## Main results

- `isFeasibleMove_univ_iff_not_isCutVertex`: on any connected graph, feasible moves coincide with
  non-cut vertices (`SimpleGraph.IsCutVertex` from TauCeti).
- `exists_isFeasibleMove`, `exists_isGreedyPlay`, `exists_isOptimalPlay`: every nonempty finite
  connected graph admits feasible, greedy, and optimal plays.
- `gameVal_eq_sup'_not_isCutVertex` and `ggVal_eraseVert_univ_eq_gameVal_deleteVert`: exact match
  with Equation (1) (`eq:val`) via `SimpleGraph.CoreOps.deleteVert`.
- `ggVal_congr_iso`, `gameVal_congr_iso`, `isGreedyOptimal_congr_iso`: graph isomorphism
  invariance of game value and greedy optimality.
-/

public section

namespace Papers.arxiv_2608_12053

open SimpleGraph SimpleGraph.CoreOps

section CoreDefs

variable {V : Type*}

/-- Classical vertex erasure on a `Finset V`, avoiding an explicit `[DecidableEq V]` parameter
in public Gold Grabbing game signatures. -/
noncomputable def eraseVert (S : Finset V) (v : V) : Finset V :=
  @Finset.erase V (Classical.decEq V) S v

/-- Membership characterization for `eraseVert`. -/
@[simp]
theorem mem_eraseVert {S : Finset V} {u v : V} :
    u ∈ eraseVert S v ↔ u ≠ v ∧ u ∈ S := by
  let _ : DecidableEq V := Classical.decEq V
  exact Finset.mem_erase

/-- `eraseVert` agrees with `Finset.erase` for any decidable equality instance. -/
theorem eraseVert_eq_erase [DecidableEq V] (S : Finset V) (v : V) :
    eraseVert S v = S.erase v := by
  ext u
  simp

/-- Erasing a member strictly decreases cardinality. -/
theorem card_eraseVert_lt {S : Finset V} {v : V} (hv : v ∈ S) :
    (eraseVert S v).card < S.card := by
  classical
  rw [eraseVert_eq_erase]
  exact Finset.card_erase_lt_of_mem hv

/-- Erasing a member reduces cardinality by `1`. -/
theorem card_eraseVert_of_mem {S : Finset V} {v : V} (hv : v ∈ S) :
    (eraseVert S v).card = S.card - 1 := by
  classical
  rw [eraseVert_eq_erase]
  exact Finset.card_erase_of_mem hv

/-- Erasing a non-member leaves the finset unchanged. -/
theorem eraseVert_of_notMem {S : Finset V} {v : V} (hv : v ∉ S) :
    eraseVert S v = S := by
  classical
  rw [eraseVert_eq_erase]
  exact Finset.erase_eq_of_notMem hv

/-- Erasing two vertices commutes. -/
theorem eraseVert_comm (S : Finset V) (u v : V) :
    eraseVert (eraseVert S u) v = eraseVert (eraseVert S v) u := by
  ext x
  simp [and_left_comm]

/-- The full finite vertex set of a `[Finite V]` type. -/
noncomputable def univFinset (V : Type*) [Finite V] : Finset V :=
  Set.Finite.toFinset (Set.finite_univ : (Set.univ : Set V).Finite)

/-- Every vertex belongs to `univFinset V`. -/
@[simp]
theorem mem_univFinset [Finite V] (v : V) : v ∈ univFinset V := by
  simp [univFinset]

/-- `univFinset V` agrees with `Finset.univ` whenever `[Fintype V]` is available. -/
theorem univFinset_eq_univ [Fintype V] : univFinset V = Finset.univ := by
  ext v
  simp

/-- A move `v` in the induced subgraph of `G` on `S` is feasible if `v ∈ S` and deleting `v`
leaves a preconnected induced subgraph (equivalently, `v` is not a cut vertex when `G[S]` is
connected). -/
def IsFeasibleMove (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ (G.induce (eraseVert S v : Set V)).Preconnected

/-- The finite set of feasible moves in `G` restricted to vertex subset `S`. -/
noncomputable def feasibleFinset (G : SimpleGraph V) (S : Finset V) : Finset V :=
  @Finset.filter V (IsFeasibleMove G S) (Classical.decPred _) S

/-- Membership in `feasibleFinset G S` is equivalent to `IsFeasibleMove G S v`. -/
@[simp]
theorem mem_feasibleFinset {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ feasibleFinset G S ↔ IsFeasibleMove G S v := by
  let _ : DecidablePred (IsFeasibleMove G S) := Classical.decPred _
  change v ∈ S.filter (IsFeasibleMove G S) ↔ IsFeasibleMove G S v
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Characterization of `IsFeasibleMove`. -/
theorem isFeasibleMove_iff {G : SimpleGraph V} {S : Finset V} {v : V} :
    IsFeasibleMove G S v ↔ v ∈ S ∧ (G.induce (eraseVert S v : Set V)).Preconnected :=
  Iff.rfl

/-- Constructor for `IsFeasibleMove`. -/
theorem IsFeasibleMove.mk {G : SimpleGraph V} {S : Finset V} {v : V}
    (hv : v ∈ S) (hpre : (G.induce (eraseVert S v : Set V)).Preconnected) :
    IsFeasibleMove G S v :=
  ⟨hv, hpre⟩

/-- Every feasible move belongs to the active vertex set `S`. -/
theorem IsFeasibleMove.mem {G : SimpleGraph V} {S : Finset V} {v : V}
    (h : IsFeasibleMove G S v) : v ∈ S :=
  h.1

/-- Deleting a feasible move preserves preconnectivity of the induced subgraph. -/
theorem IsFeasibleMove.preconnected {G : SimpleGraph V} {S : Finset V} {v : V}
    (h : IsFeasibleMove G S v) : (G.induce (eraseVert S v : Set V)).Preconnected :=
  h.2

/-- Deleting a feasible move from a subset of size at least `2` yields a connected induced
subgraph. -/
theorem IsFeasibleMove.connected_of_nonempty {G : SimpleGraph V} {S : Finset V} {v : V}
    (h : IsFeasibleMove G S v) (hne : (eraseVert S v).Nonempty) :
    (G.induce (eraseVert S v : Set V)).Connected := by
  have : Nonempty (eraseVert S v : Set V) := let ⟨u, hu⟩ := hne; ⟨⟨u, hu⟩⟩
  exact ⟨h.2⟩

/-- Every move in a singleton vertex set is feasible. -/
theorem isFeasibleMove_singleton (G : SimpleGraph V) (v : V) :
    IsFeasibleMove G {v} v := by
  refine ⟨Finset.mem_singleton_self v, fun x _ ↦ ?_⟩
  exfalso
  have hx : x.1 ∈ eraseVert {v} v := x.2
  rw [mem_eraseVert, Finset.mem_singleton] at hx
  exact hx.1 hx.2

/-- The minimax Gold Grabbing game value `val(G[S])` on a vertex subset `S : Finset V`, defined
recursively by Equation (1) (`eq:val`). -/
noncomputable def ggVal (G : SimpleGraph V) (w : V → ℤ) (S : Finset V) : ℤ :=
  if h : (feasibleFinset G S).Nonempty then
    (feasibleFinset G S).attach.sup' (Finset.attach_nonempty_iff.mpr h) fun v ↦
      w v.1 - ggVal G w (eraseVert S v.1)
  else
    0
termination_by S.card
decreasing_by exact card_eraseVert_lt (mem_feasibleFinset.mp v.2).1

/-- The Gold Grabbing game value `val(G)` on a finite graph `G` with vertex weights `w`,
corresponding to Equation (1) (`eq:val`). -/
noncomputable def gameVal (G : SimpleGraph V) [Finite V] (w : V → ℤ) : ℤ :=
  ggVal G w (univFinset V)

/-- Expressing `gameVal` via `ggVal` on `univFinset V`. -/
theorem gameVal_eq_ggVal [Finite V] (G : SimpleGraph V) (w : V → ℤ) :
    gameVal G w = ggVal G w (univFinset V) := by
  rfl

/-- The game value of the empty vertex set is `0`. -/
@[simp]
theorem ggVal_empty (G : SimpleGraph V) (w : V → ℤ) : ggVal G w ∅ = 0 := by
  rw [ggVal]
  have h : ¬ (feasibleFinset G ∅).Nonempty := by
    intro ⟨v, hv⟩
    exact Finset.notMem_empty v (mem_feasibleFinset.mp hv).1
  simp [h]

/-- The game value of a graph on an empty vertex type is `0`. -/
theorem gameVal_eq_zero_of_isEmpty (G : SimpleGraph V) [Finite V] [IsEmpty V] (w : V → ℤ) :
    gameVal G w = 0 := by
  have h : univFinset V = ∅ := by
    ext v
    exact IsEmpty.elim ‹IsEmpty V› v
  rw [gameVal, h, ggVal_empty]

/-- Unfolding recurrence for `ggVal` when a feasible move exists. -/
theorem ggVal_eq_sup' {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    (h : (feasibleFinset G S).Nonempty) :
    ggVal G w S = (feasibleFinset G S).sup' h (fun v ↦ w v - ggVal G w (eraseVert S v)) := by
  rw [ggVal]
  simp only [h, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro v _
    exact Finset.le_sup' (fun u ↦ w u - ggVal G w (eraseVert S u)) v.2
  · rw [Finset.sup'_le_iff]
    intro v hv
    exact Finset.le_sup'
      (fun u : {x // x ∈ feasibleFinset G S} ↦ w u.1 - ggVal G w (eraseVert S u.1))
      (Finset.mem_attach _ ⟨v, hv⟩)

/-- The game value of a singleton vertex `{v}` is its weight `w v`. -/
@[simp]
theorem ggVal_singleton (G : SimpleGraph V) (w : V → ℤ) (v : V) :
    ggVal G w {v} = w v := by
  have hfe : feasibleFinset G {v} = {v} := by
    ext u
    simp only [mem_feasibleFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.mem_singleton.mp h.1, fun h ↦ h ▸ isFeasibleMove_singleton G v⟩
  have hne : (feasibleFinset G {v}).Nonempty := by
    rw [hfe]
    exact Finset.singleton_nonempty v
  rw [ggVal_eq_sup' hne]
  have herase : eraseVert {v} v = ∅ := by
    ext u
    simp
  have hsup : (feasibleFinset G {v}).sup' hne (fun u ↦ w u - ggVal G w (eraseVert {v} u)) =
      ({v} : Finset V).sup' (Finset.singleton_nonempty v)
        (fun u ↦ w u - ggVal G w (eraseVert {v} u)) :=
    Finset.sup'_congr hne hfe (fun _ _ ↦ rfl)
  rw [hsup, Finset.sup'_singleton, herase, ggVal_empty, sub_zero]

/-- Any feasible move yields a lower bound on `ggVal`. -/
theorem le_ggVal_of_isFeasibleMove {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (hv : IsFeasibleMove G S v) :
    w v - ggVal G w (eraseVert S v) ≤ ggVal G w S := by
  have hne : (feasibleFinset G S).Nonempty := ⟨v, mem_feasibleFinset.mpr hv⟩
  rw [ggVal_eq_sup' hne]
  exact Finset.le_sup' (fun u ↦ w u - ggVal G w (eraseVert S u)) (mem_feasibleFinset.mpr hv)

/-- Upper bound characterization for `ggVal` when a feasible move exists. -/
theorem ggVal_le_iff {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    (h : (feasibleFinset G S).Nonempty) {m : ℤ} :
    ggVal G w S ≤ m ↔ ∀ v, IsFeasibleMove G S v → w v - ggVal G w (eraseVert S v) ≤ m := by
  rw [ggVal_eq_sup' h, Finset.sup'_le_iff]
  simp only [mem_feasibleFinset]

/-- Existence of a feasible move achieving `ggVal`. -/
theorem exists_isFeasibleMove_eq_ggVal {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    (h : (feasibleFinset G S).Nonempty) :
    ∃ v, IsFeasibleMove G S v ∧ ggVal G w S = w v - ggVal G w (eraseVert S v) := by
  obtain ⟨v, hv, hmax⟩ :=
    Finset.exists_max_image (feasibleFinset G S) (fun u ↦ w u - ggVal G w (eraseVert S u)) h
  refine ⟨v, mem_feasibleFinset.mp hv, le_antisymm ?_
    (le_ggVal_of_isFeasibleMove (mem_feasibleFinset.mp hv))⟩
  rw [ggVal_le_iff h]
  intro u hu
  exact hmax u (mem_feasibleFinset.mpr hu)

/-- A move `v` is optimal in `(G, w, S)` if it is feasible and achieves `ggVal G w S`. -/
def IsOptimalMove (G : SimpleGraph V) (w : V → ℤ) (S : Finset V) (v : V) : Prop :=
  IsFeasibleMove G S v ∧ ggVal G w S = w v - ggVal G w (eraseVert S v)

/-- Characterization of `IsOptimalMove`. -/
theorem isOptimalMove_iff {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V} :
    IsOptimalMove G w S v ↔
      IsFeasibleMove G S v ∧ ggVal G w S = w v - ggVal G w (eraseVert S v) :=
  Iff.rfl

/-- Constructor for `IsOptimalMove`. -/
theorem IsOptimalMove.mk {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (hfeas : IsFeasibleMove G S v) (hval : ggVal G w S = w v - ggVal G w (eraseVert S v)) :
    IsOptimalMove G w S v :=
  ⟨hfeas, hval⟩

/-- Every optimal move is feasible. -/
theorem IsOptimalMove.isFeasibleMove {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (h : IsOptimalMove G w S v) : IsFeasibleMove G S v :=
  h.1

/-- Value equation satisfied by an optimal move. -/
theorem IsOptimalMove.val_eq {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (h : IsOptimalMove G w S v) : ggVal G w S = w v - ggVal G w (eraseVert S v) :=
  h.2

/-- A move `v` is greedy in `(G, w, S)` if it is feasible and has maximum weight among all
feasible moves in `S`. -/
def IsGreedyMove (G : SimpleGraph V) (w : V → ℤ) (S : Finset V) (v : V) : Prop :=
  IsFeasibleMove G S v ∧ ∀ u, IsFeasibleMove G S u → w u ≤ w v

/-- Characterization of `IsGreedyMove`. -/
theorem isGreedyMove_iff {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V} :
    IsGreedyMove G w S v ↔
      IsFeasibleMove G S v ∧ ∀ u, IsFeasibleMove G S u → w u ≤ w v :=
  Iff.rfl

/-- Constructor for `IsGreedyMove`. -/
theorem IsGreedyMove.mk {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (hfeas : IsFeasibleMove G S v) (hmax : ∀ u, IsFeasibleMove G S u → w u ≤ w v) :
    IsGreedyMove G w S v :=
  ⟨hfeas, hmax⟩

/-- Every greedy move is feasible. -/
theorem IsGreedyMove.isFeasibleMove {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (h : IsGreedyMove G w S v) : IsFeasibleMove G S v :=
  h.1

/-- Every feasible move has weight at most that of a greedy move. -/
theorem IsGreedyMove.le_of_isFeasibleMove {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (h : IsGreedyMove G w S v) {u : V} (hu : IsFeasibleMove G S u) : w u ≤ w v :=
  h.2 u hu

/-- Alternating payoff `w(v₁) - w(v₂) + w(v₃) - ⋯` of a vertex removal sequence. -/
def playValue (w : V → ℤ) : List V → ℤ
  | [] => 0
  | v :: rest => w v - playValue w rest

/-- Alternating payoff of the empty play sequence is `0`. -/
@[simp]
theorem playValue_nil (w : V → ℤ) : playValue w [] = 0 := by
  rw [playValue]

/-- Alternating payoff recurrence on `cons`. -/
@[simp]
theorem playValue_cons (w : V → ℤ) (v : V) (rest : List V) :
    playValue w (v :: rest) = w v - playValue w rest := by
  rw [playValue]

/-- A complete sequence of feasible moves emptying `S`. -/
inductive IsFeasiblePlay (G : SimpleGraph V) : Finset V → List V → Prop
  | nil : IsFeasiblePlay G ∅ []
  | cons {S : Finset V} {v : V} {rest : List V} :
      IsFeasibleMove G S v →
      IsFeasiblePlay G (eraseVert S v) rest →
      IsFeasiblePlay G S (v :: rest)

/-- A complete sequence of optimal moves emptying `S` (realizing `val` at every turn). -/
inductive IsOptimalPlay (G : SimpleGraph V) (w : V → ℤ) : Finset V → List V → Prop
  | nil : IsOptimalPlay G w ∅ []
  | cons {S : Finset V} {v : V} {rest : List V} :
      IsOptimalMove G w S v →
      IsOptimalPlay G w (eraseVert S v) rest →
      IsOptimalPlay G w S (v :: rest)

/-- A complete sequence of greedy moves emptying `S`. -/
inductive IsGreedyPlay (G : SimpleGraph V) (w : V → ℤ) : Finset V → List V → Prop
  | nil : IsGreedyPlay G w ∅ []
  | cons {S : Finset V} {v : V} {rest : List V} :
      IsGreedyMove G w S v →
      IsGreedyPlay G w (eraseVert S v) rest →
      IsGreedyPlay G w S (v :: rest)

/-- Every optimal play is a feasible play. -/
theorem IsOptimalPlay.isFeasiblePlay {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    {seq : List V} (h : IsOptimalPlay G w S seq) : IsFeasiblePlay G S seq := by
  induction h with
  | nil => exact .nil
  | cons hmove _ ih => exact .cons hmove.1 ih

/-- Every greedy play is a feasible play. -/
theorem IsGreedyPlay.isFeasiblePlay {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    {seq : List V} (h : IsGreedyPlay G w S seq) : IsFeasiblePlay G S seq := by
  induction h with
  | nil => exact .nil
  | cons hmove _ ih => exact .cons hmove.1 ih

/-- Every optimal play realizes the minimax game value `ggVal G w S`. -/
theorem IsOptimalPlay.playValue_eq {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    {seq : List V} (h : IsOptimalPlay G w S seq) : playValue w seq = ggVal G w S := by
  induction h with
  | nil => simp
  | cons hmove _ ih =>
    rw [playValue_cons, ih, ← hmove.2]

/-- The length of any feasible play equals the cardinality of `S`. -/
theorem IsFeasiblePlay.length_eq {G : SimpleGraph V} {S : Finset V} {seq : List V}
    (h : IsFeasiblePlay G S seq) : seq.length = S.card := by
  induction h with
  | nil => simp
  | @cons S v rest hmove _ ih =>
    rw [List.length_cons, ih, card_eraseVert_of_mem hmove.1]
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hmove.1⟩
    omega

/-- The greedy strategy is optimal on a weighted finite graph `(G, w)` if every greedy play
sequence is an optimal play sequence (hence realizes `gameVal G w`). -/
def IsGreedyOptimal (G : SimpleGraph V) [Finite V] (w : V → ℤ) : Prop :=
  ∀ seq, IsGreedyPlay G w (univFinset V) seq → IsOptimalPlay G w (univFinset V) seq

/-- Characterization of `IsGreedyOptimal`. -/
theorem isGreedyOptimal_iff [Finite V] {G : SimpleGraph V} {w : V → ℤ} :
    IsGreedyOptimal G w ↔
      ∀ seq, IsGreedyPlay G w (univFinset V) seq → IsOptimalPlay G w (univFinset V) seq :=
  Iff.rfl

/-- Under `IsGreedyOptimal`, every greedy play realizes `gameVal G w`. -/
theorem IsGreedyOptimal.playValue_eq {G : SimpleGraph V} [Finite V] {w : V → ℤ}
    (hopt : IsGreedyOptimal G w) {seq : List V}
    (hseq : IsGreedyPlay G w (univFinset V) seq) :
    playValue w seq = gameVal G w :=
  (hopt seq hseq).playValue_eq

end CoreDefs

section ConnectivityAndCutVertices

variable {V : Type*}

/-- Lift a walk in `G.induce (S : Set V)` that avoids `v` to reachability in
`G.induce (eraseVert S v : Set V)`. -/
private theorem reachable_eraseVert_of_walk_avoid {G : SimpleGraph V} {S : Finset V} {v : V}
    {x y : ↑(S : Set V)} (p : (G.induce (S : Set V)).Walk x y)
    (hx : x.1 ≠ v) (hy : y.1 ≠ v)
    (havoid : ∀ z ∈ p.support, z.1 ≠ v) :
    (G.induce (eraseVert S v : Set V)).Reachable
      ⟨x.1, mem_eraseVert.mpr ⟨hx, x.2⟩⟩
      ⟨y.1, mem_eraseVert.mpr ⟨hy, y.2⟩⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab q ih =>
    have hb : b.1 ≠ v := havoid b (by simp)
    have hq : ∀ z ∈ q.support, z.1 ≠ v := fun z hz ↦ havoid z (by simp [hz])
    have hadj : (G.induce (eraseVert S v : Set V)).Adj
        ⟨a.1, mem_eraseVert.mpr ⟨hx, a.2⟩⟩ ⟨b.1, mem_eraseVert.mpr ⟨hb, b.2⟩⟩ := hab
    exact SimpleGraph.Reachable.trans hadj.reachable (ih hb hy hq)

/-- Every finite nonempty connected induced subgraph has at least one feasible (non-cut) vertex,
witnessed by a vertex maximizing shortest-path distance from an arbitrary root. -/
theorem exists_isFeasibleMove {G : SimpleGraph V} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) :
    ∃ v, IsFeasibleMove G S v := by
  classical
  let H := G.induce (S : Set V)
  obtain ⟨r⟩ := hconn.nonempty
  have hreach : ∀ u : ↑(S : Set V), ∃ n, ∃ p : H.Walk r u, p.length = n := fun u ↦
    let ⟨p⟩ := hconn.preconnected r u
    ⟨p.length, p, rfl⟩
  let dist : ↑(S : Set V) → ℕ := fun u ↦ Nat.find (hreach u)
  have hdist_spec : ∀ u, ∃ p : H.Walk r u, p.length = dist u := fun u ↦ Nat.find_spec (hreach u)
  have hdist_le : ∀ u (p : H.Walk r u), dist u ≤ p.length := fun u p ↦
    Nat.find_min' (hreach u) ⟨p, rfl⟩
  have hdist_r : dist r = 0 := Nat.eq_zero_of_le_zero (hdist_le r .nil)
  let _ : Fintype ↑(S : Set V) := Finset.fintypeCoeSort S
  have huniv : (Finset.univ : Finset ↑(S : Set V)).Nonempty := ⟨r, Finset.mem_univ r⟩
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset ↑(S : Set V)) dist huniv
  refine ⟨v.1, v.2, fun x y ↦ ?_⟩
  by_cases hvr : v = r
  · exfalso
    have hxS : x.1 ∈ S := (mem_eraseVert.mp x.2).2
    have hne : x.1 ≠ v.1 := (mem_eraseVert.mp x.2).1
    have hle : dist ⟨x.1, hxS⟩ ≤ 0 :=
      (hvmax ⟨x.1, hxS⟩ (Finset.mem_univ _)).trans_eq (hvr ▸ hdist_r)
    obtain ⟨p, hp⟩ := hdist_spec ⟨x.1, hxS⟩
    have hp0 : p.length = 0 := by omega
    have hrx : r = ⟨x.1, hxS⟩ := SimpleGraph.Walk.eq_of_length_eq_zero hp0
    exact hne ((congrArg Subtype.val hrx.symm).trans (congrArg Subtype.val hvr.symm))
  · have hrv : r.1 ≠ v.1 := fun h ↦ hvr (Subtype.ext h.symm)
    have hto_r : ∀ z : ↑(eraseVert S v.1 : Set V),
        (G.induce (eraseVert S v.1 : Set V)).Reachable
          ⟨r.1, mem_eraseVert.mpr ⟨hrv, r.2⟩⟩ z := by
      intro z
      have hzS : z.1 ∈ S := (mem_eraseVert.mp z.2).2
      have hzv : z.1 ≠ v.1 := (mem_eraseVert.mp z.2).1
      obtain ⟨p, hp⟩ := hdist_spec ⟨z.1, hzS⟩
      have havoid : ∀ w ∈ p.support, w.1 ≠ v.1 := by
        intro w hw hwv
        have hw_eq : w = v := Subtype.ext hwv
        subst hw_eq
        let q := p.takeUntil w hw
        let q' := p.dropUntil w hw
        have hlen : q.length + q'.length = p.length := by
          rw [← SimpleGraph.Walk.length_append]
          exact congrArg SimpleGraph.Walk.length (p.take_spec hw)
        have hq'_pos : 0 < q'.length := by
          by_contra h0
          have hq'0 : q'.length = 0 := by omega
          have hwz := SimpleGraph.Walk.eq_of_length_eq_zero hq'0
          exact hzv (congrArg Subtype.val hwz.symm)
        have hdv : dist w ≤ q.length := hdist_le w q
        have hdz : dist ⟨z.1, hzS⟩ ≤ dist w := hvmax ⟨z.1, hzS⟩ (Finset.mem_univ _)
        omega
      exact reachable_eraseVert_of_walk_avoid p hrv hzv havoid
    exact (hto_r x).symm.trans (hto_r y)

/-- Nonemptiness of `feasibleFinset G S` whenever `G[S]` is connected. -/
theorem feasibleFinset_nonempty {G : SimpleGraph V} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) :
    (feasibleFinset G S).Nonempty :=
  let ⟨v, hv⟩ := exists_isFeasibleMove hconn
  ⟨v, mem_feasibleFinset.mpr hv⟩

/-- Every nonempty finite connected induced subgraph admits a greedy move. -/
theorem exists_isGreedyMove {G : SimpleGraph V} {w : V → ℤ} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) :
    ∃ v, IsGreedyMove G w S v := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (feasibleFinset G S) w
    (feasibleFinset_nonempty hconn)
  exact ⟨v, mem_feasibleFinset.mp hv, fun u hu ↦ hmax u (mem_feasibleFinset.mpr hu)⟩

/-- Every preconnected finite induced subgraph admits a complete greedy play sequence. -/
theorem exists_isGreedyPlay {G : SimpleGraph V} {w : V → ℤ} :
    ∀ S : Finset V, (G.induce (S : Set V)).Preconnected → ∃ seq, IsGreedyPlay G w S seq := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hpre
    by_cases hS : S.Nonempty
    · have : Nonempty ↑(S : Set V) := let ⟨v, hv⟩ := hS; ⟨⟨v, hv⟩⟩
      have hconn : (G.induce (S : Set V)).Connected := ⟨hpre⟩
      obtain ⟨v, hv⟩ := exists_isGreedyMove (w := w) hconn
      have hlt : (eraseVert S v).card < k := hn ▸ card_eraseVert_lt hv.1.1
      obtain ⟨rest, hrest⟩ := ih _ hlt (eraseVert S v) rfl hv.1.2
      exact ⟨v :: rest, .cons hv hrest⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨[], .nil⟩

/-- Every preconnected finite induced subgraph admits a complete optimal play sequence. -/
theorem exists_isOptimalPlay {G : SimpleGraph V} {w : V → ℤ} :
    ∀ S : Finset V, (G.induce (S : Set V)).Preconnected → ∃ seq, IsOptimalPlay G w S seq := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hpre
    by_cases hS : S.Nonempty
    · have : Nonempty ↑(S : Set V) := let ⟨v, hv⟩ := hS; ⟨⟨v, hv⟩⟩
      have hconn : (G.induce (S : Set V)).Connected := ⟨hpre⟩
      obtain ⟨v, hv, hval⟩ := exists_isFeasibleMove_eq_ggVal (w := w)
        (feasibleFinset_nonempty hconn)
      have hlt : (eraseVert S v).card < k := hn ▸ card_eraseVert_lt hv.1
      obtain ⟨rest, hrest⟩ := ih _ hlt (eraseVert S v) rfl hv.2
      exact ⟨v :: rest, .cons ⟨hv, hval⟩ hrest⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨[], .nil⟩

/-- On a connected induced subgraph `G[S]`, a vertex `v ∈ S` is feasible if and only if it is
not a cut vertex of `G[S]`. -/
theorem isFeasibleMove_iff_not_isCutVertex {G : SimpleGraph V} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) {v : V} (hv : v ∈ S) :
    IsFeasibleMove G S v ↔ ¬ (G.induce (S : Set V)).IsCutVertex ⟨v, hv⟩ := by
  constructor
  · intro hfeas hcut
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨u, w, huv, hwv, -, hall⟩ := hcut
    have hu : u.1 ∈ eraseVert S v := mem_eraseVert.mpr ⟨fun h ↦ huv (Subtype.ext h), u.2⟩
    have hw : w.1 ∈ eraseVert S v := mem_eraseVert.mpr ⟨fun h ↦ hwv (Subtype.ext h), w.2⟩
    obtain ⟨p⟩ := hfeas.2 ⟨u.1, hu⟩ ⟨w.1, hw⟩
    let f : G.induce (eraseVert S v : Set V) →g G.induce (S : Set V) :=
      { toFun := fun x ↦ ⟨x.1, (mem_eraseVert.mp x.2).2⟩
        map_rel' := fun h ↦ h }
    have hmem := hall (p.map f)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, -, hz⟩ := hmem
    exact (mem_eraseVert.mp z.2).1 (congrArg Subtype.val hz)
  · intro hncut
    refine ⟨hv, fun x y ↦ ?_⟩
    have hxS : x.1 ∈ S := (mem_eraseVert.mp x.2).2
    have hyS : y.1 ∈ S := (mem_eraseVert.mp y.2).2
    have hxv : x.1 ≠ v := (mem_eraseVert.mp x.2).1
    have hyv : y.1 ≠ v := (mem_eraseVert.mp y.2).1
    have hreach : (G.induce (S : Set V)).Reachable ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ :=
      hconn.preconnected ⟨x.1, hxS⟩ ⟨y.1, hyS⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_notMem_support_of_not_isCutVertex hncut
      (fun h ↦ hxv (congrArg Subtype.val h)) (fun h ↦ hyv (congrArg Subtype.val h))
    have havoid : ∀ z ∈ p.support, z.1 ≠ v := by
      intro z hz hzv
      have hzv' : z = ⟨v, hv⟩ := Subtype.ext hzv
      exact hp (hzv' ▸ hz)
    exact reachable_eraseVert_of_walk_avoid p hxv hyv havoid

/-- Canonical isomorphism between `G.induce (univFinset V)` and `G`. -/
private def induceUnivFinsetIso [Finite V] (G : SimpleGraph V) :
    G.induce ((univFinset V : Finset V) : Set V) ≃g G where
  toFun := Subtype.val
  invFun := fun x ↦ ⟨x, mem_univFinset x⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    intro _ _
    exact Iff.rfl

/-- Canonical isomorphism between `G.induce (eraseVert (univFinset V) v)` and `deleteVert G v`. -/
private def induceEraseUnivIso [Finite V] (G : SimpleGraph V) (v : V) :
    G.induce (eraseVert (univFinset V) v : Set V) ≃g deleteVert G v where
  toFun := fun x ↦ ⟨x.1, (mem_eraseVert.mp x.2).1⟩
  invFun := fun x ↦ ⟨x.1, mem_eraseVert.mpr ⟨x.2, mem_univFinset _⟩⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    intro _ _
    exact deleteVert_adj G v _ _

/-- On a finite graph `G`, `v` is feasible in `univFinset V` if and only if `deleteVert G v` is
preconnected. -/
theorem isFeasibleMove_univ_iff_preconnected_deleteVert [Finite V] (G : SimpleGraph V) (v : V) :
    IsFeasibleMove G (univFinset V) v ↔ (deleteVert G v).Preconnected := by
  let e := induceEraseUnivIso G v
  constructor
  · intro h x y
    obtain ⟨p⟩ := h.2 (e.symm x) (e.symm y)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩
  · intro h
    refine ⟨mem_univFinset v, fun x y ↦ ?_⟩
    obtain ⟨p⟩ := h (e x) (e y)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)⟩

/-- On a finite connected graph `G`, `v` is feasible in `univFinset V` if and only if `v` is not
a cut vertex of `G` (`SimpleGraph.IsCutVertex`). -/
theorem isFeasibleMove_univ_iff_not_isCutVertex [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) :
    IsFeasibleMove G (univFinset V) v ↔ ¬ G.IsCutVertex v := by
  let e := induceUnivFinsetIso G
  have : Nonempty ↑((univFinset V : Finset V) : Set V) :=
    let ⟨x⟩ := hconn.nonempty; ⟨⟨x, mem_univFinset x⟩⟩
  have hconn' : (G.induce ((univFinset V : Finset V) : Set V)).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected x.1 y.1
    exact ⟨p.map e.symm.toHom⟩
  rw [isFeasibleMove_iff_not_isCutVertex hconn' (mem_univFinset v)]
  exact not_congr (e.isCutVertex_iff (v := ⟨v, mem_univFinset v⟩)).symm

/-- On a finite graph `G`, `v` is feasible in `univFinset V` iff `deleteVert G v` is connected
or `V` has cardinality `1`. -/
theorem isFeasibleMove_univ_iff_connected_or_subsingleton [Finite V] (G : SimpleGraph V) (v : V) :
    IsFeasibleMove G (univFinset V) v ↔ (deleteVert G v).Connected ∨ Subsingleton V := by
  rw [isFeasibleMove_univ_iff_preconnected_deleteVert]
  constructor
  · intro hpre
    by_cases hne : Nonempty {u : V // u ≠ v}
    · exact Or.inl ⟨hpre⟩
    · right
      refine ⟨fun x y ↦ ?_⟩
      have hx : x = v := by
        by_contra hxv
        exact hne ⟨⟨x, hxv⟩⟩
      have hy : y = v := by
        by_contra hyv
        exact hne ⟨⟨y, hyv⟩⟩
      exact hx.trans hy.symm
  · rintro (hconn | hsub)
    · exact hconn.preconnected
    · intro x _
      exfalso
      exact x.2 (Subsingleton.elim x.1 v)

end ConnectivityAndCutVertices

section IsomorphismInvariance

variable {V W : Type*}

/-- Restricting an induced-subgraph isomorphism by deleting a matched pair of vertices. -/
private def eraseIso {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset V} {T : Finset W}
    (e : G.induce (S : Set V) ≃g H.induce (T : Set W)) (x : ↑(S : Set V)) :
    G.induce (eraseVert S x.1 : Set V) ≃g H.induce (eraseVert T (e x).1 : Set W) where
  toFun := fun u ↦
    ⟨(e ⟨u.1, (mem_eraseVert.mp u.2).2⟩).1,
      mem_eraseVert.mpr
        ⟨fun h ↦ (mem_eraseVert.mp u.2).1
          (congrArg Subtype.val (e.injective (Subtype.ext h))),
         (e ⟨u.1, (mem_eraseVert.mp u.2).2⟩).2⟩⟩
  invFun := fun y ↦
    ⟨(e.symm ⟨y.1, (mem_eraseVert.mp y.2).2⟩).1,
      mem_eraseVert.mpr
        ⟨fun h ↦ (mem_eraseVert.mp y.2).1
          (congrArg Subtype.val (e.symm.injective
            (Subtype.ext (h.trans (congrArg Subtype.val (e.symm_apply_apply x)).symm)))),
         (e.symm ⟨y.1, (mem_eraseVert.mp y.2).2⟩).2⟩⟩
  left_inv := fun u ↦ by
    apply Subtype.ext
    simp
  right_inv := fun y ↦ by
    apply Subtype.ext
    simp
  map_rel_iff' := by
    intro u₁ u₂
    exact e.map_rel_iff (a := ⟨u₁.1, (mem_eraseVert.mp u₁.2).2⟩)
      (b := ⟨u₂.1, (mem_eraseVert.mp u₂.2).2⟩)

private theorem eraseIso_apply_val {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset V} {T : Finset W}
    (e : G.induce (S : Set V) ≃g H.induce (T : Set W)) (x : ↑(S : Set V))
    (u : ↑(eraseVert S x.1 : Set V)) :
    (eraseIso e x u).1 = (e ⟨u.1, (mem_eraseVert.mp u.2).2⟩).1 := rfl

/-- Graph isomorphism between induced subgraphs preserves feasibility of moves. -/
theorem isFeasibleMove_congr_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset V} {T : Finset W}
    (e : G.induce (S : Set V) ≃g H.induce (T : Set W)) (x : ↑(S : Set V)) :
    IsFeasibleMove G S x.1 ↔ IsFeasibleMove H T (e x).1 := by
  let e' := eraseIso e x
  constructor
  · intro h
    refine ⟨(e x).2, fun y₁ y₂ ↦ ?_⟩
    obtain ⟨p⟩ := h.2 (e'.symm y₁) (e'.symm y₂)
    exact ⟨(p.map e'.toHom).copy (e'.apply_symm_apply y₁) (e'.apply_symm_apply y₂)⟩
  · intro h
    refine ⟨x.2, fun u₁ u₂ ↦ ?_⟩
    obtain ⟨p⟩ := h.2 (e' u₁) (e' u₂)
    exact ⟨(p.map e'.symm.toHom).copy (e'.symm_apply_apply u₁) (e'.symm_apply_apply u₂)⟩

/-- Weight-preserving induced-subgraph isomorphisms preserve `ggVal`. -/
theorem ggVal_congr_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {w : V → ℤ} {w' : W → ℤ} :
    ∀ {S : Finset V} {T : Finset W}
      (e : G.induce (S : Set V) ≃g H.induce (T : Set W)),
      (∀ x : ↑(S : Set V), w' (e x).1 = w x.1) →
      ggVal G w S = ggVal H w' T := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro T e hw
    by_cases hfe : (feasibleFinset G S).Nonempty
    · have hfe' : (feasibleFinset H T).Nonempty := by
        obtain ⟨v, hv⟩ := hfe
        have hv' := mem_feasibleFinset.mp hv
        exact ⟨(e ⟨v, hv'.1⟩).1, mem_feasibleFinset.mpr
          ((isFeasibleMove_congr_iso e ⟨v, hv'.1⟩).mp hv')⟩
      refine le_antisymm ?_ ?_
      · rw [ggVal_le_iff hfe]
        intro v hv
        have hev : IsFeasibleMove H T (e ⟨v, hv.1⟩).1 :=
          (isFeasibleMove_congr_iso e ⟨v, hv.1⟩).mp hv
        have hrec : ggVal G w (eraseVert S v) = ggVal H w' (eraseVert T (e ⟨v, hv.1⟩).1) :=
          ih _ (hn ▸ card_eraseVert_lt hv.1) rfl (eraseIso e ⟨v, hv.1⟩)
            (fun u ↦ by rw [eraseIso_apply_val]; exact hw ⟨u.1, (mem_eraseVert.mp u.2).2⟩)
        rw [← hw ⟨v, hv.1⟩, hrec]
        exact le_ggVal_of_isFeasibleMove hev
      · rw [ggVal_le_iff hfe']
        intro y hy
        let x := e.symm ⟨y, hy.1⟩
        have hex : (e x).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy.1⟩)
        have hfx : IsFeasibleMove G S x.1 :=
          (isFeasibleMove_congr_iso e x).mpr (hex.symm ▸ hy)
        have hrec : ggVal G w (eraseVert S x.1) = ggVal H w' (eraseVert T (e x).1) :=
          ih _ (hn ▸ card_eraseVert_lt x.2) rfl (eraseIso e x)
            (fun u ↦ by rw [eraseIso_apply_val]; exact hw ⟨u.1, (mem_eraseVert.mp u.2).2⟩)
        rw [← hex, hw x, ← hrec]
        exact le_ggVal_of_isFeasibleMove hfx
    · have hfe' : ¬ (feasibleFinset H T).Nonempty := by
        intro ⟨y, hy⟩
        have hy' := mem_feasibleFinset.mp hy
        let x := e.symm ⟨y, hy'.1⟩
        have hex : (e x).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy'.1⟩)
        have hfx : IsFeasibleMove G S x.1 :=
          (isFeasibleMove_congr_iso e x).mpr (hex.symm ▸ hy')
        exact hfe ⟨x.1, mem_feasibleFinset.mpr hfx⟩
      rw [ggVal, ggVal]
      simp only [hfe, hfe', ↓reduceDIte]

/-- Lift a graph isomorphism `G ≃g H` to the induced subgraphs on `univFinset`. -/
private def univFinsetIso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.induce ((univFinset V : Finset V) : Set V) ≃g
      H.induce ((univFinset W : Finset W) : Set W) where
  toFun := fun x ↦ ⟨e x.1, mem_univFinset _⟩
  invFun := fun y ↦ ⟨e.symm y.1, mem_univFinset _⟩
  left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
  right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    exact e.map_rel_iff

/-- Weight-preserving graph isomorphisms preserve `gameVal`. -/
theorem gameVal_congr_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {w : V → ℤ} {w' : W → ℤ} (e : G ≃g H) (hw : ∀ v, w' (e v) = w v) :
    gameVal G w = gameVal H w' :=
  ggVal_congr_iso (univFinsetIso e) (fun x ↦ hw x.1)

/-- `ggVal` on `eraseVert (univFinset V) v` equals `gameVal` on `deleteVert G v`. -/
theorem ggVal_eraseVert_univ_eq_gameVal_deleteVert [Finite V]
    (G : SimpleGraph V) (w : V → ℤ) (v : V) :
    ggVal G w (eraseVert (univFinset V) v) = gameVal (deleteVert G v) (fun u ↦ w u.1) := by
  let e : G.induce (eraseVert (univFinset V) v : Set V) ≃g
      (deleteVert G v).induce
        ((univFinset {u : V // u ≠ v} : Finset {u : V // u ≠ v}) : Set {u : V // u ≠ v}) :=
    (induceEraseUnivIso G v).trans (induceUnivFinsetIso (deleteVert G v)).symm
  exact ggVal_congr_iso e (fun _ ↦ rfl)

/-- Equation (1) (`eq:val`) directly on `gameVal` and `deleteVert`: for any finite connected
graph `G`, `gameVal G w` is the maximum of `w v - gameVal (deleteVert G v) (w ∘ Subtype.val)`
over all non-cut vertices `v`. -/
theorem gameVal_eq_sup'_not_isCutVertex [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (w : V → ℤ) :
    ∃ hne : (feasibleFinset G (univFinset V)).Nonempty,
      (∀ v, v ∈ feasibleFinset G (univFinset V) ↔ ¬ G.IsCutVertex v) ∧
      gameVal G w = (feasibleFinset G (univFinset V)).sup' hne
        (fun v ↦ w v - gameVal (deleteVert G v) (fun u ↦ w u.1)) := by
  let e := induceUnivFinsetIso G
  have : Nonempty ↑((univFinset V : Finset V) : Set V) :=
    let ⟨x⟩ := hconn.nonempty; ⟨⟨x, mem_univFinset x⟩⟩
  have hconn' : (G.induce ((univFinset V : Finset V) : Set V)).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected x.1 y.1
    exact ⟨p.map e.symm.toHom⟩
  have hne := feasibleFinset_nonempty hconn'
  refine ⟨hne, fun v ↦ ?_, ?_⟩
  · rw [mem_feasibleFinset, isFeasibleMove_univ_iff_not_isCutVertex hconn]
  · rw [gameVal, ggVal_eq_sup' hne]
    refine Finset.sup'_congr hne rfl (fun v _ ↦ ?_)
    rw [ggVal_eraseVert_univ_eq_gameVal_deleteVert]

/-- `ggVal` on an induced subset `S` equals `gameVal` on `G.induce (S : Set V)`. -/
theorem ggVal_eq_gameVal_induce (G : SimpleGraph V) (w : V → ℤ) (S : Finset V) :
    ggVal G w S = gameVal (G.induce (S : Set V)) (fun x ↦ w x.1) := by
  let e : G.induce (S : Set V) ≃g
      (G.induce (S : Set V)).induce
        ((univFinset ↑(S : Set V) : Finset ↑(S : Set V)) : Set ↑(S : Set V)) :=
    (induceUnivFinsetIso (G.induce (S : Set V))).symm
  exact ggVal_congr_iso e (fun _ ↦ rfl)

/-- Weight-preserving induced-subgraph isomorphisms transport greedy plays. -/
theorem exists_isGreedyPlay_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {w : V → ℤ} {w' : W → ℤ} :
    ∀ {S : Finset V} {T : Finset W}
      (e : G.induce (S : Set V) ≃g H.induce (T : Set W)),
      (∀ x : ↑(S : Set V), w' (e x).1 = w x.1) →
      ∀ {seq : List V}, IsGreedyPlay G w S seq →
        ∃ seq' : List W, IsGreedyPlay H w' T seq' := by
  intro S T e hw seq hseq
  induction hseq generalizing T with
  | nil =>
    have hT : T = ∅ := by
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.notMem_empty (e.symm ⟨y, hy⟩).1 (e.symm ⟨y, hy⟩).2
    subst hT
    exact ⟨[], .nil⟩
  | @cons S v rest hm hrest ih =>
    have hfv : IsFeasibleMove H T (e ⟨v, hm.1.1⟩).1 :=
      (isFeasibleMove_congr_iso e ⟨v, hm.1.1⟩).mp hm.1
    have hgm : IsGreedyMove H w' T (e ⟨v, hm.1.1⟩).1 := by
      refine ⟨hfv, fun y hy ↦ ?_⟩
      let x := e.symm ⟨y, hy.1⟩
      have hex : (e x).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy.1⟩)
      have hfx : IsFeasibleMove G S x.1 :=
        (isFeasibleMove_congr_iso e x).mpr (hex.symm ▸ hy)
      rw [← hex, hw x, hw ⟨v, hm.1.1⟩]
      exact hm.2 x.1 hfx
    obtain ⟨rest', hrest'⟩ := ih (eraseIso e ⟨v, hm.1.1⟩)
      (fun u ↦ by rw [eraseIso_apply_val]; exact hw ⟨u.1, (mem_eraseVert.mp u.2).2⟩)
    exact ⟨(e ⟨v, hm.1.1⟩).1 :: rest', .cons hgm hrest'⟩

/-- Helper transferring optimal plays along weight-preserving induced-subgraph isomorphisms. -/
theorem isOptimalPlay_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {w : V → ℤ} {w' : W → ℤ} :
    ∀ {S : Finset V} {T : Finset W}
      (e : G.induce (S : Set V) ≃g H.induce (T : Set W)),
      (∀ x : ↑(S : Set V), w' (e x).1 = w x.1) →
      ∀ {seq : List V}, IsGreedyPlay G w S seq →
      (∀ seq', IsGreedyPlay H w' T seq' → IsOptimalPlay H w' T seq') →
      IsOptimalPlay G w S seq := by
  intro S T e hw seq hseq
  induction hseq generalizing T with
  | nil => intro _; exact .nil
  | @cons S v rest hm hrest ih =>
    intro hHopt
    have hfv : IsFeasibleMove H T (e ⟨v, hm.1.1⟩).1 :=
      (isFeasibleMove_congr_iso e ⟨v, hm.1.1⟩).mp hm.1
    have hgm : IsGreedyMove H w' T (e ⟨v, hm.1.1⟩).1 := by
      refine ⟨hfv, fun y hy ↦ ?_⟩
      let x := e.symm ⟨y, hy.1⟩
      have hex : (e x).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy.1⟩)
      have hfx : IsFeasibleMove G S x.1 :=
        (isFeasibleMove_congr_iso e x).mpr (hex.symm ▸ hy)
      rw [← hex, hw x, hw ⟨v, hm.1.1⟩]
      exact hm.2 x.1 hfx
    have hw_sub : ∀ u : ↑(eraseVert S v : Set V),
        w' (eraseIso e ⟨v, hm.1.1⟩ u).1 = w u.1 :=
      fun u ↦ by rw [eraseIso_apply_val]; exact hw ⟨u.1, (mem_eraseVert.mp u.2).2⟩
    obtain ⟨rest', hrest'⟩ := exists_isGreedyPlay_of_iso (eraseIso e ⟨v, hm.1.1⟩) hw_sub hrest
    have hopt' := hHopt ((e ⟨v, hm.1.1⟩).1 :: rest') (.cons hgm hrest')
    cases hopt' with
    | cons hopt_move _ =>
      have hval_eq : ggVal G w S = w v - ggVal G w (eraseVert S v) := by
        rw [ggVal_congr_iso e hw, hopt_move.2, hw ⟨v, hm.1.1⟩,
          ggVal_congr_iso (eraseIso e ⟨v, hm.1.1⟩) hw_sub]
      refine .cons ⟨hm.1, hval_eq⟩ (ih (eraseIso e ⟨v, hm.1.1⟩) hw_sub fun seq₂ hseq₂ ↦ ?_)
      cases hHopt ((e ⟨v, hm.1.1⟩).1 :: seq₂) (.cons hgm hseq₂) with
      | cons _ hopt_rest => exact hopt_rest

/-- Weight-preserving graph isomorphisms preserve `IsGreedyOptimal`. -/
theorem isGreedyOptimal_congr_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {w : V → ℤ} {w' : W → ℤ} (e : G ≃g H) (hw : ∀ v, w' (e v) = w v) :
    IsGreedyOptimal G w ↔ IsGreedyOptimal H w' := by
  let e' := univFinsetIso e
  constructor
  · intro hG seq hseq
    refine isOptimalPlay_of_iso e'.symm (fun y ↦ ?_) hseq hG
    have := hw (e.symm y.1)
    simpa [e', univFinsetIso] using this.symm
  · intro hH seq hseq
    exact isOptimalPlay_of_iso e' (fun x ↦ hw x.1) hseq hH

/-- A greedy move in `G` is optimal iff `w v - ggVal G w (eraseVert S v) ≥ w u - ggVal G w
(eraseVert S u)` for every feasible `u`. -/
theorem isOptimalMove_iff_forall_le {G : SimpleGraph V} {w : V → ℤ} {S : Finset V} {v : V}
    (hv : IsFeasibleMove G S v) :
    IsOptimalMove G w S v ↔
      ∀ u, IsFeasibleMove G S u →
        w u - ggVal G w (eraseVert S u) ≤ w v - ggVal G w (eraseVert S v) := by
  have hne : (feasibleFinset G S).Nonempty := ⟨v, mem_feasibleFinset.mpr hv⟩
  constructor
  · intro hopt u hu
    rw [← hopt.2]
    exact le_ggVal_of_isFeasibleMove hu
  · intro hmax
    refine ⟨hv, le_antisymm ?_ (le_ggVal_of_isFeasibleMove hv)⟩
    rw [ggVal_le_iff hne]
    exact hmax

/-- Inductive step helper for `IsGreedyOptimal`: if every greedy first move on `G` is optimal
and every subgame `deleteVert G v` after a greedy move `v` satisfies `IsGreedyOptimal`, then
`IsGreedyOptimal G w` holds. -/
theorem isGreedyOptimal_of_first_move [Finite V] {G : SimpleGraph V} {w : V → ℤ}
    (hfirst : ∀ v, IsGreedyMove G w (univFinset V) v → IsOptimalMove G w (univFinset V) v)
    (hsub : ∀ v, IsGreedyMove G w (univFinset V) v →
      IsGreedyOptimal (deleteVert G v) (fun u ↦ w u.1)) :
    IsGreedyOptimal G w := by
  intro seq hseq
  generalize hS : univFinset V = S at hseq ⊢
  cases hseq with
  | nil => exact .nil
  | @cons _ v rest hm hrest =>
    subst hS
    refine .cons (hfirst v hm) ?_
    let e : G.induce (eraseVert (univFinset V) v : Set V) ≃g
        (deleteVert G v).induce
          ((univFinset {u : V // u ≠ v} : Finset {u : V // u ≠ v}) : Set {u : V // u ≠ v}) :=
      (induceEraseUnivIso G v).trans (induceUnivFinsetIso (deleteVert G v)).symm
    exact isOptimalPlay_of_iso e (fun _ ↦ rfl) hrest (hsub v hm)

/-- Under `IsGreedyOptimal G w`, every greedy first move `v` is optimal and satisfies
`gameVal G w = w v - gameVal (deleteVert G v) (fun u ↦ w u.1)`. -/
theorem IsGreedyOptimal.gameVal_eq_of_isGreedyMove [Finite V] {G : SimpleGraph V} {w : V → ℤ}
    (hopt : IsGreedyOptimal G w) {v : V} (hv : IsGreedyMove G w (univFinset V) v) :
    gameVal G w = w v - gameVal (deleteVert G v) (fun u ↦ w u.1) := by
  obtain ⟨rest, hrest⟩ := exists_isGreedyPlay (G := G) (w := w)
    (eraseVert (univFinset V) v) hv.1.2
  have hplay := hopt (v :: rest) (.cons hv hrest)
  generalize hS : univFinset V = S at hplay
  cases hplay with
  | cons hm _ =>
    subst hS
    rw [gameVal_eq_ggVal, hm.2, ggVal_eraseVert_univ_eq_gameVal_deleteVert]

/-- Under `IsGreedyOptimal G w`, every greedy first move is an optimal move. -/
theorem IsGreedyOptimal.isOptimalMove_of_isGreedyMove [Finite V] {G : SimpleGraph V} {w : V → ℤ}
    (hopt : IsGreedyOptimal G w) {v : V} (hv : IsGreedyMove G w (univFinset V) v) :
    IsOptimalMove G w (univFinset V) v := by
  obtain ⟨rest, hrest⟩ := exists_isGreedyPlay (G := G) (w := w)
    (eraseVert (univFinset V) v) hv.1.2
  have hplay := hopt (v :: rest) (.cons hv hrest)
  generalize hS : univFinset V = S at hplay
  cases hplay with
  | cons hm _ =>
    subst hS
    exact hm

end IsomorphismInvariance

section GraphClasses

/-- The complete split graph `CS_{(p,n)}`: the graph join of a clique `K_p` on `Fin p` and an
independent set `I_n` on `Fin n`, built directly on `PaperLib`'s `SimpleGraph.CoreOps.graphJoin`.
Every vertex of the clique is adjacent to every other clique vertex and to every independent
vertex, while independent vertices are mutually non-adjacent. -/
def completeSplitGraph (p n : ℕ) : SimpleGraph (Fin p ⊕ Fin n) :=
  graphJoin (⊤ : SimpleGraph (Fin p)) (⊥ : SimpleGraph (Fin n))

/-- The graph `CS_{(2,n)}` of Section 2.1, composed of two centers `Sum.inl 0`, `Sum.inl 1`
forming a clique and `n` independent vertices `Sum.inr k` (`k : Fin n`), each adjacent to both
centers. -/
abbrev completeSplitTwo (n : ℕ) : SimpleGraph (Fin 2 ⊕ Fin n) :=
  completeSplitGraph 2 n

/-- The canonical star graph `K_{1,n}` with center `Sum.inl ()` and `n` leaves `Sum.inr k`,
built on Mathlib's `SimpleGraph.starGraph`. -/
abbrev starGraphN (n : ℕ) : SimpleGraph (Unit ⊕ Fin n) :=
  SimpleGraph.starGraph (Sum.inl ())

/-- Adjacency in `completeSplitGraph p n` between two clique vertices. -/
@[simp]
theorem completeSplitGraph_adj_inl_inl {p n : ℕ} (a b : Fin p) :
    (completeSplitGraph p n).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  simp [completeSplitGraph, graphJoin_adj_inl_inl]

/-- Adjacency in `completeSplitGraph p n` between a clique vertex and an independent vertex. -/
@[simp]
theorem completeSplitGraph_adj_inl_inr {p n : ℕ} (a : Fin p) (i : Fin n) :
    (completeSplitGraph p n).Adj (.inl a) (.inr i) := by
  exact graphJoin_adj_inl_inr (⊤ : SimpleGraph (Fin p)) (⊥ : SimpleGraph (Fin n)) a i

/-- Adjacency in `completeSplitGraph p n` between an independent vertex and a clique vertex. -/
@[simp]
theorem completeSplitGraph_adj_inr_inl {p n : ℕ} (i : Fin n) (a : Fin p) :
    (completeSplitGraph p n).Adj (.inr i) (.inl a) := by
  exact graphJoin_adj_inr_inl (⊤ : SimpleGraph (Fin p)) (⊥ : SimpleGraph (Fin n)) i a

/-- Two independent vertices in `completeSplitGraph p n` are never adjacent. -/
@[simp]
theorem not_completeSplitGraph_adj_inr_inr {p n : ℕ} (i j : Fin n) :
    ¬ (completeSplitGraph p n).Adj (.inr i) (.inr j) := by
  simp [completeSplitGraph, graphJoin_adj_inr_inr]

/-- Every complete split graph `CS_{(p,n)}` is a split graph (`SimpleGraph.IsSplit` from
`PaperLib.Combinatorics.StructuralDecomposition.Split`). -/
theorem completeSplitGraph_isSplit (p n : ℕ) : (completeSplitGraph p n).IsSplit := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨i, h⟩
    exact Sum.inl_ne_inr h.symm
  · ext x
    cases x <;> simp
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact (completeSplitGraph_adj_inl_inl a b).mpr (fun h ↦ hab (congrArg Sum.inl h))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact not_completeSplitGraph_adj_inr_inr i j

/-- `CS_{(1,n)}` is isomorphic to the star graph `K_{1,n}` (`starGraphN n`). -/
def completeSplitOneIsoStarGraphN (n : ℕ) :
    completeSplitGraph 1 n ≃g starGraphN n where
  toEquiv := Equiv.sumCongr (Equiv.equivPUnit (Fin 1)) (Equiv.refl (Fin n))
  map_rel_iff' := by
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a = b := Subsingleton.elim a b
        subst hab
        simp
      | inr j =>
        simp [SimpleGraph.starGraph_adj]
    | inr i =>
      cases y with
      | inl b =>
        simp [SimpleGraph.starGraph_adj]
      | inr j =>
        simp [SimpleGraph.starGraph_adj]

end GraphClasses

end Papers.arxiv_2608_12053
