module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geevarghese Philip, Erlend Raa Vågset,
   "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
   arXiv:2603.05406, https://arxiv.org/abs/2603.05406, DOI:
   https://doi.org/10.4230/LIPIcs.SoCG.2026.85. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05406.DiscreteMorse
public import TauCeti.Combinatorics.Digraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Problem Definitions, Order-Matching Equivalences, and 2D Erasibility Correspondence

This module formalizes the problems, structural definitions, and foundational equivalences of
Geevarghese Philip and Erlend Raa Vågset, *ETH-Tight Complexity of Optimal Morse Matching on
Bounded-Treewidth Complexes* (`arXiv:2603.05406`, SoCG 2026):

* **Problem 1**: *Optimal Morse Matching (OMM)* — both as an exact real-weighted
  optimization value `ommOpt` over `PreAbstractSimplicialComplex` and as an encoded complexity
  decision problem `OptimalMorseMatching2D` / `OptimalMorseMatching2DCoface4`.
* **Problem 4**: *Directed Feedback Vertex Set (DFVS)* — connected directly to upstream
  `Cslib.Complexity.FeedbackVertexSet` alongside the digraph predicate `IsFeedbackVertexSet`.
* **Problem 6**: *Erasibility* of two-dimensional simplicial complexes
  (including the top coface degree $\le 4$ restriction `Erasibility2DCoface4`).
* **Theorem 7 (Folklore)**: Computational and optimization equivalence between two-dimensional
  `Erasibility` and `Optimal Morse Matching` (preserving the complex and its Hasse treewidth).
* **Problem 8**: *Feedback Morse Matching (FMM)* (`fmmOpt`).
* **Problem 10 & Definition 16**:
  *Feedback Morse Order (FMO)* (`fmoOpt`).
* **Lemma 17**: Order-induced DAG property on loopless digraphs,
  together with the self-loop boundary counterexample `order_induced_dag_selfLoop_counterexample`.
* **Lemma 11 & Corollary 18**: Bijection between feedback Morse matchings and
  equivalence classes of feedback Morse orders, proving `fmmOpt_eq_fmoOpt` and
  `ommOpt_eq_fmmOpt_and_fmoOpt`.
* **Problem 12**: *Restricted Feedback Morse Order (R-FMO)* (`rfmoOpt`) on
  processed subgraphs with boundary orders and matched-vertex masks.
-/

public section

namespace Papers.arxiv_2603_05406

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Underlying undirected graphs, Hasse treewidth, and coface degree -/

section TreewidthAndCoface

variable {V ι : Type*}

/-- The underlying undirected simple graph of a digraph `D`, joining distinct vertices connected by
an arc in either direction. -/
def underlyingGraph (D : _root_.Digraph V) : SimpleGraph V :=
  SimpleGraph.fromRel D.Adj

theorem underlyingGraph_adj (D : _root_.Digraph V) (u v : V) :
    (underlyingGraph D).Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Treewidth of a digraph, measured on its underlying undirected simple graph
(`00ARXIVmain.tex:263`). -/
@[expose] noncomputable def digraphTreewidth (D : _root_.Digraph V) : ℕ :=
  (underlyingGraph D).treewidth

/-- The undirected Hasse graph of a pre-abstract simplicial complex `K`. -/
def hasseGraph (K : _root_.PreAbstractSimplicialComplex ι) :
    SimpleGraph (TauCeti.SetLike.Face K) :=
  SimpleGraph.hasse (TauCeti.SetLike.Face K)

/-- The underlying undirected graph of `hasseDigraph K` equals `hasseGraph K`. -/
theorem underlyingGraph_hasseDigraph (K : _root_.PreAbstractSimplicialComplex ι) :
    underlyingGraph (Morse.PreAbstractSimplicialComplex.hasseDigraph K) = hasseGraph K := by
  ext σ τ
  simp only [underlyingGraph, SimpleGraph.fromRel_adj,
    Morse.PreAbstractSimplicialComplex.hasseDigraph_symm_iff_hasse, hasseGraph]
  exact ⟨fun h => h.2, fun h => ⟨(SimpleGraph.hasse _).ne_of_adj h, h⟩⟩

/-- Treewidth of a simplicial complex, measured on its undirected Hasse diagram `H(K)`
(`00ARXIVmain.tex:185-187, 303`). -/
@[expose] noncomputable def complexTreewidth (K : _root_.PreAbstractSimplicialComplex ι) : ℕ :=
  (hasseGraph K).treewidth

theorem complexTreewidth_eq_treewidth_hasseGraph (K : _root_.PreAbstractSimplicialComplex ι) :
    complexTreewidth K = (hasseGraph K).treewidth :=
  rfl

theorem digraphTreewidth_hasseDigraph (K : _root_.PreAbstractSimplicialComplex ι) :
    digraphTreewidth (Morse.PreAbstractSimplicialComplex.hasseDigraph K) =
      complexTreewidth K := by
  rw [digraphTreewidth, underlyingGraph_hasseDigraph, complexTreewidth]

/-- A precomplex has coface degree at most `d` if every face has at most `d` immediate cofaces in
the Hasse diagram. -/
@[expose] def HasCofaceDegreeAtMost (K : _root_.PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∀ σ : TauCeti.SetLike.Face K, Set.ncard {τ : TauCeti.SetLike.Face K | σ ⋖ τ} ≤ d

/-- A two-dimensional precomplex has top (edge-to-triangle) coface degree at most `d` if every
1-simplex (`e.card = 2`) lies in at most `d` 2-simplices (`τ.card = 3`)
(`00ARXIVmain.tex:204, 610-615`). -/
@[expose] def HasTopCofaceDegreeAtMost (K : _root_.PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∀ e ∈ K, e.card = 2 → Set.ncard {τ : Finset ι | τ ∈ K ∧ τ.card = 3 ∧ e ⊆ τ} ≤ d

/-- On any finite-face precomplex, `HasCofaceDegreeAtMost K d` implies
`HasTopCofaceDegreeAtMost K d`. -/
theorem HasCofaceDegreeAtMost.hasTopCofaceDegreeAtMost
    {K : _root_.PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) {d : ℕ}
    (hd : HasCofaceDegreeAtMost K d) : HasTopCofaceDegreeAtMost K d := by
  intro e heK he2
  let eF : TauCeti.SetLike.Face K := ⟨e, heK⟩
  have himg : {τ : Finset ι | τ ∈ K ∧ τ.card = 3 ∧ e ⊆ τ} =
      Subtype.val '' {τ : TauCeti.SetLike.Face K | eF ⋖ τ} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨hτK, hτ3, heτ⟩
      refine ⟨τ, hτK, ?_, rfl⟩
      rw [Morse.PreAbstractSimplicialComplex.face_covBy_iff]
      have hne : e ≠ τ := fun h => by rw [h] at he2; omega
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨heτ, hne⟩, fun ρ heρ hρτ => ?_⟩
      have h1 := Finset.card_lt_card heρ
      have h2 := Finset.card_lt_card hρτ
      change e.card < ρ.card at h1
      change ρ.card < τ.card at h2
      omega
    · rintro ⟨τ₀, hτK, hcov, rfl⟩
      have hcard := Morse.PreAbstractSimplicialComplex.card_eq_add_one_of_face_covBy hcov
      change τ₀.card = e.card + 1 at hcard
      have hsub : e ⊆ τ₀ :=
        (Morse.PreAbstractSimplicialComplex.face_covBy_iff.mp hcov).lt.le
      exact ⟨hτK, by omega, hsub⟩
  rw [himg]
  have : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
  exact (Set.ncard_image_le (Set.toFinite _)).trans (hd eF)

end TreewidthAndCoface

/-! ### Vertex orderings, unmatched weights, OMM, FMM, FMO, and R-FMO -/

section OrdersAndOptimization

/-- A duplicate-free list `g : List V` is a *total order on a finite vertex set* `X : Finset V` when
its elements are precisely those of `X`. -/
@[expose] def IsVertexOrder {V : Type*} (X : Finset V) (g : List V) : Prop :=
  g.Nodup ∧ ∀ v : V, v ∈ g ↔ v ∈ X

/-- Every ordering of `X` has length `X.card`. -/
theorem IsVertexOrder.length_eq {V : Type*} {X : Finset V} {g : List V}
    (hg : IsVertexOrder X g) : g.length = X.card := by
  classical
  have hfin : g.toFinset = X := by
    ext v
    simp [hg.2]
  rw [← hfin, List.toFinset_card_of_nodup hg.1]

/-- Finite set of all vertex orderings of `X : Finset V`. -/
noncomputable def vertexOrders {V : Type*} [DecidableEq V] (X : Finset V) : Finset (List V) :=
  X.toList.permutations.toFinset

@[simp]
theorem mem_vertexOrders {V : Type*} [DecidableEq V] {X : Finset V} {g : List V} :
    g ∈ vertexOrders X ↔ IsVertexOrder X g := by
  rw [vertexOrders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hperm
    refine ⟨hperm.nodup_iff.mpr (Finset.nodup_toList X), fun v => ?_⟩
    rw [hperm.mem_iff, Finset.mem_toList]
  · rintro ⟨hnodup, hmem⟩
    refine List.perm_of_nodup_nodup_toFinset_eq hnodup (Finset.nodup_toList X) ?_
    ext v
    simp [hmem]

/-- The number of vertex orderings of `X` is at most `X.card !` (in fact equal). -/
theorem card_vertexOrders_le {V : Type*} [DecidableEq V] (X : Finset V) :
    (vertexOrders X).card ≤ X.card.factorial := by
  calc (vertexOrders X).card
      ≤ X.toList.permutations.length := List.toFinset_card_le _
    _ = X.toList.length.factorial := List.length_permutations _
    _ = X.card.factorial := by rw [Finset.length_toList]

/-- Given a digraph `G` on `V` and an ordering list `π : List V`, the subdigraph of backward arcs
`(u, v)` of `G` where `v` precedes `u` in `π`. -/
@[expose] def listBackwardArcs {V : Type*} [DecidableEq V] (G : _root_.Digraph V) (π : List V) :
    _root_.Digraph V where
  Adj u v := G.Adj u v ∧ π.idxOf v < π.idxOf u

@[simp]
theorem listBackwardArcs_adj {V : Type*} [DecidableEq V] (G : _root_.Digraph V) (π : List V)
    (u v : V) :
    (listBackwardArcs G π).Adj u v ↔ G.Adj u v ∧ π.idxOf v < π.idxOf u :=
  Iff.rfl

/-- An ordering list `π` of `W : Finset V` is a *feedback Morse order on `(W, G)`* when `π` orders
`W` without duplicates and `listBackwardArcs G π` is an arc matching of `G`. -/
@[expose] def IsSubgraphFMO {V : Type*} [DecidableEq V] (W : Finset V) (G : _root_.Digraph V)
    (π : List V) : Prop :=
  IsVertexOrder W π ∧ Morse.Digraph.IsArcMatching G (listBackwardArcs G π)

/-- Total weight of vertices in `V` that are unmatched (critical) in a subdigraph `M`. -/
noncomputable def unmatchedWeight {V : Type*} [Fintype V] (ω : V → ℝ) (M : _root_.Digraph V) : ℝ :=
  let _ : DecidablePred (Morse.Digraph.IsUnmatched M) := Classical.decPred _
  ∑ v ∈ Finset.univ.filter (fun v => Morse.Digraph.IsUnmatched M v), ω v

/-- **Problem 1 (`\label{def:omm}`, `00ARXIVmain.tex:166-171`)**: *Optimal Morse Matching (OMM)*
optimum value on a finite simplicial complex `K` with cell weights `ω : Face K → ℝ`. -/
noncomputable def ommOpt {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι)
    [Fintype (TauCeti.SetLike.Face K)] (ω : TauCeti.SetLike.Face K → ℝ) : WithTop ℝ :=
  let _ : DecidableEq (TauCeti.SetLike.Face K) := Classical.decEq _
  let _ : DecidablePred (Morse.PreAbstractSimplicialComplex.IsDiscreteGradientVectorField K) :=
    Classical.decPred _
  (Finset.univ.filter fun W : _root_.Digraph (TauCeti.SetLike.Face K) =>
    Morse.PreAbstractSimplicialComplex.IsDiscreteGradientVectorField K W).inf
    fun W => (unmatchedWeight ω W : WithTop ℝ)

/-- Every finite precomplex admits at least the empty discrete gradient vector field, so `ommOpt` is
never `⊤`. -/
theorem ommOpt_ne_top {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι)
    [Fintype (TauCeti.SetLike.Face K)] (ω : TauCeti.SetLike.Face K → ℝ) :
    ommOpt K ω ≠ ⊤ := by
  let _ : DecidableEq (TauCeti.SetLike.Face K) := Classical.decEq _
  let _ : DecidablePred (Morse.PreAbstractSimplicialComplex.IsDiscreteGradientVectorField K) :=
    Classical.decPred _
  have hle : ommOpt K ω ≤ (unmatchedWeight ω ⊥ : WithTop ℝ) := by
    unfold ommOpt
    refine Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact Morse.Digraph.IsFeedbackMorseMatching.bot_of_isAcyclic
      (Morse.PreAbstractSimplicialComplex.isAcyclic_hasseDigraph K)
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

/-- **Problem 8 (`\label{prob:feedbackmorsematching}`, `00ARXIVmain.tex:374-378`)**: *Feedback
Morse Matching (FMM)* optimum value on a finite digraph `D` with arbitrary real weights `ω : V → ℝ`
(`⊤` if no feedback Morse matching exists). -/
noncomputable def fmmOpt {V : Type*} [Fintype V] (D : _root_.Digraph V) (ω : V → ℝ) : WithTop ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (Morse.Digraph.IsFeedbackMorseMatching D) := Classical.decPred _
  (Finset.univ.filter fun M : _root_.Digraph V =>
    Morse.Digraph.IsFeedbackMorseMatching D M).inf
    fun M => (unmatchedWeight ω M : WithTop ℝ)

/-- **Problem 10 (`\label{prob:fmo}`, `00ARXIVmain.tex:409-414`) & Definition 16
(`\label{def:feedback-morse-order}`, `00ARXIVmain.tex:1181-1185`)**: *Feedback Morse Order (FMO)*
optimum value on a finite digraph `D` with weights `ω : V → ℝ` (`⊤` if infeasible). -/
noncomputable def fmoOpt {V : Type*} [Fintype V] [DecidableEq V] (D : _root_.Digraph V)
    (ω : V → ℝ) : WithTop ℝ :=
  let _ : DecidablePred (IsSubgraphFMO (Finset.univ : Finset V) D) := Classical.decPred _
  ((vertexOrders (Finset.univ : Finset V)).filter fun π =>
    IsSubgraphFMO Finset.univ D π).inf
    fun π => (unmatchedWeight ω (listBackwardArcs D π) : WithTop ℝ)

/-- A *feedback Morse pair* `(lt, M)` on `D` (`00ARXIVmain.tex:1216`): a feedback Morse order `lt`
paired with its induced feedback Morse matching `M = backwardArcs D lt`. -/
def IsFeedbackMorsePair {V : Type*} (D : _root_.Digraph V) (lt : V → V → Prop)
    (M : _root_.Digraph V) : Prop :=
  Morse.Digraph.IsFeedbackMorseOrder D lt ∧
    Morse.Digraph.IsFeedbackMorseMatching D M ∧
    M = Morse.Digraph.backwardArcs D lt

/-- **Lemma 17 (`\label{lem:order-induced-dag}`, `00ARXIVmain.tex:1191-1196`)**: on any loopless
digraph `D` and strict total order `lt` on `V`, every arc of `reverseArcs D (backwardArcs D lt)`
points strictly forward along `lt`, and `reverseArcs D (backwardArcs D lt)` is acyclic. -/
theorem order_induced_dag {V : Type*} {D : _root_.Digraph V}
    (hD : Morse.Digraph.IsLoopless D) (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    (∀ ⦃u v : V⦄, (Morse.Digraph.reverseArcs D (Morse.Digraph.backwardArcs D lt)).Adj u v →
      lt u v) ∧
      Morse.Digraph.IsAcyclic
        (Morse.Digraph.reverseArcs D (Morse.Digraph.backwardArcs D lt)) :=
  ⟨fun _ _ h => Morse.Digraph.reverseArcs_backwardArcs_lt hD h,
    Morse.Digraph.isAcyclic_reverseArcs_backwardArcs hD lt⟩

/-- **Self-loop boundary counterexample to unguarded Lemma 17 (`00ARXIVmain.tex:1191-1196`)**: if a
digraph `D` is allowed to have a self-loop `(v, v)`, the strict total order on `Unit` has empty
backward-arc set (an arc matching, hence satisfying the literal text of Definition 16), yet
reversing `backwardArcs` leaves the self-loop intact so `D_{M(π)}` is not acyclic. -/
theorem order_induced_dag_selfLoop_counterexample :
    ∃ (D : _root_.Digraph Unit) (lt : Unit → Unit → Prop),
      Morse.Digraph.IsFeedbackMorseOrder D lt ∧
      ¬ Morse.Digraph.IsAcyclic
        (Morse.Digraph.reverseArcs D (Morse.Digraph.backwardArcs D lt)) := by
  refine ⟨⊤, (· < ·), ?_, ?_⟩
  · refine ⟨inferInstance, ?_⟩
    have hbot : Morse.Digraph.backwardArcs (⊤ : _root_.Digraph Unit) (· < ·) = ⊥ := by
      ext u v
      simp
    rw [hbot]
    exact Morse.Digraph.IsArcMatching.bot ⊤
  · intro hacyc
    exact hacyc.isLoopless ()
      ((Morse.Digraph.reverseArcs_adj _ _ () ()).mpr (Or.inl ⟨trivial, by simp⟩))

/-- **Lemma 11 (`\label{lem:matching-order-equivalence-short}`, `00ARXIVmain.tex:431-436`) &
Corollary 18 (`\label{cor:matching-order-bijection}`, `00ARXIVmain.tex:1212-1221`)**: on any
loopless digraph `D`, every feedback Morse order `lt` induces a feedback Morse matching
`backwardArcs D lt` (forming a feedback Morse pair), and conversely every feedback Morse matching
`M` arises as `backwardArcs D lt` for some feedback Morse order `lt`. -/
theorem matching_order_bijection {V : Type*} {D : _root_.Digraph V}
    (hD : Morse.Digraph.IsLoopless D) :
    (∀ lt : V → V → Prop, Morse.Digraph.IsFeedbackMorseOrder D lt →
      IsFeedbackMorsePair D lt (Morse.Digraph.backwardArcs D lt)) ∧
    (∀ M : _root_.Digraph V, Morse.Digraph.IsFeedbackMorseMatching D M →
      ∃ lt : V → V → Prop, IsFeedbackMorsePair D lt M) := by
  refine ⟨fun lt hfmo => ⟨hfmo, hfmo.isFeedbackMorseMatching hD, rfl⟩, fun M hfmm => ?_⟩
  obtain ⟨lt, hfmo, heq⟩ := hfmm.exists_isFeedbackMorseOrder
  exact ⟨lt, hfmo, hfmm, heq.symm⟩

private theorem exists_vertexOrder_of_strictTotalOrder {V : Type*} [Fintype V] [DecidableEq V]
    (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    ∃ π : List V, IsVertexOrder Finset.univ π ∧
      ∀ u v : V, π.idxOf v < π.idxOf u ↔ lt v u := by
  classical
  let r : V → V → Prop := fun a b => a = b ∨ lt a b
  have _ : Std.Refl r := ⟨fun _ => Or.inl rfl⟩
  have _ : IsTrans V r := ⟨by
    rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (trans_of lt hab hbc)⟩
  have _ : Std.Antisymm r := ⟨by
    rintro a b (hab | hab) (hba | hba)
    · exact hab
    · exact hab
    · exact hba.symm
    · exact (irrefl_of lt a (trans_of lt hab hba)).elim⟩
  have _ : Std.Total r := ⟨fun a b => by
    rcases trichotomous_of lt a b with hab | rfl | hba
    · exact Or.inl (Or.inr hab)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr hba)⟩
  let π : List V := (Finset.univ : Finset V).sort r
  have hnodup : π.Nodup := (Finset.univ : Finset V).sort_nodup r
  have hmem : ∀ v : V, v ∈ π ↔ v ∈ (Finset.univ : Finset V) :=
    fun v => (Finset.univ : Finset V).mem_sort r
  have hpair : π.Pairwise r := (Finset.univ : Finset V).pairwise_sort r
  refine ⟨π, ⟨hnodup, hmem⟩, fun u v => ?_⟩
  have hu : u ∈ π := (hmem u).mpr (Finset.mem_univ u)
  have hv : v ∈ π := (hmem v).mpr (Finset.mem_univ v)
  have hu_lt : π.idxOf u < π.length := List.idxOf_lt_length_of_mem hu
  have hv_lt : π.idxOf v < π.length := List.idxOf_lt_length_of_mem hv
  constructor
  · intro hlt_idx
    have hrel : r π[π.idxOf v] π[π.idxOf u] :=
      List.Pairwise.rel_get_of_lt hpair (a := ⟨π.idxOf v, hv_lt⟩) (b := ⟨π.idxOf u, hu_lt⟩) hlt_idx
    simp only [List.getElem_idxOf] at hrel
    rcases hrel with rfl | hvu
    · omega
    · exact hvu
  · intro hvu
    by_contra hnot
    have hle_idx : π.idxOf u ≤ π.idxOf v := not_lt.mp hnot
    rcases eq_or_lt_of_le hle_idx with heq | hlt_idx
    · have huv_eq : u = v := by
        have h1 : π[π.idxOf u] = u := List.getElem_idxOf hu_lt
        have h2 : π[π.idxOf v] = v := List.getElem_idxOf hv_lt
        rw [← h1, ← h2]
        exact congrArg (fun i : Fin π.length => π[i.1])
          (Fin.ext (a := ⟨π.idxOf u, hu_lt⟩) (b := ⟨π.idxOf v, hv_lt⟩) heq)
      subst huv_eq
      exact irrefl_of lt u hvu
    · have hrel : r π[π.idxOf u] π[π.idxOf v] :=
        List.Pairwise.rel_get_of_lt hpair (a := ⟨π.idxOf u, hu_lt⟩) (b :=
          ⟨π.idxOf v, hv_lt⟩) hlt_idx
      simp only [List.getElem_idxOf] at hrel
      rcases hrel with rfl | huv
      · exact irrefl_of lt u hvu
      · exact irrefl_of lt u (trans_of lt huv hvu)

/-- Equivalence of the **FMM** and **FMO** optimization problems on loopless finite digraphs
(`00ARXIVmain.tex:447, 1241-1245`). -/
theorem fmmOpt_eq_fmoOpt {V : Type*} [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    (hD : Morse.Digraph.IsLoopless D) (ω : V → ℝ) :
    fmmOpt D ω = fmoOpt D ω := by
  classical
  unfold fmmOpt fmoOpt
  have hconv : (let _ : DecidableEq V := Classical.decEq V
      let _ : DecidablePred (Morse.Digraph.IsFeedbackMorseMatching D) := Classical.decPred _
      (Finset.univ.filter fun M : _root_.Digraph V =>
        Morse.Digraph.IsFeedbackMorseMatching D M).inf
        fun M => (unmatchedWeight ω M : WithTop ℝ)) =
      (Finset.univ.filter fun M : _root_.Digraph V =>
        Morse.Digraph.IsFeedbackMorseMatching D M).inf
        fun M => (unmatchedWeight ω M : WithTop ℝ) := by
    congr!
  rw [hconv]
  apply le_antisymm
  · refine Finset.le_inf fun π hπ => ?_
    obtain ⟨_, ⟨_, hmem⟩, hmatch⟩ := Finset.mem_filter.mp hπ
    have hinj : Function.Injective (fun v : V => π.idxOf v) := by
      intro a b hab
      change π.idxOf a = π.idxOf b at hab
      have ha : π.idxOf a < π.length :=
        List.idxOf_lt_length_of_mem ((hmem a).mpr (Finset.mem_univ a))
      have hb : π.idxOf b < π.length :=
        List.idxOf_lt_length_of_mem ((hmem b).mpr (Finset.mem_univ b))
      have h1 : π[π.idxOf a] = a := List.getElem_idxOf ha
      have h2 : π[π.idxOf b] = b := List.getElem_idxOf hb
      rw [← h1, ← h2]
      exact congrArg (fun i : Fin π.length => π[i.1])
        (Fin.ext (a := ⟨π.idxOf a, ha⟩) (b := ⟨π.idxOf b, hb⟩) hab)
    let lt : V → V → Prop := fun a b => π.idxOf a < π.idxOf b
    have hsto : IsStrictTotalOrder V lt := hinj.isStrictTotalOrder_onFun (· < ·)
    have hback_lt : Morse.Digraph.backwardArcs D lt = listBackwardArcs D π := by
      ext u v
      simp [lt]
    have hfmo : Morse.Digraph.IsFeedbackMorseOrder D lt := ⟨hsto, hback_lt ▸ hmatch⟩
    have hfmm : Morse.Digraph.IsFeedbackMorseMatching D (listBackwardArcs D π) :=
      hback_lt ▸ hfmo.isFeedbackMorseMatching hD
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfmm⟩)
  · refine Finset.le_inf fun M hM => ?_
    have hfmm : Morse.Digraph.IsFeedbackMorseMatching D M := (Finset.mem_filter.mp hM).2
    obtain ⟨lt, hfmo, rfl⟩ := hfmm.exists_isFeedbackMorseOrder
    have := hfmo.isStrictTotalOrder
    obtain ⟨π, hvo, hidx⟩ := exists_vertexOrder_of_strictTotalOrder lt
    have hback : listBackwardArcs D π = Morse.Digraph.backwardArcs D lt := by
      ext u v
      simp [hidx]
    have hπ : π ∈ (vertexOrders (Finset.univ : Finset V)).filter (IsSubgraphFMO Finset.univ D) := by
      refine Finset.mem_filter.mpr ⟨mem_vertexOrders.mpr hvo, hvo, ?_⟩
      rw [hback]
      exact hfmo.isArcMatching_backwardArcs
    rw [← hback]
    exact Finset.inf_le hπ

/-- On the directed Hasse diagram of any finite precomplex `K`, **OMM**, **FMM**, and **FMO** have
identical optimal values (`00ARXIVmain.tex:372`). -/
theorem ommOpt_eq_fmmOpt_and_fmoOpt {ι : Type*} [DecidableEq ι]
    (K : _root_.PreAbstractSimplicialComplex ι) [Fintype (TauCeti.SetLike.Face K)]
    (ω : TauCeti.SetLike.Face K → ℝ) :
    ommOpt K ω = fmmOpt (Morse.PreAbstractSimplicialComplex.hasseDigraph K) ω ∧
    ommOpt K ω = fmoOpt (Morse.PreAbstractSimplicialComplex.hasseDigraph K) ω := by
  have heq : ommOpt K ω = fmmOpt (Morse.PreAbstractSimplicialComplex.hasseDigraph K) ω := by
    unfold ommOpt fmmOpt
    rfl
  exact ⟨heq, heq.trans
    (fmmOpt_eq_fmoOpt (Morse.PreAbstractSimplicialComplex.isLoopless_hasseDigraph K) ω)⟩

/-- Consistency of a subgraph feedback Morse order `π` on `(W, G)` with a boundary state `(g, U)` on
`X ⊆ W` (`00ARXIVmain.tex:469-471, 1295-1302`):
1. `π` is a feedback Morse order on `(W, G)`;
2. restricting `π` to `X` yields `g`;
3. the vertices of `X` matched in `listBackwardArcs G π` are precisely `U`. -/
@[expose] def IsConsistentRFMO {V : Type*} [DecidableEq V] (W : Finset V) (G : _root_.Digraph V)
    (X : Finset V) (g : List V) (U : Finset V) (π : List V) : Prop :=
  IsSubgraphFMO W G π ∧
    π.filter (· ∈ X) = g ∧
    ∀ x ∈ X, x ∈ U ↔ Morse.Digraph.IsMatched (listBackwardArcs G π) x

/-- Total weight of vertices in `W \ X` that are unmatched in `listBackwardArcs G π`
(`00ARXIVmain.tex:471, 1271`). -/
@[expose] noncomputable def rfmoCost {V : Type*} [DecidableEq V] (ω : V → ℝ) (W X : Finset V)
    (G : _root_.Digraph V) (π : List V) : ℝ :=
  let _ : DecidablePred (Morse.Digraph.IsUnmatched (listBackwardArcs G π)) := Classical.decPred _
  ∑ v ∈ (W \ X).filter (fun v => Morse.Digraph.IsUnmatched (listBackwardArcs G π) v), ω v

/-- Summation formula for `rfmoCost` under any decidability instance on `IsUnmatched`. -/
theorem rfmoCost_eq_sum {V : Type*} [DecidableEq V] (ω : V → ℝ) (W X : Finset V)
    (G : _root_.Digraph V) (π : List V)
    [DecidablePred (Morse.Digraph.IsUnmatched (listBackwardArcs G π))] :
    rfmoCost ω W X G π =
      ∑ v ∈ (W \ X).filter (fun v => Morse.Digraph.IsUnmatched (listBackwardArcs G π) v),
        ω v := by
  unfold rfmoCost
  congr!

/-- **Problem 12 (`\label{prob:rfmo}`, `00ARXIVmain.tex:465-473, 1255-1304`)**: *Restricted Feedback
Morse Order (R-FMO)* optimum value on `(W, G, ω)` with boundary `(X, g, U)` (`⊤` if infeasible). -/
@[expose] noncomputable def rfmoOpt {V : Type*} [DecidableEq V] (W : Finset V)
    (G : _root_.Digraph V)
    (ω : V → ℝ) (X : Finset V) (g : List V) (U : Finset V) : WithTop ℝ :=
  let _ : DecidablePred (IsConsistentRFMO W G X g U) := Classical.decPred _
  ((vertexOrders W).filter fun π => IsConsistentRFMO W G X g U π).inf
    fun π => (rfmoCost ω W X G π : WithTop ℝ)

/-- Every consistent R-FMO order witnesses an upper bound on `rfmoOpt`. -/
theorem rfmoOpt_le_of_consistent {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V} {π : List V}
    (hπ : IsConsistentRFMO W G X g U π) :
    rfmoOpt W G ω X g U ≤ (rfmoCost ω W X G π : WithTop ℝ) := by
  classical
  unfold rfmoOpt
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨mem_vertexOrders.mpr hπ.1.1, hπ⟩)

/-- Lower-bound characterization of `rfmoOpt`: `c ≤ rfmoOpt ...` iff `c` bounds the cost of every
consistent R-FMO order. -/
theorem le_rfmoOpt_iff {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V} {c : WithTop ℝ} :
    c ≤ rfmoOpt W G ω X g U ↔
      ∀ π : List V, IsConsistentRFMO W G X g U π → c ≤ (rfmoCost ω W X G π : WithTop ℝ) := by
  classical
  unfold rfmoOpt
  rw [Finset.le_inf_iff]
  constructor
  · intro h π hπ
    exact h π (Finset.mem_filter.mpr ⟨mem_vertexOrders.mpr hπ.1.1, hπ⟩)
  · intro h π hmem
    exact h π (Finset.mem_filter.mp hmem).2

/-- When `rfmoOpt` is not `⊤`, it is attained by some consistent R-FMO order. -/
theorem exists_consistent_eq_rfmoOpt {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V}
    (hne : rfmoOpt W G ω X g U ≠ ⊤) :
    ∃ π : List V, IsConsistentRFMO W G X g U π ∧
      rfmoOpt W G ω X g U = (rfmoCost ω W X G π : WithTop ℝ) := by
  let _ : DecidablePred (IsConsistentRFMO W G X g U) := Classical.decPred _
  unfold rfmoOpt at hne ⊢
  dsimp only at hne ⊢
  set S := (vertexOrders W).filter fun π => IsConsistentRFMO W G X g U π
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hne
    exact hne rfl
  obtain ⟨π, hπ, hmin⟩ :=
    Finset.exists_mem_eq_inf S hSne (fun π => (rfmoCost ω W X G π : WithTop ℝ))
  exact ⟨π, (Finset.mem_filter.mp hπ).2, hmin⟩

/-- `rfmoOpt` equals `⊤` when no consistent R-FMO order exists. -/
theorem rfmoOpt_eq_top_of_forall_not_consistent {V : Type*} [DecidableEq V] {W X : Finset V}
    {G : _root_.Digraph V} {ω : V → ℝ} {g : List V} {U : Finset V}
    (hnone : ∀ π : List V, ¬ IsConsistentRFMO W G X g U π) :
    rfmoOpt W G ω X g U = ⊤ :=
  top_unique (le_rfmoOpt_iff.mpr fun π hπ => (hnone π hπ).elim)

/-- At an empty boundary `X = ∅`, `rfmoOpt` on `(Finset.univ, D)` coincides with the global
`fmoOpt D ω` (`00ARXIVmain.tex:475-478, 1306-1309`). -/
theorem rfmoOpt_empty_eq_fmoOpt {V : Type*} [Fintype V] [DecidableEq V]
    (D : _root_.Digraph V) (ω : V → ℝ) :
    rfmoOpt Finset.univ D ω ∅ [] ∅ = fmoOpt D ω := by
  classical
  unfold rfmoOpt fmoOpt
  refine Finset.inf_congr ?_ fun π _ => ?_
  · ext π
    simp [IsConsistentRFMO]
  · simp [rfmoCost, unmatchedWeight]

end OrdersAndOptimization

/-! ### Problem 4 (DFVS), Problem 6 (Erasibility), and Theorem 7 (Folklore Equivalence with OMM) -/

section DFVSErasibilityAndOMM

/-- **Problem 4 (`00ARXIVmain.tex:278-281`)**: A vertex set `J ⊆ V` is a *feedback vertex set* of a
digraph `D` if `D.induce Jᶜ` is acyclic. -/
@[expose] def IsFeedbackVertexSet {V : Type*} (D : _root_.Digraph V) (J : Set V) : Prop :=
  Morse.Digraph.IsAcyclic (D.induce Jᶜ)

/-- Encoded instance of **Directed Feedback Vertex Set** (re-exporting upstream
`Cslib.Complexity.FeedbackVertexSetInstance`). -/
abbrev DFVSInstance : Type := Cslib.Complexity.FeedbackVertexSetInstance

/-- Binary encoding of `DFVSInstance` (re-exporting `Cslib.Complexity.encFeedbackVertexSet`). -/
abbrev encDFVS : DFVSInstance ↪ List Bool := Cslib.Complexity.encFeedbackVertexSet

/-- **Problem 4 (`00ARXIVmain.tex:278-281`)**: **Directed Feedback Vertex Set (DFVS)** decision
language (re-exporting `Cslib.Complexity.FeedbackVertexSet`). -/
abbrev DFVS : Set DFVSInstance := Cslib.Complexity.FeedbackVertexSet

/-- Treewidth parameter of an encoded `DFVS` instance: the treewidth of the underlying undirected
graph `x.graph.induced` (`00ARXIVmain.tex:292-295`). -/
@[expose] noncomputable def dfvsTreewidth (x : DFVSInstance) : ℕ :=
  x.graph.induced.treewidth

theorem dfvsTreewidth_eq_treewidth (x : DFVSInstance) :
    dfvsTreewidth x = x.graph.induced.treewidth :=
  rfl

/-- An encoded finite simplicial complex on `ℕ`, given by a list of finite vertex lists generating
its faces (`TauCeti.PreAbstractSimplicialComplex.ofGenerators`). -/
@[ext]
structure EncodedSimplicialComplex where
  /-- Generating simplices of the complex (each read as a nonempty `Finset ℕ`). -/
  generators : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EncodedSimplicialComplex`. -/
enc_structure encSimplicialComplex : EncodedSimplicialComplex where
  generators : (encList (encList encNat))

attribute [local fun_prop] encSimplicialComplex_generators_polyTime encSimplicialComplex_mk_polyTime

/-- The `PreAbstractSimplicialComplex ℕ` generated by an `EncodedSimplicialComplex`. -/
@[expose] def EncodedSimplicialComplex.toComplex (X : EncodedSimplicialComplex) :
    _root_.PreAbstractSimplicialComplex ℕ :=
  TauCeti.PreAbstractSimplicialComplex.ofGenerators {σ | ∃ s ∈ X.generators, s.toFinset = σ}

theorem EncodedSimplicialComplex.mem_toComplex_iff (X : EncodedSimplicialComplex) (σ : Finset ℕ) :
    σ ∈ X.toComplex ↔ σ.Nonempty ∧ ∃ s ∈ X.generators, σ ⊆ s.toFinset := by
  simpa only [EncodedSimplicialComplex.toComplex, Set.mem_ofPred_eq, exists_exists_and_eq_and] using
    (TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators
      (T := {τ | ∃ s ∈ X.generators, s.toFinset = τ}) (σ := σ))

/-- Every `EncodedSimplicialComplex` generates finitely many faces. -/
theorem EncodedSimplicialComplex.finite_faces (X : EncodedSimplicialComplex) :
    X.toComplex.faces.Finite := by
  let U : Finset ℕ := (X.generators.map List.toFinset).toFinset.biUnion id
  refine U.powerset.finite_toSet.subset fun σ hσ => ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  obtain ⟨_, t, ⟨s, hs, rfl⟩, hσt⟩ :=
    TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp hσ
  refine hσt.trans ?_
  exact Finset.subset_biUnion_of_mem id (List.mem_toFinset.mpr (List.mem_map_of_mem hs))

/-- Fintype of faces of `X.toComplex`. -/
noncomputable instance (X : EncodedSimplicialComplex) :
    Fintype (TauCeti.SetLike.Face X.toComplex) := by
  have : Finite (TauCeti.SetLike.Face X.toComplex) := X.finite_faces.to_subtype
  exact Fintype.ofFinite _

/-- **Problem 6 (`\label{prob:erasibility}`, `00ARXIVmain.tex:340-344`)**: encoded instance `(K, B)`
of two-dimensional **Erasibility**. -/
@[ext]
structure ErasibilityInstance where
  /-- Input simplicial complex. -/
  complex : EncodedSimplicialComplex
  /-- Upper bound `B` on the number of deleted 2-simplices. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ErasibilityInstance`. -/
enc_structure encErasibility : ErasibilityInstance where
  complex : encSimplicialComplex,
  bound : encNat

attribute [local fun_prop] encErasibility_complex_polyTime encErasibility_bound_polyTime
  encErasibility_mk_polyTime

/-- **Problem 6**: decision set of two-dimensional **Erasibility**
instances `(K, B)` where `K` is at most two-dimensional and deleting at most `B` triangles makes `K`
erasible. -/
@[expose] def Erasibility2D : Set ErasibilityInstance :=
  {x | Morse.PreAbstractSimplicialComplex.IsTwoDim x.complex.toComplex ∧
    ∃ S : Finset (Finset ℕ),
      (∀ τ ∈ S, τ ∈ x.complex.toComplex ∧ τ.card = 3) ∧
      S.card ≤ x.bound ∧
      Morse.PreAbstractSimplicialComplex.IsErasible
        (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          x.complex.toComplex (S : Set (Finset ℕ)))}

theorem mem_erasibility2D_iff (x : ErasibilityInstance) :
    x ∈ Erasibility2D ↔
      Morse.PreAbstractSimplicialComplex.IsTwoDim x.complex.toComplex ∧
      ∃ S : Finset (Finset ℕ),
        (∀ τ ∈ S, τ ∈ x.complex.toComplex ∧ τ.card = 3) ∧
        S.card ≤ x.bound ∧
        Morse.PreAbstractSimplicialComplex.IsErasible
          (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
            x.complex.toComplex (S : Set (Finset ℕ))) :=
  Iff.rfl

/-- Restriction of `Erasibility2D` to two-dimensional complexes of top coface degree at most 4
(`00ARXIVmain.tex:204, 610-615`). -/
@[expose] def Erasibility2DCoface4 : Set ErasibilityInstance :=
  {x | x ∈ Erasibility2D ∧ HasTopCofaceDegreeAtMost x.complex.toComplex 4}

/-- Treewidth parameter of an `ErasibilityInstance`, measured on the Hasse diagram `H(K)`. -/
@[expose] noncomputable def erasibilityTreewidth (x : ErasibilityInstance) : ℕ :=
  complexTreewidth x.complex.toComplex

theorem erasibilityTreewidth_eq_complexTreewidth (x : ErasibilityInstance) :
    erasibilityTreewidth x = complexTreewidth x.complex.toComplex :=
  rfl

/-- Encoded decision instance `(K, cardWeights, bound)` of nonnegative-weighted **Optimal Morse
Matching (OMM)** (`Problem 1`, `00ARXIVmain.tex:166-171`). -/
@[ext]
structure OMMDecisionInstance where
  /-- Input simplicial complex. -/
  complex : EncodedSimplicialComplex
  /-- Nonnegative integer weight assigned by face cardinality `|σ|` (`0` out of bounds). -/
  cardWeights : List ℕ
  /-- Upper bound on total critical-cell weight. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `OMMDecisionInstance`. -/
enc_structure encOMMDecision : OMMDecisionInstance where
  complex : encSimplicialComplex,
  cardWeights : (encList encNat),
  bound : encNat

attribute [local fun_prop] encOMMDecision_complex_polyTime encOMMDecision_cardWeights_polyTime
  encOMMDecision_bound_polyTime encOMMDecision_mk_polyTime

/-- Induced nonnegative real weight function on `Face x.complex.toComplex`. -/
def OMMDecisionInstance.weight (x : OMMDecisionInstance)
    (σ : TauCeti.SetLike.Face x.complex.toComplex) : ℝ :=
  (x.cardWeights.getD σ.1.card 0 : ℝ)

theorem OMMDecisionInstance.weight_nonneg (x : OMMDecisionInstance)
    (σ : TauCeti.SetLike.Face x.complex.toComplex) : 0 ≤ x.weight σ :=
  Nat.cast_nonneg _

/-- Decision language for two-dimensional **Optimal Morse Matching** (`Problem 1`): `K` is at most
two-dimensional and admits a discrete gradient vector field of total unmatched weight `≤ bound`. -/
@[expose] def OptimalMorseMatching2D : Set OMMDecisionInstance :=
  {x | Morse.PreAbstractSimplicialComplex.IsTwoDim x.complex.toComplex ∧
    ommOpt x.complex.toComplex x.weight ≤ (x.bound : WithTop ℝ)}

/-- Restriction of `OptimalMorseMatching2D` to top coface degree at most 4. -/
@[expose] def OptimalMorseMatching2DCoface4 : Set OMMDecisionInstance :=
  {x | x ∈ OptimalMorseMatching2D ∧ HasTopCofaceDegreeAtMost x.complex.toComplex 4}

/-- Treewidth parameter of an `OMMDecisionInstance`, measured on the Hasse diagram `H(K)`. -/
@[expose] noncomputable def ommTreewidth (x : OMMDecisionInstance) : ℕ :=
  complexTreewidth x.complex.toComplex

/-- Canonical polynomial-time reduction from `Erasibility` to `OMM` (`[0, 0, 0, 1]` assigns weight
`1` to 2-simplices of cardinality `3` and `0` to vertices and edges, keeping the complex and bound
unchanged). -/
@[expose] def erasibilityToOMM (x : ErasibilityInstance) : OMMDecisionInstance :=
  ⟨x.complex, [0, 0, 0, 1], x.bound⟩

theorem computableInPolyTime_erasibilityToOMM :
    ComputableInPolyTime erasibilityToOMM encErasibility encOMMDecision := by
  unfold erasibilityToOMM
  fun_prop

theorem ommTreewidth_erasibilityToOMM (x : ErasibilityInstance) :
    ommTreewidth (erasibilityToOMM x) = erasibilityTreewidth x := by
  unfold ommTreewidth erasibilityTreewidth erasibilityToOMM
  rfl

/-- **Theorem 7 (`00ARXIVmain.tex:346-349`, Folklore — Erasibility ↔ Optimal Morse Matching)**:
`erasibilityToOMM` is a polynomial-time, complex-preserving, treewidth-preserving equivalence
between `Erasibility2D` (and `Erasibility2DCoface4`) and `OptimalMorseMatching2D` (and
`OptimalMorseMatching2DCoface4`). -/
theorem erasibilityToOMM_mem_iff (x : ErasibilityInstance) :
    erasibilityToOMM x ∈ OptimalMorseMatching2D ↔ x ∈ Erasibility2D := by
  classical
  dsimp only [OptimalMorseMatching2D, Erasibility2D, erasibilityToOMM, Set.mem_ofPred_eq]
  refine and_congr_right fun hK2 => ?_
  rw [Morse.PreAbstractSimplicialComplex.exists_erasible_card_le_iff_exists_gradient_card_le
    hK2 x.bound]
  let F := TauCeti.SetLike.Face x.complex.toComplex
  have hweight : ∀ W : _root_.Digraph F,
      unmatchedWeight (OMMDecisionInstance.weight ⟨x.complex, [0, 0, 0, 1], x.bound⟩) W =
        ((Finset.univ.filter fun τ : F =>
          Morse.Digraph.IsUnmatched W τ ∧ τ.1.card = 3).card : ℝ) := by
    intro W
    unfold unmatchedWeight OMMDecisionInstance.weight
    let S₁ := Finset.univ.filter fun v : F => Morse.Digraph.IsUnmatched W v
    have hitem : ∀ v ∈ S₁, (([0, 0, 0, 1] : List ℕ).getD v.1.card 0 : ℝ) =
        if v.1.card = 3 then (1 : ℝ) else 0 := by
      intro v _
      have hle3 : v.1.card ≤ 3 := hK2 v.1 v.2
      interval_cases v.1.card <;> simp
    rw [Finset.sum_congr rfl hitem, Finset.sum_boole]
    dsimp only [S₁]
    rw [Finset.filter_filter]
  constructor
  · intro hle
    unfold ommOpt at hle
    let _ : DecidableEq F := Classical.decEq F
    let _ : DecidablePred
        (Morse.PreAbstractSimplicialComplex.IsDiscreteGradientVectorField x.complex.toComplex) :=
      Classical.decPred _
    let Gset := Finset.univ.filter fun W : _root_.Digraph F =>
      Morse.PreAbstractSimplicialComplex.IsDiscreteGradientVectorField x.complex.toComplex W
    have hGne : Gset.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Morse.Digraph.IsFeedbackMorseMatching.bot_of_isAcyclic
        (Morse.PreAbstractSimplicialComplex.isAcyclic_hasseDigraph _)⟩⟩
    obtain ⟨W, hWG, hWmin⟩ := Finset.exists_mem_eq_inf Gset hGne
      fun W => (unmatchedWeight
        (OMMDecisionInstance.weight ⟨x.complex, [0, 0, 0, 1], x.bound⟩) W : WithTop ℝ)
    have hWle : (unmatchedWeight
        (OMMDecisionInstance.weight ⟨x.complex, [0, 0, 0, 1], x.bound⟩) W : WithTop ℝ) ≤
        ((x.bound : ℝ) : WithTop ℝ) := by
      exact hWmin ▸ hle
    rw [hweight W, WithTop.coe_le_coe] at hWle
    have hcard : (Finset.univ.filter fun τ : F =>
        Morse.Digraph.IsUnmatched W τ ∧ τ.1.card = 3).card ≤ x.bound := by
      exact_mod_cast hWle
    exact ⟨W, (Finset.mem_filter.mp hWG).2,
      Finset.univ.filter fun τ : F => Morse.Digraph.IsUnmatched W τ ∧ τ.1.card = 3,
      hcard, fun τ hτ3 hun => Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hun, hτ3⟩⟩
  · rintro ⟨W, hgrad, U, hUcard, hunm⟩
    unfold ommOpt
    let _ : DecidableEq F := Classical.decEq F
    let _ : DecidablePred
        (Morse.PreAbstractSimplicialComplex.IsDiscreteGradientVectorField x.complex.toComplex) :=
      Classical.decPred _
    refine (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ W, hgrad⟩)).trans ?_
    change ((unmatchedWeight
      (OMMDecisionInstance.weight ⟨x.complex, [0, 0, 0, 1], x.bound⟩) W : ℝ) : WithTop ℝ) ≤
      ((x.bound : ℝ) : WithTop ℝ)
    rw [hweight W, WithTop.coe_le_coe]
    have hsub : (Finset.univ.filter fun τ : F =>
        Morse.Digraph.IsUnmatched W τ ∧ τ.1.card = 3) ⊆ U := by
      intro τ hτ
      obtain ⟨_, hun, hτ3⟩ := Finset.mem_filter.mp hτ
      exact hunm τ hτ3 hun
    exact_mod_cast (Finset.card_le_card hsub).trans hUcard

theorem erasibilityToOMM_mem_coface4_iff (x : ErasibilityInstance) :
    erasibilityToOMM x ∈ OptimalMorseMatching2DCoface4 ↔ x ∈ Erasibility2DCoface4 :=
  and_congr (erasibilityToOMM_mem_iff x) Iff.rfl

end DFVSErasibilityAndOMM

end Papers.arxiv_2603_05406
