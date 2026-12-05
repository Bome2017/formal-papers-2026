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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic

/-!
# Discrete Morse theory, feedback Morse matchings, and two-dimensional erasibility

Forman's discrete Morse theory represents cellular collapses on a complex by acyclic matchings in
its directed Hasse diagram. More generally, on an arbitrary loopless digraph `D`, an arc matching
`M ≤ D` is a *feedback Morse matching* when reversing the arcs of `M` produces an acyclic digraph,
and a strict total order on the vertices is a *feedback Morse order* when its set of backward arcs
is an arc matching.

This file develops the bijection between feedback Morse matchings and equivalence classes of
feedback Morse orders on loopless digraphs, specializes the theory to discrete gradient vector
fields on `PreAbstractSimplicialComplex`, proves Forman's dimension-pair localization of directed
cycles in reversed Hasse diagrams, establishes the pushout stability of simplicial collapses, and
proves the equivalence between two-dimensional erasibility (collapsing to a complex of dimension at
most one after deleting triangles) and discrete gradient vector fields with bounded critical
two-simplices.

## Main definitions

* `Morse.Digraph.IsLoopless`, `Morse.Digraph.IsAcyclic`: looplessness and acyclicity of a digraph
  via irreflexivity of `Relation.TransGen`.
* `Morse.Digraph.IsArcMatching`, `Morse.Digraph.IsMatched`, `Morse.Digraph.IsUnmatched`:
  vertex-disjoint arc matchings and matched/unmatched (critical) vertices.
* `Morse.Digraph.reverseArcs`: the digraph obtained by reversing the arcs of a subdigraph.
* `Morse.Digraph.IsFeedbackMorseMatching`: arc matchings whose reversal yields an acyclic digraph.
* `Morse.Digraph.backwardArcs`, `Morse.Digraph.IsFeedbackMorseOrder`: backward arcs of a vertex
  order and feedback Morse orders.
* `Morse.PreAbstractSimplicialComplex.hasseDigraph`: the directed Hasse diagram oriented from
  immediate faces to cofaces (`σ ⋖ τ`).
* `Morse.PreAbstractSimplicialComplex.IsDiscreteVectorField`,
  `Morse.PreAbstractSimplicialComplex.IsDiscreteGradientVectorField`: discrete vector fields and
  discrete gradient vector fields on precomplexes.
* `Morse.PreAbstractSimplicialComplex.IsTwoDim`,
  `Morse.PreAbstractSimplicialComplex.IsErasible`,
  `Morse.PreAbstractSimplicialComplex.deleteTwoSimplices`: two-dimensional precomplexes,
  erasibility to dimension at most one, and deletion of triangles.

## Main results

* `Morse.Digraph.isAcyclic_reverseArcs_backwardArcs`: reversing the backward arcs of any strict
  total order on a loopless digraph yields an acyclic digraph.
* `Morse.Digraph.IsFeedbackMorseOrder.isFeedbackMorseMatching` and
  `Morse.Digraph.IsFeedbackMorseMatching.exists_isFeedbackMorseOrder`: every feedback Morse order
  on a loopless digraph induces a feedback Morse matching, and every feedback Morse matching
  arises as `backwardArcs D lt` for some feedback Morse order `lt`.
* `Morse.PreAbstractSimplicialComplex.exists_alternating_cycle_of_not_isAcyclic`: every directed
  cycle in the reversed Hasse diagram of a discrete vector field restricts to a single consecutive
  dimension pair `(p, p + 1)`.
* `Morse.PreAbstractSimplicialComplex.CollapsesTo.sup_right`: pushout stability of simplicial
  collapses along a subcomplex untouched by the collapse.
* `Morse.PreAbstractSimplicialComplex.not_isErasible_of_twoCore`: nonempty triangle two-cores
  obstruct erasibility.
* `Morse.PreAbstractSimplicialComplex.isErasible_deleteTwoSimplices_iff_exists_gradient` and
  `Morse.PreAbstractSimplicialComplex.exists_erasible_card_le_iff_exists_gradient_card_le`:
  two-dimensional erasibility after deleting at most `B` triangles is equivalent to admitting a
  discrete gradient vector field with at most `B` critical two-simplices.

## References

* R. Forman, *Morse theory for cell complexes*, Adv. Math. **134** (1998), 90–145,
  doi:10.1006/aima.1997.1650.
* M. Joswig and M. E. Pfetsch, *Computing optimal Morse matchings*, SIAM J. Discrete Math. **20**
  (2006), 11–25, doi:10.1137/S0895480104445885.
* N. A. Scoville, *Discrete Morse Theory*, Student Mathematical Library **90**, American
  Mathematical Society, 2019, ISBN 978-1-4704-5276-6.
* D. N. Kozlov, *Organized Collapse: An Introduction to Discrete Morse Theory*, Graduate Studies in
  Mathematics **207**, American Mathematical Society, 2020, ISBN 978-1-4704-5701-3.
-/

public section

namespace Papers.arxiv_2603_05406

namespace Morse

namespace Digraph

universe u
variable {V : Type u}

/-- A digraph is loopless when no vertex has a self-loop. -/
@[expose] def IsLoopless (D : _root_.Digraph V) : Prop :=
  ∀ v : V, ¬ D.Adj v v

/-- A digraph is acyclic when its adjacency relation admits no nonempty closed directed walk. -/
@[expose] def IsAcyclic (D : _root_.Digraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen D.Adj v v

/-- Every acyclic digraph is loopless. -/
theorem IsAcyclic.isLoopless {D : _root_.Digraph V} (h : IsAcyclic D) : IsLoopless D :=
  fun v hvv => h v (.single hvv)

/-- Acyclicity is downward closed with respect to spanning subdigraphs. -/
theorem IsAcyclic.mono {D₁ D₂ : _root_.Digraph V} (hle : D₁ ≤ D₂) (h : IsAcyclic D₂) :
    IsAcyclic D₁ := by
  have hwalk : ∀ {a b : V}, Relation.TransGen D₁.Adj a b → Relation.TransGen D₂.Adj a b := by
    intro a b hab
    induction hab with
    | single hr => exact .single (hle hr)
    | tail _ hbc ih => exact ih.tail (hle hbc)
  exact fun v hvv => h v (hwalk hvv)

private theorem transGen_of_step_lt {D : _root_.Digraph V} {lt : V → V → Prop} [IsTrans V lt]
    (hstep : ∀ ⦃u v : V⦄, D.Adj u v → lt u v) {u v : V}
    (hp : Relation.TransGen D.Adj u v) : lt u v := by
  induction hp with
  | single hab => exact hstep hab
  | tail _ hbc ih => exact trans_of lt ih (hstep hbc)

/-- A digraph whose arcs strictly increase a strict order is acyclic. -/
theorem isAcyclic_of_strictOrder {D : _root_.Digraph V} {lt : V → V → Prop} [IsStrictOrder V lt]
    (hstep : ∀ ⦃u v : V⦄, D.Adj u v → lt u v) : IsAcyclic D :=
  fun v hvv => irrefl_of lt v (transGen_of_step_lt hstep hvv)

/-- A digraph whose arcs strictly increase a preorder-valued potential function is acyclic. -/
theorem isAcyclic_of_strictMono {D : _root_.Digraph V} {α : Type*} [Preorder α] {f : V → α}
    (hf : ∀ ⦃u v : V⦄, D.Adj u v → f u < f v) : IsAcyclic D :=
  isAcyclic_of_strictOrder (lt := fun u v => f u < f v) hf

/-- An arc matching of `D` is a loopless subdigraph `M ≤ D` in which every vertex has total degree
(in-degree plus out-degree) at most one. -/
structure IsArcMatching (D M : _root_.Digraph V) : Prop where
  /-- Every matched arc belongs to the ambient digraph. -/
  le : M ≤ D
  /-- Every vertex is the tail of at most one matched arc. -/
  out_unique : ∀ ⦃u v₁ v₂ : V⦄, M.Adj u v₁ → M.Adj u v₂ → v₁ = v₂
  /-- Every vertex is the head of at most one matched arc. -/
  in_unique : ∀ ⦃u₁ u₂ v : V⦄, M.Adj u₁ v → M.Adj u₂ v → u₁ = u₂
  /-- No vertex is simultaneously the head of one matched arc and the tail of another. -/
  no_consecutive : ∀ ⦃u v w : V⦄, M.Adj u v → ¬ M.Adj v w

/-- Every arc matching is loopless. -/
theorem IsArcMatching.isLoopless {D M : _root_.Digraph V} (h : IsArcMatching D M) :
    IsLoopless M :=
  fun _ hvv => h.no_consecutive hvv hvv

/-- The empty digraph is an arc matching of every digraph. -/
theorem IsArcMatching.bot (D : _root_.Digraph V) : IsArcMatching D ⊥ :=
  { le := bot_le
    out_unique := fun _ _ _ h _ => h.elim
    in_unique := fun _ _ _ h _ => h.elim
    no_consecutive := fun _ _ _ h _ => h.elim }

/-- A vertex is matched in `M` if it is incident to an outgoing or incoming arc of `M`. -/
@[expose] def IsMatched (M : _root_.Digraph V) (v : V) : Prop :=
  (∃ w : V, M.Adj v w) ∨ (∃ u : V, M.Adj u v)

/-- Characterization of matched vertices via incident outgoing or incoming arcs. -/
theorem isMatched_iff (M : _root_.Digraph V) (v : V) :
    IsMatched M v ↔ (∃ w : V, M.Adj v w) ∨ (∃ u : V, M.Adj u v) :=
  Iff.rfl

/-- A vertex is unmatched (critical) in `M` if it is incident to no arc of `M`. -/
@[expose] def IsUnmatched (M : _root_.Digraph V) (v : V) : Prop :=
  ¬ IsMatched M v

/-- Characterization of unmatched vertices as the negation of `IsMatched`. -/
theorem isUnmatched_iff_not_isMatched (M : _root_.Digraph V) (v : V) :
    IsUnmatched M v ↔ ¬ IsMatched M v :=
  Iff.rfl

/-- In an arc matching, no vertex has both an outgoing and an incoming matched arc. -/
theorem IsArcMatching.not_out_and_in {D M : _root_.Digraph V} (h : IsArcMatching D M) {v : V} :
    ¬ ((∃ w, M.Adj v w) ∧ (∃ u, M.Adj u v)) := by
  rintro ⟨⟨w, hvw⟩, ⟨u, huv⟩⟩
  exact h.no_consecutive huv hvw

/-- The digraph `reverseArcs D M` obtained from `D` by deleting all arcs of `M` in their forward
orientation and inserting their reversals. -/
def reverseArcs (D M : _root_.Digraph V) : _root_.Digraph V where
  Adj u v := (D.Adj u v ∧ ¬ M.Adj u v) ∨ M.Adj v u

@[simp]
theorem reverseArcs_adj (D M : _root_.Digraph V) (u v : V) :
    (reverseArcs D M).Adj u v ↔ (D.Adj u v ∧ ¬ M.Adj u v) ∨ M.Adj v u :=
  Iff.rfl

@[simp]
theorem reverseArcs_bot (D : _root_.Digraph V) : reverseArcs D ⊥ = D := by
  ext u v
  simp [reverseArcs]

/-- A feedback Morse matching of `D` is an arc matching `M` of `D` such that `reverseArcs D M` is
acyclic. -/
structure IsFeedbackMorseMatching (D M : _root_.Digraph V) : Prop where
  /-- The reversed arcs form a vertex-disjoint arc matching of `D`. -/
  isArcMatching : IsArcMatching D M
  /-- Reversing `M` destroys all directed cycles of `D`. -/
  isAcyclic_reverseArcs : IsAcyclic (reverseArcs D M)

/-- Only loopless digraphs admit feedback Morse matchings, since self-loops cannot belong to an arc
matching and therefore survive in `reverseArcs D M`. -/
theorem IsFeedbackMorseMatching.isLoopless {D M : _root_.Digraph V}
    (h : IsFeedbackMorseMatching D M) : IsLoopless D :=
  fun v hvv => h.isAcyclic_reverseArcs.isLoopless v (Or.inl ⟨hvv, h.isArcMatching.isLoopless v⟩)

/-- On an acyclic digraph, the empty matching is a feedback Morse matching. -/
theorem IsFeedbackMorseMatching.bot_of_isAcyclic {D : _root_.Digraph V} (hD : IsAcyclic D) :
    IsFeedbackMorseMatching D ⊥ :=
  { isArcMatching := .bot D
    isAcyclic_reverseArcs := by simpa using hD }

/-- The subdigraph of `D` consisting of all arcs `(u, v)` of `D` that go backward (`lt v u`) with
respect to a binary relation `lt` on `V`. -/
def backwardArcs (D : _root_.Digraph V) (lt : V → V → Prop) : _root_.Digraph V where
  Adj u v := D.Adj u v ∧ lt v u

@[simp]
theorem backwardArcs_adj (D : _root_.Digraph V) (lt : V → V → Prop) (u v : V) :
    (backwardArcs D lt).Adj u v ↔ D.Adj u v ∧ lt v u :=
  Iff.rfl

/-- Every backward-arc subdigraph is a spanning subdigraph of `D`. -/
theorem backwardArcs_le (D : _root_.Digraph V) (lt : V → V → Prop) : backwardArcs D lt ≤ D :=
  fun _ _ h => h.1

/-- A strict total order `lt` on `V` is a feedback Morse order of `D` if its backward arcs form an
arc matching of `D`. -/
structure IsFeedbackMorseOrder (D : _root_.Digraph V) (lt : V → V → Prop) : Prop where
  /-- The relation `lt` is a strict total order on `V`. -/
  isStrictTotalOrder : IsStrictTotalOrder V lt
  /-- The backward arcs of `D` with respect to `lt` form an arc matching. -/
  isArcMatching_backwardArcs : IsArcMatching D (backwardArcs D lt)

/-- On a loopless digraph, every arc of `reverseArcs D (backwardArcs D lt)` goes strictly forward
along `lt`. -/
theorem reverseArcs_backwardArcs_lt {D : _root_.Digraph V} (hD : IsLoopless D)
    {lt : V → V → Prop} [IsStrictTotalOrder V lt] {u v : V}
    (h : (reverseArcs D (backwardArcs D lt)).Adj u v) : lt u v := by
  rcases h with ⟨huv, hnot⟩ | ⟨_, hlt⟩
  · rcases trichotomous_of lt u v with hlt | rfl | hgt
    · exact hlt
    · exact (hD u huv).elim
    · exact (hnot ⟨huv, hgt⟩).elim
  · exact hlt

/-- On a loopless digraph, reversing the backward arcs of any strict total order yields an acyclic
digraph. -/
theorem isAcyclic_reverseArcs_backwardArcs {D : _root_.Digraph V} (hD : IsLoopless D)
    (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    IsAcyclic (reverseArcs D (backwardArcs D lt)) :=
  isAcyclic_of_strictOrder fun _ _ h => reverseArcs_backwardArcs_lt hD h

/-- Every feedback Morse order on a loopless digraph induces a feedback Morse matching via its
backward arcs. -/
theorem IsFeedbackMorseOrder.isFeedbackMorseMatching {D : _root_.Digraph V} (hD : IsLoopless D)
    {lt : V → V → Prop} (h : IsFeedbackMorseOrder D lt) :
    IsFeedbackMorseMatching D (backwardArcs D lt) := by
  have := h.isStrictTotalOrder
  exact ⟨h.isArcMatching_backwardArcs, isAcyclic_reverseArcs_backwardArcs hD lt⟩

/-- Szpilrajn topological sorting for arbitrary acyclic digraphs: every acyclic digraph admits a
strict total order along which all arcs strictly increase. -/
theorem exists_strictTotalOrder_of_isAcyclic {H : _root_.Digraph V} (hH : IsAcyclic H) :
    ∃ lt : V → V → Prop, IsStrictTotalOrder V lt ∧ ∀ ⦃u v : V⦄, H.Adj u v → lt u v := by
  let _ : PartialOrder V :=
    { le := Relation.ReflTransGen H.Adj
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ => Relation.ReflTransGen.trans
      le_antisymm := fun a b hab hba => by
        rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, hcb⟩
        · rfl
        · exact (hH a (Relation.TransGen.head'_iff.mpr ⟨c, hac, hcb.trans hba⟩)).elim }
  let f : V → LinearExtension V := toLinearExtension
  have hf : Function.Injective f := fun _ _ h => h
  refine ⟨fun a b => f a < f b, hf.isStrictTotalOrder_onFun (· < ·), fun u v huv => ?_⟩
  have hle : (u : V) ≤ v := Relation.ReflTransGen.single huv
  have hne : u ≠ v := by
    rintro rfl
    exact hH.isLoopless u huv
  exact lt_of_le_of_ne (toLinearExtension.monotone hle) hne

/-- If a strict order `lt` is a topological extension of `reverseArcs D M` for an arc matching `M`,
then `backwardArcs D lt` coincides identically with `M`. -/
theorem backwardArcs_eq_of_reverseArcs_lt {D M : _root_.Digraph V} {lt : V → V → Prop}
    [IsStrictOrder V lt] (hstep : ∀ ⦃u v : V⦄, (reverseArcs D M).Adj u v → lt u v)
    (hMD : M ≤ D) : backwardArcs D lt = M := by
  ext u v
  simp only [backwardArcs_adj]
  constructor
  · rintro ⟨huv, hvu_lt⟩
    by_contra hnotM
    have huv_lt : lt u v := hstep (Or.inl ⟨huv, hnotM⟩)
    exact irrefl_of lt u (trans_of lt huv_lt hvu_lt)
  · intro hM
    exact ⟨hMD hM, hstep (Or.inr hM)⟩

/-- Every feedback Morse matching `M` on `D` arises as `backwardArcs D lt` for some feedback Morse
order `lt` on `V`. -/
theorem IsFeedbackMorseMatching.exists_isFeedbackMorseOrder {D M : _root_.Digraph V}
    (h : IsFeedbackMorseMatching D M) :
    ∃ lt : V → V → Prop, IsFeedbackMorseOrder D lt ∧ backwardArcs D lt = M := by
  obtain ⟨lt, hsto, hstep⟩ := exists_strictTotalOrder_of_isAcyclic h.isAcyclic_reverseArcs
  have := hsto
  have heq : backwardArcs D lt = M := backwardArcs_eq_of_reverseArcs_lt hstep h.isArcMatching.le
  refine ⟨lt, ⟨hsto, ?_⟩, heq⟩
  rw [heq]
  exact h.isArcMatching

/-- On a loopless digraph, a subdigraph `M` is a feedback Morse matching if and only if it equals
`backwardArcs D lt` for some feedback Morse order `lt`. -/
theorem isFeedbackMorseMatching_iff_exists_isFeedbackMorseOrder {D M : _root_.Digraph V}
    (hD : IsLoopless D) :
    IsFeedbackMorseMatching D M ↔
      ∃ lt : V → V → Prop, IsFeedbackMorseOrder D lt ∧ backwardArcs D lt = M := by
  refine ⟨IsFeedbackMorseMatching.exists_isFeedbackMorseOrder, ?_⟩
  rintro ⟨lt, hfmo, rfl⟩
  exact hfmo.isFeedbackMorseMatching hD

end Digraph

namespace PreAbstractSimplicialComplex

universe u
variable {ι : Type u}

/-- In a pre-abstract simplicial complex, the covering relation in the face poset agrees with the
finset covering relation on underlying vertex sets. -/
theorem face_covBy_iff {K : _root_.PreAbstractSimplicialComplex ι}
    {σ τ : TauCeti.SetLike.Face K} : σ ⋖ τ ↔ (σ.1 : Finset ι) ⋖ τ.1 := by
  constructor
  · rintro ⟨hss, hcov⟩
    refine ⟨Subtype.coe_lt_coe.mpr hss, fun ω hσω hωτ => ?_⟩
    have hωK : ω ∈ K :=
      (K.isRelLowerSet_faces τ.2).2 hωτ.le ((K.isRelLowerSet_faces σ.2).1.mono hσω.le)
    exact hcov (c := ⟨ω, hωK⟩) (Subtype.coe_lt_coe.mp hσω) (Subtype.coe_lt_coe.mp hωτ)
  · rintro ⟨hss, hcov⟩
    exact ⟨Subtype.coe_lt_coe.mp hss,
      fun ω hσω hωτ => hcov (Subtype.coe_lt_coe.mpr hσω) (Subtype.coe_lt_coe.mpr hωτ)⟩

/-- Every cover relation in the face poset increases vertex cardinality by exactly one. -/
theorem card_eq_add_one_of_face_covBy {K : _root_.PreAbstractSimplicialComplex ι}
    {σ τ : TauCeti.SetLike.Face K} (h : σ ⋖ τ) : τ.1.card = σ.1.card + 1 := by
  classical
  obtain ⟨a, ha, hins⟩ := Finset.covBy_iff_exists_insert.mp (face_covBy_iff.mp h)
  rw [← hins]
  exact Finset.card_insert_of_notMem ha

/-- The directed Hasse diagram of a pre-abstract simplicial complex `K`, with one vertex per face
and an arc `σ → τ` whenever `σ` is an immediate face of `τ` (`σ ⋖ τ`). -/
def hasseDigraph (K : _root_.PreAbstractSimplicialComplex ι) :
    _root_.Digraph (TauCeti.SetLike.Face K) where
  Adj σ τ := σ ⋖ τ

@[simp]
theorem hasseDigraph_adj (K : _root_.PreAbstractSimplicialComplex ι)
    (σ τ : TauCeti.SetLike.Face K) : (hasseDigraph K).Adj σ τ ↔ σ ⋖ τ :=
  Iff.rfl

/-- The directed Hasse diagram of a precomplex is acyclic, as face cardinality increases along
every arc. -/
theorem isAcyclic_hasseDigraph (K : _root_.PreAbstractSimplicialComplex ι) :
    Digraph.IsAcyclic (hasseDigraph K) :=
  Digraph.isAcyclic_of_strictMono (f := fun σ : TauCeti.SetLike.Face K => σ.1.card) fun _ _ h => by
    have hcard := card_eq_add_one_of_face_covBy h
    omega

/-- The directed Hasse diagram of a precomplex is loopless. -/
theorem isLoopless_hasseDigraph (K : _root_.PreAbstractSimplicialComplex ι) :
    Digraph.IsLoopless (hasseDigraph K) :=
  (isAcyclic_hasseDigraph K).isLoopless

/-- Symmetrizing `hasseDigraph K` recovers Mathlib's undirected Hasse graph `SimpleGraph.hasse`. -/
theorem hasseDigraph_symm_iff_hasse (K : _root_.PreAbstractSimplicialComplex ι)
    (σ τ : TauCeti.SetLike.Face K) :
    ((hasseDigraph K).Adj σ τ ∨ (hasseDigraph K).Adj τ σ) ↔
      (SimpleGraph.hasse (TauCeti.SetLike.Face K)).Adj σ τ :=
  Iff.rfl

/-- A discrete vector field on `K` is an arc matching on `hasseDigraph K`. -/
abbrev IsDiscreteVectorField (K : _root_.PreAbstractSimplicialComplex ι)
    (W : _root_.Digraph (TauCeti.SetLike.Face K)) : Prop :=
  Digraph.IsArcMatching (hasseDigraph K) W

/-- A discrete gradient vector field on `K` is a feedback Morse matching on `hasseDigraph K`. -/
abbrev IsDiscreteGradientVectorField (K : _root_.PreAbstractSimplicialComplex ι)
    (W : _root_.Digraph (TauCeti.SetLike.Face K)) : Prop :=
  Digraph.IsFeedbackMorseMatching (hasseDigraph K) W

private theorem exists_finset_succ_of_transGen_self {α : Type*} {R : α → α → Prop}
    {x : α} (h : Relation.TransGen R x x) :
    ∃ S : Finset α, S.Nonempty ∧ ∀ u ∈ S, ∃ v ∈ S, R u v := by
  classical
  have hpath : ∀ {a b : α}, Relation.TransGen R a b →
      ∃ S : Finset α, a ∈ S ∧ ∀ u ∈ S, ∃ v, (v ∈ S ∨ v = b) ∧ R u v := by
    intro a b hab
    induction hab with
    | @single b hr =>
      refine ⟨{a}, Finset.mem_singleton_self a, fun u hu => ?_⟩
      rw [Finset.mem_singleton] at hu
      subst hu
      exact ⟨b, Or.inr rfl, hr⟩
    | @tail c d _ hcd ih =>
      obtain ⟨S, haS, hstep⟩ := ih
      refine ⟨insert c S, Finset.mem_insert_of_mem haS, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact ⟨d, Or.inr rfl, hcd⟩
      · obtain ⟨v, hv, hruv⟩ := hstep u huS
        rcases hv with hvS | heq
        · exact ⟨v, Or.inl (Finset.mem_insert_of_mem hvS), hruv⟩
        · subst v
          exact ⟨c, Or.inl (Finset.mem_insert_self c S), hruv⟩
  obtain ⟨S, hxS, hstep⟩ := hpath h
  refine ⟨S, ⟨x, hxS⟩, fun u hu => ?_⟩
  obtain ⟨v, hv, hruv⟩ := hstep u hu
  rcases hv with hvS | heq
  · exact ⟨v, hvS, hruv⟩
  · subst v
    exact ⟨x, hxS, hruv⟩

/-- **Forman's dimension-pair cycle localization**: if `W` is a discrete vector field on `K` whose
reversed Hasse diagram is not acyclic, then there exist `p ≥ 1` and a nonempty finite set `S` of
faces of cardinality `p + 1` such that every `τ ∈ S` is matched in `W` to a face `σ` of cardinality
`p` that is an immediate face of another `τ' ∈ S` (`τ' ≠ τ`). -/
theorem exists_alternating_cycle_of_not_isAcyclic {K : _root_.PreAbstractSimplicialComplex ι}
    {W : _root_.Digraph (TauCeti.SetLike.Face K)} (hW : IsDiscreteVectorField K W)
    (hnot : ¬ Digraph.IsAcyclic (Digraph.reverseArcs (hasseDigraph K) W)) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ S : Finset (TauCeti.SetLike.Face K), S.Nonempty ∧
      (∀ τ ∈ S, τ.1.card = p + 1) ∧
      ∀ τ ∈ S, ∃ σ : TauCeti.SetLike.Face K, ∃ τ' ∈ S,
        σ.1.card = p ∧ W.Adj σ τ ∧ σ ⋖ τ' ∧ τ' ≠ τ := by
  classical
  unfold Digraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  obtain ⟨C, hCne, hsucc⟩ := exists_finset_succ_of_transGen_self hx₀
  let M : ℕ := C.sup fun z => z.1.card
  obtain ⟨zmax, hzmaxC, hzmax_raw⟩ := Finset.exists_mem_eq_sup C hCne fun z => z.1.card
  have hzmax : zmax.1.card = M := hzmax_raw.symm
  let S : Finset (TauCeti.SetLike.Face K) := C.filter fun z => z.1.card = M
  have hSne : S.Nonempty := ⟨zmax, Finset.mem_filter.mpr ⟨hzmaxC, hzmax⟩⟩
  obtain ⟨v₀, hv₀C, hzv₀⟩ := hsucc zmax hzmaxC
  have hv₀_le : v₀.1.card ≤ M :=
    Finset.le_sup (f := fun z : TauCeti.SetLike.Face K => z.1.card) hv₀C
  have hv₀W : W.Adj v₀ zmax := by
    rcases (Digraph.reverseArcs_adj _ _ _ _).mp hzv₀ with ⟨hcov, _⟩ | hWvz
    · have hcard := card_eq_add_one_of_face_covBy hcov
      omega
    · exact hWvz
  have hv₀_card : zmax.1.card = v₀.1.card + 1 := card_eq_add_one_of_face_covBy (hW.le hv₀W)
  have hv₀_pos : 1 ≤ v₀.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces v₀.2).1
  refine ⟨v₀.1.card, hv₀_pos, S, hSne, ?_, ?_⟩
  · intro τ hτS
    have hτM : τ.1.card = M := (Finset.mem_filter.mp hτS).2
    omega
  · intro τ hτS
    obtain ⟨hτC, hτM⟩ := Finset.mem_filter.mp hτS
    obtain ⟨σ, hσC, hτσ⟩ := hsucc τ hτC
    have hσ_le : σ.1.card ≤ M :=
      Finset.le_sup (f := fun z : TauCeti.SetLike.Face K => z.1.card) hσC
    have hWστ : W.Adj σ τ := by
      rcases (Digraph.reverseArcs_adj _ _ _ _).mp hτσ with ⟨hcov, _⟩ | hWστ
      · have hcard := card_eq_add_one_of_face_covBy hcov
        omega
      · exact hWστ
    have hcardστ : τ.1.card = σ.1.card + 1 := card_eq_add_one_of_face_covBy (hW.le hWστ)
    obtain ⟨τ', hτ'C, hστ'⟩ := hsucc σ hσC
    rcases (Digraph.reverseArcs_adj _ _ _ _).mp hστ' with ⟨hcov', hnotW⟩ | hWτ'σ
    · have hcardστ' : τ'.1.card = σ.1.card + 1 := card_eq_add_one_of_face_covBy hcov'
      have hτ'M : τ'.1.card = M := by omega
      have hne : τ' ≠ τ := fun heq => hnotW (heq ▸ hWστ)
      exact ⟨σ, τ', Finset.mem_filter.mpr ⟨hτ'C, hτ'M⟩, by omega, hWστ, hcov', hne⟩
    · exact (hW.no_consecutive hWτ'σ hWστ).elim

/-- Characterization of discrete gradient vector fields via absence of alternating cycles within
each consecutive dimension pair `(p, p + 1)`. -/
theorem isDiscreteGradientVectorField_iff_no_alternating_cycle
    {K : _root_.PreAbstractSimplicialComplex ι} {W : _root_.Digraph (TauCeti.SetLike.Face K)} :
    IsDiscreteGradientVectorField K W ↔
      IsDiscreteVectorField K W ∧
        ∀ p : ℕ, 1 ≤ p → ∀ S : Finset (TauCeti.SetLike.Face K), S.Nonempty →
          (∀ τ ∈ S, τ.1.card = p + 1) →
          ¬ (∀ τ ∈ S, ∃ σ : TauCeti.SetLike.Face K, ∃ τ' ∈ S,
            σ.1.card = p ∧ W.Adj σ τ ∧ σ ⋖ τ' ∧ τ' ≠ τ) := by
  constructor
  · rintro ⟨hW, hacyc⟩
    refine ⟨hW, fun p _ S hSne _ hall => ?_⟩
    classical
    have hstep : ∀ τ : S, ∃ τ' : S,
        Relation.TransGen (Digraph.reverseArcs (hasseDigraph K) W).Adj τ.1 τ'.1 := by
      intro τ
      obtain ⟨σ, τ', hτ'S, _, hWστ, hcov', hne⟩ := hall τ.1 τ.2
      have hnotW : ¬ W.Adj σ τ' := fun hW' => hne (hW.out_unique hW' hWστ)
      have h1 : (Digraph.reverseArcs (hasseDigraph K) W).Adj τ.1 σ := Or.inr hWστ
      have h2 : (Digraph.reverseArcs (hasseDigraph K) W).Adj σ τ' := Or.inl ⟨hcov', hnotW⟩
      exact ⟨⟨τ', hτ'S⟩, (Relation.TransGen.single h1).tail h2⟩
    choose next hnextRel using hstep
    obtain ⟨τ₀, hτ₀⟩ := hSne
    let seq : ℕ → S := fun n => next^[n] ⟨τ₀, hτ₀⟩
    have : Finite S := Finset.finite_toSet S
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hwalk : ∀ d : ℕ, 0 < d → ∀ x : S,
        Relation.TransGen (Digraph.reverseArcs (hasseDigraph K) W).Adj x.1 (next^[d] x).1 := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        intro x
        rcases Nat.eq_zero_or_pos d with rfl | hd'
        · simpa using hnextRel x
        · rw [Function.iterate_succ_apply']
          exact (ih hd' x).trans (hnextRel (next^[d] x))
    have hcyc : Relation.TransGen (Digraph.reverseArcs (hasseDigraph K) W).Adj
        (seq i).1 (next^[j - i] (seq i)).1 :=
      hwalk (j - i) (Nat.sub_pos_of_lt hlt) (seq i)
    have hiter : next^[j - i] (seq i) = seq j := by
      dsimp only [seq]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    rw [hiter, heq] at hcyc
    exact hacyc (seq j).1 hcyc
  · rintro ⟨hW, hno⟩
    refine ⟨hW, ?_⟩
    by_contra hnot
    obtain ⟨p, hp, S, hSne, hcard, hall⟩ := exists_alternating_cycle_of_not_isAcyclic hW hnot
    exact hno p hp S hSne hcard hall

/-! ### Pushout stability of simplicial collapses -/

section CollapsePushout

private theorem exists_freePair_deletion_of_elementaryCollapsesTo
    {K K' : _root_.PreAbstractSimplicialComplex ι}
    (h : _root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo K K') :
    ∃ σ τ : Finset ι, _root_.PreAbstractSimplicialComplex.IsFreePair K σ τ ∧
      K' = _root_.PreAbstractSimplicialComplex.deletion K σ := by
  obtain ⟨σ, τ, hfree, _, hmem⟩ := h.exists_pair
  refine ⟨σ, τ, hfree, SetLike.ext fun ω => ?_⟩
  rw [hmem ω, _root_.PreAbstractSimplicialComplex.mem_deletion]
  exact (_root_.PreAbstractSimplicialComplex.mem_deletion_of_isFreePair K hfree).symm

/-- A free pair `(σ, τ)` of `K` whose lower face `σ` does not belong to `L` remains a free pair of
`K ⊔ L`. -/
theorem IsFreePair.sup_right {K L : _root_.PreAbstractSimplicialComplex ι} {σ τ : Finset ι}
    (h : _root_.PreAbstractSimplicialComplex.IsFreePair K σ τ) (hσL : σ ∉ L) :
    _root_.PreAbstractSimplicialComplex.IsFreePair (K ⊔ L) σ τ := by
  refine ⟨Or.inl h.lower_mem, Or.inl h.upper_mem, h.lower_ssubset_upper, fun ω hω hσω => ?_⟩
  rcases hω with hωK | hωL
  · exact h.eq_lower_or_eq_upper hωK hσω
  · exfalso
    exact hσL ((L.isRelLowerSet_faces hωL).2 hσω (K.isRelLowerSet_faces h.lower_mem).1)

/-- Deleting `σ` from `K ⊔ L` when `σ ∉ L` leaves `L` intact. -/
theorem deletion_sup_right_of_notMem
    {K L : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσne : σ.Nonempty) (hσL : σ ∉ L) :
    _root_.PreAbstractSimplicialComplex.deletion (K ⊔ L) σ =
      _root_.PreAbstractSimplicialComplex.deletion K σ ⊔ L := by
  refine SetLike.ext fun ω => ?_
  rw [_root_.PreAbstractSimplicialComplex.mem_deletion]
  change (ω ∈ K ∨ ω ∈ L) ∧ ¬ σ ⊆ ω ↔
    ω ∈ _root_.PreAbstractSimplicialComplex.deletion K σ ∨ ω ∈ L
  rw [_root_.PreAbstractSimplicialComplex.mem_deletion]
  constructor
  · rintro ⟨hK | hL, hnot⟩
    · exact Or.inl ⟨hK, hnot⟩
    · exact Or.inr hL
  · rintro (⟨hK, hnot⟩ | hL)
    · exact ⟨Or.inl hK, hnot⟩
    · refine ⟨Or.inr hL, fun hσω => hσL ?_⟩
      exact (L.isRelLowerSet_faces hL).2 hσω hσne

/-- Elementary collapses push out along unions whenever the intersection `K ⊓ L` is contained in
the target `K'`. -/
theorem ElementaryCollapsesTo.sup_right {K K' L : _root_.PreAbstractSimplicialComplex ι}
    (h : _root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo K K') (hinter : K ⊓ L ≤ K') :
    _root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo (K ⊔ L) (K' ⊔ L) := by
  classical
  obtain ⟨σ, τ, hfree, rfl⟩ := exists_freePair_deletion_of_elementaryCollapsesTo h
  have hσL : σ ∉ L := by
    intro hσL
    have hmem : σ ∈ _root_.PreAbstractSimplicialComplex.deletion K σ :=
      hinter ⟨hfree.lower_mem, hσL⟩
    exact (_root_.PreAbstractSimplicialComplex.mem_deletion.mp hmem).2 Finset.Subset.rfl
  exact _root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo.of_isFreePair
    (IsFreePair.sup_right hfree hσL)
    (deletion_sup_right_of_notMem (K.isRelLowerSet_faces hfree.lower_mem).1 hσL).symm

/-- Simplicial collapse sequences push out along unions whenever the glue `K ⊓ L` survives in the
collapse target `K'`. -/
theorem CollapsesTo.sup_right {K K' L : _root_.PreAbstractSimplicialComplex ι}
    (h : _root_.PreAbstractSimplicialComplex.CollapsesTo K K') (hinter : K ⊓ L ≤ K') :
    _root_.PreAbstractSimplicialComplex.CollapsesTo (K ⊔ L) (K' ⊔ L) := by
  revert hinter
  refine _root_.PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on h
    (fun A _ => .refl (A ⊔ L))
    (fun hAB hinter => .single (ElementaryCollapsesTo.sup_right hAB hinter)) ?_
  intro A B C hAB hBC ihAB ihBC hinter
  have hinterB : A ⊓ L ≤ B := hinter.trans hBC.le
  have hinterC : B ⊓ L ≤ C := (inf_le_inf_right L hAB.le).trans hinter
  exact (ihAB hinterB).trans (ihBC hinterC)

/-- Symmetric pushout of simplicial collapses on the right summand of a union. -/
theorem CollapsesTo.sup_left {K L L' : _root_.PreAbstractSimplicialComplex ι}
    (h : _root_.PreAbstractSimplicialComplex.CollapsesTo L L') (hinter : K ⊓ L ≤ L') :
    _root_.PreAbstractSimplicialComplex.CollapsesTo (K ⊔ L) (K ⊔ L') := by
  rw [sup_comm K L, sup_comm K L']
  exact CollapsesTo.sup_right h (inf_comm K L ▸ hinter)

end CollapsePushout

/-! ### Two-dimensional precomplexes, erasibility, and triangle two-cores -/

/-- A precomplex is at most two-dimensional when every face has at most three vertices. -/
@[expose] def IsTwoDim (K : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  ∀ σ ∈ K, σ.card ≤ 3

/-- `IsTwoDim K` is equivalent to `K.dimension ≤ 2`. -/
theorem isTwoDim_iff_dimension_le_two {K : _root_.PreAbstractSimplicialComplex ι} :
    IsTwoDim K ↔ K.dimension ≤ 2 := by
  rw [_root_.PreAbstractSimplicialComplex.dimension_le_iff]
  constructor
  · intro h σ hσ
    have hle := h σ hσ
    exact_mod_cast (show σ.card - 1 ≤ 2 by omega)
  · intro h σ hσ
    have hle : σ.card - 1 ≤ 2 := by exact_mod_cast h σ hσ
    omega

/-- Subcomplexes of two-dimensional precomplexes are two-dimensional. -/
theorem IsTwoDim.mono {K L : _root_.PreAbstractSimplicialComplex ι} (hle : K ≤ L)
    (hL : IsTwoDim L) : IsTwoDim K :=
  fun σ hσ => hL σ (hle hσ)

/-- A precomplex has dimension at most one if and only if every face has at most two vertices. -/
theorem dimension_le_one_iff_card_le_two {K : _root_.PreAbstractSimplicialComplex ι} :
    K.dimension ≤ 1 ↔ ∀ σ ∈ K, σ.card ≤ 2 := by
  rw [_root_.PreAbstractSimplicialComplex.dimension_le_iff]
  constructor
  · intro h σ hσ
    have hle : σ.card - 1 ≤ 1 := by exact_mod_cast h σ hσ
    omega
  · intro h σ hσ
    have hle := h σ hσ
    exact_mod_cast (show σ.card - 1 ≤ 1 by omega)

/-- A precomplex `K` is erasible if it collapses to a subcomplex of dimension at most one. -/
@[expose] def IsErasible (K : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  ∃ L : _root_.PreAbstractSimplicialComplex ι,
    _root_.PreAbstractSimplicialComplex.CollapsesTo K L ∧ L.dimension ≤ 1

/-- Every precomplex of dimension at most one is erasible via the empty collapse sequence. -/
theorem isErasible_of_dimension_le_one {K : _root_.PreAbstractSimplicialComplex ι}
    (h : K.dimension ≤ 1) : IsErasible K :=
  ⟨K, .refl K, h⟩

/-- If `K` collapses to an erasible complex `L`, then `K` is erasible. -/
theorem IsErasible.of_collapsesTo {K L : _root_.PreAbstractSimplicialComplex ι}
    (hKL : _root_.PreAbstractSimplicialComplex.CollapsesTo K L) (hL : IsErasible L) :
    IsErasible K := by
  obtain ⟨P, hLP, hP⟩ := hL
  exact ⟨P, hKL.trans hLP, hP⟩

/-- The subcomplex obtained from `K` by removing every face containing a three-vertex finset in
`S`. On a two-dimensional complex, this deletes precisely the two-simplices belonging to `S` while
preserving all vertices and edges. -/
def deleteTwoSimplices (K : _root_.PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    _root_.PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ ∀ τ ∈ S, τ.card = 3 → ¬ τ ⊆ σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hσK, hσS⟩
    refine ⟨(K.isRelLowerSet_faces hσK).1, fun {ρ} hρσ hρne =>
      ⟨(K.isRelLowerSet_faces hσK).2 hρσ hρne, fun τ hτS hcard hτρ =>
        hσS τ hτS hcard (hτρ.trans hρσ)⟩⟩

@[simp]
theorem mem_deleteTwoSimplices {K : _root_.PreAbstractSimplicialComplex ι} {S : Set (Finset ι)}
    {σ : Finset ι} :
    σ ∈ deleteTwoSimplices K S ↔ σ ∈ K ∧ ∀ τ ∈ S, τ.card = 3 → ¬ τ ⊆ σ :=
  Iff.rfl

/-- `deleteTwoSimplices K S` is always a subcomplex of `K`. -/
theorem deleteTwoSimplices_le (K : _root_.PreAbstractSimplicialComplex ι) (S : Set (Finset ι)) :
    deleteTwoSimplices K S ≤ K :=
  fun _ h => h.1

/-- On a two-dimensional precomplex, `deleteTwoSimplices K S` removes exactly those three-vertex
faces of `K` that lie in `S`. -/
theorem mem_deleteTwoSimplices_of_isTwoDim {K : _root_.PreAbstractSimplicialComplex ι}
    (hK : IsTwoDim K) {S : Set (Finset ι)} {σ : Finset ι} :
    σ ∈ deleteTwoSimplices K S ↔ σ ∈ K ∧ ¬ (σ.card = 3 ∧ σ ∈ S) := by
  rw [mem_deleteTwoSimplices]
  constructor
  · rintro ⟨hσK, hno⟩
    refine ⟨hσK, ?_⟩
    rintro ⟨hcard, hσS⟩
    exact hno σ hσS hcard Finset.Subset.rfl
  · rintro ⟨hσK, hnot⟩
    refine ⟨hσK, fun τ hτS hτcard hτσ => hnot ?_⟩
    have hσle : σ.card ≤ 3 := hK σ hσK
    have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
    subst heq
    exact ⟨hτcard, hτS⟩

/-- **Two-core obstruction to erasibility**: if a two-dimensional precomplex `K` contains a
nonempty set `Z` of triangles such that every boundary edge of every `τ ∈ Z` lies in a second
triangle `τ' ∈ Z`, then no triangle of `Z` can ever be removed by elementary collapses and `K` is
not erasible. -/
theorem not_isErasible_of_twoCore [DecidableEq ι] {K : _root_.PreAbstractSimplicialComplex ι}
    (hK : IsTwoDim K) {Z : Set (Finset ι)} (hZne : Z.Nonempty)
    (hZK : ∀ τ ∈ Z, τ ∈ K ∧ τ.card = 3)
    (hcore : ∀ τ ∈ Z, ∀ v ∈ τ, ∃ τ' ∈ Z, τ' ≠ τ ∧ τ.erase v ⊂ τ') :
    ¬ IsErasible K := by
  rintro ⟨L, hKL, hLdim⟩
  have hkeep : ∀ ⦃A B : _root_.PreAbstractSimplicialComplex ι⦄,
      _root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo A B → IsTwoDim A →
      (∀ τ ∈ Z, τ ∈ A) → (IsTwoDim B ∧ ∀ τ ∈ Z, τ ∈ B) := by
    intro A B hAB hA2 hZA
    obtain ⟨σ, τ₀, hfree, rfl⟩ := exists_freePair_deletion_of_elementaryCollapsesTo hAB
    refine ⟨hA2.mono _root_.PreAbstractSimplicialComplex.deletion_le, fun τ hτZ => ?_⟩
    have hτA : τ ∈ A := hZA τ hτZ
    have hτcard : τ.card = 3 := (hZK τ hτZ).2
    rw [_root_.PreAbstractSimplicialComplex.mem_deletion]
    refine ⟨hτA, fun hστ => ?_⟩
    rcases hfree.eq_lower_or_eq_upper hτA hστ with rfl | rfl
    · have hlt : τ.card < τ₀.card := Finset.card_lt_card hfree.lower_ssubset_upper
      have hle : τ₀.card ≤ 3 := hA2 τ₀ hfree.upper_mem
      omega
    · obtain ⟨a, ha, hins⟩ := Finset.covBy_iff_exists_insert.mp hfree.covBy
      have hmem_a : a ∈ τ := hins ▸ Finset.mem_insert_self a σ
      have herase : τ.erase a = σ := by
        rw [← hins, Finset.erase_insert ha]
      obtain ⟨τ', hτ'Z, hne, hστ'⟩ := hcore τ hτZ a hmem_a
      rw [herase] at hστ'
      rcases hfree.eq_lower_or_eq_upper (hZA τ' hτ'Z) hστ'.subset with rfl | rfl
      · exact hστ'.ne rfl
      · exact hne rfl
  have hZL : IsTwoDim L ∧ ∀ τ ∈ Z, τ ∈ L :=
    hKL.property_of_elementaryCollapsesTo (fun _ _ hAB ih => hkeep hAB ih.1 ih.2)
      ⟨hK, fun τ hτZ => (hZK τ hτZ).1⟩
  obtain ⟨τ, hτZ⟩ := hZne
  have hcard_le : τ.card ≤ 2 := dimension_le_one_iff_card_le_two.mp hLdim τ (hZL.2 τ hτZ)
  have hτcard : τ.card = 3 := (hZK τ hτZ).2
  omega

/-! ### Equivalence of two-dimensional erasibility and discrete gradient vector fields -/

/-- A `(1, 2)`-peeling sequence of `K` is a list of `(edge, triangle)` pairs whose sequential
deletion is a chain of `(1, 2)`-elementary collapses ending at a complex of dimension at most one.
-/
inductive HasTrianglePeeling [DecidableEq ι] :
    _root_.PreAbstractSimplicialComplex ι → List (Finset ι × Finset ι) → Prop
  | nil {K : _root_.PreAbstractSimplicialComplex ι} (hdim : K.dimension ≤ 1) :
      HasTrianglePeeling K []
  | cons {K : _root_.PreAbstractSimplicialComplex ι} {e τ : Finset ι}
      {rest : List (Finset ι × Finset ι)}
      (hfree : _root_.PreAbstractSimplicialComplex.IsFreePair K e τ)
      (he : e.card = 2) (hτ : τ.card = 3)
      (hrest : HasTrianglePeeling (_root_.PreAbstractSimplicialComplex.deletion K e) rest) :
      HasTrianglePeeling K ((e, τ) :: rest)

/-- Every `(1, 2)`-peeling sequence witnesses erasibility. -/
theorem HasTrianglePeeling.isErasible [DecidableEq ι] {K : _root_.PreAbstractSimplicialComplex ι}
    {l : List (Finset ι × Finset ι)} (h : HasTrianglePeeling K l) : IsErasible K := by
  induction h with
  | nil hdim => exact isErasible_of_dimension_le_one hdim
  | cons hfree _ _ _ ih =>
    exact IsErasible.of_collapsesTo
      (.single (_root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo.of_isFreePair hfree rfl))
      ih

private theorem hasTrianglePeeling_of_zero_one_freePair [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {v σ₀ : Finset ι}
    (hK : IsTwoDim K) (hfree : _root_.PreAbstractSimplicialComplex.IsFreePair K v σ₀)
    (hv : v.card = 1) (hσ₀ : σ₀.card = 2) {l : List (Finset ι × Finset ι)}
    (hl : HasTrianglePeeling (_root_.PreAbstractSimplicialComplex.deletion K v) l) :
    HasTrianglePeeling K l := by
  suffices ∀ {A B : _root_.PreAbstractSimplicialComplex ι} {l : List (Finset ι × Finset ι)},
      HasTrianglePeeling A l → IsTwoDim B → A ≤ B →
      (∀ ω ∈ B, ω.card = 3 → ω ∈ A) → HasTrianglePeeling B l by
    refine this hl hK _root_.PreAbstractSimplicialComplex.deletion_le fun ω hωB hω3 => ?_
    rw [_root_.PreAbstractSimplicialComplex.mem_deletion]
    refine ⟨hωB, fun hvω => ?_⟩
    rcases hfree.eq_lower_or_eq_upper hωB hvω with rfl | rfl <;> omega
  intro A B l hAl
  induction hAl generalizing B with
  | @nil A hAdim =>
    intro hB2 _ htri
    refine .nil (dimension_le_one_iff_card_le_two.mpr fun ω hωB => ?_)
    have hle3 : ω.card ≤ 3 := hB2 ω hωB
    by_contra hgt2
    have hcard3 : ω.card = 3 := by omega
    have hωA : ω ∈ A := htri ω hωB hcard3
    have hle2 : ω.card ≤ 2 := dimension_le_one_iff_card_le_two.mp hAdim ω hωA
    omega
  | @cons A e τ rest hfreeA he hτ _ ih =>
    intro hB2 hAB htri
    have hfreeB : _root_.PreAbstractSimplicialComplex.IsFreePair B e τ := by
      refine ⟨hAB hfreeA.lower_mem, hAB hfreeA.upper_mem, hfreeA.lower_ssubset_upper,
        fun ω hωB heω => ?_⟩
      have hle3 : ω.card ≤ 3 := hB2 ω hωB
      have hge2 : 2 ≤ ω.card := he ▸ Finset.card_le_card heω
      rcases (show ω.card = 2 ∨ ω.card = 3 by omega) with hc2 | hc3
      · left
        exact (Finset.eq_of_subset_of_card_le heω (by omega)).symm
      · exact hfreeA.eq_lower_or_eq_upper (htri ω hωB hc3) heω
    refine .cons hfreeB he hτ (ih (hB2.mono _root_.PreAbstractSimplicialComplex.deletion_le)
      (fun ω (hω : ω ∈ _root_.PreAbstractSimplicialComplex.deletion A e) => ?_)
      fun ω hωdel hc3 => ?_)
    · change ω ∈ _root_.PreAbstractSimplicialComplex.deletion B e
      rw [_root_.PreAbstractSimplicialComplex.mem_deletion] at hω ⊢
      exact ⟨hAB hω.1, hω.2⟩
    · rw [_root_.PreAbstractSimplicialComplex.mem_deletion] at hωdel ⊢
      exact ⟨htri ω hωdel.1 hc3, hωdel.2⟩

/-- Every erasible two-dimensional complex admits a pure `(1, 2)`-peeling sequence. -/
theorem exists_hasTrianglePeeling_of_isErasible [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : IsTwoDim K) (her : IsErasible K) :
    ∃ l : List (Finset ι × Finset ι), HasTrianglePeeling K l := by
  obtain ⟨L, hKL, hLdim⟩ := her
  suffices ∀ {A B : _root_.PreAbstractSimplicialComplex ι},
      _root_.PreAbstractSimplicialComplex.CollapsesTo A B → IsTwoDim A →
      ∀ l : List (Finset ι × Finset ι), HasTrianglePeeling B l →
      ∃ l' : List (Finset ι × Finset ι), HasTrianglePeeling A l' from
    this hKL hK [] (.nil hLdim)
  intro A B hAB
  refine _root_.PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on hAB
    (fun C _ l hl => ⟨l, hl⟩) ?_ ?_
  · intro C D hCD hC2 l hl
    obtain ⟨σ, τ, hfree, rfl⟩ := exists_freePair_deletion_of_elementaryCollapsesTo hCD
    have hcov := card_eq_add_one_of_face_covBy (K := C)
      (σ := ⟨σ, hfree.lower_mem⟩) (τ := ⟨τ, hfree.upper_mem⟩)
      (face_covBy_iff.mpr hfree.covBy)
    change τ.card = σ.card + 1 at hcov
    have hσpos : 1 ≤ σ.card := Finset.card_pos.mpr (C.isRelLowerSet_faces hfree.lower_mem).1
    have hτle : τ.card ≤ 3 := hC2 τ hfree.upper_mem
    rcases (show (σ.card = 1 ∧ τ.card = 2) ∨ (σ.card = 2 ∧ τ.card = 3) by omega) with
      ⟨h1, h2⟩ | ⟨h2, h3⟩
    · exact ⟨l, hasTrianglePeeling_of_zero_one_freePair hC2 hfree h1 h2 hl⟩
    · exact ⟨(σ, τ) :: l, .cons hfree h2 h3 hl⟩
  · intro C D E hCD _ ihCD ihDE hC2 l hl
    obtain ⟨l₁, hl₁⟩ := ihDE (hC2.mono hCD.le) l hl
    exact ihCD hC2 l₁ hl₁

/-- Every `(1, 2)`-peeling sequence of `deleteTwoSimplices K S` induces a discrete gradient vector
field on `K` whose unmatched two-simplices belong to `S`. -/
theorem exists_gradient_of_hasTrianglePeeling [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : IsTwoDim K) {S : Set (Finset ι)}
    {l : List (Finset ι × Finset ι)} (hl : HasTrianglePeeling (deleteTwoSimplices K S) l) :
    ∃ W : _root_.Digraph (TauCeti.SetLike.Face K),
      IsDiscreteGradientVectorField K W ∧
      ∀ τ : TauCeti.SetLike.Face K, τ.1.card = 3 → Digraph.IsUnmatched W τ → τ.1 ∈ S := by
  suffices ∀ {A : _root_.PreAbstractSimplicialComplex ι} {l : List (Finset ι × Finset ι)},
      HasTrianglePeeling A l → A ≤ K →
      ∃ W : _root_.Digraph (TauCeti.SetLike.Face K),
        IsDiscreteGradientVectorField K W ∧
        (∀ σ τ : TauCeti.SetLike.Face K, W.Adj σ τ → σ.1 ∈ A ∧ τ.1 ∈ A ∧
          σ.1.card = 2 ∧ τ.1.card = 3) ∧
        ∀ τ : TauCeti.SetLike.Face K, τ.1.card = 3 → τ.1 ∈ A → Digraph.IsMatched W τ by
    obtain ⟨W, hgrad, _, hmatched⟩ := this hl (deleteTwoSimplices_le K S)
    refine ⟨W, hgrad, fun τ hτ3 hunm => ?_⟩
    by_contra hτS
    have hτA : τ.1 ∈ deleteTwoSimplices K S :=
      (mem_deleteTwoSimplices_of_isTwoDim hK).mpr ⟨τ.2, fun ⟨_, hmem⟩ => hτS hmem⟩
    exact hunm (hmatched τ hτ3 hτA)
  intro A l hAl
  induction hAl with
  | @nil A hAdim =>
    intro _
    refine ⟨⊥, Digraph.IsFeedbackMorseMatching.bot_of_isAcyclic (isAcyclic_hasseDigraph K),
      fun _ _ h => h.elim, fun τ hτ3 hτA => ?_⟩
    have hle2 : τ.1.card ≤ 2 := dimension_le_one_iff_card_le_two.mp hAdim τ.1 hτA
    omega
  | @cons A e τ₀ rest hfree he hτ₀ _ ih =>
    intro hAK
    obtain ⟨W', hgrad', hsupp', hmatched'⟩ :=
      ih (_root_.PreAbstractSimplicialComplex.deletion_le.trans hAK)
    let eF : TauCeti.SetLike.Face K := ⟨e, hAK hfree.lower_mem⟩
    let τF : TauCeti.SetLike.Face K := ⟨τ₀, hAK hfree.upper_mem⟩
    let W : _root_.Digraph (TauCeti.SetLike.Face K) :=
      { Adj := fun σ τ => (σ = eF ∧ τ = τF) ∨ W'.Adj σ τ }
    have he_not_del : e ∉ _root_.PreAbstractSimplicialComplex.deletion A e := fun h =>
      (_root_.PreAbstractSimplicialComplex.mem_deletion.mp h).2 Finset.Subset.rfl
    have hτ_not_del : τ₀ ∉ _root_.PreAbstractSimplicialComplex.deletion A e := fun h =>
      (_root_.PreAbstractSimplicialComplex.mem_deletion.mp h).2 hfree.lower_ssubset_upper.subset
    have hcov_eτ : eF ⋖ τF := face_covBy_iff.mpr hfree.covBy
    have hW_match : IsDiscreteVectorField K W := by
      refine
        { le := fun σ τ h => ?_
          out_unique := fun u v₁ v₂ h₁ h₂ => ?_
          in_unique := fun u₁ u₂ v h₁ h₂ => ?_
          no_consecutive := fun u v w h₁ h₂ => ?_ }
      · rcases h with ⟨rfl, rfl⟩ | h'
        · exact hcov_eτ
        · exact hgrad'.isArcMatching.le h'
      · rcases h₁ with ⟨rfl, rfl⟩ | h₁' <;> rcases h₂ with ⟨heq, rfl⟩ | h₂'
        · rfl
        · exact (he_not_del (hsupp' _ _ h₂').1).elim
        · subst heq
          exact (he_not_del (hsupp' _ _ h₁').1).elim
        · exact hgrad'.isArcMatching.out_unique h₁' h₂'
      · rcases h₁ with ⟨rfl, rfl⟩ | h₁' <;> rcases h₂ with ⟨rfl, heq⟩ | h₂'
        · rfl
        · exact (hτ_not_del (hsupp' _ _ h₂').2.1).elim
        · subst heq
          exact (hτ_not_del (hsupp' _ _ h₁').2.1).elim
        · exact hgrad'.isArcMatching.in_unique h₁' h₂'
      · rcases h₁ with ⟨rfl, rfl⟩ | h₁' <;> rcases h₂ with ⟨heq, rfl⟩ | h₂'
        · have : (3 : ℕ) = 2 := by
            calc 3 = τF.1.card := hτ₀.symm
              _ = eF.1.card := congrArg (fun x : TauCeti.SetLike.Face K => x.1.card) heq
              _ = 2 := he
          omega
        · have hc2 : τ₀.card = 2 := (hsupp' _ _ h₂').2.2.1
          omega
        · have hc3 : v.1.card = 3 := (hsupp' _ _ h₁').2.2.2
          have hc2 : v.1.card = 2 := by rw [heq]; exact he
          omega
        · exact hgrad'.isArcMatching.no_consecutive h₁' h₂'
    have hW_grad : IsDiscreteGradientVectorField K W := by
      rw [isDiscreteGradientVectorField_iff_no_alternating_cycle]
      refine ⟨hW_match, fun p hp S' hS'ne hcard hall => ?_⟩
      by_cases hτS : τF ∈ S'
      · obtain ⟨σ, τ', hτ'S, _, hWστ, hcov', hne⟩ := hall τF hτS
        have hσeq : σ = eF := by
          rcases hWστ with ⟨rfl, _⟩ | hW'στ
          · rfl
          · exact (hτ_not_del (hsupp' _ _ hW'στ).2.1).elim
        subst hσeq
        obtain ⟨σ₂, _, _, _, hW₂, _, _⟩ := hall τ' hτ'S
        have hτ'A : τ'.1 ∈ A := by
          rcases hW₂ with ⟨_, rfl⟩ | hW'₂
          · exact (hne rfl).elim
          · exact _root_.PreAbstractSimplicialComplex.deletion_le (hsupp' _ _ hW'₂).2.1
        rcases hfree.eq_lower_or_eq_upper hτ'A (face_covBy_iff.mp hcov').lt.le with heq | heq
        · exact (face_covBy_iff.mp hcov').ne heq.symm
        · exact hne (Subtype.ext heq)
      · have hall' : ∀ τ ∈ S', ∃ σ : TauCeti.SetLike.Face K, ∃ τ' ∈ S',
            σ.1.card = p ∧ W'.Adj σ τ ∧ σ ⋖ τ' ∧ τ' ≠ τ := by
          intro τ hτ
          obtain ⟨σ, τ', hτ'S, hc, hWστ, hcov', hne⟩ := hall τ hτ
          rcases hWστ with ⟨rfl, rfl⟩ | hW'στ
          · exact (hτS hτ).elim
          · exact ⟨σ, τ', hτ'S, hc, hW'στ, hcov', hne⟩
        exact (isDiscreteGradientVectorField_iff_no_alternating_cycle.mp hgrad').2
          p hp S' hS'ne hcard hall'
    refine ⟨W, hW_grad, ?_, ?_⟩
    · intro σ τ h
      rcases h with ⟨rfl, rfl⟩ | h'
      · exact ⟨hfree.lower_mem, hfree.upper_mem, he, hτ₀⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hsupp' σ τ h'
        exact ⟨_root_.PreAbstractSimplicialComplex.deletion_le h1,
          _root_.PreAbstractSimplicialComplex.deletion_le h2, h3, h4⟩
    · intro τ hτ3 hτA
      by_cases hτeq : τ = τF
      · subst hτeq
        exact Or.inr ⟨eF, Or.inl ⟨rfl, rfl⟩⟩
      · have hτdel : τ.1 ∈ _root_.PreAbstractSimplicialComplex.deletion A e := by
          rw [_root_.PreAbstractSimplicialComplex.mem_deletion]
          refine ⟨hτA, fun heτ => ?_⟩
          rcases hfree.eq_lower_or_eq_upper hτA heτ with heq | heq
          · rw [heq] at hτ3; omega
          · exact hτeq (Subtype.ext heq)
        rcases hmatched' τ hτ3 hτdel with ⟨w, hw⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨w, Or.inr hw⟩
        · exact Or.inr ⟨u, Or.inr hu⟩

/-- Conversely, every discrete gradient vector field `W` on a finite two-dimensional complex `K`
whose unmatched two-simplices lie in `S` yields erasibility of `deleteTwoSimplices K S`. -/
theorem isErasible_deleteTwoSimplices_of_gradient
    {K : _root_.PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) (hK : IsTwoDim K)
    {S : Set (Finset ι)} {W : _root_.Digraph (TauCeti.SetLike.Face K)}
    (hgrad : IsDiscreteGradientVectorField K W)
    (hunm : ∀ τ : TauCeti.SetLike.Face K, τ.1.card = 3 → Digraph.IsUnmatched W τ → τ.1 ∈ S) :
    IsErasible (deleteTwoSimplices K S) := by
  classical
  suffices ∀ (n : ℕ) (A : _root_.PreAbstractSimplicialComplex ι) (hAS : A ≤ deleteTwoSimplices K S),
      (∀ (σ τ : TauCeti.SetLike.Face K), W.Adj σ τ → τ.1 ∈ A → σ.1 ∈ A) →
      (hfin.subset (SetLike.coe_subset_coe.mpr
        (hAS.trans (deleteTwoSimplices_le K S)))).toFinset.card ≤ n →
      IsErasible A by
    have hA_closed : ∀ (σ τ : TauCeti.SetLike.Face K), W.Adj σ τ →
        τ.1 ∈ deleteTwoSimplices K S → σ.1 ∈ deleteTwoSimplices K S := by
      intro σ τ hWστ hτA
      have hcov : (σ.1 : Finset ι) ⋖ τ.1 := face_covBy_iff.mp (hgrad.isArcMatching.le hWστ)
      exact ((deleteTwoSimplices K S).isRelLowerSet_faces hτA).2 hcov.lt.le
        (K.isRelLowerSet_faces σ.2).1
    exact this _ (deleteTwoSimplices K S) le_rfl hA_closed le_rfl
  intro n
  induction n with
  | zero =>
    intro A hAS _ hcard0
    refine isErasible_of_dimension_le_one (dimension_le_one_iff_card_le_two.mpr fun ω hωA => ?_)
    have hAfin := hfin.subset (SetLike.coe_subset_coe.mpr (hAS.trans (deleteTwoSimplices_le K S)))
    have hmem : ω ∈ hAfin.toFinset := hAfin.mem_toFinset.mpr hωA
    have hemp : hAfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
    rw [hemp] at hmem
    exact (Finset.notMem_empty ω hmem).elim
  | succ n ih =>
    intro A hAS hAclosed hcard_le
    have hAK : A ≤ K := hAS.trans (deleteTwoSimplices_le K S)
    have hA2 : IsTwoDim A := hK.mono hAK
    have hAfin := hfin.subset (SetLike.coe_subset_coe.mpr hAK)
    have : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
    let _ := Fintype.ofFinite (TauCeti.SetLike.Face K)
    let T3 : Finset (TauCeti.SetLike.Face K) :=
      Finset.univ.filter fun x => x.1 ∈ A ∧ x.1.card = 3
    by_cases hT3 : T3.Nonempty
    · have hmatched_T3 : ∀ τ ∈ T3, ∃ σ : TauCeti.SetLike.Face K, W.Adj σ τ ∧ σ.1.card = 2 := by
        intro τ hτT3
        obtain ⟨hτA, hτ3⟩ := (Finset.mem_filter.mp hτT3).2
        have hxnotS : τ.1 ∉ S := fun hxS =>
          ((mem_deleteTwoSimplices_of_isTwoDim hK).mp (hAS hτA)).2 ⟨hτ3, hxS⟩
        have hmat : Digraph.IsMatched W τ := by
          by_contra hun
          exact hxnotS (hunm τ hτ3 hun)
        rcases hmat with ⟨w, hWw⟩ | ⟨σ, hWσ⟩
        · have hcov := card_eq_add_one_of_face_covBy (hgrad.isArcMatching.le hWw)
          have hwle : w.1.card ≤ 3 := hK w.1 w.2
          omega
        · have hcov := card_eq_add_one_of_face_covBy (hgrad.isArcMatching.le hWσ)
          exact ⟨σ, hWσ, by omega⟩
      have hex_free : ∃ τ ∈ T3, ∃ σ : TauCeti.SetLike.Face K,
          W.Adj σ τ ∧ _root_.PreAbstractSimplicialComplex.IsFreePair A σ.1 τ.1 := by
        by_contra hnone
        push Not at hnone
        have hall : ∀ τ ∈ T3, ∃ σ : TauCeti.SetLike.Face K, ∃ τ' ∈ T3,
            σ.1.card = 2 ∧ W.Adj σ τ ∧ σ ⋖ τ' ∧ τ' ≠ τ := by
          intro τ hτT3
          obtain ⟨σ, hWστ, hσ2⟩ := hmatched_T3 τ hτT3
          have hτA : τ.1 ∈ A := (Finset.mem_filter.mp hτT3).2.1
          have hσA : σ.1 ∈ A := hAclosed σ τ hWστ hτA
          have hcovστ : (σ.1 : Finset ι) ⋖ τ.1 := face_covBy_iff.mp (hgrad.isArcMatching.le hWστ)
          have hnot_free := hnone τ hτT3 σ hWστ
          have hex_other : ∃ ω ∈ A, σ.1 ⊆ ω ∧ ω ≠ σ.1 ∧ ω ≠ τ.1 := by
            by_contra huniq
            push Not at huniq
            refine hnot_free ⟨hσA, hτA, hcovστ.lt, fun ω hωA hσω => ?_⟩
            by_cases h1 : ω = σ.1
            · exact Or.inl h1
            · exact Or.inr (huniq ω hωA hσω h1)
          obtain ⟨ω, hωA, hσω, hneσ, hneτ⟩ := hex_other
          have hωle3 : ω.card ≤ 3 := hA2 ω hωA
          have hωge2 : 2 ≤ ω.card := hσ2 ▸ Finset.card_le_card hσω
          have hω3 : ω.card = 3 := by
            rcases (show ω.card = 2 ∨ ω.card = 3 by omega) with hc2 | hc3
            · exact (hneσ (Finset.eq_of_subset_of_card_le hσω (by omega)).symm).elim
            · exact hc3
          let τ' : TauCeti.SetLike.Face K := ⟨ω, hAK hωA⟩
          have hτ'T3 : τ' ∈ T3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωA, hω3⟩
          have hcov' : σ ⋖ τ' := by
            rw [face_covBy_iff]
            refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hσω, hneσ.symm⟩, fun ρ hσρ hρτ' => ?_⟩
            have h1 := Finset.card_lt_card hσρ
            have h2 := Finset.card_lt_card hρτ'
            change σ.1.card < ρ.card at h1
            change ρ.card < ω.card at h2
            omega
          exact ⟨σ, τ', hτ'T3, hσ2, hWστ, hcov', fun heq => hneτ (congrArg Subtype.val heq)⟩
        have hcardT3 : ∀ τ ∈ T3, τ.1.card = 2 + 1 :=
          fun τ hτT3 => (Finset.mem_filter.mp hτT3).2.2
        exact (isDiscreteGradientVectorField_iff_no_alternating_cycle.mp hgrad).2
          2 (by omega) T3 hT3 hcardT3 hall
      obtain ⟨τ, _, σ, hWστ, hfree⟩ := hex_free
      let A' := _root_.PreAbstractSimplicialComplex.deletion A σ.1
      have hAA' : _root_.PreAbstractSimplicialComplex.ElementaryCollapsesTo A A' :=
        .of_isFreePair hfree rfl
      have hA'S : A' ≤ deleteTwoSimplices K S :=
        _root_.PreAbstractSimplicialComplex.deletion_le.trans hAS
      have hA'closed : ∀ (σ' τ' : TauCeti.SetLike.Face K),
          W.Adj σ' τ' → τ'.1 ∈ A' → σ'.1 ∈ A' := by
        intro σ' τ' hW' hτ'A'
        have hcov' : (σ'.1 : Finset ι) ⋖ τ'.1 := face_covBy_iff.mp (hgrad.isArcMatching.le hW')
        exact (A'.isRelLowerSet_faces hτ'A').2 hcov'.lt.le (K.isRelLowerSet_faces σ'.2).1
      have hA'fin := hfin.subset
        (SetLike.coe_subset_coe.mpr (hA'S.trans (deleteTwoSimplices_le K S)))
      have hssub : hA'fin.toFinset ⊂ hAfin.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => hAfin.mem_toFinset.mpr
          (_root_.PreAbstractSimplicialComplex.deletion_le (hA'fin.mem_toFinset.mp hx)), ?_⟩
        intro heq
        have hσmem : σ.1 ∈ hAfin.toFinset := hAfin.mem_toFinset.mpr hfree.lower_mem
        rw [← heq] at hσmem
        exact (_root_.PreAbstractSimplicialComplex.mem_deletion.mp
          (hA'fin.mem_toFinset.mp hσmem)).2 Finset.Subset.rfl
      have hlt_card : hA'fin.toFinset.card < hAfin.toFinset.card := Finset.card_lt_card hssub
      exact IsErasible.of_collapsesTo (.single hAA')
        (ih A' hA'S hA'closed (by omega))
    · refine isErasible_of_dimension_le_one (dimension_le_one_iff_card_le_two.mpr fun ω hωA => ?_)
      have hle3 : ω.card ≤ 3 := hA2 ω hωA
      by_contra hgt2
      have hω3 : ω.card = 3 := by omega
      exact hT3 ⟨⟨ω, hAK hωA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωA, hω3⟩⟩

/-- **Equivalence of two-dimensional erasibility and discrete gradient vector fields**: for any
finite two-dimensional precomplex `K` and set `S` of two-simplices, `deleteTwoSimplices K S` is
erasible if and only if `K` admits a discrete gradient vector field whose unmatched two-simplices
all lie in `S`. -/
theorem isErasible_deleteTwoSimplices_iff_exists_gradient
    {K : _root_.PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) (hK : IsTwoDim K)
    {S : Set (Finset ι)} :
    IsErasible (deleteTwoSimplices K S) ↔
      ∃ W : _root_.Digraph (TauCeti.SetLike.Face K),
        IsDiscreteGradientVectorField K W ∧
        ∀ τ : TauCeti.SetLike.Face K, τ.1.card = 3 → Digraph.IsUnmatched W τ → τ.1 ∈ S := by
  classical
  refine ⟨fun her => ?_, fun ⟨W, hgrad, hunm⟩ =>
    isErasible_deleteTwoSimplices_of_gradient hfin hK hgrad hunm⟩
  obtain ⟨l, hl⟩ :=
    exists_hasTrianglePeeling_of_isErasible (hK.mono (deleteTwoSimplices_le K S)) her
  exact exists_gradient_of_hasTrianglePeeling hK hl

/-- **Parameterized equivalence of two-dimensional erasibility and critical two-simplex
minimization**: on a finite two-dimensional precomplex `K`, deleting at most `B` triangles makes `K`
erasible if and only if `K` admits a discrete gradient vector field with at most `B` critical
two-simplices. -/
theorem exists_erasible_card_le_iff_exists_gradient_card_le
    {K : _root_.PreAbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (hK : IsTwoDim K) (B : ℕ) :
    (∃ S : Finset (Finset ι), (∀ τ ∈ S, τ ∈ K ∧ τ.card = 3) ∧ S.card ≤ B ∧
        IsErasible (deleteTwoSimplices K (S : Set (Finset ι)))) ↔
      ∃ W : _root_.Digraph (TauCeti.SetLike.Face K),
        IsDiscreteGradientVectorField K W ∧
        (∃ U : Finset (TauCeti.SetLike.Face K), U.card ≤ B ∧
          ∀ τ : TauCeti.SetLike.Face K, τ.1.card = 3 → Digraph.IsUnmatched W τ → τ ∈ U) := by
  classical
  let _ := Fintype.ofFinite (TauCeti.SetLike.Face K)
  have hfin : K.faces.Finite := by
    have hf : Set.Finite (Set.univ : Set (TauCeti.SetLike.Face K)) := Set.finite_univ
    exact (hf.image Subtype.val).subset fun σ hσ => ⟨⟨σ, hσ⟩, trivial, rfl⟩
  constructor
  · rintro ⟨S, _, hScard, her⟩
    obtain ⟨W, hgrad, hunm⟩ :=
      (isErasible_deleteTwoSimplices_iff_exists_gradient hfin hK).mp her
    let U : Finset (TauCeti.SetLike.Face K) :=
      Finset.univ.filter fun τ : TauCeti.SetLike.Face K => τ.1 ∈ S
    have hUcard : U.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn Subtype.val
        (fun τ hτ => (Finset.mem_filter.mp hτ).2) fun _ _ _ _ h => Subtype.ext h
    refine ⟨W, hgrad, U, hUcard.trans hScard, fun τ hτ3 hun => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hunm τ hτ3 hun⟩
  · rintro ⟨W, hgrad, U, hUcard, hunm⟩
    let U3 := U.filter fun τ : TauCeti.SetLike.Face K => τ.1.card = 3
    let S : Finset (Finset ι) := U3.image Subtype.val
    refine ⟨S, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨τ, hτU3, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨τ.2, (Finset.mem_filter.mp hτU3).2⟩
    · exact Finset.card_image_le.trans ((Finset.card_filter_le U _).trans hUcard)
    · rw [isErasible_deleteTwoSimplices_iff_exists_gradient hfin hK]
      refine ⟨W, hgrad, fun τ hτ3 hun => ?_⟩
      have hτU : τ ∈ U := hunm τ hτ3 hun
      exact Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨hτU, hτ3⟩)

-- Non-vacuity witness on a genuinely two-dimensional standard 2-simplex `{0, 1, 2}`.
private example :
    let K := _root_.PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 3))
    IsTwoDim K ∧ IsErasible K := by
  dsimp only
  let τ : Finset (Fin 3) := {0, 1, 2}
  let e : Finset (Fin 3) := {0, 1}
  let K := _root_.PreAbstractSimplicialComplex.simplex τ
  have hK2 : IsTwoDim K := by
    intro σ hσ
    have hsub := (_root_.PreAbstractSimplicialComplex.mem_simplex.mp hσ).2
    exact (Finset.card_le_card hsub).trans (by decide)
  have hfree : _root_.PreAbstractSimplicialComplex.IsFreePair K e τ := by
    refine ⟨?_, ?_, by decide, fun ω hω heω => ?_⟩
    · rw [_root_.PreAbstractSimplicialComplex.mem_simplex]
      exact ⟨by decide, by decide⟩
    · rw [_root_.PreAbstractSimplicialComplex.mem_simplex]
      exact ⟨by decide, Finset.Subset.rfl⟩
    · have hωτ := (_root_.PreAbstractSimplicialComplex.mem_simplex.mp hω).2
      have hle3 : ω.card ≤ 3 := (Finset.card_le_card hωτ).trans (by decide)
      have hge2 : 2 ≤ ω.card := by
        have := Finset.card_le_card heω
        simpa [e] using this
      rcases (show ω.card = 2 ∨ ω.card = 3 by omega) with hc2 | hc3
      · left
        exact (Finset.eq_of_subset_of_card_le heω (by simpa [e] using hc2.le)).symm
      · right
        exact Finset.eq_of_subset_of_card_le hωτ (by simpa [τ] using Nat.le_of_eq hc3.symm)
  have hdim_del : (_root_.PreAbstractSimplicialComplex.deletion K e).dimension ≤ 1 := by
    rw [dimension_le_one_iff_card_le_two]
    intro ω hω
    obtain ⟨hωK, hnot⟩ := _root_.PreAbstractSimplicialComplex.mem_deletion.mp hω
    have hωτ := (_root_.PreAbstractSimplicialComplex.mem_simplex.mp hωK).2
    by_contra hgt2
    have hcard3 : ω.card = 3 := by
      have := (Finset.card_le_card hωτ).trans (show τ.card ≤ 3 by decide)
      omega
    have heq : ω = τ := Finset.eq_of_subset_of_card_le hωτ
      (by simpa [τ] using Nat.le_of_eq hcard3.symm)
    exact hnot (heq ▸ (by decide : e ⊆ τ))
  exact ⟨hK2, (HasTrianglePeeling.cons hfree (by decide) (by decide) (.nil hdim_del)).isErasible⟩

end PreAbstractSimplicialComplex

end Morse

end Papers.arxiv_2603_05406
