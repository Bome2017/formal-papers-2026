module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Orientation.ListAvoiding
public import PaperLib.Combinatorics.SimpleGraph.RichNeighborColoring
public import PaperLib.Combinatorics.SimpleGraph.StarIsolation
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Definitions, Local Lower Bound, and Conflict Graphs for `arXiv:2610.21036`

Foundational definitions and preliminary lemmas from Sections 1–2 of Jiangxu Kong,
"Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), formalized on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Color-class refinement**: `IsEdgeColoringRefinement`, equivalence via equal-color pairs, and
   transitivity/reflexivity.
2. **Local lower bound (`\label{a-local-lower}`)**:
   `exists_richEdge_of_isRichNeighborEdgeColoring`, `local_lower_multigraph`,
   `local_lower_simple`, and `two_mul_minDegree_sub_one_le_richNeighborChromaticIndex`.
3. **Total edge-dominating subgraphs, almost-star forests, and `\label{a-lem-cover}`**:
   `IsTotalEdgeDominating`, `IsLargeStarGraph`, `IsPathFourGraph`, `IsAlmostStarForest`, and
   `isTotalEdgeDominating_iff_isIndepSet_compl` (via canonical `Graph.IsIndepSet`).
4. **Conflict graphs $\Gamma_F$ and monochromatic conflict graphs $B_i$**:
   `IsConflictWitness`, `conflictGraph`, `monoConflictGraph`, and
   `monoConflictGraph_adj_iff_common_adj`.
5. **Nontrivial component counts and $s(n)$**: `nontrivialComponentCount` and
   `minOptimalRichComponents`.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open scoped Graph

/-! ### 1. Color-Class Refinement -/

section Refinement

variable {α β C₁ C₂ C₃ : Type*} {G : Graph α β}

/-- An edge-coloring `φ` of `G` *refines* an edge-coloring `ψ` of `G` if every color class of `φ`
is contained in some color class of `ψ`. -/
def IsEdgeColoringRefinement (φ : G.EdgeColoring C₁) (ψ : G.EdgeColoring C₂) : Prop :=
  ∀ c₁ : C₁, ∃ c₂ : C₂, φ.colorClass c₁ ⊆ ψ.colorClass c₂

/-- Definitional unfolding of `IsEdgeColoringRefinement`. -/
theorem isEdgeColoringRefinement_def (φ : G.EdgeColoring C₁) (ψ : G.EdgeColoring C₂) :
    IsEdgeColoringRefinement φ ψ =
      (∀ c₁ : C₁, ∃ c₂ : C₂, φ.colorClass c₁ ⊆ ψ.colorClass c₂) := by rfl

/-- Characterization of `IsEdgeColoringRefinement`. -/
@[simp, grind =]
theorem isEdgeColoringRefinement_iff {φ : G.EdgeColoring C₁} {ψ : G.EdgeColoring C₂} :
    IsEdgeColoringRefinement φ ψ ↔ ∀ c₁ : C₁, ∃ c₂ : C₂, φ.colorClass c₁ ⊆ ψ.colorClass c₂ :=
  Iff.rfl

/-- If `φ` refines `ψ`, edges receiving the same color under `φ` receive the same color under
`ψ`. -/
theorem IsEdgeColoringRefinement.eq_of_eq {φ : G.EdgeColoring C₁} {ψ : G.EdgeColoring C₂}
    (h : IsEdgeColoringRefinement φ ψ) {e₁ e₂ : E(G)} (heq : φ e₁ = φ e₂) :
    ψ e₁ = ψ e₂ := by
  obtain ⟨c₂, hc₂⟩ := h (φ e₁)
  have h₁ : ψ e₁ = c₂ := hc₂ (by rfl)
  have h₂ : ψ e₂ = c₂ := hc₂ (show e₂ ∈ φ.colorClass (φ e₁) from heq.symm)
  exact h₁.trans h₂.symm

/-- When `C₂` is nonempty, `φ` refines `ψ` iff same-colored edges under `φ` stay same-colored
under `ψ`. -/
theorem isEdgeColoringRefinement_iff_eq [Nonempty C₂] {φ : G.EdgeColoring C₁}
    {ψ : G.EdgeColoring C₂} :
    IsEdgeColoringRefinement φ ψ ↔ ∀ e₁ e₂ : E(G), φ e₁ = φ e₂ → ψ e₁ = ψ e₂ := by
  refine ⟨fun h _ _ heq ↦ h.eq_of_eq heq, fun h c₁ ↦ ?_⟩
  by_cases hne : (φ.colorClass c₁).Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    refine ⟨ψ e₀, fun e he ↦ ?_⟩
    exact h e e₀ (he.trans he₀.symm)
  · obtain ⟨c₂⟩ := ‹Nonempty C₂›
    refine ⟨c₂, fun e he ↦ (hne ⟨e, he⟩).elim⟩

/-- When `G` has at least one edge, `φ` refines `ψ` iff same-colored edges under `φ` stay
same-colored under `ψ`. -/
theorem isEdgeColoringRefinement_iff_eq_of_nonempty [Nonempty E(G)] {φ : G.EdgeColoring C₁}
    {ψ : G.EdgeColoring C₂} :
    IsEdgeColoringRefinement φ ψ ↔ ∀ e₁ e₂ : E(G), φ e₁ = φ e₂ → ψ e₁ = ψ e₂ := by
  have : Nonempty C₂ := ⟨ψ (Classical.arbitrary E(G))⟩
  exact isEdgeColoringRefinement_iff_eq

/-- Every edge-coloring refines itself. -/
theorem IsEdgeColoringRefinement.refl (φ : G.EdgeColoring C₁) :
    IsEdgeColoringRefinement φ φ :=
  fun c₁ ↦ ⟨c₁, Subset.rfl⟩

/-- Color-class refinement is transitive. -/
theorem IsEdgeColoringRefinement.trans {φ : G.EdgeColoring C₁} {ψ : G.EdgeColoring C₂}
    {χ : G.EdgeColoring C₃} (h₁ : IsEdgeColoringRefinement φ ψ)
    (h₂ : IsEdgeColoringRefinement ψ χ) :
    IsEdgeColoringRefinement φ χ := fun c₁ ↦
  let ⟨c₂, hc₂⟩ := h₁ c₁
  let ⟨c₃, hc₃⟩ := h₂ c₂
  ⟨c₃, hc₂.trans hc₃⟩

end Refinement

/-! ### 2. Local Lower Bound (Lemma `a-local-lower`) -/

section LocalLower

/-- If `G.lineGraph` has an edge and `c` is a rich-neighbor edge-coloring of `G`, then `G`
contains a `c`-rich edge. -/
theorem exists_richEdge_of_isRichNeighborEdgeColoring {α β C : Type*} {G : Graph α β}
    {c : G.EdgeColoring C} (hc : G.IsRichNeighborEdgeColoring c)
    (hadj : ∃ e f : E(G), G.lineGraph.Adj e f) :
    ∃ e : E(G), G.IsRichEdge c e := by
  obtain ⟨e, f, hef⟩ := hadj
  obtain ⟨g, _, hg⟩ := (Graph.isRichNeighborEdgeColoring_iff.mp hc) e ⟨f, hef⟩
  exact ⟨g, hg⟩

/-- Simple-graph version of `exists_richEdge_of_isRichNeighborEdgeColoring`. -/
theorem exists_richEdge_of_isRichNeighborEdgeColoring_simple {V C : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling C} (hc : G.IsRichNeighborEdgeColoring c)
    (hadj : ∃ e f : G.edgeSet, G.lineGraph.Adj e f) :
    ∃ e : G.edgeSet, G.IsRichEdge c e := by
  obtain ⟨e, f, hef⟩ := hadj
  obtain ⟨g, _, hg⟩ := (SimpleGraph.isRichNeighborEdgeColoring_iff.mp hc).2 e ⟨f, hef⟩
  exact ⟨g, hg⟩

/-- **Multigraph local lower bound** (`\label{a-local-lower}`): if an edge linking `u` and `v`
is rich under `c : G.EdgeColoring C`, then `d_G(u) + d_G(v) - μ_G(u, v) ≤ |C|`. -/
theorem local_lower_multigraph {α β C : Type*} {G : Graph α β} [G.Loopless] [Finite E(G)]
    [Finite C] {c : G.EdgeColoring C} {e : E(G)} {u v : α} (hlink : G.IsLink e.1 u v)
    (hrich : G.IsRichEdge c e) :
    G.incidenceCount u + G.incidenceCount v - G.edgeMultiplicity u v ≤ Nat.card C := by
  have hinter := (G.isRichEdge_iff_ncard_palette_inter hlink).mp hrich
  have hcard := Set.ncard_union_add_ncard_inter (G.vertexPalette c u) (G.vertexPalette c v)
    (G.finite_vertexPalette c u) (G.finite_vertexPalette c v)
  rw [hinter, G.ncard_vertexPalette_eq_incidenceCount c u,
    G.ncard_vertexPalette_eq_incidenceCount c v] at hcard
  have hle : (G.vertexPalette c u ∪ G.vertexPalette c v).ncard ≤ Nat.card C := by
    rw [← Set.ncard_univ C]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

/-- Degree formulation of `local_lower_multigraph`. -/
theorem local_lower_multigraph_degree {α β C : Type*} {G : Graph α β} [G.Loopless] [Finite E(G)]
    [Finite C] {c : G.EdgeColoring C} {e : E(G)} {u v : α} (hlink : G.IsLink e.1 u v)
    (hrich : G.IsRichEdge c e) :
    G.degree u + G.degree v - G.edgeMultiplicity u v ≤ Nat.card C := by
  rw [G.degree_eq_incidenceCount u, G.degree_eq_incidenceCount v]
  exact local_lower_multigraph hlink hrich

/-- **Simple-graph local lower bound** (`\label{a-local-lower}`): if `u ~ v` is rich in a
proper edge-coloring `c` of a simple graph `G`, then `G.degree u + G.degree v - 1 ≤ |C|`. -/
theorem local_lower_simple {V C : Type*} [Finite C] {G : SimpleGraph V} {c : G.EdgeLabeling C}
    (hc : G.IsProperEdgeColoring c) {u v : V} [Fintype (G.neighborSet u)]
    [Fintype (G.neighborSet v)] (hadj : G.Adj u v) (hrich : G.IsRichEdge c ⟨s(u, v), hadj⟩) :
    G.degree u + G.degree v - 1 ≤ Nat.card C := by
  have hinter : (c.incidentColorSet u ∩ c.incidentColorSet v).ncard = 1 := by
    rw [(SimpleGraph.isRichEdge_iff_incidentColorSet_inter hc rfl).mp hrich, Set.ncard_singleton]
  have hdeg : ∀ (x : V) [Fintype (G.neighborSet x)],
      (c.incidentColorSet x).Finite ∧ (c.incidentColorSet x).ncard = G.degree x := by
    intro x _
    have hbij : (c.incidentColorSet x) = (fun w : G.neighborSet x ↦ c.get x w.1 w.2) '' univ := by
      ext k
      simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, mem_image, mem_univ,
        true_and, Subtype.exists]
      rfl
    have hinj : Function.Injective (fun w : G.neighborSet x ↦ c.get x w.1 w.2) := by
      intro w₁ w₂ hcol
      exact Subtype.ext ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc)
        x w₁.1 w₂.1 w₁.2 w₂.2 hcol)
    refine ⟨hbij ▸ (Set.toFinite _).image _, ?_⟩
    rw [hbij, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree]
  obtain ⟨hfin_u, hcard_u⟩ := hdeg u
  obtain ⟨hfin_v, hcard_v⟩ := hdeg v
  have hsum := Set.ncard_union_add_ncard_inter (c.incidentColorSet u) (c.incidentColorSet v)
    hfin_u hfin_v
  rw [hinter, hcard_u, hcard_v] at hsum
  have hle : (c.incidentColorSet u ∪ c.incidentColorSet v).ncard ≤ Nat.card C := by
    rw [← Set.ncard_univ C]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

/-- Every nonempty finite simple graph `G` with `2 ≤ G.minDegree` satisfies
`2 * G.minDegree - 1 ≤ G.richNeighborChromaticIndex` (`\label{a-local-lower}`). -/
theorem two_mul_minDegree_sub_one_le_richNeighborChromaticIndex {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) :
    ((2 * G.minDegree - 1 : ℕ) : ℕ∞) ≤ G.richNeighborChromaticIndex := by
  rw [SimpleGraph.le_richNeighborChromaticIndex_iff]
  intro n c hc
  rw [Nat.cast_le]
  let u₀ : V := Classical.arbitrary V
  have hdeg0 : 1 < (G.neighborFinset u₀).card := by
    have := G.minDegree_le_degree u₀
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp hdeg0
  rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
  let e₁ : G.edgeSet := ⟨s(u₀, v₁), hv₁⟩
  let e₂ : G.edgeSet := ⟨s(u₀, v₂), hv₂⟩
  have hne : e₁ ≠ e₂ := by
    intro heq
    have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
    rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
    · exact hv12 h
    · exact (G.ne_of_adj hv₂) h
  have hadj : G.lineGraph.Adj e₁ e₂ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, u₀, Sym2.mem_mk_left u₀ v₁,
      Sym2.mem_mk_left u₀ v₂⟩
  obtain ⟨⟨s, hs⟩, hrich⟩ :=
    exists_richEdge_of_isRichNeighborEdgeColoring_simple hc ⟨e₁, e₂, hadj⟩
  induction s using Sym2.inductionOn with
  | hf u v =>
    have hlow := local_lower_simple hc.isProperEdgeColoring (u := u) (v := v) hs hrich
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlow
    have hdu := G.minDegree_le_degree u
    have hdv := G.minDegree_le_degree v
    omega

end LocalLower

/-! ### 3. Total Edge-Dominating Subgraphs, Almost-Star Forests, and Lemma `a-lem-cover` -/

section TotalEdgeDominating

variable {α β : Type*}

/-- A subgraph `F ≤ G` is *total edge-dominating* if every edge of `G` is adjacent (in `G`) to
some edge of `F`. -/
def IsTotalEdgeDominating (G F : Graph α β) : Prop :=
  F ≤ G ∧ ∀ ⦃e : β⦄, e ∈ E(G) → ∃ h ∈ E(F), h ≠ e ∧ ∃ x : α, G.Inc e x ∧ G.Inc h x

/-- Definitional unfolding of `IsTotalEdgeDominating`. -/
theorem isTotalEdgeDominating_def (G F : Graph α β) :
    IsTotalEdgeDominating G F =
      (F ≤ G ∧ ∀ ⦃e : β⦄, e ∈ E(G) → ∃ h ∈ E(F), h ≠ e ∧ ∃ x : α, G.Inc e x ∧ G.Inc h x) :=
  by rfl

/-- Characterization of `IsTotalEdgeDominating`. -/
@[simp, grind =]
theorem isTotalEdgeDominating_iff {G F : Graph α β} :
    IsTotalEdgeDominating G F ↔
      F ≤ G ∧ ∀ ⦃e : β⦄, e ∈ E(G) → ∃ h ∈ E(F), h ≠ e ∧ ∃ x : α, G.Inc e x ∧ G.Inc h x :=
  Iff.rfl

/-- A total edge-dominating subgraph is a subgraph of `G`. -/
theorem IsTotalEdgeDominating.le {G F : Graph α β} (h : IsTotalEdgeDominating G F) : F ≤ G :=
  h.1

/-- Every edge of `G` is adjacent to an edge of a total edge-dominating subgraph `F`. -/
theorem IsTotalEdgeDominating.exists_adj_edge {G F : Graph α β} (h : IsTotalEdgeDominating G F)
    {e : β} (he : e ∈ E(G)) :
    ∃ f ∈ E(F), f ≠ e ∧ ∃ x : α, G.Inc e x ∧ G.Inc f x :=
  h.2 he

/-- If `F` is total edge-dominating in `G` and every edge of `F` is rich under `c`, then `c` is a
rich-neighbor edge-coloring of `G`. -/
theorem IsTotalEdgeDominating.isRichNeighbor_of_forall_rich {G F : Graph α β} {C : Type*}
    {c : G.EdgeColoring C} (hdom : IsTotalEdgeDominating G F)
    (hrich : ∀ (h : β) (hh : h ∈ E(F)), G.IsRichEdge c ⟨h, hdom.le.edgeSet_mono hh⟩) :
    G.IsRichNeighborEdgeColoring c := by
  rw [Graph.isRichNeighborEdgeColoring_iff]
  intro e _
  obtain ⟨h, hhF, hne, x, hex, hhx⟩ := hdom.exists_adj_edge e.2
  let h' : E(G) := ⟨h, hdom.le.edgeSet_mono hhF⟩
  have heh' : e ≠ h' := fun h_eq ↦ hne (congrArg Subtype.val h_eq).symm
  exact ⟨h', Graph.lineGraph_adj.mpr ⟨heh', x, hex, hhx⟩, hrich h hhF⟩

/-- A *large star* is a simple connected multigraph with at least two edges and a center vertex
incident to every edge. -/
def IsLargeStarGraph (F : Graph α β) : Prop :=
  F.Simple ∧ F.Connected ∧ 2 ≤ E(F).ncard ∧ ∃ c ∈ V(F), ∀ ⦃e : β⦄, e ∈ E(F) → F.Inc e c

/-- Definitional unfolding of `IsLargeStarGraph`. -/
theorem isLargeStarGraph_def (F : Graph α β) :
    IsLargeStarGraph F =
      (F.Simple ∧ F.Connected ∧ 2 ≤ E(F).ncard ∧
        ∃ c ∈ V(F), ∀ ⦃e : β⦄, e ∈ E(F) → F.Inc e c) := by rfl

/-- Characterization of `IsLargeStarGraph`. -/
@[simp, grind =]
theorem isLargeStarGraph_iff {F : Graph α β} :
    IsLargeStarGraph F ↔
      F.Simple ∧ F.Connected ∧ 2 ≤ E(F).ncard ∧ ∃ c ∈ V(F), ∀ ⦃e : β⦄, e ∈ E(F) → F.Inc e c :=
  Iff.rfl

/-- A large star is simple. -/
theorem IsLargeStarGraph.simple {F : Graph α β} (hF : IsLargeStarGraph F) : F.Simple := hF.1

/-- A large star is loopless. -/
theorem IsLargeStarGraph.loopless {F : Graph α β} (hF : IsLargeStarGraph F) : F.Loopless :=
  hF.1.toLoopless

/-- A large star is connected. -/
theorem IsLargeStarGraph.connected {F : Graph α β} (hF : IsLargeStarGraph F) : F.Connected :=
  hF.2.1

/-- A large star has at least two edges. -/
theorem IsLargeStarGraph.two_le_edgeSet_ncard {F : Graph α β} (hF : IsLargeStarGraph F) :
    2 ≤ E(F).ncard := hF.2.2.1

/-- A large star has finitely many edges (since `2 ≤ E(F).ncard`). -/
theorem IsLargeStarGraph.finite_edgeSet {F : Graph α β} (hF : IsLargeStarGraph F) : E(F).Finite :=
  Set.finite_of_ncard_pos (by have := hF.two_le_edgeSet_ncard; omega)

/-- A large star has at least one edge. -/
theorem IsLargeStarGraph.nonempty_edgeSet {F : Graph α β} (hF : IsLargeStarGraph F) :
    E(F).Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by have := hF.two_le_edgeSet_ncard; omega)

/-- A large star has a center incident to every edge. -/
theorem IsLargeStarGraph.exists_center {F : Graph α β} (hF : IsLargeStarGraph F) :
    ∃ c ∈ V(F), ∀ ⦃e : β⦄, e ∈ E(F) → F.Inc e c := hF.2.2.2

/-- Every large star is a forest. -/
theorem IsLargeStarGraph.isForest {F : Graph α β} (hF : IsLargeStarGraph F) : F.IsForest := by
  have : F.Simple := hF.simple
  obtain ⟨c, _, hc_inc⟩ := hF.exists_center
  rw [Graph.isForest_def]
  intro u p hp
  cases p with
  | nil => exact Graph.Walk.not_isCycle_nil hp
  | @cons _ v₁ _ e₁ h₁ q =>
    obtain ⟨hq_path, he₁_notMem⟩ := (Graph.Walk.cons_isCycle_iff e₁ h₁ q).mp hp
    cases q with
    | nil => exact this.toLoopless.not_isLoopAt e₁ u h₁
    | @cons _ v₂ _ e₂ h₂ r =>
      cases r with
      | nil =>
        have heq := this.eq_of_isLink h₁ h₂.symm
        exact he₁_notMem (by simp [heq])
      | @cons _ v₃ _ e₃ h₃ s =>
        have hnodup : (v₁ :: v₂ :: s.support).Nodup := by
          have h := hq_path.support_nodup
          rwa [Graph.Walk.support_cons, Graph.Walk.support_cons] at h
        have huv₁ : u ≠ v₁ := fun h ↦ by
          subst h; exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem v₂ s.end_mem_support)
        have huv₂ : u ≠ v₂ := fun h ↦ by
          subst h; exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 s.end_mem_support
        have hv₁₂ : v₁ ≠ v₂ := fun h ↦ by
          subst h; exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
        have hv₁₃ : v₁ ≠ v₃ := fun h ↦ by
          subst h
          exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem v₂ s.start_mem_support)
        have hc₁ : c = u ∨ c = v₁ := (hc_inc h₁.edge_mem).eq_or_eq_of_isLink h₁
        have hc₂ : c = v₁ ∨ c = v₂ := (hc_inc h₂.edge_mem).eq_or_eq_of_isLink h₂
        have hc₃ : c = v₂ ∨ c = v₃ := (hc_inc h₃.edge_mem).eq_or_eq_of_isLink h₃
        rcases hc₁ with rfl | rfl
        · rcases hc₂ with h | h
          · exact (huv₁ h).elim
          · exact (huv₂ h).elim
        · rcases hc₃ with h | h
          · exact (hv₁₂ h).elim
          · exact (hv₁₃ h).elim

private lemma largeStar_leaf_spec {F : Graph α β} (hF : IsLargeStarGraph F) {c v : α}
    (hc_inc : ∀ ⦃e : β⦄, e ∈ E(F) → F.Inc e c) (hv : v ∈ V(F)) (hvc : v ≠ c) :
    F.incidenceCount v = 1 ∧ ∀ ⦃e : β⦄, F.Inc e v → F.IsLink e c v := by
  have : F.Simple := hF.simple
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hF.connected.reachable hv (by
    obtain ⟨e₀, he₀⟩ := hF.nonempty_edgeSet
    exact (hc_inc he₀).vertex_mem))
  have hex_inc : ∃ e₀ : β, F.Inc e₀ v := by
    cases p with
    | nil => exact (hvc rfl).elim
    | cons e₀ h₀ _ => exact ⟨e₀, h₀.inc_left⟩
  have hlink : ∀ ⦃e : β⦄, F.Inc e v → F.IsLink e c v := by
    intro e hev
    obtain ⟨w, hew⟩ := hc_inc hev.edge_mem
    have hvw := hev.eq_or_eq_of_isLink hew
    rcases hvw with rfl | rfl
    · exact (hvc rfl).elim
    · exact hew
  obtain ⟨e₀, he₀⟩ := hex_inc
  have hset : F.incidenceSet v = {e₀} := by
    ext e
    refine ⟨fun he ↦ ?_, fun he ↦ he ▸ he₀⟩
    exact (hlink he).eq (hlink he₀)
  refine ⟨?_, hlink⟩
  rw [Graph.incidenceCount_def, hset, Set.ncard_singleton]

/-- In a large star, there is a unique center `c ∈ V(F)` with `2 ≤ F.incidenceCount c`, and every
other vertex `v ∈ V(F) \ {c}` is a leaf of incidence count `1` linked only to `c`. -/
theorem IsLargeStarGraph.exists_unique_center {F : Graph α β} (hF : IsLargeStarGraph F) :
    ∃ c ∈ V(F), 2 ≤ F.incidenceCount c ∧ (∀ c' ∈ V(F), 2 ≤ F.incidenceCount c' → c' = c) ∧
      (∀ v ∈ V(F) \ {c}, F.incidenceCount v = 1 ∧ ∀ ⦃e : β⦄, F.Inc e v → F.IsLink e c v) ∧
      (∀ ⦃e : β⦄, e ∈ E(F) → F.Inc e c) := by
  obtain ⟨c, hcV, hc_inc⟩ := hF.exists_center
  have hinc_c : F.incidenceSet c = E(F) :=
    Set.Subset.antisymm (F.incidenceSet_subset_edgeSet c) (fun _ he ↦ hc_inc he)
  have hc_deg : 2 ≤ F.incidenceCount c := by
    rw [Graph.incidenceCount_def, hinc_c]
    exact hF.two_le_edgeSet_ncard
  refine ⟨c, hcV, hc_deg, fun c' hc'V hc'_deg ↦ ?_, fun v ⟨hv, hvc⟩ ↦ ?_, hc_inc⟩
  · by_contra hc'ne
    have h1 := (largeStar_leaf_spec hF hc_inc hc'V hc'ne).1
    omega
  · exact largeStar_leaf_spec hF hc_inc hv (Set.mem_singleton_iff.not.mp hvc)

/-- Unique-existence formulation of the center of a large star. -/
theorem IsLargeStarGraph.existsUnique_center {F : Graph α β} (hF : IsLargeStarGraph F) :
    ∃! c : α, c ∈ V(F) ∧ 2 ≤ F.incidenceCount c := by
  obtain ⟨c, hcV, hc_deg, huniq, _, _⟩ := hF.exists_unique_center
  exact ⟨c, ⟨hcV, hc_deg⟩, fun c' ⟨hc'V, hc'_deg⟩ ↦ huniq c' hc'V hc'_deg⟩

/-- The incidence count at the center of a large star equals `E(F).ncard`. -/
theorem IsLargeStarGraph.incidenceCount_center_eq_ncard {F : Graph α β} (hF : IsLargeStarGraph F)
    {c : α} (hcV : c ∈ V(F)) (hc_deg : 2 ≤ F.incidenceCount c) :
    F.incidenceCount c = E(F).ncard := by
  obtain ⟨c₀, _, _, huniq, _, hc₀_inc⟩ := hF.exists_unique_center
  have hceq := huniq c hcV hc_deg
  subst hceq
  have hinc_c : F.incidenceSet c = E(F) :=
    Set.Subset.antisymm (F.incidenceSet_subset_edgeSet c) (fun _ he ↦ hc₀_inc he)
  rw [Graph.incidenceCount_def, hinc_c]

/-- A large star has no isolated vertices. -/
theorem IsLargeStarGraph.no_isolated_vertices {F : Graph α β} (hF : IsLargeStarGraph F)
    {v : α} (hv : v ∈ V(F)) : ∃ e : β, F.Inc e v := by
  obtain ⟨c, _, _, _, hleaves, hc_inc⟩ := hF.exists_unique_center
  by_cases hvc : v = c
  · subst hvc
    obtain ⟨e, he⟩ := hF.nonempty_edgeSet
    exact ⟨e, hc_inc he⟩
  · have h1 := (hleaves v ⟨hv, Set.mem_singleton_iff.not.mpr hvc⟩).1
    rw [Graph.incidenceCount_def] at h1
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (s := F.incidenceSet v) (by omega)
    exact ⟨e, he⟩

/-- A large star has finitely many vertices. -/
theorem IsLargeStarGraph.finite_vertexSet {F : Graph α β} (hF : IsLargeStarGraph F) :
    V(F).Finite := by
  obtain ⟨c, _, _, _, _, hc_inc⟩ := hF.exists_unique_center
  have : F.Loopless := hF.loopless
  have hsub : V(F) ⊆ insert c (⋃ e ∈ E(F), {x : α | F.Inc e x}) := by
    intro v hv
    by_cases hvc : v = c
    · subst hvc
      exact Set.mem_insert v _
    · obtain ⟨e, hev⟩ := hF.no_isolated_vertices hv
      exact Set.mem_insert_of_mem c (Set.mem_iUnion₂.mpr ⟨e, hev.edge_mem, hev⟩)
  refine (Set.Finite.insert c (hF.finite_edgeSet.biUnion fun e he ↦ ?_)).subset hsub
  obtain ⟨x, y, hxy⟩ := F.exists_isLink_of_mem_edgeSet he
  have hpair : {z : α | F.Inc e z} ⊆ {x, y} := fun z hz ↦ hz.eq_or_eq_of_isLink hxy
  exact (Set.finite_singleton y |>.insert x).subset hpair

/-- A multigraph `F` is a *$P_4$ graph* if it is isomorphic to
`Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)`. -/
def IsPathFourGraph (F : Graph α β) : Prop :=
  Nonempty (F.Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)))

/-- Definitional unfolding of `IsPathFourGraph`. -/
theorem isPathFourGraph_def (F : Graph α β) :
    IsPathFourGraph F =
      Nonempty (F.Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph 4))) := by rfl

/-- Characterization of `IsPathFourGraph`. -/
@[simp, grind =]
theorem isPathFourGraph_iff {F : Graph α β} :
    IsPathFourGraph F ↔
      Nonempty (F.Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph 4))) := Iff.rfl

private lemma simple_ofSimpleGraph {V : Type*} (H : SimpleGraph V) :
    (Graph.ofSimpleGraph H).Simple where
  not_isLoopAt e x := by simp
  eq_of_isLink e f x y he hf := by
    simp only [Graph.ofSimpleGraph_isLink] at he hf
    exact he.1.trans hf.1.symm

private lemma connected_ofSimpleGraph_pathGraph_four :
    (Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  rw [SimpleGraph.reachable_ofSimpleGraph_iff]
  exact (SimpleGraph.connected_pathGraph.mpr (by decide)).preconnected x y

private lemma isForest_ofSimpleGraph_pathGraph_four :
    (Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)).IsForest := by
  rw [Graph.isForest_def]
  intro u p hp
  exact SimpleGraph.isAcyclic_pathGraph 4 p.toSimpleGraph
    ((Graph.Walk.isCycle_toSimpleGraph_iff p).mpr hp)

/-- Every $P_4$ graph is simple. -/
theorem IsPathFourGraph.simple {F : Graph α β} (hF : IsPathFourGraph F) : F.Simple := by
  obtain ⟨φ⟩ := hF
  have hP4 := simple_ofSimpleGraph (SimpleGraph.pathGraph 4)
  have : F.Loopless := ⟨fun e x hloop ↦ hP4.not_isLoopAt _ _
    ((φ.map_isLoopAt_iff_degree ⟨e, hloop.edge_mem⟩ ⟨x, hloop.left_mem⟩).mpr hloop)⟩
  exact ⟨fun e f x y he hf ↦ Subtype.ext_iff.mp (φ.edgeEquiv.injective
    (Subtype.ext (hP4.eq_of_isLink (φ.map_isLink he) (φ.map_isLink hf))))⟩

/-- Every $P_4$ graph is loopless. -/
theorem IsPathFourGraph.loopless {F : Graph α β} (hF : IsPathFourGraph F) : F.Loopless :=
  hF.simple.toLoopless

/-- Every $P_4$ graph is connected. -/
theorem IsPathFourGraph.connected {F : Graph α β} (hF : IsPathFourGraph F) : F.Connected := by
  obtain ⟨φ⟩ := hF
  rw [Graph.connected_iff_forall_reachable]
  have hP4 := connected_ofSimpleGraph_pathGraph_four
  refine ⟨⟨(φ.vertexEquiv.symm ⟨0, Set.mem_univ _⟩).1, (φ.vertexEquiv.symm _).2⟩, ?_⟩
  intro x y hx hy
  exact (φ.reachable_iff ⟨x, hx⟩ ⟨y, hy⟩).mp
    (hP4.reachable (φ.vertexEquiv ⟨x, hx⟩).2 (φ.vertexEquiv ⟨y, hy⟩).2)

/-- Every $P_4$ graph is a forest. -/
theorem IsPathFourGraph.isForest {F : Graph α β} (hF : IsPathFourGraph F) : F.IsForest := by
  obtain ⟨φ⟩ := hF
  rw [Graph.isForest_def]
  intro u p hp
  cases p with
  | nil => exact Graph.Walk.not_isCycle_nil hp
  | @cons _ v _ e h q =>
    have hu : u ∈ V(F) := h.left_mem
    have hcyc := (φ.isCycle_mapWalk (x := ⟨u, hu⟩) (Graph.Walk.cons e h q)).mpr hp
    exact Graph.isForest_def.mp isForest_ofSimpleGraph_pathGraph_four _ hcyc

/-- Every $P_4$ graph has finitely many vertices. -/
theorem IsPathFourGraph.finite_vertexSet {F : Graph α β} (hF : IsPathFourGraph F) :
    V(F).Finite := by
  obtain ⟨φ⟩ := hF
  have : Finite V(F) := Finite.of_equiv _ φ.vertexEquiv.symm
  exact Set.finite_coe_iff.mp this

/-- Every $P_4$ graph has exactly `4` vertices. -/
theorem IsPathFourGraph.ncard_vertexSet_eq_four {F : Graph α β} (hF : IsPathFourGraph F) :
    V(F).ncard = 4 := by
  obtain ⟨φ⟩ := hF
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ.vertexEquiv, Graph.vertexSet_ofSimpleGraph,
    Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every $P_4$ graph has finitely many edges. -/
theorem IsPathFourGraph.finite_edgeSet {F : Graph α β} (hF : IsPathFourGraph F) :
    E(F).Finite := by
  obtain ⟨φ⟩ := hF
  have : Finite E(F) := Finite.of_equiv _ φ.edgeEquiv.symm
  exact Set.finite_coe_iff.mp this

/-- Every $P_4$ graph has exactly `3` edges. -/
theorem IsPathFourGraph.ncard_edgeSet_eq_three {F : Graph α β} (hF : IsPathFourGraph F) :
    E(F).ncard = 3 := by
  obtain ⟨φ⟩ := hF
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ.edgeEquiv, Graph.edgeSet_ofSimpleGraph,
    Nat.card_coe_set_eq]
  have htree : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hcard := htree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

/-- Every $P_4$ graph has at least `2` edges. -/
theorem IsPathFourGraph.two_le_edgeSet_ncard {F : Graph α β} (hF : IsPathFourGraph F) :
    2 ≤ E(F).ncard := by
  rw [hF.ncard_edgeSet_eq_three]
  omega

/-- Every vertex of a $P_4$ graph has incidence count `1` or `2`. -/
theorem IsPathFourGraph.incidenceCount_eq_one_or_two {F : Graph α β} (hF : IsPathFourGraph F)
    {v : α} (hv : v ∈ V(F)) : F.incidenceCount v = 1 ∨ F.incidenceCount v = 2 := by
  obtain ⟨φ⟩ := hF
  have hcard :
      F.incidenceCount v = (SimpleGraph.pathGraph 4).degree (φ.vertexEquiv ⟨v, hv⟩).1 := by
    rw [Graph.incidenceCount_def]
    calc
      (F.incidenceSet v).ncard =
          ((Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)).incidenceSet
            (φ.vertexEquiv ⟨v, hv⟩)).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr (φ.incidenceSetEquiv ⟨v, hv⟩)
      _ = (Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)).incidenceCount
            (φ.vertexEquiv ⟨v, hv⟩).1 := (Graph.incidenceCount_def _ _).symm
      _ = (SimpleGraph.pathGraph 4).degree (φ.vertexEquiv ⟨v, hv⟩).1 :=
        Graph.incidenceCount_ofSimpleGraph (SimpleGraph.pathGraph 4) _
  rw [hcard]
  have hfin : ∀ i : Fin 4,
      (SimpleGraph.pathGraph 4).degree i = 1 ∨ (SimpleGraph.pathGraph 4).degree i = 2 :=
    fun i ↦ by fin_cases i <;> decide
  exact hfin _

/-- A $P_4$ graph has no isolated vertices. -/
theorem IsPathFourGraph.no_isolated_vertices {F : Graph α β} (hF : IsPathFourGraph F)
    {v : α} (hv : v ∈ V(F)) : ∃ e : β, F.Inc e v := by
  have h12 := hF.incidenceCount_eq_one_or_two hv
  rw [Graph.incidenceCount_def] at h12
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (s := F.incidenceSet v)
    (by rcases h12 with h | h <;> omega)
  exact ⟨e, he⟩

/-- The set of internal vertices `{v : α | 2 ≤ F.incidenceCount v}` of a $P_4$ graph has
cardinality `2`. -/
theorem IsPathFourGraph.ncard_internal_vertices_eq_two {F : Graph α β} (hF : IsPathFourGraph F) :
    {v : α | 2 ≤ F.incidenceCount v}.ncard = 2 := by
  obtain ⟨φ⟩ := hF
  have hmem : ∀ v : α, 2 ≤ F.incidenceCount v → v ∈ V(F) := fun v hv ↦ by
    by_contra hnot
    have hemp : F.incidenceSet v = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ he ↦ hnot he.vertex_mem
    have h0 : F.incidenceCount v = 0 := by rw [Graph.incidenceCount_def, hemp, Set.ncard_empty]
    omega
  have hdeg : ∀ (v : α) (hv : v ∈ V(F)),
      F.incidenceCount v = (SimpleGraph.pathGraph 4).degree (φ.vertexEquiv ⟨v, hv⟩).1 := by
    intro v hv
    rw [Graph.incidenceCount_def, ← Nat.card_coe_set_eq,
      Nat.card_congr (φ.incidenceSetEquiv ⟨v, hv⟩), Nat.card_coe_set_eq,
      ← Graph.incidenceCount_def, Graph.incidenceCount_ofSimpleGraph]
  have hbij : {v : α | 2 ≤ F.incidenceCount v}.ncard = ({1, 2} : Set (Fin 4)).ncard := by
    refine Set.ncard_congr (fun v hv ↦ (φ.vertexEquiv ⟨v, hmem v hv⟩).1) ?_ ?_ ?_
    · intro v hv
      have hi : ∀ i : Fin 4, 2 ≤ (SimpleGraph.pathGraph 4).degree i →
          i ∈ ({1, 2} : Set (Fin 4)) := fun i hi ↦ by
        fin_cases i <;> first | exact absurd hi (by decide) | simp
      exact hi _ (hdeg v (hmem v hv) ▸ hv)
    · intro v₁ v₂ hv₁ hv₂ heq
      have hsub : (⟨v₁, hmem v₁ hv₁⟩ : V(F)) = ⟨v₂, hmem v₂ hv₂⟩ :=
        φ.vertexEquiv.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
    · intro i hi
      let w : V(Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)) := ⟨i, Set.mem_univ i⟩
      let v : V(F) := φ.vertexEquiv.symm w
      refine ⟨v.1, ?_, ?_⟩
      · change 2 ≤ F.incidenceCount v.1
        rw [hdeg v.1 v.2]
        have hvw : (φ.vertexEquiv v).1 = i := by simp [v, w]
        rw [hvw]
        rcases hi with rfl | rfl <;> decide
      · simp [v, w]
  rw [hbij, Set.ncard_pair (by decide)]

/-- The set of internal vertices `{v : α | 2 ≤ F.incidenceCount v}` of a $P_4$ graph has
cardinality at most `2`. -/
theorem IsPathFourGraph.ncard_internal_vertices_le_two {F : Graph α β} (hF : IsPathFourGraph F) :
    {v : α | 2 ≤ F.incidenceCount v}.ncard ≤ 2 :=
  hF.ncard_internal_vertices_eq_two.le

/-- The set of internal vertices `{v : α | 2 ≤ F.incidenceCount v}` of a $P_4$ graph is finite. -/
theorem IsPathFourGraph.finite_internal_vertices {F : Graph α β} (hF : IsPathFourGraph F) :
    {v : α | 2 ≤ F.incidenceCount v}.Finite :=
  Set.finite_of_ncard_pos (by rw [hF.ncard_internal_vertices_eq_two]; decide)

/-- A large star cannot be a $P_4$ graph. -/
theorem IsLargeStarGraph.not_isPathFourGraph {F : Graph α β} (hS : IsLargeStarGraph F) :
    ¬ IsPathFourGraph F := by
  intro hP
  obtain ⟨c, hcV, hc_deg, _, hleaves, _⟩ := hS.exists_unique_center
  have hP_int := hP.ncard_internal_vertices_eq_two
  obtain ⟨u, hu_int, huc⟩ : ∃ u ∈ {v : α | 2 ≤ F.incidenceCount v}, u ≠ c := by
    by_contra hnone
    push Not at hnone
    have hsub : {v : α | 2 ≤ F.incidenceCount v} ⊆ {c} := hnone
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton c)
    rw [hP_int, Set.ncard_singleton] at hle
    omega
  have huV : u ∈ V(F) := by
    by_contra hunot
    have hemp : F.incidenceSet u = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ he ↦ hunot he.vertex_mem
    have h0 : F.incidenceCount u = 0 := by rw [Graph.incidenceCount_def, hemp, Set.ncard_empty]
    have : 2 ≤ F.incidenceCount u := hu_int
    omega
  have h1 := (hleaves u ⟨huV, Set.mem_singleton_iff.not.mpr huc⟩).1
  have h2 : 2 ≤ F.incidenceCount u := hu_int
  omega

/-- A $P_4$ graph cannot be a large star. -/
theorem IsPathFourGraph.not_isLargeStarGraph {F : Graph α β} (hP : IsPathFourGraph F) :
    ¬ IsLargeStarGraph F := fun hS ↦ hS.not_isPathFourGraph hP

/-- An *almost-star forest* in `G` is a simple forest subgraph `F ≤ G` whose connected components
are large stars, except possibly for at most one component isomorphic to `P_4`. -/
def IsAlmostStarForest (G F : Graph α β) : Prop :=
  F ≤ G ∧ F.Simple ∧ F.IsForest ∧
    (∀ C : F.ConnectedComponent, IsLargeStarGraph C.1 ∨ IsPathFourGraph C.1) ∧
    (∀ C₁ C₂ : F.ConnectedComponent, IsPathFourGraph C₁.1 → IsPathFourGraph C₂.1 → C₁ = C₂)

/-- Definitional unfolding of `IsAlmostStarForest`. -/
theorem isAlmostStarForest_def (G F : Graph α β) :
    IsAlmostStarForest G F =
      (F ≤ G ∧ F.Simple ∧ F.IsForest ∧
        (∀ C : F.ConnectedComponent, IsLargeStarGraph C.1 ∨ IsPathFourGraph C.1) ∧
        (∀ C₁ C₂ : F.ConnectedComponent,
          IsPathFourGraph C₁.1 → IsPathFourGraph C₂.1 → C₁ = C₂)) := by rfl

/-- Characterization of `IsAlmostStarForest`. -/
@[simp, grind =]
theorem isAlmostStarForest_iff {G F : Graph α β} :
    IsAlmostStarForest G F ↔
      F ≤ G ∧ F.Simple ∧ F.IsForest ∧
        (∀ C : F.ConnectedComponent, IsLargeStarGraph C.1 ∨ IsPathFourGraph C.1) ∧
        (∀ C₁ C₂ : F.ConnectedComponent, IsPathFourGraph C₁.1 → IsPathFourGraph C₂.1 → C₁ = C₂) :=
  Iff.rfl

/-- An almost-star forest of `G` is a subgraph of `G`. -/
theorem IsAlmostStarForest.le {G F : Graph α β} (h : IsAlmostStarForest G F) : F ≤ G := h.1

/-- An almost-star forest is simple. -/
theorem IsAlmostStarForest.simple {G F : Graph α β} (h : IsAlmostStarForest G F) : F.Simple :=
  h.2.1

/-- An almost-star forest is loopless. -/
theorem IsAlmostStarForest.loopless {G F : Graph α β} (h : IsAlmostStarForest G F) : F.Loopless :=
  h.2.1.toLoopless

/-- An almost-star forest is a forest. -/
theorem IsAlmostStarForest.isForest {G F : Graph α β} (h : IsAlmostStarForest G F) : F.IsForest :=
  h.2.2.1

/-- Every connected component of an almost-star forest is a large star or a $P_4$ graph. -/
theorem IsAlmostStarForest.component_isLargeStar_or_isPathFour {G F : Graph α β}
    (h : IsAlmostStarForest G F) (C : F.ConnectedComponent) :
    IsLargeStarGraph C.1 ∨ IsPathFourGraph C.1 := h.2.2.2.1 C

/-- An almost-star forest has at most one $P_4$ component. -/
theorem IsAlmostStarForest.unique_pathFour_component {G F : Graph α β}
    (h : IsAlmostStarForest G F) {C₁ C₂ : F.ConnectedComponent}
    (h₁ : IsPathFourGraph C₁.1) (h₂ : IsPathFourGraph C₂.1) : C₁ = C₂ :=
  h.2.2.2.2 C₁ C₂ h₁ h₂

/-- Every connected component of an almost-star forest has at least `2` edges. -/
theorem IsAlmostStarForest.two_le_edgeSet_ncard_component {G F : Graph α β}
    (h : IsAlmostStarForest G F) (C : F.ConnectedComponent) : 2 ≤ E(C.1).ncard := by
  rcases h.component_isLargeStar_or_isPathFour C with hS | hP
  · exact hS.two_le_edgeSet_ncard
  · exact hP.two_le_edgeSet_ncard

/-- An almost-star forest has no isolated vertices. -/
theorem IsAlmostStarForest.no_isolated_vertices {G F : Graph α β} (h : IsAlmostStarForest G F)
    {v : α} (hv : v ∈ V(F)) : ∃ e : β, F.Inc e v := by
  let C := F.connectedComponentOf v hv
  have hvC : v ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hv
  obtain ⟨e, he⟩ : ∃ e : β, C.1.Inc e v := by
    rcases h.component_isLargeStar_or_isPathFour C with hS | hP
    · exact hS.no_isolated_vertices hvC
    · exact hP.no_isolated_vertices hvC
  exact ⟨e, he.mono C.property.le⟩

/-- **Lemma `a-lem-cover`**: if `F ≤ G` is a simple forest each of whose components has at least
`2` edges, then `F` is total edge-dominating in `G` iff `V(G) \ V(F)` is independent in `G`. -/
theorem isTotalEdgeDominating_iff_isIndepSet_compl {G F : Graph α β}
    (hFG : F ≤ G) (hFsim : F.Simple) (hFfor : F.IsForest)
    (hcomp : ∀ C : F.ConnectedComponent, 2 ≤ E(C.1).ncard) :
    IsTotalEdgeDominating G F ↔ G.IsIndepSet (V(G) \ V(F)) := by
  refine ⟨fun hdom ↦ Graph.isIndepSet_iff.mpr ⟨Set.sdiff_subset, fun x hx y hy ⟨_, hxy⟩ ↦ ?_⟩,
      fun hind ↦ ⟨hFG, ?_⟩⟩
  · obtain ⟨h, hhF, _, z, hez, hhz⟩ := hdom.exists_adj_edge hxy.edge_mem
    have hzF : z ∈ V(F) := ((hFG.inc_congr hhF).mpr hhz).vertex_mem
    rcases hez.eq_or_eq_of_isLink hxy with rfl | rfl
    · exact hx.2 hzF
    · exact hy.2 hzF
  · intro e heG
    by_cases heF : e ∈ E(F)
    · obtain ⟨u, v, huv⟩ := F.exists_isLink_of_mem_edgeSet heF
      let C := F.connectedComponentOf u huv.left_mem
      have : C.1.Loopless := hFsim.toLoopless.anti C.property.le
      have huC : u ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self huv.left_mem
      have hvC : v ∈ V(C.1) := (Graph.mem_vertexSet_connectedComponentOf_iff huv.left_mem).mpr
        huv.reachable
      have heC : C.1.IsLink e u v := C.property.isInducedSubgraph.isLink_of_mem_mem huv huC hvC
      have hcard := hcomp C
      have hne_sdiff : (E(C.1) \ {e}).Nonempty := by
        refine Set.nonempty_of_ncard_ne_zero ?_
        rw [Set.ncard_sdiff_singleton_of_mem heC.edge_mem]
        omega
      obtain ⟨h, hhC, hne⟩ := hne_sdiff
      obtain ⟨u', v', hu'v'⟩ := C.1.exists_isLink_of_mem_edgeSet hhC
      have hne_end : ∃ w : α, w ∈ V(C.1) ∧ C.1.Inc h w ∧ w ≠ u ∧ w ≠ v := by
        by_cases hu'u : u' = u
        · by_cases hv'v : v' = v
          · exfalso
            exact hne (hFfor.eq_of_isLink huv (hu'u ▸ hv'v ▸ hu'v'.mono C.property.le))
          · exact ⟨v', hu'v'.right_mem, hu'v'.inc_right, hu'u ▸ hu'v'.ne.symm, hv'v⟩
        · by_cases hu'v : u' = v
          · by_cases hv'u : v' = u
            · exfalso
              exact hne (hFfor.eq_of_isLink huv (hu'v ▸ hv'u ▸ hu'v'.mono C.property.le).symm)
            · exact ⟨v', hu'v'.right_mem, hu'v'.inc_right, hv'u, hu'v ▸ hu'v'.ne.symm⟩
          · exact ⟨u', hu'v'.left_mem, hu'v'.inc_left, hu'u, hu'v⟩
      obtain ⟨w, hwC, hhw, hwu, hwv⟩ := hne_end
      obtain ⟨p, hp⟩ := (C.property.connected.reachable huC hwC).exists_isPath
      cases p with
      | nil => exact (hwu rfl).elim
      | @cons _ z _ h₁ hlink₁ q =>
        by_cases hh₁e : h₁ = e
        · have hzv : z = v := (heC.right_unique (hh₁e ▸ hlink₁)).symm
          cases q with
          | nil => exact (hwv hzv).elim
          | @cons _ z₂ _ h₂ hlink₂ r =>
            have hh₂e : h₂ ≠ e := fun h_eq ↦ by
              have hz₂u : z₂ = u := ((hzv ▸ heC.symm).right_unique (h_eq ▸ hlink₂)).symm
              have hnodup := (Graph.Walk.isPath_cons h₁ hlink₁
                (Graph.Walk.cons h₂ hlink₂ r)).mp hp
              have hu_mem : u ∈ (Graph.Walk.cons h₂ hlink₂ r).support := by
                rw [Graph.Walk.support_cons]
                exact hz₂u ▸ List.mem_cons_of_mem z (Graph.Walk.start_mem_support r)
              exact hnodup.2 hu_mem
            exact ⟨h₂, C.property.le.edgeSet_mono hlink₂.edge_mem, hh₂e, v,
              (huv.mono hFG).inc_right, hzv ▸ ((hlink₂.mono C.property.le).mono hFG).inc_left⟩
        · exact ⟨h₁, C.property.le.edgeSet_mono hlink₁.edge_mem, hh₁e, u,
            (huv.mono hFG).inc_left, ((hlink₁.mono C.property.le).mono hFG).inc_left⟩
    · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
      have hxyF : x ∈ V(F) ∨ y ∈ V(F) := by
        by_contra hnot
        push Not at hnot
        exact hind.not_adj ⟨hxy.left_mem, hnot.1⟩ ⟨hxy.right_mem, hnot.2⟩ hxy.adj
      have hfind : ∀ z : α, z ∈ V(F) → G.Inc e z →
          ∃ h ∈ E(F), h ≠ e ∧ ∃ w : α, G.Inc e w ∧ G.Inc h w := by
        intro z hzF hez
        let C := F.connectedComponentOf z hzF
        have hzC : z ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hzF
        have hcard := hcomp C
        have hneC : E(C.1).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨h₀, hh₀⟩ := hneC
        obtain ⟨u₀, v₀, huv₀⟩ := C.1.exists_isLink_of_mem_edgeSet hh₀
        by_cases hzu₀ : z = u₀
        · have hh₀F : h₀ ∈ E(F) := C.property.le.edgeSet_mono hh₀
          exact ⟨h₀, hh₀F, fun h_eq ↦ heF (h_eq ▸ hh₀F), z, hez,
            ((hzu₀ ▸ huv₀).mono C.property.le).mono hFG |>.inc_left⟩
        · obtain ⟨_, ⟨p⟩⟩ :=
            Graph.reachable_def.mp (C.property.connected.reachable hzC huv₀.left_mem)
          cases p with
          | nil => exact (hzu₀ rfl).elim
          | cons h₁ hlink₁ _ =>
            have hh₁F : h₁ ∈ E(F) := C.property.le.edgeSet_mono hlink₁.edge_mem
            exact ⟨h₁, hh₁F, fun h_eq ↦ heF (h_eq ▸ hh₁F), z, hez,
              ((hlink₁.mono C.property.le).mono hFG).inc_left⟩
      rcases hxyF with hxF | hyF
      · exact hfind x hxF hxy.inc_left
      · exact hfind y hyF hxy.inc_right

/-- Specialization of `isTotalEdgeDominating_iff_isIndepSet_compl` to almost-star forests. -/
theorem IsAlmostStarForest.isTotalEdgeDominating_iff {G F : Graph α β}
    (hF : IsAlmostStarForest G F) :
    IsTotalEdgeDominating G F ↔ G.IsIndepSet (V(G) \ V(F)) :=
  isTotalEdgeDominating_iff_isIndepSet_compl hF.le hF.simple hF.isForest
    hF.two_le_edgeSet_ncard_component

end TotalEdgeDominating

/-! ### 4. Conflict Graphs $\Gamma_F$ and Monochromatic Conflict Graphs $B_i$ -/

section ConflictGraphs

variable {α β : Type*}

/-- An edge `h ∈ E(F)` is an *$F$-witness* for `e₁, e₂ ∈ E(G)` if `h` joins two vertices `x, y`
such that `e₁` meets `{x, y}` only at `x` and `e₂` meets `{x, y}` only at `y`. -/
def IsConflictWitness (G F : Graph α β) (e₁ e₂ : E(G)) (h : E(F)) : Prop :=
  ∃ x y : α, F.IsLink h.1 x y ∧ (G.Inc e₁.1 x ∧ ¬ G.Inc e₁.1 y) ∧
    (G.Inc e₂.1 y ∧ ¬ G.Inc e₂.1 x)

/-- Definitional unfolding of `IsConflictWitness`. -/
theorem isConflictWitness_def (G F : Graph α β) (e₁ e₂ : E(G)) (h : E(F)) :
    IsConflictWitness G F e₁ e₂ h =
      (∃ x y : α, F.IsLink h.1 x y ∧ (G.Inc e₁.1 x ∧ ¬ G.Inc e₁.1 y) ∧
        (G.Inc e₂.1 y ∧ ¬ G.Inc e₂.1 x)) := by rfl

/-- Characterization of `IsConflictWitness`. -/
@[simp, grind =]
theorem isConflictWitness_iff {G F : Graph α β} {e₁ e₂ : E(G)} {h : E(F)} :
    IsConflictWitness G F e₁ e₂ h ↔
      ∃ x y : α, F.IsLink h.1 x y ∧ (G.Inc e₁.1 x ∧ ¬ G.Inc e₁.1 y) ∧
        (G.Inc e₂.1 y ∧ ¬ G.Inc e₂.1 x) := Iff.rfl

/-- Symmetry of `IsConflictWitness` in `e₁` and `e₂`. -/
theorem IsConflictWitness.symm {G F : Graph α β} {e₁ e₂ : E(G)} {h : E(F)}
    (hw : IsConflictWitness G F e₁ e₂ h) : IsConflictWitness G F e₂ e₁ h := by
  obtain ⟨x, y, hxy, h1, h2⟩ := hw
  exact ⟨y, x, hxy.symm, h2, h1⟩

/-- If `F ≤ G` and `h` witnesses a conflict between `e₁` and `e₂`, then `h` differs from `e₁`. -/
theorem IsConflictWitness.edge_ne_left {G F : Graph α β} (hFG : F ≤ G) {e₁ e₂ : E(G)} {h : E(F)}
    (hw : IsConflictWitness G F e₁ e₂ h) : h.1 ≠ e₁.1 := by
  obtain ⟨x, y, hxy, ⟨_, hny⟩, _⟩ := hw
  intro heq
  exact hny (heq ▸ (hxy.mono hFG).inc_right)

/-- If `F ≤ G` and `h` witnesses a conflict between `e₁` and `e₂`, then `h` differs from `e₂`. -/
theorem IsConflictWitness.edge_ne_right {G F : Graph α β} (hFG : F ≤ G) {e₁ e₂ : E(G)} {h : E(F)}
    (hw : IsConflictWitness G F e₁ e₂ h) : h.1 ≠ e₂.1 :=
  hw.symm.edge_ne_left hFG

/-- The *$F$-conflict graph* $\Gamma_F$ on vertex set `E(G)`. -/
def conflictGraph (G F : Graph α β) : SimpleGraph E(G) where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ (h : E(F)) (x y : α),
    F.IsLink h.1 x y ∧ (G.Inc e₁.1 x ∧ ¬ G.Inc e₁.1 y) ∧ (G.Inc e₂.1 y ∧ ¬ G.Inc e₂.1 x)
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, let ⟨hF, x, y, hxy, h1, h2⟩ := h.2; ⟨hF, y, x, hxy.symm, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `conflictGraph`. -/
@[simp, grind =]
theorem conflictGraph_adj {G F : Graph α β} {e₁ e₂ : E(G)} :
    (conflictGraph G F).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ (h : E(F)) (x y : α),
        F.IsLink h.1 x y ∧ (G.Inc e₁.1 x ∧ ¬ G.Inc e₁.1 y) ∧ (G.Inc e₂.1 y ∧ ¬ G.Inc e₂.1 x) :=
  Iff.rfl

/-- Adjacency in `conflictGraph G F` via `IsConflictWitness`. -/
theorem conflictGraph_adj_iff_exists_witness {G F : Graph α β} {e₁ e₂ : E(G)} :
    (conflictGraph G F).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ h : E(F), IsConflictWitness G F e₁ e₂ h := by rfl

/-- The *monochromatic conflict graph* $B_i = \Gamma_F[M_i]$ for color class `i` of `ψ`. -/
def monoConflictGraph (G F : Graph α β) {C : Type*} (ψ : G.EdgeColoring C) (i : C) :
    SimpleGraph {e : E(G) // ψ e = i} :=
  (conflictGraph G F).induce {e : E(G) | ψ e = i}

/-- Adjacency characterization for `monoConflictGraph`. -/
@[simp, grind =]
theorem monoConflictGraph_adj {G F : Graph α β} {C : Type*} {ψ : G.EdgeColoring C} {i : C}
    {e₁ e₂ : {e : E(G) // ψ e = i}} :
    (monoConflictGraph G F ψ i).Adj e₁ e₂ ↔ (conflictGraph G F).Adj e₁.1 e₂.1 := Iff.rfl

/-- Since `M_i` is a matching, two distinct edges in color class `i` are adjacent to a common
edge of `F` in `G.lineGraph` iff they are adjacent in `monoConflictGraph G F ψ i`. -/
theorem monoConflictGraph_adj_iff_common_adj {G F : Graph α β} (hFG : F ≤ G) {C : Type*}
    (ψ : G.EdgeColoring C) (i : C) (e₁ e₂ : {e : E(G) // ψ e = i}) :
    (monoConflictGraph G F ψ i).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ h : E(F),
        G.lineGraph.Adj e₁.1 ⟨h.1, hFG.edgeSet_mono h.2⟩ ∧
        G.lineGraph.Adj e₂.1 ⟨h.1, hFG.edgeSet_mono h.2⟩ := by
  refine ⟨fun hadj ↦ ?_, fun ⟨hne, h, hadj1, hadj2⟩ ↦ ?_⟩
  · obtain ⟨hne12, hw⟩ := conflictGraph_adj_iff_exists_witness.mp (monoConflictGraph_adj.mp hadj)
    obtain ⟨h, hw'⟩ := hw
    have ⟨x, y, hxy, ⟨hx1, _⟩, ⟨hy2, _⟩⟩ := hw'
    have h1 : G.lineGraph.Adj e₁.1 ⟨h.1, hFG.edgeSet_mono h.2⟩ :=
      Graph.lineGraph_adj.mpr
        ⟨Subtype.coe_ne_coe.mp (IsConflictWitness.edge_ne_left hFG hw').symm,
          x, hx1, (hxy.mono hFG).inc_left⟩
    have h2 : G.lineGraph.Adj e₂.1 ⟨h.1, hFG.edgeSet_mono h.2⟩ :=
      Graph.lineGraph_adj.mpr
        ⟨Subtype.coe_ne_coe.mp (IsConflictWitness.edge_ne_right hFG hw').symm,
          y, hy2, (hxy.mono hFG).inc_right⟩
    exact ⟨fun h_eq ↦ hne12 (congrArg Subtype.val h_eq), h, h1, h2⟩
  · obtain ⟨_, x, hx1, hxh⟩ := Graph.lineGraph_adj.mp hadj1
    obtain ⟨_, y, hy2, hyh⟩ := Graph.lineGraph_adj.mp hadj2
    have hne12 : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr hne
    have hxy_ne : x ≠ y := by
      intro heq
      subst heq
      exact ψ.ne_of_inc hne12 hx1 hy2 (e₁.2.trans e₂.2.symm)
    have hFx : F.Inc h.1 x := (hFG.inc_congr h.2).mpr hxh
    have hFy : F.Inc h.1 y := (hFG.inc_congr h.2).mpr hyh
    obtain ⟨a, b, hab⟩ := F.exists_isLink_of_mem_edgeSet h.2
    have hFlink : F.IsLink h.1 x y := by
      rcases hFx.eq_or_eq_of_isLink hab with rfl | rfl <;>
        rcases hFy.eq_or_eq_of_isLink hab with rfl | rfl
      exacts [(hxy_ne rfl).elim, hab, hab.symm, (hxy_ne rfl).elim]
    have hny1 : ¬ G.Inc e₁.1 y := fun hinc ↦
      ψ.ne_of_inc hne12 hinc hy2 (e₁.2.trans e₂.2.symm)
    have hnx2 : ¬ G.Inc e₂.1 x := fun hinc ↦
      ψ.ne_of_inc hne12 hx1 hinc (e₁.2.trans e₂.2.symm)
    exact monoConflictGraph_adj.mpr (conflictGraph_adj.mpr
      ⟨hne12, h, x, y, hFlink, ⟨hx1, hny1⟩, ⟨hy2, hnx2⟩⟩)

/-- Incidence formulation of `monoConflictGraph_adj_iff_common_adj`. -/
theorem monoConflictGraph_adj_iff_common_inc {G F : Graph α β} (hFG : F ≤ G) {C : Type*}
    (ψ : G.EdgeColoring C) (i : C) (e₁ e₂ : {e : E(G) // ψ e = i}) :
    (monoConflictGraph G F ψ i).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ h : E(F),
        (∃ x : α, G.Inc e₁.1 x ∧ G.Inc h.1 x) ∧ (∃ y : α, G.Inc e₂.1 y ∧ G.Inc h.1 y) := by
  rw [monoConflictGraph_adj_iff_common_adj hFG ψ i e₁ e₂]
  refine and_congr_right fun hne ↦ exists_congr fun h ↦ ?_
  have hne12 : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr hne
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(Graph.lineGraph_adj.mp h1).2, (Graph.lineGraph_adj.mp h2).2⟩, ?_⟩
  rintro ⟨⟨x, hx1, hxh⟩, ⟨y, hy2, hyh⟩⟩
  have hne1 : e₁.1 ≠ h.1 := fun heq ↦
    ψ.ne_of_inc hne12 (heq ▸ hyh) hy2 (e₁.2.trans e₂.2.symm)
  have hne2 : e₂.1 ≠ h.1 := fun heq ↦
    ψ.ne_of_inc hne12 hx1 (heq ▸ hxh) (e₁.2.trans e₂.2.symm)
  exact ⟨Graph.lineGraph_adj.mpr ⟨Subtype.coe_ne_coe.mp hne1, x, hx1, hxh⟩,
    Graph.lineGraph_adj.mpr ⟨Subtype.coe_ne_coe.mp hne2, y, hy2, hyh⟩⟩

end ConflictGraphs

/-! ### 5. Nontrivial Component Count and $s(n)$ -/

section RichComponents

/-- Number of nontrivial connected components of a simple graph `R`. -/
noncomputable def nontrivialComponentCount {V : Type*} (R : SimpleGraph V) : ℕ :=
  Nat.card {C : R.ConnectedComponent // C.IsNontrivial}

/-- Definitional unfolding of `nontrivialComponentCount`. -/
theorem nontrivialComponentCount_def {V : Type*} (R : SimpleGraph V) :
    nontrivialComponentCount R = Nat.card {C : R.ConnectedComponent // C.IsNontrivial} := by rfl

/-- The edgeless graph has `0` nontrivial components. -/
@[simp]
theorem nontrivialComponentCount_bot {V : Type*} :
    nontrivialComponentCount (⊥ : SimpleGraph V) = 0 := by
  have : IsEmpty {C : (⊥ : SimpleGraph V).ConnectedComponent // C.IsNontrivial} :=
    ⟨fun ⟨C, hC⟩ ↦ by
      obtain ⟨_, _, _, _, hadj⟩ :=
        (SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj C).mp hC
      exact hadj⟩
  rw [nontrivialComponentCount_def, Nat.card_of_isEmpty]

/-- For a graph with finitely many components, `nontrivialComponentCount R = 0` iff `R = ⊥`. -/
theorem nontrivialComponentCount_eq_zero_iff_eq_bot {V : Type*} {R : SimpleGraph V}
    [Finite R.ConnectedComponent] :
    nontrivialComponentCount R = 0 ↔ R = ⊥ := by
  rw [nontrivialComponentCount_def, Nat.card_eq_zero,
    or_iff_left (not_infinite_iff_finite.mpr inferInstance), isEmpty_subtype]
  refine ⟨fun h ↦ SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨fun hadj ↦ ?_, ?_⟩),
    fun h ↦ h ▸ fun C hC ↦ ?_⟩
  · exfalso
    apply h (R.connectedComponentMk u)
    rw [SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj]
    exact ⟨u, v, rfl, SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable, hadj⟩
  · exact fun hbot ↦ False.elim hbot
  · obtain ⟨_, _, _, _, hadj⟩ :=
      (SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj C).mp hC
    exact hadj

/-- Any adjacent pair of vertices in a finite-component graph makes `nontrivialComponentCount`
positive. -/
theorem nontrivialComponentCount_pos_of_adj {V : Type*} {R : SimpleGraph V}
    [Finite R.ConnectedComponent] {u v : V} (hadj : R.Adj u v) :
    0 < nontrivialComponentCount R := by
  rw [nontrivialComponentCount_def, Nat.card_pos_iff]
  refine ⟨⟨R.connectedComponentMk u, ?_⟩, inferInstance⟩
  rw [SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj]
  exact ⟨u, v, rfl, SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable, hadj⟩

/-- Isomorphic simple graphs have equal nontrivial component counts. -/
theorem nontrivialComponentCount_congr {V W : Type*} {R₁ : SimpleGraph V} {R₂ : SimpleGraph W}
    (e : R₁ ≃g R₂) :
    nontrivialComponentCount R₁ = nontrivialComponentCount R₂ := by
  rw [nontrivialComponentCount_def, nontrivialComponentCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv e.connectedComponentEquiv
    fun C ↦ (SimpleGraph.Iso.isNontrivial_iff e C).symm)

/-- The nontrivial component count is bounded by the total number of connected components. -/
theorem nontrivialComponentCount_le_card {V : Type*} (R : SimpleGraph V)
    [Finite R.ConnectedComponent] :
    nontrivialComponentCount R ≤ Nat.card R.ConnectedComponent := by
  rw [nontrivialComponentCount_def]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Set-cardinality characterization of `nontrivialComponentCount`. -/
theorem nontrivialComponentCount_eq_ncard {V : Type*} (R : SimpleGraph V) :
    nontrivialComponentCount R = {C : R.ConnectedComponent | C.IsNontrivial}.ncard := by
  rw [nontrivialComponentCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

/-- Recoloring a rich-neighbor edge-coloring by an injective map preserves the rich-edge
subgraph. -/
theorem richEdgeSubgraph_compRight_of_injective {V C C' : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling C} {f : C → C'} (hf : Function.Injective f) :
    G.richEdgeSubgraph (φ.compRight f) = G.richEdgeSubgraph φ := by
  ext u v
  simp only [SimpleGraph.richEdgeSubgraph_adj, SimpleGraph.isRichEdge_iff]
  refine exists_congr fun _ ↦ ⟨fun h x hx y hy heq ↦ h hx hy (congrArg f heq),
    fun h x hx y hy heq ↦ h hx hy (hf heq)⟩

/-- `minOptimalRichComponents n` (`s(n)`): the minimum number of nontrivial components of the
rich-edge subgraph over all optimal rich-neighbor edge-colorings of `K_n`. -/
noncomputable def minOptimalRichComponents (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ φ : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling
      (Fin (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat),
    (SimpleGraph.completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
    nontrivialComponentCount ((SimpleGraph.completeGraph (Fin n)).richEdgeSubgraph φ) = k}

/-- Definitional unfolding of `minOptimalRichComponents`. -/
theorem minOptimalRichComponents_def (n : ℕ) :
    minOptimalRichComponents n =
      sInf {k : ℕ | ∃ φ : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling
          (Fin (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat),
        (SimpleGraph.completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
        nontrivialComponentCount ((SimpleGraph.completeGraph (Fin n)).richEdgeSubgraph φ) = k} :=
  by rfl

private lemma optimalRichComponentSet_nonempty (n : ℕ) :
    {k : ℕ | ∃ φ : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling
        (Fin (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat),
      (SimpleGraph.completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
      nontrivialComponentCount
        ((SimpleGraph.completeGraph (Fin n)).richEdgeSubgraph φ) = k}.Nonempty := by
  obtain ⟨φ, hφ⟩ := (SimpleGraph.completeGraph (Fin n)).exists_isRichNeighborEdgeColoring_card_eq
  exact ⟨_, φ, hφ, rfl⟩

/-- Any optimal rich-neighbor edge-coloring of `K_n` witnesses an upper bound on `s(n)`. -/
theorem minOptimalRichComponents_le {n : ℕ}
    (φ : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling
      (Fin (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat))
    (hφ : (SimpleGraph.completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    minOptimalRichComponents n ≤
      nontrivialComponentCount ((SimpleGraph.completeGraph (Fin n)).richEdgeSubgraph φ) :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- Lower-bound characterization for `minOptimalRichComponents n`. -/
theorem le_minOptimalRichComponents_iff {n m : ℕ} :
    m ≤ minOptimalRichComponents n ↔
      ∀ φ : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling
          (Fin (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat),
        (SimpleGraph.completeGraph (Fin n)).IsRichNeighborEdgeColoring φ →
        m ≤
          nontrivialComponentCount ((SimpleGraph.completeGraph (Fin n)).richEdgeSubgraph φ) := by
  refine ⟨fun h φ hφ ↦ h.trans (minOptimalRichComponents_le φ hφ), fun h ↦ ?_⟩
  obtain ⟨φ, hφ, heq⟩ := Nat.sInf_mem (optimalRichComponentSet_nonempty n)
  exact (h φ hφ).trans_eq heq

/-- There exists an optimal rich-neighbor edge-coloring of `K_n` attaining `s(n)` nontrivial
rich components. -/
theorem exists_optimal_richEdgeSubgraph_nontrivialComponentCount_eq (n : ℕ) :
    ∃ φ : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling
        (Fin (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat),
      (SimpleGraph.completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
      nontrivialComponentCount ((SimpleGraph.completeGraph (Fin n)).richEdgeSubgraph φ) =
        minOptimalRichComponents n :=
  Nat.sInf_mem (optimalRichComponentSet_nonempty n)

/-- Upper bound on `s(n)` from an optimal rich-neighbor edge-coloring using an arbitrary finite
palette `C` of cardinality `rn(K_n)`. -/
theorem minOptimalRichComponents_le_of_card_eq {n : ℕ} {C : Type*} [Finite C]
    (hcard : Nat.card C = (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat)
    {φ : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (SimpleGraph.completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    minOptimalRichComponents n ≤
      nontrivialComponentCount ((SimpleGraph.completeGraph (Fin n)).richEdgeSubgraph φ) := by
  let e : C ≃ Fin (SimpleGraph.completeGraph (Fin n)).richNeighborChromaticIndex.toNat :=
    Finite.equivFinOfCardEq hcard
  have hφ' := hφ.comp_of_injective e.injective
  rw [← richEdgeSubgraph_compRight_of_injective e.injective]
  exact minOptimalRichComponents_le _ hφ'

end RichComponents

end Papers.arxiv_2610_21036
