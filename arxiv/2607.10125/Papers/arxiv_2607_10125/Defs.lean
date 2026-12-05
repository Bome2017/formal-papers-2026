module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ZMod.Basic

/-!
# `(0,2)`-Graphs, Cyclic Three-Colouring Orientations, and the Triangle-Free Reduction

This module formalizes the foundational graph-theoretic definitions and the triangle-free
rectagraph reduction from Christopher Williamson, *Finite Three-Colourable $(0,2)$-Graphs Are
Bipartite* (`arXiv:2607.10125v1`, `final02__1_.tex`, Sections 1–2
and the neighbour-complement bijection of Section 3).

A simple graph `G` is a *`(0,2)`-graph* (`Papers.arxiv_2607_10125.IsZeroTwoGraph`) if every pair of
distinct vertices has `0` or `2` common neighbours, formulated via `Set.encard` so that the
predicate is sound on arbitrary (possibly infinite) vertex types. Given a proper `ZMod 3`-colouring
`c`, orienting each edge `u v` from `u` to `v` whenever `c v = c u + 1`
(`Papers.arxiv_2607_10125.cyclicAdj`) strictly increases the incoming degree
`Papers.arxiv_2607_10125.cyclicInDegree` along every directed edge on a finite `(0,2)`-graph.
Consequently every finite `3`-colourable `(0,2)`-graph is triangle-free, and every path of length
two lies in a unique `4`-cycle.

## Main declarations

* `(0,2)`-graphs and closure properties:
  `IsZeroTwoGraph`, `isZeroTwoGraph_def`, `isZeroTwoGraph_iff`,
  `IsZeroTwoGraph.commonNeighbors_eq_empty_or_encard_eq_two`,
  `IsZeroTwoGraph.encard_commonNeighbors_eq_two_of_mem`,
  `IsZeroTwoGraph.existsUnique_commonNeighbor_ne`,
  `isZeroTwoGraph_iff_ncard`, `isZeroTwoGraph_iff_card_neighborFinset`,
  `isZeroTwoGraph_bot`, `isZeroTwoGraph_top_bool`, `not_isZeroTwoGraph_top_fin_three`,
  `Iso.isZeroTwoGraph_iff`, `IsZeroTwoGraph.boxProd`.
* `ZMod 3`-colourings and cyclic orientation:
  `colorable_three_iff_nonempty_coloring_zmod_three`, `eq_add_one_or_eq_sub_one_of_adj`,
  `cyclicAdj`, `cyclicAdj_def`, `cyclicAdj_iff`, `cyclicAdj_irrefl`, `cyclicAdj_asymm`,
  `cyclicAdj_or_symm_of_adj`, `cyclicPredSet`, `cyclicPredSet_def`, `mem_cyclicPredSet`,
  `cyclicInDegree`, `cyclicInDegree_def`.
* Triangle-free reduction, `4`-cycle completion, and neighbour-complement equivalence:
  `cyclicInDegree_add_one_le`, `IsZeroTwoGraph.cliqueFree_three`, `isCycle_four_iff`,
  `exists_eq_cons_of_isCycle_length_four`,
  `IsZeroTwoGraph.existsUnique_four_cycle_of_adj_of_adj`,
  `IsZeroTwoGraph.existsUnique_four_cycle_of_isPath_length_two`,
  `IsZeroTwoGraph.existsUnique_induced_four_cycle`,
  `IsZeroTwoGraph.neighborDiffEquiv`, `IsZeroTwoGraph.neighborDiffEquiv_def`,
  `IsZeroTwoGraph.neighborDiffEquiv_eq_iff`, `adj_neighborDiffEquiv`,
  `neighborDiffEquiv_symm_eq`, `isCycle_neighborDiffEquiv`,
  `IsZeroTwoGraph.ncard_neighborSet_sdiff_eq`,
  `IsZeroTwoGraph.ncard_neighborSet_eq_of_adj`, `IsZeroTwoGraph.degree_eq_of_adj`.

## Source correspondence

* Section 1, unlabelled Definition (`final02__1_.tex`, lines 47–52):
  `IsZeroTwoGraph`, `isZeroTwoGraph_iff_ncard`, `isZeroTwoGraph_iff_card_neighborFinset`.
* Section 1 (`final02__1_.tex`, lines 62–66) and Section 2 (`final02__1_.tex`, lines 70–74):
  `colorable_three_iff_nonempty_coloring_zmod_three`, `eq_add_one_or_eq_sub_one_of_adj`,
  `cyclicAdj`, `cyclicPredSet`, `cyclicInDegree`.
* Section 2, Lemma 3 (`lem:p-increases`, lines 76–89): `cyclicInDegree_add_one_le`.
* Section 2, Corollary 4 (`cor:triangle-free`, lines 91–97): `IsZeroTwoGraph.cliqueFree_three`.
* Section 2, Lemma 5 (`lem:rectagraph-property`, lines 101–113):
  `IsZeroTwoGraph.existsUnique_four_cycle_of_adj_of_adj`,
  `IsZeroTwoGraph.existsUnique_four_cycle_of_isPath_length_two`,
  `IsZeroTwoGraph.existsUnique_induced_four_cycle`.
* Section 3, neighbour-complement bijection $N(u) \setminus \{v\} \to N(v) \setminus \{u\}$ and
  equal-degree consequence (`final02__1_.tex`, lines 230–238):
  `IsZeroTwoGraph.neighborDiffEquiv`, `adj_neighborDiffEquiv`, `neighborDiffEquiv_symm_eq`,
  `isCycle_neighborDiffEquiv`, `IsZeroTwoGraph.ncard_neighborSet_eq_of_adj`,
  `IsZeroTwoGraph.degree_eq_of_adj`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_10125

/-! ### 1. `(0,2)`-Graphs -/

section ZeroTwoGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is a *`(0,2)`-graph* if every two distinct vertices have either `0` or `2`
common neighbours, measured with `Set.encard` so that infinite common neighbourhoods are not
collapsed to `0`. -/
def IsZeroTwoGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y →
    (G.commonNeighbors x y).encard = 0 ∨ (G.commonNeighbors x y).encard = 2

/-- Definitional expansion of `IsZeroTwoGraph`. -/
theorem isZeroTwoGraph_def (G : SimpleGraph V) :
    IsZeroTwoGraph G =
      ∀ ⦃x y : V⦄, x ≠ y →
        (G.commonNeighbors x y).encard = 0 ∨ (G.commonNeighbors x y).encard = 2 :=
  rfl

/-- Logical characterization of `IsZeroTwoGraph`. -/
@[grind =]
theorem isZeroTwoGraph_iff :
    IsZeroTwoGraph G ↔
      ∀ ⦃x y : V⦄, x ≠ y →
        (G.commonNeighbors x y).encard = 0 ∨ (G.commonNeighbors x y).encard = 2 :=
  Iff.rfl

/-- In a `(0,2)`-graph, the common neighbourhood of any two distinct vertices is either empty or
has extended cardinality `2`. -/
theorem IsZeroTwoGraph.commonNeighbors_eq_empty_or_encard_eq_two {x y : V}
    (hG : IsZeroTwoGraph G) (hxy : x ≠ y) :
    G.commonNeighbors x y = ∅ ∨ (G.commonNeighbors x y).encard = 2 := by
  simpa only [Set.encard_eq_zero] using hG hxy

/-- If two distinct vertices of a `(0,2)`-graph share at least one common neighbour, their common
neighbourhood has extended cardinality `2`. -/
theorem IsZeroTwoGraph.encard_commonNeighbors_eq_two_of_mem {x y u : V}
    (hG : IsZeroTwoGraph G) (hxy : x ≠ y) (hu : u ∈ G.commonNeighbors x y) :
    (G.commonNeighbors x y).encard = 2 := by
  rcases hG.commonNeighbors_eq_empty_or_encard_eq_two hxy with h0 | h2
  · rw [h0] at hu
    exact False.elim (Set.notMem_empty u hu)
  · exact h2

/-- If `u` is a common neighbour of two distinct vertices `x` and `y` in a `(0,2)`-graph, then `x`
and `y` have a unique common neighbour distinct from `u`. -/
theorem IsZeroTwoGraph.existsUnique_commonNeighbor_ne {x y u : V}
    (hG : IsZeroTwoGraph G) (hxy : x ≠ y) (hu : u ∈ G.commonNeighbors x y) :
    ∃! z : V, z ∈ G.commonNeighbors x y ∧ z ≠ u := by
  obtain ⟨a, b, hab, hset⟩ :=
    Set.encard_eq_two.mp (hG.encard_commonNeighbors_eq_two_of_mem hxy hu)
  rw [hset] at hu ⊢
  rcases hu with rfl | rfl
  · refine ⟨b, ⟨by simp, hab.symm⟩, ?_⟩
    rintro z ⟨hz, hzu⟩
    rcases hz with rfl | rfl
    · exact absurd rfl hzu
    · rfl
  · refine ⟨a, ⟨by simp, hab⟩, ?_⟩
    rintro z ⟨hz, hzu⟩
    rcases hz with rfl | rfl
    · rfl
    · exact absurd rfl hzu

/-- The empty graph on any vertex type is a `(0,2)`-graph. -/
@[simp]
theorem isZeroTwoGraph_bot : IsZeroTwoGraph (⊥ : SimpleGraph V) := by
  intro x y _
  left
  simp [commonNeighbors_bot_eq]

/-- The complete graph `K₂` on `Bool` is a `(0,2)`-graph. -/
@[simp]
theorem isZeroTwoGraph_top_bool : IsZeroTwoGraph (⊤ : SimpleGraph Bool) := by
  intro x y hxy
  left
  rw [Set.encard_eq_zero]
  ext z
  cases x <;> cases y <;> cases z <;> simp_all [mem_commonNeighbors]

/-- The triangle `K₃` on `Fin 3` is not a `(0,2)`-graph, since every pair of distinct vertices has
exactly one common neighbour. -/
theorem not_isZeroTwoGraph_top_fin_three : ¬ IsZeroTwoGraph (⊤ : SimpleGraph (Fin 3)) := by
  intro hG
  have h01 := hG (show (0 : Fin 3) ≠ 1 by decide)
  have hset : (⊤ : SimpleGraph (Fin 3)).commonNeighbors 0 1 = {2} := by
    ext z
    simp only [mem_commonNeighbors, top_adj, Set.mem_singleton_iff]
    revert z
    decide
  rw [hset, Set.encard_singleton] at h01
  rcases h01 with h | h
  · exact one_ne_zero h
  · exact (by decide : (1 : ℕ∞) ≠ 2) h

private lemma encard_commonNeighbors_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (f : G₁ ≃g G₂) (x y : A) :
    (G₂.commonNeighbors (f x) (f y)).encard = (G₁.commonNeighbors x y).encard := by
  have himg : f '' G₁.commonNeighbors x y = G₂.commonNeighbors (f x) (f y) := by
    ext z
    simp only [Set.mem_image, mem_commonNeighbors]
    refine ⟨?_, fun ⟨hxz, hyz⟩ ↦ ⟨f.symm z, ?_, f.apply_symm_apply z⟩⟩
    · rintro ⟨w, ⟨hxw, hyw⟩, rfl⟩
      exact ⟨f.map_adj_iff.mpr hxw, f.map_adj_iff.mpr hyw⟩
    · exact ⟨f.map_adj_iff.mp (by simpa using hxz), f.map_adj_iff.mp (by simpa using hyz)⟩
  rw [← himg, f.injective.encard_image]

/-- A graph isomorphism preserves the `(0,2)`-graph property. -/
theorem Iso.isZeroTwoGraph_iff (e : G ≃g H) : IsZeroTwoGraph G ↔ IsZeroTwoGraph H := by
  refine ⟨fun hG x y hxy ↦ ?_, fun hH x y hxy ↦ ?_⟩
  · have hxy' : e.symm x ≠ e.symm y := fun h ↦ hxy (e.symm.injective h)
    have h := hG hxy'
    rwa [← encard_commonNeighbors_iso e (e.symm x) (e.symm y),
      e.apply_symm_apply, e.apply_symm_apply] at h
  · have hxy' : e x ≠ e y := fun h ↦ hxy (e.injective h)
    have h := hH hxy'
    rwa [encard_commonNeighbors_iso e x y] at h

/-- The Cartesian (box) product of two `(0,2)`-graphs is a `(0,2)`-graph. -/
theorem IsZeroTwoGraph.boxProd (hG : IsZeroTwoGraph G) (hH : IsZeroTwoGraph H) :
    IsZeroTwoGraph (G □ H) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
  by_cases ha : a₁ = a₂
  · subst ha
    have hb : b₁ ≠ b₂ := fun hb ↦ hne (congrArg (Prod.mk a₁) hb)
    have hset : (G □ H).commonNeighbors (a₁, b₁) (a₁, b₂) =
        Prod.mk a₁ '' H.commonNeighbors b₁ b₂ := by
      ext ⟨a, b⟩
      simp only [mem_commonNeighbors, boxProd_adj, Set.mem_image]
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases h₁ with ⟨hGa₁, rfl⟩ | ⟨hHb₁, rfl⟩
        · rcases h₂ with ⟨_, hbEq⟩ | ⟨_, rfl⟩
          · exact False.elim (hb hbEq.symm)
          · exact False.elim (G.irrefl hGa₁)
        · rcases h₂ with ⟨hGa₂, rfl⟩ | ⟨hHb₂, _⟩
          · exact False.elim (G.irrefl hGa₂)
          · exact ⟨b, ⟨hHb₁, hHb₂⟩, rfl⟩
      · rintro ⟨b', ⟨hb₁, hb₂⟩, rfl, rfl⟩
        exact ⟨Or.inr ⟨hb₁, rfl⟩, Or.inr ⟨hb₂, rfl⟩⟩
    rw [hset, (Prod.mk_right_injective a₁).encard_image]
    exact hH hb
  · by_cases hb : b₁ = b₂
    · subst hb
      have hset : (G □ H).commonNeighbors (a₁, b₁) (a₂, b₁) =
          (fun a ↦ (a, b₁)) '' G.commonNeighbors a₁ a₂ := by
        ext ⟨a, b⟩
        simp only [mem_commonNeighbors, boxProd_adj, Set.mem_image]
        constructor
        · rintro ⟨h₁, h₂⟩
          rcases h₁ with ⟨hGa₁, rfl⟩ | ⟨hHb₁, rfl⟩
          · rcases h₂ with ⟨hGa₂, _⟩ | ⟨hHb₂, _⟩
            · exact ⟨a, ⟨hGa₁, hGa₂⟩, rfl⟩
            · exact False.elim (H.irrefl hHb₂)
          · rcases h₂ with ⟨_, rfl⟩ | ⟨_, haEq⟩
            · exact False.elim (H.irrefl hHb₁)
            · exact False.elim (ha haEq.symm)
        · rintro ⟨a', ⟨ha₁, ha₂⟩, rfl, rfl⟩
          exact ⟨Or.inl ⟨ha₁, rfl⟩, Or.inl ⟨ha₂, rfl⟩⟩
      rw [hset, (Prod.mk_left_injective b₁).encard_image]
      exact hG ha
    · by_cases hadj : G.Adj a₁ a₂ ∧ H.Adj b₁ b₂
      · right
        have hset : (G □ H).commonNeighbors (a₁, b₁) (a₂, b₂) = {(a₂, b₁), (a₁, b₂)} := by
          ext ⟨a, b⟩
          simp only [mem_commonNeighbors, boxProd_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hGa₁, rfl⟩ | ⟨hHb₁, rfl⟩, ⟨hGa₂, hbb⟩ | ⟨hHb₂, rfl⟩⟩
            · exact False.elim (hb hbb.symm)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, hbb.symm⟩
            · exact False.elim (ha rfl)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Or.inl ⟨hadj.1, rfl⟩, Or.inr ⟨hadj.2.symm, rfl⟩⟩
            · exact ⟨Or.inr ⟨hadj.2, rfl⟩, Or.inl ⟨hadj.1.symm, rfl⟩⟩
        have hpair : ((a₂, b₁) : V × W) ≠ (a₁, b₂) := fun h ↦ ha (Prod.mk.inj h).1.symm
        rw [hset, Set.encard_pair hpair]
      · left
        rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
        rintro ⟨a, b⟩ ⟨⟨hGa₁, rfl⟩ | ⟨hHb₁, rfl⟩, ⟨hGa₂, hbb⟩ | ⟨hHb₂, rfl⟩⟩
        · exact hb hbb.symm
        · exact hadj ⟨hGa₁, hHb₂.symm⟩
        · subst hbb
          exact hadj ⟨hGa₂.symm, hHb₁⟩
        · exact ha rfl

end ZeroTwoGraph

section ZeroTwoGraphFinite

variable {V : Type*} {G : SimpleGraph V}

/-- On a finite vertex type, `G` is a `(0,2)`-graph if and only if every pair of distinct vertices
has `Set.ncard`-cardinality `0` or `2` of common neighbours. -/
theorem isZeroTwoGraph_iff_ncard [Finite V] :
    IsZeroTwoGraph G ↔
      ∀ ⦃x y : V⦄, x ≠ y →
        (G.commonNeighbors x y).ncard = 0 ∨ (G.commonNeighbors x y).ncard = 2 := by
  simp only [isZeroTwoGraph_iff]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  rw [← (Set.toFinite (G.commonNeighbors x y)).cast_ncard_eq]
  norm_cast

/-- On a `Fintype` vertex type with decidable equality and adjacency, `G` is a `(0,2)`-graph if and
only if `#(G.neighborFinset x ∩ G.neighborFinset y)` is `0` or `2` for all distinct `x, y`. -/
theorem isZeroTwoGraph_iff_card_neighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    IsZeroTwoGraph G ↔
      ∀ ⦃x y : V⦄, x ≠ y →
        #(G.neighborFinset x ∩ G.neighborFinset y) = 0 ∨
          #(G.neighborFinset x ∩ G.neighborFinset y) = 2 := by
  rw [isZeroTwoGraph_iff_ncard]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  have hcoe : ((G.neighborFinset x ∩ G.neighborFinset y : Finset V) : Set V) =
      G.commonNeighbors x y := by
    simp [commonNeighbors_eq]
  rw [← hcoe, Set.ncard_coe_finset]

end ZeroTwoGraphFinite

/-! ### 2. `ZMod 3`-Colourings and Cyclic Orientation -/

section CyclicOrientation

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is `3`-colourable if and only if it admits a proper vertex colouring with
values in `ZMod 3`. -/
theorem colorable_three_iff_nonempty_coloring_zmod_three :
    G.Colorable 3 ↔ Nonempty (G.Coloring (ZMod 3)) :=
  (G.recolorOfEquiv (ZMod.finEquiv 3).symm.toEquiv).nonempty_congr

private lemma ne_iff_eq_add_one_or_eq_sub_one_zmod_three {a b : ZMod 3} :
    a ≠ b ↔ b = a + 1 ∨ b = a - 1 := by
  revert a b
  decide

private lemma eq_sub_one_iff_eq_add_one_zmod_three {a b : ZMod 3} :
    b = a - 1 ↔ a = b + 1 := by
  revert a b
  decide

/-- Under a proper `ZMod 3`-colouring `c`, the colour of any neighbour `y` of `x` is either
`c x + 1` or `c x - 1`. -/
theorem eq_add_one_or_eq_sub_one_of_adj (c : G.Coloring (ZMod 3)) {x y : V} (h : G.Adj x y) :
    c y = c x + 1 ∨ c y = c x - 1 :=
  ne_iff_eq_add_one_or_eq_sub_one_zmod_three.mp (c.valid h)

/-- Cyclic orientation of the edges of `G` induced by a `ZMod 3`-colouring `c`: an edge `u v` is
oriented `u → v` when `c v = c u + 1`. -/
def cyclicAdj (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) (u v : V) : Prop :=
  G.Adj u v ∧ c v = c u + 1

/-- Definitional expansion of `cyclicAdj`. -/
theorem cyclicAdj_def (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) (u v : V) :
    cyclicAdj G c u v = (G.Adj u v ∧ c v = c u + 1) :=
  rfl

/-- Logical characterization of `cyclicAdj`. -/
@[simp, grind =]
theorem cyclicAdj_iff {c : G.Coloring (ZMod 3)} {u v : V} :
    cyclicAdj G c u v ↔ G.Adj u v ∧ c v = c u + 1 :=
  Iff.rfl

/-- The cyclic orientation induced by a `ZMod 3`-colouring has no self-loops. -/
theorem cyclicAdj_irrefl (c : G.Coloring (ZMod 3)) (u : V) : ¬ cyclicAdj G c u u :=
  fun h ↦ G.irrefl h.1

/-- The cyclic orientation induced by a `ZMod 3`-colouring is asymmetric. -/
theorem cyclicAdj_asymm (c : G.Coloring (ZMod 3)) {u v : V} (h : cyclicAdj G c u v) :
    ¬ cyclicAdj G c v u := by
  rintro ⟨_, hvu⟩
  have h1 := h.2
  have h2 : ∀ a b : ZMod 3, b = a + 1 → a ≠ b + 1 := by decide
  exact h2 (c u) (c v) h1 hvu

/-- Every undirected edge `u v` of `G` is oriented either `u → v` or `v → u` under a proper
`ZMod 3`-colouring `c`. -/
theorem cyclicAdj_or_symm_of_adj (c : G.Coloring (ZMod 3)) {u v : V} (h : G.Adj u v) :
    cyclicAdj G c u v ∨ cyclicAdj G c v u := by
  rcases eq_add_one_or_eq_sub_one_of_adj c h with huv | hvu
  · exact Or.inl ⟨h, huv⟩
  · exact Or.inr ⟨h.symm, eq_sub_one_iff_eq_add_one_zmod_three.mp hvu⟩

/-- Set of incoming neighbours (predecessors) of `v` in the cyclic orientation induced by `c`. -/
def cyclicPredSet (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) (v : V) : Set V :=
  {u : V | cyclicAdj G c u v}

/-- Definitional expansion of `cyclicPredSet`. -/
theorem cyclicPredSet_def (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) (v : V) :
    cyclicPredSet G c v = {u : V | cyclicAdj G c u v} :=
  rfl

/-- Membership characterization for `cyclicPredSet`. -/
@[simp, grind =]
theorem mem_cyclicPredSet {c : G.Coloring (ZMod 3)} {u v : V} :
    u ∈ cyclicPredSet G c v ↔ cyclicAdj G c u v :=
  Iff.rfl

end CyclicOrientation

section CyclicInDegree

variable {V : Type*} {G : SimpleGraph V}

/-- Number of incoming edges at `v` in the cyclic orientation induced by a `ZMod 3`-colouring `c`
on a finite graph `G`. -/
noncomputable def cyclicInDegree (G : SimpleGraph V) [Finite V] (c : G.Coloring (ZMod 3))
    (v : V) : ℕ :=
  #(Set.toFinite (cyclicPredSet G c v)).toFinset

/-- Evaluation of `cyclicInDegree` as the `Set.ncard` of incoming neighbours. -/
theorem cyclicInDegree_def (G : SimpleGraph V) [Finite V] (c : G.Coloring (ZMod 3)) (v : V) :
    cyclicInDegree G c v = (cyclicPredSet G c v).ncard :=
  (Set.ncard_eq_toFinset_card (cyclicPredSet G c v) (Set.toFinite _)).symm

private lemma zmod_three_pred_succ_ne :
    ∀ a b : ZMod 3, a = b + 1 → b ≠ a + 1 := by
  decide

private lemma zmod_three_middle_color :
    ∀ cx cu cv cf : ZMod 3,
      cu = cx + 1 → cv = cu + 1 → cx ≠ cf → cv ≠ cf → cf = cu := by
  decide

private lemma zmod_three_third_of_add_one :
    ∀ a d : ZMod 3, a ≠ d → a + 1 ≠ d → d = a + 1 + 1 ∧ a = d + 1 := by
  decide

private lemma zmod_three_cyclic_triple {a b d : ZMod 3}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (b = a + 1 ∧ d = b + 1 ∧ a = d + 1) ∨ (d = a + 1 ∧ b = d + 1 ∧ a = b + 1) := by
  rcases ne_iff_eq_add_one_or_eq_sub_one_zmod_three.mp hab with hba | hba
  · obtain ⟨hd, ha⟩ := zmod_three_third_of_add_one a d had (hba ▸ hbd)
    exact Or.inl ⟨hba, hba ▸ hd, ha⟩
  · have hab' : a = b + 1 := eq_sub_one_iff_eq_add_one_zmod_three.mp hba
    obtain ⟨hd, hb⟩ := zmod_three_third_of_add_one b d hbd (hab' ▸ had)
    exact Or.inr ⟨hab' ▸ hd, hb, hab'⟩

/-- Along any directed edge `u → v` of the cyclic orientation induced by a `ZMod 3`-colouring `c`
on a finite `(0,2)`-graph, the incoming degree strictly increases:
`cyclicInDegree G c u + 1 ≤ cyclicInDegree G c v`. -/
theorem cyclicInDegree_add_one_le [Finite V] (hG : IsZeroTwoGraph G)
    (c : G.Coloring (ZMod 3)) {u v : V} (huv : cyclicAdj G c u v) :
    cyclicInDegree G c u + 1 ≤ cyclicInDegree G c v := by
  classical
  have hpred_ne_v : ∀ {x : V}, x ∈ cyclicPredSet G c u → x ≠ v := by
    rintro x ⟨_, hxu⟩ rfl
    exact zmod_three_pred_succ_ne (c u) (c x) hxu huv.2
  have hu_mem : ∀ {x : V}, x ∈ cyclicPredSet G c u → u ∈ G.commonNeighbors x v :=
    fun hx ↦ ⟨hx.1, huv.1.symm⟩
  let f : V → V := fun x ↦
    if hx : x ∈ cyclicPredSet G c u then
      (hG.existsUnique_commonNeighbor_ne (hpred_ne_v hx) (hu_mem hx)).choose
    else u
  have hf_spec : ∀ {x : V}, x ∈ cyclicPredSet G c u →
      f x ∈ G.commonNeighbors x v ∧ f x ≠ u := by
    intro x hx
    simp only [f, hx, ↓reduceDIte]
    exact (hG.existsUnique_commonNeighbor_ne (hpred_ne_v hx) (hu_mem hx)).choose_spec.1
  have hf_pred : ∀ {x : V}, x ∈ cyclicPredSet G c u → f x ∈ cyclicPredSet G c v := by
    intro x hx
    obtain ⟨⟨hxf, hvf⟩, _⟩ := hf_spec hx
    have hcol : c (f x) = c u :=
      zmod_three_middle_color (c x) (c u) (c v) (c (f x)) hx.2 huv.2 (c.valid hxf) (c.valid hvf)
    exact ⟨hvf.symm, by rw [hcol, huv.2]⟩
  have hf_inj : Set.InjOn f (cyclicPredSet G c u) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    by_contra hxne
    obtain ⟨⟨hx₁f, hvf⟩, hfu⟩ := hf_spec hx₁
    obtain ⟨⟨hx₂f, _⟩, _⟩ := hf_spec hx₂
    rw [hfeq] at hx₁f hvf hfu
    have hx₁v : x₁ ≠ v := hpred_ne_v hx₁
    have hx₂v : x₂ ≠ v := hpred_ne_v hx₂
    have hsub : ({x₁, x₂, v} : Set V) ⊆ G.commonNeighbors u (f x₂) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨hx₁.1.symm, hx₁f.symm⟩
      · exact ⟨hx₂.1.symm, hx₂f.symm⟩
      · exact ⟨huv.1, hvf.symm⟩
    have hcard3 : ({x₁, x₂, v} : Set V).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [hxne, hx₁v]), Set.encard_pair hx₂v]
      rfl
    have hle : (3 : ℕ∞) ≤ (G.commonNeighbors u (f x₂)).encard :=
      hcard3 ▸ Set.encard_le_encard hsub
    rcases hG hfu.symm with h0 | h2
    · rw [h0] at hle
      exact absurd hle (by decide)
    · rw [h2] at hle
      exact absurd hle (by decide)
  have hu_not_mem : u ∉ f '' cyclicPredSet G c u := by
    rintro ⟨x, hx, hfx⟩
    exact (hf_spec hx).2 hfx
  have hsub_pred : insert u (f '' cyclicPredSet G c u) ⊆ cyclicPredSet G c v := by
    refine Set.insert_subset huv ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf_pred hx
  have hncard_img : (f '' cyclicPredSet G c u).ncard = (cyclicPredSet G c u).ncard := by
    rw [Set.ncard_def, Set.ncard_def, hf_inj.encard_image]
  rw [cyclicInDegree_def, cyclicInDegree_def, ← hncard_img,
    ← Set.ncard_insert_of_notMem hu_not_mem]
  exact Set.ncard_le_ncard hsub_pred

/-- Every finite `3`-colourable `(0,2)`-graph is triangle-free (`CliqueFree 3`). -/
theorem IsZeroTwoGraph.cliqueFree_three [Finite V] (hG : IsZeroTwoGraph G)
    (hc : G.Colorable 3) : G.CliqueFree 3 := by
  obtain ⟨c⟩ := colorable_three_iff_nonempty_coloring_zmod_three.mp hc
  intro s hs
  classical
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
  rcases zmod_three_cyclic_triple (c.valid huv) (c.valid huw) (c.valid hvw) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hp1 := cyclicInDegree_add_one_le hG c ⟨huv, h1⟩
    have hp2 := cyclicInDegree_add_one_le hG c ⟨hvw, h2⟩
    have hp3 := cyclicInDegree_add_one_le hG c ⟨huw.symm, h3⟩
    omega
  · have hp1 := cyclicInDegree_add_one_le hG c ⟨huw, h1⟩
    have hp2 := cyclicInDegree_add_one_le hG c ⟨hvw.symm, h2⟩
    have hp3 := cyclicInDegree_add_one_le hG c ⟨huv.symm, h3⟩
    omega

end CyclicInDegree

/-! ### 3. Four-Cycle Characterization, Rectagraph Completion, and Neighbour Equivalence -/

section FourCycles

variable {V : Type*} {G : SimpleGraph V}

/-- A closed `4`-step walk `a - u - v - b - a` in a simple graph is a cycle if and only if its
opposite vertices are distinct (`a ≠ v ∧ u ≠ b`). -/
@[simp]
theorem isCycle_four_iff {a u v b : V} (hau : G.Adj a u) (huv : G.Adj u v)
    (hvb : G.Adj v b) (hba : G.Adj b a) :
    (Walk.cons hau (Walk.cons huv (Walk.cons hvb (Walk.cons hba Walk.nil)))).IsCycle ↔
      a ≠ v ∧ u ≠ b := by
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, and_true, Walk.edges_cons, Walk.edges_nil,
    Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  have hau_ne : a ≠ u := hau.ne
  have huv_ne : u ≠ v := huv.ne
  have hvb_ne : v ≠ b := hvb.ne
  have hba_ne : b ≠ a := hba.ne
  tauto

/-- Every `4`-cycle rooted at `a` decomposes as a `4`-step walk `a - u - v - b - a` with
`a ≠ v` and `u ≠ b`. -/
theorem exists_eq_cons_of_isCycle_length_four {a : V} {C : G.Walk a a}
    (hC : C.IsCycle) (hl : C.length = 4) :
    ∃ (u v b : V) (hau : G.Adj a u) (huv : G.Adj u v) (hvb : G.Adj v b) (hba : G.Adj b a),
      a ≠ v ∧ u ≠ b ∧
        C = Walk.cons hau (Walk.cons huv (Walk.cons hvb (Walk.cons hba Walk.nil))) := by
  match C with
  | .nil => simp at hl
  | .cons _ .nil => simp at hl
  | .cons _ (.cons _ .nil) => simp at hl
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hl
  | .cons hau (.cons huv (.cons hvb (.cons hba .nil))) =>
    obtain ⟨hav, hub⟩ := (isCycle_four_iff hau huv hvb hba).mp hC
    exact ⟨_, _, _, hau, huv, hvb, hba, hav, hub, rfl⟩
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) =>
    simp only [Walk.length_cons] at hl
    omega

/-- In any `(0,2)`-graph, every `2`-step walk `a - u - v` with `a ≠ v` extends to a unique
`4`-cycle `a - u - v - b - a`. -/
theorem IsZeroTwoGraph.existsUnique_four_cycle_of_adj_of_adj (hG : IsZeroTwoGraph G)
    {a u v : V} (hau : G.Adj a u) (huv : G.Adj u v) (hav : a ≠ v) :
    ∃! b : V, ∃ (hvb : G.Adj v b) (hba : G.Adj b a),
      (Walk.cons hau (Walk.cons huv (Walk.cons hvb (Walk.cons hba Walk.nil)))).IsCycle := by
  have hu : u ∈ G.commonNeighbors a v := ⟨hau, huv.symm⟩
  obtain ⟨b, ⟨⟨hab, hvb⟩, hbu⟩, huniq⟩ := hG.existsUnique_commonNeighbor_ne hav hu
  refine ⟨b, ⟨hvb, hab.symm, (isCycle_four_iff hau huv hvb hab.symm).mpr ⟨hav, hbu.symm⟩⟩, ?_⟩
  rintro b' ⟨hvb', hb'a, hcyc⟩
  obtain ⟨-, hub'⟩ := (isCycle_four_iff hau huv hvb' hb'a).mp hcyc
  exact huniq b' ⟨⟨hb'a.symm, hvb'⟩, hub'.symm⟩

/-- In any `(0,2)`-graph, every path `p` of length `2` from `a` to `v` extends to a unique
`4`-cycle `p.append (v - b - a)`. -/
theorem IsZeroTwoGraph.existsUnique_four_cycle_of_isPath_length_two
    (hG : IsZeroTwoGraph G) {a v : V} {p : G.Walk a v}
    (hp : p.IsPath) (hl : p.length = 2) :
    ∃! b : V, ∃ (hvb : G.Adj v b) (hba : G.Adj b a),
      (p.append (Walk.cons hvb (Walk.cons hba Walk.nil))).IsCycle := by
  match p with
  | .nil => simp at hl
  | .cons _ .nil => simp at hl
  | .cons hau (.cons huv .nil) =>
    have hav : a ≠ v := by
      rw [Walk.cons_isPath_iff] at hp
      intro heq
      exact hp.2 (by simp [heq])
    exact hG.existsUnique_four_cycle_of_adj_of_adj hau huv hav
  | .cons _ (.cons _ (.cons _ _)) =>
    simp only [Walk.length_cons] at hl
    omega

private lemma not_adj_of_cliqueFree_three (htf : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  classical
  exact fun hbc ↦ htf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- Rectagraph property for triangle-free `(0,2)`-graphs: for every `2`-step walk `a - u - v` with
`a ≠ v`, the endpoints `a` and `v` are non-adjacent, and there is a unique vertex `b` completing an
induced (chordless) `4`-cycle `a - u - v - b - a`. -/
theorem IsZeroTwoGraph.existsUnique_induced_four_cycle (hG : IsZeroTwoGraph G)
    (htf : G.CliqueFree 3) {a u v : V} (hau : G.Adj a u) (huv : G.Adj u v)
    (hav : a ≠ v) :
    ¬ G.Adj a v ∧ ∃! b : V, ¬ G.Adj u b ∧ ∃ (hvb : G.Adj v b) (hba : G.Adj b a),
      (Walk.cons hau (Walk.cons huv (Walk.cons hvb (Walk.cons hba Walk.nil)))).IsCycle := by
  refine ⟨not_adj_of_cliqueFree_three htf hau.symm huv, ?_⟩
  obtain ⟨b, ⟨hvb, hba, hcyc⟩, huniq⟩ :=
    hG.existsUnique_four_cycle_of_adj_of_adj hau huv hav
  refine ⟨b, ⟨not_adj_of_cliqueFree_three htf huv.symm hvb, hvb, hba, hcyc⟩, ?_⟩
  rintro b' ⟨-, hc'⟩
  exact huniq b' hc'

/-- For an edge `u v` in a `(0,2)`-graph `G`, the bijection between `N(u) \ {v}` and `N(v) \ {u}`
sending each `a ∈ N(u) \ {v}` to the unique common neighbour of `a` and `v` distinct from `u`. -/
noncomputable def IsZeroTwoGraph.neighborDiffEquiv (hG : IsZeroTwoGraph G) {u v : V}
    (huv : G.Adj u v) :
    {x : V // G.Adj u x ∧ x ≠ v} ≃ {y : V // G.Adj v y ∧ y ≠ u} where
  toFun a :=
    ⟨(hG.existsUnique_commonNeighbor_ne a.2.2 ⟨a.2.1.symm, huv.symm⟩).choose,
      (hG.existsUnique_commonNeighbor_ne a.2.2 ⟨a.2.1.symm, huv.symm⟩).choose_spec.1.1.2,
      (hG.existsUnique_commonNeighbor_ne a.2.2 ⟨a.2.1.symm, huv.symm⟩).choose_spec.1.2⟩
  invFun b :=
    ⟨(hG.existsUnique_commonNeighbor_ne b.2.2 ⟨b.2.1.symm, huv⟩).choose,
      (hG.existsUnique_commonNeighbor_ne b.2.2 ⟨b.2.1.symm, huv⟩).choose_spec.1.1.2,
      (hG.existsUnique_commonNeighbor_ne b.2.2 ⟨b.2.1.symm, huv⟩).choose_spec.1.2⟩
  left_inv a := by
    apply Subtype.ext
    have hb := (hG.existsUnique_commonNeighbor_ne a.2.2 ⟨a.2.1.symm, huv.symm⟩).choose_spec.1
    exact ((hG.existsUnique_commonNeighbor_ne hb.2 ⟨hb.1.2.symm, huv⟩).choose_spec.2
      a.1 ⟨⟨hb.1.1.symm, a.2.1⟩, a.2.2⟩).symm
  right_inv b := by
    apply Subtype.ext
    have ha := (hG.existsUnique_commonNeighbor_ne b.2.2 ⟨b.2.1.symm, huv⟩).choose_spec.1
    exact ((hG.existsUnique_commonNeighbor_ne ha.2 ⟨ha.1.2.symm, huv.symm⟩).choose_spec.2
      b.1 ⟨⟨ha.1.1.symm, b.2.1⟩, b.2.2⟩).symm

/-- Definitional evaluation of `IsZeroTwoGraph.neighborDiffEquiv` on underlying vertices. -/
theorem IsZeroTwoGraph.neighborDiffEquiv_def (hG : IsZeroTwoGraph G) {u v : V}
    (huv : G.Adj u v) (a : {x : V // G.Adj u x ∧ x ≠ v}) :
    (hG.neighborDiffEquiv huv a).1 =
      (hG.existsUnique_commonNeighbor_ne a.2.2 ⟨a.2.1.symm, huv.symm⟩).choose :=
  rfl

/-- Every `a ∈ N(u) \ {v}` is adjacent to its image under `hG.neighborDiffEquiv huv`. -/
@[simp]
theorem adj_neighborDiffEquiv (hG : IsZeroTwoGraph G) {u v : V} (huv : G.Adj u v)
    (a : {x : V // G.Adj u x ∧ x ≠ v}) :
    G.Adj a.1 (hG.neighborDiffEquiv huv a).1 :=
  (hG.existsUnique_commonNeighbor_ne a.2.2 ⟨a.2.1.symm, huv.symm⟩).choose_spec.1.1.1

/-- Logical characterization of `IsZeroTwoGraph.neighborDiffEquiv`: for `a ∈ N(u) \ {v}` and
`b ∈ N(v) \ {u}`, `hG.neighborDiffEquiv huv a = b` holds if and only if `a` and `b` are adjacent. -/
theorem IsZeroTwoGraph.neighborDiffEquiv_eq_iff (hG : IsZeroTwoGraph G) {u v : V}
    (huv : G.Adj u v) (a : {x : V // G.Adj u x ∧ x ≠ v})
    (b : {y : V // G.Adj v y ∧ y ≠ u}) :
    hG.neighborDiffEquiv huv a = b ↔ G.Adj a.1 b.1 := by
  refine ⟨fun h ↦ h ▸ adj_neighborDiffEquiv hG huv a, fun hab ↦ ?_⟩
  apply Subtype.ext
  exact ((hG.existsUnique_commonNeighbor_ne a.2.2 ⟨a.2.1.symm, huv.symm⟩).choose_spec.2
    b.1 ⟨⟨hab, b.2.1⟩, b.2.2⟩).symm

/-- Reversing the oriented edge `u v` inverts `IsZeroTwoGraph.neighborDiffEquiv`. -/
@[simp]
theorem neighborDiffEquiv_symm_eq (hG : IsZeroTwoGraph G) {u v : V} (huv : G.Adj u v) :
    (hG.neighborDiffEquiv huv).symm = hG.neighborDiffEquiv huv.symm :=
  rfl

/-- For every `a ∈ N(u) \ {v}`, the closed `4`-step walk
`u - v - (hG.neighborDiffEquiv huv a) - a - u` is a `4`-cycle in `G`. -/
theorem isCycle_neighborDiffEquiv (hG : IsZeroTwoGraph G) {u v : V} (huv : G.Adj u v)
    (a : {x : V // G.Adj u x ∧ x ≠ v}) :
    (Walk.cons huv
      (Walk.cons (hG.neighborDiffEquiv huv a).2.1
        (Walk.cons (adj_neighborDiffEquiv hG huv a).symm
          (Walk.cons a.2.1.symm Walk.nil)))).IsCycle :=
  (isCycle_four_iff huv (hG.neighborDiffEquiv huv a).2.1
    (adj_neighborDiffEquiv hG huv a).symm a.2.1.symm).mpr
    ⟨(hG.neighborDiffEquiv huv a).2.2.symm, a.2.2.symm⟩

/-- In any `(0,2)`-graph, `N(u) \ {v}` and `N(v) \ {u}` have the same `Set.ncard` whenever `u` and
`v` are adjacent. -/
theorem IsZeroTwoGraph.ncard_neighborSet_sdiff_eq (hG : IsZeroTwoGraph G)
    {u v : V} (huv : G.Adj u v) :
    (G.neighborSet u \ {v}).ncard = (G.neighborSet v \ {u}).ncard := by
  let e₁ : ↑(G.neighborSet u \ {v}) ≃ {x : V // G.Adj u x ∧ x ≠ v} :=
    Equiv.subtypeEquivRight fun x ↦ by simp [mem_neighborSet]
  let e₂ : {y : V // G.Adj v y ∧ y ≠ u} ≃ ↑(G.neighborSet v \ {u}) :=
    Equiv.subtypeEquivRight fun y ↦ by simp [mem_neighborSet]
  rw [Set.ncard_def, Set.ncard_def,
    Set.encard_congr ((e₁.trans (hG.neighborDiffEquiv huv)).trans e₂)]

/-- Adjacent vertices in a finite `(0,2)`-graph have neighbourhoods of equal `Set.ncard`. -/
theorem IsZeroTwoGraph.ncard_neighborSet_eq_of_adj [Finite V] (hG : IsZeroTwoGraph G)
    {u v : V} (huv : G.Adj u v) :
    (G.neighborSet u).ncard = (G.neighborSet v).ncard := by
  have hu : G.neighborSet u = insert v (G.neighborSet u \ {v}) := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem huv]
  have hv : G.neighborSet v = insert u (G.neighborSet v \ {u}) := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem huv.symm]
  rw [hu, hv, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    hG.ncard_neighborSet_sdiff_eq huv]

/-- Adjacent vertices in a finite `(0,2)`-graph have equal vertex degrees. -/
theorem IsZeroTwoGraph.degree_eq_of_adj [Fintype V] [DecidableRel G.Adj]
    (hG : IsZeroTwoGraph G) {u v : V} (huv : G.Adj u v) :
    G.degree u = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_neighborFinset, coe_neighborFinset]
  exact hG.ncard_neighborSet_eq_of_adj huv

end FourCycles

end Papers.arxiv_2607_10125
