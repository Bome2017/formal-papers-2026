module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Gibson, "Sheaves as a Means of
   Maintaining Consistency in Model-based Systems Engineering", arXiv:2605.08609 (v1),
   https://arxiv.org/abs/2605.08609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Sheaves.PresheafOfFunctions
public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

import Mathlib.Topology.Sheaves.SheafOfFunctions

/-!
# Architectural Sites and Design Presheaves

This module formalizes the interface-primitive topological construction of architectural sites and
design presheaves for multi-view cyber-physical systems engineering, following Section 3 of
Josh Gibson, *"Sheaves as a Means of Maintaining Consistency in Model-based Systems Engineering"*
(`arXiv:2605.08609v1`).

## Main declarations

* `ArchitecturalSite`: type synonym for `TopCat`, representing a topological space of pairwise
  engineering interfaces.
* `discreteSite`: equips a discrete type of interface points with its bundled `ArchitecturalSite`.
* `InterfacePoint`: unordered pair of interacting views in a simple interaction graph `G`,
  equipped with the discrete topology and finite/decidable instances.
* `interfaceSite`: the discrete architectural site on `InterfacePoint G`.
* `viewOpen`: the open subset of `interfaceSite G` consisting of all interfaces involving view `k`,
  together with covering, two-view incidence, pairwise overlap, and complete-graph cardinality
  lemmas (`viewOpen_covers`, `existsUnique_pair_mem_viewOpen`, `card_views_of_interface`,
  `viewOpen_inf_subsingleton`, `viewOpen_inf_eq_singleton_of_adj`, `card_viewOpen_inf_of_adj`,
  `viewOpen_inf_eq_bot_of_not_adj`, `card_interfacePoint_complete`).
* `DesignPresheaf`: type synonym for `TopCat.Presheaf C X`, assigning local design objects to
  open views.
* `sectionDesignPresheaf`: the dependent-function design presheaf assigning `∀ x : U.unop, P x.1`
  to each open set `U`, proved to satisfy the sheaf condition (`sectionDesignPresheaf_isSheaf`),
  the pairwise intersection condition (`sectionDesignPresheaf_isSheafPairwise`), and unique
  gluing (`sectionDesignPresheaf_unique_gluing`).

## Source correspondence

* `ArchitecturalSite`, `discreteSite`, `InterfacePoint`, `interfaceSite`, and `viewOpen`
  formalize the interface-primitive topological space and view open sets of Section 3.1.
* `DesignPresheaf` and `sectionDesignPresheaf` formalize the design presheaf of coupling
  parameters of Section 3.2.
* `sectionDesignPresheaf_isSheaf`, `sectionDesignPresheaf_isSheafPairwise`, and
  `sectionDesignPresheaf_unique_gluing` establish the general sheaf, pairwise-intersection, and
  unique-gluing properties of `sectionDesignPresheaf` used in Sections 3.2 and 5.
-/

@[expose] public section

namespace Papers.arxiv_2605_08609

open CategoryTheory TopologicalSpace Opposite

universe u v w

/-- An architectural site is a topological space whose points represent pairwise engineering
interfaces and whose open sets represent engineering views. -/
abbrev ArchitecturalSite := TopCat

/-- Construct a discrete architectural site from a type `X` by equipping `X` with the
discrete topology. -/
def discreteSite (X : Type u) : ArchitecturalSite.{u} :=
  @TopCat.of X ⊥

/-- Every `discreteSite X` carries the discrete topology. -/
instance instDiscreteTopologyDiscreteSite (X : Type u) :
    DiscreteTopology (discreteSite X) :=
  ⟨rfl⟩

/-- The underlying type of `discreteSite X` is `X`. -/
theorem coe_discreteSite (X : Type u) :
    (discreteSite X : Type u) = X :=
  rfl

/-- A pairwise interface point of an engineering view interaction graph `G`, given by an
unordered pair of views `edge : Sym2 V` belonging to the edge set of `G`. -/
@[ext]
structure InterfacePoint {V : Type u} (G : SimpleGraph V) : Type u where
  /-- The unordered pair of engineering views coupled at this interface. -/
  edge : Sym2 V
  /-- Proof that the coupled views interact in `G`. -/
  mem_edgeSet : edge ∈ G.edgeSet

/-- Equivalence between `InterfacePoint G` and the subtype `G.edgeSet` of edges of `G`. -/
def interfacePointEquivEdgeSet {V : Type u} (G : SimpleGraph V) :
    InterfacePoint G ≃ G.edgeSet where
  toFun e := ⟨e.edge, e.mem_edgeSet⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `interfacePointEquivEdgeSet` on an interface point. -/
@[simp]
theorem interfacePointEquivEdgeSet_apply {V : Type u} (G : SimpleGraph V)
    (e : InterfacePoint G) :
    interfacePointEquivEdgeSet G e = ⟨e.edge, e.mem_edgeSet⟩ :=
  rfl

/-- Evaluation of the inverse of `interfacePointEquivEdgeSet` on a graph edge. -/
@[simp]
theorem interfacePointEquivEdgeSet_symm_apply {V : Type u} (G : SimpleGraph V)
    (e : G.edgeSet) :
    (interfacePointEquivEdgeSet G).symm e = ⟨e.1, e.2⟩ :=
  rfl

/-- Finite type instance on `InterfacePoint G` induced by `G.edgeSet`. -/
instance instFintypeInterfacePoint {V : Type u} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] : Fintype (InterfacePoint G) :=
  Fintype.ofEquiv G.edgeSet (interfacePointEquivEdgeSet G).symm

/-- Decidable equality on `InterfacePoint G` induced by equality of underlying edges. -/
instance instDecidableEqInterfacePoint {V : Type u} (G : SimpleGraph V) [DecidableEq V] :
    DecidableEq (InterfacePoint G) :=
  fun e₁ e₂ => decidable_of_iff (e₁.edge = e₂.edge) InterfacePoint.ext_iff.symm

/-- Discrete topological space structure on `InterfacePoint G`. -/
instance instTopologicalSpaceInterfacePoint {V : Type u} (G : SimpleGraph V) :
    TopologicalSpace (InterfacePoint G) :=
  ⊥

/-- `InterfacePoint G` is equipped with the discrete topology. -/
instance instDiscreteTopologyInterfacePoint {V : Type u} (G : SimpleGraph V) :
    DiscreteTopology (InterfacePoint G) :=
  ⟨rfl⟩

/-- The discrete architectural site whose points are the pairwise interface points of `G`. -/
abbrev interfaceSite {V : Type u} (G : SimpleGraph V) : ArchitecturalSite.{u} :=
  TopCat.of (InterfacePoint G)

/-- Finite type instance on the underlying carrier of `interfaceSite G`. -/
instance instFintypeInterfaceSite {V : Type u} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] : Fintype (interfaceSite G) :=
  inferInstanceAs (Fintype (InterfacePoint G))

/-- The open set in `interfaceSite G` corresponding to engineering view `k`, consisting of all
interface points involving `k`. -/
def viewOpen {V : Type u} (G : SimpleGraph V) (k : V) : Opens (interfaceSite G) :=
  ⟨{e : InterfacePoint G | k ∈ e.edge}, isOpen_discrete _⟩

/-- Membership in `viewOpen G k` holds if and only if `k` is an endpoint of the interface edge. -/
@[simp]
theorem mem_viewOpen_iff {V : Type u} (G : SimpleGraph V) (k : V) (e : InterfacePoint G) :
    e ∈ viewOpen G k ↔ k ∈ e.edge :=
  Iff.rfl

/-- Decidable membership in `viewOpen G k` when vertex equality is decidable. -/
instance instDecidableMemViewOpen {V : Type u} (G : SimpleGraph V)
    [DecidableEq V] (e : interfaceSite G) (k : V) :
    Decidable (e ∈ viewOpen G k) :=
  decidable_of_iff (k ∈ InterfacePoint.edge e) Iff.rfl

/-- Decidable membership in the intersection of two open sets on `interfaceSite G`. -/
instance instDecidableMemOpensInf {V : Type u} (G : SimpleGraph V)
    (U W : Opens (interfaceSite G))
    [∀ e : interfaceSite G, Decidable (e ∈ U)]
    [∀ e : interfaceSite G, Decidable (e ∈ W)]
    (e : interfaceSite G) :
    Decidable (e ∈ U ⊓ W) :=
  decidable_of_iff (e ∈ U ∧ e ∈ W) Opens.mem_inf.symm

/-- Every interface point involves at least one view, so the view opens cover the architectural
site. -/
theorem viewOpen_covers {V : Type u} (G : SimpleGraph V) :
    ⨆ k : V, viewOpen G k = ⊤ := by
  refine SetLike.ext fun (e : InterfacePoint G) => ?_
  simp only [Opens.mem_iSup, Opens.mem_top, iff_true]
  exact ⟨e.edge.out.1, Sym2.out_fst_mem e.edge⟩

/-- Every interface point involves exactly two distinct views. -/
theorem existsUnique_pair_mem_viewOpen {V : Type u} (G : SimpleGraph V) (e : InterfacePoint G) :
    ∃ k₁ k₂ : V, k₁ ≠ k₂ ∧ ∀ k : V, e ∈ viewOpen G k ↔ k = k₁ ∨ k = k₂ := by
  rcases e with ⟨⟨k₁, k₂⟩, he⟩
  refine ⟨k₁, k₂, G.ne_of_adj he, fun k => ?_⟩
  exact Sym2.mem_iff

/-- Each interface point is covered by exact two views. -/
theorem card_views_of_interface {V : Type u} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] (e : InterfacePoint G) :
    Fintype.card {k : V // e ∈ viewOpen G k} = 2 := by
  obtain ⟨k₁, k₂, hne, hk⟩ := existsUnique_pair_mem_viewOpen G e
  have heq : {k : V // e ∈ viewOpen G k} ≃ ({k₁, k₂} : Finset V) :=
    { toFun := fun ⟨k, h⟩ => ⟨k, by simp [(hk k).mp h]⟩
      invFun := fun ⟨k, h⟩ => ⟨k, (hk k).mpr (by simpa using h)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_pair hne]

/-- For distinct views `k ≠ l`, the pairwise overlap `viewOpen G k ⊓ viewOpen G l` contains at
most one interface point. -/
theorem viewOpen_inf_subsingleton {V : Type u} (G : SimpleGraph V) {k l : V} (hkl : k ≠ l) :
    Subsingleton (viewOpen G k ⊓ viewOpen G l : Opens (interfaceSite G)) := by
  refine ⟨fun ⟨(e₁ : InterfacePoint G), he₁⟩ ⟨(e₂ : InterfacePoint G), he₂⟩ =>
    Subtype.ext <| InterfacePoint.ext ?_⟩
  simp only [Opens.mem_inf] at he₁ he₂
  exact Sym2.eq_of_ne_mem hkl he₁.1 he₁.2 he₂.1 he₂.2

/-- When views `k` and `l` interact (`G.Adj k l`), their pairwise overlap is the singleton open
set containing the interface `⟨s(k, l), h⟩`. -/
theorem viewOpen_inf_eq_singleton_of_adj {V : Type u} (G : SimpleGraph V) {k l : V}
    (h : G.Adj k l) :
    viewOpen G k ⊓ viewOpen G l = ⟨{⟨s(k, l), h⟩}, isOpen_discrete _⟩ := by
  refine SetLike.ext fun (e : InterfacePoint G) => ?_
  simp only [Opens.mem_inf, Opens.mem_mk, Set.mem_singleton_iff, InterfacePoint.ext_iff]
  exact Sym2.mem_and_mem_iff (G.ne_of_adj h)

/-- When views `k` and `l` interact (`G.Adj k l`), their pairwise overlap has cardinality `1`. -/
theorem card_viewOpen_inf_of_adj {V : Type u} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k l : V} (h : G.Adj k l) :
    Fintype.card (viewOpen G k ⊓ viewOpen G l : Opens (interfaceSite G)) = 1 := by
  have hmem : (⟨s(k, l), h⟩ : InterfacePoint G) ∈ viewOpen G k ⊓ viewOpen G l :=
    ⟨Sym2.mem_mk_left k l, Sym2.mem_mk_right k l⟩
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨⟨s(k, l), h⟩, hmem⟩, fun x => (viewOpen_inf_subsingleton G (G.ne_of_adj h)).elim x _⟩

/-- When distinct views `k ≠ l` do not interact (`¬ G.Adj k l`), their pairwise overlap is
empty (`⊥`). -/
theorem viewOpen_inf_eq_bot_of_not_adj {V : Type u} (G : SimpleGraph V) {k l : V}
    (hkl : k ≠ l) (hnadj : ¬ G.Adj k l) :
    viewOpen G k ⊓ viewOpen G l = ⊥ := by
  refine SetLike.ext fun (e : InterfacePoint G) => ?_
  simp only [Opens.mem_inf, Opens.mem_bot, iff_false, not_and]
  intro hk hl
  have hedge : e.edge = s(k, l) := (Sym2.mem_and_mem_iff hkl).mp ⟨hk, hl⟩
  have hmem := e.mem_edgeSet
  rw [hedge, G.mem_edgeSet] at hmem
  exact hnadj hmem

/-- The complete interaction graph on `n` views has `Nat.choose n 2` interface points. -/
theorem card_interfacePoint_complete (n : ℕ) :
    Fintype.card (InterfacePoint (⊤ : SimpleGraph (Fin n))) = Nat.choose n 2 := by
  rw [Fintype.card_congr (interfacePointEquivEdgeSet (⊤ : SimpleGraph (Fin n))),
    SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- A complete three-view architectural site has `3` interface points. -/
theorem card_interfacePoint_complete_three :
    Fintype.card (InterfacePoint (⊤ : SimpleGraph (Fin 3))) = 3 := by
  rw [card_interfacePoint_complete]
  decide

/-- A complete ten-view architectural site has `45` interface points. -/
theorem card_interfacePoint_complete_ten :
    Fintype.card (InterfacePoint (⊤ : SimpleGraph (Fin 10))) = 45 := by
  rw [card_interfacePoint_complete]
  decide

/-- A `C`-valued design presheaf on an architectural site `X` assigns to each open view `U` a
local design object in `C` and to each view inclusion a restriction morphism. -/
abbrev DesignPresheaf (X : ArchitecturalSite.{w}) (C : Type u) [Category.{v} C] :
    Type max u v w :=
  TopCat.Presheaf C X

/-- The section design presheaf on an architectural site `X` with parameter type family
`P : X → Type u` assigns to each open view `U` the dependent product `∀ x : U.unop, P x.1` of
coupling parameter choices, with restriction given by projection. -/
def sectionDesignPresheaf (X : ArchitecturalSite.{u}) (P : X → Type u) :
    DesignPresheaf X (Type u) where
  obj U := ∀ x : U.unop, P x.1
  map f := ↾fun s x => s ⟨x.1, leOfHom f.unop x.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sections of `sectionDesignPresheaf X P` over `U` are dependent functions
`∀ x : U.unop, P x.1`. -/
theorem sectionDesignPresheaf_obj (X : ArchitecturalSite.{u}) (P : X → Type u)
    (U : (Opens X)ᵒᵖ) :
    (sectionDesignPresheaf X P).obj U = ∀ x : U.unop, P x.1 :=
  rfl

/-- The restriction map of `sectionDesignPresheaf X P` along `f : U ⟶ V` restricts sections to
`V.unop`. -/
@[simp]
theorem sectionDesignPresheaf_map (X : ArchitecturalSite.{u}) (P : X → Type u)
    {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) (s : ∀ x : U.unop, P x.1) :
    dsimp% (sectionDesignPresheaf X P).map f s =
      fun x : V.unop => s ⟨x.1, leOfHom f.unop x.2⟩ :=
  rfl

/-- `sectionDesignPresheaf X P` agrees definitionally with Mathlib's dependent function presheaf
`TopCat.presheafToTypes X P`. -/
theorem sectionDesignPresheaf_eq_presheafToTypes (X : ArchitecturalSite.{u}) (P : X → Type u) :
    sectionDesignPresheaf X P = TopCat.presheafToTypes X P :=
  rfl

/-- The section design presheaf `sectionDesignPresheaf X P` satisfies the sheaf condition. -/
theorem sectionDesignPresheaf_isSheaf (X : ArchitecturalSite.{u}) (P : X → Type u) :
    (sectionDesignPresheaf X P).IsSheaf := by
  rw [sectionDesignPresheaf_eq_presheafToTypes]
  exact TopCat.Presheaf.toTypes_isSheaf X P

/-- The section design presheaf `sectionDesignPresheaf X P` satisfies the pairwise intersection
sheaf condition. -/
theorem sectionDesignPresheaf_isSheafPairwise (X : ArchitecturalSite.{u}) (P : X → Type u) :
    (sectionDesignPresheaf X P).IsSheafPairwiseIntersections :=
  (TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections
    (sectionDesignPresheaf X P)).mp (sectionDesignPresheaf_isSheaf X P)

/-- Any pairwise compatible family of local designs for `sectionDesignPresheaf X P` glues to a
unique global section over the union `iSup U`. -/
theorem sectionDesignPresheaf_unique_gluing (X : ArchitecturalSite.{u}) (P : X → Type u)
    {ι : Type*} (U : ι → Opens X)
    (sf : ∀ i : ι, (sectionDesignPresheaf X P).obj (op (U i)))
    (hcompat : (sectionDesignPresheaf X P).IsCompatible U sf) :
    ∃! s : (sectionDesignPresheaf X P).obj (op (iSup U)),
      (sectionDesignPresheaf X P).IsGluing U sf s :=
  (sectionDesignPresheaf_isSheaf X P).isSheafUniqueGluing_types sf hcompat

/-- Bundled sheaf of coupling parameter sections over an architectural site `X`. -/
def sectionDesignSheaf (X : ArchitecturalSite.{u}) (P : X → Type u) :
    TopCat.Sheaf (Type u) X :=
  ⟨sectionDesignPresheaf X P, sectionDesignPresheaf_isSheaf X P⟩

/-- The underlying presheaf of `sectionDesignSheaf X P` is `sectionDesignPresheaf X P`. -/
@[simp]
theorem sectionDesignSheaf_val (X : ArchitecturalSite.{u}) (P : X → Type u) :
    (sectionDesignSheaf X P).1 = sectionDesignPresheaf X P :=
  rfl

end Papers.arxiv_2605_08609
