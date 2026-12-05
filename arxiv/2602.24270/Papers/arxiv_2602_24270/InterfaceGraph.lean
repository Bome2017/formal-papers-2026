module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Gwenaël Joret, Piotr
   Micek, Martin Milanič, Michał Pilipczuk, "Tree decompositions whose trees are subgraphs: An
   application of Simon's factorization", arXiv:2602.24270 (v1),
   https://arxiv.org/abs/2602.24270. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

/-!
# `k`-Interface Graphs, Gluing, and the Interface Semigroup

This module formalizes vertex separation, `k`-interface graphs, isomorphisms of `k`-interface
graphs, ambient `k`-interface graphs with compatibility and gluing, basic properties of glued
compatible sequences, and the semigroup `InterfaceClass k` of isomorphism classes of finite
`k`-interface graphs under standard Lean axioms, following Section 2 of Bourneuf, Joret, Micek,
Milanič, and Pilipczuk (`arXiv:2602.24270v1`).

## Main declarations

* `Papers.arxiv_2602_24270.Separates`: vertex-set separation in a `SimpleGraph`.
* `Papers.arxiv_2602_24270.InterfaceGraph`: a `k`-interface graph `(G, φ, L, R)`.
* `Papers.arxiv_2602_24270.InterfaceGraph.IsBasic`: basic `k`-interface graphs (`L ∪ R = univ`).
* `Papers.arxiv_2602_24270.InterfaceIso`: isomorphism of `k`-interface graphs.
* `Papers.arxiv_2602_24270.SubInterfaceGraph`: ambient `k`-interface graphs on a vertex subset.
* `Papers.arxiv_2602_24270.AreCompatible`, `SubInterfaceGraph.glue`: compatible pairs and `⊕`.
* `Papers.arxiv_2602_24270.IsCompatibleSeq`, `foldGlue`: compatible sequences and iterated `⊕`.
* `Papers.arxiv_2602_24270.foldGlue_separates`: boundary vertex separation in glued sequences.
* `Papers.arxiv_2602_24270.InterfaceClass`: isomorphism classes `ℐ_k` with `Semigroup` instance.
* `Papers.arxiv_2602_24270.exists_compatibleSeq_representing`: realization of any finite
  sequence of classes in `InterfaceClass k` by a compatible sequence of ambient interface graphs.
* `Papers.arxiv_2602_24270.foldGlue_represents`: compatibility of `foldGlue` with the semigroup
  product on `InterfaceClass k`.

## Source correspondence

* Section 2: vertex separation, `k`-interface graphs, compatibility,
  gluing `⊕`, isomorphism, semigroup `(ℐ_k, ⊕)`, and `\label{lemma:basic}` of `arXiv:2602.24270v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_24270

open SimpleGraph

/-! ### Vertex Separation -/

/-- In a graph `G`, a vertex subset `S` separates `A` and `B` if every path in `G` from a vertex
of `A` to a vertex of `B` contains at least one vertex of `S`. -/
def Separates {U : Type*} (G : SimpleGraph U) (A B S : Set U) : Prop :=
  ∀ ⦃u : U⦄, u ∈ A → ∀ ⦃v : U⦄, v ∈ B → ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ S

theorem separates_def {U : Type*} (G : SimpleGraph U) (A B S : Set U) :
    Separates G A B S = (∀ ⦃u : U⦄, u ∈ A → ∀ ⦃v : U⦄, v ∈ B →
      ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ S) := by rw [Separates]

@[simp, grind =] theorem separates_iff {U : Type*} {G : SimpleGraph U} {A B S : Set U} :
    Separates G A B S ↔ ∀ ⦃u : U⦄, u ∈ A → ∀ ⦃v : U⦄, v ∈ B →
      ∀ p : G.Walk u v, p.IsPath → ∃ z ∈ p.support, z ∈ S := by rw [Separates]

/-- Separation quantified over paths is equivalent to separation quantified over all walks. -/
theorem separates_iff_forall_walk {U : Type*} {G : SimpleGraph U} {A B S : Set U} :
    Separates G A B S ↔
      ∀ ⦃u : U⦄, u ∈ A → ∀ ⦃v : U⦄, v ∈ B → ∀ p : G.Walk u v, ∃ z ∈ p.support, z ∈ S := by
  classical
  refine ⟨fun h u hu v hv p ↦ ?_, fun h u hu v hv p _ ↦ h hu hv p⟩
  obtain ⟨z, hz, hzS⟩ := h hu hv (p.toPath : G.Walk u v) p.toPath.2
  exact ⟨z, p.support_toPath_subset_support hz, hzS⟩

/-! ### `k`-Interface Graphs and Isomorphisms -/

/-- A `k`-interface graph on vertex type `V` consists of a simple graph `G`, a vertex labeling
`label : V → Fin k`, and left/right boundary subsets on each of which `label` is injective. -/
@[ext]
structure InterfaceGraph (k : ℕ) (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The interface vertex labeling into `Fin k`. -/
  label : V → Fin k
  /-- The set of left interface vertices. -/
  leftSet : Set V
  /-- The set of right interface vertices. -/
  rightSet : Set V
  /-- Injectivity of `label` on `leftSet`. -/
  injOn_leftSet : Set.InjOn label leftSet
  /-- Injectivity of `label` on `rightSet`. -/
  injOn_rightSet : Set.InjOn label rightSet

/-- A `k`-interface graph is basic if every vertex belongs to `leftSet ∪ rightSet`. -/
def InterfaceGraph.IsBasic {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) : Prop :=
  𝔾.leftSet ∪ 𝔾.rightSet = Set.univ

theorem InterfaceGraph.isBasic_def {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.IsBasic = (𝔾.leftSet ∪ 𝔾.rightSet = Set.univ) := by rw [IsBasic]
@[simp, grind =] theorem InterfaceGraph.isBasic_iff {k : ℕ} {V : Type*} {𝔾 : InterfaceGraph k V} :
    𝔾.IsBasic ↔ 𝔾.leftSet ∪ 𝔾.rightSet = Set.univ := by rw [IsBasic]

/-- The left boundary of a `k`-interface graph is finite. -/
theorem InterfaceGraph.finite_leftSet {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.leftSet.Finite :=
  Set.Finite.of_injOn (f := 𝔾.label) (Set.mapsTo_univ _ _) 𝔾.injOn_leftSet Set.finite_univ

/-- The right boundary of a `k`-interface graph is finite. -/
theorem InterfaceGraph.finite_rightSet {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.rightSet.Finite :=
  Set.Finite.of_injOn (f := 𝔾.label) (Set.mapsTo_univ _ _) 𝔾.injOn_rightSet Set.finite_univ

/-- The cardinality of `leftSet` in a `k`-interface graph is at most `k`. -/
theorem InterfaceGraph.ncard_leftSet_le {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.leftSet.ncard ≤ k := by
  calc 𝔾.leftSet.ncard = (𝔾.label '' 𝔾.leftSet).ncard := 𝔾.injOn_leftSet.ncard_image.symm
    _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = k := by simp

/-- The cardinality of `rightSet` in a `k`-interface graph is at most `k`. -/
theorem InterfaceGraph.ncard_rightSet_le {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.rightSet.ncard ≤ k := by
  calc 𝔾.rightSet.ncard = (𝔾.label '' 𝔾.rightSet).ncard := 𝔾.injOn_rightSet.ncard_image.symm
    _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = k := by simp

/-- Every basic `k`-interface graph has at most `2 * k` vertices. -/
theorem InterfaceGraph.card_le_two_mul_of_isBasic {k : ℕ} {V : Type*}
    {𝔾 : InterfaceGraph k V} (hB : 𝔾.IsBasic) : Nat.card V ≤ 2 * k := by
  calc Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
    _ = (𝔾.leftSet ∪ 𝔾.rightSet).ncard := by rw [hB]
    _ ≤ 𝔾.leftSet.ncard + 𝔾.rightSet.ncard := Set.ncard_union_le 𝔾.leftSet 𝔾.rightSet
    _ ≤ k + k := Nat.add_le_add 𝔾.ncard_leftSet_le 𝔾.ncard_rightSet_le
    _ = 2 * k := (two_mul k).symm

/-- An isomorphism between two `k`-interface graphs is a vertex bijection preserving adjacency,
interface labels, and membership in the left and right boundary sets. -/
@[ext]
structure InterfaceIso {k : ℕ} {V₁ V₂ : Type*}
    (𝔾₁ : InterfaceGraph k V₁) (𝔾₂ : InterfaceGraph k V₂) extends V₁ ≃ V₂ where
  /-- Preservation and reflection of graph adjacency. -/
  map_adj_iff : ∀ {u v : V₁}, 𝔾₂.graph.Adj (toEquiv u) (toEquiv v) ↔ 𝔾₁.graph.Adj u v
  /-- Preservation of vertex labels. -/
  map_label : ∀ u : V₁, 𝔾₂.label (toEquiv u) = 𝔾₁.label u
  /-- Preservation and reflection of left boundary membership. -/
  mem_leftSet_iff : ∀ u : V₁, toEquiv u ∈ 𝔾₂.leftSet ↔ u ∈ 𝔾₁.leftSet
  /-- Preservation and reflection of right boundary membership. -/
  mem_rightSet_iff : ∀ u : V₁, toEquiv u ∈ 𝔾₂.rightSet ↔ u ∈ 𝔾₁.rightSet

/-- Identity isomorphism on a `k`-interface graph. -/
def InterfaceIso.refl {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) : InterfaceIso 𝔾 𝔾 where
  toEquiv := Equiv.refl V; map_adj_iff := Iff.rfl; map_label _ := rfl
  mem_leftSet_iff _ := Iff.rfl; mem_rightSet_iff _ := Iff.rfl

/-- Inverse of an isomorphism of `k`-interface graphs. -/
def InterfaceIso.symm {k : ℕ} {V₁ V₂ : Type*} {𝔾₁ : InterfaceGraph k V₁}
    {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) : InterfaceIso 𝔾₂ 𝔾₁ where
  toEquiv := e.toEquiv.symm
  map_adj_iff {u v} := by
    simpa [Equiv.apply_symm_apply] using
      (e.map_adj_iff (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)).symm
  map_label u := by simpa [Equiv.apply_symm_apply] using (e.map_label (e.toEquiv.symm u)).symm
  mem_leftSet_iff u := by
    simpa [Equiv.apply_symm_apply] using (e.mem_leftSet_iff (e.toEquiv.symm u)).symm
  mem_rightSet_iff u := by
    simpa [Equiv.apply_symm_apply] using (e.mem_rightSet_iff (e.toEquiv.symm u)).symm

/-- Composition of two isomorphisms of `k`-interface graphs. -/
def InterfaceIso.trans {k : ℕ} {V₁ V₂ V₃ : Type*} {𝔾₁ : InterfaceGraph k V₁}
    {𝔾₂ : InterfaceGraph k V₂} {𝔾₃ : InterfaceGraph k V₃}
    (e₁₂ : InterfaceIso 𝔾₁ 𝔾₂) (e₂₃ : InterfaceIso 𝔾₂ 𝔾₃) : InterfaceIso 𝔾₁ 𝔾₃ where
  toEquiv := e₁₂.toEquiv.trans e₂₃.toEquiv; map_adj_iff := e₂₃.map_adj_iff.trans e₁₂.map_adj_iff
  map_label u := (e₂₃.map_label (e₁₂.toEquiv u)).trans (e₁₂.map_label u)
  mem_leftSet_iff u := (e₂₃.mem_leftSet_iff (e₁₂.toEquiv u)).trans (e₁₂.mem_leftSet_iff u)
  mem_rightSet_iff u := (e₂₃.mem_rightSet_iff (e₁₂.toEquiv u)).trans (e₁₂.mem_rightSet_iff u)

/-- Underlying graph isomorphism induced by an `InterfaceIso`. -/
def InterfaceIso.graphIso {k : ℕ} {V₁ V₂ : Type*} {𝔾₁ : InterfaceGraph k V₁}
    {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) : 𝔾₁.graph ≃g 𝔾₂.graph where
  toEquiv := e.toEquiv; map_rel_iff' := e.map_adj_iff

/-- Graph isomorphism induced on vertex-set complements `X₁ᶜ` and `X₂ᶜ` preserved by `e`. -/
def InterfaceIso.induceComplGraphIso {k : ℕ} {V₁ V₂ : Type*} {𝔾₁ : InterfaceGraph k V₁}
    {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) {X₁ : Set V₁} {X₂ : Set V₂}
    (hX : ∀ u : V₁, e.toEquiv u ∈ X₂ ↔ u ∈ X₁) :
    𝔾₁.graph.induce X₁ᶜ ≃g 𝔾₂.graph.induce X₂ᶜ := by
  refine e.graphIso.induce ⟨fun u hu ↦ mt (hX u).mp hu, e.toEquiv.injective.injOn, fun v hv ↦ ?_⟩
  refine ⟨e.toEquiv.symm v, fun hmem ↦ hv ?_, e.toEquiv.apply_symm_apply v⟩
  simpa [Equiv.apply_symm_apply] using (hX (e.toEquiv.symm v)).mpr hmem

private theorem isBasic_of_iso {k : ℕ} {V₁ V₂ : Type*} {𝔾₁ : InterfaceGraph k V₁}
    {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) (h : 𝔾₂.IsBasic) : 𝔾₁.IsBasic := by
  rw [InterfaceGraph.isBasic_iff, Set.eq_univ_iff_forall] at h ⊢
  exact fun u ↦ (h (e.toEquiv u)).imp (e.mem_leftSet_iff u).mp (e.mem_rightSet_iff u).mp

/-- Isomorphic `k`-interface graphs are simultaneously basic or non-basic. -/
theorem InterfaceIso.isBasic_iff {k : ℕ} {V₁ V₂ : Type*} {𝔾₁ : InterfaceGraph k V₁}
    {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) : 𝔾₁.IsBasic ↔ 𝔾₂.IsBasic :=
  ⟨isBasic_of_iso e.symm, isBasic_of_iso e⟩

/-! ### Ambient `k`-Interface Graphs, Compatibility, and Gluing -/

/-- An ambient `k`-interface graph in an ambient vertex type `U`, supported on `verts : Set U`.
Using a shared ambient type `U` allows vertex intersections, graph unions, and gluing `⊕` to be
expressed directly via set operations and `SimpleGraph` supremum without nested subtypes. -/
@[ext]
structure SubInterfaceGraph (k : ℕ) (U : Type*) where
  /-- The vertex set of the interface graph inside `U`. -/
  verts : Set U
  /-- The underlying graph on `U`, supported on `verts`. -/
  graph : SimpleGraph U
  /-- Every edge of `graph` has both endpoints in `verts`. -/
  adj_mem_verts : ∀ ⦃u v : U⦄, graph.Adj u v → u ∈ verts ∧ v ∈ verts
  /-- The interface vertex labeling on `verts`. -/
  label : verts → Fin k
  /-- The set of left interface vertices. -/
  leftSet : Set U
  /-- The set of right interface vertices. -/
  rightSet : Set U
  /-- Every left vertex belongs to `verts`. -/
  leftSet_subset : leftSet ⊆ verts
  /-- Every right vertex belongs to `verts`. -/
  rightSet_subset : rightSet ⊆ verts
  /-- Injectivity of `label` on `leftSet`. -/
  injOn_leftSet : ∀ ⦃u : U⦄ (hu : u ∈ leftSet) ⦃v : U⦄ (hv : v ∈ leftSet),
    label ⟨u, leftSet_subset hu⟩ = label ⟨v, leftSet_subset hv⟩ → u = v
  /-- Injectivity of `label` on `rightSet`. -/
  injOn_rightSet : ∀ ⦃u : U⦄ (hu : u ∈ rightSet) ⦃v : U⦄ (hv : v ∈ rightSet),
    label ⟨u, rightSet_subset hu⟩ = label ⟨v, rightSet_subset hv⟩ → u = v

/-- Equality criterion for `SubInterfaceGraph` avoiding heterogeneous equality on `label`. -/
theorem SubInterfaceGraph.ext_of_eq {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    (hverts : 𝔾₁.verts = 𝔾₂.verts) (hgraph : 𝔾₁.graph = 𝔾₂.graph)
    (hlabel : ∀ (u : U) (h₁ : u ∈ 𝔾₁.verts) (h₂ : u ∈ 𝔾₂.verts),
      𝔾₁.label ⟨u, h₁⟩ = 𝔾₂.label ⟨u, h₂⟩)
    (hleft : 𝔾₁.leftSet = 𝔾₂.leftSet) (hright : 𝔾₁.rightSet = 𝔾₂.rightSet) : 𝔾₁ = 𝔾₂ := by
  rcases 𝔾₁ with ⟨V₁, G₁, _, lbl₁, L₁, R₁, _, _, _, _⟩
  rcases 𝔾₂ with ⟨V₂, G₂, _, lbl₂, L₂, R₂, _, _, _, _⟩
  dsimp only at hverts hgraph hlabel hleft hright; subst hverts hgraph hleft hright
  congr; funext ⟨u, hu⟩; exact hlabel u hu hu

/-- View an ambient `SubInterfaceGraph k U` as a standalone `InterfaceGraph k 𝔾.verts`. -/
def SubInterfaceGraph.toInterfaceGraph {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : InterfaceGraph k 𝔾.verts where
  graph := 𝔾.graph.induce 𝔾.verts; label := 𝔾.label
  leftSet := {x : 𝔾.verts | (x : U) ∈ 𝔾.leftSet}; rightSet := {x : 𝔾.verts | (x : U) ∈ 𝔾.rightSet}
  injOn_leftSet _ hx _ hy h := Subtype.ext (𝔾.injOn_leftSet hx hy h)
  injOn_rightSet _ hx _ hy h := Subtype.ext (𝔾.injOn_rightSet hx hy h)

@[simp, grind =] theorem SubInterfaceGraph.toInterfaceGraph_graph {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : 𝔾.toInterfaceGraph.graph = 𝔾.graph.induce 𝔾.verts := by
  rw [toInterfaceGraph]
@[simp, grind =] theorem SubInterfaceGraph.toInterfaceGraph_label {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) (x : 𝔾.verts) : 𝔾.toInterfaceGraph.label x = 𝔾.label x := by
  rw [toInterfaceGraph]
@[simp, grind =] theorem SubInterfaceGraph.mem_toInterfaceGraph_leftSet {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) (x : 𝔾.verts) :
    x ∈ 𝔾.toInterfaceGraph.leftSet ↔ (x : U) ∈ 𝔾.leftSet := by rw [toInterfaceGraph]; rfl
@[simp, grind =] theorem SubInterfaceGraph.mem_toInterfaceGraph_rightSet {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) (x : 𝔾.verts) :
    x ∈ 𝔾.toInterfaceGraph.rightSet ↔ (x : U) ∈ 𝔾.rightSet := by rw [toInterfaceGraph]; rfl

/-- Embed a standalone `InterfaceGraph k V` as an ambient `SubInterfaceGraph k V` with
`verts = Set.univ`. -/
def InterfaceGraph.toSubInterfaceGraph {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : SubInterfaceGraph k V where
  verts := Set.univ; graph := 𝔾.graph; adj_mem_verts _ _ _ := ⟨trivial, trivial⟩
  label x := 𝔾.label x.1; leftSet := 𝔾.leftSet; rightSet := 𝔾.rightSet
  leftSet_subset := Set.subset_univ _; rightSet_subset := Set.subset_univ _
  injOn_leftSet _ hu _ hv h := 𝔾.injOn_leftSet hu hv h
  injOn_rightSet _ hu _ hv h := 𝔾.injOn_rightSet hu hv h

@[simp, grind =] theorem InterfaceGraph.toSubInterfaceGraph_verts {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : 𝔾.toSubInterfaceGraph.verts = Set.univ := by
  rw [toSubInterfaceGraph]
@[simp, grind =] theorem InterfaceGraph.toSubInterfaceGraph_graph {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : 𝔾.toSubInterfaceGraph.graph = 𝔾.graph := by
  rw [toSubInterfaceGraph]
@[simp, grind =] theorem InterfaceGraph.toSubInterfaceGraph_leftSet {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : 𝔾.toSubInterfaceGraph.leftSet = 𝔾.leftSet := by
  rw [toSubInterfaceGraph]
@[simp, grind =] theorem InterfaceGraph.toSubInterfaceGraph_rightSet {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : 𝔾.toSubInterfaceGraph.rightSet = 𝔾.rightSet := by
  rw [toSubInterfaceGraph]
@[simp, grind =] theorem InterfaceGraph.toSubInterfaceGraph_label {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) (x : 𝔾.toSubInterfaceGraph.verts) :
    𝔾.toSubInterfaceGraph.label x = 𝔾.label x.1 := by dsimp only [toSubInterfaceGraph]

/-- Canonical `InterfaceIso` between `𝔾.toSubInterfaceGraph.toInterfaceGraph` and `𝔾`. -/
def InterfaceGraph.toSubInterfaceGraphIso {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : InterfaceIso 𝔾.toSubInterfaceGraph.toInterfaceGraph 𝔾 where
  toEquiv := ⟨Subtype.val, fun v ↦ ⟨v, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  map_adj_iff := by simp
  map_label _ := by simp
  mem_leftSet_iff _ := by simp
  mem_rightSet_iff _ := by simp

/-- Image of a subset `S : Set U` under the vertex labeling of an ambient `k`-interface graph. -/
def SubInterfaceGraph.labelImage {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) (S : Set U) : Set (Fin k) :=
  {α | ∃ (u : U) (_ : u ∈ S) (hv : u ∈ 𝔾.verts), 𝔾.label ⟨u, hv⟩ = α}

theorem SubInterfaceGraph.labelImage_def {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) (S : Set U) :
    𝔾.labelImage S = {α | ∃ (u : U) (_ : u ∈ S) (hv : u ∈ 𝔾.verts), 𝔾.label ⟨u, hv⟩ = α} := by
  rw [labelImage]
@[simp, grind =] theorem SubInterfaceGraph.mem_labelImage_iff {k : ℕ} {U : Type*}
    {𝔾 : SubInterfaceGraph k U} {S : Set U} {α : Fin k} :
    α ∈ 𝔾.labelImage S ↔ ∃ (u : U) (_ : u ∈ S) (hv : u ∈ 𝔾.verts), 𝔾.label ⟨u, hv⟩ = α := by
  rw [labelImage]; rfl

/-- Two ambient `k`-interface graphs `𝔾₁` and `𝔾₂` are compatible if, setting
`J = φ₁(R₁) ∩ φ₂(L₂)`, we have `V(G₁) ∩ V(G₂) = φ₁⁻¹(J) ∩ R₁ = φ₂⁻¹(J) ∩ L₂` and `φ₁`, `φ₂`
coincide on `V(G₁) ∩ V(G₂)`. -/
def AreCompatible {k : ℕ} {U : Type*} (𝔾₁ 𝔾₂ : SubInterfaceGraph k U) : Prop :=
  let J := 𝔾₁.labelImage 𝔾₁.rightSet ∩ 𝔾₂.labelImage 𝔾₂.leftSet
  𝔾₁.verts ∩ 𝔾₂.verts = {u ∈ 𝔾₁.rightSet | ∃ hu : u ∈ 𝔾₁.verts, 𝔾₁.label ⟨u, hu⟩ ∈ J} ∧
    𝔾₁.verts ∩ 𝔾₂.verts = {u ∈ 𝔾₂.leftSet | ∃ hu : u ∈ 𝔾₂.verts, 𝔾₂.label ⟨u, hu⟩ ∈ J} ∧
    ∀ (u : U) (h₁ : u ∈ 𝔾₁.verts) (h₂ : u ∈ 𝔾₂.verts), 𝔾₁.label ⟨u, h₁⟩ = 𝔾₂.label ⟨u, h₂⟩

theorem areCompatible_def {k : ℕ} {U : Type*} (𝔾₁ 𝔾₂ : SubInterfaceGraph k U) :
    AreCompatible 𝔾₁ 𝔾₂ =
      (let J := 𝔾₁.labelImage 𝔾₁.rightSet ∩ 𝔾₂.labelImage 𝔾₂.leftSet
       𝔾₁.verts ∩ 𝔾₂.verts = {u ∈ 𝔾₁.rightSet | ∃ hu : u ∈ 𝔾₁.verts, 𝔾₁.label ⟨u, hu⟩ ∈ J} ∧
         𝔾₁.verts ∩ 𝔾₂.verts = {u ∈ 𝔾₂.leftSet | ∃ hu : u ∈ 𝔾₂.verts, 𝔾₂.label ⟨u, hu⟩ ∈ J} ∧
         ∀ (u : U) (h₁ : u ∈ 𝔾₁.verts) (h₂ : u ∈ 𝔾₂.verts),
           𝔾₁.label ⟨u, h₁⟩ = 𝔾₂.label ⟨u, h₂⟩) := by rw [AreCompatible]

@[simp, grind =] theorem areCompatible_iff {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} :
    AreCompatible 𝔾₁ 𝔾₂ ↔
      let J := 𝔾₁.labelImage 𝔾₁.rightSet ∩ 𝔾₂.labelImage 𝔾₂.leftSet
      𝔾₁.verts ∩ 𝔾₂.verts = {u ∈ 𝔾₁.rightSet | ∃ hu : u ∈ 𝔾₁.verts, 𝔾₁.label ⟨u, hu⟩ ∈ J} ∧
        𝔾₁.verts ∩ 𝔾₂.verts = {u ∈ 𝔾₂.leftSet | ∃ hu : u ∈ 𝔾₂.verts, 𝔾₂.label ⟨u, hu⟩ ∈ J} ∧
        ∀ (u : U) (h₁ : u ∈ 𝔾₁.verts) (h₂ : u ∈ 𝔾₂.verts),
          𝔾₁.label ⟨u, h₁⟩ = 𝔾₂.label ⟨u, h₂⟩ := by rw [AreCompatible]

/-- For compatible `k`-interface graphs `𝔾₁` and `𝔾₂`, their common vertices are precisely
`𝔾₁.rightSet ∩ 𝔾₂.leftSet`. -/
theorem AreCompatible.verts_inter_eq_right_inter_left {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    𝔾₁.verts ∩ 𝔾₂.verts = 𝔾₁.rightSet ∩ 𝔾₂.leftSet := by
  obtain ⟨h₁, h₂, _⟩ := areCompatible_iff.mp h
  ext u; exact ⟨fun hu ↦ ⟨(h₁ ▸ hu).1, (h₂ ▸ hu).1⟩,
    fun ⟨huR, huL⟩ ↦ ⟨𝔾₁.rightSet_subset huR, 𝔾₂.leftSet_subset huL⟩⟩

/-- In a compatible pair `(𝔾₁, 𝔾₂)`, if `u ∈ 𝔾₁.rightSet` and `v ∈ 𝔾₂.leftSet` share the same
label, then `u = v`. -/
theorem AreCompatible.eq_of_label_eq {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    (h : AreCompatible 𝔾₁ 𝔾₂) {u v : U} (hu : u ∈ 𝔾₁.rightSet) (hv : v ∈ 𝔾₂.leftSet)
    (hlbl : 𝔾₁.label ⟨u, 𝔾₁.rightSet_subset hu⟩ = 𝔾₂.label ⟨v, 𝔾₂.leftSet_subset hv⟩) :
    u = v := by
  obtain ⟨h₁, h₂, hcoin⟩ := areCompatible_iff.mp h
  have hu_inter : u ∈ 𝔾₁.verts ∩ 𝔾₂.verts := h₁ ▸ ⟨hu, 𝔾₁.rightSet_subset hu,
    SubInterfaceGraph.mem_labelImage_iff.mpr ⟨u, hu, 𝔾₁.rightSet_subset hu, rfl⟩,
    SubInterfaceGraph.mem_labelImage_iff.mpr ⟨v, hv, 𝔾₂.leftSet_subset hv, hlbl.symm⟩⟩
  have huL : u ∈ 𝔾₂.leftSet := (h₂ ▸ hu_inter).1
  exact 𝔾₂.injOn_leftSet huL hv ((hcoin u (𝔾₁.rightSet_subset hu) (𝔾₂.leftSet_subset huL)).symm ▸
    hlbl)

private noncomputable def glueLabelAux {k : ℕ} {U : Type*} (𝔾₁ 𝔾₂ : SubInterfaceGraph k U)
    (x : (𝔾₁.verts ∪ 𝔾₂.verts : Set U)) : Fin k := by
  classical
  exact if hx : (x : U) ∈ 𝔾₁.verts then 𝔾₁.label ⟨x.1, hx⟩
    else 𝔾₂.label ⟨x.1, x.2.resolve_left hx⟩

private theorem glueLabelAux_left {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    {u : U} (hu : u ∈ 𝔾₁.verts) (hu' : u ∈ 𝔾₁.verts ∪ 𝔾₂.verts) :
    glueLabelAux 𝔾₁ 𝔾₂ ⟨u, hu'⟩ = 𝔾₁.label ⟨u, hu⟩ := by
  classical
  simp only [glueLabelAux, hu, ↓reduceDIte]

private theorem glueLabelAux_right {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    (h : AreCompatible 𝔾₁ 𝔾₂) {u : U} (hu : u ∈ 𝔾₂.verts) (hu' : u ∈ 𝔾₁.verts ∪ 𝔾₂.verts) :
    glueLabelAux 𝔾₁ 𝔾₂ ⟨u, hu'⟩ = 𝔾₂.label ⟨u, hu⟩ := by
  classical
  simp only [glueLabelAux]; split_ifs with h₁
  · exact (areCompatible_iff.mp h).2.2 u h₁ hu
  · rfl

/-- Gluing `𝔾₁ ⊕ 𝔾₂` of two compatible ambient `k`-interface graphs `𝔾₁` and `𝔾₂`. -/
noncomputable def SubInterfaceGraph.glue {k : ℕ} {U : Type*}
    (𝔾₁ 𝔾₂ : SubInterfaceGraph k U) (h : AreCompatible 𝔾₁ 𝔾₂) : SubInterfaceGraph k U where
  verts := 𝔾₁.verts ∪ 𝔾₂.verts; graph := 𝔾₁.graph ⊔ 𝔾₂.graph
  adj_mem_verts _ _ hadj := by
    rw [SimpleGraph.sup_adj] at hadj; rcases hadj with h₁ | h₂
    · exact ⟨Or.inl (𝔾₁.adj_mem_verts h₁).1, Or.inl (𝔾₁.adj_mem_verts h₁).2⟩
    · exact ⟨Or.inr (𝔾₂.adj_mem_verts h₂).1, Or.inr (𝔾₂.adj_mem_verts h₂).2⟩
  label := glueLabelAux 𝔾₁ 𝔾₂; leftSet := 𝔾₁.leftSet; rightSet := 𝔾₂.rightSet
  leftSet_subset := 𝔾₁.leftSet_subset.trans Set.subset_union_left
  rightSet_subset := 𝔾₂.rightSet_subset.trans Set.subset_union_right
  injOn_leftSet _ hu _ hv hlbl := by
    rw [glueLabelAux_left (𝔾₁.leftSet_subset hu),
        glueLabelAux_left (𝔾₁.leftSet_subset hv)] at hlbl
    exact 𝔾₁.injOn_leftSet hu hv hlbl
  injOn_rightSet _ hu _ hv hlbl := by
    rw [glueLabelAux_right h (𝔾₂.rightSet_subset hu),
        glueLabelAux_right h (𝔾₂.rightSet_subset hv)] at hlbl
    exact 𝔾₂.injOn_rightSet hu hv hlbl

@[simp, grind =] theorem SubInterfaceGraph.glue_verts {k : ℕ} {U : Type*}
    (𝔾₁ 𝔾₂ : SubInterfaceGraph k U) (h : AreCompatible 𝔾₁ 𝔾₂) :
    (𝔾₁.glue 𝔾₂ h).verts = 𝔾₁.verts ∪ 𝔾₂.verts := by rw [glue]
@[simp, grind =] theorem SubInterfaceGraph.glue_graph {k : ℕ} {U : Type*}
    (𝔾₁ 𝔾₂ : SubInterfaceGraph k U) (h : AreCompatible 𝔾₁ 𝔾₂) :
    (𝔾₁.glue 𝔾₂ h).graph = 𝔾₁.graph ⊔ 𝔾₂.graph := by rw [glue]
@[simp, grind =] theorem SubInterfaceGraph.glue_leftSet {k : ℕ} {U : Type*}
    (𝔾₁ 𝔾₂ : SubInterfaceGraph k U) (h : AreCompatible 𝔾₁ 𝔾₂) :
    (𝔾₁.glue 𝔾₂ h).leftSet = 𝔾₁.leftSet := by rw [glue]
@[simp, grind =] theorem SubInterfaceGraph.glue_rightSet {k : ℕ} {U : Type*}
    (𝔾₁ 𝔾₂ : SubInterfaceGraph k U) (h : AreCompatible 𝔾₁ 𝔾₂) :
    (𝔾₁.glue 𝔾₂ h).rightSet = 𝔾₂.rightSet := by rw [glue]
@[simp, grind =] theorem SubInterfaceGraph.glue_label_left {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂)
    {u : U} (hu : u ∈ 𝔾₁.verts) (hu' : u ∈ (𝔾₁.glue 𝔾₂ h).verts) :
    (𝔾₁.glue 𝔾₂ h).label ⟨u, hu'⟩ = 𝔾₁.label ⟨u, hu⟩ := glueLabelAux_left hu _
@[simp, grind =] theorem SubInterfaceGraph.glue_label_right {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂)
    {u : U} (hu : u ∈ 𝔾₂.verts) (hu' : u ∈ (𝔾₁.glue 𝔾₂ h).verts) :
    (𝔾₁.glue 𝔾₂ h).label ⟨u, hu'⟩ = 𝔾₂.label ⟨u, hu⟩ := glueLabelAux_right h hu _

private theorem areCompatible_of_boundary_eq {k : ℕ} {U : Type*}
    {H₁ H₂ G₁ G₂ : SubInterfaceGraph k U} (hadj : AreCompatible G₁ G₂)
    (hinter : H₁.verts ∩ H₂.verts = G₁.verts ∩ G₂.verts)
    (hR : H₁.rightSet = G₁.rightSet) (hL : H₂.leftSet = G₂.leftSet)
    (hlbl₁ : ∀ {u : U} (hG : u ∈ G₁.verts) (hH : u ∈ H₁.verts),
      H₁.label ⟨u, hH⟩ = G₁.label ⟨u, hG⟩)
    (hlbl₂ : ∀ {u : U} (hG : u ∈ G₂.verts) (hH : u ∈ H₂.verts),
      H₂.label ⟨u, hH⟩ = G₂.label ⟨u, hG⟩) : AreCompatible H₁ H₂ := by
  have himg₁ : H₁.labelImage H₁.rightSet = G₁.labelImage G₁.rightSet := by
    ext α; simp only [SubInterfaceGraph.mem_labelImage_iff, hR]
    exact ⟨fun ⟨u, huR, huH, h⟩ ↦ ⟨u, huR, G₁.rightSet_subset huR,
        (hlbl₁ (G₁.rightSet_subset huR) huH).symm.trans h⟩,
      fun ⟨u, huR, huG, h⟩ ↦ ⟨u, huR, H₁.rightSet_subset (hR.symm ▸ huR), (hlbl₁ huG _).trans h⟩⟩
  have himg₂ : H₂.labelImage H₂.leftSet = G₂.labelImage G₂.leftSet := by
    ext α; simp only [SubInterfaceGraph.mem_labelImage_iff, hL]
    exact ⟨fun ⟨u, huL, huH, h⟩ ↦ ⟨u, huL, G₂.leftSet_subset huL,
        (hlbl₂ (G₂.leftSet_subset huL) huH).symm.trans h⟩,
      fun ⟨u, huL, huG, h⟩ ↦ ⟨u, huL, H₂.leftSet_subset (hL.symm ▸ huL), (hlbl₂ huG _).trans h⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := areCompatible_iff.mp hadj
  rw [areCompatible_iff]; dsimp only; rw [himg₁, himg₂, hinter]
  refine ⟨?_, ?_, fun u hu₁ hu₂ ↦ ?_⟩
  · rw [h₁, hR]; ext u; simp only [Set.mem_sep_iff]
    exact and_congr_right fun huR ↦
      ⟨fun ⟨huG, hJ⟩ ↦ ⟨H₁.rightSet_subset (hR.symm ▸ huR), by rwa [hlbl₁ huG]⟩, fun ⟨huH, hJ⟩ ↦
        ⟨G₁.rightSet_subset huR, by rwa [hlbl₁ (G₁.rightSet_subset huR) huH] at hJ⟩⟩
  · rw [h₂, hL]; ext u; simp only [Set.mem_sep_iff]
    exact and_congr_right fun huL ↦
      ⟨fun ⟨huG, hJ⟩ ↦ ⟨H₂.leftSet_subset (hL.symm ▸ huL), by rwa [hlbl₂ huG]⟩, fun ⟨huH, hJ⟩ ↦
        ⟨G₂.leftSet_subset huL, by rwa [hlbl₂ (G₂.leftSet_subset huL) huH] at hJ⟩⟩
  · have hm : u ∈ G₁.verts ∩ G₂.verts := hinter ▸ ⟨hu₁, hu₂⟩
    rw [hlbl₁ hm.1 hu₁, hlbl₂ hm.2 hu₂]; exact h₃ u hm.1 hm.2

/-- If `(𝔾₁, 𝔾₂)` and `(𝔾₂, 𝔾₃)` are compatible and `V(G₁) ∩ V(G₃) ⊆ V(G₂)`, then `𝔾₁ ⊕ 𝔾₂` and
`𝔾₃` are compatible. -/
theorem AreCompatible.glue_left {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ 𝔾₃ : SubInterfaceGraph k U}
    (h₁₂ : AreCompatible 𝔾₁ 𝔾₂) (h₂₃ : AreCompatible 𝔾₂ 𝔾₃)
    (h₁₃ : 𝔾₁.verts ∩ 𝔾₃.verts ⊆ 𝔾₂.verts) : AreCompatible (𝔾₁.glue 𝔾₂ h₁₂) 𝔾₃ := by
  refine areCompatible_of_boundary_eq h₂₃ ?_ (SubInterfaceGraph.glue_rightSet _ _ _) rfl
    (fun hG hH ↦ SubInterfaceGraph.glue_label_right h₁₂ hG hH) (fun _ _ ↦ rfl)
  rw [SubInterfaceGraph.glue_verts, Set.union_inter_distrib_right, Set.union_eq_right]
  exact fun u hu ↦ ⟨h₁₃ hu, hu.2⟩

/-- If `(𝔾₁, 𝔾₂)` and `(𝔾₂, 𝔾₃)` are compatible and `V(G₁) ∩ V(G₃) ⊆ V(G₂)`, then `𝔾₁` and
`𝔾₂ ⊕ 𝔾₃` are compatible. -/
theorem AreCompatible.glue_right {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ 𝔾₃ : SubInterfaceGraph k U}
    (h₁₂ : AreCompatible 𝔾₁ 𝔾₂) (h₂₃ : AreCompatible 𝔾₂ 𝔾₃)
    (h₁₃ : 𝔾₁.verts ∩ 𝔾₃.verts ⊆ 𝔾₂.verts) : AreCompatible 𝔾₁ (𝔾₂.glue 𝔾₃ h₂₃) := by
  refine areCompatible_of_boundary_eq h₁₂ ?_ rfl (SubInterfaceGraph.glue_leftSet _ _ _)
    (fun _ _ ↦ rfl) (fun hG hH ↦ SubInterfaceGraph.glue_label_left h₂₃ hG hH)
  rw [SubInterfaceGraph.glue_verts, Set.inter_union_distrib_left, Set.union_eq_left]
  exact fun u hu ↦ ⟨hu.1, h₁₃ hu⟩

/-- Associativity of gluing `(𝔾₁ ⊕ 𝔾₂) ⊕ 𝔾₃ = 𝔾₁ ⊕ (𝔾₂ ⊕ 𝔾₃)` on a compatible triple. -/
theorem SubInterfaceGraph.glue_assoc {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ 𝔾₃ : SubInterfaceGraph k U}
    (h₁₂ : AreCompatible 𝔾₁ 𝔾₂) (h₂₃ : AreCompatible 𝔾₂ 𝔾₃)
    (h₁₃ : 𝔾₁.verts ∩ 𝔾₃.verts ⊆ 𝔾₂.verts) :
    (𝔾₁.glue 𝔾₂ h₁₂).glue 𝔾₃ (AreCompatible.glue_left h₁₂ h₂₃ h₁₃) =
      𝔾₁.glue (𝔾₂.glue 𝔾₃ h₂₃) (AreCompatible.glue_right h₁₂ h₂₃ h₁₃) := by
  refine ext_of_eq (by simp [Set.union_assoc]) (by simp [sup_assoc]) ?_ (by simp) (by simp)
  intro x hxL hxR
  rcases (by simpa [glue_verts] using hxR : x ∈ 𝔾₁.verts ∪ (𝔾₂.verts ∪ 𝔾₃.verts)) with
    hx₁ | hx₂ | hx₃
  · have hx₁₂ : x ∈ (𝔾₁.glue 𝔾₂ h₁₂).verts := (glue_verts _ _ _).symm ▸ Or.inl hx₁
    rw [glue_label_left _ hx₁₂ hxL, glue_label_left h₁₂ hx₁ hx₁₂, glue_label_left _ hx₁ hxR]
  · have hx₁₂ : x ∈ (𝔾₁.glue 𝔾₂ h₁₂).verts := (glue_verts _ _ _).symm ▸ Or.inr hx₂
    have hx₂₃ : x ∈ (𝔾₂.glue 𝔾₃ h₂₃).verts := (glue_verts _ _ _).symm ▸ Or.inl hx₂
    rw [glue_label_left _ hx₁₂ hxL, glue_label_right h₁₂ hx₂ hx₁₂,
        glue_label_right _ hx₂₃ hxR, glue_label_left h₂₃ hx₂ hx₂₃]
  · have hx₂₃ : x ∈ (𝔾₂.glue 𝔾₃ h₂₃).verts := (glue_verts _ _ _).symm ▸ Or.inr hx₃
    rw [glue_label_right _ hx₃ hxL, glue_label_right _ hx₂₃ hxR, glue_label_right h₂₃ hx₃ hx₂₃]

/-! ### Compatible Sequences, Iterated Gluing, and Basic Properties -/

/-- Compatibility of a finite sequence `𝔾 : Fin n → SubInterfaceGraph k U`: adjacent pairs are
compatible, and vertex sets satisfy `V(G_i) ∩ V(G_l) ⊆ V(G_j)` whenever `i < j < l`. -/
def IsCompatibleSeq {k : ℕ} {U : Type*} {n : ℕ} (𝔾 : Fin n → SubInterfaceGraph k U) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < n), AreCompatible (𝔾 ⟨i, Nat.lt_of_succ_lt hi⟩) (𝔾 ⟨i + 1, hi⟩)) ∧
    (∀ ⦃i j l : Fin n⦄, i < j → j < l → (𝔾 i).verts ∩ (𝔾 l).verts ⊆ (𝔾 j).verts)

theorem isCompatibleSeq_def {k : ℕ} {U : Type*} {n : ℕ} (𝔾 : Fin n → SubInterfaceGraph k U) :
    IsCompatibleSeq 𝔾 =
      ((∀ (i : ℕ) (hi : i + 1 < n),
          AreCompatible (𝔾 ⟨i, Nat.lt_of_succ_lt hi⟩) (𝔾 ⟨i + 1, hi⟩)) ∧
        (∀ ⦃i j l : Fin n⦄, i < j → j < l → (𝔾 i).verts ∩ (𝔾 l).verts ⊆ (𝔾 j).verts)) := by
  rw [IsCompatibleSeq]
@[simp, grind =] theorem isCompatibleSeq_iff {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} :
    IsCompatibleSeq 𝔾 ↔
      (∀ (i : ℕ) (hi : i + 1 < n),
          AreCompatible (𝔾 ⟨i, Nat.lt_of_succ_lt hi⟩) (𝔾 ⟨i + 1, hi⟩)) ∧
        (∀ ⦃i j l : Fin n⦄, i < j → j < l → (𝔾 i).verts ∩ (𝔾 l).verts ⊆ (𝔾 j).verts) := by
  rw [IsCompatibleSeq]

/-- Any sequence of length at most `1` is vacuously compatible. -/
theorem isCompatibleSeq_of_le_one {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : n ≤ 1) : IsCompatibleSeq 𝔾 :=
  isCompatibleSeq_iff.mpr ⟨fun _ hi ↦ absurd hi (by omega), fun _ _ _ hij hjl ↦ by omega⟩

/-- Two-element sequence compatibility reduces to binary `AreCompatible`. -/
theorem isCompatibleSeq_two_iff {k : ℕ} {U : Type*} {𝔾 : Fin 2 → SubInterfaceGraph k U} :
    IsCompatibleSeq 𝔾 ↔ AreCompatible (𝔾 0) (𝔾 1) := by
  rw [isCompatibleSeq_iff]
  refine ⟨fun h ↦ h.1 0 (by omega), fun h ↦ ⟨fun i hi ↦ ?_, fun _ _ _ hij hjl ↦ by omega⟩⟩
  obtain rfl : i = 0 := by omega
  exact h

/-- Non-strict interval convexity `V(G_i) ∩ V(G_l) ⊆ V(G_j)` for `i ≤ j ≤ l`. -/
theorem IsCompatibleSeq.verts_inter_subset {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    {i j l : Fin n} (hij : i ≤ j) (hjl : j ≤ l) :
    (𝔾 i).verts ∩ (𝔾 l).verts ⊆ (𝔾 j).verts := by
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact Set.inter_subset_left
  · rcases eq_or_lt_of_le hjl with rfl | hjl'
    · exact Set.inter_subset_right
    · exact (isCompatibleSeq_iff.mp hcomp).2 hij' hjl'

/-- In a compatible sequence, all terms assign the same label to any shared vertex. -/
theorem IsCompatibleSeq.label_eq {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    {i j : Fin n} {u : U} (hi : u ∈ (𝔾 i).verts) (hj : u ∈ (𝔾 j).verts) :
    (𝔾 i).label ⟨u, hi⟩ = (𝔾 j).label ⟨u, hj⟩ := by
  suffices ∀ (d : ℕ) (a b : Fin n), a.1 + d = b.1 → ∀ (ha : u ∈ (𝔾 a).verts)
      (hb : u ∈ (𝔾 b).verts), (𝔾 a).label ⟨u, ha⟩ = (𝔾 b).label ⟨u, hb⟩ by
    rcases le_total i j with hij | hji
    · exact this (j.1 - i.1) i j (by omega) hi hj
    · exact (this (i.1 - j.1) j i (by omega) hj hi).symm
  intro d; induction d with
  | zero => intro a b hab _ _; obtain rfl : a = b := Fin.ext (by omega); rfl
  | succ d ih =>
    intro a b hab ha hb
    have ha1 : a.1 + 1 < n := by omega
    let a' : Fin n := ⟨a.1 + 1, ha1⟩
    have hua' : u ∈ (𝔾 a').verts := hcomp.verts_inter_subset
      (Fin.le_def.mpr (by dsimp [a']; omega)) (Fin.le_def.mpr (by dsimp [a']; omega)) ⟨ha, hb⟩
    exact ((areCompatible_iff.mp ((isCompatibleSeq_iff.mp hcomp).1 a.1 ha1)).2.2 u ha hua').trans
      (ih a' b (by dsimp [a']; omega) hua' hb)

/-- Contiguous slice `i ↦ 𝔾 (a + i)` of a sequence `𝔾 : Fin n → SubInterfaceGraph k U`. -/
def SubInterfaceGraph.slice {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (a len : ℕ) (h : a + len ≤ n) :
    Fin len → SubInterfaceGraph k U := fun i ↦ 𝔾 ⟨a + i.1, by omega⟩

@[simp, grind =] theorem SubInterfaceGraph.slice_apply {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (a len : ℕ) (h : a + len ≤ n) (i : Fin len) :
    SubInterfaceGraph.slice 𝔾 a len h i = 𝔾 ⟨a + i.1, by omega⟩ := by rw [slice]

/-- Any contiguous slice of a compatible sequence is compatible. -/
theorem IsCompatibleSeq.slice {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    (a len : ℕ) (h : a + len ≤ n) :
    IsCompatibleSeq (SubInterfaceGraph.slice 𝔾 a len h) := by
  obtain ⟨hadj, hconv⟩ := isCompatibleSeq_iff.mp hcomp
  rw [isCompatibleSeq_iff]; refine ⟨fun i hi ↦ ?_, fun i j l hij hjl ↦ ?_⟩
  · simp only [SubInterfaceGraph.slice_apply]
    have hlt : (a + i) + 1 < n := by omega
    have h1 : (⟨a + i, by omega⟩ : Fin n) = ⟨a + i, Nat.lt_of_succ_lt hlt⟩ := rfl
    have h2 : (⟨a + (i + 1), by omega⟩ : Fin n) = ⟨(a + i) + 1, hlt⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact hadj (a + i) hlt
  · simp only [SubInterfaceGraph.slice_apply]
    exact hconv (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))

/-- Prefix `take` of length `m ≤ n` of a compatible sequence is compatible. -/
theorem IsCompatibleSeq.take {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾) (m : ℕ) (hm : m ≤ n) :
    IsCompatibleSeq (fun i : Fin m ↦ 𝔾 ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) := by
  simpa [SubInterfaceGraph.slice] using hcomp.slice 0 m (by omega)

/-- Suffix `drop` starting at `d ≤ n` of a compatible sequence is compatible. -/
theorem IsCompatibleSeq.drop {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾) (d : ℕ) (hd : d ≤ n) :
    IsCompatibleSeq (fun i : Fin (n - d) ↦ 𝔾 ⟨d + i.1, by omega⟩) :=
  hcomp.slice d (n - d) (by omega)

private noncomputable def foldGlueLabelAux {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (x : (⋃ i : Fin n, (𝔾 i).verts : Set U)) : Fin k :=
  let hex := Set.mem_iUnion.mp x.2; (𝔾 hex.choose).label ⟨x.1, hex.choose_spec⟩

private theorem foldGlueLabelAux_eq {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    (i : Fin n) {u : U} (hu : u ∈ (𝔾 i).verts) (huH : u ∈ ⋃ j : Fin n, (𝔾 j).verts) :
    foldGlueLabelAux 𝔾 ⟨u, huH⟩ = (𝔾 i).label ⟨u, hu⟩ :=
  hcomp.label_eq (Set.mem_iUnion.mp huH).choose_spec hu

/-- Iterated gluing `𝔾_1 ⊕ 𝔾_2 ⊕ ⋯ ⊕ 𝔾_n` of a nonempty compatible sequence of ambient
`k`-interface graphs. -/
noncomputable def foldGlue {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) :
    SubInterfaceGraph k U where
  verts := ⋃ i : Fin n, (𝔾 i).verts; graph := ⨆ i : Fin n, (𝔾 i).graph
  adj_mem_verts _ _ hadj := by
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hadj; obtain ⟨hu, hv⟩ := (𝔾 i).adj_mem_verts hi
    exact ⟨Set.mem_iUnion.mpr ⟨i, hu⟩, Set.mem_iUnion.mpr ⟨i, hv⟩⟩
  label := foldGlueLabelAux 𝔾; leftSet := (𝔾 ⟨0, hn⟩).leftSet
  rightSet := (𝔾 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).rightSet
  leftSet_subset _ hu := Set.mem_iUnion.mpr ⟨⟨0, hn⟩, (𝔾 ⟨0, hn⟩).leftSet_subset hu⟩
  rightSet_subset _ hu :=
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    Set.mem_iUnion.mpr ⟨last, (𝔾 last).rightSet_subset hu⟩
  injOn_leftSet _ hu _ hv hlbl := by
    rw [foldGlueLabelAux_eq hcomp ⟨0, hn⟩ ((𝔾 ⟨0, hn⟩).leftSet_subset hu),
        foldGlueLabelAux_eq hcomp ⟨0, hn⟩ ((𝔾 ⟨0, hn⟩).leftSet_subset hv)] at hlbl
    exact (𝔾 ⟨0, hn⟩).injOn_leftSet hu hv hlbl
  injOn_rightSet _ hu _ hv hlbl := by
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [foldGlueLabelAux_eq hcomp last ((𝔾 last).rightSet_subset hu),
        foldGlueLabelAux_eq hcomp last ((𝔾 last).rightSet_subset hv)] at hlbl
    exact (𝔾 last).injOn_rightSet hu hv hlbl

/-- Vertex set of `𝔾_1 ⊕ ⋯ ⊕ 𝔾_n` is `⋃ i, V(G_i)`. -/
@[simp, grind =] theorem foldGlue_verts {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) :
    (foldGlue 𝔾 hn hcomp).verts = ⋃ i : Fin n, (𝔾 i).verts := by rw [foldGlue]

/-- Underlying graph of `𝔾_1 ⊕ ⋯ ⊕ 𝔾_n` is `⨆ i, G_i`. -/
@[simp, grind =] theorem foldGlue_graph {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) :
    (foldGlue 𝔾 hn hcomp).graph = ⨆ i : Fin n, (𝔾 i).graph := by rw [foldGlue]

/-- Left boundary of `𝔾_1 ⊕ ⋯ ⊕ 𝔾_n` equals `L_1`. -/
@[simp, grind =] theorem foldGlue_leftSet {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) :
    (foldGlue 𝔾 hn hcomp).leftSet = (𝔾 ⟨0, hn⟩).leftSet := by rw [foldGlue]

/-- Right boundary of `𝔾_1 ⊕ ⋯ ⊕ 𝔾_n` equals `R_n`. -/
@[simp, grind =] theorem foldGlue_rightSet {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) :
    (foldGlue 𝔾 hn hcomp).rightSet = (𝔾 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).rightSet := by
  rw [foldGlue]

/-- Vertex labeling of `𝔾_1 ⊕ ⋯ ⊕ 𝔾_n` restricts to `φ_i` on each `V(G_i)`. -/
theorem foldGlue_label_eq {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    (i : Fin n) {u : U} (hu : u ∈ (𝔾 i).verts) (huH : u ∈ (foldGlue 𝔾 hn hcomp).verts) :
    (foldGlue 𝔾 hn hcomp).label ⟨u, huH⟩ = (𝔾 i).label ⟨u, hu⟩ :=
  foldGlueLabelAux_eq hcomp i hu _

/-- Adjacency in `𝔾_1 ⊕ ⋯ ⊕ 𝔾_n` holds if and only if it holds in `G_i` for some `i`. -/
theorem foldGlue_graph_adj {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) {u v : U} :
    (foldGlue 𝔾 hn hcomp).graph.Adj u v ↔ ∃ i : Fin n, (𝔾 i).graph.Adj u v := by
  rw [foldGlue_graph, SimpleGraph.iSup_adj]

@[simp, grind =] theorem foldGlue_one {k : ℕ} {U : Type*} (𝔾 : Fin 1 → SubInterfaceGraph k U)
    (hcomp : IsCompatibleSeq 𝔾) : foldGlue 𝔾 le_rfl hcomp = 𝔾 0 := by
  refine SubInterfaceGraph.ext_of_eq (by ext; simp [Fin.exists_fin_one])
    (by ext; rw [foldGlue_graph_adj, Fin.exists_fin_one]) ?_ rfl rfl
  exact fun u h₁ h₂ ↦ foldGlue_label_eq 𝔾 le_rfl hcomp 0 h₂ h₁

/-- Gluing a 2-element compatible sequence agrees with binary `SubInterfaceGraph.glue`. -/
theorem foldGlue_two {k : ℕ} {U : Type*} (𝔾 : Fin 2 → SubInterfaceGraph k U)
    (hcomp : IsCompatibleSeq 𝔾) :
    foldGlue 𝔾 (by omega) hcomp = (𝔾 0).glue (𝔾 1) (isCompatibleSeq_two_iff.mp hcomp) := by
  refine SubInterfaceGraph.ext_of_eq (by ext; simp [Fin.exists_fin_two])
    (by ext; rw [foldGlue_graph_adj, Fin.exists_fin_two, SubInterfaceGraph.glue_graph,
      SimpleGraph.sup_adj]) ?_ rfl rfl
  intro u h₁ h₂
  rcases (by simpa using h₂ : u ∈ (𝔾 0).verts ∪ (𝔾 1).verts) with hu0 | hu1
  · rw [foldGlue_label_eq 𝔾 _ hcomp 0 hu0 h₁, SubInterfaceGraph.glue_label_left _ hu0 h₂]
  · rw [foldGlue_label_eq 𝔾 _ hcomp 1 hu1 h₁, SubInterfaceGraph.glue_label_right _ hu1 h₂]

/-- In a compatible sequence `𝔾_1, …, 𝔾_n`, for every `i` with `i + 1 < n`, the intersection
`R_i ∩ L_{i+1}` separates `⋃_{j ≤ i} V(G_j)` and `⋃_{j ≥ i+1} V(G_j)` in the glued graph. -/
theorem foldGlue_separates {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    (i : ℕ) (hi : i + 1 < n) :
    Separates (foldGlue 𝔾 hn hcomp).graph (⋃ (j : Fin n) (_ : j.1 ≤ i), (𝔾 j).verts)
      (⋃ (j : Fin n) (_ : i + 1 ≤ j.1), (𝔾 j).verts)
      ((𝔾 ⟨i, Nat.lt_of_succ_lt hi⟩).rightSet ∩ (𝔾 ⟨i + 1, hi⟩).leftSet) := by
  have hAB : (⋃ (j : Fin n) (_ : j.1 ≤ i), (𝔾 j).verts) ∩
      (⋃ (j : Fin n) (_ : i + 1 ≤ j.1), (𝔾 j).verts) ⊆
      (𝔾 ⟨i, Nat.lt_of_succ_lt hi⟩).rightSet ∩ (𝔾 ⟨i + 1, hi⟩).leftSet := by
    rintro z ⟨hzA, hzB⟩; simp only [Set.mem_iUnion, exists_prop] at hzA hzB
    obtain ⟨j₁, hj₁, hzj₁⟩ := hzA; obtain ⟨j₂, hj₂, hzj₂⟩ := hzB
    rw [← ((isCompatibleSeq_iff.mp hcomp).1 i hi).verts_inter_eq_right_inter_left]
    exact ⟨hcomp.verts_inter_subset (Fin.le_def.mpr hj₁) (Fin.le_def.mpr (by dsimp; omega))
        ⟨hzj₁, hzj₂⟩,
      hcomp.verts_inter_subset (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr hj₂)
        ⟨hzj₁, hzj₂⟩⟩
  rw [separates_iff_forall_walk]; intro u hu v hv p
  induction p with
  | @nil x => exact ⟨x, List.mem_singleton.mpr rfl, hAB ⟨hu, hv⟩⟩
  | @cons x y w hadj q ih =>
    by_cases hxB : x ∈ ⋃ (j : Fin n) (_ : i + 1 ≤ j.1), (𝔾 j).verts
    · exact ⟨x, List.mem_cons_self, hAB ⟨hu, hxB⟩⟩
    · obtain ⟨t, ht⟩ := (foldGlue_graph_adj 𝔾 hn hcomp).mp hadj
      obtain ⟨hx, hy⟩ := (𝔾 t).adj_mem_verts ht
      have hti : t.1 ≤ i := by by_contra hgt; exact hxB (Set.mem_iUnion₂.mpr ⟨t, by omega, hx⟩)
      obtain ⟨z, hz, hzS⟩ := ih (Set.mem_iUnion₂.mpr ⟨t, hti, hy⟩) hv
      exact ⟨z, List.mem_cons_of_mem x hz, hzS⟩

/-- Two adjacent non-empty contiguous slices of a compatible sequence are compatible after gluing
each slice. -/
theorem IsCompatibleSeq.areCompatible_foldGlue_slices {k : ℕ} {U : Type*} {n : ℕ}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c ≤ n) :
    AreCompatible
      (foldGlue (SubInterfaceGraph.slice 𝔾 a (b - a) (by omega)) (by omega)
        (hcomp.slice a (b - a) (by omega)))
      (foldGlue (SubInterfaceGraph.slice 𝔾 b (c - b) (by omega)) (by omega)
        (hcomp.slice b (c - b) (by omega))) := by
  let ib : Fin n := ⟨b - 1, by omega⟩; let ic : Fin n := ⟨b, by omega⟩
  have hib_eq : (⟨a + (b - 1 - a), by omega⟩ : Fin n) = ib := Fin.ext (by dsimp [ib]; omega)
  have hadj : AreCompatible (𝔾 ib) (𝔾 ic) := by
    have hlt : (b - 1) + 1 < n := by omega
    have h_eq : ic = ⟨(b - 1) + 1, hlt⟩ := Fin.ext (by dsimp [ic]; omega)
    rw [h_eq]; exact (isCompatibleSeq_iff.mp hcomp).1 (b - 1) hlt
  refine areCompatible_of_boundary_eq hadj ?_ ?_ ?_ ?_ ?_
  · ext u
    simp only [foldGlue_verts, Set.mem_inter_iff, Set.mem_iUnion, SubInterfaceGraph.slice_apply]
    refine ⟨fun ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ ↦ ?_, fun ⟨hub, huc⟩ ↦
      ⟨⟨⟨b - 1 - a, by omega⟩, by rwa [hib_eq]⟩, ⟨⟨0, by omega⟩, huc⟩⟩⟩
    let t₁ : Fin n := ⟨a + i₁.1, by omega⟩; let t₂ : Fin n := ⟨b + i₂.1, by omega⟩
    exact ⟨hcomp.verts_inter_subset (i := t₁) (j := ib) (l := t₂)
        (Fin.le_def.mpr (by dsimp [t₁, ib]; omega))
        (Fin.le_def.mpr (by dsimp [ib, t₂]; omega)) ⟨hi₁, hi₂⟩,
      hcomp.verts_inter_subset (i := t₁) (j := ic) (l := t₂)
        (Fin.le_def.mpr (by dsimp [t₁, ic]; omega))
        (Fin.le_def.mpr (by dsimp [ic, t₂]; omega)) ⟨hi₁, hi₂⟩⟩
  · simp only [foldGlue_rightSet, SubInterfaceGraph.slice_apply]
    rw [show (⟨a + (b - a - 1), by omega⟩ : Fin n) = ib from Fin.ext (by dsimp [ib]; omega)]
  · simp only [foldGlue_leftSet, SubInterfaceGraph.slice_apply]; rfl
  · intro u hub hu₁
    have ht : u ∈ (SubInterfaceGraph.slice 𝔾 a (b - a) (by omega)
        ⟨b - 1 - a, by omega⟩).verts := by rw [SubInterfaceGraph.slice_apply]; dsimp; rwa [hib_eq]
    rw [foldGlue_label_eq _ _ _ ⟨b - 1 - a, by omega⟩ ht hu₁]; exact hcomp.label_eq ht hub
  · intro u huc hu₂
    have ht : u ∈ (SubInterfaceGraph.slice 𝔾 b (c - b) (by omega) ⟨0, by omega⟩).verts := by
      rw [SubInterfaceGraph.slice_apply]; exact huc
    rw [foldGlue_label_eq _ _ _ ⟨0, by omega⟩ ht hu₂]; exact hcomp.label_eq ht huc

/-- Binary block-gluing associativity for `foldGlue`: splitting a compatible sequence into a
prefix `[0, m)` and suffix `[m, n)` and gluing the two blocks yields `foldGlue 𝔾`. -/
theorem foldGlue_split {k : ℕ} {U : Type*} {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m < n) :
    (foldGlue (SubInterfaceGraph.slice 𝔾 0 (m - 0) (by omega)) (by omega)
        (hcomp.slice 0 (m - 0) (by omega))).glue
      (foldGlue (SubInterfaceGraph.slice 𝔾 m (n - m) (by omega)) (by omega)
        (hcomp.slice m (n - m) (by omega)))
      (hcomp.areCompatible_foldGlue_slices 0 m n hm₁ hm₂ le_rfl) = foldGlue 𝔾 hn hcomp := by
  have hcov : ∀ P : Fin n → Prop, ((∃ i : Fin (m - 0), P ⟨0 + i.1, by omega⟩) ∨
      (∃ j : Fin (n - m), P ⟨m + j.1, by omega⟩)) ↔ ∃ t : Fin n, P t := fun P ↦ by
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨⟨0 + i.1, by omega⟩, hi⟩)
      (fun ⟨j, hj⟩ ↦ ⟨⟨m + j.1, by omega⟩, hj⟩), fun ⟨t, ht⟩ ↦ ?_⟩
    rcases lt_or_ge t.1 m with htm | htm
    · exact Or.inl ⟨⟨t.1, by omega⟩, by convert ht using 1; exact Fin.ext (by dsimp; omega)⟩
    · exact Or.inr ⟨⟨t.1 - m, by omega⟩, by convert ht using 1; exact Fin.ext (by dsimp; omega)⟩
  refine SubInterfaceGraph.ext_of_eq ?_ ?_ ?_ (by simp) ?_
  · ext u; simp only [SubInterfaceGraph.glue_verts, foldGlue_verts, Set.mem_union,
      Set.mem_iUnion, SubInterfaceGraph.slice_apply]; exact hcov (fun t ↦ u ∈ (𝔾 t).verts)
  · ext u v; simp only [SubInterfaceGraph.glue_graph, SimpleGraph.sup_adj, foldGlue_graph_adj,
      SubInterfaceGraph.slice_apply]; exact hcov (fun t ↦ (𝔾 t).graph.Adj u v)
  · intro u h₁ h₂
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (by rwa [foldGlue_verts] at h₂)
    rw [foldGlue_label_eq 𝔾 hn hcomp t ht h₂]
    rcases lt_or_ge t.1 m with htm | htm
    · have hidx : (⟨0 + t.1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
      have ht' : u ∈ (SubInterfaceGraph.slice 𝔾 0 (m - 0) (by omega) ⟨t.1, by omega⟩).verts := by
        rw [SubInterfaceGraph.slice_apply]; dsimp; rwa [hidx]
      have hL : u ∈ (foldGlue (SubInterfaceGraph.slice 𝔾 0 (m - 0) (by omega)) (by omega)
          (hcomp.slice 0 (m - 0) (by omega))).verts := Set.mem_iUnion.mpr ⟨⟨t.1, by omega⟩, ht'⟩
      rw [SubInterfaceGraph.glue_label_left _ hL h₁, foldGlue_label_eq _ _ _ _ ht' hL]
      exact hcomp.label_eq ht' ht
    · have hidx : (⟨m + (t.1 - m), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
      have ht' : u ∈ (SubInterfaceGraph.slice 𝔾 m (n - m) (by omega)
          ⟨t.1 - m, by omega⟩).verts := by rw [SubInterfaceGraph.slice_apply]; dsimp; rwa [hidx]
      have hR : u ∈ (foldGlue (SubInterfaceGraph.slice 𝔾 m (n - m) (by omega)) (by omega)
          (hcomp.slice m (n - m) (by omega))).verts :=
        Set.mem_iUnion.mpr ⟨⟨t.1 - m, by omega⟩, ht'⟩
      rw [SubInterfaceGraph.glue_label_right _ hR h₁, foldGlue_label_eq _ _ _ _ ht' hR]
      exact hcomp.label_eq ht' ht
  · simp only [SubInterfaceGraph.glue_rightSet, foldGlue_rightSet, SubInterfaceGraph.slice_apply]
    congr 2; exact Fin.ext (by dsimp; omega)

private theorem exists_cutpoint_interval {n r : ℕ} {c : Fin (r + 1) → ℕ}
    (hc0 : c 0 = 0) (hcr : c ⟨r, Nat.lt_succ_self r⟩ = n) (t : Fin n) :
    ∃ b : Fin r,
      c ⟨b.1, Nat.lt_succ_of_lt b.2⟩ ≤ t.1 ∧ t.1 < c ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < r + 1, t.1 < c ⟨m, hm⟩ := ⟨r, Nat.lt_succ_self r, hcr ▸ t.2⟩
  let m := Nat.find hex
  obtain ⟨hm_lt, hm_spec⟩ : ∃ hm : m < r + 1, t.1 < c ⟨m, hm⟩ := Nat.find_spec hex
  have hm_min : ∀ k < m, ¬∃ hk : k < r + 1, t.1 < c ⟨k, hk⟩ := fun k hk ↦ Nat.find_min hex hk
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [show (⟨m, hm_lt⟩ : Fin (r + 1)) = 0 from Fin.ext hm0, hc0] at hm_spec; omega
  refine ⟨⟨m - 1, by omega⟩,
    Nat.not_lt.mp fun hlt ↦ hm_min (m - 1) (by omega) ⟨by omega, hlt⟩, ?_⟩
  rwa [show (⟨(⟨m - 1, by omega⟩ : Fin r).1 + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (r + 1)) =
    ⟨m, hm_lt⟩ from Fin.ext (by dsimp; omega)]

/-- General `r`-block gluing associativity: given strictly increasing cutpoints
`c : Fin (r + 1) → ℕ` with `c 0 = 0` and `c r = n` (`1 ≤ r`), the sequence of block-glued slices
is compatible and its `foldGlue` equals `foldGlue 𝔾`. -/
theorem foldGlue_blocks {k : ℕ} {U : Type*} {n r : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) (hr : 1 ≤ r)
    (c : Fin (r + 1) → ℕ) (hc0 : c 0 = 0) (hcr : c ⟨r, Nat.lt_succ_self r⟩ = n)
    (hmono : StrictMono c) :
    let B : Fin r → SubInterfaceGraph k U := fun b ↦
      have : c ⟨b.1, Nat.lt_succ_of_lt b.2⟩ < c ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ :=
        hmono (Fin.lt_def.mpr (Nat.lt_succ_self b.1))
      have : c ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ ≤ n :=
        hcr ▸ hmono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt b.2))
      foldGlue (SubInterfaceGraph.slice 𝔾 (c ⟨b.1, Nat.lt_succ_of_lt b.2⟩)
        (c ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ - c ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (by omega))
        (by omega) (hcomp.slice _ _ (by omega))
    ∃ hcompB : IsCompatibleSeq B, foldGlue B hr hcompB = foldGlue 𝔾 hn hcomp := by
  intro B
  have hc_le_n : ∀ x : Fin (r + 1), c x ≤ n := fun x ↦
    hcr ▸ hmono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ x.2))
  have hc_step : ∀ (x : ℕ) (hx : x < r),
      c ⟨x, Nat.lt_succ_of_lt hx⟩ < c ⟨x + 1, Nat.succ_lt_succ hx⟩ := fun x _ ↦
    hmono (Fin.lt_def.mpr (Nat.lt_succ_self x))
  have hcompB : IsCompatibleSeq B := by
    rw [isCompatibleSeq_iff]
    refine ⟨fun b hb ↦ hcomp.areCompatible_foldGlue_slices _ _ _
      (hc_step b (Nat.lt_of_succ_lt hb)) (hc_step (b + 1) hb)
      (hc_le_n ⟨b + 2, Nat.succ_lt_succ hb⟩), fun b₁ b₂ b₃ hb₁₂ hb₂₃ u ⟨hu₁, hu₃⟩ ↦ ?_⟩
    dsimp only [B] at hu₁ hu₃ ⊢; rw [foldGlue_verts, Set.mem_iUnion] at hu₁ hu₃ ⊢
    obtain ⟨i₁, hi₁⟩ := hu₁; obtain ⟨i₃, hi₃⟩ := hu₃
    simp only [SubInterfaceGraph.slice_apply] at hi₁ hi₃ ⊢
    have hs₁ := hc_step b₁.1 b₁.2; have hs₂ := hc_step b₂.1 b₂.2; have hs₃ := hc_step b₃.1 b₃.2
    have hm₁₂ : c ⟨b₁.1 + 1, Nat.succ_lt_succ b₁.2⟩ ≤ c ⟨b₂.1, Nat.lt_succ_of_lt b₂.2⟩ :=
      hmono.monotone (Fin.le_def.mpr (show b₁.1 + 1 ≤ b₂.1 from Fin.lt_def.mp hb₁₂))
    have hm₂₃ : c ⟨b₂.1, Nat.lt_succ_of_lt b₂.2⟩ ≤ c ⟨b₃.1, Nat.lt_succ_of_lt b₃.2⟩ :=
      hmono.monotone (Fin.le_def.mpr (Nat.le_of_lt (Fin.lt_def.mp hb₂₃)))
    have hn₁ := hc_le_n ⟨b₁.1 + 1, Nat.succ_lt_succ b₁.2⟩
    have hn₂ := hc_le_n ⟨b₂.1 + 1, Nat.succ_lt_succ b₂.2⟩
    have hn₃ := hc_le_n ⟨b₃.1 + 1, Nat.succ_lt_succ b₃.2⟩
    have hi₁_lt := i₁.2; have hi₃_lt := i₃.2
    let t₁ : Fin n := ⟨c ⟨b₁.1, Nat.lt_succ_of_lt b₁.2⟩ + i₁.1, by omega⟩
    let t₂ : Fin n := ⟨c ⟨b₂.1, Nat.lt_succ_of_lt b₂.2⟩, by omega⟩
    let t₃ : Fin n := ⟨c ⟨b₃.1, Nat.lt_succ_of_lt b₃.2⟩ + i₃.1, by omega⟩
    have hinter : u ∈ (𝔾 t₂).verts := hcomp.verts_inter_subset
      (Fin.le_def.mpr (by dsimp [t₁, t₂]; omega))
      (Fin.le_def.mpr (by dsimp [t₂, t₃]; omega)) ⟨hi₁, hi₃⟩
    exact ⟨⟨0, by omega⟩, by simpa [t₂] using hinter⟩
  have hcovB : ∀ P : Fin n → Prop, (∃ (b : Fin r) (i : Fin (c ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ -
      c ⟨b.1, Nat.lt_succ_of_lt b.2⟩)), P ⟨c ⟨b.1, Nat.lt_succ_of_lt b.2⟩ + i.1, by
        have := hc_step b.1 b.2; have := hc_le_n ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩
        have := i.2; omega⟩) ↔ ∃ t : Fin n, P t := fun P ↦ by
    refine ⟨fun ⟨b, i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    obtain ⟨b, hb₁, hb₂⟩ := exists_cutpoint_interval hc0 hcr t
    refine ⟨b, ⟨t.1 - c ⟨b.1, Nat.lt_succ_of_lt b.2⟩, by omega⟩, ?_⟩
    convert ht using 1; exact Fin.ext (by dsimp; omega)
  refine ⟨hcompB, SubInterfaceGraph.ext_of_eq ?_ ?_ ?_ ?_ ?_⟩
  · ext u; simp only [foldGlue_verts, Set.mem_iUnion, B, SubInterfaceGraph.slice_apply]
    exact hcovB (fun t ↦ u ∈ (𝔾 t).verts)
  · ext u v; simp only [foldGlue_graph_adj, B, SubInterfaceGraph.slice_apply]
    exact hcovB (fun t ↦ (𝔾 t).graph.Adj u v)
  · intro u h₁ h₂
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (by rwa [foldGlue_verts] at h₁)
    rw [foldGlue_label_eq B hr hcompB b hb h₁]; dsimp only [B] at hb ⊢
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rwa [foldGlue_verts] at hb)
    rw [foldGlue_label_eq _ _ _ i hi hb]; simp only [SubInterfaceGraph.slice_apply] at hi ⊢
    have hs := hc_step b.1 b.2; have hn_b := hc_le_n ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩
    have hi_lt := i.2
    exact (foldGlue_label_eq 𝔾 hn hcomp
      ⟨c ⟨b.1, Nat.lt_succ_of_lt b.2⟩ + i.1, by omega⟩ hi h₂).symm
  · simp only [foldGlue_leftSet, B, SubInterfaceGraph.slice_apply]; congr 2; exact Fin.ext hc0
  · simp only [foldGlue_rightSet, B, SubInterfaceGraph.slice_apply]
    have hs := hc_step (r - 1) (Nat.sub_lt hr Nat.one_pos)
    have hlast : c ⟨r - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hr Nat.one_pos)⟩ = n := by
      rw [← hcr]; congr 1; exact Fin.ext (by dsimp; omega)
    congr 2; exact Fin.ext (by dsimp; omega)

/-! ### Isomorphism Classes `InterfaceClass k` and Compatible Realization -/

/-- Push forward a `k`-interface graph along an equivalence of vertex types. -/
def InterfaceGraph.mapEquiv {k : ℕ} {V W : Type*}
    (𝔾 : InterfaceGraph k V) (e : V ≃ W) : InterfaceGraph k W where
  graph := 𝔾.graph.comap e.symm
  label w := 𝔾.label (e.symm w)
  leftSet := {w : W | e.symm w ∈ 𝔾.leftSet}
  rightSet := {w : W | e.symm w ∈ 𝔾.rightSet}
  injOn_leftSet _ hu _ hv h := e.symm.injective (𝔾.injOn_leftSet hu hv h)
  injOn_rightSet _ hu _ hv h := e.symm.injective (𝔾.injOn_rightSet hu hv h)

/-- Canonical `InterfaceIso` between `𝔾` and `𝔾.mapEquiv e`. -/
def InterfaceGraph.mapEquivIso {k : ℕ} {V W : Type*}
    (𝔾 : InterfaceGraph k V) (e : V ≃ W) : InterfaceIso 𝔾 (𝔾.mapEquiv e) where
  toEquiv := e; map_adj_iff := by rw [mapEquiv]; simp
  map_label _ := by rw [mapEquiv]; simp
  mem_leftSet_iff _ := by rw [mapEquiv]; simp
  mem_rightSet_iff _ := by rw [mapEquiv]; simp

/-- Small carrier of finite `k`-interface graphs on canonical vertex sets `Fin m`. -/
abbrev SmallInterfaceGraph (k : ℕ) : Type := Σ m : ℕ, InterfaceGraph k (Fin m)

private def smallInterfaceSetoid (k : ℕ) : Setoid (SmallInterfaceGraph k) where
  r x y := Nonempty (InterfaceIso x.2 y.2)
  iseqv := ⟨fun x ↦ ⟨InterfaceIso.refl x.2⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The type `ℐ_k` of isomorphism classes of finite `k`-interface graphs. -/
def InterfaceClass (k : ℕ) : Type := Quotient (smallInterfaceSetoid k)

/-- Isomorphism class in `InterfaceClass k` of any finite `k`-interface graph. -/
noncomputable def InterfaceGraph.isoClass {k : ℕ} {V : Type*} [Finite V]
    (𝔾 : InterfaceGraph k V) : InterfaceClass k :=
  let hex := Finite.exists_equiv_fin V
  Quotient.mk (smallInterfaceSetoid k) ⟨hex.choose, 𝔾.mapEquiv hex.choose_spec.some⟩

/-- Two finite `k`-interface graphs have the same `isoClass` iff they are isomorphic. -/
@[simp] theorem InterfaceGraph.isoClass_eq_iff {k : ℕ} {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {𝔾₁ : InterfaceGraph k V₁} {𝔾₂ : InterfaceGraph k V₂} :
    𝔾₁.isoClass = 𝔾₂.isoClass ↔ Nonempty (InterfaceIso 𝔾₁ 𝔾₂) := by
  dsimp only [isoClass]
  let e₁ := (Finite.exists_equiv_fin V₁).choose_spec.some
  let e₂ := (Finite.exists_equiv_fin V₂).choose_spec.some
  refine ⟨fun h ↦ let ⟨iso⟩ := Quotient.exact h
    ⟨((𝔾₁.mapEquivIso e₁).trans iso).trans (𝔾₂.mapEquivIso e₂).symm⟩,
    fun ⟨iso⟩ ↦ Quotient.sound ⟨((𝔾₁.mapEquivIso e₁).symm.trans iso).trans (𝔾₂.mapEquivIso e₂)⟩⟩

/-- Predicate stating that a finite `k`-interface graph `𝔾` is a representative of `I : ℐ_k`. -/
def InterfaceGraph.Represents {k : ℕ} {V : Type*} [Finite V]
    (𝔾 : InterfaceGraph k V) (I : InterfaceClass k) : Prop := 𝔾.isoClass = I

theorem InterfaceGraph.represents_def {k : ℕ} {V : Type*} [Finite V]
    (𝔾 : InterfaceGraph k V) (I : InterfaceClass k) :
    𝔾.Represents I = (𝔾.isoClass = I) := by rw [Represents]
@[simp, grind =] theorem InterfaceGraph.represents_iff {k : ℕ} {V : Type*} [Finite V]
    {𝔾 : InterfaceGraph k V} {I : InterfaceClass k} :
    𝔾.Represents I ↔ 𝔾.isoClass = I := by rw [Represents]

/-- Every finite `k`-interface graph represents its own `isoClass`. -/
theorem InterfaceGraph.represents_isoClass {k : ℕ} {V : Type*} [Finite V]
    (𝔾 : InterfaceGraph k V) : 𝔾.Represents 𝔾.isoClass := by simp

/-- Isomorphic finite `k`-interface graphs represent the same isomorphism classes. -/
theorem InterfaceIso.represents_iff {k : ℕ} {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {𝔾₁ : InterfaceGraph k V₁} {𝔾₂ : InterfaceGraph k V₂}
    (e : InterfaceIso 𝔾₁ 𝔾₂) {I : InterfaceClass k} : 𝔾₁.Represents I ↔ 𝔾₂.Represents I := by
  simp only [InterfaceGraph.represents_iff, InterfaceGraph.isoClass_eq_iff.mpr ⟨e⟩]

/-- Every class `I : InterfaceClass k` has a representative on `Fin m` for some `m : ℕ`. -/
theorem InterfaceClass.exists_rep {k : ℕ} (I : InterfaceClass k) :
    ∃ (m : ℕ) (𝔾 : InterfaceGraph k (Fin m)), 𝔾.Represents I := by
  obtain ⟨⟨m, 𝔾⟩, hI⟩ := Quotient.exists_rep I; refine ⟨m, 𝔾, ?_⟩
  rw [InterfaceGraph.represents_iff, ← hI]; exact Quotient.sound ⟨(𝔾.mapEquivIso _).symm⟩

section GlueSetoid
private def chainRel {k n : ℕ} (m : Fin n → ℕ) (ℍ : ∀ i : Fin n, InterfaceGraph k (Fin (m i)))
    (x y : Σ i : Fin n, Fin (m i)) : Prop :=
  x = y ∨ (x.1 < y.1 ∧ (ℍ x.1).label x.2 = (ℍ y.1).label y.2 ∧
    x.2 ∈ (ℍ x.1).rightSet ∧ y.2 ∈ (ℍ y.1).leftSet ∧
    ∀ t : Fin n, x.1 < t → t < y.1 → ∃ w : Fin (m t),
      w ∈ (ℍ t).leftSet ∧ w ∈ (ℍ t).rightSet ∧ (ℍ t).label w = (ℍ x.1).label x.2)

variable {k n : ℕ} {m : Fin n → ℕ} {ℍ : ∀ i : Fin n, InterfaceGraph k (Fin (m i))}
private theorem chainRel_label_eq {x y : Σ i : Fin n, Fin (m i)} (h : chainRel m ℍ x y) :
    (ℍ x.1).label x.2 = (ℍ y.1).label y.2 := h.elim (fun h_eq ↦ h_eq ▸ rfl) (fun h' ↦ h'.2.1)
private theorem chainRel_trans {x y z : Σ i : Fin n, Fin (m i)}
    (hxy : chainRel m ℍ x y) (hyz : chainRel m ℍ y z) : chainRel m ℍ x z := by
  rcases hxy with rfl | ⟨hlt₁, hlbl₁, hxR, hyL, hmid₁⟩
  · exact hyz
  · rcases hyz with rfl | ⟨hlt₂, hlbl₂, hyR, hzL, hmid₂⟩
    · exact Or.inr ⟨hlt₁, hlbl₁, hxR, hyL, hmid₁⟩
    · refine Or.inr ⟨lt_trans hlt₁ hlt₂, hlbl₁.trans hlbl₂, hxR, hzL, fun t hxt htz ↦ ?_⟩
      rcases lt_trichotomy t y.1 with hty | rfl | hyt
      · exact hmid₁ t hxt hty
      · exact ⟨y.2, hyL, hyR, hlbl₁.symm⟩
      · obtain ⟨w, hwL, hwR, hwlbl⟩ := hmid₂ t hyt htz
        exact ⟨w, hwL, hwR, hwlbl.trans hlbl₁.symm⟩

private theorem glueRel_of_same_right {x y z : Σ i : Fin n, Fin (m i)}
    (hxy : chainRel m ℍ x y) (hzy : chainRel m ℍ z y) :
    chainRel m ℍ x z ∨ chainRel m ℍ z x := by
  rcases hxy with rfl | ⟨hx_lt, hlbl₁, hxR, hyL, hmid₁⟩
  · exact Or.inr hzy
  · rcases hzy with rfl | ⟨hz_lt, hlbl₂, hzR, _, hmid₂⟩
    · exact Or.inl (Or.inr ⟨hx_lt, hlbl₁, hxR, hyL, hmid₁⟩)
    · rcases lt_trichotomy x.1 z.1 with hxz | h_eq | hzx
      · obtain ⟨w, hwL, hwR, hwlbl⟩ := hmid₁ z.1 hxz hz_lt
        obtain rfl : w = z.2 := (ℍ z.1).injOn_rightSet hwR hzR
          (hwlbl.trans (hlbl₁.trans hlbl₂.symm))
        exact Or.inl (Or.inr ⟨hxz, hlbl₁.trans hlbl₂.symm, hxR, hwL,
          fun t hxt htz ↦ hmid₁ t hxt (lt_trans htz hz_lt)⟩)
      · rcases x with ⟨ix, ux⟩; rcases z with ⟨iz, uz⟩; dsimp at h_eq; subst h_eq
        obtain rfl : ux = uz := (ℍ ix).injOn_rightSet hxR hzR (hlbl₁.trans hlbl₂.symm)
        exact Or.inl (Or.inl rfl)
      · obtain ⟨w, hwL, hwR, hwlbl⟩ := hmid₂ x.1 hzx hx_lt
        obtain rfl : w = x.2 := (ℍ x.1).injOn_rightSet hwR hxR
          (hwlbl.trans (hlbl₂.trans hlbl₁.symm))
        exact Or.inr (Or.inr ⟨hzx, hlbl₂.trans hlbl₁.symm, hzR, hwL,
          fun t hzt htx ↦ hmid₂ t hzt (lt_trans htx hx_lt)⟩)

private theorem glueRel_of_same_left {x y z : Σ i : Fin n, Fin (m i)}
    (hyx : chainRel m ℍ y x) (hyz : chainRel m ℍ y z) :
    chainRel m ℍ x z ∨ chainRel m ℍ z x := by
  rcases hyx with rfl | ⟨hyx_lt, hlbl₁, hyR, hxL, hmid₁⟩
  · exact Or.inl hyz
  · rcases hyz with rfl | ⟨hyz_lt, hlbl₂, _, hzL, hmid₂⟩
    · exact Or.inr (Or.inr ⟨hyx_lt, hlbl₁, hyR, hxL, hmid₁⟩)
    · rcases lt_trichotomy x.1 z.1 with hxz | h_eq | hzx
      · obtain ⟨w, hwL, hwR, hwlbl⟩ := hmid₂ x.1 hyx_lt hxz
        obtain rfl : w = x.2 := (ℍ x.1).injOn_leftSet hwL hxL (hwlbl.trans hlbl₁)
        exact Or.inl (Or.inr ⟨hxz, hlbl₁.symm.trans hlbl₂, hwR, hzL, fun t hxt htz ↦ by
          obtain ⟨wt, hwtL, hwtR, hwtlbl⟩ := hmid₂ t (lt_trans hyx_lt hxt) htz
          exact ⟨wt, hwtL, hwtR, hwtlbl.trans hlbl₁⟩⟩)
      · rcases x with ⟨ix, ux⟩; rcases z with ⟨iz, uz⟩; dsimp at h_eq; subst h_eq
        obtain rfl : ux = uz := (ℍ ix).injOn_leftSet hxL hzL (hlbl₁.symm.trans hlbl₂)
        exact Or.inl (Or.inl rfl)
      · obtain ⟨w, hwL, hwR, hwlbl⟩ := hmid₁ z.1 hyz_lt hzx
        obtain rfl : w = z.2 := (ℍ z.1).injOn_leftSet hwL hzL (hwlbl.trans hlbl₂)
        exact Or.inr (Or.inr ⟨hzx, hlbl₂.symm.trans hlbl₁, hwR, hxL, fun t hzt htx ↦ by
          obtain ⟨wt, hwtL, hwtR, hwtlbl⟩ := hmid₁ t (lt_trans hyz_lt hzt) htx
          exact ⟨wt, hwtL, hwtR, hwtlbl.trans hlbl₂⟩⟩)
end GlueSetoid

private def glueSetoid {k n : ℕ} (m : Fin n → ℕ)
    (ℍ : ∀ i : Fin n, InterfaceGraph k (Fin (m i))) : Setoid (Σ i : Fin n, Fin (m i)) where
  r x y := chainRel m ℍ x y ∨ chainRel m ℍ y x
  iseqv := ⟨fun _ ↦ Or.inl (Or.inl rfl), fun h ↦ h.symm, fun hxy hyz ↦ by
    rcases hxy with hxy | hyx <;> rcases hyz with hyz | hzy
    · exact Or.inl (chainRel_trans hxy hyz)
    · exact glueRel_of_same_right hxy hzy
    · exact glueRel_of_same_left hyx hyz
    · exact Or.inr (chainRel_trans hzy hyx)⟩

/-- Every finite sequence `I : Fin n → InterfaceClass k` can be realized by a compatible sequence
of ambient `k`-interface graphs inside `Fin N` for some `N : ℕ`. -/
theorem exists_compatibleSeq_representing {k n : ℕ} (I : Fin n → InterfaceClass k) :
    ∃ (N : ℕ) (𝔾 : Fin n → SubInterfaceGraph k (Fin N)),
      IsCompatibleSeq 𝔾 ∧ ∀ i : Fin n, (𝔾 i).toInterfaceGraph.Represents (I i) := by
  choose m ℍ hℍ using fun i ↦ (I i).exists_rep; let S := glueSetoid m ℍ
  obtain ⟨N, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Quotient S)
  let f : ∀ i : Fin n, Fin (m i) → Fin N := fun i u ↦ eQ (Quotient.mk S ⟨i, u⟩)
  have hf_eq : ∀ {i j : Fin n} {u : Fin (m i)} {v : Fin (m j)},
      f i u = f j v ↔ S.r ⟨i, u⟩ ⟨j, v⟩ := fun {i j u v} ↦
    ⟨fun h ↦ Quotient.exact (eQ.injective h), fun h ↦ congrArg eQ (Quotient.sound h)⟩
  have hf_inj : ∀ i : Fin n, Function.Injective (f i) := fun i _ _ huv ↦ by
    rcases hf_eq.mp huv with (h_eq | ⟨hlt, _⟩) | (h_eq | ⟨hlt, _⟩)
    · exact eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2
    · exact absurd hlt (lt_irrefl i)
    · exact (eq_of_heq (Sigma.mk.inj_iff.mp h_eq).2).symm
    · exact absurd hlt (lt_irrefl i)
  let qLabel : Quotient S → Fin k := Quotient.lift (fun x ↦ (ℍ x.1).label x.2)
    fun _ _ hxy ↦ hxy.elim chainRel_label_eq fun h ↦ (chainRel_label_eq h).symm
  let gLabel : Fin N → Fin k := fun z ↦ qLabel (eQ.symm z)
  have hgLabel : ∀ (i : Fin n) (u : Fin (m i)), gLabel (f i u) = (ℍ i).label u := fun _ _ ↦ by
    simp only [gLabel, f, Equiv.symm_apply_apply]; rfl
  let 𝔾 : Fin n → SubInterfaceGraph k (Fin N) := fun i ↦
    { verts := Set.range (f i)
      graph := (ℍ i).graph.map (Function.Embedding.mk (f i) (hf_inj i))
      adj_mem_verts := fun _ _ hadj ↦ by
        rw [SimpleGraph.map_adj] at hadj; obtain ⟨u', v', _, rfl, rfl⟩ := hadj
        exact ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩
      label := fun a ↦ gLabel a.1
      leftSet := f i '' (ℍ i).leftSet, rightSet := f i '' (ℍ i).rightSet
      leftSet_subset := Set.image_subset_range _ _, rightSet_subset := Set.image_subset_range _ _
      injOn_leftSet := fun _ ⟨u', hu', hfu⟩ _ ⟨v', hv', hfv⟩ hlbl ↦ by
        subst hfu hfv; dsimp only at hlbl; rw [hgLabel, hgLabel] at hlbl
        exact congrArg (f i) ((ℍ i).injOn_leftSet hu' hv' hlbl)
      injOn_rightSet := fun _ ⟨u', hu', hfu⟩ _ ⟨v', hv', hfv⟩ hlbl ↦ by
        subst hfu hfv; dsimp only at hlbl; rw [hgLabel, hgLabel] at hlbl
        exact congrArg (f i) ((ℍ i).injOn_rightSet hu' hv' hlbl) }
  have hcomp : IsCompatibleSeq 𝔾 := by
    rw [isCompatibleSeq_iff]; refine ⟨fun i hi ↦ ?_, fun i j l hij hjl ↦ ?_⟩
    · let i0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩; let i1 : Fin n := ⟨i + 1, hi⟩
      have himgR : (𝔾 i0).labelImage (𝔾 i0).rightSet = (ℍ i0).label '' (ℍ i0).rightSet := by
        ext α; simp only [SubInterfaceGraph.mem_labelImage_iff, Set.mem_image, 𝔾]
        exact ⟨by rintro ⟨_, ⟨u, huR, rfl⟩, _, h⟩; exact ⟨u, huR, (hgLabel i0 u).symm.trans h⟩,
          fun ⟨u, huR, h⟩ ↦ ⟨f i0 u, ⟨u, huR, rfl⟩, ⟨u, rfl⟩, (hgLabel i0 u).trans h⟩⟩
      have himgL : (𝔾 i1).labelImage (𝔾 i1).leftSet = (ℍ i1).label '' (ℍ i1).leftSet := by
        ext α; simp only [SubInterfaceGraph.mem_labelImage_iff, Set.mem_image, 𝔾]
        exact ⟨by rintro ⟨_, ⟨v, hvL, rfl⟩, _, h⟩; exact ⟨v, hvL, (hgLabel i1 v).symm.trans h⟩,
          fun ⟨v, hvL, h⟩ ↦ ⟨f i1 v, ⟨v, hvL, rfl⟩, ⟨v, rfl⟩, (hgLabel i1 v).trans h⟩⟩
      have hrel01 : ∀ {u : Fin (m i0)} {v : Fin (m i1)}, S.r ⟨i0, u⟩ ⟨i1, v⟩ →
          (ℍ i0).label u = (ℍ i1).label v ∧ u ∈ (ℍ i0).rightSet ∧ v ∈ (ℍ i1).leftSet := by
        intro u v hrel; rcases hrel with (h_eq | ⟨_, h1, h2, h3, _⟩) | (h_eq | ⟨hlt, _⟩)
        · have := congrArg (fun x ↦ x.1.1) h_eq; dsimp [i0, i1] at this; omega
        · exact ⟨h1, h2, h3⟩
        · have := congrArg (fun x ↦ x.1.1) h_eq; dsimp [i0, i1] at this; omega
        · have hlt' : i + 1 < i := Fin.lt_def.mp hlt; omega
      have hmk01 : ∀ {u : Fin (m i0)} {v : Fin (m i1)},
          (ℍ i0).label u = (ℍ i1).label v → u ∈ (ℍ i0).rightSet → v ∈ (ℍ i1).leftSet →
          f i0 u = f i1 v := fun hlbl huR hvL ↦
        hf_eq.mpr (Or.inl (Or.inr ⟨Fin.lt_def.mpr (Nat.lt_succ_self i), hlbl, huR, hvL,
          fun t ht1 ht2 ↦ absurd (Fin.lt_def.mp ht2)
            (Nat.not_lt.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp ht1)))⟩))
      rw [areCompatible_iff]; dsimp only; rw [himgR, himgL]; refine ⟨?_, ?_, fun _ _ _ ↦ rfl⟩
      · ext z; simp only [Set.mem_inter_iff, 𝔾, Set.mem_range, Set.mem_image]
        refine ⟨by rintro ⟨⟨u, rfl⟩, ⟨v, hv_eq⟩⟩
                   obtain ⟨h1, h2, h3⟩ := hrel01 (hf_eq.mp hv_eq.symm)
                   exact ⟨⟨u, h2, rfl⟩, ⟨u, rfl⟩, ⟨u, h2, (hgLabel i0 u).symm⟩,
                     ⟨v, h3, h1.symm.trans (hgLabel i0 u).symm⟩⟩,
          by rintro ⟨⟨u, huR, rfl⟩, _, _, ⟨v, hvL, hlbl⟩⟩
             exact ⟨⟨u, rfl⟩, ⟨v, (hmk01 ((hgLabel i0 u).symm.trans hlbl.symm) huR hvL).symm⟩⟩⟩
      · ext z; simp only [Set.mem_inter_iff, 𝔾, Set.mem_range, Set.mem_image]
        refine ⟨by rintro ⟨⟨u, rfl⟩, ⟨v, hv_eq⟩⟩
                   obtain ⟨h1, h2, h3⟩ := hrel01 (hf_eq.mp hv_eq.symm); rw [← hv_eq]
                   exact ⟨⟨v, h3, rfl⟩, ⟨v, rfl⟩, ⟨u, h2, h1.trans (hgLabel i1 v).symm⟩,
                     ⟨v, h3, (hgLabel i1 v).symm⟩⟩,
          by rintro ⟨⟨v, hvL, rfl⟩, _, ⟨u, huR, hlbl⟩, _⟩
             exact ⟨⟨u, hmk01 (hlbl.trans (hgLabel i1 v)) huR hvL⟩, ⟨v, rfl⟩⟩⟩
    · rintro z ⟨⟨u, rfl⟩, ⟨v, hv_eq⟩⟩; have hil : i < l := lt_trans hij hjl
      rcases hf_eq.mp hv_eq.symm with (h_eq | ⟨_, _, huR, _, hmid⟩) | (h_eq | ⟨hlt, _⟩)
      · exact absurd (congrArg Sigma.fst h_eq) (ne_of_lt hil)
      · obtain ⟨w, hwL, _, hwlbl⟩ := hmid j hij hjl
        exact ⟨w, (hf_eq.mpr (Or.inl (Or.inr ⟨hij, hwlbl.symm, huR, hwL,
          fun t hit htj ↦ hmid t hit (lt_trans htj hjl)⟩))).symm⟩
      · exact absurd (congrArg Sigma.fst h_eq).symm (ne_of_lt hil)
      · exact absurd (lt_trans hil hlt) (lt_irrefl i)
  refine ⟨N, 𝔾, hcomp, fun i ↦ InterfaceIso.represents_iff (e :=
    { toEquiv := Equiv.ofInjective (f i) (hf_inj i)
      map_adj_iff := by
        simp only [SubInterfaceGraph.toInterfaceGraph_graph, SimpleGraph.induce_adj, 𝔾,
          Equiv.ofInjective_apply]
        exact SimpleGraph.map_adj_apply (f := Function.Embedding.mk (f i) (hf_inj i))
      map_label := fun u ↦ by
        simp only [SubInterfaceGraph.toInterfaceGraph_label, 𝔾, Equiv.ofInjective_apply]
        exact hgLabel i u
      mem_leftSet_iff := fun _ ↦ by
        simp only [𝔾, Equiv.ofInjective_apply]; exact (hf_inj i).mem_set_image
      mem_rightSet_iff := fun _ ↦ by
        simp only [𝔾, Equiv.ofInjective_apply]; exact (hf_inj i).mem_set_image }).mp (hℍ i)⟩

/-! ### Gluing Invariance Under Isomorphism and the Interface Semigroup -/

section GlueIso
variable {k : ℕ} {U₁ U₂ : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U₁}
  {𝔾₁' 𝔾₂' : SubInterfaceGraph k U₂}

private noncomputable def glueMapAux (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph)
    (e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph)
    (x : (𝔾₁.glue 𝔾₂ h₁).verts) : (𝔾₁'.glue 𝔾₂' h₂).verts := by
  classical
  exact if hx₁ : (x : U₁) ∈ 𝔾₁.verts then
    ⟨(e₁.toEquiv ⟨x.1, hx₁⟩).1,
      (SubInterfaceGraph.glue_verts 𝔾₁' 𝔾₂' h₂).symm ▸ Or.inl (e₁.toEquiv ⟨x.1, hx₁⟩).2⟩
  else
    have hx₂ : (x : U₁) ∈ 𝔾₂.verts :=
      (SubInterfaceGraph.glue_verts 𝔾₁ 𝔾₂ h₁ ▸ x.2 :
        (x : U₁) ∈ 𝔾₁.verts ∪ 𝔾₂.verts).resolve_left hx₁
    ⟨(e₂.toEquiv ⟨x.1, hx₂⟩).1,
      (SubInterfaceGraph.glue_verts 𝔾₁' 𝔾₂' h₂).symm ▸ Or.inr (e₂.toEquiv ⟨x.1, hx₂⟩).2⟩

private theorem glueMapAux_val_left {h₁ : AreCompatible 𝔾₁ 𝔾₂} {h₂ : AreCompatible 𝔾₁' 𝔾₂'}
    {e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph}
    {e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph}
    {x : (𝔾₁.glue 𝔾₂ h₁).verts} (hx₁ : (x : U₁) ∈ 𝔾₁.verts) :
    (glueMapAux h₁ h₂ e₁ e₂ x : U₂) = (e₁.toEquiv ⟨x.1, hx₁⟩).1 := by
  classical
  simp only [glueMapAux, hx₁, ↓reduceDIte]

private theorem glueMapAux_val_right {h₁ : AreCompatible 𝔾₁ 𝔾₂} {h₂ : AreCompatible 𝔾₁' 𝔾₂'}
    {e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph}
    {e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph}
    {x : (𝔾₁.glue 𝔾₂ h₁).verts} (hx₂ : (x : U₁) ∈ 𝔾₂.verts) :
    (glueMapAux h₁ h₂ e₁ e₂ x : U₂) = (e₂.toEquiv ⟨x.1, hx₂⟩).1 := by
  classical
  dsimp only [glueMapAux]; split_ifs with hx₁
  · have hinter : (x : U₁) ∈ 𝔾₁.rightSet ∩ 𝔾₂.leftSet :=
      h₁.verts_inter_eq_right_inter_left ▸ ⟨hx₁, hx₂⟩
    have hw₁R : (e₁.toEquiv ⟨x.1, hx₁⟩ : U₂) ∈ 𝔾₁'.rightSet :=
      (𝔾₁'.mem_toInterfaceGraph_rightSet _).mp
        ((e₁.mem_rightSet_iff ⟨x.1, hx₁⟩).mpr ((𝔾₁.mem_toInterfaceGraph_rightSet _).mpr hinter.1))
    have hw₂L : (e₂.toEquiv ⟨x.1, hx₂⟩ : U₂) ∈ 𝔾₂'.leftSet :=
      (𝔾₂'.mem_toInterfaceGraph_leftSet _).mp
        ((e₂.mem_leftSet_iff ⟨x.1, hx₂⟩).mpr ((𝔾₂.mem_toInterfaceGraph_leftSet _).mpr hinter.2))
    apply h₂.eq_of_label_eq hw₁R hw₂L
    have hs₁ : (⟨(e₁.toEquiv ⟨x.1, hx₁⟩).1, 𝔾₁'.rightSet_subset hw₁R⟩ : 𝔾₁'.verts) =
        e₁.toEquiv ⟨x.1, hx₁⟩ := rfl
    have hs₂ : (⟨(e₂.toEquiv ⟨x.1, hx₂⟩).1, 𝔾₂'.leftSet_subset hw₂L⟩ : 𝔾₂'.verts) =
        e₂.toEquiv ⟨x.1, hx₂⟩ := rfl
    rw [hs₁, hs₂, ← SubInterfaceGraph.toInterfaceGraph_label,
        ← SubInterfaceGraph.toInterfaceGraph_label, e₁.map_label, e₂.map_label]
    exact (areCompatible_iff.mp h₁).2.2 x.1 hx₁ hx₂
  · rfl

private theorem glueMapAux_left_inv {h₁ : AreCompatible 𝔾₁ 𝔾₂} {h₂ : AreCompatible 𝔾₁' 𝔾₂'}
    {e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph}
    {e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph}
    (x : (𝔾₁.glue 𝔾₂ h₁).verts) :
    glueMapAux h₂ h₁ e₁.symm e₂.symm (glueMapAux h₁ h₂ e₁ e₂ x) = x := by
  ext
  rcases (SubInterfaceGraph.glue_verts 𝔾₁ 𝔾₂ h₁ ▸ x.2 : (x : U₁) ∈ 𝔾₁.verts ∪ 𝔾₂.verts) with
    hx₁ | hx₂
  · have hy₁ : (glueMapAux h₁ h₂ e₁ e₂ x : U₂) ∈ 𝔾₁'.verts := by
      rw [glueMapAux_val_left hx₁]; exact (e₁.toEquiv ⟨x.1, hx₁⟩).2
    rw [glueMapAux_val_left hy₁]
    have hsub : (⟨(glueMapAux h₁ h₂ e₁ e₂ x).1, hy₁⟩ : 𝔾₁'.verts) = e₁.toEquiv ⟨x.1, hx₁⟩ :=
      Subtype.ext (glueMapAux_val_left hx₁)
    rw [hsub]; exact congrArg Subtype.val (e₁.toEquiv.symm_apply_apply ⟨x.1, hx₁⟩)
  · have hy₂ : (glueMapAux h₁ h₂ e₁ e₂ x : U₂) ∈ 𝔾₂'.verts := by
      rw [glueMapAux_val_right hx₂]; exact (e₂.toEquiv ⟨x.1, hx₂⟩).2
    rw [glueMapAux_val_right hy₂]
    have hsub : (⟨(glueMapAux h₁ h₂ e₁ e₂ x).1, hy₂⟩ : 𝔾₂'.verts) = e₂.toEquiv ⟨x.1, hx₂⟩ :=
      Subtype.ext (glueMapAux_val_right hx₂)
    rw [hsub]; exact congrArg Subtype.val (e₂.toEquiv.symm_apply_apply ⟨x.1, hx₂⟩)

private theorem glueMapAux_adj (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph)
    (e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph)
    {x y : (𝔾₁.glue 𝔾₂ h₁).verts} (hadj : (𝔾₁.glue 𝔾₂ h₁).toInterfaceGraph.graph.Adj x y) :
    (𝔾₁'.glue 𝔾₂' h₂).toInterfaceGraph.graph.Adj
      (glueMapAux h₁ h₂ e₁ e₂ x) (glueMapAux h₁ h₂ e₁ e₂ y) := by
  simp only [SubInterfaceGraph.toInterfaceGraph_graph, SimpleGraph.induce_adj,
    SubInterfaceGraph.glue_graph, SimpleGraph.sup_adj] at hadj ⊢
  rcases hadj with hadj₁ | hadj₂
  · obtain ⟨hx₁, hy₁⟩ := 𝔾₁.adj_mem_verts hadj₁; left
    rw [glueMapAux_val_left hx₁, glueMapAux_val_left hy₁]; exact e₁.map_adj_iff.mpr hadj₁
  · obtain ⟨hx₂, hy₂⟩ := 𝔾₂.adj_mem_verts hadj₂; right
    rw [glueMapAux_val_right hx₂, glueMapAux_val_right hy₂]; exact e₂.map_adj_iff.mpr hadj₂

private theorem glueMapAux_mem_leftSet (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph)
    (e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph)
    {x : (𝔾₁.glue 𝔾₂ h₁).verts} (hx : x ∈ (𝔾₁.glue 𝔾₂ h₁).toInterfaceGraph.leftSet) :
    glueMapAux h₁ h₂ e₁ e₂ x ∈ (𝔾₁'.glue 𝔾₂' h₂).toInterfaceGraph.leftSet := by
  simp only [SubInterfaceGraph.mem_toInterfaceGraph_leftSet,
    SubInterfaceGraph.glue_leftSet] at hx ⊢
  have hx₁ : (x : U₁) ∈ 𝔾₁.verts := 𝔾₁.leftSet_subset hx; rw [glueMapAux_val_left hx₁]
  exact (𝔾₁'.mem_toInterfaceGraph_leftSet _).mp
    ((e₁.mem_leftSet_iff ⟨x.1, hx₁⟩).mpr ((𝔾₁.mem_toInterfaceGraph_leftSet _).mpr hx))

private theorem glueMapAux_mem_rightSet (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph)
    (e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph)
    {x : (𝔾₁.glue 𝔾₂ h₁).verts} (hx : x ∈ (𝔾₁.glue 𝔾₂ h₁).toInterfaceGraph.rightSet) :
    glueMapAux h₁ h₂ e₁ e₂ x ∈ (𝔾₁'.glue 𝔾₂' h₂).toInterfaceGraph.rightSet := by
  simp only [SubInterfaceGraph.mem_toInterfaceGraph_rightSet,
    SubInterfaceGraph.glue_rightSet] at hx ⊢
  have hx₂ : (x : U₁) ∈ 𝔾₂.verts := 𝔾₂.rightSet_subset hx; rw [glueMapAux_val_right hx₂]
  exact (𝔾₂'.mem_toInterfaceGraph_rightSet _).mp
    ((e₂.mem_rightSet_iff ⟨x.1, hx₂⟩).mpr ((𝔾₂.mem_toInterfaceGraph_rightSet _).mpr hx))

private noncomputable def glueEquiv (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph)
    (e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph) :
    (𝔾₁.glue 𝔾₂ h₁).verts ≃ (𝔾₁'.glue 𝔾₂' h₂).verts where
  toFun := glueMapAux h₁ h₂ e₁ e₂; invFun := glueMapAux h₂ h₁ e₁.symm e₂.symm
  left_inv := glueMapAux_left_inv
  right_inv y := by
    have hss₁ : e₁.symm.symm = e₁ := by cases e₁ with | mk eqv _ _ _ _ => cases eqv; rfl
    have hss₂ : e₂.symm.symm = e₂ := by cases e₂ with | mk eqv _ _ _ _ => cases eqv; rfl
    simpa [hss₁, hss₂] using glueMapAux_left_inv (e₁ := e₁.symm) (e₂ := e₂.symm) y

@[simp] private theorem glueEquiv_apply (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph)
    (e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph)
    (x : (𝔾₁.glue 𝔾₂ h₁).verts) :
    glueEquiv h₁ h₂ e₁ e₂ x = glueMapAux h₁ h₂ e₁ e₂ x := rfl
end GlueIso

/-- Isomorphism between `𝔾₁ ⊕ 𝔾₂` and `𝔾₁' ⊕ 𝔾₂'` induced by pairwise `InterfaceIso`s of
compatible ambient `k`-interface graphs. -/
noncomputable def SubInterfaceGraph.glueIso {k : ℕ} {U₁ U₂ : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U₁} {𝔾₁' 𝔾₂' : SubInterfaceGraph k U₂}
    (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (e₁ : InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph)
    (e₂ : InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph) :
    InterfaceIso (𝔾₁.glue 𝔾₂ h₁).toInterfaceGraph (𝔾₁'.glue 𝔾₂' h₂).toInterfaceGraph where
  toEquiv := glueEquiv h₁ h₂ e₁ e₂
  map_adj_iff := by
    simp only [glueEquiv_apply]
    exact ⟨fun hadj ↦ by
        have hb := glueMapAux_adj h₂ h₁ e₁.symm e₂.symm hadj
        rwa [glueMapAux_left_inv, glueMapAux_left_inv] at hb,
      glueMapAux_adj h₁ h₂ e₁ e₂⟩
  map_label x := by
    simp only [toInterfaceGraph_label, glueEquiv_apply]
    rcases (glue_verts 𝔾₁ 𝔾₂ h₁ ▸ x.2 : (x : U₁) ∈ 𝔾₁.verts ∪ 𝔾₂.verts) with hx₁ | hx₂
    · have hy₁ : (glueMapAux h₁ h₂ e₁ e₂ x : U₂) ∈ 𝔾₁'.verts := by
        rw [glueMapAux_val_left hx₁]; exact (e₁.toEquiv ⟨x.1, hx₁⟩).2
      have hsub : (⟨(glueMapAux h₁ h₂ e₁ e₂ x).1, hy₁⟩ : 𝔾₁'.verts) = e₁.toEquiv ⟨x.1, hx₁⟩ :=
        Subtype.ext (glueMapAux_val_left hx₁)
      have hm : 𝔾₁'.label (e₁.toEquiv ⟨x.1, hx₁⟩) = 𝔾₁.label ⟨x.1, hx₁⟩ := by
        simpa using e₁.map_label ⟨x.1, hx₁⟩
      exact (glue_label_left h₂ hy₁ (glueMapAux h₁ h₂ e₁ e₂ x).2).trans
        ((congrArg 𝔾₁'.label hsub).trans (hm.trans (glue_label_left h₁ hx₁ x.2).symm))
    · have hy₂ : (glueMapAux h₁ h₂ e₁ e₂ x : U₂) ∈ 𝔾₂'.verts := by
        rw [glueMapAux_val_right hx₂]; exact (e₂.toEquiv ⟨x.1, hx₂⟩).2
      have hsub : (⟨(glueMapAux h₁ h₂ e₁ e₂ x).1, hy₂⟩ : 𝔾₂'.verts) = e₂.toEquiv ⟨x.1, hx₂⟩ :=
        Subtype.ext (glueMapAux_val_right hx₂)
      have hm : 𝔾₂'.label (e₂.toEquiv ⟨x.1, hx₂⟩) = 𝔾₂.label ⟨x.1, hx₂⟩ := by
        simpa using e₂.map_label ⟨x.1, hx₂⟩
      exact (glue_label_right h₂ hy₂ (glueMapAux h₁ h₂ e₁ e₂ x).2).trans
        ((congrArg 𝔾₂'.label hsub).trans (hm.trans (glue_label_right h₁ hx₂ x.2).symm))
  mem_leftSet_iff x := by
    simp only [glueEquiv_apply]
    exact ⟨fun hx ↦ by
        have hb := glueMapAux_mem_leftSet h₂ h₁ e₁.symm e₂.symm hx
        rwa [glueMapAux_left_inv] at hb,
      glueMapAux_mem_leftSet h₁ h₂ e₁ e₂⟩
  mem_rightSet_iff x := by
    simp only [glueEquiv_apply]
    exact ⟨fun hx ↦ by
        have hb := glueMapAux_mem_rightSet h₂ h₁ e₁.symm e₂.symm hx
        rwa [glueMapAux_left_inv] at hb,
      glueMapAux_mem_rightSet h₁ h₂ e₁ e₂⟩

/-- Compatible representatives of isomorphic `k`-interface graphs glue to isomorphic `k`-interface
graphs. -/
theorem glue_iso {k : ℕ} {U₁ U₂ : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U₁} {𝔾₁' 𝔾₂' : SubInterfaceGraph k U₂}
    (h₁ : AreCompatible 𝔾₁ 𝔾₂) (h₂ : AreCompatible 𝔾₁' 𝔾₂')
    (hiso₁ : Nonempty (InterfaceIso 𝔾₁.toInterfaceGraph 𝔾₁'.toInterfaceGraph))
    (hiso₂ : Nonempty (InterfaceIso 𝔾₂.toInterfaceGraph 𝔾₂'.toInterfaceGraph)) :
    Nonempty
      (InterfaceIso (𝔾₁.glue 𝔾₂ h₁).toInterfaceGraph (𝔾₁'.glue 𝔾₂' h₂).toInterfaceGraph) :=
  let ⟨e₁⟩ := hiso₁; let ⟨e₂⟩ := hiso₂; ⟨SubInterfaceGraph.glueIso h₁ h₂ e₁ e₂⟩

/-- Binary gluing product on `InterfaceClass k` defined via compatible realization on `Fin N`. -/
noncomputable def InterfaceClass.mul {k : ℕ} (I₁ I₂ : InterfaceClass k) : InterfaceClass k :=
  let hex := exists_compatibleSeq_representing (fun i : Fin 2 ↦ if i.1 = 0 then I₁ else I₂)
  let 𝔾 := hex.choose_spec.choose
  let h₀₁ := isCompatibleSeq_two_iff.mp hex.choose_spec.choose_spec.1
  ((𝔾 0).glue (𝔾 1) h₀₁).toInterfaceGraph.isoClass

private theorem mul_eq_of_compatible_aux {k : ℕ} {U : Type*} [Finite U]
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    InterfaceClass.mul 𝔾₁.toInterfaceGraph.isoClass 𝔾₂.toInterfaceGraph.isoClass =
      (𝔾₁.glue 𝔾₂ h).toInterfaceGraph.isoClass := by
  dsimp only [InterfaceClass.mul]
  set hex := exists_compatibleSeq_representing fun i : Fin 2 ↦
    if i.1 = 0 then 𝔾₁.toInterfaceGraph.isoClass else 𝔾₂.toInterfaceGraph.isoClass
  have hrep := hex.choose_spec.choose_spec.2
  exact InterfaceGraph.isoClass_eq_iff.mpr (glue_iso
    (isCompatibleSeq_two_iff.mp hex.choose_spec.choose_spec.1) h
    (InterfaceGraph.isoClass_eq_iff.mp (InterfaceGraph.represents_iff.mp (hrep 0)))
    (InterfaceGraph.isoClass_eq_iff.mp (InterfaceGraph.represents_iff.mp (hrep 1))))

/-- Semigroup structure `(ℐ_k, ⊕)` on isomorphism classes of finite `k`-interface graphs, where
`*` represents gluing `⊕` of compatible representatives. -/
noncomputable instance instSemigroupInterfaceClass {k : ℕ} : Semigroup (InterfaceClass k) where
  mul := InterfaceClass.mul
  mul_assoc I₁ I₂ I₃ := by
    obtain ⟨N, 𝔾, hcomp, hrep⟩ := exists_compatibleSeq_representing
      (fun i : Fin 3 ↦ if i.1 = 0 then I₁ else if i.1 = 1 then I₂ else I₃)
    have hI₁ : I₁ = (𝔾 0).toInterfaceGraph.isoClass :=
      (InterfaceGraph.represents_iff.mp (hrep 0)).symm
    have hI₂ : I₂ = (𝔾 1).toInterfaceGraph.isoClass :=
      (InterfaceGraph.represents_iff.mp (hrep 1)).symm
    have hI₃ : I₃ = (𝔾 2).toInterfaceGraph.isoClass :=
      (InterfaceGraph.represents_iff.mp (hrep 2)).symm
    have h₀₁ : AreCompatible (𝔾 0) (𝔾 1) := (isCompatibleSeq_iff.mp hcomp).1 0 (by decide)
    have h₁₂ : AreCompatible (𝔾 1) (𝔾 2) := (isCompatibleSeq_iff.mp hcomp).1 1 (by decide)
    have h₀₂ : (𝔾 0).verts ∩ (𝔾 2).verts ⊆ (𝔾 1).verts :=
      (isCompatibleSeq_iff.mp hcomp).2 (by decide) (by decide)
    change InterfaceClass.mul (InterfaceClass.mul I₁ I₂) I₃ =
      InterfaceClass.mul I₁ (InterfaceClass.mul I₂ I₃)
    rw [hI₁, hI₂, hI₃, mul_eq_of_compatible_aux h₀₁,
      mul_eq_of_compatible_aux (AreCompatible.glue_left h₀₁ h₁₂ h₀₂),
      mul_eq_of_compatible_aux h₁₂,
      mul_eq_of_compatible_aux (AreCompatible.glue_right h₀₁ h₁₂ h₀₂),
      SubInterfaceGraph.glue_assoc h₀₁ h₁₂ h₀₂]

/-- Multiplying two isomorphism classes in `InterfaceClass k` agrees with gluing any pair of
compatible finite ambient representatives. -/
theorem InterfaceClass.mul_eq_of_compatible {k : ℕ} {U : Type*} [Finite U]
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    𝔾₁.toInterfaceGraph.isoClass * 𝔾₂.toInterfaceGraph.isoClass =
      (𝔾₁.glue 𝔾₂ h).toInterfaceGraph.isoClass := mul_eq_of_compatible_aux h

/-- If `𝔾₁` and `𝔾₂` are compatible finite ambient representatives of `I₁` and `I₂`, then
`𝔾₁ ⊕ 𝔾₂` represents `I₁ * I₂`. -/
theorem SubInterfaceGraph.glue_represents {k : ℕ} {U : Type*} [Finite U]
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) {I₁ I₂ : InterfaceClass k}
    (hrep₁ : 𝔾₁.toInterfaceGraph.Represents I₁) (hrep₂ : 𝔾₂.toInterfaceGraph.Represents I₂) :
    (𝔾₁.glue 𝔾₂ h).toInterfaceGraph.Represents (I₁ * I₂) := by
  rw [InterfaceGraph.represents_iff] at hrep₁ hrep₂ ⊢
  rw [← hrep₁, ← hrep₂, InterfaceClass.mul_eq_of_compatible h]

/-- Nonempty word in `FreeSemigroup α` formed from `f : Fin n → α` for `1 ≤ n`. -/
def freeSemigroupOfFn {α : Type*} : {n : ℕ} → (Fin n → α) → 1 ≤ n → FreeSemigroup α
  | 0, _, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, f, _ => FreeSemigroup.of (f 0)
  | m + 2, f, _ =>
    FreeSemigroup.of (f 0) * freeSemigroupOfFn (fun i : Fin (m + 1) ↦ f i.succ) (Nat.succ_pos m)

@[simp, grind =] theorem freeSemigroupOfFn_one {α : Type*} (f : Fin 1 → α) :
    freeSemigroupOfFn f le_rfl = FreeSemigroup.of (f 0) := by rw [freeSemigroupOfFn]
@[simp, grind =] theorem freeSemigroupOfFn_succ {α : Type*} {m : ℕ}
    (f : Fin (m + 2) → α) (hn : 1 ≤ m + 2) :
    freeSemigroupOfFn f hn = FreeSemigroup.of (f 0) *
      freeSemigroupOfFn (fun i : Fin (m + 1) ↦ f i.succ) (Nat.succ_pos m) := by
  rw [freeSemigroupOfFn]
@[simp, grind =] theorem freeSemigroupOfFn_length {α : Type*} {n : ℕ}
    (f : Fin n → α) (hn : 1 ≤ n) : (freeSemigroupOfFn f hn).length = n := by
  induction n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ d ih => cases d with | zero => simp | succ m => simp [ih]; omega

/-- Underlying nonempty list `head :: tail` of `freeSemigroupOfFn f hn` is `List.ofFn f`. -/
theorem freeSemigroupOfFn_head_cons_tail {α : Type*} {n : ℕ} (f : Fin n → α) (hn : 1 ≤ n) :
    (freeSemigroupOfFn f hn).head :: (freeSemigroupOfFn f hn).tail = List.ofFn f := by
  induction n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ d ih =>
    cases d with
    | zero => simp [List.ofFn_succ]
    | succ m =>
      rw [freeSemigroupOfFn_succ, FreeSemigroup.head_mul, FreeSemigroup.tail_mul,
        FreeSemigroup.of_head, FreeSemigroup.of_tail, List.nil_append,
        ih (fun i : Fin (m + 1) ↦ f i.succ) (Nat.succ_pos m), ← List.ofFn_succ]

/-- Semigroup product `s 0 * s 1 * ⋯ * s (n - 1)` of a nonempty `Fin n`-indexed tuple. -/
def semigroupFinProd {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S) (hn : 1 ≤ n) : S :=
  FreeSemigroup.lift id (freeSemigroupOfFn s hn)

theorem semigroupFinProd_def {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S) (hn : 1 ≤ n) :
    semigroupFinProd s hn = FreeSemigroup.lift id (freeSemigroupOfFn s hn) := by
  rw [semigroupFinProd]
@[simp, grind =] theorem semigroupFinProd_one {S : Type*} [Semigroup S] (s : Fin 1 → S) :
    semigroupFinProd s le_rfl = s 0 := by simp [semigroupFinProd_def]
@[simp, grind =] theorem semigroupFinProd_succ {S : Type*} [Semigroup S] {m : ℕ}
    (s : Fin (m + 2) → S) (hn : 1 ≤ m + 2) :
    semigroupFinProd s hn =
      s 0 * semigroupFinProd (fun i : Fin (m + 1) ↦ s i.succ) (Nat.succ_pos m) := by
  simp [semigroupFinProd_def]
theorem semigroupFinProd_two {S : Type*} [Semigroup S] (s : Fin 2 → S) :
    semigroupFinProd s (by omega) = s 0 * s 1 := by simp

private theorem foldGlue_congr_seq {k l : ℕ} {U : Type*}
    {F₁ F₂ : Fin l → SubInterfaceGraph k U} (hF : F₁ = F₂)
    {hn₁ hn₂ : 1 ≤ l} {hc₁ : IsCompatibleSeq F₁} {hc₂ : IsCompatibleSeq F₂} :
    foldGlue F₁ hn₁ hc₁ = foldGlue F₂ hn₂ hc₂ := by subst hF; rfl

/-- Iterated gluing `foldGlue` of a compatible sequence of finite ambient `k`-interface graphs has
`isoClass` equal to the semigroup product of the individual `isoClass`es in `InterfaceClass k`. -/
theorem foldGlue_isoClass {k : ℕ} {U : Type*} [Finite U] {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) :
    (foldGlue 𝔾 hn hcomp).toInterfaceGraph.isoClass =
      semigroupFinProd (fun i ↦ (𝔾 i).toInterfaceGraph.isoClass) hn := by
  induction n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ d ih =>
    cases d with
    | zero => rw [foldGlue_one 𝔾 hcomp, semigroupFinProd_one]
    | succ m =>
      rw [← foldGlue_split 𝔾 hn hcomp 1 le_rfl (by omega),
        ← InterfaceClass.mul_eq_of_compatible, semigroupFinProd_succ]
      congr 1
      · rw [foldGlue_one]; rfl
      · have hsl : SubInterfaceGraph.slice 𝔾 1 (m + 2 - 1) (by omega) =
            fun i : Fin (m + 1) ↦ 𝔾 i.succ := by
          funext i; rw [SubInterfaceGraph.slice_apply]
          congr 1; exact Fin.ext (Nat.add_comm 1 i.1)
        rw [foldGlue_congr_seq hsl (hn₂ := Nat.succ_pos m)
          (hc₂ := hsl ▸ hcomp.slice 1 (m + 2 - 1) (by omega))]
        exact ih (fun i : Fin (m + 1) ↦ 𝔾 i.succ) (Nat.succ_pos m) _

/-- If `𝔾 : Fin n → SubInterfaceGraph k U` (`1 ≤ n`) is a compatible sequence of finite ambient
representatives of `I : Fin n → InterfaceClass k`, then `foldGlue 𝔾` represents the semigroup
product `semigroupFinProd I hn` in `InterfaceClass k`. -/
theorem foldGlue_represents {k : ℕ} {U : Type*} [Finite U] {n : ℕ}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {I : Fin n → InterfaceClass k}
    (hrep : ∀ i : Fin n, (𝔾 i).toInterfaceGraph.Represents (I i)) :
    (foldGlue 𝔾 hn hcomp).toInterfaceGraph.Represents (semigroupFinProd I hn) := by
  rw [InterfaceGraph.represents_iff, foldGlue_isoClass 𝔾 hn hcomp]
  congr 1; funext i; exact InterfaceGraph.represents_iff.mp (hrep i)

end Papers.arxiv_2602_24270
