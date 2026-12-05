module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elie Feinsilber, "Regular Graphs Without
   Isomorphic Bisections", arXiv:2610.35274, https://arxiv.org/abs/2610.35274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Isomorphic Bisections and Triangle-Vertex Sets

This module defines isomorphic bisections (`IsomorphicBisection`), bisectable graphs
(`IsBisectable`), and the triangle-participating vertex set `triangleVertices` (`\tau`) used
throughout the formalization of Elie Feinsilber's *Regular Graphs Without Isomorphic Bisections*
(`arXiv:2610.35274`).

## Main declarations

* `Papers.«arxiv-2610.35274».IsomorphicBisection`: a bipartition `A ⊔ B` of the vertex set with
  an isomorphism `G.induce A ≃g G.induce B`.
* `Papers.«arxiv-2610.35274».IsBisectable`: predicate stating that `G` admits an isomorphic
  bisection, together with `isBisectable_def`, `isBisectable_iff`, `IsBisectable.even_card`, and
  `Iso.isBisectable_iff`.
* `Papers.«arxiv-2610.35274».triangleVertices`: the subset `\tau(S)` of vertices in `S` belonging
  to a triangle in `G[S]`, with invariance under triangles-in-`W` restriction and bisections.
* Sanity benchmarks: `isBisectable_top_fin_two`, `not_isBisectable_top_fin_three`, and
  `isBisectable_cycleGraph_four`.

## Source correspondence

Corresponds to `main.tex`:
* Introduction (L49): `IsomorphicBisection`, `IsBisectable`.
* Proof of `lem:gadget` (L78-79, L85-86, L113-114): `triangleVertices`,
  `triangleVertices_inter_eq_of_triangles_subset`,
  `IsomorphicBisection.ncard_triangleVertices_eq`,
  `IsomorphicBisection.exists_cycleGraph_four_embedding_snd`.
-/

@[expose] public section

namespace Papers.arxiv_2610_35274

open SimpleGraph

section Bisection

/-- An **isomorphic bisection** of a simple graph `G` is a bipartition `fst ⊔ snd = Set.univ`
(`IsCompl fst snd`) together with a graph isomorphism between the induced subgraphs `G.induce fst`
and `G.induce snd`. -/
structure IsomorphicBisection {V : Type*} (G : SimpleGraph V) where
  /-- First part of the vertex bipartition. -/
  fst : Set V
  /-- Second part of the vertex bipartition. -/
  snd : Set V
  /-- The two parts are complementary subsets of the vertex set. -/
  isCompl : IsCompl fst snd
  /-- Graph isomorphism between the subgraphs induced by `fst` and `snd`. -/
  iso : G.induce fst ≃g G.induce snd

namespace IsomorphicBisection

variable {V : Type*} {G : SimpleGraph V}

/-- The first and second parts of an isomorphic bisection are disjoint. -/
theorem disjoint (b : IsomorphicBisection G) : Disjoint b.fst b.snd :=
  b.isCompl.disjoint

/-- The union of the two parts of an isomorphic bisection is the whole vertex set. -/
theorem union_eq_univ (b : IsomorphicBisection G) : b.fst ∪ b.snd = Set.univ :=
  b.isCompl.sup_eq_top

/-- Membership in the second part of an isomorphic bisection is equivalent to non-membership in the
first part. -/
theorem mem_snd_iff_notMem_fst (b : IsomorphicBisection G) {v : V} :
    v ∈ b.snd ↔ v ∉ b.fst := by
  constructor
  · intro hv hfst
    exact Set.disjoint_left.mp b.disjoint hfst hv
  · intro hnot
    have hmem : v ∈ b.fst ∪ b.snd := by
      rw [b.union_eq_univ]
      trivial
    exact hmem.resolve_left hnot

/-- Swapping the two parts and inverting the isomorphism yields another isomorphic bisection. -/
def symm (b : IsomorphicBisection G) : IsomorphicBisection G where
  fst := b.snd
  snd := b.fst
  isCompl := b.isCompl.symm
  iso := b.iso.symm

@[simp]
theorem symm_fst (b : IsomorphicBisection G) : b.symm.fst = b.snd := rfl

@[simp]
theorem symm_snd (b : IsomorphicBisection G) : b.symm.snd = b.fst := rfl

/-- The two parts of an isomorphic bisection have equal cardinalities (`Set.ncard`). -/
theorem ncard_fst_eq_snd (b : IsomorphicBisection G) : b.fst.ncard = b.snd.ncard := by
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr b.iso.toEquiv

/-- In a finite graph, an isomorphic bisection splits the vertex set into two halves of equal
cardinality, so the vertex count is even. -/
theorem even_card [Fintype V] (b : IsomorphicBisection G) : Even (Fintype.card V) := by
  classical
  have hunion : b.fst.ncard + b.snd.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq b.disjoint (Set.toFinite b.fst) (Set.toFinite b.snd),
      b.union_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨b.snd.ncard, ?_⟩
  rw [← hunion, b.ncard_fst_eq_snd]

/-- Transport an isomorphic bisection along a graph isomorphism `e : G ≃g H`. -/
def map {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (b : IsomorphicBisection G) :
    IsomorphicBisection H where
  fst := e '' b.fst
  snd := e '' b.snd
  isCompl := by
    constructor
    · rw [Set.disjoint_iff]
      rintro w ⟨⟨u, hu, rfl⟩, ⟨v, hv, heq⟩⟩
      have huv : u = v := e.injective heq.symm
      subst huv
      exact Set.disjoint_left.mp b.disjoint hu hv
    · rw [codisjoint_iff, ← Set.image_union, b.union_eq_univ,
        Set.image_univ, EquivLike.range_eq_univ e]
      rfl
  iso := by
    have h1 : G.induce b.fst ≃g H.induce (e '' b.fst) :=
      e.induce (e.injective.injOn.bijOn_image)
    have h2 : G.induce b.snd ≃g H.induce (e '' b.snd) :=
      e.induce (e.injective.injOn.bijOn_image)
    exact (h1.symm.trans b.iso).trans h2

end IsomorphicBisection

/-- A simple graph `G` is **bisectable** if it admits an isomorphic bisection `(A, B, φ)`,
i.e., `IsCompl A B` and `Nonempty (G.induce A ≃g G.induce B)`. -/
def IsBisectable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsCompl A B ∧ Nonempty (G.induce A ≃g G.induce B)

/-- Definitional expansion of `IsBisectable`. -/
theorem isBisectable_def {V : Type*} (G : SimpleGraph V) :
    IsBisectable G = ∃ A B : Set V, IsCompl A B ∧ Nonempty (G.induce A ≃g G.induce B) :=
  rfl

/-- Characterization of `IsBisectable` by existence of complementary induced-isomorphic parts. -/
theorem isBisectable_iff {V : Type*} (G : SimpleGraph V) :
    IsBisectable G ↔ ∃ A B : Set V, IsCompl A B ∧ Nonempty (G.induce A ≃g G.induce B) :=
  Iff.rfl

/-- A graph is bisectable if and only if `IsomorphicBisection G` is nonempty. -/
theorem isBisectable_iff_nonempty_isomorphicBisection {V : Type*} (G : SimpleGraph V) :
    IsBisectable G ↔ Nonempty (IsomorphicBisection G) := by
  constructor
  · rintro ⟨A, B, hcomp, ⟨φ⟩⟩
    exact ⟨⟨A, B, hcomp, φ⟩⟩
  · rintro ⟨b⟩
    exact ⟨b.fst, b.snd, b.isCompl, ⟨b.iso⟩⟩

/-- Every finite bisectable graph has an even number of vertices. -/
theorem IsBisectable.even_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsBisectable G) : Even (Fintype.card V) := by
  obtain ⟨b⟩ := (isBisectable_iff_nonempty_isomorphicBisection G).mp h
  exact b.even_card

/-- Bisectability transfers forward along a graph isomorphism. -/
theorem IsBisectable.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsBisectable G) : IsBisectable H := by
  obtain ⟨b⟩ := (isBisectable_iff_nonempty_isomorphicBisection G).mp h
  exact (isBisectable_iff_nonempty_isomorphicBisection H).mpr ⟨b.map e⟩

/-- Bisectability is invariant under graph isomorphism. -/
theorem Iso.isBisectable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsBisectable G ↔ IsBisectable H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end Bisection

section TriangleVertices

/-- Given a simple graph `G` and vertex subset `S : Set V`, `triangleVertices G S` (written
`\tau(S)` in the paper) is the set of vertices in `S` that belong to at least one triangle
contained in `G[S]`. -/
def triangleVertices {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v ∈ S | ∃ x ∈ S, ∃ y ∈ S, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v}

/-- Definitional expansion of `triangleVertices`. -/
theorem triangleVertices_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    triangleVertices G S = {v ∈ S | ∃ x ∈ S, ∃ y ∈ S, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v} :=
  rfl

/-- Membership characterization for `triangleVertices G S`. -/
@[simp, grind =]
theorem mem_triangleVertices_iff {V : Type*} {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ triangleVertices G S ↔
      v ∈ S ∧ ∃ x ∈ S, ∃ y ∈ S, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v :=
  Iff.rfl

/-- Every vertex in `triangleVertices G S` belongs to `S`. -/
theorem triangleVertices_subset {V : Type*} (G : SimpleGraph V) (S : Set V) :
    triangleVertices G S ⊆ S :=
  fun _ hv ↦ hv.1

/-- Monotonicity of `triangleVertices` in the vertex subset. -/
theorem triangleVertices_mono {V : Type*} (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) :
    triangleVertices G S ⊆ triangleVertices G T := by
  rintro v ⟨hv, x, hx, y, hy, h1, h2, h3⟩
  exact ⟨h hv, x, h hx, y, h hy, h1, h2, h3⟩

/-- If `S` has cardinality at most `2`, then `triangleVertices G S` is empty. -/
theorem triangleVertices_eq_empty_of_ncard_le_two {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hfin : S.Finite) (hcard : S.ncard ≤ 2) : triangleVertices G S = ∅ := by
  ext v
  simp only [mem_triangleVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hv ⟨x, hx, y, hy, hvx, hxy, hyv⟩
  have hsub : ({v, x, y} : Set V) ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hle : ({v, x, y} : Set V).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hfin
  have h3 : ({v, x, y} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair hxy.ne]
    intro hmem
    rcases hmem with rfl | rfl
    · exact hvx.ne rfl
    · exact hyv.ne rfl
  omega

/-- If every triangle of `G` lies in `W`, then `\tau(S) = \tau(S \cap W)`. -/
theorem triangleVertices_inter_eq_of_triangles_subset {V : Type*} {G : SimpleGraph V}
    {W S : Set V}
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → a ∈ W ∧ b ∈ W ∧ c ∈ W) :
    triangleVertices G (S ∩ W) = triangleVertices G S := by
  refine Set.Subset.antisymm (triangleVertices_mono G Set.inter_subset_left) ?_
  rintro v ⟨hv, x, hx, y, hy, hvx, hxy, hyv⟩
  obtain ⟨hvW, hxW, hyW⟩ := htri v x y hvx hxy hyv
  exact ⟨⟨hv, hvW⟩, x, ⟨hx, hxW⟩, y, ⟨hy, hyW⟩, hvx, hxy, hyv⟩

/-- Triangle-vertex sets are preserved by graph isomorphisms between induced subgraphs. -/
theorem IsomorphicBisection.ncard_triangleVertices_eq {V : Type*}
    {G : SimpleGraph V} (b : IsomorphicBisection G) :
    (triangleVertices G b.fst).ncard = (triangleVertices G b.snd).ncard := by
  refine Set.ncard_congr (fun v hv ↦ ((b.iso ⟨v, hv.1⟩ : b.snd) : V))
    (fun v hv ↦ ?_) (fun u v hu hv heq ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨hvF, x, hx, y, hy, hvx, hxy, hyv⟩ := hv
    refine ⟨(b.iso ⟨v, hvF⟩).prop, (b.iso ⟨x, hx⟩ : V), (b.iso ⟨x, hx⟩).prop,
      (b.iso ⟨y, hy⟩ : V), (b.iso ⟨y, hy⟩).prop, ?_, ?_, ?_⟩
    · exact (b.iso.map_adj_iff (v := ⟨v, hvF⟩) (w := ⟨x, hx⟩)).mpr hvx
    · exact (b.iso.map_adj_iff (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)).mpr hxy
    · exact (b.iso.map_adj_iff (v := ⟨y, hy⟩) (w := ⟨v, hvF⟩)).mpr hyv
  · exact congrArg Subtype.val (b.iso.injective (Subtype.ext heq))
  · obtain ⟨hwS, x, hx, y, hy, hwx, hxy, hyw⟩ := hw
    refine ⟨(b.iso.symm ⟨w, hwS⟩ : V), ?_, Subtype.ext_iff.mp (b.iso.apply_symm_apply ⟨w, hwS⟩)⟩
    refine ⟨(b.iso.symm ⟨w, hwS⟩).prop, (b.iso.symm ⟨x, hx⟩ : V), (b.iso.symm ⟨x, hx⟩).prop,
      (b.iso.symm ⟨y, hy⟩ : V), (b.iso.symm ⟨y, hy⟩).prop, ?_, ?_, ?_⟩
    · exact (b.iso.symm.map_adj_iff (v := ⟨w, hwS⟩) (w := ⟨x, hx⟩)).mpr hwx
    · exact (b.iso.symm.map_adj_iff (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)).mpr hxy
    · exact (b.iso.symm.map_adj_iff (v := ⟨y, hy⟩) (w := ⟨w, hwS⟩)).mpr hyw

/-- An induced `4`-cycle contained in the first part of an isomorphic bisection maps to an induced
`4`-cycle contained in the second part. -/
theorem IsomorphicBisection.exists_cycleGraph_four_embedding_snd {V : Type*}
    {G : SimpleGraph V} (b : IsomorphicBisection G)
    (f : cycleGraph 4 ↪g G) (hf : Set.range f ⊆ b.fst) :
    ∃ g : cycleGraph 4 ↪g G, Set.range g ⊆ b.snd := by
  let fA : cycleGraph 4 ↪g G.induce b.fst :=
    ⟨⟨fun i ↦ ⟨f i, hf ⟨i, rfl⟩⟩, fun {i j} hij ↦ f.injective (congrArg Subtype.val hij)⟩,
      fun {i j} ↦ f.map_rel_iff⟩
  let g : cycleGraph 4 ↪g G := (SimpleGraph.Embedding.induce b.snd).comp (b.iso.toEmbedding.comp fA)
  refine ⟨g, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (b.iso (fA i)).prop

end TriangleVertices

section Benchmarks

/-- Positive sanity check: `K₂` (`completeGraph (Fin 2)`) is bisectable. -/
theorem isBisectable_top_fin_two : IsBisectable (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨{0}, {1}, ?_, ⟨⟨⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ ⟨0, rfl⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · constructor
    · rw [Set.disjoint_singleton]
      decide
    · rw [codisjoint_iff]
      ext x
      fin_cases x <;> simp
  · rintro ⟨x, hx⟩
    simp only [Set.mem_singleton_iff] at hx
    exact Subtype.ext hx.symm
  · rintro ⟨x, hx⟩
    simp only [Set.mem_singleton_iff] at hx
    exact Subtype.ext hx.symm
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Set.mem_singleton_iff] at hx hy
    subst hx hy
    simp

/-- Negative sanity check: `K₃` has odd order and is therefore not bisectable. -/
theorem not_isBisectable_top_fin_three : ¬ IsBisectable (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  have heven := h.even_card
  rw [Fintype.card_fin] at heven
  exact (by decide : ¬ Even 3) heven

/-- Positive sanity check: the `4`-cycle `cycleGraph 4` is bisectable. -/
theorem isBisectable_cycleGraph_four : IsBisectable (cycleGraph 4) := by
  refine ⟨{0, 1}, {2, 3}, ?_, ?_⟩
  · constructor
    · rw [Set.disjoint_iff]
      rintro x ⟨hx, hy⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      fin_cases x <;> simp_all
    · rw [codisjoint_iff]
      ext x
      fin_cases x <;> simp
  · refine ⟨⟨⟨fun x ↦ if x.1 = 0 then ⟨2, by simp⟩ else ⟨3, by simp⟩,
      fun y ↦ if y.1 = 2 then ⟨0, by simp⟩ else ⟨1, by simp⟩, ?_, ?_⟩, ?_⟩⟩
    · rintro ⟨x, hx⟩
      rcases hx with rfl | rfl <;> simp
    · rintro ⟨y, hy⟩
      rcases hy with rfl | rfl <;> simp
    · rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

end Benchmarks

end Papers.arxiv_2610_35274
