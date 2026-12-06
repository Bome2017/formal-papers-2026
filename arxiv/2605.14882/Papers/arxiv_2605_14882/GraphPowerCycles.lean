module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.GraphPower
public import Papers.arxiv_2605_14882.BergeCycles

import Mathlib.Data.Fintype.Card

/-!
# Degrees, Berge Cycle Bijections, and Graph-Power Characterization

This module formalizes vertex degrees in `graphPower k G`, the bijection between Berge cycles of
`G` and `graphPower k G`, and the characterization `exists_graphPower_iso_of_degree_one_ge` of
connected linear `k`-graphs whose hyperedges each contain at least `k - 2` vertices of degree `1`,
in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `degree_graphPower_inl`, `degree_graphPower_inr`, `le_ncard_degree_eq_one_of_mem_graphPower`,
  `exists_two_mem_edges_of_mem_isCycle_vertices`, `two_le_degree_of_mem_isCycle_vertices`.
- `Iso.isCycle_walkMap_iff`, `isoCycleWalkEquiv`, `walkToGraphPower`,
  `graphPowerCycleWalkEquiv`, `isoGraphPowerCycleWalkEquiv`, `isCycleEdgeSet_graphPower_iff`,
  `ncard_inter_sUnion_graphPowerEdge_le_one_iff`, `exists_graphPower_iso_of_degree_one_ge`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 4: the `k`-th power characterization in the proof of
  Theorem 4.9 (lines 1664–1668).

## Formalization notes

None.
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section DegreesWalksAndCharacterization

variable {V V₁ V₂ : Type*}

/-- Every original vertex `Sum.inl v` has the same degree in `graphPower k G` as `v` has in `G`. -/
@[simp] theorem degree_graphPower_inl (k : ℕ) (G : Hypergraph V) (v : V) :
    (graphPower k G).degree (Sum.inl v) = G.degree v := by
  have heq : (graphPower k G).incEdges (Sum.inl v) = graphPowerEdge k '' G.incEdges v := by
    ext f; constructor
    · intro hf; obtain ⟨hfE, hv⟩ := mem_incEdges_iff.mp hf
      obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hfE
      exact ⟨e, ⟨he, mem_graphPowerEdge_inl.mp hv⟩, rfl⟩
    · rintro ⟨e, ⟨he, hv⟩, rfl⟩
      exact ⟨mem_graphPower_edgeSet_iff.mpr ⟨e, he, rfl⟩, mem_graphPowerEdge_inl.mpr hv⟩
  rw [degree_def, degree_def, heq, Set.ncard_image_of_injective _ (graphPowerEdge_injective k)]

/-- Every adjoined vertex `Sum.inr (e, i)` (`e ∈ E(G)`) has degree `1` in `graphPower k G`. -/
@[simp] theorem degree_graphPower_inr {k : ℕ} {G : Hypergraph V} {e : Set V} (he : e ∈ E(G))
    (i : Fin (k - 2)) : (graphPower k G).degree (Sum.inr (e, i)) = 1 := by
  have heq : (graphPower k G).incEdges (Sum.inr (e, i)) = {graphPowerEdge k e} := by
    ext f; rw [Set.mem_singleton_iff]; constructor
    · intro hf; obtain ⟨hfE, hm⟩ := mem_incEdges_iff.mp hf
      obtain ⟨_, _, rfl⟩ := mem_graphPower_edgeSet_iff.mp hfE
      exact congrArg (graphPowerEdge k) (mem_graphPowerEdge_inr.mp hm).symm
    · rintro rfl
      exact ⟨mem_graphPower_edgeSet_iff.mpr ⟨e, he, rfl⟩, mem_graphPowerEdge_inr.mpr rfl⟩
  rw [degree_def, heq, Set.ncard_singleton]

private lemma finite_and_ncard_inr_fiber' (k : ℕ) (e : Set V) :
    {p : V ⊕ (Set V × Fin (k - 2)) | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}.Finite ∧
      {p : V ⊕ (Set V × Fin (k - 2)) | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}.ncard = k - 2 := by
  let g : Fin (k - 2) → V ⊕ (Set V × Fin (k - 2)) := fun i ↦ Sum.inr (e, i)
  have hg : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj (Sum.inr_injective h)).2
  have heq : {p | ∃ i : Fin (k - 2), p = Sum.inr (e, i)} = g '' Set.univ := by
    ext p; simp [g, eq_comm]
  rw [heq]; exact ⟨Set.finite_univ.image g,
    (Set.ncard_image_of_injective Set.univ hg).trans (by simp [Set.ncard_univ])⟩

/-- Every hyperedge of `graphPower k G` (`2 ≤ k`, `IsKGraph 2 G`) contains at least `k - 2`
vertices of degree `1`. -/
theorem le_ncard_degree_eq_one_of_mem_graphPower {k : ℕ} {G : Hypergraph V} (hk : 2 ≤ k)
    (hG : IsKGraph 2 G) {f : Set (V ⊕ (Set V × Fin (k - 2)))} (hf : f ∈ E(graphPower k G)) :
    k - 2 ≤ {p ∈ f | (graphPower k G).degree p = 1}.ncard := by
  obtain ⟨e, he, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf
  have hf_fin := ((hG.graphPower hk).isUniform _ (mem_graphPower_edgeSet_iff.mpr ⟨e, he, rfl⟩)).1
  have hsub : {p : V ⊕ (Set V × Fin (k - 2)) | ∃ i : Fin (k - 2), p = Sum.inr (e, i)} ⊆
      {p ∈ graphPowerEdge k e | (graphPower k G).degree p = 1} := by
    rintro _ ⟨i, rfl⟩; exact ⟨mem_graphPowerEdge_inr.mpr rfl, degree_graphPower_inr he i⟩
  calc k - 2
      = {p : V ⊕ (Set V × Fin (k - 2)) | ∃ i : Fin (k - 2), p = Sum.inr (e, i)}.ncard :=
        (finite_and_ncard_inr_fiber' k e).2.symm
    _ ≤ {p ∈ graphPowerEdge k e | (graphPower k G).degree p = 1}.ncard :=
        Set.ncard_le_ncard hsub (hf_fin.subset fun _ h ↦ h.1)

private lemma exists_end_mem_edges_of_length_pos {H : Hypergraph V} :
    ∀ {a b : V} (w : H.Walk a b), 1 ≤ w.length → ∃ f ∈ w.edges, b ∈ f
  | _, _, .nil _, h => absurd h (by simp)
  | _, _, .cons f _ _ hv _ p, _ => by
    cases p with
    | nil _ => exact ⟨f, by simp, hv⟩
    | cons f' hf' hv' hc' hne' q =>
      obtain ⟨g, hg, hbg⟩ :=
        exists_end_mem_edges_of_length_pos (Walk.cons f' hf' hv' hc' hne' q) (by simp)
      exact ⟨g, List.mem_cons_of_mem _ hg, hbg⟩

private lemma exists_two_edges_of_internal_vertex {H : Hypergraph V} :
    ∀ {a b : V} (w : H.Walk a b), w.edges.Nodup → ∀ {x : V}, x ∈ w.vertices → x ≠ a → x ≠ b →
      ∃ f₁ ∈ w.edges, ∃ f₂ ∈ w.edges, f₁ ≠ f₂ ∧ x ∈ f₁ ∧ x ∈ f₂
  | _, _, .nil _, _, _, hx, hxa, _ => by
    rw [Walk.vertices_nil, List.mem_singleton] at hx; exact (hxa hx).elim
  | _, _, @Walk.cons _ _ _ v _ f _ _ hv _ p, hnd, x, hx, hxa, hxb => by
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxp
    · exact (hxa rfl).elim
    · by_cases hxv : x = v
      · subst hxv; cases p with
        | nil _ => exact (hxb rfl).elim
        | cons f' _ hx' _ _ _ =>
          exact ⟨f, by simp, f', by simp, fun heq ↦ hnd.1 (by subst heq; simp), hv, hx'⟩
      · obtain ⟨f₁, hf₁, f₂, hf₂, hne, hx₁, hx₂⟩ :=
          exists_two_edges_of_internal_vertex p hnd.2 hxp hxv hxb
        exact ⟨f₁, List.mem_cons_of_mem _ hf₁, f₂, List.mem_cons_of_mem _ hf₂, hne, hx₁, hx₂⟩

/-- Every basic vertex of a Berge cycle lies in two distinct hyperedges of the cycle. -/
theorem exists_two_mem_edges_of_mem_isCycle_vertices {H : Hypergraph V} {u : V} {w : H.Walk u u}
    (hw : w.IsCycle) {x : V} (hx : x ∈ w.vertices) :
    ∃ f₁ ∈ w.edges, ∃ f₂ ∈ w.edges, f₁ ≠ f₂ ∧ x ∈ f₁ ∧ x ∈ f₂ := by
  obtain ⟨hlen, _, hnd⟩ := Walk.isCycle_iff.mp hw
  by_cases hxu : x = u
  · subst hxu; cases w with
    | nil _ => simp at hlen
    | cons f₁ _ hx₁ _ _ p =>
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      obtain ⟨f₂, hf₂, hx₂⟩ := exists_end_mem_edges_of_length_pos p (by simp at hlen; omega)
      exact ⟨f₁, by simp, f₂, List.mem_cons_of_mem _ hf₂, fun h ↦ hnd.1 (h ▸ hf₂), hx₁, hx₂⟩
  · exact exists_two_edges_of_internal_vertex w hnd hx hxu hxu

/-- In a finite-vertex hypergraph, every basic vertex of a Berge cycle has degree at least `2`. -/
theorem two_le_degree_of_mem_isCycle_vertices {H : Hypergraph V} (hV : V(H).Finite) {u : V}
    {w : H.Walk u u} (hw : w.IsCycle) {x : V} (hx : x ∈ w.vertices) : 2 ≤ H.degree x := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hne, hx₁, hx₂⟩ := exists_two_mem_edges_of_mem_isCycle_vertices hw hx
  have hsub : ({f₁, f₂} : Set (Set V)) ⊆ H.incEdges x :=
    Set.insert_subset ⟨w.mem_edgeSet_of_mem_edges hf₁, hx₁⟩
      (Set.singleton_subset_iff.mpr ⟨w.mem_edgeSet_of_mem_edges hf₂, hx₂⟩)
  rw [degree_def, ← Set.ncard_pair hne]; exact Set.ncard_le_ncard hsub (H.finite_incEdges hV x)

private lemma walk_nil_heq {H : Hypergraph V} {u₁ u₂ : V} {hu₁ : u₁ ∈ V(H)} {hu₂ : u₂ ∈ V(H)}
    (hu : u₁ = u₂) : (Walk.nil hu₁ : H.Walk u₁ u₁) ≍ (Walk.nil hu₂ : H.Walk u₂ u₂) := by
  subst hu; rfl
private lemma walk_cons_heq {H : Hypergraph V} {u₁ v₁ w₁ u₂ v₂ w₂ : V} {e₁ e₂ : Set V}
    {he₁ : e₁ ∈ E(H)} {hu₁ : u₁ ∈ e₁} {hv₁ : v₁ ∈ e₁} {hne₁ : u₁ ≠ v₁} {p₁ : H.Walk v₁ w₁}
    {he₂ : e₂ ∈ E(H)} {hu₂ : u₂ ∈ e₂} {hv₂ : v₂ ∈ e₂} {hne₂ : u₂ ≠ v₂} {p₂ : H.Walk v₂ w₂}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂) (he : e₁ = e₂) (hp : p₁ ≍ p₂) :
    Walk.cons e₁ he₁ hu₁ hv₁ hne₁ p₁ ≍ Walk.cons e₂ he₂ hu₂ hv₂ hne₂ p₂ := by
  subst hu hv hw he; cases eq_of_heq hp; rfl
private lemma isCycle_of_heq {H : Hypergraph V} {u₁ u₂ : V} {w₁ : H.Walk u₁ u₁} {w₂ : H.Walk u₂ u₂}
    (hu : u₁ = u₂) (hw : w₁ ≍ w₂) (hc : w₂.IsCycle) : w₁.IsCycle := by
  subst hu; cases eq_of_heq hw; exact hc
private lemma sigma_cycle_eq {H : Hypergraph V}
    {x y : Σ u : V, {w : H.Walk u u // w.IsCycle}} (hu : x.1 = y.1) (hw : x.2.1 ≍ y.2.1) : x = y :=
  by rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩
     dsimp at hu hw; subst hu; cases eq_of_heq hw; rfl

private lemma walkMap_symm_walkMap_heq {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    ∀ {u v : V₁} (w : G.Walk u v), φ.symm.walkMap (φ.walkMap w) ≍ w
  | u, _, .nil hu => walk_nil_heq (congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨u, hu⟩))
  | u, w_end, .cons _ he hu _ _ p =>
    walk_cons_heq
      (congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨u, G.mem_vertexSet_of_mem_edgeSet he hu⟩))
      (congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨_, p.start_mem⟩))
      (congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨w_end, p.end_mem⟩))
      (Hypergraph.mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he))
      (walkMap_symm_walkMap_heq φ p)

private lemma edges_walkMap {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    ∀ {u v : V₁} (w : G.Walk u v), (φ.walkMap w).edges = w.edges.map φ.mapSet
  | _, _, .nil _ => rfl
  | _, _, .cons e _ _ _ _ p => by
    change Hypergraph.mapSet φ.toEquiv e :: (φ.walkMap p).edges = _
    rw [← Iso.mapSet_def, edges_walkMap φ p]; rfl

/-- Hypergraph isomorphisms preserve and reflect Berge cycles along `Iso.walkMap`. -/
theorem Iso.isCycle_walkMap_iff {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H)
    {u : V₁} {w : G.Walk u u} : (φ.walkMap w).IsCycle ↔ w.IsCycle :=
  ⟨fun h ↦ isCycle_of_heq
      (congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨u, w.start_mem⟩)).symm
      (walkMap_symm_walkMap_heq φ w).symm (Iso.isCycle_walkMap φ.symm h),
    Iso.isCycle_walkMap φ⟩

/-- Explicit bijection between rooted Berge cycles induced by a hypergraph isomorphism `φ`. -/
@[nolint defsWithUnderscore]
def isoCycleWalkEquiv {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    (Σ u : V₁, {w : G.Walk u u // w.IsCycle}) ≃ (Σ v : V₂, {w : H.Walk v v // w.IsCycle}) where
  toFun c :=
    ⟨(φ.toEquiv ⟨c.1, c.2.1.start_mem⟩).1, φ.walkMap c.2.1, Iso.isCycle_walkMap φ c.2.2⟩
  invFun c :=
    ⟨(φ.symm.toEquiv ⟨c.1, c.2.1.start_mem⟩).1, φ.symm.walkMap c.2.1,
      Iso.isCycle_walkMap φ.symm c.2.2⟩
  left_inv c := sigma_cycle_eq
    (congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨c.1, c.2.1.start_mem⟩))
    (walkMap_symm_walkMap_heq φ c.2.1)
  right_inv c := sigma_cycle_eq
    (congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨c.1, c.2.1.start_mem⟩))
    (walkMap_symm_walkMap_heq φ.symm c.2.1)

@[simp] theorem isoCycleWalkEquiv_length {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H)
    (c : Σ u : V₁, {w : G.Walk u u // w.IsCycle}) :
    (isoCycleWalkEquiv φ c).2.1.length = c.2.1.length := φ.length_walkMap c.2.1
theorem isoCycleWalkEquiv_edges {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H)
    (c : Σ u : V₁, {w : G.Walk u u // w.IsCycle}) :
    (isoCycleWalkEquiv φ c).2.1.edges = c.2.1.edges.map φ.mapSet := edges_walkMap φ c.2.1

/-- Canonical lift of any Berge walk in `G` to a Berge walk in `graphPower k G` along `Sum.inl`. -/
@[nolint defsWithUnderscore]
def walkToGraphPower (k : ℕ) {G : Hypergraph V} :
    ∀ {u v : V}, G.Walk u v → (graphPower k G).Walk (Sum.inl u) (Sum.inl v)
  | _, _, .nil hu => Walk.nil (mem_graphPower_vertexSet_inl.mpr hu)
  | _, _, .cons e he hu hv hne p =>
    Walk.cons (graphPowerEdge k e) (mem_graphPower_edgeSet_iff.mpr ⟨e, he, rfl⟩)
      (mem_graphPowerEdge_inl.mpr hu) (mem_graphPowerEdge_inl.mpr hv)
      (Sum.inl_injective.ne hne) (walkToGraphPower k p)

@[simp] theorem length_walkToGraphPower (k : ℕ) {G : Hypergraph V} :
    ∀ {u v : V} (w : G.Walk u v), (walkToGraphPower k w).length = w.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ _ _ p => congrArg (· + 1) (length_walkToGraphPower k p)
@[simp] theorem vertices_walkToGraphPower (k : ℕ) {G : Hypergraph V} :
    ∀ {u v : V} (w : G.Walk u v), (walkToGraphPower k w).vertices = w.vertices.map Sum.inl
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ _ _ p => congrArg (Sum.inl _ :: ·) (vertices_walkToGraphPower k p)
@[simp] theorem edges_walkToGraphPower (k : ℕ) {G : Hypergraph V} :
    ∀ {u v : V} (w : G.Walk u v), (walkToGraphPower k w).edges = w.edges.map (graphPowerEdge k)
  | _, _, .nil _ => rfl
  | _, _, .cons e _ _ _ _ p => congrArg (graphPowerEdge k e :: ·) (edges_walkToGraphPower k p)
@[simp] theorem isPath_walkToGraphPower_iff {k : ℕ} {G : Hypergraph V} {u v : V} {w : G.Walk u v} :
    (walkToGraphPower k w).IsPath ↔ w.IsPath := by
  rw [Walk.isPath_iff, Walk.isPath_iff, vertices_walkToGraphPower, edges_walkToGraphPower,
    List.nodup_map_iff Sum.inl_injective, List.nodup_map_iff (graphPowerEdge_injective k)]
theorem isCycle_walkToGraphPower_iff {k : ℕ} {G : Hypergraph V} {u : V} {w : G.Walk u u} :
    (walkToGraphPower k w).IsCycle ↔ w.IsCycle := by
  rw [Walk.isCycle_iff, Walk.isCycle_iff, length_walkToGraphPower, vertices_walkToGraphPower,
    edges_walkToGraphPower, ← List.map_tail, List.nodup_map_iff Sum.inl_injective,
    List.nodup_map_iff (graphPowerEdge_injective k)]

private def getInl {α β : Type*} : ∀ (z : α ⊕ β), z.isLeft = true → α
  | Sum.inl x, _ => x
  | Sum.inr _, h => nomatch h
private lemma inl_getInl {α β : Type*} {z : α ⊕ β} (hz : z.isLeft = true) :
    Sum.inl (getInl z hz) = z := by cases z with | inl _ => rfl | inr _ => cases hz

private lemma isLeft_of_mem_isCycle_graphPower {k : ℕ} {G : Hypergraph V}
    {p : V ⊕ (Set V × Fin (k - 2))} {w : (graphPower k G).Walk p p} (hw : w.IsCycle)
    {z : V ⊕ (Set V × Fin (k - 2))} (hz : z ∈ w.vertices) : z.isLeft = true := by
  cases z with
  | inl _ => rfl
  | inr q =>
    rcases q with ⟨e, _⟩
    obtain ⟨f₁, hf₁, f₂, hf₂, hne, hz₁, hz₂⟩ := exists_two_mem_edges_of_mem_isCycle_vertices hw hz
    obtain ⟨e₁, _, rfl⟩ := mem_graphPower_edgeSet_iff.mp (w.mem_edgeSet_of_mem_edges hf₁)
    obtain ⟨e₂, _, rfl⟩ := mem_graphPower_edgeSet_iff.mp (w.mem_edgeSet_of_mem_edges hf₂)
    exact (hne (congrArg (graphPowerEdge k)
      ((mem_graphPowerEdge_inr.mp hz₁).symm.trans (mem_graphPowerEdge_inr.mp hz₂)))).elim

private def walkFromGraphPower {k : ℕ} {G : Hypergraph V} :
    ∀ {p q : V ⊕ (Set V × Fin (k - 2))} (w : (graphPower k G).Walk p q)
      (hall : ∀ z ∈ w.vertices, z.isLeft = true),
      G.Walk (getInl p (hall p w.start_mem_vertices)) (getInl q (hall q w.end_mem_vertices))
  | p, _, .nil hp, hall =>
    Walk.nil (mem_graphPower_vertexSet_inl.mp (by rw [inl_getInl (hall p (by simp))]; exact hp))
  | p, _, @Walk.cons _ _ _ mid _ f hf hp hmid hne rest, hall =>
    let hp_l := hall p List.mem_cons_self
    let hmid_l := hall mid (List.mem_cons_of_mem _ rest.start_mem_vertices)
    Walk.cons (Sum.inl ⁻¹' f) (preimage_inl_mem_edgeSet_of_mem_graphPower hf)
      (by change Sum.inl _ ∈ f; rwa [inl_getInl hp_l])
      (by change Sum.inl _ ∈ f; rwa [inl_getInl hmid_l])
      (fun heq ↦ hne (by rw [← inl_getInl hp_l, ← inl_getInl hmid_l, heq]))
      (walkFromGraphPower rest fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))

private lemma walkToGraphPower_walkFromGraphPower_heq {k : ℕ} {G : Hypergraph V} :
    ∀ {p q : V ⊕ (Set V × Fin (k - 2))} (w : (graphPower k G).Walk p q)
      (hall : ∀ z ∈ w.vertices, z.isLeft = true),
      walkToGraphPower k (walkFromGraphPower w hall) ≍ w
  | p, _, .nil _, hall => walk_nil_heq (inl_getInl (hall p (by simp)))
  | p, q, @Walk.cons _ _ _ mid _ f hf _ _ _ rest, hall =>
    walk_cons_heq (inl_getInl (hall p List.mem_cons_self))
      (inl_getInl (hall mid (List.mem_cons_of_mem _ rest.start_mem_vertices)))
      (inl_getInl (hall q (List.mem_cons_of_mem _ rest.end_mem_vertices)))
      (graphPowerEdge_preimage_inl hf) (walkToGraphPower_walkFromGraphPower_heq rest _)

private lemma walkFromGraphPower_walkToGraphPower_heq {k : ℕ} {G : Hypergraph V} :
    ∀ {u v : V} (w : G.Walk u v) (hall : ∀ z ∈ (walkToGraphPower k w).vertices, z.isLeft = true),
      walkFromGraphPower (walkToGraphPower k w) hall ≍ w
  | _, _, .nil _, _ => walk_nil_heq rfl
  | _, _, .cons e _ _ _ _ p, _ =>
    walk_cons_heq rfl rfl rfl (preimage_inl_graphPowerEdge k e)
      (walkFromGraphPower_walkToGraphPower_heq p _)

private lemma isCycle_walkFromGraphPower {k : ℕ} {G : Hypergraph V}
    {p : V ⊕ (Set V × Fin (k - 2))} {w : (graphPower k G).Walk p p} (hw : w.IsCycle)
    (hall : ∀ z ∈ w.vertices, z.isLeft = true) : (walkFromGraphPower w hall).IsCycle :=
  isCycle_walkToGraphPower_iff (k := k).mp <|
    isCycle_of_heq (inl_getInl (hall p w.start_mem_vertices))
      (walkToGraphPower_walkFromGraphPower_heq w hall) hw

/-- Explicit bijection between rooted Berge cycles of `G` and rooted Berge cycles of
`graphPower k G`. -/
@[nolint defsWithUnderscore]
def graphPowerCycleWalkEquiv (k : ℕ) (G : Hypergraph V) :
    (Σ u : V, {w : G.Walk u u // w.IsCycle}) ≃
      (Σ p : V ⊕ (Set V × Fin (k - 2)), {w : (graphPower k G).Walk p p // w.IsCycle}) where
  toFun c := ⟨Sum.inl c.1, walkToGraphPower k c.2.1, isCycle_walkToGraphPower_iff.mpr c.2.2⟩
  invFun c :=
    let hall : ∀ z ∈ c.2.1.vertices, z.isLeft = true :=
      fun _ hz ↦ isLeft_of_mem_isCycle_graphPower c.2.2 hz
    ⟨getInl c.1 (hall c.1 c.2.1.start_mem_vertices),
      walkFromGraphPower c.2.1 hall, isCycle_walkFromGraphPower c.2.2 hall⟩
  left_inv c := sigma_cycle_eq rfl (walkFromGraphPower_walkToGraphPower_heq c.2.1 _)
  right_inv c := sigma_cycle_eq (inl_getInl _) (walkToGraphPower_walkFromGraphPower_heq c.2.1 _)

@[simp] theorem graphPowerCycleWalkEquiv_length (k : ℕ) (G : Hypergraph V)
    (c : Σ u : V, {w : G.Walk u u // w.IsCycle}) :
    (graphPowerCycleWalkEquiv k G c).2.1.length = c.2.1.length := length_walkToGraphPower k c.2.1
theorem graphPowerCycleWalkEquiv_edges (k : ℕ) (G : Hypergraph V)
    (c : Σ u : V, {w : G.Walk u u // w.IsCycle}) :
    (graphPowerCycleWalkEquiv k G c).2.1.edges = c.2.1.edges.map (graphPowerEdge k) :=
  edges_walkToGraphPower k c.2.1

/-- Combined bijection between rooted Berge cycles of `H` and rooted Berge cycles of `G` across
any hypergraph isomorphism `φ : H.Iso (graphPower k G)`. -/
@[nolint defsWithUnderscore]
def isoGraphPowerCycleWalkEquiv {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : H.Iso (graphPower k G)) :
    (Σ u : V₂, {w : H.Walk u u // w.IsCycle}) ≃ (Σ v : V₁, {w : G.Walk v v // w.IsCycle}) :=
  (isoCycleWalkEquiv φ).trans (graphPowerCycleWalkEquiv k G).symm

@[simp] theorem isoGraphPowerCycleWalkEquiv_length {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : H.Iso (graphPower k G)) (c : Σ u : V₂, {w : H.Walk u u // w.IsCycle}) :
    (isoGraphPowerCycleWalkEquiv φ c).2.1.length = c.2.1.length := by
  let d := isoCycleWalkEquiv φ c
  have hd : d = graphPowerCycleWalkEquiv k G ((graphPowerCycleWalkEquiv k G).symm d) :=
    ((graphPowerCycleWalkEquiv k G).apply_symm_apply d).symm
  have hlen : d.2.1.length = ((graphPowerCycleWalkEquiv k G).symm d).2.1.length := by
    conv_lhs => rw [hd]; exact graphPowerCycleWalkEquiv_length k G _
  exact hlen.symm.trans (isoCycleWalkEquiv_length φ c)

/-- Unrooted Berge cycle edge-sets in `graphPower k G` are the exact images under `graphPowerEdge k`
of unrooted Berge cycle edge-sets in `G`. -/
theorem isCycleEdgeSet_graphPower_iff {k : ℕ} {G : Hypergraph V}
    {S' : Set (Set (V ⊕ (Set V × Fin (k - 2))))} :
    (∃ p, ∃ w' : (graphPower k G).Walk p p, w'.IsCycle ∧ {f | f ∈ w'.edges} = S') ↔
      ∃ S : Set (Set V), (∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ {e | e ∈ w.edges} = S) ∧
        graphPowerEdge k '' S = S' := by
  constructor
  · rintro ⟨p, w', hw', rfl⟩
    obtain ⟨⟨u, w, hw⟩, h_eq⟩ := (graphPowerCycleWalkEquiv k G).surjective ⟨p, w', hw'⟩
    refine ⟨{e | e ∈ w.edges}, ⟨u, w, hw, rfl⟩, ?_⟩
    have hedges : w'.edges = w.edges.map (graphPowerEdge k) := by
      have : (graphPowerCycleWalkEquiv k G ⟨u, w, hw⟩).2.1.edges = w'.edges := by rw [h_eq]
      exact this.symm.trans (graphPowerCycleWalkEquiv_edges k G ⟨u, w, hw⟩)
    ext f; simp [hedges]
  · rintro ⟨_, ⟨u, w, hw, rfl⟩, rfl⟩
    refine ⟨Sum.inl u, walkToGraphPower k w, isCycle_walkToGraphPower_iff.mpr hw, ?_⟩
    ext f; simp [edges_walkToGraphPower]

/-- For a `2`-graph `G` (`2 ≤ k`), `S₁ ⊆ E(G)`, and arbitrary `S₂`, the lifted vertex unions
`⋃₀ (graphPowerEdge k '' S₁)` and `⋃₀ (graphPowerEdge k '' S₂)` share at most `1` vertex if and
only if `⋃₀ S₁` and `⋃₀ S₂` share at most `1` vertex. -/
theorem ncard_inter_sUnion_graphPowerEdge_le_one_iff {k : ℕ} {G : Hypergraph V} (hk : 2 ≤ k)
    (hG : IsKGraph 2 G) {S₁ S₂ : Set (Set V)} (hS₁ : S₁ ⊆ E(G)) :
    ((⋃₀ (graphPowerEdge k '' S₁)) ∩ (⋃₀ (graphPowerEdge k '' S₂))).ncard ≤ 1 ↔
      ((⋃₀ S₁) ∩ (⋃₀ S₂)).ncard ≤ 1 := by
  have hfinG : ((⋃₀ S₁) ∩ (⋃₀ S₂)).Finite := hG.finite_vertexSet.subset fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := hx.1; exact G.mem_vertexSet_of_mem_edgeSet (hS₁ he) hxe
  have hfin_gp : ((⋃₀ (graphPowerEdge k '' S₁)) ∩ (⋃₀ (graphPowerEdge k '' S₂))).Finite :=
    (hG.graphPower hk).finite_vertexSet.subset fun p hp ↦ by
      obtain ⟨_, ⟨e, he, rfl⟩, hpe⟩ := hp.1
      exact (graphPower k G).mem_vertexSet_of_mem_edgeSet
        (mem_graphPower_edgeSet_iff.mpr ⟨e, hS₁ he, rfl⟩) hpe
  have himg_sub : Sum.inl '' ((⋃₀ S₁) ∩ (⋃₀ S₂)) ⊆
      (⋃₀ (graphPowerEdge k '' S₁)) ∩ (⋃₀ (graphPowerEdge k '' S₂)) := by
    rintro _ ⟨x, ⟨⟨e₁, he₁, hx₁⟩, ⟨e₂, he₂, hx₂⟩⟩, rfl⟩
    exact ⟨⟨graphPowerEdge k e₁, Set.mem_image_of_mem _ he₁, mem_graphPowerEdge_inl.mpr hx₁⟩,
      ⟨graphPowerEdge k e₂, Set.mem_image_of_mem _ he₂, mem_graphPowerEdge_inl.mpr hx₂⟩⟩
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [← Set.ncard_image_of_injective _ Sum.inl_injective]
    exact (Set.ncard_le_ncard himg_sub hfin_gp).trans hle
  · have hdisj_S : ∀ e₁ ∈ S₁, ∀ e₂ ∈ S₂, e₁ ≠ e₂ := by
      rintro e₁ he₁ e₂ he₂ rfl
      have hsub : e₁ ⊆ (⋃₀ S₁) ∩ (⋃₀ S₂) := fun x hx ↦ ⟨⟨e₁, he₁, hx⟩, ⟨e₁, he₂, hx⟩⟩
      have hcard := (hG.isUniform e₁ (hS₁ he₁)).2 ▸ Set.ncard_le_ncard hsub hfinG
      omega
    have hinter_eq : (⋃₀ (graphPowerEdge k '' S₁)) ∩ (⋃₀ (graphPowerEdge k '' S₂)) =
        Sum.inl '' ((⋃₀ S₁) ∩ (⋃₀ S₂)) := Set.Subset.antisymm (fun p hp ↦ by
      obtain ⟨hp₁, hp₂⟩ := hp
      obtain ⟨_, ⟨e₁, he₁, rfl⟩, hpe₁⟩ := hp₁; obtain ⟨_, ⟨e₂, he₂, rfl⟩, hpe₂⟩ := hp₂
      have hp_int : p ∈ graphPowerEdge k e₁ ∩ graphPowerEdge k e₂ := ⟨hpe₁, hpe₂⟩
      rw [inter_graphPowerEdge_of_ne (hdisj_S e₁ he₁ e₂ he₂)] at hp_int
      rcases hp_int with ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      exact ⟨x, ⟨⟨e₁, he₁, hx₁⟩, ⟨e₂, he₂, hx₂⟩⟩, rfl⟩) himg_sub
    rwa [hinter_eq, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma finset_exists_superset_card {A B : Finset V} (hAB : A ⊆ B) :
    ∀ d : ℕ, A.card + d ≤ B.card → ∃ C : Finset V, A ⊆ C ∧ C ⊆ B ∧ C.card = A.card + d
  | 0, _ => ⟨A, Finset.Subset.rfl, hAB, rfl⟩
  | d + 1, hd => by
    classical
    obtain ⟨C, hAC, hCB, hcard⟩ := finset_exists_superset_card hAB d (by omega)
    obtain ⟨x, hxB, hxC⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : C.card < B.card)
    exact ⟨insert x C, hAC.trans (Finset.subset_insert x C), Finset.insert_subset hxB hCB,
      by rw [Finset.card_insert_of_notMem hxC, hcard]; omega⟩

private lemma exists_superset_subset_ncard_eq {s t : Set V} (ht : t.Finite) (hst : s ⊆ t)
    {m : ℕ} (hsm : s.ncard ≤ m) (hmt : m ≤ t.ncard) :
    ∃ c : Set V, s ⊆ c ∧ c ⊆ t ∧ c.Finite ∧ c.ncard = m := by
  classical
  have hs : s.Finite := ht.subset hst
  have hsub_fin : hs.toFinset ⊆ ht.toFinset := fun _ hx ↦
    ht.mem_toFinset.mpr (hst (hs.mem_toFinset.mp hx))
  rw [Set.ncard_eq_toFinset_card s hs] at hsm; rw [Set.ncard_eq_toFinset_card t ht] at hmt
  obtain ⟨u, hsu, hut, hcard⟩ :=
    finset_exists_superset_card hsub_fin (m - hs.toFinset.card) (by omega)
  exact ⟨(u : Set V), fun _ hx ↦ Finset.mem_coe.mpr (hsu (hs.mem_toFinset.mpr hx)),
    fun _ hx ↦ ht.mem_toFinset.mp (hut hx), u.finite_toSet, by rw [Set.ncard_coe_finset]; omega⟩

/-- Characterization of `k`-th powers of graphs: if `H` is a connected linear `k`-graph (`2 ≤ k`)
with `E(H)` nonempty in which every hyperedge `e ∈ E(H)` contains at least `k - 2` vertices of
degree `1`, then `H` is isomorphic to `graphPower k G` for a connected `2`-graph `G` on `V` with
`G.size = H.size`. -/
theorem exists_graphPower_iso_of_degree_one_ge {k : ℕ} {H : Hypergraph V} (hk : 2 ≤ k)
    (hH : IsKGraph k H) (hconn : H.IsConnected) (hlin : H.IsLinear) (hne : E(H).Nonempty)
    (hdeg : ∀ e ∈ E(H), k - 2 ≤ {v ∈ e | H.degree v = 1}.ncard) :
    ∃ G : Hypergraph V, IsKGraph 2 G ∧ G.IsConnected ∧ G.size = H.size ∧
      Nonempty (H.Iso (graphPower k G)) := by
  classical
  have hex_core : ∀ e ∈ E(H), ∃ c : Set V,
      {v ∈ e | H.degree v ≠ 1} ⊆ c ∧ c ⊆ e ∧ c.Finite ∧ c.ncard = 2 := fun e he ↦ by
    obtain ⟨he_fin, he_card⟩ := hH.isUniform e he
    let D₁ : Set V := {v ∈ e | H.degree v = 1}; let D₂ : Set V := {v ∈ e | H.degree v ≠ 1}
    have hunion : D₁ ∪ D₂ = e := Set.ext fun v ↦
      ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ (em (H.degree v = 1)).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩
    have hdisj : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
    have hsum : D₁.ncard + D₂.ncard = k := by
      rw [← Set.ncard_union_eq hdisj (he_fin.subset fun _ h ↦ h.1) (he_fin.subset fun _ h ↦ h.1),
        hunion, he_card]
    have hD₁_ge : k - 2 ≤ D₁.ncard := hdeg e he
    have hD₂_sub : D₂ ⊆ e := fun _ h ↦ h.1
    exact exists_superset_subset_ncard_eq he_fin hD₂_sub (by omega) (by omega)
  let core : Set V → Set V := fun e ↦
    if he : e ∈ E(H) then Classical.choose (hex_core e he) else ∅
  have hcore_spec : ∀ {e : Set V} (he : e ∈ E(H)),
      {v ∈ e | H.degree v ≠ 1} ⊆ core e ∧ core e ⊆ e ∧ (core e).Finite ∧ (core e).ncard = 2 := by
    intro e he; dsimp only [core]; split_ifs; exact Classical.choose_spec (hex_core e he)
  have hdeg_one_of_sdiff : ∀ {e : Set V} (_ : e ∈ E(H)), ∀ v ∈ e \ core e, H.degree v = 1 := by
    intro e he v hv; by_contra hne1; exact hv.2 ((hcore_spec he).1 ⟨hv.1, hne1⟩)
  have howner : ∀ {e₁ e₂ : Set V} (_ : e₁ ∈ E(H)) (_ : e₂ ∈ E(H)) {v : V},
      v ∈ e₁ \ core e₁ → v ∈ e₂ → e₂ = e₁ := by
    intro e₁ e₂ he₁ he₂ v hv₁ hv₂
    obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp (degree_def H v ▸ hdeg_one_of_sdiff he₁ v hv₁)
    have h₁ : e₁ ∈ ({f} : Set (Set V)) := hf ▸ ⟨he₁, hv₁.1⟩
    have h₂ : e₂ ∈ ({f} : Set (Set V)) := hf ▸ ⟨he₂, hv₂⟩
    exact (Set.mem_singleton_iff.mp h₂).trans (Set.mem_singleton_iff.mp h₁).symm
  have hinj_core : Set.InjOn core E(H) := fun e₁ he₁ e₂ he₂ heq ↦ by
    by_contra hne_e
    have hc_fin := (hcore_spec he₁).2.2.1
    have htwo : 1 < hc_fin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hc_fin, (hcore_spec he₁).2.2.2]; decide
    obtain ⟨x, y, hx_f, hy_f, hxy⟩ := Finset.one_lt_card_iff.mp htwo
    have hx := hc_fin.mem_toFinset.mp hx_f; have hy := hc_fin.mem_toFinset.mp hy_f
    exact hxy (hlin.inter_subsingleton he₁ he₂ hne_e
      ⟨(hcore_spec he₁).2.1 hx, (hcore_spec he₂).2.1 (heq ▸ hx)⟩
      ⟨(hcore_spec he₁).2.1 hy, (hcore_spec he₂).2.1 (heq ▸ hy)⟩)
  let G : Hypergraph V :=
    { vertexSet := ⋃ e ∈ E(H), core e
      edgeSet := core '' E(H)
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨e, he, rfl⟩ x hx; exact Set.mem_biUnion he hx }
  have hVG_sub : V(G) ⊆ V(H) := by
    rintro x; simp only [G, Set.mem_iUnion]; rintro ⟨e, he, hx⟩
    exact H.mem_vertexSet_of_mem_edgeSet he ((hcore_spec he).2.1 hx)
  have hG : IsKGraph 2 G := isKGraph_iff.mpr ⟨hH.finite_vertexSet.subset hVG_sub,
    by rintro _ ⟨e, he, rfl⟩; exact ⟨(hcore_spec he).2.2.1, (hcore_spec he).2.2.2⟩⟩
  have hdisj_VG_pendant : ∀ {e : Set V} (_ : e ∈ E(H)), Disjoint V(G) (e \ core e) := by
    intro e he; rw [Set.disjoint_left]; rintro v hvG hv_diff
    simp only [G, Set.mem_iUnion] at hvG; obtain ⟨e₂, he₂, hv_c₂⟩ := hvG
    exact hv_diff.2 ((howner he he₂ hv_diff ((hcore_spec he₂).2.1 hv_c₂)) ▸ hv_c₂)
  have hcover : ∀ v ∈ V(H), v ∈ V(G) ∨ ∃ e ∈ E(H), v ∈ e \ core e := fun v hv ↦ by
    obtain ⟨e₀, he₀⟩ := hne; obtain ⟨u₀, hu₀⟩ := hH.hasNonemptyEdges (by omega) e₀ he₀
    have hex_e : ∃ e ∈ E(H), v ∈ e := by
      cases (hconn.2 (H.mem_vertexSet_of_mem_edgeSet he₀ hu₀) hv).2.2 with
      | refl => exact ⟨e₀, he₀, hu₀⟩
      | tail _ hadj => obtain ⟨e, he, _, hve⟩ := hadj; exact ⟨e, he, hve⟩
    obtain ⟨e, he, hve⟩ := hex_e
    exact (em (v ∈ core e)).imp (Set.mem_biUnion he) (⟨e, he, hve, ·⟩)
  have hpendant_equiv : ∀ (e : Set V) (_ : e ∈ E(H)), Nonempty (↥(e \ core e) ≃ Fin (k - 2)) :=
    fun e he ↦ by
      obtain ⟨he_fin, he_card⟩ := hH.isUniform e he
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (hcore_spec he).2.1 he_fin
      rw [(hcore_spec he).2.2.2, he_card] at hadd
      have : Finite ↥(e \ core e) := he_fin.sdiff.to_subtype
      exact ⟨Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; omega)⟩
  let enumP : ∀ (e : Set V) (_ : e ∈ E(H)), ↥(e \ core e) ≃ Fin (k - 2) :=
    fun e he ↦ Classical.choice (hpendant_equiv e he)
  let origEdge : E(G) ≃ E(H) := (Equiv.Set.imageOfInjOn core E(H) hinj_core).symm
  have horig_apply : ∀ (e : Set V) (he : e ∈ E(H)) (hcg : core e ∈ E(G)),
      origEdge ⟨core e, hcg⟩ = ⟨e, he⟩ := fun e he _ ↦
    origEdge.symm.injective (by rw [origEdge.symm_apply_apply]; rfl)
  let ψFun : V(graphPower k G) → V(H) := fun p ↦
    match p.1, p.2 with
    | Sum.inl v, hp => ⟨v, hVG_sub (mem_graphPower_vertexSet_inl.mp hp)⟩
    | Sum.inr (g, i), hp =>
      let e := origEdge ⟨g, mem_graphPower_vertexSet_inr.mp hp⟩
      let w := (enumP e.1 e.2).symm i
      ⟨w.1, H.mem_vertexSet_of_mem_edgeSet e.2 w.2.1⟩
  have hψ_inr_core : ∀ (e : Set V) (he : e ∈ E(H)) (i : Fin (k - 2))
      {hp : Sum.inr (core e, i) ∈ V(graphPower k G)},
      (ψFun ⟨Sum.inr (core e, i), hp⟩ : V) = ((enumP e he).symm i).1 := fun e he _ {hp} ↦ by
    dsimp [ψFun]; rw [horig_apply e he (mem_graphPower_vertexSet_inr.mp hp)]
  have hnot_inl_inr : ∀ {v g i} (hp₁ : Sum.inl v ∈ V(graphPower k G))
      (hp₂ : Sum.inr (g, i) ∈ V(graphPower k G)),
      ψFun ⟨Sum.inl v, hp₁⟩ ≠ ψFun ⟨Sum.inr (g, i), hp₂⟩ := by
    intro v g i hp₁ hp₂ heq
    let e := origEdge ⟨g, mem_graphPower_vertexSet_inr.mp hp₂⟩
    have hv_eq : v = ((enumP e.1 e.2).symm i).1 := congrArg Subtype.val heq
    exact Set.disjoint_left.mp (hdisj_VG_pendant e.2) (mem_graphPower_vertexSet_inl.mp hp₁)
      (hv_eq ▸ ((enumP e.1 e.2).symm i).2)
  have hbij : Function.Bijective ψFun := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · rcases p₁ with ⟨v₁ | ⟨g₁, i₁⟩, hp₁⟩ <;> rcases p₂ with ⟨v₂ | ⟨g₂, i₂⟩, hp₂⟩
      · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val heq))
      · exact (hnot_inl_inr hp₁ hp₂ heq).elim
      · exact (hnot_inl_inr hp₂ hp₁ heq.symm).elim
      · let e₁ := origEdge ⟨g₁, mem_graphPower_vertexSet_inr.mp hp₁⟩
        let e₂ := origEdge ⟨g₂, mem_graphPower_vertexSet_inr.mp hp₂⟩
        have hv_eq : ((enumP e₁.1 e₁.2).symm i₁).1 = ((enumP e₂.1 e₂.2).symm i₂).1 :=
          congrArg Subtype.val heq
        have he₂₁ : e₂.1 = e₁.1 := howner e₁.2 e₂.2 ((enumP e₁.1 e₁.2).symm i₁).2
          (hv_eq ▸ ((enumP e₂.1 e₂.2).symm i₂).2.1)
        obtain rfl : g₁ = g₂ := congrArg Subtype.val (origEdge.injective (Subtype.ext he₂₁.symm))
        obtain rfl : i₁ = i₂ := (enumP e₁.1 e₁.2).symm.injective (Subtype.ext hv_eq)
        rfl
    · rcases hcover v hv with hvG | ⟨e, he, hv_diff⟩
      · exact ⟨⟨Sum.inl v, mem_graphPower_vertexSet_inl.mpr hvG⟩, rfl⟩
      · have hmem : Sum.inr (core e, enumP e he ⟨v, hv_diff⟩) ∈ V(graphPower k G) :=
          mem_graphPower_vertexSet_inr.mpr (Set.mem_image_of_mem core he)
        refine ⟨⟨Sum.inr (core e, enumP e he ⟨v, hv_diff⟩), hmem⟩, Subtype.ext ?_⟩
        rw [hψ_inr_core e he _ (hp := hmem)]
        exact congrArg Subtype.val ((enumP e he).symm_apply_apply _)
  let eqv : V(graphPower k G) ≃ V(H) := Equiv.ofBijective ψFun hbij
  have hmap_edge : ∀ (e : Set V) (he : e ∈ E(H)),
      Hypergraph.mapSet eqv (graphPowerEdge k (core e)) = e := fun e he ↦ by
    have hg : core e ∈ E(G) := Set.mem_image_of_mem core he
    ext x; simp only [Hypergraph.mem_mapSet_iff, eqv]; constructor
    · rintro ⟨⟨v | ⟨g, i⟩, hp'⟩, hmem, hval⟩
      · obtain rfl : v = x := by simpa [ψFun] using hval
        exact (hcore_spec he).2.1 (mem_graphPowerEdge_inl.mp hmem)
      · obtain rfl : g = core e := mem_graphPowerEdge_inr.mp hmem
        have hx_eq : ((enumP e he).symm i).1 = x :=
          (hψ_inr_core e he i (hp := hp')).symm.trans (by simpa [eqv] using hval)
        rw [← hx_eq]; exact ((enumP e he).symm i).2.1
    · intro hxe
      by_cases hxc : x ∈ core e
      · exact ⟨⟨Sum.inl x, mem_graphPower_vertexSet_inl.mpr (Set.mem_biUnion he hxc)⟩,
          mem_graphPowerEdge_inl.mpr hxc, rfl⟩
      · have hmem' := mem_graphPower_vertexSet_inr (k := k) (e := core e)
          (i := enumP e he ⟨x, hxe, hxc⟩).mpr hg
        refine ⟨⟨Sum.inr (core e, enumP e he ⟨x, hxe, hxc⟩), hmem'⟩,
          mem_graphPowerEdge_inr.mpr rfl, ?_⟩
        simpa [eqv] using (hψ_inr_core e he _ (hp := hmem')).trans
          (congrArg Subtype.val ((enumP e he).symm_apply_apply ⟨x, hxe, hxc⟩))
  let ψIso : (graphPower k G).Iso H := Iso.ofBijectiveEdges eqv
    (fun f hf ↦ by
      obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := mem_graphPower_edgeSet_iff.mp hf; rwa [hmap_edge e he])
    (fun e he ↦ by
      have hg : core e ∈ E(G) := Set.mem_image_of_mem core he
      have hsub := (graphPower k G).subset_vertexSet_of_mem_edgeSet
        (mem_graphPower_edgeSet_iff.mpr ⟨core e, hg, rfl⟩)
      rw [← hmap_edge e he, Hypergraph.mapSet_symm_mapSet eqv hsub]
      exact mem_graphPower_edgeSet_iff.mpr ⟨core e, hg, rfl⟩)
  exact ⟨G, hG, (isConnected_graphPower_iff hG).mp (ψIso.symm.isConnected hconn),
    by rw [size_def, size_def]; exact hinj_core.ncard_image, ⟨ψIso.symm⟩⟩

end DegreesWalksAndCharacterization

end Papers.arxiv_2605_14882
