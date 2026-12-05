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

public import Papers.arxiv_2605_14882.Shifting
public import Papers.arxiv_2605_14882.StarAndPendant
public import Papers.arxiv_2605_14882.HypertreeDecomp
public import Papers.arxiv_2605_14882.HypertreeSpectrum

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Pendant `k`-Trees and the Li–Shao–Qi Extremal `k`-Tree Theorem

This module formalizes Section 4.1 of `arXiv:2605.14882v1` under standard Lean axioms:
- Moving a coalesced connected `k`-graph across an edge from a degree-`1` vertex to an adjacent
  vertex of degree `> 1` strictly increases the largest matching root
  (`largestMatchingRoot_coalesce_lt_of_deg_one`).
- Replacing a coalesced `k`-tree `T` of size `m` by a `k`-star `S` of size `m` centered at the
  coalescence vertex maximizes the largest matching root, with equality if and only if the
  coalesced `k`-graphs are isomorphic (`largestMatchingRoot_coalesce_kTree_le_kStar`,
  `largestMatchingRoot_coalesce_kTree_eq_kStar_iff`,
  `largestMatchingRoot_coalesce_kTree_lt_kStar_of_not_isKStarWithCenter`).
- Extremal `k`-tree theorems for both the largest matching root and the adjacency spectral radius
  (`largestMatchingRoot_kTree_le_kStar`, `largestMatchingRoot_kTree_eq_kStar_iff`,
  `hypergraphSpectralRadius_kTree_le_kStar`, `hypergraphSpectralRadius_kTree_eq_kStar_iff`).

## Source correspondence

- `arXiv:2605.14882v1`, Section 4.1 (lines 1352–1430):
  Lemma 4.1 (`\label{degreeonelemma}`), Lemma 4.2 (`\label{pendanttreelemma}`), and
  Corollary 4.3 (`\label{extremaltreecorollary}`, Li–Shao–Qi).
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

section PrivateHelpers

variable {V V₁ V₂ W : Type*}

private lemma mem_coalesce_vertexSet_left {G H : Hypergraph V} {u v x : V} (hx : x ∈ V(G)) :
    x ∈ V(coalesce G u H v) := (coalesce_vertexSet G u H v).symm ▸ Or.inl hx

private lemma mem_coalesce_edgeSet_left {G H : Hypergraph V} {u v : V} {e : Set V}
    (he : e ∈ E(G)) : e ∈ E(coalesce G u H v) := (coalesce_edgeSet G u H v).symm ▸ Or.inl he

private lemma mem_coalesce_edgeSet_right {G H : Hypergraph V} {u v : V} {f : Set V}
    (hf : f ∈ E(H)) : coalesceMap u v '' f ∈ E(coalesce G u H v) :=
  (coalesce_edgeSet G u H v).symm ▸ Or.inr ⟨f, hf, rfl⟩

private noncomputable def isoImageOfInjOn (G : Hypergraph V₁) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) : G.Iso (G.image f) := by
  let g : V(G) → V(G.image f) := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)),
      fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eqv := Equiv.ofBijective g hbij
  have hmap : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = f '' s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, eqv, Equiv.ofBijective_apply, g]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, hxy⟩⟩
  refine Iso.ofBijectiveEdges eqv
    (fun e he ↦ by rw [hmap e (G.subset_vertexSet_of_mem_edgeSet he)]; exact ⟨e, he, rfl⟩)
    fun _ ⟨e, he, h⟩ ↦ by
      have hsub := G.subset_vertexSet_of_mem_edgeSet he
      rw [← h, ← hmap e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact he

private noncomputable def isoImageEq (G : Hypergraph V₁) (H : Hypergraph V₂) (f : V₁ → V₂)
    (hf : Set.InjOn f V(G)) (hEq : G.image f = H) : G.Iso H :=
  (isoImageOfInjOn G f hf).trans (by subst hEq; exact Iso.refl _)

private lemma exists_mem_ne_of_two_le {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {e : Set V} (he : e ∈ E(H)) (x : V) : ∃ y ∈ e, y ≠ x := by
  by_contra hall; push Not at hall
  have hle := (Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
    (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)
  have hcard := hH.isUniform.ncard_eq he; omega

private lemma injOn_coalesceMap_disj {G H : Hypergraph V} {u w : V} (hu : u ∈ V(G))
    (hd : Disjoint V(G) V(H)) : Set.InjOn (coalesceMap u w) V(H) := by
  intro x hx y hy heq
  by_cases hxw : x = w <;> by_cases hyw : y = w
  · exact hxw.trans hyw.symm
  · rw [hxw, coalesceMap_self, coalesceMap_of_ne hyw] at heq
    exact (Set.disjoint_left.mp hd (heq ▸ hu) hy).elim
  · rw [hyw, coalesceMap_self, coalesceMap_of_ne hxw] at heq
    exact (Set.disjoint_left.mp hd (heq.symm ▸ hu) hx).elim
  · rwa [coalesceMap_of_ne hxw, coalesceMap_of_ne hyw] at heq

private lemma coalesceMap_image_notMem_edgeSet {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hH : IsKGraph k H) (hdisj : Disjoint V(G) V(H)) {u w : V} {f : Set V} (hf : f ∈ E(H)) :
    coalesceMap u w '' f ∉ E(G) := by
  intro hmem
  obtain ⟨y, hyf, hyw⟩ := exists_mem_ne_of_two_le hk hH hf w
  have hy_img : y ∈ coalesceMap u w '' f := ⟨y, hyf, coalesceMap_of_ne hyw⟩
  exact Set.disjoint_left.mp hdisj (G.mem_vertexSet_of_mem_edgeSet hmem hy_img)
    (H.mem_vertexSet_of_mem_edgeSet hf hyf)

private lemma notMem_coalesceMap_image_of_ne {G H : Hypergraph V} (hdisj : Disjoint V(G) V(H))
    {u v w : V} (hu : u ∈ V(G)) (huv : u ≠ v) {f : Set V} (hf : f ∈ E(H)) :
    u ∉ coalesceMap v w '' f := by
  rintro ⟨x, hxf, hxu⟩
  by_cases hxw : x = w
  · rw [hxw, coalesceMap_self] at hxu; exact huv hxu.symm
  · rw [coalesceMap_of_ne hxw] at hxu
    exact Set.disjoint_left.mp hdisj hu (hxu ▸ H.mem_vertexSet_of_mem_edgeSet hf hxf)

private lemma coalesceMap_image_sdiff_union {G H : Hypergraph V} (hdisj : Disjoint V(G) V(H))
    (u : V) {v w : V} (hv : v ∈ V(G)) {f : Set V} (hf : f ∈ E(H)) (hwf : w ∈ f) :
    ((coalesceMap v w '' f) \ {v}) ∪ {u} = coalesceMap u w '' f := by
  ext z
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro (⟨⟨x, hxf, rfl⟩, hne⟩ | hzu)
    · have hxw : x ≠ w := fun h ↦ hne (by rw [h, coalesceMap_self])
      exact ⟨x, hxf, by rw [coalesceMap_of_ne hxw, coalesceMap_of_ne hxw]⟩
    · rw [hzu]; exact ⟨w, hwf, coalesceMap_self u w⟩
  · rintro ⟨x, hxf, rfl⟩
    by_cases hxw : x = w
    · exact Or.inr (by rw [hxw, coalesceMap_self])
    · rw [coalesceMap_of_ne hxw]
      refine Or.inl ⟨⟨x, hxf, coalesceMap_of_ne hxw⟩, fun hxv ↦ ?_⟩
      exact Set.disjoint_left.mp hdisj hv (hxv ▸ H.mem_vertexSet_of_mem_edgeSet hf hxf)

private lemma coalesceMap_image_eq_self_of_notMem {u w : V} {f : Set V} (hwf : w ∉ f) :
    coalesceMap u w '' f = f := by
  ext z; simp only [Set.mem_image]
  refine ⟨fun ⟨x, hxf, hxz⟩ ↦ ?_, fun hzf ↦ ⟨z, hzf, coalesceMap_of_ne fun h ↦ hwf (h ▸ hzf)⟩⟩
  have hxw : x ≠ w := fun h ↦ hwf (h ▸ hxf)
  rw [coalesceMap_of_ne hxw] at hxz; exact hxz ▸ hxf

private def liftWalkEdges {G₁ G₂ : Hypergraph V} :
    ∀ {a b : V} (w : G₁.Walk a b), b ∈ V(G₂) → (∀ e ∈ w.edges, e ∈ E(G₂)) → G₂.Walk a b
  | _, _, .nil _, hb, _ => .nil hb
  | _, _, .cons e _ ha hc hac p, hb, hE => .cons e (hE e List.mem_cons_self) ha hc hac
      (liftWalkEdges p hb fun f hf ↦ hE f (List.mem_cons_of_mem _ hf))

private lemma liftWalkEdges_vertices {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges w hb hE).vertices = w.vertices := by induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_edges {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges w hb hE).edges = w.edges := by induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_length {G₁ G₂ : Hypergraph V} {a b : V} (w : G₁.Walk a b)
    (hb : b ∈ V(G₂)) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges w hb hE).length = w.length := by induction w <;> simp [liftWalkEdges, *]

private lemma walk_stays_in_right_sdiff {H A B : Hypergraph V} {v : V}
    (hVi : V(A) ∩ V(B) ⊆ {v}) (hEu : E(H) ⊆ E(A) ∪ E(B)) :
    ∀ {x y : V} (q : H.Walk x y), x ∈ V(B) \ {v} → v ∉ q.vertices → y ∈ V(B) \ {v}
  | _, _, .nil _, hx, _ => hx
  | _, _, .cons g hg hx hz _ r, hxB, hv => by
    have hgB : g ∈ E(B) := (hEu hg).resolve_left fun hgA ↦
      hxB.2 (hVi ⟨A.mem_vertexSet_of_mem_edgeSet hgA hx, hxB.1⟩)
    have hvr : v ∉ r.vertices := fun hm ↦ hv (List.mem_cons_of_mem _ hm)
    exact walk_stays_in_right_sdiff hVi hEu r
      ⟨B.mem_vertexSet_of_mem_edgeSet hgB hz, fun hzv ↦ hvr (hzv ▸ r.start_mem_vertices)⟩ hvr

private lemma forall_edges_left_of_nodup_vertices {H A B : Hypergraph V} {v : V}
    (hVi : V(A) ∩ V(B) ⊆ {v}) (hEu : E(H) ⊆ E(A) ∪ E(B)) :
    ∀ {x y : V} (p : H.Walk x y), p.vertices.Nodup → x ∈ V(A) → y ∈ V(A) →
      ∀ g ∈ p.edges, g ∈ E(A)
  | _, _, .nil _, _, _, _, _, hg => by simp at hg
  | x, _, @Walk.cons _ _ _ z _ g hg hx hz hxz q, hnd, hxA, hyA, f, hf => by
    obtain ⟨hxq, hqnd⟩ := List.nodup_cons.mp hnd
    have hgA : g ∈ E(A) := by
      rcases hEu hg with hgA | hgB
      · exact hgA
      · have hxv : x = v :=
          Set.mem_singleton_iff.mp (hVi ⟨hxA, B.mem_vertexSet_of_mem_edgeSet hgB hx⟩)
        have hzB : z ∈ V(B) \ {v} :=
          ⟨B.mem_vertexSet_of_mem_edgeSet hgB hz, fun hzv ↦ hxz (hxv.trans hzv.symm)⟩
        have hyB := walk_stays_in_right_sdiff hVi hEu q hzB (hxv ▸ hxq)
        exact (hyB.2 (Set.mem_singleton_iff.mp (hVi ⟨hyA, hyB.1⟩))).elim
    rcases List.mem_cons.mp hf with rfl | hfq
    · exact hgA
    · exact forall_edges_left_of_nodup_vertices hVi hEu q hqnd
        (A.mem_vertexSet_of_mem_edgeSet hgA hz) hyA f hfq

private lemma isKTree_of_single_cut {k : ℕ} (hk : 2 ≤ k) {H A B : Hypergraph V} {v : V}
    (hA : IsKTree k A) (hB : IsKTree k B) (hVu : V(H) = V(A) ∪ V(B))
    (hVi : V(A) ∩ V(B) = {v}) (hEu : E(H) = E(A) ∪ E(B)) : IsKTree k H := by
  have hvA : v ∈ V(A) := (hVi.symm ▸ Set.mem_singleton v : v ∈ V(A) ∩ V(B)).1
  have hvB : v ∈ V(B) := (hVi.symm ▸ Set.mem_singleton v : v ∈ V(A) ∩ V(B)).2
  have hH : IsKGraph k H := isKGraph_iff.mpr
    ⟨hVu ▸ hA.isKGraph.finite_vertexSet.union hB.isKGraph.finite_vertexSet,
      fun e he ↦ (hEu ▸ he).elim (hA.isKGraph.isUniform e) (hB.isKGraph.isUniform e)⟩
  have hsubA : A.IsSubhypergraph H := ⟨hVu ▸ Set.subset_union_left, hEu ▸ Set.subset_union_left⟩
  have hsubB : B.IsSubhypergraph H := ⟨hVu ▸ Set.subset_union_right, hEu ▸ Set.subset_union_right⟩
  have hreach_v : ∀ x ∈ V(H), H.VertReachable x v := fun x hx ↦ (hVu ▸ hx).elim
    (fun hxA ↦ (hA.isConnected.2 hxA hvA).of_isSubhypergraph hsubA)
    (fun hxB ↦ (hB.isConnected.2 hxB hvB).of_isSubhypergraph hsubB)
  have hConn : H.IsConnected :=
    ⟨⟨v, hsubA.1 hvA⟩, fun x hx y hy ↦ (hreach_v x hx).trans (hreach_v y hy).symm⟩
  have hAcyc : H.IsAcyclic := by
    intro u w hw
    cases w with
    | nil _ => simp at hw
    | @cons _ b _ e he hu hb hub p =>
      have hpnd : p.vertices.Nodup := by simpa using hw.2.1
      rcases (hEu ▸ he) with heA | heB
      · have hallA : ∀ g ∈ (Walk.cons e he hu hb hub p).edges, g ∈ E(A) := fun g hg ↦
          (List.mem_cons.mp hg).elim (fun h ↦ h ▸ heA)
            (forall_edges_left_of_nodup_vertices hVi.le hEu.le p hpnd
              (A.mem_vertexSet_of_mem_edgeSet heA hb) (A.mem_vertexSet_of_mem_edgeSet heA hu) g)
        let w' := liftWalkEdges (Walk.cons e he hu hb hub p)
          (A.mem_vertexSet_of_mem_edgeSet heA hu) hallA
        exact hA.isAcyclic w' ⟨by simpa [w', liftWalkEdges_length] using hw.1,
          by simpa [w', liftWalkEdges_vertices] using hw.2.1,
          by simpa [w', liftWalkEdges_edges] using hw.2.2⟩
      · have hVi' : V(B) ∩ V(A) ⊆ {v} := by rw [Set.inter_comm]; exact hVi.le
        have hEu' : E(H) ⊆ E(B) ∪ E(A) := by rw [Set.union_comm]; exact hEu.le
        have hallB : ∀ g ∈ (Walk.cons e he hu hb hub p).edges, g ∈ E(B) := fun g hg ↦
          (List.mem_cons.mp hg).elim (fun h ↦ h ▸ heB)
            (forall_edges_left_of_nodup_vertices hVi' hEu' p hpnd
              (B.mem_vertexSet_of_mem_edgeSet heB hb) (B.mem_vertexSet_of_mem_edgeSet heB hu) g)
        let w' := liftWalkEdges (Walk.cons e he hu hb hub p)
          (B.mem_vertexSet_of_mem_edgeSet heB hu) hallB
        exact hB.isAcyclic w' ⟨by simpa [w', liftWalkEdges_length] using hw.1,
          by simpa [w', liftWalkEdges_vertices] using hw.2.1,
          by simpa [w', liftWalkEdges_edges] using hw.2.2⟩
  exact isKTree_iff.mpr ⟨hH, hConn, hH.hasNonemptyEdges (by omega), hAcyc⟩

private noncomputable def isoSingleCutToCoalesce {G A B : Hypergraph V} {w : V} {iA iB : V → W}
    (hVu : V(G) = V(A) ∪ V(B)) (hVi : V(A) ∩ V(B) = {w}) (hEu : E(G) = E(A) ∪ E(B))
    (hiA : Set.InjOn iA V(A)) (hiB : Set.InjOn iB V(B))
    (hd : Disjoint (iA '' V(A)) (iB '' V(B))) :
    G.Iso (coalesce (A.image iA) (iA w) (B.image iB) (iB w)) := by
  classical
  have hwA : w ∈ V(A) := (hVi.symm ▸ Set.mem_singleton w : w ∈ V(A) ∩ V(B)).1
  have hwB : w ∈ V(B) := (hVi.symm ▸ Set.mem_singleton w : w ∈ V(A) ∩ V(B)).2
  let sep : V → W := fun x ↦ if x ∈ V(A) then iA x else iB x
  have hsepA : ∀ x ∈ V(A), sep x = iA x := fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ (h hx).elim
  have hsep_notA : ∀ x, x ∉ V(A) → sep x = iB x :=
    fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim
  have hsepB : ∀ x ∈ V(B), sep x = coalesceMap (iA w) (iB w) (iB x) := fun x hx ↦ by
    by_cases hxw : x = w
    · rw [hxw, hsepA w hwA, coalesceMap_self]
    · have hxA : x ∉ V(A) := fun h ↦ hxw (Set.mem_singleton_iff.mp (hVi ▸ ⟨h, hx⟩))
      have hne : iB x ≠ iB w := fun h ↦ hxw (hiB hx hwB h)
      rw [hsep_notA x hxA, coalesceMap_of_ne hne]
  have hinj : Set.InjOn sep V(G) := by
    rw [hVu]; intro x hx y hy hxy
    by_cases hxA : x ∈ V(A) <;> by_cases hyA : y ∈ V(A)
    · rw [hsepA x hxA, hsepA y hyA] at hxy; exact hiA hxA hyA hxy
    · have hyB : y ∈ V(B) := hy.resolve_left hyA
      rw [hsepA x hxA, hsep_notA y hyA] at hxy
      exact (Set.disjoint_left.mp hd ⟨x, hxA, rfl⟩ ⟨y, hyB, hxy.symm⟩).elim
    · have hxB : x ∈ V(B) := hx.resolve_left hxA
      rw [hsep_notA x hxA, hsepA y hyA] at hxy
      exact (Set.disjoint_left.mp hd ⟨y, hyA, rfl⟩ ⟨x, hxB, hxy⟩).elim
    · have hxB : x ∈ V(B) := hx.resolve_left hxA
      have hyB : y ∈ V(B) := hy.resolve_left hyA
      rw [hsep_notA x hxA, hsep_notA y hyA] at hxy
      exact hiB hxB hyB hxy
  refine isoImageEq G (coalesce (A.image iA) (iA w) (B.image iB) (iB w)) sep hinj ?_
  ext x
  · simp only [image_vertexSet, coalesce_vertexSet, hVu, Set.image_union, Set.image_image]
    rw [Set.image_congr hsepA, Set.image_congr hsepB]
  · simp only [image_edgeSet, coalesce_edgeSet, hEu, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨g, hgA, rfl⟩ | ⟨g, hgB, rfl⟩)
      · exact Or.inl ⟨g, hgA, Set.image_congr fun y hy ↦
          (hsepA y (A.mem_vertexSet_of_mem_edgeSet hgA hy)).symm⟩
      · exact Or.inr ⟨iB '' g, ⟨g, hgB, rfl⟩, by
          rw [Set.image_image]
          exact Set.image_congr fun y hy ↦ (hsepB y (B.mem_vertexSet_of_mem_edgeSet hgB hy)).symm⟩
    · rintro (⟨g, hgA, rfl⟩ | ⟨_, ⟨g, hgB, rfl⟩, rfl⟩)
      · exact Or.inl ⟨g, hgA, Set.image_congr fun y hy ↦
          hsepA y (A.mem_vertexSet_of_mem_edgeSet hgA hy)⟩
      · exact Or.inr ⟨g, hgB, by
          rw [Set.image_image]
          exact Set.image_congr fun y hy ↦ hsepB y (B.mem_vertexSet_of_mem_edgeSet hgB hy)⟩

private noncomputable def coalesceIsoSwap {A B : Hypergraph V} {a b : V} (ha : a ∈ V(A))
    (hb : b ∈ V(B)) (hd : Disjoint V(A) V(B)) :
    (coalesce A a B b).Iso (coalesce B b A a) := by
  classical
  let σ : V ≃ V := Equiv.swap a b
  have hσA : ∀ x ∈ V(A), σ x = coalesceMap b a x := fun x hx ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [σ]
    · have hxb : x ≠ b := fun h ↦ Set.disjoint_left.mp hd hx (h ▸ hb)
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, coalesceMap_of_ne hxa]
  have hσB : ∀ y ∈ V(B), σ (coalesceMap a b y) = y := fun y hy ↦ by
    by_cases hyb : y = b
    · subst hyb; simp [σ]
    · have hya : y ≠ a := fun h ↦ Set.disjoint_left.mp hd (h ▸ ha) hy
      rw [coalesceMap_of_ne hyb, Equiv.swap_apply_of_ne_of_ne hya hyb]
  refine isoImageEq (coalesce A a B b) (coalesce B b A a) σ σ.injective.injOn ?_
  ext x
  · simp only [image_vertexSet, coalesce_vertexSet, Set.image_union, Set.image_image,
      Set.mem_union]
    rw [Set.image_congr hσA, Set.image_congr hσB, Set.image_id', or_comm]
  · simp only [image_edgeSet, coalesce_edgeSet, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨e, heA, rfl⟩ | ⟨_, ⟨f, hfB, rfl⟩, rfl⟩)
      · exact Or.inr ⟨e, heA, Set.image_congr fun y hy ↦
          (hσA y (A.mem_vertexSet_of_mem_edgeSet heA hy)).symm⟩
      · refine Or.inl ?_
        rw [Set.image_image, Set.image_congr fun y hy ↦
          hσB y (B.mem_vertexSet_of_mem_edgeSet hfB hy), Set.image_id']
        exact hfB
    · rintro (hfB | ⟨e, heA, rfl⟩)
      · refine Or.inr ⟨coalesceMap a b '' x, ⟨x, hfB, rfl⟩, ?_⟩
        rw [Set.image_image, Set.image_congr fun y hy ↦
          hσB y (B.mem_vertexSet_of_mem_edgeSet hfB hy), Set.image_id']
      · exact Or.inl ⟨e, heA, Set.image_congr fun y hy ↦
          hσA y (A.mem_vertexSet_of_mem_edgeSet heA hy)⟩

private noncomputable def coalesceIsoOfRootedIso {H T₁ T₂ : Hypergraph V} {u v₁ v₂ : V}
    (hu : u ∈ V(H)) (hv₁ : v₁ ∈ V(T₁))
    (hd₁ : Disjoint V(H) V(T₁)) (hd₂ : Disjoint V(H) V(T₂))
    (φ : T₁.Iso T₂) (hroot : (φ.toEquiv ⟨v₁, hv₁⟩).1 = v₂) :
    (coalesce H u T₁ v₁).Iso (coalesce H u T₂ v₂) := by
  classical
  let f : V → V := fun x ↦ if hx : x ∈ V(T₁) \ {v₁} then (φ.toEquiv ⟨x, hx.1⟩).1 else x
  have hf_H : ∀ x ∈ V(H), f x = x := fun x hxH ↦ by
    have hnot : x ∉ V(T₁) \ {v₁} := fun h ↦ Set.disjoint_left.mp hd₁ hxH h.1
    dsimp only [f]; exact dite_eq_right hnot
  have hf_T : ∀ x (hx : x ∈ V(T₁)), f (coalesceMap u v₁ x) =
      coalesceMap u v₂ (φ.toEquiv ⟨x, hx⟩).1 := fun x hx ↦ by
    by_cases hxv : x = v₁
    · subst hxv; rw [coalesceMap_self, hf_H u hu, hroot, coalesceMap_self]
    · have hx' : x ∈ V(T₁) \ {v₁} := ⟨hx, hxv⟩
      have hφne : (φ.toEquiv ⟨x, hx⟩).1 ≠ v₂ := fun heq ↦
        hxv (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext (heq.trans hroot.symm))))
      rw [coalesceMap_of_ne hxv, coalesceMap_of_ne hφne]; dsimp only [f]; exact dite_eq_left hx'
  have hinj : Set.InjOn f V(coalesce H u T₁ v₁) := by
    rw [coalesce_vertexSet_of_mem hu T₁ v₁]
    intro x hx y hy hxy
    rcases hx with hxH | hxT <;> rcases hy with hyH | hyT
    · rwa [hf_H x hxH, hf_H y hyH] at hxy
    · rw [hf_H x hxH] at hxy; dsimp only [f] at hxy; rw [dite_eq_left hyT] at hxy
      exact (Set.disjoint_left.mp hd₂ hxH (hxy ▸ (φ.toEquiv ⟨y, hyT.1⟩).2)).elim
    · rw [hf_H y hyH] at hxy; dsimp only [f] at hxy; rw [dite_eq_left hxT] at hxy
      exact (Set.disjoint_left.mp hd₂ hyH (hxy.symm ▸ (φ.toEquiv ⟨x, hxT.1⟩).2)).elim
    · dsimp only [f] at hxy; rw [dite_eq_left hxT, dite_eq_left hyT] at hxy
      exact congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext hxy))
  have hmap_e : ∀ e ⊆ V(T₁), f '' (coalesceMap u v₁ '' e) = coalesceMap u v₂ '' (φ.mapSet e) := by
    intro e he; ext z; simp only [Set.mem_image, Iso.mapSet_def, Hypergraph.mem_mapSet_iff]
    constructor
    · rintro ⟨_, ⟨x, hxe, rfl⟩, rfl⟩
      exact ⟨(φ.toEquiv ⟨x, he hxe⟩).1, ⟨⟨x, he hxe⟩, hxe, rfl⟩, (hf_T x (he hxe)).symm⟩
    · rintro ⟨_, ⟨x, hxe, rfl⟩, rfl⟩
      exact ⟨coalesceMap u v₁ x.1, ⟨x.1, hxe, rfl⟩, hf_T x.1 x.2⟩
  refine isoImageEq (coalesce H u T₁ v₁) (coalesce H u T₂ v₂) f hinj ?_
  ext x
  · simp only [image_vertexSet, coalesce_vertexSet, Set.image_union, Set.mem_union]
    rw [Set.image_congr hf_H, Set.image_id', hmap_e V(T₁) Set.Subset.rfl]
    have hV2 : φ.mapSet V(T₁) = V(T₂) := by
      ext y; simp only [Iso.mapSet_def, Hypergraph.mem_mapSet_iff]
      exact ⟨fun ⟨a, _, hay⟩ ↦ hay ▸ (φ.toEquiv a).2,
        fun hy ↦ ⟨φ.toEquiv.symm ⟨y, hy⟩, (φ.toEquiv.symm ⟨y, hy⟩).2, by simp⟩⟩
    rw [hV2]
  · simp only [image_edgeSet, coalesce_edgeSet, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨e, heH, rfl⟩ | ⟨_, ⟨e, heT₁, rfl⟩, rfl⟩)
      · exact Or.inl (by
          rw [Set.image_congr fun y hy ↦ hf_H y (H.mem_vertexSet_of_mem_edgeSet heH hy),
            Set.image_id']; exact heH)
      · exact Or.inr ⟨φ.mapSet e, φ.mapSet_mem_edgeSet heT₁,
          (hmap_e e (T₁.subset_vertexSet_of_mem_edgeSet heT₁)).symm⟩
    · rintro (heH | ⟨g, hgT₂, rfl⟩)
      · exact Or.inl ⟨x, heH, by
          rw [Set.image_congr fun y hy ↦ hf_H y (H.mem_vertexSet_of_mem_edgeSet heH hy),
            Set.image_id']⟩
      · refine Or.inr ⟨coalesceMap u v₁ '' (φ.symm.mapSet g),
          ⟨φ.symm.mapSet g, φ.symm_mapSet_mem_edgeSet hgT₂, rfl⟩, ?_⟩
        rw [hmap_e _ (T₁.subset_vertexSet_of_mem_edgeSet (φ.symm_mapSet_mem_edgeSet hgT₂)),
          φ.mapSet_symm_mapSet (T₂.subset_vertexSet_of_mem_edgeSet hgT₂)]

private noncomputable def isoCoalesceOfEdgeless {H T : Hypergraph V} (hHc : H.IsConnected)
    (hEH : E(H) = ∅) (hd : Disjoint V(H) V(T)) {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(T)) :
    T.Iso (coalesce H u T v) := by
  have hVH : V(H) = {u} := Set.ext fun x ↦ by
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hu⟩
    obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp (hHc.2 hx hu)
    cases p with | nil _ => rfl | cons _ he _ _ _ _ => exact (hEH ▸ he).elim
  refine isoImageEq T (coalesce H u T v) (coalesceMap u v) (injOn_coalesceMap_disj hu hd) ?_
  ext x
  · simp only [image_vertexSet, coalesce_vertexSet, hVH, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_image]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hxu ↦ ⟨v, hv, (coalesceMap_self u v).trans hxu.symm⟩) id⟩
  · simp [image_edgeSet, coalesce_edgeSet, hEH]

private lemma exists_vert_two_incEdges {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T)
    (hsz : 2 ≤ T.size) :
    ∃ w ∈ V(T), ∃ e₁ ∈ T.incEdges w, ∃ e₂ ∈ T.incEdges w, e₁ ≠ e₂ := by
  have hnot_sub : ¬ E(T).Subsingleton := fun hsub ↦ by
    have hle : E(T).ncard ≤ 1 := by
      rcases hsub.eq_empty_or_singleton with h | ⟨e, h⟩ <;> simp [h]
    rw [← size_def] at hle; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Set.not_subsingleton_iff.mp hnot_sub
  obtain ⟨a, ha⟩ := hT.isKGraph.hasNonemptyEdges (by omega) e₁ he₁
  obtain ⟨b, hb⟩ := hT.isKGraph.hasNonemptyEdges (by omega) e₂ he₂
  obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp (hT.isConnected.2
    (T.mem_vertexSet_of_mem_edgeSet he₁ ha) (T.mem_vertexSet_of_mem_edgeSet he₂ hb))
  have hstep : ∀ {x y : V} (q : T.Walk x y) {f₁ : Set V}, f₁ ∈ E(T) → x ∈ f₁ → f₁ ≠ e₂ →
      y ∈ e₂ → ∃ w ∈ V(T), ∃ g₁ ∈ T.incEdges w, ∃ g₂ ∈ T.incEdges w, g₁ ≠ g₂ := by
    intro x y q; induction q with
    | nil hx =>
      intro f₁ hf₁ hxf hne' hxe₂
      exact ⟨_, hx, f₁, ⟨hf₁, hxf⟩, e₂, ⟨he₂, hxe₂⟩, hne'⟩
    | @cons a c _ g hg ha' hc' _ r ih =>
      intro f₁ hf₁ haf hne' hye₂
      by_cases hgf : g = f₁
      · exact ih hf₁ (hgf ▸ hc') hne' hye₂
      · exact ⟨a, T.mem_vertexSet_of_mem_edgeSet hf₁ haf, f₁, ⟨hf₁, haf⟩, g, ⟨hg, ha'⟩,
          Ne.symm hgf⟩
  exact hstep p he₁ ha hne hb

end PrivateHelpers

/-! ### Lemma 4.1 (`\label{degreeonelemma}`): Shifting a Coalesced Subgraph off a Degree-1 Vertex -/

section DegreeOneLemma

variable {V : Type*}

private lemma shiftHypergraph_coalesce_eq {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hH : IsKGraph k H) (hdisj : Disjoint V(G) V(H)) {u v w : V}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) (huv : u ≠ v)
    (hadj : ∃ e ∈ E(G), u ∈ e ∧ v ∈ e) (hdv : G.degree v = 1) :
    shiftHypergraph (coalesce G v H w) u v = coalesce G u H w := by
  classical
  obtain ⟨e₀, he₀G, hue₀, hve₀⟩ := hadj
  have hinc_v : G.incEdges v = {e₀} := by
    obtain ⟨e', he'⟩ := Set.ncard_eq_one.mp hdv
    have he₀_eq : e₀ = e' := Set.mem_singleton_iff.mp (he' ▸ (⟨he₀G, hve₀⟩ : e₀ ∈ G.incEdges v))
    exact he₀_eq ▸ he'
  let C := coalesce G v H w
  have huC : u ∈ V(C) := mem_coalesce_vertexSet_left hu
  have hshift_G : ∀ g ∈ E(G), shiftEdge C u v g = g := fun g hg ↦ by
    by_cases hvg : v ∈ g
    · have hge₀ : g = e₀ := Set.mem_singleton_iff.mp (hinc_v ▸ (⟨hg, hvg⟩ : g ∈ G.incEdges v))
      exact shiftEdge_of_mem_left (hge₀ ▸ hue₀)
    · exact shiftEdge_of_notMem_right hvg
  have hshift_H : ∀ f ∈ E(H), shiftEdge C u v (coalesceMap v w '' f) = coalesceMap u w '' f := by
    intro f hf
    by_cases hwf : w ∈ f
    · have hvf : v ∈ coalesceMap v w '' f := ⟨w, hwf, coalesceMap_self v w⟩
      have huf : u ∉ coalesceMap v w '' f := notMem_coalesceMap_image_of_ne hdisj hu huv hf
      have hsdiff : ((coalesceMap v w '' f) \ {v}) ∪ {u} = coalesceMap u w '' f :=
        coalesceMap_image_sdiff_union hdisj u hv hf hwf
      have hnotC : ((coalesceMap v w '' f) \ {v}) ∪ {u} ∉ E(C) := by
        rw [hsdiff, coalesce_edgeSet]; rintro (hG' | ⟨g, hg, hgf⟩)
        · exact coalesceMap_image_notMem_edgeSet hk hH hdisj hf hG'
        · have hu_mem : u ∈ coalesceMap u w '' f := ⟨w, hwf, coalesceMap_self u w⟩
          exact notMem_coalesceMap_image_of_ne hdisj hu huv hg (hgf.symm ▸ hu_mem)
      rw [shiftEdge_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨huC, hvf, huf, hnotC⟩).elim, hsdiff]
    · have hvf : v ∉ coalesceMap v w '' f := by
        rw [coalesceMap_image_eq_self_of_notMem hwf]
        exact fun h ↦ Set.disjoint_left.mp hdisj hv (H.mem_vertexSet_of_mem_edgeSet hf h)
      rw [shiftEdge_of_notMem_right hvf, coalesceMap_image_eq_self_of_notMem hwf,
        coalesceMap_image_eq_self_of_notMem hwf]
  ext x
  · rw [shiftHypergraph_vertexSet, coalesce_vertexSet_of_mem hv H w,
      coalesce_vertexSet_of_mem hu H w]
  · simp only [mem_shiftHypergraph_edgeSet, coalesce_edgeSet, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨g, (hg | ⟨f, hf, rfl⟩), rfl⟩
      · exact Or.inl (by rw [hshift_G g hg]; exact hg)
      · exact Or.inr ⟨f, hf, (hshift_H f hf).symm⟩
    · rintro (hg | ⟨f, hf, rfl⟩)
      · exact ⟨x, Or.inl hg, hshift_G x hg⟩
      · exact ⟨coalesceMap v w '' f, Or.inr ⟨f, hf, rfl⟩, hshift_H f hf⟩

/-- Moving a coalesced connected `k`-graph `H` (`|E(H)| ≥ 1`) along an edge of a connected
`k`-graph `G` from a degree-`1` vertex `v` to an adjacent vertex `u` of degree `> 1` strictly
increases the largest matching root. -/
theorem largestMatchingRoot_coalesce_lt_of_deg_one {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hG : IsKGraph k G) (hH : IsKGraph k H) (hGc : G.IsConnected) (hHc : H.IsConnected)
    (hdisj : Disjoint V(G) V(H)) {u v w : V} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (hw : w ∈ V(H))
    (hEH : E(H).Nonempty) (hadj : ∃ e ∈ E(G), u ∈ e ∧ v ∈ e) (hdu : 1 < G.degree u)
    (hdv : G.degree v = 1) :
    largestMatchingRoot k (coalesce G v H w) < largestMatchingRoot k (coalesce G u H w) := by
  have huv : u ≠ v := fun h ↦ by rw [h, hdv] at hdu; omega
  obtain ⟨e₀, he₀G, hue₀, hve₀⟩ := hadj
  have hinc_v : G.incEdges v = {e₀} := by
    obtain ⟨e', he'⟩ := Set.ncard_eq_one.mp hdv
    have he₀_eq : e₀ = e' := Set.mem_singleton_iff.mp (he' ▸ (⟨he₀G, hve₀⟩ : e₀ ∈ G.incEdges v))
    exact he₀_eq ▸ he'
  have he_ex : ∃ e ∈ G.incEdges u, e ≠ e₀ := by
    by_contra hall; push Not at hall
    have hle := (Set.ncard_le_ncard (fun e he ↦ Set.mem_singleton_iff.mpr (hall e he))
      (Set.finite_singleton e₀)).trans_eq (Set.ncard_singleton e₀)
    rw [← degree_def] at hle; omega
  obtain ⟨e, he_inc, hee₀⟩ := he_ex
  have hve_not : v ∉ e := fun hve ↦
    hee₀ (Set.mem_singleton_iff.mp (hinc_v ▸ (⟨he_inc.1, hve⟩ : e ∈ G.incEdges v)))
  obtain ⟨f₀, hf₀H, hwf₀⟩ :=
    exists_mem_edgeSet_of_mem_vertexSet hHc (hH.hasNonemptyEdges (by omega)) hEH hw
  let C := coalesce G v H w
  let f := coalesceMap v w '' f₀
  have hC : IsKGraph k C := hG.coalesce hH hv w hdisj
  have hCc : C.IsConnected := IsConnected.coalesce hGc hHc hv hw
  have heC : e ∈ C.incEdges u := ⟨mem_coalesce_edgeSet_left he_inc.1, he_inc.2⟩
  have hfC : f ∈ C.incEdges v :=
    ⟨mem_coalesce_edgeSet_right hf₀H, ⟨w, hwf₀, coalesceMap_self v w⟩⟩
  have hdisj_ef : Disjoint e f := Set.disjoint_left.mpr fun x hxe ⟨y, hyf₀, hyx⟩ ↦ by
    by_cases hyw : y = w
    · rw [hyw, coalesceMap_self] at hyx; exact hve_not (hyx ▸ hxe)
    · rw [coalesceMap_of_ne hyw] at hyx
      exact Set.disjoint_left.mp hdisj (G.mem_vertexSet_of_mem_edgeSet he_inc.1 hxe)
        (hyx ▸ H.mem_vertexSet_of_mem_edgeSet hf₀H hyf₀)
  have he_partner : (e \ {u}) ∪ {v} ∉ E(C) := by
    rw [coalesce_edgeSet]; rintro (hG' | ⟨g₀, hg₀, hge⟩)
    · have hve' : v ∈ (e \ {u}) ∪ {v} := Or.inr rfl
      have heq₀ : (e \ {u}) ∪ {v} = e₀ :=
        Set.mem_singleton_iff.mp (hinc_v ▸ (⟨hG', hve'⟩ : _ ∈ G.incEdges v))
      have hue' : u ∈ (e \ {u}) ∪ {v} := heq₀ ▸ hue₀
      exact hue'.elim (fun h ↦ h.2 rfl) huv
    · obtain ⟨y, hyg₀, hyw⟩ := exists_mem_ne_of_two_le hk hH hg₀ w
      have hy_mem : y ∈ (e \ {u}) ∪ {v} := hge ▸ ⟨y, hyg₀, coalesceMap_of_ne hyw⟩
      have hyG : y ∈ V(G) :=
        hy_mem.elim (fun h ↦ G.mem_vertexSet_of_mem_edgeSet he_inc.1 h.1) (fun h ↦ h ▸ hv)
      exact Set.disjoint_left.mp hdisj hyG (H.mem_vertexSet_of_mem_edgeSet hg₀ hyg₀)
  have hf_partner : (f \ {v}) ∪ {u} ∉ E(C) := by
    rw [coalesceMap_image_sdiff_union hdisj u hv hf₀H hwf₀, coalesce_edgeSet]
    rintro (hG' | ⟨g₀, hg₀, hgf⟩)
    · exact coalesceMap_image_notMem_edgeSet hk hH hdisj hf₀H hG'
    · have hu_mem : u ∈ coalesceMap u w '' f₀ := ⟨w, hwf₀, coalesceMap_self u w⟩
      exact notMem_coalesceMap_image_of_ne hdisj hu huv hg₀ (hgf.symm ▸ hu_mem)
  rw [← shiftHypergraph_coalesce_eq hk hH hdisj hu hv huv ⟨e₀, he₀G, hue₀, hve₀⟩ hdv]
  exact largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges hk hC hCc
    (mem_coalesce_vertexSet_left hu) (mem_coalesce_vertexSet_left hv)
    heC hfC hdisj_ef he_partner hf_partner

end DegreeOneLemma

/-! ### Lemma 4.2 (`\label{pendanttreelemma}`): Coalesced `k`-Trees vs. Coalesced `k`-Stars -/

section PendantTreeLemma

universe u
variable {V : Type u}

/-- A hypergraph `S` is a *`k`-star with `m` edges centered at `s`* if `S` is a `k`-tree of size
`m`, `s ∈ V(S)`, and every hyperedge of `S` contains `s`. -/
def IsKStarWithCenter (k m : ℕ) (S : Hypergraph V) (s : V) : Prop :=
  IsKTree k S ∧ S.size = m ∧ s ∈ V(S) ∧ ∀ e ∈ E(S), s ∈ e

lemma isKStarWithCenter_def (k m : ℕ) (S : Hypergraph V) (s : V) :
    IsKStarWithCenter k m S s ↔ IsKTree k S ∧ S.size = m ∧ s ∈ V(S) ∧ ∀ e ∈ E(S), s ∈ e :=
  Iff.rfl

@[simp, grind =] theorem isKStarWithCenter_iff {k m : ℕ} {S : Hypergraph V} {s : V} :
    IsKStarWithCenter k m S s ↔ IsKTree k S ∧ S.size = m ∧ s ∈ V(S) ∧ ∀ e ∈ E(S), s ∈ e :=
  Iff.rfl

theorem IsKStarWithCenter.isKTree {k m : ℕ} {S : Hypergraph V} {s : V}
    (h : IsKStarWithCenter k m S s) : IsKTree k S := h.1

theorem IsKStarWithCenter.size_eq {k m : ℕ} {S : Hypergraph V} {s : V}
    (h : IsKStarWithCenter k m S s) : S.size = m := h.2.1

theorem IsKStarWithCenter.mem_vertexSet {k m : ℕ} {S : Hypergraph V} {s : V}
    (h : IsKStarWithCenter k m S s) : s ∈ V(S) := h.2.2.1

theorem IsKStarWithCenter.mem_of_mem_edgeSet {k m : ℕ} {S : Hypergraph V} {s : V}
    (h : IsKStarWithCenter k m S s) {e : Set V} (he : e ∈ E(S)) : s ∈ e := h.2.2.2 e he

/-- The canonical `k`-star `kStar k m` (`2 ≤ k`) is a `k`-star with `m` edges centered at
`kStar_center k m`. -/
theorem isKStarWithCenter_kStar {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    IsKStarWithCenter k m (kStar k m) (kStar_center k m) :=
  ⟨isKTree_kStar hk m, kStar_size hk m, kStar_center_mem_vertexSet k m, fun _ he ↦ by
    obtain ⟨i, rfl⟩ := mem_kStar_edgeSet_iff.mp he; exact kStar_center_mem_kStarEdge k m i⟩

/-- Any `k`-star `S` of size `m` centered at `s` (`2 ≤ k`) is isomorphic to `kStar k m` via an
isomorphism sending `s` to `kStar_center k m`. -/
theorem IsKStarWithCenter.exists_iso_kStar {k m : ℕ} (hk : 2 ≤ k) {S : Hypergraph V} {s : V}
    (hS : IsKStarWithCenter k m S s) :
    ∃ φ : S.Iso (kStar k m), (φ.toEquiv ⟨s, hS.mem_vertexSet⟩).1 = kStar_center k m := by
  obtain ⟨hT, rfl, hs, hall⟩ := isKStarWithCenter_iff.mp hS
  exact (isKStarWithCenter_iff_exists_iso hk hs).mp ⟨hT, hall⟩

private lemma exists_rooted_iso_of_isKStarWithCenter {k m : ℕ} (hk : 2 ≤ k) {S₁ S₂ : Hypergraph V}
    {s₁ s₂ : V} (h₁ : IsKStarWithCenter k m S₁ s₁) (h₂ : IsKStarWithCenter k m S₂ s₂) :
    ∃ φ : S₁.Iso S₂, (φ.toEquiv ⟨s₁, h₁.mem_vertexSet⟩).1 = s₂ := by
  obtain ⟨φ₁, hφ₁⟩ := h₁.exists_iso_kStar hk
  obtain ⟨φ₂, hφ₂⟩ := h₂.exists_iso_kStar hk
  refine ⟨φ₁.trans φ₂.symm, ?_⟩
  change (φ₂.toEquiv.symm (φ₁.toEquiv ⟨s₁, h₁.mem_vertexSet⟩)).1 = s₂
  have heq : φ₁.toEquiv ⟨s₁, h₁.mem_vertexSet⟩ = φ₂.toEquiv ⟨s₂, h₂.mem_vertexSet⟩ :=
    Subtype.ext (hφ₁.trans hφ₂.symm)
  rw [heq, Equiv.symm_apply_apply]

private lemma split_kTree_at_childTree {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T)
    {v : V} {e : Set V} (he : e ∈ T.incEdges v) {z : V} (hz : z ∈ e \ {v}) :
    let T₂ := childTree T v e z
    let T₁ : Hypergraph V := T.induce (V(T) \ (V(T₂) \ {z}))
    IsKTree k T₁ ∧ IsKTree k T₂ ∧ V(T) = V(T₁) ∪ V(T₂) ∧ V(T₁) ∩ V(T₂) = {z} ∧
      E(T) = E(T₁) ∪ E(T₂) ∧ Disjoint E(T₁) E(T₂) ∧ v ∈ V(T₁) ∧ v ∉ V(T₂) ∧
      z ∈ V(T₁) ∧ z ∈ V(T₂) ∧ e ∈ E(T₁) ∧ T₁.incEdges z = {e} ∧ T₁.degree z = 1 := by
  intro T₂ T₁
  have hT₂ : IsKTree k T₂ := hT.isKTree_childTree hk he hz
  have hzT₂ : z ∈ V(T₂) := hT.mem_childTree_vertexSet_self he hz
  have hv_not₂ : v ∉ V(T₂) := hT.notMem_childTree_vertexSet_root v e z
  have hcut : ∀ g ∈ E(T) \ E(T₂), g ∩ V(T₂) ⊆ {z} := fun g ⟨hgT, hg₂⟩ x ⟨hxg, hxT₂⟩ ↦ by
    by_contra hxz
    have hinc := hT.incEdges_childTree_of_ne he hz hxT₂ hxz
    have hg_inc : g ∈ T₂.incEdges x := hinc.symm ▸ (⟨hgT, hxg⟩ : g ∈ T.incEdges x)
    exact hg₂ hg_inc.1
  have hVT₁ : V(T₁) = V(T) \ (V(T₂) \ {z}) := by
    ext x; simp only [T₁, induce_vertexSet, Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩
  have hET₁ : E(T₁) = E(T) \ E(T₂) := by
    ext g; simp only [T₁, mem_induce_edgeSet_iff, Set.mem_sdiff]
    refine ⟨fun ⟨hgT, hsub⟩ ↦ ⟨hgT, fun hg₂ ↦ ?_⟩,
      fun ⟨hgT, hg₂⟩ ↦ ⟨hgT, fun x hxg ↦ ⟨T.mem_vertexSet_of_mem_edgeSet hgT hxg,
        fun ⟨hx₂, hxz⟩ ↦ hxz (hcut g ⟨hgT, hg₂⟩ ⟨hxg, hx₂⟩)⟩⟩⟩
    obtain ⟨y, hyg, hyz⟩ := exists_mem_ne_of_two_le hk hT₂.isKGraph hg₂ z
    exact (hsub hyg).2 ⟨T₂.mem_vertexSet_of_mem_edgeSet hg₂ hyg, hyz⟩
  have hsub₂ : T₂.IsSubhypergraph T := hT.isSubhypergraph_childTree v e z
  have hVu : V(T) = V(T₁) ∪ V(T₂) := by
    rw [hVT₁]; ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ (em (x ∈ V(T₂))).symm.imp (fun h ↦ ⟨hx, fun h' ↦ h h'.1⟩) id,
      fun h ↦ h.elim And.left fun hx₂ ↦ hsub₂.1 hx₂⟩
  have hVi : V(T₁) ∩ V(T₂) = {z} := by
    rw [hVT₁]; ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨_, hnot⟩, hx₂⟩ ↦ by_contra fun hxz ↦ hnot ⟨hx₂, hxz⟩, ?_⟩
    rintro rfl; exact ⟨⟨hsub₂.1 hzT₂, fun h ↦ h.2 rfl⟩, hzT₂⟩
  have hEu : E(T) = E(T₁) ∪ E(T₂) := by
    rw [hET₁]; ext g; simp only [Set.mem_union, Set.mem_sdiff]
    exact ⟨fun hg ↦ (em (g ∈ E(T₂))).symm.imp (⟨hg, ·⟩) id,
      fun h ↦ h.elim And.left fun hg₂ ↦ hsub₂.2 hg₂⟩
  have hdE : Disjoint E(T₁) E(T₂) := hET₁ ▸ Set.disjoint_sdiff_left
  have hvT₁ : v ∈ V(T₁) := hVT₁ ▸ ⟨T.mem_vertexSet_of_mem_edgeSet he.1 he.2, fun h ↦ hv_not₂ h.1⟩
  have hzT₁ : z ∈ V(T₁) := hVT₁ ▸ ⟨hsub₂.1 hzT₂, fun h ↦ h.2 rfl⟩
  have heT₁ : e ∈ E(T₁) :=
    hET₁ ▸ ⟨he.1, fun he₂ ↦ hv_not₂ (T₂.mem_vertexSet_of_mem_edgeSet he₂ he.2)⟩
  have hT₁_inc_z : T₁.incEdges z = {e} := by
    have hT_inc := hT.incEdges_eq_insert_childTree he hz
    ext g; simp only [mem_incEdges_iff, hET₁, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hgT, hg₂⟩, hzg⟩
      have hg_in : g ∈ T.incEdges z := ⟨hgT, hzg⟩
      rw [hT_inc.1] at hg_in
      rcases Set.mem_insert_iff.mp hg_in with rfl | hg_inc
      · rfl
      · exact (hg₂ hg_inc.1).elim
    · rintro rfl
      exact ⟨⟨he.1, fun he₂ ↦ hv_not₂ (T₂.mem_vertexSet_of_mem_edgeSet he₂ he.2)⟩, hz.1⟩
  have hT₁_deg_z : T₁.degree z = 1 := by rw [degree_def, hT₁_inc_z, Set.ncard_singleton]
  have hT₁_k : IsKGraph k T₁ := hT.isKGraph.of_isSubhypergraph (T.isSubhypergraph_induce _)
  have hT₁_conn : T₁.IsConnected := by
    have hreach : ∀ x ∈ V(T₁), T₁.VertReachable z x := fun x hx ↦ by
      obtain ⟨p, hp, -⟩ := hT.isConnected.exists_isPath_length_eq_dist (hsub₂.1 hzT₂)
        ((T.isSubhypergraph_induce _).1 hx)
      have hall := forall_edges_left_of_nodup_vertices hVi.le hEu.le p hp.1 hzT₁ hx
      exact vertReachable_iff_exists_walk.mpr ⟨liftWalkEdges p hx hall⟩
    exact ⟨⟨z, hzT₁⟩, fun x hx y hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩
  have hT₁_acyc : T₁.IsAcyclic := fun _ w hw ↦
    hT.isAcyclic (w.ofSubhypergraph (T.isSubhypergraph_induce _))
      ⟨by simpa using hw.1, by simpa using hw.2.1, by simpa using hw.2.2⟩
  have hT₁ : IsKTree k T₁ := isKTree_iff.mpr ⟨hT₁_k, hT₁_conn, hT₁_k.hasNonemptyEdges (by omega),
    hT₁_acyc⟩
  exact ⟨hT₁, hT₂, hVu, hVi, hEu, hdE, hvT₁, hv_not₂, hzT₁, hzT₂, heT₁, hT₁_inc_z, hT₁_deg_z⟩

private lemma kTree_shift_childTree_step {k : ℕ} (hk : 2 ≤ k) {H T : Hypergraph V} {u v : V}
    (hH : IsKGraph k H) (hHc : H.IsConnected) (hEH : E(H).Nonempty) (hT : IsKTree k T)
    (hdisj : Disjoint V(H) V(T)) (hu : u ∈ V(H)) (hv : v ∈ V(T))
    {f : Set V} (hf : f ∈ E(T)) (hvf : v ∉ f) :
    ∃ T' : Hypergraph V, IsKTree k T' ∧ T'.size = T.size ∧ v ∈ V(T') ∧ Disjoint V(H) V(T') ∧
      {g ∈ E(T') | v ∉ g}.ncard < {g ∈ E(T) | v ∉ g}.ncard ∧
      largestMatchingRoot k (coalesce H u T v) < largestMatchingRoot k (coalesce H u T' v) := by
  classical
  obtain ⟨a, haf⟩ := hT.isKGraph.hasNonemptyEdges (by omega) f hf
  have ha_del : a ∈ V(deleteVert T v) := by
    rw [deleteVert_vertexSet]; exact ⟨T.mem_vertexSet_of_mem_edgeSet hf haf, fun h ↦ hvf (h ▸ haf)⟩
  rw [← hT.iUnion_childTree_vertexSet hv] at ha_del
  simp only [Set.mem_iUnion, exists_prop] at ha_del
  obtain ⟨e, he, z, hz, haC⟩ := ha_del
  let T₂ := childTree T v e z
  let T₁ := T.induce (V(T) \ (V(T₂) \ {z}))
  obtain ⟨hT₁, hT₂, hVu, hVi, hEu, -, hvT₁, hv_not₂, hzT₁, hzT₂, heT₁, hT₁_inc_z, -⟩ :=
    split_kTree_at_childTree hk hT he hz
  have hfT₂ : f ∈ E(T₂) := by
    have hfe : f ≠ e := fun h ↦ hvf (h ▸ he.2)
    have hf_del : f ∈ E(T.deleteEdge e) := mem_deleteEdge_edgeSet_iff.mpr ⟨hf, hfe⟩
    rw [show T₂ = T.induce ((T.deleteEdge e).componentOf z) from
      hT.childTree_eq_induce_deleteEdge he hz, mem_induce_edgeSet_iff]
    rw [hT.childTree_vertexSet he hz] at haC
    exact ⟨hf, fun y hyf ↦ mem_componentOf_iff.mpr
      ((mem_componentOf_iff.mp haC).trans (VertReachable.of_mem_edgeSet hf_del haf hyf))⟩
  let T' := shiftHypergraph T v z
  have hT_shift_T₁ : ∀ g ∈ E(T₁), shiftEdge T v z g = g := fun g hg ↦ by
    by_cases hzg : z ∈ g
    · have hge : g = e := Set.mem_singleton_iff.mp (hT₁_inc_z ▸ (⟨hg, hzg⟩ : g ∈ T₁.incEdges z))
      exact shiftEdge_of_mem_left (hge ▸ he.2)
    · exact shiftEdge_of_notMem_right hzg
  have hT_shift_T₂ : ∀ g ∈ E(T₂), shiftEdge T v z g = coalesceMap v z '' g := fun g hg ↦ by
    have hvg : v ∉ g := fun hm ↦ hv_not₂ (T₂.mem_vertexSet_of_mem_edgeSet hg hm)
    by_cases hzg : z ∈ g
    · have hsdiff : (g \ {z}) ∪ {v} = coalesceMap v z '' g := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · rintro (⟨hxg, hxz⟩ | hxv)
          · exact ⟨x, hxg, coalesceMap_of_ne hxz⟩
          · rw [hxv]; exact ⟨z, hzg, coalesceMap_self v z⟩
        · rintro ⟨y, hyg, rfl⟩
          by_cases hyz : y = z
          · exact Or.inr (by rw [hyz, coalesceMap_self])
          · rw [coalesceMap_of_ne hyz]; exact Or.inl ⟨hyg, hyz⟩
      have hnotT : (g \ {z}) ∪ {v} ∉ E(T) := by
        intro hmem
        rcases (hEu ▸ hmem) with h1 | h2
        · obtain ⟨y, hyg, hyz⟩ := exists_mem_ne_of_two_le hk hT₂.isKGraph hg z
          have hyT₁ : y ∈ V(T₁) := T₁.mem_vertexSet_of_mem_edgeSet h1 (Or.inl ⟨hyg, hyz⟩)
          exact hyz (Set.mem_singleton_iff.mp
            (hVi ▸ ⟨hyT₁, T₂.mem_vertexSet_of_mem_edgeSet hg hyg⟩))
        · exact hv_not₂ (T₂.mem_vertexSet_of_mem_edgeSet h2 (Or.inr rfl))
      rw [shiftEdge_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hv, hzg, hvg, hnotT⟩).elim, hsdiff]
    · rw [shiftEdge_of_notMem_right hzg, coalesceMap_image_eq_self_of_notMem hzg]
  let T₂' := T₂.image (coalesceMap v z)
  have hinj_vz : Set.InjOn (coalesceMap v z) V(T₂) := by
    intro x hx y hy hxy
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · exact hxz.trans hyz.symm
    · rw [hxz, coalesceMap_self, coalesceMap_of_ne hyz] at hxy
      rw [← hxy] at hy; exact (hv_not₂ hy).elim
    · rw [hyz, coalesceMap_self, coalesceMap_of_ne hxz] at hxy
      rw [hxy] at hx; exact (hv_not₂ hx).elim
    · rwa [coalesceMap_of_ne hxz, coalesceMap_of_ne hyz] at hxy
  have hT₂' : IsKTree k T₂' := (Iso.isKTree_iff (isoImageOfInjOn T₂ _ hinj_vz)).mp hT₂
  have hVT'_u : V(T') = V(T₁) ∪ V(T₂') := by
    rw [shiftHypergraph_vertexSet, hVu]; ext x
    simp only [T₂', image_vertexSet, Set.mem_union, Set.mem_image]
    constructor
    · rintro (hx₁ | hx₂)
      · exact Or.inl hx₁
      · by_cases hxz : x = z
        · exact Or.inl (hxz ▸ hzT₁)
        · exact Or.inr ⟨x, hx₂, coalesceMap_of_ne hxz⟩
    · rintro (hx₁ | ⟨y, hy₂, rfl⟩)
      · exact Or.inl hx₁
      · by_cases hyz : y = z
        · exact Or.inl (by rw [hyz, coalesceMap_self]; exact hvT₁)
        · exact Or.inr (by rwa [coalesceMap_of_ne hyz])
  have hVT'_i : V(T₁) ∩ V(T₂') = {v} := by
    ext x; simp only [T₂', image_vertexSet, Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hxv ↦ by rw [hxv]; exact ⟨hvT₁, z, hzT₂, coalesceMap_self v z⟩⟩
    rintro ⟨hx₁, y, hy₂, rfl⟩
    by_cases hyz : y = z
    · rw [hyz, coalesceMap_self]
    · rw [coalesceMap_of_ne hyz] at hx₁
      exact (hyz (Set.mem_singleton_iff.mp (hVi ▸ ⟨hx₁, hy₂⟩))).elim
  have hET'_u : E(T') = E(T₁) ∪ E(T₂') := by
    ext x; simp only [T', T₂', mem_shiftHypergraph_edgeSet, image_edgeSet, Set.mem_union,
      Set.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rcases (hEu ▸ hg) with hg₁ | hg₂
      · exact Or.inl (by rw [hT_shift_T₁ g hg₁]; exact hg₁)
      · exact Or.inr ⟨g, hg₂, (hT_shift_T₂ g hg₂).symm⟩
    · rintro (hg₁ | ⟨g, hg₂, rfl⟩)
      · exact ⟨x, hEu ▸ Or.inl hg₁, hT_shift_T₁ x hg₁⟩
      · exact ⟨g, hEu ▸ Or.inr hg₂, hT_shift_T₂ g hg₂⟩
  have hT' : IsKTree k T' := isKTree_of_single_cut hk hT₁ hT₂' hVT'_u hVT'_i hET'_u
  have hcount_lt : {g ∈ E(T') | v ∉ g}.ncard < {g ∈ E(T) | v ∉ g}.ncard := by
    let A := {g ∈ E(T) | v ∉ g}
    let A' := {g ∈ E(T') | v ∉ g}
    obtain ⟨f₀, hf₀₂, hzf₀⟩ :=
      exists_mem_edgeSet_of_mem_vertexSet hT₂.isConnected (hT₂.isKGraph.hasNonemptyEdges (by omega))
        ⟨f, hfT₂⟩ hzT₂
    have hsubA : A' ⊆ shiftEdge T v z '' A := by
      rintro _ ⟨hg', hv_not⟩
      obtain ⟨g, hgT, rfl⟩ := mem_shiftHypergraph_edgeSet.mp hg'
      exact ⟨g, ⟨hgT, fun hvg ↦ hv_not (by rwa [shiftEdge_of_mem_left hvg])⟩, rfl⟩
    have hnot_f₀ : shiftEdge T v z f₀ ∉ A' := fun hm ↦ by
      have hm2 := hm.2; rw [hT_shift_T₂ f₀ hf₀₂] at hm2
      exact hm2 ⟨z, hzf₀, coalesceMap_self v z⟩
    have hf₀_in : shiftEdge T v z f₀ ∈ shiftEdge T v z '' A :=
      ⟨f₀, ⟨hEu ▸ Or.inr hf₀₂, fun h ↦ hv_not₂ (T₂.mem_vertexSet_of_mem_edgeSet hf₀₂ h)⟩, rfl⟩
    have hfinA : A.Finite := hT.isKGraph.finite_edgeSet.subset (Set.sep_subset E(T) _)
    have hlt := Set.ncard_lt_ncard ⟨hsubA, fun h ↦ hnot_f₀ (h hf₀_in)⟩ (hfinA.image _)
    rwa [((injOn_shiftEdge T v z).mono (Set.sep_subset E(T) _)).ncard_image] at hlt
  -- Apply Lemma 4.1 to `G_hat = coalesce H u T₁ v` and `T₂` embedded disjointly in `V ⊕ V`
  let G_hat := coalesce H u T₁ v
  have hd_HT₁ : Disjoint V(H) V(T₁) := hdisj.mono_right (hVu ▸ Set.subset_union_left)
  have hG_hat : IsKGraph k G_hat := hH.coalesce hT₁.isKGraph hu v hd_HT₁
  have hG_hat_c : G_hat.IsConnected := IsConnected.coalesce hHc hT₁.isConnected hu hvT₁
  let G_inl : Hypergraph (V ⊕ V) := G_hat.image Sum.inl
  let T₂_inr : Hypergraph (V ⊕ V) := T₂.image Sum.inr
  let φG : G_hat.Iso G_inl := isoImageOfInjOn G_hat Sum.inl Sum.inl_injective.injOn
  let φT₂ : T₂.Iso T₂_inr := isoImageOfInjOn T₂ Sum.inr Sum.inr_injective.injOn
  have hdisj_sum : Disjoint (Sum.inl '' V(G_hat)) (Sum.inr '' V(T₂)) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
  have hu_Ghat : u ∈ V(G_hat) := mem_coalesce_vertexSet_left hu
  have hz_Ghat : z ∈ V(G_hat) := by
    rw [coalesce_vertexSet_of_mem hu T₁ v]; exact Or.inr ⟨hzT₁, hz.2⟩
  have hGhat_adj : ∃ g ∈ E(G_hat), u ∈ g ∧ z ∈ g :=
    ⟨coalesceMap u v '' e, mem_coalesce_edgeSet_right heT₁,
      ⟨v, he.2, coalesceMap_self u v⟩, ⟨z, hz.1, coalesceMap_of_ne hz.2⟩⟩
  have hGhat_deg_u : 1 < G_hat.degree u := by
    obtain ⟨h₀, hh₀, huh₀⟩ :=
      exists_mem_edgeSet_of_mem_vertexSet hHc (hH.hasNonemptyEdges (by omega)) hEH hu
    let e_u := coalesceMap u v '' e
    have hne : h₀ ≠ e_u := fun heq ↦
      coalesceMap_image_notMem_edgeSet hk hT₁.isKGraph hd_HT₁ heT₁ (heq ▸ hh₀)
    have hsub : ({h₀, e_u} : Set (Set V)) ⊆ G_hat.incEdges u := by
      rintro g (rfl | rfl)
      · exact ⟨mem_coalesce_edgeSet_left hh₀, huh₀⟩
      · exact ⟨mem_coalesce_edgeSet_right heT₁, ⟨v, he.2, coalesceMap_self u v⟩⟩
    have hle := Set.ncard_le_ncard hsub (G_hat.finite_incEdges hG_hat.finite_vertexSet u)
    rw [Set.ncard_pair hne, ← degree_def] at hle; omega
  have hGhat_deg_z : G_hat.degree z = 1 := by
    have hinc : G_hat.incEdges z = {coalesceMap u v '' e} := by
      ext g; simp only [G_hat, mem_incEdges_iff, coalesce_edgeSet, Set.mem_union, Set.mem_image,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hgH | ⟨g₀, hg₀, rfl⟩, hzg⟩
        · exact (Set.disjoint_left.mp hd_HT₁ (H.mem_vertexSet_of_mem_edgeSet hgH hzg) hzT₁).elim
        · have hzg₀ : z ∈ g₀ := by
            rcases hzg with ⟨x, hxg₀, hxz⟩
            by_cases hxv : x = v
            · rw [hxv, coalesceMap_self] at hxz
              exact (Set.disjoint_left.mp hd_HT₁ (hxz ▸ hu) hzT₁).elim
            · rw [coalesceMap_of_ne hxv] at hxz; exact hxz ▸ hxg₀
          have hg₀e : g₀ = e :=
            Set.mem_singleton_iff.mp (hT₁_inc_z ▸ (⟨hg₀, hzg₀⟩ : g₀ ∈ T₁.incEdges z))
          rw [hg₀e]
      · rintro rfl; exact ⟨Or.inr ⟨e, heT₁, rfl⟩, ⟨z, hz.1, coalesceMap_of_ne hz.2⟩⟩
    rw [degree_def, hinc, Set.ncard_singleton]
  have hlt_sum : largestMatchingRoot k (coalesce G_inl (Sum.inl z) T₂_inr (Sum.inr z)) <
      largestMatchingRoot k (coalesce G_inl (Sum.inl u) T₂_inr (Sum.inr z)) := by
    refine largestMatchingRoot_coalesce_lt_of_deg_one hk
      ((Iso.isKGraph_iff φG).mp hG_hat) ((Iso.isKGraph_iff φT₂).mp hT₂.isKGraph)
      (φG.isConnected_iff.mp hG_hat_c) (φT₂.isConnected_iff.mp hT₂.isConnected) hdisj_sum
      ⟨u, hu_Ghat, rfl⟩ ⟨z, hz_Ghat, rfl⟩ ⟨z, hzT₂, rfl⟩
      ⟨Sum.inr '' f, ⟨f, hfT₂, rfl⟩⟩ ?_ ?_ ?_
    · obtain ⟨g, hg, hug, hzg⟩ := hGhat_adj
      exact ⟨Sum.inl '' g, ⟨g, hg, rfl⟩, ⟨u, hug, rfl⟩, ⟨z, hzg, rfl⟩⟩
    · have := Iso.degree_eq φG ⟨u, hu_Ghat⟩
      change G_inl.degree (Sum.inl u) = G_hat.degree u at this; omega
    · have := Iso.degree_eq φG ⟨z, hz_Ghat⟩
      change G_inl.degree (Sum.inl z) = G_hat.degree z at this; omega
  -- Single-cut isomorphisms for `coalesce H u T v` and `coalesce H u T' v`
  have hVu₁ : V(coalesce H u T v) = V(G_hat) ∪ V(T₂) := by
    rw [coalesce_vertexSet, hVu, Set.image_union, ← Set.union_assoc, ← coalesce_vertexSet,
      coalesceMap_image_eq_self_of_notMem hv_not₂]
  have hVi₁ : V(G_hat) ∩ V(T₂) = {z} := by
    rw [coalesce_vertexSet_of_mem hu T₁ v]; ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxH | ⟨hx₁, _⟩, hx₂⟩
      · exact (Set.disjoint_left.mp hdisj hxH (hVu ▸ Or.inr hx₂)).elim
      · exact Set.mem_singleton_iff.mp (hVi ▸ ⟨hx₁, hx₂⟩)
    · rintro rfl; exact ⟨Or.inr ⟨hzT₁, hz.2⟩, hzT₂⟩
  have hEu₁ : E(coalesce H u T v) = E(G_hat) ∪ E(T₂) := by
    rw [coalesce_edgeSet, hEu, Set.image_union, ← Set.union_assoc, ← coalesce_edgeSet]
    congr 1; ext g; simp only [Set.mem_image]
    refine ⟨fun ⟨g₀, hg₀, h⟩ ↦ ?_, fun hg ↦ ⟨g, hg, coalesceMap_image_eq_self_of_notMem
      fun hm ↦ hv_not₂ (T₂.mem_vertexSet_of_mem_edgeSet hg hm)⟩⟩
    rw [coalesceMap_image_eq_self_of_notMem
      fun hm ↦ hv_not₂ (T₂.mem_vertexSet_of_mem_edgeSet hg₀ hm)] at h
    exact h ▸ hg₀
  have hiso₁ : (coalesce H u T v).Iso (coalesce G_inl (Sum.inl z) T₂_inr (Sum.inr z)) :=
    isoSingleCutToCoalesce hVu₁ hVi₁ hEu₁ Sum.inl_injective.injOn Sum.inr_injective.injOn hdisj_sum
  have hcomp : ∀ x ∈ V(T₂), coalesceMap u v (coalesceMap v z x) = coalesceMap u z x := by
    intro x hx₂; by_cases hxz : x = z
    · rw [hxz, coalesceMap_self, coalesceMap_self, coalesceMap_self]
    · have hxv : x ≠ v := fun h ↦ by rw [h] at hx₂; exact hv_not₂ hx₂
      rw [coalesceMap_of_ne hxz, coalesceMap_of_ne hxv, coalesceMap_of_ne hxz]
  let T₂'' := T₂.image (coalesceMap u z)
  have hVu₂ : V(coalesce H u T' v) = V(G_hat) ∪ V(T₂'') := by
    rw [coalesce_vertexSet, hVT'_u, Set.image_union, ← Set.union_assoc, ← coalesce_vertexSet]
    congr 1; simp only [T₂', T₂'', image_vertexSet, Set.image_image]
    exact Set.image_congr hcomp
  have hVi₂ : V(G_hat) ∩ V(T₂'') = {u} := by
    ext x; simp only [T₂'', image_vertexSet, Set.mem_inter_iff, Set.mem_image,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hxu ↦ by rw [hxu]; exact ⟨hu_Ghat, z, hzT₂, coalesceMap_self u z⟩⟩
    rintro ⟨hxG, y, hy₂, rfl⟩
    by_cases hyz : y = z
    · rw [hyz, coalesceMap_self]
    · rw [coalesceMap_of_ne hyz] at hxG
      exact (hyz (Set.mem_singleton_iff.mp (hVi₁ ▸ ⟨hxG, hy₂⟩))).elim
  have hEu₂ : E(coalesce H u T' v) = E(G_hat) ∪ E(T₂'') := by
    rw [coalesce_edgeSet, hET'_u, Set.image_union, ← Set.union_assoc, ← coalesce_edgeSet]
    congr 1; ext g; simp only [T₂', T₂'', image_edgeSet, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
      exact ⟨g₀, hg₀, by
        rw [Set.image_image]
        exact Set.image_congr fun y hy ↦ (hcomp y (T₂.mem_vertexSet_of_mem_edgeSet hg₀ hy)).symm⟩
    · rintro ⟨g₀, hg₀, rfl⟩
      exact ⟨coalesceMap v z '' g₀, ⟨g₀, hg₀, rfl⟩, by
        rw [Set.image_image]
        exact Set.image_congr fun y hy ↦ hcomp y (T₂.mem_vertexSet_of_mem_edgeSet hg₀ hy)⟩
  let jB : V → V ⊕ V := fun x ↦ Sum.inr (if x = u then z else x)
  have hjB_comp : ∀ y ∈ V(T₂), jB (coalesceMap u z y) = Sum.inr y := fun y hy₂ ↦ by
    dsimp only [jB]; by_cases hyz : y = z
    · rw [hyz, coalesceMap_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · have hyu : y ≠ u := fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hu) (hVu ▸ Or.inr hy₂)
      rw [coalesceMap_of_ne hyz, ite_eq_right_iff.mpr fun h ↦ (hyu h).elim]
  have hjB_inj : Set.InjOn jB V(T₂'') := by
    rintro _ ⟨x, hx₂, rfl⟩ _ ⟨y, hy₂, rfl⟩ hxy
    rw [hjB_comp x hx₂, hjB_comp y hy₂] at hxy; rw [Sum.inr_injective hxy]
  have hT₂''_img : T₂''.image jB = T₂_inr := by
    ext x
    · simp only [T₂'', T₂_inr, image_vertexSet, Set.image_image]
      rw [Set.image_congr hjB_comp]
    · simp only [T₂'', T₂_inr, image_edgeSet, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, by
          rw [Set.image_image]
          exact Set.image_congr fun y hy ↦
            (hjB_comp y (T₂.mem_vertexSet_of_mem_edgeSet hg hy)).symm⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨coalesceMap u z '' g, ⟨g, hg, rfl⟩, by
          rw [Set.image_image]
          exact Set.image_congr fun y hy ↦ hjB_comp y (T₂.mem_vertexSet_of_mem_edgeSet hg hy)⟩
  have hdisj_sum' : Disjoint (Sum.inl '' V(G_hat)) (jB '' V(T₂'')) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
  have hiso₂ : (coalesce H u T' v).Iso (coalesce G_inl (Sum.inl u) T₂_inr (Sum.inr z)) := by
    have h := isoSingleCutToCoalesce hVu₂ hVi₂ hEu₂ Sum.inl_injective.injOn hjB_inj hdisj_sum'
    have hjBu : jB u = Sum.inr z := by simp [jB]
    rwa [hT₂''_img, hjBu] at h
  refine ⟨T', hT', shiftHypergraph_size T v z, ?_, ?_, hcount_lt, ?_⟩
  · rwa [shiftHypergraph_vertexSet]
  · rwa [shiftHypergraph_vertexSet]
  · rw [Iso.largestMatchingRoot_eq hiso₁, Iso.largestMatchingRoot_eq hiso₂]
    exact hlt_sum

private lemma coalesce_kTree_nonempty_induction {k m : ℕ} (hk : 2 ≤ k) {H S : Hypergraph V}
    {u v s : V} (hH : IsKGraph k H) (hHc : H.IsConnected) (hEH : E(H).Nonempty)
    (hS : IsKStarWithCenter k m S s) (hdisjHS : Disjoint V(H) V(S)) (hu : u ∈ V(H)) :
    ∀ n : ℕ, ∀ T : Hypergraph V, IsKTree k T → T.size = m → v ∈ V(T) →
      Disjoint V(H) V(T) → {g ∈ E(T) | v ∉ g}.ncard = n →
      (n = 0 → Nonempty ((coalesce H u T v).Iso (coalesce H u S s))) ∧
      (0 < n → largestMatchingRoot k (coalesce H u T v) <
        largestMatchingRoot k (coalesce H u S s)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT hTm hv hdisjHT hcard
    have hfin : {g ∈ E(T) | v ∉ g}.Finite :=
      hT.isKGraph.finite_edgeSet.subset (Set.sep_subset E(T) _)
    constructor
    · intro hn0
      have hemp : {g ∈ E(T) | v ∉ g} = ∅ := (Set.ncard_eq_zero hfin).mp (hcard.trans hn0)
      have hT_star : IsKStarWithCenter k m T v := ⟨hT, hTm, hv, fun g hg ↦ by
        by_contra hvg; exact Set.eq_empty_iff_forall_notMem.mp hemp g ⟨hg, hvg⟩⟩
      obtain ⟨φ, hφ⟩ := exists_rooted_iso_of_isKStarWithCenter hk hT_star hS
      exact ⟨coalesceIsoOfRootedIso hu hv hdisjHT hdisjHS φ hφ⟩
    · intro hnpos
      obtain ⟨f, hfT, hvf⟩ := (Set.ncard_pos hfin).mp (hcard.symm ▸ hnpos)
      obtain ⟨T', hT', hT'm, hvT', hdisjHT', hlt_c, hlt_r⟩ :=
        kTree_shift_childTree_step hk hH hHc hEH hT hdisjHT hu hv hfT hvf
      have hih := ih _ (hcard ▸ hlt_c) T' hT' (hT'm.trans hTm) hvT' hdisjHT' rfl
      rcases Nat.eq_zero_or_pos {g ∈ E(T') | v ∉ g}.ncard with h0 | hpos
      · obtain ⟨φ⟩ := hih.1 h0
        exact hlt_r.trans_eq (Iso.largestMatchingRoot_eq φ)
      · exact hlt_r.trans (hih.2 hpos)

/-- If `E(H)` is nonempty and a coalesced `k`-tree `T` of size `m` is not a `k`-star centered at
`v`, then coalescing `T` at `v` yields strictly smaller largest matching root than coalescing a
`k`-star `S` of size `m` at its center `s`. -/
theorem largestMatchingRoot_coalesce_kTree_lt_kStar_of_not_isKStarWithCenter {k m : ℕ}
    (hk : 2 ≤ k) {H T S : Hypergraph V} {u v s : V} (hH : IsKGraph k H) (hHc : H.IsConnected)
    (hEH : E(H).Nonempty) (hT : IsKTree k T) (hTm : T.size = m)
    (hS : IsKStarWithCenter k m S s) (hdisjHT : Disjoint V(H) V(T))
    (hdisjHS : Disjoint V(H) V(S)) (hu : u ∈ V(H)) (hv : v ∈ V(T))
    (hnot : ¬ IsKStarWithCenter k m T v) :
    largestMatchingRoot k (coalesce H u T v) < largestMatchingRoot k (coalesce H u S s) := by
  have hne : {g ∈ E(T) | v ∉ g}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnot ⟨hT, hTm, hv, fun g hg ↦ by
      by_contra hvg; exact Set.eq_empty_iff_forall_notMem.mp hemp g ⟨hg, hvg⟩⟩
  have hfin : {g ∈ E(T) | v ∉ g}.Finite :=
    hT.isKGraph.finite_edgeSet.subset (Set.sep_subset E(T) _)
  exact (coalesce_kTree_nonempty_induction hk hH hHc hEH hS hdisjHS hu _ T hT hTm hv hdisjHT rfl).2
    ((Set.ncard_pos hfin).mpr hne)

private lemma largestMatchingRoot_kTree_lt_kStar_of_not_iso {k m : ℕ} (hk : 2 ≤ k)
    {T : Hypergraph V} (hT : IsKTree k T) (hTm : T.size = m)
    (hnot : ¬ Nonempty (T.Iso (kStar k m))) :
    largestMatchingRoot k T < largestMatchingRoot k (kStar k m) := by
  have hnot_star : ∀ w ∈ V(T), ¬ ∀ g ∈ E(T), w ∈ g := fun w hw hall ↦ by
    obtain ⟨φ, _⟩ := (isKStarWithCenter_iff_exists_iso hk hw).mp ⟨hT, hall⟩
    exact hnot ⟨hTm ▸ φ⟩
  have hm2 : 2 ≤ T.size := by
    by_contra hlt; push Not at hlt
    rcases (by omega : T.size = 0 ∨ T.size = 1) with h0 | h1
    · obtain ⟨w, hw⟩ := hT.isConnected.1
      have hE0 : E(T) = ∅ := (Set.ncard_eq_zero hT.isKGraph.finite_edgeSet).mp h0
      exact hnot_star w hw fun g hg ↦ (hE0 ▸ hg).elim
    · obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp h1
      have heT : e ∈ E(T) := he_eq ▸ Set.mem_singleton e
      obtain ⟨w, hwe⟩ := hT.isKGraph.hasNonemptyEdges (by omega) e heT
      exact hnot_star w (T.mem_vertexSet_of_mem_edgeSet heT hwe) fun g hg ↦
        (Set.mem_singleton_iff.mp (he_eq ▸ hg) ▸ hwe)
  obtain ⟨w, hwT, e₁, he₁, e₂, he₂, he12⟩ := exists_vert_two_incEdges hk hT hm2
  obtain ⟨u, hue₁, huw⟩ := exists_mem_ne_of_two_le hk hT.isKGraph he₁.1 w
  let T₂ := childTree T u e₁ w
  let T₁ := T.induce (V(T) \ (V(T₂) \ {w}))
  obtain ⟨hT₁, hT₂, hVu, hVi, hEu, hdE, -, -, hwT₁, hwT₂, he₁T₁, -, -⟩ :=
    split_kTree_at_childTree hk hT ⟨he₁.1, hue₁⟩ ⟨he₁.2, huw.symm⟩
  have he₂T₂ : e₂ ∈ E(T₂) := by
    have hinc := (hT.incEdges_eq_insert_childTree ⟨he₁.1, hue₁⟩ ⟨he₁.2, huw.symm⟩).1
    rcases Set.mem_insert_iff.mp (hinc ▸ he₂) with rfl | hmem
    · exact (he12 rfl).elim
    · exact hmem.1
  let m₁ := T₁.size; let m₂ := T₂.size
  have hm_sum : m₁ + m₂ = m := by
    rw [← hTm, size_def, hEu,
      Set.ncard_union_eq hdE hT₁.isKGraph.finite_edgeSet hT₂.isKGraph.finite_edgeSet]; rfl
  let W := (V ⊕ V) ⊕
    (ULift.{u} (Unit ⊕ (Fin m₁ × Fin (k - 1))) ⊕ ULift.{u} (Unit ⊕ (Fin m₂ × Fin (k - 1))))
  let i₁ : V → W := fun x ↦ Sum.inl (Sum.inl x)
  let i₂ : V → W := fun x ↦ Sum.inl (Sum.inr x)
  let j₁ : (Unit ⊕ (Fin m₁ × Fin (k - 1))) → W := fun x ↦ Sum.inr (Sum.inl (ULift.up x))
  let j₂ : (Unit ⊕ (Fin m₂ × Fin (k - 1))) → W := fun x ↦ Sum.inr (Sum.inr (ULift.up x))
  have hi₁ : Function.Injective i₁ := fun _ _ h ↦ Sum.inl_injective (Sum.inl_injective h)
  have hi₂ : Function.Injective i₂ := fun _ _ h ↦ Sum.inr_injective (Sum.inl_injective h)
  have hj₁ : Function.Injective j₁ := fun _ _ h ↦
    ULift.up_injective (Sum.inl_injective (Sum.inr_injective h))
  have hj₂ : Function.Injective j₂ := fun _ _ h ↦
    ULift.up_injective (Sum.inr_injective (Sum.inr_injective h))
  let A₁ := T₁.image i₁; let A₂ := T₂.image i₂
  let S₁ := (kStar k m₁).image j₁; let S₂ := (kStar k m₂).image j₂
  let φA₁ : T₁.Iso A₁ := isoImageOfInjOn T₁ i₁ hi₁.injOn
  let φA₂ : T₂.Iso A₂ := isoImageOfInjOn T₂ i₂ hi₂.injOn
  let φS₁ : (kStar k m₁).Iso S₁ := isoImageOfInjOn (kStar k m₁) j₁ hj₁.injOn
  let φS₂ : (kStar k m₂).Iso S₂ := isoImageOfInjOn (kStar k m₂) j₂ hj₂.injOn
  have hA₁ : IsKTree k A₁ := (Iso.isKTree_iff φA₁).mp hT₁
  have hA₂ : IsKTree k A₂ := (Iso.isKTree_iff φA₂).mp hT₂
  have hS₁_t : IsKTree k S₁ := (Iso.isKTree_iff φS₁).mp (isKTree_kStar hk m₁)
  have hS₂_t : IsKTree k S₂ := (Iso.isKTree_iff φS₂).mp (isKTree_kStar hk m₂)
  let w₁ := i₁ w; let w₂ := i₂ w
  let c₁ := j₁ (kStar_center k m₁); let c₂ := j₂ (kStar_center k m₂)
  have hS₁ : IsKStarWithCenter k m₁ S₁ c₁ :=
    ⟨hS₁_t, φS₁.size_eq.symm.trans (kStar_size hk m₁), ⟨_, kStar_center_mem_vertexSet k m₁, rfl⟩,
      fun g hg ↦ by
        rw [image_edgeSet] at hg; obtain ⟨_, hf, rfl⟩ := hg
        obtain ⟨idx, rfl⟩ := mem_kStar_edgeSet_iff.mp hf
        exact ⟨_, kStar_center_mem_kStarEdge k m₁ idx, rfl⟩⟩
  have hS₂ : IsKStarWithCenter k m₂ S₂ c₂ :=
    ⟨hS₂_t, φS₂.size_eq.symm.trans (kStar_size hk m₂), ⟨_, kStar_center_mem_vertexSet k m₂, rfl⟩,
      fun g hg ↦ by
        rw [image_edgeSet] at hg; obtain ⟨_, hf, rfl⟩ := hg
        obtain ⟨idx, rfl⟩ := mem_kStar_edgeSet_iff.mp hf
        exact ⟨_, kStar_center_mem_kStarEdge k m₂ idx, rfl⟩⟩
  have hd_A1A2 : Disjoint V(A₁) V(A₂) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
    exact Sum.inl_ne_inr (Sum.inl_injective (h1.trans h2.symm))
  have hd_A1S2 : Disjoint V(A₁) V(S₂) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
    exact Sum.inl_ne_inr (h1.trans h2.symm)
  have hd_S2S1 : Disjoint V(S₂) V(S₁) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
    exact Sum.inr_ne_inl (Sum.inr_injective (h1.trans h2.symm))
  have hEA₁ : E(A₁).Nonempty := ⟨i₁ '' e₁, ⟨e₁, he₁T₁, rfl⟩⟩
  have hES₂ : E(S₂).Nonempty := by
    have hm₂_pos : 0 < m₂ := (Set.ncard_pos hT₂.isKGraph.finite_edgeSet).mpr ⟨e₂, he₂T₂⟩
    exact ⟨j₂ '' kStarEdge k m₂ ⟨0, hm₂_pos⟩,
      ⟨kStarEdge k m₂ ⟨0, hm₂_pos⟩, mem_kStar_edgeSet_iff.mpr ⟨⟨0, hm₂_pos⟩, rfl⟩, rfl⟩⟩
  have hiso_T : T.Iso (coalesce A₁ w₁ A₂ w₂) :=
    isoSingleCutToCoalesce hVu hVi hEu hi₁.injOn hi₂.injOn hd_A1A2
  have hiso_S : Nonempty ((coalesce S₂ c₂ S₁ c₁).Iso (kStar k m)) := by
    let S₁' := S₁.image (coalesceMap c₂ c₁)
    have hS₁'_t : IsKTree k S₁' :=
      (Iso.isKTree_iff (isoImageOfInjOn S₁ _ (injOn_coalesceMap_disj hS₂.mem_vertexSet hd_S2S1))).mp
        hS₁_t
    have hVi_S : V(S₂) ∩ V(S₁') = {c₂} := by
      ext x; simp only [S₁', image_vertexSet, Set.mem_inter_iff, Set.mem_image,
        Set.mem_singleton_iff]
      refine ⟨?_, fun hxc ↦ by
        rw [hxc]; exact ⟨hS₂.mem_vertexSet, c₁, hS₁.mem_vertexSet, coalesceMap_self c₂ c₁⟩⟩
      rintro ⟨hx₂, y, hy₁, rfl⟩
      by_cases hyc : y = c₁
      · rw [hyc, coalesceMap_self]
      · rw [coalesceMap_of_ne hyc] at hx₂; exact (Set.disjoint_left.mp hd_S2S1 hx₂ hy₁).elim
    have hCS_tree : IsKTree k (coalesce S₂ c₂ S₁ c₁) :=
      isKTree_of_single_cut hk hS₂_t hS₁'_t (coalesce_vertexSet S₂ c₂ S₁ c₁) hVi_S
        (coalesce_edgeSet S₂ c₂ S₁ c₁)
    have hCS_sz : (coalesce S₂ c₂ S₁ c₁).size = m := by
      rw [coalesce_size hk hS₂_t.isKGraph hS₁_t.isKGraph hS₂.mem_vertexSet c₁ hd_S2S1, hS₂.size_eq,
        hS₁.size_eq, add_comm, hm_sum]
    have hCS_all : ∀ g ∈ E(coalesce S₂ c₂ S₁ c₁), c₂ ∈ g := fun g hg ↦ by
      rw [coalesce_edgeSet] at hg
      rcases hg with hg₂ | ⟨f, hf₁, rfl⟩
      · exact hS₂.mem_of_mem_edgeSet hg₂
      · exact ⟨c₁, hS₁.mem_of_mem_edgeSet hf₁, coalesceMap_self c₂ c₁⟩
    obtain ⟨φ, _⟩ :=
      (isKStarWithCenter_iff_exists_iso hk (mem_coalesce_vertexSet_left hS₂.mem_vertexSet)).mp
        ⟨hCS_tree, hCS_all⟩
    exact ⟨hCS_sz ▸ φ⟩
  obtain ⟨φ_S⟩ := hiso_S
  have hstep1 := coalesce_kTree_nonempty_induction hk hA₁.isKGraph hA₁.isConnected hEA₁ hS₂ hd_A1S2
    ⟨w, hwT₁, rfl⟩ _ A₂ hA₂ φA₂.size_eq.symm ⟨w, hwT₂, rfl⟩ hd_A1A2 rfl
  have hstep2 := coalesce_kTree_nonempty_induction hk hS₂_t.isKGraph hS₂_t.isConnected hES₂ hS₁
    hd_S2S1 hS₂.mem_vertexSet _ A₁ hA₁ φA₁.size_eq.symm ⟨w, hwT₁, rfl⟩ hd_A1S2.symm rfl
  have hle1 : largestMatchingRoot k (coalesce A₁ w₁ A₂ w₂) ≤
      largestMatchingRoot k (coalesce A₁ w₁ S₂ c₂) := by
    rcases Nat.eq_zero_or_pos {g ∈ E(A₂) | w₂ ∉ g}.ncard with h0 | hpos
    · obtain ⟨φ⟩ := hstep1.1 h0; exact (Iso.largestMatchingRoot_eq φ).le
    · exact (hstep1.2 hpos).le
  have hle2 : largestMatchingRoot k (coalesce S₂ c₂ A₁ w₁) ≤
      largestMatchingRoot k (coalesce S₂ c₂ S₁ c₁) := by
    rcases Nat.eq_zero_or_pos {g ∈ E(A₁) | w₁ ∉ g}.ncard with h0 | hpos
    · obtain ⟨φ⟩ := hstep2.1 h0; exact (Iso.largestMatchingRoot_eq φ).le
    · exact (hstep2.2 hpos).le
  have hswap : largestMatchingRoot k (coalesce A₁ w₁ S₂ c₂) =
      largestMatchingRoot k (coalesce S₂ c₂ A₁ w₁) :=
    Iso.largestMatchingRoot_eq (coalesceIsoSwap ⟨w, hwT₁, rfl⟩ hS₂.mem_vertexSet hd_A1S2)
  rw [Iso.largestMatchingRoot_eq hiso_T, ← Iso.largestMatchingRoot_eq φ_S]
  have hor : (∃ g ∈ E(T₁), w ∉ g) ∨ (∃ g ∈ E(T₂), w ∉ g) := by
    have hnot_w := hnot_star w hwT; push Not at hnot_w
    obtain ⟨g, hgT, hwg⟩ := hnot_w
    exact (hEu ▸ hgT).elim (fun h1 ↦ Or.inl ⟨g, h1, hwg⟩) (fun h2 ↦ Or.inr ⟨g, h2, hwg⟩)
  rcases hor with ⟨g, hg₁, hwg⟩ | ⟨g, hg₂, hwg⟩
  · have hpos : 0 < {f ∈ E(A₁) | w₁ ∉ f}.ncard :=
      (Set.ncard_pos (hA₁.isKGraph.finite_edgeSet.subset (Set.sep_subset E(A₁) _))).mpr
        ⟨i₁ '' g, ⟨g, hg₁, rfl⟩, fun ⟨x, hxg, hxw⟩ ↦ hwg (hi₁ hxw ▸ hxg)⟩
    exact (hle1.trans_eq hswap).trans_lt (hstep2.2 hpos)
  · have hpos : 0 < {f ∈ E(A₂) | w₂ ∉ f}.ncard :=
      (Set.ncard_pos (hA₂.isKGraph.finite_edgeSet.subset (Set.sep_subset E(A₂) _))).mpr
        ⟨i₂ '' g, ⟨g, hg₂, rfl⟩, fun ⟨x, hxg, hxw⟩ ↦ hwg (hi₂ hxw ▸ hxg)⟩
    exact (hstep1.2 hpos).trans_le (hswap.le.trans hle2)

/-- Every `k`-tree `T` of size `m` (`2 ≤ k`) has largest matching root at most that of the
`k`-star `kStar k m`. -/
theorem largestMatchingRoot_kTree_le_kStar {k m : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) (hTm : T.size = m) :
    largestMatchingRoot k T ≤ largestMatchingRoot k (kStar k m) := by
  by_cases hiso : Nonempty (T.Iso (kStar k m))
  · obtain ⟨φ⟩ := hiso; exact (Iso.largestMatchingRoot_eq φ).le
  · exact (largestMatchingRoot_kTree_lt_kStar_of_not_iso hk hT hTm hiso).le

/-- A `k`-tree `T` of size `m` (`2 ≤ k`) attains the largest matching root of `kStar k m` if and
only if `T` is isomorphic to `kStar k m`. -/
theorem largestMatchingRoot_kTree_eq_kStar_iff {k m : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) (hTm : T.size = m) :
    largestMatchingRoot k T = largestMatchingRoot k (kStar k m) ↔ Nonempty (T.Iso (kStar k m)) :=
  ⟨fun heq ↦ by_contra fun hnot ↦
      (largestMatchingRoot_kTree_lt_kStar_of_not_iso hk hT hTm hnot).ne heq,
    fun ⟨φ⟩ ↦ Iso.largestMatchingRoot_eq φ⟩

/-- Coalescing a `k`-tree `T` of size `m` onto a vertex-disjoint connected `k`-graph `H` gives
largest matching root at most that of coalescing a `k`-star `S` of size `m` at its center `s`. -/
theorem largestMatchingRoot_coalesce_kTree_le_kStar {k m : ℕ} (hk : 2 ≤ k)
    {H T S : Hypergraph V} {u v s : V} (hH : IsKGraph k H) (hHc : H.IsConnected)
    (hT : IsKTree k T) (hTm : T.size = m) (hS : IsKStarWithCenter k m S s)
    (hdisjHT : Disjoint V(H) V(T)) (hdisjHS : Disjoint V(H) V(S))
    (hu : u ∈ V(H)) (hv : v ∈ V(T)) :
    largestMatchingRoot k (coalesce H u T v) ≤ largestMatchingRoot k (coalesce H u S s) := by
  rcases E(H).eq_empty_or_nonempty with hEH0 | hEH
  · have φT := isoCoalesceOfEdgeless hHc hEH0 hdisjHT hu hv
    have φS := isoCoalesceOfEdgeless hHc hEH0 hdisjHS hu hS.mem_vertexSet
    obtain ⟨ψS, _⟩ := hS.exists_iso_kStar hk
    rw [← Iso.largestMatchingRoot_eq φT, ← Iso.largestMatchingRoot_eq φS,
      Iso.largestMatchingRoot_eq ψS]
    exact largestMatchingRoot_kTree_le_kStar hk hT hTm
  · by_cases hstar : IsKStarWithCenter k m T v
    · obtain ⟨φ, hφ⟩ := exists_rooted_iso_of_isKStarWithCenter hk hstar hS
      exact (Iso.largestMatchingRoot_eq
        (coalesceIsoOfRootedIso hu hv hdisjHT hdisjHS φ hφ)).le
    · exact (largestMatchingRoot_coalesce_kTree_lt_kStar_of_not_isKStarWithCenter hk hH hHc hEH
        hT hTm hS hdisjHT hdisjHS hu hv hstar).le

/-- Equality holds in the coalesced `k`-tree vs. `k`-star inequality if and only if the two
coalesced `k`-graphs are isomorphic. -/
theorem largestMatchingRoot_coalesce_kTree_eq_kStar_iff {k m : ℕ} (hk : 2 ≤ k)
    {H T S : Hypergraph V} {u v s : V} (hH : IsKGraph k H) (hHc : H.IsConnected)
    (hT : IsKTree k T) (hTm : T.size = m) (hS : IsKStarWithCenter k m S s)
    (hdisjHT : Disjoint V(H) V(T)) (hdisjHS : Disjoint V(H) V(S))
    (hu : u ∈ V(H)) (hv : v ∈ V(T)) :
    largestMatchingRoot k (coalesce H u T v) = largestMatchingRoot k (coalesce H u S s) ↔
      Nonempty ((coalesce H u T v).Iso (coalesce H u S s)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ Iso.largestMatchingRoot_eq φ⟩
  rcases E(H).eq_empty_or_nonempty with hEH0 | hEH
  · have φT := isoCoalesceOfEdgeless hHc hEH0 hdisjHT hu hv
    have φS := isoCoalesceOfEdgeless hHc hEH0 hdisjHS hu hS.mem_vertexSet
    obtain ⟨ψS, _⟩ := hS.exists_iso_kStar hk
    rw [← Iso.largestMatchingRoot_eq φT, ← Iso.largestMatchingRoot_eq φS,
      Iso.largestMatchingRoot_eq ψS] at heq
    obtain ⟨ψT⟩ := (largestMatchingRoot_kTree_eq_kStar_iff hk hT hTm).mp heq
    exact ⟨φT.symm.trans (ψT.trans (ψS.symm.trans φS))⟩
  · have hstar : IsKStarWithCenter k m T v := by_contra fun hnot ↦
      (largestMatchingRoot_coalesce_kTree_lt_kStar_of_not_isKStarWithCenter hk hH hHc hEH hT hTm
        hS hdisjHT hdisjHS hu hv hnot).ne heq
    obtain ⟨φ, hφ⟩ := exists_rooted_iso_of_isKStarWithCenter hk hstar hS
    exact ⟨coalesceIsoOfRootedIso hu hv hdisjHT hdisjHS φ hφ⟩

end PendantTreeLemma

/-! ### Corollary 4.3 (`\label{extremaltreecorollary}`): Li–Shao–Qi Extremal `k`-Tree Theorem -/

section ExtremalTreeCorollary

variable {V : Type*}

/-- Among all `k`-trees of size `m` (`2 ≤ k`), the `k`-star `kStar k m` maximizes the adjacency
spectral radius `ρ(T)`. -/
theorem hypergraphSpectralRadius_kTree_le_kStar {k m : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) (hTm : T.size = m) :
    hypergraphSpectralRadius k T ≤ hypergraphSpectralRadius k (kStar k m) := by
  rw [← hT.largestMatchingRoot_eq_spectralRadius hk,
    ← (isKTree_kStar hk m).largestMatchingRoot_eq_spectralRadius hk]
  exact largestMatchingRoot_kTree_le_kStar hk hT hTm

/-- A `k`-tree `T` of size `m` (`2 ≤ k`) attains the adjacency spectral radius of `kStar k m` if
and only if `T` is isomorphic to `kStar k m`. -/
theorem hypergraphSpectralRadius_kTree_eq_kStar_iff {k m : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) (hTm : T.size = m) :
    hypergraphSpectralRadius k T = hypergraphSpectralRadius k (kStar k m) ↔
      Nonempty (T.Iso (kStar k m)) := by
  rw [← hT.largestMatchingRoot_eq_spectralRadius hk,
    ← (isKTree_kStar hk m).largestMatchingRoot_eq_spectralRadius hk]
  exact largestMatchingRoot_kTree_eq_kStar_iff hk hT hTm

end ExtremalTreeCorollary

end Papers.arxiv_2605_14882
