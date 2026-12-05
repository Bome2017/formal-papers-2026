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

public import Papers.arxiv_2605_14882.WalkTreeSpectrum

import Mathlib.SetTheory.Cardinal.Order

/-!
# Strict Monotonicity under Multi-Vertex Coalescence (Lemma 2.5)

This module formalizes Lemma 2.5 (`\label{treejointgraphslemma}`): coalescing `s ≥ 2` connected
nonempty `k`-graphs attached at distinct vertices `u₁, …, uₛ` of a `k`-tree `T` onto a single
vertex `u ∈ {u₁, …, uₛ}` strictly increases the largest matching root `λ`, proved under standard
Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `largestMatchingRoot_coalesceMulti_lt`: Lemma 2.5 (`\label{treejointgraphslemma}`).

## Source correspondence

- `arXiv:2605.14882v1`, Section 2.3, Lemma 2.5 (`\label{treejointgraphslemma}`, lines 1011–1040).
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section CoalesceMultiMonotonicity

variable {V : Type*}

/-! ### Section 1: Unique walk-tree endpoint correspondence in `k`-trees -/

private lemma exists_walk_of_isConflictFreeSeq {H : Hypergraph V} (lt : V → V → Prop) (u : V) :
    ∀ (P : List (Set V × V)), IsConflictFreeSeq H lt u P →
      ∃ w : H.Walk u (walkSeqEnd u P),
        w.IsPath ∧ w.edges = (P.map Prod.fst).reverse ∧
        w.vertices = u :: (P.map Prod.snd).reverse ∧
        (∀ x ∈ w.vertices, x = walkSeqEnd u P ∨ x ∈ walkSeqForbidden lt u P) ∧
        (∀ f ∈ w.edges, ∃ z ∈ f, z ∈ walkSeqForbidden lt u P)
  | [], hP => by
    rw [walkSeqEnd_nil]
    refine ⟨Walk.nil (isConflictFreeSeq_nil_iff.mp hP),
      Walk.isPath_nil (isConflictFreeSeq_nil_iff.mp hP), rfl, rfl,
      fun _ hx ↦ Or.inl (List.mem_singleton.mp hx),
      fun _ hf ↦ (List.not_mem_nil hf).elim⟩
  | (e, w) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, hw, hd⟩
    obtain ⟨heE, heu⟩ := mem_incEdges_iff.mp he
    obtain ⟨p, hp_path, hp_edges, hp_verts, hp_v, hp_e⟩ :=
      exists_walk_of_isConflictFreeSeq lt u tail htail
    let s := Walk.single e heE heu hw.1 (fun h ↦ hw.2 h.symm)
    have hvert_disj : List.Disjoint p.vertices s.vertices.tail := fun x hxp hxs ↦ by
      have hxw : x = w := by simpa [s] using hxs
      subst hxw
      rcases hp_v x hxp with hwe | hwf
      exacts [hw.2 hwe, Set.disjoint_left.mp hd hw.1 hwf]
    have hedge_disj : List.Disjoint p.edges s.edges := fun f hfp hfs ↦ by
      have hfe : f = e := by simpa [s] using hfs
      subst hfe
      obtain ⟨z, hzf, hzf_forb⟩ := hp_e f hfp
      exact Set.disjoint_left.mp hd hzf hzf_forb
    rw [walkSeqEnd_cons]
    refine ⟨p.append s, hp_path.append (Walk.isPath_single _ _ _ _ _) hvert_disj hedge_disj,
      ?_, ?_, fun x hx ↦ ?_, fun f hf ↦ ?_⟩
    · rw [Walk.edges_append, Walk.edges_single, hp_edges]; simp
    · rw [Walk.vertices_append, Walk.vertices_single, List.tail_cons, ← List.cons_append,
        hp_verts]; simp
    · rw [Walk.mem_vertices_append] at hx
      rcases hx with hxp | hxs
      · rcases hp_v x hxp with rfl | hxf
        · exact Or.inr
            (by rw [walkSeqForbidden_cons]; exact Or.inr (mem_stepForbidden_iff.mpr (Or.inl rfl)))
        · exact Or.inr (by rw [walkSeqForbidden_cons]; exact Or.inl hxf)
      · simp only [s, Walk.vertices_single, List.mem_cons, List.not_mem_nil, or_false] at hxs
        rcases hxs with rfl | rfl
        · exact Or.inr
            (by rw [walkSeqForbidden_cons]; exact Or.inr (mem_stepForbidden_iff.mpr (Or.inl rfl)))
        · exact Or.inl rfl
    · rw [Walk.edges_append, List.mem_append] at hf
      rcases hf with hfp | hfs
      · obtain ⟨z, hzf, hzf_forb⟩ := hp_e f hfp
        exact ⟨z, hzf, by rw [walkSeqForbidden_cons]; exact Or.inl hzf_forb⟩
      · have hfe : f = e := by simpa [s] using hfs
        subst hfe
        exact ⟨walkSeqEnd u tail, heu,
          by rw [walkSeqForbidden_cons]; exact Or.inr (mem_stepForbidden_iff.mpr (Or.inl rfl))⟩

private lemma existsUnique_walkTree_end_of_isKTree {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) (lt : V → V → Prop) {r : V} (hr : r ∈ V(T)) {x : V} (hx : x ∈ V(T)) :
    ∃! P : List (Set V × V), IsConflictFreeSeq T lt r P ∧ walkSeqEnd r P = x := by
  let toFun : V(walkTree T lt r) → V(T) :=
    fun P ↦ ⟨walkSeqEnd r P.1, (mem_walkTree_vertexSet_iff.mp P.2).walkSeqEnd_mem⟩
  have hinj : Function.Injective toFun := by
    intro P₁ P₂ heq
    have hend : walkSeqEnd r P₁.1 = walkSeqEnd r P₂.1 := congrArg Subtype.val heq
    obtain ⟨w₁, hw₁, hw₁_e, hw₁_v, -, -⟩ :=
      exists_walk_of_isConflictFreeSeq lt r P₁.1 (mem_walkTree_vertexSet_iff.mp P₁.2)
    obtain ⟨w₂', hw₂', hw₂'_e, hw₂'_v, -, -⟩ :=
      exists_walk_of_isConflictFreeSeq lt r P₂.1 (mem_walkTree_vertexSet_iff.mp P₂.2)
    have hcast : ∀ {a b : V} (h : a = b) (p : T.Walk r a),
        (h ▸ p).IsPath = p.IsPath ∧ (h ▸ p).edges = p.edges ∧ (h ▸ p).vertices = p.vertices := by
      rintro a _ rfl p; exact ⟨rfl, rfl, rfl⟩
    have hcast₂ := hcast hend.symm w₂'
    let w₂ : T.Walk r (walkSeqEnd r P₁.1) := hend.symm ▸ w₂'
    have hweq : w₁ = w₂ := hT.isHypertree.unique_isPath hw₁ (hcast₂.1.symm ▸ hw₂')
    have hfst : P₁.1.map Prod.fst = P₂.1.map Prod.fst :=
      List.reverse_injective (hw₁_e.symm.trans ((congrArg Walk.edges hweq).trans
        (hcast₂.2.1.trans hw₂'_e)))
    have hsnd : P₁.1.map Prod.snd = P₂.1.map Prod.snd :=
      List.reverse_injective (List.cons.inj (hw₁_v.symm.trans ((congrArg Walk.vertices hweq).trans
        (hcast₂.2.2.trans hw₂'_v)))).2
    apply Subtype.ext
    have hz : ∀ L : List (Set V × V), List.zip (L.map Prod.fst) (L.map Prod.snd) = L := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
    rw [← hz P₁.1, ← hz P₂.1, hfst, hsnd]
  classical
  let _ : Fintype V(T) := hT.isKGraph.finite_vertexSet.fintype
  let _ : Fintype V(walkTree T lt r) :=
    (walkTree_finite_vertexSet hT.isKGraph.finite_vertexSet lt r).fintype
  obtain ⟨φ⟩ := walkTree_iso_of_isKTree hk hT (lt := lt) hr
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, Fintype.card_congr φ.toEquiv⟩
  obtain ⟨P, hP⟩ := hbij.2 ⟨x, hx⟩
  refine ⟨P.1, ⟨mem_walkTree_vertexSet_iff.mp P.2, congrArg Subtype.val hP⟩,
    fun Q ⟨hQ, hQend⟩ ↦ ?_⟩
  have hQeq : (⟨Q, mem_walkTree_vertexSet_iff.mpr hQ⟩ : V(walkTree T lt r)) = P :=
    hinj (Subtype.ext (hQend.trans (congrArg Subtype.val hP).symm))
  exact congrArg Subtype.val hQeq

/-! ### Section 2: Classification of conflict-free walks in `coalesceMulti T u F v` -/

private lemma isSubhypergraph_coalesceMulti_left {s : ℕ} (T : Hypergraph V) (u : Fin s → V)
    (F : Fin s → Hypergraph V) (v : Fin s → V) :
    T.IsSubhypergraph (coalesceMulti T u F v) :=
  ⟨by rw [coalesceMulti_vertexSet]; exact Set.subset_union_left,
   by rw [coalesceMulti_edgeSet]; exact Set.subset_union_left⟩

private noncomputable def mapCoalesceEdges (a b : V) (Q : List (Set V × V)) : List (Set V × V) :=
  Q.map fun p ↦ (coalesceMap a b '' p.1, p.2)

private lemma walkSeqEnd_mapCoalesceEdges_append {a b r : V} {Q P_T : List (Set V × V)}
    (hQ : Q ≠ []) :
    walkSeqEnd r (mapCoalesceEdges a b Q ++ P_T) = walkSeqEnd b Q := by
  cases Q with
  | nil => exact (hQ rfl).elim
  | cons p _ =>
    rcases p with ⟨e, x⟩
    simp [mapCoalesceEdges]

private lemma v0_mem_walkSeqForbidden_of_ne {F : Hypergraph V} {lt : V → V → Prop} {v₀ : V} :
    ∀ {Q : List (Set V × V)}, Q ≠ [] → IsConflictFreeSeq F lt v₀ Q →
      v₀ ∈ walkSeqForbidden lt v₀ Q
  | [], hQ, _ => (hQ rfl).elim
  | (_, _) :: tail, _, hQ => by
    cases tail with
    | nil =>
      rw [walkSeqForbidden_cons]
      exact Or.inr (mem_stepForbidden_iff.mpr (Or.inl (walkSeqEnd_nil v₀).symm))
    | cons p t =>
      rw [walkSeqForbidden_cons]
      exact Or.inl (v0_mem_walkSeqForbidden_of_ne (List.cons_ne_nil p t)
        (isConflictFreeSeq_cons_iff.mp hQ).1)

private lemma walkSeqEnd_not_eq_root_of_isConflictFreeSeq {F : Hypergraph V} {lt : V → V → Prop}
    {v₀ : V} : ∀ {Q : List (Set V × V)}, Q ≠ [] → IsConflictFreeSeq F lt v₀ Q →
      walkSeqEnd v₀ Q ∈ V(F) ∧ walkSeqEnd v₀ Q ≠ v₀
  | [], hQ, _ => (hQ rfl).elim
  | [(e, x)], _, hQ => by
    rw [walkSeqEnd_cons]
    rcases isConflictFreeSeq_cons_iff.mp hQ with ⟨_, he, hx, _⟩
    rw [walkSeqEnd_nil] at hx
    exact ⟨F.mem_vertexSet_of_mem_edgeSet he.1 hx.1, hx.2⟩
  | (e, x) :: (e', x') :: tail, _, hQ => by
    rw [walkSeqEnd_cons]
    rcases isConflictFreeSeq_cons_iff.mp hQ with ⟨htail, he, hx, hd⟩
    have hv₀_forb : v₀ ∈ walkSeqForbidden lt v₀ ((e', x') :: tail) :=
      v0_mem_walkSeqForbidden_of_ne (List.cons_ne_nil _ _) htail
    have hv₀_not_e : v₀ ∉ e := fun hm ↦ Set.disjoint_left.mp hd hm hv₀_forb
    exact ⟨F.mem_vertexSet_of_mem_edgeSet he.1 hx.1, fun h ↦ hv₀_not_e (h ▸ hx.1)⟩

private lemma coalesceMap_image_of_notMem {a b : V} {e : Set V} (hb : b ∉ e) :
    coalesceMap a b '' e = e := by
  ext y; simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, coalesceMap_of_ne (fun h ↦ hb (h ▸ hy))⟩⟩
  have hxb : x ≠ b := fun h ↦ hb (h ▸ hx)
  rw [coalesceMap_of_ne hxb] at hxy
  exact hxy ▸ hx

private lemma injOn_coalesceMap' {T F : Hypergraph V} {a b : V} (ha : a ∈ V(T))
    (hd : Disjoint V(T) V(F)) : Set.InjOn (coalesceMap a b) V(F) := by
  intro x hx y hy heq
  by_cases hxb : x = b <;> by_cases hyb : y = b
  · exact hxb.trans hyb.symm
  · rw [hxb, coalesceMap_self, coalesceMap_of_ne hyb] at heq
    exact (Set.disjoint_left.mp hd (heq ▸ ha) hy).elim
  · rw [hyb, coalesceMap_self, coalesceMap_of_ne hxb] at heq
    exact (Set.disjoint_left.mp hd (heq.symm ▸ ha) hx).elim
  · rwa [coalesceMap_of_ne hxb, coalesceMap_of_ne hyb] at heq

private lemma mapCoalesceEdges_injOn {T F : Hypergraph V} {a b : V} (ha : a ∈ V(T))
    (hd : Disjoint V(T) V(F)) {lt : V → V → Prop} :
    ∀ {Q₁ Q₂ : List (Set V × V)}, IsConflictFreeSeq F lt b Q₁ → IsConflictFreeSeq F lt b Q₂ →
      mapCoalesceEdges a b Q₁ = mapCoalesceEdges a b Q₂ → Q₁ = Q₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [mapCoalesceEdges] at h
  | _ :: _, [], _, _, h => by simp [mapCoalesceEdges] at h
  | (e₁, x₁) :: t₁, (e₂, x₂) :: t₂, h₁, h₂, h => by
    rcases isConflictFreeSeq_cons_iff.mp h₁ with ⟨ht₁, he₁, _, _⟩
    rcases isConflictFreeSeq_cons_iff.mp h₂ with ⟨ht₂, he₂, _, _⟩
    simp only [mapCoalesceEdges, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have he_eq : e₁ = e₂ := (injOn_coalesceMap' ha hd).image_eq_image_iff
      (F.subset_vertexSet_of_mem_edgeSet he₁.1) (F.subset_vertexSet_of_mem_edgeSet he₂.1) |>.mp
      h.1.1
    rw [he_eq, h.1.2, mapCoalesceEdges_injOn ha hd ht₁ ht₂ h.2]

private lemma coalesceMap_sdiff_eq {T F : Hypergraph V} {a b : V} (ha : a ∈ V(T))
    (hd : Disjoint V(T) V(F)) {e : Set V} (he : e ∈ E(F)) :
    (coalesceMap a b '' e) \ {a} = e \ {b} := by
  ext x; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    have hyb : y ≠ b := fun h ↦ hne (h ▸ coalesceMap_self a b)
    rw [coalesceMap_of_ne hyb]; exact ⟨hy, hyb⟩
  · rintro ⟨hx, hxb⟩
    refine ⟨⟨x, hx, coalesceMap_of_ne hxb⟩, fun hxa ↦ ?_⟩
    exact Set.disjoint_left.mp hd (hxa ▸ ha) (F.mem_vertexSet_of_mem_edgeSet he hx)

private lemma mapCoalesceEdges_append_spec {s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    (hu : ∀ i, u i ∈ V(T)) {F : Fin s → Hypergraph V} {v : Fin s → V}
    (hdTF : ∀ i, Disjoint V(T) V(F i)) (lt : V → V → Prop) (r : V) :
    ∀ (i : Fin s) (P_T Q : List (Set V × V)), Q ≠ [] →
      IsConflictFreeSeq T lt r P_T → walkSeqEnd r P_T = u i →
      IsConflictFreeSeq (F i) lt (v i) Q →
      IsConflictFreeSeq (coalesceMulti T u F v) lt r (mapCoalesceEdges (u i) (v i) Q ++ P_T) ∧
      walkSeqForbidden lt r (mapCoalesceEdges (u i) (v i) Q ++ P_T) =
        walkSeqForbidden lt r P_T ∪ {u i} ∪ (walkSeqForbidden lt (v i) Q \ {v i}) := by
  intro i P_T Q hQ hPT hend hcfQ
  let C := coalesceMulti T u F v
  have hPT_C : IsConflictFreeSeq C lt r P_T :=
    isConflictFreeSeq_mono (isSubhypergraph_coalesceMulti_left T u F v) lt r hPT
  induction Q with
  | nil => exact (hQ rfl).elim
  | cons p tail ih =>
    rcases p with ⟨e, x⟩
    rcases isConflictFreeSeq_cons_iff.mp hcfQ with ⟨htail, he, hx, hd⟩
    have hx_ne : x ≠ v i := by
      have := (walkSeqEnd_not_eq_root_of_isConflictFreeSeq
        (List.cons_ne_nil (e, x) tail) hcfQ).2
      rwa [walkSeqEnd_cons] at this
    have hx_eq : coalesceMap (u i) (v i) x = x := coalesceMap_of_ne hx_ne
    have hxu_ne : x ≠ u i := fun h ↦
      Set.disjoint_left.mp (hdTF i) (h ▸ hu i) ((F i).mem_vertexSet_of_mem_edgeSet he.1 hx.1)
    have heC : coalesceMap (u i) (v i) '' e ∈ E(C) := by
      rw [coalesceMulti_edgeSet]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ he.1⟩)
    cases tail with
    | nil =>
      simp only [mapCoalesceEdges, List.map_singleton, List.singleton_append]
      have he_inc : coalesceMap (u i) (v i) '' e ∈ C.incEdges (walkSeqEnd r P_T) := by
        refine ⟨heC, ?_⟩
        rw [hend]
        exact ⟨v i, by simpa using he.2, coalesceMap_self (u i) (v i)⟩
      have hx_mem : x ∈ (coalesceMap (u i) (v i) '' e) \ {walkSeqEnd r P_T} :=
        ⟨⟨x, hx.1, hx_eq⟩, hend ▸ hxu_ne⟩
      have hdisj : Disjoint (coalesceMap (u i) (v i) '' e) (walkSeqForbidden lt r P_T) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ hy_forb
        have hy_T := walkSeqForbidden_subset_vertexSet hPT hy_forb
        by_cases hyv : y = v i
        · subst hyv; rw [coalesceMap_self] at hy_forb
          exact walkSeqEnd_notMem_walkSeqForbidden hPT (hend ▸ hy_forb)
        · rw [coalesceMap_of_ne hyv] at hy_T
          exact Set.disjoint_left.mp (hdTF i) hy_T ((F i).mem_vertexSet_of_mem_edgeSet he.1 hy)
      refine ⟨isConflictFreeSeq_cons_iff.mpr ⟨hPT_C, he_inc, hx_mem, hdisj⟩, ?_⟩
      ext z
      simp only [walkSeqForbidden_cons, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff,
        mem_stepForbidden_iff, walkSeqForbidden_nil, walkSeqEnd_nil, Set.empty_union, hend]
      constructor
      · rintro (hz | (rfl | ⟨⟨⟨y, hy, hyz⟩, hnot⟩, hlt⟩))
        · exact Or.inl (Or.inl hz)
        · exact Or.inl (Or.inr rfl)
        · have hyv : y ≠ v i := fun h ↦ by
            subst h; rw [coalesceMap_self] at hyz; exact hnot (Or.inl hyz.symm)
          rw [coalesceMap_of_ne hyv] at hyz; subst hyz
          refine Or.inr ⟨Or.inr ⟨⟨hy, fun hm ↦ hnot (hm.elim (fun h ↦ (hyv h).elim)
            (fun h ↦ Or.inr h))⟩, hlt⟩, hyv⟩
      · rintro ((hz | rfl) | ⟨hr | ⟨⟨hze, hnot⟩, hlt⟩, hzv⟩)
        · exact Or.inl hz
        · exact Or.inr (Or.inl rfl)
        · exact (hzv hr).elim
        · have hzu : z ≠ u i := fun h ↦
            Set.disjoint_left.mp (hdTF i) (h ▸ hu i) ((F i).mem_vertexSet_of_mem_edgeSet he.1 hze)
          exact Or.inr (Or.inr ⟨⟨⟨z, hze, coalesceMap_of_ne hzv⟩, fun hm ↦
            hm.elim hzu (fun h ↦ hnot (Or.inr h))⟩, hlt⟩)
    | cons p' t' =>
      obtain ⟨ih_cf, ih_forb⟩ := ih (List.cons_ne_nil p' t') htail
      have hv_forb : v i ∈ walkSeqForbidden lt (v i) (p' :: t') :=
        v0_mem_walkSeqForbidden_of_ne (List.cons_ne_nil p' t') htail
      have hv_not_e : v i ∉ e := fun hm ↦ Set.disjoint_left.mp hd hm hv_forb
      have he_eq : coalesceMap (u i) (v i) '' e = e := coalesceMap_image_of_notMem hv_not_e
      have hend_eq : walkSeqEnd r (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_T) =
          walkSeqEnd (v i) (p' :: t') :=
        walkSeqEnd_mapCoalesceEdges_append (List.cons_ne_nil p' t')
      have he_inc : coalesceMap (u i) (v i) '' e ∈
          C.incEdges (walkSeqEnd r (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_T)) := by
        rw [he_eq, hend_eq]
        exact ⟨by rw [coalesceMulti_edgeSet]
                  exact Or.inr (Set.mem_iUnion.mpr ⟨i, e, he.1, he_eq⟩), he.2⟩
      have hx_mem : x ∈ (coalesceMap (u i) (v i) '' e) \
          {walkSeqEnd r (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_T)} := by
        rw [he_eq, hend_eq]; exact hx
      have hdisj : Disjoint (coalesceMap (u i) (v i) '' e)
          (walkSeqForbidden lt r (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_T)) := by
        rw [he_eq, ih_forb, Set.disjoint_union_right, Set.disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, hd.mono_right Set.sdiff_subset⟩
        · rw [Set.disjoint_left]; intro z hze hz_forb
          exact Set.disjoint_left.mp (hdTF i) (walkSeqForbidden_subset_vertexSet hPT hz_forb)
            ((F i).mem_vertexSet_of_mem_edgeSet he.1 hze)
        · rw [Set.disjoint_singleton_right]; intro hue
          exact Set.disjoint_left.mp (hdTF i) (hu i)
            ((F i).mem_vertexSet_of_mem_edgeSet he.1 hue)
      have hcons_eq : mapCoalesceEdges (u i) (v i) ((e, x) :: p' :: t') ++ P_T =
          (coalesceMap (u i) (v i) '' e, x) :: (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_T) :=
        rfl
      have hcf' : IsConflictFreeSeq C lt r
          (mapCoalesceEdges (u i) (v i) ((e, x) :: p' :: t') ++ P_T) := by
        rw [hcons_eq]
        exact isConflictFreeSeq_cons_iff.mpr ⟨ih_cf, he_inc, hx_mem, hdisj⟩
      refine ⟨hcf', ?_⟩
      rw [hcons_eq, walkSeqForbidden_cons, walkSeqForbidden_cons, ih_forb, hend_eq, he_eq]
      have hstep_not : v i ∉ stepForbidden lt (walkSeqEnd (v i) (p' :: t')) e x := by
        intro hm
        rcases mem_stepForbidden_iff.mp hm with hve | ⟨⟨hve, _⟩, _⟩
        · exact hv_not_e (hve ▸ he.2)
        · exact hv_not_e hve
      ext z; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      have hnot_z : z ∈ stepForbidden lt (walkSeqEnd (v i) (p' :: t')) e x → z ≠ v i :=
        fun hz hzv ↦ hstep_not (hzv ▸ hz)
      tauto

private lemma incEdge_coalesceMulti_of_mem_T {s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    {F : Fin s → Hypergraph V} {v : Fin s → V} (hdTF : ∀ i, Disjoint V(T) V(F i))
    {y : V} (hyT : y ∈ V(T)) {e' : Set V} (he' : e' ∈ (coalesceMulti T u F v).incEdges y) :
    e' ∈ T.incEdges y ∨
      ∃ i e, e ∈ (F i).incEdges (v i) ∧ y = u i ∧ e' = coalesceMap (u i) (v i) '' e := by
  rcases coalesceMulti_edgeSet T u F v ▸ he'.1 with he'T | he'F
  · exact Or.inl ⟨he'T, he'.2⟩
  · rcases Set.mem_iUnion.mp he'F with ⟨i, ⟨e, heF, rfl⟩⟩
    rcases he'.2 with ⟨z, hze, hzy⟩
    have hzv : z = v i := by
      by_contra hzne
      rw [coalesceMap_of_ne hzne] at hzy
      exact Set.disjoint_left.mp (hdTF i) (hzy ▸ hyT)
        ((F i).mem_vertexSet_of_mem_edgeSet heF hze)
    exact Or.inr ⟨i, e, ⟨heF, hzv ▸ hze⟩, by rw [← hzy, hzv, coalesceMap_self], rfl⟩

private lemma incEdge_coalesceMulti_of_tail_F {s : ℕ} {T : Hypergraph V} {u : Fin s → V}
    (hu : ∀ i, u i ∈ V(T)) {F : Fin s → Hypergraph V} {v : Fin s → V}
    (hdTF : ∀ i, Disjoint V(T) V(F i)) (hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j))
    (lt : V → V → Prop) {r : V} {i : Fin s} {P_T Q : List (Set V × V)} (hQ : Q ≠ [])
    (hPT : IsConflictFreeSeq T lt r P_T) (hend : walkSeqEnd r P_T = u i)
    (hcfQ : IsConflictFreeSeq (F i) lt (v i) Q) {e' : Set V}
    (he' : e' ∈ (coalesceMulti T u F v).incEdges
      (walkSeqEnd r (mapCoalesceEdges (u i) (v i) Q ++ P_T)))
    (hd : Disjoint e' (walkSeqForbidden lt r (mapCoalesceEdges (u i) (v i) Q ++ P_T))) :
    e' ∈ (F i).incEdges (walkSeqEnd (v i) Q) ∧ v i ∉ e' ∧
      Disjoint e' (walkSeqForbidden lt (v i) Q) := by
  have hQend := walkSeqEnd_not_eq_root_of_isConflictFreeSeq hQ hcfQ
  have hforb := (mapCoalesceEdges_append_spec hu hdTF lt r i P_T Q hQ hPT hend hcfQ).2
  rw [walkSeqEnd_mapCoalesceEdges_append hQ] at he'
  rcases coalesceMulti_edgeSet T u F v ▸ he'.1 with he'T | he'F
  · exact (Set.disjoint_left.mp (hdTF i) (T.mem_vertexSet_of_mem_edgeSet he'T he'.2) hQend.1).elim
  · rcases Set.mem_iUnion.mp he'F with ⟨j, ⟨e, heF, rfl⟩⟩
    rcases he'.2 with ⟨y, hye, hyend⟩
    have hyne : y ≠ v j := fun h ↦ by
      rw [h, coalesceMap_self] at hyend
      exact Set.disjoint_left.mp (hdTF i) (hyend ▸ hu j) hQend.1
    rw [coalesceMap_of_ne hyne] at hyend
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdFF hne)
        ((F j).mem_vertexSet_of_mem_edgeSet heF hye) (hyend ▸ hQend.1)
    subst hji
    have huj_forb : u j ∈ walkSeqForbidden lt r (mapCoalesceEdges (u j) (v j) Q ++ P_T) := by
      rw [hforb]; exact Or.inl (Or.inr rfl)
    have hv_not_e : v j ∉ e := fun hv_in ↦
      Set.disjoint_left.mp hd ⟨v j, hv_in, coalesceMap_self (u j) (v j)⟩ huj_forb
    have he_img : coalesceMap (u j) (v j) '' e = e := coalesceMap_image_of_notMem hv_not_e
    rw [he_img]
    refine ⟨⟨heF, hyend ▸ hye⟩, hv_not_e, ?_⟩
    rw [Set.disjoint_left]; intro z hze hz_forb
    exact Set.disjoint_left.mp hd (he_img.symm ▸ hze)
      (by rw [hforb]; exact Or.inr ⟨hz_forb, fun h ↦ hv_not_e (h ▸ hze)⟩)

private lemma classify_walkTree_coalesceMulti {s : ℕ} {T : Hypergraph V}
    {u : Fin s → V} (hu : ∀ i, u i ∈ V(T)) {F : Fin s → Hypergraph V} {v : Fin s → V}
    (hdTF : ∀ i, Disjoint V(T) V(F i)) (hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j))
    (lt : V → V → Prop) {r : V} (hrT : r ∈ V(T)) :
    ∀ P : List (Set V × V), IsConflictFreeSeq (coalesceMulti T u F v) lt r P →
      IsConflictFreeSeq T lt r P ∨
        ∃ i P_T Q, Q ≠ [] ∧ IsConflictFreeSeq T lt r P_T ∧ walkSeqEnd r P_T = u i ∧
          IsConflictFreeSeq (F i) lt (v i) Q ∧ P = mapCoalesceEdges (u i) (v i) Q ++ P_T := by
  intro P hP
  induction P with
  | nil => exact Or.inl (isConflictFreeSeq_nil_iff.mpr hrT)
  | cons p tail ih =>
    rcases p with ⟨e', x⟩
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he', hx, hd⟩
    rcases ih htail with htailT | ⟨i, P_T, Q, hQ, hPT, hend, hcfQ, rfl⟩
    · rcases incEdge_coalesceMulti_of_mem_T hdTF htailT.walkSeqEnd_mem he' with
        he'T | ⟨i, e, heF, hend_eq, rfl⟩
      · exact Or.inl (isConflictFreeSeq_cons_iff.mpr ⟨htailT, he'T, hx, hd⟩)
      · have hx' : x ∈ e \ {v i} := by
          rw [← coalesceMap_sdiff_eq (hu i) (hdTF i) heF.1]; rwa [hend_eq] at hx
        have hcf_sing : IsConflictFreeSeq (F i) lt (v i) [(e, x)] :=
          isConflictFreeSeq_cons_iff.mpr
            ⟨isConflictFreeSeq_nil_iff.mpr ((F i).mem_vertexSet_of_mem_edgeSet heF.1 heF.2),
              by rw [walkSeqEnd_nil]; exact heF, by rw [walkSeqEnd_nil]; exact hx',
              by rw [walkSeqForbidden_nil]; exact disjoint_bot_right⟩
        exact Or.inr ⟨i, tail, [(e, x)], List.cons_ne_nil _ _, htailT, hend_eq, hcf_sing, by
          simp [mapCoalesceEdges]⟩
    · obtain ⟨heF, hv_not, hdQ⟩ :=
        incEdge_coalesceMulti_of_tail_F hu hdTF hdFF lt hQ hPT hend hcfQ he' hd
      rw [walkSeqEnd_mapCoalesceEdges_append hQ] at hx
      have hcf_next : IsConflictFreeSeq (F i) lt (v i) ((e', x) :: Q) :=
        isConflictFreeSeq_cons_iff.mpr ⟨hcfQ, heF, hx, hdQ⟩
      refine Or.inr ⟨i, P_T, (e', x) :: Q, List.cons_ne_nil _ _, hPT, hend, hcf_next, ?_⟩
      simp [mapCoalesceEdges, coalesceMap_image_of_notMem hv_not]

/-! ### Section 3: Canonical walk-tree coalescence model and isomorphism -/

private def modelEmb {s : ℕ} (P_u : Fin s → List (Set V × V)) (i : Fin s) :
    List (Set V × V) → List (Set V × V) ⊕ (Fin s × List (Set V × V))
  | [] => Sum.inl (P_u i)
  | a :: t => Sum.inr (i, a :: t)

private lemma modelEmb_injective {s : ℕ} (P_u : Fin s → List (Set V × V)) (i : Fin s) :
    Function.Injective (modelEmb P_u i) := by
  intro a b h
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp only [modelEmb, reduceCtorEq] at h
  | cons a₁ t₁ =>
    cases b with
    | nil => simp only [modelEmb, reduceCtorEq] at h
    | cons a₂ t₂ =>
      simp only [modelEmb, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2

private lemma modelEmb_of_ne_nil {s : ℕ} (P_u : Fin s → List (Set V × V)) (i : Fin s)
    {Q : List (Set V × V)} (hQ : Q ≠ []) : modelEmb P_u i Q = Sum.inr (i, Q) := by
  cases Q with
  | nil => exact (hQ rfl).elim
  | cons _ _ => rfl

private def coalesceWalkModel {s : ℕ} (T : Hypergraph V) (F : Fin s → Hypergraph V)
    (v : Fin s → V) (lt : V → V → Prop) (r : V) (P_u : Fin s → List (Set V × V))
    (hPu : ∀ i, IsConflictFreeSeq T lt r (P_u i)) :
    Hypergraph (List (Set V × V) ⊕ (Fin s × List (Set V × V))) where
  vertexSet :=
    Sum.inl '' V(walkTree T lt r) ∪
      ⋃ i : Fin s, (fun Q ↦ Sum.inr (i, Q)) '' (V(walkTree (F i) lt (v i)) \ {[]})
  edgeSet :=
    Set.image Sum.inl '' E(walkTree T lt r) ∪
      ⋃ i : Fin s, Set.image (modelEmb P_u i) '' E(walkTree (F i) lt (v i))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro f (⟨fT, hfT, rfl⟩ | hfF) z hz
    · rcases hz with ⟨P, hP, rfl⟩
      exact Or.inl ⟨P, (walkTree T lt r).subset_vertexSet_of_mem_edgeSet hfT hP, rfl⟩
    · rcases Set.mem_iUnion.mp hfF with ⟨i, g, hg, rfl⟩
      rcases hz with ⟨Q, hQ, rfl⟩
      have hQV := (walkTree (F i) lt (v i)).subset_vertexSet_of_mem_edgeSet hg hQ
      cases Q with
      | nil => exact Or.inl ⟨P_u i, mem_walkTree_vertexSet_iff.mpr (hPu i), rfl⟩
      | cons a t =>
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, a :: t, ⟨hQV, List.cons_ne_nil a t⟩, rfl⟩)

private noncomputable def walkTreeCoalesceMultiIso {k s : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) {u : Fin s → V} (hu : ∀ i, u i ∈ V(T)) {F : Fin s → Hypergraph V}
    {v : Fin s → V} (hdTF : ∀ i, Disjoint V(T) V(F i))
    (hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j)) (lt : V → V → Prop) {r : V}
    (hrT : r ∈ V(T)) (P_u : Fin s → List (Set V × V))
    (hPu : ∀ i, IsConflictFreeSeq T lt r (P_u i)) (hPu_end : ∀ i, walkSeqEnd r (P_u i) = u i) :
    (coalesceWalkModel T F v lt r P_u hPu).Iso (walkTree (coalesceMulti T u F v) lt r) := by
  let M := coalesceWalkModel T F v lt r P_u hPu
  let C := coalesceMulti T u F v
  let W := walkTree C lt r
  have hsubT : T.IsSubhypergraph C := isSubhypergraph_coalesceMulti_left T u F v
  have hPu_uniq : ∀ (i : Fin s) (P : List (Set V × V)),
      IsConflictFreeSeq T lt r P → walkSeqEnd r P = u i → P = P_u i := fun i P hP hend ↦ by
    obtain ⟨P₀, -, huniq⟩ := existsUnique_walkTree_end_of_isKTree hk hT lt hrT (hu i)
    exact (huniq P ⟨hP, hend⟩).trans (huniq (P_u i) ⟨hPu i, hPu_end i⟩).symm
  let rawMap : List (Set V × V) ⊕ (Fin s × List (Set V × V)) → List (Set V × V)
    | Sum.inl P => P
    | Sum.inr (i, Q) => mapCoalesceEdges (u i) (v i) Q ++ P_u i
  have hraw_mem : ∀ z ∈ V(M), rawMap z ∈ V(W) := by
    rintro z (⟨P, hP, rfl⟩ | hzF)
    · exact mem_walkTree_vertexSet_iff.mpr
        (isConflictFreeSeq_mono hsubT lt r (mem_walkTree_vertexSet_iff.mp hP))
    · rcases Set.mem_iUnion.mp hzF with ⟨i, Q, ⟨hQ, hQne⟩, rfl⟩
      exact mem_walkTree_vertexSet_iff.mpr
        (mapCoalesceEdges_append_spec hu hdTF lt r i (P_u i) Q hQne (hPu i) (hPu_end i)
          (mem_walkTree_vertexSet_iff.mp hQ)).1
  let toFun : V(M) → V(W) := fun z ↦ ⟨rawMap z.1, hraw_mem z.1 z.2⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      have hraw : rawMap z₁ = rawMap z₂ := congrArg Subtype.val heq
      apply Subtype.ext
      rcases hz₁ with ⟨P₁, hP₁, rfl⟩ | hz₁F <;> rcases hz₂ with ⟨P₂, hP₂, rfl⟩ | hz₂F
      · exact congrArg Sum.inl hraw
      · rcases Set.mem_iUnion.mp hz₂F with ⟨i, Q, ⟨hQ, hQne⟩, rfl⟩
        have hP₁cf := mem_walkTree_vertexSet_iff.mp hP₁
        have hQcf := mem_walkTree_vertexSet_iff.mp hQ
        have hend : walkSeqEnd r P₁ = walkSeqEnd (v i) Q := by
          have := congrArg (walkSeqEnd r) hraw
          simpa [rawMap, walkSeqEnd_mapCoalesceEdges_append hQne] using this
        exact (Set.disjoint_left.mp (hdTF i) (hend ▸ hP₁cf.walkSeqEnd_mem)
          (walkSeqEnd_not_eq_root_of_isConflictFreeSeq hQne hQcf).1).elim
      · rcases Set.mem_iUnion.mp hz₁F with ⟨i, Q, ⟨hQ, hQne⟩, rfl⟩
        have hP₂cf := mem_walkTree_vertexSet_iff.mp hP₂
        have hQcf := mem_walkTree_vertexSet_iff.mp hQ
        have hend : walkSeqEnd (v i) Q = walkSeqEnd r P₂ := by
          have := congrArg (walkSeqEnd r) hraw
          simpa [rawMap, walkSeqEnd_mapCoalesceEdges_append hQne] using this
        exact (Set.disjoint_left.mp (hdTF i) (hend.symm ▸ hP₂cf.walkSeqEnd_mem)
          (walkSeqEnd_not_eq_root_of_isConflictFreeSeq hQne hQcf).1).elim
      · rcases Set.mem_iUnion.mp hz₁F with ⟨i, Q₁, ⟨hQ₁, hQ₁ne⟩, rfl⟩
        rcases Set.mem_iUnion.mp hz₂F with ⟨j, Q₂, ⟨hQ₂, hQ₂ne⟩, rfl⟩
        have hQ₁cf := mem_walkTree_vertexSet_iff.mp hQ₁
        have hQ₂cf := mem_walkTree_vertexSet_iff.mp hQ₂
        have hend : walkSeqEnd (v i) Q₁ = walkSeqEnd (v j) Q₂ := by
          have := congrArg (walkSeqEnd r) hraw
          simpa [rawMap, walkSeqEnd_mapCoalesceEdges_append hQ₁ne,
            walkSeqEnd_mapCoalesceEdges_append hQ₂ne] using this
        have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hdFF hne)
            (walkSeqEnd_not_eq_root_of_isConflictFreeSeq hQ₁ne hQ₁cf).1
            (hend ▸ (walkSeqEnd_not_eq_root_of_isConflictFreeSeq hQ₂ne hQ₂cf).1)
        subst hij
        have hm := List.append_cancel_right hraw
        have hQeq := mapCoalesceEdges_injOn (hu i) (hdTF i) hQ₁cf hQ₂cf hm
        exact congrArg (fun Q ↦ Sum.inr (i, Q)) hQeq
    · rintro ⟨P, hP⟩
      rcases classify_walkTree_coalesceMulti hu hdTF hdFF lt hrT P
          (mem_walkTree_vertexSet_iff.mp hP) with
        hPT | ⟨i, P_T, Q, hQne, hPT, hend, hcfQ, hPeq⟩
      · exact ⟨⟨Sum.inl P, Or.inl ⟨P, mem_walkTree_vertexSet_iff.mpr hPT, rfl⟩⟩, Subtype.ext rfl⟩
      · have hPTeq := hPu_uniq i P_T hPT hend
        subst hPTeq
        exact ⟨⟨Sum.inr (i, Q), Or.inr (Set.mem_iUnion.mpr
          ⟨i, Q, ⟨mem_walkTree_vertexSet_iff.mpr hcfQ, hQne⟩, rfl⟩)⟩, Subtype.ext hPeq.symm⟩
  let eqv := Equiv.ofBijective toFun hbij
  have hmap_eq : ∀ s ⊆ V(M), Hypergraph.mapSet eqv s = rawMap '' s := fun s hs ↦ by
    ext P; simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, eqv, Equiv.ofBijective_apply,
      toFun]
    exact ⟨fun ⟨z, hzs, hzP⟩ ↦ ⟨z.1, hzs, hzP⟩, fun ⟨z, hzs, hzP⟩ ↦ ⟨⟨z, hs hzs⟩, hzs, hzP⟩⟩
  have hraw_F_edge : ∀ (i : Fin s) (Q₀ : List (Set V × V)) (e : Set V),
      IsConflictFreeSeq (F i) lt (v i) Q₀ → e ∈ (F i).incEdges (walkSeqEnd (v i) Q₀) →
      Disjoint e (walkSeqForbidden lt (v i) Q₀) →
      (rawMap '' (modelEmb P_u i '' walkTreeEdge (v i) Q₀ e)) ∈ E(W) ∧
        (Q₀ = [] → rawMap '' (modelEmb P_u i '' walkTreeEdge (v i) Q₀ e) =
          walkTreeEdge r (P_u i) (coalesceMap (u i) (v i) '' e)) ∧
        (Q₀ ≠ [] → rawMap '' (modelEmb P_u i '' walkTreeEdge (v i) Q₀ e) =
          walkTreeEdge r (mapCoalesceEdges (u i) (v i) Q₀ ++ P_u i) e) := by
    intro i Q₀ e hQ₀ he hd
    cases Q₀ with
    | nil =>
      have himg : rawMap '' (modelEmb P_u i '' walkTreeEdge (v i) [] e) =
          walkTreeEdge r (P_u i) (coalesceMap (u i) (v i) '' e) := by
        ext P; simp only [Set.mem_image, mem_walkTreeEdge_iff, walkSeqEnd_nil, hPu_end i]
        constructor
        · rintro ⟨_, ⟨Q, rfl | ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨x, ?_, by simp [rawMap, modelEmb, mapCoalesceEdges]⟩
            rw [coalesceMap_sdiff_eq (hu i) (hdTF i) he.1]; exact hx
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact ⟨Sum.inl (P_u i), ⟨[], Or.inl rfl, rfl⟩, rfl⟩
          · rw [coalesceMap_sdiff_eq (hu i) (hdTF i) he.1] at hx
            exact ⟨Sum.inr (i, [(e, x)]), ⟨[(e, x)], Or.inr ⟨x, hx, rfl⟩, rfl⟩, by
              simp [rawMap, mapCoalesceEdges]⟩
      have he_inc : coalesceMap (u i) (v i) '' e ∈ C.incEdges (walkSeqEnd r (P_u i)) := by
        refine ⟨?_, ?_⟩
        · rw [coalesceMulti_edgeSet]
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ he.1⟩)
        · rw [hPu_end i]
          exact ⟨v i, by simpa using he.2, coalesceMap_self (u i) (v i)⟩
      have hdisj : Disjoint (coalesceMap (u i) (v i) '' e) (walkSeqForbidden lt r (P_u i)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ hy_forb
        have hy_T := walkSeqForbidden_subset_vertexSet (hPu i) hy_forb
        by_cases hyv : y = v i
        · subst hyv; rw [coalesceMap_self] at hy_forb
          exact walkSeqEnd_notMem_walkSeqForbidden (hPu i) (hPu_end i ▸ hy_forb)
        · rw [coalesceMap_of_ne hyv] at hy_T
          exact Set.disjoint_left.mp (hdTF i) hy_T ((F i).mem_vertexSet_of_mem_edgeSet he.1 hy)
      have hmem : walkTreeEdge r (P_u i) (coalesceMap (u i) (v i) '' e) ∈ E(W) :=
        mem_walkTree_edgeSet_iff.mpr ⟨P_u i, coalesceMap (u i) (v i) '' e,
          isConflictFreeSeq_mono hsubT lt r (hPu i), he_inc, hdisj, rfl⟩
      exact ⟨himg ▸ hmem, fun _ ↦ himg, fun h ↦ (h rfl).elim⟩
    | cons p' t' =>
      have hne : p' :: t' ≠ [] := List.cons_ne_nil p' t'
      have hv_not_e : v i ∉ e := fun hm ↦
        Set.disjoint_left.mp hd hm (v0_mem_walkSeqForbidden_of_ne hne hQ₀)
      have he_eq : coalesceMap (u i) (v i) '' e = e := coalesceMap_image_of_notMem hv_not_e
      have hspec := mapCoalesceEdges_append_spec hu hdTF lt r i (P_u i) (p' :: t') hne
        (hPu i) (hPu_end i) hQ₀
      have hend_eq := walkSeqEnd_mapCoalesceEdges_append (a := u i) (b := v i) (r := r)
        (P_T := P_u i) hne
      have himg : rawMap '' (modelEmb P_u i '' walkTreeEdge (v i) (p' :: t') e) =
          walkTreeEdge r (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_u i) e := by
        ext P; simp only [Set.mem_image, mem_walkTreeEdge_iff, hend_eq]
        constructor
        · rintro ⟨_, ⟨Q, rfl | ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x, hx, by simp [rawMap, modelEmb, mapCoalesceEdges, he_eq]⟩
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact ⟨Sum.inr (i, p' :: t'), ⟨p' :: t', Or.inl rfl, rfl⟩, rfl⟩
          · exact ⟨Sum.inr (i, (e, x) :: p' :: t'),
              ⟨(e, x) :: p' :: t', Or.inr ⟨x, hx, rfl⟩, rfl⟩, by
              simp [rawMap, mapCoalesceEdges, he_eq]⟩
      have he_inc : e ∈ C.incEdges (walkSeqEnd r (mapCoalesceEdges (u i) (v i) (p' :: t') ++
          P_u i)) := by
        rw [hend_eq]
        exact ⟨by rw [coalesceMulti_edgeSet]
                  exact Or.inr (Set.mem_iUnion.mpr ⟨i, e, he.1, he_eq⟩), he.2⟩
      have hdisj : Disjoint e (walkSeqForbidden lt r
          (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_u i)) := by
        rw [hspec.2, Set.disjoint_union_right, Set.disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, hd.mono_right Set.sdiff_subset⟩
        · rw [Set.disjoint_left]; intro z hze hz_forb
          exact Set.disjoint_left.mp (hdTF i) (walkSeqForbidden_subset_vertexSet (hPu i) hz_forb)
            ((F i).mem_vertexSet_of_mem_edgeSet he.1 hze)
        · rw [Set.disjoint_singleton_right]; intro hue
          exact Set.disjoint_left.mp (hdTF i) (hu i)
            ((F i).mem_vertexSet_of_mem_edgeSet he.1 hue)
      have hmem : walkTreeEdge r (mapCoalesceEdges (u i) (v i) (p' :: t') ++ P_u i) e ∈ E(W) :=
        mem_walkTree_edgeSet_iff.mpr ⟨_, e, hspec.1, he_inc, hdisj, rfl⟩
      exact ⟨himg ▸ hmem, fun h ↦ (hne h).elim, fun _ ↦ himg⟩
  refine Iso.ofBijectiveEdges eqv ?_ ?_
  · intro f hf
    rw [hmap_eq f (M.subset_vertexSet_of_mem_edgeSet hf)]
    rcases hf with ⟨fT, hfT, rfl⟩ | hfF
    · have himg : rawMap '' (Sum.inl '' fT) = fT := by ext P; simp [rawMap]
      rw [himg]
      exact (walkTree_isSubhypergraph_of_isSubhypergraph lt r hsubT).2 hfT
    · rcases Set.mem_iUnion.mp hfF with ⟨i, g, hg, rfl⟩
      rcases mem_walkTree_edgeSet_iff.mp hg with ⟨Q₀, e, hQ₀, he, hd, rfl⟩
      exact (hraw_F_edge i Q₀ e hQ₀ he hd).1
  · intro f' hf'
    rcases mem_walkTree_edgeSet_iff.mp hf' with ⟨P₀, e', hP₀, he', hd', rfl⟩
    have hfinish : ∀ f ∈ E(M), rawMap '' f = walkTreeEdge r P₀ e' →
        Hypergraph.mapSet eqv.symm (walkTreeEdge r P₀ e') ∈ E(M) := fun f hf hfeq ↦ by
      have hsub := M.subset_vertexSet_of_mem_edgeSet hf
      rw [← hfeq, ← hmap_eq f hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact hf
    rcases classify_walkTree_coalesceMulti hu hdTF hdFF lt hrT P₀ hP₀ with
      hP₀T | ⟨i, P_T, Q₀, hQ₀ne, hPT, hend, hcfQ₀, rfl⟩
    · rcases incEdge_coalesceMulti_of_mem_T hdTF hP₀T.walkSeqEnd_mem he' with
        he'T | ⟨i, e, heF, hend_eq, rfl⟩
      · refine hfinish (Sum.inl '' walkTreeEdge r P₀ e') (Or.inl ⟨_,
          mem_walkTree_edgeSet_iff.mpr ⟨P₀, e', hP₀T, he'T, hd', rfl⟩, rfl⟩) ?_
        ext P; simp only [Set.mem_image]
        exact ⟨fun ⟨_, ⟨Q, hQ, rfl⟩, hQP⟩ ↦ hQP ▸ hQ,
          fun hP ↦ ⟨Sum.inl P, ⟨P, hP, rfl⟩, rfl⟩⟩
      · have hP₀eq := hPu_uniq i P₀ hP₀T hend_eq
        subst hP₀eq
        have hQ₀_nil : IsConflictFreeSeq (F i) lt (v i) [] :=
          isConflictFreeSeq_nil_iff.mpr ((F i).mem_vertexSet_of_mem_edgeSet heF.1 heF.2)
        have he_inc_nil : e ∈ (F i).incEdges (walkSeqEnd (v i) []) := by
          rw [walkSeqEnd_nil]; exact heF
        have hdisj_nil : Disjoint e (walkSeqForbidden lt (v i) []) := by
          rw [walkSeqForbidden_nil]; exact disjoint_bot_right
        have hg : walkTreeEdge (v i) [] e ∈ E(walkTree (F i) lt (v i)) :=
          mem_walkTree_edgeSet_iff.mpr ⟨[], e, hQ₀_nil, he_inc_nil, hdisj_nil, rfl⟩
        exact hfinish (modelEmb P_u i '' walkTreeEdge (v i) [] e)
          (Or.inr (Set.mem_iUnion.mpr ⟨i, _, hg, rfl⟩))
          ((hraw_F_edge i [] e hQ₀_nil he_inc_nil hdisj_nil).2.1 rfl)
    · have hPTeq := hPu_uniq i P_T hPT hend
      subst hPTeq
      obtain ⟨heF, _, hdQ⟩ :=
        incEdge_coalesceMulti_of_tail_F hu hdTF hdFF lt hQ₀ne (hPu i) (hPu_end i) hcfQ₀ he' hd'
      have hg : walkTreeEdge (v i) Q₀ e' ∈ E(walkTree (F i) lt (v i)) :=
        mem_walkTree_edgeSet_iff.mpr ⟨Q₀, e', hcfQ₀, heF, hdQ, rfl⟩
      exact hfinish (modelEmb P_u i '' walkTreeEdge (v i) Q₀ e')
        (Or.inr (Set.mem_iUnion.mpr ⟨i, _, hg, rfl⟩))
        ((hraw_F_edge i Q₀ e' hcfQ₀ heF hdQ).2.2 hQ₀ne)

/-! ### Section 4: Edge-moving on `coalesceWalkModel` and Lemma 2.5 -/

private lemma exists_incEdge_of_connected {k : ℕ} (hk : 2 ≤ k) {G : Hypergraph V}
    (hG : IsKGraph k G) (hConn : G.IsConnected) (hE : E(G).Nonempty) {x : V} (hx : x ∈ V(G)) :
    ∃ e, e ∈ G.incEdges x := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨y, hy⟩ := hG.hasNonemptyEdges (by omega) e₀ he₀
  by_cases hxy : x = y
  · exact ⟨e₀, he₀, hxy ▸ hy⟩
  · obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp
      (hConn.2 hx (G.mem_vertexSet_of_mem_edgeSet he₀ hy))
    cases w with
    | nil _ => exact (hxy rfl).elim
    | @cons _ _ _ e he hxe _ _ _ => exact ⟨e, he, hxe⟩

private lemma exists_ne_nil_mem_walkTreeEdge {k : ℕ} (hk : 2 ≤ k) {G : Hypergraph V}
    (hG : IsKGraph k G) {lt : V → V → Prop} {v₀ : V} {g : Set (List (Set V × V))}
    (hg : g ∈ E(walkTree G lt v₀)) : ∃ Q ∈ g, Q ≠ [] := by
  rcases mem_walkTree_edgeSet_iff.mp hg with ⟨Q₀, e, _, he, _, rfl⟩
  have hcard : 2 ≤ e.ncard := (hG.isUniform.ncard_eq he.1) ▸ hk
  obtain ⟨x, hx⟩ : (e \ {walkSeqEnd v₀ Q₀}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have := (Set.ncard_le_ncard (Set.sdiff_eq_empty.mp hemp)
      (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
    omega
  exact ⟨(e, x) :: Q₀, mem_walkTreeEdge_iff.mpr (Or.inr ⟨x, hx, rfl⟩), List.cons_ne_nil _ _⟩

private lemma moved_modelEmb_image {s : ℕ} (P_w : Fin s → List (Set V × V)) (i₀ j : Fin s)
    {g : Set (List (Set V × V))} (hnil : [] ∈ g) :
    ((modelEmb P_w j '' g) \ {Sum.inl (P_w j)}) ∪ {Sum.inl (P_w i₀)} =
      modelEmb (fun _ ↦ P_w i₀) j '' g := by
  ext z
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
  cases z with
  | inl P =>
    constructor
    · rintro (⟨⟨Q, hQ, hQm⟩, hne⟩ | hP)
      · cases Q with
        | nil => simp only [modelEmb] at hQm; exact (hne hQm.symm).elim
        | cons _ _ => simp only [modelEmb, reduceCtorEq] at hQm
      · rcases Sum.inl.inj hP with rfl
        exact ⟨[], hnil, rfl⟩
    · rintro ⟨Q, _, hQm⟩
      cases Q with
      | nil => simp only [modelEmb] at hQm; exact Or.inr hQm.symm
      | cons _ _ => simp only [modelEmb, reduceCtorEq] at hQm
  | inr p =>
    rcases p with ⟨j', Q⟩
    constructor
    · rintro (⟨⟨Q', hQ', hQm⟩, _⟩ | h)
      · cases Q' with
        | nil => simp only [modelEmb, reduceCtorEq] at hQm
        | cons a t =>
          simp only [modelEmb, Sum.inr.injEq, Prod.mk.injEq] at hQm
          rcases hQm with ⟨rfl, rfl⟩
          exact ⟨a :: t, hQ', rfl⟩
      · cases h
    · rintro ⟨Q', hQ', hQm⟩
      cases Q' with
      | nil => simp only [modelEmb, reduceCtorEq] at hQm
      | cons a t =>
        simp only [modelEmb, Sum.inr.injEq, Prod.mk.injEq] at hQm
        rcases hQm with ⟨rfl, rfl⟩
        exact Or.inl ⟨⟨a :: t, hQ', rfl⟩, by simp⟩

private lemma modelEmb_image_eq_of_nil_notMem {s : ℕ} (P₁ P₂ : Fin s → List (Set V × V))
    (j : Fin s) {g : Set (List (Set V × V))} (hnot : [] ∉ g) :
    modelEmb P₁ j '' g = modelEmb P₂ j '' g := by
  refine Set.image_congr fun Q hQ ↦ ?_
  have hQne : Q ≠ [] := fun h ↦ hnot (h ▸ hQ)
  rw [modelEmb_of_ne_nil P₁ j hQne, modelEmb_of_ne_nil P₂ j hQne]

private lemma exists_isEdgeMove_coalesceWalkModel {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    {T : Hypergraph V} {F : Fin s → Hypergraph V} {v : Fin s → V}
    (hF : ∀ i, IsKGraph k (F i) ∧ (F i).IsConnected ∧ E(F i).Nonempty ∧ v i ∈ V(F i))
    (lt : V → V → Prop) {r : V} (P_w : Fin s → List (Set V × V))
    (hPw : ∀ i, IsConflictFreeSeq T lt r (P_w i)) (hPw_inj : Function.Injective P_w)
    (i₀ : Fin s) :
    ∃ (m : ℕ) (e_fn : Fin m → Set (List (Set V × V) ⊕ (Fin s × List (Set V × V))))
      (v_fn : Fin m → List (Set V × V) ⊕ (Fin s × List (Set V × V))),
      1 ≤ m ∧
      IsEdgeMove (coalesceWalkModel T F v lt r P_w hPw) (Sum.inl (P_w i₀)) e_fn v_fn
        (coalesceWalkModel T F v lt r (fun _ ↦ P_w i₀) (fun _ ↦ hPw i₀)) ∧
      ∀ t, ∃ j : Fin s, v_fn t = Sum.inl (P_w j) := by
  classical
  let S : Set (Fin s × Set (List (Set V × V))) :=
    {p | p.1 ≠ i₀ ∧ p.2 ∈ (walkTree (F p.1) lt (v p.1)).incEdges []}
  have hS_fin : S.Finite := by
    have hfin_i : ∀ j : Fin s, ((walkTree (F j) lt (v j)).incEdges []).Finite := fun j ↦
      (walkTree (F j) lt (v j)).finite_incEdges
        (walkTree_finite_vertexSet (hF j).1.finite_vertexSet lt (v j)) []
    have hsub : S ⊆ ⋃ j : Fin s,
        ({j} : Set (Fin s)) ×ˢ (walkTree (F j) lt (v j)).incEdges [] := by
      rintro ⟨j, g⟩ ⟨_, hg⟩
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_singleton j, hg⟩
    exact (Set.finite_iUnion fun j ↦ (Set.finite_singleton j).prod (hfin_i j)).subset hsub
  have hS_ne : S.Nonempty := by
    obtain ⟨j₁, hj₁⟩ : ∃ j : Fin s, j ≠ i₀ := by
      by_cases h0 : (⟨0, by omega⟩ : Fin s) = i₀
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have := congrArg Fin.val (h.trans h0.symm); simp at this
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨e₁, he₁⟩ := exists_incEdge_of_connected hk (hF j₁).1 (hF j₁).2.1 (hF j₁).2.2.1
      (hF j₁).2.2.2
    refine ⟨(j₁, walkTreeEdge (v j₁) [] e₁), hj₁, ?_, mem_walkTreeEdge_iff.mpr (Or.inl rfl)⟩
    exact mem_walkTree_edgeSet_iff.mpr ⟨[], e₁, isConflictFreeSeq_nil_iff.mpr (hF j₁).2.2.2,
      by rw [walkSeqEnd_nil]; exact he₁, by rw [walkSeqForbidden_nil]; exact disjoint_bot_right,
      rfl⟩
  let _ : Fintype S := hS_fin.fintype
  let m := Fintype.card S
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr hS_ne.to_subtype
  let eqv : Fin m ≃ S := (Fintype.equivFin S).symm
  let e_fn : Fin m → Set (List (Set V × V) ⊕ (Fin s × List (Set V × V))) := fun t ↦
    modelEmb P_w (eqv t).1.1 '' (eqv t).1.2
  let v_fn : Fin m → List (Set V × V) ⊕ (Fin s × List (Set V × V)) := fun t ↦
    Sum.inl (P_w (eqv t).1.1)
  have hmoved : ∀ t : Fin m,
      (e_fn t \ {v_fn t}) ∪ {Sum.inl (P_w i₀)} =
        modelEmb (fun _ ↦ P_w i₀) (eqv t).1.1 '' (eqv t).1.2 := fun t ↦
    moved_modelEmb_image P_w i₀ (eqv t).1.1 (eqv t).2.2.2
  have hpair_inj : ∀ (P : Fin s → List (Set V × V)) {j₁ j₂ : Fin s}
      {g₁ g₂ : Set (List (Set V × V))},
      g₁ ∈ E(walkTree (F j₁) lt (v j₁)) → g₂ ∈ E(walkTree (F j₂) lt (v j₂)) →
      modelEmb P j₁ '' g₁ = modelEmb P j₂ '' g₂ → j₁ = j₂ ∧ g₁ = g₂ := by
    intro P j₁ j₂ g₁ g₂ hg₁ _ heq
    obtain ⟨Q, hQ, hQne⟩ := exists_ne_nil_mem_walkTreeEdge hk (hF j₁).1 hg₁
    have hmem : Sum.inr (j₁, Q) ∈ modelEmb P j₂ '' g₂ := by
      rw [← heq, ← modelEmb_of_ne_nil P j₁ hQne]
      exact Set.mem_image_of_mem _ hQ
    rcases hmem with ⟨Q', _, hQm⟩
    cases Q' with
    | nil => simp only [modelEmb, reduceCtorEq] at hQm
    | cons a t =>
      simp only [modelEmb, Sum.inr.injEq, Prod.mk.injEq] at hQm
      obtain ⟨hj, _⟩ := hQm
      subst hj
      exact ⟨rfl, (modelEmb_injective P j₂).image_injective heq⟩
  refine ⟨m, e_fn, v_fn, hm_pos, ?_, fun t ↦ ⟨(eqv t).1.1, rfl⟩⟩
  refine isEdgeMove_iff _ _ _ _ _ |>.mpr
    ⟨Or.inl ⟨P_w i₀, mem_walkTree_vertexSet_iff.mpr (hPw i₀), rfl⟩, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro t₁ t₂ ht
    obtain ⟨hj, hg⟩ := hpair_inj P_w (eqv t₁).2.2.1 (eqv t₂).2.2.1 ht
    exact eqv.injective (Subtype.ext (Prod.ext hj hg))
  · intro t
    refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨(eqv t).1.1, (eqv t).1.2, (eqv t).2.2.1, rfl⟩), ?_, ?_⟩
    · rintro ⟨Q, _, hQm⟩
      cases Q with
      | nil =>
        simp only [modelEmb, Sum.inl.injEq] at hQm
        exact (eqv t).2.1 (hPw_inj hQm)
      | cons _ _ => simp only [modelEmb, reduceCtorEq] at hQm
    · exact ⟨[], (eqv t).2.2.2, rfl⟩
  · intro t₁ t₂ ht
    dsimp only at ht
    rw [hmoved t₁, hmoved t₂] at ht
    obtain ⟨hj, hg⟩ := hpair_inj (fun _ ↦ P_w i₀) (eqv t₁).2.2.1 (eqv t₂).2.2.1 ht
    exact eqv.injective (Subtype.ext (Prod.ext hj hg))
  · intro t ⟨hmem, _⟩
    rw [hmoved t] at hmem
    rcases hmem with ⟨fT, _, hfT⟩ | hfF
    · obtain ⟨Q, hQ, hQne⟩ := exists_ne_nil_mem_walkTreeEdge hk (hF (eqv t).1.1).1 (eqv t).2.2.1
      have : Sum.inr ((eqv t).1.1, Q) ∈ Sum.inl '' fT := by
        rw [hfT, ← modelEmb_of_ne_nil (fun _ ↦ P_w i₀) (eqv t).1.1 hQne]
        exact Set.mem_image_of_mem _ hQ
      rcases this with ⟨_, _, h⟩; cases h
    · rcases Set.mem_iUnion.mp hfF with ⟨j, g, hg, hgeq⟩
      obtain ⟨Q, hQ, hQne⟩ := exists_ne_nil_mem_walkTreeEdge hk (hF (eqv t).1.1).1 (eqv t).2.2.1
      have : Sum.inr ((eqv t).1.1, Q) ∈ modelEmb P_w j '' g := by
        rw [hgeq, ← modelEmb_of_ne_nil (fun _ ↦ P_w i₀) (eqv t).1.1 hQne]
        exact Set.mem_image_of_mem _ hQ
      rcases this with ⟨Q', _, hQm⟩
      cases Q' with
      | nil => simp only [modelEmb, reduceCtorEq] at hQm
      | cons _ _ =>
        simp only [modelEmb, Sum.inr.injEq, Prod.mk.injEq] at hQm
        obtain ⟨hj, _⟩ := hQm
        have hinl : Sum.inl (P_w i₀) ∈ modelEmb P_w j '' g := by
          rw [hgeq]; exact ⟨[], (eqv t).2.2.2, rfl⟩
        rcases hinl with ⟨Q'', _, hQ''⟩
        cases Q'' with
        | nil =>
          simp only [modelEmb, Sum.inl.injEq] at hQ''
          exact (eqv t).2.1 (hj ▸ hPw_inj hQ'')
        | cons _ _ => simp only [modelEmb, reduceCtorEq] at hQ''
  · ext f
    simp only [coalesceWalkModel, Set.mem_union, Set.mem_sdiff, Set.mem_range,
      Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro (⟨fT, hfT, rfl⟩ | ⟨j, g, hg, rfl⟩)
      · refine Or.inl ⟨Or.inl ⟨fT, hfT, rfl⟩, fun ⟨t, ht⟩ ↦ ?_⟩
        obtain ⟨Q, hQ, hQne⟩ := exists_ne_nil_mem_walkTreeEdge hk (hF (eqv t).1.1).1 (eqv t).2.2.1
        have : Sum.inr ((eqv t).1.1, Q) ∈ Sum.inl '' fT := by
          rw [← ht, ← modelEmb_of_ne_nil P_w (eqv t).1.1 hQne]
          exact Set.mem_image_of_mem _ hQ
        rcases this with ⟨_, _, h⟩; cases h
      · by_cases hj : j = i₀
        · subst hj
          have heq_emb : modelEmb (fun _ ↦ P_w j) j = modelEmb P_w j := by
            funext Q; cases Q <;> rfl
          rw [heq_emb]
          refine Or.inl ⟨Or.inr ⟨j, g, hg, rfl⟩, fun ⟨t, ht⟩ ↦ ?_⟩
          obtain ⟨hjeq, _⟩ := hpair_inj P_w (eqv t).2.2.1 hg ht
          exact (eqv t).2.1 hjeq
        · by_cases hnil : [] ∈ g
          · refine Or.inr ⟨eqv.symm ⟨(j, g), hj, hg, hnil⟩, ?_⟩
            rw [hmoved]; simp
          · rw [modelEmb_image_eq_of_nil_notMem (fun _ ↦ P_w i₀) P_w j hnil]
            refine Or.inl ⟨Or.inr ⟨j, g, hg, rfl⟩, fun ⟨t, ht⟩ ↦ ?_⟩
            obtain ⟨hjeq, hgeq⟩ := hpair_inj P_w (eqv t).2.2.1 hg ht
            exact hnil (hgeq ▸ (eqv t).2.2.2)
    · rintro (⟨⟨fT, hfT, rfl⟩ | ⟨j, g, hg, rfl⟩, hnot⟩ | ⟨t, rfl⟩)
      · exact Or.inl ⟨fT, hfT, rfl⟩
      · by_cases hj : j = i₀
        · subst hj
          have heq_emb : modelEmb P_w j = modelEmb (fun _ ↦ P_w j) j := by
            funext Q; cases Q <;> rfl
          rw [heq_emb]; exact Or.inr ⟨j, g, hg, rfl⟩
        · by_cases hnil : [] ∈ g
          · exact (hnot ⟨eqv.symm ⟨(j, g), hj, hg, hnil⟩, by simp [e_fn]⟩).elim
          · rw [modelEmb_image_eq_of_nil_notMem P_w (fun _ ↦ P_w i₀) j hnil]
            exact Or.inr ⟨j, g, hg, rfl⟩
      · rw [hmoved t]
        exact Or.inr ⟨(eqv t).1.1, (eqv t).1.2, (eqv t).2.2.1, rfl⟩

/-- **Strict monotonicity under multi-vertex coalescence**: let `2 ≤ k`, `2 ≤ s`, `T` be a
`k`-tree, `w : Fin s → V` pick `s` distinct vertices of `T`, and `F : Fin s → Hypergraph V` be
pairwise vertex-disjoint connected nonempty `k`-graphs disjoint from `T` with distinguished
vertices `v i ∈ V(F i)`. Then there exists `i₀ : Fin s` such that coalescing all `F i` onto the
single vertex `w i₀` strictly increases `largestMatchingRoot k`. -/
theorem largestMatchingRoot_coalesceMulti_lt {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    {T : Hypergraph V} (hT : IsKTree k T) {w : Fin s → V} (hw_inj : Function.Injective w)
    (hw : ∀ i, w i ∈ V(T)) {F : Fin s → Hypergraph V} {v : Fin s → V}
    (hF : ∀ i, IsKGraph k (F i) ∧ (F i).IsConnected ∧ E(F i).Nonempty ∧ v i ∈ V(F i))
    (hdTF : ∀ i, Disjoint V(T) V(F i)) (hdFF : Pairwise fun i j ↦ Disjoint V(F i) V(F j)) :
    ∃ i₀ : Fin s,
      largestMatchingRoot k (coalesceMulti T w F v) <
        largestMatchingRoot k (coalesceMulti T (fun _ ↦ w i₀) F v) := by
  classical
  have : IsStrictTotalOrder V WellOrderingRel := inferInstance
  let r : V := w ⟨0, by omega⟩
  have hrT : r ∈ V(T) := hw ⟨0, by omega⟩
  let H₁ := coalesceMulti T w F v
  have hH₁ : IsKGraph k H₁ := hT.isKGraph.coalesceMulti (fun i ↦ (hF i).1) hw hdTF
  have hH₁_conn : H₁.IsConnected :=
    IsConnected.coalesceMulti hT.isConnected (fun i ↦ (hF i).2.1) hw (fun i ↦ (hF i).2.2.2)
  have hrH₁ : r ∈ V(H₁) := by rw [coalesceMulti_vertexSet]; exact Or.inl hrT
  let P_w : Fin s → List (Set V × V) := fun i ↦
    (existsUnique_walkTree_end_of_isKTree hk hT WellOrderingRel hrT (hw i)).choose
  have hPw : ∀ i, IsConflictFreeSeq T WellOrderingRel r (P_w i) := fun i ↦
    (existsUnique_walkTree_end_of_isKTree hk hT WellOrderingRel hrT (hw i)).choose_spec.1.1
  have hPw_end : ∀ i, walkSeqEnd r (P_w i) = w i := fun i ↦
    (existsUnique_walkTree_end_of_isKTree hk hT WellOrderingRel hrT (hw i)).choose_spec.1.2
  have hPw_inj : Function.Injective P_w := fun i j hij ↦
    hw_inj ((hPw_end i).symm.trans ((congrArg (walkSeqEnd r) hij).trans (hPw_end j)))
  let M₁ := coalesceWalkModel T F v WellOrderingRel r P_w hPw
  let φ₁ : M₁.Iso (walkTree H₁ WellOrderingRel r) :=
    walkTreeCoalesceMultiIso hk hT hw hdTF hdFF WellOrderingRel hrT P_w hPw hPw_end
  have hT₁ := walkTree_isKTree hk hH₁ (lt := WellOrderingRel) hrH₁
  have hM₁_kgraph : IsKGraph k M₁ := (Iso.isKGraph_iff φ₁).mpr hT₁.isKGraph
  have hM₁_conn : M₁.IsConnected := φ₁.isConnected_iff.mpr hT₁.isConnected
  obtain ⟨x, hx⟩ := exists_isPerronVector hk hM₁_kgraph.finite_vertexSet
    hM₁_kgraph.isUniform hM₁_conn
  have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin s)) (fun i ↦ x (Sum.inl (P_w i))) huniv_ne
  refine ⟨i₀, ?_⟩
  let H₂ := coalesceMulti T (fun _ ↦ w i₀) F v
  have hH₂ : IsKGraph k H₂ := hT.isKGraph.coalesceMulti (fun i ↦ (hF i).1) (fun _ ↦ hw i₀) hdTF
  have hH₂_conn : H₂.IsConnected :=
    IsConnected.coalesceMulti hT.isConnected (fun i ↦ (hF i).2.1) (fun _ ↦ hw i₀)
      (fun i ↦ (hF i).2.2.2)
  have hrH₂ : r ∈ V(H₂) := by rw [coalesceMulti_vertexSet]; exact Or.inl hrT
  let M₂ := coalesceWalkModel T F v WellOrderingRel r (fun _ ↦ P_w i₀) (fun _ ↦ hPw i₀)
  let φ₂ : M₂.Iso (walkTree H₂ WellOrderingRel r) :=
    walkTreeCoalesceMultiIso hk hT (fun _ ↦ hw i₀) hdTF hdFF WellOrderingRel hrT
      (fun _ ↦ P_w i₀) (fun _ ↦ hPw i₀) (fun _ ↦ hPw_end i₀)
  obtain ⟨m, e_fn, v_fn, hm_pos, hmove, hv_eq⟩ :=
    exists_isEdgeMove_coalesceWalkModel hk hs hF WellOrderingRel P_w hPw hPw_inj i₀
  have hlt_M : hypergraphSpectralRadius k M₁ < hypergraphSpectralRadius k M₂ :=
    hypergraphSpectralRadius_lt_of_isEdgeMove hk hm_pos hM₁_kgraph.isUniform hmove hx fun t ↦ by
      obtain ⟨j, hj⟩ := hv_eq t
      rw [hj]; exact hi₀_max j (Finset.mem_univ j)
  rw [IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius hk hH₁ hH₁_conn
        (lt := WellOrderingRel) hrH₁,
      IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius hk hH₂ hH₂_conn
        (lt := WellOrderingRel) hrH₂,
      ← Iso.hypergraphSpectralRadius_eq k φ₁, ← Iso.hypergraphSpectralRadius_eq k φ₂]
  exact hlt_M

end CoalesceMultiMonotonicity

end Papers.arxiv_2605_14882
