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

public import Papers.arxiv_2605_14882.Defs
public import PaperLib.Combinatorics.Hypergraph.Wiener

/-!
# Finite `k`-Uniform Hypertrees and Euler's Order–Size Formula

This module formalizes finite `k`-uniform hypertrees (`IsKTree k T`), isomorphism invariance
`Iso.isKTree_iff`, trivial singleton `k`-trees, and Euler's formula `T.order = (k - 1) * T.size + 1`
in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `IsKTree`, `isKTree_def`, `isKTree_iff`, `IsKTree.isKGraph`, `IsKTree.isHypertree`,
  `IsKTree.isConnected`, `IsKTree.isAcyclic`, `IsKTree.isLinear`.
- `Iso.isKTree_iff`, `isKTree_trivialOn_singleton`, `IsKTree.order_eq_mul_size_add_one`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 1.1 (line 194) and Section 2.1 (line 868).

## Formalization notes

None.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

section KTrees

variable {V V₁ V₂ : Type*}

/-- A finite `k`-uniform hypertree (`k`-tree): `T` is a `k`-graph and a hypertree. -/
@[nolint defsWithUnderscore]
def IsKTree (k : ℕ) (T : Hypergraph V) : Prop := IsKGraph k T ∧ T.IsHypertree

lemma isKTree_def (k : ℕ) (T : Hypergraph V) :
    IsKTree k T ↔ IsKGraph k T ∧ T.IsHypertree := by rfl

@[simp, grind =] theorem isKTree_iff {k : ℕ} {T : Hypergraph V} :
    IsKTree k T ↔ IsKGraph k T ∧ T.IsHypertree := by rfl

theorem IsKTree.isKGraph {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) : IsKGraph k T := h.1
theorem IsKTree.isHypertree {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) : T.IsHypertree := h.2
theorem IsKTree.isConnected {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) : T.IsConnected :=
  h.2.isConnected
theorem IsKTree.isAcyclic {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) : T.IsAcyclic :=
  h.2.isAcyclic
theorem IsKTree.isLinear {k : ℕ} {T : Hypergraph V} (h : IsKTree k T) : T.IsLinear :=
  h.2.isLinear

private lemma isAcyclic_of_isSubhypergraph {G H : Hypergraph V} (hsub : G.IsSubhypergraph H)
    (hA : H.IsAcyclic) : G.IsAcyclic := by
  intro u w hw
  let w' : H.Walk u u := w.ofSubhypergraph hsub
  exact hA w' ⟨by simpa [w'] using hw.1, by simpa [w'] using hw.2.1, by simpa [w'] using hw.2.2⟩

private lemma iso_isAcyclic {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H)
    (hH : H.IsAcyclic) : G.IsAcyclic := by
  intro u w hw
  cases w with
  | nil _ => simp at hw
  | @cons _ v _ e he hu hv hne p =>
    obtain ⟨he_not, hp_edges⟩ := List.nodup_cons.mp hw.2.2
    have hp : p.IsPath := ⟨hw.2.1, hp_edges⟩
    let v' : V(H) := φ.toEquiv ⟨v, p.start_mem⟩
    let u' : V(H) := φ.toEquiv ⟨u, p.end_mem⟩
    have hv' : v'.1 ∈ φ.mapSet e := φ.apply_mem_mapSet_iff.mpr hv
    have hu' : u'.1 ∈ φ.mapSet e := φ.apply_mem_mapSet_iff.mpr hu
    have hne' : v'.1 ≠ u'.1 := fun h ↦
      hne.symm (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h)))
    let q₁ := φ.walkMap p
    let q₂ : H.Walk v'.1 u'.1 := Walk.single (φ.mapSet e) (φ.mapSet_mem_edgeSet he) hv' hu' hne'
    have heq : q₁ = q₂ := hH.unique_isPath (φ.isPath_walkMap hp) (Walk.isPath_single _ _ _ _ _)
    have hlen1 : p.length = 1 := by simpa [q₁, q₂] using congrArg Walk.length heq
    cases p with
    | nil _ => simp at hlen1
    | @cons _ _ _ e₂ he₂ hu₂ hv₂ hne₂ r =>
      have hedges := congrArg Walk.edges heq
      have hq₁ : q₁.edges = Hypergraph.mapSet φ.toEquiv e₂ :: (φ.walkMap r).edges := rfl
      rw [hq₁, Walk.edges_single, ← Iso.mapSet_def, List.cons.injEq] at hedges
      have he₂ : e₂ = e := by
        rw [← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he₂),
          ← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he), hedges.1]
      exact he_not (he₂ ▸ List.mem_cons_self)

/-- Hypergraph isomorphisms preserve the `k`-tree property in both directions. -/
theorem Iso.isKTree_iff {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) :
    IsKTree k G ↔ IsKTree k H := by
  have hne : G.HasNonemptyEdges ↔ H.HasNonemptyEdges := by
    simp only [hasNonemptyEdges_iff_empty_notMem]
    have hempG : φ.mapSet ∅ = ∅ := by ext y; simp
    have hempH : φ.symm.mapSet ∅ = ∅ := by ext x; simp
    exact ⟨fun h hH ↦ h (hempH ▸ φ.symm_mapSet_mem_edgeSet hH),
      fun h hG ↦ h (hempG ▸ φ.mapSet_mem_edgeSet hG)⟩
  have hacyc : G.IsAcyclic ↔ H.IsAcyclic := ⟨iso_isAcyclic φ.symm, iso_isAcyclic φ⟩
  exact and_congr (Iso.isKGraph_iff φ)
    (and_congr φ.isConnected_iff (and_congr hne hacyc))

/-- A single-vertex edgeless hypergraph `trivialOn {u}` is a `k`-tree for every `k`. -/
theorem isKTree_trivialOn_singleton (k : ℕ) (u : V) :
    IsKTree k (trivialOn ({u} : Set V)) := by
  refine ⟨isKGraph_trivialOn k (Set.finite_singleton u), ?_, ?_, ?_⟩
  · refine ⟨⟨u, Set.mem_singleton u⟩, fun x hx y hy ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    exact VertReachable.refl (Set.mem_singleton u)
  · simp
  · intro x w hw
    cases w with
    | nil _ => simp at hw
    | cons _ he _ _ _ _ => simp at he

private lemma isConnected_induce_componentOf {G : Hypergraph V} {w : V} (hw : w ∈ V(G)) :
    (G.induce (G.componentOf w)).IsConnected := by
  let C := G.componentOf w
  have hwC : w ∈ V(G.induce C) := ⟨hw, G.mem_componentOf_self hw⟩
  have hreach : ∀ {x : V}, x ∈ V(G.induce C) → (G.induce C).VertReachable w x := by
    intro x hx
    have hrel := (mem_componentOf_iff.mp hx.2).2.2
    clear hx
    induction hrel with
    | refl => exact VertReachable.refl hwC
    | @tail a b _ hadj ih =>
      obtain ⟨f, hf, ha, hb⟩ := hadj
      have haC : G.VertReachable w a := mem_componentOf_iff.mp ih.mem_right.2
      have hfC : f ⊆ C := fun z hz ↦
        mem_componentOf_iff.mpr (haC.trans (VertReachable.of_mem_edgeSet hf ha hz))
      exact ih.trans (VertReachable.of_mem_edgeSet (H := G.induce C) ⟨hf, hfC⟩ ha hb)
  exact ⟨⟨w, hwC⟩, fun x hx y hy ↦ (hreach hx).symm.trans (hreach hy)⟩

private lemma exists_mem_ne_of_two_le {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {e : Set V} (he : e ∈ E(H)) (w : V) : ∃ z ∈ e, z ≠ w := by
  by_contra hall; push Not at hall
  have hsub : e ⊆ {w} := fun z hz ↦ Set.mem_singleton_iff.mpr (hall z hz)
  have hle := (Set.ncard_le_ncard hsub (Set.finite_singleton w)).trans_eq (Set.ncard_singleton w)
  have hcard := hH.isUniform.ncard_eq he
  omega

private lemma induce_componentOf_deleteEdge_eq {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) {e : Set V} (he : e ∈ E(T)) {w : V} (hw : w ∈ e) :
    T.induce ((T.deleteEdge e).componentOf w) =
      (T.deleteEdge e).induce ((T.deleteEdge e).componentOf w) := by
  let C := (T.deleteEdge e).componentOf w
  have hnot_sub : ¬ e ⊆ C := fun hsub ↦ by
    obtain ⟨z, hz, hzw⟩ := exists_mem_ne_of_two_le hk hT.isKGraph he w
    exact hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he hw hz hzw.symm
      (mem_componentOf_iff.mp (hsub hz))
  ext x
  · simp
  · simp only [mem_induce_edgeSet_iff, mem_deleteEdge_edgeSet_iff]
    exact ⟨fun ⟨hx, hxC⟩ ↦ ⟨⟨hx, fun hxe ↦ hnot_sub (hxe ▸ hxC)⟩, hxC⟩,
      fun ⟨⟨hx, _⟩, hxC⟩ ↦ ⟨hx, hxC⟩⟩

theorem isKTree_induce_componentOf_deleteEdge {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) {e : Set V} (he : e ∈ E(T)) {w : V} (hw : w ∈ e) :
    IsKTree k (T.induce ((T.deleteEdge e).componentOf w)) := by
  let C := (T.deleteEdge e).componentOf w
  have hKG : IsKGraph k (T.induce C) := hT.isKGraph.of_isSubhypergraph (T.isSubhypergraph_induce C)
  have hConn : (T.induce C).IsConnected := by
    rw [induce_componentOf_deleteEdge_eq hk hT he hw]
    exact isConnected_induce_componentOf (T.mem_vertexSet_of_mem_edgeSet he hw)
  exact ⟨hKG, hConn, hKG.hasNonemptyEdges (by omega),
    isAcyclic_of_isSubhypergraph (T.isSubhypergraph_induce C) hT.isAcyclic⟩

theorem size_induce_componentOf_deleteEdge_lt {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) {e : Set V} (he : e ∈ E(T)) {w : V} (hw : w ∈ e) :
    (T.induce ((T.deleteEdge e).componentOf w)).size < T.size := by
  rw [size_def, size_def]
  refine Set.ncard_lt_ncard ⟨(T.isSubhypergraph_induce _).2, fun hsub ↦ ?_⟩
    hT.isKGraph.finite_edgeSet
  have he' := hsub he
  rw [induce_componentOf_deleteEdge_eq hk hT he hw, mem_induce_edgeSet_iff,
    mem_deleteEdge_edgeSet_iff] at he'
  exact he'.1.2 rfl

private lemma order_eq_one_of_isConnected_of_no_step {H : Hypergraph V} (hConn : H.IsConnected)
    (hstep : ∀ e ∈ E(H), ∀ x ∈ e, ∀ y ∈ e, x = y) : H.order = 1 := by
  obtain ⟨u₀, hu₀⟩ := hConn.1
  have hV : V(H) = {u₀} := Set.ext fun x ↦ by
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hu₀⟩
    by_contra hne
    obtain ⟨w⟩ := (H.isConnected_iff_exists_walk.mp hConn).2 hu₀ hx
    cases w with
    | nil _ => exact hne rfl
    | cons e he ha hb hab _ => exact hab (hstep e he _ ha _ hb)
  rw [order_def, hV, Set.ncard_singleton]

/-- **Euler's formula for finite `k`-trees**: if `1 ≤ k` and `T` is a `k`-tree, then
`T.order = (k - 1) * T.size + 1`. -/
theorem IsKTree.order_eq_mul_size_add_one {k : ℕ} (hk : 1 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) : T.order = (k - 1) * T.size + 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, zero_mul, zero_add]
    refine order_eq_one_of_isConnected_of_no_step hT.isConnected fun e he x hx y hy ↦ ?_
    by_contra hxy
    have hsub : ({x, y} : Set V) ⊆ e := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
    have hle := Set.ncard_le_ncard hsub (hT.isKGraph.isUniform.finite_of_mem he)
    rw [Set.ncard_pair hxy, hT.isKGraph.isUniform.ncard_eq he] at hle
    omega
  · classical
    have hk2' : 2 ≤ k := hk2
    suffices ∀ n : ℕ, ∀ T : Hypergraph V, IsKTree k T → T.size = n →
        T.order = (k - 1) * T.size + 1 from this T.size T hT rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hT hsz
      rcases E(T).eq_empty_or_nonempty with hE0 | ⟨e, he⟩
      · have h0 : T.size = 0 := by simp [size_def, hE0]
        rw [h0, mul_zero, zero_add]
        exact order_eq_one_of_isConnected_of_no_step hT.isConnected fun _ hf ↦ (hE0 ▸ hf).elim
      · let hef : e.Finite := hT.isKGraph.isUniform.finite_of_mem he
        let E₀ := hef.toFinset
        have hcard_E₀ : E₀.card = k := by
          rw [← Set.ncard_eq_toFinset_card e hef, hT.isKGraph.isUniform.ncard_eq he]
        let C : V → Set V := (T.deleteEdge e).componentOf
        let subT : V → Hypergraph V := fun w ↦ T.induce (C w)
        have hCV : ∀ w ∈ e, V(subT w) = C w := fun w _ ↦ by
          have hsub : C w ⊆ V(T) := (T.deleteEdge e).componentOf_subset_vertexSet w
          exact Set.inter_eq_right.mpr hsub
        have hdisjC : (E₀ : Set V).PairwiseDisjoint C := fun a ha b hb hab ↦
          hT.isAcyclic.disjoint_componentOf_deleteEdge he
            (hef.mem_toFinset.mp ha) (hef.mem_toFinset.mp hb) hab
        have hVfin := hT.isKGraph.finite_vertexSet
        have hCfin : ∀ w, (C w).Finite := fun w ↦
          hVfin.subset ((T.deleteEdge e).componentOf_subset_vertexSet w)
        have hV_biU : hVfin.toFinset = E₀.biUnion (fun w ↦ (hCfin w).toFinset) := by
          ext x
          simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, E₀]
          refine ⟨fun hx ↦ ?_,
            fun ⟨w, _, hxw⟩ ↦ (T.deleteEdge e).componentOf_subset_vertexSet w hxw⟩
          obtain ⟨himg, _⟩ := hT.isHypertree.deleteEdge_components_eq_image he
          have hmem : C x ∈ C '' e := himg ▸ (T.deleteEdge e).componentOf_mem_components hx
          obtain ⟨w, hwe, hwx⟩ := hmem
          exact ⟨w, hwe, hwx ▸ (T.deleteEdge e).mem_componentOf_self hx⟩
        have hdisj_Vtf : (E₀ : Set V).PairwiseDisjoint (fun w ↦ (hCfin w).toFinset) :=
          fun a ha b hb hab ↦ Finset.disjoint_left.mpr fun x hxa hxb ↦
            Set.disjoint_left.mp (hdisjC ha hb hab)
              ((hCfin a).mem_toFinset.mp hxa) ((hCfin b).mem_toFinset.mp hxb)
        have hord_sum : T.order = ∑ w ∈ E₀, (subT w).order := by
          rw [order_def, Set.ncard_eq_toFinset_card V(T) hVfin, hV_biU,
            Finset.card_biUnion hdisj_Vtf]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [order_def, hCV w (hef.mem_toFinset.mp hw), Set.ncard_eq_toFinset_card _ (hCfin w)]
        have hEfin := hT.isKGraph.finite_edgeSet
        have hE_del_fin : (E(T) \ {e}).Finite := hEfin.sdiff
        have hEw_fin : ∀ w, E(subT w).Finite := fun w ↦
          hEfin.subset (T.isSubhypergraph_induce (C w)).2
        have hE_biU : hE_del_fin.toFinset = E₀.biUnion (fun w ↦ (hEw_fin w).toFinset) := by
          ext f
          simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff,
            Finset.mem_biUnion, E₀]
          constructor
          · rintro ⟨hfE, hfe⟩
            obtain ⟨x, hxf⟩ := hT.isKGraph.hasNonemptyEdges hk f hfE
            have hxV : x ∈ V(T) := T.mem_vertexSet_of_mem_edgeSet hfE hxf
            obtain ⟨himg, _⟩ := hT.isHypertree.deleteEdge_components_eq_image he
            obtain ⟨w, hwe, hwx⟩ := (himg ▸ (T.deleteEdge e).componentOf_mem_components hxV :
              C x ∈ C '' e)
            have hf_del : f ∈ E(T.deleteEdge e) := mem_deleteEdge_edgeSet_iff.mpr ⟨hfE, hfe⟩
            have hf_sub : f ⊆ C w := by
              rw [show C w = C x from hwx]
              exact (T.deleteEdge e).subset_componentOf_of_mem_edgeSet hf_del hxf
            exact ⟨w, hwe, hfE, hf_sub⟩
          · rintro ⟨w, hwe, hf_subT⟩
            dsimp only [subT, C] at hf_subT
            rw [induce_componentOf_deleteEdge_eq hk2' hT he hwe, mem_induce_edgeSet_iff,
              mem_deleteEdge_edgeSet_iff] at hf_subT
            exact hf_subT.1
        have hdisj_Etf : (E₀ : Set V).PairwiseDisjoint (fun w ↦ (hEw_fin w).toFinset) :=
          fun a ha b hb hab ↦ Finset.disjoint_left.mpr fun f hfa hfb ↦ by
            obtain ⟨hfE, hfaC⟩ := (hEw_fin a).mem_toFinset.mp hfa
            obtain ⟨_, hfbC⟩ := (hEw_fin b).mem_toFinset.mp hfb
            obtain ⟨x, hxf⟩ := hT.isKGraph.hasNonemptyEdges hk f hfE
            exact Set.disjoint_left.mp (hdisjC ha hb hab) (hfaC hxf) (hfbC hxf)
        have hsz_sum : T.size = (∑ w ∈ E₀, (subT w).size) + 1 := by
          have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
            (Set.singleton_subset_iff.mpr he) hEfin
          rw [Set.ncard_singleton, ← size_def] at hsdiff
          rw [← hsdiff, Set.ncard_eq_toFinset_card (E(T) \ {e}) hE_del_fin, hE_biU,
            Finset.card_biUnion hdisj_Etf]
          congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [size_def, Set.ncard_eq_toFinset_card _ (hEw_fin w)]
        have hih_w : ∀ w ∈ E₀, (subT w).order = (k - 1) * (subT w).size + 1 := fun w hw ↦ by
          have hwe := hef.mem_toFinset.mp hw
          exact ih (subT w).size (hsz ▸ size_induce_componentOf_deleteEdge_lt hk2' hT he hwe)
            (subT w) (isKTree_induce_componentOf_deleteEdge hk2' hT he hwe) rfl
        rw [hord_sum, Finset.sum_congr rfl hih_w, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, hcard_E₀, smul_eq_mul, mul_one, hsz_sum, mul_add, mul_one]
        omega

end KTrees

end Papers.arxiv_2605_14882
