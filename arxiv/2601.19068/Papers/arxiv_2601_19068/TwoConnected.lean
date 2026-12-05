module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.ConnectingPaths
import Papers.arxiv_2601_19068.SubgraphExtensions

/-!
# `2`-Connectivity of Extremal Candidates and Component-Restriction Helpers

This module formalizes component/restriction helpers for vertex-deleted `3`-uniform hypergraphs,
star-component degree/center characterizations, and Lemma 3.7 (`\label{lmcon}`,
`main.tex:659–671`: every minimal extremal candidate `G` is `2`-connected) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2601_19068.Iso.isConnected_iff`: hypergraph isomorphism invariance of
  connectedness.
- `Papers.arxiv_2601_19068.restrict_component_isConnected`,
  `exists_component_superset_of_isConnected`: connected-component decomposition of `G.restrict S`
  and boundary characterization of incident hyperedges.
- `Papers.arxiv_2601_19068.isStarSubgraph_unique_center`,
  `isStarSubgraph_small_cards`: degree and center structure of `3`-uniform loose stars.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.twoConnected`: Lemma 3.7,
  `(G.restrict ({u}ᶜ : Finset V)).toHypergraph.IsConnected` for every vertex `u : V`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 659–671: `IsExtremalCandidate.twoConnected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Component Decomposition and Star-Center Helpers -/

section ComponentHelpers

variable {V : Type*}

private lemma iso_vertReachable {U₀ V₀ : Type*} {F : UniformHypergraph 3 U₀}
    {H : UniformHypergraph 3 V₀} (φ : F.Iso H) {u₁ u₂ : U₀}
    (h : F.toHypergraph.VertReachable u₁ u₂) :
    H.toHypergraph.VertReachable (φ u₁) (φ u₂) := by
  refine ⟨by simp, by simp, ?_⟩
  rcases h with ⟨-, -, hrel⟩
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hadj ih =>
    rcases hadj with ⟨s, hs, ha, hb⟩
    rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, he, rfl⟩
    refine Relation.ReflTransGen.tail ih
      ⟨↑(e.map φ.toEquiv.toEmbedding),
        coe_mem_toHypergraph_edgeSet.mpr (φ.map_mem_edges_iff.mpr he), ?_, ?_⟩ <;>
      (rw [Finset.mem_coe, ← φ.coe_toEquiv]; exact mem_map_of_mem φ.toEquiv.toEmbedding ‹_›)

/-- Hypergraph isomorphisms preserve and reflect hypergraph connectedness. -/
lemma Iso.isConnected_iff {U₀ V₀ : Type*} {F : UniformHypergraph 3 U₀}
    {H : UniformHypergraph 3 V₀} (φ : F.Iso H) :
    F.toHypergraph.IsConnected ↔ H.toHypergraph.IsConnected := by
  constructor
  · rintro ⟨⟨u₀, _⟩, hreach⟩
    refine ⟨⟨φ u₀, by simp⟩, fun v₁ _ v₂ _ ↦ ?_⟩
    have hv₁ := iso_vertReachable φ (hreach (by simp) (by simp) :
      F.toHypergraph.VertReachable (φ.symm v₁) (φ.symm v₂))
    have ha₁ : φ (φ.symm v₁) = v₁ := by
      rw [← φ.coe_toEquiv, ← φ.symm.coe_toEquiv, φ.symm_toEquiv]
      exact φ.toEquiv.apply_symm_apply v₁
    have ha₂ : φ (φ.symm v₂) = v₂ := by
      rw [← φ.coe_toEquiv, ← φ.symm.coe_toEquiv, φ.symm_toEquiv]
      exact φ.toEquiv.apply_symm_apply v₂
    rwa [ha₁, ha₂] at hv₁
  · rintro ⟨⟨v₀, _⟩, hreach⟩
    refine ⟨⟨φ.symm v₀, by simp⟩, fun u₁ _ u₂ _ ↦ ?_⟩
    have hu := iso_vertReachable φ.symm (hreach (by simp) (by simp) :
      H.toHypergraph.VertReachable (φ u₁) (φ u₂))
    have hb₁ : φ.symm (φ u₁) = u₁ := by
      rw [← φ.symm.coe_toEquiv, φ.symm_toEquiv, ← φ.coe_toEquiv]
      exact φ.toEquiv.symm_apply_apply u₁
    have hb₂ : φ.symm (φ u₂) = u₂ := by
      rw [← φ.symm.coe_toEquiv, φ.symm_toEquiv, ← φ.coe_toEquiv]
      exact φ.toEquiv.symm_apply_apply u₂
    rwa [hb₁, hb₂] at hu

private lemma mem_component_of_reflTransGen [Fintype V] {H : UniformHypergraph 3 V} {C : Finset V}
    (hC : C ∈ H.components) {u v : V} (hu : u ∈ C)
    (huv : Relation.ReflTransGen H.toHypergraph.Adj u v) : v ∈ C := by
  have hr : H.toHypergraph.VertReachable u v := ⟨by simp, by simp, huv⟩
  rw [← componentOf_eq_of_mem_components hC hu]
  exact mem_componentOf_iff.mpr hr

private lemma reflTransGen_restrict_of_component [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {C : Finset V} (hC : C ∈ H.components)
    {x : V} (hx : x ∈ C) {y : V} (hrel : Relation.ReflTransGen H.toHypergraph.Adj x y) :
    ∀ hy : y ∈ C, Relation.ReflTransGen (H.restrict C).toHypergraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  induction hrel with
  | refl => intro hy; exact Relation.ReflTransGen.refl
  | @tail u v hxu huv ih =>
    intro hvC
    have huC : u ∈ C := mem_component_of_reflTransGen hC hx hxu
    rcases huv with ⟨s, hs, hus, hvs⟩
    rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, heH, rfl⟩
    have heC : e ⊆ C := fun w hw ↦
      mem_component_of_reflTransGen hC hx
        (Relation.ReflTransGen.tail hxu ⟨_, coe_mem_toHypergraph_edgeSet.mpr heH, hus, hw⟩)
    have heR : e.subtype (· ∈ C) ∈ (H.restrict C).edges := by
      rw [mem_edges_restrict_iff]
      have hmap : (e.subtype (· ∈ C)).map (Function.Embedding.subtype _) = e := by
        ext w; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hwe, rfl⟩ ↦ hwe, fun hw ↦ ⟨w, heC hw, hw, rfl⟩⟩
      rwa [hmap]
    refine Relation.ReflTransGen.tail (ih huC) ⟨_, coe_mem_toHypergraph_edgeSet.mpr heR, ?_, ?_⟩
    · exact mem_coe.mpr (mem_subtype.mpr hus)
    · exact mem_coe.mpr (mem_subtype.mpr hvs)

/-- Every component `C ∈ (G.restrict S).components` lifts to `C' = C.map subtype ⊆ S` whose
restriction `G.restrict C'` is nonempty and connected, and any edge meeting `C'` outside
`(G.induce C').edges` meets `Sᶜ`. -/
theorem restrict_component_isConnected [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {S : Finset V} {C : Finset ↥S}
    (hC : C ∈ (G.restrict S).components) :
    let C' := C.map (Function.Embedding.subtype _)
    C'.Nonempty ∧ C' ⊆ S ∧ (G.restrict C').toHypergraph.IsConnected ∧
      ∀ e ∈ incEdgesSet G C', e ∉ (G.induce C').edges → (e ∩ (Sᶜ : Finset V)).Nonempty := by
  classical
  intro C'
  have hCne : C.Nonempty := nonempty_of_mem_components hC
  have hC'ne : C'.Nonempty := by
    rcases hCne with ⟨q, hq⟩; exact ⟨q.1, mem_map_of_mem _ hq⟩
  have hC'S : C' ⊆ S := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨q, _, rfl⟩; exact q.2
  have hmemC : ∀ {x : V} (hx : x ∈ C'), (⟨x, hC'S hx⟩ : ↥S) ∈ C := fun {x} hx ↦ by
    rcases mem_map.mp hx with ⟨q, hq, hqx⟩
    have hqeq : q = ⟨x, hC'S hx⟩ := Subtype.ext hqx
    exact hqeq ▸ hq
  have hconnC : ((G.restrict S).restrict C).toHypergraph.IsConnected := by
    rcases hCne with ⟨x₀, hx₀⟩
    refine ⟨⟨⟨x₀, hx₀⟩, by simp⟩, fun ⟨x, hx⟩ _ ⟨y, hy⟩ _ ↦ ?_⟩
    have hxC : x ∈ (G.restrict S).componentOf x₀ := by
      rwa [componentOf_eq_of_mem_components hC hx₀]
    have hyC : y ∈ (G.restrict S).componentOf x₀ := by
      rwa [componentOf_eq_of_mem_components hC hx₀]
    have hrx := reflTransGen_restrict_of_component hC hx₀
      (mem_componentOf_iff.mp hxC).2.2 hx
    have hry := reflTransGen_restrict_of_component hC hx₀
      (mem_componentOf_iff.mp hyC).2.2 hy
    have hrx' : ((G.restrict S).restrict C).toHypergraph.VertReachable ⟨x₀, hx₀⟩ ⟨x, hx⟩ :=
      ⟨by simp, by simp, hrx⟩
    have hry' : ((G.restrict S).restrict C).toHypergraph.VertReachable ⟨x₀, hx₀⟩ ⟨y, hy⟩ :=
      ⟨by simp, by simp, hry⟩
    exact hrx'.symm.trans hry'
  let φ : ↥C' ≃ ↥C :=
    { toFun := fun x ↦ ⟨⟨x.1, hC'S x.2⟩, hmemC x.2⟩
      invFun := fun q ↦ ⟨q.1.1, mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hiso : (G.restrict C').Iso ((G.restrict S).restrict C) :=
    ⟨φ, fun e _ ↦ by
      rw [mem_edges_restrict_iff, mem_edges_restrict_iff, mem_edges_restrict_iff]
      have hmap : ((e.map φ.toEmbedding).map (Function.Embedding.subtype _)).map
          (Function.Embedding.subtype _) = e.map (Function.Embedding.subtype _) := by
        ext v; simp only [mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨a, ⟨b, ⟨c, hce, hbc⟩, hab⟩, hbv⟩
          exact ⟨c, hce, by rw [← hbv, ← hab, ← hbc]; rfl⟩
        · rintro ⟨c, hce, hcv⟩
          exact ⟨⟨c.1, hC'S c.2⟩, ⟨φ c, ⟨c, hce, rfl⟩, rfl⟩, hcv⟩
      rw [hmap]⟩
  have hconnC' : (G.restrict C').toHypergraph.IsConnected :=
    (Iso.isConnected_iff hiso).mpr hconnC
  refine ⟨hC'ne, hC'S, hconnC', fun e he he_not ↦ ?_⟩
  rcases mem_incEdgesSet_iff.mp he with ⟨heG, x, hx⟩
  rcases mem_inter.mp hx with ⟨hxe, hxC'⟩
  by_contra hnone
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
  have heS_sub : e ⊆ S := fun y hy ↦ by_contra fun hyS ↦
    disjoint_left.mp hnone hy (mem_compl.mpr hyS)
  have heS : (e.subtype (· ∈ S)) ∈ (G.restrict S).edges := by
    rw [mem_edges_restrict_iff]
    have hm : (e.subtype (· ∈ S)).map (Function.Embedding.subtype _) = e := by
      ext w; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hwe, rfl⟩ ↦ hwe, fun hw ↦ ⟨w, heS_sub hw, hw, rfl⟩⟩
    rwa [hm]
  rcases mem_map.mp hxC' with ⟨qx, hqxC, hqx_eq⟩
  have hqx_val : qx.1 = x := hqx_eq
  have heC' : e ⊆ C' := fun y hye ↦ by
    have hqyS : y ∈ S := heS_sub hye
    have hadj : (G.restrict S).toHypergraph.Adj qx ⟨y, hqyS⟩ := by
      refine ⟨_, coe_mem_toHypergraph_edgeSet.mpr heS,
        mem_coe.mpr (mem_subtype.mpr (hqx_val ▸ hxe)),
        mem_coe.mpr (mem_subtype.mpr hye)⟩
    have hreach : (G.restrict S).toHypergraph.VertReachable qx ⟨y, hqyS⟩ :=
      Hypergraph.VertReachable.of_adj hadj
    have hyC : (⟨y, hqyS⟩ : ↥S) ∈ C := by
      rw [← componentOf_eq_of_mem_components hC hqxC]
      exact mem_componentOf_iff.mpr hreach
    exact mem_map.mpr ⟨⟨y, hqyS⟩, hyC, rfl⟩
  exact he_not (mem_induce_edges_iff.mpr ⟨heG, heC'⟩)

/-- A nonempty connected subset `T ⊆ S` is contained in a single lifted component of
`G.restrict S`. -/
theorem exists_component_superset_of_isConnected [DecidableEq V]
    {G : UniformHypergraph 3 V} {S T : Finset V} (hTS : T ⊆ S) (hTne : T.Nonempty)
    (hconnT : (G.restrict T).toHypergraph.IsConnected) :
    ∃ C ∈ (G.restrict S).components, T ⊆ C.map (Function.Embedding.subtype _) := by
  classical
  rcases hTne with ⟨t₀, ht₀⟩
  let q₀ : ↥S := ⟨t₀, hTS ht₀⟩
  let C := (G.restrict S).componentOf q₀
  refine ⟨C, (G.restrict S).componentOf_mem_components q₀, fun t ht ↦ ?_⟩
  have hreachT : (G.restrict T).toHypergraph.VertReachable ⟨t₀, ht₀⟩ ⟨t, ht⟩ :=
    hconnT.2 (by simp) (by simp)
  have hstep : ∀ {a b : ↥T}, Relation.ReflTransGen (G.restrict T).toHypergraph.Adj a b →
      Relation.ReflTransGen (G.restrict S).toHypergraph.Adj ⟨a.1, hTS a.2⟩ ⟨b.1, hTS b.2⟩ := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases huv with ⟨s, hs, hus, hvs⟩
      rw [toHypergraph_edgeSet] at hs
      rcases hs with ⟨e, heT, rfl⟩
      have heG : e.map (Function.Embedding.subtype _) ∈ G.edges := mem_edges_restrict_iff.mp heT
      have heS : (e.map (Function.Embedding.subtype _)).subtype (· ∈ S) ∈ (G.restrict S).edges := by
        rw [mem_edges_restrict_iff]
        have hm : ((e.map (Function.Embedding.subtype _)).subtype (· ∈ S)).map
            (Function.Embedding.subtype _) = e.map (Function.Embedding.subtype _) := by
          ext z
          refine ⟨fun hzm ↦ ?_, fun hzm ↦ ?_⟩
          · rcases mem_map.mp hzm with ⟨r, hr, rfl⟩
            exact mem_subtype.mp hr
          · rcases mem_map.mp hzm with ⟨w, _, rfl⟩
            exact mem_map.mpr ⟨⟨w.1, hTS w.2⟩, mem_subtype.mpr hzm, rfl⟩
        rwa [hm]
      refine Relation.ReflTransGen.tail ih ⟨_, coe_mem_toHypergraph_edgeSet.mpr heS, ?_, ?_⟩
      · exact mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem _ hus))
      · exact mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem _ hvs))
  have hreachS : (G.restrict S).toHypergraph.VertReachable q₀ ⟨t, hTS ht⟩ :=
    ⟨by simp, by simp, hstep hreachT.2.2⟩
  exact mem_map.mpr ⟨⟨t, hTS ht⟩, mem_componentOf_iff.mpr hreachS, rfl⟩

/-- `Fin` star degree identities: center `0` has degree `k` and every leaf `v ≠ 0` has degree `1`
and fails `IsCenter` when `2 ≤ k`. -/
private lemma looseStarUniform_degree_zero (k : ℕ) :
    (looseStarUniform 3 k).degree ⟨0, by omega⟩ = k := by
  rw [degree_def]
  have hinc : (looseStarUniform 3 k).incEdges ⟨0, by omega⟩ = (looseStarUniform 3 k).edges := by
    ext e; rw [mem_incEdges_iff, and_iff_left_iff_imp]
    intro he
    rcases mem_edges_looseStarUniform_iff.mp he with ⟨j, rfl⟩
    exact (mem_looseStarEdge_iff (by decide)).mpr (Or.inl rfl)
  rw [hinc, card_edges_looseStarUniform (by decide) k]

private lemma looseStarUniform_leaf_unique_edge {k : ℕ} {v : Fin (1 + (3 - 1) * k)}
    (hv : v.1 ≠ 0) :
    ∃! j : Fin k, v ∈ looseStarEdge 3 k j := by
  have hk0 : 0 < k := by have := v.2; omega
  let j₀ : Fin k := ⟨(v.1 - 1) / 2, by have := v.2; omega⟩
  refine ⟨j₀, (mem_looseStarEdge_iff (by decide)).mpr (Or.inr ⟨by dsimp [j₀]; omega,
    by dsimp [j₀]; omega⟩), fun j hj ↦ ?_⟩
  rcases (mem_looseStarEdge_iff (by decide)).mp hj with h0 | ⟨h1, h2⟩
  · exact absurd h0 hv
  · exact Fin.ext (by dsimp [j₀]; omega)

private lemma looseStarUniform_degree_leaf {k : ℕ} {v : Fin (1 + (3 - 1) * k)} (hv : v.1 ≠ 0) :
    (looseStarUniform 3 k).degree v = 1 := by
  obtain ⟨j₀, hj₀, huniq⟩ := looseStarUniform_leaf_unique_edge hv
  rw [degree_def]
  have hinc : (looseStarUniform 3 k).incEdges v = {looseStarEdge 3 k j₀} := by
    ext e; rw [mem_incEdges_iff, mem_singleton]
    refine ⟨fun ⟨he, hve⟩ ↦ ?_, fun he ↦ ?_⟩
    · rcases mem_edges_looseStarUniform_iff.mp he with ⟨j, rfl⟩
      rw [huniq j hve]
    · subst he
      exact ⟨mem_edges_looseStarUniform_iff.mpr ⟨j₀, rfl⟩, hj₀⟩
  rw [hinc, card_singleton]

private lemma not_isCenter_looseStarUniform_leaf {k : ℕ} (hk : 2 ≤ k)
    {v : Fin (1 + (3 - 1) * k)} (hv : v.1 ≠ 0) :
    ¬ IsCenter (looseStarUniform 3 k) v := by
  intro hc
  obtain ⟨j₀, -, huniq⟩ := looseStarUniform_leaf_unique_edge hv
  have hmem := (isCenter_iff_forall_mem_edges (isLinear_looseStarUniform (by decide) k)
    (isConnected_looseStarUniform (by decide) k) v).mp hc
  let j₁ : Fin k := ⟨if j₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hjne : j₁ ≠ j₀ := by
    intro h
    have hv' := congrArg Fin.val h
    dsimp [j₁] at hv'
    split_ifs at hv' with h0' <;> omega
  have hv_in := hmem (looseStarEdge 3 k j₁)
    (mem_edges_looseStarUniform_iff.mpr ⟨j₁, rfl⟩)
  exact hjne (huniq j₁ hv_in)

/-- Structure of a nontrivial `3`-uniform loose star (`2 ≤ k`): unique `1`-center `c` of degree `k`
and `2 * k` leaves `w ≠ c` of degree `1`, with `#V = 2 * k + 1` and `#U.edges = k`. -/
theorem isStarSubgraph_unique_center [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} {k : ℕ} (hk : 2 ≤ k) (hiso : U.IsIso (looseStarUniform 3 k)) :
    Fintype.card V = 2 * k + 1 ∧ #U.edges = k ∧
      ∃! c : V, IsCenter U c ∧ U.degree c = k ∧
        ∀ w : V, w ≠ c → ¬ IsCenter U w ∧ U.degree w = 1 := by
  rcases isIso_iff.mp hiso.symm with ⟨φ⟩
  have hcardV : Fintype.card V = 2 * k + 1 := by
    have h := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_fin] at h; omega
  have hcardE : #U.edges = k := by
    rw [← φ.card_edges_eq, card_edges_looseStarUniform (by decide) k]
  let c₀ : Fin (1 + (3 - 1) * k) := ⟨0, by omega⟩
  have hc_cent : IsCenter U (φ c₀) := by
    rw [Iso.isCenter_iff φ]
    exact (isCenter_iff_forall_mem_edges (isLinear_looseStarUniform (by decide) k)
      (isConnected_looseStarUniform (by decide) k) c₀).mpr fun e he ↦ by
      rcases mem_edges_looseStarUniform_iff.mp he with ⟨j, rfl⟩
      exact (mem_looseStarEdge_iff (by decide)).mpr (Or.inl rfl)
  have hc_deg : U.degree (φ c₀) = k := by
    rw [φ.degree_eq c₀]
    exact looseStarUniform_degree_zero k
  have hleaves : ∀ w : V, w ≠ φ c₀ → ¬ IsCenter U w ∧ U.degree w = 1 := fun w hw ↦ by
    let x := φ.toEquiv.symm w
    have hx_ne : x ≠ c₀ := fun h ↦ hw (by
      calc w = φ x := (by rw [← φ.coe_toEquiv]; exact (φ.toEquiv.apply_symm_apply w).symm)
        _ = φ c₀ := congrArg φ h)
    have hx_val : x.1 ≠ 0 := fun h ↦ hx_ne (Fin.ext h)
    have hw_eq : w = φ x := by
      rw [← φ.coe_toEquiv]; exact (φ.toEquiv.apply_symm_apply w).symm
    refine ⟨fun hc ↦ not_isCenter_looseStarUniform_leaf hk hx_val
      ((Iso.isCenter_iff φ).mp (hw_eq ▸ hc)), ?_⟩
    rw [hw_eq, φ.degree_eq x]
    exact looseStarUniform_degree_leaf hx_val
  refine ⟨hcardV, hcardE, φ c₀, ⟨hc_cent, hc_deg, hleaves⟩, fun c' hc' ↦ by_contra fun hne ↦ ?_⟩
  exact (hleaves c' hne).1 hc'.1

/-- Small loose stars (`k ≤ 1`): `S_0` has `1` vertex, and `S_1` has `3` vertices and `1` edge. -/
theorem isStarSubgraph_small_cards [Fintype V] {U : UniformHypergraph 3 V} {k : ℕ}
    (hk : k ≤ 1) (hiso : U.IsIso (looseStarUniform 3 k)) :
    (k = 0 ∧ Fintype.card V = 1) ∨ (k = 1 ∧ Fintype.card V = 3 ∧ #U.edges = 1) := by
  rcases isIso_iff.mp hiso.symm with ⟨φ⟩
  have hcardV := Fintype.card_congr φ.toEquiv
  have hcardE := φ.card_edges_eq
  rw [card_edges_looseStarUniform (by decide) k] at hcardE
  rw [Fintype.card_fin] at hcardV
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Or.inl ⟨rfl, by simpa using hcardV.symm⟩
  · exact Or.inr ⟨rfl, by simpa using hcardV.symm, hcardE.symm⟩

end ComponentHelpers

/-! ### 2. Lemma 3.7 (`\label{lmcon}`, `main.tex:659–671`): `2`-Connectivity of `G` -/

section Lemma37

variable {V : Type*}

private lemma star_component_two_le_k_and_no_two_inter [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) {u : V}
    {C : Finset ↥({u}ᶜ : Finset V)} (hC : C ∈ (G.restrict ({u}ᶜ : Finset V)).components)
    (hstar : IsStarSubgraph (G.restrict (C.map (Function.Embedding.subtype _)))) :
    let S := C.map (Function.Embedding.subtype _)
    (∃ k : ℕ, 2 ≤ k ∧ (G.restrict S).IsIso (looseStarUniform 3 k)) ∧
      ∀ e ∈ G.edges, u ∈ e → #(e ∩ S) ≤ 1 := by
  classical
  intro S
  obtain ⟨_, hSsub, _, hbd⟩ := restrict_component_isConnected hC
  have huS : u ∉ S := fun hu ↦ mem_compl.mp (hSsub hu) (mem_singleton_self u)
  rw [isStarSubgraph_def] at hstar
  rcases hstar with ⟨k, hiso⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    rcases isStarSubgraph_small_cards (by omega) hiso with ⟨rfl, hcard1⟩ | ⟨rfl, hcard3, hedges1⟩
    · have hS1 : #S = 1 := by rw [← Fintype.card_coe]; exact hcard1
      obtain ⟨v, hv_eq⟩ := card_eq_one.mp hS1
      have hdeg1 : G.degree v ≤ 1 := by
        rw [← card_incEdgesSet_singleton, incEdgesSet_singleton]
        refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
        rcases mem_incEdges_iff.mp he₁ with ⟨he₁G, hve₁⟩
        rcases mem_incEdges_iff.mp he₂ with ⟨he₂G, hve₂⟩
        have hnot1 : e₁ ∉ (G.induce S).edges := fun hm ↦ by
          have := card_le_card (mem_induce_edges_iff.mp hm).2
          rw [G.edge_card e₁ he₁G, hS1] at this; omega
        have hnot2 : e₂ ∉ (G.induce S).edges := fun hm ↦ by
          have := card_le_card (mem_induce_edges_iff.mp hm).2
          rw [G.edge_card e₂ he₂G, hS1] at this; omega
        have hu1 : u ∈ e₁ := by
          obtain ⟨z, hz⟩ := hbd e₁ (mem_incEdgesSet_iff.mpr ⟨he₁G,
            ⟨v, mem_inter.mpr ⟨hve₁, by change v ∈ S; rw [hv_eq]; simp⟩⟩⟩) hnot1
          have hzu : z = u := by simpa using (mem_inter.mp hz).2
          exact hzu ▸ (mem_inter.mp hz).1
        have hu2 : u ∈ e₂ := by
          obtain ⟨z, hz⟩ := hbd e₂ (mem_incEdgesSet_iff.mpr ⟨he₂G,
            ⟨v, mem_inter.mpr ⟨hve₂, by change v ∈ S; rw [hv_eq]; simp⟩⟩⟩) hnot2
          have hzu : z = u := by simpa using (mem_inter.mp hz).2
          exact hzu ▸ (mem_inter.mp hz).1
        have huv : u ≠ v := fun h ↦ huS (hv_eq ▸ h ▸ by simp)
        exact hG.isLinear.eq_of_pair_subset he₁G he₂G huv hu1 hve₁ hu2 hve₂
      have h2 := hG.two_le_degree v
      omega
    · have hS3 : #S = 3 := by rw [← Fintype.card_coe]; exact hcard3
      have hind1 : #(G.induce S).edges = 1 := by
        rw [← card_edges_restrict]; exact hedges1
      obtain ⟨e₀, he₀_eq⟩ := card_eq_one.mp hind1
      have he₀S : e₀ ∈ (G.induce S).edges := he₀_eq ▸ mem_singleton_self e₀
      have hinc_sub : incEdgesSet G S ⊆
          {e₀} ∪ (S.biUnion fun x ↦ (G.incEdges u).filter (fun e ↦ x ∈ e)) := by
        intro e he
        by_cases heS : e ∈ (G.induce S).edges
        · rw [he₀_eq] at heS; exact mem_union_left _ heS
        · obtain ⟨z, hz⟩ := hbd e he heS
          have hzu : z = u := by simpa using (mem_inter.mp hz).2
          have hue : u ∈ e := hzu ▸ (mem_inter.mp hz).1
          rcases (mem_incEdgesSet_iff.mp he).2 with ⟨x, hx⟩
          rcases mem_inter.mp hx with ⟨hxe, hxS⟩
          exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxS,
            mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨(mem_incEdgesSet_iff.mp he).1, hue⟩, hxe⟩⟩)
      have hcard_x : ∀ x ∈ S, #((G.incEdges u).filter (fun e ↦ x ∈ e)) ≤ 1 := fun x hxS ↦ by
        refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
        have h1 := mem_filter.mp he₁; have h2 := mem_filter.mp he₂
        have hux : u ≠ x := fun h ↦ huS (h ▸ hxS)
        exact hG.isLinear.eq_of_pair_subset (mem_incEdges_iff.mp h1.1).1
          (mem_incEdges_iff.mp h2.1).1 hux (mem_incEdges_iff.mp h1.1).2 h1.2
          (mem_incEdges_iff.mp h2.1).2 h2.2
      have hcard_le : #(incEdgesSet G S) ≤ 4 := by
        calc #(incEdgesSet G S)
            ≤ #({e₀} ∪ (S.biUnion fun x ↦ (G.incEdges u).filter (fun e ↦ x ∈ e))) :=
              card_le_card hinc_sub
          _ ≤ 1 + #(S.biUnion fun x ↦ (G.incEdges u).filter (fun e ↦ x ∈ e)) :=
              (card_insert_le _ _).trans (by simp)
          _ ≤ 1 + ∑ x ∈ S, #((G.incEdges u).filter (fun e ↦ x ∈ e)) :=
              Nat.add_le_add_left card_biUnion_le 1
          _ ≤ 1 + ∑ _x ∈ S, 1 := Nat.add_le_add_left (sum_le_sum hcard_x) 1
          _ = 4 := by simp [hS3]
      have hdense := hG.mul_card_le_incEdgesSet S
      rw [hS3] at hdense
      omega
  refine ⟨⟨k, hk2, hiso⟩, fun e heG hue ↦ ?_⟩
  by_contra hgt
  have h2le : 2 ≤ #(e ∩ S) := by omega
  obtain ⟨_, _, c', ⟨hc'_cent, _, hc'_leaves⟩, _⟩ := isStarSubgraph_unique_center hk2 hiso
  let c : V := c'.1
  have hcS : c ∈ S := c'.2
  have hcent_all : ∀ f ∈ (G.induce S).edges, c ∈ f := fun f hf ↦ by
    have hfR : f.subtype (· ∈ S) ∈ (G.restrict S).edges := by
      rw [mem_edges_restrict_iff]
      have hm : (f.subtype (· ∈ S)).map (Function.Embedding.subtype _) = f := by
        ext w; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hwf, rfl⟩ ↦ hwf, fun hwf ↦ ⟨w, (mem_induce_edges_iff.mp hf).2 hwf,
          hwf, rfl⟩⟩
      rw [hm]
      exact (mem_induce_edges_iff.mp hf).1
    have hmem := (isCenter_iff_forall_mem_edges (hG.isLinear.restrict S)
      (restrict_component_isConnected hC).2.2.1 c').mp hc'_cent _ hfR
    exact mem_subtype.mp hmem
  have hdeg_leaf : ∀ (w : V) (hwS : w ∈ S), w ≠ c → (G.restrict S).degree ⟨w, hwS⟩ = 1 :=
    fun w hwS hwc ↦ (hc'_leaves ⟨w, hwS⟩ (fun h ↦ hwc (congrArg Subtype.val h))).2
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < #(e ∩ S))
  have hae := (mem_inter.mp ha).1; have haS := (mem_inter.mp ha).2
  have hbe := (mem_inter.mp hb).1; have hbS := (mem_inter.mp hb).2
  have hac : a ≠ c := by
    rintro rfl
    obtain ⟨f, hf, hbf⟩ : ∃ f ∈ (G.induce S).edges, b ∈ f := by
      have : (G.restrict S).degree ⟨b, hbS⟩ = 1 := hdeg_leaf b hbS hab.symm
      obtain ⟨f', hf'⟩ := card_pos.mp
        (by rw [← degree_def, this]; decide : 0 < #((G.restrict S).incEdges ⟨b, hbS⟩))
      rcases mem_incEdges_iff.mp hf' with ⟨hf'R, hbf'⟩
      refine ⟨f'.map (Function.Embedding.subtype _), mem_induce_edges_iff.mpr
        ⟨mem_edges_restrict_iff.mp hf'R, fun z hz ↦ by
          rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact q.2⟩, mem_map_of_mem _ hbf'⟩
    have hcf := hcent_all f hf
    have heq := hG.isLinear.eq_of_pair_subset heG (mem_induce_edges_iff.mp hf).1
      hab.symm hbe hae hbf hcf
    exact huS ((mem_induce_edges_iff.mp hf).2 (heq ▸ hue))
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨f, hf, haf⟩ : ∃ f ∈ (G.induce S).edges, a ∈ f := by
      have : (G.restrict S).degree ⟨a, haS⟩ = 1 := hdeg_leaf a haS hac
      obtain ⟨f', hf'⟩ := card_pos.mp
        (by rw [← degree_def, this]; decide : 0 < #((G.restrict S).incEdges ⟨a, haS⟩))
      rcases mem_incEdges_iff.mp hf' with ⟨hf'R, haf'⟩
      refine ⟨f'.map (Function.Embedding.subtype _), mem_induce_edges_iff.mpr
        ⟨mem_edges_restrict_iff.mp hf'R, fun z hz ↦ by
          rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact q.2⟩, mem_map_of_mem _ haf'⟩
    have hcf := hcent_all f hf
    have heq := hG.isLinear.eq_of_pair_subset heG (mem_induce_edges_iff.mp hf).1
      hab hae hbe haf hcf
    exact huS ((mem_induce_edges_iff.mp hf).2 (heq ▸ hue))
  have get_leaf_edge : ∀ w : V, ∀ hwS : w ∈ S, w ≠ c →
      ∃ f ∈ (G.induce S).edges, w ∈ f ∧ c ∈ f := fun w hwS hwc ↦ by
    have hd1 := hdeg_leaf w hwS hwc
    obtain ⟨f', hf'⟩ := card_pos.mp
      (by rw [← degree_def, hd1]; decide : 0 < #((G.restrict S).incEdges ⟨w, hwS⟩))
    rcases mem_incEdges_iff.mp hf' with ⟨hf'R, hwf'⟩
    have hfS : f'.map (Function.Embedding.subtype _) ∈ (G.induce S).edges :=
      mem_induce_edges_iff.mpr ⟨mem_edges_restrict_iff.mp hf'R, fun z hz ↦ by
        rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact q.2⟩
    exact ⟨_, hfS, mem_map_of_mem _ hwf', hcent_all _ hfS⟩
  obtain ⟨fa, hfaS, hafa, hcfa⟩ := get_leaf_edge a haS hac
  obtain ⟨fb, hfbS, hbfb, hcfb⟩ := get_leaf_edge b hbS hbc
  have hfa_ne_fb : fa ≠ fb := fun h ↦ by
    have heq := hG.isLinear.eq_of_pair_subset heG (mem_induce_edges_iff.mp hfaS).1 hab
      hae hbe hafa (h ▸ hbfb)
    exact huS ((mem_induce_edges_iff.mp hfaS).2 (heq ▸ hue))
  have hca_ne_b : b ∉ fa := fun hbfa ↦
    hfa_ne_fb (hG.isLinear.eq_of_pair_subset (mem_induce_edges_iff.mp hfaS).1
      (mem_induce_edges_iff.mp hfbS).1 hbc hbfa hcfa hbfb hcfb)
  have hcb_ne_a : a ∉ fb := fun hafb ↦
    hfa_ne_fb (hG.isLinear.eq_of_pair_subset (mem_induce_edges_iff.mp hfaS).1
      (mem_induce_edges_iff.mp hfbS).1 hac hafa hcfa hafb hcfb)
  have ha_fa : #(fa.erase c |>.erase a) = 1 := by
    have hfaG := (mem_induce_edges_iff.mp hfaS).1
    have hmem_ac : a ∈ fa.erase c := mem_erase.mpr ⟨hac, hafa⟩
    rw [card_erase_of_mem hmem_ac, card_erase_of_mem hcfa, G.edge_card _ hfaG]
  have hb_fb : #(fb.erase c |>.erase b) = 1 := by
    have hfbG := (mem_induce_edges_iff.mp hfbS).1
    have hmem_bc : b ∈ fb.erase c := mem_erase.mpr ⟨hbc, hbfb⟩
    rw [card_erase_of_mem hmem_bc, card_erase_of_mem hcfb, G.edge_card _ hfbG]
  obtain ⟨a', ha'_eq⟩ := card_eq_one.mp ha_fa
  obtain ⟨b', hb'_eq⟩ := card_eq_one.mp hb_fb
  have ha'_mem : a' ∈ fa := mem_of_mem_erase (mem_of_mem_erase (ha'_eq ▸ mem_singleton_self a'))
  have hb'_mem : b' ∈ fb := mem_of_mem_erase (mem_of_mem_erase (hb'_eq ▸ mem_singleton_self b'))
  have ha'c : a' ≠ c := ne_of_mem_erase (mem_of_mem_erase (ha'_eq ▸ mem_singleton_self a'))
  have ha'a : a' ≠ a := ne_of_mem_erase (ha'_eq ▸ mem_singleton_self a')
  have hb'c : b' ≠ c := ne_of_mem_erase (mem_of_mem_erase (hb'_eq ▸ mem_singleton_self b'))
  have hb'b : b' ≠ b := ne_of_mem_erase (hb'_eq ▸ mem_singleton_self b')
  have ha'b : a' ≠ b := fun h ↦ hca_ne_b (h ▸ ha'_mem)
  have hb'a : b' ≠ a := fun h ↦ hcb_ne_a (h ▸ hb'_mem)
  have ha'b' : a' ≠ b' := fun h ↦
    hfa_ne_fb (hG.isLinear.eq_of_pair_subset (mem_induce_edges_iff.mp hfaS).1
      (mem_induce_edges_iff.mp hfbS).1 ha'c ha'_mem hcfa (h ▸ hb'_mem) hcfb)
  have ha'S : a' ∈ S := (mem_induce_edges_iff.mp hfaS).2 ha'_mem
  have hb'S : b' ∈ S := (mem_induce_edges_iff.mp hfbS).2 hb'_mem
  let T : Finset V := {a, a', b, b'}
  have hT4 : #T = 4 := by
    rw [card_insert_of_notMem (by simp [ha'a.symm, hab, hb'a.symm]),
      card_insert_of_notMem (by simp [ha'b, ha'b']), card_pair hb'b.symm]
  have hincT : incEdgesSet G T ⊆
      {fa, fb, e} ∪ ((G.incEdges u).filter (fun g ↦ a' ∈ g)) ∪
        ((G.incEdges u).filter (fun g ↦ b' ∈ g)) := by
    intro g hg
    by_cases hgS : g ∈ (G.induce S).edges
    · have hcg := hcent_all g hgS
      rcases (mem_incEdgesSet_iff.mp hg).2 with ⟨z, hz⟩
      rcases mem_inter.mp hz with ⟨hzg, hzT⟩
      simp only [T, mem_insert, mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl | rfl
      · have := hG.isLinear.eq_of_pair_subset (mem_induce_edges_iff.mp hgS).1
          (mem_induce_edges_iff.mp hfaS).1 hac hzg hcg hafa hcfa
        simp [this]
      · have := hG.isLinear.eq_of_pair_subset (mem_induce_edges_iff.mp hgS).1
          (mem_induce_edges_iff.mp hfaS).1 ha'c hzg hcg ha'_mem hcfa
        simp [this]
      · have := hG.isLinear.eq_of_pair_subset (mem_induce_edges_iff.mp hgS).1
          (mem_induce_edges_iff.mp hfbS).1 hbc hzg hcg hbfb hcfb
        simp [this]
      · have := hG.isLinear.eq_of_pair_subset (mem_induce_edges_iff.mp hgS).1
          (mem_induce_edges_iff.mp hfbS).1 hb'c hzg hcg hb'_mem hcfb
        simp [this]
    · have hgu : u ∈ g := by
        rcases (mem_incEdgesSet_iff.mp hg).2 with ⟨z, hz⟩
        have hzS : z ∈ S := by
          simp only [T, mem_inter, mem_insert, mem_singleton] at hz
          rcases hz.2 with rfl | rfl | rfl | rfl <;> assumption
        have hg_inc : g ∈ incEdgesSet G S :=
          mem_incEdgesSet_iff.mpr
            ⟨(mem_incEdgesSet_iff.mp hg).1, z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hzS⟩⟩
        obtain ⟨w, hw⟩ := hbd g hg_inc hgS
        have hwu : w = u := by simpa using (mem_inter.mp hw).2
        exact hwu ▸ (mem_inter.mp hw).1
      rcases (mem_incEdgesSet_iff.mp hg).2 with ⟨z, hz⟩
      rcases mem_inter.mp hz with ⟨hzg, hzT⟩
      have hgG := (mem_incEdgesSet_iff.mp hg).1
      simp only [T, mem_insert, mem_singleton] at hzT
      rcases hzT with hza | hza' | hzb | hzb'
      · rw [hza] at hzg
        have : g = e := hG.isLinear.eq_of_pair_subset hgG heG (x := u) (y := a)
          (fun h ↦ huS (h ▸ haS)) hgu hzg hue hae
        simp [this]
      · rw [hza'] at hzg
        exact mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨hgG, hgu⟩, hzg⟩))
      · rw [hzb] at hzg
        have : g = e := hG.isLinear.eq_of_pair_subset hgG heG (x := u) (y := b)
          (fun h ↦ huS (h ▸ hbS)) hgu hzg hue hbe
        simp [this]
      · rw [hzb'] at hzg
        exact mem_union_right _ (mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨hgG, hgu⟩, hzg⟩)
  have hle_a' : #((G.incEdges u).filter (fun g ↦ a' ∈ g)) ≤ 1 := Finset.card_le_one.mpr
    fun g₁ h₁ g₂ h₂ ↦ hG.isLinear.eq_of_pair_subset
      (mem_incEdges_iff.mp (mem_filter.mp h₁).1).1
      (mem_incEdges_iff.mp (mem_filter.mp h₂).1).1 (x := u) (y := a') (fun h ↦ huS (h ▸ ha'S))
      (mem_incEdges_iff.mp (mem_filter.mp h₁).1).2 (mem_filter.mp h₁).2
      (mem_incEdges_iff.mp (mem_filter.mp h₂).1).2 (mem_filter.mp h₂).2
  have hle_b' : #((G.incEdges u).filter (fun g ↦ b' ∈ g)) ≤ 1 := Finset.card_le_one.mpr
    fun g₁ h₁ g₂ h₂ ↦ hG.isLinear.eq_of_pair_subset
      (mem_incEdges_iff.mp (mem_filter.mp h₁).1).1
      (mem_incEdges_iff.mp (mem_filter.mp h₂).1).1 (x := u) (y := b') (fun h ↦ huS (h ▸ hb'S))
      (mem_incEdges_iff.mp (mem_filter.mp h₁).1).2 (mem_filter.mp h₁).2
      (mem_incEdges_iff.mp (mem_filter.mp h₂).1).2 (mem_filter.mp h₂).2
  have h5 : #(incEdgesSet G T) ≤ 5 := by
    calc #(incEdgesSet G T)
        ≤ #({fa, fb, e} ∪ ((G.incEdges u).filter (fun g ↦ a' ∈ g)) ∪
            ((G.incEdges u).filter (fun g ↦ b' ∈ g))) := card_le_card hincT
      _ ≤ #({fa, fb, e} ∪ ((G.incEdges u).filter (fun g ↦ a' ∈ g))) +
            #((G.incEdges u).filter (fun g ↦ b' ∈ g)) := card_union_le _ _
      _ ≤ #({fa, fb, e} : Finset (Finset V)) + #((G.incEdges u).filter (fun g ↦ a' ∈ g)) +
            #((G.incEdges u).filter (fun g ↦ b' ∈ g)) :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 3 + 1 + 1 := by
          have h3 : #({fa, fb, e} : Finset (Finset V)) ≤ 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le fb {e}).trans (by simp)))
          omega
      _ = 5 := rfl
  have hdense := hG.mul_card_le_incEdgesSet T
  rw [hT4] at hdense
  omega

private lemma exists_edge_crossing_of_isConnected [DecidableEq V] {H : UniformHypergraph 3 V}
    (hconn : H.toHypergraph.IsConnected) {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∉ A) :
    ∃ e ∈ H.edges, (e ∩ A).Nonempty ∧ ¬ e ⊆ A := by
  obtain ⟨x, y, hxA, hyA, s, hs, hxs, hys⟩ := exists_adj_boundary
    (hconn.2 (by simp : a ∈ _) (by simp : b ∈ _)).2.2 ha hb
  rw [toHypergraph_edgeSet] at hs
  rcases hs with ⟨e, heH, rfl⟩
  exact ⟨e, heH, ⟨x, mem_inter.mpr ⟨hxs, hxA⟩⟩, fun hsub ↦ hyA (hsub hys)⟩

private lemma embeds_restrict_mono {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {A B : Finset V} (hAB : A ⊆ B)
    (h : F.Embeds (G.restrict A)) : F.Embeds (G.restrict B) := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  let g : U → ↥B := fun u ↦ ⟨(f u).1, hAB (f u).2⟩
  refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr
    ⟨fun _ _ hEq ↦ hinj (Subtype.ext (congrArg (fun q : ↥B ↦ q.1) hEq)),
      isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have h1 := mem_edges_restrict_iff.mp (hhom.image_mem he)
  rw [mem_edges_restrict_iff]
  have hm : (e.image g).map (Function.Embedding.subtype _) =
      (e.image f).map (Function.Embedding.subtype _) := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases mem_map.mp hv with ⟨q, hq, hqv⟩
      rcases mem_image.mp hq with ⟨u, hu, rfl⟩
      exact mem_map.mpr ⟨f u, mem_image_of_mem f hu, hqv⟩
    · rcases mem_map.mp hv with ⟨q, hq, hqv⟩
      rcases mem_image.mp hq with ⟨u, hu, rfl⟩
      exact mem_map.mpr ⟨g u, mem_image_of_mem g hu, hqv⟩
  rwa [hm]

/-- Every extremal candidate `G` is `2`-connected: deleting any vertex `u : V` leaves
`G.restrict ({u}ᶜ : Finset V)` connected. -/
theorem IsExtremalCandidate.twoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) (u : V) :
    (G.restrict ({u}ᶜ : Finset V)).toHypergraph.IsConnected := by
  classical
  let Gu := G.restrict ({u}ᶜ : Finset V)
  by_contra hdisc
  have h11 := hG.eleven_le_card
  have hGu_ne : Nonempty ↥({u}ᶜ : Finset V) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, card_compl, card_singleton]; omega
  have h2comp : 2 ≤ #Gu.components := by
    have hne1 : #Gu.components ≠ 1 := fun h ↦ hdisc <| by
      rw [Hypergraph.isConnected_iff_componentCount_eq_one, ← card_components_eq_componentCount]
      exact h
    have hpos : 0 < #Gu.components := by
      rcases hGu_ne with ⟨x⟩; exact card_pos.mpr ⟨Gu.componentOf x, Gu.componentOf_mem_components x⟩
    omega
  let S : Finset ↥({u}ᶜ : Finset V) → Finset V := fun C ↦ C.map (Function.Embedding.subtype _)
  have hS_sub_compl : ∀ C, S C ⊆ ({u}ᶜ : Finset V) := fun C x hx ↦ by
    rcases mem_map.mp hx with ⟨q, _, rfl⟩; exact q.2
  have hS_disj : ∀ {C₁ C₂ : Finset ↥({u}ᶜ : Finset V)},
      C₁ ∈ Gu.components → C₂ ∈ Gu.components → C₁ ≠ C₂ → Disjoint (S C₁) (S C₂) := by
    intro C₁ C₂ hC₁ hC₂ hne
    rw [disjoint_left]
    intro x hx₁ hx₂
    rcases mem_map.mp hx₁ with ⟨q₁, hq₁, rfl⟩
    rcases mem_map.mp hx₂ with ⟨q₂, hq₂, hEq⟩
    have hq_eq : q₁ = q₂ := Subtype.ext hEq.symm
    exact disjoint_left.mp (Gu.components_pairwiseDisjoint hC₁ hC₂ hne) hq₁ (hq_eq ▸ hq₂)
  let starComps := Gu.components.filter fun C ↦ IsStarSubgraph (G.restrict (S C))
  have hno_stars : starComps = ∅ := by
    by_contra hne_stars
    have hpos_stars : 1 ≤ #starComps := card_pos.mpr (nonempty_iff_ne_empty.mpr hne_stars)
    let isCentV : Finset ↥({u}ᶜ : Finset V) → V → Prop := fun C c ↦
      ∃ hc : c ∈ S C, IsCenter (G.restrict (S C)) ⟨c, hc⟩
    let allCenters : Finset V := starComps.biUnion fun C ↦ (S C).filter (isCentV C)
    let allLeaves : Finset V := starComps.biUnion fun C ↦ (S C).filter fun w ↦ ¬ isCentV C w
    have hdisj_cent : (starComps : Set (Finset ↥({u}ᶜ : Finset V))).PairwiseDisjoint
        (fun C ↦ (S C).filter (isCentV C)) := fun C₁ hC₁ C₂ hC₂ hne ↦
      (hS_disj (mem_filter.mp hC₁).1 (mem_filter.mp hC₂).1 hne).mono
        (filter_subset _ _) (filter_subset _ _)
    have hdisj_leaf : (starComps : Set (Finset ↥({u}ᶜ : Finset V))).PairwiseDisjoint
        (fun C ↦ (S C).filter fun w ↦ ¬ isCentV C w) := fun C₁ hC₁ C₂ hC₂ hne ↦
      (hS_disj (mem_filter.mp hC₁).1 (mem_filter.mp hC₂).1 hne).mono
        (filter_subset _ _) (filter_subset _ _)
    have hcard_cent_each : ∀ C ∈ starComps, #((S C).filter (isCentV C)) = 1 := fun C hC ↦ by
      rcases mem_filter.mp hC with ⟨hC_comp, hC_star⟩
      obtain ⟨⟨k, hk2, hiso⟩, _⟩ := star_component_two_le_k_and_no_two_inter hG hC_comp hC_star
      obtain ⟨_, _, c', hc'_spec, hc'_uniq⟩ := isStarSubgraph_unique_center hk2 hiso
      refine card_eq_one.mpr ⟨c'.1, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
        ⟨c'.2, c'.2, hc'_spec.1⟩, fun z hz ↦ ?_⟩⟩
      rcases mem_filter.mp hz with ⟨_, hzS, hz_cent⟩
      exact congrArg Subtype.val (hc'_uniq ⟨z, hzS⟩ ⟨hz_cent, by
        have hEq : (⟨z, hzS⟩ : ↥(S C)) = c' := by_contra fun hne ↦
          (hc'_spec.2.2 ⟨z, hzS⟩ hne).1 hz_cent
        exact hEq ▸ hc'_spec.2.1, fun w hw ↦ by
        have hEq : (⟨z, hzS⟩ : ↥(S C)) = c' := by_contra fun hne ↦
          (hc'_spec.2.2 ⟨z, hzS⟩ hne).1 hz_cent
        exact hc'_spec.2.2 w (hEq ▸ hw)⟩)
    have hcard_leaf_each : ∀ C ∈ starComps,
        4 ≤ #((S C).filter fun w ↦ ¬ isCentV C w) := fun C hC ↦ by
      rcases mem_filter.mp hC with ⟨hC_comp, hC_star⟩
      obtain ⟨⟨k, hk2, hiso⟩, _⟩ := star_component_two_le_k_and_no_two_inter hG hC_comp hC_star
      obtain ⟨hcardV, _, _⟩ := isStarSubgraph_unique_center hk2 hiso
      have hSC : #(S C) = 2 * k + 1 := by rw [← Fintype.card_coe]; exact hcardV
      have hpart := Finset.card_filter_add_card_filter_not (s := S C) (p := isCentV C)
      have h1 := hcard_cent_each C hC
      omega
    have hallCenters_card : #allCenters = #starComps := by
      rw [card_biUnion hdisj_cent, sum_congr rfl hcard_cent_each, sum_const, smul_eq_mul, mul_one]
    have hallLeaves_card : 4 * #starComps ≤ #allLeaves := by
      rw [card_biUnion hdisj_leaf]
      calc 4 * #starComps = ∑ _C ∈ starComps, 4 := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ starComps, #((S C).filter fun w ↦ ¬ isCentV C w) :=
            sum_le_sum hcard_leaf_each
    have hleaf_to_center : ∀ w ∈ allLeaves, ∃ z ∈ allCenters,
        ({u, w, z} : Finset V) ∈ G.edges := fun w hw ↦ by
      rcases mem_biUnion.mp hw with ⟨C, hC_star_mem, hw_filt⟩
      rcases mem_filter.mp hC_star_mem with ⟨hC_comp, hC_star⟩
      rcases mem_filter.mp hw_filt with ⟨hwS, hw_notCent⟩
      have hnot_cent_sub : ¬ IsCenter (G.restrict (S C)) ⟨w, hwS⟩ :=
        fun h ↦ hw_notCent ⟨hwS, h⟩
      obtain ⟨⟨k, hk2, hiso⟩, hno2⟩ :=
        star_component_two_le_k_and_no_two_inter hG hC_comp hC_star
      obtain ⟨_, _, c', hc'_spec, _⟩ := isStarSubgraph_unique_center hk2 hiso
      have hwc' : (⟨w, hwS⟩ : ↥(S C)) ≠ c' := fun h ↦ hnot_cent_sub (h ▸ hc'_spec.1)
      have hdeg1 : (G.restrict (S C)).degree ⟨w, hwS⟩ = 1 := (hc'_spec.2.2 ⟨w, hwS⟩ hwc').2
      have hdeg2 : 2 ≤ G.degree w := hG.two_le_degree w
      have hsub_deg : #((G.induce (S C)).edges.filter (w ∈ ·)) = 1 := by
        rw [← hdeg1, degree_def]
        refine card_bij (fun e _ ↦ e.subtype (· ∈ S C)) ?_ ?_ ?_
        · intro e he
          rcases mem_filter.mp he with ⟨he_ind, hwe⟩
          rcases mem_induce_edges_iff.mp he_ind with ⟨heG, heS⟩
          refine mem_incEdges_iff.mpr ⟨mem_edges_restrict_iff.mpr ?_, mem_subtype.mpr hwe⟩
          have hm : (e.subtype (· ∈ S C)).map (Function.Embedding.subtype _) = e := by
            ext q; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
            exact ⟨fun ⟨_, _, hq, rfl⟩ ↦ hq, fun hq ↦ ⟨q, heS hq, hq, rfl⟩⟩
          rwa [hm]
        · intro e₁ h₁ e₂ h₂ hEq
          have h1 := mem_induce_edges_iff.mp (mem_filter.mp h₁).1
          have h2 := mem_induce_edges_iff.mp (mem_filter.mp h₂).1
          have hm : ∀ e, e ⊆ S C →
              (e.subtype (· ∈ S C)).map (Function.Embedding.subtype _) = e := fun e heS ↦ by
            ext q; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
            exact ⟨fun ⟨_, _, hq, rfl⟩ ↦ hq, fun hq ↦ ⟨q, heS hq, hq, rfl⟩⟩
          rw [← hm e₁ h1.2, ← hm e₂ h2.2, hEq]
        · intro e' he'
          rcases mem_incEdges_iff.mp he' with ⟨he'R, hwe'⟩
          refine ⟨e'.map (Function.Embedding.subtype _), mem_filter.mpr ⟨mem_induce_edges_iff.mpr
            ⟨mem_edges_restrict_iff.mp he'R, fun q hq ↦ by
              rcases mem_map.mp hq with ⟨p, _, rfl⟩; exact p.2⟩,
            mem_map_of_mem _ hwe'⟩, ?_⟩
          ext q; simp
      have hsub_le : ((G.induce (S C)).edges.filter (w ∈ ·)) ⊆ G.incEdges w := fun e he ↦ by
        rcases mem_filter.mp he with ⟨he_ind, hwe⟩
        exact mem_incEdges_iff.mpr ⟨(mem_induce_edges_iff.mp he_ind).1, hwe⟩
      have hdiff_ne : (G.incEdges w \ (G.induce (S C)).edges.filter (w ∈ ·)).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hsub_le, hsub_deg, ← degree_def]
        omega
      obtain ⟨e_w, he_w_diff⟩ := hdiff_ne
      rcases mem_sdiff.mp he_w_diff with ⟨he_w_inc, he_w_not⟩
      rcases mem_incEdges_iff.mp he_w_inc with ⟨he_w_G, hwe_w⟩
      have he_w_not_ind : e_w ∉ (G.induce (S C)).edges :=
        fun h ↦ he_w_not (mem_filter.mpr ⟨h, hwe_w⟩)
      obtain ⟨_, _, hconnSC, hbdSC⟩ := restrict_component_isConnected hC_comp
      have hu_ew : u ∈ e_w := by
        obtain ⟨x, hx⟩ := hbdSC e_w (mem_incEdgesSet_iff.mpr ⟨he_w_G, ⟨w, mem_inter.mpr
          ⟨hwe_w, hwS⟩⟩⟩) he_w_not_ind
        have : x = u := by simpa using (mem_inter.mp hx).2
        exact this ▸ (mem_inter.mp hx).1
      have huS : u ∉ S C := fun hu ↦ mem_compl.mp (hS_sub_compl C hu) (mem_singleton_self u)
      have huw : u ≠ w := fun h ↦ huS (h ▸ hwS)
      obtain ⟨z, hzu, hzw, he_w_eq⟩ := exists_third_of_two_mem_edge he_w_G huw hu_ew hwe_w
      have hzS : z ∉ S C := fun hz ↦ by
        change ∀ e ∈ G.edges, u ∈ e → #(e ∩ S C) ≤ 1 at hno2
        have hle := hno2 e_w he_w_G hu_ew
        have h2 : ({w, z} : Finset V) ⊆ e_w ∩ S C := fun q hq ↦ by
          rcases mem_insert.mp hq with rfl | hqz
          · exact mem_inter.mpr ⟨hwe_w, hwS⟩
          · rw [mem_singleton.mp hqz]; exact mem_inter.mpr ⟨by rw [he_w_eq]; simp, hz⟩
        have hc2 := card_le_card h2
        rw [card_pair hzw.symm] at hc2
        omega
      have hz_compl : z ∈ ({u}ᶜ : Finset V) := mem_compl.mpr (mem_singleton.not.mpr hzu)
      let C' := Gu.componentOf ⟨z, hz_compl⟩
      have hC'_comp : C' ∈ Gu.components := Gu.componentOf_mem_components ⟨z, hz_compl⟩
      have hzSC' : z ∈ S C' := mem_map.mpr ⟨⟨z, hz_compl⟩, Gu.mem_componentOf_self _, rfl⟩
      have hCC' : C ≠ C' := fun h ↦ hzS (h ▸ hzSC')
      have hdisj_CC' : Disjoint (S C) (S C') := hS_disj hC_comp hC'_comp hCC'
      obtain ⟨_, _, hconnSC', _⟩ := restrict_component_isConnected hC'_comp
      have hew_inter1 : #(e_w ∩ S C) = 1 := by
        have : e_w ∩ S C = {w} := eq_singleton_iff_unique_mem.mpr
          ⟨mem_inter.mpr ⟨hwe_w, hwS⟩, fun q hq ↦ by
            have hqe := (mem_inter.mp hq).1; have hqS := (mem_inter.mp hq).2
            rw [he_w_eq] at hqe
            simp only [mem_insert, mem_singleton] at hqe
            rcases hqe with hqu | hqz | hqw
            · rw [hqu] at hqS; exact absurd hqS huS
            · rw [hqz] at hqS; exact absurd hqS hzS
            · exact hqw⟩
        rw [this, card_singleton]
      have hew_inter2 : #(e_w ∩ S C') = 1 := by
        have : e_w ∩ S C' = {z} := eq_singleton_iff_unique_mem.mpr
          ⟨mem_inter.mpr ⟨by rw [he_w_eq]; simp, hzSC'⟩, fun q hq ↦ by
            have hqe := (mem_inter.mp hq).1; have hqS := (mem_inter.mp hq).2
            rw [he_w_eq] at hqe
            simp only [mem_insert, mem_singleton] at hqe
            rcases hqe with hqu | hqz | hqw
            · rw [hqu] at hqS
              exact absurd hqS (fun hu' ↦ mem_compl.mp (hS_sub_compl C' hu') (mem_singleton_self u))
            · exact hqz
            · rw [hqw] at hqS; exact absurd hqS (disjoint_left.mp hdisj_CC' hwS)⟩
        rw [this, card_singleton]
      have hz_cent_ind : IsCenter (G.induce (S C')) z := by
        by_contra hnz
        have he_conn : EdgeConnectsSubsets G (S C) (S C') e_w :=
          (edgeConnectsSubsets_def G (S C) (S C') e_w).mpr
            ⟨hdisj_CC', he_w_G, ⟨w, mem_inter.mpr ⟨hwe_w, hwS⟩⟩,
              ⟨z, mem_inter.mpr ⟨by rw [he_w_eq]; simp, hzSC'⟩⟩⟩
        have hncU : ∀ x ∈ e_w ∩ S C, ¬ IsCenter (G.induce (S C)) x := fun x hx ↦ by
          have hxe : e_w ∩ S C = {w} := eq_singleton_iff_unique_mem.mpr
            ⟨mem_inter.mpr ⟨hwe_w, hwS⟩, fun q hq ↦ by
              have hqe := (mem_inter.mp hq).1; have hqS := (mem_inter.mp hq).2
              rw [he_w_eq] at hqe; simp only [mem_insert, mem_singleton] at hqe
              rcases hqe with hqu | hqz | hqw
              · rw [hqu] at hqS; exact absurd hqS huS
              · rw [hqz] at hqS; exact absurd hqS hzS
              · exact hqw⟩
          rw [hxe, mem_singleton] at hx
          subst hx
          rwa [← isCenter_restrict_iff_induce hwS]
        have hncV : ∀ y ∈ e_w ∩ S C', ¬ IsCenter (G.induce (S C')) y := fun y hy ↦ by
          have hye : e_w ∩ S C' = {z} := eq_singleton_iff_unique_mem.mpr
            ⟨mem_inter.mpr ⟨by rw [he_w_eq]; simp, hzSC'⟩, fun q hq ↦ by
              have hqe := (mem_inter.mp hq).1; have hqS := (mem_inter.mp hq).2
              rw [he_w_eq] at hqe; simp only [mem_insert, mem_singleton] at hqe
              rcases hqe with hqu | hqz | hqw
              · rw [hqu] at hqS
                exact absurd hqS
                  (fun hu' ↦ mem_compl.mp (hS_sub_compl C' hu') (mem_singleton_self u))
              · exact hqz
              · rw [hqw] at hqS; exact absurd hqS (disjoint_left.mp hdisj_CC' hwS)⟩
          rw [hye, mem_singleton] at hy
          rwa [hy]
        rcases edgeConnectsSubsets_of_not_isCenter hG.isLinear hG.not_embeds_p5
            hconnSC hconnSC' he_conn hncU hncV with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact absurd (h2.symm.trans hew_inter1) (by decide)
        · exact absurd (h2.symm.trans hew_inter2) (by decide)
      have hz_cent : IsCenter (G.restrict (S C')) ⟨z, hzSC'⟩ :=
        (isCenter_restrict_iff_induce hzSC').mpr hz_cent_ind
      have hC'_star : IsStarSubgraph (G.restrict (S C')) :=
        (isStarSubgraph_iff_exists_isCenter (hG.isLinear.restrict _) hconnSC').mpr
          ⟨⟨z, hzSC'⟩, hz_cent⟩
      refine ⟨z, mem_biUnion.mpr ⟨C', mem_filter.mpr ⟨hC'_comp, hC'_star⟩,
        mem_filter.mpr ⟨hzSC', hzSC', hz_cent⟩⟩, ?_⟩
      simpa [triple_perm_021] using he_w_eq ▸ he_w_G
    choose zf hzf_cent hzf_edge using fun w (hw : w ∈ allLeaves) ↦ hleaf_to_center w hw
    have hdisj_all : Disjoint allLeaves allCenters := disjoint_left.mpr fun x hL hC ↦ by
      rcases mem_biUnion.mp hL with ⟨C₁, hC₁, hxL⟩
      rcases mem_biUnion.mp hC with ⟨C₂, hC₂, hxC⟩
      have hx₁ := (mem_filter.mp hxL).1
      have hx₂ := (mem_filter.mp hxC).1
      by_cases hCeq : C₁ = C₂
      · subst hCeq
        exact (mem_filter.mp hxL).2 (mem_filter.mp hxC).2
      · exact disjoint_left.mp (hS_disj (mem_filter.mp hC₁).1 (mem_filter.mp hC₂).1 hCeq) hx₁ hx₂
    have hinj_zf : ∀ w₁, ∀ hw₁ : w₁ ∈ allLeaves, ∀ w₂, ∀ hw₂ : w₂ ∈ allLeaves,
        zf w₁ hw₁ = zf w₂ hw₂ → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hz_eq : zf w₁ hw₁ = zf w₂ hw₂ := hEq
      set z := zf w₁ hw₁
      have hzC : z ∈ allCenters := hzf_cent w₁ hw₁
      have hzu : u ≠ z := by
        rcases mem_biUnion.mp hzC with ⟨C', _, hz'⟩
        exact fun h ↦ mem_compl.mp (hS_sub_compl C' (mem_filter.mp hz').1)
          (h ▸ mem_singleton_self u)
      have he₁ : ({u, w₁, z} : Finset V) ∈ G.edges := hzf_edge w₁ hw₁
      have he₂ : ({u, w₂, z} : Finset V) ∈ G.edges := hz_eq ▸ hzf_edge w₂ hw₂
      have he_eq : ({u, w₁, z} : Finset V) = {u, w₂, z} :=
        hG.isLinear.eq_of_pair_subset he₁ he₂ hzu (by simp) (by simp) (by simp) (by simp)
      have hw₂_in : w₂ ∈ ({u, w₁, z} : Finset V) := he_eq ▸ by simp
      simp only [mem_insert, mem_singleton] at hw₂_in
      rcases hw₂_in with h | rfl | h
      · exfalso
        rcases mem_biUnion.mp hw₂ with ⟨C₂, _, hw₂'⟩
        exact mem_compl.mp (hS_sub_compl C₂ (mem_filter.mp hw₂').1) (h ▸ mem_singleton_self u)
      · rfl
      · exact absurd (h ▸ hzC) (disjoint_left.mp hdisj_all hw₂)
    have hcard_le : #allLeaves ≤ #allCenters := by
      refine card_le_card_of_injOn (fun w ↦ if hw : w ∈ allLeaves then zf w hw else w)
        (fun w hw ↦ by
          have hwm : w ∈ allLeaves := hw
          simp only [hwm, ↓reduceDIte]
          exact hzf_cent w hwm)
        (fun w₁ hw₁ w₂ hw₂ hEq ↦ by
          have h₁ : w₁ ∈ allLeaves := hw₁
          have h₂ : w₂ ∈ allLeaves := hw₂
          simp only [h₁, h₂, ↓reduceDIte] at hEq
          exact hinj_zf w₁ h₁ w₂ h₂ hEq)
    omega
  have hnot_star : ∀ C ∈ Gu.components, ¬ IsStarSubgraph (G.restrict (S C)) := fun C hC hs ↦
    notMem_empty C (hno_stars ▸ mem_filter.mpr ⟨hC, hs⟩)
  obtain ⟨C₁, hC₁, C₂, hC₂, hC₁₂⟩ := one_lt_card.mp (by omega : 1 < #Gu.components)
  let D₁ := S C₁
  let D₂ := S C₂
  obtain ⟨hD₁_ne, hD₁_sub, hconnD₁, hbdD₁⟩ := restrict_component_isConnected hC₁
  obtain ⟨hD₂_ne, hD₂_sub, hconnD₂, hbdD₂⟩ := restrict_component_isConnected hC₂
  have hnsD₁ : ¬ IsStarSubgraph (G.restrict D₁) := hnot_star C₁ hC₁
  have hnsD₂ : ¬ IsStarSubgraph (G.restrict D₂) := hnot_star C₂ hC₂
  have huD₁ : u ∉ D₁ := fun hu ↦ mem_compl.mp (hD₁_sub hu) (mem_singleton_self u)
  have huD₂ : u ∉ D₂ := fun hu ↦ mem_compl.mp (hD₂_sub hu) (mem_singleton_self u)
  have hbd_comp : ∀ C ∈ Gu.components, ∀ e ∈ incEdgesSet G (S C),
      e ∉ (G.induce (S C)).edges → u ∈ e ∧ e ⊆ insert u (S C) ∧ #(e ∩ S C) = 2 := by
    intro C hC e he he_not
    obtain ⟨_, hSsub, hconnSC, hbdSC⟩ := restrict_component_isConnected hC
    have hu_in : u ∈ e := by
      obtain ⟨x, hx⟩ := hbdSC e he he_not
      have : x = u := by simpa using (mem_inter.mp hx).2
      exact this ▸ (mem_inter.mp hx).1
    have hsub_ins : e ⊆ insert u (S C) := fun y hy ↦ by
      by_contra hy_not
      simp only [mem_insert, not_or] at hy_not
      rcases hy_not with ⟨hyu, hySC⟩
      have hy_compl : y ∈ ({u}ᶜ : Finset V) := mem_compl.mpr (mem_singleton.not.mpr hyu)
      let C' := Gu.componentOf ⟨y, hy_compl⟩
      have hC'_comp : C' ∈ Gu.components := Gu.componentOf_mem_components _
      have hySC' : y ∈ S C' := mem_map.mpr ⟨⟨y, hy_compl⟩, Gu.mem_componentOf_self _, rfl⟩
      have hCC' : C ≠ C' := fun h ↦ hySC (h ▸ hySC')
      have hdisj : Disjoint (S C) (S C') := hS_disj hC hC'_comp hCC'
      obtain ⟨_, _, hconnSC', _⟩ := restrict_component_isConnected hC'_comp
      have heG := (mem_incEdgesSet_iff.mp he).1
      have he_conn : EdgeConnectsSubsets G (S C) (S C') e :=
        (edgeConnectsSubsets_def G (S C) (S C') e).mpr
          ⟨hdisj, heG, (mem_incEdgesSet_iff.mp he).2, ⟨y, mem_inter.mpr ⟨hy, hySC'⟩⟩⟩
      have huSC : u ∉ S C := fun hu ↦ mem_compl.mp (hSsub hu) (mem_singleton_self u)
      have huSC' : u ∉ S C' :=
        fun hu ↦ mem_compl.mp (hS_sub_compl C' hu) (mem_singleton_self u)
      have hsum : #(e ∩ S C) + #(e ∩ S C') + 1 ≤ 3 := by
        have hdisj_u1 : Disjoint (e ∩ S C) {u} :=
          disjoint_singleton_right.mpr (fun hu ↦ huSC (mem_inter.mp hu).2)
        have hdisj_u2 : Disjoint (e ∩ S C') {u} :=
          disjoint_singleton_right.mpr (fun hu ↦ huSC' (mem_inter.mp hu).2)
        have hdisj_12 : Disjoint (e ∩ S C) (e ∩ S C') :=
          hdisj.mono inter_subset_right inter_subset_right
        have hsub : (e ∩ S C) ∪ (e ∩ S C') ∪ {u} ⊆ e :=
          union_subset (union_subset inter_subset_left inter_subset_left)
            (singleton_subset_iff.mpr hu_in)
        have hc := card_le_card hsub
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_u1, hdisj_u2⟩),
          card_union_of_disjoint hdisj_12, card_singleton, G.edge_card e heG] at hc
        exact hc
      have hpos1 : 1 ≤ #(e ∩ S C) := card_pos.mpr (mem_incEdgesSet_iff.mp he).2
      have hpos2 : 1 ≤ #(e ∩ S C') := card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, hySC'⟩⟩
      rcases edgeConnectsSubsets_centers hG.isLinear hG.not_embeds_p5
          hconnSC hconnSC' he_conn with h | h | ⟨h2, _⟩ | ⟨h2, _⟩
      · exact hnot_star C hC h
      · exact hnot_star C' hC'_comp h
      · have h2' : #(e ∩ S C) = 2 := h2; omega
      · have h2' : #(e ∩ S C') = 2 := h2; omega
    have hinter2 : #(e ∩ S C) = 2 := by
      have heG := (mem_incEdgesSet_iff.mp he).1
      have huSC : u ∉ S C := fun hu ↦ mem_compl.mp (hSsub hu) (mem_singleton_self u)
      have hsub : e ∩ S C = e.erase u := by
        ext z; simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨hze, hzS⟩ ↦ ⟨fun h ↦ huSC (h ▸ hzS), hze⟩, fun ⟨hzu, hze⟩ ↦
          ⟨hze, (mem_insert.mp (hsub_ins hze)).resolve_left hzu⟩⟩
      rw [hsub, card_erase_of_mem hu_in, G.edge_card e heG]
    exact ⟨hu_in, hsub_ins, hinter2⟩
  let D₂u := insert u D₂
  have hconnD₂u : (G.restrict D₂u).toHypergraph.IsConnected := by
    rcases hD₂_ne with ⟨d₂, hd₂⟩
    obtain ⟨e₂, he₂G, he₂_inter, he₂_not⟩ :=
      exists_edge_crossing_of_isConnected hG.isConnected hd₂ huD₂
    have he₂_inc : e₂ ∈ incEdgesSet G D₂ := mem_incEdgesSet_iff.mpr ⟨he₂G, he₂_inter⟩
    have he₂_not_ind : e₂ ∉ (G.induce D₂).edges :=
      fun h ↦ he₂_not (mem_induce_edges_iff.mp h).2
    obtain ⟨hu_e₂, he₂_sub, _⟩ := hbd_comp C₂ hC₂ e₂ he₂_inc he₂_not_ind
    obtain ⟨w₂, hw₂⟩ := he₂_inter
    have hw₂e₂ := (mem_inter.mp hw₂).1; have hw₂D₂ := (mem_inter.mp hw₂).2
    have he₂R : e₂.subtype (· ∈ D₂u) ∈ (G.restrict D₂u).edges := by
      rw [mem_edges_restrict_iff]
      have hm : (e₂.subtype (· ∈ D₂u)).map (Function.Embedding.subtype _) = e₂ := by
        ext q; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hq, rfl⟩ ↦ hq, fun hq ↦ ⟨q, he₂_sub hq, hq, rfl⟩⟩
      rwa [hm]
    have hadj_u_w₂ : (G.restrict D₂u).toHypergraph.Adj ⟨u, mem_insert_self u D₂⟩
        ⟨w₂, mem_insert_of_mem hw₂D₂⟩ :=
      ⟨_, coe_mem_toHypergraph_edgeSet.mpr he₂R, mem_coe.mpr (mem_subtype.mpr hu_e₂),
        mem_coe.mpr (mem_subtype.mpr hw₂e₂)⟩
    have hrel_lift : ∀ a b : ↥D₂,
        Relation.ReflTransGen (G.restrict D₂).toHypergraph.Adj a b →
        Relation.ReflTransGen (G.restrict D₂u).toHypergraph.Adj
          ⟨a.1, mem_insert_of_mem a.2⟩ ⟨b.1, mem_insert_of_mem b.2⟩ := fun a b hrel ↦ by
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hadj ih =>
        rcases hadj with ⟨s, hs, hc, hd⟩
        rw [toHypergraph_edgeSet] at hs
        rcases hs with ⟨e, heR, rfl⟩
        have heG : e.map (Function.Embedding.subtype _) ∈ G.edges := mem_edges_restrict_iff.mp heR
        have heD₂u : (e.map (Function.Embedding.subtype _)).subtype (· ∈ D₂u) ∈
            (G.restrict D₂u).edges := by
          rw [mem_edges_restrict_iff]
          have hm : ((e.map (Function.Embedding.subtype _)).subtype (· ∈ D₂u)).map
              (Function.Embedding.subtype _) = e.map (Function.Embedding.subtype _) := by
            ext q
            refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
            · rcases mem_map.mp hq with ⟨r, hr, rfl⟩
              exact mem_subtype.mp hr
            · rcases mem_map.mp hq with ⟨p, _, rfl⟩
              exact mem_map.mpr ⟨⟨p.1, mem_insert_of_mem p.2⟩, mem_subtype.mpr hq, rfl⟩
          rwa [hm]
        exact Relation.ReflTransGen.tail ih
          ⟨_, coe_mem_toHypergraph_edgeSet.mpr heD₂u,
            mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem _ hc)),
            mem_coe.mpr (mem_subtype.mpr (mem_map_of_mem _ hd))⟩
    have hreach_D₂ : ∀ x ∈ D₂, ∀ y ∈ D₂, ∀ hx : x ∈ D₂u, ∀ hy : y ∈ D₂u,
        (G.restrict D₂u).toHypergraph.VertReachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x hx y hy hx' hy'
      rcases hconnD₂.2 (by simp : (⟨x, hx⟩ : ↥D₂) ∈ _) (by simp : (⟨y, hy⟩ : ↥D₂) ∈ _) with
        ⟨-, -, hrel⟩
      exact ⟨by simp, by simp, hrel_lift ⟨x, hx⟩ ⟨y, hy⟩ hrel⟩
    refine ⟨⟨⟨u, mem_insert_self u D₂⟩, by simp⟩, fun a _ b _ ↦ ?_⟩
    have hto_w₂ : ∀ q : ↥D₂u,
        (G.restrict D₂u).toHypergraph.VertReachable ⟨w₂, mem_insert_of_mem hw₂D₂⟩ q := by
      intro q
      rcases mem_insert.mp q.2 with hqu | hqD₂
      · have hq_eq : q = ⟨u, mem_insert_self u D₂⟩ := Subtype.ext hqu
        exact hq_eq ▸ (Hypergraph.VertReachable.of_adj hadj_u_w₂).symm
      · exact hreach_D₂ w₂ hw₂D₂ q.1 hqD₂ _ q.2
    exact (hto_w₂ a).symm.trans (hto_w₂ b)
  have hnsD₂u : ¬ IsStarSubgraph (G.restrict D₂u) := by
    rw [isStarSubgraph_iff_not_embeds_p3_c3 (hG.isLinear.restrict _) hconnD₂u, not_and_or,
      not_not, not_not]
    rw [isStarSubgraph_iff_not_embeds_p3_c3 (hG.isLinear.restrict _) hconnD₂, not_and_or,
      not_not, not_not] at hnsD₂
    rcases hnsD₂ with hp3 | hc3
    · exact Or.inl (embeds_restrict_mono (subset_insert u D₂) hp3)
    · exact Or.inr (embeds_restrict_mono (subset_insert u D₂) hc3)
  let Eu := incEdgesSet G D₁ \ (G.induce D₁).edges
  have hEu_pos : 1 ≤ #Eu := by
    rcases hD₁_ne with ⟨d₁, hd₁⟩
    obtain ⟨e₁, he₁G, he₁_inter, he₁_not⟩ :=
      exists_edge_crossing_of_isConnected hG.isConnected hd₁ huD₁
    exact card_pos.mpr ⟨e₁, mem_sdiff.mpr ⟨mem_incEdgesSet_iff.mpr ⟨he₁G, he₁_inter⟩,
      fun h ↦ he₁_not (mem_induce_edges_iff.mp h).2⟩⟩
  have hEu_spec : ∀ e ∈ Eu, u ∈ e ∧ #(e ∩ D₁) = 2 ∧
      IsCenterPair (G.restrict D₁) ((e ∩ D₁).subtype (· ∈ D₁)) := by
    intro e heEu
    rcases mem_sdiff.mp heEu with ⟨he_inc, he_not⟩
    obtain ⟨hu_e, he_sub, he_inter2⟩ := hbd_comp C₁ hC₁ e he_inc he_not
    refine ⟨hu_e, he_inter2, ?_⟩
    have hdisj_D₁_D₂u : Disjoint D₁ D₂u :=
      disjoint_insert_right.mpr ⟨huD₁, hS_disj hC₁ hC₂ hC₁₂⟩
    have he_conn : EdgeConnectsSubsets G D₁ D₂u e :=
      (edgeConnectsSubsets_def G D₁ D₂u e).mpr
        ⟨hdisj_D₁_D₂u, (mem_incEdgesSet_iff.mp he_inc).1,
          (mem_incEdgesSet_iff.mp he_inc).2, ⟨u, mem_inter.mpr ⟨hu_e, mem_insert_self u D₂⟩⟩⟩
    have he_inter_D₂u : #(e ∩ D₂u) = 1 := by
      have : e ∩ D₂u = {u} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_inter.mpr ⟨hu_e, mem_insert_self u D₂⟩, fun z hz ↦ by
          rcases mem_inter.mp hz with ⟨hze, hzD⟩
          rcases mem_insert.mp hzD with rfl | hzD₂
          · rfl
          · exact absurd ((mem_insert.mp (he_sub hze)).elim (fun h ↦ h)
              (fun h ↦ False.elim (disjoint_left.mp (hS_disj hC₁ hC₂ hC₁₂) h hzD₂)))
              (fun h ↦ huD₂ (h ▸ hzD₂))⟩
      rw [this, card_singleton]
    rcases edgeConnectsSubsets_centers hG.isLinear hG.not_embeds_p5
        hconnD₁ hconnD₂u he_conn with h | h | ⟨_, _, hcp, _⟩ | ⟨h2, _⟩
    · exact absurd h hnsD₁
    · exact absurd h hnsD₂u
    · exact hcp
    · omega
  let cpMap : Finset V → Finset ↥D₁ := fun e ↦ (e ∩ D₁).subtype (· ∈ D₁)
  have hcp_disj : (↑Eu : Set (Finset V)).PairwiseDisjoint cpMap := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (cpMap e₁) (cpMap e₂)
    rw [disjoint_left]
    intro x hx₁ hx₂
    have hu₁ := (hEu_spec e₁ he₁).1
    have hu₂ := (hEu_spec e₂ he₂).1
    have he₁G := (mem_incEdgesSet_iff.mp (mem_sdiff.mp he₁).1).1
    have he₂G := (mem_incEdgesSet_iff.mp (mem_sdiff.mp he₂).1).1
    have hxD₁ : x.1 ∈ D₁ := x.2
    have hux : u ≠ x.1 := fun h ↦ huD₁ (h ▸ hxD₁)
    exact hne (hG.isLinear.eq_of_pair_subset he₁G he₂G hux hu₁
      (mem_inter.mp (mem_subtype.mp hx₁)).1 hu₂ (mem_inter.mp (mem_subtype.mp hx₂)).1)
  have hcp_inj : Set.InjOn cpMap ↑Eu := by
    intro e₁ he₁ e₂ he₂ hEq
    by_contra hne
    have hd := hcp_disj he₁ he₂ hne
    have hcard : #(cpMap e₁) = 2 := by
      have hm : (cpMap e₁).map (Function.Embedding.subtype _) = e₁ ∩ D₁ := by
        ext z
        simp only [cpMap, mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hz, rfl⟩ ↦ hz, fun hz ↦ ⟨z, (mem_inter.mp hz).2, hz, rfl⟩⟩
      rw [← card_map (Function.Embedding.subtype _), hm, (hEu_spec e₁ he₁).2.1]
    obtain ⟨q, hq⟩ := card_pos.mp (by rw [hcard]; decide : 0 < #(cpMap e₁))
    exact disjoint_left.mp hd hq (hEq ▸ hq)
  have hEu_le_gamma : #Eu ≤ maxDisjointCenterPairs (G.restrict D₁) := by
    rw [← card_image_of_injOn hcp_inj]
    refine le_maxDisjointCenterPairs_of_pairwiseDisjoint
      (fun p hp ↦ by
        rcases mem_image.mp hp with ⟨e, he, rfl⟩
        exact (hEu_spec e he).2.2)
      (fun p₁ hp₁ p₂ hp₂ hne ↦ by
        rcases mem_image.mp hp₁ with ⟨e₁, he₁, rfl⟩
        rcases mem_image.mp hp₂ with ⟨e₂, he₂, rfl⟩
        exact hcp_disj he₁ he₂ fun h ↦ hne (congrArg cpMap h))
  have hgamma_le3 : maxDisjointCenterPairs (G.restrict D₁) ≤ 3 :=
    maxDisjointCenterPairs_le_three hconnD₁
  have hinc_part : #(incEdgesSet G D₁) = #(G.restrict D₁).edges + #Eu := by
    rw [card_edges_restrict]
    have hsub_ind : (G.induce D₁).edges ⊆ incEdgesSet G D₁ := fun e he ↦ by
      rcases mem_induce_edges_iff.mp he with ⟨heG, heD₁⟩
      obtain ⟨z, hz⟩ := card_pos.mp (by rw [G.edge_card e heG]; decide)
      exact mem_incEdgesSet_iff.mpr ⟨heG, ⟨z, mem_inter.mpr ⟨hz, heD₁ hz⟩⟩⟩
    rw [← card_sdiff_add_card_eq_card hsub_ind, add_comm]
  have hnot_two_le_Eu : ¬ (2 ≤ #Eu) := fun h2 ↦ by
    have h2g : 2 ≤ maxDisjointCenterPairs (G.restrict D₁) := h2.trans hEu_le_gamma
    have hdense := hG.mul_card_le_incEdgesSet D₁
    rcases two_le_maxDisjointCenterPairs_classify (hG.isLinear.restrict _) hconnD₁ h2g with
      hiso | hiso | hiso | hiso | hiso | hiso
    all_goals rcases isIso_iff.mp hiso with ⟨φ⟩
    · have hV : #D₁ = 6 := by rw [← Fintype.card_coe]; exact Fintype.card_congr φ.toEquiv
      have hE : #(G.restrict D₁).edges = 3 := by
        rw [φ.card_edges_eq, card_edges_looseCycle (by decide) (by decide)]
      omega
    · have hV : #D₁ = 6 := by rw [← Fintype.card_coe]; exact Fintype.card_congr φ.toEquiv
      have hE : #(G.restrict D₁).edges = 4 := by rw [φ.card_edges_eq, card_edges_graphL16]
      omega
    · have hV : #D₁ = 5 := by rw [← Fintype.card_coe]; exact Fintype.card_congr φ.toEquiv
      have hE : #(G.restrict D₁).edges = 2 := by
        rw [φ.card_edges_eq, card_edges_loosePath (by decide) 2]
      omega
    · have hV : #D₁ = 7 := by rw [← Fintype.card_coe]; exact Fintype.card_congr φ.toEquiv
      have hE : #(G.restrict D₁).edges = 3 := by
        rw [φ.card_edges_eq, card_edges_loosePath (by decide) 3]
      omega
    · have hV : #D₁ = 7 := by rw [← Fintype.card_coe]; exact Fintype.card_congr φ.toEquiv
      have hE : #(G.restrict D₁).edges = 4 := by rw [φ.card_edges_eq, card_edges_graphL14]
      omega
    · have hV : #D₁ = 8 := by rw [← Fintype.card_coe]; exact Fintype.card_congr φ.toEquiv
      have hE : #(G.restrict D₁).edges = 4 := by
        rw [φ.card_edges_eq, card_edges_looseCycle (by decide) (by decide)]
      omega
  have hEu1 : #Eu = 1 := by omega
  obtain ⟨e₀, he₀_eq⟩ := card_eq_one.mp hEu1
  have he₀_mem : e₀ ∈ Eu := he₀_eq ▸ mem_singleton_self e₀
  obtain ⟨_, he₀_card2, hcp₀⟩ := hEu_spec e₀ he₀_mem
  obtain ⟨v₁, v₂, hv₁₂, hv_eq⟩ := card_eq_two.mp he₀_card2
  have hv₁D₁ : v₁ ∈ D₁ := (mem_inter.mp (hv_eq ▸ mem_insert_self v₁ {v₂})).2
  have hv₂D₁ : v₂ ∈ D₁ := (mem_inter.mp (hv_eq ▸ mem_insert_of_mem (mem_singleton_self v₂))).2
  have hcp₀_ind : IsCenterPair (G.induce D₁) {v₁, v₂} := by
    rwa [← isCenterPair_subtype_restrict_iff_induce (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption), ← hv_eq]
  let S' := D₁ \ {v₁, v₂}
  have h6 : 6 ≤ #D₁ := by
    rw [← Fintype.card_coe]
    exact six_le_card_of_not_isStarSubgraph (hG.isLinear.restrict _) hconnD₁ hnsD₁
  have hS'_card4 : 4 ≤ #S' := by
    have hsub : {v₁, v₂} ⊆ D₁ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, card_pair hv₁₂]; omega
  have hS'_inc_sub : incEdgesSet G S' ⊆ (G.induce D₁).edges := fun e he ↦ by
    rcases mem_incEdgesSet_iff.mp he with ⟨heG, x, hx⟩
    rcases mem_inter.mp hx with ⟨hxe, hxS'⟩
    have hxD₁ : x ∈ D₁ := (mem_sdiff.mp hxS').1
    by_contra he_not_ind
    have he_Eu : e ∈ Eu := mem_sdiff.mpr ⟨mem_incEdgesSet_iff.mpr ⟨heG, ⟨x, mem_inter.mpr
      ⟨hxe, hxD₁⟩⟩⟩, he_not_ind⟩
    rw [he₀_eq, mem_singleton] at he_Eu
    have hx_inter : x ∈ e₀ ∩ D₁ := he_Eu ▸ mem_inter.mpr ⟨hxe, hxD₁⟩
    rw [hv_eq] at hx_inter
    exact (mem_sdiff.mp hxS').2 hx_inter
  let A₁ := (incEdgesSet G S').filter (v₁ ∈ ·)
  let A₂ := (incEdgesSet G S').filter (v₂ ∈ ·)
  have hcov_A : incEdgesSet G S' ⊆ A₁ ∪ A₂ := fun e he ↦ by
    rcases (isCenterPair_def _ _).mp hcp₀_ind with ⟨_, _, hcov⟩
    obtain ⟨z, hz⟩ := hcov e (hS'_inc_sub he)
    rcases mem_inter.mp hz with ⟨hze, hzp⟩
    rcases mem_insert.mp hzp with rfl | hz2
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hze⟩)
    · rw [mem_singleton.mp hz2] at hze
      exact mem_union_right _ (mem_filter.mpr ⟨he, hze⟩)
  have hbound_A : ∀ {v : V}, v ∈ ({v₁, v₂} : Finset V) →
      2 * #((incEdgesSet G S').filter (v ∈ ·)) ≤ #S' := fun {v} hv ↦ by
    let Av := (incEdgesSet G S').filter (v ∈ ·)
    have hdisj_Av : (↑Av : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.erase v) := by
      intro e₁ h₁ e₂ h₂ hne
      change Disjoint (e₁.erase v) (e₂.erase v)
      rw [disjoint_left]
      intro q hq₁ hq₂
      have he₁ := (mem_incEdgesSet_iff.mp (mem_filter.mp h₁).1).1
      have he₂ := (mem_incEdgesSet_iff.mp (mem_filter.mp h₂).1).1
      have hv₁_e := (mem_filter.mp h₁).2
      have hv₂_e := (mem_filter.mp h₂).2
      exact hne (hG.isLinear.eq_of_pair_subset he₁ he₂ (ne_of_mem_erase hq₁).symm
        hv₁_e (mem_of_mem_erase hq₁) hv₂_e (mem_of_mem_erase hq₂))
    have hsub_Av : Av.biUnion (fun e ↦ e.erase v) ⊆ S' := by
      intro q hq
      rcases mem_biUnion.mp hq with ⟨e, he, hqe⟩
      have he_ind := hS'_inc_sub (mem_filter.mp he).1
      have heD₁ := (mem_induce_edges_iff.mp he_ind).2
      have hcard1 := card_inter_eq_one_of_isCenterPair hcp₀_ind he_ind
      have hqv : q ≠ v := ne_of_mem_erase hqe
      have hq_not_pair : q ∉ ({v₁, v₂} : Finset V) := fun hqp ↦ by
        have h2 : ({v, q} : Finset V) ⊆ e ∩ {v₁, v₂} := fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hzq
          · exact mem_inter.mpr ⟨(mem_filter.mp he).2, hv⟩
          · rw [mem_singleton.mp hzq]; exact mem_inter.mpr ⟨mem_of_mem_erase hqe, hqp⟩
        have hc := card_le_card h2
        rw [card_pair hqv.symm, hcard1] at hc
        omega
      exact mem_sdiff.mpr ⟨heD₁ (mem_of_mem_erase hqe), hq_not_pair⟩
    have hcard_er : ∀ e ∈ Av, #(e.erase v) = 2 := fun e he ↦ by
      have heG := (mem_incEdgesSet_iff.mp (mem_filter.mp he).1).1
      rw [card_erase_of_mem (mem_filter.mp he).2, G.edge_card e heG]
    calc 2 * #Av = ∑ _e ∈ Av, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ e ∈ Av, #(e.erase v) := sum_congr rfl fun e he ↦ (hcard_er e he).symm
      _ = #(Av.biUnion fun e ↦ e.erase v) := (card_biUnion hdisj_Av).symm
      _ ≤ #S' := card_le_card hsub_Av
  have h1 : 2 * #A₁ ≤ #S' := hbound_A (by simp)
  have h2 : 2 * #A₂ ≤ #S' := hbound_A (by simp)
  have hinc_le : #(incEdgesSet G S') ≤ #S' := by
    have := (card_le_card hcov_A).trans (card_union_le A₁ A₂)
    omega
  have hdense := hG.mul_card_le_incEdgesSet S'
  omega

end Lemma37

end Papers.arxiv_2601_19068
