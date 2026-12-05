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

public import Papers.arxiv_2601_19068.ExtremalGraph

/-!
# Connected-Component Partition Identities and Minimal Counterexample Reduction

This module establishes the finite connected-component partition identities for `3`-uniform
hypergraphs, extracts a minimal strict-density `IsExtremalCandidate` subhypergraph from any
`P_5`-free linear `3`-graph exceeding `(15 / 11) * |V|`, extracts an `IsExtremalCandidate`
component in the equality regime, and assembles an isomorphism onto `disjointCopies k F` when
every component is isomorphic to `F`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.card_sum_components`, `card_edges_sum_components`,
  `isConnected_restrict_of_mem_components`: vertex and edge sums over `H.components` and
  connectedness of each restricted component `H.restrict C`.
- `Papers.arxiv_2601_19068.exists_minimal_strict_dense_isExtremalCandidate`: minimal
  strict-density `IsExtremalCandidate` extraction when `15 * |V| < 11 * |E(H)|`.
- `Papers.arxiv_2601_19068.isExtremalCandidate_restrict_component_of_eq`: candidate
  extraction for any component achieving `15 * #C ≤ 11 * #(H.restrict C).edges` when all subsets
  satisfy `11 * #(H.induce S).edges ≤ 15 * #S`.
- `Papers.arxiv_2601_19068.isIso_disjointCopies_of_forall_component_isIso`: isomorphism
  `H.IsIso (disjointCopies (#H.components) F)` when every component `H.restrict C` is isomorphic
  to `F`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 229–231: `isIso_disjointCopies_of_forall_component_isIso` and
    component-reduction framework for Theorem 1.2.
  - Line 435: `exists_minimal_strict_dense_isExtremalCandidate`,
    `isExtremalCandidate_restrict_component_of_eq` (reduction to connected minimal counterexample /
    equality component).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Connected-Component Partition Identities -/

section ComponentPartition

private lemma edge_nonempty {V : Type*} {H : UniformHypergraph 3 V} {e : Finset V}
    (he : e ∈ H.edges) : e.Nonempty :=
  card_pos.mp (by rw [H.edge_card e he]; decide)

private lemma subset_componentOf_of_mem_edge {V : Type*} [Fintype V]
    {H : UniformHypergraph 3 V} {e : Finset V} (he : e ∈ H.edges) {u : V} (hu : u ∈ e) :
    e ⊆ H.componentOf u := fun _ hv ↦
  mem_componentOf_iff.mpr
    (Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr he) hu hv)

private lemma exists_component_superset_of_mem_edges {V : Type*} [Fintype V]
    {H : UniformHypergraph 3 V} {e : Finset V} (he : e ∈ H.edges) :
    ∃ C ∈ H.components, e ⊆ C := by
  obtain ⟨u, hu⟩ := edge_nonempty he
  exact ⟨H.componentOf u, H.componentOf_mem_components u, subset_componentOf_of_mem_edge he hu⟩

private lemma pairwiseDisjoint_induce_edges_components {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    (H.components : Set (Finset V)).PairwiseDisjoint fun C ↦ (H.induce C).edges := by
  intro C₁ hC₁ C₂ hC₂ hne
  refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  rw [mem_induce_edges_iff] at he₁ he₂
  obtain ⟨u, hu⟩ := edge_nonempty he₁.1
  exact disjoint_left.mp (H.components_pairwiseDisjoint hC₁ hC₂ hne) (he₁.2 hu) (he₂.2 hu)

private lemma biUnion_induce_edges_components {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    H.components.biUnion (fun C ↦ (H.induce C).edges) = H.edges := by
  ext e
  simp only [mem_biUnion, mem_induce_edges_iff]
  constructor
  · rintro ⟨_, _, he, _⟩; exact he
  · intro he
    obtain ⟨C, hC, heC⟩ := exists_component_superset_of_mem_edges he
    exact ⟨C, hC, he, heC⟩

private lemma subtype_map_eq_self {V : Type*} [DecidableEq V] {S e : Finset V} (heS : e ⊆ S) :
    (e.subtype (· ∈ S)).map (Function.Embedding.subtype _) = e := by
  ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨heS hx, hx⟩⟩

/-- The vertex cardinalities of the connected components of `H` sum to `Fintype.card V`. -/
theorem card_sum_components {V : Type*} [Fintype V] (H : UniformHypergraph 3 V) :
    ∑ C ∈ H.components, #C = Fintype.card V := by
  classical
  have h := Finset.card_biUnion (s := H.components) (t := id) H.components_pairwiseDisjoint
  rw [H.biUnion_components_eq_univ, Finset.card_univ] at h
  exact h.symm

/-- The hyperedge counts of the component restrictions `H.restrict C` sum to `#H.edges`. -/
theorem card_edges_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    ∑ C ∈ H.components, #(H.restrict C).edges = #H.edges := by
  rw [sum_congr rfl fun C _ ↦ H.card_edges_restrict C,
    ← card_biUnion (pairwiseDisjoint_induce_edges_components H),
    biUnion_induce_edges_components]

private lemma reflTransGen_restrict_of_mem_components {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {C : Finset V} (hC : C ∈ H.components) {x : V} (hx : x ∈ C)
    {y : V} (hrel : Relation.ReflTransGen H.toHypergraph.Adj x y) :
    ∀ hy : y ∈ C, Relation.ReflTransGen (H.restrict C).toHypergraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hrel with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @tail u v hxu huv ih =>
    intro hvC
    have huC : u ∈ C := by
      rw [← componentOf_eq_of_mem_components hC hx, mem_componentOf_iff]
      exact ⟨by simp, by simp, hxu⟩
    rcases huv with ⟨s, hs, hus, hvs⟩
    rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, heH, rfl⟩
    have heC : e ⊆ C := by
      rw [← componentOf_eq_of_mem_components hC huC]
      exact subset_componentOf_of_mem_edge heH hus
    have heR : e.subtype (· ∈ C) ∈ (H.restrict C).edges := by
      rw [mem_edges_restrict_iff, subtype_map_eq_self heC]
      exact heH
    refine Relation.ReflTransGen.tail (ih huC) ⟨_, coe_mem_toHypergraph_edgeSet.mpr heR, ?_, ?_⟩
    · exact mem_coe.mpr (mem_subtype.mpr hus)
    · exact mem_coe.mpr (mem_subtype.mpr hvs)

/-- Every connected component restriction `H.restrict C` for `C ∈ H.components` is connected. -/
theorem isConnected_restrict_of_mem_components {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {C : Finset V} (hC : C ∈ H.components) :
    (H.restrict C).toHypergraph.IsConnected := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_components hC
  refine ⟨⟨⟨x₀, hx₀⟩, by simp⟩, fun ⟨x, hx⟩ _ ⟨y, hy⟩ _ ↦ ?_⟩
  have hrx : (H.restrict C).toHypergraph.VertReachable ⟨x₀, hx₀⟩ ⟨x, hx⟩ := by
    have hx_comp : x ∈ H.componentOf x₀ := by rwa [componentOf_eq_of_mem_components hC hx₀]
    exact ⟨by simp, by simp,
      reflTransGen_restrict_of_mem_components hC hx₀ (mem_componentOf_iff.mp hx_comp).2.2 hx⟩
  have hry : (H.restrict C).toHypergraph.VertReachable ⟨x₀, hx₀⟩ ⟨y, hy⟩ := by
    have hy_comp : y ∈ H.componentOf x₀ := by rwa [componentOf_eq_of_mem_components hC hx₀]
    exact ⟨by simp, by simp,
      reflTransGen_restrict_of_mem_components hC hx₀ (mem_componentOf_iff.mp hy_comp).2.2 hy⟩
  exact hrx.symm.trans hry

end ComponentPartition

/-! ### 2. Minimal Counterexample and Equality-Component Candidate Extraction -/

section CandidateExtraction

private lemma not_embeds_restrict {V U : Type*} [DecidableEq V] {F : UniformHypergraph 3 U}
    {H : UniformHypergraph 3 V} (hfree : ¬ F.Embeds H) (S : Finset V) :
    ¬ F.Embeds (H.restrict S) := by
  intro hF
  rcases embeds_iff.mp hF with ⟨_, hf⟩
  rcases embeds_iff.mp (H.restrict_embeds S) with ⟨_, hg⟩
  exact hfree (hg.comp hf).embeds

private lemma card_edges_induce_restrict {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (T : Finset V) (S : Finset ↥T) :
    #((H.restrict T).induce S).edges =
      #(H.induce (S.map (Function.Embedding.subtype _))).edges := by
  have heq : ((H.restrict T).induce S).edges.map
      (Finset.mapEmbedding (Function.Embedding.subtype _)).toEmbedding =
      (H.induce (S.map (Function.Embedding.subtype _))).edges := by
    ext e
    simp only [mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      mem_induce_edges_iff, mem_edges_restrict_iff]
    constructor
    · rintro ⟨f, ⟨hfH, hfS⟩, rfl⟩
      exact ⟨hfH, Finset.map_subset_map.mpr hfS⟩
    · rintro ⟨heH, heS⟩
      have heT : e ⊆ T := fun x hx ↦ by
        rcases mem_map.mp (heS hx) with ⟨y, _, rfl⟩
        exact y.2
      refine ⟨e.subtype (· ∈ T), ⟨?_, ?_⟩, subtype_map_eq_self heT⟩
      · rwa [subtype_map_eq_self heT]
      · intro y hy
        have hyS : y.1 ∈ S.map (Function.Embedding.subtype _) := heS (mem_subtype.mp hy)
        rcases mem_map.mp hyS with ⟨z, hzS, hzy⟩
        exact Subtype.ext hzy ▸ hzS
  rw [← heq, card_map]

private lemma isConnected_of_strict_dense_of_proper_induce_le {U : Type*} [Fintype U]
    [DecidableEq U] (G : UniformHypergraph 3 U) (hne : Nonempty U)
    (hlt : 15 * Fintype.card U < 11 * #G.edges)
    (hprop : ∀ ⦃S : Finset U⦄, #S < Fintype.card U → 11 * #(G.induce S).edges ≤ 15 * #S) :
    G.toHypergraph.IsConnected := by
  have hge1 : 1 ≤ #G.components := by
    obtain ⟨u₀⟩ := hne
    exact card_pos.mpr ⟨G.componentOf u₀, G.componentOf_mem_components u₀⟩
  have hle1 : #G.components ≤ 1 := by
    by_contra hgt
    have hcomp_le : ∀ C ∈ G.components, 11 * #(G.restrict C).edges ≤ 15 * #C := fun C hC ↦ by
      have hlt_card : #C < Fintype.card U := by
        obtain ⟨D, hD⟩ : (G.components.erase C).Nonempty :=
          card_pos.mp (by rw [card_erase_of_mem hC]; omega)
        rw [mem_erase] at hD
        have hDpos : 1 ≤ #D := card_pos.mpr (nonempty_of_mem_components hD.2)
        have hsum_eq := add_sum_erase G.components Finset.card hC
        have hDle : #D ≤ ∑ E ∈ G.components.erase C, #E :=
          single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr hD)
        have htot := card_sum_components G
        omega
      rw [G.card_edges_restrict C]
      exact hprop hlt_card
    have hcontra : 11 * #G.edges ≤ 15 * Fintype.card U := by
      calc 11 * #G.edges
          = 11 * ∑ C ∈ G.components, #(G.restrict C).edges := by
            rw [card_edges_sum_components]
        _ = ∑ C ∈ G.components, 11 * #(G.restrict C).edges := by rw [mul_sum]
        _ ≤ ∑ C ∈ G.components, 15 * #C := sum_le_sum hcomp_le
        _ = 15 * ∑ C ∈ G.components, #C := by rw [← mul_sum]
        _ = 15 * Fintype.card U := by rw [card_sum_components]
    omega
  rw [Hypergraph.isConnected_iff_componentCount_eq_one, ← card_components_eq_componentCount]
  omega

/-- Minimal strict-density counterexample extraction: any `P_5`-free linear `3`-uniform hypergraph
`H` with `15 * |V| < 11 * |E(H)|` contains a vertex subset `T` whose restriction `H.restrict T`
satisfies `IsExtremalCandidate (H.restrict T)` and `15 * #T < 11 * #(H.restrict T).edges`. -/
theorem exists_minimal_strict_dense_isExtremalCandidate {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H)
    (hlt : 15 * Fintype.card V < 11 * #H.edges) :
    ∃ T : Finset V, IsExtremalCandidate (H.restrict T) ∧ 15 * #T < 11 * #(H.restrict T).edges := by
  let badSets : Finset (Finset V) :=
    univ.filter fun S : Finset V ↦ 15 * #S < 11 * #(H.induce S).edges
  have huniv_ind : (H.induce (univ : Finset V)).edges = H.edges := by
    ext e
    simp
  have huniv_mem : (univ : Finset V) ∈ badSets := by
    simp only [badSets, mem_filter, mem_univ, true_and, card_univ, huniv_ind]
    exact hlt
  obtain ⟨T, hTmem, hTmin⟩ := exists_min_image badSets Finset.card ⟨univ, huniv_mem⟩
  have hTstrict : 15 * #T < 11 * #(H.induce T).edges := (mem_filter.mp hTmem).2
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have hind0 : (H.induce (∅ : Finset V)).edges = ∅ := by
      ext e
      simp only [mem_induce_edges_iff, subset_empty, notMem_empty, iff_false]
      rintro ⟨he, rfl⟩
      have hcard := H.edge_card ∅ he
      simp at hcard
    rw [card_empty, hind0, card_empty] at hTstrict
    omega
  have hTnonempty : Nonempty ↥T := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
  have hproper : ∀ ⦃S : Finset ↥T⦄, #S < Fintype.card ↥T →
      11 * #((H.restrict T).induce S).edges ≤ 15 * #S := by
    intro S hS
    let S' : Finset V := S.map (Function.Embedding.subtype _)
    have hS'lt : #S' < #T := by
      rw [Fintype.card_coe] at hS
      simpa [S', card_map] using hS
    have hnot_mem : S' ∉ badSets := fun hmem ↦ by
      have hle := hTmin S' hmem
      omega
    have hle' : 11 * #(H.induce S').edges ≤ 15 * #S' := by
      simp only [badSets, mem_filter, mem_univ, true_and, not_lt] at hnot_mem
      exact hnot_mem
    rwa [← card_edges_induce_restrict H T S, card_map] at hle'
  have hstrictR : 15 * #T < 11 * #(H.restrict T).edges := by
    rwa [card_edges_restrict]
  refine ⟨T, ?_, hstrictR⟩
  refine
    { isLinear := hlin.restrict T
      isConnected := isConnected_of_strict_dense_of_proper_induce_le (H.restrict T) hTnonempty
        (by rw [Fintype.card_coe]; exact hstrictR) hproper
      not_embeds_p5 := not_embeds_restrict hnp5 T
      dense := by rw [Fintype.card_coe]; omega
      proper_induce_le := hproper }

/-- Equality-component candidate extraction: if a `P_5`-free linear `3`-uniform hypergraph `H`
satisfies `11 * #(H.induce S).edges ≤ 15 * #S` on every subset `S`, then any connected component
`C ∈ H.components` with `15 * #C ≤ 11 * #(H.restrict C).edges` satisfies
`IsExtremalCandidate (H.restrict C)`. -/
theorem isExtremalCandidate_restrict_component_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds H)
    (hall : ∀ S : Finset V, 11 * #(H.induce S).edges ≤ 15 * #S)
    {C : Finset V} (hC : C ∈ H.components) (hCle : 15 * #C ≤ 11 * #(H.restrict C).edges) :
    IsExtremalCandidate (H.restrict C) where
  isLinear := hlin.restrict C
  isConnected := isConnected_restrict_of_mem_components H hC
  not_embeds_p5 := not_embeds_restrict hnp5 C
  dense := by rw [Fintype.card_coe]; exact hCle
  proper_induce_le S _ := by
    rw [card_edges_induce_restrict]
    simpa [card_map] using hall (S.map (Function.Embedding.subtype _))

end CandidateExtraction

/-! ### 3. Disjoint-Copies Isomorphism Assembly -/

section DisjointCopiesAssembly

/-- If every connected component `H.restrict C` of `H` is isomorphic to `F`, then `H` is
isomorphic to `disjointCopies (#H.components) F`. -/
theorem isIso_disjointCopies_of_forall_component_isIso {V : Type*} [Fintype V] [DecidableEq V]
    {W : Type*} {H : UniformHypergraph 3 V} {F : UniformHypergraph 3 W}
    (hiso : ∀ C ∈ H.components, (H.restrict C).IsIso F) :
    H.IsIso (disjointCopies (#H.components) F) := by
  let k := #H.components
  let cEquiv : ↥H.components ≃ Fin k :=
    (Fintype.equivFin ↥H.components).trans (finCongr (Fintype.card_coe H.components))
  let φ : ∀ C : ↥H.components, (H.restrict C.1).Iso F :=
    fun C ↦ Classical.choice (isIso_iff.mp (hiso C.1 C.2))
  let compOf : V → ↥H.components :=
    fun v ↦ ⟨H.componentOf v, H.componentOf_mem_components v⟩
  let toFun : V → Fin k × W :=
    fun v ↦ (cEquiv (compOf v), φ (compOf v) ⟨v, H.mem_componentOf_self v⟩)
  let invFun : Fin k × W → V :=
    fun p ↦ ((φ (cEquiv.symm p.1)).symm p.2).1
  have hleft : Function.LeftInverse invFun toFun := fun v ↦ by
    have hC : cEquiv.symm (cEquiv (compOf v)) = compOf v := cEquiv.symm_apply_apply (compOf v)
    have hsubst : ∀ C' : ↥H.components, C' = compOf v →
        ((φ C').symm (φ (compOf v) ⟨v, H.mem_componentOf_self v⟩)).1 = v := by
      intro C' hC'
      subst hC'
      rw [← Iso.coe_toEquiv, ← Iso.coe_toEquiv, Iso.symm_toEquiv]
      exact congrArg Subtype.val
        ((φ (compOf v)).toEquiv.symm_apply_apply ⟨v, H.mem_componentOf_self v⟩)
    exact hsubst (cEquiv.symm (cEquiv (compOf v))) hC
  have hright : Function.RightInverse invFun toFun := fun p ↦ by
    let C : ↥H.components := cEquiv.symm p.1
    let x : ↥C.1 := (φ C).symm p.2
    have hvC : x.1 ∈ C.1 := x.2
    have hcomp : compOf x.1 = C := Subtype.ext (componentOf_eq_of_mem_components C.2 hvC)
    have hsubst : ∀ (D : ↥H.components) (hxD : x.1 ∈ D.1), D = C →
        φ D ⟨x.1, hxD⟩ = p.2 := by
      intro D hxD hD
      subst hD
      have hx_eq : (⟨x.1, hxD⟩ : ↥C.1) = (φ C).symm p.2 := Subtype.ext rfl
      rw [hx_eq, ← Iso.coe_toEquiv, ← Iso.coe_toEquiv, Iso.symm_toEquiv]
      exact (φ C).toEquiv.apply_symm_apply p.2
    dsimp only [toFun, invFun]
    exact Prod.ext
      (by change cEquiv (compOf x.1) = p.1; rw [hcomp]; exact cEquiv.apply_symm_apply p.1)
      (hsubst (compOf x.1) (H.mem_componentOf_self x.1) hcomp)
  let ψ : V ≃ Fin k × W := ⟨toFun, invFun, hleft, hright⟩
  refine isIso_iff.mpr ⟨⟨ψ, fun e _ ↦ ?_⟩⟩
  have hψ_on : ∀ (C : ↥H.components) {v : V} (hv : v ∈ C.1),
      ψ v = (cEquiv C, φ C ⟨v, hv⟩) := fun C {v} hv ↦ by
    have hcomp : compOf v = C := Subtype.ext (componentOf_eq_of_mem_components C.2 hv)
    have hsubst : ∀ (D : ↥H.components) (hvD : v ∈ D.1), D = C →
        φ D ⟨v, hvD⟩ = φ C ⟨v, hv⟩ := by
      intro D hvD hD
      subst hD
      rfl
    dsimp only [ψ, toFun]
    exact Prod.ext (by change cEquiv (compOf v) = cEquiv C; rw [hcomp])
      (hsubst (compOf v) (H.mem_componentOf_self v) hcomp)
  constructor
  · intro heH
    obtain ⟨u, hu⟩ := edge_nonempty heH
    let Cu : ↥H.components := compOf u
    have heCu : e ⊆ Cu.1 := subset_componentOf_of_mem_edge heH hu
    let eCu : Finset ↥Cu.1 := e.subtype (· ∈ Cu.1)
    have heCu_mem : eCu ∈ (H.restrict Cu.1).edges := by
      rw [mem_edges_restrict_iff, subtype_map_eq_self heCu]
      exact heH
    let e₀ : Finset W := eCu.map (φ Cu).toEquiv.toEmbedding
    have he₀_mem : e₀ ∈ F.edges := (φ Cu).map_mem_edges_iff.mpr heCu_mem
    refine mem_edges_disjointCopies_iff.mpr ⟨cEquiv Cu, e₀, he₀_mem, ?_⟩
    ext p
    simp only [mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases mem_map.mp hw with ⟨⟨v, hvCu⟩, hv, rfl⟩
      have hve : v ∈ e := mem_subtype.mp hv
      exact ⟨v, hve, hψ_on Cu hvCu⟩
    · rintro ⟨v, hve, rfl⟩
      refine ⟨(φ Cu) ⟨v, heCu hve⟩, mem_map.mpr ⟨⟨v, heCu hve⟩, mem_subtype.mpr hve, rfl⟩, ?_⟩
      exact (hψ_on Cu (heCu hve)).symm
  · intro hmap
    obtain ⟨i, e₀, he₀, heq⟩ := mem_edges_disjointCopies_iff.mp hmap
    let C : ↥H.components := cEquiv.symm i
    have heC : e ⊆ C.1 := fun v hve ↦ by
      have hv_mem : ψ v ∈ e.map ψ.toEmbedding :=
        mem_map.mpr ⟨v, hve, rfl⟩
      rw [← heq, mem_map] at hv_mem
      rcases hv_mem with ⟨w, _, hpw⟩
      have hfst : cEquiv (compOf v) = i := congrArg Prod.fst hpw.symm
      have hcomp : compOf v = C := cEquiv.injective (hfst.trans (cEquiv.apply_symm_apply i).symm)
      have hv_self := H.mem_componentOf_self v
      change v ∈ (compOf v).1 at hv_self
      rwa [hcomp] at hv_self
    let eC : Finset ↥C.1 := e.subtype (· ∈ C.1)
    have heC_map : eC.map (φ C).toEquiv.toEmbedding = e₀ := by
      ext w
      simp only [eC, mem_map, Equiv.coe_toEmbedding, mem_subtype, Subtype.exists]
      constructor
      · rintro ⟨v, hvC, hve, rfl⟩
        have hmem : ψ v ∈ e.map ψ.toEmbedding := mem_map.mpr ⟨v, hve, rfl⟩
        rw [← heq, mem_map] at hmem
        rcases hmem with ⟨w', hw', hpw⟩
        have hψv := hψ_on C hvC
        have hsnd : w' = (φ C) ⟨v, hvC⟩ := congrArg Prod.snd (hpw.trans hψv)
        rw [Iso.coe_toEquiv, ← hsnd]
        exact hw'
      · intro hw
        have hmem : (i, w) ∈ e.map ψ.toEmbedding := by
          rw [← heq, mem_map]
          exact ⟨w, hw, rfl⟩
        rcases mem_map.mp hmem with ⟨v, hve, hψv⟩
        have hψC := hψ_on C (heC hve)
        rw [Iso.coe_toEquiv]
        exact ⟨v, heC hve, hve, congrArg Prod.snd (hψC.symm.trans hψv)⟩
    have heC_edges : eC ∈ (H.restrict C.1).edges := by
      rw [← (φ C).map_mem_edges_iff, heC_map]
      exact he₀
    rw [mem_edges_restrict_iff, subtype_map_eq_self heC] at heC_edges
    exact heC_edges

end DisjointCopiesAssembly

end Papers.arxiv_2601_19068
