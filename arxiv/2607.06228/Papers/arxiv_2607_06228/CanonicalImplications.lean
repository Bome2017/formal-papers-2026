module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2607_06228.CanonicalSubsets
public import Papers.arxiv_2607_06228.IncidenceAndBicircular

/-!
# Canonical-Subset Implications and the Bicircular Example

This module formalizes the Section 5.1 bicircular canonical-subset and lex-minimum star examples
together with Sections 5.4 and 5.5 of Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of
Matroids* (`arXiv:2607.06228`), establishing the property implications governed by canonical
subsets and construction trees:

1. **Bicircular canonical subsets and lex-minimum star** (Section 5.1): every canonical subset of
   $\mathrm{Sym}_2(X)$ with respect to `unifOn Set.univ 1` forms a subgraph on `X` whose connected
   components are trees with one additional loop edge and is a base of the restricted bicircular
   matroid (`bicircularMatroid_wcbp`), while under any `{v₀}`-first total order on `V` the star
   plus center loop `{v₀} ⋅ symOn Set.univ 1` is the lex-minimum canonical subset and a base
   of `bicircularMatroid V` (`bicircularMatroid_lexMin_star`).
2. **Properties implied by `WCBP` and `CBP`** (Section 5.4): `StrongRRP.coningP` (`lem:coning`),
   `IsCyclic.exists_canonicalSubset_not_mem` (`lem:canonical_avoiding`), `WCBP.strongRRP`,
   `WCBP.rrp`, `WCBP.coningP`, `WCBP.cycP` (`lem:weakCBP`), and `CBP.zeroExtP` (`lem:strongCBP`).
3. **Further relations between properties** (Section 5.5): `isBase_of_isSpanning_of_rrp_zeroExtP`
   (`claim:R_CBP1`), `StrongRRP.of_rrp_zeroExtP_coningP` (`claim:R_CBP2`),
   `CBP.of_rrp_zeroExtP_coningP` (`lem:R_CBP`), and `ExtP.dualMultilinearity_of_rrp`
   (`lem:ext_star`).

## Main declarations

- Section 5.1 bicircular example: `bicircularMatroid_canonicalSubset_unicyclic`,
  `bicircularMatroid_canonicalSubset_isBase`, `bicircularMatroid_wcbp`,
  `bicircularMatroid_cbp`, `bicircularStarLoop`,
  `bicircularStarLoop_eq_symMul`, `bicircularMatroid_lexMin_star`.
- Section 5.4 canonical-base implications: `StrongRRP.coningP`,
  `IsCyclic.exists_canonicalSubset_not_mem`, `WCBP.strongRRP`,
  `WCBP.rrp`, `WCBP.coningP`, `WCBP.cycP`, `CBP.zeroExtP`.
- Section 5.5 converse and extension implications:
  `isBase_of_isSpanning_of_rrp_zeroExtP`,
  `StrongRRP.of_rrp_zeroExtP_coningP`,
  `CBP.of_rrp_zeroExtP_coningP`,
  `ExtP.dualMultilinearity_of_rrp`.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`,
Sections 5.1, 5.4, and 5.5):

- Section 5.1 (`Example`, lines 1941–1992): `bicircularMatroid_canonicalSubset_unicyclic`,
  `bicircularMatroid_wcbp`, `bicircularMatroid_lexMin_star`.
- `\label{lem:coning}`: `StrongRRP.coningP`.
- `\label{lem:canonical_avoiding}`: `IsCyclic.exists_canonicalSubset_not_mem`.
- `\label{lem:weakCBP}`: `WCBP.strongRRP`, `WCBP.rrp`, `WCBP.coningP`,
  `WCBP.cycP`.
- `\label{lem:strongCBP}`: `CBP.zeroExtP`.
- `\label{claim:R_CBP1}`: `isBase_of_isSpanning_of_rrp_zeroExtP`.
- `\label{claim:R_CBP2}`: `StrongRRP.of_rrp_zeroExtP_coningP`.
- `\label{lem:R_CBP}`: `CBP.of_rrp_zeroExtP_coningP`.
- `\label{lem:ext_star}`: `ExtP.dualMultilinearity_of_rrp`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid
open scoped Graph

namespace Papers.arxiv_2607_06228

section BicircularExamples

variable {V : Type*}

private lemma bicircularMatroid_isBase_restrict_symOn [Finite V] {X : Set V} {S : Set (Sym V 2)}
    (hSX : S ⊆ symOn X 2) (hSind : (bicircularMatroid V).Indep S)
    (hScard : S.ncard = X.ncard) :
    ((bicircularMatroid V) ↾ symOn X 2).IsBase S := by
  refine isBase_iff_maximal_indep.mpr ⟨restrict_indep_iff.mpr ⟨hSind, hSX⟩, ?_⟩
  intro J hJr hSJ
  obtain ⟨hJind, hJX⟩ := restrict_indep_iff.mp hJr
  have hJle : J.ncard ≤ X.ncard := by
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · simp
    · have hsp := ((bicircularMatroid_indep_iff V).mp hJind).self_ncard_add_le hJne
      have hspan : (loopedCompleteGraph V).edgeVertexSpan J ⊆ X := by
        rw [loopedCompleteGraph_edgeVertexSpan]
        rintro x ⟨e, heJ, hxe⟩
        exact hJX heJ x hxe
      have hle := Set.ncard_le_ncard hspan (Set.toFinite X)
      omega
  exact (Set.eq_of_subset_of_ncard_le hSJ (hScard ▸ hJle) (Set.toFinite J)).symm.subset

private lemma unifOn_univ_one_rk_eq_of_nonempty [Finite V] {X : Set V} (hne : X.Nonempty) :
    (unifOn (Set.univ : Set V) 1).rk X = 1 := by
  obtain ⟨v, hv⟩ := hne
  have hpos : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr ⟨v, hv⟩
  rw [rk_def, unifOn_eRk_eq, inter_univ, ← (Set.toFinite X).cast_ncard_eq,
    min_eq_right (Nat.cast_le.mpr hpos)]
  rfl

private lemma binomDiff_two_one (m : ℕ) (hm : 1 ≤ m) :
    binomDiff m 2 1 = m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [binomDiff_def, Nat.succ_eq_add_one]
  have hch : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [show n + 1 + 2 - 1 = n + 2 by omega, show n + 1 - 1 + 2 - 1 = n + 1 by omega, hch]
  omega

/-- The bicircular matroid on `Sym V 2` satisfies the Weak Canonical Base Property (`WCBP`) with
respect to `unifOn Set.univ 1` (Section 5.1, `Example`). -/
theorem bicircularMatroid_wcbp (V : Type*) [Finite V] :
    WCBP (bicircularMatroid V) (unifOn Set.univ 1) := by
  have hExt : ExtP (bicircularMatroid V) (unifOn Set.univ 1) (by omega) :=
    ((bicircularMatroid_dualMultilinearity V).coCP (bicircularMatroid_ground V)).extP
      (unifOn_ground _ _) (bicircularMatroid_ground V)
  have hZero : ZeroExtP (bicircularMatroid V) (unifOn Set.univ 1) (by omega) :=
    hExt.zeroExtP (unifOn_ground _ _) (bicircularMatroid_ground V)
  intro X S hS
  have hSind : (bicircularMatroid V).Indep S :=
    (hS.zeroExtReachable (by omega) (Set.toFinite X)).indep hZero (bicircularMatroid V).empty_indep
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · have hS0 : S = ∅ := Subset.antisymm (hS.subset_symOn.trans (by rw [symOn_empty (by omega)]))
      (empty_subset _)
    subst hS0
    exact bicircularMatroid_isBase_restrict_symOn (empty_subset _)
      (bicircularMatroid V).empty_indep (by simp)
  · have hpos : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr hXne
    have hScard : S.ncard = X.ncard := by
      rw [hS.ncard_eq (Set.toFinite X), unifOn_univ_one_rk_eq_of_nonempty hXne,
        binomDiff_two_one X.ncard hpos]
    exact bicircularMatroid_isBase_restrict_symOn hS.subset_symOn hSind hScard

/-- The bicircular matroid on `Sym V 2` satisfies the Strong Canonical Base Property (`CBP`) with
respect to `unifOn Set.univ 1`. -/
theorem bicircularMatroid_cbp (V : Type*) [Finite V] :
    CBP (bicircularMatroid V) (unifOn Set.univ 1) :=
  (bicircularMatroid_wcbp V).cbp_two

/-- Every canonical subset `S` of `Sym_2(X)` with respect to `unifOn Set.univ 1` is a base of
`(bicircularMatroid V) ↾ symOn X 2` (Section 5.1, `Example`). -/
theorem bicircularMatroid_canonicalSubset_isBase [Finite V] {X : Set V} {S : Set (Sym V 2)}
    (hS : IsCanonicalSubset (unifOn Set.univ 1) 2 X S) :
    ((bicircularMatroid V) ↾ symOn X 2).IsBase S :=
  bicircularMatroid_wcbp V X S hS

private lemma isCanonicalSubset_one_iff_isBase {M : Matroid V} {X : Set V} {S : Set (Sym V 1)} :
    IsCanonicalSubset M 1 X S ↔
      (∃ B : Set V, (M ↾ X).IsBase B ∧ S = symOne B) ∨ (M.Indep X ∧ S = symOn X 1) := by
  constructor
  · intro h
    cases h with
    | base_one hB => exact Or.inl ⟨_, hB, rfl⟩
    | indep _ hX => exact Or.inr ⟨hX, rfl⟩
    | step hk _ _ _ _ _ _ _ => omega
  · rintro (⟨B, hB, rfl⟩ | ⟨hX, rfl⟩)
    · exact IsCanonicalSubset.base_one hB
    · exact IsCanonicalSubset.indep le_rfl hX

private lemma ncard_connectedComponent_vertex_and_edge [Finite V] {X : Set V}
    {S : Set (Sym V 2)} (hSX : S ⊆ symOn X 2) :
    let H := ((loopedCompleteGraph V).restrict S).induce X
    ∀ [Fintype H.ConnectedComponent],
      V(H) = X ∧ E(H) = S ∧
      V(H).ncard = (∑ D : H.ConnectedComponent, V(D.1).ncard) ∧
      E(H).ncard = (∑ D : H.ConnectedComponent, E(D.1).ncard) := by
  classical
  dsimp only
  let G := loopedCompleteGraph V
  let H := (G.restrict S).induce X
  intro _
  have hVH : V(H) = X := Graph.vertexSet_induce _ _
  have hEH : E(H) = S := by
    ext e
    simp only [H, G, Graph.edgeSet_induce, Graph.restrict_isLink, loopedCompleteGraph_isLink,
      mem_ofPred_eq]
    refine ⟨fun ⟨_, _, ⟨heS, _⟩, _, _⟩ ↦ heS, fun heS ↦ ?_⟩
    obtain ⟨x, r, rfl⟩ := Sym.exists_eq_cons_of_succ e
    obtain ⟨y, z, rfl⟩ := Sym.exists_eq_cons_of_succ r
    have hz : z = Sym.nil := Sym.eq_nil_of_card_zero z
    subst hz
    exact ⟨x, y, ⟨heS, rfl⟩, hSX heS x (by simp), hSX heS y (by simp)⟩
  refine ⟨hVH, hEH, ?_, ?_⟩
  · have hunion : V(H) = ⋃ D : H.ConnectedComponent, V(D.1) := by
      ext z; simp only [mem_iUnion]
      exact ⟨fun hz ↦ ⟨H.connectedComponentOf z hz,
        Graph.mem_vertexSet_connectedComponentOf_self hz⟩,
        fun ⟨D, hzD⟩ ↦ D.property.le.vertexSet_mono hzD⟩
    let fv : H.ConnectedComponent → Finset V := fun D ↦ (Set.toFinite V(D.1)).toFinset
    have htoFin : (⋃ D : H.ConnectedComponent, V(D.1)) =
        ((Finset.univ.biUnion fv : Finset V) : Set V) := by ext z; simp [fv]
    rw [hunion, htoFin, Set.ncard_coe_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [← Set.ncard_coe_finset, (Set.toFinite V(D.1)).coe_toFinset]
    · intro D₁ _ D₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      exact fun _ hz₁ hz₂ ↦ hne (Graph.ConnectedComponent.eq_of_mem_of_mem
        ((Set.toFinite V(D₁.1)).mem_toFinset.mp hz₁)
        ((Set.toFinite V(D₂.1)).mem_toFinset.mp hz₂))
  · have hunion : E(H) = ⋃ D : H.ConnectedComponent, E(D.1) := by
      ext f; simp only [mem_iUnion]
      refine ⟨fun hf ↦ ?_, fun ⟨D, hfD⟩ ↦ D.property.le.edgeSet_mono hfD⟩
      obtain ⟨u, w, huw⟩ := H.exists_isLink_of_mem_edgeSet hf
      let D := H.connectedComponentOf u huw.left_mem
      exact ⟨D, (D.property.isInducedSubgraph.isLink_of_mem_mem huw
        (Graph.mem_vertexSet_connectedComponentOf_self huw.left_mem)
        ((Graph.mem_vertexSet_connectedComponentOf_iff huw.left_mem).mpr huw.reachable)).edge_mem⟩
    let fe : H.ConnectedComponent → Finset (Sym V 2) := fun D ↦ (Set.toFinite E(D.1)).toFinset
    have htoFin : (⋃ D : H.ConnectedComponent, E(D.1)) =
        ((Finset.univ.biUnion fe : Finset (Sym V 2)) : Set (Sym V 2)) := by ext f; simp [fe]
    rw [hunion, htoFin, Set.ncard_coe_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [← Set.ncard_coe_finset, (Set.toFinite E(D.1)).coe_toFinset]
    · intro D₁ _ D₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf₁ hf₂
      obtain ⟨u₁, _, h₁⟩ := D₁.1.exists_isLink_of_mem_edgeSet
        ((Set.toFinite E(D₁.1)).mem_toFinset.mp hf₁)
      obtain ⟨u₂, w₂, h₂⟩ := D₂.1.exists_isLink_of_mem_edgeSet
        ((Set.toFinite E(D₂.1)).mem_toFinset.mp hf₂)
      have huD₂ : u₁ ∈ V(D₂.1) := ((h₁.mono D₁.property.le).left_eq_or_eq
        (h₂.mono D₂.property.le)).elim (· ▸ h₂.left_mem) (· ▸ h₂.right_mem)
      exact hne (Graph.ConnectedComponent.eq_of_mem_of_mem h₁.left_mem huD₂)

private lemma canonicalSubset_has_loop_in_component [Finite V] {k' : ℕ} {Y : Set V}
    {S' : Set (Sym V k')} (hcan : IsCanonicalSubset (unifOn Set.univ 1) k' Y S') (hk' : k' = 2)
    (D : ((((loopedCompleteGraph V).restrict (hk' ▸ S')).induce Y).ConnectedComponent)) :
    ∃ e ∈ E(D.1), ∃ x ∈ V(D.1), D.1.IsLoopAt e x := by
  let G := loopedCompleteGraph V
  have hlift_loop : ∀ {Y₀ : Set V} {S₀ : Set (Sym V 2)} {v : V}
      (D₀ : ((G.restrict S₀).induce Y₀).ConnectedComponent) {z₀ : V}
      (hz₀D : z₀ ∈ V(D₀.1)) (hz₀_ne : z₀ ≠ v)
      (hex : ∀ D' : ((G.restrict (S₀ ∩ symOn (Y₀ \ {v}) 2)).induce
          (Y₀ \ {v})).ConnectedComponent,
        ∃ e ∈ E(D'.1), ∃ x ∈ V(D'.1), D'.1.IsLoopAt e x),
      ∃ e ∈ E(D₀.1), ∃ x ∈ V(D₀.1), D₀.1.IsLoopAt e x := by
    intro Y₀ S₀ v D₀ z₀ hz₀D hz₀_ne hex
    let H' := (G.restrict (S₀ ∩ symOn (Y₀ \ {v}) 2)).induce (Y₀ \ {v})
    have hz₀Y : z₀ ∈ Y₀ := by
      have h := D₀.property.le.vertexSet_mono hz₀D
      rwa [Graph.vertexSet_induce] at h
    have hz₀H' : z₀ ∈ V(H') := by rw [Graph.vertexSet_induce]; exact ⟨hz₀Y, hz₀_ne⟩
    obtain ⟨e₀, _, x₀, hx₀D', hloop'⟩ := hex (H'.connectedComponentOf z₀ hz₀H')
    have hH'_le : H' ≤ (G.restrict S₀).induce Y₀ := by
      refine ⟨fun u hu ↦ ?_, fun f a b hf ↦ ?_⟩
      · rw [Graph.vertexSet_induce] at hu ⊢; exact hu.1
      · simp only [H', G, Graph.induce_isLink, Graph.restrict_isLink,
          loopedCompleteGraph_isLink] at hf ⊢
        exact ⟨⟨hf.1.1.1, hf.1.2⟩, hf.2.1.1, hf.2.2.1⟩
    have hx₀D : x₀ ∈ V(D₀.1) := by
      have hreach' := (Graph.mem_vertexSet_connectedComponentOf_iff hz₀H').mp hx₀D'
      rw [D₀.eq_connectedComponentOf hz₀D]
      exact (Graph.mem_vertexSet_connectedComponentOf_iff
        (D₀.property.le.vertexSet_mono hz₀D)).mpr (hreach'.mono hH'_le)
    have hloop_D : D₀.1.IsLoopAt e₀ x₀ :=
      D₀.property.isInducedSubgraph.isLink_of_mem_mem
        ((hloop'.mono (H'.connectedComponentOf z₀ hz₀H').property.le).mono hH'_le) hx₀D hx₀D
    exact ⟨e₀, hloop_D.edge_mem, x₀, hx₀D, hloop_D⟩
  induction hcan with
  | base_one _ => omega
  | @indep k' _ Y hYind =>
    subst hk'
    obtain ⟨x, hxD⟩ := D.property.nonempty
    have hxY : x ∈ Y := by
      have h := D.property.le.vertexSet_mono hxD
      rwa [Graph.vertexSet_induce] at h
    have he_mem : symPair x x ∈ symOn Y 2 := fun w hw ↦ by
      rcases mem_symPair.mp hw with rfl | rfl <;> exact hxY
    have hlink_H : ((G.restrict (symOn Y 2)).induce Y).IsLink (symPair x x) x x := by
      rw [Graph.induce_isLink, Graph.restrict_isLink, loopedCompleteGraph_isLink]
      exact ⟨⟨he_mem, rfl⟩, hxY, hxY⟩
    have hlink_D := D.property.isInducedSubgraph.isLink_of_mem_mem hlink_H hxD hxD
    exact ⟨symPair x x, hlink_D.edge_mem, x, hxD, hlink_D⟩
  | @step k' _ Y hYdep v hv _ S' _ _ hright ih_left _ =>
    subst hk'
    have hright_one : ∃ w ∈ Y,
        symLink (by omega : 1 ≤ 2) (symSingleton v) S' = {symSingleton w} := by
      rcases isCanonicalSubset_one_iff_isBase.mp hright with ⟨B, hB_one, hlink_B⟩ | ⟨hYind, _⟩
      · have hBcard : B.ncard = 1 := by
          rw [hB_one.ncard_eq_rank, ← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl,
            unifOn_univ_one_rk_eq_of_nonempty ⟨v, hv⟩]
        obtain ⟨w, rfl⟩ := Set.ncard_eq_one.mp hBcard
        exact ⟨w, hB_one.subset_ground (mem_singleton w), by rw [hlink_B]; ext s; simp [eq_comm]⟩
      · exact (hYdep.not_indep hYind).elim
    obtain ⟨w, hwY, hlink_eq⟩ := hright_one
    have hvw_S' : symPair v w ∈ S' := by
      have hmem :
          symSingleton w ∈ symLink (by omega : 1 ≤ 2) (symSingleton v) S' := by
        rw [hlink_eq]; exact mem_singleton _
      rw [mem_symLink] at hmem
      have heq : symConcat (Nat.add_sub_of_le (by omega : 1 ≤ 2))
          (symSingleton v) (symSingleton w) = symPair v w :=
        Sym.ext (by simp [coe_symConcat, coe_symPair, Multiset.singleton_add])
      rwa [heq] at hmem
    by_cases hvw_eq : w = v
    · subst hvw_eq
      by_cases hvD : w ∈ V(D.1)
      · have hlink_H : ((G.restrict S').induce Y).IsLink (symPair w w) w w := by
          rw [Graph.induce_isLink, Graph.restrict_isLink, loopedCompleteGraph_isLink]
          exact ⟨⟨hvw_S', rfl⟩, hv, hv⟩
        have hlink_D := D.property.isInducedSubgraph.isLink_of_mem_mem hlink_H hvD hvD
        exact ⟨symPair w w, hlink_D.edge_mem, w, hvD, hlink_D⟩
      · obtain ⟨z₀, hz₀D⟩ := D.property.nonempty
        exact hlift_loop (v := w) D hz₀D (fun hzw ↦ hvD (hzw ▸ hz₀D)) (ih_left rfl)
    · obtain ⟨z₁, hz₁D⟩ := D.property.nonempty
      by_cases hz₁v : z₁ = v
      · subst hz₁v
        have hvw_link : ((G.restrict S').induce Y).IsLink (symPair z₁ w) z₁ w := by
          rw [Graph.induce_isLink, Graph.restrict_isLink, loopedCompleteGraph_isLink]
          exact ⟨⟨hvw_S', rfl⟩, hv, hwY⟩
        have hwD : w ∈ V(D.1) := by
          rw [D.eq_connectedComponentOf hz₁D]
          exact (Graph.mem_vertexSet_connectedComponentOf_iff
            (D.property.le.vertexSet_mono hz₁D)).mpr hvw_link.reachable
        exact hlift_loop (v := z₁) D hwD hvw_eq (ih_left rfl)
      · exact hlift_loop (v := v) D hz₁D hz₁v (ih_left rfl)

/-- Every canonical subset `S` of `Sym_2(X)` with respect to `unifOn Set.univ 1` forms a subgraph
on `X` in which every connected component consists of a spanning tree together with exactly one
additional loop edge (Section 5.1, `Example`). -/
theorem bicircularMatroid_canonicalSubset_unicyclic [Finite V] {X : Set V} {S : Set (Sym V 2)}
    (hS : IsCanonicalSubset (unifOn Set.univ 1) 2 X S) :
    let H := ((loopedCompleteGraph V).restrict S).induce X
    ∀ C : H.ConnectedComponent,
      ∃ e ∈ E(C.1), ∃ x ∈ V(C.1), C.1.IsLoopAt e x ∧ (C.1.deleteEdges {e}).IsTree := by
  classical
  dsimp only
  let G := loopedCompleteGraph V
  let H := (G.restrict S).induce X
  have hHVfin : Finite V(H) := (Set.toFinite V(H)).to_subtype
  have hHEfin : Finite E(H) := (Set.toFinite E(H)).to_subtype
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨hVH, hEH, hsum_V, hsum_E⟩ := ncard_connectedComponent_vertex_and_edge hS.subset_symOn
  have hB := bicircularMatroid_canonicalSubset_isBase hS
  have hsp : G.IsKLSparseSet 1 0 S :=
    (bicircularMatroid_indep_iff V).mp (restrict_indep_iff.mp hB.indep).1
  have hcomp_le : ∀ D : H.ConnectedComponent, E(D.1).ncard ≤ V(D.1).ncard := fun D ↦ by
    rcases E(D.1).eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    · have hsubS : E(D.1) ⊆ S := D.property.le.edgeSet_mono.trans hEH.subset
      have hspan : G.edgeVertexSpan E(D.1) ⊆ V(D.1) := fun z hz ↦ by
        obtain ⟨_, f, hfD, hfz⟩ := Graph.mem_edgeVertexSpan_iff.mp hz
        obtain ⟨u, w, huw⟩ := D.1.exists_isLink_of_mem_edgeSet hfD
        exact (hfz.eq_or_eq_of_isLink
          (((huw.mono D.property.le).mono (Graph.induce_le (by simp [G]))).mono
            Graph.restrict_le)).elim (· ▸ huw.left_mem) (· ▸ huw.right_mem)
      have hle1 := hsp.ncard_add_le hsubS hne
      have hle2 := Set.ncard_le_ncard hspan (Set.toFinite V(D.1))
      change E(D.1).ncard + 0 ≤ 1 * (G.edgeVertexSpan E(D.1)).ncard at hle1
      omega
  have hScard : E(H).ncard = V(H).ncard := by
    rw [hEH, hVH]
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · have hS0 : S = ∅ := Subset.antisymm
        (hS.subset_symOn.trans (by rw [symOn_empty (by omega)])) (empty_subset _)
      simp [hS0]
    · have hpos : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr hXne
      rw [hS.ncard_eq (Set.toFinite X), unifOn_univ_one_rk_eq_of_nonempty hXne,
        binomDiff_two_one X.ncard hpos]
  have hcomp_eq : ∀ D : H.ConnectedComponent, E(D.1).ncard = V(D.1).ncard := by
    have hsum_eq : ∑ D : H.ConnectedComponent, E(D.1).ncard =
        ∑ D : H.ConnectedComponent, V(D.1).ncard := by
      rw [← hsum_E, ← hsum_V, hScard]
    exact fun D ↦ (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun D _ ↦ hcomp_le D)).mp hsum_eq D (Finset.mem_univ D)
  intro C
  obtain ⟨e, heC, x, hxC, hloop⟩ := canonicalSubset_has_loop_in_component hS rfl C
  refine ⟨e, heC, x, hxC, hloop, ?_⟩
  have hVDfin : Finite V(C.1) := (Set.toFinite V(C.1)).to_subtype
  have hV_del_fin : Finite V(C.1.deleteEdges {e}) := by
    rw [Graph.vertexSet_deleteEdges]; exact hVDfin
  have hE_del_fin : Finite E(C.1.deleteEdges {e}) :=
    (Set.toFinite E(C.1)).subset Graph.deleteEdges_le.edgeSet_mono |>.to_subtype
  have hc_del : (C.1.deleteEdges {e}).Connected := by
    rw [← Graph.componentCount_eq_one_iff,
      Graph.componentCount_deleteEdges_of_not_isBridge hloop.not_isBridge]
    exact Graph.componentCount_eq_one_iff.mpr C.property.connected
  rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
  refine ⟨hc_del, ?_⟩
  rw [Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges, ← hcomp_eq C]
  exact (Set.ncard_sdiff_singleton_add_one heC (Set.toFinite E(C.1))).symm

/-- The star plus center loop `{v₀} ⋅ Sym_1(V)` centered at `v₀ : V` in `Sym V 2`, consisting of
the loop `v₀v₀` together with one edge `v₀v` for each `v ≠ v₀`. -/
def bicircularStarLoop (v₀ : V) : Set (Sym V 2) :=
  symSlice (by omega : 1 ≤ 2) (symSingleton v₀) Set.univ

/-- Equivalence between `bicircularStarLoop v₀` and `{v₀} ⋅ Sym_1(V)` via `symMul`. -/
lemma bicircularStarLoop_eq_symMul (v₀ : V) :
    bicircularStarLoop v₀ =
      symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 2))
        (symOne ({v₀} : Set V)) (symOn (Set.univ : Set V) 1) := by
  ext e
  rw [bicircularStarLoop, mem_symSlice, mem_symMul, symOn_univ]
  constructor
  · rintro ⟨v, -, rfl⟩
    exact ⟨symSingleton v₀, ⟨v₀, mem_singleton v₀, rfl⟩, symSingleton v, mem_univ _, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, β, -, rfl⟩
    obtain rfl : u = v₀ := hu
    let v : V := Sym.oneEquiv.symm β
    have hβ : (β : Multiset V) = {v} := by
      have h1 : ((symSingleton v : Sym V 1) : Multiset V) = {v} := coe_symSingleton v
      rw [← h1, symSingleton_eq_oneEquiv, Equiv.apply_symm_apply]
    refine ⟨v, mem_univ v, Sym.ext ?_⟩
    rw [coe_symPrepend, coe_symConcat, coe_symSingleton, hβ, add_comm,
      Multiset.singleton_add]

private lemma symPrepend_ne_symPair_self {v₀ v : V} (hne : v ≠ v₀) :
    symPrepend (by omega : 1 ≤ 2) (symSingleton v₀) v ≠ symPair v₀ v₀ := by
  intro heq
  have hv_in : v ∈ symPair v₀ v₀ := by
    rw [← heq]; exact (mem_symPrepend (by omega : 1 ≤ 2)).mpr (Or.inl rfl)
  rcases mem_symPair.mp hv_in with rfl | rfl <;> exact hne rfl

/-- Under any `{v₀}`-first linear order on a finite ground type `V`, the star plus center loop
`bicircularStarLoop v₀ = {v₀} ⋅ Sym_1(V)` is a canonical subset of `Sym_2(V)` with respect to
`unifOn Set.univ 1`, is a base of `bicircularMatroid V`, has a single connected component whose
deletion of the loop `v₀v₀` is a spanning tree on `V`, and is strictly `<_lex`-smaller than every
other canonical subset of `Sym_2(V)` (Section 5.1, `Example (continued)`). -/
theorem bicircularMatroid_lexMin_star [Finite V] [LinearOrder V] (v₀ : V)
    (hfirst : IsFirstSubset ({v₀} : Set V)) :
    IsCanonicalSubset (unifOn Set.univ 1) 2 Set.univ (bicircularStarLoop v₀) ∧
      (bicircularMatroid V).IsBase (bicircularStarLoop v₀) ∧
      (((loopedCompleteGraph V).restrict (bicircularStarLoop v₀)).deleteEdges
        {symPair v₀ v₀}).IsTree ∧
      ∀ S' : Set (Sym V 2),
        IsCanonicalSubset (unifOn Set.univ 1) 2 Set.univ S' →
        S' ≠ bicircularStarLoop v₀ →
        symSetLexLt (bicircularStarLoop v₀) S' (Set.toFinite _) (Set.toFinite _) := by
  have hle1 : (1 : ℕ∞) ≤ (Set.univ : Set V).encard := by
    rw [← Set.finite_univ.cast_ncard_eq]
    exact Nat.cast_le.mpr ((Set.ncard_pos Set.finite_univ).mpr ⟨v₀, mem_univ v₀⟩)
  have hB₀ : ((unifOn (Set.univ : Set V) 1) ↾ Set.univ).IsBase ({v₀} : Set V) := by
    have hrest : (unifOn (Set.univ : Set V) 1) ↾ Set.univ = unifOn (Set.univ : Set V) 1 := by
      conv_lhs => rw [← unifOn_ground (Set.univ : Set V) 1]
      exact restrict_ground_eq_self _
    rw [hrest]
    exact (unifOn_isBase_iff_of_le hle1).mpr ⟨subset_univ _, encard_singleton v₀⟩
  have hcan : IsCanonicalSubset (unifOn Set.univ 1) 2 Set.univ (bicircularStarLoop v₀) := by
    rw [bicircularStarLoop_eq_symMul]
    exact isCanonicalSubset_mul_base (by omega : 1 ≤ 2) Set.finite_univ (subset_univ _) hB₀
  have hbase : (bicircularMatroid V).IsBase (bicircularStarLoop v₀) := by
    have h := bicircularMatroid_wcbp V Set.univ (bicircularStarLoop v₀) hcan
    rwa [symOn_univ, ← bicircularMatroid_ground V, restrict_ground_eq_self] at h
  have htree : (((loopedCompleteGraph V).restrict (bicircularStarLoop v₀)).deleteEdges
      {symPair v₀ v₀}).IsTree := by
    let K := ((loopedCompleteGraph V).restrict (bicircularStarLoop v₀)).deleteEdges
      {symPair v₀ v₀}
    have hVK : V(K) = Set.univ := by simp [K]
    have hKVfin : Finite V(K) := by rw [hVK]; infer_instance
    have hKEfin : Finite E(K) := Set.finite_univ.subset (subset_univ _) |>.to_subtype
    have hEK : E(K) =
        symPrepend (by omega : 1 ≤ 2) (symSingleton v₀) '' ({v₀}ᶜ : Set V) := by
      ext e
      have hEK_raw : e ∈ E(K) ↔ e ∈ bicircularStarLoop v₀ ∧ e ≠ symPair v₀ v₀ := by
        simp [K, Graph.edgeSet_deleteEdges, Graph.edgeSet_restrict]
      rw [hEK_raw]
      simp only [bicircularStarLoop, mem_symSlice, mem_univ, true_and, mem_image, mem_compl_iff]
      constructor
      · rintro ⟨⟨v, rfl⟩, hne⟩
        refine ⟨v, fun hvv₀ ↦ hne ?_, rfl⟩
        subst hvv₀
        exact Sym.ext (by
          change v ::ₘ {v} = ({v, v} : Multiset V)
          rfl)
      · rintro ⟨v, hv_ne, rfl⟩
        exact ⟨⟨v, rfl⟩, symPrepend_ne_symPair_self hv_ne⟩
    have hK_conn : K.Connected := by
      refine Graph.connected_iff_forall_reachable.mpr ⟨⟨v₀, by simp [hVK]⟩, fun x y _ _ ↦ ?_⟩
      have hr : ∀ z : V, K.Reachable v₀ z := fun z ↦ by
        rcases eq_or_ne z v₀ with rfl | hne
        · exact Graph.Reachable.refl (by simp [hVK])
        · have hlink : K.IsLink (symPrepend (by omega : 1 ≤ 2) (symSingleton v₀) z)
              v₀ z := by
            rw [Graph.deleteEdges_isLink, Graph.restrict_isLink, loopedCompleteGraph_isLink]
            refine ⟨⟨⟨z, trivial, rfl⟩, ?_⟩, ?_⟩
            · exact Sym.ext (by
                rw [coe_symPrepend, coe_symSingleton, coe_symPair]
                exact Multiset.cons_swap z v₀ 0)
            · rw [mem_singleton_iff]
              exact symPrepend_ne_symPair_self hne
          exact hlink.reachable
      exact (hr x).symm.trans (hr y)
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨hK_conn, ?_⟩
    rw [hVK, hEK, Set.ncard_image_of_injective _ (symPrepend_injective (by omega) _),
      compl_eq_univ_sdiff]
    exact (Set.ncard_sdiff_singleton_add_one (mem_univ v₀) Set.finite_univ).symm
  refine ⟨hcan, hbase, htree, fun S' hS' hne ↦ ?_⟩
  rw [bicircularStarLoop_eq_symMul] at hne ⊢
  exact symSetLexLt_mul_base_of_isCanonicalSubset (by omega : 1 ≤ 2) hfirst hB₀
    (subset_univ _) hS' hne

end BicircularExamples

section CanonicalImplications

variable {V : Type*}

private lemma rk_insert_eq_add_one_of_notMem_closure [Finite V] {M : Matroid V} {X : Set V}
    {v : V} (hv : v ∈ M.E \ M.closure X) :
    M.rk (insert v X) = M.rk X + 1 := by
  have hfin : M.IsRkFinite X := M.isRkFinite_of_finite (Set.toFinite X)
  have hle := M.rk_insert_le hfin v
  have hge : M.rk X ≤ M.rk (insert v X) :=
    M.rk_mono_of_isRkFinite (hfin.insert v) (subset_insert v X)
  have hne : M.rk (insert v X) ≠ M.rk X := fun heq ↦
    hv.2 ((M.mem_closure_iff_rk_insert_eq hfin hv.1).mpr heq)
  omega

/-- If `N` satisfies `StrongRRP` with respect to `M`, then `N` satisfies `ConingP` with respect to
`M`. -/
theorem StrongRRP.coningP [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hNE : N.E = Set.univ) (hSRRP : StrongRRP N M) : ConingP N M hk := by
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  intro X v hv e he
  have hvX : v ∉ X := fun hmem ↦ hv.2 (M.mem_closure_of_mem' hmem hv.1)
  have hrkM : M.rk (insert v X) = M.rk X + 1 := rk_insert_eq_add_one_of_notMem_closure hv
  have hcardX : (insert v X).ncard = X.ncard + 1 :=
    Set.ncard_insert_of_notMem hvX (Set.toFinite X)
  let S₀ : Set (Sym V k) := symOn X k
  let C : Set (Sym V k) :=
    symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn (insert v X) (k - 1))
  let R : Set (Sym V k) := symOn (insert v X) k
  have hR_eq : R = S₀ ∪ C := symOn_insert_eq_union hk v X
  have hdisj : Disjoint S₀ C := disjoint_symOn_insert_symMul hk hvX
  have hC_card : C.ncard = (X.ncard + k - 1).choose (k - 1) := by
    rw [ncard_symMul_singleton_symOn hk v (insert v X), hcardX]
    congr 1; omega
  have hrkR : N.rk R = N.rk S₀ + C.ncard := by
    rw [hSRRP (insert v X), hSRRP X, hcardX, hrkM, hC_card]
    exact (binomDiff_add_coning hk (M.rk_le_ncard (Set.toFinite X))).symm
  have hRdiff : R \ {e} = S₀ ∪ (C \ {e}) := by
    rw [hR_eq]
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim Or.inl (fun hxC ↦ Or.inr ⟨hxC, hne⟩),
      fun h ↦ h.elim (fun hxS ↦ ⟨Or.inl hxS, fun hxe ↦ hdisj.notMem_of_mem_left (hxe ▸ hxS) he⟩)
        (fun ⟨hxC, hne⟩ ↦ ⟨Or.inr hxC, hne⟩)⟩
  have hsubmod := N.rk_submod S₀ (C \ {e})
  have hle_diff : N.rk (R \ {e}) ≤ N.rk S₀ + (C \ {e}).ncard := by
    have h1 : N.rk (C \ {e}) ≤ (C \ {e}).ncard := N.rk_le_ncard (Set.toFinite _)
    rw [hRdiff]; omega
  have hC_step : (C \ {e}).ncard + 1 = C.ncard :=
    Set.ncard_sdiff_singleton_add_one he (Set.toFinite C)
  by_contra hnotcol
  have hrk_del := deleteElem_rank_eq_of_not_isColoop hnotcol
  have hrank1 : (N ↾ R).rank = N.rk R := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq N Subset.rfl]
  have hset : (R \ {e}) \ {e} ∩ R = R \ {e} := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨⟨⟨hxR, hne⟩, _⟩, _⟩ ↦ ⟨hxR, hne⟩, fun ⟨hxR, hne⟩ ↦ ⟨⟨⟨hxR, hne⟩, hne⟩, hxR⟩⟩
  have hrank2 : ((N ↾ R) ＼ {e}).rank = N.rk (R \ {e}) := by
    rw [← rk_ground, delete_ground, restrict_ground_eq, delete_rk_eq, restrict_rk_eq', hset]
  rw [hrank1, hrank2] at hrk_del
  omega

/-- For any cyclic set `C` of `M`, `1 ≤ k`, and word `τ ∈ symOn C k`, there exists a canonical
subset of `Sym_k(C)` that does not contain `τ`. -/
theorem IsCyclic.exists_canonicalSubset_not_mem [Finite V] {k : ℕ} (hk : 1 ≤ k) {M : Matroid V}
    {C : Set V} (hC : M.IsCyclic C) {τ : Sym V k} (hτ : τ ∈ symOn C k) :
    ∃ S : Set (Sym V k), IsCanonicalSubset M k C S ∧ τ ∉ S := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨u, rfl⟩ := Sym.oneEquiv.surjective τ
    have huC : u ∈ C := hτ u (by simp)
    have hnotcol : ¬ (M ↾ C).IsColoop u := by
      intro hcol
      obtain ⟨D, hD, hDC, huD⟩ := mem_cyclicCore_iff.mp (hC.cyclicCore_eq ▸ huC)
      have hDr : (M ↾ C).IsCircuit D := (restrict_isCircuit_iff hC.subset_ground).mpr ⟨hD, hDC⟩
      exact (isColoop_iff_forall_notMem_isCircuit huC).mp hcol hDr huD
    rw [isColoop_iff_forall_mem_isBase] at hnotcol
    push Not at hnotcol
    obtain ⟨B, hB, huB⟩ := hnotcol
    refine ⟨symOne B, IsCanonicalSubset.base_one hB, ?_⟩
    rintro ⟨w, hwB, hw⟩
    have hwu : w = u := Sym.oneEquiv.injective hw
    exact huB (hwu ▸ hwB)
  | succ m hm ih =>
    classical
    obtain ⟨u, r, rfl⟩ := Sym.exists_eq_cons_of_succ τ
    have huC : u ∈ C := hτ u (Sym.mem_cons_self u r)
    have hrC : r ∈ symOn C m := fun w hw ↦ hτ w (Sym.mem_cons_of_mem hw)
    obtain ⟨S', hS', hrS'⟩ := ih hrC
    obtain ⟨S'', hS''⟩ := IsCanonicalSubset.exists (M := M) (by omega : 1 ≤ m + 1)
      (Set.toFinite (C \ {u})) (sdiff_subset.trans hC.subset_ground)
    obtain ⟨D, hD, hDC, huD⟩ := mem_cyclicCore_iff.mp (hC.cyclicCore_eq ▸ huC)
    have hCdep : M.Dep C := hD.dep.superset hDC hC.subset_ground
    have hnotcol : ¬ (M ↾ C).IsColoop u := fun hcol ↦
      (isColoop_iff_forall_notMem_isCircuit huC).mp hcol
        ((restrict_isCircuit_iff hC.subset_ground).mpr ⟨hD, hDC⟩) huD
    refine ⟨S'' ∪ symMul (Nat.add_sub_cancel' (by omega : 1 ≤ m + 1)) (symOne {u}) S',
      IsCanonicalSubset.step_union (by omega : 2 ≤ m + 1) hCdep huC hnotcol hS'' hS', ?_⟩
    rintro (h1 | ⟨_, ⟨w, rfl, rfl⟩, β, hβ, heq⟩)
    · exact (hS''.subset_symOn h1 u (Sym.mem_cons_self u r)).2 rfl
    · have hβr : β = r := by
        apply Sym.coe_injective
        have hc := congrArg Sym.toMultiset heq
        simpa [coe_symConcat, coe_symSingleton, Sym.coe_cons, Multiset.singleton_add]
          using hc
      exact hrS' (hβr ▸ hβ)

/-- `WCBP` implies `StrongRRP` (`\label{lem:weakCBP}`, `StrongRRP` part). -/
theorem WCBP.strongRRP [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hW : WCBP N M) : StrongRRP N M := by
  intro X
  obtain ⟨S, hS⟩ := IsCanonicalSubset.exists (M := M) hk (Set.toFinite X) (hME ▸ subset_univ X)
  have hB := hW X S hS
  have hrk : (N ↾ symOn X k).rank = N.rk (symOn X k) := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq N Subset.rfl]
  rw [← hrk, ← hB.ncard_eq_rank, hS.ncard_eq (Set.toFinite X)]

/-- `WCBP` implies `RRP` (`\label{lem:weakCBP}`, `RRP` part). -/
theorem WCBP.rrp [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hW : WCBP N M) : RRP N M := by
  have h := (hW.strongRRP hk hME) Set.univ
  rwa [symOn_univ, ← hNE, rk_ground, Set.ncard_univ, ← hME, rk_ground] at h

/-- `WCBP` implies `ConingP` (`\label{lem:weakCBP}`, `ConingP` part). -/
theorem WCBP.coningP [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hW : WCBP N M) : ConingP N M hk :=
  (hW.strongRRP hk hME).coningP hk hNE

/-- `WCBP` implies `CycP` (`\label{lem:weakCBP}`, `CycP` part). -/
theorem WCBP.cycP [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hNE : N.E = Set.univ) (hW : WCBP N M) : CycP N M := by
  intro C hC
  refine isCyclic_iff_subset_cyclicCore.mpr ⟨hNE ▸ subset_univ _, fun τ hτ ↦ ?_⟩
  obtain ⟨S, hS, hτS⟩ := IsCyclic.exists_canonicalSubset_not_mem hk hC hτ
  have hB : (N ↾ symOn C k).IsBase S := hW C S hS
  have hD : (N ↾ symOn C k).IsCircuit ((N ↾ symOn C k).fundCircuit τ S) :=
    hB.fundCircuit_isCircuit (by simpa using hτ) hτS
  obtain ⟨hDN, hDsub⟩ := (restrict_isCircuit_iff (hNE ▸ subset_univ _)).mp hD
  exact mem_cyclicCore_iff.mpr ⟨_, hDN, hDsub, (N ↾ symOn C k).mem_fundCircuit τ S⟩

private noncomputable def rightSpineTree [Finite V] {M : Matroid V} (hME : M.E = Set.univ)
    {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ (τ : Sym V (k - 1)),
      (∀ u ∈ τ, ¬ M.IsColoop u) → ConstructionTree M k Set.univ
  | 0, hk, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, _, _ => .leafOne hZ
  | m + 2, _, τ, hcol =>
      let u := (Sym.exists_eq_cons_of_succ τ).choose
      let τ' : Sym V m := (Sym.exists_eq_cons_of_succ τ).choose_spec.choose
      have hτ_eq : τ = u ::ₛ τ' := (Sym.exists_eq_cons_of_succ τ).choose_spec.choose_spec
      have hu_mem : u ∈ τ := hτ_eq ▸ Sym.mem_cons_self u τ'
      have hu_notcol : ¬ M.IsColoop u := hcol u hu_mem
      have hrest : M ↾ Set.univ = M := by rw [← hME, restrict_ground_eq_self]
      have hu_notcol' : ¬ (M ↾ Set.univ).IsColoop u := hrest.symm ▸ hu_notcol
      have hdep : M.Dep Set.univ :=
        dep_iff.mpr ⟨fun hind ↦ hu_notcol <| isColoop_iff_forall_mem_isBase.mpr fun B hB ↦
          (hB.eq_of_subset_indep hind (hME ▸ hB.subset_ground)) ▸ mem_univ u,
         hME ▸ Subset.rfl⟩
      have hleft_ex := IsCanonicalSubset.exists (M := M) (by omega : 1 ≤ m + 2)
        (Set.toFinite (Set.univ \ {u})) (fun _ _ ↦ hME ▸ trivial)
      let T_left := hleft_ex.choose_spec.exists_constructionTree.choose
      .node (by omega : 2 ≤ m + 2) hdep u (mem_univ u) hu_notcol' T_left
        (rightSpineTree hME hZ (by omega : 1 ≤ m + 1) τ'
          (fun w hw ↦ hcol w (hτ_eq ▸ Sym.mem_cons_of_mem hw)))

private lemma rightSpineTree_leafDeg [Finite V] {M : Matroid V} (hME : M.E = Set.univ)
    {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (τ : Sym V (k - 1)) (hcol : ∀ u ∈ τ, ¬ M.IsColoop u),
      (rightSpineTree hME hZ hk τ hcol).leafDeg (rightSpineTree hME hZ hk τ hcol).rightmostLeaf = 1
  | 0, hk, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, _, _ => rfl
  | m + 2, _, _, _ => rightSpineTree_leafDeg hME hZ (by omega : 1 ≤ m + 1) _ _

private lemma rightSpineTree_leafDomain [Finite V] {M : Matroid V} (hME : M.E = Set.univ)
    {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (τ : Sym V (k - 1)) (hcol : ∀ u ∈ τ, ¬ M.IsColoop u),
      (rightSpineTree hME hZ hk τ hcol).leafDomain
        (rightSpineTree hME hZ hk τ hcol).rightmostLeaf = Set.univ
  | 0, hk, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, _, _ => rfl
  | m + 2, _, _, _ => rightSpineTree_leafDomain hME hZ (by omega : 1 ≤ m + 1) _ _

private lemma rightSpineTree_leafBaseSet_coe [Finite V] {M : Matroid V} (hME : M.E = Set.univ)
    {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (τ : Sym V (k - 1)) (hcol : ∀ u ∈ τ, ¬ M.IsColoop u)
      (β : Sym V ((rightSpineTree hME hZ hk τ hcol).leafDeg
        (rightSpineTree hME hZ hk τ hcol).rightmostLeaf)),
      (β ∈ (rightSpineTree hME hZ hk τ hcol).leafBaseSet
        (rightSpineTree hME hZ hk τ hcol).rightmostLeaf ↔
        ∃ z ∈ Z, (β : Multiset V) = {z})
  | 0, hk, _, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, _, _, β =>
      ⟨fun ⟨z, hz, hβ⟩ ↦ ⟨z, hz, hβ ▸ coe_symSingleton z⟩,
       fun ⟨z, hz, hcoe⟩ ↦ ⟨z, hz, Sym.ext ((coe_symSingleton z).trans hcoe.symm)⟩⟩
  | m + 2, _, _, _, β => rightSpineTree_leafBaseSet_coe hME hZ (by omega : 1 ≤ m + 1) _ _ β

private lemma rightSpineTree_leafTau_coe [Finite V] {M : Matroid V} (hME : M.E = Set.univ)
    {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (τ : Sym V (k - 1)) (hcol : ∀ u ∈ τ, ¬ M.IsColoop u),
      (((rightSpineTree hME hZ hk τ hcol).leafTau
        (rightSpineTree hME hZ hk τ hcol).rightmostLeaf : Sym V _) : Multiset V) =
        (τ : Multiset V)
  | 0, hk, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, τ, _ => by
      have h0 : τ = Sym.nil := Sym.eq_nil_of_card_zero τ
      subst h0; rfl
  | m + 2, _, τ, hcol => by
      let u := (Sym.exists_eq_cons_of_succ τ).choose
      let τ' : Sym V m := (Sym.exists_eq_cons_of_succ τ).choose_spec.choose
      have hτ_eq : τ = u ::ₛ τ' := (Sym.exists_eq_cons_of_succ τ).choose_spec.choose_spec
      dsimp only [rightSpineTree]
      rw [ConstructionTree.rightmostLeaf_node, ConstructionTree.coe_leafTau_right,
        rightSpineTree_leafTau_coe hME hZ (by omega : 1 ≤ m + 1) τ', Multiset.singleton_add]
      conv_rhs => rw [hτ_eq, Sym.coe_cons]

private lemma rightSpineTree_leafSupport [Finite V] {M : Matroid V} (hME : M.E = Set.univ)
    {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) {k : ℕ} (hk : 1 ≤ k) (τ : Sym V (k - 1))
    (hcol : ∀ u ∈ τ, ¬ M.IsColoop u) :
    (rightSpineTree hME hZ hk τ hcol).leafSupport
      (rightSpineTree hME hZ hk τ hcol).rightmostLeaf = symSlice hk τ Set.univ := by
  let T := rightSpineTree hME hZ hk τ hcol
  let lf := T.rightmostLeaf
  have hdeg : T.leafDeg lf = 1 := rightSpineTree_leafDeg hME hZ hk τ hcol
  have hdom : T.leafDomain lf = Set.univ := rightSpineTree_leafDomain hME hZ hk τ hcol
  have htau : ((T.leafTau lf : Sym V _) : Multiset V) = (τ : Multiset V) :=
    rightSpineTree_leafTau_coe hME hZ hk τ hcol
  ext e
  rw [ConstructionTree.leafSupport_def]
  simp only [mem_symMul, mem_singleton_iff, mem_symSlice, mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl, β, -, rfl⟩
    let v : V := Sym.oneEquiv.symm (Sym.cast hdeg β)
    have hv_coe : (β : Multiset V) = {v} := by
      have h1 : ((symSingleton v : Sym V 1) : Multiset V) = {v} := coe_symSingleton v
      rw [← h1, symSingleton_eq_oneEquiv, Equiv.apply_symm_apply, Sym.coe_cast]
    refine ⟨v, Sym.ext ?_⟩
    rw [coe_symPrepend, coe_symConcat, htau, hv_coe, add_comm, Multiset.singleton_add]
  · rintro ⟨v, rfl⟩
    refine ⟨T.leafTau lf, rfl, Sym.cast hdeg.symm (symSingleton v),
      by rw [hdom, symOn_univ]; exact mem_univ _, Sym.ext ?_⟩
    rw [coe_symConcat, Sym.coe_cast, coe_symSingleton, coe_symPrepend,
      htau, add_comm, Multiset.singleton_add]

private lemma rightSpineTree_leafWords [Finite V] {M : Matroid V} (hME : M.E = Set.univ)
    {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) {k : ℕ} (hk : 1 ≤ k) (τ : Sym V (k - 1))
    (hcol : ∀ u ∈ τ, ¬ M.IsColoop u) :
    (rightSpineTree hME hZ hk τ hcol).leafWords
      (rightSpineTree hME hZ hk τ hcol).rightmostLeaf = symSlice hk τ Z := by
  let T := rightSpineTree hME hZ hk τ hcol
  let lf := T.rightmostLeaf
  have hdeg : T.leafDeg lf = 1 := rightSpineTree_leafDeg hME hZ hk τ hcol
  have htau : ((T.leafTau lf : Sym V _) : Multiset V) = (τ : Multiset V) :=
    rightSpineTree_leafTau_coe hME hZ hk τ hcol
  ext e
  rw [ConstructionTree.leafWords_def]
  simp only [mem_symMul, mem_singleton_iff, mem_symSlice]
  constructor
  · rintro ⟨_, rfl, β, hβ, rfl⟩
    obtain ⟨z, hz, hβcoe⟩ := (rightSpineTree_leafBaseSet_coe hME hZ hk τ hcol β).mp hβ
    refine ⟨z, hz, Sym.ext ?_⟩
    rw [coe_symPrepend, coe_symConcat, htau, hβcoe, add_comm, Multiset.singleton_add]
  · rintro ⟨z, hz, rfl⟩
    let β : Sym V (T.leafDeg lf) := Sym.cast hdeg.symm (symSingleton z)
    have hβ : β ∈ T.leafBaseSet lf :=
      (rightSpineTree_leafBaseSet_coe hME hZ hk τ hcol β).mpr
        ⟨z, hz, by rw [Sym.coe_cast, coe_symSingleton]⟩
    refine ⟨T.leafTau lf, rfl, β, hβ, Sym.ext ?_⟩
    rw [coe_symConcat, Sym.coe_cast, coe_symSingleton, coe_symPrepend,
      htau, add_comm, Multiset.singleton_add]

private lemma rightSpineTree_exists_lt_rightmostLeaf [Finite V] {M : Matroid V}
    (hME : M.E = Set.univ) {Z : Set V} (hZ : (M ↾ Set.univ).IsBase Z) :
    ∀ {k : ℕ} (hk2 : 2 ≤ k) (τ : Sym V (k - 1)) (hcol : ∀ u ∈ τ, ¬ M.IsColoop u),
      ∃ lf : (rightSpineTree hME hZ (by omega : 1 ≤ k) τ hcol).Leaf,
        lf < (rightSpineTree hME hZ (by omega : 1 ≤ k) τ hcol).rightmostLeaf
  | 0, hk2, _, _ => (by omega : ¬ 2 ≤ 0) hk2 |>.elim
  | 1, hk2, _, _ => (by omega : ¬ 2 ≤ 1) hk2 |>.elim
  | m + 2, _, _, _ => by
      dsimp only [rightSpineTree, ConstructionTree.rightmostLeaf]
      exact ⟨.left (ConstructionTree.rightmostLeaf _), ConstructionTree.leaf_lt_left_right _ _⟩

private lemma indep_union_of_subset_closure {α : Type*} [Finite α] {N : Matroid α}
    (hNE : N.E = Set.univ) {A I J : Set α} (hAJ_ind : N.Indep (A ∪ J)) (hAJ : Disjoint A J)
    (hI : N.Indep I) (hIcl : I ⊆ N.closure A) : N.Indep (I ∪ J) := by
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  obtain ⟨B_I, hBI_basis, hI_sub⟩ := hI.subset_isBasis_of_subset hIcl (hNE ▸ subset_univ _)
  have hBI_cl : N.closure B_I = N.closure A :=
    hBI_basis.closure_eq_closure.trans (N.closure_closure A)
  have hA_ind : N.Indep A := hAJ_ind.subset subset_union_left
  have hBI_card : B_I.ncard = A.ncard := by
    rw [← hBI_basis.indep.rk_eq_ncard, ← N.rk_closure_eq B_I, hBI_cl, N.rk_closure_eq,
      hA_ind.rk_eq_ncard]
  have hBI_disj : Disjoint B_I J := by
    rw [Set.disjoint_left]
    intro e heBI heJ
    have hsub_sdiff : A ⊆ (A ∪ J) \ {e} := fun x hx ↦
      ⟨Or.inl hx, fun hxe ↦ hAJ.notMem_of_mem_left (hxe ▸ hx) heJ⟩
    have hecl : e ∈ N.closure ((A ∪ J) \ {e}) :=
      (N.closure_mono hsub_sdiff) (hBI_basis.subset heBI)
    exact hAJ_ind.notMem_closure_sdiff_of_mem (Or.inr heJ) hecl
  have hrk_eq : N.rk (B_I ∪ J) = (B_I ∪ J).ncard := by
    apply le_antisymm (N.rk_le_ncard (Set.toFinite _))
    have hcl_eq : N.closure (B_I ∪ J) = N.closure (A ∪ J) :=
      N.closure_union_congr_left hBI_cl
    have hrk1 : N.rk (B_I ∪ J) = N.rk (A ∪ J) := by
      rw [← N.rk_closure_eq (B_I ∪ J), hcl_eq, N.rk_closure_eq]
    rw [hrk1, hAJ_ind.rk_eq_ncard, Set.ncard_union_eq hAJ (Set.toFinite A) (Set.toFinite J),
      Set.ncard_union_eq hBI_disj (Set.toFinite B_I) (Set.toFinite J), hBI_card]
  have hBIJ_ind : N.Indep (B_I ∪ J) := by
    rw [← N.nullity_eq_zero_iff_indep (hNE ▸ subset_univ _) (Set.toFinite _), nullity_def,
      inter_eq_self_of_subset_left (hNE ▸ subset_univ _), hrk_eq, Nat.sub_self]
  exact hBIJ_ind.subset (union_subset_union_left J hI_sub)

/-- If `N` satisfies `CBP` with respect to `M`, then `N` satisfies `ZeroExtP` with respect to
`M`. -/
theorem CBP.zeroExtP [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hCBP : CBP N M) : ZeroExtP N M hk := by
  classical
  have hCon : ConingP N M hk := hCBP.wcbp.coningP hk hME hNE
  intro X I τ hX hI hlink
  obtain ⟨Z, hZ, hXZ⟩ := hX.exists_isBase_superset
  suffices hZ_ind : N.Indep (I ∪ symSlice hk τ Z) from
    hZ_ind.subset (union_subset_union_right I (Set.image_mono hXZ))
  by_cases hex_col : ∃ u ∈ τ, M.IsColoop u
  · obtain ⟨u, huτ, hucol⟩ := hex_col
    have hv_ncl : u ∈ M.E \ M.closure (Set.univ \ {u}) := by
      refine ⟨hME ▸ trivial, ?_⟩
      rw [← hME]
      exact (isColoop_iff_notMem_closure_compl hucol.mem_ground).mp hucol
    have hins : insert u (Set.univ \ {u}) = (Set.univ : Set V) := by ext w; simp
    have hsub_col : symSlice hk τ Z ⊆ N.coloops := by
      rintro _ ⟨v, -, rfl⟩
      have hu_in : u ∈ (symPrepend hk τ v : Multiset V) := by
        rw [coe_symPrepend]
        exact Multiset.mem_cons_of_mem (Sym.mem_coe.mpr huτ)
      have hcard : Multiset.card ((symPrepend hk τ v : Multiset V).erase u) = k - 1 := by
        rw [Multiset.card_erase_of_mem hu_in, Sym.card_coe, Nat.pred_eq_sub_one]
      let τ' : Sym V (k - 1) := ⟨(symPrepend hk τ v : Multiset V).erase u, hcard⟩
      have he_mem : symPrepend hk τ v ∈ symMul (Nat.add_sub_cancel' hk) (symOne {u})
          (symOn (insert u (Set.univ \ {u})) (k - 1)) := by
        rw [hins, symOn_univ, symLift_singleton_eq_symMul hk u Set.univ]
        refine ⟨τ', trivial, Sym.ext ?_⟩
        rw [coe_symPrepend]
        exact Multiset.cons_erase hu_in
      have hcol := hCon (Set.univ \ {u}) u hv_ncl (symPrepend hk τ v) he_mem
      have hrest : N ↾ symOn (insert u (Set.univ \ {u})) k = N := by
        rw [hins, symOn_univ, ← hNE, restrict_ground_eq_self]
      rw [hrest] at hcol
      exact hcol
    exact (union_indep_iff_indep_of_subset_coloops hsub_col).mpr hI
  · push Not at hex_col
    have hZ' : (M ↾ Set.univ).IsBase Z := by rwa [← hME, restrict_ground_eq_self]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hτ0 : τ = Sym.nil := Sym.eq_nil_of_card_zero τ
      subst hτ0
      have hI0 : I = ∅ := by
        ext e
        simp only [mem_empty_iff_false, iff_false]
        intro he
        have hv : Sym.oneEquiv.symm e ∈ symLinkOne (le_refl 1) Sym.nil I := by
          change symPrepend (le_refl 1) Sym.nil (Sym.oneEquiv.symm e) ∈ I
          have heq : symPrepend (le_refl 1) Sym.nil (Sym.oneEquiv.symm e) = e :=
            Sym.ext (by
              rw [coe_symPrepend, Sym.coe_nil, ← Multiset.singleton_add, add_zero,
                ← coe_symSingleton, symSingleton_eq_oneEquiv, Equiv.apply_symm_apply])
          rwa [heq]
        rw [hlink] at hv; exact hv
      subst hI0; rw [empty_union]
      have hB := hCBP.wcbp Set.univ (symOne Z) (IsCanonicalSubset.base_one hZ')
      have hslice_eq : symSlice (le_refl 1) Sym.nil Z = symOne Z := by
        ext e; simp only [mem_symSlice, mem_symOne]
        refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
        constructor <;> intro h <;> apply Sym.ext <;>
          simpa [coe_symPrepend, coe_symSingleton] using congrArg Sym.toMultiset h
      rw [hslice_eq]
      exact (restrict_indep_iff.mp hB.indep).1
    · let T₀ := rightSpineTree hME hZ' hk τ hex_col
      have hsupp₀ := rightSpineTree_leafSupport hME hZ' hk τ hex_col
      have hwords₀ := rightSpineTree_leafWords hME hZ' hk τ hex_col
      obtain ⟨lf₀, hlf₀⟩ := rightSpineTree_exists_lt_rightmostLeaf hME hZ' hk2 τ hex_col
      let s_lt : Finset T₀.Leaf := Finset.univ.filter (fun lf : T₀.Leaf ↦ lf < T₀.rightmostLeaf)
      have hs_ne : s_lt.Nonempty := ⟨lf₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlf₀⟩⟩
      let lf' : T₀.Leaf := s_lt.max' hs_ne
      have hlf'_lt : lf' < T₀.rightmostLeaf := (Finset.mem_filter.mp (s_lt.max'_mem hs_ne)).2
      have hI_disj : Disjoint I (T₀.leafSupport T₀.rightmostLeaf) := by
        rw [hsupp₀]
        exact (symLinkOne_eq_empty_iff hk).mp hlink
      have hI_dom : I ⊆ T₀.prefixDomain lf' := by
        intro e heI
        have he_univ : e ∈ ⋃ lf : T₀.Leaf, T₀.leafSupport lf := by
          rw [T₀.biUnion_leafSupport_eq, symOn_univ]; exact mem_univ e
        obtain ⟨lf, helf⟩ := mem_iUnion.mp he_univ
        have hlf_ne : lf ≠ T₀.rightmostLeaf := fun heq ↦
          hI_disj.notMem_of_mem_left heI (heq ▸ helf)
        have hlf_lt : lf < T₀.rightmostLeaf := lt_of_le_of_ne (T₀.le_rightmostLeaf lf) hlf_ne
        have hlf_le : lf ≤ lf' :=
          s_lt.le_max' lf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlf_lt⟩)
        exact mem_iUnion₂.mpr ⟨lf, hlf_le, helf⟩
      have hB_pre : (N ↾ T₀.prefixDomain lf').IsBase (T₀.prefixWords lf') := hCBP Set.univ T₀ lf'
      have hB_full : (N ↾ T₀.prefixDomain T₀.rightmostLeaf).IsBase
          (T₀.prefixWords T₀.rightmostLeaf) := hCBP Set.univ T₀ T₀.rightmostLeaf
      have hS_split : T₀.prefixWords T₀.rightmostLeaf =
          T₀.prefixWords lf' ∪ T₀.leafWords T₀.rightmostLeaf := by
        ext e
        change e ∈ (⋃ lf ≤ T₀.rightmostLeaf, T₀.leafWords lf) ↔
          e ∈ (⋃ lf ≤ lf', T₀.leafWords lf) ∪ T₀.leafWords T₀.rightmostLeaf
        simp only [mem_iUnion, exists_prop, mem_union]
        constructor
        · rintro ⟨lf, _, helf⟩
          rcases eq_or_lt_of_le (T₀.le_rightmostLeaf lf) with rfl | hlt
          · exact Or.inr helf
          · exact Or.inl ⟨lf, s_lt.le_max' lf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩),
              helf⟩
        · rintro (⟨lf, hle, helf⟩ | helf)
          · exact ⟨lf, hle.trans hlf'_lt.le, helf⟩
          · exact ⟨T₀.rightmostLeaf, le_rfl, helf⟩
      have hS_ind : N.Indep (T₀.prefixWords lf' ∪ symSlice hk τ Z) := by
        rw [← hwords₀, ← hS_split]
        exact (restrict_indep_iff.mp hB_full.indep).1
      have hcl_pre : T₀.prefixDomain lf' ⊆ N.closure (T₀.prefixWords lf') := by
        have hcl := hB_pre.closure_eq
        rw [restrict_closure_eq _ (T₀.prefixWords_subset_prefixDomain lf'),
          restrict_ground_eq] at hcl
        intro e he
        have : e ∈ N.closure (T₀.prefixWords lf') ∩ T₀.prefixDomain lf' := hcl.symm ▸ he
        exact this.1
      have hdisj_words : Disjoint (T₀.prefixWords lf') (symSlice hk τ Z) := by
        rw [← hwords₀, Set.disjoint_left]
        intro e he1 he2
        obtain ⟨_, ⟨lf, rfl⟩, ⟨_, ⟨hlf, rfl⟩, helf⟩⟩ := he1
        exact (T₀.pairwise_disjoint_leafWords
          (ne_of_lt (lt_of_le_of_lt hlf hlf'_lt))).notMem_of_mem_left helf he2
      exact indep_union_of_subset_closure hNE hS_ind hdisj_words hI (hI_dom.trans hcl_pre)

end CanonicalImplications

section ConverseAndExtension

variable {V : Type*}

private lemma indep_isBase_of_ncard_eq_rank {α : Type*} {N : Matroid α} [N.Finite] {S : Set α}
    (hS : N.Indep S) (hcard : S.ncard = N.rank) : N.IsBase S := by
  refine hS.isBase_of_maximal fun J hJ hSJ ↦ ?_
  have hle : J.ncard ≤ S.ncard := by
    rw [hcard, ← hJ.rk_eq_ncard]
    exact N.rk_le_rank J
  exact Set.eq_of_subset_of_ncard_le hSJ hle (N.set_finite J hJ.subset_ground)

private lemma node_prefixDomain_leftmost {M : Matroid V} {k : ℕ} (hk : 2 ≤ k) {X : Set V}
    (hX : M.Dep X) (v : V) (hv : v ∈ X) (hcol : ¬ (M ↾ X).IsColoop v)
    (l : ConstructionTree M k (X \ {v})) (r : ConstructionTree M (k - 1) X) :
    (ConstructionTree.node hk hX v hv hcol l r).prefixDomain (.left l.rightmostLeaf) =
      symOn (X \ {v}) k := by
  rw [← l.prefixDomain_rightmostLeaf]
  let T := ConstructionTree.node hk hX v hv hcol l r
  ext e
  change e ∈ (⋃ lf ≤ ConstructionTree.Leaf.left l.rightmostLeaf, T.leafSupport lf) ↔
    e ∈ ⋃ l' ≤ l.rightmostLeaf, l.leafSupport l'
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨lf, hle, he⟩
    cases lf with
    | left l' =>
      exact ⟨l', (ConstructionTree.leaf_le_left_left _ _).mp hle, he⟩
    | right r' =>
      exact ((ConstructionTree.leaf_not_le_right_left r' l.rightmostLeaf) hle).elim
  · rintro ⟨l', hle, he⟩
    exact ⟨.left l', (ConstructionTree.leaf_le_left_left _ _).mpr hle, he⟩

private lemma node_biUnion_after_leftmost {M : Matroid V} {k : ℕ} (hk : 2 ≤ k) {X : Set V}
    (hX : M.Dep X) (v : V) (hv : v ∈ X) (hcol : ¬ (M ↾ X).IsColoop v)
    (l : ConstructionTree M k (X \ {v})) (r : ConstructionTree M (k - 1) X) :
    (⋃ lf ∈ { lf : (ConstructionTree.node hk hX v hv hcol l r).Leaf |
        ConstructionTree.Leaf.left l.rightmostLeaf < lf ∧
          lf ≤ (ConstructionTree.node hk hX v hv hcol l r).rightmostLeaf },
        (ConstructionTree.node hk hX v hv hcol l r).leafWords lf) =
      symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v}) r.toSet := by
  let T := ConstructionTree.node hk hX v hv hcol l r
  have hrw : ∀ r' : r.Leaf,
      T.leafWords (.right r') =
        symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v}) (r.leafWords r') := by
    intro r'
    have hr_le : r.leafDeg r' ≤ k - 1 := r.leafDeg_le r'
    let τ_v := symConcat (by omega : 1 + ((k - 1) - r.leafDeg r') = k - r.leafDeg r')
      (symSingleton v) (r.leafTau r')
    ext x
    change (∃ α ∈ ({τ_v} : Set _), ∃ γ ∈ r.leafBaseSet r',
      symConcat (Nat.sub_add_cancel (hr_le.trans (Nat.sub_le k 1))) α γ = x) ↔
      x ∈ symMul (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symOne {v})
        (symMul (Nat.sub_add_cancel hr_le) {r.leafTau r'} (r.leafBaseSet r'))
    simp only [mem_symMul, mem_singleton_iff, mem_symOne, τ_v]
    constructor
    · rintro ⟨_, rfl, γ, hγ, rfl⟩
      exact ⟨symSingleton v, ⟨v, rfl, rfl⟩,
        symConcat (Nat.sub_add_cancel hr_le) (r.leafTau r') γ,
        ⟨_, rfl, γ, hγ, rfl⟩, Sym.ext (by simp [coe_symConcat])⟩
    · rintro ⟨_, ⟨w, rfl, rfl⟩, _, ⟨_, rfl, γ, hγ, rfl⟩, rfl⟩
      exact ⟨_, rfl, γ, hγ, Sym.ext (by simp [coe_symConcat])⟩
  rw [← r.biUnion_leafWords_eq]
  ext e
  simp only [mem_iUnion, mem_ofPred_eq, mem_symMul, mem_symOne, mem_singleton_iff]
  constructor
  · rintro ⟨lf, ⟨hlt, _⟩, helf⟩
    cases lf with
    | left l' =>
      have h1 : l.rightmostLeaf < l' := (ConstructionTree.leaf_lt_left_left _ _).mp hlt
      exact (not_lt_of_ge (l.le_rightmostLeaf l') h1).elim
    | right r' =>
      rw [hrw r'] at helf
      obtain ⟨_, ⟨u, rfl, rfl⟩, β, hβ, rfl⟩ := helf
      exact ⟨symSingleton u, ⟨u, rfl, rfl⟩, β, ⟨r', hβ⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl, rfl⟩, β, ⟨r', hr'⟩, rfl⟩
    refine ⟨.right r', ⟨ConstructionTree.leaf_lt_left_right _ _,
      (ConstructionTree.leaf_le_right_right _ _).mpr (r.le_rightmostLeaf r')⟩, ?_⟩
    rw [hrw r']
    exact ⟨symSingleton u, ⟨u, rfl, rfl⟩, β, hr', rfl⟩

/-- If `N` satisfies `RRP` and `ZeroExtP` with respect to `M`, then for every `M`-spanning set
`X ⊆ V`, every canonical subset of `Sym_k(X)` is a base of `N ↾ Sym_k(X)`. -/
theorem isBase_of_isSpanning_of_rrp_zeroExtP [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {N : Matroid (Sym V k)} {M : Matroid V} (hME : M.E = Set.univ) (hNE : N.E = Set.univ)
    (hRRP : RRP N M) (hZero : ZeroExtP N M hk) {X : Set V} (hX : M.Spanning X)
    {S : Set (Sym V k)} (hS : IsCanonicalSubset M k X S) :
    (N ↾ symOn X k).IsBase S := by
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hSind : N.Indep S := (hS.zeroExtReachable (le_refl 1) (Set.toFinite X)).indep hZero
      N.empty_indep
    have hXrk : M.rk X = M.rank := by
      rw [← rk_ground, ← M.rk_closure_eq X, hX.closure_eq]
    have hScard : S.ncard = M.rank := by
      rw [hS.ncard_eq (Set.toFinite X), hXrk]
      exact binomDiff_one_mid (by rw [← hXrk]; exact M.rk_le_ncard (Set.toFinite X))
    have hNrank : N.rank = M.rank := by
      have hm_le : M.rank ≤ Nat.card V := by
        rw [← Set.ncard_univ, ← hME, ← rk_ground]
        exact M.rk_le_ncard (hME ▸ Set.finite_univ)
      rw [hRRP, binomDiff_one_mid hm_le]
    have hB : N.IsBase S := indep_isBase_of_ncard_eq_rank hSind (hScard.trans hNrank.symm)
    refine isBase_iff_maximal_indep.mpr ⟨restrict_indep_iff.mpr ⟨hSind, hS.subset_symOn⟩, ?_⟩
    intro J hJ hSJ
    exact (hB.eq_of_subset_indep (restrict_indep_iff.mp hJ).1 hSJ).symm.subset
  · suffices h : ∀ n : ℕ, ∀ X : Set V, M.Spanning X → (Set.univ \ X).ncard = n →
        ∀ S : Set (Sym V k), IsCanonicalSubset M k X S → (N ↾ symOn X k).IsBase S from
      h (Set.univ \ X).ncard X hX rfl S hS
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hXspan hcard S hS_can
      have hSind : N.Indep S :=
        (hS_can.zeroExtReachable hk (Set.toFinite X)).indep hZero N.empty_indep
      rcases eq_or_ne X Set.univ with rfl | hXne
      · have hScard : S.ncard = N.rank := by
          rw [hS_can.ncard_eq Set.finite_univ, Set.ncard_univ, ← hME, rk_ground, hRRP]
        have hB : N.IsBase S := indep_isBase_of_ncard_eq_rank hSind hScard
        rwa [symOn_univ, ← hNE, restrict_ground_eq_self]
      · obtain ⟨v, _, hvX⟩ : (Set.univ \ X).Nonempty := by
          by_contra hnotne
          apply hXne
          ext x; simp only [mem_univ, iff_true]
          by_contra hxX
          exact hnotne ⟨x, mem_univ x, hxX⟩
        have hv_cl : v ∈ M.closure X := by
          rw [hXspan.closure_eq]; exact hME ▸ trivial
        have hXV_span : M.Spanning (insert v X) :=
          hXspan.superset (subset_insert v X) (hME ▸ subset_univ _)
        have hXV_dep : M.Dep (insert v X) := by
          refine dep_iff.mpr ⟨fun hind ↦ ?_, hME ▸ subset_univ _⟩
          have hsub : X ⊆ insert v X \ {v} := fun x hx ↦ ⟨mem_insert_of_mem v hx,
            fun hxv ↦ hvX (hxv ▸ hx)⟩
          exact hind.notMem_closure_sdiff_of_mem (mem_insert v X)
            ((M.closure_mono hsub) hv_cl)
        have hv_notcol : ¬ (M ↾ insert v X).IsColoop v := by
          rw [restrict_isColoop_iff (hME ▸ subset_univ _),
            Set.insert_sdiff_self_of_notMem hvX]
          exact fun h ↦ h.1 hv_cl
        have hdiff_XV : insert v X \ {v} = X := Set.insert_sdiff_self_of_notMem hvX
        obtain ⟨Tl₀, hTl₀⟩ := hS_can.exists_constructionTree
        let Tl : ConstructionTree M k (insert v X \ {v}) := hdiff_XV.symm ▸ Tl₀
        have hTl_set : Tl.toSet = S := by
          have hgen : ∀ (Y : Set V) (hXY : X = Y), (hXY ▸ Tl₀).toSet = S := by
            rintro _ rfl; exact hTl₀
          exact hgen (insert v X \ {v}) hdiff_XV.symm
        obtain ⟨S_r, hSr_can⟩ := IsCanonicalSubset.exists (M := M) (by omega : 1 ≤ k - 1)
          (Set.toFinite (insert v X)) (hME ▸ subset_univ _)
        obtain ⟨Tr, hTr⟩ := hSr_can.exists_constructionTree
        let T := ConstructionTree.node hk2 hXV_dep v (mem_insert v X) hv_notcol Tl Tr
        have hT_can : IsCanonicalSubset M k (insert v X) T.toSet := T.toSet_isCanonicalSubset
        have hcard_lt : (Set.univ \ insert v X).ncard < n := by
          have heq : Set.univ \ insert v X = (Set.univ \ X) \ {v} := by
            ext x
            simp only [mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
            tauto
          have hv_mem : v ∈ Set.univ \ X := ⟨mem_univ v, hvX⟩
          have hstep := Set.ncard_sdiff_singleton_add_one hv_mem (Set.toFinite (Set.univ \ X))
          rw [heq]; omega
        have hB_big : (N ↾ symOn (insert v X) k).IsBase T.toSet :=
          ih _ hcard_lt (insert v X) hXV_span rfl T.toSet hT_can
        by_contra hnotB
        rw [isBase_iff_maximal_indep, maximal_subset_iff] at hnotB
        push Not at hnotB
        obtain ⟨J, hJ_ind_r, hSJ, hJS_ne⟩ :=
          hnotB (restrict_indep_iff.mpr ⟨hSind, hS_can.subset_symOn⟩)
        have hJS_not : ¬ J ⊆ S := fun hsub ↦ hJS_ne (Subset.antisymm hSJ hsub)
        obtain ⟨e, heJ, heS⟩ := Set.not_subset.mp hJS_not
        obtain ⟨hJ_ind, hJ_sub⟩ := restrict_indep_iff.mp hJ_ind_r
        have he_ind : N.Indep (insert e S) :=
          hJ_ind.subset (insert_subset heJ hSJ)
        have he_dom : insert e S ⊆ T.prefixDomain (.left Tl.rightmostLeaf) := by
          have hdom_eq : T.prefixDomain (.left Tl.rightmostLeaf) = symOn X k :=
            (node_prefixDomain_leftmost hk2 hXV_dep v (mem_insert v X) hv_notcol Tl Tr).trans
              (congrArg (fun Y ↦ symOn Y k) hdiff_XV)
          rw [hdom_eq]
          exact insert_subset (hJ_sub heJ) hS_can.subset_symOn
        have hle_lf : (ConstructionTree.Leaf.left Tl.rightmostLeaf : T.Leaf) ≤ T.rightmostLeaf :=
          T.le_rightmostLeaf _
        have hreach := T.zeroExtReachable_prefix hk (Set.toFinite (insert v X)) hle_lf he_dom
        have hafter := node_biUnion_after_leftmost hk2 hXV_dep v (mem_insert v X) hv_notcol Tl Tr
        rw [hafter] at hreach
        have hbig_ind : N.Indep (insert e S ∪
            symMul (Nat.add_sub_cancel' hk) (symOne {v}) Tr.toSet) :=
          hreach.indep hZero he_ind
        have hT_eq : T.toSet = S ∪
            symMul (Nat.add_sub_cancel' hk) (symOne {v}) Tr.toSet := by
          change Tl.toSet ∪ _ = _; rw [hTl_set]
        have he_not_T : e ∉ T.toSet := by
          rw [hT_eq]; rintro (h1 | ⟨_, ⟨u, rfl, rfl⟩, _, -, rfl⟩)
          · exact heS h1
          · exact hvX (hJ_sub heJ u (mem_symConcat.mpr (Or.inl (by simp))))
        have hbig_r : (N ↾ symOn (insert v X) k).Indep (insert e T.toSet) := by
          refine restrict_indep_iff.mpr ⟨?_, insert_subset
            (symOn_mono (subset_insert v X) k (hJ_sub heJ)) hT_can.subset_symOn⟩
          rw [hT_eq, ← insert_union]
          exact hbig_ind
        exact he_not_T (hB_big.eq_of_subset_indep hbig_r (subset_insert e T.toSet) ▸
          mem_insert e T.toSet)

/-- If `N` satisfies `RRP`, `ZeroExtP`, and `ConingP` with respect to `M`, then `N` satisfies
`StrongRRP` with respect to `M`. -/
theorem StrongRRP.of_rrp_zeroExtP_coningP [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {N : Matroid (Sym V k)} {M : Matroid V} (hME : M.E = Set.univ) (hNE : N.E = Set.univ)
    (hRRP : RRP N M) (hZero : ZeroExtP N M hk) (hCon : ConingP N M hk) :
    StrongRRP N M := by
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  suffices h : ∀ n : ℕ, ∀ X : Set V, (Set.univ \ X).ncard = n →
      N.rk (symOn X k) = binomDiff X.ncard k (M.rk X) from
    fun X ↦ h (Set.univ \ X).ncard X rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hcard
    by_cases hXspan : M.Spanning X
    · obtain ⟨S, hS⟩ := IsCanonicalSubset.exists (M := M) hk (Set.toFinite X) (hME ▸ subset_univ _)
      have hB := isBase_of_isSpanning_of_rrp_zeroExtP hk hME hNE hRRP hZero hXspan hS
      have hrk : (N ↾ symOn X k).rank = N.rk (symOn X k) := by
        rw [← rk_ground, restrict_ground_eq, restrict_rk_eq N Subset.rfl]
      rw [← hrk, ← hB.ncard_eq_rank, hS.ncard_eq (Set.toFinite X)]
    · have hnot_cl : M.closure X ≠ M.E := fun heq ↦
        hXspan ((spanning_iff_closure_eq (hME ▸ subset_univ X)).mpr heq)
      obtain ⟨v, hvE, hv_ncl⟩ := Set.exists_of_ssubset
        (ssubset_of_subset_of_ne (M.closure_subset_ground X) hnot_cl)
      have hvX : v ∉ X := fun hmem ↦ hv_ncl (M.mem_closure_of_mem' hmem hvE)
      have hcard_lt : (Set.univ \ insert v X).ncard < n := by
        have heq : Set.univ \ insert v X = (Set.univ \ X) \ {v} := by
          ext x
          simp only [mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
          tauto
        have hv_mem : v ∈ Set.univ \ X := ⟨mem_univ v, hvX⟩
        have hstep := Set.ncard_sdiff_singleton_add_one hv_mem (Set.toFinite (Set.univ \ X))
        rw [heq]; omega
      have ih_XV := ih _ hcard_lt (insert v X) rfl
      obtain ⟨S, hS⟩ := IsCanonicalSubset.exists (M := M) hk (Set.toFinite X) (hME ▸ subset_univ _)
      have hSind : N.Indep S :=
        (hS.zeroExtReachable hk (Set.toFinite X)).indep hZero N.empty_indep
      have hrk_ge : binomDiff X.ncard k (M.rk X) ≤ N.rk (symOn X k) := by
        rw [← hS.ncard_eq (Set.toFinite X), ← hSind.rk_eq_ncard]
        exact N.rk_mono hS.subset_symOn
      let S₀ := symOn X k
      let C := symMul (Nat.add_sub_cancel' hk) (symOne {v})
        (symOn (insert v X) (k - 1))
      let R := symOn (insert v X) k
      have hR_eq : R = S₀ ∪ C := symOn_insert_eq_union hk v X
      have hdisj : Disjoint S₀ C := disjoint_symOn_insert_symMul hk hvX
      obtain ⟨I, hI⟩ := N.exists_isBasis S₀ (hNE ▸ subset_univ _)
      have hC_col : C ⊆ (N ↾ R).coloops := fun e he ↦ hCon X v ⟨hvE, hv_ncl⟩ e he
      have hI_r : (N ↾ R).Indep I :=
        restrict_indep_iff.mpr ⟨hI.indep, hI.subset.trans (hR_eq ▸ subset_union_left)⟩
      have hIC_r : (N ↾ R).Indep (I ∪ C) :=
        (union_indep_iff_indep_of_subset_coloops hC_col).mpr hI_r
      have hIC_ind : N.Indep (I ∪ C) := (restrict_indep_iff.mp hIC_r).1
      have hIC_disj : Disjoint I C := hdisj.mono_left hI.subset
      have hI_rk : N.rk S₀ = I.ncard := by
        rw [← N.rk_closure_eq S₀, ← hI.closure_eq_closure, N.rk_closure_eq, hI.indep.rk_eq_ncard]
      have hrkR_ge : N.rk S₀ + C.ncard ≤ N.rk R := by
        calc N.rk S₀ + C.ncard
            = I.ncard + C.ncard := by rw [hI_rk]
          _ = (I ∪ C).ncard :=
              (Set.ncard_union_eq hIC_disj (Set.toFinite I) (Set.toFinite C)).symm
          _ = N.rk (I ∪ C) := hIC_ind.rk_eq_ncard.symm
          _ ≤ N.rk R := N.rk_mono (union_subset (hI.subset.trans (hR_eq ▸ subset_union_left))
              (hR_eq ▸ subset_union_right))
      have hcardX : (insert v X).ncard = X.ncard + 1 :=
        Set.ncard_insert_of_notMem hvX (Set.toFinite X)
      have hrkM : M.rk (insert v X) = M.rk X + 1 :=
        rk_insert_eq_add_one_of_notMem_closure ⟨hvE, hv_ncl⟩
      have hC_card : C.ncard = (X.ncard + k - 1).choose (k - 1) := by
        rw [ncard_symMul_singleton_symOn hk v (insert v X), hcardX]
        congr 1; omega
      have hbin := binomDiff_add_coning hk (M.rk_le_ncard (Set.toFinite X))
      rw [hcardX, hrkM] at ih_XV
      dsimp only [R] at hrkR_ge
      rw [ih_XV, hC_card] at hrkR_ge
      dsimp only [S₀] at hrkR_ge
      omega

/-- If `N` satisfies `RRP`, `ZeroExtP`, and `ConingP` with respect to `M`, then `N` satisfies
`CBP` with respect to `M`. -/
theorem CBP.of_rrp_zeroExtP_coningP [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {N : Matroid (Sym V k)} {M : Matroid V} (hME : M.E = Set.univ) (hNE : N.E = Set.univ)
    (hRRP : RRP N M) (hZero : ZeroExtP N M hk) (hCon : ConingP N M hk) :
    CBP N M := by
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  have hSRRP := StrongRRP.of_rrp_zeroExtP_coningP hk hME hNE hRRP hZero hCon
  intro X T lf
  have hS_can : IsCanonicalSubset M k X T.toSet := T.toSet_isCanonicalSubset
  have hS_ind : N.Indep T.toSet :=
    (hS_can.zeroExtReachable hk (Set.toFinite X)).indep hZero N.empty_indep
  have hpre_sub : T.prefixWords lf ⊆ T.toSet := by
    rw [← T.prefixWords_rightmostLeaf]
    rintro e ⟨_, ⟨μ, rfl⟩, ⟨_, ⟨hμ, rfl⟩, he⟩⟩
    exact mem_iUnion₂.mpr ⟨μ, hμ.trans (T.le_rightmostLeaf lf), he⟩
  have hpre_ind : (N ↾ T.prefixDomain lf).Indep (T.prefixWords lf) :=
    restrict_indep_iff.mpr ⟨hS_ind.subset hpre_sub, T.prefixWords_subset_prefixDomain lf⟩
  by_contra hnotB
  rw [isBase_iff_maximal_indep, maximal_subset_iff] at hnotB
  push Not at hnotB
  obtain ⟨J, hJ_r, hpre_J, hJ_ne⟩ := hnotB hpre_ind
  have hJ_not : ¬ J ⊆ T.prefixWords lf := fun hsub ↦ hJ_ne (Subset.antisymm hpre_J hsub)
  obtain ⟨e, heJ, he_not_pre⟩ := Set.not_subset.mp hJ_not
  obtain ⟨hJ_ind, hJ_dom⟩ := restrict_indep_iff.mp hJ_r
  have he_ind : N.Indep (insert e (T.prefixWords lf)) :=
    hJ_ind.subset (insert_subset heJ hpre_J)
  have he_dom : insert e (T.prefixWords lf) ⊆ T.prefixDomain lf :=
    insert_subset (hJ_dom heJ) (T.prefixWords_subset_prefixDomain lf)
  have hreach := T.zeroExtReachable_prefix hk (Set.toFinite X) (T.le_rightmostLeaf lf) he_dom
  have hunion_eq : insert e (T.prefixWords lf) ∪
      (⋃ μ ∈ { μ : T.Leaf | lf < μ ∧ μ ≤ T.rightmostLeaf }, T.leafWords μ) =
      insert e T.toSet := by
    rw [insert_union, ← T.biUnion_leafWords_eq]
    congr 1
    ext x
    change x ∈ (⋃ μ ≤ lf, T.leafWords μ) ∪
      (⋃ μ ∈ { μ : T.Leaf | lf < μ ∧ μ ≤ T.rightmostLeaf }, T.leafWords μ) ↔
      x ∈ ⋃ μ : T.Leaf, T.leafWords μ
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (⟨μ, _, hx⟩ | ⟨μ, _, hx⟩) <;> exact ⟨μ, hx⟩
    · rintro ⟨μ, hx⟩
      rcases le_or_gt μ lf with hle | hgt
      · exact Or.inl ⟨μ, hle, hx⟩
      · exact Or.inr ⟨μ, ⟨hgt, T.le_rightmostLeaf μ⟩, hx⟩
  rw [hunion_eq] at hreach
  have hSe_ind : N.Indep (insert e T.toSet) := hreach.indep hZero he_ind
  have he_not_S : e ∉ T.toSet := by
    rw [← T.biUnion_leafWords_eq]
    rintro ⟨_, ⟨μ, rfl⟩, heμ⟩
    rcases le_or_gt μ lf with hle | hgt
    · exact he_not_pre (mem_iUnion₂.mpr ⟨μ, hle, heμ⟩)
    · obtain ⟨_, ⟨ν, rfl⟩, ⟨_, ⟨hν, rfl⟩, heν⟩⟩ := hJ_dom heJ
      exact (T.pairwise_disjoint_leafSupport (ne_of_lt (lt_of_le_of_lt hν hgt))).notMem_of_mem_left
        heν (T.leafWords_subset_leafSupport μ heμ)
  have he_X : e ∈ symOn X k := by
    have hsub : T.prefixDomain lf ⊆ symOn X k :=
      (T.prefixDomain_mono (T.le_rightmostLeaf lf)).trans T.prefixDomain_rightmostLeaf.subset
    exact hsub (hJ_dom heJ)
  have hrk_le : (insert e T.toSet).ncard ≤ N.rk (symOn X k) := by
    rw [← hSe_ind.rk_eq_ncard]
    exact N.rk_mono (insert_subset he_X hS_can.subset_symOn)
  rw [Set.ncard_insert_of_notMem he_not_S (Set.toFinite _), hSRRP X,
    hS_can.ncard_eq (Set.toFinite X)] at hrk_le
  omega

/-- If `N` satisfies `ExtP` and `RRP` with respect to `M`, then `N` satisfies `DualMultilinearity`
with respect to `M`. -/
theorem ExtP.dualMultilinearity_of_rrp [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {N : Matroid (Sym V k)} {M : Matroid V} (hME : M.E = Set.univ) (hNE : N.E = Set.univ)
    (hExt : ExtP N M hk) (hRRP : RRP N M) :
    DualMultilinearity N M hk := by
  classical
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  have _ : M.Finite := ⟨hME ▸ Set.finite_univ⟩
  have hCon : ConingP N M hk := hExt.coningP hk hNE
  have hWCon : WConingP N M hk := hExt.wConingP hk hME hNE
  have hZero : ZeroExtP N M hk := hExt.zeroExtP hME hNE
  have hCBP : CBP N M := CBP.of_rrp_zeroExtP_coningP hk hME hNE hRRP hZero hCon
  refine ⟨fun τ hτ ↦ ?_, fun τ v hv ↦ hWCon v hv τ⟩
  let g := symPrepend hk τ
  let E : Set (Sym V k) := (symSlice hk τ Set.univ)ᶜ
  have hground : ((N ／ E).comap g).E = M.E := by
    rw [hME, comap_ground_eq, contract_ground, hNE, ← compl_eq_univ_sdiff, compl_compl]
    ext v; simp [g]
  obtain ⟨B, hB⟩ := N.exists_isBasis E (hNE ▸ subset_univ _)
  refine ext_indep hground fun X _ ↦ ?_
  rw [comap_indep_iff, and_iff_left (symPrepend_injective hk τ).injOn, hB.contract_indep_iff]
  have hdisj_EX : ∀ A : Set V, Disjoint E (g '' A) := fun A ↦ by
    rw [Set.disjoint_left]; rintro e heE ⟨u, -, rfl⟩; exact heE ⟨u, trivial, rfl⟩
  rw [and_iff_left (hdisj_EX X)]
  constructor
  · intro hBX_ind
    by_contra hX_not_ind
    obtain ⟨I_X, hIX⟩ := M.exists_isBasis X (hME ▸ subset_univ X)
    obtain ⟨B_M, hBM, hIX_BM⟩ := hIX.indep.exists_isBase_superset
    have hIX_ssub : I_X ⊂ X := ssubset_of_subset_of_ne hIX.subset fun heq ↦
      hX_not_ind (heq ▸ hIX.indep)
    have hdisj_X_BM : Disjoint X (B_M \ I_X) := by
      rw [Set.disjoint_left]
      intro x hxX ⟨hxBM, hxIX⟩
      have hxcl : x ∈ M.closure (B_M \ {x}) := by
        have hsub : I_X ⊆ B_M \ {x} := fun w hw ↦ ⟨hIX_BM hw, fun hwx ↦ hxIX (hwx ▸ hw)⟩
        exact (M.closure_mono hsub) (hIX.subset_closure hxX)
      exact hBM.indep.notMem_closure_sdiff_of_mem hxBM hxcl
    let F : Finset V := (Set.toFinite (B_M \ I_X)).toFinset
    have haug : ∀ S : Finset V, S ⊆ F → N.Indep ((g '' (X ∪ (S : Set V))) ∪ B) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _; simpa using hBX_ind
      | @insert y S hyS ih =>
        intro hSF
        have hS_sub : S ⊆ F := Finset.Subset.trans (Finset.subset_insert y S) hSF
        have ihS : N.Indep ((g '' (X ∪ (S : Set V))) ∪ B) := ih hS_sub
        have hyF : y ∈ B_M \ I_X := (Set.toFinite (B_M \ I_X)).mem_toFinset.mp
          (hSF (Finset.mem_insert_self y S))
        have hlink_eq : symLinkOne hk τ ((g '' (X ∪ (S : Set V))) ∪ B) = X ∪ (S : Set V) := by
          ext u
          simp only [mem_symLinkOne, mem_union, mem_image]
          constructor
          · rintro (⟨w, hw, hgw⟩ | huB)
            · exact (symPrepend_injective hk τ hgw) ▸ hw
            · exact (hB.subset huB ⟨u, trivial, rfl⟩).elim
          · exact fun hu ↦ Or.inl ⟨u, hu, rfl⟩
        have hy_ncl : y ∈ M.E \ M.closure (symLinkOne hk τ ((g '' (X ∪ (S : Set V))) ∪ B)) := by
          refine ⟨hME ▸ trivial, ?_⟩
          rw [hlink_eq]
          intro hycl
          have hcl_X : M.closure (X ∪ (S : Set V)) = M.closure (I_X ∪ (S : Set V)) :=
            M.closure_union_congr_left hIX.closure_eq_closure.symm
          rw [hcl_X] at hycl
          have hsub_BM : I_X ∪ (S : Set V) ⊆ B_M \ {y} := by
            rintro w (hwI | hwS)
            · exact ⟨hIX_BM hwI, fun hwy ↦ hyF.2 (hwy ▸ hwI)⟩
            · have hwF : w ∈ B_M \ I_X :=
                (Set.toFinite (B_M \ I_X)).mem_toFinset.mp (hS_sub hwS)
              exact ⟨hwF.1, fun hwy ↦ hyS (hwy ▸ hwS)⟩
          exact hBM.indep.notMem_closure_sdiff_of_mem hyF.1 ((M.closure_mono hsub_BM) hycl)
        have hins := hExt _ τ y ihS hy_ncl
        have hset_eq : insert (g y) ((g '' (X ∪ (S : Set V))) ∪ B) =
            (g '' (X ∪ ((insert y S : Finset V) : Set V))) ∪ B := by
          rw [Finset.coe_insert, union_insert, image_insert_eq, insert_union]
        rwa [← hset_eq]
    have hY_ind : N.Indep ((g '' (X ∪ (B_M \ I_X))) ∪ B) := by
      have h := haug F Finset.Subset.rfl
      rwa [(Set.toFinite (B_M \ I_X)).coe_toFinset] at h
    let Y := X ∪ (B_M \ I_X)
    have hY_gt : M.rank < Y.ncard := by
      have hIX_lt : I_X.ncard < X.ncard := Set.ncard_lt_ncard hIX_ssub (Set.toFinite X)
      have hBM_card : B_M.ncard = I_X.ncard + (B_M \ I_X).ncard := by
        have h1 := Set.ncard_union_eq disjoint_sdiff_right (Set.toFinite I_X)
          (Set.toFinite (B_M \ I_X))
        rwa [union_sdiff_cancel hIX_BM] at h1
      have hY_card : Y.ncard = X.ncard + (B_M \ I_X).ncard :=
        Set.ncard_union_eq hdisj_X_BM (Set.toFinite X) (Set.toFinite _)
      have hBM_rk : B_M.ncard = M.rank := hBM.ncard_eq_rank
      omega
    have hcol_none : ∀ u ∈ τ, ¬ M.IsColoop u := fun u hu ↦ (hτ u hu).2
    have hBM_rest : (M ↾ Set.univ).IsBase B_M := by rwa [← hME, restrict_ground_eq_self]
    let T₀ := rightSpineTree hME hBM_rest hk τ hcol_none
    have hsupp₀ := rightSpineTree_leafSupport hME hBM_rest hk τ hcol_none
    have hwords₀ := rightSpineTree_leafWords hME hBM_rest hk τ hcol_none
    have hS_base : N.IsBase T₀.toSet := by
      have h := hCBP.wcbp Set.univ T₀.toSet T₀.toSet_isCanonicalSubset
      rwa [symOn_univ, ← hNE, restrict_ground_eq_self] at h
    let B' := T₀.toSet \ symSlice hk τ B_M
    have hB'_sub_E : B' ⊆ E := by
      intro e ⟨heT, he_not⟩
      rw [← T₀.biUnion_leafWords_eq] at heT
      obtain ⟨_, ⟨lf, rfl⟩, helf⟩ := heT
      have hlf_ne : lf ≠ T₀.rightmostLeaf := fun heq ↦
        he_not (hwords₀ ▸ heq ▸ helf)
      intro he_slice
      exact (T₀.pairwise_disjoint_leafSupport hlf_ne).notMem_of_mem_left
        (T₀.leafWords_subset_leafSupport lf helf) (hsupp₀.symm ▸ he_slice)
    have hB'_ind : N.Indep B' := hS_base.indep.subset sdiff_subset
    have hB_rk : N.rk E = B.ncard := by
      rw [← N.rk_closure_eq E, ← hB.closure_eq_closure, N.rk_closure_eq, hB.indep.rk_eq_ncard]
    have hB'_le_B : B'.ncard ≤ B.ncard := by
      rw [← hB'_ind.rk_eq_ncard, ← hB_rk]
      exact N.rk_mono hB'_sub_E
    have hslice_sub : symSlice hk τ B_M ⊆ T₀.toSet := by
      rw [← hwords₀, ← T₀.biUnion_leafWords_eq]
      exact subset_iUnion _ T₀.rightmostLeaf
    have hT_card : T₀.toSet.ncard = B'.ncard + M.rank := by
      have h1 := Set.ncard_union_eq disjoint_sdiff_left (Set.toFinite B')
        (Set.toFinite (symSlice hk τ B_M))
      rw [sdiff_union_of_subset hslice_sub] at h1
      have h2 : (symSlice hk τ B_M).ncard = M.rank := by
        rw [symSlice_def, Set.ncard_image_of_injective _ (symPrepend_injective hk τ),
          hBM.ncard_eq_rank]
      rw [h1, h2]
    have hBY_card : ((g '' Y) ∪ B).ncard = Y.ncard + B.ncard := by
      have hdisj_YB : Disjoint (g '' Y) B := (hdisj_EX Y).symm.mono_right hB.subset
      rw [Set.ncard_union_eq hdisj_YB (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (symPrepend_injective hk τ)]
    have hBY_le : ((g '' Y) ∪ B).ncard ≤ T₀.toSet.ncard := by
      rw [← hY_ind.rk_eq_ncard, hS_base.ncard_eq_rank]
      exact N.rk_le_rank _
    omega
  · intro hX_ind
    have hlink_B : symLinkOne hk τ B = ∅ := by
      rw [symLinkOne_eq_empty_iff hk, Set.disjoint_left]
      exact fun e heB heS ↦ hB.subset heB heS
    exact union_comm B (g '' X) ▸ hZero X B τ hX_ind hB.indep hlink_B

end ConverseAndExtension

end Papers.arxiv_2607_06228
