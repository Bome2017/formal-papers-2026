module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Li, Yangjing Long, "An Explicit
   $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters",
   arXiv:2606.06905, https://arxiv.org/abs/2606.06905. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06905.ConflictPacking
public import Papers.arxiv_2606_06905.ShortTransition

/-!
# Logarithmic Linked Transition Quartet Certificate

This module formalizes the transition quartet certificate `Q_tr` from Section 4 of Peng Li and
Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with
$r$-State Characters* (`arXiv:2606.06905`, 2026-06-05 manuscript), using standard Lean axioms:

1. **Pendant and guide leaves**:
   `primaryPendantLeaf` chooses an adjacent terminal taxon at any internal vertex of internal
   degree `< 3`, and `guideLeaf` follows a rotational transition walk on `T.internalTree` (or
   stops immediately at a pendant neighbor) to assign a leaf in the corresponding split branch.
2. **Transition quartet certificate (`lem:transition-linked`)**:
   `transitionCertificate` builds `q_e = g(b_1) g(b_2) | g(b_3) g(b_4)` for each internal edge
   `e = uv`, and `transitionCertificate_isLinked` proves that it is a linked edge-quartet
   certificate (`IsLinkedQuartetCertificate`).
3. **Support, load, and routing width (`lem:transition-width`)**:
   `transitionCertificate_maxSupportCard_le` ($\sigma(Q_{\mathrm{tr}}) \le 4L$),
   `transitionCertificate_maxLoadCard_le` ($\lambda(Q_{\mathrm{tr}}) \le 4L \le 4L + 4$),
   `transitionCertificate_routingWidth_le`, and `exists_linkedCertificate_routingWidth_le`
   establishing existence of a linked quartet certificate with routing width at most
   `16 * Nat.clog 2 (Fintype.card X - 1) + 4` whenever `3 ≤ Fintype.card X`.

## Main declarations

* `Papers.arxiv_2606_06905.primaryPendantLeaf`,
  `Papers.arxiv_2606_06905.primaryPendantLeaf_adj`,
  `Papers.arxiv_2606_06905.guideLeaf`,
  `Papers.arxiv_2606_06905.guideLeaf_leaf`,
  `Papers.arxiv_2606_06905.guideLeaf_internal`,
  `Papers.arxiv_2606_06905.guideLeaf_mem_splitSide`.
* `Papers.arxiv_2606_06905.transitionCertificate`,
  `Papers.arxiv_2606_06905.transitionCertificate_eq_ofFour`,
  `Papers.arxiv_2606_06905.transitionCertificate_toSym2_eq`,
  `Papers.arxiv_2606_06905.transitionCertificate_isLinked`.
* `Papers.arxiv_2606_06905.transitionCertificate_maxSupportCard_le`,
  `Papers.arxiv_2606_06905.transitionCertificate_maxLoadCard_le`,
  `Papers.arxiv_2606_06905.transitionCertificate_routingWidth_le`,
  `Papers.arxiv_2606_06905.exists_linkedCertificate_routingWidth_le`.

## Source correspondence

* `2026-06-05_v39_SIAMDM_orlogr_article.tex`:
  * Construction of $g(b)$ and $\mathcal{Q}_{\mathrm{tr}}$ (lines 219–225):
    `primaryPendantLeaf`, `guideLeaf`, `transitionCertificate`.
  * `\label{lem:transition-linked}` (lines 227–235): `transitionCertificate_isLinked`.
  * `\label{lem:transition-width}` (lines 237–263):
    `transitionCertificate_maxSupportCard_le`, `transitionCertificate_maxLoadCard_le`,
    `transitionCertificate_routingWidth_le`, `exists_linkedCertificate_routingWidth_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06905

open SimpleGraph

/-! ### 1. Pendant Choices and Guide Leaves -/

section GuideLeaves

variable {V X : Type*}

private lemma isTree_internalTree_of_nonempty {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (hne : Nonempty T.internalVertices) :
    T.internalTree.IsTree := by
  refine ⟨⟨?_⟩, hT.isTree.isAcyclic.induce _⟩
  exact hT.isTree.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ by
    rw [mem_internalVertices_iff, not_not] at hv
    exact hv.subsingleton_neighborSet

private lemma finite_internalVertices [Finite V] (T : SimpleGraph V) :
    Finite T.internalVertices :=
  Subtype.finite

private lemma finite_internalEdgeSet_local [Finite V] (T : SimpleGraph V) :
    Finite T.internalEdgeSet := by
  have : Finite (Sym2 V) :=
    Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2)) Sym2.mk_surjective
  exact Subtype.finite

/-- Chosen terminal leaf adjacent to an internal vertex `v` of degree `< 3` in
`T.internalTree`. -/
noncomputable def primaryPendantLeaf {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (v : T.internalVertices)
    (hv : (T.internalTree.neighborSet v).ncard < 3) : X :=
  Classical.choose (hT.exists_adj_leaf_of_internalTree_lt hv)

/-- Definitional characterization of `primaryPendantLeaf`. -/
theorem primaryPendantLeaf_def {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (v : T.internalVertices)
    (hv : (T.internalTree.neighborSet v).ncard < 3) :
    primaryPendantLeaf hT v hv =
      Classical.choose (hT.exists_adj_leaf_of_internalTree_lt hv) := by
  rfl

/-- The chosen `primaryPendantLeaf` is adjacent to `v.1` in `T`. -/
theorem primaryPendantLeaf_adj {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (v : T.internalVertices)
    (hv : (T.internalTree.neighborSet v).ncard < 3) :
    T.Adj v.1 (leaf (primaryPendantLeaf hT v hv)) :=
  Classical.choose_spec (hT.exists_adj_leaf_of_internalTree_lt hv)

/-- Proof-irrelevance congruence for `primaryPendantLeaf`. -/
theorem primaryPendantLeaf_congr {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) {v₁ v₂ : T.internalVertices} (heq : v₁ = v₂)
    (hv₁ : (T.internalTree.neighborSet v₁).ncard < 3)
    (hv₂ : (T.internalTree.neighborSet v₂).ncard < 3) :
    primaryPendantLeaf hT v₁ hv₁ = primaryPendantLeaf hT v₂ hv₂ := by
  subst heq
  rfl

/-- When an internal vertex `v` has a unique adjacent labeled leaf `x`, `primaryPendantLeaf`
returns `x`. -/
theorem primaryPendantLeaf_eq_of_unique {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (v : T.internalVertices)
    (hv : (T.internalTree.neighborSet v).ncard < 3) {x : X}
    (huniq : ∀ y : X, T.Adj v.1 (leaf y) → y = x) :
    primaryPendantLeaf hT v hv = x :=
  huniq _ (primaryPendantLeaf_adj hT v hv)

/-- The guide leaf `g(b)` reached along a branch `(u, z)` leaving an internal vertex `u` in `T`:
returns `x` immediately when `z = leaf x`, and follows `transitionEndpoint` in `T.internalTree`
to a `primaryPendantLeaf` when `z` is internal. -/
noncomputable def guideLeaf [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) (z : V) (huz : T.Adj u.1 z) : X := by
  classical
  exact if hz : T.IsTerminalVertex z then
    Classical.choose ((hT.isTerminalVertex_iff_mem_range z).mp hz)
  else
    let w : T.internalVertices := ⟨z, hz⟩
    let huw : T.internalTree.Adj u w := huz
    have hH : T.internalTree.IsTree := isTree_internalTree_of_nonempty hT ⟨u⟩
    have hfin : Finite T.internalVertices := finite_internalVertices T
    have hv : (T.internalTree.neighborSet (transitionEndpoint T.internalTree σ huw)).ncard < 3 :=
      ncard_neighborSet_transitionEndpoint_lt_three σ huw hH
        hT.ncard_internalTree_neighborSet_le
    primaryPendantLeaf hT (transitionEndpoint T.internalTree σ huw) hv

/-- Evaluation of `guideLeaf` on a pendant leaf branch `z = leaf x`. -/
@[simp]
theorem guideLeaf_leaf [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) (x : X) (hux : T.Adj u.1 (leaf x)) :
    guideLeaf hT σ u (leaf x) hux = x := by
  classical
  dsimp only [guideLeaf]
  split_ifs with hz
  · exact leaf.injective (Classical.choose_spec
      ((hT.isTerminalVertex_iff_mem_range (leaf x)).mp hz))
  · exact (hz (hT.isTerminalVertex_leaf x)).elim

/-- Evaluation of `guideLeaf` on an internal branch `z = w.1`. -/
theorem guideLeaf_internal [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {u w : T.internalVertices} (huw : T.Adj u.1 w.1)
    (hv : (T.internalTree.neighborSet
      (transitionEndpoint T.internalTree σ (show T.internalTree.Adj u w from huw))).ncard < 3) :
    guideLeaf hT σ u w.1 huw =
      primaryPendantLeaf hT
        (transitionEndpoint T.internalTree σ (show T.internalTree.Adj u w from huw)) hv := by
  classical
  dsimp only [guideLeaf]
  split_ifs with hz
  · exact (w.2 hz).elim
  · rfl

private lemma guideLeaf_congr_right [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) {z₁ z₂ : V} (hz : z₁ = z₂)
    (h₁ : T.Adj u.1 z₁) (h₂ : T.Adj u.1 z₂) :
    guideLeaf hT σ u z₁ h₁ = guideLeaf hT σ u z₂ h₂ := by
  subst hz
  rfl

/-- Transition step preservation for `guideLeaf`: if `transitionNext` sends `(u, w)` to `some y`,
then `guideLeaf hT σ u w.1` equals `guideLeaf hT σ w y.1`. -/
theorem guideLeaf_internal_of_some [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {u w y : T.internalVertices} (huw : T.Adj u.1 w.1)
    (hsome : transitionNext T.internalTree σ u w = some y) (hwy : T.Adj w.1 y.1) :
    guideLeaf hT σ u w.1 huw = guideLeaf hT σ w y.1 hwy := by
  have hH : T.internalTree.IsTree := isTree_internalTree_of_nonempty hT ⟨u⟩
  have hfin : Finite T.internalVertices := finite_internalVertices T
  have huw_H : T.internalTree.Adj u w := huw
  have hwy_H : T.internalTree.Adj w y := hwy
  have hv1 : (T.internalTree.neighborSet (transitionEndpoint T.internalTree σ huw_H)).ncard < 3 :=
    ncard_neighborSet_transitionEndpoint_lt_three σ huw_H hH hT.ncard_internalTree_neighborSet_le
  have hv2 : (T.internalTree.neighborSet (transitionEndpoint T.internalTree σ hwy_H)).ncard < 3 :=
    ncard_neighborSet_transitionEndpoint_lt_three σ hwy_H hH hT.ncard_internalTree_neighborSet_le
  rw [guideLeaf_internal hT σ huw hv1, guideLeaf_internal hT σ hwy hv2]
  exact primaryPendantLeaf_congr hT (transitionEndpoint_of_some σ huw_H hH hsome hwy_H) hv1 hv2

/-- Stopping case for `guideLeaf`: if `transitionNext` at `(u, w)` returns `none`, then
`guideLeaf hT σ u w.1` equals `primaryPendantLeaf hT w`. -/
theorem guideLeaf_internal_of_none [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {u w : T.internalVertices} (huw : T.Adj u.1 w.1)
    (hnone : transitionNext T.internalTree σ u w = none)
    (hw_lt : (T.internalTree.neighborSet w).ncard < 3) :
    guideLeaf hT σ u w.1 huw = primaryPendantLeaf hT w hw_lt := by
  have hH : T.internalTree.IsTree := isTree_internalTree_of_nonempty hT ⟨u⟩
  have hfin : Finite T.internalVertices := finite_internalVertices T
  have huw_H : T.internalTree.Adj u w := huw
  have hv1 : (T.internalTree.neighborSet (transitionEndpoint T.internalTree σ huw_H)).ncard < 3 :=
    ncard_neighborSet_transitionEndpoint_lt_three σ huw_H hH hT.ncard_internalTree_neighborSet_le
  rw [guideLeaf_internal hT σ huw hv1]
  exact primaryPendantLeaf_congr hT (transitionEndpoint_of_none σ huw_H hH hnone) hv1 hw_lt

/-- The leaf chosen by `guideLeaf hT σ u z huz` lies strictly in the `z`-side split branch of
`s(u.1, z)`. -/
theorem guideLeaf_mem_splitSide [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) (z : V) (huz : T.Adj u.1 z) :
    leaf (guideLeaf hT σ u z huz) ∈ hT.isTree.splitSide z u.1 := by
  classical
  dsimp only [guideLeaf]
  split_ifs with hz
  · have hleaf : leaf (Classical.choose ((hT.isTerminalVertex_iff_mem_range z).mp hz)) = z :=
      Classical.choose_spec ((hT.isTerminalVertex_iff_mem_range z).mp hz)
    rw [hleaf]
    exact hT.isTree.self_mem_splitSide z u.1
  · set w : T.internalVertices := ⟨z, hz⟩
    set huw : T.internalTree.Adj u w := huz
    have hH : T.internalTree.IsTree := isTree_internalTree_of_nonempty hT ⟨u⟩
    have hfin : Finite T.internalVertices := finite_internalVertices T
    set v_end := transitionEndpoint T.internalTree σ huw
    have hv : (T.internalTree.neighborSet v_end).ncard < 3 :=
      ncard_neighborSet_transitionEndpoint_lt_three σ huw hH hT.ncard_internalTree_neighborSet_le
    set x := primaryPendantLeaf hT v_end hv
    have hx_adj : T.Adj v_end.1 (leaf x) := primaryPendantLeaf_adj hT v_end hv
    let ι : T.internalTree →g T := ⟨Subtype.val, fun h ↦ h⟩
    let tail_H : T.internalTree.Walk w v_end := hH.uniquePath w v_end
    let tail_T : T.Walk w.1 v_end.1 := tail_H.map ι
    let full_T : T.Walk w.1 (leaf x) := tail_T.concat hx_adj
    have hu_not_H : u ∉ tail_H.support :=
      fst_notMem_support_uniquePath_snd_transitionEndpoint σ huw hH
    have hu_not_tail : u.1 ∉ tail_T.support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨y, hy, hyu⟩
      exact hu_not_H (Subtype.ext hyu ▸ hy)
    have hu_ne_leaf : u.1 ≠ leaf x := fun h ↦ u.2 (h ▸ hT.isTerminalVertex_leaf x)
    have hu_not_full : u.1 ∉ full_T.support := by
      simp only [full_T, Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact hu_not_tail h
      · exact hu_ne_leaf h
    have hedge_not : s(w.1, u.1) ∉ full_T.edges := fun he ↦
      hu_not_full (Walk.snd_mem_support_of_mem_edges full_T he)
    have hreach : (T.deleteEdges {s(w.1, u.1)}).Reachable w.1 (leaf x) :=
      ⟨full_T.toDeleteEdges {s(w.1, u.1)} fun e he heq ↦
        hedge_not ((Set.mem_singleton_iff.mp heq) ▸ he)⟩
    exact (hT.isTree.reachable_deleteEdges_singleton_iff_mem_splitSide huz.symm (leaf x)).1.mp
      hreach

private lemma exists_two_other_neighbors {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (u : T.internalVertices) {v : V} (huv : T.Adj u.1 v) :
    ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ v ≠ z₁ ∧ v ≠ z₂ ∧ T.Adj u.1 z₁ ∧ T.Adj u.1 z₂ ∧
      T.neighborSet u.1 = {v, z₁, z₂} := by
  classical
  have h3 : (T.neighborSet u.1).ncard = 3 :=
    hT.ncard_neighborSet_eq_three_of_not_terminal u.1 u.2
  have hfin : (T.neighborSet u.1).Finite := Set.finite_of_ncard_ne_zero (by omega)
  let F : Finset V := hfin.toFinset
  have hF_card : F.card = 3 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, h3]
  have hvF : v ∈ F := (Set.Finite.mem_toFinset hfin).mpr huv
  have herase_card : (F.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hvF, hF_card]
  obtain ⟨z₁, z₂, hz₁₂, hpair⟩ := Finset.card_eq_two.mp herase_card
  have hz₁F : z₁ ∈ F.erase v := hpair ▸ Finset.mem_insert_self z₁ {z₂}
  have hz₂F : z₂ ∈ F.erase v := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
  have hv₁ : v ≠ z₁ := (Finset.ne_of_mem_erase hz₁F).symm
  have hv₂ : v ≠ z₂ := (Finset.ne_of_mem_erase hz₂F).symm
  have huz₁ : T.Adj u.1 z₁ := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_of_mem_erase hz₁F)
  have huz₂ : T.Adj u.1 z₂ := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_of_mem_erase hz₂F)
  have hset : T.neighborSet u.1 = {v, z₁, z₂} := by
    have hF_eq : F = {v, z₁, z₂} := by rw [← Finset.insert_erase hvF, hpair]
    have hcoe := congrArg (fun s : Finset V ↦ (s : Set V)) hF_eq
    simpa [F, Set.Finite.coe_toFinset] using hcoe
  exact ⟨z₁, z₂, hz₁₂, hv₁, hv₂, huz₁, huz₂, hset⟩

private lemma neighborSet_eq_triple_of_two_other {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (u : T.internalVertices) {v z₁ z₂ : V}
    (huv : T.Adj u.1 v) (hz₁₂ : z₁ ≠ z₂) (hv₁ : v ≠ z₁) (hv₂ : v ≠ z₂)
    (huz₁ : T.Adj u.1 z₁) (huz₂ : T.Adj u.1 z₂) :
    T.neighborSet u.1 = {v, z₁, z₂} := by
  have h3 : (T.neighborSet u.1).ncard = 3 :=
    hT.ncard_neighborSet_eq_three_of_not_terminal u.1 u.2
  have hfin : (T.neighborSet u.1).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hsub : ({v, z₁, z₂} : Set V) ⊆ T.neighborSet u.1 := fun w hw ↦ by
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({v, z₁, z₂} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hv₁, hv₂]), Set.ncard_pair hz₁₂]
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm

private lemma exists_third_neighbor {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (v : T.internalVertices) {u w : V}
    (hvu : T.Adj v.1 u) (hvw : T.Adj v.1 w) (huw : u ≠ w) :
    ∃ h : V, u ≠ h ∧ h ≠ w ∧ T.Adj v.1 h ∧ T.neighborSet v.1 = {u, h, w} := by
  obtain ⟨z₁, z₂, hz₁₂, hu₁, hu₂, hvz₁, hvz₂, hN⟩ := exists_two_other_neighbors hT v hvu
  have hwN : w ∈ ({u, z₁, z₂} : Set V) := hN ▸ hvw
  rcases hwN with rfl | rfl | rfl
  · exact (huw rfl).elim
  · refine ⟨z₂, hu₂, hz₁₂.symm, hvz₂, ?_⟩
    rw [hN]
    ext x
    simp [or_comm]
  · exact ⟨z₁, hu₁, hz₁₂, hvz₁, hN⟩

private lemma guideLeaf_pair_distinct_and_mem_splitSide [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) {v z₁ z₂ : V} (huv : T.Adj u.1 v)
    (hz₁₂ : z₁ ≠ z₂) (hv₁ : v ≠ z₁) (hv₂ : v ≠ z₂)
    (hz₁ : T.Adj u.1 z₁) (hz₂ : T.Adj u.1 z₂) :
    guideLeaf hT σ u z₁ hz₁ ≠ guideLeaf hT σ u z₂ hz₂ ∧
      leaf (guideLeaf hT σ u z₁ hz₁) ∈ hT.isTree.splitSide u.1 v ∧
      leaf (guideLeaf hT σ u z₂ hz₂) ∈ hT.isTree.splitSide u.1 v := by
  have hN := neighborSet_eq_triple_of_two_other hT u huv hz₁₂ hv₁ hv₂ hz₁ hz₂
  have hpart := hT.isTree.splitSide_three_partition huv hz₁ hz₂ hv₁ hv₂ hz₁₂ hN
  have hg₁ : leaf (guideLeaf hT σ u z₁ hz₁) ∈ hT.isTree.splitSide z₁ u.1 :=
    guideLeaf_mem_splitSide hT σ u z₁ hz₁
  have hg₂ : leaf (guideLeaf hT σ u z₂ hz₂) ∈ hT.isTree.splitSide z₂ u.1 :=
    guideLeaf_mem_splitSide hT σ u z₂ hz₂
  have hne : guideLeaf hT σ u z₁ hz₁ ≠ guideLeaf hT σ u z₂ hz₂ := fun heq ↦
    Set.disjoint_left.mp hpart.2.2.1 hg₁ (heq ▸ hg₂)
  have hm₁ : leaf (guideLeaf hT σ u z₁ hz₁) ∈ hT.isTree.splitSide u.1 v := by
    rw [hpart.2.2.2.1]
    exact Or.inr (Or.inl hg₁)
  have hm₂ : leaf (guideLeaf hT σ u z₂ hz₂) ∈ hT.isTree.splitSide u.1 v := by
    rw [hpart.2.2.2.1]
    exact Or.inr (Or.inr hg₂)
  exact ⟨hne, hm₁, hm₂⟩

end GuideLeaves

/-! ### 2. The Transition Certificate `Q_tr` and Linkedness (`lem:transition-linked`) -/

section TransitionCert

variable {V X : Type*}

private noncomputable def branchPair [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) {v : V} (huv : T.Adj u.1 v) : Sym2 X :=
  let h := exists_two_other_neighbors hT u huv
  let z₁ := Classical.choose h
  let h₁ := Classical.choose_spec h
  let z₂ := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  s(guideLeaf hT σ u z₁ h₂.2.2.2.1, guideLeaf hT σ u z₂ h₂.2.2.2.2.1)

private lemma branchPair_eq [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) {v z₁ z₂ : V} (huv : T.Adj u.1 v)
    (hz₁₂ : z₁ ≠ z₂) (hv₁ : v ≠ z₁) (hv₂ : v ≠ z₂)
    (hz₁ : T.Adj u.1 z₁) (hz₂ : T.Adj u.1 z₂) :
    branchPair hT σ u huv = s(guideLeaf hT σ u z₁ hz₁, guideLeaf hT σ u z₂ hz₂) := by
  dsimp only [branchPair]
  set h := exists_two_other_neighbors hT u huv
  set a₁ := Classical.choose h
  set h₁ := Classical.choose_spec h
  set a₂ := Classical.choose h₁
  set h₂ := Classical.choose_spec h₁
  have hN1 : T.neighborSet u.1 = {v, a₁, a₂} := h₂.2.2.2.2.2
  have hz₁_mem : z₁ ∈ ({v, a₁, a₂} : Set V) := by rw [← hN1]; exact hz₁
  have hz₂_mem : z₂ ∈ ({v, a₁, a₂} : Set V) := by rw [← hN1]; exact hz₂
  rcases hz₁_mem with rfl | rfl | rfl
  · exact (hv₁ rfl).elim
  · rcases hz₂_mem with rfl | rfl | rfl
    · exact (hv₂ rfl).elim
    · exact (hz₁₂ rfl).elim
    · rfl
  · rcases hz₂_mem with rfl | rfl | rfl
    · exact (hv₂ rfl).elim
    · rw [Sym2.eq_swap]
    · exact (hz₁₂ rfl).elim

private lemma branchPair_not_isDiag_and_disjoint [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {u v : T.internalVertices} (huv : T.Adj u.1 v.1) :
    ¬(branchPair hT σ u huv).IsDiag ∧
      ¬(branchPair hT σ v huv.symm).IsDiag ∧
      ∀ x : X, x ∈ branchPair hT σ u huv → x ∉ branchPair hT σ v huv.symm := by
  obtain ⟨z₁, z₂, hz₁₂, hv₁, hv₂, hz₁, hz₂, _⟩ := exists_two_other_neighbors hT u huv
  obtain ⟨w₁, w₂, hw₁₂, hu₁, hu₂, hw₁, hw₂, _⟩ := exists_two_other_neighbors hT v huv.symm
  have gz := guideLeaf_pair_distinct_and_mem_splitSide hT σ u huv hz₁₂ hv₁ hv₂ hz₁ hz₂
  have gw := guideLeaf_pair_distinct_and_mem_splitSide hT σ v huv.symm hw₁₂ hu₁ hu₂ hw₁ hw₂
  rw [branchPair_eq hT σ u huv hz₁₂ hv₁ hv₂ hz₁ hz₂,
    branchPair_eq hT σ v huv.symm hw₁₂ hu₁ hu₂ hw₁ hw₂,
    Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff]
  refine ⟨gz.1, gw.1, fun x hx₁ hx₂ ↦ ?_⟩
  have hx_u : leaf x ∈ hT.isTree.splitSide u.1 v.1 := by
    rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
    · exact gz.2.1
    · exact gz.2.2
  have hx_v : leaf x ∈ hT.isTree.splitSide v.1 u.1 := by
    rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
    · exact gw.2.1
    · exact gw.2.2
  exact Set.disjoint_left.mp (hT.isTree.disjoint_splitSide huv) hx_u hx_v

private lemma endpoints_of_internalEdge {T : SimpleGraph V} (e : T.internalEdgeSet) :
    ∃ (u v : T.internalVertices), T.Adj u.1 v.1 ∧ e.1 = s(u.1, v.1) := by
  let u₀ := e.1.out.1
  let v₀ := e.1.out.2
  have heq : e.1 = s(u₀, v₀) := e.1.out_eq.symm
  have hu₀ : u₀ ∈ T.internalVertices := e.2.2 u₀ (heq ▸ Sym2.mem_mk_left u₀ v₀)
  have hv₀ : v₀ ∈ T.internalVertices := e.2.2 v₀ (heq ▸ Sym2.mem_mk_right u₀ v₀)
  have hadj : T.Adj u₀ v₀ := by
    have := e.2.1
    rwa [heq, mem_edgeSet] at this
  exact ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hadj, heq⟩

/-- The logarithmic transition quartet certificate `Q_tr` (`transitionCertificate`), assigning to
each internal edge `e = uv` the quartet `g(b₁) g(b₂) | g(b₃) g(b₄)` formed by the four guide
leaves on the side branches leaving `u` and `v`. -/
noncomputable def transitionCertificate [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (e : T.internalEdgeSet) : Quartet X :=
  let h := endpoints_of_internalEdge e
  let u := Classical.choose h
  let h₁ := Classical.choose_spec h
  let v := Classical.choose h₁
  let huv : T.Adj u.1 v.1 := (Classical.choose_spec h₁).1
  have hprop := branchPair_not_isDiag_and_disjoint hT σ huv
  { toSym2 := s(branchPair hT σ u huv, branchPair hT σ v huv.symm)
    not_isDiag_mem := fun p hp ↦ by
      rcases Sym2.mem_iff.mp hp with rfl | rfl
      · exact hprop.1
      · exact hprop.2.1
    disjoint_sides := fun p₁ p₂ hq x hx₁ hx₂ ↦ by
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hprop.2.2 x hx₁ hx₂
      · exact hprop.2.2 x hx₂ hx₁ }

private lemma transitionCertificate_toSym2_endpoints [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {e : T.internalEdgeSet} {u v : T.internalVertices} (huv : T.Adj u.1 v.1)
    (he : e.1 = s(u.1, v.1)) :
    (transitionCertificate hT σ e).toSym2 =
      s(branchPair hT σ u huv, branchPair hT σ v huv.symm) := by
  dsimp only [transitionCertificate]
  set h := endpoints_of_internalEdge e
  set u₀ := Classical.choose h
  set h₁ := Classical.choose_spec h
  set v₀ := Classical.choose h₁
  have he₀ : e.1 = s(u₀.1, v₀.1) := (Classical.choose_spec h₁).2
  have hsym : s(u₀.1, v₀.1) = s(u.1, v.1) := he₀.symm.trans he
  rcases Sym2.eq_iff.mp hsym with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
  · obtain rfl : u₀ = u := Subtype.ext hu_eq
    obtain rfl : v₀ = v := Subtype.ext hv_eq
    rfl
  · obtain rfl : u₀ = v := Subtype.ext hu_eq
    obtain rfl : v₀ = u := Subtype.ext hv_eq
    rw [Sym2.eq_swap]

/-- Symmetric `Quartet.ofFour` evaluation of `transitionCertificate` for any orientation `(u, v)`
of `e` and any ordering of the two side neighbors `(z₁, z₂)` at `u` and `(w₁, w₂)` at `v`. -/
theorem transitionCertificate_eq_ofFour [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {e : T.internalEdgeSet} {u v : T.internalVertices} (huv : T.Adj u.1 v.1)
    (he : e.1 = s(u.1, v.1)) {z₁ z₂ w₁ w₂ : V}
    (hz₁₂ : z₁ ≠ z₂) (hv₁ : v.1 ≠ z₁) (hv₂ : v.1 ≠ z₂) (hz₁ : T.Adj u.1 z₁) (hz₂ : T.Adj u.1 z₂)
    (hw₁₂ : w₁ ≠ w₂) (hu₁ : u.1 ≠ w₁) (hu₂ : u.1 ≠ w₂) (hw₁ : T.Adj v.1 w₁) (hw₂ : T.Adj v.1 w₂) :
    let a₁ := guideLeaf hT σ u z₁ hz₁
    let a₂ := guideLeaf hT σ u z₂ hz₂
    let b₁ := guideLeaf hT σ v w₁ hw₁
    let b₂ := guideLeaf hT σ v w₂ hw₂
    ∃ (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂)
      (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂),
      transitionCertificate hT σ e = Quartet.ofFour a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22 ∧
        leaf a₁ ∈ hT.isTree.splitSide u.1 v.1 ∧ leaf a₂ ∈ hT.isTree.splitSide u.1 v.1 ∧
        leaf b₁ ∈ hT.isTree.splitSide v.1 u.1 ∧ leaf b₂ ∈ hT.isTree.splitSide v.1 u.1 := by
  have gz := guideLeaf_pair_distinct_and_mem_splitSide hT σ u huv hz₁₂ hv₁ hv₂ hz₁ hz₂
  have gw := guideLeaf_pair_distinct_and_mem_splitSide hT σ v huv.symm hw₁₂ hu₁ hu₂ hw₁ hw₂
  have hdisj := hT.isTree.disjoint_splitSide huv
  have h11 : guideLeaf hT σ u z₁ hz₁ ≠ guideLeaf hT σ v w₁ hw₁ := fun hq ↦
    Set.disjoint_left.mp hdisj gz.2.1 (hq ▸ gw.2.1)
  have h12 : guideLeaf hT σ u z₁ hz₁ ≠ guideLeaf hT σ v w₂ hw₂ := fun hq ↦
    Set.disjoint_left.mp hdisj gz.2.1 (hq ▸ gw.2.2)
  have h21 : guideLeaf hT σ u z₂ hz₂ ≠ guideLeaf hT σ v w₁ hw₁ := fun hq ↦
    Set.disjoint_left.mp hdisj gz.2.2 (hq ▸ gw.2.1)
  have h22 : guideLeaf hT σ u z₂ hz₂ ≠ guideLeaf hT σ v w₂ hw₂ := fun hq ↦
    Set.disjoint_left.mp hdisj gz.2.2 (hq ▸ gw.2.2)
  refine ⟨gz.1, gw.1, h11, h12, h21, h22, ?_, gz.2.1, gz.2.2, gw.2.1, gw.2.2⟩
  ext1
  rw [transitionCertificate_toSym2_endpoints hT σ huv he, Quartet.toSym2_ofFour,
    branchPair_eq hT σ u huv hz₁₂ hv₁ hv₂ hz₁ hz₂,
    branchPair_eq hT σ v huv.symm hw₁₂ hu₁ hu₂ hw₁ hw₂]

/-- Explicit `toSym2` evaluation of `transitionCertificate` in terms of `guideLeaf`. -/
theorem transitionCertificate_toSym2_eq [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {e : T.internalEdgeSet} {u v : T.internalVertices} (huv : T.Adj u.1 v.1)
    (he : e.1 = s(u.1, v.1)) {z₁ z₂ w₁ w₂ : V}
    (hz₁₂ : z₁ ≠ z₂) (hv₁ : v.1 ≠ z₁) (hv₂ : v.1 ≠ z₂) (hz₁ : T.Adj u.1 z₁) (hz₂ : T.Adj u.1 z₂)
    (hw₁₂ : w₁ ≠ w₂) (hu₁ : u.1 ≠ w₁) (hu₂ : u.1 ≠ w₂) (hw₁ : T.Adj v.1 w₁) (hw₂ : T.Adj v.1 w₂) :
    (transitionCertificate hT σ e).toSym2 =
      s(s(guideLeaf hT σ u z₁ hz₁, guideLeaf hT σ u z₂ hz₂),
        s(guideLeaf hT σ v w₁ hw₁, guideLeaf hT σ v w₂ hw₂)) := by
  obtain ⟨_, _, _, _, _, _, hq, _⟩ := transitionCertificate_eq_ofFour hT σ huv he
    hz₁₂ hv₁ hv₂ hz₁ hz₂ hw₁₂ hu₁ hu₂ hw₁ hw₂
  rw [hq, Quartet.toSym2_ofFour]

private lemma guideLeaf_internal_mem_pair [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {v w : T.internalVertices} (hvw : T.Adj v.1 w.1) {y₁ y₂ : V}
    (hy₁₂ : y₁ ≠ y₂) (hv₁ : v.1 ≠ y₁) (hv₂ : v.1 ≠ y₂)
    (hy₁ : T.Adj w.1 y₁) (hy₂ : T.Adj w.1 y₂) :
    guideLeaf hT σ v w.1 hvw = guideLeaf hT σ w y₁ hy₁ ∨
      guideLeaf hT σ v w.1 hvw = guideLeaf hT σ w y₂ hy₂ := by
  have hN := neighborSet_eq_triple_of_two_other hT w hvw.symm hy₁₂ hv₁ hv₂ hy₁ hy₂
  rcases hnext : transitionNext T.internalTree σ v w with _ | y
  · have hdeg_ne : (T.internalTree.neighborSet w).ncard ≠ 3 := by
      rcases transitionNext_eq_none_iff.mp hnext with hne | hnadj
      · exact hne
      · exact (hnadj (show T.internalTree.Adj w v from hvw.symm)).elim
    have hw_lt : (T.internalTree.neighborSet w).ncard < 3 :=
      Nat.lt_of_le_of_ne (hT.ncard_internalTree_neighborSet_le w) hdeg_ne
    have hmem : leaf (primaryPendantLeaf hT w hw_lt) ∈ ({v.1, y₁, y₂} : Set V) := by
      rw [← hN]
      exact primaryPendantLeaf_adj hT w hw_lt
    have hv_ne : leaf (primaryPendantLeaf hT w hw_lt) ≠ v.1 := fun h ↦
      v.2 (h ▸ hT.isTerminalVertex_leaf _)
    rcases hmem with h | h | h
    · exact (hv_ne h).elim
    · refine Or.inl ?_
      rw [guideLeaf_internal_of_none hT σ hvw hnext hw_lt]
      have h1 : guideLeaf hT σ w y₁ hy₁ = primaryPendantLeaf hT w hw_lt := by
        rw [guideLeaf_congr_right hT σ w h.symm hy₁ (h ▸ hy₁), guideLeaf_leaf]
      exact h1.symm
    · refine Or.inr ?_
      rw [guideLeaf_internal_of_none hT σ hvw hnext hw_lt]
      have h2 : guideLeaf hT σ w y₂ hy₂ = primaryPendantLeaf hT w hw_lt := by
        rw [guideLeaf_congr_right hT σ w h.symm hy₂ (h ▸ hy₂), guideLeaf_leaf]
      exact h2.symm
  · obtain ⟨hwy_H, hyv⟩ := transitionNext_adj hnext
    have hy_mem : y.1 ∈ ({v.1, y₁, y₂} : Set V) := by
      rw [← hN]
      exact hwy_H
    have hy_ne_v : y.1 ≠ v.1 := fun h ↦ hyv (Subtype.ext h)
    rcases hy_mem with h | h | h
    · exact (hy_ne_v h).elim
    · refine Or.inl ?_
      rw [guideLeaf_internal_of_some hT σ hvw hnext hwy_H]
      exact guideLeaf_congr_right hT σ w h hwy_H hy₁
    · refine Or.inr ?_
      rw [guideLeaf_internal_of_some hT σ hvw hnext hwy_H]
      exact guideLeaf_congr_right hT σ w h hwy_H hy₂

private lemma exists_common_vertex_of_areAdjacentEdges {T : SimpleGraph V}
    {e f : T.internalEdgeSet} (hadj : AreAdjacentEdges e.1 f.1) :
    ∃ u v w : T.internalVertices, T.Adj u.1 v.1 ∧ T.Adj v.1 w.1 ∧ u.1 ≠ w.1 ∧
      e.1 = s(u.1, v.1) ∧ f.1 = s(v.1, w.1) := by
  rw [areAdjacentEdges_iff] at hadj
  obtain ⟨hne, v₀, hv₀e, hv₀f⟩ := hadj
  let v : T.internalVertices := ⟨v₀, e.2.2 v₀ hv₀e⟩
  let u₀ := Sym2.Mem.other hv₀e
  let w₀ := Sym2.Mem.other hv₀f
  have he : e.1 = s(u₀, v.1) := by rw [Sym2.eq_swap]; exact (Sym2.other_spec hv₀e).symm
  have hf : f.1 = s(v.1, w₀) := (Sym2.other_spec hv₀f).symm
  have huv : T.Adj u₀ v.1 := by
    have := e.2.1; rwa [he, mem_edgeSet] at this
  have hvw : T.Adj v.1 w₀ := by
    have := f.2.1; rwa [hf, mem_edgeSet] at this
  let u : T.internalVertices := ⟨u₀, e.2.2 u₀ (he ▸ Sym2.mem_mk_left u₀ v.1)⟩
  let w : T.internalVertices := ⟨w₀, f.2.2 w₀ (hf ▸ Sym2.mem_mk_right v.1 w₀)⟩
  have huw : u.1 ≠ w.1 := fun heq ↦ by
    change u₀ = w₀ at heq
    exact hne (by rw [he, hf, heq, Sym2.eq_swap])
  exact ⟨u, v, w, huv, hvw, huw, he, hf⟩

/-- **Linkedness of the transition certificate**:
`transitionCertificate hT σ` is a linked edge-quartet certificate for `(T, leaf)`. -/
theorem transitionCertificate_isLinked [Finite V] [DecidableEq X] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2) :
    T.IsLinkedQuartetCertificate leaf (transitionCertificate hT σ) := by
  rw [isLinkedQuartetCertificate_def]
  refine ⟨fun e ↦ ?_, fun {e f} hadj ↦ ?_, fun {e f} hadj ↦ ?_⟩
  · obtain ⟨u, v, huv, he⟩ := endpoints_of_internalEdge e
    obtain ⟨z₁, z₂, hz₁₂, hv₁, hv₂, hz₁, hz₂, _⟩ := exists_two_other_neighbors hT u huv
    obtain ⟨w₁, w₂, hw₁₂, hu₁, hu₂, hw₁, hw₂, _⟩ := exists_two_other_neighbors hT v huv.symm
    obtain ⟨ha, hb, h11, h12, h21, h22, hq, ha₁, ha₂, hb₁, hb₂⟩ :=
      transitionCertificate_eq_ofFour hT σ huv he hz₁₂ hv₁ hv₂ hz₁ hz₂ hw₁₂ hu₁ hu₂ hw₁ hw₂
    rw [he, hq]
    exact hT.isTree.distinguishesEdge_ofFour_of_mem_splitSide ha hb h11 h12 h21 h22 huv
      ha₁ ha₂ hb₁ hb₂
  · obtain ⟨u, v, w, huv, hvw, huw, he, hf⟩ := exists_common_vertex_of_areAdjacentEdges hadj
    obtain ⟨h, huh, hhw, hvh, hNv⟩ := exists_third_neighbor hT v huv.symm hvw huw
    obtain ⟨z₁, z₂, hz₁₂, hvz₁, hvz₂, hz₁, hz₂, _⟩ := exists_two_other_neighbors hT u huv
    obtain ⟨y₁, y₂, hy₁₂, hvy₁, hvy₂, hy₁, hy₂, _⟩ := exists_two_other_neighbors hT w hvw.symm
    obtain ⟨_, _, _, _, _, _, hqe, ha₁, ha₂, _, _⟩ :=
      transitionCertificate_eq_ofFour hT σ huv he hz₁₂ hvz₁ hvz₂ hz₁ hz₂
        hhw huh huw hvh hvw
    obtain ⟨_, _, _, _, _, _, hqf, _, _, hb₁, hb₂⟩ :=
      transitionCertificate_eq_ofFour hT σ hvw hf huh huw.symm hhw.symm huv.symm hvh
        hy₁₂ hvy₁ hvy₂ hy₁ hy₂
    set a₁ := guideLeaf hT σ u z₁ hz₁
    set a₂ := guideLeaf hT σ u z₂ hz₂
    set g_h := guideLeaf hT σ v h hvh
    set g_vw := guideLeaf hT σ v w.1 hvw
    set g_vu := guideLeaf hT σ v u.1 huv.symm
    set b₁ := guideLeaf hT σ w y₁ hy₁
    set b₂ := guideLeaf hT σ w y₂ hy₂
    have hpart := hT.isTree.splitSide_three_partition huv.symm hvh hvw huh huw hhw hNv
    have hg_vu_mem : leaf g_vu ∈ hT.isTree.splitSide u.1 v.1 :=
      guideLeaf_mem_splitSide hT σ v u.1 huv.symm
    have hg_h_mem : leaf g_h ∈ hT.isTree.splitSide h v.1 :=
      guideLeaf_mem_splitSide hT σ v h hvh
    have hg_vw_mem : leaf g_vw ∈ hT.isTree.splitSide w.1 v.1 :=
      guideLeaf_mem_splitSide hT σ v w.1 hvw
    have hvu_in : g_vu = a₁ ∨ g_vu = a₂ :=
      guideLeaf_internal_mem_pair hT σ huv.symm hz₁₂ hvz₁ hvz₂ hz₁ hz₂
    have hvw_in : g_vw = b₁ ∨ g_vw = b₂ :=
      guideLeaf_internal_mem_pair hT σ hvw hy₁₂ hvy₁ hvy₂ hy₁ hy₂
    have hdisj_uhw : ∀ {a y : X}, a = y → leaf a ∈ hT.isTree.splitSide u.1 v.1 →
        (leaf y ∈ hT.isTree.splitSide h v.1 ∨ leaf y ∈ hT.isTree.splitSide w.1 v.1) → False :=
      fun heq hau hy ↦ by
        rw [heq] at hau
        rcases hy with hyh | hyw
        · exact Set.disjoint_left.mp hpart.1 hau hyh
        · exact Set.disjoint_left.mp hpart.2.1 hau hyw
    have hinter_eq :
        (transitionCertificate hT σ e).labels ∩ (transitionCertificate hT σ f).labels =
          {g_vu, g_h, g_vw} := by
      rw [hqe, hqf, Quartet.labels_ofFour, Quartet.labels_ofFour]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx | hx | hx, hy⟩
        · rcases hy with hy | hy | hy | hy
          · exact Or.inl hy
          · exact (hdisj_uhw (hx.symm.trans hy) ha₁ (Or.inl hg_h_mem)).elim
          · exact (hdisj_uhw (hx.symm.trans hy) ha₁ (Or.inr hb₁)).elim
          · exact (hdisj_uhw (hx.symm.trans hy) ha₁ (Or.inr hb₂)).elim
        · rcases hy with hy | hy | hy | hy
          · exact Or.inl hy
          · exact (hdisj_uhw (hx.symm.trans hy) ha₂ (Or.inl hg_h_mem)).elim
          · exact (hdisj_uhw (hx.symm.trans hy) ha₂ (Or.inr hb₁)).elim
          · exact (hdisj_uhw (hx.symm.trans hy) ha₂ (Or.inr hb₂)).elim
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hvu_in.elim Or.inl (fun h ↦ Or.inr (Or.inl h)), Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)),
            hvw_in.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
              (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩
    rw [hinter_eq]
    have hvu_h : g_vu ≠ g_h := fun hq ↦ Set.disjoint_left.mp hpart.1 hg_vu_mem (hq ▸ hg_h_mem)
    have hvu_vw : g_vu ≠ g_vw := fun hq ↦
      Set.disjoint_left.mp hpart.2.1 hg_vu_mem (hq ▸ hg_vw_mem)
    have hh_vw : g_h ≠ g_vw := fun hq ↦
      Set.disjoint_left.mp hpart.2.2.1 hg_h_mem (hq ▸ hg_vw_mem)
    rw [Finset.card_insert_of_notMem (by simp [hvu_h, hvu_vw]), Finset.card_pair hh_vw]
  · obtain ⟨u, v, w, huv, hvw, huw, he, hf⟩ := exists_common_vertex_of_areAdjacentEdges hadj
    obtain ⟨h, huh, hhw, hvh, hNv⟩ := exists_third_neighbor hT v huv.symm hvw huw
    obtain ⟨z₁, z₂, hz₁₂, hvz₁, hvz₂, hz₁, hz₂, _⟩ := exists_two_other_neighbors hT u huv
    obtain ⟨ha, h_vw_ne, he11, he12, he21, he22, hqe, _, _, _, _⟩ :=
      transitionCertificate_eq_ofFour hT σ huv he hz₁₂ hvz₁ hvz₂ hz₁ hz₂
        hhw huh huw hvh hvw
    rw [hf, hqe, hT.isTree.distinguishesEdge_ofFour_iff_mem_splitSide
      ha h_vw_ne he11 he12 he21 he22 hvw]
    have hpart := hT.isTree.splitSide_three_partition huv.symm hvh hvw huh huw hhw hNv
    have hg_h_mem : leaf (guideLeaf hT σ v h hvh) ∈ hT.isTree.splitSide h v.1 :=
      guideLeaf_mem_splitSide hT σ v h hvh
    have hg_vw_mem : leaf (guideLeaf hT σ v w.1 hvw) ∈ hT.isTree.splitSide w.1 v.1 :=
      guideLeaf_mem_splitSide hT σ v w.1 hvw
    rintro (⟨_, _, hgh_w, _⟩ | ⟨_, _, _, hgvw_v⟩)
    · exact Set.disjoint_left.mp hpart.2.2.1 hg_h_mem hgh_w
    · exact Set.disjoint_left.mp (hT.isTree.disjoint_splitSide hvw) hgvw_v hg_vw_mem

end TransitionCert

/-! ### 3. Support, Load, and Routing Width Bounds (`lem:transition-width`) -/

section WidthBounds

variable {V X : Type*}

private lemma edgeSet_pathSubgraph_subset_union {T : SimpleGraph V} (hT : T.IsTree)
    (x y z : V) :
    (hT.pathSubgraph x z).edgeSet ⊆
      (hT.pathSubgraph x y).edgeSet ∪ (hT.pathSubgraph y z).edgeSet := by
  classical
  intro e he
  rw [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at he
  let w : T.Walk x z := (hT.uniquePath x y).append (hT.uniquePath y z)
  have huniq : hT.uniquePath x z = w.toPath.val :=
    (hT.uniquePath_eq_of_isPath w.toPath.property).symm
  rw [huniq] at he
  have he_w := Walk.edges_bypass_subset_edges w he
  rw [Walk.edges_append, List.mem_append] at he_w
  rcases he_w with h1 | h2
  · left; rwa [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
  · right; rwa [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]

private lemma mem_edgeSet_pathSubgraph_guideLeaf_imp [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {u : T.internalVertices} {z : V} (huz : T.Adj u.1 z) {f : T.internalEdgeSet}
    (hf : f.1 ∈ (hT.isTree.pathSubgraph u.1 (leaf (guideLeaf hT σ u z huz))).edgeSet) :
    ∃ (hnt : ¬T.IsTerminalVertex z),
      ((internalEdgeSetEquivInternalTreeEdgeSet T f).1) ∈
        transitionEdges T.internalTree σ (show T.internalTree.Adj u ⟨z, hnt⟩ from huz) := by
  by_cases hz : T.IsTerminalVertex z
  · exfalso
    have hz_eq : leaf (guideLeaf hT σ u z huz) = z := by
      classical
      dsimp only [guideLeaf]; split_ifs
      exact Classical.choose_spec ((hT.isTerminalVertex_iff_mem_range z).mp hz)
    rw [hz_eq] at hf
    let w1 : T.Walk u.1 z := Walk.cons huz Walk.nil
    have hw1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, huz.ne]
    rw [IsTree.pathSubgraph_def, ← hT.isTree.uniquePath_eq_of_isPath hw1,
      Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at hf
    simp only [w1, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf
    exact f.2.2 z (hf ▸ Sym2.mem_mk_right u.1 z) hz
  · refine ⟨hz, ?_⟩
    set w : T.internalVertices := ⟨z, hz⟩
    set huw : T.internalTree.Adj u w := huz
    have hH : T.internalTree.IsTree := isTree_internalTree_of_nonempty hT ⟨u⟩
    have hfin : Finite T.internalVertices := finite_internalVertices T
    set v_end := transitionEndpoint T.internalTree σ huw
    have hv : (T.internalTree.neighborSet v_end).ncard < 3 :=
      ncard_neighborSet_transitionEndpoint_lt_three σ huw hH hT.ncard_internalTree_neighborSet_le
    rw [guideLeaf_internal hT σ huz hv] at hf
    set x := primaryPendantLeaf hT v_end hv
    have hx_adj : T.Adj v_end.1 (leaf x) := primaryPendantLeaf_adj hT v_end hv
    let ι : T.internalTree →g T := ⟨Subtype.val, fun h ↦ h⟩
    let p_H := transitionWalk T.internalTree σ huw
    let p_T : T.Walk u.1 v_end.1 := p_H.map ι
    let q_T : T.Walk u.1 (leaf x) := p_T.concat hx_adj
    have hp_nodup : p_T.support.Nodup := by
      rw [Walk.support_map]
      exact (transitionWalk_isPath σ huw hH).support_nodup.map Subtype.val_injective
    have hx_not : leaf x ∉ p_T.support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨y, _, hy⟩; change y.1 = leaf x at hy
      exact y.2 (hy ▸ hT.isTerminalVertex_leaf x)
    have hq_path : q_T.IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      exact ⟨hp_nodup, List.nodup_singleton _, fun a ha b hb heq ↦
        hx_not (by rw [List.mem_singleton.mp hb] at heq; exact heq ▸ ha)⟩
    rw [IsTree.pathSubgraph_def, ← hT.isTree.uniquePath_eq_of_isPath hq_path,
      Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at hf
    simp only [q_T, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hf
    rcases hf with hf_p | hf_end
    · rw [Walk.edges_map, List.mem_map] at hf_p
      obtain ⟨e_H, he_H, he_eq⟩ := hf_p
      have hmap_val :
          ((internalEdgeSetEquivInternalTreeEdgeSet T f).1).map Subtype.val = f.1 := by
        rw [← internalEdgeSetEquivInternalTreeEdgeSet_symm_apply T
          (internalEdgeSetEquivInternalTreeEdgeSet T f), Equiv.symm_apply_apply]
      have he_eq' : e_H.map Subtype.val =
          ((internalEdgeSetEquivInternalTreeEdgeSet T f).1).map Subtype.val :=
        hmap_val ▸ he_eq
      rw [Sym2.map.injective Subtype.val_injective he_eq'] at he_H
      rw [transitionEdges_def]; exact he_H
    · exfalso
      exact f.2.2 (leaf x) (hf_end ▸ Sym2.mem_mk_right v_end.1 (leaf x))
        (hT.isTerminalVertex_leaf x)

private lemma mem_sameSideEdges_imp_four_branches [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {e f : T.internalEdgeSet} {u v : T.internalVertices} (huv : T.Adj u.1 v.1)
    (he : e.1 = s(u.1, v.1)) {z₁ z₂ w₁ w₂ : V}
    (hz₁₂ : z₁ ≠ z₂) (hv₁ : v.1 ≠ z₁) (hv₂ : v.1 ≠ z₂) (hz₁ : T.Adj u.1 z₁) (hz₂ : T.Adj u.1 z₂)
    (hw₁₂ : w₁ ≠ w₂) (hu₁ : u.1 ≠ w₁) (hu₂ : u.1 ≠ w₂) (hw₁ : T.Adj v.1 w₁) (hw₂ : T.Adj v.1 w₂)
    (hf : f ∈ sameSideEdges hT.isTree leaf (transitionCertificate hT σ) e) :
    f.1 ∈ (hT.isTree.pathSubgraph u.1 (leaf (guideLeaf hT σ u z₁ hz₁))).edgeSet ∨
      f.1 ∈ (hT.isTree.pathSubgraph u.1 (leaf (guideLeaf hT σ u z₂ hz₂))).edgeSet ∨
      f.1 ∈ (hT.isTree.pathSubgraph v.1 (leaf (guideLeaf hT σ v w₁ hw₁))).edgeSet ∨
      f.1 ∈ (hT.isTree.pathSubgraph v.1 (leaf (guideLeaf hT σ v w₂ hw₂))).edgeSet := by
  rw [mem_sameSideEdges_iff] at hf
  obtain ⟨a', b', c', d', hq, hf_path⟩ := hf
  rw [transitionCertificate_toSym2_eq hT σ huv he hz₁₂ hv₁ hv₂ hz₁ hz₂ hw₁₂ hu₁ hu₂ hw₁ hw₂]
    at hq
  set a₁ := guideLeaf hT σ u z₁ hz₁
  set a₂ := guideLeaf hT σ u z₂ hz₂
  set b₁ := guideLeaf hT σ v w₁ hw₁
  set b₂ := guideLeaf hT σ v w₂ hw₂
  have hor : f.1 ∈ (hT.isTree.pathSubgraph (leaf a₁) (leaf a₂)).edgeSet ∨
      f.1 ∈ (hT.isTree.pathSubgraph (leaf b₁) (leaf b₂)).edgeSet := by
    rcases Sym2.eq_iff.mp hq with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rcases hf_path with h1 | h2
      · left; rcases Sym2.eq_iff.mp hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · rwa [hT.isTree.pathSubgraph_symm]
      · right; rcases Sym2.eq_iff.mp hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · rwa [hT.isTree.pathSubgraph_symm]
    · rcases hf_path with h1 | h2
      · right; rcases Sym2.eq_iff.mp hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · rwa [hT.isTree.pathSubgraph_symm]
      · left; rcases Sym2.eq_iff.mp hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · rwa [hT.isTree.pathSubgraph_symm]
  rcases hor with h_u | h_v
  · rcases edgeSet_pathSubgraph_subset_union hT.isTree (leaf a₁) u.1 (leaf a₂) h_u with h1 | h2
    · exact Or.inl (by rwa [hT.isTree.pathSubgraph_symm] at h1)
    · exact Or.inr (Or.inl h2)
  · rcases edgeSet_pathSubgraph_subset_union hT.isTree (leaf b₁) v.1 (leaf b₂) h_v with h1 | h2
    · exact Or.inr (Or.inr (Or.inl (by rwa [hT.isTree.pathSubgraph_symm] at h1)))
    · exact Or.inr (Or.inr (Or.inr h2))

private noncomputable def branchEdgeList {T : SimpleGraph V}
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    (u : T.internalVertices) (z : V) (huz : T.Adj u.1 z) : List (Sym2 T.internalVertices) := by
  classical
  exact if hz : T.IsTerminalVertex z then []
  else transitionEdges T.internalTree σ (show T.internalTree.Adj u ⟨z, hz⟩ from huz)

private lemma branchEdgeList_length_le {T : SimpleGraph V}
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {L : ℕ} (hL : ∀ ⦃u v : T.internalVertices⦄ (huv : T.internalTree.Adj u v),
      (transitionWalk T.internalTree σ huv).length ≤ L)
    (u : T.internalVertices) (z : V) (huz : T.Adj u.1 z) :
    (branchEdgeList σ u z huz).length ≤ L := by
  classical
  dsimp only [branchEdgeList]
  split_ifs with hz
  · simp
  · rw [transitionEdges_def, Walk.length_edges]
    exact hL (show T.internalTree.Adj u ⟨z, hz⟩ from huz)

private lemma mem_branchEdgeList_of_mem_pathSubgraph [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {u : T.internalVertices} {z : V} (huz : T.Adj u.1 z) {f : T.internalEdgeSet}
    (hf : f.1 ∈ (hT.isTree.pathSubgraph u.1 (leaf (guideLeaf hT σ u z huz))).edgeSet) :
    (internalEdgeSetEquivInternalTreeEdgeSet T f).1 ∈ branchEdgeList σ u z huz := by
  classical
  obtain ⟨hnt, hmem⟩ := mem_edgeSet_pathSubgraph_guideLeaf_imp hT σ huz hf
  dsimp only [branchEdgeList]; split_ifs; exact hmem

/-- **Support bound**: if every transition walk in `H(T)` has
length at most `L`, then `maxSupportCard hT.isTree leaf (transitionCertificate hT σ) ≤ 4 * L`. -/
theorem transitionCertificate_maxSupportCard_le [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {L : ℕ} (hL : ∀ ⦃u v : T.internalVertices⦄ (huv : T.internalTree.Adj u v),
      (transitionWalk T.internalTree σ huv).length ≤ L) :
    maxSupportCard hT.isTree leaf (transitionCertificate hT σ) ≤ 4 * L := by
  classical
  refine maxSupportCard_le_of_forall_card_le hT.isTree leaf (transitionCertificate hT σ)
    fun e ↦ ?_
  obtain ⟨u, v, huv, he⟩ := endpoints_of_internalEdge e
  obtain ⟨z₁, z₂, hz₁₂, hv₁, hv₂, hz₁, hz₂, _⟩ := exists_two_other_neighbors hT u huv
  obtain ⟨w₁, w₂, hw₁₂, hu₁, hu₂, hw₁, hw₂, _⟩ := exists_two_other_neighbors hT v huv.symm
  let l : List (Sym2 T.internalVertices) :=
    branchEdgeList σ u z₁ hz₁ ++ branchEdgeList σ u z₂ hz₂ ++
      branchEdgeList σ v w₁ hw₁ ++ branchEdgeList σ v w₂ hw₂
  let φ : T.internalEdgeSet → Sym2 T.internalVertices :=
    fun f ↦ (internalEdgeSetEquivInternalTreeEdgeSet T f).1
  have hφ_inj : Function.Injective φ := fun f₁ f₂ hfeq ↦
    (internalEdgeSetEquivInternalTreeEdgeSet T).injective (Subtype.ext hfeq)
  have hmem_l : ∀ f ∈ sameSideEdges hT.isTree leaf (transitionCertificate hT σ) e,
      φ f ∈ l.toFinset := fun f hf ↦ by
    rw [List.mem_toFinset]
    simp only [l, List.mem_append]
    rcases mem_sameSideEdges_imp_four_branches hT σ huv he hz₁₂ hv₁ hv₂ hz₁ hz₂
        hw₁₂ hu₁ hu₂ hw₁ hw₂ hf with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl (mem_branchEdgeList_of_mem_pathSubgraph hT σ hz₁ h1)))
    · exact Or.inl (Or.inl (Or.inr (mem_branchEdgeList_of_mem_pathSubgraph hT σ hz₂ h2)))
    · exact Or.inl (Or.inr (mem_branchEdgeList_of_mem_pathSubgraph hT σ hw₁ h3))
    · exact Or.inr (mem_branchEdgeList_of_mem_pathSubgraph hT σ hw₂ h4)
  have hcard_le : (sameSideEdges hT.isTree leaf (transitionCertificate hT σ) e).card ≤
      l.toFinset.card :=
    Finset.card_le_card_of_injOn φ hmem_l fun _ _ _ _ h ↦ hφ_inj h
  have hl_len : l.length ≤ 4 * L := by
    simp only [l, List.length_append]
    have h1 := branchEdgeList_length_le σ hL u z₁ hz₁
    have h2 := branchEdgeList_length_le σ hL u z₂ hz₂
    have h3 := branchEdgeList_length_le σ hL v w₁ hw₁
    have h4 := branchEdgeList_length_le σ hL v w₂ hw₂
    omega
  exact hcard_le.trans (l.toFinset_card_le.trans hl_len)

private lemma mem_sameSideEdges_exists_directedBranch [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {e f : T.internalEdgeSet}
    (hf : f ∈ sameSideEdges hT.isTree leaf (transitionCertificate hT σ) e) :
    ∃ b : {b : T.internalVertices × T.internalVertices // T.internalTree.Adj b.1 b.2},
      (internalEdgeSetEquivInternalTreeEdgeSet T f).1 ∈ transitionEdges T.internalTree σ b.2 ∧
        b.1.1.1 ∈ e.1 ∧ e.1 ≠ s(b.1.1.1, b.1.2.1) := by
  obtain ⟨u, v, huv, he⟩ := endpoints_of_internalEdge e
  obtain ⟨z₁, z₂, hz₁₂, hv₁, hv₂, hz₁, hz₂, _⟩ := exists_two_other_neighbors hT u huv
  obtain ⟨w₁, w₂, hw₁₂, hu₁, hu₂, hw₁, hw₂, _⟩ := exists_two_other_neighbors hT v huv.symm
  have handle : ∀ {u' v' : T.internalVertices} (huv' : T.Adj u'.1 v'.1)
      (he' : e.1 = s(u'.1, v'.1)) {z : V} (hz : T.Adj u'.1 z) (hvz : v'.1 ≠ z),
      f.1 ∈ (hT.isTree.pathSubgraph u'.1 (leaf (guideLeaf hT σ u' z hz))).edgeSet →
      ∃ b : {b : T.internalVertices × T.internalVertices // T.internalTree.Adj b.1 b.2},
        (internalEdgeSetEquivInternalTreeEdgeSet T f).1 ∈ transitionEdges T.internalTree σ b.2 ∧
          b.1.1.1 ∈ e.1 ∧ e.1 ≠ s(b.1.1.1, b.1.2.1) := by
    intro u' v' huv' he' z hz hvz hpath
    obtain ⟨hnt, hmem⟩ := mem_edgeSet_pathSubgraph_guideLeaf_imp hT σ hz hpath
    refine ⟨⟨(u', ⟨z, hnt⟩), hz⟩, hmem, he' ▸ Sym2.mem_mk_left u'.1 v'.1, fun heq ↦ ?_⟩
    have hv_in : v'.1 ∈ s(u'.1, z) := by rw [← heq, he']; exact Sym2.mem_mk_right u'.1 v'.1
    rcases Sym2.mem_iff.mp hv_in with h | h
    · exact huv'.ne h.symm
    · exact hvz h
  rcases mem_sameSideEdges_imp_four_branches hT σ huv he hz₁₂ hv₁ hv₂ hz₁ hz₂
      hw₁₂ hu₁ hu₂ hw₁ hw₂ hf with h1 | h2 | h3 | h4
  · exact handle huv he hz₁ hv₁ h1
  · exact handle huv he hz₂ hv₂ h2
  · exact handle huv.symm (by rw [he, Sym2.eq_swap]) hw₁ hu₁ h3
  · exact handle huv.symm (by rw [he, Sym2.eq_swap]) hw₂ hu₂ h4

private lemma ncard_internalEdgeSet_incident_ne_le_two [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (b : {b : T.internalVertices × T.internalVertices // T.internalTree.Adj b.1 b.2}) :
    {e : T.internalEdgeSet | b.1.1.1 ∈ e.1 ∧ e.1 ≠ s(b.1.1.1, b.1.2.1)}.ncard ≤ 2 := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet_local T
  let ψ : {e : T.internalEdgeSet | b.1.1.1 ∈ e.1 ∧ e.1 ≠ s(b.1.1.1, b.1.2.1)} →
      {z : V // z ∈ T.neighborSet b.1.1.1 \ {b.1.2.1}} := fun e ↦
    ⟨Sym2.Mem.other e.2.1,
      ⟨by have := e.1.2.1; rwa [← Sym2.other_spec e.2.1, mem_edgeSet] at this,
       fun heq ↦ e.2.2 (by rw [← Sym2.other_spec e.2.1, heq])⟩⟩
  have hψ_inj : Function.Injective ψ := fun e₁ e₂ heq ↦ by
    have hother : Sym2.Mem.other e₁.2.1 = Sym2.Mem.other e₂.2.1 := congrArg Subtype.val heq
    have hsym : e₁.1.1 = e₂.1.1 := by
      rw [← Sym2.other_spec e₁.2.1, ← Sym2.other_spec e₂.2.1, hother]
    exact Subtype.ext (Subtype.ext hsym)
  have hle := Nat.card_le_card_of_injective ψ hψ_inj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  have h3 := hT.ncard_neighborSet_eq_three_of_not_terminal b.1.1.1 b.1.1.2
  have hfin : (T.neighborSet b.1.1.1).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hdiff : (T.neighborSet b.1.1.1 \ {b.1.2.1}).ncard = 2 := by
    have hsum := Set.ncard_sdiff_singleton_add_one (a := b.1.2.1) (s := T.neighborSet b.1.1.1)
      (by exact b.2) hfin
    omega
  exact hle.trans_eq hdiff

/-- **Load bound**: if every transition walk in `H(T)` has
length at most `L`, then `maxLoadCard hT.isTree leaf (transitionCertificate hT σ) ≤ 4 * L`
(hence `≤ 4 * L + 4`). -/
theorem transitionCertificate_maxLoadCard_le [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {L : ℕ} (hL : ∀ ⦃u v : T.internalVertices⦄ (huv : T.internalTree.Adj u v),
      (transitionWalk T.internalTree σ huv).length ≤ L) :
    maxLoadCard hT.isTree leaf (transitionCertificate hT σ) ≤ 4 * L := by
  classical
  refine maxLoadCard_le_of_forall_ncard_le hT.isTree leaf (transitionCertificate hT σ) fun f ↦ ?_
  have : Finite T.internalEdgeSet := finite_internalEdgeSet_local T
  have : Finite T.internalVertices := finite_internalVertices T
  let Dir := {b : T.internalVertices × T.internalVertices // T.internalTree.Adj b.1 b.2}
  have : Finite Dir := Subtype.finite
  let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
  let _ : Fintype Dir := Fintype.ofFinite Dir
  let f_H : Sym2 T.internalVertices := (internalEdgeSetEquivInternalTreeEdgeSet T f).1
  let B : Set Dir := {b : Dir | f_H ∈ transitionEdges T.internalTree σ b.2}
  let E_of : Dir → Finset T.internalEdgeSet := fun b ↦
    Finset.univ.filter fun e : T.internalEdgeSet ↦ b.1.1.1 ∈ e.1 ∧ e.1 ≠ s(b.1.1.1, b.1.2.1)
  let B_fin : Finset Dir := (Set.toFinite B).toFinset
  let L_fin : Finset T.internalEdgeSet := Finset.univ.filter fun e : T.internalEdgeSet ↦
    f ∈ sameSideEdges hT.isTree leaf (transitionCertificate hT σ) e
  have hsub : L_fin ⊆ B_fin.biUnion E_of := fun e he ↦ by
    rw [Finset.mem_filter] at he
    obtain ⟨b, hb_mem, hbu, hbe⟩ := mem_sameSideEdges_exists_directedBranch hT σ he.2
    exact Finset.mem_biUnion.mpr ⟨b, (Set.Finite.mem_toFinset _).mpr hb_mem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu, hbe⟩⟩
  have hE_le : ∀ b : Dir, (E_of b).card ≤ 2 := fun b ↦ by
    rw [← Set.ncard_coe_finset]
    have hcoe : (E_of b : Set T.internalEdgeSet) =
        {e : T.internalEdgeSet | b.1.1.1 ∈ e.1 ∧ e.1 ≠ s(b.1.1.1, b.1.2.1)} := by
      ext e; simp [E_of]
    rw [hcoe]; exact ncard_internalEdgeSet_incident_ne_le_two hT b
  have hB_le : B_fin.card ≤ 2 * L := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hB_eq : B = {b : Dir | f_H ∈ (transitionWalk T.internalTree σ b.2).edges} := by
      ext b; simp [B, transitionEdges_def]
    rw [hB_eq]
    exact ncard_directedEdges_mem_transitionWalk_le σ hL
      (internalEdgeSetEquivInternalTreeEdgeSet T f).2
  have hL_eq : ({e : T.internalEdgeSet |
      f ∈ sameSideEdges hT.isTree leaf (transitionCertificate hT σ) e}).ncard = L_fin.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [L_fin]
  calc
    ({e : T.internalEdgeSet |
        f ∈ sameSideEdges hT.isTree leaf (transitionCertificate hT σ) e}).ncard
      = L_fin.card := hL_eq
    _ ≤ (B_fin.biUnion E_of).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B_fin, (E_of b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B_fin, 2 := Finset.sum_le_sum fun b _ ↦ hE_le b
    _ = 2 * B_fin.card := by simp [Finset.sum_const, mul_comm]
    _ ≤ 2 * (2 * L) := Nat.mul_le_mul_left 2 hB_le
    _ = 4 * L := by omega

/-- **Routing-width bound**: if every transition walk in `H(T)`
has length at most `L`, then
`routingWidth hT.isTree leaf (transitionCertificate hT σ) ≤ 8 * L`. -/
theorem transitionCertificate_routingWidth_le [Finite V] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf)
    (σ : {v : T.internalVertices // (T.internalTree.neighborSet v).ncard = 3} → Fin 2)
    {L : ℕ} (hL : ∀ ⦃u v : T.internalVertices⦄ (huv : T.internalTree.Adj u v),
      (transitionWalk T.internalTree σ huv).length ≤ L) :
    routingWidth hT.isTree leaf (transitionCertificate hT σ) ≤ 8 * L := by
  rw [routingWidth_def]
  have hsupp := transitionCertificate_maxSupportCard_le hT σ hL
  have hload := transitionCertificate_maxLoadCard_le hT σ hL
  omega

/-- **Existence of a logarithmic linked quartet certificate**:
every finite binary phylogenetic `X`-tree with `|X| ≥ 3` admits a linked edge-quartet certificate
whose routing width is at most `16 * Nat.clog 2 (Fintype.card X - 1) + 4`. -/
theorem exists_linkedCertificate_routingWidth_le {V X : Type*} [Finite V] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 3 ≤ Fintype.card X) :
    ∃ q_cert, T.IsLinkedQuartetCertificate leaf q_cert ∧
      routingWidth hT.isTree leaf q_cert ≤ 16 * Nat.clog 2 (Fintype.card X - 1) + 4 := by
  have : Finite T.internalVertices := finite_internalVertices T
  have hH : T.internalTree.IsTree := hT.toIsPhylogeneticXTree.isTree_internalTree hX
  obtain ⟨σ, hσ⟩ := exists_short_transition hH hT.ncard_internalTree_neighborSet_le
  refine ⟨transitionCertificate hT σ, transitionCertificate_isLinked hT σ, ?_⟩
  have hcard_eq : Nat.card T.internalVertices + 1 = Fintype.card X - 1 := by
    have hadd := hT.ncard_internalVertices_add_two
    have hnat : Nat.card T.internalVertices = T.internalVertices.ncard := rfl
    omega
  have hrw := transitionCertificate_routingWidth_le hT σ hσ
  rw [hcard_eq] at hrw
  omega

end WidthBounds

end Papers.arxiv_2606_06905
