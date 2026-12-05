module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
public import Papers.arxiv_2609_07949.StarContractionPaths
import Papers.arxiv_2609_07949.LeafBinPacking
import Papers.arxiv_2609_07949.BinCompletion
public import Papers.arxiv_2609_07949.BinMove
import Papers.arxiv_2609_07949.BinMoveStep

/-!
# Ten-Coloring Theorem for Leaf-to-Leaf Tree Paths

This module formalizes the prescribed-bin 10-coloring theorem (`thm_ten_bins`) and the
unconditional 10-coloring theorem (`thm_ten`) under edge-load bound `4 * u_e + 2`, proved via
attached-star contraction (`StarContractionPaths`, `LeafBinPacking`), bin completion
(`BinCompletion`), and the one-bin-move step (`BinMove`, `BinMoveStep`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_07949.tenColorMeasure_contractStar_lt`: strict decrease of the
  termination measure `tenColorMeasure` under attached-star contraction.
- `Papers.arxiv_2609_07949.respectsLeafBins_of_contractStar_agree`: leaf-bin respect
  restoration across an attached-star contraction.
- `Papers.arxiv_2609_07949.thm_ten_bins`: prescribed-bin 10-coloring theorem for labeled
  leaf-to-leaf paths on capacitated trees.
- `Papers.arxiv_2609_07949.thm_ten`: unconditional 10-coloring theorem for labeled leaf-to-leaf
  paths under edge-load bound `4 * u_e + 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:ten-colors` (`thm:ten`, lines 298--377).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Measure Decrease Under Attached-Star Contraction and Bin Restoration -/

section StarContractionMeasure

universe u v

private theorem uniquePath_length_contractEnd_le {V : Type u} {ι : Type v} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hv : v ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {p : ι} (hp : p ∈ survivingPaths T v w P s t) :
    ((hT.isTree_contractStar hadj hleaves).uniquePath
      (contractEnd T v w (s p)) (contractEnd T v w (t p))).length ≤
      (hT.uniquePath (s p) (t p)).length := by
  classical
  obtain ⟨hpP, hnot_loc⟩ := mem_survivingPaths_iff.mp hp
  obtain ⟨hs_leaf, ht_leaf, _⟩ := (isLeafPathSystem_iff.mp hP) p hpP
  have hsv : s p ≠ v := fun h ↦ (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (h ▸ hs_leaf))
  have htv : t p ≠ v := fun h ↦ (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (h ▸ ht_leaf))
  rw [← Walk.length_edges, ← Walk.length_edges,
    ← List.length_map (Sym2.map (Subtype.val : T.contractStarVerts v w → V)),
    hT.uniquePath_contractStar_edges hadj hleaves]
  have hcross_len : ∀ {x y : V}, x ∈ T.starLeaves v w → y ∉ T.starLeaves v w →
      x ∈ T.leaves → y ≠ v →
      (hT.uniquePath v y).edges.length ≤ (hT.uniquePath x y).edges.length := by
    intro x y hx hy hx_leaf hyv
    let b : T.contractStarVerts v w := ⟨y, (T.mem_contractStarVerts_iff).mpr hy⟩
    have hxv : T.Adj x v := ((T.mem_starLeaves_iff).mp hx).2.symm
    have hnot_mem : s(x, v) ∉ (hT.uniquePath v y).edges := by
      have hiff := usesEdge_leaf_edge_iff hT (s := fun _ : Unit ↦ v) (t := fun _ : Unit ↦ y)
        (p := ()) hyv.symm hx_leaf hxv
      simp only [usesEdge_iff] at hiff
      rw [hiff]
      rintro (rfl | rfl)
      · exact hxv.ne rfl
      · exact hy hx
    have hsub : (hT.uniquePath v y).edges.toFinset ⊆ (hT.uniquePath x y).edges.toFinset := by
      intro e he
      rw [List.mem_toFinset] at he ⊢
      exact ((hT.uniquePath_crossing_edges hleaves hx b hyv).2 e
        (fun heq ↦ hnot_mem (heq ▸ he))).mpr he
    have hnd1 := Walk.edges_nodup_of_support_nodup (hT.uniquePath_isPath v y).support_nodup
    have hnd2 := Walk.edges_nodup_of_support_nodup (hT.uniquePath_isPath x y).support_nodup
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    exact Finset.card_le_card hsub
  by_cases hs : s p ∈ T.starLeaves v w
  · have ht : t p ∉ T.starLeaves v w := fun h ↦ hnot_loc ⟨hs, h⟩
    rw [contractEnd_of_mem_starLeaves hs, contractEnd_val_of_notMem_starLeaves ht]
    exact hcross_len hs ht hs_leaf htv
  · by_cases ht : t p ∈ T.starLeaves v w
    · rw [contractEnd_val_of_notMem_starLeaves hs, contractEnd_of_mem_starLeaves ht]
      conv_lhs => rw [← List.length_reverse, ← Walk.edges_reverse, hT.uniquePath_reverse]
      conv_rhs => rw [← List.length_reverse, ← Walk.edges_reverse, hT.uniquePath_reverse]
      exact hcross_len ht hs ht_leaf hsv
    · rw [contractEnd_val_of_notMem_starLeaves hs, contractEnd_val_of_notMem_starLeaves ht]

theorem tenColorMeasure_contractStar_lt {V : Type u} {ι : Type v} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hv : v ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t) :
    tenColorMeasure (hT.isTree_contractStar hadj hleaves) (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) <
      tenColorMeasure hT P s t := by
  rw [tenColorMeasure_def, tenColorMeasure_def]
  have hE := hT.card_edgeFinset_contractStar_lt hadj hleaves hv
  have hsum1 :
      ∑ p ∈ survivingPaths T v w P s t,
        ((hT.isTree_contractStar hadj hleaves).uniquePath
          ((contractEnd T v w ∘ s) p) ((contractEnd T v w ∘ t) p)).length ≤
      ∑ p ∈ survivingPaths T v w P s t, (hT.uniquePath (s p) (t p)).length :=
    Finset.sum_le_sum fun p hp ↦ uniquePath_length_contractEnd_le hT hv hadj hleaves hP hp
  have hsum2 :
      ∑ p ∈ survivingPaths T v w P s t, (hT.uniquePath (s p) (t p)).length ≤
      ∑ p ∈ P, (hT.uniquePath (s p) (t p)).length :=
    Finset.sum_le_sum_of_subset (survivingPaths_subset (T := T) (v := v) (w := w))
  omega

theorem respectsLeafBins_of_contractStar_agree {V : Type u} {ι : Type v} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hv : v ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {bins' : ∀ z : T.contractStarVerts v w,
      Finpartition (pathsEndingAt (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) z)}
    (hparts_ne : ∀ z : T.contractStarVerts v w, z.1 ≠ v → (bins' z).parts = (bins z.1).parts)
    {α : Type*} {col₀ col : ι → α}
    (hresp' : RespectsLeafBins (T.contractStar v w) bins' col₀)
    (hagree : ∀ p ∈ survivingPaths T v w P s t, col p = col₀ p)
    (hstar_inj : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι)) :
    RespectsLeafBins T bins col := by
  rw [respectsLeafBins_iff] at hresp' ⊢
  intro a ha B hB
  by_cases ha_star : a ∈ T.starLeaves v w
  · exact hstar_inj a ha_star B hB
  · have hsub : B ⊆ survivingPaths T v w P s t :=
      subset_survivingPaths_of_notMem_starLeaves ha_star hB
    let z : T.contractStarVerts v w := ⟨a, (T.mem_contractStarVerts_iff).mpr ha_star⟩
    have hzv : z.1 ≠ v := fun h ↦ (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (h ▸ ha))
    have hz_leaf : z ∈ (T.contractStar v w).leaves :=
      (mem_leaves_contractStar_iff hT hadj hleaves).mpr (Or.inr ha)
    have hB' : B ∈ (bins' z).parts := (hparts_ne z hzv) ▸ hB
    intro p₁ hp₁ p₂ hp₂ heq
    exact hresp' z hz_leaf B hB' hp₁ hp₂
      ((hagree p₁ (hsub hp₁)).symm.trans (heq.trans (hagree p₂ (hsub hp₂))))

end StarContractionMeasure

/-! ### 2. Main 10-Coloring Theorems -/

section MainTheorems

universe u v

private theorem thm_ten_bins_aux {ι : Type v} [DecidableEq ι] (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
      (hT : T.IsTree) {u_cap : Sym2 V → ℕ} (_hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
      (P : Finset ι) (s t : ι → V) (_hP : IsLeafPathSystem T P s t)
      (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
      (_hbins : IsValidLeafBinning T hT u_cap P s t bins),
      tenColorMeasure hT P s t = n →
      ∃ col : ι → Fin 10,
        RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u_cap P s t col := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ T _ hT u_cap hu P s t hP bins hbins hn
    obtain ⟨hbins_six, hbins_cap, hbins_int⟩ := isValidLeafBinning_iff.mp hbins
    by_cases hle1 : T.internalNodes.card ≤ 1
    · exact exists_tenColor_respectsLeafBins_of_card_internalNodes_le_one hT hle1 hP hbins_six
        hbins_cap
    · obtain ⟨v, w, hv, hw, hadj, hleaves⟩ := exists_attachedStar_starLeaves hT (by omega)
      have hu_vw : 1 ≤ u_cap s(v, w) := hu s(v, w) (T.mem_edgeSet.mpr hadj)
      by_cases hfour :
          ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
            (B ∩ crossingPaths T v w P s t).card ≤ 4
      · obtain ⟨bins', hbins', -, hparts_ne, hcoarsen⟩ :=
          exists_contractStar_validLeafBinning hT hv hw hadj hleaves hu_vw hP bins hbins
        have hP' := isLeafPathSystem_survivingPaths hT hv hadj hleaves hP
        have hlt :
            tenColorMeasure (hT.isTree_contractStar hadj hleaves)
              (survivingPaths T v w P s t)
              (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) < n :=
          hn ▸ tenColorMeasure_contractStar_lt hT hv hadj hleaves hP
        obtain ⟨col₀, hresp', hvalid'⟩ := ih _ hlt (hT.isTree_contractStar hadj hleaves)
          (one_le_contractCap hu) (survivingPaths T v w P s t)
          (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) hP' bins' hbins' rfl
        have hcol₀ : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
            Set.InjOn col₀ ((B ∩ crossingPaths T v w P s t : Finset ι) : Set ι) :=
          fun a ha B hB ↦ injOn_crossingPaths_of_respectsLeafBins_contractStar hT hadj hleaves
            hcoarsen hresp' ha hB
        obtain ⟨col, hagree, hstar_inj⟩ := lem_bin_completion_a hP
          (fun a ha ↦ hbins_six a (hleaves a ha)) col₀ hcol₀ hfour
        have hresp := respectsLeafBins_of_contractStar_agree hT hv hadj hleaves hparts_ne
          hresp' hagree hstar_inj
        exact ⟨col, hresp,
          isValidPathColoring_of_contractStar hT hv hadj hleaves hP hbins_cap hvalid' hagree hresp⟩
      · by_cases hu1 : u_cap s(v, w) = 1
        · obtain ⟨bins', hbins', hparts_card, hparts_ne, -⟩ :=
            exists_contractStar_validLeafBinning hT hv hw hadj hleaves hu_vw hP bins hbins
          have hP' := isLeafPathSystem_survivingPaths hT hv hadj hleaves hP
          have hlt :
              tenColorMeasure (hT.isTree_contractStar hadj hleaves)
                (survivingPaths T v w P s t)
                (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) < n :=
            hn ▸ tenColorMeasure_contractStar_lt hT hv hadj hleaves hP
          obtain ⟨col₀, hresp', hvalid'⟩ := ih _ hlt (hT.isTree_contractStar hadj hleaves)
            (one_le_contractCap hu) (survivingPaths T v w P s t)
            (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) hP' bins' hbins' rfl
          have hsix : (crossingPaths T v w P s t).card ≤ 6 := by
            rw [card_crossingPaths_eq_edgeLoad hT hv hadj hleaves hP]
            have hvw_int := (hT.isInternalEdge_iff_mem_internalNodes).mpr ⟨hadj, hv, hw⟩
            have := hbins_int v w hvw_int
            omega
          have hinj_cross := injOn_crossingPaths_of_parts_card_le_one hT hv hadj hleaves hP
            (hu1 ▸ hparts_card) hresp'
          obtain ⟨col, hagree, hstar_inj⟩ := lem_bin_completion_b hP
            (fun a ha ↦ hbins_six a (hleaves a ha)) col₀ hsix hinj_cross
          have hresp := respectsLeafBins_of_contractStar_agree hT hv hadj hleaves hparts_ne
            hresp' hagree hstar_inj
          exact ⟨col, hresp,
            isValidPathColoring_of_contractStar hT hv hadj hleaves hP hbins_cap hvalid' hagree
              hresp⟩
        · push Not at hfour
          obtain ⟨a, ha, B, hB, hB5⟩ := hfour
          have hu2 : 2 ≤ u_cap s(v, w) := by omega
          obtain ⟨V', _, _, T', _, hT', u', s', t', bins', hu', hP', hbins', hmeas, hrestore⟩ :=
            exists_oneBinMove_step hT hv hw hadj hleaves hu hu2 hP hbins ha hB hB5
          have hlt : tenColorMeasure hT' P s' t' < n := by omega
          obtain ⟨col, hresp', hvalid'⟩ := ih _ hlt hT' hu' P s' t' hP' bins' hbins' rfl
          exact ⟨col, hrestore col hresp' hvalid'⟩

/-- Prescribed-bin 10-coloring theorem (`thm:ten` in bin-respecting form): on any finite tree `T`
with positive integer edge capacities `u_e ≥ 1`, any collection `P` of labeled paths joining pairs
of distinct leaves, and any prescribed leaf bin partitions `bins` satisfying:
(i) every bin has size at most `6`,
(ii) every leaf with incident edge `e` has at most `u_e` bins, and
(iii) every internal edge `e` has load at most `4 * u_e + 2`,
there exists a 10-coloring `col : ι → Fin 10` assigning pairwise distinct colors within each
prescribed bin and using at most `u_e` paths of any color on every edge `e`. -/
theorem thm_ten_bins {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u_cap : Sym2 V → ℕ} (hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
    (P : Finset ι) [DecidableEq ι] (s t : ι → V) (hP : IsLeafPathSystem T P s t)
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
    (hbins : IsValidLeafBinning T hT u_cap P s t bins) :
    ∃ col : ι → Fin 10,
      RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u_cap P s t col :=
  thm_ten_bins_aux (tenColorMeasure hT P s t) hT hu P s t hP bins hbins rfl

/-- Unconditional 10-coloring theorem for leaf-to-leaf tree paths (`thm:ten`): on any finite tree
`T` with positive integer edge capacities `u_e ≥ 1` and any finite collection `P` of labeled paths
joining pairs of distinct leaves, if every edge `e` is used by at most `4 * u_e + 2` paths in `P`,
then there exists a 10-coloring `col : ι → Fin 10` such that for every color and every edge `e`,
at most `u_e` paths of that color use `e`. -/
theorem thm_ten {V : Type u} {ι : Type v} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {u_cap : Sym2 V → ℕ} (hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
    (P : Finset ι) (s t : ι → V) (hP : IsLeafPathSystem T P s t)
    (hload : ∀ e ∈ T.edgeSet, edgeLoad hT s t P e ≤ 4 * u_cap e + 2) :
    ∃ col : ι → Fin 10, IsValidPathColoring T hT u_cap P s t col := by
  classical
  obtain ⟨bins, hbins, -⟩ := exists_initial_validLeafBinning hT hu P s t hP hload
  obtain ⟨col, -, hvalid⟩ := thm_ten_bins hT hu P s t hP bins hbins
  exact ⟨col, hvalid⟩

end MainTheorems

end Papers.arxiv_2609_07949
