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
import Papers.arxiv_2609_07949.Packing

/-!
# Leaf Binning, Crossing-Block Partition, and Contraction Bin Packing

This module formalizes the consecutive-six initial leaf binning, the attached-star crossing-block
partition (`crossingBlockPartition`) and contraction bin-packing reduction
(`exists_contractStar_validLeafBinning`), bin-injectivity transfer lemmas, and the star/single-edge
base case (`isValidPathColoring_of_card_internalNodes_le_one`), all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_07949.exists_consecutiveSix_finpartition`,
  `Papers.arxiv_2609_07949.exists_initial_validLeafBinning`: partitioning leaf-incident paths
  into consecutive bins of six (with at most one smaller remainder bin) and at most `u_e` bins.
- `Papers.arxiv_2609_07949.crossingBlockPartition`,
  `Papers.arxiv_2609_07949.mem_parts_crossingBlockPartition_iff`: partition of crossing paths
  into nonempty crossing remainders of the prescribed bins on `T.starLeaves v w`.
- `Papers.arxiv_2609_07949.exists_contractStar_validLeafBinning`: packing
  `crossingBlockPartition` via greedy pair-merging into at most `u s(v, w)` bins of size at most
  `6` at the contracted leaf `⟨v, _⟩` while keeping crossing blocks intact.
- `Papers.arxiv_2609_07949.inter_survivingPaths_eq_inter_crossingPaths`,
  `Papers.arxiv_2609_07949.subset_survivingPaths_of_notMem_starLeaves`,
  `Papers.arxiv_2609_07949.injOn_survivingPaths_of_respectsLeafBins_contractStar`,
  `Papers.arxiv_2609_07949.injOn_crossingPaths_of_respectsLeafBins_contractStar`,
  `Papers.arxiv_2609_07949.injOn_crossingPaths_of_parts_card_le_one`: transfer of bin-level
  and crossing-path injectivity from `T.contractStar v w` back to `T`.
- `Papers.arxiv_2609_07949.isValidPathColoring_of_card_internalNodes_le_one`: polymorphic
  capacity validity on trees with at most one internal node.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:trees` (lines 189--270).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Consecutive-Six Chunking and Initial Leaf Binning -/

section InitialBinning

/-- Every finite set `S` admits a `Finpartition S` into `(S.card + 5) / 6` nonempty bins of size
at most `6`, in which every bin except at most one has size `6`. Consequently, whenever
`S.card ≤ 6 * u`, at most `u` bins are used. -/
theorem exists_consecutiveSix_finpartition {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    ∃ B : Finpartition S,
      B.parts.card = (S.card + 5) / 6 ∧
      (∀ C ∈ B.parts, C.card ≤ 6) ∧
      (B.parts.filter fun C ↦ C.card ≠ 6).card ≤ 1 ∧
      ∀ u : ℕ, S.card ≤ 6 * u → B.parts.card ≤ u := by
  generalize hn : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    by_cases h0 : S = ∅
    · subst h0
      refine ⟨Finpartition.empty _, by simp, by simp, by simp, fun u _ ↦ by simp⟩
    · by_cases h6 : S.card ≤ 6
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
        have hpos : 1 ≤ S.card := hne.card_pos
        have hdiv : (S.card + 5) / 6 = 1 := by omega
        refine ⟨Finpartition.indiscrete h0, ?_, ?_, ?_, ?_⟩
        · simp [hdiv]
        · intro C hC
          rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
          exact hC ▸ h6
        · refine (Finset.card_filter_le _ _).trans ?_
          simp
        · intro u hu
          rw [Finpartition.indiscrete_parts, Finset.card_singleton]
          omega
      · obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ S.card)
        set S' := S \ C₀
        have hS'_card : S'.card = S.card - 6 := by
          rw [Finset.card_sdiff_of_subset hC₀_sub, hC₀_card]
        obtain ⟨B', hB'_card, hB'_six, hB'_rem, -⟩ := ih S'.card (by omega) S' rfl
        have hC₀_ne : C₀ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
        have hdj : Disjoint S' C₀ := Finset.sdiff_disjoint
        have hsup : S' ⊔ C₀ = S := Finset.sdiff_union_of_subset hC₀_sub
        let B : Finpartition S := B'.extend hC₀_ne hdj hsup
        have hB_card : B.parts.card = (S.card + 5) / 6 := by
          rw [Finpartition.card_extend, hB'_card, hS'_card]
          rw [← Nat.add_div_right _ (by decide : 0 < 6)]
          congr 1
          omega
        refine ⟨B, hB_card, ?_, ?_, ?_⟩
        · intro C hC
          rw [Finpartition.extend_parts, Finset.mem_insert] at hC
          rcases hC with rfl | hC'
          · omega
          · exact hB'_six C hC'
        · rw [Finpartition.extend_parts, Finset.filter_insert]
          simp only [hC₀_card, ne_eq, not_true_eq_false, ↓reduceIte]
          exact hB'_rem
        · intro u hu
          rw [hB_card]
          exact Nat.lt_succ_iff.mp
            ((Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (by omega))

/-- Initial leaf binning: on any finite tree with positive edge capacities `u_e ≥ 1` and any
leaf-to-leaf path collection `P` with edge load at most `4 * u_e + 2` on every edge, partitioning
the paths at each leaf into consecutive groups of six (with at most one smaller bin) yields a
`IsValidLeafBinning`. -/
theorem exists_initial_validLeafBinning {V ι : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u : Sym2 V → ℕ}
    (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e) (P : Finset ι) [DecidableEq ι] (s t : ι → V)
    (hP : IsLeafPathSystem T P s t)
    (hload : ∀ e ∈ T.edgeSet, edgeLoad hT s t P e ≤ 4 * u e + 2) :
    ∃ bins : ∀ a : V, Finpartition (pathsEndingAt P s t a),
      IsValidLeafBinning T hT u P s t bins ∧
      ∀ a ∈ T.leaves, ((bins a).parts.filter fun C ↦ C.card ≠ 6).card ≤ 1 := by
  choose bins hcard hsix hrem hbound using
    fun a : V ↦ exists_consecutiveSix_finpartition (pathsEndingAt P s t a)
  refine ⟨bins, isValidLeafBinning_iff.mpr ⟨fun a _ B hB ↦ hsix a B hB, ?_, ?_⟩,
    fun a _ ↦ hrem a⟩
  · intro a ha v hav
    have he : s(a, v) ∈ T.edgeSet := T.mem_edgeSet.mpr hav
    have hu_pos : 1 ≤ u s(a, v) := hu s(a, v) he
    have hload_av : (pathsEndingAt P s t a).card ≤ 4 * u s(a, v) + 2 := by
      rw [card_pathsEndingAt_eq_edgeLoad_leaf hT hP ha hav]
      exact hload s(a, v) he
    exact hbound a (u s(a, v)) (by omega)
  · intro x y hxy
    exact hload s(x, y) (T.mem_edgeSet.mpr ((T.isInternalEdge_def x y).mp hxy).1)

end InitialBinning

/-! ### 2. Crossing-Block Partition and Contraction Bin-Packing -/

section ContractionBinPacking

variable {V ι : Type*}

private theorem supIndep_starLeaves_crossing {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] (v w : V) (P : Finset ι) (s t : ι → V) :
    (T.starLeaves v w).SupIndep fun x ↦ pathsEndingAt P s t x ∩ crossingPaths T v w P s t := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  intro x₁ hx₁ x₂ hx₂ hne
  rw [Finset.mem_coe] at hx₁ hx₂
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨hend₁, hcross⟩ := Finset.mem_inter.mp hp₁
  obtain ⟨hend₂, -⟩ := Finset.mem_inter.mp hp₂
  obtain ⟨-, hs₁ | ht₁⟩ := mem_pathsEndingAt_iff.mp hend₁ <;>
    obtain ⟨-, hs₂ | ht₂⟩ := mem_pathsEndingAt_iff.mp hend₂
  · exact hne (hs₁.symm.trans hs₂)
  · subst hs₁ ht₂
    rcases (mem_crossingPaths_iff.mp hcross).2 with ⟨_, hnt⟩ | ⟨hns, _⟩
    · exact hnt hx₂
    · exact hns hx₁
  · subst ht₁ hs₂
    rcases (mem_crossingPaths_iff.mp hcross).2 with ⟨_, hnt⟩ | ⟨hns, _⟩
    · exact hnt hx₁
    · exact hns hx₂
  · exact hne (ht₁.symm.trans ht₂)

private theorem sup_starLeaves_crossing {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] (v w : V) (P : Finset ι) (s t : ι → V) :
    ((T.starLeaves v w).sup fun x ↦ pathsEndingAt P s t x ∩ crossingPaths T v w P s t) =
      crossingPaths T v w P s t := by
  rw [Finset.sup_eq_biUnion]
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨_, _, -, hp⟩
    exact hp
  · intro hp
    obtain ⟨hpP, ⟨hs, _⟩ | ⟨_, ht⟩⟩ := mem_crossingPaths_iff.mp hp
    · exact ⟨s p, hs, mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inl rfl⟩, hp⟩
    · exact ⟨t p, ht, mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inr rfl⟩, hp⟩

/-- Partition of `crossingPaths T v w P s t` into the nonempty crossing remainders
`B ∩ crossingPaths T v w P s t` of all prescribed bins `B ∈ (bins x).parts` at
`x ∈ T.starLeaves v w`. -/
def crossingBlockPartition (T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (v w : V) {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) :
    Finpartition (crossingPaths T v w P s t) :=
  (Finpartition.combine
    (fun x ↦ (bins x).restrict
      (Finset.inter_subset_left :
        pathsEndingAt P s t x ∩ crossingPaths T v w P s t ⊆ pathsEndingAt P s t x))
    (supIndep_starLeaves_crossing v w P s t)).copy (sup_starLeaves_crossing v w P s t)

@[simp]
theorem mem_parts_crossingBlockPartition_iff {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {v w : V} {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)} {C : Finset ι} :
    C ∈ (crossingBlockPartition T v w bins).parts ↔
      C.Nonempty ∧ ∃ x ∈ T.starLeaves v w, ∃ B ∈ (bins x).parts,
        B ∩ crossingPaths T v w P s t = C := by
  rw [crossingBlockPartition, Finpartition.copy_parts, Finpartition.combine_parts,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hC⟩
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hC
    obtain ⟨hne, B, hB, rfl⟩ := hC
    have hinter : B ⊓ (pathsEndingAt P s t x ∩ crossingPaths T v w P s t) =
        B ∩ crossingPaths T v w P s t := by
      ext p
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨hpB, _, hpc⟩ ↦ ⟨hpB, hpc⟩,
        fun ⟨hpB, hpc⟩ ↦ ⟨hpB, (bins x).subset hB hpB, hpc⟩⟩
    rw [hinter] at hne ⊢
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hne, x, hx, B, hB, rfl⟩
  · rintro ⟨hC_ne, x, hx, B, hB, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
    have hinter : B ⊓ (pathsEndingAt P s t x ∩ crossingPaths T v w P s t) =
        B ∩ crossingPaths T v w P s t := by
      ext p
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨hpB, _, hpc⟩ ↦ ⟨hpB, hpc⟩,
        fun ⟨hpB, hpc⟩ ↦ ⟨hpB, (bins x).subset hB hpB, hpc⟩⟩
    exact ⟨Finset.nonempty_iff_ne_empty.mp hC_ne, B, hB, hinter⟩

/-- Contracting an attached star `(v, w)` and packing `crossingBlockPartition T v w bins` via
greedy pair-merging produces a valid leaf binning `bins'` on `T.contractStar v w` that keeps
every crossing block `B ∩ crossingPaths T v w P s t` intact inside a single new bin at `⟨v, _⟩`
and retains the prescribed bins at every other leaf. -/
theorem exists_contractStar_validLeafBinning {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hv : v ∈ T.internalNodes) (hw : w ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {u : Sym2 V → ℕ} (hu_vw : 1 ≤ u s(v, w))
    {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
    (hbins : IsValidLeafBinning T hT u P s t bins) :
    ∃ bins' : ∀ z : T.contractStarVerts v w,
        Finpartition (pathsEndingAt (survivingPaths T v w P s t)
          (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) z),
      IsValidLeafBinning (T.contractStar v w) (hT.isTree_contractStar hadj hleaves)
        (contractCap T v w u) (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) bins' ∧
      (bins' ⟨v, T.self_mem_contractStarVerts v w⟩).parts.card ≤ u s(v, w) ∧
      (∀ z : T.contractStarVerts v w, z.1 ≠ v → (bins' z).parts = (bins z.1).parts) ∧
      ∀ x ∈ T.starLeaves v w, ∀ B ∈ (bins x).parts, (B ∩ crossingPaths T v w P s t).Nonempty →
        ∃ C ∈ (bins' ⟨v, T.self_mem_contractStarVerts v w⟩).parts,
          B ∩ crossingPaths T v w P s t ⊆ C := by
  obtain ⟨hbins_six, hbins_cap, hbins_int⟩ := isValidLeafBinning_iff.mp hbins
  set Q := crossingBlockPartition T v w bins
  have hQ_six : ∀ C ∈ Q.parts, C.card ≤ 6 := by
    intro C hC
    obtain ⟨_, x, hx, B, hB, rfl⟩ := mem_parts_crossingBlockPartition_iff.mp hC
    exact (Finset.card_le_card Finset.inter_subset_left).trans (hbins_six x (hleaves x hx) B hB)
  have hint_vw : T.IsInternalEdge v w :=
    (hT.isInternalEdge_iff_mem_internalNodes).mpr ⟨hadj, hv, hw⟩
  have hcross_card : (crossingPaths T v w P s t).card ≤ 4 * u s(v, w) + 2 := by
    rw [card_crossingPaths_eq_edgeLoad hT hv hadj hleaves hP]
    exact hbins_int v w hint_vw
  obtain ⟨R, hQR, hR_card, hR_six⟩ :=
    exists_coarsening_finpartition_le_six hu_vw Q hQ_six hcross_card
  let v₀ : T.contractStarVerts v w := ⟨v, T.self_mem_contractStarVerts v w⟩
  let bins' : ∀ z : T.contractStarVerts v w,
      Finpartition (pathsEndingAt (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) z) := fun z ↦
    if hzv : z.1 = v then
      R.copy (by
        have hzeq : z = v₀ := Subtype.ext hzv
        rw [hzeq, pathsEndingAt_survivingPaths_center hv hP])
    else
      (bins z.1).copy (pathsEndingAt_survivingPaths_of_ne hzv).symm
  have hparts_v₀ : (bins' v₀).parts = R.parts := by
    simp [bins', v₀]
  have hparts_ne : ∀ z : T.contractStarVerts v w, z.1 ≠ v →
      (bins' z).parts = (bins z.1).parts := fun z hzv ↦ by
    simp [bins', hzv]
  refine ⟨bins', isValidLeafBinning_iff.mpr ⟨?_, ?_, ?_⟩, hparts_v₀ ▸ hR_card, hparts_ne, ?_⟩
  · intro z hz C hC
    by_cases hzv : z.1 = v
    · have hzeq : z = v₀ := Subtype.ext hzv
      rw [hzeq, hparts_v₀] at hC
      exact hR_six C hC
    · rw [hparts_ne z hzv] at hC
      have hz_leaf : z.1 ∈ T.leaves :=
        ((mem_leaves_contractStar_iff hT hadj hleaves).mp hz).resolve_left
          (fun h ↦ hzv (congrArg Subtype.val h))
      exact hbins_six z.1 hz_leaf C hC
  · intro z hz y hzy
    by_cases hzv : z.1 = v
    · have hzeq : z = v₀ := Subtype.ext hzv
      subst hzeq
      rw [hparts_v₀, contractCap_apply, Sym2.map_mk]
      have hv₀_deg : (T.contractStar v w).degree v₀ = 1 := hT.degree_contractStar_center hadj
      obtain ⟨_, -, huniq⟩ :=
        mem_leaves_iff_isTerminalVertex.mp ((mem_leaves_iff).mpr hv₀_deg)
      have hw₀_adj : (T.contractStar v w).Adj v₀ ⟨w, T.target_mem_contractStarVerts v w⟩ :=
        (T.contractStar_adj v w v₀ _).mpr hadj
      have hy_eq : y = ⟨w, T.target_mem_contractStarVerts v w⟩ :=
        (huniq y hzy).trans (huniq _ hw₀_adj).symm
      rw [hy_eq]
      exact hR_card
    · rw [hparts_ne z hzv, contractCap_apply, Sym2.map_mk]
      have hz_leaf : z.1 ∈ T.leaves :=
        ((mem_leaves_contractStar_iff hT hadj hleaves).mp hz).resolve_left
          (fun h ↦ hzv (congrArg Subtype.val h))
      exact hbins_cap z.1 hz_leaf y.1 ((T.contractStar_adj v w z y).mp hzy)
  · intro x y hxy
    rw [edgeLoad_survivingPaths_eq hT hv hadj hleaves hP x y, contractCap_apply, Sym2.map_mk]
    exact hbins_int x.1 y.1 (isInternalEdge_of_contractStar hT hadj hleaves hxy)
  · intro x hx B hB hne
    rw [hparts_v₀]
    exact hQR (mem_parts_crossingBlockPartition_iff.mpr ⟨hne, x, hx, B, hB, rfl⟩)

/-- At any attached leaf `a ∈ T.starLeaves v w`, every path in `B ∈ (bins a).parts` is either
local or crossing, so `B ∩ survivingPaths T v w P s t = B ∩ crossingPaths T v w P s t`. -/
theorem inter_survivingPaths_eq_inter_crossingPaths {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] {v w a : V} (ha : a ∈ T.starLeaves v w)
    {P : Finset ι} {s t : ι → V} {bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)}
    {B : Finset ι} (hB : B ∈ (bins a).parts) :
    B ∩ survivingPaths T v w P s t = B ∩ crossingPaths T v w P s t := by
  ext p
  simp only [Finset.mem_inter, mem_survivingPaths_iff, mem_crossingPaths_iff]
  refine ⟨fun ⟨hpB, hpP, hnot_loc⟩ ↦ ⟨hpB, hpP, ?_⟩,
    fun ⟨hpB, hpP, hcross⟩ ↦ ⟨hpB, hpP, ?_⟩⟩
  · rcases (mem_pathsEndingAt_iff.mp ((bins a).subset hB hpB)).2 with rfl | rfl
    · exact Or.inl ⟨ha, fun ht ↦ hnot_loc ⟨ha, ht⟩⟩
    · exact Or.inr ⟨fun hs ↦ hnot_loc ⟨hs, ha⟩, ha⟩
  · rcases hcross with ⟨_, hnt⟩ | ⟨hns, _⟩
    · exact fun ⟨_, ht⟩ ↦ hnt ht
    · exact fun ⟨hs, _⟩ ↦ hns hs

/-- At any leaf `a ∈ T.leaves` outside `T.starLeaves v w`, every path ending at `a` survives the
star contraction, so `B ⊆ survivingPaths T v w P s t`. -/
theorem subset_survivingPaths_of_notMem_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] {v w a : V} (ha_not : a ∉ T.starLeaves v w)
    {P : Finset ι} {s t : ι → V} {bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)}
    {B : Finset ι} (hB : B ∈ (bins a).parts) :
    B ⊆ survivingPaths T v w P s t := by
  intro p hpB
  obtain ⟨hpP, hsa | hta⟩ := mem_pathsEndingAt_iff.mp ((bins a).subset hB hpB)
  · exact mem_survivingPaths_iff.mpr ⟨hpP, fun ⟨hs, _⟩ ↦ ha_not (hsa ▸ hs)⟩
  · exact mem_survivingPaths_iff.mpr ⟨hpP, fun ⟨_, ht⟩ ↦ ha_not (hta ▸ ht)⟩

/-- Any coloring `col₀ : ι → α` that respects the contracted bins `bins'` from
`exists_contractStar_validLeafBinning` assigns pairwise distinct colors to `B ∩ survivingPaths`
inside every prescribed bin `B` at every leaf of `T`. -/
theorem injOn_survivingPaths_of_respectsLeafBins_contractStar {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hv : v ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {bins' : ∀ z : T.contractStarVerts v w,
      Finpartition (pathsEndingAt (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) z)}
    (hparts_ne : ∀ z : T.contractStarVerts v w, z.1 ≠ v → (bins' z).parts = (bins z.1).parts)
    (hcoarsen : ∀ x ∈ T.starLeaves v w, ∀ B ∈ (bins x).parts,
      (B ∩ crossingPaths T v w P s t).Nonempty →
        ∃ C ∈ (bins' ⟨v, T.self_mem_contractStarVerts v w⟩).parts,
          B ∩ crossingPaths T v w P s t ⊆ C)
    {α : Type*} {col₀ : ι → α} (hresp' : RespectsLeafBins (T.contractStar v w) bins' col₀) :
    ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ survivingPaths T v w P s t : Finset ι) : Set ι) := by
  rw [respectsLeafBins_iff] at hresp'
  intro a ha B hB
  by_cases ha_star : a ∈ T.starLeaves v w
  · rw [inter_survivingPaths_eq_inter_crossingPaths ha_star hB]
    by_cases hne : (B ∩ crossingPaths T v w P s t).Nonempty
    · obtain ⟨C, hC, hsub⟩ := hcoarsen a ha_star B hB hne
      have hv₀_leaf : (⟨v, T.self_mem_contractStarVerts v w⟩ : T.contractStarVerts v w) ∈
          (T.contractStar v w).leaves :=
        (mem_leaves_contractStar_iff hT hadj hleaves).mpr (Or.inl rfl)
      exact (hresp' _ hv₀_leaf C hC).mono (Finset.coe_subset.mpr hsub)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · let z : T.contractStarVerts v w := ⟨a, (T.mem_contractStarVerts_iff).mpr ha_star⟩
    have hav : z.1 ≠ v := fun h ↦ (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (h ▸ ha))
    have hz_leaf : z ∈ (T.contractStar v w).leaves :=
      (mem_leaves_contractStar_iff hT hadj hleaves).mpr (Or.inr ha)
    have hB' : B ∈ (bins' z).parts := (hparts_ne z hav) ▸ hB
    exact (hresp' z hz_leaf B hB').mono (Finset.coe_subset.mpr Finset.inter_subset_left)

/-- Corollary: `RespectsLeafBins (T.contractStar v w) bins' col₀` gives pairwise distinct colors
on `B ∩ crossingPaths T v w P s t` for every `a ∈ T.starLeaves v w` and `B ∈ (bins a).parts`. -/
theorem injOn_crossingPaths_of_respectsLeafBins_contractStar {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {bins' : ∀ z : T.contractStarVerts v w,
      Finpartition (pathsEndingAt (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) z)}
    (hcoarsen : ∀ x ∈ T.starLeaves v w, ∀ B ∈ (bins x).parts,
      (B ∩ crossingPaths T v w P s t).Nonempty →
        ∃ C ∈ (bins' ⟨v, T.self_mem_contractStarVerts v w⟩).parts,
          B ∩ crossingPaths T v w P s t ⊆ C)
    {α : Type*} {col₀ : ι → α} (hresp' : RespectsLeafBins (T.contractStar v w) bins' col₀)
    {a : V} (ha : a ∈ T.starLeaves v w) {B : Finset ι} (hB : B ∈ (bins a).parts) :
    Set.InjOn col₀ ((B ∩ crossingPaths T v w P s t : Finset ι) : Set ι) := by
  rw [respectsLeafBins_iff] at hresp'
  by_cases hne : (B ∩ crossingPaths T v w P s t).Nonempty
  · obtain ⟨C, hC, hsub⟩ := hcoarsen a ha B hB hne
    have hv₀_leaf : (⟨v, T.self_mem_contractStarVerts v w⟩ : T.contractStarVerts v w) ∈
        (T.contractStar v w).leaves :=
      (mem_leaves_contractStar_iff hT hadj hleaves).mpr (Or.inl rfl)
    exact (hresp' _ hv₀_leaf C hC).mono (Finset.coe_subset.mpr hsub)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- When the contracted leaf `⟨v, _⟩` has at most `1` bin (in particular when `u s(v, w) = 1`),
all crossing paths lie in a single bin of `bins'` and therefore receive pairwise distinct colors
under any `RespectsLeafBins` coloring `col₀` of `T.contractStar v w`. -/
theorem injOn_crossingPaths_of_parts_card_le_one {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hv : v ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins' : ∀ z : T.contractStarVerts v w,
      Finpartition (pathsEndingAt (survivingPaths T v w P s t)
        (contractEnd T v w ∘ s) (contractEnd T v w ∘ t) z)}
    (hcard1 : (bins' ⟨v, T.self_mem_contractStarVerts v w⟩).parts.card ≤ 1)
    {α : Type*} {col₀ : ι → α} (hresp' : RespectsLeafBins (T.contractStar v w) bins' col₀) :
    Set.InjOn col₀ (crossingPaths T v w P s t : Set ι) := by
  rw [respectsLeafBins_iff] at hresp'
  let v₀ : T.contractStarVerts v w := ⟨v, T.self_mem_contractStarVerts v w⟩
  have hv₀_leaf : v₀ ∈ (T.contractStar v w).leaves :=
    (mem_leaves_contractStar_iff hT hadj hleaves).mpr (Or.inl rfl)
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, ← pathsEndingAt_survivingPaths_center hv hP] at hp₁ hp₂
  obtain ⟨C₁, hC₁, hp₁C⟩ := (bins' v₀).exists_mem hp₁
  obtain ⟨C₂, hC₂, hp₂C⟩ := (bins' v₀).exists_mem hp₂
  have hC_eq : C₁ = C₂ := Finset.card_le_one.mp hcard1 C₁ hC₁ C₂ hC₂
  exact hresp' v₀ hv₀_leaf C₁ hC₁ hp₁C (hC_eq ▸ hp₂C) heq

end ContractionBinPacking

/-! ### 3. Star and Single-Edge Base Case -/

section BaseCase

/-- On a star or single-edge tree (`T.internalNodes.card ≤ 1`), every edge is incident to at least
one leaf, so any coloring `col : ι → α` satisfying `RespectsLeafBins T bins col` automatically
satisfies `IsValidPathColoring T hT u P s t col` for any palette `α`. -/
theorem isValidPathColoring_of_card_internalNodes_le_one {V ι : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hint : T.internalNodes.card ≤ 1) {u : Sym2 V → ℕ}
    {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_cap : ∀ a ∈ T.leaves, ∀ v : V, T.Adj a v → (bins a).parts.card ≤ u s(a, v))
    {α : Type*} {col : ι → α} (hresp : RespectsLeafBins T bins col) :
    IsValidPathColoring T hT u P s t col := by
  rw [respectsLeafBins_iff] at hresp
  rw [isValidPathColoring_iff]
  have hno_int : ∀ x y : V, ¬T.IsInternalEdge x y :=
    hT.isClawTree_iff_no_internalEdge.mp (hT.isClawTree_iff_card_internalNodes_le_one.mpr hint)
  intro c e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : T.Adj x y := T.mem_edgeSet.mp he
    have hnot : ¬(x ∈ T.internalNodes ∧ y ∈ T.internalNodes) := fun hboth ↦
      hno_int x y (hT.isInternalEdge_iff_mem_internalNodes.mpr ⟨hxy, hboth.1, hboth.2⟩)
    by_cases hx : x ∈ T.leaves
    · exact colorLoad_leaf_edge_le_of_respectsLeafBins hT hP (hresp x hx) hx hxy
        (hbins_cap x hx y hxy) c
    · have hx_int : x ∈ T.internalNodes :=
        mem_internalNodes_iff.mpr (mt mem_leaves_iff.mpr hx)
      have hy_not_int : y ∉ T.internalNodes := fun hy_int ↦ hnot ⟨hx_int, hy_int⟩
      have hy : y ∈ T.leaves := by
        rw [mem_internalNodes_iff, not_not] at hy_not_int
        exact mem_leaves_iff.mpr hy_not_int
      rw [Sym2.eq_swap]
      exact colorLoad_leaf_edge_le_of_respectsLeafBins hT hP (hresp y hy) hy hxy.symm
        (hbins_cap y hy x hxy.symm) c

end BaseCase

end Papers.arxiv_2609_07949
