module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_00693.IdentityOutcomeAndRuns

import Mathlib.Data.Fintype.Perm

/-!
# Flattening Preimage Enumeration via Composition Refinement

This module proves Corollary 2.1 (`arXiv:2603.00693v1`): ordered set partitions of `Fin n`
flattening to `π : Equiv.Perm (Fin n)` are in bijection with compositions `c : Composition n`
refining `runComposition π` (`Papers.arxiv_2603_00693.flattenPreimageEquiv`), yielding the exact
preimage count `2 ^ (n - runCount π)` (`Papers.arxiv_2603_00693.card_flatten_preimage`).

## Main declarations

- `Papers.arxiv_2603_00693.partitionOfComp`,
  `Papers.arxiv_2603_00693.compOfOrderedPartition`: maps between compositions and ordered set
  partitions induced by `π`.
- `Papers.arxiv_2603_00693.flattenPreimageEquiv`,
  `Papers.arxiv_2603_00693.card_flatten_preimage`: bijection with refining compositions and
  `|\mathrm{Flatten}^{-1}(\pi)| = 2^{n - k}` (`Corollary 2.1`).

## Source correspondence

- `Final.tex` (Section 2, `arXiv:2603.00693v1`):
  - Corollary 2.1: `flattenPreimageEquiv`,
    `card_flatten_preimage`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Counting `Flatten⁻¹(π)` via composition refinement (Corollary 2.1) -/

/-- Ordered set partition of `Fin n` induced by `π : Equiv.Perm (Fin n)` and a composition
`c : Composition n`. -/
noncomputable def partitionOfComp {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Composition n) :
    List (Finset (Fin n)) :=
  List.ofFn fun r : Fin c.length ↦
    Finset.univ.image fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j)

/-- Definitional unfolding of `partitionOfComp`. -/
theorem partitionOfComp_def {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Composition n) :
    partitionOfComp π c =
      List.ofFn fun r : Fin c.length ↦
        Finset.univ.image fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j) :=
  rfl

/-- The number of blocks in `partitionOfComp π c` equals `c.length`. -/
@[simp]
theorem partitionOfComp_length {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Composition n) :
    (partitionOfComp π c).length = c.length := by
  simp [partitionOfComp]

/-- Entrywise characterization of `partitionOfComp π c`. -/
theorem partitionOfComp_getElem {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Composition n)
    (r : ℕ) (hr : r < (partitionOfComp π c).length) :
    (partitionOfComp π c)[r] =
      Finset.univ.image fun j : Fin (c.blocksFun ⟨r, (partitionOfComp_length π c) ▸ hr⟩) ↦
        π (c.embedding ⟨r, (partitionOfComp_length π c) ▸ hr⟩ j) := by
  simp [partitionOfComp]

/-- `partitionOfComp π c` is always an ordered set partition of `Finset.univ`. -/
theorem partitionOfComp_isOrderedPartition {n : ℕ} (π : Equiv.Perm (Fin n))
    (c : Composition n) : BooleanChain.IsOrderedPartition Finset.univ (partitionOfComp π c) := by
  rw [BooleanChain.isOrderedPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [partitionOfComp, List.mem_ofFn] at hB
    rcases hB with ⟨r, rfl⟩
    exact Finset.Nonempty.image ⟨⟨0, blocksFun_pos c r⟩, Finset.mem_univ _⟩ _
  · rw [partitionOfComp, List.pairwise_ofFn]
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, heq⟩
    have h_emb : c.embedding r₂ j₂ = c.embedding r₁ j₁ := π.injective heq
    have h1 : c.blocksFinEquiv ⟨r₂, j₂⟩ = c.blocksFinEquiv ⟨r₁, j₁⟩ := h_emb
    have hsig : (⟨r₂, j₂⟩ : Σ r : Fin c.length, Fin (c.blocksFun r)) = ⟨r₁, j₁⟩ :=
      c.blocksFinEquiv.injective h1
    exact hne.ne (congrArg Sigma.fst hsig).symm
  · ext x
    rw [foldr_union_mem_iff, partitionOfComp]
    refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
    obtain ⟨⟨r, j⟩, hrx⟩ := c.blocksFinEquiv.surjective (π.symm x)
    refine ⟨_, List.mem_ofFn.mpr ⟨r, rfl⟩, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
    change π (c.blocksFinEquiv ⟨r, j⟩) = x
    rw [hrx, π.apply_symm_apply]

/-- The block cardinalities of `partitionOfComp π c` equal `c.blocks`. -/
theorem partitionOfComp_map_card {n : ℕ} (π : Equiv.Perm (Fin n))
    (c : Composition n) :
    (partitionOfComp π c).map Finset.card = c.blocks := by
  refine List.ext_getElem (by simp [partitionOfComp]) fun i hi₁ hi₂ ↦ ?_
  simp only [partitionOfComp, List.getElem_map, List.getElem_ofFn]
  have hinj : Function.Injective fun j : Fin (c.blocksFun ⟨i, hi₂⟩) ↦
      π (c.embedding ⟨i, hi₂⟩ j) :=
    fun j₁ j₂ h ↦ (c.embedding ⟨i, hi₂⟩).injective (π.injective h)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rfl

/-- Flattening `partitionOfComp π c` recovers `π` whenever `c ≤ runComposition π`. -/
theorem flattenPerm_partitionOfComp {n : ℕ} (π : Equiv.Perm (Fin n))
    {c : Composition n} (hc : c ≤ runComposition π) :
    flattenPerm (partitionOfComp π c) (partitionOfComp_isOrderedPartition π c) = π := by
  have hstrict := (le_runComposition_iff c π).mp hc
  have hsort : ∀ r : Fin c.length,
      (Finset.univ.image fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j)).sort (· ≤ ·) =
        List.ofFn fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j) := by
    intro r
    have hpw : (List.ofFn fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j)).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
        simp only [List.getElem_ofFn]
        exact ((hstrict r) (Fin.mk_lt_mk.mpr hab)).le
    have hnd : (List.ofFn fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j)).Nodup :=
      List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
        simp only [List.getElem_ofFn]
        exact ((hstrict r) (Fin.mk_lt_mk.mpr hab)).ne
    have hset : (List.ofFn fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j)).toFinset =
        Finset.univ.image fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j) := by
      ext y; simp [List.mem_ofFn]
    exact finset_sort_eq_of_pairwise hnd hpw hset
  ext s : 1
  rw [flattenPerm_apply]
  let r := c.index s
  let j := c.invEmbedding s
  have hlen_p : (partitionOfComp π c).length = c.length := by simp [partitionOfComp]
  let r' : Fin (partitionOfComp π c).length := ⟨r.1, hlen_p.symm ▸ r.isLt⟩
  have hcard_r' : (partitionOfComp π c)[r'.1].card = c.blocksFun r := by
    have hmap := congrArg (fun l : List ℕ ↦ l[r.1]?) (partitionOfComp_map_card π c)
    rw [List.getElem?_map, List.getElem?_eq_getElem r'.isLt, List.getElem?_eq_getElem r.isLt]
      at hmap
    exact Option.some.inj hmap
  have hsum_take : (((partitionOfComp π c).take r'.1).map Finset.card).sum = c.sizeUpTo r.1 := by
    rw [List.map_take, partitionOfComp_map_card π c]
    rfl
  have hs_val : (s : ℕ) = (((partitionOfComp π c).take r'.1).map Finset.card).sum + j.1 := by
    rw [hsum_take]
    have hemb : c.embedding r j = s := c.embedding_comp_inv s
    simpa [Composition.coe_embedding] using congrArg Fin.val hemb.symm
  let j' : Fin (partitionOfComp π c)[r'.1].card := ⟨j.1, hcard_r'.symm ▸ j.isLt⟩
  have hget := flattenList_getElem_eq_orderEmb (partitionOfComp_isOrderedPartition π c) r' j'
  have hget' : (flattenList (partitionOfComp π c))[s.1]'(by
      rw [length_flattenList (partitionOfComp_isOrderedPartition π c), Fintype.card_fin]
      exact s.isLt) = (partitionOfComp π c)[r'.1].orderEmbOfFin rfl j' := by
    convert hget using 2
  rw [hget', Finset.orderEmbOfFin_apply]
  have hblk_eq : (partitionOfComp π c)[r'.1] =
      Finset.univ.image fun j₀ : Fin (c.blocksFun r) ↦ π (c.embedding r j₀) := by
    simp [partitionOfComp, r']
  have hsort_r := hsort r
  simp only [← hblk_eq] at hsort_r
  have hget_sort : ((partitionOfComp π c)[r'.1].sort (· ≤ ·))[j'.1]'(by
      rw [Finset.length_sort]; exact j'.isLt) = π (c.embedding r j) := by
    conv_lhs =>
      arg 1
      rw [hsort_r]
    simp [j']
  change ((partitionOfComp π c)[r'.1].sort (· ≤ ·))[j'.1]'(by
      rw [Finset.length_sort]; exact j'.isLt) = π s
  rw [hget_sort, c.embedding_comp_inv s]

/-- Composition of `n` recording the block cardinalities of an ordered set partition `L` of
`Fin n`. -/
noncomputable def compOfOrderedPartition {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition Finset.univ L) : Composition n where
  blocks := L.map Finset.card
  blocks_pos := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨B, hBL, rfl⟩
    exact Finset.card_pos.mpr (hL.1 B hBL)
  blocks_sum := by
    rw [sum_map_card_of_isOrderedPartition hL, Fintype.card_fin]

/-- The length of `compOfOrderedPartition L hL` equals `L.length`. -/
@[simp]
theorem compOfOrderedPartition_length {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition Finset.univ L) :
    (compOfOrderedPartition L hL).length = L.length := by
  simp [Composition.length, compOfOrderedPartition]

/-- Block sizes of `compOfOrderedPartition L hL` equal the block cardinalities of `L`. -/
theorem compOfOrderedPartition_blocksFun {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition Finset.univ L)
    (r : Fin (compOfOrderedPartition L hL).length) :
    (compOfOrderedPartition L hL).blocksFun r =
      (L[r.1]'(by have := compOfOrderedPartition_length L hL; omega)).card := by
  dsimp [compOfOrderedPartition, Composition.blocksFun]
  exact List.getElem_map ..

/-- Prefix sums of `compOfOrderedPartition L hL` equal the sum of the first `k` block sizes. -/
theorem compOfOrderedPartition_sizeUpTo {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition Finset.univ L) (k : ℕ) :
    (compOfOrderedPartition L hL).sizeUpTo k = ((L.take k).map Finset.card).sum := by
  simp [Composition.sizeUpTo, compOfOrderedPartition, List.map_take]

/-- Bijection between ordered set partitions of `Fin n` flattening to `π` and compositions
refining `runComposition π`. -/
noncomputable def flattenPreimageEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {L : List (Finset (Fin n)) //
      ∃ hL : BooleanChain.IsOrderedPartition Finset.univ L, flattenPerm L hL = π} ≃
      {c : Composition n // c ≤ runComposition π} where
  toFun L := ⟨compOfOrderedPartition L.1 L.2.1, (le_runComposition_iff _ π).mpr fun r ↦ by
    let hL := L.2.1
    let c := compOfOrderedPartition L.1 hL
    have hlen : c.length = L.1.length := compOfOrderedPartition_length L.1 hL
    let r' : Fin L.1.length := ⟨r.1, by rw [← hlen]; exact r.isLt⟩
    have hblk_eq : c.blocksFun r = L.1[r'.1].card :=
      compOfOrderedPartition_blocksFun L.1 hL r
    have htake : c.sizeUpTo r.1 = ((L.1.take r'.1).map Finset.card).sum :=
      compOfOrderedPartition_sizeUpTo L.1 hL r.1
    have hpi : ∀ y : Fin n, π y = flattenPerm L.1 hL y := fun y ↦ by rw [L.2.2]
    intro j₁ j₂ hj
    have heq_f : ∀ j : Fin (c.blocksFun r),
        π (c.embedding r j) =
          L.1[r'.1].orderEmbOfFin rfl ⟨j.1, by simp [← hblk_eq]⟩ := by
      intro j
      rw [hpi, flattenPerm_apply]
      have hidx : (c.embedding r j : ℕ) = ((L.1.take r'.1).map Finset.card).sum + j.1 := by
        simp [Composition.coe_embedding, htake]
      have hget := flattenList_getElem_eq_orderEmb hL r' ⟨j.1, by simp [← hblk_eq]⟩
      convert hget using 2
    change π (c.embedding r j₁) < π (c.embedding r j₂)
    rw [heq_f j₁, heq_f j₂]
    exact (L.1[r'.1].orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hj)⟩
  invFun c := ⟨partitionOfComp π c.1, partitionOfComp_isOrderedPartition π c.1,
    flattenPerm_partitionOfComp π c.2⟩
  left_inv := by
    rintro ⟨L, hL, hflat⟩
    apply Subtype.ext
    dsimp only
    let c := compOfOrderedPartition L hL
    have hlen : c.length = L.length := compOfOrderedPartition_length L hL
    have hlen_p : (partitionOfComp π c).length = L.length := by
      simpa [partitionOfComp] using hlen
    have hpi : ∀ y : Fin n, π y = flattenPerm L hL y := fun y ↦ by rw [hflat]
    refine List.ext_getElem hlen_p fun i hi₁ hi₂ ↦ ?_
    simp only [partitionOfComp, List.getElem_ofFn]
    let r : Fin c.length := ⟨i, by omega⟩
    let r' : Fin L.length := ⟨i, hi₂⟩
    have hblk_eq : c.blocksFun r = L[r'.1].card :=
      compOfOrderedPartition_blocksFun L hL r
    have htake : c.sizeUpTo r.1 = ((L.take r'.1).map Finset.card).sum :=
      compOfOrderedPartition_sizeUpTo L hL r.1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hpi, flattenPerm_apply]
      have hidx : (c.embedding r j : ℕ) = ((L.take r'.1).map Finset.card).sum + j.1 := by
        simp [Composition.coe_embedding, htake]
      have hj_lt : j.1 < L[r'.1].card := by rw [← hblk_eq]; exact j.isLt
      have hget := flattenList_getElem_eq_orderEmb hL r' ⟨j.1, hj_lt⟩
      have hmem := Finset.orderEmbOfFin_mem L[r'.1] rfl ⟨j.1, hj_lt⟩
      have heq_x : (flattenList L)[(c.embedding r j : ℕ)]'(by
          rw [length_flattenList hL, Fintype.card_fin]; exact (c.embedding r j).isLt) =
          L[r'.1].orderEmbOfFin rfl ⟨j.1, hj_lt⟩ := by
        convert hget using 2
      rw [heq_x]
      exact hmem
    · intro hx
      obtain ⟨j, hj_eq⟩ := (L[r'.1].orderIsoOfFin rfl).surjective ⟨x, hx⟩
      have hj_val : L[r'.1].orderEmbOfFin rfl j = x := by
        simpa [Finset.coe_orderIsoOfFin_apply] using congrArg Subtype.val hj_eq
      have hj_lt : j.1 < c.blocksFun r := by simp [hblk_eq]
      refine ⟨⟨j.1, hj_lt⟩, ?_⟩
      rw [hpi, flattenPerm_apply]
      have hidx : (c.embedding r ⟨j.1, hj_lt⟩ : ℕ) =
          ((L.take r'.1).map Finset.card).sum + j.1 := by
        simp [Composition.coe_embedding, htake]
      have hget := flattenList_getElem_eq_orderEmb hL r' j
      have heq_x : (flattenList L)[(c.embedding r ⟨j.1, hj_lt⟩ : ℕ)]'(by
          rw [length_flattenList hL, Fintype.card_fin]
          exact (c.embedding r ⟨j.1, hj_lt⟩).isLt) =
          L[r'.1].orderEmbOfFin rfl j := by
        convert hget using 2
      rw [heq_x, hj_val]
  right_inv c := by
    dsimp only
    apply Subtype.ext
    apply Composition.ext
    exact partitionOfComp_map_card π c.1

/-- Forward evaluation of `flattenPreimageEquiv`. -/
@[simp]
theorem flattenPreimageEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (L : {L : List (Finset (Fin n)) //
      ∃ hL : BooleanChain.IsOrderedPartition Finset.univ L, flattenPerm L hL = π}) :
    (flattenPreimageEquiv π L).1 = compOfOrderedPartition L.1 L.2.1 :=
  rfl

/-- Inverse evaluation of `flattenPreimageEquiv`. -/
@[simp]
theorem flattenPreimageEquiv_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (c : {c : Composition n // c ≤ runComposition π}) :
    ((flattenPreimageEquiv π).symm c).1 = partitionOfComp π c.1 :=
  rfl

/-- **Corollary 2.1**: for `1 ≤ n` and any permutation `π : Equiv.Perm (Fin n)`, the number of
ordered set partitions of `Fin n` flattening to `π` equals `2 ^ (n - runCount π)`. -/
theorem card_flatten_preimage {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    Nat.card {L : List (Finset (Fin n)) //
      ∃ hL : BooleanChain.IsOrderedPartition Finset.univ L, flattenPerm L hL = π} =
      2 ^ (n - runCount π) := by
  rw [Nat.card_congr (flattenPreimageEquiv π), Nat.card_eq_fintype_card, Fintype.card_subtype]
  let e : Composition n ≃ Finset (Fin (n - 1)) :=
    (compositionEquiv n).trans (compositionAsSetEquiv n)
  have hcomp_iff : ∀ c : Composition n, c ≤ runComposition π ↔ permDescentIndices π ⊆ e c := by
    intro c
    have hrun : e (runComposition π) = permDescentIndices π := by
      dsimp only [e]
      rw [runComposition_def]
      simp
    rw [← OrderDual.toDual_le_toDual (a := runComposition π) (b := c),
      (Composition.internalBoundariesOrderIso n).le_iff_le.symm]
    simp only [Composition.internalBoundariesOrderIso_apply, OrderDual.ofDual_toDual]
    change e (runComposition π) ⊆ e c ↔ permDescentIndices π ⊆ e c
    rw [hrun]
  have heq_filter : (Finset.univ.filter fun c : Composition n ↦ c ≤ runComposition π).card =
      (Finset.univ.filter fun s : Finset (Fin (n - 1)) ↦ permDescentIndices π ⊆ s).card := by
    refine Finset.card_bij (fun c _ ↦ e c)
      (fun c hc ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hcomp_iff c).mp (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          (hcomp_iff (e.symm s)).mpr (by simpa using (Finset.mem_filter.mp hs).2)⟩,
        e.apply_symm_apply s⟩)
  rw [heq_filter]
  have heq_pow :
      (Finset.univ.filter fun s : Finset (Fin (n - 1)) ↦ permDescentIndices π ⊆ s).card =
        ((permDescentIndices π)ᶜ.powerset).card := by
    refine Finset.card_bij (fun s _ ↦ s \ permDescentIndices π)
      (fun s _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_compl] at hx ⊢
        exact hx.2)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hsub1 : permDescentIndices π ⊆ s₁ := (Finset.mem_filter.mp hs₁).2
        have hsub2 : permDescentIndices π ⊆ s₂ := (Finset.mem_filter.mp hs₂).2
        have h := congrArg (· ∪ permDescentIndices π) heq
        simpa [Finset.sdiff_union_of_subset hsub1, Finset.sdiff_union_of_subset hsub2] using h)
      (fun t ht ↦ ⟨t ∪ permDescentIndices π, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.subset_union_right⟩, by
        have hdisj : Disjoint t (permDescentIndices π) := by
          rw [Finset.disjoint_left]
          intro x hxt hxD
          exact (Finset.mem_compl.mp (Finset.mem_powerset.mp ht hxt)) hxD
        rw [Finset.union_sdiff_cancel_right hdisj]⟩)
  have hn0 : n ≠ 0 := by omega
  rw [heq_pow, Finset.card_powerset, Finset.card_compl, Fintype.card_fin,
    card_permDescentIndices, runCount_eq]
  simp only [hn0, ↓reduceIte]
  congr 1
  omega

end Papers.arxiv_2603_00693
