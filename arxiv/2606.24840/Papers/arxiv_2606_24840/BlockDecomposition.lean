module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.BlockDecompositionDefs

/-!
# Uniqueness, Pool Cardinalities, and Symplectic Bounds for Block Decompositions

This module proves uniqueness of the canonical paired-block decomposition (`decomposeCol_unique`),
free-pool cardinality identities (`length_freePool_eq_decomp`,
`length_freePool_eq_decomp_of_isSymplecticCol`), and symplectic block-start lower bounds
(`block_start_ge_of_isSymplecticCol`, `block_start_ge_of_symplecticTableau`) for
Olga Azenhas, *The inverse reduction map in the quantum Littlewood-Richardson bijection*
(`arXiv:2606.24840v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

private theorem pairwise_lt_range'_one_local (m : ℕ) :
    (List.range' 1 m).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega

/-! ### 1. Uniqueness of the canonical paired-block decomposition -/

private theorem range'_paired_of_even_len {a : List ℕ} (b len : ℕ) (hb : ¬ Even b)
    (hlen : Even len) (hsub : ∀ x ∈ List.range' b len, x ∈ a) :
    ∀ x ∈ List.range' b len, Nat.paritySwap x ∈ a := by
  intro x hx
  rcases List.mem_range'.mp hx with ⟨k, hk, hk_eq⟩
  simp only [Nat.one_mul] at hk_eq
  subst hk_eq
  apply hsub
  rw [List.mem_range']
  rcases hlen with ⟨m, rfl⟩
  by_cases hke : Even k
  · have hodd : ¬ Even (b + k) := by
      rcases hke with ⟨r, rfl⟩
      intro ⟨s, hs⟩; exact hb ⟨s - r, by omega⟩
    rw [Nat.paritySwap_apply_odd hodd]
    have hlt : k + 1 < m + m := by
      by_contra hge
      have hko : ¬ Even k := by rw [show k = m + m - 1 by omega]; intro ⟨r, hr⟩; omega
      exact hko hke
    exact ⟨k + 1, hlt, by omega⟩
  · have heven : Even (b + k) := by
      rcases Nat.even_or_odd k with hk_e | ⟨r, rfl⟩
      · exact absurd hk_e hke
      · rcases Nat.even_or_odd b with hb_e | ⟨s, rfl⟩
        · exact absurd hb_e hb
        · exact ⟨s + r + 1, by omega⟩
    rw [Nat.paritySwap_apply_even heven]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hke (h0 ▸ Even.zero)
    exact ⟨k - 1, by omega, by omega⟩

private theorem takeConsecRun_range'_append (isPaired : ℕ → Bool) (b len : ℕ) (rest : List ℕ)
    (h1 : ∀ x ∈ List.range' b len, isPaired x = true)
    (hstop : ∀ z rs, rest = z :: rs → ¬ (z = b + len ∧ isPaired z = true)) :
    takeConsecRun isPaired b (List.range' b len ++ rest) = (len, rest) := by
  induction len generalizing b with
  | zero =>
    simp only [List.range'_zero, List.nil_append]
    cases rest with
    | nil => simp
    | cons z rs =>
      simp only [takeConsecRun_cons]
      split_ifs with hif
      · exact absurd ⟨hif.1, hif.2⟩ (hstop z rs rfl)
      · rfl
  | succ len ih =>
    rw [List.range'_succ, List.cons_append, takeConsecRun_cons]
    have hbp : isPaired b = true := h1 b (List.mem_range'.mpr ⟨0, Nat.succ_pos _, by simp⟩)
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, hbp⟩ hn]
    have ih' := ih (b + 1)
      (fun x hx ↦ h1 x (by
        rcases List.mem_range'.mp hx with ⟨k, hk, hk_eq⟩
        exact List.mem_range'.mpr ⟨k + 1, by omega, by omega⟩))
      (fun z rs hzs ↦ by rw [show b + 1 + len = b + (len + 1) by omega]; exact hstop z rs hzs)
    rw [ih']

private theorem span_append_of_all_true {α : Type*} (p : α → Bool) (u v : List α)
    (hu : ∀ x ∈ u, p x = true) (hv : ∀ y ys, v = y :: ys → p y = false) :
    (u ++ v).span p = (u, v) := by
  induction u with
  | nil =>
    cases v with
    | nil => simp
    | cons y ys =>
      have hpy : p y = false := hv y ys rfl
      simp [List.span_eq_takeWhile_dropWhile, hpy]
  | cons x xs ih =>
    have hpx : p x = true := hu x (by simp)
    have ih' := ih (fun z hz ↦ hu z (by simp [hz]))
    simp only [List.span_eq_takeWhile_dropWhile] at ih' ⊢
    rw [List.cons_append, List.takeWhile_cons_of_pos hpx, List.dropWhile_cons_of_pos hpx]
    rcases Prod.mk.inj ih' with ⟨h1, h2⟩
    exact Prod.ext (congrArg (x :: ·) h1) h2

private theorem decomposeBlocksFuel_blocks_eq (isPaired : ℕ → Bool) (fuel : ℕ)
    (blks : List PairedBlock) (hlen : (blks.map PairedBlock.toList).flatten.length ≤ fuel)
    (hblks : ∀ blk ∈ blks,
      2 ≤ blk.len ∧
      (∀ x ∈ List.range' blk.start blk.len, isPaired x = true) ∧
      (∀ x ∈ blk.tail, isPaired x = false))
    (hsep : ∀ j (hj : j + 1 < blks.length),
      blks[j].tail = [] → blks[j].start + blks[j].len < blks[j + 1].start) :
    decomposeBlocksFuel isPaired fuel (blks.map PairedBlock.toList).flatten = blks := by
  induction blks generalizing fuel with
  | nil =>
    cases fuel <;> simp
  | cons blk blks ih =>
    rcases hblks blk (by simp) with ⟨hlen2, hrange_p, htail_p⟩
    have hrange_split : List.range' blk.start blk.len =
        blk.start :: List.range' (blk.start + 1) (blk.len - 1) := by
      conv_lhs => rw [show blk.len = (blk.len - 1) + 1 by omega, List.range'_succ]
    have hlen_pos : 0 < (List.map PairedBlock.toList (blk :: blks)).flatten.length := by
      simp only [List.map_cons, List.flatten_cons, List.length_append, PairedBlock.length_toList,
        PairedBlock.length_def]
      omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.map_cons, List.flatten_cons, PairedBlock.toList_def, List.append_assoc]
      rw [hrange_split, List.cons_append, decomposeBlocksFuel_succ_cons]
      have hbp : isPaired blk.start = true :=
        hrange_p blk.start (List.mem_range'.mpr ⟨0, by omega, by simp⟩)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hbp hn]
      have hstop : ∀ z rs, blk.tail ++ (blks.map PairedBlock.toList).flatten = z :: rs →
          ¬ (z = (blk.start + 1) + (blk.len - 1) ∧ isPaired z = true) := by
        intro z rs hcons
        cases htail_eq : blk.tail with
        | cons y ys =>
          rw [htail_eq, List.cons_append] at hcons
          cases hcons
          intro ⟨_, hzp⟩
          have hf := htail_p z (by simp [htail_eq])
          simp [hf] at hzp
        | nil =>
          rw [htail_eq, List.nil_append] at hcons
          cases hblks_eq : blks with
          | nil => simp [hblks_eq] at hcons
          | cons blk' blks' =>
            have hlen2' := (hblks blk' (by simp [hblks_eq])).1
            have hrange_split' : List.range' blk'.start blk'.len =
                blk'.start :: List.range' (blk'.start + 1) (blk'.len - 1) := by
              conv_lhs => rw [show blk'.len = (blk'.len - 1) + 1 by omega, List.range'_succ]
            rw [hblks_eq, List.map_cons, List.flatten_cons, PairedBlock.toList_def,
              List.append_assoc, hrange_split', List.cons_append] at hcons
            cases hcons
            have hlt := hsep 0 (by simp [hblks_eq]) (by simpa using htail_eq)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hblks_eq] at hlt
            omega
      have hrun_eq := takeConsecRun_range'_append isPaired (blk.start + 1) (blk.len - 1)
        (blk.tail ++ (blks.map PairedBlock.toList).flatten)
        (fun x hx ↦ hrange_p x (by
          rcases List.mem_range'.mp hx with ⟨k, hk, hk_eq⟩
          exact List.mem_range'.mpr ⟨k + 1, by omega, by omega⟩))
        hstop
      dsimp only
      rw [hrun_eq]
      have hspan_head : ∀ y ys, (blks.map PairedBlock.toList).flatten = y :: ys →
          (!isPaired y) = false := by
        intro y ys hcons
        cases hblks_eq : blks with
        | nil => simp [hblks_eq] at hcons
        | cons blk' blks' =>
          rcases hblks blk' (by simp [hblks_eq]) with ⟨hlen2', hrange_p', _⟩
          have hrange_split' : List.range' blk'.start blk'.len =
              blk'.start :: List.range' (blk'.start + 1) (blk'.len - 1) := by
            conv_lhs => rw [show blk'.len = (blk'.len - 1) + 1 by omega, List.range'_succ]
          rw [hblks_eq, List.map_cons, List.flatten_cons, PairedBlock.toList_def,
            List.append_assoc, hrange_split', List.cons_append] at hcons
          cases hcons
          simp [hrange_p' blk'.start (List.mem_range'.mpr ⟨0, by omega, by simp⟩)]
      have hspan_eq := span_append_of_all_true (fun x ↦ !isPaired x) blk.tail
        (blks.map PairedBlock.toList).flatten (fun x hx ↦ by simp [htail_p x hx]) hspan_head
      rw [hspan_eq]
      have hlen_sub : (blks.map PairedBlock.toList).flatten.length ≤ fuel := by
        simp only [List.map_cons, List.flatten_cons, List.length_append, PairedBlock.length_toList,
          PairedBlock.length_def] at hlen
        omega
      have ih' := ih fuel hlen_sub (fun blk' hblk' ↦ hblks blk' (by simp [hblk'])) fun j hj htail ↦
        hsep (j + 1) (by simp only [List.length_cons]; omega) (by simpa using htail)
      rw [ih', show blk.len - 1 + 1 = blk.len by omega]

/-- **Uniqueness (retraction)**: decomposing `d.toList` for any canonical `d` recovers `d`. -/
theorem decomposeCol_toList_of_isCanonical {d : SymplecticBlockDecomp} (hd : d.IsCanonical) :
    decomposeCol d.toList = d := by
  rw [decomposeCol_def]
  dsimp only
  set isPaired : ℕ → Bool := fun x ↦ decide (Nat.paritySwap x ∈ d.toList)
  have hblks_spec : ∀ blk ∈ d.blocks,
      2 ≤ blk.len ∧
      (∀ x ∈ List.range' blk.start blk.len, isPaired x = true) ∧
      (∀ x ∈ blk.tail, isPaired x = false) := by
    intro blk hblk
    rcases hd.2.2.2.1 blk hblk with ⟨hb_odd, hlen_even, hlen2, htail_not⟩
    refine ⟨hlen2, fun x hx ↦ ?_, fun x hx ↦ by simp [isPaired, htail_not x hx]⟩
    have hsub : ∀ z ∈ List.range' blk.start blk.len, z ∈ d.toList := by
      intro z hz
      rw [SymplecticBlockDecomp.toList_def, List.mem_append, List.mem_flatten]
      exact Or.inr ⟨blk.toList, List.mem_map.mpr ⟨blk, hblk, rfl⟩,
        by rw [PairedBlock.toList_def, List.mem_append]; exact Or.inl hz⟩
    simp [isPaired, range'_paired_of_even_len blk.start blk.len hb_odd hlen_even hsub x hx]
  have htail_head : ∀ y ys, (d.blocks.map PairedBlock.toList).flatten = y :: ys →
      (!isPaired y) = false := by
    intro y ys hcons
    cases hblks_eq : d.blocks with
    | nil => simp [hblks_eq] at hcons
    | cons blk' blks' =>
      have hspec := hblks_spec blk' (by simp [hblks_eq])
      have hrange_split' : List.range' blk'.start blk'.len =
          blk'.start :: List.range' (blk'.start + 1) (blk'.len - 1) := by
        conv_lhs => rw [show blk'.len = (blk'.len - 1) + 1 by omega, List.range'_succ]
      rw [hblks_eq, List.map_cons, List.flatten_cons, PairedBlock.toList_def,
        List.append_assoc, hrange_split', List.cons_append] at hcons
      cases hcons
      simp [hspec.2.1 blk'.start (List.mem_range'.mpr ⟨0, by omega, by simp⟩)]
  have hspan_eq : d.toList.span (fun x ↦ !isPaired x) =
      (d.headWord, (d.blocks.map PairedBlock.toList).flatten) := by
    rw [SymplecticBlockDecomp.toList_def]
    exact span_append_of_all_true (fun x ↦ !isPaired x) d.headWord
      (d.blocks.map PairedBlock.toList).flatten
      (fun x hx ↦ by simp [isPaired, hd.2.2.1 x hx]) htail_head
  rw [hspan_eq]
  have hlen : (d.blocks.map PairedBlock.toList).flatten.length ≤ d.toList.length := by
    rw [SymplecticBlockDecomp.toList_def, List.length_append]; omega
  rw [decomposeBlocksFuel_blocks_eq isPaired d.toList.length d.blocks hlen hblks_spec hd.2.2.2.2]

/-- **Uniqueness**: any canonical `SymplecticBlockDecomp` representing `a` equals `decomposeCol
a`. -/
theorem decomposeCol_unique {d : SymplecticBlockDecomp} {a : List ℕ} (hd : d.IsCanonical)
    (heq : d.toList = a) : d = decomposeCol a := by
  rw [← heq]
  exact (decomposeCol_toList_of_isCanonical hd).symm

/-! ### 2. Free-pool cardinality identities and symplectic block-start bounds -/

/-- Union cardinality identity: `|a ∪ s(a)| = 2 * a.length - (pairedSet a).length` for strictly
increasing `a`. -/
theorem card_union_paritySwap_eq {a : List ℕ} (ha : a.Pairwise (· < ·)) :
    (a.toFinset ∪ (a.map Nat.paritySwap).toFinset).card =
      2 * a.length - (pairedSet a).length := by
  classical
  have hnodup_map : (a.map Nat.paritySwap).Nodup := ha.nodup.map_on fun x _ y _ heq ↦ by
    simpa [paritySwap_involutive_nat] using congrArg Nat.paritySwap heq
  have hinter : a.toFinset ∩ (a.map Nat.paritySwap).toFinset = (pairedSet a).toFinset := by
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_map, mem_pairedSet_iff]
    exact ⟨fun ⟨hxa, y, hya, hy⟩ ↦ ⟨hxa, by simpa [← hy, paritySwap_involutive_nat] using hya⟩,
      fun ⟨hxa, hs⟩ ↦ ⟨hxa, Nat.paritySwap x, hs, paritySwap_involutive_nat x⟩⟩
  have hcard := Finset.card_union_add_card_inter a.toFinset (a.map Nat.paritySwap).toFinset
  rw [hinter, List.toFinset_card_of_nodup ha.nodup, List.toFinset_card_of_nodup hnodup_map,
    List.toFinset_card_of_nodup (pairwise_lt_pairedSet ha).nodup, List.length_map] at hcard
  have hle : (pairedSet a).length ≤ a.length := (pairedSet_sublist a).length_le
  omega

/-- Free-pool length identity in terms of `decomposeCol a` (additive form). -/
theorem length_freePool_add_two_mul_eq_decomp {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) :
    (freePool n a).length + 2 * a.length = 2 * n + (decomposeCol a).blockLenSum := by
  classical
  rw [length_freePool_eq_general ha, card_union_paritySwap_eq ha.2.1, blockLenSum_decomposeCol]
  have hle_paired : (pairedSet a).length ≤ a.length := (pairedSet_sublist a).length_le
  have hcard_le : (a.toFinset ∪ (a.map Nat.paritySwap).toFinset).card ≤ 2 * n := by
    have hU := Finset.card_le_card (union_paritySwap_subset_range ha)
    rwa [List.toFinset_card_of_nodup (pairwise_lt_range'_one_local (2 * n)).nodup,
      List.length_range'] at hU
  rw [card_union_paritySwap_eq ha.2.1] at hcard_le
  omega

/-- Free-pool length formula in terms of `decomposeCol a`. -/
theorem length_freePool_eq_decomp {n t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a) :
    (freePool n a).length = 2 * n + (decomposeCol a).blockLenSum - 2 * a.length := by
  have h := length_freePool_add_two_mul_eq_decomp ha; omega

/-- For any strict bounded symplectic column, `a.length ≤ n`. -/
theorem IsSymplecticCol.length_le_of_isStrictBoundedColumn {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) : a.length ≤ n := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · omega
  · have hle := hsym.le_last_add_one_div_two hpos
    have hmem : a[a.length - 1]'(Nat.sub_lt hpos Nat.one_pos) ≤ 2 * n :=
      (ha.2.2 _ (List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))).2
    omega

/-- Free-pool length formula `(freePool n a).length = 2 * n - 2 * a.length + blockLenSum` when
`a.length ≤ n` (in particular for all symplectic columns). -/
theorem length_freePool_eq_decomp_of_le {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hlen : a.length ≤ n) :
    (freePool n a).length = 2 * n - 2 * a.length + (decomposeCol a).blockLenSum := by
  have h := length_freePool_add_two_mul_eq_decomp ha; omega

/-- Free-pool length formula for strict bounded symplectic columns `a`. -/
theorem length_freePool_eq_decomp_of_isSymplecticCol {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) :
    (freePool n a).length = 2 * n - 2 * a.length + (decomposeCol a).blockLenSum :=
  length_freePool_eq_decomp_of_le ha (IsSymplecticCol.length_le_of_isStrictBoundedColumn ha hsym)

/-- When `blocks[j].tail = []` in a canonical decomposition, the gap before `blocks[j + 1]` is
at least `2`. -/
theorem block_start_add_len_add_two_le_of_isCanonical {d : SymplecticBlockDecomp}
    (hd : d.IsCanonical) {j : ℕ} (hj : j + 1 < d.blocks.length)
    (htail : d.blocks[j].tail = []) :
    d.blocks[j].start + d.blocks[j].len + 2 ≤ d.blocks[j + 1].start := by
  have hlt := hd.2.2.2.2 j hj htail
  have h1 := hd.2.2.2.1 d.blocks[j] (List.getElem_mem (by omega))
  have h2 := hd.2.2.2.1 d.blocks[j + 1] (List.getElem_mem hj)
  have hodd1 : ¬ Even (d.blocks[j].start + d.blocks[j].len) := by
    rcases h1.2.1 with ⟨k, hk⟩
    intro ⟨m, hm⟩
    exact h1.1 ⟨m - k, by omega⟩
  have hne : d.blocks[j].start + d.blocks[j].len + 1 ≠ d.blocks[j + 1].start := by
    intro heq
    apply h2.1
    rw [← heq]
    rcases Nat.even_or_odd (d.blocks[j].start + d.blocks[j].len) with he | ⟨k, hk⟩
    · exact absurd he hodd1
    · exact ⟨k + 1, by omega⟩
  omega

private theorem blocks_prefix_lt_length (blks : List PairedBlock) {j k : ℕ}
    (hj : j < blks.length) (hk : k < blks[j].len) :
    ((blks.take j).map PairedBlock.length).sum + k <
      (blks.map PairedBlock.toList).flatten.length := by
  induction blks generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.map_cons,
        List.flatten_cons, List.length_append, PairedBlock.length_toList, PairedBlock.length_def]
      simp only [List.getElem_cons_zero] at hk
      omega
    | succ j' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        List.length_append, PairedBlock.length_toList]
      have ih' := ih (j := j') (by simpa using hj) (by simpa using hk)
      omega

private theorem blocks_prefix_getElem (blks : List PairedBlock) {j k : ℕ}
    (hj : j < blks.length) (hk : k < blks[j].len) :
    (blks.map PairedBlock.toList).flatten[
        ((blks.take j).map PairedBlock.length).sum + k]'(blocks_prefix_lt_length blks hj hk) =
      blks[j].start + k := by
  induction blks generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.map_cons,
        List.flatten_cons, PairedBlock.toList_def, List.getElem_cons_zero] at hk ⊢
      have hk_b : k < (List.range' b.start b.len ++ b.tail).length := by
        simp [List.length_append, List.length_range']; omega
      have h1 : (List.range' b.start b.len ++ b.tail ++
          (bs.map PairedBlock.toList).flatten)[k]'(by simp [List.length_append]; omega) =
          (List.range' b.start b.len ++ b.tail)[k]'hk_b := List.getElem_append_left hk_b
      rw [h1, List.getElem_append_left (by simp [hk]), List.getElem_range']
      simp
    | succ j' =>
      have hj' : j' < bs.length := by simpa using hj
      have hk' : k < bs[j'].len := by simpa using hk
      have ih' := ih hj' hk'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        List.getElem_cons_succ]
      have hlen : b.toList.length = b.length := PairedBlock.length_toList b
      have hidx : b.length ≤ b.length + ((bs.take j').map PairedBlock.length).sum + k := by
        omega
      rw [List.getElem_append_right (by omega)]
      have heq : b.length + ((bs.take j').map PairedBlock.length).sum + k - b.toList.length =
          ((bs.take j').map PairedBlock.length).sum + k := by omega
      simp_rw [heq]; exact ih'

/-- Index lookup in `d.toList` at offset `d.prefixLen j + k` inside the `j`-th paired block. -/
theorem SymplecticBlockDecomp.getElem_toList_prefixLen (d : SymplecticBlockDecomp) {j k : ℕ}
    (hj : j < d.blocks.length) (hk : k < d.blocks[j].len) :
    ∃ (hlt : d.prefixLen j + k < d.toList.length),
      d.toList[d.prefixLen j + k]'hlt = d.blocks[j].start + k := by
  have hsub_lt := blocks_prefix_lt_length d.blocks hj hk
  have hlt : d.prefixLen j + k < d.toList.length := by
    rw [SymplecticBlockDecomp.prefixLen_def, SymplecticBlockDecomp.toList_def, List.length_append]
    omega
  refine ⟨hlt, ?_⟩
  simp only [SymplecticBlockDecomp.toList_def]
  rw [List.getElem_append_right (by rw [SymplecticBlockDecomp.prefixLen_def]; omega)]
  have heq : d.prefixLen j + k - d.headWord.length =
      ((d.blocks.take j).map PairedBlock.length).sum + k := by
    rw [SymplecticBlockDecomp.prefixLen_def]; omega
  simpa [heq] using blocks_prefix_getElem d.blocks hj hk

/-- **Symplectic block-start lower bound**: for any canonical decomposition `d` whose full
column `d.toList` satisfies `IsSymplecticCol`, the `j`-th paired block starts at
`d.blocks[j].start ≥ 2 * d.prefixLen j + d.blocks[j].len + 1`. -/
theorem block_start_ge_of_isCanonical_isSymplecticCol {d : SymplecticBlockDecomp}
    (hd : d.IsCanonical) (hsym : IsSymplecticCol d.toList) {j : ℕ}
    (hj : j < d.blocks.length) :
    2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start := by
  have hblk := hd.2.2.2.1 d.blocks[j] (List.getElem_mem hj)
  have hlen2 : 2 ≤ d.blocks[j].len := hblk.2.2.1
  obtain ⟨hlt, hget⟩ := d.getElem_toList_prefixLen hj (show d.blocks[j].len - 1 < d.blocks[j].len by
    omega)
  have hsym_k := hsym (d.prefixLen j + (d.blocks[j].len - 1)) hlt
  rw [hget] at hsym_k
  have hle : 2 * d.prefixLen j + d.blocks[j].len ≤ d.blocks[j].start := by omega
  have hne : 2 * d.prefixLen j + d.blocks[j].len ≠ d.blocks[j].start := by
    intro heq
    apply hblk.1
    rw [← heq]
    rcases hblk.2.1 with ⟨k, hk'⟩
    exact ⟨d.prefixLen j + k, by omega⟩
  omega

/-- **Symplectic block-start lower bound** for `(decomposeCol a).blocks`: if `a` is strictly
increasing, positive, and symplectic, then every block `j` satisfies `(decomposeCol
a).blocks[j].start ≥ 2 * (decomposeCol a).prefixLen j + len + 1`. -/
theorem block_start_ge_of_isSymplecticCol {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) (hsym : IsSymplecticCol a) {j : ℕ}
    (hj : j < (decomposeCol a).blocks.length) :
    2 * (decomposeCol a).prefixLen j + (decomposeCol a).blocks[j].len + 1 ≤
      (decomposeCol a).blocks[j].start := by
  have hd := isCanonical_decomposeCol ha hpos
  have hsym' : IsSymplecticCol (decomposeCol a).toList := by rwa [toList_decomposeCol]
  exact block_start_ge_of_isCanonical_isSymplecticCol hd hsym' hj

/-- **Symplectic block-start lower bound** specialized to a single-column symplectic Young
tableau `G : SymplecticTableau n (YoungDiagram.vertical t)`. -/
theorem block_start_ge_of_symplecticTableau {n t : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t)) {j : ℕ}
    (hj : j < (decomposeCol G.1.colList).blocks.length) :
    2 * (decomposeCol G.1.colList).prefixLen j + (decomposeCol G.1.colList).blocks[j].len + 1 ≤
      (decomposeCol G.1.colList).blocks[j].start :=
  block_start_ge_of_isSymplecticCol G.1.pairwise_lt_colList
    (fun x hx ↦ (G.1.mem_colList_bounds x hx).1)
    (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2) hj

/-! ### 3. Concrete decomposition witnesses -/

/-- Column `[1, 4, 5, 7, 10, 12]` has no paired blocks (`k = 0`). -/
theorem decomposeCol_witness_no_blocks :
    decomposeCol [1, 4, 5, 7, 10, 12] = ⟨[1, 4, 5, 7, 10, 12], []⟩ := by
  decide

/-- Single maximal paired block `[5, 6, 7, 8]` has empty `headWord` and `blocks = [⟨5, 4, []⟩]`. -/
theorem decomposeCol_witness_single_block :
    decomposeCol [5, 6, 7, 8] = ⟨[], [⟨5, 4, []⟩]⟩ := by
  decide

/-- Mixed column `[2, 3, 4, 5, 8, 9, 10]` decomposes as `headWord = [2]` and two paired blocks. -/
theorem decomposeCol_witness_mixed :
    decomposeCol [2, 3, 4, 5, 8, 9, 10] = ⟨[2], [⟨3, 2, [5, 8]⟩, ⟨9, 2, []⟩]⟩ := by
  decide

end Papers.arxiv_2606_24840
