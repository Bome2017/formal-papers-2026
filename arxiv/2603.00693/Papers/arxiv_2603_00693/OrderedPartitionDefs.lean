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

public import Papers.arxiv_2603_00693.FubiniRankings
public import PaperLib.Combinatorics.Enumerative.BooleanChainSum

/-!
# Ordered Set Partitions Associated to Fubini Rankings

This module establishes the bijection `Papers.arxiv_2603_00693.fubiniEquivOrderedPartition`
between Fubini rankings on `Fin n → Fin n` and ordered set partitions of `Fin n`
(`BooleanChain.IsOrderedPartition Finset.univ`), together with the Ranks Lemma (`Lemma 2.3`) and
the bundled equivalence characterizations (`Proposition 2.1`).

## Main declarations

- `Papers.arxiv_2603_00693.distinctRanksList`,
  `Papers.arxiv_2603_00693.orderedPartitionOfFubini`: sorted distinct ranks and ordered
  tie-block partition associated to `α : Fin n → Fin n`.
- `Papers.arxiv_2603_00693.fubiniOfOrderedPartition`,
  `Papers.arxiv_2603_00693.fubiniOfOrderedPartition_isFubiniRanking`,
  `Papers.arxiv_2603_00693.fubiniEquivOrderedPartition`: inverse construction and explicit
  bijection (`Lemma 2.2`).
- `Papers.arxiv_2603_00693.ranks_eq_sum_card_blocks`,
  `Papers.arxiv_2603_00693.prop_equivalent_characterizations`: partial-sum rank formula
  (`Lemma 2.3`) and equivalence of the three characterizations (`Proposition 2.1`).

## Source correspondence

- `Final.tex` (Section 2, `arXiv:2603.00693v1`):
  - Lemma 2.2:
    `fubiniEquivOrderedPartition`.
  - Lemma 2.3:
    `ranks_eq_sum_card_blocks`.
  - Proposition 2.1:
    `prop_equivalent_characterizations`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics

/-! ### Sorted ranks and ordered set partitions -/

/-- Sorted list of distinct ranks occurring in `α : Fin n → Fin n`. -/
def distinctRanksList {n : ℕ} (α : Fin n → Fin n) : List (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ 0 < prefCount α j).sort (· ≤ ·)

/-- Definitional unfolding of `distinctRanksList`. -/
theorem distinctRanksList_def {n : ℕ} (α : Fin n → Fin n) :
    distinctRanksList α = (Finset.univ.filter fun j : Fin n ↦ 0 < prefCount α j).sort (· ≤ ·) :=
  rfl

/-- Membership characterization for `distinctRanksList`:
`r ∈ distinctRanksList α ↔ 0 < prefCount α r`. -/
@[simp, grind =]
theorem mem_distinctRanksList {n : ℕ} {α : Fin n → Fin n} {r : Fin n} :
    r ∈ distinctRanksList α ↔ 0 < prefCount α r := by
  rw [distinctRanksList_def, Finset.mem_sort, Finset.mem_filter]
  simp

/-- `distinctRanksList α` has no duplicate entries. -/
theorem nodup_distinctRanksList {n : ℕ} (α : Fin n → Fin n) : (distinctRanksList α).Nodup :=
  Finset.sort_nodup _ _

/-- `distinctRanksList α` is strictly increasing. -/
theorem pairwise_lt_distinctRanksList {n : ℕ} (α : Fin n → Fin n) :
    (distinctRanksList α).Pairwise (· < ·) := by
  have hle : (distinctRanksList α).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (distinctRanksList α).Nodup := nodup_distinctRanksList α
  exact List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦
    lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hle) a b ha hb hab)
      ((List.pairwise_iff_getElem.mp hnd) a b ha hb hab)

/-- Ordered set partition associated to `α : Fin n → Fin n`, grouping competitors by rank in
increasing order of rank. -/
def orderedPartitionOfFubini {n : ℕ} (α : Fin n → Fin n) : List (Finset (Fin n)) :=
  (distinctRanksList α).map fun r ↦ Finset.univ.filter fun i : Fin n ↦ α i = r

/-- Definitional unfolding of `orderedPartitionOfFubini`. -/
theorem orderedPartitionOfFubini_def {n : ℕ} (α : Fin n → Fin n) :
    orderedPartitionOfFubini α =
      (distinctRanksList α).map fun r ↦ Finset.univ.filter fun i : Fin n ↦ α i = r :=
  rfl

/-- The length of `orderedPartitionOfFubini α` equals `(distinctRanksList α).length`. -/
@[simp]
theorem length_orderedPartitionOfFubini {n : ℕ} (α : Fin n → Fin n) :
    (orderedPartitionOfFubini α).length = (distinctRanksList α).length := by
  simp [orderedPartitionOfFubini_def]

/-- Entrywise characterization of `orderedPartitionOfFubini α`. -/
theorem getElem_orderedPartitionOfFubini {n : ℕ} (α : Fin n → Fin n)
    (i : ℕ) (hi : i < (orderedPartitionOfFubini α).length) :
    (orderedPartitionOfFubini α)[i] =
      Finset.univ.filter fun c : Fin n ↦ α c = (distinctRanksList α)[i]'(by
        simpa [orderedPartitionOfFubini_def] using hi) := by
  simp [orderedPartitionOfFubini_def]

/-- Membership characterization for `List.foldr (· ∪ ·) ∅` on finsets. -/
theorem foldr_union_mem_iff {ι : Type*} [DecidableEq ι] (l : List (Finset ι)) (a : ι) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ l, a ∈ B := by
  induction l with
  | nil => simp
  | cons B Bs ih => simp [ih]

/-- Cardinality of `List.foldr (· ∪ ·) ∅` equals the sum of block cardinalities for pairwise
disjoint finset lists. -/
theorem foldr_union_card_eq_sum {ι : Type*} [DecidableEq ι]
    (l : List (Finset ι)) (hl : l.Pairwise Disjoint) :
    (l.foldr (· ∪ ·) (∅ : Finset ι)).card = (l.map Finset.card).sum := by
  induction l with
  | nil => simp
  | cons B Bs ih =>
    rcases List.pairwise_cons.mp hl with ⟨hdisj, hpw_Bs⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hdisj_fold : Disjoint B (Bs.foldr (· ∪ ·) (∅ : Finset ι)) := by
      rw [Finset.disjoint_left]
      intro a haB haF
      rcases (foldr_union_mem_iff Bs a).mp haF with ⟨C, hC, haC⟩
      exact Finset.disjoint_left.mp (hdisj C hC) haB haC
    rw [Finset.card_union_of_disjoint hdisj_fold, ih hpw_Bs]

/-- `orderedPartitionOfFubini α` is an ordered set partition of `Finset.univ`. -/
theorem orderedPartitionOfFubini_isOrderedPartition {n : ℕ} (α : Fin n → Fin n) :
    BooleanChain.IsOrderedPartition (Finset.univ : Finset (Fin n))
      (orderedPartitionOfFubini α) := by
  rw [BooleanChain.isOrderedPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [orderedPartitionOfFubini] at hB
    rcases List.mem_map.mp hB with ⟨r, hr, rfl⟩
    rw [distinctRanksList, Finset.mem_sort, Finset.mem_filter] at hr
    simpa [prefCount_def] using Finset.card_pos.mp hr.2
  · rw [orderedPartitionOfFubini, List.pairwise_map]
    have hnodup : (distinctRanksList α).Nodup := Finset.sort_nodup _ _
    refine hnodup.imp fun {r₁ r₂} hne ↦ ?_
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne (((Finset.mem_filter.mp hi₁).2).symm.trans (Finset.mem_filter.mp hi₂).2)
  · ext i
    rw [orderedPartitionOfFubini, foldr_union_mem_iff]
    refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨_, List.mem_map.mpr ⟨α i, ?_, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    rw [distinctRanksList, Finset.mem_sort, Finset.mem_filter, prefCount_def]
    exact ⟨Finset.mem_univ _, Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩

/-- Prefix sum of block sizes of an ordered partition of `Finset.univ` up to index `k < L.length`
is strictly less than `Fintype.card ι`. -/
theorem list_sum_lt_of_mem_idx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : List (Finset ι)} (hne : ∀ B ∈ L, B.Nonempty) (hpw : L.Pairwise Disjoint)
    (_hfold : L.foldr (· ∪ ·) ∅ = Finset.univ)
    {k : ℕ} (hk : k < L.length) :
    ((L.take k).map Finset.card).sum < Fintype.card ι := by
  have htake_pw : (L.take k).Pairwise Disjoint := hpw.sublist (List.take_sublist k L)
  have hfold_take : (L.take k).foldr (· ∪ ·) (∅ : Finset ι) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hdrop_ne : L.drop k ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at hlen
      omega
    obtain ⟨B, Bs, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hB_mem : B ∈ L := by
      have : B ∈ L.drop k := hdrop_eq ▸ List.mem_cons_self ..
      exact (List.drop_sublist k L).mem this
    obtain ⟨x, hxB⟩ := hne B hB_mem
    have hx_take : x ∈ (L.take k).foldr (· ∪ ·) (∅ : Finset ι) := by
      rw [heq]; exact Finset.mem_univ x
    rcases (foldr_union_mem_iff (L.take k) x).mp hx_take with ⟨C, hC_take, hxC⟩
    have hL_pw : (L.take k ++ B :: Bs).Pairwise Disjoint := by
      rwa [← hdrop_eq, List.take_append_drop]
    have hdisj := (List.pairwise_append.mp hL_pw).2.2 C hC_take B (List.mem_cons_self ..)
    exact Finset.disjoint_left.mp hdisj hxC hxB
  calc ((L.take k).map Finset.card).sum
      = ((L.take k).foldr (· ∪ ·) (∅ : Finset ι)).card :=
        (foldr_union_card_eq_sum (L.take k) htake_pw).symm
    _ < (Finset.univ : Finset ι).card := Finset.card_lt_card hfold_take
    _ = Fintype.card ι := Finset.card_univ

/-- Every element `a ∈ S` belongs to a unique block `L[k]` of an ordered partition `L` of `S`. -/
theorem existsUnique_idx_mem_of_isOrderedPartition {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {L : List (Finset ι)} (hL : BooleanChain.IsOrderedPartition S L)
    {a : ι} (ha : a ∈ S) :
    ∃! k : Fin L.length, a ∈ L[k.1] := by
  rcases hL with ⟨_, hpw, hfold⟩
  rw [← hfold, foldr_union_mem_iff] at ha
  rcases ha with ⟨B, hBL, haB⟩
  obtain ⟨k, hk, hBk⟩ := List.mem_iff_getElem.mp hBL
  refine ⟨⟨k, hk⟩, by simpa [hBk] using haB, ?_⟩
  rintro ⟨k', hk'⟩ ha'
  apply Fin.ext
  by_contra hne
  have hdisj : Disjoint L[k'] L[k] := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw) k' k hk' hk hlt
    · exact ((List.pairwise_iff_getElem.mp hpw) k k' hk hk' hgt).symm
  exact Finset.disjoint_left.mp hdisj ha' (hBk ▸ haB)

/-- Inverse construction from an ordered set partition `L` of `Fin n` to a Fubini ranking
`Fin n → Fin n`: assigns to competitor `i` the cumulative cardinality of blocks strictly
preceding the block containing `i`. -/
noncomputable def fubiniOfOrderedPartition {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition (Finset.univ : Finset (Fin n)) L) : Fin n → Fin n :=
  fun i ↦
    let k := (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ i)).choose
    ⟨((L.take k.1).map Finset.card).sum,
      (list_sum_lt_of_mem_idx hL.1 hL.2.1 hL.2.2 k.isLt).trans_eq (Fintype.card_fin n)⟩

private lemma sum_take_orderedPartitionOfFubini_card_eq {n : ℕ} (α : Fin n → Fin n)
    (i : Fin (distinctRanksList α).length) :
    (((orderedPartitionOfFubini α).take i.1).map Finset.card).sum =
      (Finset.univ.filter fun c : Fin n ↦ α c < (distinctRanksList α)[i.1]).card := by
  set r : Fin n := (distinctRanksList α)[i.1]
  have htake_map : (orderedPartitionOfFubini α).take i.1 =
      ((distinctRanksList α).take i.1).map fun q ↦ Finset.univ.filter fun c : Fin n ↦ α c = q := by
    rw [orderedPartitionOfFubini, List.map_take]
  rw [htake_map, List.map_map]
  have htake_eq : ((distinctRanksList α).take i.1).foldr
      (fun q s ↦ (Finset.univ.filter fun c : Fin n ↦ α c = q) ∪ s) ∅ =
        Finset.univ.filter fun c : Fin n ↦ α c < r := by
    have hpw_lt : (distinctRanksList α).Pairwise (· < ·) := pairwise_lt_distinctRanksList α
    have htake_lt : ∀ q ∈ (distinctRanksList α).take i.1, q < r := by
      intro q hq
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hq
      rw [List.length_take] at hj_lt
      have hj_len : j < i.1 := lt_of_lt_of_le hj_lt (min_le_left _ _)
      have hget : ((distinctRanksList α).take i.1)[j] = (distinctRanksList α)[j] :=
        List.getElem_take
      rw [← hj_eq, hget]
      exact (List.pairwise_iff_getElem.mp hpw_lt) j i.1 (lt_trans hj_len i.isLt) i.isLt hj_len
    have hlt_mem : ∀ q : Fin n, q ∈ distinctRanksList α → q < r →
        q ∈ (distinctRanksList α).take i.1 := by
      intro q hqm hqr
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hqm
      have hji : j < i.1 := by
        by_contra hnot
        have hij : i.1 ≤ j := le_of_not_gt hnot
        rcases eq_or_lt_of_le hij with rfl | hlt_ji
        · exact lt_irrefl _ (hj_eq ▸ hqr)
        · exact not_lt_of_gt ((List.pairwise_iff_getElem.mp hpw_lt) i.1 j i.isLt hj_len hlt_ji)
            (hj_eq ▸ hqr)
      refine List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take, hj_eq]
    ext c
    have hmem_fold : ∀ (l : List (Fin n)) (x : Fin n),
        x ∈ l.foldr (fun q s ↦ (Finset.univ.filter fun c : Fin n ↦ α c = q) ∪ s) ∅ ↔
          ∃ q ∈ l, α x = q := by
      intro l x
      induction l with
      | nil => simp
      | cons q qs ih => simp [ih]
    rw [hmem_fold]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, hcq⟩
      rw [hcq]
      exact htake_lt q hq
    · intro hcr
      refine ⟨α c, hlt_mem (α c) ?_ hcr, rfl⟩
      rw [distinctRanksList, Finset.mem_sort, Finset.mem_filter, prefCount_def]
      exact ⟨Finset.mem_univ _, Finset.card_pos.mpr
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hdisj_take :
      (((distinctRanksList α).take i.1).map fun q ↦
          Finset.univ.filter fun c : Fin n ↦ α c = q).Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine ((nodup_distinctRanksList α).sublist (List.take_sublist _ _)).imp fun {q₁ q₂} hne ↦ ?_
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne (((Finset.mem_filter.mp hc1).2).symm.trans (Finset.mem_filter.mp hc2).2)
  have hsum_eq := foldr_union_card_eq_sum
    (((distinctRanksList α).take i.1).map fun q ↦ Finset.univ.filter fun c : Fin n ↦ α c = q)
    hdisj_take
  rw [List.foldr_map, List.map_map] at hsum_eq
  rw [htake_eq] at hsum_eq
  exact hsum_eq.symm

/-- **Ranks Lemma (Lemma 2.3)**: in a Fubini ranking `α`, the `i`-th distinct rank equals
`∑ j < i, |B_j|` (in 0-indexed coordinates, representing `1 + ∑_{j=1}^{i-1} |B_j|`). -/
theorem ranks_eq_sum_card_blocks {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α)
    (i : Fin (distinctRanksList α).length) :
    ((distinctRanksList α)[i.1] : ℕ) =
      (((orderedPartitionOfFubini α).take i.1).map Finset.card).sum := by
  set r : Fin n := (distinctRanksList α)[i.1]
  have hr_mem : r ∈ distinctRanksList α := List.getElem_mem i.2
  rw [distinctRanksList, Finset.mem_sort, Finset.mem_filter] at hr_mem
  have hr_card : (r : ℕ) = (Finset.univ.filter fun c : Fin n ↦ α c < r).card := by
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by simpa [prefCount_def] using hr_mem.2)
    have hc₀_eq : α c₀ = r := (Finset.mem_filter.mp hc₀).2
    simpa [hc₀_eq] using (isFubiniRanking_iff_eq_card_lt α).mp hα c₀
  rw [hr_card, sum_take_orderedPartitionOfFubini_card_eq α i]

/-- **Proposition 2.1**: collection of the three equivalent characterizations of Fubini rankings
((a) Definition 2.1, (b) cumulative tie-block rank formula, (c) weakly increasing rearrangement
condition `a'_i = i ∨ a'_i = a'_{i-1}`). -/
theorem prop_equivalent_characterizations {n : ℕ} (α : Fin n → Fin n) :
    (IsFubiniRanking α ↔
      ∀ i : Fin (distinctRanksList α).length,
        ((distinctRanksList α)[i.1] : ℕ) =
          (((orderedPartitionOfFubini α).take i.1).map Finset.card).sum) ∧
    (IsFubiniRanking α ↔
      ∀ i : Fin n, (α i : ℕ) = (Finset.univ.filter fun c : Fin n ↦ α c < α i).card) ∧
    (IsFubiniRanking α ↔
      let β := α ∘ Tuple.sort α
      ∀ i : Fin n, β i = i ∨
        ∃ _ : 0 < i.1, β i = β ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) := by
  refine ⟨⟨fun hα i ↦ ranks_eq_sum_card_blocks hα i, fun hblocks ↦ ?_⟩,
    isFubiniRanking_iff_eq_card_lt α, isFubiniRanking_iff_sort_eq α⟩
  rw [isFubiniRanking_iff_eq_card_lt]
  intro c
  have hc_mem : α c ∈ distinctRanksList α := by
    rw [mem_distinctRanksList, prefCount_def]
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hc_mem
  have h1 := hblocks ⟨i, hi_len⟩
  have h2 := sum_take_orderedPartitionOfFubini_card_eq α ⟨i, hi_len⟩
  simpa [hi_eq] using h1.trans h2

private theorem strict_take_sum_card {n : ℕ} {L : List (Finset (Fin n))}
    (hne : ∀ B ∈ L, B.Nonempty) {a b : ℕ} (hab : a < b) (hb : b < L.length) :
    ((L.take a).map Finset.card).sum < ((L.take b).map Finset.card).sum := by
  have hsplit : L.take b = L.take a ++ (L.drop a).take (b - a) := by
    have : b = a + (b - a) := (Nat.add_sub_cancel' hab.le).symm
    conv_lhs => rw [this, List.take_add]
  have hdrop_ne : (L.drop a).take (b - a) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  obtain ⟨B, Bs, hB_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hB_mem : B ∈ L := (List.drop_sublist a L).mem
    ((List.take_sublist _ _).mem (hB_eq ▸ List.mem_cons_self ..))
  have hB_pos : 0 < B.card := Finset.card_pos.mpr (hne B hB_mem)
  rw [hsplit, List.map_append, List.sum_append, hB_eq, List.map_cons, List.sum_cons]
  omega

/-- Every ordered partition `L` of `Fin n` induces a Fubini ranking
`fubiniOfOrderedPartition L hL`. -/
theorem fubiniOfOrderedPartition_isFubiniRanking {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition (Finset.univ : Finset (Fin n)) L) :
    IsFubiniRanking (fubiniOfOrderedPartition L hL) := by
  rw [isFubiniRanking_iff_eq_card_lt]
  intro i
  set α := fubiniOfOrderedPartition L hL
  set k := (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ i)).choose
  have hki : i ∈ L[k.1] :=
    (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ i)).choose_spec.1
  have hα_eq : ∀ c : Fin n, ∀ j : Fin L.length, c ∈ L[j.1] →
      (α c : ℕ) = ((L.take j.1).map Finset.card).sum := by
    intro c j hc
    have hchoose :=
      (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose_spec.2 j hc
    dsimp only [α]
    rw [fubiniOfOrderedPartition, hchoose]
  have hset_eq : (Finset.univ.filter fun c : Fin n ↦ α c < α i) =
      (L.take k.1).foldr (· ∪ ·) ∅ := by
    ext c
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ c), foldr_union_mem_iff]
    set kc := (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose
    have hkc : c ∈ L[kc.1] :=
      (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose_spec.1
    have hαc : (α c : ℕ) = ((L.take kc.1).map Finset.card).sum := hα_eq c kc hkc
    have hαi : (α i : ℕ) = ((L.take k.1).map Finset.card).sum := hα_eq i k hki
    constructor
    · intro hlt
      have hkc_lt : kc.1 < k.1 := by
        by_contra hle
        rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hgt
        · have : (α i : ℕ) = (α c : ℕ) := by rw [hαi, hαc, heq]
          exact ne_of_lt (Fin.lt_def.mp hlt) this.symm
        · have := strict_take_sum_card hL.1 hgt kc.isLt
          have hval := Fin.lt_def.mp hlt
          omega
      exact ⟨L[kc.1], by
        refine List.mem_iff_getElem.mpr ⟨kc.1, by rw [List.length_take]; omega, ?_⟩
        rw [List.getElem_take], hkc⟩
    · rintro ⟨B, hBL, hcB⟩
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hBL
      rw [List.length_take] at hj_len
      have hjk : j < k.1 := lt_of_lt_of_le hj_len (min_le_left _ _)
      have hjL : j < L.length := lt_trans hjk k.isLt
      have hcL : c ∈ L[j] := by
        rw [List.getElem_take] at hj_eq
        exact hj_eq ▸ hcB
      have hαc_j : (α c : ℕ) = ((L.take j).map Finset.card).sum :=
        hα_eq c ⟨j, hjL⟩ hcL
      exact Fin.lt_def.mpr (by rw [hαc_j, hαi]; exact strict_take_sum_card hL.1 hjk k.isLt)
  have hsum_take :
      ((L.take k.1).foldr (· ∪ ·) (∅ : Finset (Fin n))).card =
        ((L.take k.1).map Finset.card).sum :=
    foldr_union_card_eq_sum (L.take k.1) (hL.2.1.sublist (List.take_sublist k.1 L))
  rw [hset_eq, hsum_take]
  exact hα_eq i k hki

private theorem orderedPartitionOfFubini_of_fubini {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition (Finset.univ : Finset (Fin n)) L) :
    orderedPartitionOfFubini (fubiniOfOrderedPartition L hL) = L := by
  set α := fubiniOfOrderedPartition L hL
  have hα_val : ∀ c : Fin n, ∀ j : Fin L.length, c ∈ L[j.1] →
      α c = ⟨((L.take j.1).map Finset.card).sum,
        (list_sum_lt_of_mem_idx hL.1 hL.2.1 hL.2.2 j.isLt).trans_eq (Fintype.card_fin n)⟩ := by
    intro c j hc
    have hchoose :=
      (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose_spec.2 j hc
    dsimp only [α]
    rw [fubiniOfOrderedPartition, hchoose]
  let f : Fin L.length → Fin n := fun j ↦
    ⟨((L.take j.1).map Finset.card).sum,
      (list_sum_lt_of_mem_idx hL.1 hL.2.1 hL.2.2 j.isLt).trans_eq (Fintype.card_fin n)⟩
  have hf_strict : StrictMono f :=
    fun a b hab ↦ Fin.lt_def.mpr (strict_take_sum_card hL.1 hab b.isLt)
  have hdr : distinctRanksList α = List.ofFn f := by
    have hset : (Finset.univ.filter fun q : Fin n ↦ 0 < prefCount α q) =
        Finset.univ.image f := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefCount_def, Finset.card_pos,
        Finset.mem_image]
      constructor
      · rintro ⟨c, hc⟩
        set kc := (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose
        have hkc :=
          (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose_spec.1
        have hfkc : f kc = α c := (hα_val c kc hkc).symm
        exact ⟨kc, hfkc.trans (Finset.mem_filter.mp hc).2⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨c, hc⟩ := hL.1 L[j.1] (List.getElem_mem j.2)
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_val c j hc⟩⟩
    have hofFn_sorted : (List.ofFn f).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
        simp only [List.getElem_ofFn]
        exact (hf_strict (Fin.mk_lt_mk.mpr hij)).le
    have hofFn_nodup : (List.ofFn f).Nodup :=
      List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
        simp only [List.getElem_ofFn]
        exact (hf_strict (Fin.mk_lt_mk.mpr hij)).ne
    rw [distinctRanksList, hset]
    have hperm : ((Finset.univ.image f).sort (· ≤ ·)).Perm (List.ofFn f) :=
      (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hofFn_nodup).2 fun q ↦ by
        simp [Finset.mem_sort, List.mem_ofFn]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) hofFn_sorted
  rw [orderedPartitionOfFubini, hdr, List.map_ofFn]
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp only [List.getElem_ofFn, Function.comp_apply]
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc
    set kc := (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose
    have hkc : c ∈ L[kc.1] :=
      (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose_spec.1
    have hfeq : f kc = f ⟨j, hj2⟩ := (hα_val c kc hkc).symm.trans hc
    have hkeq : kc = ⟨j, hj2⟩ := hf_strict.injective hfeq
    have hkcv : kc.1 = j := congrArg Fin.val hkeq
    simpa only [hkcv] using hkc
  · intro hc
    exact hα_val c ⟨j, hj2⟩ hc

/-- **Bijection with ordered set partitions (Lemma 2.2)**: Fubini rankings of length `n` are in
canonical bijection with ordered set partitions of `Fin n`. -/
noncomputable def fubiniEquivOrderedPartition (n : ℕ) :
    {α : Fin n → Fin n // IsFubiniRanking α} ≃
      {L : List (Finset (Fin n)) // BooleanChain.IsOrderedPartition Finset.univ L} where
  toFun α := ⟨orderedPartitionOfFubini α.1, orderedPartitionOfFubini_isOrderedPartition α.1⟩
  invFun L := ⟨fubiniOfOrderedPartition L.1 L.2, fubiniOfOrderedPartition_isFubiniRanking L.1 L.2⟩
  left_inv α := by
    ext c
    set L := orderedPartitionOfFubini α.1
    have hL : BooleanChain.IsOrderedPartition Finset.univ L :=
      orderedPartitionOfFubini_isOrderedPartition α.1
    have hpos_r : 0 < prefCount α.1 (α.1 c) := by
      rw [prefCount_def]
      exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hr_mem : α.1 c ∈ distinctRanksList α.1 := by
      rw [distinctRanksList, Finset.mem_sort, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hpos_r⟩
    obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hr_mem
    have hlen_eq : L.length = (distinctRanksList α.1).length := by
      simp [L, orderedPartitionOfFubini]
    have hcj : c ∈ L[j] := by
      simp only [L, orderedPartitionOfFubini, List.getElem_map]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq.symm⟩
    have hchoose :=
      (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose_spec.2
        ⟨j, hlen_eq.symm ▸ hj_len⟩ hcj
    have hrank := ranks_eq_sum_card_blocks α.2 ⟨j, hj_len⟩
    have hval : (fubiniOfOrderedPartition L hL c : ℕ) =
        ((L.take j).map Finset.card).sum := by
      dsimp only [fubiniOfOrderedPartition]
      have hcv : (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose.1 =
          j := congrArg Fin.val hchoose.symm
      rw [hcv]
    change (fubiniOfOrderedPartition L hL c : ℕ) = (α.1 c : ℕ)
    rw [hval]
    change (((orderedPartitionOfFubini α.1).take j).map Finset.card).sum = (α.1 c : ℕ)
    rw [← hrank, hj_eq]
  right_inv L := by
    ext : 1
    exact orderedPartitionOfFubini_of_fubini L.1 L.2

/-- Forward evaluation of `fubiniEquivOrderedPartition`. -/
@[simp]
theorem fubiniEquivOrderedPartition_apply (n : ℕ) (α : {α : Fin n → Fin n // IsFubiniRanking α}) :
    (fubiniEquivOrderedPartition n α).1 = orderedPartitionOfFubini α.1 :=
  rfl

end Papers.arxiv_2603_00693
