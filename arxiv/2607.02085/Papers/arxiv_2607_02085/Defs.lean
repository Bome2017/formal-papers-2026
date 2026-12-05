module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.BooleanChainSum
public import PaperLib.Combinatorics.Enumerative.OrderedSetPartition

import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Snail Race Outcomes: Ordered Partitions and Counting Functions

Foundational definitions and counting identities from Sections 1–2 of Yu Chen and Wenxiang Zhu,
*A Snail Race Problem*
(`arXiv:2607.02085`), built on the canonical carrier `Combinatorics.OrderedSetPartition`,
`Combinatorics.allOrderedPartitionLists`, `BooleanChain.IsOrderedPartition`, and
`Nat.orderedBell`.

## Main declarations

- `Papers.arxiv_2607_02085.orderedPartitions`,
  `Papers.arxiv_2607_02085.mem_orderedPartitions_iff`: finite set of all ordered set partition
  lists of `S : Finset α`.
- `Papers.arxiv_2607_02085.snailRaceOutcomes`,
  `Papers.arxiv_2607_02085.mem_snailRaceOutcomes_iff`: finite set of ordered partitions of `S`
  containing exactly `k` blocks (ties) of cardinality at least `m`.
- `Papers.arxiv_2607_02085.snailRaceCount`: the combinatorial counting function $r_m(n, k)$ for
  $n$ distinct snails and $k$ ties of size at least $m$.
- `Papers.arxiv_2607_02085.snailRaceCountInt`: the $\mathbb{Z}$-indexed extension $r_m(n, k)$
  vanishing whenever $n < 0$ or $k < 0$.
- `Papers.arxiv_2607_02085.snailRaceCount_one_eq_card_filter_length`,
  `Papers.arxiv_2607_02085.orderedBell_eq_sum_Icc_card_filter_length`: identification
  $r_1(n, k) = J_{nk}$ with $k$-block ordered set partitions and $J_n = \sum_{k=1}^n J_{nk}$.
- `Papers.arxiv_2607_02085.card_snailRaceOutcomes`,
  `Papers.arxiv_2607_02085.card_orderedSetPartition`,
  `Papers.arxiv_2607_02085.snailRaceCount_eq_zero_of_mul_lt`,
  `Papers.arxiv_2607_02085.sum_snailRaceCount_eq_orderedBell`,
  `Papers.arxiv_2607_02085.hasSum_snailRaceCount_eq_orderedBell`: cardinality invariance,
  bound $k m \le n$, and row-sum relation $J_n = \sum_{k=0}^{\lfloor n/m \rfloor} r_m(n, k)$.

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Problem 1 (`\label{prob:snail-race}`, `lines 64–69`): `snailRaceOutcomes`, `snailRaceCount`.
  - Section 1 (`lines 75–77`): `snailRaceCount_one_eq_card_filter_length`,
    `orderedBell_eq_sum_Icc_card_filter_length`, `sum_snailRaceCount_eq_orderedBell`,
    `hasSum_snailRaceCount_eq_orderedBell`.
  - Section 2 (`lines 81–84`): `snailRaceCountInt`, `snailRaceCount_zero_zero`,
    `snailRaceCount_zero_succ`, `snailRaceCountInt_of_neg_left`,
    `snailRaceCountInt_of_neg_right`.

## Formalization notes

None in the foundational definitions (Section 2 and Section 5 source discrepancies are logged in
`README.md` under `## Formalization Notes`).
-/

public section

open Finset

namespace Papers.arxiv_2607_02085

/-! ### Ordered set partitions and race outcomes -/

section OrderedPartitions

/-- The finite set of all ordered set partition lists of `S`, given by
`Combinatorics.allOrderedPartitionLists S`. -/
public abbrev orderedPartitions {α : Type*} [DecidableEq α] (S : Finset α) :
    Finset (List (Finset α)) :=
  Combinatorics.allOrderedPartitionLists S

variable {α : Type*} [DecidableEq α]

/-- Unfolding lemma for `orderedPartitions`. -/
theorem orderedPartitions_def (S : Finset α) :
    orderedPartitions S = Combinatorics.allOrderedPartitionLists S :=
  rfl

/-- Membership in `orderedPartitions S` characterizes `BooleanChain.IsOrderedPartition S`. -/
@[grind =]
theorem mem_orderedPartitions_iff {S : Finset α} {L : List (Finset α)} :
    L ∈ orderedPartitions S ↔ BooleanChain.IsOrderedPartition S L :=
  Combinatorics.mem_allOrderedPartitionLists_iff

@[simp] theorem orderedPartitions_empty : orderedPartitions (∅ : Finset α) = {[]} := by
  ext L; rw [mem_orderedPartitions_iff, Finset.mem_singleton, BooleanChain.isOrderedPartition_iff]
  cases L with
  | nil => simp
  | cons B _ =>
    simp only [reduceCtorEq, iff_false, not_and]
    exact fun hne _ hfold ↦ (hne B List.mem_cons_self).ne_empty
      (Finset.subset_empty.mp (hfold ▸ (List.foldr_cons .. ▸ Finset.subset_union_left)))

theorem orderedPartitions_of_nonempty {S : Finset α} (hS : S.Nonempty) :
    orderedPartitions S =
      (S.powerset.erase ∅).biUnion fun B ↦ (orderedPartitions (S \ B)).image (B :: ·) := by
  ext L; rw [mem_orderedPartitions_iff, Finset.mem_biUnion]
  cases L with
  | nil =>
    simp only [mem_image, List.cons_ne_nil, and_false, exists_false,
      BooleanChain.isOrderedPartition_iff, List.foldr_nil]
    exact ⟨fun ⟨_, _, h0⟩ ↦ hS.ne_empty h0.symm, False.elim⟩
  | cons B rest =>
    rw [Combinatorics.isOrderedPartition_cons_iff]
    simp only [mem_image, mem_erase, mem_powerset, List.cons.injEq, mem_orderedPartitions_iff]
    exact ⟨fun ⟨hBne, hBsub, hrest⟩ ↦ ⟨B, ⟨hBne.ne_empty, hBsub⟩, rest, hrest, rfl, rfl⟩,
      by rintro ⟨B', ⟨hBne, hBsub⟩, rest', hrest, rfl, rfl⟩
         exact ⟨nonempty_iff_ne_empty.mpr hBne, hBsub, hrest⟩⟩

/-- The finite set of ordered partitions of `S` having exactly `k` ties (blocks) of size at least
`m`. -/
def snailRaceOutcomes (m : ℕ) (S : Finset α) (k : ℕ) :
    Finset (Combinatorics.OrderedSetPartition S) :=
  Finset.univ.filter fun P ↦ (P.blocks.filter (fun B ↦ decide (m ≤ #B))).length = k

/-- Unfolding lemma for `snailRaceOutcomes`. -/
theorem snailRaceOutcomes_def (m : ℕ) (S : Finset α) (k : ℕ) :
    snailRaceOutcomes m S k =
      Finset.univ.filter fun P ↦ (P.blocks.filter (fun B ↦ decide (m ≤ #B))).length = k := by
  rw [snailRaceOutcomes]

/-- Membership characterization for `snailRaceOutcomes`. -/
@[simp, grind =]
theorem mem_snailRaceOutcomes_iff {m k : ℕ} {S : Finset α}
    {P : Combinatorics.OrderedSetPartition S} :
    P ∈ snailRaceOutcomes m S k ↔ (P.blocks.filter (fun B ↦ decide (m ≤ #B))).length = k := by
  simp [snailRaceOutcomes_def]

@[simp] theorem snailRaceOutcomes_empty_zero (m : ℕ) :
    snailRaceOutcomes m (∅ : Finset α) 0 = {Combinatorics.OrderedSetPartition.empty} := by
  ext P; obtain rfl := Subsingleton.elim P Combinatorics.OrderedSetPartition.empty; simp

@[simp] theorem snailRaceOutcomes_empty_succ (m k : ℕ) :
    snailRaceOutcomes m (∅ : Finset α) (k + 1) = ∅ := by
  ext P; obtain rfl := Subsingleton.elim P Combinatorics.OrderedSetPartition.empty; simp

/-- For `m = 1`, every block is nonempty (`1 ≤ #B`), so `snailRaceOutcomes 1 S k` consists of all
ordered partitions of `S` with `k` occupied places (`P.blocks.length = k`). -/
theorem snailRaceOutcomes_one_eq_filter_length (S : Finset α) (k : ℕ) :
    snailRaceOutcomes 1 S k =
      Finset.univ.filter fun P : Combinatorics.OrderedSetPartition S ↦ P.blocks.length = k := by
  rw [snailRaceOutcomes_def]
  refine Finset.filter_congr fun P _ ↦ ?_
  rw [List.filter_eq_self.mpr fun B hB ↦
    decide_eq_true (Nat.succ_le_of_lt (P.card_pos_of_mem_blocks hB))]

end OrderedPartitions

/-! ### Snail race counting function $r_m(n, k)$ and $\mathbb{Z}$-extension -/

private lemma length_blocks_filter_card_eq {α : Type*} [DecidableEq α] {S : Finset α} (m : ℕ)
    (P : Combinatorics.OrderedSetPartition S) :
    (P.blocks.filter (fun B ↦ decide (m ≤ #B))).length =
      (P.blockSizes.filter (fun c ↦ decide (m ≤ c))).length := by
  rw [Combinatorics.OrderedSetPartition.blockSizes_def, List.filter_map, List.length_map]
  rfl

/-- Transporting along a bijection `e : S ≃ T` preserves `snailRaceOutcomes` cardinality. -/
theorem card_snailRaceOutcomes_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (e : S ≃ T) (m k : ℕ) :
    #(snailRaceOutcomes m S k) = #(snailRaceOutcomes m T k) := by
  refine Finset.card_equiv (Combinatorics.OrderedSetPartition.transport e) fun P ↦ ?_
  simp only [mem_snailRaceOutcomes_iff, length_blocks_filter_card_eq,
    Combinatorics.OrderedSetPartition.blockSizes_transport]

/-- The snail race count $r_m(n, k)$: the number of ordered partitions of `Fin n` containing
exactly `k` blocks (ties) of cardinality at least `m`. -/
def snailRaceCount (m n k : ℕ) : ℕ :=
  #(snailRaceOutcomes m (Finset.univ : Finset (Fin n)) k)

/-- Unfolding lemma for `snailRaceCount`. -/
theorem snailRaceCount_def (m n k : ℕ) :
    snailRaceCount m n k = #(snailRaceOutcomes m (Finset.univ : Finset (Fin n)) k) := by
  rw [snailRaceCount]

/-- The integer-indexed extension of $r_m(n, k)$, returning $0$ whenever $n < 0$ or $k < 0$. -/
def snailRaceCountInt (m : ℕ) (n k : ℤ) : ℕ :=
  if n < 0 ∨ k < 0 then 0 else snailRaceCount m n.toNat k.toNat

/-- Unfolding lemma for `snailRaceCountInt`. -/
theorem snailRaceCountInt_def (m : ℕ) (n k : ℤ) :
    snailRaceCountInt m n k =
      if n < 0 ∨ k < 0 then 0 else snailRaceCount m n.toNat k.toNat := by
  rw [snailRaceCountInt]

@[simp] theorem snailRaceCountInt_of_neg_left (m : ℕ) {n : ℤ} (hn : n < 0) (k : ℤ) :
    snailRaceCountInt m n k = 0 := by simp [snailRaceCountInt_def, hn]

@[simp] theorem snailRaceCountInt_of_neg_right (m : ℕ) (n : ℤ) {k : ℤ} (hk : k < 0) :
    snailRaceCountInt m n k = 0 := by simp [snailRaceCountInt_def, hk]

@[simp] theorem snailRaceCountInt_natCast (m n k : ℕ) :
    snailRaceCountInt m (n : ℤ) (k : ℤ) = snailRaceCount m n k := by
  simp [snailRaceCountInt_def]

/-- Cardinality of `snailRaceOutcomes m S k` depends only on `#S`: it equals
`snailRaceCount m (#S) k` for any finite set `S : Finset α`. -/
theorem card_snailRaceOutcomes {α : Type*} [DecidableEq α] (m : ℕ) (S : Finset α) (k : ℕ) :
    #(snailRaceOutcomes m S k) = snailRaceCount m (#S) k := by
  classical
  let e : S ≃ (Finset.univ : Finset (Fin (#S))) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).trans
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  rw [card_snailRaceOutcomes_equiv e m k, snailRaceCount_def]

@[simp] theorem snailRaceCount_zero_zero (m : ℕ) : snailRaceCount m 0 0 = 1 := by
  have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := by simp
  rw [snailRaceCount_def, huniv, snailRaceOutcomes_empty_zero, card_singleton]

@[simp] theorem snailRaceCount_zero_succ (m k : ℕ) : snailRaceCount m 0 (k + 1) = 0 := by
  have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := by simp
  rw [snailRaceCount_def, huniv, snailRaceOutcomes_empty_succ, card_empty]

theorem snailRaceCount_zero_eq_ite (m k : ℕ) :
    snailRaceCount m 0 k = if k = 0 then 1 else 0 := by cases k <;> simp

@[simp] theorem snailRaceCountInt_zero_zero (m : ℕ) : snailRaceCountInt m 0 0 = 1 := by
  simp [snailRaceCountInt_def]

@[simp] theorem snailRaceCountInt_zero_of_pos (m : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    snailRaceCountInt m 0 k = 0 := by
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
  simp [snailRaceCountInt_def]

private lemma length_filter_mul_le_sum (L : List ℕ) (m : ℕ) :
    (L.filter (fun c ↦ decide (m ≤ c))).length * m ≤ L.sum := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    rw [List.filter_cons, List.sum_cons]
    by_cases hc : m ≤ c <;> simp [hc, Nat.succ_mul] <;> omega

private lemma mul_length_filter_le_card {α : Type*} [DecidableEq α] {m : ℕ}
    {S : Finset α} (P : Combinatorics.OrderedSetPartition S) :
    (P.blocks.filter (fun B ↦ decide (m ≤ #B))).length * m ≤ #S := by
  rw [length_blocks_filter_card_eq, ← P.sum_blockSizes]
  exact length_filter_mul_le_sum P.blockSizes m

/-- If $n < k m$, then $r_m(n, k) = 0$. -/
theorem snailRaceCount_eq_zero_of_mul_lt {m n k : ℕ} (h : n < k * m) :
    snailRaceCount m n k = 0 := by
  rw [snailRaceCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; rw [mem_snailRaceOutcomes_iff] at hP
  have hle := mul_length_filter_le_card (m := m) P
  rw [hP, Finset.card_fin] at hle; omega

private lemma card_orderedSetPartition_eq_card_orderedPartitions {α : Type*} [DecidableEq α]
    (S : Finset α) :
    Fintype.card (Combinatorics.OrderedSetPartition S) = #(orderedPartitions S) := by
  rw [Fintype.card_congr ((Combinatorics.orderedSetPartitionEquivSubtype S).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_orderedPartitions_iff.symm)), Fintype.card_coe]

/-- Row-sum relation between `snailRaceCount` and `orderedPartitions`:
`∑ k ∈ Finset.range (n / m + 1), snailRaceCount m n k =
  #(orderedPartitions (Finset.univ : Finset (Fin n)))` for `1 ≤ m`. -/
theorem sum_snailRaceCount_eq_card_orderedPartitions {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.range (n / m + 1), snailRaceCount m n k =
      #(orderedPartitions (Finset.univ : Finset (Fin n))) := by
  have huniv : ∀ P ∈ (Finset.univ :
      Finset (Combinatorics.OrderedSetPartition (Finset.univ : Finset (Fin n)))),
      (P.blocks.filter (fun B ↦ decide (m ≤ #B))).length ∈ Finset.range (n / m + 1) := by
    intro P _
    have hle := mul_length_filter_le_card (m := m) P
    rw [Finset.card_fin] at hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr hle))
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun P : Combinatorics.OrderedSetPartition (Finset.univ : Finset (Fin n)) ↦
      (P.blocks.filter (fun B ↦ decide (m ≤ #B))).length)
    (s := Finset.univ) (t := Finset.range (n / m + 1)) huniv
  rw [Finset.card_univ, card_orderedSetPartition_eq_card_orderedPartitions] at hfib
  rw [hfib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [snailRaceCount_def, snailRaceOutcomes_def]

/-- For any finite set `S : Finset α`, the number of ordered partitions equals
`Nat.orderedBell (#S)`. -/
theorem card_orderedPartitions {α : Type*} [DecidableEq α] (S : Finset α) :
    #(orderedPartitions S) = Nat.orderedBell (#S) := by
  induction n : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst n; by_cases hS : S = ∅
    · subst hS; simp
    · have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr hS
      rw [orderedPartitions_of_nonempty hSne, Finset.card_biUnion]
      · have hstep : ∀ B ∈ S.powerset.erase ∅,
            #((orderedPartitions (S \ B)).image (B :: ·)) = Nat.orderedBell (#S - #B) := by
          intro B hB
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
          rw [mem_erase, mem_powerset] at hB
          have hBpos : 0 < #B := (nonempty_iff_ne_empty.mpr hB.1).card_pos
          have hBle : #B ≤ #S := card_le_card hB.2
          have hcard := card_sdiff_of_subset hB.2
          rw [← hcard, ih #(S \ B) (by omega) (S \ B) rfl]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_fiberwise_of_maps_to fun B hB ↦ by
          rw [mem_erase, mem_powerset] at hB
          exact mem_Icc.mpr ⟨(nonempty_iff_ne_empty.mpr hB.1).card_pos, card_le_card hB.2⟩,
          Nat.orderedBell_eq_sum_Icc (#S) hSne.card_pos]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := by have := (mem_Icc.mp hi).1; omega
        rw [Finset.sum_congr rfl (fun B hB ↦ by rw [(mem_filter.mp hB).2]),
          Finset.sum_const, smul_eq_mul, ← Finset.card_powersetCard i S]
        congr 2; ext B; simp only [mem_filter, mem_erase, mem_powerset, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hBS⟩, rfl⟩ ↦ ⟨hBS, rfl⟩,
          fun ⟨hBS, rfl⟩ ↦ ⟨⟨fun h0 ↦ hi0 (by simp [h0]), hBS⟩, rfl⟩⟩
      · intro B₁ _ B₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro L hL₁ hL₂
        obtain ⟨_, _, rfl⟩ := mem_image.mp hL₁; obtain ⟨_, _, heq⟩ := mem_image.mp hL₂
        exact hne (List.cons.inj heq).1.symm

/-- For any finite set `S : Finset α`, the cardinality of `Combinatorics.OrderedSetPartition S`
equals `Nat.orderedBell (#S)`. -/
theorem card_orderedSetPartition {α : Type*} [DecidableEq α] (S : Finset α) :
    Fintype.card (Combinatorics.OrderedSetPartition S) = Nat.orderedBell (#S) := by
  rw [card_orderedSetPartition_eq_card_orderedPartitions, card_orderedPartitions]

/-- Row-sum relation: for $m \ge 1$ and $n \ge 0$, $J_n = \sum_{k=0}^{\lfloor n/m \rfloor}
r_m(n, k)$. -/
theorem sum_snailRaceCount_eq_orderedBell {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.range (n / m + 1), snailRaceCount m n k = Nat.orderedBell n := by
  rw [sum_snailRaceCount_eq_card_orderedPartitions hm n, card_orderedPartitions]; simp

/-- Infinite-sum form of the row-sum relation: $J_n = \sum_{k=0}^\infty r_m(n, k)$ in `ℝ`. -/
theorem hasSum_snailRaceCount_eq_orderedBell {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    HasSum (fun k ↦ (snailRaceCount m n k : ℝ)) (Nat.orderedBell n : ℝ) := by
  rw [← sum_snailRaceCount_eq_orderedBell hm n, Nat.cast_sum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hmul : n < k * m := Nat.lt_of_not_ge fun hle ↦
    hk.not_gt (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr hle))
  rw [snailRaceCount_eq_zero_of_mul_lt hmul, Nat.cast_zero]

/-- For `m = 1`, $r_1(n, k) = J_{nk}$, the number of ordered set partitions of `Fin n` with
exactly `k` occupied places (`P.blocks.length = k`). -/
theorem snailRaceCount_one_eq_card_filter_length (n k : ℕ) :
    snailRaceCount 1 n k =
      #{P : Combinatorics.OrderedSetPartition (Finset.univ : Finset (Fin n)) |
        P.blocks.length = k} := by
  rw [snailRaceCount_def, snailRaceOutcomes_one_eq_filter_length]

/-- For $n \ge 1$, the ordered Bell number satisfies $J_n = \sum_{k=1}^n J_{nk}$, where
$J_{nk} = \#\{P : \text{OrderedSetPartition}(\text{Fin } n) \mid |P.\text{blocks}| = k\}$. -/
theorem orderedBell_eq_sum_Icc_card_filter_length {n : ℕ} (hn : 1 ≤ n) :
    Nat.orderedBell n =
      ∑ k ∈ Finset.Icc 1 n,
        #{P : Combinatorics.OrderedSetPartition (Finset.univ : Finset (Fin n)) |
          P.blocks.length = k} := by
  rw [← sum_snailRaceCount_eq_orderedBell (m := 1) le_rfl n, Nat.div_one,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have h0 : snailRaceCount 1 n 0 = 0 := by
    rw [snailRaceCount_one_eq_card_filter_length, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rw [Finset.mem_filter, List.length_eq_zero_iff, P.blocks_eq_nil_iff] at hP
    have hcard := congrArg Finset.card hP.2
    simp only [Finset.card_fin, Finset.card_empty] at hcard
    omega
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ snailRaceCount_one_eq_card_filter_length n k

/-- Concrete non-vacuity and separation witness for `snailRaceOutcomes`, `snailRaceCount`, and
`Nat.orderedBell` on `Fin 3` (`orderedBell 3 = 13`, `r_2(3, 2) = 0`, and distinct outcome classes
for `k = 0` and `k = 1`). -/
theorem snailRaceCount_fin3_witness :
    Nontrivial (Fin 3) ∧
      (⟨[({0} : Finset (Fin 3)), {1, 2}], by decide, by decide, by decide⟩ :
        Combinatorics.OrderedSetPartition Finset.univ) ∈ snailRaceOutcomes 2 Finset.univ 1 ∧
      (⟨[({0} : Finset (Fin 3)), {1}, {2}], by decide, by decide, by decide⟩ :
        Combinatorics.OrderedSetPartition Finset.univ) ∈ snailRaceOutcomes 2 Finset.univ 0 ∧
      snailRaceCount 2 3 2 = 0 ∧
      Nat.orderedBell 3 = 13 := by
  refine ⟨⟨0, 1, by decide⟩, ?_, ?_, snailRaceCount_eq_zero_of_mul_lt (by decide), by simp⟩
  · rw [mem_snailRaceOutcomes_iff]; decide
  · rw [mem_snailRaceOutcomes_iff]; decide

end Papers.arxiv_2607_02085
