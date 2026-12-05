module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishant Garg, "Engineering Practical
   Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple Silicon ARM64 Cores",
   arXiv:2605.25528, https://arxiv.org/abs/2605.25528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.Positions
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Succinct Bit-Vector Rank, Select, and Binary Search Foundations

Foundational specifications for bit-vector `rank₁`, `rank₀`, `select₁`, `select₀`, range popcount
telescoping, and monotone binary search (`lowerBound`) used throughout the formalization of
Ishant Garg, *"Engineering Practical Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple
Silicon ARM64 Cores"* (`arXiv:2605.25528`).

## Main definitions

* `Papers.arxiv_2605_25528.rank1Prefix`: exclusive prefix 1-bit count on `[0, m)`.
* `Papers.arxiv_2605_25528.rangePopcount`: 1-bit count on `[lo, hi)`.
* `Papers.arxiv_2605_25528.rank1`: inclusive prefix 1-bit count on `B[0 .. i]` (§1).
* `Papers.arxiv_2605_25528.rank0`: inclusive prefix 0-bit count on `B[0 .. i]` (§3.4).
* `Papers.arxiv_2605_25528.select1`: 0-indexed position of the `(j + 1)`-th 1-bit (§1).
* `Papers.arxiv_2605_25528.select0`: 0-indexed position of the `(j + 1)`-th 0-bit (§3.4).
* `Papers.arxiv_2605_25528.lowerBound`: binary search for the least index `m ∈ [lo, hi]` with
  `target < f m`, together with its comparison-step counter `lowerBoundSteps`.

## Main results

* `Papers.arxiv_2605_25528.rank0_eq_sub_rank1`: Equation (7),
  `rank0 B i = (i.val + 1) - rank1 B i`.
* `Papers.arxiv_2605_25528.rank1_eq_fourRussians`,
  `Papers.arxiv_2605_25528.select1_eq_fourRussians`,
  `Papers.arxiv_2605_25528.select0_eq_fourRussians`: 1:1 agreement with upstream
  `Cslib.DataStructure.Dictionary.KickTree.FourRussians`.
* `Papers.arxiv_2605_25528.select1_eq_some_iff_least` and
  `Papers.arxiv_2605_25528.select0_eq_some_iff_least`: exact least-index characterizations.
* `Papers.arxiv_2605_25528.lowerBound_spec` and
  `Papers.arxiv_2605_25528.lowerBoundSteps_le_clog`: correctness and `⌈log₂(hi - lo + 1)⌉`
  comparison bound for binary search.
-/

public section

namespace Papers.arxiv_2605_25528

open Cslib
open Cslib.DataStructure.Dictionary.KickTree

/-! ### Prefix Rank and Range Popcount -/

/-- Exclusive prefix 1-bit count: number of set bits at indices strictly below `m`. -/
def rank1Prefix {N : ℕ} (B : BitString N) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin N ↦ k.val < m ∧ B k = true)).card

/-- Exclusive prefix 0-bit count: number of zero bits at indices strictly below `m`. -/
def rank0Prefix {N : ℕ} (B : BitString N) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin N ↦ k.val < m ∧ B k = false)).card

/-- Count of 1-bits in the half-open index interval `[lo, hi)`. -/
def rangePopcount {N : ℕ} (B : BitString N) (lo hi : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin N ↦ lo ≤ k.val ∧ k.val < hi ∧ B k = true)).card

/-- Inclusive prefix 1-bit count `rank₁(B, i)`: number of set bits in `B[0 .. i]`
(`main.tex:50`). -/
def rank1 {N : ℕ} (B : BitString N) (i : Fin N) : ℕ :=
  rank1Prefix B (i.val + 1)

/-- Inclusive prefix 0-bit count `rank₀(B, i)`: number of zero bits in `B[0 .. i]`
(`main.tex:138`). -/
def rank0 {N : ℕ} (B : BitString N) (i : Fin N) : ℕ :=
  rank0Prefix B (i.val + 1)

/-- Selection `select₁(B, j)`: 0-indexed position of the `(j + 1)`-th set bit in `B`, or `none`
when `B` has at most `j` set bits (`main.tex:51`). -/
def select1 {N : ℕ} (B : BitString N) (j : ℕ) : Option (Fin N) :=
  (BitString.positions B)[j]?

/-- Selection `select₀(B, j)`: 0-indexed position of the `(j + 1)`-th zero bit in `B`, or `none`
when `B` has at most `j` zero bits (`main.tex:138`). -/
def select0 {N : ℕ} (B : BitString N) (j : ℕ) : Option (Fin N) :=
  (BitString.positions (fun k ↦ !B k))[j]?

/-- At prefix length `0`, `rank1Prefix` is `0`. -/
@[simp]
theorem rank1Prefix_zero {N : ℕ} (B : BitString N) : rank1Prefix B 0 = 0 := by
  simp [rank1Prefix]

/-- At prefix length `0`, `rank0Prefix` is `0`. -/
@[simp]
theorem rank0Prefix_zero {N : ℕ} (B : BitString N) : rank0Prefix B 0 = 0 := by
  simp [rank0Prefix]

/-- For `m ≥ N`, `rank1Prefix B m` equals the total Hamming weight `BitString.weight B`. -/
theorem rank1Prefix_of_ge {N : ℕ} (B : BitString N) {m : ℕ} (hm : N ≤ m) :
    rank1Prefix B m = BitString.weight B := by
  rw [rank1Prefix, BitString.weight_eq_card_subtype, Fintype.card_subtype]
  congr 1
  ext k
  simp [Nat.lt_of_lt_of_le k.isLt hm]

/-- Full-vector prefix 1-rank equals `BitString.weight B`. -/
@[simp]
theorem rank1Prefix_full {N : ℕ} (B : BitString N) :
    rank1Prefix B N = BitString.weight B :=
  rank1Prefix_of_ge B le_rfl

/-- `rank1Prefix` is monotone in the prefix length. -/
theorem rank1Prefix_mono {N : ℕ} (B : BitString N) : Monotone (rank1Prefix B) := by
  intro a b hab
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨Nat.lt_of_lt_of_le hk.1 hab, hk.2⟩

/-- `rank0Prefix` is monotone in the prefix length. -/
theorem rank0Prefix_mono {N : ℕ} (B : BitString N) : Monotone (rank0Prefix B) := by
  intro a b hab
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨Nat.lt_of_lt_of_le hk.1 hab, hk.2⟩

/-- `rank1Prefix B m` is at most `m`. -/
theorem rank1Prefix_le {N : ℕ} (B : BitString N) (m : ℕ) : rank1Prefix B m ≤ m := by
  have hsub : Finset.univ.filter (fun k : Fin N ↦ k.val < m ∧ B k = true) ⊆
      Finset.univ.filter (fun k : Fin N ↦ k.val < m) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1
  calc rank1Prefix B m
      ≤ (Finset.univ.filter (fun k : Fin N ↦ k.val < m)).card := Finset.card_le_card hsub
    _ = min N m := Fin.card_filter_val_lt
    _ ≤ m := Nat.min_le_right N m

/-- `rank1Prefix B m` is at most the total weight `BitString.weight B`. -/
theorem rank1Prefix_le_weight {N : ℕ} (B : BitString N) (m : ℕ) :
    rank1Prefix B m ≤ BitString.weight B := by
  by_cases hm : m ≤ N
  · rw [← rank1Prefix_full B]
    exact rank1Prefix_mono B hm
  · rw [rank1Prefix_of_ge B (Nat.le_of_not_ge hm)]

/-- Single-bit recurrence for `rank1Prefix`. -/
theorem rank1Prefix_succ {N : ℕ} (B : BitString N) (i : Fin N) :
    rank1Prefix B (i.val + 1) = rank1Prefix B i.val + (B i).toNat := by
  unfold rank1Prefix
  by_cases hbi : B i = true
  · have hset :
        Finset.univ.filter (fun k : Fin N ↦ k.val < i.val + 1 ∧ B k = true) =
        insert i (Finset.univ.filter (fun k : Fin N ↦ k.val < i.val ∧ B k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hbk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨h, hbk⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨hlt, hbk⟩)
        · exact ⟨Nat.lt_succ_self _, hbi⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hbk⟩
    rw [hset, Finset.card_insert_of_notMem, hbi]
    · rfl
    · simp
  · have hfalse : B i = false := Bool.eq_false_iff.mpr hbi
    have hset :
        Finset.univ.filter (fun k : Fin N ↦ k.val < i.val + 1 ∧ B k = true) =
        Finset.univ.filter (fun k : Fin N ↦ k.val < i.val ∧ B k = true) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hlt, hbk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact ⟨h, hbk⟩
        · have hk : k = i := Fin.ext h
          rw [hk, hfalse] at hbk
          cases hbk
      · intro ⟨hlt, hbk⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hbk⟩
    rw [hset, hfalse]
    simp

/-- `rangePopcount` on an empty interval is `0`. -/
theorem rangePopcount_of_ge {N : ℕ} (B : BitString N) {lo hi : ℕ} (h : hi ≤ lo) :
    rangePopcount B lo hi = 0 := by
  rw [rangePopcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  omega

/-- `rangePopcount B 0 m` coincides with `rank1Prefix B m`. -/
@[simp]
theorem rangePopcount_zero_left {N : ℕ} (B : BitString N) (m : ℕ) :
    rangePopcount B 0 m = rank1Prefix B m := by
  simp [rangePopcount, rank1Prefix]

/-- Additivity of `rangePopcount` across adjacent intervals `[a, b)` and `[b, c)`. -/
theorem rangePopcount_add {N : ℕ} (B : BitString N) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    rangePopcount B a c = rangePopcount B a b + rangePopcount B b c := by
  unfold rangePopcount
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin N ↦ a ≤ k.val ∧ k.val < b ∧ B k = true))
      (Finset.univ.filter (fun k : Fin N ↦ b ≤ k.val ∧ k.val < c ∧ B k = true)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases B k
  · simp
  · simp only [and_true]
    omega

/-- Telescoping decomposition of `rank1Prefix`: `rank1Prefix B hi = rank1Prefix B lo +
rangePopcount B lo hi` for `lo ≤ hi`. -/
theorem rank1Prefix_eq_add_rangePopcount {N : ℕ} (B : BitString N) {lo hi : ℕ} (h : lo ≤ hi) :
    rank1Prefix B hi = rank1Prefix B lo + rangePopcount B lo hi := by
  simpa [rangePopcount_zero_left] using rangePopcount_add B (Nat.zero_le lo) h

/-- `rangePopcount B lo hi` is bounded above by the interval width `hi - lo`. -/
theorem rangePopcount_le {N : ℕ} (B : BitString N) (lo hi : ℕ) :
    rangePopcount B lo hi ≤ hi - lo := by
  have hsub :
      Finset.univ.filter (fun k : Fin N ↦ lo ≤ k.val ∧ k.val < hi ∧ B k = true) ⊆
      Finset.univ.filter (fun k : Fin N ↦ lo ≤ k.val ∧ k.val < hi) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, hk.2.1⟩
  have hinj :
      (Finset.univ.filter (fun k : Fin N ↦ lo ≤ k.val ∧ k.val < hi)).card ≤
      (Finset.Ico lo hi).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico] at hk ⊢
    exact hk
  exact (Finset.card_le_card hsub).trans (hinj.trans_eq (Nat.card_Ico lo hi))

/-- `rank1Prefix B m` equals the filtered cardinality `#{k : Fin N | k < m ∧ B k = true}`. -/
theorem rank1Prefix_eq_card_filter {N : ℕ} (B : BitString N) (m : ℕ) :
    rank1Prefix B m = (Finset.univ.filter (fun k : Fin N ↦ k.val < m ∧ B k = true)).card := by
  rfl

/-- `rangePopcount B lo hi` equals `#{k : Fin N | lo ≤ k ∧ k < hi ∧ B k = true}`. -/
theorem rangePopcount_eq_card_filter {N : ℕ} (B : BitString N) (lo hi : ℕ) :
    rangePopcount B lo hi =
      (Finset.univ.filter (fun k : Fin N ↦ lo ≤ k.val ∧ k.val < hi ∧ B k = true)).card := by
  rfl

/-- `rank1 B i` equals `rank1Prefix B (i.val + 1)`. -/
theorem rank1_eq_rank1Prefix_succ {N : ℕ} (B : BitString N) (i : Fin N) :
    rank1 B i = rank1Prefix B (i.val + 1) := by
  rfl

/-- At the last index `N - 1` of a non-empty bit vector, `rank1` equals total weight. -/
theorem rank1_last_eq_weight {N : ℕ} (B : BitString N) (hN : 0 < N) :
    rank1 B ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = BitString.weight B := by
  rw [rank1_eq_rank1Prefix_succ, Nat.sub_add_cancel hN, rank1Prefix_full]

/-- `rank1 B i` equals the inclusive-prefix cardinality `#{k : Fin N | k ≤ i ∧ B k = true}`. -/
theorem rank1_eq_card_filter {N : ℕ} (B : BitString N) (i : Fin N) :
    rank1 B i = (Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val ∧ B k = true)).card := by
  unfold rank1 rank1Prefix
  refine congrArg Finset.card ?_
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_left' Nat.lt_succ_iff

/-- `rank0 B i` equals the inclusive-prefix cardinality `#{k : Fin N | k ≤ i ∧ B k = false}`. -/
theorem rank0_eq_card_filter {N : ℕ} (B : BitString N) (i : Fin N) :
    rank0 B i = (Finset.univ.filter (fun k : Fin N ↦ k.val ≤ i.val ∧ B k = false)).card := by
  unfold rank0 rank0Prefix
  refine congrArg Finset.card ?_
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_left' Nat.lt_succ_iff

/-- `rank1 B` is monotone in the query position. -/
theorem rank1_mono {N : ℕ} (B : BitString N) : Monotone (rank1 B) :=
  fun _ _ hab ↦ rank1Prefix_mono B (Nat.add_le_add_right hab 1)

/-- `rank0 B` is monotone in the query position. -/
theorem rank0_mono {N : ℕ} (B : BitString N) : Monotone (rank0 B) :=
  fun _ _ hab ↦ rank0Prefix_mono B (Nat.add_le_add_right hab 1)

/-- `rank1 B i ≤ i.val + 1`. -/
theorem rank1_le {N : ℕ} (B : BitString N) (i : Fin N) : rank1 B i ≤ i.val + 1 :=
  rank1Prefix_le B (i.val + 1)

/-- `rank1 B i ≤ BitString.weight B`. -/
theorem rank1_le_weight {N : ℕ} (B : BitString N) (i : Fin N) :
    rank1 B i ≤ BitString.weight B :=
  rank1Prefix_le_weight B (i.val + 1)

/-- `rank0Prefix` equals `rank1Prefix` on the bitwise complement `!B`. -/
theorem rank0Prefix_eq_rank1Prefix_not {N : ℕ} (B : BitString N) (m : ℕ) :
    rank0Prefix B m = rank1Prefix (fun k ↦ !B k) m := by
  unfold rank0Prefix rank1Prefix
  refine congrArg Finset.card ?_
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']

/-- `rank0 B i` equals `rank1` on the bitwise complement `!B`. -/
theorem rank0_eq_rank1_not {N : ℕ} (B : BitString N) (i : Fin N) :
    rank0 B i = rank1 (fun k ↦ !B k) i :=
  rank0Prefix_eq_rank1Prefix_not B (i.val + 1)

/-- Complementary prefix partition: `rank0Prefix B m + rank1Prefix B m = min N m`. -/
theorem rank0Prefix_add_rank1Prefix {N : ℕ} (B : BitString N) (m : ℕ) :
    rank0Prefix B m + rank1Prefix B m = min N m := by
  unfold rank0Prefix rank1Prefix
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin N ↦ k.val < m ∧ B k = false))
      (Finset.univ.filter (fun k : Fin N ↦ k.val < m ∧ B k = true)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    rw [h1.2] at h2
    cases h2.2
  rw [← Finset.card_union_of_disjoint hdisj, ← Fin.card_filter_val_lt (n := N) (m := m)]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases B k <;> simp

/-- Complementary inclusive rank identity: `rank0 B i + rank1 B i = i.val + 1`. -/
theorem rank0_add_rank1 {N : ℕ} (B : BitString N) (i : Fin N) :
    rank0 B i + rank1 B i = i.val + 1 := by
  have h := rank0Prefix_add_rank1Prefix B (i.val + 1)
  rwa [Nat.min_eq_right (Nat.succ_le_of_lt i.isLt)] at h

/-- **Equation (7)** (`main.tex:142`): `rank₀(B, i) = (i + 1) - rank₁(B, i)`. -/
theorem rank0_eq_sub_rank1 {N : ℕ} (B : BitString N) (i : Fin N) :
    rank0 B i = (i.val + 1) - rank1 B i := by
  have h := rank0_add_rank1 B i
  omega

/-- At the last index `N - 1` of a non-empty bit vector, `rank0` equals `N - weight B`. -/
theorem rank0_last_eq_sub_weight {N : ℕ} (B : BitString N) (hN : 0 < N) :
    rank0 B ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = N - BitString.weight B := by
  rw [rank0_eq_sub_rank1, rank1_last_eq_weight B hN, Nat.sub_add_cancel hN]

/-- `rank0 B i ≤ i.val + 1`. -/
theorem rank0_le {N : ℕ} (B : BitString N) (i : Fin N) : rank0 B i ≤ i.val + 1 := by
  have h := rank0_add_rank1 B i
  omega

/-! ### Bridge to Upstream `CslibFrontier` `FourRussians` Operations -/

/-- `rank1Prefix B m` agrees 1:1 with upstream `FourRussians.rank1` from `CslibFrontier`. -/
theorem rank1Prefix_eq_fourRussians {N : ℕ} (B : BitString N) (m : Fin (N + 1)) :
    rank1Prefix B m.val = FourRussians.rank1 N (BitString.equivFin N B) m := by
  rw [rank1Prefix, FourRussians.rank1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_range] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have htest : ((BitString.equivFin N B).val.testBit k.val) = B k := by
      rw [← BitString.equivFin_symm_apply, Equiv.symm_apply_apply]
    rw [htest, hk.2]
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
    have hjN : j < N := Nat.lt_of_lt_of_le hj.1 (Nat.le_of_lt_succ m.isLt)
    refine ⟨⟨j, hjN⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, ?_⟩
    have htest : ((BitString.equivFin N B).val.testBit j) = B ⟨j, hjN⟩ := by
      rw [← BitString.equivFin_symm_apply (i := ⟨j, hjN⟩), Equiv.symm_apply_apply]
    rw [← htest, hj.2]

/-- Inclusive `rank1 B i` agrees 1:1 with upstream `FourRussians.rank1` at `i + 1`. -/
theorem rank1_eq_fourRussians {N : ℕ} (B : BitString N) (i : Fin N) :
    rank1 B i =
      FourRussians.rank1 N (BitString.equivFin N B) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
  rank1Prefix_eq_fourRussians B ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- `select1 B j` agrees 1:1 with upstream `FourRussians.select1`. -/
theorem select1_eq_fourRussians {N : ℕ} (B : BitString N) (j : ℕ) :
    select1 B j = FourRussians.select1 N (BitString.equivFin N B) j := by
  simp [select1, FourRussians.select1]

/-- `select0 B j` agrees 1:1 with upstream `FourRussians.select0`. -/
theorem select0_eq_fourRussians {N : ℕ} (B : BitString N) (j : ℕ) :
    select0 B j = FourRussians.select0 N (BitString.equivFin N B) j := by
  unfold select0 FourRussians.select0
  rw [Equiv.symm_apply_apply]

/-! ### Select Specifications and Characterizations -/

/-- `select0` is `select1` on the bitwise complement `!B`. -/
theorem select0_eq_select1_not {N : ℕ} (B : BitString N) (j : ℕ) :
    select0 B j = select1 (fun k ↦ !B k) j := by
  rfl

/-- Domain completeness for `select1`: defined iff `j < BitString.weight B`. -/
theorem select1_isSome_iff {N : ℕ} (B : BitString N) (j : ℕ) :
    (select1 B j).isSome ↔ j < BitString.weight B := by
  rw [select1_eq_fourRussians, FourRussians.select1_isSome_iff, FourRussians.popcount_eq_spec]
  simp

/-- Domain completeness for `select0`: defined iff `j < N - BitString.weight B`. -/
theorem select0_isSome_iff {N : ℕ} (B : BitString N) (j : ℕ) :
    (select0 B j).isSome ↔ j < N - BitString.weight B := by
  rw [select0_eq_fourRussians, FourRussians.select0_isSome_iff, FourRussians.popcount_eq_spec]
  simp

/-- `select1 B j = none` iff `BitString.weight B ≤ j`. -/
theorem select1_eq_none_iff {N : ℕ} (B : BitString N) (j : ℕ) :
    select1 B j = none ↔ BitString.weight B ≤ j := by
  rw [← Option.not_isSome_iff_eq_none, select1_isSome_iff, not_lt]

/-- `select0 B j = none` iff `N - BitString.weight B ≤ j`. -/
theorem select0_eq_none_iff {N : ℕ} (B : BitString N) (j : ℕ) :
    select0 B j = none ↔ N - BitString.weight B ≤ j := by
  rw [← Option.not_isSome_iff_eq_none, select0_isSome_iff, not_lt]

/-- Soundness of `select1`: any returned position holds a 1-bit. -/
theorem select1_sound {N : ℕ} (B : BitString N) {j : ℕ} {i : Fin N}
    (h : select1 B j = some i) : B i = true := by
  rw [select1_eq_fourRussians] at h
  have hs := FourRussians.select1_sound N (BitString.equivFin N B) j i h
  have htest : ((BitString.equivFin N B).val.testBit i.val) = B i := by
    rw [← BitString.equivFin_symm_apply, Equiv.symm_apply_apply]
  rwa [htest] at hs

/-- Soundness of `select0`: any returned position holds a 0-bit. -/
theorem select0_sound {N : ℕ} (B : BitString N) {j : ℕ} {i : Fin N}
    (h : select0 B j = some i) : B i = false := by
  have hs := select1_sound (fun k ↦ !B k) h
  simpa using hs

/-- Exclusive prefix rank at `select1 B j = some i` equals `j`. -/
theorem select1_rank1Prefix {N : ℕ} (B : BitString N) {j : ℕ} {i : Fin N}
    (h : select1 B j = some i) : rank1Prefix B i.val = j := by
  rw [select1_eq_fourRussians] at h
  rw [rank1Prefix_eq_fourRussians B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩]
  exact FourRussians.rank1_select1 N (BitString.equivFin N B) j i h

/-- Inclusive rank at `select1 B j = some i` equals `j + 1`. -/
theorem select1_rank1 {N : ℕ} (B : BitString N) {j : ℕ} {i : Fin N}
    (h : select1 B j = some i) : rank1 B i = j + 1 := by
  rw [rank1, rank1Prefix_succ, select1_rank1Prefix B h, select1_sound B h]
  rfl

/-- Exclusive 0-rank at `select0 B j = some i` equals `j`. -/
theorem select0_rank0Prefix {N : ℕ} (B : BitString N) {j : ℕ} {i : Fin N}
    (h : select0 B j = some i) : rank0Prefix B i.val = j := by
  rw [rank0Prefix_eq_rank1Prefix_not]
  exact select1_rank1Prefix (fun k ↦ !B k) h

/-- Inclusive 0-rank at `select0 B j = some i` equals `j + 1`. -/
theorem select0_rank0 {N : ℕ} (B : BitString N) {j : ℕ} {i : Fin N}
    (h : select0 B j = some i) : rank0 B i = j + 1 := by
  rw [rank0_eq_rank1_not]
  exact select1_rank1 (fun k ↦ !B k) h

/-- Exact characterization of `select1`: `select1 B j = some i` iff `B i = true` and
`rank1Prefix B i.val = j`. -/
theorem select1_eq_some_iff {N : ℕ} (B : BitString N) (j : ℕ) (i : Fin N) :
    select1 B j = some i ↔ B i = true ∧ rank1Prefix B i.val = j := by
  constructor
  · intro h
    exact ⟨select1_sound B h, select1_rank1Prefix B h⟩
  · rintro ⟨hbi, hpref⟩
    have hj : j < BitString.weight B := by
      have hsucc : rank1Prefix B (i.val + 1) = j + 1 := by
        rw [rank1Prefix_succ, hpref, hbi]; rfl
      have hle := rank1Prefix_le_weight B (i.val + 1)
      omega
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp ((select1_isSome_iff B j).mpr hj)
    have hbi' : B i' = true := select1_sound B hi'
    have hpref' : rank1Prefix B i'.val = j := select1_rank1Prefix B hi'
    have heq : i' = i := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : rank1Prefix B (i'.val + 1) ≤ rank1Prefix B i.val :=
          rank1Prefix_mono B (Nat.succ_le_of_lt hlt)
        rw [rank1Prefix_succ, hpref', hbi', hpref] at h1
        simp only [Bool.toNat_true] at h1
        omega
      · have h1 : rank1Prefix B (i.val + 1) ≤ rank1Prefix B i'.val :=
          rank1Prefix_mono B (Nat.succ_le_of_lt hgt)
        rw [rank1Prefix_succ, hpref, hbi, hpref'] at h1
        simp only [Bool.toNat_true] at h1
        omega
    rwa [heq] at hi'

/-- Least-index characterization of `select1`: `select1 B j = some i` iff `j < rank1 B i` and
every `k < i` satisfies `rank1 B k ≤ j`. -/
theorem select1_eq_some_iff_least {N : ℕ} (B : BitString N) (j : ℕ) (i : Fin N) :
    select1 B j = some i ↔ j < rank1 B i ∧ ∀ k : Fin N, k < i → rank1 B k ≤ j := by
  rw [select1_eq_some_iff]
  constructor
  · rintro ⟨hbi, hpref⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [rank1, rank1Prefix_succ, hpref, hbi]
      simp
    · have hle : rank1Prefix B (k.val + 1) ≤ rank1Prefix B i.val :=
        rank1Prefix_mono B (Nat.succ_le_of_lt hk)
      simpa [rank1, hpref] using hle
  · rintro ⟨hlt, hmin⟩
    have hpref_le : rank1Prefix B i.val ≤ j := by
      cases hi : i.val with
      | zero => simp
      | succ m =>
        have hm : m < N := by omega
        have hkm : (⟨m, hm⟩ : Fin N) < i := by
          change m < i.val
          omega
        simpa [rank1, hi] using hmin ⟨m, hm⟩ hkm
    have hsucc := rank1Prefix_succ B i
    rw [← rank1] at hsucc
    cases hbi : B i with
    | false =>
      rw [hbi] at hsucc
      simp at hsucc
      omega
    | true =>
      rw [hbi] at hsucc
      simp at hsucc
      exact ⟨rfl, by omega⟩

/-- Least-index characterization of `select0`: `select0 B j = some i` iff `j < rank0 B i` and
every `k < i` satisfies `rank0 B k ≤ j`. -/
theorem select0_eq_some_iff_least {N : ℕ} (B : BitString N) (j : ℕ) (i : Fin N) :
    select0 B j = some i ↔ j < rank0 B i ∧ ∀ k : Fin N, k < i → rank0 B k ≤ j := by
  simpa [select0_eq_select1_not, rank0_eq_rank1_not] using
    select1_eq_some_iff_least (fun k ↦ !B k) j i

/-- Strict monotonicity of `select1`: if `j₁ < j₂`, `select1 B j₁ = some i₁`, and
`select1 B j₂ = some i₂`, then `i₁ < i₂`. -/
theorem select1_strictMono {N : ℕ} (B : BitString N) {j₁ j₂ : ℕ} {i₁ i₂ : Fin N}
    (hj : j₁ < j₂) (h1 : select1 B j₁ = some i₁) (h2 : select1 B j₂ = some i₂) :
    i₁ < i₂ := by
  have hr1 : rank1 B i₁ = j₁ + 1 := select1_rank1 B h1
  have hr2 : rank1 B i₂ = j₂ + 1 := select1_rank1 B h2
  by_contra hnot
  have hle : i₂ ≤ i₁ := not_lt.mp hnot
  have hrm := rank1_mono B hle
  omega

/-- Monotonicity of `select1`: if `j₁ ≤ j₂`, `select1 B j₁ = some i₁`, and
`select1 B j₂ = some i₂`, then `i₁ ≤ i₂`. -/
theorem select1_mono {N : ℕ} (B : BitString N) {j₁ j₂ : ℕ} {i₁ i₂ : Fin N}
    (hj : j₁ ≤ j₂) (h1 : select1 B j₁ = some i₁) (h2 : select1 B j₂ = some i₂) :
    i₁ ≤ i₂ := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [h1] at h2
    exact le_of_eq (Option.some.inj h2)
  · exact le_of_lt (select1_strictMono B hlt h1 h2)

/-- Strict monotonicity of `select0`. -/
theorem select0_strictMono {N : ℕ} (B : BitString N) {j₁ j₂ : ℕ} {i₁ i₂ : Fin N}
    (hj : j₁ < j₂) (h1 : select0 B j₁ = some i₁) (h2 : select0 B j₂ = some i₂) :
    i₁ < i₂ :=
  select1_strictMono (fun k ↦ !B k) hj h1 h2

/-- Monotonicity of `select0`. -/
theorem select0_mono {N : ℕ} (B : BitString N) {j₁ j₂ : ℕ} {i₁ i₂ : Fin N}
    (hj : j₁ ≤ j₂) (h1 : select0 B j₁ = some i₁) (h2 : select0 B j₂ = some i₂) :
    i₁ ≤ i₂ :=
  select1_mono (fun k ↦ !B k) hj h1 h2

/-! ### Monotone Binary Search (`lowerBound`) -/

/-- Executable binary search on a monotone function `f : ℕ → ℕ`: finds the smallest `m ∈ [lo, hi]`
satisfying `target < f m`. -/
def lowerBound (f : ℕ → ℕ) (target lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if target < f mid then
      lowerBound f target lo mid
    else
      lowerBound f target (mid + 1) hi
  else
    lo
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Worst-case comparison count of `lowerBound` on an interval `[lo, hi]`. -/
def lowerBoundSteps (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    1 + max (lowerBoundSteps lo mid) (lowerBoundSteps (mid + 1) hi)
  else
    0
termination_by hi - lo
decreasing_by
  all_goals omega

/-- `lowerBound` returns an index within `[lo, hi]` whenever `lo ≤ hi`. -/
theorem lowerBound_mem_Icc (f : ℕ → ℕ) (target lo hi : ℕ) (hle : lo ≤ hi) :
    lo ≤ lowerBound f target lo hi ∧ lowerBound f target lo hi ≤ hi := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold lowerBound
    split_ifs with hlt
    · dsimp only
      split_ifs with hcmp
      · have h1 := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) rfl
        omega
      · have h2 := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi (by omega) rfl
        omega
    · omega

/-- Exact correctness of `lowerBound`: for any monotone `f`, if every index `< lo` has
`f k ≤ target` and `target < f hi`, then `lowerBound f target lo hi` returns the least index `m`
with `target < f m`. -/
theorem lowerBound_spec {f : ℕ → ℕ} (hf : Monotone f) (target lo hi : ℕ)
    (hle : lo ≤ hi) (hlo : ∀ k < lo, f k ≤ target) (hhi : target < f hi) :
    target < f (lowerBound f target lo hi) ∧
      ∀ k < lowerBound f target lo hi, f k ≤ target := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold lowerBound
    split_ifs with hlt
    · dsimp only
      split_ifs with hcmp
      · exact ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) hlo hcmp rfl
      · refine ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi (by omega)
          ?_ hhi rfl
        intro k hk
        exact (hf (Nat.le_of_lt_succ hk)).trans (not_lt.mp hcmp)
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨hhi, hlo⟩

/-- Exact logarithmic step bound: `lowerBound` over a window of size `K = hi - lo + 1` takes at
most `⌈log₂ K⌉` comparisons (`main.tex:333, 339`). -/
theorem lowerBoundSteps_le_clog (lo hi : ℕ) (hle : lo ≤ hi) :
    lowerBoundSteps lo hi ≤ Nat.clog 2 (hi - lo + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold lowerBoundSteps
    split_ifs with hlt
    · dsimp only
      set mid := (lo + hi) / 2
      have hleft : lowerBoundSteps lo mid ≤ Nat.clog 2 (mid - lo + 1) :=
        ih (mid - lo) (by omega) lo mid (by omega) rfl
      have hright : lowerBoundSteps (mid + 1) hi ≤ Nat.clog 2 (hi - (mid + 1) + 1) :=
        ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) rfl
      have hK_gt : 1 < hi - lo + 1 := by omega
      have hclog_pos : 0 < Nat.clog 2 (hi - lo + 1) := Nat.clog_pos (by omega) hK_gt
      have hpow : hi - lo + 1 ≤ 2 ^ Nat.clog 2 (hi - lo + 1) :=
        Nat.le_pow_clog (by omega) _
      have hhalf_left : mid - lo + 1 ≤ 2 ^ (Nat.clog 2 (hi - lo + 1) - 1) := by
        have h2 : 2 * (mid - lo + 1) ≤ (hi - lo + 1) + 1 := by omega
        have h2pow : 2 ^ Nat.clog 2 (hi - lo + 1) = 2 * 2 ^ (Nat.clog 2 (hi - lo + 1) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ']
        omega
      have hhalf_right : hi - (mid + 1) + 1 ≤ 2 ^ (Nat.clog 2 (hi - lo + 1) - 1) := by
        have h2 : 2 * (hi - (mid + 1) + 1) ≤ hi - lo + 1 := by omega
        have h2pow : 2 ^ Nat.clog 2 (hi - lo + 1) = 2 * 2 ^ (Nat.clog 2 (hi - lo + 1) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ']
        omega
      have h1 : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 :=
        Nat.clog_le_of_le_pow hhalf_left
      have h2 : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 :=
        Nat.clog_le_of_le_pow hhalf_right
      rw [← hd]
      omega
    · simp

/-- Numerical verification for `main.tex:339`: binary search (`lowerBound`) over `107` candidate
superblocks (`[0, 106]`) takes at most `⌈log₂ 107⌉ = 7` comparison steps. -/
theorem lowerBoundSteps_107_le_seven : lowerBoundSteps 0 106 ≤ 7 := by
  have h := lowerBoundSteps_le_clog 0 106 (Nat.zero_le 106)
  have hclog : Nat.clog 2 107 = 7 := by decide
  simpa [hclog] using h

end Papers.arxiv_2605_25528
