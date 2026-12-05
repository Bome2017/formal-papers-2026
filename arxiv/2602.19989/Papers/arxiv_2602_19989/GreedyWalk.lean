module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19989.Errata

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Sequence Concatenation API and Greedy Walk Avoidance in $\mathbb{Z}$

Foundational sequence concatenation identities and the greedy walk avoidance theorem over
$\mathbb{Z}$ used to construct orderings of positive and negative blocks with controlled
initial-segment intersections:

1. **Bounded-length initial segment sums (`initialSegmentSumsPrefix`)**: prefix-restricted
   initial segment sums `{0} ∪ {partialSum b k | k + 1 ≤ t}` with membership and cardinality
   bounds.
2. **Sequence concatenation (`appendSeq` and `revConcatMid`)**: indexing lemmas and partial-sum
   decomposition formulas for concatenated sequences and reversed-middle-right concatenations.
3. **Greedy walk step and avoidance theorem (`greedyWalkStep`, `greedyWalk_avoidance_bound`)**:
   greedy selection of positive integers avoiding forbidden sets and prefix target families
   `Y 0, ..., Y (m - 1)` while bounding the intersection of `initialSegmentSums b` with every
   target set `Y j`.

## Main declarations

* `Papers.arxiv_2602_19989.initialSegmentSumsPrefix`,
  `Papers.arxiv_2602_19989.mem_initialSegmentSumsPrefix_iff`,
  `Papers.arxiv_2602_19989.card_initialSegmentSumsPrefix_le`: prefix-bounded initial segment
  sums and their `≤ t + 1` cardinality bound.
* `Papers.arxiv_2602_19989.appendSeq`,
  `Papers.arxiv_2602_19989.partialSum_appendSeq_left`,
  `Papers.arxiv_2602_19989.partialSum_appendSeq_right`,
  `Papers.arxiv_2602_19989.partialSum_revConcatMid_left`,
  `Papers.arxiv_2602_19989.partialSum_revConcatMid_mid`,
  `Papers.arxiv_2602_19989.partialSum_revConcatMid_right`: partial-sum formulas for
  concatenated and reversed-middle-right sequences.
* `Papers.arxiv_2602_19989.greedyWalkStep`,
  `Papers.arxiv_2602_19989.greedyWalkStep_mem`,
  `Papers.arxiv_2602_19989.greedyWalkStep_notMem_forbid`,
  `Papers.arxiv_2602_19989.greedyWalk_avoidance_bound`,
  `Papers.arxiv_2602_19989.greedyWalkState`,
  `Papers.arxiv_2602_19989.greedyWalkSeq`,
  `Papers.arxiv_2602_19989.greedyWalkSeq_avoidance_bound`:
  greedy walk construction and target-intersection bound over $\mathbb{Z}$.

## Source correspondence

* Section 2.2 and Section 2.3 of
  `new.tex`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Bounded-Length Initial Segment Sums -/

/-- The finset of initial segment sums of `b : Fin m → G` of length at most `t`, consisting of
`0` together with `partialSum b k` for all `k : Fin m` with `k.1 + 1 ≤ t`. -/
@[expose] def initialSegmentSumsPrefix {G : Type*} [AddGroup G] [DecidableEq G] (t : ℕ)
    {m : ℕ} (b : Fin m → G) : Finset G :=
  insert 0 ((Finset.univ.filter (fun k : Fin m ↦ k.1 + 1 ≤ t)).image (partialSum b))

/-- Definitional unfolding of `initialSegmentSumsPrefix`. -/
theorem initialSegmentSumsPrefix_def {G : Type*} [AddGroup G] [DecidableEq G] (t : ℕ) {m : ℕ}
    (b : Fin m → G) :
    initialSegmentSumsPrefix t b =
      insert 0 ((Finset.univ.filter (fun k : Fin m ↦ k.1 + 1 ≤ t)).image (partialSum b)) :=
  rfl

@[simp, grind =]
theorem mem_initialSegmentSumsPrefix_iff {G : Type*} [AddGroup G] [DecidableEq G] (t : ℕ)
    {m : ℕ} (b : Fin m → G) (x : G) :
    x ∈ initialSegmentSumsPrefix t b ↔
      x = 0 ∨ ∃ k : Fin m, k.1 + 1 ≤ t ∧ partialSum b k = x := by
  simp only [initialSegmentSumsPrefix, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The number of initial segment sums of length at most `t` is at most `t + 1`. -/
theorem card_initialSegmentSumsPrefix_le {G : Type*} [AddGroup G] [DecidableEq G] (t : ℕ)
    {m : ℕ} (b : Fin m → G) :
    #(initialSegmentSumsPrefix t b) ≤ t + 1 := by
  rw [initialSegmentSumsPrefix]
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_image_le.trans ?_
  have hcard : #(Finset.univ.filter (fun k : Fin m ↦ k.1 + 1 ≤ t)) ≤ #(Finset.range t) := by
    refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ Fin.ext h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  simpa using hcard

/-! ### 2. Sequence Concatenation and Partial-Sum Decomposition -/

/-- Concatenation of `a : Fin m → G` followed by `b : Fin r → G` into `Fin (m + r) → G`. -/
@[expose] def appendSeq {G : Type*} {m r : ℕ} (a : Fin m → G) (b : Fin r → G) :
    Fin (m + r) → G :=
  fun i ↦ if h : i.1 < m then a ⟨i.1, h⟩ else b ⟨i.1 - m, by omega⟩

/-- Definitional unfolding of `appendSeq`. -/
theorem appendSeq_def {G : Type*} {m r : ℕ} (a : Fin m → G) (b : Fin r → G) :
    appendSeq a b = fun i ↦ if h : i.1 < m then a ⟨i.1, h⟩ else b ⟨i.1 - m, by omega⟩ :=
  rfl

/-- Elementwise application of `appendSeq`. -/
theorem appendSeq_apply {G : Type*} {m r : ℕ} (a : Fin m → G) (b : Fin r → G)
    (i : Fin (m + r)) :
    appendSeq a b i = if h : i.1 < m then a ⟨i.1, h⟩ else b ⟨i.1 - m, by omega⟩ :=
  rfl

@[simp, grind =]
theorem appendSeq_castAdd {G : Type*} {m r : ℕ} (a : Fin m → G) (b : Fin r → G) (i : Fin m) :
    appendSeq a b (i.castAdd r) = a i := by
  simp [appendSeq]

@[simp, grind =]
theorem appendSeq_natAdd {G : Type*} {m r : ℕ} (a : Fin m → G) (b : Fin r → G) (j : Fin r) :
    appendSeq a b (j.natAdd m) = b j := by
  simp [appendSeq]

private lemma fin_mk_eq {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ :=
  Fin.ext h

private lemma fin_mk_eq_natAdd {m r a b : ℕ} {ha : a < m + r} {hb : b < r} (h : a = m + b) :
    (⟨a, ha⟩ : Fin (m + r)) = (⟨b, hb⟩ : Fin r).natAdd m :=
  Fin.ext (by simpa [Fin.val_natAdd] using h)

private lemma partialSum_fin_zero' {G : Type*} [AddGroup G] {m : ℕ} (a : Fin m → G)
    (h0 : 0 < m) :
    partialSum a ⟨0, h0⟩ = a ⟨0, h0⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact partialSum_mk_zero a h0

private lemma partialSum_fin_succ' {G : Type*} [AddGroup G] {m : ℕ} (a : Fin m → G)
    (k : ℕ) (hk : k + 1 < m) :
    partialSum a ⟨k + 1, hk⟩ = partialSum a ⟨k, by omega⟩ + a ⟨k + 1, hk⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact partialSum_mk_succ a hk

/-- Partial sums of `appendSeq a b` in the left block `a` coincide with `partialSum a`. -/
theorem partialSum_appendSeq_left {G : Type*} [AddGroup G] {m r : ℕ}
    (a : Fin m → G) (b : Fin r → G) (i : Fin m) :
    partialSum (appendSeq a b) (i.castAdd r) = partialSum a i := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero =>
    change partialSum (appendSeq a b) ⟨0, Nat.lt_add_right r hi⟩ = partialSum a ⟨0, hi⟩
    rw [partialSum_fin_zero', partialSum_fin_zero']
    exact appendSeq_castAdd a b ⟨0, hi⟩
  | succ k ih =>
    have hk : k < m := Nat.lt_of_succ_lt hi
    change partialSum (appendSeq a b) ⟨k + 1, Nat.lt_add_right r hi⟩ =
      partialSum a ⟨k + 1, hi⟩
    rw [partialSum_fin_succ', partialSum_fin_succ']
    have hprev : (⟨k, by omega⟩ : Fin (m + r)) = (⟨k, hk⟩ : Fin m).castAdd r := rfl
    rw [hprev, ih hk]
    congr 1
    exact appendSeq_castAdd a b ⟨k + 1, hi⟩

/-- Partial sums of `appendSeq a b` in the right block `b` equal the total sum of `a` (when
`0 < m`) plus `partialSum b`. -/
theorem partialSum_appendSeq_right {G : Type*} [AddGroup G] {m r : ℕ}
    (a : Fin m → G) (b : Fin r → G) (j : Fin r) :
    partialSum (appendSeq a b) (j.natAdd m) =
      (if hm : 0 < m then partialSum a ⟨m - 1, by omega⟩ else 0) + partialSum b j := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    change partialSum (appendSeq a b) ⟨m + 0, Nat.add_lt_add_left hj m⟩ =
      (if hm : 0 < m then partialSum a ⟨m - 1, by omega⟩ else 0) + partialSum b ⟨0, hj⟩
    rw [partialSum_fin_zero' b hj]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte]
      have hm1 : (m - 1) + 1 < m + r := by omega
      rw [@fin_mk_eq _ _ _ (Nat.add_lt_add_left hj m) hm1 (by omega), partialSum_fin_succ']
      have hleft : (⟨m - 1, Nat.lt_of_succ_lt hm1⟩ : Fin (m + r)) =
          (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).castAdd r := rfl
      rw [hleft, partialSum_appendSeq_left,
        @fin_mk_eq_natAdd m r ((m - 1) + 1) 0 hm1 hj (by omega), appendSeq_natAdd]
    · simp only [hm, ↓reduceDIte, zero_add]
      have h0 : 0 < m + r := by omega
      rw [@fin_mk_eq (m + r) (m + 0) 0 (Nat.add_lt_add_left hj m) h0 (by omega),
        partialSum_fin_zero',
        @fin_mk_eq_natAdd m r 0 0 h0 hj (by omega), appendSeq_natAdd]
  | succ k ih =>
    have hk : k < r := Nat.lt_of_succ_lt hj
    change partialSum (appendSeq a b) ⟨m + (k + 1), Nat.add_lt_add_left hj m⟩ =
      (if hm : 0 < m then partialSum a ⟨m - 1, by omega⟩ else 0) + partialSum b ⟨k + 1, hj⟩
    have hmk : (m + k) + 1 < m + r := by omega
    rw [@fin_mk_eq _ _ _ (Nat.add_lt_add_left hj m) hmk (by omega), partialSum_fin_succ',
      partialSum_fin_succ' b k hj,
      @fin_mk_eq_natAdd m r (m + k) k (Nat.lt_of_succ_lt hmk) hk rfl, ih hk,
      @fin_mk_eq_natAdd m r ((m + k) + 1) (k + 1) hmk hj (by omega), appendSeq_natAdd, add_assoc]

/-- Partial sums of `appendSeq a b` in the right block `b` when `0 < m`. -/
theorem partialSum_appendSeq_right_of_pos {G : Type*} [AddGroup G] {m r : ℕ}
    (a : Fin m → G) (b : Fin r → G) (hm : 0 < m) (j : Fin r) :
    partialSum (appendSeq a b) (j.natAdd m) = partialSum a ⟨m - 1, by omega⟩ + partialSum b j := by
  simp only [partialSum_appendSeq_right, hm, ↓reduceDIte]

private lemma partialSum_revConcatMid_left_aux {G : Type*} [AddCommGroup G] {m r : ℕ}
    (p : Fin m → G) (δ : G) (n : Fin r → G) (i : ℕ) (hi : i < m) :
    partialSum (revConcatMid p δ n) ⟨i, by omega⟩ =
      if _ : i + 1 < m then
        partialSum p ⟨m - 1, by omega⟩ - partialSum p ⟨m - 2 - i, by omega⟩
      else
        partialSum p ⟨m - 1, by omega⟩ := by
  induction i with
  | zero =>
    rw [partialSum_fin_zero']
    have h0 : revConcatMid p δ n ⟨0, by omega⟩ = p ⟨m - 1, by omega⟩ := by
      simp [revConcatMid_apply, hi]
    rw [h0]
    by_cases h : 0 + 1 < m
    · simp only [h, ↓reduceDIte]
      have hm2 : (m - 2) + 1 < m := by omega
      rw [@fin_mk_eq m (m - 1) ((m - 2) + 1) (by omega) hm2 (by omega), partialSum_fin_succ',
        @fin_mk_eq m (m - 2) (m - 2 - 0) (Nat.lt_of_succ_lt hm2) (by omega) (by omega),
        @fin_mk_eq m ((m - 2) + 1) (m - 1) hm2 (by omega) (by omega), add_sub_cancel_left]
    · simp only [h, ↓reduceDIte]
      rw [@fin_mk_eq m (m - 1) 0 (by omega) hi (by omega), partialSum_fin_zero']
  | succ k ih =>
    have hk : k < m := Nat.lt_of_succ_lt hi
    rw [partialSum_fin_succ']
    have hcur : revConcatMid p δ n ⟨k + 1, by omega⟩ = p ⟨m - 1 - (k + 1), by omega⟩ := by
      simp [revConcatMid_apply, hi]
    rw [hcur, ih hk]
    simp only [hi, ↓reduceDIte]
    by_cases h : (k + 1) + 1 < m
    · simp only [h, ↓reduceDIte]
      have hm2 : (m - 2 - (k + 1)) + 1 < m := by omega
      rw [@fin_mk_eq m (m - 2 - k) ((m - 2 - (k + 1)) + 1) (by omega) hm2 (by omega),
        partialSum_fin_succ',
        @fin_mk_eq m ((m - 2 - (k + 1)) + 1) (m - 1 - (k + 1)) hm2 (by omega) (by omega)]
      abel
    · simp only [h, ↓reduceDIte]
      rw [@fin_mk_eq m (m - 2 - k) 0 (by omega) (by omega) (by omega),
        @fin_mk_eq m (m - 1 - (k + 1)) 0 (by omega) (by omega) (by omega),
        partialSum_fin_zero', sub_add_cancel]

/-- Partial sums of `revConcatMid p δ n` in the reversed prefix `p`. -/
theorem partialSum_revConcatMid_left {G : Type*} [AddCommGroup G] {m r : ℕ}
    (p : Fin m → G) (δ : G) (n : Fin r → G) (i : Fin m) :
    partialSum (revConcatMid p δ n) ⟨i.1, by omega⟩ =
      if _ : i.1 + 1 < m then
        partialSum p ⟨m - 1, by omega⟩ - partialSum p ⟨m - 2 - i.1, by omega⟩
      else
        partialSum p ⟨m - 1, by omega⟩ :=
  partialSum_revConcatMid_left_aux p δ n i.1 i.2

/-- Partial sum of `revConcatMid p δ n` at the central element `δ`. -/
theorem partialSum_revConcatMid_mid {G : Type*} [AddCommGroup G] {m r : ℕ}
    (p : Fin m → G) (δ : G) (n : Fin r → G) :
    partialSum (revConcatMid p δ n) ⟨m, by omega⟩ =
      (if hm : 0 < m then partialSum p ⟨m - 1, by omega⟩ else 0) + δ := by
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    have hm1 : (m - 1) + 1 < m + 1 + r := by omega
    rw [@fin_mk_eq (m + 1 + r) m ((m - 1) + 1) (by omega) hm1 (by omega), partialSum_fin_succ']
    have hmid : revConcatMid p δ n ⟨(m - 1) + 1, hm1⟩ = δ := by
      simp [revConcatMid_apply, show (m - 1) + 1 = m by omega]
    rw [partialSum_revConcatMid_left_aux p δ n (m - 1) (by omega)]
    simp only [show ¬ ((m - 1) + 1 < m) by omega, ↓reduceDIte, hmid]
  · simp only [hm, ↓reduceDIte, zero_add]
    rw [@fin_mk_eq (m + 1 + r) m 0 (by omega) (by omega) (by omega), partialSum_fin_zero']
    simp [revConcatMid_apply, show (0 : ℕ) = m by omega]

/-- Partial sum of `revConcatMid p δ n` at `δ` when `0 < m`. -/
theorem partialSum_revConcatMid_mid_of_pos {G : Type*} [AddCommGroup G] {m r : ℕ}
    (p : Fin m → G) (δ : G) (n : Fin r → G) (hm : 0 < m) :
    partialSum (revConcatMid p δ n) ⟨m, by omega⟩ = partialSum p ⟨m - 1, by omega⟩ + δ := by
  simp only [partialSum_revConcatMid_mid, hm, ↓reduceDIte]

private lemma partialSum_revConcatMid_right_aux {G : Type*} [AddCommGroup G] {m r : ℕ}
    (p : Fin m → G) (δ : G) (n : Fin r → G) (j : ℕ) (hj : j < r) :
    partialSum (revConcatMid p δ n) ⟨m + 1 + j, by omega⟩ =
      (if hm : 0 < m then partialSum p ⟨m - 1, by omega⟩ else 0) + δ + partialSum n ⟨j, hj⟩ := by
  induction j with
  | zero =>
    have hm1 : m + 1 < m + 1 + r := by omega
    rw [@fin_mk_eq (m + 1 + r) (m + 1 + 0) (m + 1) (by omega) hm1 (by omega),
      partialSum_fin_succ']
    have hcur : revConcatMid p δ n ⟨m + 1, hm1⟩ = n ⟨0, hj⟩ := by
      rw [revConcatMid_apply]
      simp only [show ¬ (m + 1 < m) by omega, ↓reduceDIte, show m + 1 ≠ m by omega]
      exact congrArg n (@fin_mk_eq r ((m + 1) - (m + 1)) 0 (by omega) hj (by omega))
    rw [partialSum_revConcatMid_mid, hcur, partialSum_fin_zero' n hj]
  | succ k ih =>
    have hk : k < r := Nat.lt_of_succ_lt hj
    have hmk : (m + 1 + k) + 1 < m + 1 + r := by omega
    rw [@fin_mk_eq (m + 1 + r) (m + 1 + (k + 1)) ((m + 1 + k) + 1) (by omega) hmk (by omega),
      partialSum_fin_succ', partialSum_fin_succ' n k hj]
    have hcur : revConcatMid p δ n ⟨(m + 1 + k) + 1, hmk⟩ = n ⟨k + 1, hj⟩ := by
      rw [revConcatMid_apply]
      simp only [show ¬ ((m + 1 + k) + 1 < m) by omega, ↓reduceDIte,
        show (m + 1 + k) + 1 ≠ m by omega]
      exact congrArg n (@fin_mk_eq r (((m + 1 + k) + 1) - (m + 1)) (k + 1) (by omega) hj (by omega))
    rw [ih hk, hcur, add_assoc]

/-- Partial sums of `revConcatMid p δ n` in the right block `n`. -/
theorem partialSum_revConcatMid_right {G : Type*} [AddCommGroup G] {m r : ℕ}
    (p : Fin m → G) (δ : G) (n : Fin r → G) (j : Fin r) :
    partialSum (revConcatMid p δ n) ⟨m + 1 + j.1, by omega⟩ =
      (if hm : 0 < m then partialSum p ⟨m - 1, by omega⟩ else 0) + δ + partialSum n j :=
  partialSum_revConcatMid_right_aux p δ n j.1 j.2

/-- Partial sums of `revConcatMid p δ n` in the right block `n` when `0 < m`. -/
theorem partialSum_revConcatMid_right_of_pos {G : Type*} [AddCommGroup G] {m r : ℕ}
    (p : Fin m → G) (δ : G) (n : Fin r → G) (hm : 0 < m) (j : Fin r) :
    partialSum (revConcatMid p δ n) ⟨m + 1 + j.1, by omega⟩ =
      partialSum p ⟨m - 1, by omega⟩ + δ + partialSum n j := by
  simp only [partialSum_revConcatMid_right, hm, ↓reduceDIte]

/-! ### 3. Greedy Walk Step and Avoidance Theorem in $\mathbb{Z}$ -/

/-- Total cardinality of the first `r` target sets `Y 0, ..., Y (r - 1)`. -/
@[expose] def prefixWeight {m : ℕ} (Y : Fin m → Finset ℤ) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), #(Y i)

/-- Definitional unfolding of `prefixWeight`. -/
theorem prefixWeight_def {m : ℕ} (Y : Fin m → Finset ℤ) (r : ℕ) :
    prefixWeight Y r = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), #(Y i) :=
  rfl

private lemma prefixWeight_zero {m : ℕ} (Y : Fin m → Finset ℤ) :
    prefixWeight Y 0 = 0 := by
  simp [prefixWeight]

private lemma prefixWeight_eq_sum_lt {m : ℕ} (Y : Fin m → Finset ℤ) (j : Fin m) :
    prefixWeight Y j.1 = ∑ i ∈ Finset.univ.filter (· < j), #(Y i) :=
  rfl

/-- Largest index `r ≤ m` such that `4 * prefixWeight Y r + 4 ≤ q` (or `0` when `q < 4`). -/
@[expose] def greedyJStar {m : ℕ} (Y : Fin m → Finset ℤ) (q : ℕ) : ℕ :=
  let valid := (Finset.range (m + 1)).filter (fun r ↦ 4 * prefixWeight Y r + 4 ≤ q)
  if h : valid.Nonempty then valid.max' h else 0

/-- Definitional unfolding of `greedyJStar`. -/
theorem greedyJStar_def {m : ℕ} (Y : Fin m → Finset ℤ) (q : ℕ) :
    greedyJStar Y q =
      let valid := (Finset.range (m + 1)).filter (fun r ↦ 4 * prefixWeight Y r + 4 ≤ q)
      if h : valid.Nonempty then valid.max' h else 0 :=
  rfl

private lemma greedyJStar_nonempty {m : ℕ} (Y : Fin m → Finset ℤ) {q : ℕ} (hq : 4 ≤ q) :
    ((Finset.range (m + 1)).filter (fun r ↦ 4 * prefixWeight Y r + 4 ≤ q)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m),
    by simp [prefixWeight_zero, hq]⟩⟩

private lemma greedyJStar_spec {m : ℕ} (Y : Fin m → Finset ℤ) {q : ℕ} (hq : 4 ≤ q) :
    4 * prefixWeight Y (greedyJStar Y q) + 4 ≤ q := by
  have h := greedyJStar_nonempty Y hq
  dsimp only [greedyJStar]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ ‹_›)).2

private lemma lt_four_mul_prefixWeight_add_four {m : ℕ} (Y : Fin m → Finset ℤ) {q r : ℕ}
    (hqr : greedyJStar Y q < r) (hrm : r ≤ m) :
    q < 4 * prefixWeight Y r + 4 := by
  by_contra! hle
  have hr_mem : r ∈ (Finset.range (m + 1)).filter (fun s ↦ 4 * prefixWeight Y s + 4 ≤ q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrm), hle⟩
  have hle_jStar : r ≤ greedyJStar Y q := by
    dsimp only [greedyJStar]
    split_ifs with hne
    · exact Finset.le_max' _ r hr_mem
    · exact absurd ⟨r, hr_mem⟩ hne
  omega

/-- Candidate elements of `rem \ forbid` whose shifted sum avoids all target sets `Y i` with
`i.1 < greedyJStar Y #rem`. -/
@[expose] def greedyCand {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) : Finset ℤ :=
  (rem \ forbid).filter (fun s ↦
    x + s ∉ Finset.univ.biUnion (fun i : Fin m ↦ if i.1 < greedyJStar Y #rem then Y i else ∅))

/-- Definitional unfolding of `greedyCand`. -/
theorem greedyCand_def {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) :
    greedyCand Y rem x forbid =
      (rem \ forbid).filter (fun s ↦
        x + s ∉
          Finset.univ.biUnion (fun i : Fin m ↦ if i.1 < greedyJStar Y #rem then Y i else ∅)) :=
  rfl

private lemma greedyCand_subset {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) :
    greedyCand Y rem x forbid ⊆ rem :=
  Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset

private lemma greedyCand_notMem_forbid {m : ℕ} {Y : Fin m → Finset ℤ} {rem : Finset ℤ} {x : ℤ}
    {forbid : Finset ℤ} {s : ℤ} (hs : s ∈ greedyCand Y rem x forbid) :
    s ∉ forbid :=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).2

private lemma greedyCand_notMem_prefix {m : ℕ} {Y : Fin m → Finset ℤ} {rem : Finset ℤ} {x : ℤ}
    {forbid : Finset ℤ} {s : ℤ} (hs : s ∈ greedyCand Y rem x forbid) (i : Fin m)
    (hi : i.1 < greedyJStar Y #rem) :
    x + s ∉ Y i := by
  intro hmem
  apply (Finset.mem_filter.mp hs).2
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  simpa [hi] using hmem

private lemma card_greedyCand_lower {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2) :
    #rem ≤ 2 * #(greedyCand Y rem x forbid) := by
  let B : Finset ℤ :=
    Finset.univ.biUnion (fun i : Fin m ↦ if i.1 < greedyJStar Y #rem then Y i else ∅)
  have hB_card : #B ≤ prefixWeight Y (greedyJStar Y #rem) := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    rw [prefixWeight, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  let bad : Finset ℤ := (rem \ forbid).filter (fun s ↦ x + s ∈ B)
  have hbad_card : #bad ≤ prefixWeight Y (greedyJStar Y #rem) := by
    rw [← Finset.card_image_of_injective bad (add_right_injective x)]
    refine (Finset.card_le_card ?_).trans hB_card
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp hs).2
  have hpart : #bad + #(greedyCand Y rem x forbid) = #(rem \ forbid) :=
    Finset.card_filter_add_card_filter_not (s := rem \ forbid) (p := fun s ↦ x + s ∈ B)
  have hsdiff : #rem ≤ #(rem \ forbid) + #forbid := by
    have hunion := Finset.card_union_le (rem \ forbid) forbid
    rw [Finset.sdiff_union_self_eq_union] at hunion
    exact (Finset.card_le_card Finset.subset_union_left).trans hunion
  have hjStar := greedyJStar_spec Y hq
  omega

private lemma greedyCand_nonempty {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2) :
    (greedyCand Y rem x forbid).Nonempty := by
  have h := card_greedyCand_lower Y rem x forbid hq hf
  exact Finset.card_pos.mp (by omega)

/-- One step of the greedy walk in `ℤ`: when `#rem < 4`, picks `rem.min'` (or `0` if empty);
when `4 ≤ #rem`, picks the largest element of `rem \ forbid` whose shifted sum avoids all
target sets `Y i` up to `jStar` and, whenever possible, also avoids `Y jStar`. -/
@[expose] def greedyWalkStep {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) : ℤ :=
  if _ : #rem < 4 then
    if hrem : rem.Nonempty then rem.min' hrem else 0
  else
    have hrem : rem.Nonempty := Finset.card_pos.mp (by omega)
    let jStar := greedyJStar Y #rem
    let cand := greedyCand Y rem x forbid
    if hj : jStar < m then
      let good := cand.filter (fun s ↦ x + s ∉ Y ⟨jStar, hj⟩)
      if hgood : good.Nonempty then good.max' hgood
      else if hcand : cand.Nonempty then cand.max' hcand
      else rem.min' hrem
    else
      if hcand : cand.Nonempty then cand.max' hcand
      else rem.min' hrem

/-- Definitional unfolding of `greedyWalkStep`. -/
theorem greedyWalkStep_def {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ) (x : ℤ)
    (forbid : Finset ℤ) :
    greedyWalkStep Y rem x forbid =
      if _ : #rem < 4 then
        if hrem : rem.Nonempty then rem.min' hrem else 0
      else
        have hrem : rem.Nonempty := Finset.card_pos.mp (by omega)
        let jStar := greedyJStar Y #rem
        let cand := greedyCand Y rem x forbid
        if hj : jStar < m then
          let good := cand.filter (fun s ↦ x + s ∉ Y ⟨jStar, hj⟩)
          if hgood : good.Nonempty then good.max' hgood
          else if hcand : cand.Nonempty then cand.max' hcand
          else rem.min' hrem
        else
          if hcand : cand.Nonempty then cand.max' hcand
          else rem.min' hrem :=
  rfl

/-- Whenever `rem` is nonempty, `greedyWalkStep Y rem x forbid` belongs to `rem`. -/
theorem greedyWalkStep_mem {m : ℕ} (Y : Fin m → Finset ℤ) {rem : Finset ℤ}
    (hrem : rem.Nonempty) (x : ℤ) (forbid : Finset ℤ) :
    greedyWalkStep Y rem x forbid ∈ rem := by
  rw [greedyWalkStep]
  by_cases hq : #rem < 4
  · simp only [hq, ↓reduceDIte, hrem]
    exact Finset.min'_mem rem hrem
  · simp only [hq, ↓reduceDIte]
    by_cases hj : greedyJStar Y #rem < m
    · simp only [hj, ↓reduceDIte]
      by_cases hgood :
          ((greedyCand Y rem x forbid).filter
            (fun s ↦ x + s ∉ Y ⟨greedyJStar Y #rem, hj⟩)).Nonempty
      · simp only [hgood, ↓reduceDIte]
        exact greedyCand_subset Y rem x forbid (Finset.mem_filter.mp (Finset.max'_mem _ hgood)).1
      · simp only [hgood, ↓reduceDIte]
        by_cases hcand : (greedyCand Y rem x forbid).Nonempty
        · simp only [hcand, ↓reduceDIte]
          exact greedyCand_subset Y rem x forbid (Finset.max'_mem _ hcand)
        · simp only [hcand, ↓reduceDIte]
          exact Finset.min'_mem rem _
    · simp only [hj, ↓reduceDIte]
      by_cases hcand : (greedyCand Y rem x forbid).Nonempty
      · simp only [hcand, ↓reduceDIte]
        exact greedyCand_subset Y rem x forbid (Finset.max'_mem _ hcand)
      · simp only [hcand, ↓reduceDIte]
        exact Finset.min'_mem rem _

private lemma greedyWalkStep_mem_greedyCand {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ)
    (x : ℤ) (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2) :
    greedyWalkStep Y rem x forbid ∈ greedyCand Y rem x forbid := by
  have hcand := greedyCand_nonempty Y rem x forbid hq hf
  have hnot : ¬ (#rem < 4) := by omega
  rw [greedyWalkStep]
  simp only [hnot, ↓reduceDIte]
  by_cases hj : greedyJStar Y #rem < m
  · simp only [hj, ↓reduceDIte]
    by_cases hgood :
        ((greedyCand Y rem x forbid).filter
          (fun s ↦ x + s ∉ Y ⟨greedyJStar Y #rem, hj⟩)).Nonempty
    · simp only [hgood, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hgood)).1
    · simp only [hgood, ↓reduceDIte, hcand]
      exact Finset.max'_mem _ hcand
  · simp only [hj, ↓reduceDIte, hcand]
    exact Finset.max'_mem _ hcand

/-- Whenever `4 ≤ #rem` and `#forbid ≤ 2`, `greedyWalkStep Y rem x forbid` avoids `forbid`. -/
theorem greedyWalkStep_notMem_forbid {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ)
    (x : ℤ) (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2) :
    greedyWalkStep Y rem x forbid ∉ forbid :=
  greedyCand_notMem_forbid (greedyWalkStep_mem_greedyCand Y rem x forbid hq hf)

private lemma greedyWalkStep_notMem_prefix {m : ℕ} (Y : Fin m → Finset ℤ) (rem : Finset ℤ)
    (x : ℤ) (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2) (i : Fin m)
    (hi : i.1 < greedyJStar Y #rem) :
    x + greedyWalkStep Y rem x forbid ∉ Y i :=
  greedyCand_notMem_prefix (greedyWalkStep_mem_greedyCand Y rem x forbid hq hf) i hi

private lemma greedyWalkStep_eq_max'_of_mem_jStar {m : ℕ} (Y : Fin m → Finset ℤ)
    (rem : Finset ℤ) (x : ℤ) (forbid : Finset ℤ) (hq : 4 ≤ #rem) (hf : #forbid ≤ 2)
    (hj : greedyJStar Y #rem < m)
    (hmem : x + greedyWalkStep Y rem x forbid ∈ Y ⟨greedyJStar Y #rem, hj⟩) :
    (∀ s ∈ greedyCand Y rem x forbid, x + s ∈ Y ⟨greedyJStar Y #rem, hj⟩) ∧
      (∀ s ∈ greedyCand Y rem x forbid, s ≤ greedyWalkStep Y rem x forbid) := by
  have hcand := greedyCand_nonempty Y rem x forbid hq hf
  have hnot : ¬ (#rem < 4) := by omega
  let good := (greedyCand Y rem x forbid).filter (fun s ↦ x + s ∉ Y ⟨greedyJStar Y #rem, hj⟩)
  have hgood_empty : ¬ good.Nonempty := by
    intro hgood
    have hstep : greedyWalkStep Y rem x forbid = good.max' hgood := by
      rw [greedyWalkStep]
      simp only [hnot, ↓reduceDIte, hj, hgood, good]
    have hnot_mem : x + greedyWalkStep Y rem x forbid ∉ Y ⟨greedyJStar Y #rem, hj⟩ := by
      rw [hstep]
      exact (Finset.mem_filter.mp (Finset.max'_mem good hgood)).2
    exact hnot_mem hmem
  have hstep : greedyWalkStep Y rem x forbid = (greedyCand Y rem x forbid).max' hcand := by
    rw [greedyWalkStep]
    simp only [hnot, ↓reduceDIte, hj, hgood_empty, hcand, good]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · by_contra hnot_mem
    exact hgood_empty ⟨s, Finset.mem_filter.mpr ⟨hs, hnot_mem⟩⟩
  · rw [hstep]
    exact Finset.le_max' _ s hs

private lemma sum_nat_distinct_le (A : Finset ℕ) :
    #A * (#A - 1) ≤ 2 * ∑ a ∈ A, a := by
  induction hcard : #A generalizing A with
  | zero => simp
  | succ k ih =>
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    let M := A.max' hA
    have hM : M ∈ A := Finset.max'_mem A hA
    have hsub : A ⊆ Finset.range (M + 1) := fun a ha ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A a ha))
    have hkM : k ≤ M := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      omega
    have hsum : ∑ a ∈ A, a = (∑ a ∈ A.erase M, a) + M :=
      (Finset.sum_erase_add A (fun a ↦ a) hM).symm
    have hih := ih (A.erase M) (by rw [Finset.card_erase_of_mem hM, hcard]; rfl)
    rw [hsum]
    simp only [Nat.add_sub_cancel]
    rcases k with _ | u
    · simp
    · simp only [Nat.add_sub_cancel] at hih
      nlinarith

/-- **Greedy Walk Avoidance Theorem**: iterating `greedyWalkStep` over a finite set `S` of
positive integers with forbidden sets `F t` of cardinality at most `2` produces an ordering `b`
of `S` whose initial segment sums intersect every target set `Y j` in at most
`#(Y j) / L + L + 4 + 4 * ∑ i < j, #(Y i)` elements for every `L > 0`. -/
theorem greedyWalk_avoidance_bound {m : ℕ} (Y : Fin m → Finset ℤ) (S : Finset ℤ)
    (hS : ∀ s ∈ S, 0 < s) (F : ℕ → Finset ℤ) (hF : ∀ t < #S, #(F t) ≤ 2)
    (rem : ℕ → Finset ℤ) (x : ℕ → ℤ) (b : Fin #S → ℤ)
    (hrem0 : rem 0 = S)
    (hrem_succ : ∀ t : Fin #S, rem (t.1 + 1) = (rem t.1).erase (b t))
    (hx0 : x 0 = 0)
    (hx_succ : ∀ t : Fin #S, x (t.1 + 1) = x t.1 + b t)
    (hb : ∀ t : Fin #S, b t = greedyWalkStep Y (rem t.1) (x t.1) (F t.1)) :
    S.IsOrdering b ∧
      ∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums b ∩ Y j) : ℝ) ≤
          (#(Y j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y i) : ℝ) := by
  have hrem_inv : ∀ t ≤ #S, rem t ⊆ S ∧ #(rem t) = #S - t := by
    intro t ht
    induction t with
    | zero =>
      rw [hrem0]
      exact ⟨Finset.Subset.rfl, (Nat.sub_zero #S).symm⟩
    | succ k ih =>
      obtain ⟨hsub_k, hcard_k⟩ := ih (Nat.le_of_succ_le ht)
      let tk : Fin #S := ⟨k, ht⟩
      have hne_k : (rem k).Nonempty := Finset.card_pos.mp (by omega)
      have hmem_k : b tk ∈ rem k := by
        rw [hb tk]
        exact greedyWalkStep_mem Y hne_k (x k) (F k)
      rw [hrem_succ tk]
      refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hsub_k, ?_⟩
      rw [Finset.card_erase_of_mem hmem_k, hcard_k]
      omega
  have hb_mem_rem : ∀ t : Fin #S, b t ∈ rem t.1 := by
    intro t
    have hcard := (hrem_inv t.1 t.2.le).2
    have hne : (rem t.1).Nonempty := Finset.card_pos.mp (by omega)
    rw [hb t]
    exact greedyWalkStep_mem Y hne (x t.1) (F t.1)
  have hb_mem_S : ∀ t : Fin #S, b t ∈ S :=
    fun t ↦ (hrem_inv t.1 t.2.le).1 (hb_mem_rem t)
  have hb_pos : ∀ t : Fin #S, 0 < b t :=
    fun t ↦ hS (b t) (hb_mem_S t)
  have hnot_mem_rem : ∀ (t : Fin #S) (k : ℕ), t.1 + 1 ≤ k → k ≤ #S → b t ∉ rem k := by
    intro t k htk hk
    induction k with
    | zero => omega
    | succ u ih =>
      rw [hrem_succ ⟨u, Nat.lt_of_succ_le hk⟩]
      rcases eq_or_lt_of_le htk with hEq | hLt
      · have htu : t = ⟨u, Nat.lt_of_succ_le hk⟩ := by simp only [Fin.ext_iff]; omega
        rw [htu]
        exact Finset.notMem_erase _ _
      · exact fun h ↦ ih (by omega) (Nat.le_of_succ_le hk) (Finset.mem_of_mem_erase h)
  have hb_inj : Function.Injective b := by
    intro t₁ t₂ hEq
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
    · have hm : b t₁ ∈ rem t₂.1 := by simpa [hEq] using hb_mem_rem t₂
      exact absurd hm (hnot_mem_rem t₁ t₂.1 hlt t₂.2.le)
    · exact Fin.ext heq
    · have hm : b t₂ ∈ rem t₁.1 := by simpa [hEq] using hb_mem_rem t₁
      exact absurd hm (hnot_mem_rem t₂ t₁.1 hgt t₁.2.le)
  refine ⟨⟨hb_inj, hb_mem_S⟩, fun j L hL ↦ ?_⟩
  have hx_eq_partialSum : ∀ t : Fin #S, x (t.1 + 1) = partialSum b t := by
    intro t
    rcases t with ⟨t, ht⟩
    induction t with
    | zero =>
      rw [hx_succ ⟨0, ht⟩, hx0, zero_add, partialSum_fin_zero' b ht]
    | succ u ih =>
      have hu : u < #S := Nat.lt_of_succ_lt ht
      rw [hx_succ ⟨u + 1, ht⟩, ih hu, partialSum_fin_succ' b u ht]
  have hx_mono : ∀ u v : ℕ, u ≤ v → v ≤ #S → x u ≤ x v := by
    intro u v huv hv
    induction v with
    | zero =>
      obtain rfl : u = 0 := by omega
      exact le_rfl
    | succ w ih =>
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · have hxw : x (w + 1) = x w + b ⟨w, hv⟩ := hx_succ ⟨w, hv⟩
        have hpos : 0 < b ⟨w, hv⟩ := hb_pos ⟨w, hv⟩
        have hle : x u ≤ x w := ih (by omega) (Nat.le_of_succ_le hv)
        omega
  let T : Finset (Fin #S) := Finset.univ.filter (fun t : Fin #S ↦ x (t.1 + 1) ∈ Y j)
  have hIS_le : #(initialSegmentSums b ∩ Y j) ≤ 1 + #T := by
    have hsub : initialSegmentSums b ∩ Y j ⊆ insert 0 (T.image (fun t : Fin #S ↦ x (t.1 + 1))) := by
      intro z hz
      rw [Finset.mem_inter, mem_initialSegmentSums_iff] at hz
      rcases hz with ⟨rfl | ⟨t, rfl⟩, hzY⟩
      · exact Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, ?_, hx_eq_partialSum t⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, (hx_eq_partialSum t).symm ▸ hzY⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have h1 := Finset.card_image_le (s := T) (f := fun t : Fin #S ↦ x (t.1 + 1))
    omega
  let T₁ := T.filter (fun t : Fin #S ↦ #(rem t.1) < 4)
  let T₃ := T.filter (fun t : Fin #S ↦ 4 ≤ #(rem t.1) ∧ greedyJStar Y #(rem t.1) < j.1)
  let T₄ := T.filter (fun t : Fin #S ↦ 4 ≤ #(rem t.1) ∧ greedyJStar Y #(rem t.1) = j.1)
  have hT_cov : T ⊆ T₁ ∪ (T₃ ∪ T₄) := by
    intro t ht
    have hmemY : x t.1 + b t ∈ Y j := by
      rw [← hx_succ t]
      exact (Finset.mem_filter.mp ht).2
    by_cases hq : #(rem t.1) < 4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hq⟩)
    · have hq4 : 4 ≤ #(rem t.1) := Nat.le_of_not_lt hq
      have hnot_lt : ¬ (j.1 < greedyJStar Y #(rem t.1)) := by
        intro hjLt
        have hstep : x t.1 + greedyWalkStep Y (rem t.1) (x t.1) (F t.1) ∈ Y j := hb t ▸ hmemY
        exact greedyWalkStep_notMem_prefix Y (rem t.1) (x t.1) (F t.1) hq4 (hF t.1 t.2) j hjLt
          hstep
      refine Finset.mem_union_right _ ?_
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot_lt) with hjLt | hjEq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hq4, hjLt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hq4, hjEq⟩)
  have hT_le : #T ≤ #T₁ + #T₃ + #T₄ := by
    have h1 := Finset.card_le_card hT_cov
    have h2 := Finset.card_union_le T₁ (T₃ ∪ T₄)
    have h3 := Finset.card_union_le T₃ T₄
    omega
  have hT₁_le : #T₁ ≤ 3 := by
    have hle : #T₁ ≤ #(Finset.range 3) := by
      refine Finset.card_le_card_of_injOn (fun t : Fin #S ↦ #S - 1 - t.1)
        (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
      · dsimp only
        simp only [T₁, Finset.mem_coe, Finset.mem_filter] at ht
        have ht_lt : t.1 < #S := t.2
        have hcard := (hrem_inv t.1 ht_lt.le).2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · dsimp only at h
        have ht₁_lt : t₁.1 < #S := t₁.2
        have ht₂_lt : t₂.1 < #S := t₂.2
        exact Fin.ext (by omega)
    simpa using hle
  have hT₃_le : #T₃ ≤ 4 * prefixWeight Y j.1 := by
    have hle : #T₃ ≤ #(Finset.range (4 * prefixWeight Y j.1)) := by
      refine Finset.card_le_card_of_injOn (fun t : Fin #S ↦ #S - t.1 - 4) (fun t ht ↦ ?_)
        (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
      · dsimp only
        simp only [T₃, Finset.mem_coe, Finset.mem_filter] at ht
        rcases ht with ⟨_, hq4, hjStar⟩
        have ht_lt : t.1 < #S := t.2
        have hcard := (hrem_inv t.1 ht_lt.le).2
        have hlt := lt_four_mul_prefixWeight_add_four Y hjStar j.2.le
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · dsimp only at h
        simp only [T₃, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
        have ht₁_lt : t₁.1 < #S := t₁.2
        have ht₂_lt : t₂.1 < #S := t₂.2
        have hc₁ := (hrem_inv t₁.1 ht₁_lt.le).2
        have hc₂ := (hrem_inv t₂.1 ht₂_lt.le).2
        exact Fin.ext (by omega)
    simpa using hle
  have hT₄_sq : #T₄ * #T₄ ≤ 4 * #(Y j) := by
    let C : Fin #S → Finset ℤ := fun t ↦
      (greedyCand Y (rem t.1) (x t.1) (F t.1)).image (fun s ↦ x t.1 + s)
    have hC_prop : ∀ t ∈ T₄, (∀ s ∈ greedyCand Y (rem t.1) (x t.1) (F t.1), x t.1 + s ∈ Y j) ∧
        (∀ s ∈ greedyCand Y (rem t.1) (x t.1) (F t.1), s ≤ b t) := by
      intro t ht
      simp only [T₄, T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hmemY, hq4, hjEq⟩
      have hjLt : greedyJStar Y #(rem t.1) < m := hjEq ▸ j.2
      have hj_fin : (⟨greedyJStar Y #(rem t.1), hjLt⟩ : Fin m) = j := Fin.ext hjEq
      have hstep_mem : x t.1 + greedyWalkStep Y (rem t.1) (x t.1) (F t.1) ∈
          Y ⟨greedyJStar Y #(rem t.1), hjLt⟩ := by
        rw [hj_fin, ← hb t, ← hx_succ t]
        exact hmemY
      have hmax := greedyWalkStep_eq_max'_of_mem_jStar Y (rem t.1) (x t.1) (F t.1) hq4
        (hF t.1 t.2) hjLt hstep_mem
      rw [hj_fin, ← hb t] at hmax
      exact hmax
    have hC_sub : ∀ t ∈ T₄, C t ⊆ Y j := by
      intro t ht y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      exact (hC_prop t ht).1 s hs
    have hC_disj_lt : ∀ t₁ ∈ T₄, ∀ t₂ ∈ T₄, t₁.1 < t₂.1 → Disjoint (C t₁) (C t₂) := by
      intro t₁ ht₁ t₂ ht₂ hlt
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨s₂, hs₂, hy₂_eq⟩
      have hs₁_le : s₁ ≤ b t₁ := (hC_prop t₁ ht₁).2 s₁ hs₁
      have hs₂_mem_S : s₂ ∈ S :=
        (hrem_inv t₂.1 t₂.2.le).1 (greedyCand_subset Y (rem t₂.1) (x t₂.1) (F t₂.1) hs₂)
      have hs₂_pos : 0 < s₂ := hS s₂ hs₂_mem_S
      have hx_le : x (t₁.1 + 1) ≤ x t₂.1 := hx_mono (t₁.1 + 1) t₂.1 hlt t₂.2.le
      rw [hx_succ t₁] at hx_le
      omega
    have hC_disj : (T₄ : Set (Fin #S)).PairwiseDisjoint C := by
      intro t₁ ht₁ t₂ ht₂ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hC_disj_lt t₁ ht₁ t₂ ht₂ hlt
      · exact (hC_disj_lt t₂ ht₂ t₁ ht₁ hgt).symm
    have hsum_le : ∑ t ∈ T₄, #(C t) ≤ #(Y j) := by
      rw [← Finset.card_biUnion hC_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hC_sub)
    have hcard_le : ∀ t ∈ T₄, #S - t.1 ≤ 2 * #(C t) := by
      intro t ht
      simp only [T₄, Finset.mem_filter] at ht
      have ht_lt : t.1 < #S := t.2
      have hcard := (hrem_inv t.1 ht_lt.le).2
      have hcand := card_greedyCand_lower Y (rem t.1) (x t.1) (F t.1) ht.2.1 (hF t.1 t.2)
      have himg : #(C t) = #(greedyCand Y (rem t.1) (x t.1) (F t.1)) :=
        Finset.card_image_of_injective _ (add_right_injective (x t.1))
      omega
    have hsum_rem : ∑ t ∈ T₄, (#S - t.1) ≤ 2 * #(Y j) := by
      calc
        ∑ t ∈ T₄, (#S - t.1) ≤ ∑ t ∈ T₄, 2 * #(C t) := Finset.sum_le_sum hcard_le
        _ = 2 * ∑ t ∈ T₄, #(C t) := (Finset.mul_sum T₄ (fun t ↦ #(C t)) 2).symm
        _ ≤ 2 * #(Y j) := Nat.mul_le_mul_left 2 hsum_le
    let A := T₄.image (fun t : Fin #S ↦ #S - 1 - t.1)
    have hA_card : #A = #T₄ :=
      Finset.card_image_of_injective T₄ (fun t₁ t₂ h ↦ by
        have ht₁ : t₁.1 < #S := t₁.2
        have ht₂ : t₂.1 < #S := t₂.2
        exact Fin.ext (by omega))
    have hA_sum : ∑ a ∈ A, a = ∑ t ∈ T₄, (#S - 1 - t.1) :=
      Finset.sum_image (fun t₁ _ t₂ _ h ↦ by
        have ht₁ : t₁.1 < #S := t₁.2
        have ht₂ : t₂.1 < #S := t₂.2
        exact Fin.ext (by omega))
    have hsum_split : ∑ t ∈ T₄, (#S - t.1) = (∑ a ∈ A, a) + #T₄ := by
      have hones : #T₄ = ∑ _t ∈ T₄, 1 := Finset.card_eq_sum_ones T₄
      rw [hA_sum, hones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht_lt : t.1 < #S := t.2
      omega
    have hA_le := sum_nat_distinct_le A
    rw [hA_card] at hA_le
    have hsq_le : #T₄ * #T₄ ≤ #T₄ * (#T₄ - 1) + 2 * #T₄ := by
      rcases Nat.eq_zero_or_pos #T₄ with h0 | hpos
      · simp [h0]
      · have : #T₄ - 1 + 2 = #T₄ + 1 := by omega
        nlinarith
    omega
  have hT₄_real : (#T₄ : ℝ) ≤ (#(Y j) : ℝ) / (L : ℝ) + (L : ℝ) := by
    have hsqR : (#T₄ : ℝ) * (#T₄ : ℝ) ≤ 4 * (#(Y j) : ℝ) := by exact_mod_cast hT₄_sq
    have hsq_nn : 0 ≤ ((#T₄ : ℝ) - 2 * (L : ℝ)) ^ 2 := sq_nonneg _
    have hmul : (#T₄ : ℝ) * (L : ℝ) ≤ (#(Y j) : ℝ) + (L : ℝ) * (L : ℝ) := by nlinarith
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    calc
      (#T₄ : ℝ) = ((#T₄ : ℝ) * (L : ℝ)) / (L : ℝ) := (mul_div_cancel_right₀ _ hL_pos.ne').symm
      _ ≤ ((#(Y j) : ℝ) + (L : ℝ) * (L : ℝ)) / (L : ℝ) :=
          div_le_div_of_nonneg_right hmul hL_pos.le
      _ = (#(Y j) : ℝ) / (L : ℝ) + (L : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hL_pos.ne']
  have htotal_nat : #(initialSegmentSums b ∩ Y j) ≤ 4 + 4 * prefixWeight Y j.1 + #T₄ := by
    omega
  have htotal_real : (#(initialSegmentSums b ∩ Y j) : ℝ) ≤
      4 + 4 * (prefixWeight Y j.1 : ℝ) + (#T₄ : ℝ) := by
    exact_mod_cast htotal_nat
  rw [prefixWeight_eq_sum_lt, Nat.cast_sum] at htotal_real
  linarith

/-- Trajectory `(rem_t, x_t)` of the greedy walk starting from `(S, 0)` with state-dependent
forbidden-element map `F`. -/
@[expose] def greedyWalkState {m : ℕ} (Y : Fin m → Finset ℤ) (S : Finset ℤ)
    (F : ℕ → Finset ℤ → ℤ → Finset ℤ) : ℕ → Finset ℤ × ℤ
  | 0 => (S, 0)
  | t + 1 =>
    let st := greedyWalkState Y S F t
    let step := greedyWalkStep Y st.1 st.2 (F t st.1 st.2)
    (st.1.erase step, st.2 + step)

/-- Sequence `b : Fin #S → ℤ` generated by iterating `greedyWalkStep` with state-dependent
forbidden-element map `F`. -/
@[expose] def greedyWalkSeq {m : ℕ} (Y : Fin m → Finset ℤ) (S : Finset ℤ)
    (F : ℕ → Finset ℤ → ℤ → Finset ℤ) : Fin #S → ℤ :=
  fun t ↦
    let st := greedyWalkState Y S F t.1
    greedyWalkStep Y st.1 st.2 (F t.1 st.1 st.2)

/-- Constructive specialization of `greedyWalk_avoidance_bound` to `greedyWalkSeq`. -/
theorem greedyWalkSeq_avoidance_bound {m : ℕ} (Y : Fin m → Finset ℤ) (S : Finset ℤ)
    (hS : ∀ s ∈ S, 0 < s) (F : ℕ → Finset ℤ → ℤ → Finset ℤ)
    (hF : ∀ t rem x, #(F t rem x) ≤ 2) :
    S.IsOrdering (greedyWalkSeq Y S F) ∧
      ∀ (j : Fin m) (L : ℕ), 0 < L →
        (#(initialSegmentSums (greedyWalkSeq Y S F) ∩ Y j) : ℝ) ≤
          (#(Y j) : ℝ) / (L : ℝ) + (L : ℝ) + 4 +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y i) : ℝ) :=
  greedyWalk_avoidance_bound Y S hS
    (fun t ↦ F t (greedyWalkState Y S F t).1 (greedyWalkState Y S F t).2)
    (fun t _ ↦ hF t _ _)
    (fun t ↦ (greedyWalkState Y S F t).1)
    (fun t ↦ (greedyWalkState Y S F t).2)
    (greedyWalkSeq Y S F)
    rfl (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

end Papers.arxiv_2602_19989
