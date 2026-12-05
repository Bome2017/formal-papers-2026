module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy S. Shlyk, "CAFS: A Cache-Aware
   Frequency Sort for Low-Cardinality Integer Data on x86-64", arXiv:2605.25040v1,
   https://arxiv.org/abs/2605.25040v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25040.BucketHash
public import Papers.arxiv_2605_25040.Chao1
public import Papers.arxiv_2605_25040.ProblemSetting
public import Papers.arxiv_2605_25040.RadixSort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The CAFS Algorithm: Dispatcher, RLE Hot Loop, and Reconstruction (arXiv:2605.25040, §4)

This module formalizes the complete end-to-end CAFS sorting algorithm of Vasiliy S. Shlyk,
"CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64"
(`arXiv:2605.25040`), covering Section 4.1, Section 4.4 (`\label{alg:dispatcher}`,
`\label{tab:dispatcher}`), and Section 4.5 (`\label{eq:Msize}`, `\label{alg:reconstruct}`).

## Main definitions

* `Papers.arxiv_2605_25040.isMonotone`: early-exit monotonicity scan (Algorithm 3 line 2).
* `Papers.arxiv_2605_25040.bitCeil`, `tableLogM`, `tableSize`: adaptive power-of-two hash table
  sizing $M = \mathrm{bit\_ceil}(8 \cdot \hat{K} / \mathrm{cap})$ clamped to
  $[8, \mathrm{bit\_ceil}(N / \mathrm{cap})]$ (`\label{eq:Msize}`).
* `Papers.arxiv_2605_25040.emitPairs` and `rleEncode`: `std::fill_n` pair expansion and
  run-length encoding of consecutive equal elements (`main.tex:353, 401-403`).
* `Papers.arxiv_2605_25040.tinyCount`: branchless small-cardinality counting branch with sum
  verification $\sum c_j = N$ (Algorithm 3 lines 9–10, `main.tex:351`).
* `Papers.arxiv_2605_25040.HashTable`, `MainLoopState`, `runMainLoop`: RLE-fed SIMD hash-count
  main loop with spill buffer (`main.tex:353-360`).
* `Papers.arxiv_2605_25040.reconstruct`: Algorithm 4 (`\label{alg:reconstruct}`) with the
  $|\mathrm{spill}| > N / 2$ safety guard, spill folding, hybrid comparison / 8-pass LSD radix
  pair sort ($K' < 256$ vs. $K' \ge 256$), and `emitPairs`.
* `Papers.arxiv_2605_25040.cafsSort`: full Algorithm 3 (`\label{alg:dispatcher}`) pipeline.

## Main results

* `Papers.arxiv_2605_25040.tableSize_lt_half_N` and `tableSize_cache_examples`: table-size
  bounds and exact verification of the L1d/L2/L3/DRAM cache examples at `main.tex:378`.
* `Papers.arxiv_2605_25040.rleEncode_length_eq_cardinality_of_nodup_keys`: on sorted-by-group
  inputs, RLE collapses $N$ updates to $K$ (`main.tex:353`).
* `Papers.arxiv_2605_25040.tinyCount_correct` and `tinyCount_isSome_iff`: exact soundness and
  completeness of the $\sum c_j = N$ TinyCount check.
* `Papers.arxiv_2605_25040.runMainLoop_invariant` and `runMainLoop_counter_bound`: global
  frequency conservation, bucket-spill key disjointness, and 32-bit counter non-overflow bound.
* `Papers.arxiv_2605_25040.densePairs_spec`: $K' = K$ (proving the `main.tex:431` bound
  $K' \le K + |\mathrm{spill\ folded}|$).
* `Papers.arxiv_2605_25040.cafsSort_correct` and `cafsSort_exists_sortedPerm`: unconditional
  end-to-end correctness of CAFS for every `List UInt64`.
* `Papers.arxiv_2605_25040.densePairs_exceeds_kHat_add_spill_counterexample`: clarifies the
  prose bound $K' \le \hat{K} + |\mathrm{spill\ folded}|$ at `main.tex:380` when Chao1
  underestimates $K$.
-/

public section

namespace Papers.arxiv_2605_25040

private theorem uint64_le_refl (a : UInt64) : a ≤ a :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

private theorem uint64_le_trans {a b c : UInt64} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  UInt64.le_iff_toNat_le.mpr
    (Nat.le_trans (UInt64.le_iff_toNat_le.mp h1) (UInt64.le_iff_toNat_le.mp h2))

private theorem uint64_le_total (a b : UInt64) : a ≤ b ∨ b ≤ a := by
  rcases Nat.le_total a.toNat b.toNat with h | h
  · exact Or.inl (UInt64.le_iff_toNat_le.mpr h)
  · exact Or.inr (UInt64.le_iff_toNat_le.mpr h)

private theorem uint64_lt_of_le_of_ne {a b : UInt64} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  rw [UInt64.lt_iff_toNat_lt]
  have h1 : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp hle
  have h2 : a.toNat ≠ b.toNat := fun heq =>
    hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
  omega

private theorem uint64_lt_trans {a b c : UInt64} (h1 : a < b) (h2 : b < c) : a < c :=
  UInt64.lt_iff_toNat_lt.mpr
    (Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp h1) (UInt64.lt_iff_toNat_lt.mp h2))

private theorem uint64_ne_of_lt {a b : UInt64} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h)

/-! ### Stage 1: Early-exit monotonicity scan (`\label{alg:dispatcher}`, line 2) -/

/-- Early-exit monotonicity check returning `true` iff adjacent elements are non-decreasing
(Algorithm 3 lines 2–4, `main.tex:196, 331-333`). -/
def isMonotone : List UInt64 → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isMonotone (b :: rest)

/-- `isMonotone` on the empty list returns `true`. -/
@[simp]
theorem isMonotone_nil : isMonotone [] = true := by rfl

/-- `isMonotone` on a singleton list returns `true`. -/
@[simp]
theorem isMonotone_singleton (a : UInt64) : isMonotone [a] = true := by rfl

/-- Recurrence equation for `isMonotone` on lists with at least two elements. -/
theorem isMonotone_cons_cons (a b : UInt64) (rest : List UInt64) :
    isMonotone (a :: b :: rest) = (decide (a ≤ b) && isMonotone (b :: rest)) := by rfl

/-- `isMonotone xs = true` holds if and only if `xs` is already sorted (`xs.Pairwise (· ≤ ·)`). -/
theorem isMonotone_iff (xs : List UInt64) :
    isMonotone xs = true ↔ xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [isMonotone]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isMonotone]
    | cons b tail =>
      simp only [isMonotone, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons,
        List.mem_cons]
      constructor
      · rintro ⟨hab, hbt, htail⟩
        refine ⟨fun x hx => ?_, hbt, htail⟩
        rcases hx with rfl | hxt
        · exact hab
        · exact uint64_le_trans hab (hbt x hxt)
      · rintro ⟨hall, hbt, htail⟩
        exact ⟨hall b (Or.inl rfl), hbt, htail⟩

/-! ### Adaptive hash table sizing (`\label{eq:Msize}`, `main.tex:364-379`) -/

/-- C++20 `std::bit_ceil`: smallest power of two at least `n` (`bitCeil 0 = 1`, `bitCeil 1 = 1`). -/
def bitCeil (n : ℕ) : ℕ :=
  2 ^ Nat.clog 2 n

/-- `n ≤ bitCeil n` for every natural number `n`. -/
theorem le_bitCeil (n : ℕ) : n ≤ bitCeil n :=
  Nat.le_pow_clog (by norm_num) n

/-- For any positive `n`, `bitCeil n < 2 * n`. -/
theorem bitCeil_lt_two_mul {n : ℕ} (hn : 0 < n) : bitCeil n < 2 * n := by
  unfold bitCeil
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · norm_num
  · have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hgt
    have hpred : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      push Not at hle
      have hc : Nat.clog 2 n ≤ Nat.clog 2 n - 1 := Nat.clog_le_of_le_pow hle
      omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    omega

/-- Adaptive hash table log-size $\log_2 M$ implementing `\label{eq:Msize}` (`main.tex:366-369`):
`bit_ceil(8 * kHat / cap)` clamped between $M \ge 8 = 2^3$ and $M \le \mathrm{bit\_ceil}(N / cap)$
(and capped at $2^{64}$ for 64-bit keys). -/
def tableLogM (kHat N cap : ℕ) : ℕ :=
  min 64 (min (max 3 (Nat.clog 2 (8 * kHat / cap))) (max 3 (Nat.clog 2 (N / cap))))

/-- Adaptive power-of-two hash table size $M = 2^{\mathrm{tableLogM}}$ (`\label{eq:Msize}`). -/
def tableSize (kHat N cap : ℕ) : ℕ :=
  2 ^ tableLogM kHat N cap

/-- `tableSize` equals `2 ^ tableLogM`. -/
theorem tableSize_eq_two_pow (kHat N cap : ℕ) :
    tableSize kHat N cap = 2 ^ tableLogM kHat N cap := by rfl

/-- `tableLogM` never exceeds `64` (so `fastHash (tableLogM ...)` is always in range). -/
theorem tableLogM_le_64 (kHat N cap : ℕ) : tableLogM kHat N cap ≤ 64 :=
  min_le_left _ _

/-- The hash table always has at least $8$ buckets (`main.tex:369`). -/
theorem eight_le_tableSize (kHat N cap : ℕ) : 8 ≤ tableSize kHat N cap := by
  unfold tableSize tableLogM
  have h3 : 3 ≤ min 64 (min (max 3 (Nat.clog 2 (8 * kHat / cap)))
      (max 3 (Nat.clog 2 (N / cap)))) :=
    le_min (by norm_num) (le_min (le_max_left _ _) (le_max_left _ _))
  calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by norm_num) h3

/-- For $N \ge 2048$ and 64-bit keys (`cap = 4`), the clamped table size satisfies
$M \le \mathrm{bit\_ceil}(N / 4) < N / 2 + 1$, ensuring $O(M) = O(N)$ bucket-scan work. -/
theorem tableSize_lt_half_N {kHat N : ℕ} (hN : 2048 ≤ N) :
    tableSize kHat N bucketCap64 < N / 2 + 1 := by
  unfold tableSize tableLogM
  have hdiv : 512 ≤ N / bucketCap64 := by
    change 512 ≤ N / 4
    omega
  have hclog3 : 3 ≤ Nat.clog 2 (N / bucketCap64) := by
    have : 2 ^ 3 ≤ N / bucketCap64 := by omega
    exact le_trans (by decide : 3 ≤ Nat.clog 2 (2 ^ 3)) (Nat.clog_mono_right 2 this)
  have hle1 : min 64 (min (max 3 (Nat.clog 2 (8 * kHat / bucketCap64)))
      (max 3 (Nat.clog 2 (N / bucketCap64)))) ≤ Nat.clog 2 (N / bucketCap64) := by
    calc
      min 64 (min (max 3 (Nat.clog 2 (8 * kHat / bucketCap64)))
          (max 3 (Nat.clog 2 (N / bucketCap64))))
        ≤ max 3 (Nat.clog 2 (N / bucketCap64)) := (min_le_right _ _).trans (min_le_right _ _)
      _ = Nat.clog 2 (N / bucketCap64) := max_eq_right hclog3
  have hpow : 2 ^ min 64 (min (max 3 (Nat.clog 2 (8 * kHat / bucketCap64)))
      (max 3 (Nat.clog 2 (N / bucketCap64)))) ≤ bitCeil (N / bucketCap64) :=
    Nat.pow_le_pow_right (by norm_num) hle1
  have hlt : bitCeil (N / bucketCap64) < 2 * (N / bucketCap64) :=
    bitCeil_lt_two_mul (by omega)
  have h4 : 2 * (N / bucketCap64) ≤ N / 2 := by
    change 2 * (N / 4) ≤ N / 2
    omega
  omega

private theorem clog2_eq_of_bounds {n k : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) < n)
    (hhi : n ≤ 2 ^ k) : Nat.clog 2 n = k := by
  have h1 : Nat.clog 2 n ≤ k := Nat.clog_le_of_le_pow hhi
  have h2 : k - 1 < Nat.clog 2 n := by
    by_contra hle
    push Not at hle
    have hn : n ≤ 2 ^ (k - 1) :=
      (Nat.le_pow_clog (by norm_num) n).trans (Nat.pow_le_pow_right (by norm_num) hle)
    omega
  omega

/-- Exact verification of all four platform cache-hierarchy table sizes reported at `main.tex:378`
($N = 10^7$, `cap = 4`, 64 B/bucket):
- $\hat{K} = 200 \implies M = 512$ (32 KB $\le$ 48 KB L1d),
- $\hat{K} = 4000 \implies M = 8192$ (512 KB $\le$ 1.25 MB L2),
- $\hat{K} = 10000 \implies M = 32768$ (2 MB, L3),
- $\hat{K} = 10^6 \implies M = 2^{21}$ (128 MB, DRAM). -/
theorem tableSize_cache_examples :
    tableSize 200 (10 ^ 7) bucketCap64 = 512 ∧ 512 * cacheLineBytes = 32 * 1024 ∧
    tableSize 4000 (10 ^ 7) bucketCap64 = 8192 ∧ 8192 * cacheLineBytes = 512 * 1024 ∧
    tableSize 10000 (10 ^ 7) bucketCap64 = 32768 ∧ 32768 * cacheLineBytes = 2 * 1024 * 1024 ∧
    tableSize (10 ^ 6) (10 ^ 7) bucketCap64 = 2 ^ 21 ∧
      2 ^ 21 * cacheLineBytes = 128 * 1024 * 1024 := by
  have hcap : bucketCap64 = 4 := rfl
  have hcl : cacheLineBytes = 64 := rfl
  unfold tableSize tableLogM
  rw [hcap, hcl,
    clog2_eq_of_bounds (n := 10 ^ 7 / 4) (k := 22) (by norm_num) (by norm_num) (by norm_num),
    clog2_eq_of_bounds (n := 8 * 200 / 4) (k := 9) (by norm_num) (by norm_num) (by norm_num),
    clog2_eq_of_bounds (n := 8 * 4000 / 4) (k := 13) (by norm_num) (by norm_num) (by norm_num),
    clog2_eq_of_bounds (n := 8 * 10000 / 4) (k := 15) (by norm_num) (by norm_num) (by norm_num),
    clog2_eq_of_bounds (n := 8 * 10 ^ 6 / 4) (k := 21) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-! ### Pair emission (`std::fill_n`) and Run-Length Encoding (`main.tex:353, 401-403`) -/

/-- Expand a list of `(key, count)` pairs into output keys via `std::fill_n`
(Algorithm 4 lines 16–18, `main.tex:401-403`). -/
def emitPairs (ps : List (UInt64 × ℕ)) : List UInt64 :=
  ps.flatMap fun p => List.replicate p.2 p.1

/-- The frequency of key `k` in `emitPairs ps` equals `pairFreq ps k`. -/
theorem emitPairs_count (ps : List (UInt64 × ℕ)) (k : UInt64) :
    (emitPairs ps).count k = pairFreq ps k := by
  induction ps with
  | nil => simp [emitPairs]
  | cons p ps ih =>
    simp only [emitPairs, List.flatMap_cons, List.count_append, List.count_replicate,
      pairFreq_cons] at ih ⊢
    by_cases h : p.1 = k
    · subst h; simp [ih]
    · simp [h, ih]

/-- The length of `emitPairs ps` is the sum of counts `(ps.map Prod.snd).sum`. -/
theorem emitPairs_length (ps : List (UInt64 × ℕ)) :
    (emitPairs ps).length = (ps.map Prod.snd).sum := by
  induction ps with
  | nil => simp [emitPairs]
  | cons p ps _ =>
    simp [emitPairs]

/-- Expanding a list of `(key, count)` pairs sorted by non-decreasing key yields a sorted list. -/
theorem emitPairs_sorted {ps : List (UInt64 × ℕ)}
    (hsorted : ps.Pairwise fun a b => a.1 ≤ b.1) :
    (emitPairs ps).Pairwise (· ≤ ·) := by
  unfold emitPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => List.pairwise_replicate.mpr (Or.inr (uint64_le_refl p.1)), ?_⟩
  refine List.Pairwise.imp (fun {a b} hab => ?_) hsorted
  intro x hx y hy
  rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
  exact hab

/-- Run-length encoding collapsing consecutive equal keys into `(val, run_len)` pairs
(`main.tex:353`, also used to fold equal neighbors of sorted `spill` in Algorithm 4 line 6). -/
def rleEncode : List UInt64 → List (UInt64 × ℕ)
  | [] => []
  | x :: xs =>
    match rleEncode xs with
    | [] => [(x, 1)]
    | (y, c) :: rest =>
      if x = y then (y, c + 1) :: rest else (x, 1) :: (y, c) :: rest

/-- Expanding `rleEncode xs` recovers `xs` identically (`emitPairs (rleEncode xs) = xs`). -/
theorem emitPairs_rleEncode (xs : List UInt64) : emitPairs (rleEncode xs) = xs := by
  induction xs with
  | nil => simp [rleEncode, emitPairs]
  | cons x xs ih =>
    unfold rleEncode
    cases hr : rleEncode xs with
    | nil =>
      have hnil : xs = [] := by
        rw [hr] at ih
        simpa [emitPairs] using ih.symm
      subst hnil
      simp [emitPairs]
    | cons p rest =>
      rcases p with ⟨y, c⟩
      rw [hr] at ih
      dsimp only
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, emitPairs, List.flatMap_cons] at ih ⊢
        rw [List.replicate_succ, List.cons_append, ih]
      · simp only [hxy, ↓reduceIte, emitPairs, List.flatMap_cons, List.replicate_one,
          List.singleton_append] at ih ⊢
        rw [ih]

/-- `pairFreq (rleEncode xs) k = xs.count k` for every key `k`. -/
theorem pairFreq_rleEncode (xs : List UInt64) (k : UInt64) :
    pairFreq (rleEncode xs) k = xs.count k := by
  rw [← emitPairs_count, emitPairs_rleEncode]

/-- Every run produced by `rleEncode` has strictly positive length `run_len > 0`. -/
theorem rleEncode_pos (xs : List UInt64) : ∀ p ∈ rleEncode xs, 0 < p.2 := by
  induction xs with
  | nil => simp [rleEncode]
  | cons x xs ih =>
    unfold rleEncode
    cases hr : rleEncode xs with
    | nil => simp
    | cons q rest =>
      rcases q with ⟨y, c⟩
      dsimp only
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte, List.mem_cons]
        rintro p (rfl | hp)
        · omega
        · exact ih p (by rw [hr]; exact List.mem_cons_of_mem _ hp)
      · simp only [hxy, ↓reduceIte, List.mem_cons]
        rintro p (rfl | rfl | hp)
        · omega
        · exact ih (y, c) (by rw [hr]; exact List.mem_cons_self)
        · exact ih p (by rw [hr]; exact List.mem_cons_of_mem _ hp)

/-- The number of RLE runs never exceeds the array length (`(rleEncode xs).length ≤ xs.length`). -/
theorem rleEncode_length_le (xs : List UInt64) : (rleEncode xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [rleEncode]
  | cons x xs ih =>
    unfold rleEncode
    cases hr : rleEncode xs with
    | nil => simp
    | cons q rest =>
      rcases q with ⟨y, c⟩
      rw [hr] at ih
      dsimp only
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte, List.length_cons] at ih ⊢
        omega
      · simp only [hxy, ↓reduceIte, List.length_cons] at ih ⊢
        omega

/-- A key appears in `rleEncode xs` iff it appears in `xs`. -/
theorem mem_map_fst_rleEncode_iff (xs : List UInt64) (k : UInt64) :
    k ∈ (rleEncode xs).map Prod.fst ↔ k ∈ xs := by
  constructor
  · intro hk
    rcases List.mem_map.mp hk with ⟨⟨k', c⟩, hmem, rfl⟩
    have hpos : 0 < c := rleEncode_pos xs (k', c) hmem
    have hfreq : 0 < pairFreq (rleEncode xs) k' := pairFreq_pos_of_mem hmem hpos
    rw [pairFreq_rleEncode] at hfreq
    exact List.count_pos_iff.mp hfreq
  · intro hk
    have hpos : 0 < pairFreq (rleEncode xs) k := by
      rw [pairFreq_rleEncode]
      exact List.count_pos_iff.mpr hk
    by_contra hnot
    have hzero : pairFreq (rleEncode xs) k = 0 :=
      pairFreq_eq_zero_of_not_mem fun p hp hpeq => hnot (List.mem_map.mpr ⟨p, hp, hpeq⟩)
    omega

/-- Sorted-by-group RLE collapse (`main.tex:353`): when equal keys appear contiguously
(i.e. `((rleEncode xs).map Prod.fst).Nodup`), the number of RLE runs—and hence the number of
bucket `update` calls—equals the exact cardinality $K$ rather than $N$. -/
theorem rleEncode_length_eq_cardinality_of_nodup_keys {xs : List UInt64}
    (hgroup : ((rleEncode xs).map Prod.fst).Nodup) :
    (rleEncode xs).length = cardinality xs := by
  have h1 : (rleEncode xs).length = ((rleEncode xs).map Prod.fst).length := by simp
  rw [h1, ← cardinality_eq_length_of_nodup hgroup]
  exact cardinality_eq_of_mem_iff (mem_map_fst_rleEncode_iff xs)

/-- RLE of a sorted list has strictly increasing keys (hence duplicate-free keys). -/
theorem rleEncode_pairwise_lt_of_sorted {xs : List UInt64} (hs : xs.Pairwise (· ≤ ·)) :
    (rleEncode xs).Pairwise fun a b => a.1 < b.1 := by
  induction xs with
  | nil => simp [rleEncode]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    have hih := ih hs.2
    unfold rleEncode
    cases hr : rleEncode xs with
    | nil => simp
    | cons q rest =>
      rcases q with ⟨y, c⟩
      rw [hr] at hih
      dsimp only
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, List.pairwise_cons] at hih ⊢
        exact hih
      · simp only [hxy, ↓reduceIte]
        rw [List.pairwise_cons]
        have hy_mem : y ∈ xs :=
          (mem_map_fst_rleEncode_iff xs y).mp (by rw [hr]; simp)
        have hxy_le : x ≤ y := hs.1 y hy_mem
        have hxy_lt : x < y := uint64_lt_of_le_of_ne hxy_le hxy
        refine ⟨?_, hih⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hprest
        · exact hxy_lt
        · have hy_lt_p : y < p.1 := (List.pairwise_cons.mp hih).1 p hprest
          exact uint64_lt_trans hxy_lt hy_lt_p

/-- Corollary: `rleEncode` of a sorted list has duplicate-free keys. -/
theorem rleEncode_nodup_keys_of_sorted {xs : List UInt64} (hs : xs.Pairwise (· ≤ ·)) :
    ((rleEncode xs).map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (rleEncode_pairwise_lt_of_sorted hs).imp fun h => uint64_ne_of_lt h

/-! ### Stage 2: TinyCount branch (`\label{alg:dispatcher}` lines 9–10, `main.tex:351`) -/

/-- Branchless tiny-count path (`main.tex:351`): counts occurrences of each sampled key in `xs`,
checks $\sum c_j = N$, and on success sorts the `(key, count)` pairs and expands them via
`emitPairs`; returns `none` if Chao1 underestimated and an unsampled key is present. -/
def tinyCount (xs sampleKeys : List UInt64) : Option (List UInt64) :=
  let pairs := sampleKeys.map fun k => (k, xs.count k)
  if (pairs.map Prod.snd).sum = xs.length then
    let sortedPairs := pairs.mergeSort fun a b => decide (a.1 ≤ b.1)
    some (emitPairs sortedPairs)
  else none

private theorem sum_map_count_eq_finset {xs keys : List UInt64} (hnodup : keys.Nodup) :
    (keys.map fun k => xs.count k).sum = ∑ k ∈ keys.toFinset, xs.count k := by
  induction keys with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnodup.1), ih hnodup.2]

private theorem sum_count_eq_length_iff_subset {xs keys : List UInt64} (hnodup : keys.Nodup) :
    (keys.map fun k => xs.count k).sum = xs.length ↔ ∀ x ∈ xs, x ∈ keys := by
  rw [sum_map_count_eq_finset hnodup]
  have hxs : ∑ k ∈ xs.toFinset, xs.count k = xs.length := List.sum_toFinset_count_eq_length xs
  have hzero_outside : ∀ k ∈ keys.toFinset, k ∉ xs.toFinset → xs.count k = 0 := by
    intro k _ hnot
    exact List.count_eq_zero.mpr (by simpa using hnot)
  have hkeys_eq_inter :
      ∑ k ∈ keys.toFinset, xs.count k = ∑ k ∈ xs.toFinset ∩ keys.toFinset, xs.count k := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun k hk hnot => ?_
    apply hzero_outside k hk
    intro hkx
    exact hnot (Finset.mem_inter.mpr ⟨hkx, hk⟩)
  have hdisj : Disjoint (xs.toFinset ∩ keys.toFinset) (xs.toFinset \ keys.toFinset) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (xs.toFinset ∩ keys.toFinset) ∪ (xs.toFinset \ keys.toFinset) = xs.toFinset := by
    ext x
    by_cases hx : x ∈ keys.toFinset
    · simp
    · simp
  have hsplit : ∑ k ∈ xs.toFinset, xs.count k =
      (∑ k ∈ xs.toFinset ∩ keys.toFinset, xs.count k) +
        ∑ k ∈ xs.toFinset \ keys.toFinset, xs.count k := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  rw [hkeys_eq_inter, ← hxs, hsplit]
  constructor
  · intro heq x hx
    have hdiff_zero : ∑ k ∈ xs.toFinset \ keys.toFinset, xs.count k = 0 := by omega
    by_contra hnot
    have hmem_diff : x ∈ xs.toFinset \ keys.toFinset :=
      Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hx, by simpa using hnot⟩
    have hle := Finset.single_le_sum (f := fun k => xs.count k)
      (fun _ _ => Nat.zero_le _) hmem_diff
    have hpos : 0 < xs.count x := List.count_pos_iff.mpr hx
    omega
  · intro hsub
    have hempty : xs.toFinset \ keys.toFinset = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro x hx
      exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    rw [hempty, Finset.sum_empty, Nat.add_zero]

private theorem pairFreq_map_count {xs keys : List UInt64} (hnodup : keys.Nodup) (k : UInt64) :
    pairFreq (keys.map fun key => (key, xs.count key)) k =
      if k ∈ keys then xs.count k else 0 := by
  induction keys with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, pairFreq_cons, List.mem_cons]
    by_cases hka : a = k
    · subst hka
      have hnot : a ∉ as := hnodup.1
      rw [ih hnodup.2]
      simp [hnot]
    · have hne : k ≠ a := Ne.symm hka
      rw [ih hnodup.2]
      simp [hka, hne]

private theorem mergeSort_pairs_sorted (ps : List (UInt64 × ℕ)) :
    (ps.mergeSort fun a b => decide (a.1 ≤ b.1)).Pairwise fun a b => a.1 ≤ b.1 := by
  have hp := List.pairwise_mergeSort (le := fun a b : UInt64 × ℕ => decide (a.1 ≤ b.1))
    (by intro a b c h1 h2
        exact decide_eq_true (uint64_le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (by intro a b
        rcases uint64_le_total a.1 b.1 with h1 | h2
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h1))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h2)))
    ps
  exact hp.imp fun h => of_decide_eq_true h

/-- Output of `tinyCount` when the verification check $\sum c_j = N$ succeeds. -/
theorem tinyCount_of_sum_eq {xs sampleKeys : List UInt64}
    (h : ((sampleKeys.map fun k => (k, xs.count k)).map Prod.snd).sum = xs.length) :
    tinyCount xs sampleKeys = some (emitPairs
      ((sampleKeys.map fun k => (k, xs.count k)).mergeSort fun a b => decide (a.1 ≤ b.1))) := by
  unfold tinyCount
  simp only [h, ↓reduceIte]

/-- `tinyCount` returns `none` when the verification check $\sum c_j = N$ fails. -/
theorem tinyCount_of_sum_ne {xs sampleKeys : List UInt64}
    (h : ((sampleKeys.map fun k => (k, xs.count k)).map Prod.snd).sum ≠ xs.length) :
    tinyCount xs sampleKeys = none := by
  unfold tinyCount
  simp only [h, ↓reduceIte]

/-- Exact success criterion for the `TinyCount` $\sum c_j = N$ verification (`main.tex:351`):
assuming `sampleKeys.Nodup`, `tinyCount xs sampleKeys` succeeds iff every key of `xs` was seen
in `sampleKeys`. -/
theorem tinyCount_isSome_iff {xs sampleKeys : List UInt64} (hnodup : sampleKeys.Nodup) :
    (tinyCount xs sampleKeys).isSome ↔ ∀ x ∈ xs, x ∈ sampleKeys := by
  unfold tinyCount
  dsimp only
  have hmap : ((sampleKeys.map fun k => (k, xs.count k)).map Prod.snd).sum =
      (sampleKeys.map fun k => xs.count k).sum := by
    simp [List.map_map, Function.comp_def]
  rw [hmap]
  by_cases hsum : (sampleKeys.map fun k => xs.count k).sum = xs.length
  · simp only [hsum, ↓reduceIte, Option.isSome_some, true_iff]
    exact (sum_count_eq_length_iff_subset hnodup).mp hsum
  · simp only [hsum, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact mt (sum_count_eq_length_iff_subset hnodup).mpr hsum

/-- Soundness of `TinyCount`: whenever `sampleKeys.Nodup` and `tinyCount xs sampleKeys = some out`,
`out` is sorted and is a permutation of `xs`. -/
theorem tinyCount_correct {xs sampleKeys out : List UInt64} (hnodup : sampleKeys.Nodup)
    (h : tinyCount xs sampleKeys = some out) :
    out.Pairwise (· ≤ ·) ∧ out.Perm xs := by
  unfold tinyCount at h
  dsimp only at h
  have hmap : ((sampleKeys.map fun k => (k, xs.count k)).map Prod.snd).sum =
      (sampleKeys.map fun k => xs.count k).sum := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at h
  by_cases hsum : (sampleKeys.map fun k => xs.count k).sum = xs.length
  · simp only [hsum, ↓reduceIte, Option.some.injEq] at h
    subst h
    set pairs := sampleKeys.map fun k => (k, xs.count k)
    have hsub : ∀ x ∈ xs, x ∈ sampleKeys :=
      (sum_count_eq_length_iff_subset hnodup).mp hsum
    refine ⟨emitPairs_sorted (mergeSort_pairs_sorted pairs), ?_⟩
    rw [List.perm_iff_count]
    intro k
    rw [emitPairs_count, pairFreq_of_perm (List.mergeSort_perm pairs _),
      pairFreq_map_count hnodup k]
    by_cases hk : k ∈ sampleKeys
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hnot : k ∉ xs := fun hkx => hk (hsub k hkx)
      exact (List.count_eq_zero.mpr hnot).symm
  · simp [hsum] at h

/-! ### Stage 3: Main hash-count hot loop (`main.tex:353-360`) -/

/-- Hash table of $M = 2^{\mathrm{logM}}$ capacity-4 SIMD buckets (`uint64_t` specialization). -/
@[ext]
structure HashTable (logM : ℕ) where
  /-- Bucket array indexed by `Fin (2 ^ logM)`. -/
  buckets : Fin (2 ^ logM) → Bucket bucketCap64

/-- Empty hash table with all buckets zero-initialized. -/
def HashTable.empty (logM : ℕ) : HashTable logM where
  buckets := fun _ => Bucket.empty bucketCap64

/-- Well-formedness of a hash table: every bucket satisfies `Bucket.WellFormed`, and every occupied
key `k` in bucket `b` satisfies `fastHash logM k = b.val`. -/
structure HashTable.WellFormed {logM : ℕ} (hlog : logM ≤ 64) (t : HashTable logM) : Prop where
  /-- Every bucket is individually well-formed. -/
  buckets_wf : ∀ b : Fin (2 ^ logM), (t.buckets b).WellFormed
  /-- Every occupied slot in bucket `b` hashes to `b`. -/
  hash_consistent : ∀ (b : Fin (2 ^ logM)) (j : Fin bucketCap64),
    (t.buckets b).counts j ≠ 0 → fastHash logM ((t.buckets b).keys j) = b.val

/-- Frequency of key `k` stored in its home bucket `fastHash logM k`. -/
def HashTable.freq {logM : ℕ} (hlog : logM ≤ 64) (t : HashTable logM) (k : UInt64) : ℕ :=
  (t.buckets ⟨fastHash logM k, fastHash_lt hlog k⟩).freq k

/-- Collect all non-empty `(key, count)` pairs across all buckets (Algorithm 4 line 7,
`main.tex:392`). -/
def HashTable.collectPairs {logM : ℕ} (t : HashTable logM) : List (UInt64 × ℕ) :=
  (List.finRange (2 ^ logM)).flatMap fun b => (t.buckets b).pairs

/-- The empty hash table is well-formed. -/
theorem HashTable.empty_wellFormed {logM : ℕ} (hlog : logM ≤ 64) :
    (HashTable.empty logM).WellFormed hlog :=
  ⟨fun _ => Bucket.empty_wellFormed _, fun _ j hc => by simp [HashTable.empty] at hc⟩

/-- The empty hash table records frequency zero for every key. -/
@[simp]
theorem HashTable.empty_freq {logM : ℕ} (hlog : logM ≤ 64) (k : UInt64) :
    (HashTable.empty logM).freq hlog k = 0 := by
  simp [HashTable.empty, HashTable.freq]

/-- In a well-formed hash table, a key `k` has zero frequency in every non-home bucket. -/
theorem HashTable.bucket_freq_eq_zero_of_ne {logM : ℕ} {hlog : logM ≤ 64} {t : HashTable logM}
    (hwf : t.WellFormed hlog) {b : Fin (2 ^ logM)} {k : UInt64}
    (hne : b.val ≠ fastHash logM k) :
    (t.buckets b).freq k = 0 := by
  by_contra hpos
  obtain ⟨j, hcj, hkj⟩ := (Bucket.freq_pos_iff k).mp (Nat.pos_of_ne_zero hpos)
  have hhash := hwf.hash_consistent b j hcj
  rw [hkj] at hhash
  exact hne hhash.symm

/-- Collecting non-empty bucket pairs from a well-formed hash table yields duplicate-free keys. -/
theorem HashTable.collectPairs_nodup_keys {logM : ℕ} {hlog : logM ≤ 64} {t : HashTable logM}
    (hwf : t.WellFormed hlog) :
    (t.collectPairs.map Prod.fst).Nodup := by
  unfold HashTable.collectPairs
  rw [List.map_flatMap]
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => Bucket.pairs_nodup_keys (hwf.buckets_wf b), ?_⟩
  refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (2 ^ logM))).imp fun {b₁ b₂} hne => ?_
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro k hk1 hk2
  rcases List.mem_map.mp hk1 with ⟨p1, hp1, rfl⟩
  rcases List.mem_map.mp hk2 with ⟨p2, hp2, hk2eq⟩
  obtain ⟨j1, hc1, hkey1, _⟩ := (Bucket.mem_pairs_iff _ _).mp hp1
  obtain ⟨j2, hc2, hkey2, _⟩ := (Bucket.mem_pairs_iff _ _).mp hp2
  have hh1 := hwf.hash_consistent b₁ j1 hc1
  have hh2 := hwf.hash_consistent b₂ j2 hc2
  rw [hkey1] at hh1
  rw [hkey2, hk2eq] at hh2
  exact hne (Fin.ext (hh1.symm.trans hh2))

/-- Collecting non-empty bucket pairs preserves every key's frequency. -/
theorem HashTable.pairFreq_collectPairs {logM : ℕ} {hlog : logM ≤ 64} {t : HashTable logM}
    (hwf : t.WellFormed hlog) (k : UInt64) :
    pairFreq t.collectPairs k = t.freq hlog k := by
  unfold HashTable.collectPairs
  rw [pairFreq_flatMap]
  have hterm : ((List.finRange (2 ^ logM)).map fun b => pairFreq (t.buckets b).pairs k) =
      (List.finRange (2 ^ logM)).map fun b => (t.buckets b).freq k :=
    List.map_congr_left fun b _ => Bucket.pairFreq_pairs (t.buckets b) k
  rw [hterm, ← Fin.sum_univ_def]
  rw [Finset.sum_eq_single ⟨fastHash logM k, fastHash_lt hlog k⟩]
  · rfl
  · intro b _ hne
    exact HashTable.bucket_freq_eq_zero_of_ne hwf fun h => hne (Fin.ext h)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Every pair in `t.collectPairs` has strictly positive count. -/
theorem HashTable.collectPairs_pos {logM : ℕ} (t : HashTable logM) :
    ∀ p ∈ t.collectPairs, 0 < p.2 := by
  intro p hp
  unfold HashTable.collectPairs at hp
  rcases List.mem_flatMap.mp hp with ⟨b, _, hpb⟩
  obtain ⟨j, hcj, _, hcnt⟩ := (Bucket.mem_pairs_iff _ _).mp hpb
  omega

/-- State of the main RLE hash-count hot loop: bucket table plus side spill buffer. -/
@[ext]
structure MainLoopState (logM : ℕ) where
  /-- Hash table of capacity-4 SIMD buckets. -/
  table : HashTable logM
  /-- Side spill buffer collecting elements that overflowed a full bucket. -/
  spill : List UInt64

/-- Process one RLE run `(val, run_len)` through `Bucket.update`, spilling on full-bucket miss. -/
def MainLoopState.stepRun {logM : ℕ} (hlog : logM ≤ 64) (st : MainLoopState logM)
    (run : UInt64 × ℕ) : MainLoopState logM :=
  let bIdx : Fin (2 ^ logM) := ⟨fastHash logM run.1, fastHash_lt hlog run.1⟩
  let res := (st.table.buckets bIdx).update run.1 run.2
  if res.2 then
    { table := ⟨Function.update st.table.buckets bIdx res.1⟩, spill := st.spill }
  else
    { table := st.table, spill := st.spill ++ List.replicate run.2 run.1 }

/-- Execute the main RLE hash-count loop over `xs`. -/
def runMainLoop {logM : ℕ} (hlog : logM ≤ 64) (xs : List UInt64) : MainLoopState logM :=
  (rleEncode xs).foldl (MainLoopState.stepRun hlog) ⟨HashTable.empty logM, []⟩

/-- Global invariant of `MainLoopState` after processing runs `runs`:
1. `table` is well-formed (`HashTable.WellFormed`);
2. every spilled key's home bucket is full;
3. no spilled key appears in `table` (bucket-spill key disjointness);
4. for every key `k`, `table.freq k + spill.count k = pairFreq runs k`. -/
structure MainLoopState.Invariant {logM : ℕ} (hlog : logM ≤ 64)
    (runs : List (UInt64 × ℕ)) (st : MainLoopState logM) : Prop where
  /-- The hash table is well-formed. -/
  table_wf : st.table.WellFormed hlog
  /-- Every spilled key's home bucket has all slots occupied. -/
  spill_bucket_full : ∀ k ∈ st.spill,
    ∀ j : Fin bucketCap64, 0 < (st.table.buckets ⟨fastHash logM k, fastHash_lt hlog k⟩).counts j
  /-- No spilled key appears in the hash table. -/
  spill_disjoint : ∀ k ∈ st.spill, st.table.freq hlog k = 0
  /-- Exact frequency conservation across buckets and spill. -/
  freq_conserved : ∀ k : UInt64, st.table.freq hlog k + st.spill.count k = pairFreq runs k

private theorem MainLoopState.stepRun_invariant {logM : ℕ} (hlog : logM ≤ 64)
    {runs : List (UInt64 × ℕ)} {st : MainLoopState logM}
    (hinv : st.Invariant hlog runs) {run : UInt64 × ℕ} (hpos : 0 < run.2) :
    (st.stepRun hlog run).Invariant hlog (runs ++ [run]) := by
  set bIdx : Fin (2 ^ logM) := ⟨fastHash logM run.1, fastHash_lt hlog run.1⟩
  have hbwf : (st.table.buckets bIdx).WellFormed := hinv.table_wf.buckets_wf bIdx
  obtain ⟨hwf', hhit, hmiss⟩ := Bucket.update_spec hbwf run.1 hpos
  unfold MainLoopState.stepRun
  dsimp only
  cases hres : ((st.table.buckets bIdx).update run.1 run.2).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hzero, hfull⟩ := hmiss hres
    refine ⟨hinv.table_wf, ?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with hks | hkr
      · exact hinv.spill_bucket_full k hks
      · rw [(List.mem_replicate.mp hkr).2]
        exact hfull
    · intro k hk
      rcases List.mem_append.mp hk with hks | hkr
      · exact hinv.spill_disjoint k hks
      · rw [(List.mem_replicate.mp hkr).2]
        exact hzero
    · intro k
      rw [List.count_append, List.count_replicate, pairFreq_append, pairFreq_cons, pairFreq_nil,
        Nat.add_zero, ← Nat.add_assoc, hinv.freq_conserved k]
      by_cases hk : run.1 = k
      · subst hk; simp
      · simp [hk]
  · simp only [↓reduceIte]
    obtain ⟨hfreq', _⟩ := hhit hres
    have htwf' : (HashTable.mk (Function.update st.table.buckets bIdx
        ((st.table.buckets bIdx).update run.1 run.2).1)).WellFormed hlog := by
      refine ⟨?_, ?_⟩
      · intro b
        by_cases hb : b = bIdx
        · subst hb; simp only [Function.update_self]; exact hwf'
        · simp only [Function.update_of_ne hb]; exact hinv.table_wf.buckets_wf b
      · intro b j hc
        by_cases hb : b = bIdx
        · subst hb
          simp only [Function.update_self] at hc ⊢
          set k := ((st.table.buckets bIdx).update run.1 run.2).1.keys j
          have hk_pos : 0 < ((st.table.buckets bIdx).update run.1 run.2).1.freq k :=
            (Bucket.freq_pos_iff k).mpr ⟨j, hc, rfl⟩
          rw [hfreq' k] at hk_pos
          by_cases hkr : k = run.1
          · rw [hkr]
          · simp only [hkr, ↓reduceIte, Nat.add_zero] at hk_pos
            obtain ⟨j₀, hc₀, hkj₀⟩ := (Bucket.freq_pos_iff k).mp hk_pos
            have hh := hinv.table_wf.hash_consistent bIdx j₀ hc₀
            rw [hkj₀] at hh
            exact hh
        · simp only [Function.update_of_ne hb] at hc ⊢
          exact hinv.table_wf.hash_consistent b j hc
    refine ⟨htwf', ?_, ?_, ?_⟩
    · intro k hk j
      have hfull_k := hinv.spill_bucket_full k hk
      by_cases hb : (⟨fastHash logM k, fastHash_lt hlog k⟩ : Fin (2 ^ logM)) = bIdx
      · dsimp only
        rw [hb, Function.update_self]
        have hfull_bIdx : ∀ i : Fin bucketCap64, 0 < (st.table.buckets bIdx).counts i := by
          intro i
          rw [← hb]
          exact hfull_k i
        exact Bucket.update_full_of_full hfull_bIdx run.1 run.2 j
      · dsimp only
        rw [Function.update_of_ne hb]
        exact hfull_k j
    · intro k hk
      unfold HashTable.freq
      dsimp only
      by_cases hb : (⟨fastHash logM k, fastHash_lt hlog k⟩ : Fin (2 ^ logM)) = bIdx
      · rw [hb, Function.update_self]
        have hfull_bIdx : ∀ i : Fin bucketCap64, 0 < (st.table.buckets bIdx).counts i := by
          intro i
          rw [← hb]
          exact hinv.spill_bucket_full k hk i
        have hzero_k : (st.table.buckets bIdx).freq k = 0 := by
          have := hinv.spill_disjoint k hk
          unfold HashTable.freq at this
          rwa [hb] at this
        exact Bucket.update_freq_eq_zero_of_full hbwf hfull_bIdx run.1 hpos hzero_k
      · rw [Function.update_of_ne hb]
        exact hinv.spill_disjoint k hk
    · intro k
      unfold HashTable.freq
      dsimp only
      rw [pairFreq_append, pairFreq_cons, pairFreq_nil, Nat.add_zero]
      by_cases hb : (⟨fastHash logM k, fastHash_lt hlog k⟩ : Fin (2 ^ logM)) = bIdx
      · rw [hb, Function.update_self, hfreq' k]
        have hcons := hinv.freq_conserved k
        unfold HashTable.freq at hcons
        rw [hb] at hcons
        by_cases hkr : k = run.1
        · subst hkr; simp only [↓reduceIte]; omega
        · have hrk : run.1 ≠ k := Ne.symm hkr
          simp only [hkr, hrk, ↓reduceIte, Nat.add_zero]; exact hcons
      · rw [Function.update_of_ne hb]
        have hne : run.1 ≠ k := by
          intro heq
          apply hb
          apply Fin.ext
          simp [bIdx, heq]
        simp only [hne, ↓reduceIte, Nat.add_zero]
        exact hinv.freq_conserved k

private theorem foldl_stepRun_invariant {logM : ℕ} (hlog : logM ≤ 64)
    (runs rest : List (UInt64 × ℕ)) (st : MainLoopState logM)
    (hinv : st.Invariant hlog runs) (hpos : ∀ r ∈ rest, 0 < r.2) :
    (rest.foldl (MainLoopState.stepRun hlog) st).Invariant hlog (runs ++ rest) := by
  induction rest generalizing runs st with
  | nil =>
    simpa using hinv
  | cons r rs ih =>
    simp only [List.foldl_cons]
    have hr_pos : 0 < r.2 := hpos r List.mem_cons_self
    have hrs_pos : ∀ q ∈ rs, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hstep := MainLoopState.stepRun_invariant hlog hinv hr_pos
    have hfinal := ih (runs ++ [r]) (st.stepRun hlog r) hstep hrs_pos
    simpa [List.append_assoc] using hfinal

/-- Main loop global invariant theorem: `runMainLoop hlog xs` produces a well-formed hash table
disjoint from `spill` that conserves the frequency of every 64-bit key `k`. -/
theorem runMainLoop_invariant {logM : ℕ} (hlog : logM ≤ 64) (xs : List UInt64) :
    (runMainLoop hlog xs).Invariant hlog (rleEncode xs) := by
  have hinit : (MainLoopState.mk (HashTable.empty logM) []).Invariant hlog [] :=
    ⟨HashTable.empty_wellFormed hlog, fun _ hk => by simp at hk, fun _ hk => by simp at hk,
      fun k => by simp⟩
  have h := foldl_stepRun_invariant hlog [] (rleEncode xs) _ hinit (rleEncode_pos xs)
  simpa [runMainLoop] using h

/-- Counter non-overflow bound: after `runMainLoop`, every bucket lane counter is at most
`xs.length` (so 32-bit `uint32_t` counters never wrap when $N < 2^{32}$). -/
theorem runMainLoop_counter_bound {logM : ℕ} (hlog : logM ≤ 64) (xs : List UInt64)
    (b : Fin (2 ^ logM)) (j : Fin bucketCap64) :
    ((runMainLoop hlog xs).table.buckets b).counts j ≤ xs.length := by
  have hinv := runMainLoop_invariant hlog xs
  set st := runMainLoop hlog xs
  by_cases hc : (st.table.buckets b).counts j = 0
  · omega
  · set k := (st.table.buckets b).keys j
    have hb_eq : b = ⟨fastHash logM k, fastHash_lt hlog k⟩ :=
      Fin.ext (hinv.table_wf.hash_consistent b j hc).symm
    have hfreq_eq : (st.table.buckets b).freq k = (st.table.buckets b).counts j :=
      Bucket.freq_eq_count_of_ne_zero (hinv.table_wf.buckets_wf b) hc
    have hcons := hinv.freq_conserved k
    rw [pairFreq_rleEncode] at hcons
    unfold HashTable.freq at hcons
    rw [← hb_eq, hfreq_eq] at hcons
    have hcnt_le : xs.count k ≤ xs.length := List.count_le_length
    omega

/-! ### Stage 4: Reconstruction with Spill Safety Guard (`\label{alg:reconstruct}`) -/

/-- Fold equal neighbors of the sorted spill buffer into `(key, count)` pairs
(Algorithm 4 lines 5–6, `main.tex:390-391`). -/
def foldSpill (spill : List UInt64) : List (UInt64 × ℕ) :=
  rleEncode (spill.mergeSort fun a b => decide (a ≤ b))

/-- Combined dense pair array `bucket_pairs ++ spill_pairs` (Algorithm 4 lines 7–8,
`main.tex:392-393`). -/
def densePairs {logM : ℕ} (st : MainLoopState logM) : List (UInt64 × ℕ) :=
  st.table.collectPairs ++ foldSpill st.spill

private theorem mergeSort_uint64_sorted (l : List UInt64) :
    (l.mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) := by
  have hp := List.pairwise_mergeSort (le := fun a b : UInt64 => decide (a ≤ b))
    (by intro a b c h1 h2
        exact decide_eq_true (uint64_le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (by intro a b
        rcases uint64_le_total a b with h1 | h2
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h1))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h2)))
    l
  exact hp.imp fun h => of_decide_eq_true h

/-- `foldSpill` preserves the exact frequency of every key in `spill`. -/
theorem pairFreq_foldSpill (spill : List UInt64) (k : UInt64) :
    pairFreq (foldSpill spill) k = spill.count k := by
  unfold foldSpill
  rw [pairFreq_rleEncode]
  exact (List.mergeSort_perm spill _).count_eq k

/-- `foldSpill` produces duplicate-free keys. -/
theorem foldSpill_nodup_keys (spill : List UInt64) :
    ((foldSpill spill).map Prod.fst).Nodup :=
  rleEncode_nodup_keys_of_sorted (mergeSort_uint64_sorted spill)

/-- Under the main-loop invariant, `densePairs st` has pairwise distinct keys, preserves every
key's frequency `pairFreq (densePairs st) k = xs.count k`, and has exact length
$K' = K = \mathrm{cardinality}(xs)$ (strengthening `main.tex:431`:
$K' \le K + |\mathrm{spill\ folded}|$). -/
theorem densePairs_spec {logM : ℕ} {hlog : logM ≤ 64} {xs : List UInt64}
    {st : MainLoopState logM} (hinv : st.Invariant hlog (rleEncode xs)) :
    ((densePairs st).map Prod.fst).Nodup ∧
    (∀ k : UInt64, pairFreq (densePairs st) k = xs.count k) ∧
    (densePairs st).length = cardinality xs := by
  have hfreq : ∀ k : UInt64, pairFreq (densePairs st) k = xs.count k := by
    intro k
    unfold densePairs
    rw [pairFreq_append, HashTable.pairFreq_collectPairs hinv.table_wf k, pairFreq_foldSpill,
      hinv.freq_conserved k, pairFreq_rleEncode]
  have hnodup : ((densePairs st).map Prod.fst).Nodup := by
    unfold densePairs
    rw [List.map_append, List.nodup_append]
    refine ⟨HashTable.collectPairs_nodup_keys hinv.table_wf, foldSpill_nodup_keys st.spill, ?_⟩
    intro k hk_tab k' hk_sp hkeq
    subst hkeq
    rcases List.mem_map.mp hk_tab with ⟨p, hp, rfl⟩
    have hpos_p : 0 < p.2 := HashTable.collectPairs_pos st.table p hp
    have htab_pos : 0 < st.table.freq hlog p.1 := by
      rw [← HashTable.pairFreq_collectPairs hinv.table_wf p.1]
      exact pairFreq_pos_of_mem hp hpos_p
    have hmem_spill : p.1 ∈ st.spill := by
      have hmem_sorted := (mem_map_fst_rleEncode_iff _ p.1).mp hk_sp
      exact (List.mergeSort_perm st.spill _).mem_iff.mp hmem_sorted
    have hzero := hinv.spill_disjoint p.1 hmem_spill
    omega
  have hmem_iff : ∀ k : UInt64, k ∈ (densePairs st).map Prod.fst ↔ k ∈ xs := by
    intro k
    constructor
    · intro hk
      rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
      have hpos_p : 0 < p.2 := by
        unfold densePairs at hp
        rcases List.mem_append.mp hp with ht | hs
        · exact HashTable.collectPairs_pos st.table p ht
        · exact rleEncode_pos _ p hs
      have hfreq_pos : 0 < pairFreq (densePairs st) p.1 := pairFreq_pos_of_mem hp hpos_p
      rw [hfreq] at hfreq_pos
      exact List.count_pos_iff.mp hfreq_pos
    · intro hk
      have hpos : 0 < pairFreq (densePairs st) k := by
        rw [hfreq]
        exact List.count_pos_iff.mpr hk
      by_contra hnot
      have hzero : pairFreq (densePairs st) k = 0 :=
        pairFreq_eq_zero_of_not_mem fun p hp hpeq => hnot (List.mem_map.mpr ⟨p, hp, hpeq⟩)
      omega
  have hlen : (densePairs st).length = cardinality xs := by
    have h1 : (densePairs st).length = ((densePairs st).map Prod.fst).length := by simp
    rw [h1, ← cardinality_eq_length_of_nodup hnodup]
    exact cardinality_eq_of_mem_iff hmem_iff
  exact ⟨hnodup, hfreq, hlen⟩

/-- Algorithm 4 (`\label{alg:reconstruct}`, `main.tex:382-406`): reconstruction with the
$|\mathrm{spill}| > N / 2$ safety guard, comparison sort for $K' < 256$, 8-pass LSD byte radix
sort for $K' \ge 256$, and `emitPairs`. -/
def reconstruct {logM : ℕ} (xs : List UInt64) (st : MainLoopState logM) : List UInt64 :=
  if st.spill.length > xs.length / 2 then
    xs.mergeSort fun a b => decide (a ≤ b)
  else
    let dp := densePairs st
    let sortedPairs :=
      if dp.length < 256 then
        dp.mergeSort fun a b => decide (a.1 ≤ b.1)
      else
        radixSortPairs dp
    emitPairs sortedPairs

/-- Branch equation for `reconstruct` when the spill safety guard fires (`|spill| > N / 2`). -/
theorem reconstruct_of_spill_gt {logM : ℕ} {xs : List UInt64} {st : MainLoopState logM}
    (h : st.spill.length > xs.length / 2) :
    reconstruct xs st = xs.mergeSort fun a b => decide (a ≤ b) := by
  unfold reconstruct
  simp only [h, ↓reduceIte]

/-- Branch equation for `reconstruct` on the comparison-sort tail (`|spill| ≤ N / 2`,
`K' < 256`). -/
theorem reconstruct_of_comp {logM : ℕ} {xs : List UInt64} {st : MainLoopState logM}
    (h1 : st.spill.length ≤ xs.length / 2) (h2 : (densePairs st).length < 256) :
    reconstruct xs st = emitPairs ((densePairs st).mergeSort fun a b => decide (a.1 ≤ b.1)) := by
  unfold reconstruct
  have hnot : ¬ st.spill.length > xs.length / 2 := by omega
  simp only [hnot, h2, ↓reduceIte]

/-- Branch equation for `reconstruct` on the 8-pass LSD radix-sort tail (`|spill| ≤ N / 2`,
`K' ≥ 256`). -/
theorem reconstruct_of_radix {logM : ℕ} {xs : List UInt64} {st : MainLoopState logM}
    (h1 : st.spill.length ≤ xs.length / 2) (h2 : 256 ≤ (densePairs st).length) :
    reconstruct xs st = emitPairs (radixSortPairs (densePairs st)) := by
  unfold reconstruct
  have hnot1 : ¬ st.spill.length > xs.length / 2 := by omega
  have hnot2 : ¬ (densePairs st).length < 256 := by omega
  simp only [hnot1, hnot2, ↓reduceIte]

/-- End-to-end correctness of Algorithm 4 (`\label{alg:reconstruct}`): for any `MainLoopState`
satisfying the main-loop invariant, `reconstruct xs st` is sorted and permutes `xs`. -/
theorem reconstruct_correct {logM : ℕ} {hlog : logM ≤ 64} {xs : List UInt64}
    {st : MainLoopState logM} (hinv : st.Invariant hlog (rleEncode xs)) :
    (reconstruct xs st).Pairwise (· ≤ ·) ∧ (reconstruct xs st).Perm xs := by
  unfold reconstruct
  by_cases hguard : st.spill.length > xs.length / 2
  · simp only [hguard, ↓reduceIte]
    exact ⟨mergeSort_uint64_sorted xs, List.mergeSort_perm xs _⟩
  · simp only [hguard, ↓reduceIte]
    obtain ⟨_, hfreq, _⟩ := densePairs_spec hinv
    set dp := densePairs st
    by_cases hsmall : dp.length < 256
    · simp only [hsmall, ↓reduceIte]
      refine ⟨emitPairs_sorted (mergeSort_pairs_sorted dp), ?_⟩
      rw [List.perm_iff_count]
      intro k
      rw [emitPairs_count, pairFreq_of_perm (List.mergeSort_perm dp _), hfreq k]
    · simp only [hsmall, ↓reduceIte]
      refine ⟨emitPairs_sorted (radixSortPairs_sorted dp), ?_⟩
      rw [List.perm_iff_count]
      intro k
      rw [emitPairs_count, pairFreq_of_perm (radixSortPairs_perm dp), hfreq k]

/-! ### Stage 5: Full Adaptive Dispatcher & CAFS (`\label{alg:dispatcher}`) -/

/-- Main hash-count + reconstruction path parameterized by Chao1 estimate `kHat`. -/
def cafsMainPath (xs : List UInt64) (kHat : ℕ) : List UInt64 :=
  reconstruct xs (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs)

/-- `cafsMainPath` runs the main hash-count loop and then `reconstruct`. -/
theorem cafsMainPath_eq_reconstruct (xs : List UInt64) (kHat : ℕ) :
    cafsMainPath xs kHat =
      reconstruct xs (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs) := by rfl

/-- Soundness of the main CAFS path for any cardinality estimate `kHat` (even inaccurate). -/
theorem cafsMainPath_correct (xs : List UInt64) (kHat : ℕ) :
    (cafsMainPath xs kHat).Pairwise (· ≤ ·) ∧ (cafsMainPath xs kHat).Perm xs :=
  reconstruct_correct (runMainLoop_invariant (tableLogM_le_64 kHat xs.length bucketCap64) xs)

/-- Complete CAFS sorting algorithm (Algorithm 3 `\label{alg:dispatcher}`, `main.tex:326-347`):
1. early exit if `isMonotone xs`;
2. comparison fallback if `xs.length < 2048`;
3. Chao1 estimator (`\label{alg:chao1}`);
4. `TinyCount` branch if `kHat ≤ 8 ∧ u ≤ 8` (falling through to main path on verification miss);
5. comparison fallback if `kHat * 2 > xs.length`;
6. main RLE SIMD hash-count + reconstruction (`\label{alg:bucket}`, `\label{alg:reconstruct}`). -/
def cafsSort (xs : List UInt64) : List UInt64 :=
  if isMonotone xs then
    xs
  else if xs.length < 2048 then
    xs.mergeSort fun a b => decide (a ≤ b)
  else
    let est := chao1Estimate xs
    if est.kHat ≤ 8 ∧ est.u ≤ 8 then
      match tinyCount xs est.sampleKeys with
      | some out => out
      | none => cafsMainPath xs est.kHat
    else if est.kHat * 2 > xs.length then
      xs.mergeSort fun a b => decide (a ≤ b)
    else
      cafsMainPath xs est.kHat

/-- Dispatcher early-exit branch: `cafsSort` returns `xs` unchanged when `isMonotone xs = true`. -/
theorem cafsSort_of_isMonotone {xs : List UInt64} (h : isMonotone xs = true) :
    cafsSort xs = xs := by
  unfold cafsSort; simp only [h, ↓reduceIte]

/-- Dispatcher small-array branch: when unsorted and `N < 2048`, `cafsSort` uses comparison sort. -/
theorem cafsSort_of_small {xs : List UInt64} (hm : isMonotone xs = false) (hN : xs.length < 2048) :
    cafsSort xs = xs.mergeSort fun a b => decide (a ≤ b) := by
  unfold cafsSort; simp only [hm, Bool.false_eq_true, hN, ↓reduceIte]

/-- Dispatcher `TinyCount` branch: when unsorted, `N ≥ 2048`, and `kHat ≤ 8 ∧ u ≤ 8`, `cafsSort`
returns the `tinyCount` result or falls through to `cafsMainPath`. -/
theorem cafsSort_of_tiny {xs : List UInt64} (hm : isMonotone xs = false) (hN : 2048 ≤ xs.length)
    (ht : (chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8) :
    cafsSort xs = (tinyCount xs (chao1Estimate xs).sampleKeys).getD
      (cafsMainPath xs (chao1Estimate xs).kHat) := by
  unfold cafsSort
  have hns : ¬ xs.length < 2048 := by omega
  simp only [hm, Bool.false_eq_true, hns, ht.1, ht.2, and_self, ↓reduceIte]
  cases tinyCount xs (chao1Estimate xs).sampleKeys <;> rfl

/-- Dispatcher high-entropy branch: when unsorted, `N ≥ 2048`, not tiny, and `2 * kHat > N`,
`cafsSort` falls back to comparison sort. -/
theorem cafsSort_of_high_entropy {xs : List UInt64} (hm : isMonotone xs = false)
    (hN : 2048 ≤ xs.length) (hnt : ¬((chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8))
    (hhi : (chao1Estimate xs).kHat * 2 > xs.length) :
    cafsSort xs = xs.mergeSort fun a b => decide (a ≤ b) := by
  unfold cafsSort
  have hns : ¬ xs.length < 2048 := by omega
  simp only [hm, Bool.false_eq_true, hns, hnt, hhi, ↓reduceIte]

/-- Dispatcher main branch: when unsorted, `N ≥ 2048`, not tiny, and `2 * kHat ≤ N`, `cafsSort`
dispatches to `cafsMainPath`. -/
theorem cafsSort_of_main {xs : List UInt64} (hm : isMonotone xs = false) (hN : 2048 ≤ xs.length)
    (hnt : ¬((chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8))
    (hlo : (chao1Estimate xs).kHat * 2 ≤ xs.length) :
    cafsSort xs = cafsMainPath xs (chao1Estimate xs).kHat := by
  unfold cafsSort
  have hns : ¬ xs.length < 2048 := by omega
  have hnhi : ¬ (chao1Estimate xs).kHat * 2 > xs.length := by omega
  simp only [hm, Bool.false_eq_true, hns, hnt, hnhi, ↓reduceIte]

/-- End-to-end correctness theorem for CAFS: for every 64-bit unsigned integer array `xs`,
`cafsSort xs` is sorted in non-decreasing order and is a permutation of `xs`. -/
theorem cafsSort_correct (xs : List UInt64) :
    (cafsSort xs).Pairwise (· ≤ ·) ∧ (cafsSort xs).Perm xs := by
  unfold cafsSort
  by_cases hmono : isMonotone xs = true
  · simp only [hmono, ↓reduceIte]
    exact ⟨(isMonotone_iff xs).mp hmono, List.Perm.refl xs⟩
  · simp only [hmono, Bool.false_eq_true, ↓reduceIte]
    by_cases hsmall : xs.length < 2048
    · simp only [hsmall, ↓reduceIte]
      exact ⟨mergeSort_uint64_sorted xs, List.mergeSort_perm xs _⟩
    · simp only [hsmall, ↓reduceIte]
      by_cases htiny : (chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8
      · simp only [htiny]
        cases htc : tinyCount xs (chao1Estimate xs).sampleKeys with
        | none => exact cafsMainPath_correct xs (chao1Estimate xs).kHat
        | some out => exact tinyCount_correct (chao1Estimate_sampleKeys_nodup xs) htc
      · simp only [htiny, ↓reduceIte]
        by_cases hhi : (chao1Estimate xs).kHat * 2 > xs.length
        · simp only [hhi, ↓reduceIte]
          exact ⟨mergeSort_uint64_sorted xs, List.mergeSort_perm xs _⟩
        · simp only [hhi, ↓reduceIte]
          exact cafsMainPath_correct xs (chao1Estimate xs).kHat

/-- Corollary: `cafsSort xs` is always sorted. -/
theorem cafsSort_sorted (xs : List UInt64) : (cafsSort xs).Pairwise (· ≤ ·) :=
  (cafsSort_correct xs).1

/-- Corollary: `cafsSort xs` is always a permutation of `xs`. -/
theorem cafsSort_perm (xs : List UInt64) : (cafsSort xs).Perm xs :=
  (cafsSort_correct xs).2

/-- Realization of the Section 3.1 (`main.tex:153`) index-permutation specification by
`cafsSort`. -/
theorem cafsSort_exists_sortedPerm (xs : List UInt64) :
    ∃ π : Equiv.Perm (Fin xs.length),
      IsSortedPerm (fun i => xs.get i) π ∧
        ∀ i : Fin (cafsSort xs).length,
          (cafsSort xs).get i = xs.get (π (i.cast (cafsSort_perm xs).length_eq)) :=
  exists_sortedPerm_uint64 (cafsSort_sorted xs) (cafsSort_perm xs)

/-- Dispatcher guard simplification (`\label{tab:dispatcher}`, `main.tex:312`): for all inputs
reaching Chao1 ($N \ge 2048$), `u ≤ kHat` automatically, so `kHat ≤ 8 ∧ u ≤ 8 ↔ kHat ≤ 8`. -/
theorem dispatcher_tiny_guard_equiv {xs : List UInt64} (hN : 2048 ≤ xs.length) :
    ((chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8) ↔ (chao1Estimate xs).kHat ≤ 8 := by
  have hu : (chao1Estimate xs).u ≤ (chao1Estimate xs).kHat :=
    chao1Estimate_u_le_kHat (by change 1024 ≤ xs.length; omega)
  omega

/-! ### Formalization Note witness for `main.tex:380` -/

/-- Concrete 2048-element input witnessing `densePairs_exceeds_kHat_add_spill_counterexample`:
even indices cycle through `0..8` (each sampled $\ge 113$ times, giving $\hat{K} = u = 9$),
while odd index `1` introduces key `9` ($K = 10$). -/
def underestimatedArray : List UInt64 :=
  List.ofFn fun i : Fin 2048 =>
    if i.val % 2 = 0 then UInt64.ofNat ((i.val / 2) % 9)
    else if i.val = 1 then 9
    else 0

private theorem uint64_toNat_ofNat_small {n : ℕ} (hn : n < 10) :
    (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by change n < 2 ^ 64; omega)

private theorem uint64_ofNat_toNat_eq (x : UInt64) : UInt64.ofNat x.toNat = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact UInt64.toNat_ofNat_of_lt' x.toBitVec.isLt

private theorem finRange_ofNat_nodup {m : ℕ} (hm : m ≤ 10) :
    ((List.finRange m).map fun i : Fin m => UInt64.ofNat i.val).Nodup := by
  refine List.Nodup.map (fun i j hij => Fin.ext ?_) (List.nodup_finRange m)
  have := congrArg UInt64.toNat hij
  rwa [uint64_toNat_ofNat_small (by omega), uint64_toNat_ofNat_small (by omega)] at this

private theorem hash5_mod10_distinct :
    ∀ a b : Fin 10, fastHash 5 (UInt64.ofNat a.val) = fastHash 5 (UInt64.ofNat b.val) → a = b := by
  intro a b h
  rw [fastHash_eq_div_mod, fastHash_eq_div_mod] at h
  rw [uint64_toNat_ofNat_small a.isLt, uint64_toNat_ofNat_small b.isLt] at h
  have hdec : ∀ x y : Fin 10,
      ((x.val * invGoldenRatio.toNat) % 2 ^ 64) / 2 ^ (64 - 5) =
        ((y.val * invGoldenRatio.toNat) % 2 ^ 64) / 2 ^ (64 - 5) → x = y := by
    decide
  exact hdec a b h

private theorem stepRun_no_spill_of_distinct_buckets {logM : ℕ} (hlog : logM ≤ 64)
    {st : MainLoopState logM} (hwf : st.table.WellFormed hlog) (hsp : st.spill = [])
    {run : UInt64 × ℕ} (hpos : 0 < run.2)
    (hinj : ∀ (j : Fin bucketCap64),
      (st.table.buckets ⟨fastHash logM run.1, fastHash_lt hlog run.1⟩).counts j ≠ 0 →
      (st.table.buckets ⟨fastHash logM run.1, fastHash_lt hlog run.1⟩).keys j = run.1) :
    (st.stepRun hlog run).spill = [] := by
  set bIdx : Fin (2 ^ logM) := ⟨fastHash logM run.1, fastHash_lt hlog run.1⟩
  have hbwf := hwf.buckets_wf bIdx
  unfold MainLoopState.stepRun
  dsimp only
  cases hres : ((st.table.buckets bIdx).update run.1 run.2).2
  · obtain ⟨_, hzero, hfull⟩ := (Bucket.update_spec hbwf run.1 hpos).2.2 hres
    have h0 : (st.table.buckets bIdx).counts ⟨0, by decide⟩ ≠ 0 :=
      Nat.ne_of_gt (hfull ⟨0, by decide⟩)
    have hkey0 := hinj ⟨0, by decide⟩ h0
    have hpos_freq : 0 < (st.table.buckets bIdx).freq run.1 :=
      (Bucket.freq_pos_iff run.1).mpr ⟨⟨0, by decide⟩, h0, hkey0⟩
    omega
  · simp [hsp]

/-- Formalization note witness clarifying the prose bound
$K' \le \hat{K} + |\mathrm{spill\ folded}|$ at `main.tex:380`: on `underestimatedArray`, strided
sampling sees keys `0..8` each at least 113 times ($\hat{K} = u = 9$, $f_1 = 0$, directly entering
the main CAFS path), while unsampled odd index `1` introduces key `9`. All 10 keys hash to 10
distinct buckets under $M = 32$ (`logM = 5`), producing zero spills and
$K' = 10 > 9 + 0 = \hat{K} + |\mathrm{spill\ folded}|$. (The bound
$K' \le K + |\mathrm{spill\ folded}|$ at `main.tex:431` always holds with $K' = K$ by
`densePairs_spec`.) -/
theorem densePairs_exceeds_kHat_add_spill_counterexample :
    let xs := underestimatedArray
    let est := chao1Estimate xs
    let st := runMainLoop (tableLogM_le_64 est.kHat xs.length bucketCap64) xs
    xs.length = 2048 ∧
    ¬ isMonotone xs ∧
    8 < est.kHat ∧
    est.kHat * 2 ≤ xs.length ∧
    est.kHat = 9 ∧
    (foldSpill st.spill).length = 0 ∧
    (densePairs st).length = 10 ∧
    est.kHat + (foldSpill st.spill).length < (densePairs st).length := by
  dsimp only
  set xs := underestimatedArray
  have hlen : xs.length = 2048 := by
    rw [show xs = underestimatedArray from rfl, underestimatedArray, List.length_ofFn]
  have hget : ∀ (i : ℕ) (hi : i < 2048),
      xs[i]'(hlen.symm ▸ hi) =
        if i % 2 = 0 then UInt64.ofNat ((i / 2) % 9)
        else if i = 1 then 9 else 0 := by
    intro i hi
    have heq : xs = List.ofFn (fun j : Fin 2048 =>
        if j.val % 2 = 0 then UInt64.ofNat ((j.val / 2) % 9)
        else if j.val = 1 then 9 else 0) := rfl
    simp only [heq, List.getElem_ofFn]
  have hnot_mono : ¬ isMonotone xs := by
    intro hm
    have hp := (isMonotone_iff xs).mp hm
    rw [List.pairwise_iff_getElem] at hp
    have hle := hp 1 2 (by omega) (by omega) (by omega)
    rw [hget 1 (by omega), hget 2 (by omega)] at hle
    exact absurd hle (by decide)
  -- Step 1: characterize the strided sample (stride = 2, reading even indices 2 * k).
  have hsample : stridedSample xs chao1SampleSize =
      (List.finRange 1024).map fun k => UInt64.ofNat (k.val % 9) := by
    have hs : 0 < chao1SampleSize := by decide
    have hslen : (stridedSample xs chao1SampleSize).length = 1024 := by
      rw [stridedSample_length xs hs, hlen]; decide
    refine List.ext_getElem (by simp [hslen]) fun k h1 h2 => ?_
    have hk : k < 1024 := by simpa using h2
    rw [stridedSample_getElem xs hs h1]
    simp only [List.getElem_map, List.getElem_finRange]
    have hstride : sampleStride xs.length chao1SampleSize = 2 := by
      rw [sampleStride_of_le (by decide) (by rw [hlen]; decide), hlen]
      decide
    have hidx : k * sampleStride xs.length chao1SampleSize = 2 * k := by
      rw [hstride]; omega
    have h1' : k * sampleStride xs.length chao1SampleSize < 2048 := by omega
    have hge := hget (k * sampleStride xs.length chao1SampleSize) h1'
    have hcast : xs[k * sampleStride xs.length chao1SampleSize]'(by omega) =
        if (2 * k) % 2 = 0 then UInt64.ofNat (((2 * k) / 2) % 9)
        else if 2 * k = 1 then 9 else 0 := by
      simpa [hidx] using hge
    have heven : 2 * k % 2 = 0 := by omega
    have hdiv : 2 * k / 2 = k := by omega
    simpa [heven, hdiv] using hcast
  -- Step 2: compute exact sample frequencies of keys 0..8 (each occurs ≥ 113 times, others 0).
  have hsample_count : ∀ x : UInt64,
      (stridedSample xs chao1SampleSize).count x =
        if x.toNat < 9 then (1024 - 1 - x.toNat) / 9 + 1 else 0 := by
    intro x
    rw [hsample]
    by_cases hx : x.toNat < 9
    · simp only [hx, ↓reduceIte]
      have hnodup_r : ((List.finRange 1024).filter fun k : Fin 1024 =>
          decide (UInt64.ofNat (k.val % 9) = x)).Nodup := (List.nodup_finRange 1024).filter _
      have hcnt_eq : ((List.finRange 1024).map fun k => UInt64.ofNat (k.val % 9)).count x =
          ((List.finRange 1024).filter fun k : Fin 1024 =>
            decide (UInt64.ofNat (k.val % 9) = x)).length := by
        rw [List.count_eq_length_filter, List.filter_map, List.length_map]
        congr 1
      rw [hcnt_eq, ← List.toFinset_card_of_nodup hnodup_r]
      let g : Fin ((1024 - 1 - x.toNat) / 9 + 1) → Fin 1024 := fun q =>
        ⟨9 * q.val + x.toNat, by have := q.isLt; omega⟩
      have hg_inj : Function.Injective g := fun q1 q2 h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
      have hset : ((List.finRange 1024).filter fun k : Fin 1024 =>
          decide (UInt64.ofNat (k.val % 9) = x)).toFinset = Finset.univ.image g := by
        ext k
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_image, Finset.mem_univ]
        constructor
        · intro hk
          have hmod : k.val % 9 = x.toNat := by
            have := congrArg UInt64.toNat hk
            rw [uint64_toNat_ofNat_small (by omega)] at this
            exact this
          refine ⟨⟨k.val / 9, by omega⟩, Fin.ext ?_⟩
          dsimp [g]; omega
        · rintro ⟨q, rfl⟩
          dsimp [g]
          have hmod : (9 * q.val + x.toNat) % 9 = x.toNat := by omega
          rw [hmod]
          exact uint64_ofNat_toNat_eq x
      rw [hset, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    · simp only [hx, ↓reduceIte]
      rw [List.count_eq_zero]
      intro hmem
      rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩
      have : (UInt64.ofNat (k.val % 9)).toNat = k.val % 9 :=
        uint64_toNat_ofNat_small (by omega)
      omega
  -- Step 3: deduce est.u = 9, est.f1 = 0, est.kHat = 9 via Chao1 API lemmas.
  set est := chao1Estimate xs
  have hu9 : est.u = 9 := by
    rw [show est.u = (chao1Estimate xs).u from rfl, chao1Estimate_u_eq_cardinality_sample]
    have hmem9 : ∀ k : UInt64,
        k ∈ stridedSample xs chao1SampleSize ↔
          k ∈ (List.finRange 9).map fun i : Fin 9 => UInt64.ofNat i.val := by
      intro k
      rw [← List.count_pos_iff, hsample_count]
      simp only [List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro hpos
        by_cases hk : k.toNat < 9
        · exact ⟨⟨k.toNat, hk⟩, uint64_ofNat_toNat_eq k⟩
        · simp [hk] at hpos
      · rintro ⟨i, rfl⟩
        rw [uint64_toNat_ofNat_small (by omega)]
        simp only [i.isLt, ↓reduceIte]
        omega
    rw [cardinality_eq_of_mem_iff hmem9,
      cardinality_eq_length_of_nodup (finRange_ofNat_nodup (by omega))]
    simp
  have hf1_zero : est.f1 = 0 := by
    refine chao1Estimate_f1_eq_zero_of_count_ne_one fun x => ?_
    rw [hsample_count]
    split_ifs <;> omega
  have hkHat9 : est.kHat = 9 := by
    have h := chao1Estimate_kHat_of_ne_sat (xs := xs) (by change est.u ≠ 1024; omega)
    change est.kHat = est.u + est.f1 ^ 2 / (2 * (est.f2 + 1)) at h
    rw [hu9, hf1_zero] at h
    simpa using h
  -- Step 4: logM = 5, all elements of xs lie in {0..9} and hash injectively -> zero spills!
  have hlog5 : tableLogM est.kHat xs.length bucketCap64 = 5 := by
    rw [hkHat9, hlen]
    have hcap : bucketCap64 = 4 := rfl
    unfold tableLogM
    rw [hcap,
      clog2_eq_of_bounds (n := 8 * 9 / 4) (k := 5) (by norm_num) (by norm_num) (by norm_num),
      clog2_eq_of_bounds (n := 2048 / 4) (k := 9) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hxs_range : ∀ x ∈ xs, x.toNat < 10 := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    rw [hget i (by omega)]
    split_ifs
    · rw [uint64_toNat_ofNat_small (by omega)]; omega
    · decide
    · decide
  have hcard10 : cardinality xs = 10 := by
    have hmem10 : ∀ k : UInt64,
        k ∈ xs ↔ k ∈ (List.finRange 10).map fun i : Fin 10 => UInt64.ofNat i.val := by
      intro k
      simp only [List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro hk
        exact ⟨⟨k.toNat, hxs_range k hk⟩, uint64_ofNat_toNat_eq k⟩
      · rintro ⟨i, rfl⟩
        by_cases hi9 : i.val = 9
        · have hmem : xs[1]'(by omega) ∈ xs := List.getElem_mem _
          rw [hget 1 (by omega)] at hmem
          simpa [hi9] using hmem
        · have hmem : xs[2 * i.val]'(by omega) ∈ xs := List.getElem_mem _
          rw [hget (2 * i.val) (by omega)] at hmem
          have hmod : i.val % 9 = i.val := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2), hmod] using hmem
    rw [cardinality_eq_of_mem_iff hmem10,
      cardinality_eq_length_of_nodup (finRange_ofNat_nodup (by omega))]
    simp
  set logM := tableLogM est.kHat xs.length bucketCap64
  set st := runMainLoop (tableLogM_le_64 est.kHat xs.length bucketCap64) xs
  have hinv := runMainLoop_invariant (tableLogM_le_64 est.kHat xs.length bucketCap64) xs
  have hdp_len : (densePairs st).length = 10 := by
    rw [(densePairs_spec hinv).2.2, hcard10]
  have hno_spill : st.spill = [] := by
    have hruns_lt : ∀ r ∈ rleEncode xs, r.1.toNat < 10 := fun r hr =>
      hxs_range r.1 ((mem_map_fst_rleEncode_iff xs r.1).mp (List.mem_map.mpr ⟨r, hr, rfl⟩))
    have hfold : ∀ (runs rest : List (UInt64 × ℕ)) (s0 : MainLoopState logM),
        s0.Invariant (tableLogM_le_64 est.kHat xs.length bucketCap64) runs →
        s0.spill = [] →
        (∀ r ∈ runs, r.1.toNat < 10) →
        (∀ r ∈ rest, 0 < r.2 ∧ r.1.toNat < 10) →
        (rest.foldl (MainLoopState.stepRun
          (tableLogM_le_64 est.kHat xs.length bucketCap64)) s0).spill = [] := by
      intro runs rest
      induction rest generalizing runs with
      | nil => intro _ _ hsp _ _; exact hsp
      | cons r rs ih =>
        intro s0 hs0 hsp hruns hrest
        simp only [List.foldl_cons]
        have hr := hrest r List.mem_cons_self
        have hstep_sp :
            (s0.stepRun (tableLogM_le_64 est.kHat xs.length bucketCap64) r).spill = [] := by
          have hle64 : logM ≤ 64 := tableLogM_le_64 est.kHat xs.length bucketCap64
          refine stepRun_no_spill_of_distinct_buckets hle64 hs0.table_wf hsp hr.1 fun j hj => ?_
          set k := (s0.table.buckets ⟨fastHash logM r.1, fastHash_lt hle64 r.1⟩).keys j
          have hk_pos : 0 < s0.table.freq hle64 k := by
            have hh := hs0.table_wf.hash_consistent ⟨fastHash logM r.1, fastHash_lt hle64 r.1⟩ j hj
            unfold HashTable.freq
            have hidx_eq : (⟨fastHash logM k, fastHash_lt hle64 k⟩ : Fin (2 ^ logM)) =
                ⟨fastHash logM r.1, fastHash_lt hle64 r.1⟩ := Fin.ext hh
            rw [hidx_eq]
            exact (Bucket.freq_pos_iff k).mpr ⟨j, hj, rfl⟩
          have hk_in : k.toNat < 10 := by
            have hcons := hs0.freq_conserved k
            have hpf_pos : 0 < pairFreq runs k := by omega
            by_contra hge
            have hzero : pairFreq runs k = 0 :=
              pairFreq_eq_zero_of_not_mem fun p hp hpeq => hge (hpeq ▸ hruns p hp)
            omega
          have hh_eq : fastHash 5 k = fastHash 5 r.1 := by
            have hh : fastHash logM k = fastHash logM r.1 :=
              hs0.table_wf.hash_consistent ⟨fastHash logM r.1, fastHash_lt hle64 r.1⟩ j hj
            rwa [hlog5] at hh
          have hk_of := uint64_ofNat_toNat_eq k
          have hr_of := uint64_ofNat_toNat_eq r.1
          have hfin : (⟨k.toNat, hk_in⟩ : Fin 10) = ⟨r.1.toNat, hr.2⟩ :=
            hash5_mod10_distinct ⟨k.toNat, hk_in⟩ ⟨r.1.toNat, hr.2⟩
              (by simpa [hk_of, hr_of] using hh_eq)
          have hnat : k.toNat = r.1.toNat := congrArg (Fin.val (n := 10)) hfin
          rw [← hk_of, ← hr_of, hnat]
        have hstep_inv := MainLoopState.stepRun_invariant _ hs0 hr.1
        refine ih (runs ++ [r]) _ hstep_inv hstep_sp ?_
          fun q hq => hrest q (List.mem_cons_of_mem _ hq)
        intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hruns p hp1
        · rcases List.mem_singleton.mp hp2 with rfl
          exact hr.2
    have hinit : (MainLoopState.mk (HashTable.empty logM) []).Invariant
        (tableLogM_le_64 est.kHat xs.length bucketCap64) [] :=
      ⟨HashTable.empty_wellFormed _, fun _ hk => by simp at hk, fun _ hk => by simp at hk,
        fun k => by
          rw [HashTable.empty_freq]
          simp⟩
    exact hfold [] (rleEncode xs) _ hinit rfl (fun _ h => by simp at h)
      (fun r hr => ⟨rleEncode_pos xs r hr, hruns_lt r hr⟩)
  have hfold_len : (foldSpill st.spill).length = 0 := by
    rw [hno_spill]
    simp [foldSpill, rleEncode]
  refine ⟨hlen, hnot_mono, by omega, by omega, hkHat9, hfold_len, hdp_len, by omega⟩

end Papers.arxiv_2605_25040
