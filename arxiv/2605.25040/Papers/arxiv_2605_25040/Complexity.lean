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

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2605_25040.Algorithm
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cost Model and Branch-Wise Time Complexity of CAFS (arXiv:2605.25040, §3.3 & §4.5)

This module instruments the complete CAFS algorithm in `Cslib.Algorithms.Lean.TimeM` (reusing
`Cslib.Algorithms.Lean.TimeM.mergeSort` for comparison sorting) and formalizes the cost-model
decomposition (`\label{eq:tnk}`, `main.tex:163`), all four branch-wise time complexity bounds
(`\label{eq:Ttiny}`–`\label{eq:Tfb}`, `main.tex:424-431`), the memory footprint and spill safety
guard bounds (`main.tex:380, 431`), and concrete non-degenerate witnesses across branches of
Vasiliy S. Shlyk, "CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64"
(`arXiv:2605.25040`).

## Main definitions

* `Papers.arxiv_2605_25040.compSortUInt64M` and `compSortPairsM`: `TimeM ℕ`-instrumented
  comparison sorts backed directly by `Cslib.Algorithms.Lean.TimeM.mergeSort`.
* `Papers.arxiv_2605_25040.isMonotoneM`, `chao1M`, `tinyCountM`, `runMainLoopM`,
  `reconstructM`, `cafsMainPathM`, `cafsSortM`: instrumented `TimeM ℕ` stages of CAFS.
* `Papers.arxiv_2605_25040.bucketTableBytes`: hash table memory footprint $64 M$ bytes.

## Main results

* `Papers.arxiv_2605_25040.ret_cafsSortM` and `cafsSortM_correct`: exact functional equivalence
  `⟪cafsSortM xs⟫ = cafsSort xs` and end-to-end correctness.
* `Papers.arxiv_2605_25040.cafsMainPathM_cost_decomposition`: literal realization of Equation
  `\label{eq:tnk}`, $T(N, K) = T_{\mathrm{count}}(N) + T_{\mathrm{sort}}(K) + T_{\mathrm{emit}}(N)$.
* `Papers.arxiv_2605_25040.tinyCountM_time_le`: $O(N)$ TinyCount complexity (`\label{eq:Ttiny}`).
* `Papers.arxiv_2605_25040.cafsMainPathM_comp_time_le` and
  `cafsMainPathM_comp_time_le_of_no_spill`: $O(N + S \log S + K \log K)$ and zero-spill
  $O(N + K \log K)$ complexity (`\label{eq:Tmain}`).
* `Papers.arxiv_2605_25040.cafsMainPathM_radix_time_le` and
  `cafsMainPathM_radix_time_le_of_no_spill`: $O(N + S \log S + 8 K)$ and zero-spill
  $O(N + 8 K)$ complexity (`\label{eq:Tmainradix}`).
* `Papers.arxiv_2605_25040.cafsSortM_fallback_time_le`: $O(s + N \log N)$ fallback complexity
  (`\label{eq:Tfb}`).
* `Papers.arxiv_2605_25040.cafsSortM_worst_case_time_le`: unconditional $O(N \log N)$ worst-case
  upper bound across every input and every dispatcher / safety-guard branch.
-/

public section

namespace Papers.arxiv_2605_25040

open Cslib.Algorithms.Lean (TimeM)
open Cslib.Algorithms.Lean.TimeM

/-! ### Instrumented comparison sorts via `Cslib.Algorithms.Lean.TimeM.mergeSort` -/

private theorem uint64_toFin_le_iff (a b : UInt64) : a.toFin ≤ b.toFin ↔ a ≤ b := by
  rw [UInt64.le_iff_toNat_le, Fin.le_def]
  rfl

private theorem uint64_toFin_ofFin (i : Fin (2 ^ 64)) : (UInt64.ofFin i).toFin = i := by
  apply Fin.ext
  rfl

/-- `TimeM ℕ`-instrumented comparison sort on `List UInt64` backed by
`Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
def compSortUInt64M (xs : List UInt64) : TimeM ℕ (List UInt64) :=
  (List.map UInt64.ofFin) <$> Cslib.Algorithms.Lean.TimeM.mergeSort (xs.map UInt64.toFin)

/-- `compSortUInt64M` produces the exact same sorted list as
`xs.mergeSort (fun a b => decide (a ≤ b))`. -/
theorem ret_compSortUInt64M (xs : List UInt64) :
    ⟪compSortUInt64M xs⟫ = xs.mergeSort fun a b => decide (a ≤ b) := by
  unfold compSortUInt64M
  rw [ret_map]
  set ys := (⟪Cslib.Algorithms.Lean.TimeM.mergeSort (xs.map UInt64.toFin)⟫).map UInt64.ofFin
  have hsorted_fin := Cslib.Algorithms.Lean.TimeM.mergeSort_sorted (xs.map UInt64.toFin)
  have hperm_fin := Cslib.Algorithms.Lean.TimeM.mergeSort_perm (xs.map UInt64.toFin)
  have hys_sorted : ys.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hsorted_fin.imp fun h =>
      (uint64_toFin_le_iff _ _).mp (by simpa [uint64_toFin_ofFin] using h)
  have hys_perm : ys.Perm xs := by
    have h1 := hperm_fin.map UInt64.ofFin
    have h2 : (xs.map UInt64.toFin).map UInt64.ofFin = xs := by
      rw [List.map_map]
      simp [Function.comp_def]
    rwa [h2] at h1
  have hms_sorted : (xs.mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : UInt64 => decide (a ≤ b))
      (by intro a b c h1 h2
          exact decide_eq_true (UInt64.le_iff_toNat_le.mpr
            (Nat.le_trans (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h1))
              (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h2)))))
      (by intro a b
          rcases Nat.le_total a.toNat b.toNat with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (UInt64.le_iff_toNat_le.mpr h)))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr h))))
      xs
    exact hp.imp fun h => of_decide_eq_true h
  have hperm_both : ys.Perm (xs.mergeSort fun a b => decide (a ≤ b)) :=
    hys_perm.trans (List.mergeSort_perm xs _).symm
  have hnat_eq : ys.map UInt64.toNat =
      (xs.mergeSort fun a b => decide (a ≤ b)).map UInt64.toNat := by
    refine (hperm_both.map UInt64.toNat).eq_of_pairwise
      (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_
    · exact List.pairwise_map.mpr (hys_sorted.imp fun h => UInt64.le_iff_toNat_le.mp h)
    · exact List.pairwise_map.mpr (hms_sorted.imp fun h => UInt64.le_iff_toNat_le.mp h)
  exact List.map_injective_iff.mpr (fun a b h =>
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)) hnat_eq

/-- Comparison count of `compSortUInt64M` is at most $N \lceil \log_2 N \rceil$, directly via
`Cslib.Algorithms.Lean.TimeM.mergeSort_time`. -/
theorem compSortUInt64M_time_le (xs : List UInt64) :
    (compSortUInt64M xs).time ≤ xs.length * Nat.clog 2 xs.length := by
  unfold compSortUInt64M
  rw [time_map]
  simpa using Cslib.Algorithms.Lean.TimeM.mergeSort_time (xs.map UInt64.toFin)

/-- `TimeM ℕ`-instrumented comparison sort on `(UInt64 × ℕ)` pairs backed by
`Cslib.Algorithms.Lean.TimeM.mergeSort` over `Fin (2 ^ 64) ×ₗ ℕ`. -/
def compSortPairsM (ps : List (UInt64 × ℕ)) : TimeM ℕ (List (UInt64 × ℕ)) :=
  (List.map fun q : Fin (2 ^ 64) ×ₗ ℕ => (UInt64.ofFin (ofLex q).1, (ofLex q).2)) <$>
    Cslib.Algorithms.Lean.TimeM.mergeSort (ps.map fun p => toLex (p.1.toFin, p.2))

/-- `compSortPairsM` permutes the input pair list. -/
theorem compSortPairsM_perm (ps : List (UInt64 × ℕ)) : ⟪compSortPairsM ps⟫.Perm ps := by
  unfold compSortPairsM
  rw [ret_map]
  have h1 := (Cslib.Algorithms.Lean.TimeM.mergeSort_perm
    (ps.map fun p => toLex (p.1.toFin, p.2))).map
    (fun q : Fin (2 ^ 64) ×ₗ ℕ => (UInt64.ofFin (ofLex q).1, (ofLex q).2))
  have h2 : ((ps.map fun p => toLex (p.1.toFin, p.2)).map
      fun q : Fin (2 ^ 64) ×ₗ ℕ => (UInt64.ofFin (ofLex q).1, (ofLex q).2)) = ps := by
    rw [List.map_map]
    simp [Function.comp_def]
  rwa [h2] at h1

/-- `compSortPairsM` orders pairs in non-decreasing key order. -/
theorem compSortPairsM_sorted (ps : List (UInt64 × ℕ)) :
    ⟪compSortPairsM ps⟫.Pairwise fun a b => a.1 ≤ b.1 := by
  unfold compSortPairsM
  rw [ret_map, List.pairwise_map]
  have h := Cslib.Algorithms.Lean.TimeM.mergeSort_sorted (ps.map fun p => toLex (p.1.toFin, p.2))
  refine h.imp fun {a b} hab => ?_
  rw [Prod.Lex.le_iff] at hab
  rw [← uint64_toFin_le_iff, uint64_toFin_ofFin, uint64_toFin_ofFin]
  rcases hab with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- On pair lists with duplicate-free keys (as in `TinyCount` and `densePairs`), `compSortPairsM`
returns the exact same list as `ps.mergeSort (fun a b => decide (a.1 ≤ b.1))`. -/
theorem ret_compSortPairsM_of_nodup {ps : List (UInt64 × ℕ)} (hnodup : (ps.map Prod.fst).Nodup) :
    ⟪compSortPairsM ps⟫ = ps.mergeSort fun a b => decide (a.1 ≤ b.1) := by
  set l1 := ⟪compSortPairsM ps⟫
  set l2 := ps.mergeSort fun a b => decide (a.1 ≤ b.1)
  have hperm : l1.Perm l2 := (compSortPairsM_perm ps).trans (List.mergeSort_perm ps _).symm
  have hs1 : l1.Pairwise fun a b => a.1 ≤ b.1 := compSortPairsM_sorted ps
  have hs2 : l2.Pairwise fun a b => a.1 ≤ b.1 := by
    have hp := List.pairwise_mergeSort (le := fun a b : UInt64 × ℕ => decide (a.1 ≤ b.1))
      (by intro a b c h1 h2
          exact decide_eq_true (UInt64.le_iff_toNat_le.mpr
            (Nat.le_trans (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h1))
              (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h2)))))
      (by intro a b
          rcases Nat.le_total a.1.toNat b.1.toNat with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (UInt64.le_iff_toNat_le.mpr h)))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr h))))
      ps
    exact hp.imp fun h => of_decide_eq_true h
  have hnodup1 : (l1.map Prod.fst).Nodup :=
    ((compSortPairsM_perm ps).map Prod.fst).nodup_iff.mpr hnodup
  have hkeys : l1.map Prod.fst = l2.map Prod.fst := by
    have hnat : (l1.map Prod.fst).map UInt64.toNat = (l2.map Prod.fst).map UInt64.toNat := by
      refine ((hperm.map Prod.fst).map UInt64.toNat).eq_of_pairwise
        (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_
      · rw [List.pairwise_map, List.pairwise_map]
        exact hs1.imp fun h => UInt64.le_iff_toNat_le.mp h
      · rw [List.pairwise_map, List.pairwise_map]
        exact hs2.imp fun h => UInt64.le_iff_toNat_le.mp h
    exact List.map_injective_iff.mpr (fun a b h =>
      UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)) hnat
  refine List.ext_getElem hperm.length_eq fun i h1 h2 => ?_
  have hfst : (l1[i]'h1).1 = (l2[i]'h2).1 := by
    have hk := congrArg (fun l => l[i]?) hkeys
    simpa [h1, h2] using hk
  have hmem2 : l2[i]'h2 ∈ l1 := hperm.mem_iff.mpr (List.getElem_mem h2)
  rcases List.mem_iff_getElem.mp hmem2 with ⟨j, hj, hj_eq⟩
  have hji_fin : (⟨j, by simpa using hj⟩ : Fin (l1.map Prod.fst).length) =
      ⟨i, by simpa using h1⟩ :=
    (List.nodup_iff_injective_getElem.mp hnodup1)
      (by simpa [List.getElem_map, hj_eq] using hfst.symm)
  have hji : j = i := congrArg Fin.val hji_fin
  subst hji
  exact hj_eq

/-- Comparison count of `compSortPairsM` is at most $K' \lceil \log_2 K' \rceil$, directly via
`Cslib.Algorithms.Lean.TimeM.mergeSort_time`. -/
theorem compSortPairsM_time_le (ps : List (UInt64 × ℕ)) :
    (compSortPairsM ps).time ≤ ps.length * Nat.clog 2 ps.length := by
  unfold compSortPairsM
  rw [time_map]
  simpa using Cslib.Algorithms.Lean.TimeM.mergeSort_time
    (ps.map fun p => toLex (p.1.toFin, p.2))

/-! ### Instrumented `TimeM ℕ` CAFS pipeline stages -/

/-- Instrumented early-exit monotonicity scan charging 1 step per adjacent comparison
(`main.tex:196, 205`). -/
def isMonotoneM : List UInt64 → TimeM ℕ Bool
  | [] => return true
  | [_] => return true
  | a :: b :: rest => do
    tick 1
    if decide (a ≤ b) then
      isMonotoneM (b :: rest)
    else
      return false

/-- `isMonotoneM` computes the exact same Boolean as `isMonotone`. -/
theorem ret_isMonotoneM (xs : List UInt64) : ⟪isMonotoneM xs⟫ = isMonotone xs := by
  induction xs with
  | nil => simp [isMonotoneM]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isMonotoneM]
    | cons b tail =>
      rw [isMonotone_cons_cons]
      unfold isMonotoneM
      by_cases hab : a ≤ b
      · simp [hab, ih]
      · simp [hab]

/-- Early-exit monotonicity scan pays at most $N$ comparisons (`main.tex:205`). -/
theorem isMonotoneM_time_le (xs : List UInt64) : (isMonotoneM xs).time ≤ xs.length := by
  induction xs with
  | nil => simp [isMonotoneM]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isMonotoneM]
    | cons b tail =>
      unfold isMonotoneM
      by_cases hab : a ≤ b
      · simp only [hab, decide_true, ↓reduceIte, time_bind, time_tick, List.length_cons] at ih ⊢
        omega
      · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, time_bind, time_tick,
          time_pure, List.length_cons]
        omega

/-- Instrumented Chao1 pre-pass charging $\min(N, 1024)$ sample probes plus $4096$ `FreqSet`
counter reads (`main.tex:205, 290`). -/
def chao1M (xs : List UInt64) : TimeM ℕ Chao1Result := do
  tick (min xs.length chao1SampleSize + freqSetSlots)
  return chao1Estimate xs

/-- `chao1M` returns `chao1Estimate xs`. -/
@[simp]
theorem ret_chao1M (xs : List UInt64) : ⟪chao1M xs⟫ = chao1Estimate xs := by
  simp [chao1M]

/-- Chao1 pre-pass cost is $O(s)$ independent of $N$: at most $1024 + 4096 = 5120$ steps
(`main.tex:205, 290`). -/
theorem chao1M_time_le (xs : List UInt64) : (chao1M xs).time ≤ 5120 := by
  unfold chao1M
  simp only [time_bind, time_tick, time_pure, add_zero]
  have h : min xs.length chao1SampleSize ≤ 1024 := min_le_right _ _
  change min xs.length 1024 + 4096 ≤ 5120
  omega

/-- Instrumented `TinyCount` branch charging `sampleKeys.length * N` branchless counter updates,
plus on verification success (`∑ c_j = N`) comparison sort of the pairs and `N` emit stores
(`\label{eq:Ttiny}`, `main.tex:351, 426`). -/
def tinyCountM (xs sampleKeys : List UInt64) : TimeM ℕ (Option (List UInt64)) := do
  tick (sampleKeys.length * xs.length)
  let pairs := sampleKeys.map fun k => (k, xs.count k)
  if (pairs.map Prod.snd).sum = xs.length then
    let sortedPairs ← compSortPairsM pairs
    tick xs.length
    return some (emitPairs sortedPairs)
  else
    return none

/-- For duplicate-free `sampleKeys`, `tinyCountM` agrees identically with `tinyCount`. -/
theorem ret_tinyCountM {xs sampleKeys : List UInt64} (hnodup : sampleKeys.Nodup) :
    ⟪tinyCountM xs sampleKeys⟫ = tinyCount xs sampleKeys := by
  unfold tinyCountM
  dsimp only
  simp only [ret_bind]
  by_cases hsum : ((sampleKeys.map fun k => (k, xs.count k)).map Prod.snd).sum = xs.length
  · rw [tinyCount_of_sum_eq hsum]
    simp only [hsum, ↓reduceIte, ret_bind, ret_pure]
    have hnodup_p : ((sampleKeys.map fun k => (k, xs.count k)).map Prod.fst).Nodup := by
      simpa [List.map_map, Function.comp_def] using hnodup
    rw [ret_compSortPairsM_of_nodup hnodup_p]
  · rw [tinyCount_of_sum_ne hsum]
    simp only [hsum, ↓reduceIte, ret_pure]

/-- Branch-wise time bound for `TinyCount` (`\label{eq:Ttiny}`, `main.tex:426`): when at most
8 keys are tracked (`sampleKeys.length ≤ 8`), total work is at most $9 N + 24 = O(N)$. -/
theorem tinyCountM_time_le {xs sampleKeys : List UInt64} (h8 : sampleKeys.length ≤ 8) :
    (tinyCountM xs sampleKeys).time ≤ 9 * xs.length + 24 := by
  unfold tinyCountM
  simp only [time_bind, time_tick]
  have hmul : sampleKeys.length * xs.length ≤ 8 * xs.length := Nat.mul_le_mul_right _ h8
  by_cases hsum : ((sampleKeys.map fun k => (k, xs.count k)).map Prod.snd).sum = xs.length
  · simp only [hsum, ↓reduceIte, time_bind, time_tick, time_pure, add_zero]
    have hsort := compSortPairsM_time_le (sampleKeys.map fun k => (k, xs.count k))
    rw [List.length_map] at hsort
    have hclog : Nat.clog 2 sampleKeys.length ≤ 3 :=
      (Nat.clog_mono_right 2 h8).trans (by decide)
    have h24 : sampleKeys.length * Nat.clog 2 sampleKeys.length ≤ 24 := by
      calc
        sampleKeys.length * Nat.clog 2 sampleKeys.length ≤ 8 * 3 := Nat.mul_le_mul h8 hclog
        _ = 24 := by norm_num
    omega
  · simp only [hsum, ↓reduceIte, time_pure, add_zero]
    omega

/-- Instrumented RLE + SIMD hash-count hot loop charging $N$ RLE scan steps, `(rleEncode xs).length`
bucket updates, and `st.spill.length` spill appends (`main.tex:205, 353`). -/
def runMainLoopM {logM : ℕ} (hlog : logM ≤ 64) (xs : List UInt64) :
    TimeM ℕ (MainLoopState logM) := do
  let st := runMainLoop hlog xs
  tick (xs.length + (rleEncode xs).length + st.spill.length)
  return st

/-- `runMainLoopM` returns `runMainLoop hlog xs`. -/
@[simp]
theorem ret_runMainLoopM {logM : ℕ} (hlog : logM ≤ 64) (xs : List UInt64) :
    ⟪runMainLoopM hlog xs⟫ = runMainLoop hlog xs := by
  simp [runMainLoopM]

private theorem runMainLoop_spill_length_le {logM : ℕ} (hlog : logM ≤ 64) (xs : List UInt64) :
    (runMainLoop hlog xs).spill.length ≤ xs.length := by
  have hinv := runMainLoop_invariant hlog xs
  set st := runMainLoop hlog xs
  have hsum : ∑ k ∈ st.spill.toFinset, st.spill.count k ≤ ∑ k ∈ xs.toFinset, xs.count k := by
    have hsub : st.spill.toFinset ⊆ xs.toFinset := by
      intro k hk
      have hpos : 0 < st.spill.count k := List.count_pos_iff.mpr (List.mem_toFinset.mp hk)
      have hcons := hinv.freq_conserved k
      rw [pairFreq_rleEncode] at hcons
      exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
    calc
      ∑ k ∈ st.spill.toFinset, st.spill.count k
        ≤ ∑ k ∈ st.spill.toFinset, xs.count k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hcons := hinv.freq_conserved k
          rw [pairFreq_rleEncode] at hcons
          omega
      _ ≤ ∑ k ∈ xs.toFinset, xs.count k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  rwa [List.sum_toFinset_count_eq_length, List.sum_toFinset_count_eq_length] at hsum

/-- The main RLE hash-count hot loop runs in $O(N)$ time (at most $3 N$ steps). -/
theorem runMainLoopM_time_le {logM : ℕ} (hlog : logM ≤ 64) (xs : List UInt64) :
    (runMainLoopM hlog xs).time ≤ 3 * xs.length := by
  unfold runMainLoopM
  simp only [time_bind, time_tick, time_pure, add_zero]
  have hrle := rleEncode_length_le xs
  have hsp := runMainLoop_spill_length_le hlog xs
  omega

/-- Instrumented Algorithm 4 (`\label{alg:reconstruct}`): spill guard fallback, spill sort & fold,
bucket collection (`2 ^ logM`), hybrid comparison / 8-pass LSD byte radix pair sort, and `N`
`emitPairs` stores. -/
def reconstructM {logM : ℕ} (xs : List UInt64) (st : MainLoopState logM) :
    TimeM ℕ (List UInt64) := do
  if st.spill.length > xs.length / 2 then
    compSortUInt64M xs
  else
    let _sortedSpill ← compSortUInt64M st.spill
    tick (st.spill.length + 2 ^ logM)
    let dp := densePairs st
    let sortedPairs ←
      if dp.length < 256 then
        compSortPairsM dp
      else
        radixSortPairsM dp
    tick xs.length
    return emitPairs sortedPairs

/-- Under the main-loop invariant, `reconstructM` computes the exact same list as `reconstruct`. -/
theorem ret_reconstructM {logM : ℕ} {hlog : logM ≤ 64} {xs : List UInt64}
    {st : MainLoopState logM} (hinv : st.Invariant hlog (rleEncode xs)) :
    ⟪reconstructM xs st⟫ = reconstruct xs st := by
  unfold reconstructM
  by_cases hguard : st.spill.length > xs.length / 2
  · rw [reconstruct_of_spill_gt hguard]
    simp only [hguard, ↓reduceIte, ret_compSortUInt64M]
  · simp only [hguard, ↓reduceIte, ret_bind]
    have hnodup := (densePairs_spec hinv).1
    by_cases hsmall : (densePairs st).length < 256
    · rw [reconstruct_of_comp (by omega) hsmall]
      simp only [hsmall, ↓reduceIte, ret_bind, ret_pure, ret_compSortPairsM_of_nodup hnodup]
    · rw [reconstruct_of_radix (by omega) (by omega)]
      simp only [hsmall, ↓reduceIte, ret_bind, ret_pure, ret_radixSortPairsM]

/-- Instrumented main CAFS path combining `runMainLoopM` and `reconstructM`. -/
def cafsMainPathM (xs : List UInt64) (kHat : ℕ) : TimeM ℕ (List UInt64) := do
  let st ← runMainLoopM (tableLogM_le_64 kHat xs.length bucketCap64) xs
  reconstructM xs st

/-- `cafsMainPathM` agrees identically with `cafsMainPath`. -/
theorem ret_cafsMainPathM (xs : List UInt64) (kHat : ℕ) :
    ⟪cafsMainPathM xs kHat⟫ = cafsMainPath xs kHat := by
  unfold cafsMainPathM
  rw [cafsMainPath_eq_reconstruct, ret_bind, ret_runMainLoopM]
  exact ret_reconstructM (runMainLoop_invariant (tableLogM_le_64 kHat xs.length bucketCap64) xs)

/-- Literal cost-model decomposition (`\label{eq:tnk}`, `main.tex:163`): when the spill safety
guard does not fire, total main-path cost decomposes identically as
$T_{\mathrm{count}}(N) + T_{\mathrm{sort}}(K) + T_{\mathrm{emit}}(N)$. -/
theorem cafsMainPathM_cost_decomposition (xs : List UInt64) (kHat : ℕ)
    (hguard : (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
      xs.length / 2) :
    let hlog := tableLogM_le_64 kHat xs.length bucketCap64
    let st := runMainLoop hlog xs
    let dp := densePairs st
    let tCount := (runMainLoopM hlog xs).time + (compSortUInt64M st.spill).time +
      st.spill.length + tableSize kHat xs.length bucketCap64
    let tSort := if dp.length < 256 then (compSortPairsM dp).time else (radixSortPairsM dp).time
    let tEmit := xs.length
    (cafsMainPathM xs kHat).time = tCount + tSort + tEmit := by
  dsimp only
  unfold cafsMainPathM reconstructM
  have hnot : ¬ (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length >
      xs.length / 2 := by omega
  simp only [time_bind, ret_runMainLoopM, hnot, ↓reduceIte, time_tick]
  rw [tableSize_eq_two_pow]
  by_cases hsmall :
      (densePairs (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs)).length < 256
  · simp only [hsmall, ↓reduceIte, time_bind, time_tick, time_pure, add_zero]
    omega
  · simp only [hsmall, ↓reduceIte, time_bind, time_tick, time_pure, add_zero]
    omega

/-- Branch-wise time complexity of the main CAFS path with comparison pair sort ($K < 256$,
`\label{eq:Tmain}`, `main.tex:205, 427`): for $N \ge 2048$ and spill size $S \le N / 2$,
$T_{\mathrm{main}} \le 6 N + S \lceil \log_2 S \rceil + K \lceil \log_2 K \rceil$. -/
theorem cafsMainPathM_comp_time_le {xs : List UInt64} (hN : 2048 ≤ xs.length) (kHat : ℕ)
    (hguard : (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
      xs.length / 2)
    (hK : cardinality xs < 256) :
    let S := (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length
    let K := cardinality xs
    (cafsMainPathM xs kHat).time ≤ 6 * xs.length + S * Nat.clog 2 S + K * Nat.clog 2 K := by
  dsimp only
  rw [cafsMainPathM_cost_decomposition xs kHat hguard]
  set hlog := tableLogM_le_64 kHat xs.length bucketCap64
  set st := runMainLoop hlog xs
  have hinv := runMainLoop_invariant hlog xs
  have hdp_len : (densePairs st).length = cardinality xs := (densePairs_spec hinv).2.2
  have hsmall : (densePairs st).length < 256 := by rwa [hdp_len]
  simp only [hsmall, ↓reduceIte]
  have hloop := runMainLoopM_time_le hlog xs
  have hsp_sort := compSortUInt64M_time_le st.spill
  have hM := tableSize_lt_half_N (kHat := kHat) hN
  have hdp_sort := compSortPairsM_time_le (densePairs st)
  rw [hdp_len] at hdp_sort
  omega

/-- Zero-spill specialization of `\label{eq:Tmain}` (`main.tex:427`): when `spill = []`,
$T_{\mathrm{main}}(N, K) \le 6 N + K \lceil \log_2 K \rceil = O(N) + O(K \log K)$. -/
theorem cafsMainPathM_comp_time_le_of_no_spill {xs : List UInt64} (hN : 2048 ≤ xs.length)
    (kHat : ℕ)
    (hsp : (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill = [])
    (hK : cardinality xs < 256) :
    (cafsMainPathM xs kHat).time ≤
      6 * xs.length + cardinality xs * Nat.clog 2 (cardinality xs) := by
  have hguard : (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
      xs.length / 2 := by simp [hsp]
  have h := cafsMainPathM_comp_time_le hN kHat hguard hK
  simpa [hsp] using h

/-- Branch-wise time complexity of the main CAFS path with the 8-pass LSD byte radix tail
($K \ge 256$, `\label{eq:Tmainradix}`, `main.tex:205, 428`): for $N \ge 2048$ and $S \le N / 2$,
$T_{\mathrm{main+radix}} \le 6 N + S \lceil \log_2 S \rceil + 8 K + 2048$. -/
theorem cafsMainPathM_radix_time_le {xs : List UInt64} (hN : 2048 ≤ xs.length) (kHat : ℕ)
    (hguard : (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
      xs.length / 2)
    (hK : 256 ≤ cardinality xs) :
    let S := (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length
    let K := cardinality xs
    (cafsMainPathM xs kHat).time ≤ 6 * xs.length + S * Nat.clog 2 S + 8 * K + 2048 := by
  dsimp only
  rw [cafsMainPathM_cost_decomposition xs kHat hguard]
  set hlog := tableLogM_le_64 kHat xs.length bucketCap64
  set st := runMainLoop hlog xs
  have hinv := runMainLoop_invariant hlog xs
  have hdp_len : (densePairs st).length = cardinality xs := (densePairs_spec hinv).2.2
  have hnot_small : ¬ (densePairs st).length < 256 := by omega
  simp only [hnot_small, ↓reduceIte]
  have hloop := runMainLoopM_time_le hlog xs
  have hsp_sort := compSortUInt64M_time_le st.spill
  have hM := tableSize_lt_half_N (kHat := kHat) hN
  have hradix := radixSortPairsM_time (densePairs st)
  rw [hdp_len] at hradix
  omega

/-- Zero-spill specialization of `\label{eq:Tmainradix}` (`main.tex:428`): when `spill = []`,
$T_{\mathrm{main+radix}}(N, K) \le 6 N + 8 K + 2048 = O(N) + O(8 K)$. -/
theorem cafsMainPathM_radix_time_le_of_no_spill {xs : List UInt64} (hN : 2048 ≤ xs.length)
    (kHat : ℕ)
    (hsp : (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill = [])
    (hK : 256 ≤ cardinality xs) :
    (cafsMainPathM xs kHat).time ≤ 6 * xs.length + 8 * cardinality xs + 2048 := by
  have hguard : (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
      xs.length / 2 := by simp [hsp]
  have h := cafsMainPathM_radix_time_le hN kHat hguard hK
  simpa [hsp] using h

/-- Worst-case bound on `cafsMainPathM` regardless of spill size or estimate `kHat`
(capturing the spill safety guard in Algorithm 4 lines 2–4, `main.tex:380, 387-389`):
for $N \ge 2048$, total work is unconditionally $O(N \log N)$. -/
theorem cafsMainPathM_worst_case_time_le {xs : List UInt64} (hN : 2048 ≤ xs.length) (kHat : ℕ) :
    (cafsMainPathM xs kHat).time ≤
      14 * xs.length + 2 * (xs.length * Nat.clog 2 xs.length) + 2048 := by
  by_cases hguard :
      (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length > xs.length / 2
  · unfold cafsMainPathM reconstructM
    simp only [time_bind, ret_runMainLoopM, hguard, ↓reduceIte]
    have hloop := runMainLoopM_time_le (tableLogM_le_64 kHat xs.length bucketCap64) xs
    have hsort := compSortUInt64M_time_le xs
    omega
  · have hguard' :
        (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
          xs.length / 2 := by omega
    have hS_le :
        (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
          xs.length := by omega
    have hS_nlogn :
        (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length *
          Nat.clog 2
            (runMainLoop (tableLogM_le_64 kHat xs.length bucketCap64) xs).spill.length ≤
        xs.length * Nat.clog 2 xs.length :=
      Nat.mul_le_mul hS_le (Nat.clog_mono_right 2 hS_le)
    have hK_le : cardinality xs ≤ xs.length := cardinality_le_length xs
    have hK_nlogn : cardinality xs * Nat.clog 2 (cardinality xs) ≤
        xs.length * Nat.clog 2 xs.length :=
      Nat.mul_le_mul hK_le (Nat.clog_mono_right 2 hK_le)
    by_cases hK : cardinality xs < 256
    · have h := cafsMainPathM_comp_time_le hN kHat hguard' hK
      dsimp only at h
      omega
    · have h := cafsMainPathM_radix_time_le hN kHat hguard' (by omega)
      dsimp only at h
      omega

/-- Instrumented full CAFS dispatcher (`\label{alg:dispatcher}`) in
`Cslib.Algorithms.Lean.TimeM`. -/
def cafsSortM (xs : List UInt64) : TimeM ℕ (List UInt64) := do
  let mono ← isMonotoneM xs
  if mono then
    return xs
  else if xs.length < 2048 then
    compSortUInt64M xs
  else
    let est ← chao1M xs
    if est.kHat ≤ 8 ∧ est.u ≤ 8 then
      let tc ← tinyCountM xs est.sampleKeys
      match tc with
      | some out => return out
      | none => cafsMainPathM xs est.kHat
    else if est.kHat * 2 > xs.length then
      compSortUInt64M xs
    else
      cafsMainPathM xs est.kHat

/-- Exact functional equivalence between the instrumented `cafsSortM` and `cafsSort`. -/
theorem ret_cafsSortM (xs : List UInt64) : ⟪cafsSortM xs⟫ = cafsSort xs := by
  unfold cafsSortM
  simp only [ret_bind, ret_isMonotoneM]
  by_cases hmono : isMonotone xs = true
  · rw [cafsSort_of_isMonotone hmono]
    simp [hmono]
  · have hmono_f : isMonotone xs = false := Bool.eq_false_iff.mpr hmono
    simp only [hmono_f, Bool.false_eq_true, ↓reduceIte]
    by_cases hsmall : xs.length < 2048
    · rw [cafsSort_of_small hmono_f hsmall]
      simp only [hsmall, ↓reduceIte, ret_compSortUInt64M]
    · simp only [hsmall, ↓reduceIte, ret_bind, ret_chao1M]
      by_cases htiny : (chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8
      · rw [cafsSort_of_tiny hmono_f (by omega) htiny]
        simp only [htiny.1, htiny.2, and_self, ↓reduceIte, ret_bind,
          ret_tinyCountM (chao1Estimate_sampleKeys_nodup xs)]
        cases tinyCount xs (chao1Estimate xs).sampleKeys with
        | none => exact ret_cafsMainPathM xs (chao1Estimate xs).kHat
        | some out => simp
      · simp only [htiny, ↓reduceIte]
        by_cases hhi : (chao1Estimate xs).kHat * 2 > xs.length
        · rw [cafsSort_of_high_entropy hmono_f (by omega) htiny hhi]
          simp only [hhi, ↓reduceIte, ret_compSortUInt64M]
        · rw [cafsSort_of_main hmono_f (by omega) htiny (by omega)]
          simp only [hhi, ↓reduceIte, ret_cafsMainPathM]

/-- Instrumented CAFS is functionally correct (`IsSorted` and permutation of `xs`). -/
theorem cafsSortM_correct (xs : List UInt64) :
    ⟪cafsSortM xs⟫.Pairwise (· ≤ ·) ∧ ⟪cafsSortM xs⟫.Perm xs := by
  rw [ret_cafsSortM]
  exact cafsSort_correct xs

/-- Monotone early-exit complexity (`main.tex:205`): already-sorted inputs pay at most $N$ steps. -/
theorem cafsSortM_monotone_time_le {xs : List UInt64} (hm : xs.Pairwise (· ≤ ·)) :
    (cafsSortM xs).time ≤ xs.length := by
  unfold cafsSortM
  have htrue : isMonotone xs = true := (isMonotone_iff xs).mpr hm
  simp only [time_bind, ret_isMonotoneM, htrue, ↓reduceIte, time_pure, add_zero]
  exact isMonotoneM_time_le xs

/-- High-entropy fallback complexity (`\label{eq:Tfb}`, `main.tex:429`): when $\hat{K} \cdot 2 > N$
(with $N \ge 2048$), `cafsSortM` pays $O(s) + O(N \log N)$ steps. -/
theorem cafsSortM_fallback_time_le {xs : List UInt64} (hN : 2048 ≤ xs.length)
    (hnot_mono : ¬ xs.Pairwise (· ≤ ·))
    (hhi : (chao1Estimate xs).kHat * 2 > xs.length) :
    (cafsSortM xs).time ≤ 5120 + xs.length + xs.length * Nat.clog 2 xs.length := by
  unfold cafsSortM
  have hmono_f : isMonotone xs = false :=
    Bool.eq_false_iff.mpr fun ht => hnot_mono ((isMonotone_iff xs).mp ht)
  have hnot_small : ¬ xs.length < 2048 := by omega
  have hnot_tiny : ¬ ((chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8) := by omega
  simp only [time_bind, ret_isMonotoneM, hmono_f, Bool.false_eq_true, ↓reduceIte, hnot_small,
    ret_chao1M, hnot_tiny, hhi]
  have hm := isMonotoneM_time_le xs
  have hc := chao1M_time_le xs
  have hs := compSortUInt64M_time_le xs
  omega

/-- Unconditional worst-case time complexity of CAFS across ALL inputs and ALL branches
(early exit, small-$N$ fallback, TinyCount, TinyCount fallback to main, high-entropy fallback,
and spill safety guard): $O(N \log N)$. -/
theorem cafsSortM_worst_case_time_le (xs : List UInt64) :
    (cafsSortM xs).time ≤ 24 * xs.length + 2 * (xs.length * Nat.clog 2 xs.length) + 7200 := by
  unfold cafsSortM
  simp only [time_bind, ret_isMonotoneM]
  have hm := isMonotoneM_time_le xs
  by_cases hmono : isMonotone xs = true
  · simp only [hmono, ↓reduceIte, time_pure, add_zero]
    omega
  · simp only [hmono, Bool.false_eq_true, ↓reduceIte]
    by_cases hsmall : xs.length < 2048
    · simp only [hsmall, ↓reduceIte]
      have hs := compSortUInt64M_time_le xs
      omega
    · have hN : 2048 ≤ xs.length := by omega
      simp only [hsmall, ↓reduceIte, time_bind, ret_chao1M]
      have hc := chao1M_time_le xs
      by_cases htiny : (chao1Estimate xs).kHat ≤ 8 ∧ (chao1Estimate xs).u ≤ 8
      · simp only [htiny.1, htiny.2, and_self, ↓reduceIte, time_bind]
        have hlen8 : (chao1Estimate xs).sampleKeys.length ≤ 8 := by
          rw [chao1Estimate_sampleKeys_length]
          exact htiny.2
        have htc := tinyCountM_time_le (xs := xs) hlen8
        cases hres : ⟪tinyCountM xs (chao1Estimate xs).sampleKeys⟫ with
        | none =>
          dsimp only
          have hmain := cafsMainPathM_worst_case_time_le hN (chao1Estimate xs).kHat
          omega
        | some out =>
          simp only [time_pure, add_zero]
          omega
      · simp only [htiny, ↓reduceIte]
        by_cases hhi : (chao1Estimate xs).kHat * 2 > xs.length
        · simp only [hhi, ↓reduceIte]
          have hs := compSortUInt64M_time_le xs
          omega
        · simp only [hhi, ↓reduceIte]
          have hmain := cafsMainPathM_worst_case_time_le hN (chao1Estimate xs).kHat
          omega

/-! ### Memory footprint and spill safety guard bounds (`main.tex:380, 431`) -/

/-- Bucket-table memory footprint $64 M$ bytes (`main.tex:431`). -/
@[expose] def bucketTableBytes (kHat N : ℕ) : ℕ :=
  tableSize kHat N bucketCap64 * cacheLineBytes

/-- Definitional equation for `bucketTableBytes`. -/
theorem bucketTableBytes_eq (kHat N : ℕ) :
    bucketTableBytes kHat N = tableSize kHat N bucketCap64 * cacheLineBytes := rfl

/-- For $N \ge 2048$, the bucket table uses at most $32 N$ bytes ($64 M$ with $M \le N / 2$). -/
theorem bucketTableBytes_le {kHat N : ℕ} (hN : 2048 ≤ N) :
    bucketTableBytes kHat N ≤ 32 * N := by
  unfold bucketTableBytes
  have hM := tableSize_lt_half_N (kHat := kHat) hN
  change tableSize kHat N bucketCap64 * 64 ≤ 32 * N
  omega

/-! ### Non-degenerate concrete witnesses -/

/-- Non-degenerate small-array witness verifying key `0`, duplicate handling, and exact sorting
output on `[42, 0, 7, 0, 42, 1]`. -/
theorem cafsSort_witness_small_unsorted :
    cafsSort [42, 0, 7, 0, 42, 1] = [0, 0, 1, 7, 42, 42] := by
  have hc := cafsSort_correct [42, 0, 7, 0, 42, 1]
  have htarget_sorted : ([0, 0, 1, 7, 42, 42] : List UInt64).Pairwise (· ≤ ·) := by decide
  have htarget_perm : ([0, 0, 1, 7, 42, 42] : List UInt64).Perm [42, 0, 7, 0, 42, 1] := by
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    by_cases h0 : (0 : UInt64) = a <;> by_cases h1 : (1 : UInt64) = a <;>
      by_cases h7 : (7 : UInt64) = a <;> by_cases h42 : (42 : UInt64) = a <;> simp_all
  have hperm := hc.2.trans htarget_perm.symm
  have hnat : (cafsSort [42, 0, 7, 0, 42, 1]).map UInt64.toNat =
      ([0, 0, 1, 7, 42, 42] : List UInt64).map UInt64.toNat := by
    refine (hperm.map UInt64.toNat).eq_of_pairwise
      (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_
    · exact List.pairwise_map.mpr (hc.1.imp fun h => UInt64.le_iff_toNat_le.mp h)
    · exact List.pairwise_map.mpr (htarget_sorted.imp fun h => UInt64.le_iff_toNat_le.mp h)
  exact List.map_injective_iff.mpr (fun a b h =>
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)) hnat

/-- Non-degenerate monotone early-exit witness: `[1, 3, 3, 9]` is unchanged and finishes in at most
4 comparison steps. -/
theorem cafsSortM_witness_monotone :
    ⟪cafsSortM [1, 3, 3, 9]⟫ = [1, 3, 3, 9] ∧ (cafsSortM [1, 3, 3, 9]).time ≤ 4 := by
  have hm : ([1, 3, 3, 9] : List UInt64).Pairwise (· ≤ ·) := by decide
  refine ⟨?_, cafsSortM_monotone_time_le hm⟩
  rw [ret_cafsSortM]
  exact cafsSort_of_isMonotone ((isMonotone_iff _).mpr hm)

/-- Non-degenerate 2048-element main-path witness: `underestimatedArray` satisfies all hypotheses
of `cafsMainPathM_comp_time_le_of_no_spill` ($N = 2048$, $K = 10 < 256$, zero spills), achieves
strictly sub-$N \log N$ step count $\le 6 \cdot 2048 + 10 \cdot 4 = 12328$, and produces a sorted
permutation. -/
theorem cafsMainPathM_witness_2048 :
    let xs := underestimatedArray
    let est := chao1Estimate xs
    ⟪cafsMainPathM xs est.kHat⟫.Pairwise (· ≤ ·) ∧
    ⟪cafsMainPathM xs est.kHat⟫.Perm xs ∧
    (cafsMainPathM xs est.kHat).time ≤ 12328 := by
  dsimp only
  obtain ⟨hlen, _, _, _, _, hfold, hdp, _⟩ := densePairs_exceeds_kHat_add_spill_counterexample
  set xs := underestimatedArray
  set est := chao1Estimate xs
  set st := runMainLoop (tableLogM_le_64 est.kHat xs.length bucketCap64) xs
  have hinv := runMainLoop_invariant (tableLogM_le_64 est.kHat xs.length bucketCap64) xs
  have hcard : cardinality xs = 10 := by
    rw [← (densePairs_spec hinv).2.2]
    exact hdp
  have hsp : st.spill = [] := by
    by_contra hne
    have hpos : 0 < st.spill.length := List.length_pos_iff.mpr hne
    have hmem : ∃ x, x ∈ st.spill := List.exists_mem_of_ne_nil st.spill hne
    rcases hmem with ⟨x, hx⟩
    have hcnt : 0 < pairFreq (foldSpill st.spill) x := by
      rw [pairFreq_foldSpill]
      exact List.count_pos_iff.mpr hx
    have hnil : foldSpill st.spill = [] := List.eq_nil_of_length_eq_zero hfold
    rw [hnil, pairFreq_nil] at hcnt
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [ret_cafsMainPathM]
    exact (cafsMainPath_correct xs est.kHat).1
  · rw [ret_cafsMainPathM]
    exact (cafsMainPath_correct xs est.kHat).2
  · have hb := cafsMainPathM_comp_time_le_of_no_spill (by omega) est.kHat hsp (by omega)
    rw [hlen, hcard] at hb
    have hc10 : Nat.clog 2 10 = 4 := by decide
    rw [hc10] at hb
    omega

end Papers.arxiv_2605_25040
