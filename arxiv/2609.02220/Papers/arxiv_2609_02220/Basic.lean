module

/-
Source paper attribution (adapted work):
Title: Recurrences for permutations with long increasing subsequences
Authors / Creators: Manuel Kauers, Chen Wang
Source: arXiv:2609.02220v1 (submitted 2026-09-02, updated 2026-09-03),
https://arxiv.org/abs/2609.02220v1
Copyright © 2026 Manuel Kauers, Chen Wang (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
This work is provided without warranties (disclaimer of warranties, Section 5 of CC BY 4.0).
Adapted work: AI-generated Lean 4 formalization modified and adapted from the source preprint.
No endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import Mathlib.Data.List.Sort
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Longest Increasing Subsequences, RSK Partition Counts, and Rim-Hook Space

This module sets up the combinatorial objects, representation-theoretic partition sums, and
inner-product space operators used to formalize Kauers and Wang, *Recurrences for permutations with
long increasing subsequences* (`arXiv:2609.02220v1`, submitted 2026-09-02, updated 2026-09-03):

1. **Longest increasing subsequence statistics**:
   - `PermLIS.lis` defines $\mathrm{LIS}(\sigma)$ on `Equiv.Perm (Fin n)` directly as the
     maximum length of a strictly increasing sublist of the one-line word `List.ofFn σ`, and
     `PermLIS.lis_eq_rowLen_rsk` identifies it with the first row length of the RSK shape via
     Schensted's theorem.
   - `PermLIS.lisCount` ($a_{n,k}$ with the convention $a_{n,k} = 0$ for $k < 1$ or $k > n$),
     `PermLIS.lisRawCount` ($\#\{\sigma \in S_n \mid \mathrm{LIS}(\sigma) = k\}$, differing from
     `lisCount` only at $(0, 0)$), `PermLIS.lisGeCount` ($b_{n,k}$), `PermLIS.lisLeCount` (the
     cumulative count $\#\{\sigma \in S_n \mid \mathrm{LIS}(\sigma) \le k\}$), and `PermLIS.uCount`
     ($u_k(n) = \sum_{i=1}^k a_{n,i}$).
2. **RSK partition formula (Eq. (4)) and small-value checks**:
   - `PermLIS.consFirstRow` prepends a first row `k` to a partition `ν ⊢ m` with `ν₁ ≤ k`.
   - `PermLIS.lisCount_eq_sum_standardCount_sq` and `PermLIS.lisCount_eq_sum_consFirstRow_sq`
     prove $a_{n,k} = \sum_{\lambda \vdash n,\, \lambda_1 = k} (f^\lambda)^2 =
     \sum_{\nu \vdash n-k,\, \nu_1 \le k} (f^{(k, \nu)})^2$.
   - `PermLIS.lisCount_diag`, `PermLIS.lisCount_subdiag`, and `PermLIS.lisCount_seven_six` verify
     $a_{n,n} = 1$, $a_{n+1, n} = n^2$ ($n \ge 1$), and $a_{7,6} = 36$.
3. **Partition space $P_m$, rim-hook operators, $R_N$, and $W_{l,m}$**:
   - `PermLIS.PartitionSpace` ($P_m := \mathrm{EuclideanSpace}\ \mathbb{R}\ m.\mathrm{Partition}$),
     orthonormal basis `PermLIS.partBasis`, basis vectors `PermLIS.partVec` ($x_\lambda$).
   - `PermLIS.rimAddOp` ($U_s : P_m \to P_{m+s}$), `PermLIS.rimRemOp` ($D_s : P_{m+s} \to P_m$),
     and domain-guarded `PermLIS.rimRemoval` ($P_m \to P_{m-s}$).
   - `PermLIS.regElem` ($R_N$), `PermLIS.longRowElem` ($W_{l,m}$), and
     `PermLIS.lisCount_eq_norm_sq_longRowElem` ($a_{n,k} = \|W_{k, n-k}\|^2$, Eq. (5)).

## Main declarations

* `PermLIS.lis`, `PermLIS.lis_eq_rowLen_rsk`
* `PermLIS.lisCount`, `PermLIS.lisRawCount`, `PermLIS.lisGeCount`, `PermLIS.lisLeCount`,
  `PermLIS.uCount`
* `PermLIS.consFirstRow`, `PermLIS.partitionFirstRowEquiv`,
  `PermLIS.lisCount_eq_sum_standardCount_sq`, `PermLIS.lisCount_eq_sum_consFirstRow_sq`,
  `PermLIS.lisCount_diag`, `PermLIS.lisCount_subdiag`, `PermLIS.lisCount_seven_six`
* `PermLIS.PartitionSpace`, `PermLIS.partBasis`, `PermLIS.partVec`, `PermLIS.rimAddOp`,
  `PermLIS.rimRemOp`, `PermLIS.rimRemoval`, `PermLIS.regElem`, `PermLIS.longRowElem`,
  `PermLIS.lisCount_eq_norm_sq_longRowElem`

## Source correspondence

* Section 1 (`main.tex:40-55, 108, 456`) and Section 2 (`main.tex:139`):
  `PermLIS.lis`, `PermLIS.lisCount`, `PermLIS.lisGeCount`, `PermLIS.uCount`,
  `PermLIS.lisCount_diag`, `PermLIS.lisCount_subdiag`, `PermLIS.lisCount_seven_six`.
* Section 3 (Eq. (4), Eq. (5), `main.tex:213-269`):
  `PermLIS.lisCount_eq_sum_standardCount_sq`, `PermLIS.lisCount_eq_sum_consFirstRow_sq`,
  `PermLIS.PartitionSpace`, `PermLIS.rimAddOp`, `PermLIS.rimRemOp`, `PermLIS.rimRemoval`,
  `PermLIS.regElem`, `PermLIS.longRowElem`, `PermLIS.lisCount_eq_norm_sq_longRowElem`.

-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_02220.PermLIS

/-! ### Longest Increasing Subsequence of a Permutation -/

private lemma le_foldr_max_length_iff {α : Type*} (l : List (List α)) (k : ℕ) :
    k ≤ l.foldr (fun s m ↦ max s.length m) 0 ↔ k = 0 ∨ ∃ s ∈ l, k ≤ s.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, le_sup_iff, List.mem_cons, ih]
    constructor
    · rintro (ha | rfl | ⟨s, hs, hks⟩)
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Or.inr hs, hks⟩
    · rintro (rfl | ⟨s, rfl | hs, hks⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hks
      · exact Or.inr (Or.inr ⟨s, hs, hks⟩)

/-- The length $\mathrm{LIS}(\sigma)$ of the longest strictly increasing subsequence of a
permutation $\sigma \in S_n$, computed from the one-line word `List.ofFn σ`. -/
def lis {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((List.ofFn σ).sublists.filter fun s ↦ decide s.SortedLT).foldr (fun s m ↦ max s.length m) 0

/-- Defining equation for `Papers.arxiv_2609_02220.PermLIS.lis`. -/
theorem lis_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    lis σ = ((List.ofFn σ).sublists.filter fun s ↦ decide s.SortedLT).foldr
      (fun s m ↦ max s.length m) 0 := (rfl)

/-- A natural number `k` is at most `lis σ` if and only if `List.ofFn σ` contains a strictly
increasing sublist of length `k`. -/
theorem le_lis_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    k ≤ lis σ ↔ ∃ s, List.Sublist s (List.ofFn σ) ∧ s.SortedLT ∧ s.length = k := by
  rw [lis_def, le_foldr_max_length_iff]
  constructor
  · rintro (rfl | ⟨s, hs, hlen⟩)
    · exact ⟨[], List.nil_sublist _, List.sortedLT_nil, rfl⟩
    · simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hs
      refine ⟨s.take k, (List.take_sublist k s).trans hs.1, ?_, ?_⟩
      · exact (hs.2.pairwise.sublist (List.take_sublist k s)).sortedLT
      · simp [hlen]
  · rintro ⟨s, hs, hsort, rfl⟩
    refine Or.inr ⟨s, ?_, le_rfl⟩
    simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq]
    exact ⟨hs, hsort⟩

/-- Schensted's theorem: `lis σ` equals the first row length of the RSK shape of `σ`. -/
theorem lis_eq_rowLen_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    lis σ = (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 := by
  apply Nat.le_antisymm
  · have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
    obtain ⟨s, hs, hsort, hlen⟩ := (le_lis_iff σ (lis σ)).mp le_rfl
    have h1 := (TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      (List.ofFn σ) hnodup (lis σ)).mp ⟨s, hs, hsort, hlen⟩
    have hrow := Equiv.Perm.rowLens_ofPartition_rsk_apply σ
    rw [← YoungDiagram.getD_rowLens, hrow]
    cases h : (TauCeti.robinsonSchensted (List.ofFn σ)).1 with
    | nil => simp [h] at h1; omega
    | cons r rs => simpa [h] using h1
  · have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
    rw [le_lis_iff]
    refine (TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      (List.ofFn σ) hnodup _).mpr ?_
    have hrow := Equiv.Perm.rowLens_ofPartition_rsk_apply σ
    rw [← YoungDiagram.getD_rowLens, hrow]
    cases h : (TauCeti.robinsonSchensted (List.ofFn σ)).1 <;> simp

/-- Every permutation of `Fin n` has `lis σ ≤ n`. -/
theorem lis_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : lis σ ≤ n := by
  obtain ⟨s, hs, _, hslen⟩ := (le_lis_iff σ (lis σ)).mp le_rfl
  simpa [hslen] using hs.length_le

/-- Every permutation of a nonempty `Fin n` (`1 ≤ n`) has `1 ≤ lis σ`. -/
theorem one_le_lis {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : 1 ≤ lis σ := by
  rw [le_lis_iff]
  refine ⟨[σ ⟨0, hn⟩], ?_, ?_, rfl⟩
  · have hmem : σ ⟨0, hn⟩ ∈ List.ofFn σ := List.mem_ofFn.mpr ⟨⟨0, hn⟩, rfl⟩
    exact List.singleton_sublist.mpr hmem
  · exact List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _)

/-- The unique permutation of `Fin 0` has `lis σ = 0`. -/
@[simp]
theorem lis_zero (σ : Equiv.Perm (Fin 0)) : lis σ = 0 :=
  Nat.eq_zero_of_le_zero (lis_le σ)

/-! ### Partition First-Row Prepension -/

/-- Prepend a part `k ≥ 1` as the first row of a partition `ν` of `m` satisfying
`(YoungDiagram.ofPartition ν).rowLen 0 ≤ k`, producing a partition of `m + k`. -/
def consFirstRow {m : ℕ} (k : ℕ) (ν : m.Partition) (hk : 1 ≤ k)
    (hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ k) : (m + k).Partition where
  parts := k ::ₘ ν.parts
  parts_pos := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | hmem
    · exact hk
    · exact ν.parts_pos hmem
  parts_sum := by
    simp [ν.parts_sum, Nat.add_comm]

/-- Defining equation for the parts of `PermLIS.consFirstRow`. -/
@[simp]
theorem consFirstRow_parts {m : ℕ} (k : ℕ) (ν : m.Partition) (hk : 1 ≤ k)
    (hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ k) :
    (consFirstRow k ν hk hrow).parts = k ::ₘ ν.parts := (rfl)

private theorem le_of_mem_parts_of_rowLen_zero_le {m : ℕ} {ν : m.Partition} {k x : ℕ}
    (hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ k) (hx : x ∈ ν.parts) : x ≤ k := by
  have hx' : x ∈ ν.parts.sort (· ≥ ·) := (Multiset.mem_sort (· ≥ ·)).mpr hx
  cases h : ν.parts.sort (· ≥ ·) with
  | nil => simp [h] at hx'
  | cons a t =>
    have h0 : (YoungDiagram.ofPartition ν).rowLen 0 = a := by
      rw [YoungDiagram.rowLen_ofPartition, h]; rfl
    rw [h] at hx'
    rcases List.mem_cons.mp hx' with rfl | hxt
    · omega
    · have hpair : (a :: t).Pairwise (· ≥ ·) := h ▸ ν.parts.pairwise_sort (· ≥ ·)
      exact ((List.pairwise_cons.mp hpair).1 x hxt).trans (by omega)

/-- The sorted decreasing parts of `consFirstRow k ν hk hrow` prepend `k` to those of `ν`. -/
theorem sort_consFirstRow_parts {m : ℕ} (k : ℕ) (ν : m.Partition) (hk : 1 ≤ k)
    (hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ k) :
    (consFirstRow k ν hk hrow).parts.sort (· ≥ ·) = k :: ν.parts.sort (· ≥ ·) := by
  rw [consFirstRow_parts]
  exact Multiset.sort_cons _ _ _ fun x hx ↦ le_of_mem_parts_of_rowLen_zero_le hrow hx

/-- The Young diagram of `consFirstRow k ν hk hrow` has first row length `k` and shifted lower
rows matching `ν`. -/
theorem rowLen_ofPartition_consFirstRow_zero {m : ℕ} (k : ℕ) (ν : m.Partition) (hk : 1 ≤ k)
    (hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ k) :
    (YoungDiagram.ofPartition (consFirstRow k ν hk hrow)).rowLen 0 = k := by
  rw [YoungDiagram.rowLen_ofPartition, sort_consFirstRow_parts]
  rfl

/-- Row `i + 1` of `YoungDiagram.ofPartition (consFirstRow k ν hk hrow)` equals row `i` of
`YoungDiagram.ofPartition ν`. -/
theorem rowLen_ofPartition_consFirstRow_succ {m : ℕ} (k : ℕ) (ν : m.Partition) (hk : 1 ≤ k)
    (hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ k) (i : ℕ) :
    (YoungDiagram.ofPartition (consFirstRow k ν hk hrow)).rowLen (i + 1) =
      (YoungDiagram.ofPartition ν).rowLen i := by
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, sort_consFirstRow_parts]
  rfl

/-- `consFirstRow` is injective on `ν`. -/
theorem consFirstRow_injective {m k : ℕ} (hk : 1 ≤ k) :
    Function.Injective fun ν : {ν : m.Partition // (YoungDiagram.ofPartition ν).rowLen 0 ≤ k} ↦
      consFirstRow k ν.1 hk ν.2 := by
  rintro ⟨ν₁, h₁⟩ ⟨ν₂, h₂⟩ h
  have hp := congrArg Nat.Partition.parts h
  rw [consFirstRow_parts, consFirstRow_parts] at hp
  exact Subtype.ext (Nat.Partition.ext ((Multiset.cons_inj_right k).mp hp))

/-- Equivalence between partitions of `m + k` with first row `k ≥ 1` and partitions of `m` with
first row at most `k`. -/
noncomputable def partitionFirstRowEquiv (m k : ℕ) (hk : 1 ≤ k) :
    {lam : (m + k).Partition // (YoungDiagram.ofPartition lam).rowLen 0 = k} ≃
      {ν : m.Partition // (YoungDiagram.ofPartition ν).rowLen 0 ≤ k} :=
  Equiv.symm <| Equiv.ofBijective
    (fun ν ↦ ⟨consFirstRow k ν.1 hk ν.2, rowLen_ofPartition_consFirstRow_zero k ν.1 hk ν.2⟩)
    ⟨fun _ _ h ↦ consFirstRow_injective hk (congrArg Subtype.val h), fun ⟨lam, hlam⟩ ↦ by
      have hk_mem : k ∈ lam.parts := by
        have h0 : k ∈ lam.parts.sort (· ≥ ·) := by
          rw [YoungDiagram.rowLen_ofPartition] at hlam
          cases hs : lam.parts.sort (· ≥ ·) with
          | nil =>
            rw [hs] at hlam
            have h0' : (0 : ℕ) = k := by simpa using hlam
            omega
          | cons a t =>
            have ha : a = k := by simpa [hs] using hlam
            subst ha
            exact List.mem_cons_self
        exact (Multiset.mem_sort (· ≥ ·)).mp h0
      let ν : m.Partition :=
        { parts := lam.parts.erase k
          parts_pos := fun {a} ha ↦ lam.parts_pos (Multiset.mem_of_mem_erase ha)
          parts_sum := by
            have hs := congrArg Multiset.sum (Multiset.cons_erase hk_mem)
            rw [Multiset.sum_cons, lam.parts_sum] at hs
            omega }
      have hν_row : (YoungDiagram.ofPartition ν).rowLen 0 ≤ k := by
        rw [YoungDiagram.rowLen_ofPartition]
        cases hs : ν.parts.sort (· ≥ ·) with
        | nil => simp
        | cons a t =>
          have ha_mem : a ∈ ν.parts := (Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; simp)
          have ha_lam : a ∈ lam.parts := Multiset.mem_of_mem_erase ha_mem
          have ha_sort : a ∈ lam.parts.sort (· ≥ ·) := (Multiset.mem_sort (· ≥ ·)).mpr ha_lam
          have hpair : (lam.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := lam.parts.pairwise_sort (· ≥ ·)
          cases hs2 : lam.parts.sort (· ≥ ·) with
          | nil => simp [hs2] at ha_sort
          | cons b t2 =>
            have hb : b = k := by
              rw [YoungDiagram.rowLen_ofPartition, hs2] at hlam
              simpa using hlam
            rw [hs2] at ha_sort hpair
            have hab : a ≤ b := by
              rcases List.mem_cons.mp ha_sort with rfl | hat2
              · exact le_rfl
              · exact (List.pairwise_cons.mp hpair).1 a hat2
            simpa [List.getD] using hab.trans hb.le
      refine ⟨⟨ν, hν_row⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
      simp only [consFirstRow_parts]
      exact Multiset.cons_erase hk_mem⟩

@[simp]
theorem partitionFirstRowEquiv_symm_apply {m k : ℕ} (hk : 1 ≤ k)
    (ν : {ν : m.Partition // (YoungDiagram.ofPartition ν).rowLen 0 ≤ k}) :
    ((partitionFirstRowEquiv m k hk).symm ν).1 = consFirstRow k ν.1 hk ν.2 := (rfl)

/-- Applying `partitionFirstRowEquiv m k hk` erases one copy of `k` from `lam.parts`. -/
@[simp]
theorem parts_partitionFirstRowEquiv_apply {m k : ℕ} (hk : 1 ≤ k)
    (lam : {lam : (m + k).Partition // (YoungDiagram.ofPartition lam).rowLen 0 = k}) :
    ((partitionFirstRowEquiv m k hk lam).1).parts = lam.1.parts.erase k := by
  have h := congrArg (fun z : {μ : (m + k).Partition // _} ↦ z.1.parts)
    ((partitionFirstRowEquiv m k hk).symm_apply_apply lam)
  rw [partitionFirstRowEquiv_symm_apply, consFirstRow_parts] at h
  exact (Multiset.erase_cons_head k _).symm.trans (congrArg (Multiset.erase · k) h)

/-! ### Permutation Counts, Partition Space, and Rim-Hook Operators -/

open YoungDiagram

/-- The count $a_{n,k} = \#\{\sigma \in S_n \mid \mathrm{LIS}(\sigma) = k\}$, using the convention
$a_{n,k} = 0$ when $k < 1$ (and automatically $0$ when $k > n$). -/
def lisCount (n : ℕ) (k : ℤ) : ℕ :=
  if 1 ≤ k then Fintype.card {σ : Equiv.Perm (Fin n) // (lis σ : ℤ) = k} else 0

/-- Defining equation for `PermLIS.lisCount`. -/
theorem lisCount_def (n : ℕ) (k : ℤ) :
    lisCount n k =
      if 1 ≤ k then Fintype.card {σ : Equiv.Perm (Fin n) // (lis σ : ℤ) = k} else 0 := (rfl)

/-- For `k < 1`, `lisCount n k = 0`. -/
@[simp]
theorem lisCount_eq_zero_of_lt_one (n : ℕ) {k : ℤ} (hk : k < 1) : lisCount n k = 0 := by
  rw [lisCount_def, ite_eq_right (not_le.mpr hk)]

/-- For `k > n`, `lisCount n k = 0`. -/
theorem lisCount_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : lisCount n k = 0 := by
  rw [lisCount_def]
  split_ifs with hk1
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨σ, hσ⟩ ↦ by
      have hle : (lis σ : ℤ) ≤ n := Int.ofNat_le.mpr (lis_le σ)
      omega⟩
  · rfl

/-- The unadjusted count $\#\{\sigma \in S_n \mid \mathrm{LIS}(\sigma) = k\}$ for natural numbers
`n, k : ℕ`. This agrees with `lisCount n k` whenever `1 ≤ k`, and equals `1` at `(0, 0)`. -/
def lisRawCount (n k : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // lis σ = k}

/-- Defining equation for `PermLIS.lisRawCount`. -/
theorem lisRawCount_def (n k : ℕ) :
    lisRawCount n k = Fintype.card {σ : Equiv.Perm (Fin n) // lis σ = k} := (rfl)

/-- For `1 ≤ k`, `lisCount n k` equals `lisRawCount n k`. -/
theorem lisCount_eq_lisRawCount (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    lisCount n k = lisRawCount n k := by
  rw [lisCount_def, ite_eq_left (by omega), lisRawCount_def]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ by simp)

/-- At `(0, 0)`, `lisRawCount 0 0 = 1` whereas `lisCount 0 0 = 0`. -/
@[simp]
theorem lisRawCount_zero_zero : lisRawCount 0 0 = 1 := by
  rw [lisRawCount_def, Fintype.card_eq_one_iff]
  exact ⟨⟨1, lis_zero 1⟩, fun ⟨σ, _⟩ ↦ Subtype.ext (Subsingleton.elim σ 1)⟩

/-- The cumulative count $b_{n,k} = \#\{\sigma \in S_n \mid \mathrm{LIS}(\sigma) \ge k\}$. -/
def lisGeCount (n k : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // k ≤ lis σ}

/-- Defining equation for `PermLIS.lisGeCount`. -/
theorem lisGeCount_def (n k : ℕ) :
    lisGeCount n k = Fintype.card {σ : Equiv.Perm (Fin n) // k ≤ lis σ} := (rfl)

/-- For `1 ≤ k`, `lisGeCount n k` equals `∑ i ∈ Finset.Icc k n, lisCount n i`. -/
theorem lisGeCount_eq_sum_lisCount (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    lisGeCount n k = ∑ i ∈ Finset.Icc k n, lisCount n i := by
  classical
  rw [lisGeCount_def, Fintype.card_subtype]
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ k ≤ lis σ) =
      (Finset.Icc k n).biUnion fun i ↦ Finset.univ.filter fun σ ↦ lis σ = i := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨lis σ, ⟨h, lis_le σ⟩, rfl⟩, fun ⟨i, ⟨hi, _⟩, hσ⟩ ↦ hσ ▸ hi⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := hk.trans (Finset.mem_Icc.mp hi).1
    rw [lisCount_eq_lisRawCount n hi1, lisRawCount_def, Fintype.card_subtype]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)

/-- At `n = 0, k = 0`, `lisGeCount 0 0 = 1`. -/
@[simp]
theorem lisGeCount_zero_zero : lisGeCount 0 0 = 1 := by
  rw [lisGeCount_def, Fintype.card_eq_one_iff]
  exact ⟨⟨1, Nat.zero_le _⟩, fun ⟨σ, _⟩ ↦ Subtype.ext (Subsingleton.elim σ 1)⟩

/-- For `n ≥ 1`, `lisGeCount n 0 = n !`. -/
theorem lisGeCount_zero (n : ℕ) : lisGeCount n 0 = n.factorial := by
  rw [lisGeCount_def]
  have h : Fintype.card {σ : Equiv.Perm (Fin n) // 0 ≤ lis σ} =
      Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Nat.zero_le _)
  rw [h, Fintype.card_perm, Fintype.card_fin]

/-- For `k ≥ 1`, `lisGeCount n k = lisCount n k + lisGeCount n (k + 1)`. -/
theorem lisGeCount_sub_succ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    lisGeCount n k = lisCount n k + lisGeCount n (k + 1) := by
  by_cases hkn : k ≤ n
  · rw [lisGeCount_eq_sum_lisCount n hk, lisGeCount_eq_sum_lisCount n (by omega),
      show Finset.Icc k n = insert k (Finset.Icc (k + 1) n) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
  · have hkn1 : n < k := Nat.lt_of_not_ge hkn
    rw [lisGeCount_eq_sum_lisCount n hk, lisGeCount_eq_sum_lisCount n (by omega),
      Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      lisCount_eq_zero_of_lt (by exact_mod_cast hkn1)]
    rfl

/-- The cumulative count $\#\{\sigma \in S_n \mid \mathrm{LIS}(\sigma) \le k\}$ of permutations of
`Fin n` whose longest increasing subsequence has length at most `k`. -/
def lisLeCount (n k : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // lis σ ≤ k}

/-- Defining equation for `PermLIS.lisLeCount`. -/
theorem lisLeCount_def (n k : ℕ) :
    lisLeCount n k = Fintype.card {σ : Equiv.Perm (Fin n) // lis σ ≤ k} := (rfl)

/-- At `n = 0`, `lisLeCount 0 k = 1` for every `k`. -/
@[simp]
theorem lisLeCount_zero (k : ℕ) : lisLeCount 0 k = 1 := by
  rw [lisLeCount_def, Fintype.card_eq_one_iff]
  exact ⟨⟨1, Nat.zero_le _⟩, fun ⟨σ, _⟩ ↦ Subtype.ext (Subsingleton.elim σ 1)⟩

/-- The partial row sum $u_k(n) := \sum_{i=1}^k a_{n,i}$. -/
def uCount (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 k, lisCount n i

/-- Defining equation for `PermLIS.uCount`. -/
theorem uCount_def (k n : ℕ) :
    uCount k n = ∑ i ∈ Finset.Icc 1 k, lisCount n i := (rfl)

/-- For `n ≥ 1`, `uCount k n` equals `lisLeCount n k`. (At `n = 0`, `uCount k 0 = 0 ≠ 1 =
lisLeCount 0 k`.) -/
theorem uCount_eq_lisLeCount {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : uCount k n = lisLeCount n k := by
  classical
  rw [uCount_def, lisLeCount_def, Fintype.card_subtype]
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ lis σ ≤ k) =
      (Finset.Icc 1 k).biUnion fun i ↦ Finset.univ.filter fun σ ↦ lis σ = i := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨lis σ, ⟨one_le_lis hn σ, h⟩, rfl⟩, fun ⟨i, ⟨_, hi⟩, hσ⟩ ↦ hσ ▸ hi⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lisCount_eq_lisRawCount n (Finset.mem_Icc.mp hi).1, lisRawCount_def, Fintype.card_subtype]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)

/-- For all `n, k : ℕ`, `lisLeCount n k = (if n = 0 then 1 else 0) + uCount k n`. -/
theorem lisLeCount_eq_lisRawCount_zero_add (n k : ℕ) :
    lisLeCount n k = (if n = 0 then 1 else 0) + uCount k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : uCount k 0 = 0 := by
      rw [uCount_def]
      exact Finset.sum_eq_zero fun i hi ↦
        lisCount_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hi).1; omega)
    simp [hzero]
  · simp [Nat.ne_of_gt hn, uCount_eq_lisLeCount hn]

/-! ### RSK Partition Formula -/

private theorem card_rsk_fst_eq (n : ℕ) (mu : n.Partition) :
    Fintype.card {σ : Equiv.Perm (Fin n) // (TauCeti.rsk n σ).1 = mu} =
      TauCeti.standardCount (ofPartition mu) ^ 2 := by
  classical
  let e1 : {σ : Equiv.Perm (Fin n) // (TauCeti.rsk n σ).1 = mu} ≃
      {x : Σ ν : n.Partition, TauCeti.StandardYoungTableau (ofPartition ν) ×
        TauCeti.StandardYoungTableau (ofPartition ν) // x.1 = mu} :=
    Equiv.subtypeEquiv (TauCeti.rsk n) (fun _ ↦ Iff.rfl)
  let e2 : {x : Σ ν : n.Partition, TauCeti.StandardYoungTableau (ofPartition ν) ×
      TauCeti.StandardYoungTableau (ofPartition ν) // x.1 = mu} ≃
      TauCeti.StandardYoungTableau (ofPartition mu) ×
        TauCeti.StandardYoungTableau (ofPartition mu) :=
    { toFun := fun x ↦ x.2 ▸ x.1.2
      invFun := fun pq ↦ ⟨⟨mu, pq⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by dsimp only at h; subst h; rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_prod, ← TauCeti.standardCount_def, sq]

/-- Robinson–Schensted partition sum for `lisRawCount`:
`# {σ ∈ S_n | LIS(σ) = k} = ∑_{λ ⊢ n, λ₁ = k} (f^λ)²`. -/
theorem lisRawCount_eq_sum_standardCount_sq (n k : ℕ) :
    lisRawCount n k =
      ∑ lam : n.Partition with (ofPartition lam).rowLen 0 = k,
        TauCeti.standardCount (ofPartition lam) ^ 2 := by
  classical
  rw [lisRawCount_def, Fintype.card_subtype]
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ lis σ = k) =
      (Finset.univ.filter fun lam : n.Partition ↦ (ofPartition lam).rowLen 0 = k).biUnion
        fun lam ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (TauCeti.rsk n σ).1 = lam := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      lis_eq_rowLen_rsk]
    exact ⟨fun h ↦ ⟨(TauCeti.rsk n σ).1, h, rfl⟩, fun ⟨lam, hlam, hr⟩ ↦ hr ▸ hlam⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simpa only [Fintype.card_subtype] using card_rsk_fst_eq n lam
  · intro lam₁ _ lam₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Robinson–Schensted partition sum for `lisCount` (`k ≥ 1`):
`a_{n,k} = ∑_{λ ⊢ n, λ₁ = k} (f^λ)²`. -/
theorem lisCount_eq_sum_standardCount_sq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    lisCount n k =
      ∑ lam : n.Partition with (ofPartition lam).rowLen 0 = k,
        TauCeti.standardCount (ofPartition lam) ^ 2 := by
  rw [lisCount_eq_lisRawCount n hk, lisRawCount_eq_sum_standardCount_sq]

/-- First-row stripped Robinson–Schensted sum: for `1 ≤ k ≤ n`,
`a_{n,k} = ∑_{ν ⊢ n - k, ν₁ ≤ k} (f^{(k, ν)})²`. -/
theorem lisCount_eq_sum_consFirstRow_sq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    lisCount n k =
      ∑ ν : {ν : (n - k).Partition // (ofPartition ν).rowLen 0 ≤ k},
        TauCeti.standardCount
          (ofPartition (consFirstRow k ν.1 hk ν.2)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel, lisCount_eq_sum_standardCount_sq (m + k) hk,
    ← Finset.sum_coe_sort (Finset.univ.filter fun lam : (m + k).Partition ↦
      (ofPartition lam).rowLen 0 = k) (fun lam ↦ TauCeti.standardCount (ofPartition lam) ^ 2)]
  refine Fintype.sum_equiv ((Equiv.subtypeEquivRight fun lam ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]).trans
    (partitionFirstRowEquiv m k hk)) _ _ fun lam ↦ ?_
  congr 2
  exact congrArg (fun z : {μ : (m + k).Partition // _} ↦ ofPartition z.1)
    ((partitionFirstRowEquiv m k hk).symm_apply_apply
      ⟨lam.1, (Finset.mem_filter.mp lam.2).2⟩).symm

/-- For every `n ≥ 1`, `a_{n,n} = 1`. -/
@[simp]
theorem lisCount_diag {n : ℕ} (hn : 1 ≤ n) : lisCount n n = 1 := by
  rw [lisCount_eq_sum_consFirstRow_sq hn le_rfl, Nat.sub_self]
  let ν₀ : {ν : (0 : ℕ).Partition // (ofPartition ν).rowLen 0 ≤ n} := ⟨default, by simp⟩
  rw [Finset.sum_eq_single ν₀ (fun ν _ hne ↦ absurd (Subtype.ext (Subsingleton.elim _ _)) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hcol : (ofPartition (consFirstRow n ν₀.1 hn ν₀.2)).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, consFirstRow_parts]
    simp
  rw [TauCeti.standardCount_eq_one_of_colLen_le_one hcol, one_pow]

/-- For every `n ≥ 1`, `a_{n+1, n} = n²`. -/
theorem lisCount_subdiag {n : ℕ} (hn : 1 ≤ n) : lisCount (n + 1) n = n ^ 2 := by
  rw [lisCount_eq_sum_consFirstRow_sq hn (Nat.le_succ n)]
  have hsub_n : n + 1 - n = 1 := by omega
  have hlam1 : ∀ lam : (n + 1 - n).Partition, lam.parts = {1} := fun lam ↦ by
    have hle : lam.parts.card ≤ 1 := by simpa [hsub_n] using Nat.Partition.card_parts_le lam
    have hne : lam.parts ≠ 0 := fun h0 ↦ by
      have hs := lam.parts_sum
      rw [h0, Multiset.sum_zero] at hs
      omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (Nat.le_antisymm hle (Multiset.card_pos.mpr hne))
    have hs := lam.parts_sum
    rw [ha, Multiset.sum_singleton] at hs
    rw [ha, hs, hsub_n]
  let p1 : (n + 1 - n).Partition := Nat.Partition.ofSums (n + 1 - n) {1} (by simp [hsub_n])
  have hle : (ofPartition p1).rowLen 0 ≤ n := by
    rw [YoungDiagram.rowLen_ofPartition, hlam1 p1]
    simpa using hn
  let ν₀ : {ν : (n + 1 - n).Partition // (ofPartition ν).rowLen 0 ≤ n} := ⟨p1, hle⟩
  rw [Finset.sum_eq_single ν₀ (fun ν _ hne ↦
    absurd (Subtype.ext (Nat.Partition.ext ((hlam1 ν.1).trans (hlam1 p1).symm))) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hdiag : ofPartition (consFirstRow n ν₀.1 hn ν₀.2) =
      ofPartition (TauCeti.Nat.Partition.singletonSecondRow (n - 1)) := by
    apply YoungDiagram.rowLen_injective
    ext i
    rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
      sort_consFirstRow_parts, show ν₀.1 = p1 from rfl, hlam1 p1,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, Multiset.sort_singleton]
  rw [hdiag, ← TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule_singletonSecondRow]
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub]

/-- Exact value $a_{7,6} = 36$ (OEIS A047874). -/
theorem lisCount_seven_six : lisCount 7 6 = 36 := by
  simpa using lisCount_subdiag (n := 6) (by decide)

/-! ### Partition Space `P_m`, Rim-Hook Operators, `R_N`, and `W_{l, m}` -/

/-- The real inner product space $P_m = \mathrm{span}\{x_\lambda \mid \lambda \vdash m\}$. -/
abbrev PartitionSpace (m : ℕ) : Type :=
  EuclideanSpace ℝ m.Partition

/-- The canonical orthonormal basis $\{x_\lambda\}_{\lambda \vdash m}$ of $P_m$. -/
noncomputable def partBasis (m : ℕ) : OrthonormalBasis m.Partition ℝ (PartitionSpace m) :=
  EuclideanSpace.basisFun m.Partition ℝ

/-- Defining equation for `PermLIS.partBasis`. -/
theorem partBasis_def (m : ℕ) : partBasis m = EuclideanSpace.basisFun m.Partition ℝ := (rfl)

/-- Basis vector $x_\lambda \in P_m$ associated with a partition $\lambda \vdash m$. -/
noncomputable def partVec {m : ℕ} (lam : m.Partition) : PartitionSpace m :=
  partBasis m lam

/-- Defining equation for `PermLIS.partVec`. -/
theorem partVec_def {m : ℕ} (lam : m.Partition) : partVec lam = partBasis m lam := (rfl)

/-- The inner product of basis vectors `x_λ` and `x_μ` in `P_m` is `1` if `λ = μ` and `0`
otherwise. -/
theorem inner_partVec_partVec {m : ℕ} (lam mu : m.Partition) :
    ⟪partVec lam, partVec mu⟫ = if lam = mu then (1 : ℝ) else 0 := by
  classical
  rw [partVec_def, partVec_def]
  exact (partBasis m).inner_eq_ite lam mu

/-- Inner product with `partVec lam` extracts the `lam`-coordinate. -/
theorem inner_partVec_left {m : ℕ} (lam : m.Partition) (x : PartitionSpace m) :
    ⟪partVec lam, x⟫ = x lam :=
  EuclideanSpace.basisFun_inner m.Partition ℝ x lam

/-- Inner product with `partVec lam` on the right extracts the `lam`-coordinate. -/
theorem inner_partVec_right {m : ℕ} (x : PartitionSpace m) (lam : m.Partition) :
    ⟪x, partVec lam⟫ = x lam :=
  EuclideanSpace.inner_basisFun_real m.Partition x lam

/-- Norm squared of a vector in `P_m` as the sum of squared basis coordinates. -/
theorem norm_sq_eq_sum_inner_sq {m : ℕ} (V : PartitionSpace m) :
    ‖V‖ ^ 2 = ∑ lam : m.Partition, ⟪partVec lam, V⟫ ^ 2 :=
  ((partBasis m).sum_sq_inner_right V).symm

/-- Linear expansion of `V : P_m` in the orthonormal basis `{x_λ}`. -/
theorem sum_inner_smul_partVec {m : ℕ} (V : PartitionSpace m) :
    ∑ lam : m.Partition, ⟪partVec lam, V⟫ • partVec lam = V :=
  (partBasis m).sum_repr' V

/-- The rim-hook addition operator $U_s : P_m \to P_{m+s}$. -/
noncomputable def rimAddOp (m s : ℕ) : PartitionSpace m →ₗ[ℝ] PartitionSpace (m + s) := by
  classical
  exact (partBasis m).toBasis.constr ℝ fun mu ↦
    ∑ lam : (m + s).Partition with (ofPartition lam).IsRimHook (ofPartition mu),
      (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) • partVec lam

/-- Action of `rimAddOp m s` on a basis vector `partVec mu`. -/
@[simp]
theorem rimAddOp_partVec (m s : ℕ) (mu : m.Partition) :
    rimAddOp m s (partVec mu) =
      let _ := Classical.propDecidable
      ∑ lam : (m + s).Partition with (ofPartition lam).IsRimHook (ofPartition mu),
        (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) • partVec lam := by
  classical
  simp [rimAddOp, partVec_def]

/-- The rim-hook removal operator $D_s : P_{m+s} \to P_m$. -/
noncomputable def rimRemOp (m s : ℕ) : PartitionSpace (m + s) →ₗ[ℝ] PartitionSpace m := by
  classical
  exact (partBasis (m + s)).toBasis.constr ℝ fun lam ↦
    ∑ mu : m.Partition with (ofPartition lam).IsRimHook (ofPartition mu),
      (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) • partVec mu

/-- Action of `rimRemOp m s` on a basis vector `partVec lam`. -/
@[simp]
theorem rimRemOp_partVec (m s : ℕ) (lam : (m + s).Partition) :
    rimRemOp m s (partVec lam) =
      let _ := Classical.propDecidable
      ∑ mu : m.Partition with (ofPartition lam).IsRimHook (ofPartition mu),
        (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) • partVec mu := by
  classical
  simp [rimRemOp, partVec_def]

/-- Inner product of `D_s x_λ` and `x_μ`. -/
theorem inner_rimRemOp_partVec (m s : ℕ) (lam : (m + s).Partition) (mu : m.Partition) :
    ⟪rimRemOp m s (partVec lam), partVec mu⟫ =
      let _ := Classical.propDecidable
      if (ofPartition lam).IsRimHook (ofPartition mu) then
        (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu)
      else 0 := by
  classical
  rw [rimRemOp_partVec, sum_inner]
  simp only [inner_smul_left, inner_partVec_partVec, RCLike.conj_to_real,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter, Finset.sum_eq_single mu]
  · simp
  · intro a _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ mu) h

/-- Inner product of `x_λ` and `U_s x_μ`. -/
theorem inner_rimAddOp_partVec (m s : ℕ) (lam : (m + s).Partition) (mu : m.Partition) :
    ⟪partVec lam, rimAddOp m s (partVec mu)⟫ =
      let _ := Classical.propDecidable
      if (ofPartition lam).IsRimHook (ofPartition mu) then
        (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu)
      else 0 := by
  classical
  rw [rimAddOp_partVec, inner_sum]
  simp only [inner_smul_right, inner_partVec_partVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter, Finset.sum_eq_single lam]
  · simp
  · intro a _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ lam) h

/-- **Adjointness of rim-hook operators**: `⟪D_s x, y⟫ = ⟪x, U_s y⟫` for all `x ∈ P_{m+s}`
and `y ∈ P_m`. -/
theorem inner_rimRemOp_eq_inner_rimAddOp (m s : ℕ)
    (x : PartitionSpace (m + s)) (y : PartitionSpace m) :
    ⟪rimRemOp m s x, y⟫ = ⟪x, rimAddOp m s y⟫ := by
  have hx : x = ∑ lam : (m + s).Partition, ⟪partVec lam, x⟫ • partVec lam :=
    (sum_inner_smul_partVec x).symm
  have hy : y = ∑ mu : m.Partition, ⟪partVec mu, y⟫ • partVec mu :=
    (sum_inner_smul_partVec y).symm
  calc ⟪rimRemOp m s x, y⟫
      = ⟪rimRemOp m s (∑ lam : (m + s).Partition, ⟪partVec lam, x⟫ • partVec lam),
          ∑ mu : m.Partition, ⟪partVec mu, y⟫ • partVec mu⟫ := by rw [← hx, ← hy]
    _ = ∑ lam : (m + s).Partition, ∑ mu : m.Partition,
          ⟪partVec lam, x⟫ * ⟪partVec mu, y⟫ * ⟪rimRemOp m s (partVec lam), partVec mu⟫ := by
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [map_smul, inner_sum]
        simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_assoc]
    _ = ∑ lam : (m + s).Partition, ∑ mu : m.Partition,
          ⟪partVec lam, x⟫ * ⟪partVec mu, y⟫ * ⟪partVec lam, rimAddOp m s (partVec mu)⟫ := by
        refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [inner_rimRemOp_partVec, inner_rimAddOp_partVec]
    _ = ⟪∑ lam : (m + s).Partition, ⟪partVec lam, x⟫ • partVec lam,
          rimAddOp m s (∑ mu : m.Partition, ⟪partVec mu, y⟫ • partVec mu)⟫ := by
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
    _ = ⟪x, rimAddOp m s y⟫ := by rw [← hx, ← hy]

/-- `D_s = U_s^*` as linear maps (`rimRemOp m s = (rimAddOp m s).adjoint`). -/
theorem rimRemOp_eq_adjoint (m s : ℕ) : rimRemOp m s = (rimAddOp m s).adjoint :=
  (LinearMap.eq_adjoint_iff (rimRemOp m s) (rimAddOp m s)).mpr
    (inner_rimRemOp_eq_inner_rimAddOp m s)

/-- `U_s = D_s^*` as linear maps (`rimAddOp m s = (rimRemOp m s).adjoint`). -/
theorem rimAddOp_eq_adjoint (m s : ℕ) : rimAddOp m s = (rimRemOp m s).adjoint := by
  rw [rimRemOp_eq_adjoint, LinearMap.adjoint_adjoint]

/-- Domain-guarded rim-hook removal operator $D_s : P_m \to P_{m-s}$, returning `0` if `s > m`. -/
noncomputable def rimRemoval (m s : ℕ) : PartitionSpace m →ₗ[ℝ] PartitionSpace (m - s) :=
  if h : s ≤ m then
    (rimRemOp (m - s) s).comp
      (((partBasis m).equiv (partBasis ((m - s) + s))
        (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel h).symm))).toLinearEquiv :
          PartitionSpace m →ₗ[ℝ] PartitionSpace ((m - s) + s))
  else 0

/-- When `s > m`, `rimRemoval m s = 0`. -/
@[simp]
theorem rimRemoval_eq_zero_of_lt {m s : ℕ} (h : m < s) : rimRemoval m s = 0 := by
  rw [rimRemoval, dite_eq_right (Nat.not_le.mpr h)]

/-- For `s ≤ m`, evaluating `rimRemoval m s V` applies `rimRemOp (m - s) s` after the partition
index cast `(m - s) + s = m`. -/
theorem rimRemoval_apply_le {m s : ℕ} (h : s ≤ m) (V : PartitionSpace m) :
    rimRemoval m s V = rimRemOp (m - s) s
      (((partBasis m).equiv (partBasis ((m - s) + s))
        (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel h).symm))) V) := by
  rw [rimRemoval, dite_eq_left h]
  rfl

/-- The coordinate `⟪partVec μ, rimRemoval m s V⟫` for `s ≤ m`. -/
theorem inner_partVec_rimRemoval {m s : ℕ} (h : s ≤ m) (V : PartitionSpace m)
    (mu : (m - s).Partition) :
    ⟪partVec mu, rimRemoval m s V⟫ =
      let _ := Classical.propDecidable
      ∑ lam : m.Partition with (ofPartition lam).IsRimHook (ofPartition mu),
        (-1 : ℝ) ^ (ofPartition lam).rimHookHeight (ofPartition mu) * ⟪partVec lam, V⟫ := by
  classical
  rw [rimRemoval, dite_eq_left h]
  have he (lam : m.Partition) :
      (((partBasis m).equiv (partBasis ((m - s) + s))
        (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel h).symm))).toLinearEquiv :
          PartitionSpace m →ₗ[ℝ] PartitionSpace ((m - s) + s)) (partVec lam) =
        partVec (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel h).symm) lam) :=
    (partBasis m).equiv_apply_basis _ _ lam
  conv_lhs => rw [← sum_inner_smul_partVec V]
  simp only [LinearMap.coe_comp, Function.comp_apply, map_sum, map_smul, he, inner_sum,
    inner_smul_right]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [← real_inner_comm (partVec mu), inner_rimRemOp_partVec]
  have hcast : ofPartition (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel h).symm) lam) =
      ofPartition lam := by
    apply YoungDiagram.rowLen_injective
    ext i
    rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
      TauCeti.parts_equivCast (Nat.sub_add_cancel h).symm]
  simp only [hcast]
  split_ifs with hrim
  · rw [mul_comm]
  · rw [mul_zero]

/-- Norm equality between `rimRemoval (m + s) s` and `rimRemOp m s`. -/
theorem norm_rimRemoval_add (m s : ℕ) (V : PartitionSpace (m + s)) :
    ‖rimRemoval (m + s) s V‖ = ‖rimRemOp m s V‖ := by
  classical
  have hnorm : ‖rimRemoval (m + s) s V‖ ^ 2 = ‖rimRemOp m s V‖ ^ 2 := by
    rw [norm_sq_eq_sum_inner_sq, norm_sq_eq_sum_inner_sq]
    have hcoord (mu : (m + s - s).Partition) :
        ⟪partVec mu, rimRemoval (m + s) s V⟫ =
          ⟪partVec (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel m s)) mu),
            rimRemOp m s V⟫ := by
      rw [inner_partVec_rimRemoval (Nat.le_add_left s m), Finset.sum_filter]
      conv_rhs => rw [← sum_inner_smul_partVec V, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [map_smul, inner_smul_right,
        ← real_inner_comm _ (rimRemOp m s (partVec lam)), inner_rimRemOp_partVec]
      have hcast : ofPartition (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel m s)) mu) =
          ofPartition mu := by
        apply YoungDiagram.rowLen_injective
        ext i
        rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
          TauCeti.parts_equivCast (Nat.add_sub_cancel m s)]
      simp only [hcast]
      split_ifs <;> ring
    simp_rw [hcoord]
    exact Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition (Nat.add_sub_cancel m s))) _ _
      fun _ ↦ rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm

/-- The regular representation element
$R_N = \sum_{\lambda \vdash N} f^\lambda x_\lambda \in P_N$. -/
noncomputable def regElem (N : ℕ) : PartitionSpace N :=
  ∑ lam : N.Partition, (TauCeti.standardCount (ofPartition lam) : ℝ) • partVec lam

/-- Defining equation for `PermLIS.regElem`. -/
theorem regElem_def (N : ℕ) :
    regElem N = ∑ lam : N.Partition, (TauCeti.standardCount (ofPartition lam) : ℝ) • partVec lam :=
  (rfl)

/-- Coordinate formula for `regElem N`. -/
@[simp]
theorem inner_partVec_regElem {N : ℕ} (lam : N.Partition) :
    ⟪partVec lam, regElem N⟫ = (TauCeti.standardCount (ofPartition lam) : ℝ) := by
  rw [regElem_def, inner_sum]
  simp only [inner_smul_right, inner_partVec_partVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The long-first-row element
$W_{l, m} = \sum_{\lambda \vdash m,\, \lambda_1 \le l} f^{(l, \lambda)} x_\lambda \in P_m$.
For $l = 0$, only $m = 0$ has $\lambda_1 \le 0$ and $(0, \emptyset) = \emptyset$ has $f = 1$,
while $W_{0, m} = 0$ for $m \ge 1$. -/
noncomputable def longRowElem (l m : ℕ) : PartitionSpace m := by
  classical
  exact if hl : 1 ≤ l then
    ∑ lam ∈ (Finset.univ.filter fun lam : m.Partition ↦ (ofPartition lam).rowLen 0 ≤ l).attach,
      (TauCeti.standardCount (ofPartition (consFirstRow l lam.1 hl
        (Finset.mem_filter.mp lam.2).2)) : ℝ) • partVec lam.1
  else if hm : m = 0 then
    partVec (Equiv.cast (congrArg Nat.Partition hm.symm) (default : (0 : ℕ).Partition))
  else 0

/-- Coordinate formula for `longRowElem l m` when `1 ≤ l`. -/
theorem inner_partVec_longRowElem {l m : ℕ} (hl : 1 ≤ l) (lam : m.Partition) :
    ⟪partVec lam, longRowElem l m⟫ =
      if h : (ofPartition lam).rowLen 0 ≤ l then
        (TauCeti.standardCount (ofPartition (consFirstRow l lam hl h)) : ℝ)
      else 0 := by
  classical
  rw [longRowElem, dite_eq_left hl, inner_sum]
  simp only [inner_smul_right, inner_partVec_partVec, mul_ite, mul_one, mul_zero]
  split_ifs with hrow
  · have hmem : lam ∈ Finset.univ.filter fun mu : m.Partition ↦ (ofPartition mu).rowLen 0 ≤ l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ lam, hrow⟩
    rw [Finset.sum_eq_single ⟨lam, hmem⟩]
    · simp
    · intro mu _ hne
      have : lam ≠ mu.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_attach _ ⟨lam, hmem⟩) h
  · rw [Finset.sum_eq_zero]
    intro mu _
    have hne : lam ≠ mu.1 := fun h ↦ hrow (h ▸ (Finset.mem_filter.mp mu.2).2)
    simp [hne]

/-- When `l = 0` and `1 ≤ m`, `longRowElem 0 m = 0`. -/
@[simp]
theorem longRowElem_zero_of_pos {m : ℕ} (hm : 1 ≤ m) : longRowElem 0 m = 0 := by
  rw [longRowElem, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Squared norm representation of `lisCount`: for `1 ≤ k ≤ n`,
$a_{n,k} = \|W_{k, n-k}\|^2$. -/
theorem lisCount_eq_norm_sq_longRowElem {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (lisCount n k : ℝ) = ‖longRowElem k (n - k)‖ ^ 2 := by
  classical
  rw [lisCount_eq_sum_consFirstRow_sq hk hkn, norm_sq_eq_sum_inner_sq]
  push_cast
  simp_rw [inner_partVec_longRowElem hk]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun lam : (n - k).Partition ↦ (ofPartition lam).rowLen 0 ≤ k)]
  have hzero : (∑ lam : {lam : (n - k).Partition // ¬ (ofPartition lam).rowLen 0 ≤ k},
      (if h : (ofPartition lam.1).rowLen 0 ≤ k then
        (TauCeti.standardCount (ofPartition (consFirstRow k lam.1 hk h)) : ℝ) else 0) ^ 2) = 0 :=
    Finset.sum_eq_zero fun lam _ ↦ by
      rw [dite_eq_right lam.2, zero_pow two_ne_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [dite_eq_left lam.2]

end Papers.arxiv_2609_02220.PermLIS
