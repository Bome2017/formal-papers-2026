module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Muñiz Subiñas, Alejandro Mata Ali,
   Jorge Martínez Martín, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Quantum-inspired Tensor Network for QUBO, QUDO and Tensor QUDO Problems with k-neighbors",
   arXiv:2603.28065, https://arxiv.org/abs/2603.28065. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational and Spatial Complexity Analysis and Scaling Crossover

Formalizes the operation-count sums, spatial-complexity sums, Table 1 bounds, and the
matrix-vs-tensor scaling crossover theorem of Sections 3.1.2, 3.2.2, and 4 of
`arXiv:2603.28065`.

## Main definitions

* `lastRowSparseOps`, `lastRowDenseOps`, `denseSparseContractionOps`,
  `denseFullContractionOps`, `denseNoReuseSparseOps`, `denseReuseSpace`:
  general dense QUDO contraction operation and memory counts (`main.tex:294-304`).
* `kNeighMatrixDenseOps`, `kNeighMatrixSparseReuseOps`, `kNeighMatrixSparseNoReuseOps`,
  `kNeighTensorDenseOps`, `kNeighTensorSparseExactOps`, `kNeighTensorSparseTableOps`,
  `kNeighTensorSparseNoReuseOps`: $k$-neighbors matrix and tensor contraction costs
  (`main.tex:349-357`, Table 1 `main.tex:397-440`).
* `waterfallOps`, `waterfallSpace`: waterfall computational and spatial cost models
  (`main.tex:455, 461`, Table 1).

## Main results

* `lastRowSparseOps_le`, `lastRowDenseOps_le`, `denseSparseContractionOps_le`,
  `denseNoReuseSparseOps_le`, `denseReuseSpace_le`: explicit geometric-series bounds for
  the dense QUDO network (`main.tex:294-304`).
* `dense_matrix_vs_tensor_d2`, `dense_matrix_vs_tensor_d3`,
  `dense_matrix_vs_tensor_d_gt3`, `dense_tensor_better_of_k_gt4`: complete exact scaling
  crossover between dense matrix-vector and dense tensor contraction (`main.tex:357`).
* `sparse_matrix_lt_tensor_exact`, `sparse_matrix_le_tensor_table_iff`,
  `sparse_matrix_vs_tensor_table_counterexample`: sparse comparison and clarification of
  the Table 1 simplification (`main.tex:351, 357, 413-414`).
* `waterfall_space_lt_tensorReuse_iff`, `waterfall_space_m_lt_d_counterexample`: exact
  spatial improvement threshold for the waterfall method (`main.tex:461`).
* `isBigO_denseSparseContractionOps`, `isBigO_denseReuseSpace`,
  `isBigO_kNeighMatrixSparseNoReuseOps`: asymptotic `Asymptotics.IsBigO` bounds matching
  Table 1.
-/

public section

namespace Papers.arxiv_2603_28065

open scoped BigOperators
open Asymptotics Filter

/-! ### Auxiliary Geometric-Series Bounds -/

/-- For `d ≥ 2`, the geometric sum `∑_{m=0}^{N-1} d^m` is bounded by `2 * d^(N - 1)` when
`N ≥ 1`. -/
theorem sum_pow_range_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, d ^ m ≤ 2 * d ^ (N - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ m ∈ Finset.range (k + 1), d ^ m ≤ 2 * d ^ k := by
      simpa using ih (by omega)
    have h2 : 2 * d ^ k ≤ d ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (d ^ k) hd
    simp only [Nat.add_sub_cancel]
    omega

/-- For `d ≥ 2`, the weighted sum `∑_{m=0}^{N-1} m * d^m` is bounded by
`2 * N * d^(N - 1)` when `N ≥ 1`. -/
theorem sum_mul_pow_range_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, m * d ^ m ≤ 2 * N * d ^ (N - 1) := by
  have hle : ∑ m ∈ Finset.range N, m * d ^ m ≤ ∑ m ∈ Finset.range N, N * d ^ m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    exact Nat.mul_le_mul_right _ (le_of_lt (Finset.mem_range.mp hm))
  calc
    ∑ m ∈ Finset.range N, m * d ^ m
        ≤ ∑ m ∈ Finset.range N, N * d ^ m := hle
    _ = N * ∑ m ∈ Finset.range N, d ^ m := (Finset.mul_sum ..).symm
    _ ≤ N * (2 * d ^ (N - 1)) := Nat.mul_le_mul_left N (sum_pow_range_le hd hN)
    _ = 2 * N * d ^ (N - 1) := by ring

/-! ### Section 3.1.2: General Dense QUDO Contraction Complexity -/

/-- Sparse operation sum for contracting the inner `n - 2` tensors of the last row:
`∑_{m=1}^{n-3} d^2 d^m` (`main.tex:294`). -/
@[expose] def lastRowSparseOps (n d : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 (n - 3), d ^ 2 * d ^ m

/-- Full dense operation sum for contracting the inner `n - 2` tensors of the last row:
`∑_{m=1}^{n-3} d^3 d^m` (`main.tex:298`). -/
@[expose] def lastRowDenseOps (n d : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 (n - 3), d ^ 3 * d ^ m

/-- Total sparse operation count across rows `m = 1, ..., n - 1`: `∑ m * d^m`
(`main.tex:302`). -/
@[expose] def denseSparseContractionOps (n d : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 (n - 1), m * d ^ m

/-- Total full dense operation count across rows `m = 1, ..., n - 1`: `∑ m * d^(m+2)`
(`main.tex:302`). -/
@[expose] def denseFullContractionOps (n d : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 (n - 1), m * d ^ (m + 2)

/-- Sparse operation count for determining all `n` variables without intermediate reuse:
`∑_{r=0}^{n-1} (n - r) d^{n - 1 - r}` (`main.tex:302`). -/
@[expose] def denseNoReuseSparseOps (n d : ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, (n - r) * d ^ (n - 1 - r)

/-- Full dense operation count for determining all `n` variables without reuse:
`∑_{r=0}^{n-1} (n - r) d^{n + 1 - r}` (`main.tex:302`). -/
@[expose] def denseNoReuseFullOps (n d : ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, (n - r) * d ^ (n + 1 - r)

/-- Spatial complexity of dense contraction with intermediate reuse: `∑_{m=0}^{n-1} d^m`
(`main.tex:304`). -/
@[expose] def denseReuseSpace (n d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, d ^ m

/-- Exact `O(d^{n-1})` bound for Eq. (18) (`main.tex:294`). -/
theorem lastRowSparseOps_le {n d : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    lastRowSparseOps n d ≤ 2 * d ^ (n - 1) := by
  unfold lastRowSparseOps
  rw [← Finset.mul_sum]
  have hsub : Finset.Icc 1 (n - 3) ⊆ Finset.range (n - 2) := by
    intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  have hsum : ∑ m ∈ Finset.Icc 1 (n - 3), d ^ m ≤ ∑ m ∈ Finset.range (n - 2), d ^ m :=
    Finset.sum_le_sum_of_subset hsub
  have hgeo := sum_pow_range_le hd (N := n - 2) (by omega)
  have hexp : 2 + (n - 2 - 1) = n - 1 := by omega
  calc
    d ^ 2 * ∑ m ∈ Finset.Icc 1 (n - 3), d ^ m
        ≤ d ^ 2 * (2 * d ^ (n - 2 - 1)) := Nat.mul_le_mul_left _ (hsum.trans hgeo)
    _ = 2 * (d ^ 2 * d ^ (n - 2 - 1)) := by ring
    _ = 2 * d ^ (2 + (n - 2 - 1)) := by rw [pow_add]
    _ = 2 * d ^ (n - 1) := by rw [hexp]

/-- Exact `O(d^n)` bound for Eq. (19) (`main.tex:298`). -/
theorem lastRowDenseOps_le {n d : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    lastRowDenseOps n d ≤ 2 * d ^ n := by
  unfold lastRowDenseOps
  have hmul : ∑ m ∈ Finset.Icc 1 (n - 3), d ^ 3 * d ^ m = d * lastRowSparseOps n d := by
    unfold lastRowSparseOps
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hmul]
  have hle := lastRowSparseOps_le hd hn
  calc
    d * lastRowSparseOps n d ≤ d * (2 * d ^ (n - 1)) := Nat.mul_le_mul_left d hle
    _ = 2 * (d * d ^ (n - 1)) := by ring
    _ = 2 * d ^ (n - 1 + 1) := by rw [pow_succ']
    _ = 2 * d ^ n := by congr 2; omega

/-- Exact `O(n d^{n-1})` bound for sparse contraction of the dense QUDO network
(`main.tex:302`, Table 1). -/
theorem denseSparseContractionOps_le {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    denseSparseContractionOps n d ≤ 2 * n * d ^ (n - 1) := by
  unfold denseSparseContractionOps
  have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range n := by
    intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  exact (Finset.sum_le_sum_of_subset hsub).trans (sum_mul_pow_range_le hd hn)

/-- Exact `O(n d^{n+1})` bound for full dense contraction of the dense QUDO network
(`main.tex:302`). -/
theorem denseFullContractionOps_le {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    denseFullContractionOps n d ≤ 2 * n * d ^ (n + 1) := by
  unfold denseFullContractionOps
  have hmul : ∑ m ∈ Finset.Icc 1 (n - 1), m * d ^ (m + 2) =
      d ^ 2 * denseSparseContractionOps n d := by
    unfold denseSparseContractionOps
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_add]; ring
  rw [hmul]
  have hexp : 2 + (n - 1) = n + 1 := by omega
  calc
    d ^ 2 * denseSparseContractionOps n d
        ≤ d ^ 2 * (2 * n * d ^ (n - 1)) :=
          Nat.mul_le_mul_left _ (denseSparseContractionOps_le hd hn)
    _ = 2 * n * (d ^ 2 * d ^ (n - 1)) := by ring
    _ = 2 * n * d ^ (2 + (n - 1)) := by rw [pow_add]
    _ = 2 * n * d ^ (n + 1) := by rw [hexp]

/-- Exact `O(n d^{n-1})` bound for sparse dense-QUDO resolution without intermediate reuse
(`main.tex:302`, Table 1). -/
theorem denseNoReuseSparseOps_le {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    denseNoReuseSparseOps n d ≤ 2 * n * d ^ (n - 1) := by
  unfold denseNoReuseSparseOps
  have hle : ∑ r ∈ Finset.range n, (n - r) * d ^ (n - 1 - r) ≤
      ∑ r ∈ Finset.range n, n * d ^ (n - 1 - r) :=
    Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le n r)
  have hrev : ∑ r ∈ Finset.range n, d ^ (n - 1 - r) = ∑ m ∈ Finset.range n, d ^ m := by
    rw [← Finset.sum_range_reflect (fun m ↦ d ^ m) n]
  calc
    ∑ r ∈ Finset.range n, (n - r) * d ^ (n - 1 - r)
        ≤ ∑ r ∈ Finset.range n, n * d ^ (n - 1 - r) := hle
    _ = n * ∑ r ∈ Finset.range n, d ^ (n - 1 - r) := (Finset.mul_sum ..).symm
    _ = n * ∑ m ∈ Finset.range n, d ^ m := by rw [hrev]
    _ ≤ n * (2 * d ^ (n - 1)) := Nat.mul_le_mul_left n (sum_pow_range_le hd hn)
    _ = 2 * n * d ^ (n - 1) := by ring

/-- Exact `O(n d^{n+1})` bound for full dense resolution without reuse (`main.tex:302`). -/
theorem denseNoReuseFullOps_le {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    denseNoReuseFullOps n d ≤ 2 * n * d ^ (n + 1) := by
  unfold denseNoReuseFullOps
  have hmul : ∑ r ∈ Finset.range n, (n - r) * d ^ (n + 1 - r) =
      d ^ 2 * denseNoReuseSparseOps n d := by
    unfold denseNoReuseSparseOps
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := Finset.mem_range.mp hr
    have hexp : n + 1 - r = (n - 1 - r) + 2 := by omega
    rw [hexp, pow_add]; ring
  rw [hmul]
  have hexp : 2 + (n - 1) = n + 1 := by omega
  calc
    d ^ 2 * denseNoReuseSparseOps n d
        ≤ d ^ 2 * (2 * n * d ^ (n - 1)) :=
          Nat.mul_le_mul_left _ (denseNoReuseSparseOps_le hd hn)
    _ = 2 * n * (d ^ 2 * d ^ (n - 1)) := by ring
    _ = 2 * n * d ^ (2 + (n - 1)) := by rw [pow_add]
    _ = 2 * n * d ^ (n + 1) := by rw [hexp]

/-- Exact `O(d^{n-1})` bound for dense spatial complexity with intermediate reuse
(`main.tex:304`, Table 1). -/
theorem denseReuseSpace_le {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    denseReuseSpace n d ≤ 2 * d ^ (n - 1) :=
  sum_pow_range_le hd hn

/-! ### Section 3.2.2 & Table 1: $k$-Neighbors Matrix vs. Tensor Complexity -/

/-- Full dense computational complexity of the $k$-neighbors matrix method: `n d^{2k}`
(`main.tex:349`). -/
@[expose] def kNeighMatrixDenseOps (n k d : ℕ) : ℕ :=
  n * d ^ (2 * k)

/-- Sparse computational complexity of the $k$-neighbors matrix method with reuse:
`n d^{k+1}` (`main.tex:349`, Table 1). -/
@[expose] def kNeighMatrixSparseReuseOps (n k d : ℕ) : ℕ :=
  n * d ^ (k + 1)

/-- Sparse computational complexity of the $k$-neighbors matrix method without reuse:
`∑_{r=0}^{n-1} (n - r) d^{k+1}` (`main.tex:349`, Table 1). -/
@[expose] def kNeighMatrixSparseNoReuseOps (n k d : ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, (n - r) * d ^ (k + 1)

/-- Full dense computational complexity of the $k$-neighbors tensor method:
`k n d^{k+2}` (`main.tex:351`). -/
@[expose] def kNeighTensorDenseOps (n k d : ℕ) : ℕ :=
  k * n * d ^ (k + 2)

/-- Un-simplified sparse computational complexity of the $k$-neighbors tensor method:
`n (k d^k + d^{k+1})` (`main.tex:351`). -/
@[expose] def kNeighTensorSparseExactOps (n k d : ℕ) : ℕ :=
  n * (k * d ^ k + d ^ (k + 1))

/-- Simplified Table 1 sparse computational complexity of the $k$-neighbors tensor method:
`k n d^k` (`main.tex:351, 414`). -/
@[expose] def kNeighTensorSparseTableOps (n k d : ℕ) : ℕ :=
  k * n * d ^ k

/-- Sparse computational complexity of the $k$-neighbors tensor method without reuse:
`∑_{r=0}^{n-1} k (n - r) d^k` (`main.tex:351, 408`). -/
@[expose] def kNeighTensorSparseNoReuseOps (n k d : ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, k * (n - r) * d ^ k

/-- Exact `O(n^2 d^{k+1})` bound for sparse matrix resolution without reuse
(`main.tex:349`, Table 1). -/
theorem kNeighMatrixSparseNoReuseOps_le (n k d : ℕ) :
    kNeighMatrixSparseNoReuseOps n k d ≤ n ^ 2 * d ^ (k + 1) := by
  unfold kNeighMatrixSparseNoReuseOps
  have hle : ∑ r ∈ Finset.range n, (n - r) * d ^ (k + 1) ≤
      ∑ _r ∈ Finset.range n, n * d ^ (k + 1) :=
    Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le n r)
  simpa [sq, mul_assoc] using hle

/-- Exact `O(k n^2 d^k)` bound for sparse tensor resolution without reuse
(`main.tex:351`, Table 1). -/
theorem kNeighTensorSparseNoReuseOps_le (n k d : ℕ) :
    kNeighTensorSparseNoReuseOps n k d ≤ k * n ^ 2 * d ^ k := by
  unfold kNeighTensorSparseNoReuseOps
  have hle : ∑ r ∈ Finset.range n, k * (n - r) * d ^ k ≤
      ∑ _r ∈ Finset.range n, k * n * d ^ k :=
    Finset.sum_le_sum fun r _ ↦
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le n r))
  calc
    kNeighTensorSparseNoReuseOps n k d
        ≤ ∑ _r ∈ Finset.range n, k * n * d ^ k := hle
    _ = n * (k * n * d ^ k) := by simp
    _ = k * n ^ 2 * d ^ k := by ring

/-- Exact `k = 1` specialization of `kNeighTensorSparseExactOps`: `O(n d^2)`
(`main.tex:351`). -/
theorem kNeighTensorSparseExactOps_k1_le {n d : ℕ} (hd : 1 ≤ d) :
    kNeighTensorSparseExactOps n 1 d ≤ 2 * n * d ^ 2 := by
  unfold kNeighTensorSparseExactOps
  have hle : d ≤ d ^ 2 := by
    calc d = d * 1 := (mul_one d).symm
      _ ≤ d * d := Nat.mul_le_mul_left d hd
      _ = d ^ 2 := (sq d).symm
  calc
    n * (1 * d ^ 1 + d ^ 2) = n * (d + d ^ 2) := by ring
    _ ≤ n * (d ^ 2 + d ^ 2) := Nat.mul_le_mul_left n (Nat.add_le_add_right hle _)
    _ = 2 * n * d ^ 2 := by ring

/-- Exact `k = 2` specialization of `kNeighTensorSparseExactOps`: `O(n d^3)` for `d ≥ 2`
(`main.tex:351`). -/
theorem kNeighTensorSparseExactOps_k2_le {n d : ℕ} (hd : 2 ≤ d) :
    kNeighTensorSparseExactOps n 2 d ≤ 2 * n * d ^ 3 := by
  unfold kNeighTensorSparseExactOps
  have hle : 2 * d ^ 2 ≤ d ^ 3 := by
    calc 2 * d ^ 2 ≤ d * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hd
      _ = d ^ 3 := by ring
  calc
    n * (2 * d ^ 2 + d ^ 3) ≤ n * (d ^ 3 + d ^ 3) :=
      Nat.mul_le_mul_left n (Nat.add_le_add_right hle _)
    _ = 2 * n * d ^ 3 := by ring

/-- When `d ≤ k` (the fixed-`d`, growing-`k` regime of `main.tex:351`), the exact sparse
tensor cost `n(k d^k + d^{k+1})` is bounded by `2 k n d^k`. -/
theorem kNeighTensorSparseExactOps_le_table {n k d : ℕ} (hdk : d ≤ k) :
    kNeighTensorSparseExactOps n k d ≤ 2 * kNeighTensorSparseTableOps n k d := by
  unfold kNeighTensorSparseExactOps kNeighTensorSparseTableOps
  have hle : d ^ (k + 1) ≤ k * d ^ k := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right (d ^ k) hdk
  calc
    n * (k * d ^ k + d ^ (k + 1)) ≤ n * (k * d ^ k + k * d ^ k) :=
      Nat.mul_le_mul_left n (Nat.add_le_add_left hle _)
    _ = 2 * (k * n * d ^ k) := by ring

/-! ### Section 3.2.2 (`main.tex:357`): Dense Matrix vs. Tensor Scaling Crossover Theorem -/

private theorem two_pow_gt_four_mul {k : ℕ} (hk : 5 ≤ k) : 4 * k < 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep := ih (by omega)
    have hpow : 2 ^ (m + 1 + 5) = 2 * 2 ^ (m + 5) := by
      have : m + 1 + 5 = (m + 5) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    omega

private theorem three_pow_gt_nine_mul {k : ℕ} (hk : 4 ≤ k) : 9 * k < 3 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep := ih (by omega)
    have hpow : 3 ^ (m + 1 + 4) = 3 * 3 ^ (m + 4) := by
      have : m + 1 + 4 = (m + 4) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    omega

private theorem pow_gt_mul_sq_of_gt_three {d k : ℕ} (hd : 4 ≤ d) (hk : 3 ≤ k) :
    k * d ^ 2 < d ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have h3 : d ^ 3 = d * d ^ 2 := by ring
    rw [h3]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  | succ m ih =>
    have hstep := ih (by omega)
    have hpow : d ^ (m + 1 + 3) = d * d ^ (m + 3) := by
      have : m + 1 + 3 = (m + 3) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    have hmul : d * ((m + 3) * d ^ 2) < d * d ^ (m + 3) :=
      Nat.mul_lt_mul_of_pos_left hstep (by omega)
    have hge : (m + 1 + 3) * d ^ 2 ≤ d * ((m + 3) * d ^ 2) := by
      have hcoef : m + 1 + 3 ≤ d * (m + 3) := by nlinarith
      calc
        (m + 1 + 3) * d ^ 2 ≤ (d * (m + 3)) * d ^ 2 := Nat.mul_le_mul_right _ hcoef
        _ = d * ((m + 3) * d ^ 2) := by ring
    exact lt_of_le_of_lt hge hmul

private theorem dense_matrix_vs_tensor_equiv {n k d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (kNeighMatrixDenseOps n k d < kNeighTensorDenseOps n k d ↔ d ^ k < k * d ^ 2) ∧
    (kNeighMatrixDenseOps n k d = kNeighTensorDenseOps n k d ↔ d ^ k = k * d ^ 2) ∧
    (kNeighTensorDenseOps n k d < kNeighMatrixDenseOps n k d ↔ k * d ^ 2 < d ^ k) := by
  unfold kNeighMatrixDenseOps kNeighTensorDenseOps
  have hpos : 0 < n * d ^ k := Nat.mul_pos hn (Nat.pow_pos hd)
  have hM : n * d ^ (2 * k) = d ^ k * (n * d ^ k) := by
    rw [two_mul, pow_add]; ring
  have hT : k * n * d ^ (k + 2) = (k * d ^ 2) * (n * d ^ k) := by
    rw [pow_add]; ring
  rw [hM, hT]
  exact ⟨Nat.mul_lt_mul_right hpos,
    ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hpos h, fun h ↦ by rw [h]⟩,
    Nat.mul_lt_mul_right hpos⟩

/-- Dense scaling crossover for `d = 2` (`main.tex:357`): matrix-based is strictly smaller
for `k < 4`, equal at `k = 4`, and tensor-based is strictly smaller for `k > 4`. -/
theorem dense_matrix_vs_tensor_d2 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k < 4 → kNeighMatrixDenseOps n k 2 < kNeighTensorDenseOps n k 2) ∧
    (k = 4 → kNeighMatrixDenseOps n k 2 = kNeighTensorDenseOps n k 2) ∧
    (4 < k → kNeighTensorDenseOps n k 2 < kNeighMatrixDenseOps n k 2) := by
  obtain ⟨hlt, heq, hgt⟩ := dense_matrix_vs_tensor_equiv (k := k) (d := 2) hn (by omega)
  refine ⟨fun h ↦ hlt.mpr ?_, fun h ↦ heq.mpr ?_, fun h ↦ hgt.mpr ?_⟩
  · interval_cases k <;> norm_num
  · subst h; norm_num
  · have h5 := two_pow_gt_four_mul (k := k) (by omega)
    simpa [mul_comm] using h5

/-- Dense scaling crossover for `d = 3` (`main.tex:357`): matrix-based is strictly smaller
for `k < 3`, equal at `k = 3`, and tensor-based is strictly smaller for `k > 3`. -/
theorem dense_matrix_vs_tensor_d3 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k < 3 → kNeighMatrixDenseOps n k 3 < kNeighTensorDenseOps n k 3) ∧
    (k = 3 → kNeighMatrixDenseOps n k 3 = kNeighTensorDenseOps n k 3) ∧
    (3 < k → kNeighTensorDenseOps n k 3 < kNeighMatrixDenseOps n k 3) := by
  obtain ⟨hlt, heq, hgt⟩ := dense_matrix_vs_tensor_equiv (k := k) (d := 3) hn (by omega)
  refine ⟨fun h ↦ hlt.mpr ?_, fun h ↦ heq.mpr ?_, fun h ↦ hgt.mpr ?_⟩
  · interval_cases k <;> norm_num
  · subst h; norm_num
  · have h4 := three_pow_gt_nine_mul (k := k) (by omega)
    simpa [mul_comm] using h4

/-- Dense scaling crossover for `d > 3` (`main.tex:357`): matrix-based is strictly smaller
for `k < 3`, and tensor-based is strictly smaller for all `k ≥ 3`. -/
theorem dense_matrix_vs_tensor_d_gt3 {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 3 < d) :
    (k < 3 → kNeighMatrixDenseOps n k d < kNeighTensorDenseOps n k d) ∧
    (3 ≤ k → kNeighTensorDenseOps n k d < kNeighMatrixDenseOps n k d) := by
  obtain ⟨hlt, _, hgt⟩ := dense_matrix_vs_tensor_equiv (k := k) (d := d) hn (by omega)
  refine ⟨fun h ↦ hlt.mpr ?_, fun h ↦ hgt.mpr (pow_gt_mul_sq_of_gt_three (by omega) h)⟩
  interval_cases k
  · nlinarith
  · nlinarith

/-- Universal crossover (`main.tex:357`): without sparsity, the tensor-based method always
scales strictly better than the matrix-based method whenever `k > 4` (for all `d ≥ 2`,
`n ≥ 1`). -/
theorem dense_tensor_better_of_k_gt4 {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hk : 4 < k) :
    kNeighTensorDenseOps n k d < kNeighMatrixDenseOps n k d := by
  by_cases hd2 : d = 2
  · subst hd2; exact (dense_matrix_vs_tensor_d2 hn (by omega)).2.2 hk
  · by_cases hd3 : d = 3
    · subst hd3; exact (dense_matrix_vs_tensor_d3 hn (by omega)).2.2 (by omega)
    · exact (dense_matrix_vs_tensor_d_gt3 hn (by omega) (by omega)).2 (by omega)

/-! ### Section 3.2.2 & Section 4: Sparse and Waterfall Comparisons -/

/-- Against the exact un-simplified sparse tensor cost `n(k d^k + d^{k+1})` derived in
`main.tex:351`, the sparse matrix method `n d^{k+1}` is always strictly cheaper
(`main.tex:357`). -/
theorem sparse_matrix_lt_tensor_exact {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    kNeighMatrixSparseReuseOps n k d < kNeighTensorSparseExactOps n k d := by
  unfold kNeighMatrixSparseReuseOps kNeighTensorSparseExactOps
  have hpos : 0 < k * d ^ k := Nat.mul_pos hk (Nat.pow_pos hd)
  have hlt : d ^ (k + 1) < k * d ^ k + d ^ (k + 1) := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt hn

/-- Comparing the sparse matrix cost `n d^{k+1}` against the simplified Table 1 tensor entry
`k n d^k` (`main.tex:413-414`): `n d^{k+1} ≤ k n d^k ↔ d ≤ k`. -/
theorem sparse_matrix_le_tensor_table_iff {n k d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    kNeighMatrixSparseReuseOps n k d ≤ kNeighTensorSparseTableOps n k d ↔ d ≤ k := by
  unfold kNeighMatrixSparseReuseOps kNeighTensorSparseTableOps
  have hpos : 0 < n * d ^ k := Nat.mul_pos hn (Nat.pow_pos hd)
  have hM : n * d ^ (k + 1) = d * (n * d ^ k) := by rw [pow_succ']; ring
  have hT : k * n * d ^ k = k * (n * d ^ k) := by ring
  rw [hM, hT]
  exact Nat.mul_le_mul_right_iff hpos

/-- Discrepancy witness for comparing the simplified Table 1 expressions (`main.tex:357, 413-414`):
when `k < d` (e.g. `n = 1, k = 2, d = 3`), the simplified Table 1 tensor expression `k n d^k`
is strictly smaller than `n d^{k+1}`, because the `n d^{k+1}` term from `main.tex:351` was
dropped under the assumption `k ≥ d`. -/
theorem sparse_matrix_vs_tensor_table_counterexample :
    kNeighTensorSparseTableOps 1 2 3 < kNeighMatrixSparseReuseOps 1 2 3 := by
  unfold kNeighTensorSparseTableOps kNeighMatrixSparseReuseOps
  norm_num

/-- Computational complexity of the waterfall method: `k n d^{k+1}`
(`main.tex:455`, Table 1). -/
@[expose] def waterfallOps (n k d : ℕ) : ℕ :=
  k * n * d ^ (k + 1)

/-- Spatial complexity of the waterfall method storing `m` intermediate tables:
`m d^{k+1}` (`main.tex:461`, Table 1). -/
@[expose] def waterfallSpace (m k d : ℕ) : ℕ :=
  m * d ^ (k + 1)

/-- Spatial complexity of the $k$-neighbors tensor method with intermediate reuse: `n d^k`
(`main.tex:355`, Table 1). -/
@[expose] def kNeighTensorReuseSpace (n k d : ℕ) : ℕ :=
  n * d ^ k

/-- Spatial complexity of the $k$-neighbors matrix method with intermediate reuse:
`n d^{k+1}` (`main.tex:349`, Table 1). -/
@[expose] def kNeighMatrixReuseSpace (n k d : ℕ) : ℕ :=
  n * d ^ (k + 1)

/-- Exact threshold for waterfall spatial complexity `m d^{k+1}` to improve on tensor reuse
spatial complexity `n d^k`: `m * d < n` (`main.tex:461`). -/
theorem waterfall_space_lt_tensorReuse_iff {m n k d : ℕ} (hd : 1 ≤ d) :
    waterfallSpace m k d < kNeighTensorReuseSpace n k d ↔ m * d < n := by
  unfold waterfallSpace kNeighTensorReuseSpace
  have hpos : 0 < d ^ k := Nat.pow_pos hd
  have hW : m * d ^ (k + 1) = (m * d) * d ^ k := by rw [pow_succ]; ring
  rw [hW]
  exact Nat.mul_lt_mul_right hpos

/-- Exact threshold for waterfall spatial complexity `m d^{k+1}` to improve on matrix reuse
spatial complexity `n d^{k+1}`: `m < n` (`main.tex:461`). -/
theorem waterfall_space_lt_matrixReuse_iff {m n k d : ℕ} (hd : 1 ≤ d) :
    waterfallSpace m k d < kNeighMatrixReuseSpace n k d ↔ m < n := by
  unfold waterfallSpace kNeighMatrixReuseSpace
  exact Nat.mul_lt_mul_right (Nat.pow_pos hd)

/-- Discrepancy witness for `main.tex:461`: `m < d` does not imply that `m d^{k+1}` improves
upon `n d^k`; for `n = 10, d = 10, m = 5, k = 1`, we have `m < d` yet
`kNeighTensorReuseSpace 10 1 10 < waterfallSpace 5 1 10`. -/
theorem waterfall_space_m_lt_d_counterexample :
    ∃ m n k d : ℕ, 1 ≤ m ∧ m ≤ n ∧ 1 ≤ k ∧ 2 ≤ d ∧ m < d ∧
      kNeighTensorReuseSpace n k d < waterfallSpace m k d := by
  refine ⟨5, 10, 1, 10, by omega, by omega, by omega, by omega, by omega, ?_⟩
  unfold kNeighTensorReuseSpace waterfallSpace
  norm_num

/-! ### Asymptotic `IsBigO` Bounds Matching Table 1 -/

/-- Dense sparse contraction is `O(n d^{n-1})` as `n → ∞` for any fixed `d ≥ 2`
(`main.tex:302`, Table 1). -/
theorem isBigO_denseSparseContractionOps {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (denseSparseContractionOps n d : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((n * d ^ (n - 1) : ℕ) : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : (denseSparseContractionOps n d : ℝ) ≤ ((2 * n * d ^ (n - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (denseSparseContractionOps_le hd hn)
  simpa [Nat.cast_mul, mul_assoc] using hle

/-- Dense spatial complexity with reuse is `O(d^{n-1})` as `n → ∞` for any fixed `d ≥ 2`
(`main.tex:304`, Table 1). -/
theorem isBigO_denseReuseSpace {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (denseReuseSpace n d : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((d ^ (n - 1) : ℕ) : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : (denseReuseSpace n d : ℝ) ≤ ((2 * d ^ (n - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (denseReuseSpace_le hd hn)
  simpa [Nat.cast_mul] using hle

/-- Sparse $k$-neighbors matrix resolution without reuse is `O(n^2 d^{k+1})` as `n → ∞`
(`main.tex:349`, Table 1). -/
theorem isBigO_kNeighMatrixSparseNoReuseOps (k d : ℕ) :
    (fun n : ℕ ↦ (kNeighMatrixSparseNoReuseOps n k d : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((n ^ 2 * d ^ (k + 1) : ℕ) : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.cast_le.mpr (kNeighMatrixSparseNoReuseOps_le n k d)

/-- Sparse $k$-neighbors tensor resolution with reuse is `O(k n d^k)` as `n → ∞` whenever
`d ≤ k` (`main.tex:351`, Table 1). -/
theorem isBigO_kNeighTensorSparseExactOps {k d : ℕ} (hdk : d ≤ k) :
    (fun n : ℕ ↦ (kNeighTensorSparseExactOps n k d : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((kNeighTensorSparseTableOps n k d : ℕ) : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : (kNeighTensorSparseExactOps n k d : ℝ) ≤
      ((2 * kNeighTensorSparseTableOps n k d : ℕ) : ℝ) :=
    Nat.cast_le.mpr (kNeighTensorSparseExactOps_le_table hdk)
  simpa [Nat.cast_mul] using hle

end Papers.arxiv_2603_28065

end
