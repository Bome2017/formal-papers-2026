module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Torsten Hoefler, Dan Alistarh,
   "GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding", arXiv:2607.27042,
   https://arxiv.org/abs/2607.27042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27042.Equivalence

/-!
# Padded Skew Layout, Exact Work Complexity, and Non-Degenerate Witnesses

This module formalizes Section 5 (`sec:skew`, padded skew layout and fixed-stride views), the
exact feedback operation counts and asymptotic complexity bounds summarized in Table 1
(`tab:complexity`, `sec:parallel`, `sec:blocked`, `sec:variants`, `app:nested`, `app:implicit`),
and concrete non-degenerate intended-domain joint-hypothesis witnesses for the main theorems of
*GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding* (`arXiv:2607.27042`).

## Main definitions

* `skewNumRows`, `skewRowStride`, `skewTotalCells`, `skewRow`, `skewCol`, `skewIndex`,
  `skewExtendedCol`: the padded skew array indexing of Section 5 (`sec:skew`, `fig:skew`).
* `denseWork`, `gptq2dWork`, `blockedWork`, `nestedWork`, `implicitWork`: exact feedback-operation
  counts for Algorithms 2–6 (`tab:complexity`).

## Main results

* `skewIndex_injective`, `skewIndex_lt`, `skewIndex_antiDiag_step`, `skewIndex_col_step`,
  `skewIndex_row_step`, `skewExtendedCol_lt`, `skewTotalCells_bounds`: injectivity, fixed-stride
  slices (strides `1`, `r`, and `r + 1`), wrap-free overhang safety, and `Θ((max m n)²)` storage
  for the padded skew layout (`sec:skew`).
* `four_mul_denseWork`, `denseWork_le`: exact quartic work `m(m+1)n(n+1)/4 ≤ m²n²` of Algorithm 2.
* `two_mul_gptq2dWork`, `gptq2dWork_le`, `blockedWork_eq_gptq2dWork`, `two_mul_nestedWork`,
  `two_mul_implicitWork`, `antiDiagDepth_le`: exact cubic work `O(mn max(m, n))` for Algorithms
  3–6, exact work invariance `blockedWork m n w = gptq2dWork m n` for every block width `w > 0`,
  and `O(max(m, n))` anti-diagonal depth.
* `main_theorems_nonvacuous`: unconditional non-degenerate `3 × 3` witness with non-diagonal
  invertible bases, nontrivial unitriangular factors, nearest-integer rounding, and a genuine
  non-column-major anti-diagonal order (`antiDiagPerm 3 3 ≠ 1`).
-/

public section

namespace Papers.arxiv_2607_27042

open Matrix

/-! ### Padded Skew Layout (`sec:skew`, `fig:skew`) -/

section SkewLayout

/-- Number of anti-diagonal rows in the padded skew array (`m + n - 1`). -/
def skewNumRows (m n : ℕ) : ℕ :=
  m + n - 1

/-- Common row stride `r = 2m + n - 2` of the padded skew array (`sec:skew`). -/
def skewRowStride (m n : ℕ) : ℕ :=
  2 * m + n - 2

/-- Total allocated cells `(m + n - 1)(2m + n - 2)` of the padded skew array (`sec:skew`). -/
def skewTotalCells (m n : ℕ) : ℕ :=
  skewNumRows m n * skewRowStride m n

/-- Zero-indexed anti-diagonal row `s = i + j` of matrix entry `(i, j)` in the padded skew array. -/
def skewRow {m n : ℕ} (i : Fin m) (j : Fin n) : ℕ :=
  i.val + j.val

/-- Zero-indexed intra-row column `(m - 1) + j` of matrix entry `(i, j)` in the padded skew array.
-/
def skewCol {m n : ℕ} (_i : Fin m) (j : Fin n) : ℕ :=
  m - 1 + j.val

/-- Flat linear index `(i + j) * (2m + n - 2) + (m - 1 + j)` of entry `(i, j)` in the padded skew
array (`sec:skew`, `fig:skew`). -/
def skewIndex {m n : ℕ} (i : Fin m) (j : Fin n) : ℕ :=
  skewRow i j * skewRowStride m n + skewCol i j

/-- Intra-row column `(m - 1 - i) + s` of the extended stride-`(r + 1)` matrix-row line for row `i`
at anti-diagonal row `s`. -/
def skewExtendedCol {m : ℕ} (i : Fin m) (s : ℕ) : ℕ :=
  (m - 1 - i.val) + s

/-- Every matrix entry `(i, j)` lies in a valid row `0 ≤ skewRow i j < m + n - 1`. -/
theorem skewRow_lt {m n : ℕ} (i : Fin m) (j : Fin n) :
    skewRow i j < skewNumRows m n := by
  have hi : i.val < m := i.isLt
  have hj : j.val < n := j.isLt
  simp only [skewRow, skewNumRows]
  omega

/-- Every matrix entry `(i, j)` lies in a valid intra-row column `0 ≤ skewCol i j < 2m + n - 2`. -/
theorem skewCol_lt {m n : ℕ} (i : Fin m) (j : Fin n) :
    skewCol i j < skewRowStride m n := by
  have hi : i.val < m := i.isLt
  have hj : j.val < n := j.isLt
  simp only [skewCol, skewRowStride]
  omega

/-- Every matrix entry `(i, j)` maps strictly inside `[0, (m + n - 1)(2m + n - 2))`. -/
theorem skewIndex_lt {m n : ℕ} (i : Fin m) (j : Fin n) :
    skewIndex i j < skewTotalCells m n := by
  have hr : skewRow i j < skewNumRows m n := skewRow_lt i j
  have hc : skewCol i j < skewRowStride m n := skewCol_lt i j
  have hstep : (skewRow i j + 1) * skewRowStride m n ≤ skewNumRows m n * skewRowStride m n :=
    Nat.mul_le_mul_right _ hr
  simp only [skewIndex, skewTotalCells]
  nlinarith

/-- The padded skew layout map `(i, j) ↦ skewIndex i j` is injective on `Fin m × Fin n`. -/
theorem skewIndex_injective (m n : ℕ) :
    Function.Injective (fun p : Fin m × Fin n ↦ skewIndex p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hc₁ : skewCol i₁ j₁ < skewRowStride m n := skewCol_lt i₁ j₁
  have hc₂ : skewCol i₂ j₂ < skewRowStride m n := skewCol_lt i₂ j₂
  have hstride_pos : 0 < skewRowStride m n := Nat.lt_of_le_of_lt (Nat.zero_le _) hc₁
  have hrow : skewRow i₁ j₁ = skewRow i₂ j₂ := by
    have hdiv := congrArg (· / skewRowStride m n) heq
    simp only [skewIndex] at hdiv
    rw [Nat.mul_comm (skewRow i₁ j₁), Nat.mul_comm (skewRow i₂ j₂),
      Nat.mul_add_div hstride_pos, Nat.mul_add_div hstride_pos,
      Nat.div_eq_of_lt hc₁, Nat.div_eq_of_lt hc₂] at hdiv
    simpa using hdiv
  have hcol : skewCol i₁ j₁ = skewCol i₂ j₂ := by
    simp only [skewIndex] at heq
    rw [hrow] at heq
    omega
  simp only [skewRow, skewCol] at hrow hcol
  have hjeq : j₁ = j₂ := Fin.ext (by omega)
  have hieq : i₁ = i₂ := Fin.ext (by omega)
  exact Prod.ext hieq hjeq

/-- View 1 (Anti-diagonal slice, `sec:skew`): stepping right along an anti-diagonal (`i' + j' =
i + j`, `j' = j + 1`) advances the flat skew index by stride `1`. -/
theorem skewIndex_antiDiag_step {m n : ℕ} {i i' : Fin m} {j j' : Fin n}
    (hs : i'.val + j'.val = i.val + j.val) (hj : j'.val = j.val + 1) :
    skewIndex i' j' = skewIndex i j + 1 := by
  rw [skewIndex, skewRow, skewCol, skewIndex, skewRow, skewCol, hs, hj]
  omega

/-- View 2 (Matrix column slice, `sec:skew`): stepping down one matrix row within a fixed column
(`i' = i + 1`) advances the flat skew index by stride `r = 2m + n - 2`. -/
theorem skewIndex_col_step {m n : ℕ} {i i' : Fin m} (j : Fin n) (hi : i'.val = i.val + 1) :
    skewIndex i' j = skewIndex i j + skewRowStride m n := by
  simp only [skewIndex, skewRow, skewCol, hi]
  have hsum : i.val + 1 + j.val = (i.val + j.val) + 1 := by omega
  rw [hsum, Nat.succ_mul]
  omega

/-- View 3 (Matrix row slice, `sec:skew`): stepping right one matrix column within a fixed row
(`j' = j + 1`) advances the flat skew index by stride `r + 1 = 2m + n - 1`. -/
theorem skewIndex_row_step {m n : ℕ} (i : Fin m) {j j' : Fin n} (hj : j'.val = j.val + 1) :
    skewIndex i j' = skewIndex i j + (skewRowStride m n + 1) := by
  simp only [skewIndex, skewRow, skewCol, hj]
  have hsum : i.val + (j.val + 1) = (i.val + j.val) + 1 := by omega
  rw [hsum, Nat.succ_mul]
  omega

/-- Extended stride-`(r + 1)` row-line overhang safety (`sec:skew`, `main.tex:673–675`):
for every matrix row `i` and every anti-diagonal row `s < m + n - 1`, the diagonal line stays
strictly inside `[0, r)` without wrapping into adjacent rows. -/
theorem skewExtendedCol_lt {m n : ℕ} (i : Fin m) {s : ℕ} (hs : s < skewNumRows m n) :
    skewExtendedCol i s < skewRowStride m n := by
  have hi : i.val < m := i.isLt
  simp only [skewExtendedCol, skewNumRows, skewRowStride] at hs ⊢
  omega

/-- At data row `s = i + j`, the extended row line coincides with `skewCol i j`. -/
theorem skewExtendedCol_at_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    skewExtendedCol i (skewRow i j) = skewCol i j := by
  have hi : i.val < m := i.isLt
  simp only [skewExtendedCol, skewRow, skewCol]
  omega

/-- Storage bounds for the padded skew array (`sec:skew`, `main.tex:675–676`):
for positive dimensions `m, n > 0`, `m * n ≤ skewTotalCells m n ≤ 6 * (max m n)²`. -/
theorem skewTotalCells_bounds {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    m * n ≤ skewTotalCells m n ∧ skewTotalCells m n ≤ 6 * (max m n) ^ 2 := by
  simp only [skewTotalCells, skewNumRows, skewRowStride]
  constructor
  · have h1 : m ≤ m + n - 1 := by omega
    have h2 : n ≤ 2 * m + n - 2 := by omega
    exact Nat.mul_le_mul h1 h2
  · have h1 : m + n - 1 ≤ 2 * max m n := by omega
    have h2 : 2 * m + n - 2 ≤ 3 * max m n := by omega
    calc
      (m + n - 1) * (2 * m + n - 2) ≤ (2 * max m n) * (3 * max m n) := Nat.mul_le_mul h1 h2
      _ = 6 * (max m n) ^ 2 := by ring

end SkewLayout

/-! ### Exact Operation Counts and Complexity Bounds (`tab:complexity`) -/

section ComplexityCounts

/-- Helper: `2 * ∑_{i : Fin k} (k - i) = k * (k + 1)`. -/
private theorem two_mul_sum_fin_sub (k : ℕ) :
    2 * (∑ i : Fin k, (k - i.val)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [Nat.mul_add, ih]
    ring

/-- Helper: `2 * ∑_{i : Fin k} (k - 1 - i) = k * (k - 1)`. -/
private theorem two_mul_sum_fin_pred_sub (k : ℕ) :
    2 * (∑ i : Fin k, (k - 1 - i.val)) = k * (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, add_zero, Fin.val_castSucc]
    exact (two_mul_sum_fin_sub k).trans (Nat.mul_comm k (k + 1))

/-- Helper: `2 * ∑_{j : Fin k} (j + 1) = k * (k + 1)`. -/
private theorem two_mul_sum_fin_succ (k : ℕ) :
    2 * (∑ j : Fin k, (j.val + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Nat.mul_add, ih]
    ring

/-- Total dense rank-one rectangle update count in Algorithm 2 (`alg:dense`):
`∑_{i, j} (m - i)(n - j)`. -/
def denseWork (m n : ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, (m - i.val) * (n - j.val)

/-- Exact quartic work identity for Algorithm 2 (`alg:dense`, `tab:complexity`):
`4 * denseWork m n = m(m + 1) n(n + 1)`. -/
theorem four_mul_denseWork (m n : ℕ) :
    4 * denseWork m n = m * (m + 1) * (n * (n + 1)) := by
  have hprod : denseWork m n = (∑ i : Fin m, (m - i.val)) * (∑ j : Fin n, (n - j.val)) := by
    simp only [denseWork, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  calc
    4 * denseWork m n
        = (2 * ∑ i : Fin m, (m - i.val)) * (2 * ∑ j : Fin n, (n - j.val)) := by
          rw [hprod]; ring
    _ = m * (m + 1) * (n * (n + 1)) := by
          rw [two_mul_sum_fin_sub m, two_mul_sum_fin_sub n]

/-- Upper and lower quartic bounds for Algorithm 2 (`alg:dense`, `Θ(m² n²)`). -/
theorem denseWork_bounds (m n : ℕ) :
    m ^ 2 * n ^ 2 ≤ 4 * denseWork m n ∧ denseWork m n ≤ m ^ 2 * n ^ 2 := by
  have h := four_mul_denseWork m n
  constructor
  · rw [h]
    have h1 : m * m ≤ m * (m + 1) := Nat.mul_le_mul_left m (Nat.le_succ m)
    have h2 : n * n ≤ n * (n + 1) := Nat.mul_le_mul_left n (Nat.le_succ n)
    calc m ^ 2 * n ^ 2 = (m * m) * (n * n) := by ring
      _ ≤ (m * (m + 1)) * (n * (n + 1)) := Nat.mul_le_mul h1 h2
  · have h1 : m * (m + 1) ≤ 2 * m ^ 2 := by
      cases m with
      | zero => simp
      | succ k => nlinarith
    have h2 : n * (n + 1) ≤ 2 * n ^ 2 := by
      cases n with
      | zero => simp
      | succ k => nlinarith
    have h4 : 4 * denseWork m n ≤ 4 * (m ^ 2 * n ^ 2) := by
      rw [h]
      calc m * (m + 1) * (n * (n + 1)) ≤ (2 * m ^ 2) * (2 * n ^ 2) := Nat.mul_le_mul h1 h2
        _ = 4 * (m ^ 2 * n ^ 2) := by ring
    omega

/-- Total feedback scalar updates in Algorithm 3 (`alg:parallel`, GPTQ-2D):
fold of length `m - i`, downward push of length `m - 1 - i`, rightward push of length `n - 1 - j`.
-/
def gptq2dWork (m n : ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, ((m - i.val) + (m - 1 - i.val) + (n - 1 - j.val))

/-- Exact closed-form cubic work identity for Algorithm 3 (`alg:parallel`, `tab:complexity`):
`2 * gptq2dWork m n + m * n = m * n * (2 * m + n)`. -/
theorem two_mul_gptq2dWork (m n : ℕ) :
    2 * gptq2dWork m n + m * n = m * n * (2 * m + n) := by
  have hsplit :
      gptq2dWork m n =
        n * (∑ i : Fin m, (m - i.val)) + n * (∑ i : Fin m, (m - 1 - i.val)) +
          m * (∑ j : Fin n, (n - 1 - j.val)) := by
    simp only [gptq2dWork, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  rw [hsplit]
  have h1 := two_mul_sum_fin_sub m
  have h2 := two_mul_sum_fin_pred_sub m
  have h3 := two_mul_sum_fin_pred_sub n
  cases m with
  | zero => simp
  | succ m' =>
    cases n with
    | zero => simp
    | succ n' =>
      have h2' : 2 * ((n' + 1) * ∑ i : Fin (m' + 1), (m' + 1 - i.val) +
          (n' + 1) * ∑ i : Fin (m' + 1), (m' + 1 - 1 - i.val) +
          (m' + 1) * ∑ j : Fin (n' + 1), (n' + 1 - 1 - j.val)) =
          (n' + 1) * (2 * ∑ i : Fin (m' + 1), (m' + 1 - i.val)) +
          (n' + 1) * (2 * ∑ i : Fin (m' + 1), (m' + 1 - 1 - i.val)) +
          (m' + 1) * (2 * ∑ j : Fin (n' + 1), (n' + 1 - 1 - j.val)) := by ring
      rw [h2', h1, h2, h3]
      simp only [Nat.add_sub_cancel]
      ring

/-- Cubic sweep work upper bound for Algorithm 3 (`alg:parallel`, `tab:complexity`):
`2 * gptq2dWork m n ≤ 3 * m * n * max m n` (hence `O(m n max(m, n))`). -/
theorem gptq2dWork_le (m n : ℕ) :
    2 * gptq2dWork m n ≤ 3 * m * n * max m n := by
  have h := two_mul_gptq2dWork m n
  have hmax : 2 * m + n ≤ 3 * max m n := by omega
  have hmul : m * n * (2 * m + n) ≤ m * n * (3 * max m n) := Nat.mul_le_mul_left (m * n) hmax
  have hring : m * n * (3 * max m n) = 3 * m * n * max m n := by ring
  omega

/-- Total feedback scalar updates (in-block clipped folds/pushes plus post-block down and right
flushes) in Algorithm 4 (`alg:blocked`) for block width `w`. -/
def blockedWork (m n w : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (algBlockedNumBlocks m n w),
    let s0 := b * w
    let s1 := min (s0 + w - 1) (m + n - 2)
    let inBlockFold :=
      ∑ i : Fin m, ∑ j : Fin n,
        if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ i ≤ p ∧ p.val + j.val ≤ s1).card
        else 0
    let inBlockDown :=
      ∑ i : Fin m, ∑ j : Fin n,
        if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ i < p ∧ p.val + j.val ≤ s1).card
        else 0
    let inBlockRight :=
      ∑ i : Fin m, ∑ j : Fin n,
        if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
          ((Finset.univ : Finset (Fin n)).filter fun q ↦ j < q ∧ i.val + q.val ≤ s1).card
        else 0
    let flushDown :=
      ∑ p : Fin m, ∑ q : Fin n,
        if s1 < p.val + q.val then
          2 * ((Finset.univ : Finset (Fin m)).filter fun i ↦
            s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1).card
        else 0
    let flushRight :=
      ∑ p : Fin m, ∑ q : Fin n,
        if s1 < p.val + q.val then
          ((Finset.univ : Finset (Fin n)).filter fun j ↦
            s0 ≤ p.val + j.val ∧ p.val + j.val ≤ s1).card
        else 0
    inBlockFold + inBlockDown + inBlockRight + flushDown + flushRight

/-- Helper: cardinality of `{p : Fin m | i ≤ p}` is `m - i`. -/
private theorem card_filter_le_fin {m : ℕ} (i : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter fun p ↦ i ≤ p).card = m - i.val := by
  have hbij :
      ((Finset.univ : Finset (Fin m)).filter fun p ↦ i ≤ p).card =
        (Finset.Ico i.val m).card := by
    refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hp ⊢
      exact ⟨hp, p.isLt⟩
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact hk.1
  rw [hbij, Nat.card_Ico]

/-- Helper: cardinality of `{p : Fin m | i < p}` is `m - 1 - i`. -/
private theorem card_filter_lt_fin {m : ℕ} (i : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter fun p ↦ i < p).card = m - 1 - i.val := by
  have hbij :
      ((Finset.univ : Finset (Fin m)).filter fun p ↦ i < p).card =
        (Finset.Ico (i.val + 1) m).card := by
    refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hp ⊢
      exact ⟨hp, p.isLt⟩
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact hk.1
  rw [hbij, Nat.card_Ico]
  omega

/-- Exact work invariance of Blocked GPTQ-2D (`sec:blocked`, `main.tex:564–566`): every feedback
contribution of Algorithm 3 is applied exactly once (either in-block or in a flush), so
`blockedWork m n w = gptq2dWork m n` for every positive block width `w > 0`. -/
theorem blockedWork_eq_gptq2dWork (m n : ℕ) {w : ℕ} (hw : 0 < w) :
    blockedWork m n w = gptq2dWork m n := by
  classical
  -- Step 1: Rewrite the per-block sum as a sum over entries `(i, j)` in block `[s0, s1]`.
  have hblock : ∀ s0 s1 : ℕ,
      (∑ i : Fin m, ∑ j : Fin n,
        if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ i ≤ p ∧ p.val + j.val ≤ s1).card
        else 0) +
      (∑ i : Fin m, ∑ j : Fin n,
        if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ i < p ∧ p.val + j.val ≤ s1).card
        else 0) +
      (∑ i : Fin m, ∑ j : Fin n,
        if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
          ((Finset.univ : Finset (Fin n)).filter fun q ↦ j < q ∧ i.val + q.val ≤ s1).card
        else 0) +
      (∑ p : Fin m, ∑ q : Fin n,
        if s1 < p.val + q.val then
          2 * ((Finset.univ : Finset (Fin m)).filter fun i ↦
            s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1).card
        else 0) +
      (∑ p : Fin m, ∑ q : Fin n,
        if s1 < p.val + q.val then
          ((Finset.univ : Finset (Fin n)).filter fun j ↦
            s0 ≤ p.val + j.val ∧ p.val + j.val ≤ s1).card
        else 0) =
      ∑ i : Fin m, ∑ j : Fin n,
        if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
          (m - i.val) + (m - 1 - i.val) + (n - 1 - j.val)
        else 0 := by
    intro s0 s1
    -- Swap sums in `flushDown` to index by source `(i, j)` rather than target `(p, j)`.
    have hflushD :
        (∑ p : Fin m, ∑ q : Fin n,
          if s1 < p.val + q.val then
            ((Finset.univ : Finset (Fin m)).filter fun i ↦
              s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1).card
          else 0) =
        ∑ i : Fin m, ∑ j : Fin n,
          if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
            ((Finset.univ : Finset (Fin m)).filter fun p ↦ s1 < p.val + j.val).card
          else 0 := by
      have hL :
          ∀ p : Fin m, ∀ q : Fin n,
            (if s1 < p.val + q.val then
              ∑ i : Fin m, if s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1 then 1 else 0
            else 0) =
            ∑ i : Fin m,
              if s1 < p.val + q.val ∧ s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1 then 1 else 0 := by
        intro p q
        split_ifs with h
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [h]
        · exact (Finset.sum_eq_zero fun i _ ↦ by simp [h]).symm
      have hR :
          ∀ i : Fin m, ∀ j : Fin n,
            (if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
              ∑ p : Fin m, if s1 < p.val + j.val then 1 else 0
            else 0) =
            ∑ p : Fin m,
              if s1 < p.val + j.val ∧ s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then 1 else 0 := by
        intro i j
        split_ifs with h
        · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h]
        · exact (Finset.sum_eq_zero fun p _ ↦ by simp [h]).symm
      simp_rw [Finset.card_filter]
      conv_lhs =>
        arg 2; ext p; arg 2; ext q
        rw [hL p q]
      conv_rhs =>
        arg 2; ext i; arg 2; ext j
        rw [hR i j]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact Finset.sum_comm
    -- Swap sums in `flushRight` to index by source `(i, j)` rather than target `(i, q)`.
    have hflushR :
        (∑ p : Fin m, ∑ q : Fin n,
          if s1 < p.val + q.val then
            ((Finset.univ : Finset (Fin n)).filter fun j ↦
              s0 ≤ p.val + j.val ∧ p.val + j.val ≤ s1).card
          else 0) =
        ∑ i : Fin m, ∑ j : Fin n,
          if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
            ((Finset.univ : Finset (Fin n)).filter fun q ↦ s1 < i.val + q.val).card
          else 0 := by
      have hL :
          ∀ p : Fin m, ∀ q : Fin n,
            (if s1 < p.val + q.val then
              ∑ j : Fin n, if s0 ≤ p.val + j.val ∧ p.val + j.val ≤ s1 then 1 else 0
            else 0) =
            ∑ j : Fin n,
              if s1 < p.val + q.val ∧ s0 ≤ p.val + j.val ∧ p.val + j.val ≤ s1 then 1 else 0 := by
        intro p q
        split_ifs with h
        · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [h]
        · exact (Finset.sum_eq_zero fun j _ ↦ by simp [h]).symm
      have hR :
          ∀ i : Fin m, ∀ j : Fin n,
            (if s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then
              ∑ q : Fin n, if s1 < i.val + q.val then 1 else 0
            else 0) =
            ∑ q : Fin n,
              if s1 < i.val + q.val ∧ s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1 then 1 else 0 := by
        intro i j
        split_ifs with h
        · refine Finset.sum_congr rfl fun q _ ↦ ?_; simp [h]
        · exact (Finset.sum_eq_zero fun q _ ↦ by simp [h]).symm
      simp_rw [Finset.card_filter]
      conv_lhs =>
        arg 2; ext p; arg 2; ext q
        rw [hL p q]
      conv_rhs =>
        arg 2; ext i; arg 2; ext j
        rw [hR i j]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact Finset.sum_comm
    have htwo :
        (∑ p : Fin m, ∑ q : Fin n,
          if s1 < p.val + q.val then
            2 * ((Finset.univ : Finset (Fin m)).filter fun i ↦
              s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1).card
          else 0) =
        2 * (∑ p : Fin m, ∑ q : Fin n,
          if s1 < p.val + q.val then
            ((Finset.univ : Finset (Fin m)).filter fun i ↦
              s0 ≤ i.val + q.val ∧ i.val + q.val ≤ s1).card
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp
    rw [htwo, hflushD, hflushR, two_mul]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : s0 ≤ i.val + j.val ∧ i.val + j.val ≤ s1
    · rw [ite_eq_left hmem, ite_eq_left hmem, ite_eq_left hmem, ite_eq_left hmem, ite_eq_left hmem,
        ite_eq_left hmem]
      have hfold_tot :
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ i ≤ p ∧ p.val + j.val ≤ s1).card +
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ s1 < p.val + j.val).card = m - i.val := by
        rw [← Finset.card_union_of_disjoint, ← card_filter_le_fin i]
        · congr 1
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          omega
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          omega
      have hdown_tot :
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ i < p ∧ p.val + j.val ≤ s1).card +
          ((Finset.univ : Finset (Fin m)).filter fun p ↦ s1 < p.val + j.val).card =
            m - 1 - i.val := by
        rw [← Finset.card_union_of_disjoint, ← card_filter_lt_fin i]
        · congr 1
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          omega
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          omega
      have hright_tot :
          ((Finset.univ : Finset (Fin n)).filter fun q ↦ j < q ∧ i.val + q.val ≤ s1).card +
          ((Finset.univ : Finset (Fin n)).filter fun q ↦ s1 < i.val + q.val).card =
            n - 1 - j.val := by
        rw [← Finset.card_union_of_disjoint, ← card_filter_lt_fin j]
        · congr 1
          ext q
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          omega
        · rw [Finset.disjoint_left]
          intro q hq1 hq2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
          omega
      omega
    · simp [hmem]
  -- Step 2: Sum over blocks `b` and observe each `(i, j)` belongs to the unique block `(i+j)/w`.
  unfold blockedWork
  dsimp only
  simp_rw [hblock]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  unfold gptq2dWork
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs_lt : i.val + j.val < m + n - 1 := by
    have hi : i.val < m := i.isLt
    have hj : j.val < n := j.isLt
    omega
  set b₀ : ℕ := (i.val + j.val) / w
  have hb₀_mem : b₀ ∈ Finset.range (algBlockedNumBlocks m n w) := by
    rw [Finset.mem_range, algBlockedNumBlocks_eq]
    have hdiv := Nat.div_add_mod (i.val + j.val) w
    have hmul : (b₀ + 1) * w ≤ m + n - 1 + w - 1 := by
      have h1 : b₀ * w ≤ i.val + j.val := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (i.val + j.val) w
      have h2 : (b₀ + 1) * w = b₀ * w + w := Nat.succ_mul b₀ w
      omega
    have hle : b₀ + 1 ≤ (m + n - 1 + w - 1) / w := (Nat.le_div_iff_mul_le hw).2 hmul
    omega
  rw [Finset.sum_eq_single b₀]
  · have hcond : b₀ * w ≤ i.val + j.val ∧ i.val + j.val ≤ min (b₀ * w + w - 1) (m + n - 2) := by
      have hdiv : w * b₀ + (i.val + j.val) % w = i.val + j.val :=
        Nat.div_add_mod (i.val + j.val) w
      have hmod : (i.val + j.val) % w < w := Nat.mod_lt _ hw
      have hmul : b₀ * w = w * b₀ := Nat.mul_comm _ _
      omega
    simp [hcond]
  · intro b _ hne
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    apply hne
    have hle : i.val + j.val < b * w + w := by omega
    have h1' : w * b ≤ i.val + j.val := by rw [Nat.mul_comm]; exact h1
    have hlt' : i.val + j.val < w * (b + 1) := by
      rw [Nat.mul_succ, Nat.mul_comm]; omega
    have hdiv_ge : b ≤ (i.val + j.val) / w := (Nat.le_div_iff_mul_le hw).2 h1
    have hdiv_lt : (i.val + j.val) / w < b + 1 := (Nat.div_lt_iff_lt_mul hw).2 (by
      rw [Nat.mul_comm]; exact hlt')
    omega
  · intro hnot; exact absurd hb₀_mem hnot

/-- Total feedback scalar updates in Algorithm 5 (`alg:nested`): inner 1D sweep `∑_i (m - i)` plus
column propagation `m * (n - j)` for each column `j`. -/
def nestedWork (m n : ℕ) : ℕ :=
  ∑ j : Fin n, ((∑ i : Fin m, (m - i.val)) + m * (n - j.val))

/-- Exact cubic work identity for Algorithm 5 (`alg:nested`, `app:nested`, `tab:complexity`):
`2 * nestedWork m n = m * n * (m + n + 2)`. -/
theorem two_mul_nestedWork (m n : ℕ) :
    2 * nestedWork m n = m * n * (m + n + 2) := by
  have hsplit :
      nestedWork m n = n * (∑ i : Fin m, (m - i.val)) + m * (∑ j : Fin n, (n - j.val)) := by
    simp only [nestedWork, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  calc
    2 * nestedWork m n
        = n * (2 * ∑ i : Fin m, (m - i.val)) + m * (2 * ∑ j : Fin n, (n - j.val)) := by
          rw [hsplit]; ring
    _ = n * (m * (m + 1)) + m * (n * (n + 1)) := by
          rw [two_mul_sum_fin_sub m, two_mul_sum_fin_sub n]
    _ = m * n * (m + n + 2) := by ring

/-- Cubic upper bound for Algorithm 5 (`alg:nested`):
`nestedWork m n ≤ 2 * m * n * max m n` for `0 < m ∨ 0 < n`. -/
theorem nestedWork_le {m n : ℕ} (hpos : 0 < m ∨ 0 < n) :
    nestedWork m n ≤ 2 * m * n * max m n := by
  have h := two_mul_nestedWork m n
  have hmax : m + n + 2 ≤ 4 * max m n := by omega
  have hmul : m * n * (m + n + 2) ≤ m * n * (4 * max m n) := Nat.mul_le_mul_left (m * n) hmax
  linarith

/-- Total feedback scalar updates in Algorithm 6 (`alg:implicit`): reconstructing `Y_{ij}` from
`j + 1` buffer entries plus updating `m - i` entries of column `j` of `C`. -/
def implicitWork (m n : ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, ((j.val + 1) + (m - i.val))

/-- Exact cubic work identity for Algorithm 6 (`alg:implicit`, `app:implicit`, `tab:complexity`):
`2 * implicitWork m n = m * n * (m + n + 2)`. -/
theorem two_mul_implicitWork (m n : ℕ) :
    2 * implicitWork m n = m * n * (m + n + 2) := by
  have hsplit :
      implicitWork m n = m * (∑ j : Fin n, (j.val + 1)) + n * (∑ i : Fin m, (m - i.val)) := by
    simp only [implicitWork, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    ring
  calc
    2 * implicitWork m n
        = m * (2 * ∑ j : Fin n, (j.val + 1)) + n * (2 * ∑ i : Fin m, (m - i.val)) := by
          rw [hsplit]; ring
    _ = m * (n * (n + 1)) + n * (m * (m + 1)) := by
          rw [two_mul_sum_fin_succ n, two_mul_sum_fin_sub m]
    _ = m * n * (m + n + 2) := by ring

/-- Cubic upper bound for Algorithm 6 (`alg:implicit`):
`implicitWork m n ≤ 2 * m * n * max m n` for `0 < m ∨ 0 < n`. -/
theorem implicitWork_le {m n : ℕ} (hpos : 0 < m ∨ 0 < n) :
    implicitWork m n ≤ 2 * m * n * max m n := by
  have h := two_mul_implicitWork m n
  have hmax : m + n + 2 ≤ 4 * max m n := by omega
  have hmul : m * n * (m + n + 2) ≤ m * n * (4 * max m n) := Nat.mul_le_mul_left (m * n) hmax
  linarith

/-- Parallel anti-diagonal depth bound (`tab:complexity`): `antiDiagDepth m n ≤ 2 * max m n`. -/
theorem antiDiagDepth_le (m n : ℕ) :
    antiDiagDepth m n ≤ 2 * max m n := by
  rw [antiDiagDepth_eq]
  omega

end ComplexityCounts

/-! ### Non-Degenerate Intended-Domain Witness (`docs/CHECKLIST.md`) -/

section NonVacuityWitness

/-- Concrete non-diagonal `3 × 3` unit lower triangular matrix for the non-vacuity witness. -/
noncomputable def witnessLower : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 1 ∧ j = 0 then (1 : ℝ) / 2
    else if i = 2 ∧ j = 1 then -(1 : ℝ) / 4
    else 0

/-- Concrete non-diagonal `3 × 3` upper unitriangular matrix for the non-vacuity witness. -/
noncomputable def witnessUpper : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 0 ∧ j = 1 then (1 : ℝ) / 2
    else if i = 1 ∧ j = 2 then -(1 : ℝ) / 4
    else 0

/-- Concrete non-integer `3 × 3` input matrix for the non-vacuity witness. -/
noncomputable def witnessInput : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ((i.val + 1 : ℕ) : ℝ) / 3 + ((j.val + 1 : ℕ) : ℝ) / 5

/-- `witnessLower` is unit lower triangular and distinct from the identity matrix. -/
theorem witnessLower_spec :
    IsUnitLowerTriangular witnessLower ∧ IsUnit witnessLower ∧ witnessLower ≠ 1 := by
  have htri : IsUnitLowerTriangular witnessLower := by
    rw [isUnitLowerTriangular_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [witnessLower]⟩
    have hlt : i < j := hij
    simp only [witnessLower, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨htri, htri.isUnit, ?_⟩
  intro heq
  have h10 := congrFun (congrFun heq 1) 0
  norm_num [witnessLower] at h10

/-- `witnessUpper` is upper unitriangular and distinct from the identity matrix. -/
theorem witnessUpper_spec :
    witnessUpper.IsUpperUnitriangular ∧ IsUnit witnessUpper ∧ witnessUpper ≠ 1 := by
  have htri : witnessUpper.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [witnessUpper]⟩
    simp only [witnessUpper, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨htri, (Matrix.isUnit_iff_isUnit_det _).2 htri.isUnit_det, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  norm_num [witnessUpper] at h01

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness for Theorems 1 and 2
and Algorithms 1–6: exhibits a `3 × 3` matrix with non-diagonal invertible bases, nontrivial
unitriangular factors, nearest-integer rounding `round`, and a genuine non-column-major admissible
visitation order (`antiDiagPerm 3 3 ≠ Equiv.refl (Fin 9)`). -/
theorem main_theorems_nonvacuous :
    ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (L U : Matrix (Fin 3) (Fin 3) ℝ) (rnd : ℝ → ℤ)
      (σ : Equiv.Perm (Fin 9)),
      IsUnitLowerTriangular L ∧ L ≠ 1 ∧
      U.IsUpperUnitriangular ∧ U ≠ 1 ∧
      IsUnit L ∧ IsUnit U ∧
      IsNearestIntRounding rnd ∧
      IsAdmissibleOrder (kronColMajor Uᵀ L) σ ∧
      σ ≠ Equiv.refl (Fin 9) ∧
      adaptiveRound1DByOrder (colMajorVec X) (kronColMajor Uᵀ L) rnd σ =
        alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd ∧
      (algParallel X L U rnd).Z = (algDense X L U rnd).Z ∧
      (algBlocked X L U rnd 2).Z = (algParallel X L U rnd).Z ∧
      (algNested X L U rnd).Z = (algParallel X L U rnd).Z ∧
      (algImplicit X L U rnd).Z = (algParallel X L U rnd).Z ∧
      (algImplicitRight X L U rnd).Z = (algParallel X L U rnd).Z := by
  obtain ⟨hL, hLunit, hLne⟩ := witnessLower_spec
  obtain ⟨hU, hUunit, hUne⟩ := witnessUpper_spec
  have hadm : IsAdmissibleOrder (kronColMajor witnessUpperᵀ witnessLower) (antiDiagPerm 3 3) :=
    isAdmissibleOrder_antiDiagPerm hL.isLowerTriangular hU.isUpperTriangular
  have hσ_ne : antiDiagPerm 3 3 ≠ Equiv.refl (Fin 9) := by
    intro heq
    -- Entry `(i = 0, j = 1)` lies on anti-diagonal `1`, while `(i = 2, j = 0)` lies on `2`,
    -- yet in column-major order `finProdFinEquiv (0, 2) = 2 < 3 = finProdFinEquiv (1, 0)`.
    have hlt := antiDiagPerm_mono (m := 3) (n := 3) (0 : Fin 3) (2 : Fin 3) (1 : Fin 3) (0 : Fin 3)
      (by decide)
    rw [heq] at hlt
    exact absurd hlt (by decide)
  have hF : IsUnitLowerTriangular (kronColMajor witnessUpperᵀ witnessLower) :=
    kronColMajor_isUnitLowerTriangular hL hU
  refine ⟨witnessInput, witnessLower, witnessUpper, round, antiDiagPerm 3 3,
    hL, hLne, hU, hUne, hLunit, hUunit, isNearestIntRounding_round, hadm, hσ_ne,
    order_invariance (colMajorVec witnessInput) hF round hadm,
    algParallel_Z_eq_algDense_Z witnessInput hL hU round,
    congrArg ParallelState.Z (algBlocked_eq_algParallel witnessInput witnessLower witnessUpper round
      (by omega)),
    algNested_Z_eq_algParallel_Z witnessInput hL hU round,
    algImplicit_Z_eq_algParallel_Z witnessInput hL hU round,
    algImplicitRight_Z_eq_algParallel_Z witnessInput hL hU round⟩

end NonVacuityWitness

end Papers.arxiv_2607_27042
