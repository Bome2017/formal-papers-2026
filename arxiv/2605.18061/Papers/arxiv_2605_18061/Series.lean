module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florin Felix Nichita, "Meeting Solomon
   Marcus", arXiv:2605.18061 (v1), https://arxiv.org/abs/2605.18061. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partial Sums of Powers of $2 \times 2$ Matrices with Determinant One

This module formalizes the matrix power sum identities and explicit numerical examples from
Florin Felix Nichita, *Meeting Solomon Marcus* (`arXiv:2605.18061v1`), unifying arithmetic
and geometric progressions through partial sums $\sum_{k=1}^{3^n} A^k$ for
$A \in M_2(\mathbb{R})$ with $\det(A) = 1$.

## Main Results

- `cayley_hamilton_fin2`, `add_pow_three_eq_trace_smul_sq`, and `sum_three_consecutive_pow`:
  the $2 \times 2$ Cayley–Hamilton identity over any commutative ring and the resulting
  three-term power identity $A^{m+1} + A^{m+2} + A^{m+3} = (\mathrm{tr}(A) + 1) A^{m+2}$
  when $\det(A) = 1$.
- `sum_Icc_three_pow`, `sum_Icc_nine_pow`, `sum_Icc_twentySeven_pow`, and
  `sum_Icc_three_pow_general`: closed-form product formulas for $\sum_{k=1}^{3^n} A^k$ for
  $n = 1, 2, 3$ and general $n \in \mathbb{N}$.
- `sum_Icc_eightyOne_unipotentMat`, `sum_Icc_eightyOne_diagTwoMat`,
  `sum_Icc_nine_hyperbolicExMat`, and `errata_hyperbolicExMat_nine_ne`: explicit evaluations
  for unipotent, diagonal, and hyperbolic matrices, together with a formal disproof of the
  printed $(2, 1)$ entry $-208$ (whose true value is $-209$) in the hyperbolic example.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_18061

open scoped BigOperators

section CayleyHamilton

/-- The Cayley–Hamilton identity $A^2 - \mathrm{tr}(A) A + \det(A) I_2 = 0$ for any
$2 \times 2$ matrix over a commutative ring. -/
theorem cayley_hamilton_fin2 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;>
    ring

/-- For a $2 \times 2$ matrix $A$ over a commutative ring with $\det(A) = 1$,
$A + A^3 = \mathrm{tr}(A) A^2$. -/
theorem add_pow_three_eq_trace_smul_sq {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) :
    A + A ^ 3 = A.trace • A ^ 2 := by
  have hch := cayley_hamilton_fin2 A
  rw [hdet, one_smul] at hch
  have hsq : A ^ 2 + 1 = A.trace • A := by
    calc
      A ^ 2 + 1 = (A ^ 2 - A.trace • A + 1) + A.trace • A := by abel
      _ = 0 + A.trace • A := by rw [hch]
      _ = A.trace • A := zero_add _
  calc
    A + A ^ 3 = (A ^ 2 + 1) * A := by
      rw [add_mul, one_mul, ← pow_succ, add_comm]
    _ = (A.trace • A) * A := by rw [hsq]
    _ = A.trace • A ^ 2 := by rw [smul_mul_assoc, sq]

/-- Any three consecutive powers of a $2 \times 2$ matrix $A$ over a commutative ring with
$\det(A) = 1$ satisfy $A^{m+1} + A^{m+2} + A^{m+3} = (\mathrm{tr}(A) + 1) A^{m+2}$. -/
theorem sum_three_consecutive_pow {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (m : ℕ) :
    A ^ (m + 1) + A ^ (m + 2) + A ^ (m + 3) = (A.trace + 1) • A ^ (m + 2) := by
  have h3 := add_pow_three_eq_trace_smul_sq A hdet
  have hmul : A ^ (m + 1) + A ^ (m + 3) = A.trace • A ^ (m + 2) := by
    calc
      A ^ (m + 1) + A ^ (m + 3) = A ^ m * (A + A ^ 3) := by
        rw [mul_add, ← pow_succ, ← pow_add]
      _ = A ^ m * (A.trace • A ^ 2) := by rw [h3]
      _ = A.trace • (A ^ m * A ^ 2) := mul_smul_comm _ _ _
      _ = A.trace • A ^ (m + 2) := by rw [← pow_add]
  calc
    A ^ (m + 1) + A ^ (m + 2) + A ^ (m + 3) =
        (A ^ (m + 1) + A ^ (m + 3)) + A ^ (m + 2) := by abel
    _ = A.trace • A ^ (m + 2) + (1 : R) • A ^ (m + 2) := by rw [hmul, one_smul]
    _ = (A.trace + 1) • A ^ (m + 2) := (add_smul _ _ _).symm

end CayleyHamilton

section GeneralPowerSums

private lemma det_pow_three_pow {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (j : ℕ) :
    (A ^ 3 ^ j).det = 1 := by
  rw [Matrix.det_pow, hdet, one_pow]

private lemma sum_range_three_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (3 * m), f k =
      ∑ j ∈ Finset.range m, (f (3 * j) + f (3 * j + 1) + f (3 * j + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    abel

private lemma sum_range_three_pow_succ {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (n : ℕ) :
    ∑ k ∈ Finset.range (3 ^ (n + 1)), A ^ k =
      (A.trace + 1) • (A * ∑ j ∈ Finset.range (3 ^ n), (A ^ 3) ^ j) := by
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
  rw [hpow, sum_range_three_mul]
  have hterm : ∀ j ∈ Finset.range (3 ^ n),
      A ^ (3 * j) + A ^ (3 * j + 1) + A ^ (3 * j + 2) =
        (A.trace + 1) • (A * (A ^ 3) ^ j) := by
    intro j _
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, pow_zero, pow_one, mul_one]
      have hch := cayley_hamilton_fin2 A
      rw [hdet, one_smul] at hch
      have hsq : A ^ 2 + 1 = A.trace • A := by
        calc
          A ^ 2 + 1 = (A ^ 2 - A.trace • A + 1) + A.trace • A := by abel
          _ = 0 + A.trace • A := by rw [hch]
          _ = A.trace • A := zero_add _
      calc
        1 + A + A ^ 2 = (A ^ 2 + 1) + A := by abel
        _ = A.trace • A + (1 : R) • A := by rw [hsq, one_smul]
        _ = (A.trace + 1) • A := (add_smul _ _ _).symm
    | succ j =>
      rw [show 3 * (j + 1) = 3 * j + 2 + 1 by ring,
        sum_three_consecutive_pow A hdet (3 * j + 2)]
      congr 1
      rw [← pow_mul, ← pow_succ']
      congr 1
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.mul_sum]

private lemma three_pow_odd (m : ℕ) : ∃ q, 3 ^ m = 2 * q + 1 := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    exact ⟨3 * q + 1, by omega⟩

private lemma sum_range_three_pow {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (n : ℕ) :
    ∑ k ∈ Finset.range (3 ^ n), A ^ k =
      (∏ j ∈ Finset.range n, (Matrix.trace (A ^ 3 ^ j) + 1)) •
        A ^ ((3 ^ n - 1) / 2) := by
  induction n generalizing A with
  | zero =>
    simp
  | succ n ih =>
    rw [sum_range_three_pow_succ A hdet n]
    have hdet3 : (A ^ 3).det = 1 := det_pow_three_pow A hdet 1
    rw [ih (A ^ 3) hdet3]
    rw [mul_smul_comm, smul_smul, Finset.prod_range_succ']
    simp only [pow_zero, pow_one]
    have hprod : ∏ k ∈ Finset.range n, (Matrix.trace ((A ^ 3) ^ 3 ^ k) + 1) =
        ∏ k ∈ Finset.range n, (Matrix.trace (A ^ 3 ^ (k + 1)) + 1) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_succ']
    rw [hprod, mul_comm (A.trace + 1)]
    congr 1
    rw [← pow_mul, ← pow_succ']
    congr 1
    rcases three_pow_odd n with ⟨q, hq⟩
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

/-- General closed-form formula for the partial sum of the first $3^n$ powers of a $2 \times 2$
real matrix $A$ with $\det(A) = 1$:
$$\sum_{k=1}^{3^n} A^k = \left(\prod_{j=0}^{n-1} (\mathrm{tr}(A^{3^j}) + 1)\right)
  A^{(3^n + 1)/2}.$$ -/
theorem sum_Icc_three_pow_general (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det = 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (3 ^ n), A ^ k =
      (∏ j ∈ Finset.range n, (Matrix.trace (A ^ 3 ^ j) + 1)) •
        A ^ ((3 ^ n + 1) / 2) := by
  have hshift : ∑ k ∈ Finset.Icc 1 (3 ^ n), A ^ k =
      A * ∑ i ∈ Finset.range (3 ^ n), A ^ i := by
    have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    change ∑ k ∈ Finset.Ico 1 (3 ^ n + 1), A ^ k = _
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : 3 ^ n + 1 - 1 = 3 ^ n := Nat.add_sub_cancel _ 1
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm 1 i, pow_succ']
  rw [hshift, sum_range_three_pow A hdet n, mul_smul_comm, ← pow_succ']
  congr 2
  have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  omega

/-- Closed-form formula for the sum of the first $3$ powers of a $2 \times 2$ real matrix $A$
with $\det(A) = 1$: $\sum_{k=1}^{3} A^k = (\mathrm{tr}(A) + 1) A^2$. -/
theorem sum_Icc_three_pow (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det = 1) :
    ∑ k ∈ Finset.Icc 1 3, A ^ k = (A.trace + 1) • A ^ 2 := by
  have h := sum_Icc_three_pow_general A hdet 1
  simpa using h

/-- Closed-form formula for the sum of the first $9$ powers of a $2 \times 2$ real matrix $A$
with $\det(A) = 1$:
$\sum_{k=1}^{9} A^k = (\mathrm{tr}(A) + 1)(\mathrm{tr}(A^3) + 1) A^5$. -/
theorem sum_Icc_nine_pow (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det = 1) :
    ∑ k ∈ Finset.Icc 1 9, A ^ k =
      ((A.trace + 1) * (Matrix.trace (A ^ 3) + 1)) • A ^ 5 := by
  have h := sum_Icc_three_pow_general A hdet 2
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Closed-form formula for the sum of the first $27$ powers of a $2 \times 2$ real matrix $A$
with $\det(A) = 1$:
$\sum_{k=1}^{27} A^k = (\mathrm{tr}(A) + 1)(\mathrm{tr}(A^3) + 1)
(\mathrm{tr}(A^9) + 1) A^{14}$. -/
theorem sum_Icc_twentySeven_pow (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det = 1) :
    ∑ k ∈ Finset.Icc 1 27, A ^ k =
      ((A.trace + 1) * (Matrix.trace (A ^ 3) + 1) * (Matrix.trace (A ^ 9) + 1)) •
        A ^ 14 := by
  have h := sum_Icc_three_pow_general A hdet 3
  norm_num [Finset.prod_range_succ] at h
  exact h

end GeneralPowerSums

section ExamplesAndErrata

/-- The $2 \times 2$ unipotent Jordan block $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
@[expose] def unipotentMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional equation for `unipotentMat`. -/
theorem unipotentMat_def :
    unipotentMat =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Entry evaluation for `unipotentMat`. -/
@[simp] theorem unipotentMat_apply (i j : Fin 2) :
    unipotentMat i j = if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- The unipotent matrix `unipotentMat` has determinant $1$. -/
theorem det_unipotentMat : unipotentMat.det = 1 := by
  simp [Matrix.det_fin_two]

/-- The $k$-th power of `unipotentMat` is $\begin{pmatrix} 1 & k \\ 0 & 1 \end{pmatrix}$. -/
theorem unipotentMat_pow (k : ℕ) :
    unipotentMat ^ k =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then (k : ℝ) else 0 := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two];
      ring

/-- Evaluation of $\sum_{k=1}^{81} A^k$ for the unipotent matrix $A$, recovering the arithmetic
series sum $\sum_{k=1}^{81} k = 81 \times 41$. -/
theorem sum_Icc_eightyOne_unipotentMat :
    ∑ k ∈ Finset.Icc 1 81, unipotentMat ^ k =
      (3 * 3 * 3 * 3 : ℝ) •
        Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then (41 : ℝ) else 0 := by
  have h := sum_Icc_three_pow_general unipotentMat det_unipotentMat 4
  have h81 : (3 : ℕ) ^ 4 = 81 := by norm_num
  have h41 : (81 + 1) / 2 = 41 := by norm_num
  rw [h81, h41] at h
  rw [h, unipotentMat_pow 41]
  congr 1
  simp [Matrix.trace, unipotentMat_pow]
  norm_num

/-- The diagonal matrix $\begin{pmatrix} 2 & 0 \\ 0 & 1/2 \end{pmatrix}$. -/
@[expose] noncomputable def diagTwoMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0

/-- Definitional equation for `diagTwoMat`. -/
theorem diagTwoMat_def :
    diagTwoMat =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0 :=
  rfl

/-- Entry evaluation for `diagTwoMat`. -/
@[simp] theorem diagTwoMat_apply (i j : Fin 2) :
    diagTwoMat i j =
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0 :=
  rfl

/-- The diagonal matrix `diagTwoMat` has determinant $1$. -/
theorem det_diagTwoMat : diagTwoMat.det = 1 := by
  simp [Matrix.det_fin_two]

/-- The $k$-th power of `diagTwoMat` is $\begin{pmatrix} 2^k & 0 \\ 0 & (1/2)^k \end{pmatrix}$. -/
theorem diagTwoMat_pow (k : ℕ) :
    diagTwoMat ^ k =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (2 : ℝ) ^ k
        else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) ^ k
        else 0 := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, pow_succ]

/-- Evaluation of $\sum_{k=1}^{81} B^k$ for $B = \mathrm{diag}(2, 1/2)$, recovering the
geometric series sum in factored product form. -/
theorem sum_Icc_eightyOne_diagTwoMat :
    ∑ k ∈ Finset.Icc 1 81, diagTwoMat ^ k =
      ((3.5 : ℝ) * ((64 + 1 + 8) / 8) * ((2 ^ 18 + 1 + 2 ^ 9) / 2 ^ 9) *
        ((2 ^ 54 + 1 + 2 ^ 27) / 2 ^ 27)) •
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then (2 : ℝ) ^ 41
          else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) ^ 41
          else 0 := by
  have h := sum_Icc_three_pow_general diagTwoMat det_diagTwoMat 4
  have h81 : (3 : ℕ) ^ 4 = 81 := by norm_num
  have h41 : (81 + 1) / 2 = 41 := by norm_num
  rw [h81, h41] at h
  rw [h, diagTwoMat_pow 41]
  congr 1
  simp [Finset.prod_range_succ, Matrix.trace, diagTwoMat_pow]
  norm_num

/-- The hyperbolic matrix $\begin{pmatrix} 1 & -2 \\ -1 & 3 \end{pmatrix}$. -/
@[expose] def hyperbolicExMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then (-2 : ℝ)
    else if i = 1 ∧ j = 0 then (-1 : ℝ)
    else 3

/-- Definitional equation for `hyperbolicExMat`. -/
theorem hyperbolicExMat_def :
    hyperbolicExMat =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 1 then (-2 : ℝ)
        else if i = 1 ∧ j = 0 then (-1 : ℝ)
        else 3 :=
  rfl

/-- Entry evaluation for `hyperbolicExMat`. -/
@[simp] theorem hyperbolicExMat_apply (i j : Fin 2) :
    hyperbolicExMat i j =
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then (-2 : ℝ)
      else if i = 1 ∧ j = 0 then (-1 : ℝ)
      else 3 :=
  rfl

/-- The hyperbolic matrix `hyperbolicExMat` has determinant $1$. -/
theorem det_hyperbolicExMat : hyperbolicExMat.det = 1 := by
  simp [Matrix.det_fin_two]
  norm_num

/-- Exact evaluation of $\sum_{k=1}^{9} A^k$ for $A = \begin{pmatrix} 1 & -2 \\ -1 & 3
\end{pmatrix}$, showing that the $(2, 1)$ entry of $A^5$ is $-209$. -/
theorem sum_Icc_nine_hyperbolicExMat :
    ∑ k ∈ Finset.Icc 1 9, hyperbolicExMat ^ k =
      (265 : ℝ) •
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then (153 : ℝ)
          else if i = 0 ∧ j = 1 then (-418 : ℝ)
          else if i = 1 ∧ j = 0 then (-209 : ℝ)
          else 571 := by
  rw [sum_Icc_nine_pow hyperbolicExMat det_hyperbolicExMat]
  have htr1 : hyperbolicExMat.trace = 4 := by
    simp [Matrix.trace]
    norm_num
  have hp3 : hyperbolicExMat ^ 3 =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (11 : ℝ)
        else if i = 0 ∧ j = 1 then (-30 : ℝ)
        else if i = 1 ∧ j = 0 then (-15 : ℝ)
        else 41 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have htr3 : Matrix.trace (hyperbolicExMat ^ 3) = 52 := by
    rw [hp3]
    simp [Matrix.trace]
    norm_num
  have hp5 : hyperbolicExMat ^ 5 =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (153 : ℝ)
        else if i = 0 ∧ j = 1 then (-418 : ℝ)
        else if i = 1 ∧ j = 0 then (-209 : ℝ)
        else 571 := by
    have hp5_eq :
        hyperbolicExMat ^ 5 = hyperbolicExMat ^ 3 * hyperbolicExMat * hyperbolicExMat := by
      rw [show (5 : ℕ) = 3 + 1 + 1 by norm_num, pow_add, pow_add, pow_one]
    rw [hp5_eq, hp3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  rw [htr1, htr3, hp5]
  norm_num

/-- Counterexample showing that the $(2, 1)$ entry $-208$ printed in the paper for
$\sum_{k=1}^{9} \begin{pmatrix} 1 & -2 \\ -1 & 3 \end{pmatrix}^k$ is a typographical error for
$-209$. -/
theorem errata_hyperbolicExMat_nine_ne :
    ∑ k ∈ Finset.Icc 1 9, hyperbolicExMat ^ k ≠
      (265 : ℝ) •
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then (153 : ℝ)
          else if i = 0 ∧ j = 1 then (-418 : ℝ)
          else if i = 1 ∧ j = 0 then (-208 : ℝ)
          else 571 := by
  rw [sum_Icc_nine_hyperbolicExMat]
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  simp at h10

end ExamplesAndErrata

end Papers.arxiv_2605_18061
