module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Size
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Binary Size, Matrix Width, and Smith Normal Form Specifications

Foundational definitions and arithmetic bounds for the formalization of
Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
in Lean 4* (`arXiv:2607.22524`), covering Section 2.1--2.2, Lemma 5.1 (`lem:sizebridge`),
determinant and Cramer/adjugate entry-width bounds (Section 7.1), reversible row/column step
certificates (Section 4.1), and canonical reference Smith normal forms via
`TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int`.

## Main definitions

* `integerBitLength`, `matrixHeight`, `matrixBitLength`: binary size measures (Sections 2.2, 7).
* `detWidthBound`: determinant-width bound `D(n, b) = n * (Nat.size n + b) + 2` (`eq:detbound`).
* `PackedIntMatrix`, `PackedSmithOutput`: data-only packed matrix and five-matrix output carriers.
* `SmithCertificate`, `IsSmithNormalForm`: five-matrix certificate `(S, U, U⁻¹, V, V⁻¹)` and
  nonsingular Smith normal form predicate (Section 2.1).
* `ReversibleStep`: reversible elementary transformation `(F, F⁻¹)` with inverse proofs.
* `canonicalSmithMatrix`: canonical reference Smith normal form matrix of a nonsingular square
  integer matrix, grounded in `TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int`.

## Main results

* `binary_size_bridge`: Lemma 5.1 (`lem:sizebridge`), `0 < a → 2 * a ≤ b → a.size < b.size`.
* `bitlen_det_le_detWidthBound`: determinant bit-length bound `bitlen (det A) ≤ D(n, b)`.
* `bitlen_mul_le`: dense matrix product entry width `≤ Nat.size n + l + r`.
* `bitlen_cramer_left_mul_le` and `bitlen_cramer_right_mul_le`: integer Cramer/adjugate width
  bounds for unimodular multipliers and inverses.
* `eq_canonicalSmithMatrix_of_isSmithNormalForm`: uniqueness equating any verified five-matrix
  Smith certificate to `canonicalSmithMatrix`.
-/

public section

namespace Papers.arxiv_2607_22524

open Matrix

/-! ### Binary size and integer bit length -/

/-- Binary bit length of an integer `z`, defined as `Nat.size z.natAbs` (`\bitlen(z)` in
Section 2.2). -/
@[expose] def integerBitLength (z : ℤ) : ℕ :=
  z.natAbs.size

/-- Maximum absolute value `H(A) = max_{i,j} |A_{ij}|` of a square integer matrix
(`eq:matrixheightwidth`), returning `0` for `n = 0`. -/
def matrixHeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n ↦ (A p.1 p.2).natAbs

/-- Binary bit length `matrixBitLength(A) = Nat.size (H(A))` of a square integer matrix
(`eq:matrixheightwidth`). -/
def matrixBitLength {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  (matrixHeight A).size

/-- Determinant-width bound `D(n, b) = n * (Nat.size n + b) + 2` (`eq:detbound`). -/
@[expose] def detWidthBound (n b : ℕ) : ℕ :=
  n * (n.size + b) + 2

/-- Binary-size bridge (Lemma 5.1, `lem:sizebridge`, `main.tex:447-450`):
if `0 < a` and `2 * a ≤ b`, then `Nat.size a < Nat.size b`. -/
theorem binary_size_bridge {a b : ℕ} (ha : 0 < a) (hab : 2 * a ≤ b) :
    a.size < b.size := by
  have hsize_pos : 0 < a.size := Nat.size_pos.mpr ha
  have hpow : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.mp (Nat.sub_lt hsize_pos Nat.zero_lt_one)
  have hpow2 : 2 ^ a.size ≤ b := by
    calc 2 ^ a.size
        = 2 ^ (a.size - 1 + 1) := by rw [Nat.sub_add_cancel hsize_pos]
      _ = 2 * 2 ^ (a.size - 1) := by rw [Nat.pow_succ, mul_comm]
      _ ≤ 2 * a := Nat.mul_le_mul_left 2 hpow
      _ ≤ b := hab
  exact Nat.lt_size.mpr hpow2

/-- `Nat.size n ≤ n` for every natural number `n`. -/
theorem nat_size_le_self (n : ℕ) : n.size ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · have hdiv : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by omega)
      have hstep : (k + 2).size = ((k + 2) / 2).size + 1 := by
        rw [← Nat.div2_val]
        have hne : k + 2 ≠ 0 := by omega
        conv_lhs => rw [← Nat.bit_bodd_div2 (k + 2)]
        rw [Nat.size_bit (by rw [Nat.bit_bodd_div2]; exact hne)]
      have ih1 := ih ((k + 2) / 2) hdiv
      change (k + 2).size ≤ k + 2
      omega

/-- `Nat.size` of a product is at most the sum of the sizes. -/
theorem nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- `Nat.size` of a sum is at most `max a.size b.size + 1`. -/
theorem nat_size_add_le_max_succ (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ, mul_two]
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  omega

/-- `Nat.size` of a sum is at most `a.size + b.size + 1`. -/
theorem nat_size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  have h := nat_size_add_le_max_succ a b
  have hm : max a.size b.size ≤ a.size + b.size :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  omega

/-- For `k ≥ 1`, `Nat.size (a ^ k) ≤ k * b` whenever `a.size ≤ b`. -/
theorem nat_size_pow_le_of_size_le {a b k : ℕ} (hk : 0 < k) (h : a.size ≤ b) :
    (a ^ k).size ≤ k * b := by
  rw [Nat.size_le, mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.size_le.mp h) (Nat.ne_of_gt hk)

/-- `integerBitLength 0 = 0`. -/
@[simp] theorem integerBitLength_zero : integerBitLength 0 = 0 := by
  simp [integerBitLength]

/-- `integerBitLength 1 = 1`. -/
@[simp] theorem integerBitLength_one : integerBitLength 1 = 1 := by
  simp [integerBitLength]

/-- `integerBitLength (-1) = 1`. -/
theorem integerBitLength_neg_one : integerBitLength (-1) = 1 := by
  simp [integerBitLength]

/-- `integerBitLength (-z) = integerBitLength z`. -/
@[simp] theorem integerBitLength_neg (z : ℤ) : integerBitLength (-z) = integerBitLength z := by
  simp [integerBitLength]

/-- `integerBitLength (n : ℤ) = n.size`. -/
@[simp] theorem integerBitLength_natCast (n : ℕ) : integerBitLength (n : ℤ) = n.size := by
  simp [integerBitLength]

/-- `integerBitLength (Int.negSucc k) = (k + 1).size`. -/
@[simp] theorem integerBitLength_negSucc (k : ℕ) :
    integerBitLength (Int.negSucc k) = (k + 1).size := by
  simp [integerBitLength]

/-- Characterizing equation `integerBitLength z = z.natAbs.size`. -/
theorem integerBitLength_eq_natAbs_size (z : ℤ) : integerBitLength z = z.natAbs.size := rfl

/-- Coarse polynomial upper bound `D(n, b) ≤ m * (m + b₂) + 2` for `n ≤ m` and `b ≤ b₂`. -/
theorem detWidthBound_le_mul_add {n m b₁ b₂ : ℕ} (hn : n ≤ m) (hb : b₁ ≤ b₂) :
    detWidthBound n b₁ ≤ m * (m + b₂) + 2 := by
  unfold detWidthBound
  have hs : n.size ≤ n := nat_size_le_self n
  have hm := Nat.mul_le_mul hn (show n.size + b₁ ≤ m + b₂ by omega)
  omega

/-- `integerBitLength z ≤ b ↔ z.natAbs < 2 ^ b`. -/
theorem integerBitLength_le_iff {z : ℤ} {b : ℕ} :
    integerBitLength z ≤ b ↔ z.natAbs < 2 ^ b :=
  Nat.size_le

/-- Strict upper bound `z.natAbs < 2 ^ integerBitLength z`. -/
theorem natAbs_lt_two_pow_integerBitLength (z : ℤ) :
    z.natAbs < 2 ^ integerBitLength z :=
  Nat.lt_size_self z.natAbs

/-- Monotonicity of `integerBitLength` in `natAbs`. -/
theorem integerBitLength_le_of_natAbs_le {x y : ℤ} (h : x.natAbs ≤ y.natAbs) :
    integerBitLength x ≤ integerBitLength y :=
  Nat.size_le_size h

/-- Bit length of a sum of integers. -/
theorem integerBitLength_add_le (x y : ℤ) :
    integerBitLength (x + y) ≤ max (integerBitLength x) (integerBitLength y) + 1 := by
  refine le_trans (Nat.size_le_size (Int.natAbs_add_le x y)) ?_
  exact nat_size_add_le_max_succ x.natAbs y.natAbs

/-- Bit length of a difference of integers. -/
theorem integerBitLength_sub_le (x y : ℤ) :
    integerBitLength (x - y) ≤ max (integerBitLength x) (integerBitLength y) + 1 := by
  rw [sub_eq_add_neg]
  simpa only [integerBitLength_neg] using integerBitLength_add_le x (-y)

/-- Bit length of a product of integers. -/
theorem integerBitLength_mul_le (x y : ℤ) :
    integerBitLength (x * y) ≤ integerBitLength x + integerBitLength y := by
  unfold integerBitLength
  rw [Int.natAbs_mul]
  exact nat_size_mul_le x.natAbs y.natAbs

/-- Bit length of a divisor `d ∣ z` when `z ≠ 0`. -/
theorem integerBitLength_le_of_dvd {d z : ℤ} (hz : z ≠ 0) (hd : d ∣ z) :
    integerBitLength d ≤ integerBitLength z := by
  apply Nat.size_le_size
  have hd_nat : d.natAbs ∣ z.natAbs := Int.natAbs_dvd_natAbs.mpr hd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd_nat

/-- Euclidean quotient never exceeds dividend in magnitude: `(a / d).natAbs ≤ a.natAbs`. -/
theorem natAbs_ediv_le (a d : ℤ) : (a / d).natAbs ≤ a.natAbs := by
  cases a with
  | ofNat m =>
    cases d with
    | ofNat n => exact Nat.div_le_self m n
    | negSucc n =>
      change (-(Int.ofNat (m / (n + 1)))).natAbs ≤ m
      rw [Int.natAbs_neg]
      exact Nat.div_le_self m (n + 1)
  | negSucc m =>
    cases d with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ k =>
        change (Int.negSucc (m / (k + 1))).natAbs ≤ m + 1
        exact Nat.add_le_add_right (Nat.div_le_self m (k + 1)) 1
    | negSucc n =>
      change (Int.ofNat (m / (n + 1) + 1)).natAbs ≤ m + 1
      exact Nat.add_le_add_right (Nat.div_le_self m (n + 1)) 1

/-- Bit length of Euclidean quotient is at most bit length of dividend. -/
theorem integerBitLength_ediv_le (a d : ℤ) :
    integerBitLength (a / d) ≤ integerBitLength a :=
  Nat.size_le_size (natAbs_ediv_le a d)

/-! ### Matrix height and bit-length API -/

/-- Every entry's magnitude is bounded by `matrixHeight A`. -/
theorem natAbs_entry_le_matrixHeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (A i j).natAbs ≤ matrixHeight A :=
  Finset.le_sup (f := fun p : Fin n × Fin n ↦ (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))

/-- Every entry's bit length is bounded by `matrixBitLength A`. -/
theorem integerBitLength_entry_le_matrixBitLength {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : integerBitLength (A i j) ≤ matrixBitLength A :=
  Nat.size_le_size (natAbs_entry_le_matrixHeight A i j)

/-- For `n > 0`, some entry of `A` attains `matrixBitLength A`. -/
theorem exists_entry_integerBitLength_eq_matrixBitLength {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ i j : Fin n, integerBitLength (A i j) = matrixBitLength A := by
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun q : Fin n × Fin n ↦ (A q.1 q.2).natAbs)
  refine ⟨p.1, p.2, ?_⟩
  unfold matrixBitLength matrixHeight integerBitLength
  rw [hp]

/-- Characterization of `matrixBitLength A ≤ b` via entrywise bit lengths. -/
theorem matrixBitLength_le_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {b : ℕ} :
    matrixBitLength A ≤ b ↔ ∀ i j : Fin n, integerBitLength (A i j) ≤ b := by
  constructor
  · intro h i j
    exact le_trans (integerBitLength_entry_le_matrixBitLength A i j) h
  · intro h
    unfold matrixBitLength matrixHeight
    rw [Nat.size_le]
    rcases n with _ | k
    · simp
    · have hlt :
          Finset.univ.sup (fun p : Fin (k + 1) × Fin (k + 1) ↦ (A p.1 p.2).natAbs) < 2 ^ b := by
        rw [Finset.sup_lt_iff (Nat.two_pow_pos b)]
        intro p _
        exact integerBitLength_le_iff.mp (h p.1 p.2)
      exact hlt

/-- `matrixHeight` of a `0 × 0` matrix is `0`. -/
@[simp] theorem matrixHeight_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : matrixHeight A = 0 := by
  simp [matrixHeight]

/-- `matrixBitLength` of a `0 × 0` matrix is `0`. -/
@[simp] theorem matrixBitLength_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : matrixBitLength A = 0 := by
  simp [matrixBitLength]

/-- `matrixBitLength` is invariant under matrix transposition. -/
@[simp] theorem matrixBitLength_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixBitLength Aᵀ = matrixBitLength A := by
  apply le_antisymm
  · rw [matrixBitLength_le_iff]
    intro i j
    exact integerBitLength_entry_le_matrixBitLength A j i
  · rw [matrixBitLength_le_iff]
    intro i j
    exact integerBitLength_entry_le_matrixBitLength Aᵀ j i

/-- `matrixBitLength` of the identity matrix is at most `1`. -/
theorem matrixBitLength_one_le (n : ℕ) : matrixBitLength (1 : Matrix (Fin n) (Fin n) ℤ) ≤ 1 := by
  rw [matrixBitLength_le_iff]
  intro i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- `matrixBitLength` of a matrix is preserved by row/column reindexing via equivalences. -/
theorem matrixBitLength_submatrix_le {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (e₁ e₂ : Fin m → Fin n) :
    matrixBitLength (A.submatrix e₁ e₂) ≤ matrixBitLength A := by
  rw [matrixBitLength_le_iff]
  intro i j
  exact integerBitLength_entry_le_matrixBitLength A (e₁ i) (e₂ j)

private theorem finset_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ k ∈ s, f k).natAbs ≤ ∑ k ∈ s, (f k).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem finset_natAbs_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ k ∈ s, f k).natAbs = ∏ k ∈ s, (f k).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

/-- Entrywise magnitude of a sum over `Fin n`. -/
theorem natAbs_sum_fin_le {n : ℕ} (f : Fin n → ℤ) (B : ℕ) (hf : ∀ k, (f k).natAbs ≤ B) :
    (∑ k : Fin n, f k).natAbs ≤ n * B := by
  have h1 : (∑ k : Fin n, f k).natAbs ≤ ∑ k : Fin n, (f k).natAbs :=
    finset_natAbs_sum_le Finset.univ f
  calc (∑ k : Fin n, f k).natAbs
      ≤ ∑ k : Fin n, (f k).natAbs := h1
    _ ≤ ∑ _k : Fin n, B := Finset.sum_le_sum fun k _ ↦ hf k
    _ = n * B := by simp

/-- Strict sum bound: if `n ≥ 1` and each term has `natAbs < M`, the sum has `natAbs < n * M`. -/
theorem natAbs_sum_fin_lt {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) (M : ℕ)
    (hf : ∀ k, (f k).natAbs < M) :
    (∑ k : Fin n, f k).natAbs < n * M := by
  have h1 : (∑ k : Fin n, f k).natAbs ≤ ∑ k : Fin n, (f k).natAbs :=
    finset_natAbs_sum_le Finset.univ f
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  calc (∑ k : Fin n, f k).natAbs
      ≤ ∑ k : Fin n, (f k).natAbs := h1
    _ < ∑ _k : Fin n, M := Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hf k
    _ = n * M := by simp

/-- Bit length of a sum over `Fin n` where every term has bit length `≤ b` is `≤ n.size + b`. -/
theorem integerBitLength_sum_fin_le {n b : ℕ} (f : Fin n → ℤ)
    (hf : ∀ k, integerBitLength (f k) ≤ b) :
    integerBitLength (∑ k : Fin n, f k) ≤ n.size + b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [integerBitLength_le_iff, pow_add]
    have hlt := natAbs_sum_fin_lt hn f (2 ^ b) (fun k ↦ integerBitLength_le_iff.mp (hf k))
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_size_self n)))

/-- Bit length of a dot product `∑ k : Fin n, u k * v k` with widths `l` and `r` is
at most `n.size + l + r`. -/
theorem integerBitLength_dotProduct_le {n l r : ℕ} (u v : Fin n → ℤ)
    (hu : ∀ k, integerBitLength (u k) ≤ l) (hv : ∀ k, integerBitLength (v k) ≤ r) :
    integerBitLength (∑ k : Fin n, u k * v k) ≤ n.size + l + r := by
  rw [add_assoc]
  apply integerBitLength_sum_fin_le
  intro k
  exact le_trans (integerBitLength_mul_le (u k) (v k)) (Nat.add_le_add (hu k) (hv k))

/-- Matrix product width bound: `matrixBitLength (A * B) ≤ n.size + l + r`. -/
theorem matrixBitLength_mul_le {n l r : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ l) (hB : matrixBitLength B ≤ r) :
    matrixBitLength (A * B) ≤ n.size + l + r := by
  rw [matrixBitLength_le_iff]
  intro i j
  rw [Matrix.mul_apply]
  exact integerBitLength_dotProduct_le (fun k ↦ A i k) (fun k ↦ B k j)
    (fun k ↦ le_trans (integerBitLength_entry_le_matrixBitLength A i k) hA)
    (fun k ↦ le_trans (integerBitLength_entry_le_matrixBitLength B k j) hB)

/-! ### Determinant and Cramer / adjugate bit-length bounds -/

/-- Factorial upper bound `n! ≤ n ^ n`. -/
theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k)

/-- Leibniz determinant magnitude bound `|det A| ≤ n! * H(A)^n`. -/
theorem natAbs_det_le_factorial_mul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.det.natAbs ≤ n.factorial * matrixHeight A ^ n := by
  rw [Matrix.det_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs :=
    finset_natAbs_sum_le Finset.univ _
  refine le_trans hsum ?_
  calc ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin n), matrixHeight A ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs =
            (∏ i : Fin n, A (σ i) i).natAbs := by
          rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        rw [hsign, finset_natAbs_prod_eq]
        calc ∏ i : Fin n, (A (σ i) i).natAbs
            ≤ ∏ _i : Fin n, matrixHeight A :=
              Finset.prod_le_prod fun i _ ↦ natAbs_entry_le_matrixHeight A (σ i) i
          _ = matrixHeight A ^ n := by simp
    _ = n.factorial * matrixHeight A ^ n := by
        simp [Fintype.card_perm, Fintype.card_fin]

/-- Strict determinant magnitude bound `|det A| < 2 ^ (n * (n.size + b))` for `n ≥ 1` when
`matrixBitLength A ≤ b`. -/
theorem natAbs_det_lt_two_pow {n b : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ b) :
    A.det.natAbs < 2 ^ (n * (n.size + b)) := by
  have hdet := natAbs_det_le_factorial_mul_pow A
  have hfac : n.factorial ≤ n ^ n := factorial_le_pow_self n
  have hH : matrixHeight A < 2 ^ b := Nat.size_le.mp hA
  have hn_lt : n < 2 ^ n.size := Nat.lt_size_self n
  have hprod : n * matrixHeight A < 2 ^ (n.size + b) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' hn_lt hH
  calc A.det.natAbs
      ≤ n.factorial * matrixHeight A ^ n := hdet
    _ ≤ n ^ n * matrixHeight A ^ n := Nat.mul_le_mul_right _ hfac
    _ = (n * matrixHeight A) ^ n := (Nat.mul_pow n (matrixHeight A) n).symm
    _ < (2 ^ (n.size + b)) ^ n := Nat.pow_lt_pow_left hprod (Nat.ne_of_gt hn)
    _ = 2 ^ (n * (n.size + b)) := by rw [← pow_mul, mul_comm]

/-- Determinant bit-length bound `bitlen (det A) ≤ D(n, b) = n * (n.size + b) + 2`
(`eq:detbound`). -/
theorem integerBitLength_det_le_detWidthBound {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : matrixBitLength A ≤ b) :
    integerBitLength A.det ≤ detWidthBound n b := by
  unfold detWidthBound
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.det_fin_zero]
  · rw [integerBitLength_le_iff]
    exact lt_of_lt_of_le (natAbs_det_lt_two_pow hn hA)
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2))

/-- Monotonicity of `detWidthBound` in both arguments. -/
theorem detWidthBound_mono {n₁ n₂ b₁ b₂ : ℕ} (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    detWidthBound n₁ b₁ ≤ detWidthBound n₂ b₂ := by
  unfold detWidthBound
  have hs : n₁.size ≤ n₂.size := Nat.size_le_size hn
  have h1 : n₁ * (n₁.size + b₁) ≤ n₂ * (n₂.size + b₂) :=
    Nat.mul_le_mul hn (Nat.add_le_add hs hb)
  omega

/-- Adjugate entry equals signed minor determinant on `Fin (k + 1)`. -/
theorem natAbs_adjugate_apply_eq_minor {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (i j : Fin (k + 1)) :
    (A.adjugate i j).natAbs = (A.submatrix j.succAbove i.succAbove).det.natAbs := by
  rw [Matrix.adjugate_apply]
  have hdet := Matrix.det_succ_row (A.updateRow j (Pi.single i 1)) j
  rw [hdet]
  have hsum : (∑ c : Fin (k + 1),
      (-1 : ℤ) ^ (j.val + c.val) * (A.updateRow j (Pi.single i 1)) j c *
      ((A.updateRow j (Pi.single i 1)).submatrix j.succAbove c.succAbove).det) =
      (-1 : ℤ) ^ (j.val + i.val) *
      (A.submatrix j.succAbove i.succAbove).det := by
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      congr 2
      ext r c
      simp [Matrix.submatrix_apply]
    · intro c _ hci
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hci]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, Int.natAbs_mul]
  have hsign : ((-1 : ℤ) ^ (j.val + i.val)).natAbs = 1 := by simp
  rw [hsign, one_mul]

/-- Adjugate entry bit-length bound: `bitlen (adj A i j) ≤ D(k, b)` on `Fin (k + 1)`. -/
theorem integerBitLength_adjugate_le {k b : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : matrixBitLength A ≤ b) (i j : Fin (k + 1)) :
    integerBitLength (A.adjugate i j) ≤ detWidthBound k b := by
  unfold integerBitLength
  rw [natAbs_adjugate_apply_eq_minor]
  have hsub : matrixBitLength (A.submatrix j.succAbove i.succAbove) ≤ b :=
    le_trans (matrixBitLength_submatrix_le A j.succAbove i.succAbove) hA
  exact integerBitLength_det_le_detWidthBound hsub

/-- Tighter adjugate entry magnitude bound for `k ≥ 1`: `|adj A i j| < 2 ^ (k * (k.size + b))`. -/
theorem natAbs_adjugate_lt_two_pow {k b : ℕ} (hk : 0 < k)
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} (hA : matrixBitLength A ≤ b)
    (i j : Fin (k + 1)) :
    (A.adjugate i j).natAbs < 2 ^ (k * (k.size + b)) := by
  rw [natAbs_adjugate_apply_eq_minor]
  have hsub : matrixBitLength (A.submatrix j.succAbove i.succAbove) ≤ b :=
    le_trans (matrixBitLength_submatrix_le A j.succAbove i.succAbove) hA
  exact natAbs_det_lt_two_pow hk hsub

/-- Integer Cramer bound for left multiplier `U * A = B` with `det A ≠ 0`:
`matrixBitLength U ≤ (k + 1).size + bB + D(k, bA)`. -/
theorem matrixBitLength_of_mul_eq {k bA bB : ℕ}
    {U A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hdet : A.det ≠ 0) (hUA : U * A = B)
    (hA : matrixBitLength A ≤ bA) (hB : matrixBitLength B ≤ bB) :
    matrixBitLength U ≤ (k + 1).size + bB + detWidthBound k bA := by
  have heq : A.det • U = B * A.adjugate := by
    calc A.det • U
        = U * (A.det • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)) := by
            rw [Matrix.mul_smul, mul_one]
      _ = U * (A * A.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (U * A) * A.adjugate := by rw [Matrix.mul_assoc]
      _ = B * A.adjugate := by rw [hUA]
  have hdet_pos : 1 ≤ A.det.natAbs := Int.natAbs_pos.mpr hdet
  rw [matrixBitLength_le_iff]
  intro i j
  have hentry : A.det * U i j = (B * A.adjugate) i j := by
    have := congr_fun (congr_fun heq i) j
    simpa [Matrix.smul_apply] using this
  have hle : (U i j).natAbs ≤ ((B * A.adjugate) i j).natAbs := by
    calc (U i j).natAbs
        = 1 * (U i j).natAbs := (one_mul _).symm
      _ ≤ A.det.natAbs * (U i j).natAbs := Nat.mul_le_mul_right _ hdet_pos
      _ = (A.det * U i j).natAbs := (Int.natAbs_mul _ _).symm
      _ = ((B * A.adjugate) i j).natAbs := by rw [hentry]
  have hadj : matrixBitLength A.adjugate ≤ detWidthBound k bA :=
    matrixBitLength_le_iff.mpr fun r c ↦ integerBitLength_adjugate_le hA r c
  exact le_trans (Nat.size_le_size hle)
    (le_trans (integerBitLength_entry_le_matrixBitLength (B * A.adjugate) i j)
      (matrixBitLength_mul_le hB hadj))

/-- Variant of the integer Cramer bound matching `U_P(k + 1, b)` and `I_P(k + 1, b)`:
`matrixBitLength U ≤ (k + 1) + bB + k * (k + bA) + 2`. -/
theorem matrixBitLength_of_mul_eq_coarse {k bA bB : ℕ}
    {U A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hdet : A.det ≠ 0) (hUA : U * A = B)
    (hA : matrixBitLength A ≤ bA) (hB : matrixBitLength B ≤ bB) :
    matrixBitLength U ≤ (k + 1) + bB + k * (k + bA) + 2 := by
  have h1 := matrixBitLength_of_mul_eq hdet hUA hA hB
  unfold detWidthBound at h1
  have hs1 : (k + 1).size ≤ k + 1 := nat_size_le_self (k + 1)
  have hs2 : k.size ≤ k := nat_size_le_self k
  have hm : k * (k.size + bA) ≤ k * (k + bA) := Nat.mul_le_mul_left k (Nat.add_le_add_right hs2 bA)
  omega

/-- Cramer bound for a column multiplied by `H * A⁻¹` where `H` is upper-triangular HNF
with `U * A = H` and `0 ≤ H i r ≤ |det A|`. Gives `|((U *ᵥ v) i)| ≤ t * t! * max(H(A), max|v|)^t`.
In bit lengths: `bitlen ((U *ᵥ v) i) ≤ 2 * b + 2 * t + 2 * t * (t + b) + 4`. -/
theorem integerBitLength_hnf_col_cramer {t b : ℕ}
    {U A H : Matrix (Fin t) (Fin t) ℤ} {v : Fin t → ℤ}
    (hdet : A.det ≠ 0) (hUA : U * A = H)
    (hH_bound : ∀ i r : Fin t, (H i r).natAbs ≤ A.det.natAbs)
    (hA : matrixBitLength A ≤ b)
    (hv : ∀ r : Fin t, integerBitLength (v r) ≤ b)
    (i : Fin t) :
    integerBitLength ((U *ᵥ v) i) ≤ 2 * b + 2 * t + 2 * t * (t + b) + 4 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Fin.elim0 i
  · have heq : A.det • (U *ᵥ v) = H *ᵥ (A.cramer v) := by
      calc A.det • (U *ᵥ v)
          = (A.det • U) *ᵥ v := by rw [Matrix.smul_mulVec]
        _ = (U * (A.det • (1 : Matrix (Fin t) (Fin t) ℤ))) *ᵥ v := by
            rw [Matrix.mul_smul, mul_one]
        _ = (U * (A * A.adjugate)) *ᵥ v := by rw [Matrix.mul_adjugate]
        _ = (H * A.adjugate) *ᵥ v := by rw [← Matrix.mul_assoc, hUA]
        _ = H *ᵥ (A.adjugate *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = H *ᵥ (A.cramer v) := by rw [Matrix.cramer_eq_adjugate_mulVec]
    have hcomp : A.det * (U *ᵥ v) i = ∑ r : Fin t, H i r * (A.updateCol r v).det := by
      have := congr_fun heq i
      simpa [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.cramer_apply] using this
    have hcramer_lt : ∀ r : Fin t, (A.updateCol r v).det.natAbs < 2 ^ (t * (t.size + b)) := by
      intro r
      apply natAbs_det_lt_two_pow ht
      rw [matrixBitLength_le_iff]
      intro row col
      by_cases hcol : col = r
      · subst hcol
        simpa [Matrix.updateCol_self] using hv row
      · simpa [Matrix.updateCol_ne hcol] using
          le_trans (integerBitLength_entry_le_matrixBitLength A row col) hA
    have hdet_pos : 0 < A.det.natAbs := Int.natAbs_pos.mpr hdet
    have hsum_lt : A.det.natAbs * ((U *ᵥ v) i).natAbs <
        A.det.natAbs * (t * 2 ^ (t * (t.size + b))) := by
      rw [← Int.natAbs_mul, hcomp]
      have htri : (∑ r : Fin t, H i r * (A.updateCol r v).det).natAbs ≤
          ∑ r : Fin t, (H i r * (A.updateCol r v).det).natAbs :=
        finset_natAbs_sum_le Finset.univ _
      have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
      calc (∑ r : Fin t, H i r * (A.updateCol r v).det).natAbs
          ≤ ∑ r : Fin t, (H i r * (A.updateCol r v).det).natAbs := htri
        _ < ∑ _r : Fin t, A.det.natAbs * 2 ^ (t * (t.size + b)) := by
            refine Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ ?_
            rw [Int.natAbs_mul]
            exact lt_of_le_of_lt
              (Nat.mul_le_mul_right _ (hH_bound i r))
              (Nat.mul_lt_mul_of_pos_left (hcramer_lt r) hdet_pos)
        _ = t * (A.det.natAbs * 2 ^ (t * (t.size + b))) := by simp
        _ = A.det.natAbs * (t * 2 ^ (t * (t.size + b))) := by ring
    have hcancel : ((U *ᵥ v) i).natAbs < t * 2 ^ (t * (t.size + b)) :=
      Nat.lt_of_mul_lt_mul_left hsum_lt
    rw [integerBitLength_le_iff]
    have ht_lt : t < 2 ^ t.size := Nat.lt_size_self t
    have hpow_lt : t * 2 ^ (t * (t.size + b)) < 2 ^ (t.size + t * (t.size + b)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right ht_lt (Nat.two_pow_pos _)
    have hexp : t.size + t * (t.size + b) ≤ 2 * b + 2 * t + 2 * t * (t + b) + 4 := by
      have hs : t.size ≤ t := nat_size_le_self t
      have hm : t * (t.size + b) ≤ t * (t + b) := Nat.mul_le_mul_left t (Nat.add_le_add_right hs b)
      have h2 : t * (t + b) ≤ 2 * t * (t + b) := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact lt_of_lt_of_le (lt_trans hcancel hpow_lt) (Nat.pow_le_pow_right (by omega) hexp)

/-! ### Packed matrices, Smith normal form, reversible steps, and canonical reference -/

/-- A square integer matrix bundled with its dimension, used by the binary matrix codec
(Section 2.3). -/
@[ext] structure PackedIntMatrix where
  /-- Matrix order `n`. -/
  dim : ℕ
  /-- Square `n × n` integer matrix entries. -/
  matrix : Matrix (Fin dim) (Fin dim) ℤ

/-- Data-only five-matrix output record `(S, U, U⁻¹, V, V⁻¹)` serialized by the output codec
(Section 2.3). Proof fields are not serialized. -/
@[ext] structure PackedSmithOutput where
  /-- Dimension `n` of all five matrices. -/
  dim : ℕ
  /-- Smith normal form matrix `S`. -/
  smith : Matrix (Fin dim) (Fin dim) ℤ
  /-- Left unimodular multiplier `U`. -/
  leftMul : Matrix (Fin dim) (Fin dim) ℤ
  /-- Explicit inverse `U⁻¹`. -/
  leftInv : Matrix (Fin dim) (Fin dim) ℤ
  /-- Right unimodular multiplier `V`. -/
  rightMul : Matrix (Fin dim) (Fin dim) ℤ
  /-- Explicit inverse `V⁻¹`. -/
  rightInv : Matrix (Fin dim) (Fin dim) ℤ

/-- Nonsingular square Smith normal form predicate: `S` is diagonal with strictly positive
diagonal entries forming a divisibility chain `0 < S 0 0 ∣ S 1 1 ∣ ⋯ ∣ S (n-1) (n-1)`
(Section 1, Section 2.1). -/
structure IsSmithNormalForm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- All off-diagonal entries vanish. -/
  off_diag_zero : ∀ ⦃i j : Fin n⦄, i ≠ j → S i j = 0
  /-- Every diagonal entry is strictly positive. -/
  diag_pos : ∀ i : Fin n, 0 < S i i
  /-- Diagonal entries form a divisibility chain. -/
  diag_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → S i i ∣ S j j

/-- A matrix satisfying `IsSmithNormalForm` equals `Matrix.diagonal (fun i ↦ S i i)`. -/
theorem IsSmithNormalForm.eq_diagonal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSmithNormalForm S) : S = Matrix.diagonal (fun i ↦ S i i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, hS.off_diag_zero h]

/-- Five-matrix data record `(S, U, U⁻¹, V, V⁻¹)` returned by the Kannan--Bachem algorithm
(Section 2.1). -/
@[ext] structure SmithData (n : ℕ) where
  /-- Candidate Smith normal form matrix `S`. -/
  smith : Matrix (Fin n) (Fin n) ℤ
  /-- Left multiplier `U`. -/
  leftMul : Matrix (Fin n) (Fin n) ℤ
  /-- Explicit left inverse `U⁻¹`. -/
  leftInv : Matrix (Fin n) (Fin n) ℤ
  /-- Right multiplier `V`. -/
  rightMul : Matrix (Fin n) (Fin n) ℤ
  /-- Explicit right inverse `V⁻¹`. -/
  rightInv : Matrix (Fin n) (Fin n) ℤ

/-- Pack a `SmithData n` into a dimension-tagged `PackedSmithOutput`. -/
@[expose] def SmithData.toPacked {n : ℕ} (d : SmithData n) : PackedSmithOutput :=
  ⟨n, d.smith, d.leftMul, d.leftInv, d.rightMul, d.rightInv⟩

/-- Two-sided unimodular equivalence certificate (`eq:forward`--`eq:vinv`) for a `SmithData n`
applied to an input matrix `A`. -/
structure IsTwoSidedCert {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : SmithData n) : Prop where
  /-- Forward transformation equation `U * A * V = S` (`eq:forward`). -/
  forward : d.leftMul * A * d.rightMul = d.smith
  /-- Reverse transformation equation `U⁻¹ * S * V⁻¹ = A` (`eq:backward`). -/
  backward : d.leftInv * d.smith * d.rightInv = A
  /-- Left-inverse identity `U⁻¹ * U = I` (`eq:uinv`). -/
  left_inv_mul : d.leftInv * d.leftMul = 1
  /-- Right-inverse identity `U * U⁻¹ = I` (`eq:uinv`). -/
  left_mul_inv : d.leftMul * d.leftInv = 1
  /-- Left-inverse identity `V⁻¹ * V = I` (`eq:vinv`). -/
  right_inv_mul : d.rightInv * d.rightMul = 1
  /-- Right-inverse identity `V * V⁻¹ = I` (`eq:vinv`). -/
  right_mul_inv : d.rightMul * d.rightInv = 1

/-- Reverse transformation equation `U⁻¹ * S * V⁻¹ = A` follows from `U * A * V = S` and the
inverse identities. -/
theorem IsTwoSidedCert.mk_of_forward {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : SmithData n}
    (hforw : d.leftMul * A * d.rightMul = d.smith)
    (hl1 : d.leftInv * d.leftMul = 1) (hl2 : d.leftMul * d.leftInv = 1)
    (hr1 : d.rightInv * d.rightMul = 1) (hr2 : d.rightMul * d.rightInv = 1) :
    IsTwoSidedCert A d where
  forward := hforw
  backward := by
    calc d.leftInv * d.smith * d.rightInv
        = d.leftInv * (d.leftMul * A * d.rightMul) * d.rightInv := by rw [hforw]
      _ = (d.leftInv * d.leftMul) * A * (d.rightMul * d.rightInv) := by simp only [Matrix.mul_assoc]
      _ = 1 * A * 1 := by rw [hl1, hr2]
      _ = A := by simp
  left_inv_mul := hl1
  left_mul_inv := hl2
  right_inv_mul := hr1
  right_mul_inv := hr2

/-- Any two-sided certificate preserves absolute value of determinant: `|det S| = |det A|`. -/
theorem IsTwoSidedCert.natAbs_det_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : SmithData n}
    (hc : IsTwoSidedCert A d) : d.smith.det.natAbs = A.det.natAbs := by
  have hu : d.leftMul.det.natAbs = 1 := by
    have h1 : d.leftMul.det * d.leftInv.det = 1 := by
      rw [← Matrix.det_mul, hc.left_mul_inv, Matrix.det_one]
    have h2 : d.leftMul.det.natAbs * d.leftInv.det.natAbs = 1 := by
      rw [← Int.natAbs_mul, h1]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h2
  have hv : d.rightMul.det.natAbs = 1 := by
    have h1 : d.rightMul.det * d.rightInv.det = 1 := by
      rw [← Matrix.det_mul, hc.right_mul_inv, Matrix.det_one]
    have h2 : d.rightMul.det.natAbs * d.rightInv.det.natAbs = 1 := by
      rw [← Int.natAbs_mul, h1]; rfl
    exact Nat.eq_one_of_mul_eq_one_right h2
  rw [← hc.forward, Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul, hu, hv]
  simp

/-- In particular, a two-sided certificate preserves nonsingularity. -/
theorem IsTwoSidedCert.det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : SmithData n}
    (hc : IsTwoSidedCert A d) (hA : A.det ≠ 0) : d.smith.det ≠ 0 := by
  intro h0
  have := hc.natAbs_det_eq
  rw [h0] at this
  exact hA (Int.natAbs_eq_zero.mp this.symm)

/-- A reversible elementary matrix step `(F, F⁻¹)` with proofs `F⁻¹ * F = I` and `F * F⁻¹ = I`
(Section 4.1). -/
structure ReversibleStep (n : ℕ) where
  /-- Forward matrix `F`. -/
  fwd : Matrix (Fin n) (Fin n) ℤ
  /-- Inverse matrix `F⁻¹`. -/
  inv : Matrix (Fin n) (Fin n) ℤ
  /-- Left-inverse identity `F⁻¹ * F = I`. -/
  inv_mul : inv * fwd = 1
  /-- Right-inverse identity `F * F⁻¹ = I`. -/
  mul_inv : fwd * inv = 1

/-- Identity reversible step. -/
def ReversibleStep.id (n : ℕ) : ReversibleStep n where
  fwd := 1
  inv := 1
  inv_mul := Matrix.one_mul 1
  mul_inv := Matrix.one_mul 1

/-- Transpose of a reversible step (converts row steps to column steps). -/
def ReversibleStep.transpose {n : ℕ} (s : ReversibleStep n) : ReversibleStep n where
  fwd := s.fwdᵀ
  inv := s.invᵀ
  inv_mul := by rw [← Matrix.transpose_mul, s.mul_inv, Matrix.transpose_one]
  mul_inv := by rw [← Matrix.transpose_mul, s.inv_mul, Matrix.transpose_one]

/-- Composition of two reversible steps (`s₂` applied after `s₁`, so forward is `s₂ * s₁`
and inverse is `s₁⁻¹ * s₂⁻¹`). -/
def ReversibleStep.comp {n : ℕ} (s₂ s₁ : ReversibleStep n) : ReversibleStep n where
  fwd := s₂.fwd * s₁.fwd
  inv := s₁.inv * s₂.inv
  inv_mul := by
    calc s₁.inv * s₂.inv * (s₂.fwd * s₁.fwd)
        = s₁.inv * (s₂.inv * s₂.fwd) * s₁.fwd := by simp only [Matrix.mul_assoc]
      _ = s₁.inv * 1 * s₁.fwd := by rw [s₂.inv_mul]
      _ = 1 := by rw [Matrix.mul_one, s₁.inv_mul]
  mul_inv := by
    calc s₂.fwd * s₁.fwd * (s₁.inv * s₂.inv)
        = s₂.fwd * (s₁.fwd * s₁.inv) * s₂.inv := by simp only [Matrix.mul_assoc]
      _ = s₂.fwd * 1 * s₂.inv := by rw [s₁.mul_inv]
      _ = 1 := by rw [Matrix.mul_one, s₂.mul_inv]

/-- Canonical reference Smith normal form matrix of a nonsingular square integer matrix `A`,
defined directly from `TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int`. -/
noncomputable def canonicalSmithMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (A.exists_smith_normal_form_of_det_ne_zero hA).choose_spec.choose_spec.choose

/-- `canonicalSmithMatrix A hA` satisfies `IsSmithNormalForm`. -/
theorem canonicalSmithMatrix_isSmithNormalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) : IsSmithNormalForm (canonicalSmithMatrix A hA) := by
  have hspec :=
    (A.exists_smith_normal_form_of_det_ne_zero hA).choose_spec.choose_spec.choose_spec
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact Matrix.diagonal_apply_ne _ hij
  · intro i
    simpa [canonicalSmithMatrix] using hspec.1 i
  · intro i j hij
    simpa [canonicalSmithMatrix] using hspec.2.1 hij

/-- Any verified two-sided certificate whose target `S` satisfies `IsSmithNormalForm` agrees
with `canonicalSmithMatrix A hA` (uniqueness of normalized Smith normal forms via
`TauCeti`'s `Matrix.smith_normal_form_unique`). -/
theorem eq_canonicalSmithMatrix_of_isSmithNormalForm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0)
    {d : SmithData n} (hc : IsTwoSidedCert A d) (hS : IsSmithNormalForm d.smith) :
    d.smith = canonicalSmithMatrix A hA := by
  set ex := A.exists_smith_normal_form_of_det_ne_zero hA
  set L₀ : GeneralLinearGroup (Fin n) ℤ := ex.choose
  set R₀ : GeneralLinearGroup (Fin n) ℤ := ex.choose_spec.choose
  set s₀ : Fin n → ℤ := ex.choose_spec.choose_spec.choose
  have hspec := ex.choose_spec.choose_spec.choose_spec
  let Ugl : GeneralLinearGroup (Fin n) ℤ :=
    ⟨d.leftMul, d.leftInv, hc.left_mul_inv, hc.left_inv_mul⟩
  let Vgl : GeneralLinearGroup (Fin n) ℤ :=
    ⟨d.rightMul, d.rightInv, hc.right_mul_inv, hc.right_inv_mul⟩
  have hdiag : d.smith = Matrix.diagonal (fun i ↦ d.smith i i) := hS.eq_diagonal
  have hequiv : ((L₀ * Ugl⁻¹ : GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
      Matrix.diagonal (fun i ↦ d.smith i i) *
      ((Vgl⁻¹ * R₀ : GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.diagonal s₀ := by
    simp only [Units.val_mul]
    have hUinv : ((Ugl⁻¹ : GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
        d.leftInv := rfl
    have hVinv : ((Vgl⁻¹ : GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
        d.rightInv := rfl
    rw [hUinv, hVinv, ← hdiag]
    calc (L₀ : Matrix _ _ ℤ) * d.leftInv * d.smith * (d.rightInv * (R₀ : Matrix _ _ ℤ))
        = (L₀ : Matrix _ _ ℤ) * (d.leftInv * d.smith * d.rightInv) * (R₀ : Matrix _ _ ℤ) := by
            simp only [Matrix.mul_assoc]
      _ = (L₀ : Matrix _ _ ℤ) * A * (R₀ : Matrix _ _ ℤ) := by rw [hc.backward]
      _ = Matrix.diagonal s₀ := hspec.2.2
  have huniq : (fun i ↦ d.smith i i) = s₀ :=
    Matrix.smith_normal_form_unique
      (fun i ↦ le_of_lt (hS.diag_pos i))
      (fun i ↦ le_of_lt (hspec.1 i))
      hS.diag_dvd
      hspec.2.1
      (L₀ * Ugl⁻¹)
      (Vgl⁻¹ * R₀)
      hequiv
  rw [hdiag, huniq]
  rfl

/-- Every diagonal entry of a nonsingular Smith normal form `S` divides `|det S|`, hence
`matrixBitLength S ≤ integerBitLength S.det`. -/
theorem matrixBitLength_le_of_isSmithNormalForm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSmithNormalForm S) :
    matrixBitLength S ≤ integerBitLength S.det := by
  have hdet : S.det = ∏ k : Fin n, S k k := by
    conv_lhs => rw [hS.eq_diagonal]
    rw [Matrix.det_diagonal]
  have hdet_pos : 0 < S.det := by
    rw [hdet]
    exact Finset.prod_pos fun k _ ↦ hS.diag_pos k
  rw [matrixBitLength_le_iff]
  intro i j
  by_cases h : i = j
  · subst h
    have hdvd : S i i ∣ S.det := by
      rw [hdet]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact integerBitLength_le_of_dvd (ne_of_gt hdet_pos) hdvd
  · rw [hS.off_diag_zero h, integerBitLength_zero]
    exact Nat.zero_le _

end Papers.arxiv_2607_22524

end
