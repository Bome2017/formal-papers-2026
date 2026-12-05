module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, "Secure and Parallel
   Determinant Computation for Large-Scale Matrices in Edge Environments", arXiv:2605.22039,
   https://arxiv.org/abs/2605.22039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Panth Rotation Theorem (PRT)

Formalization of Section 2.1 ("Panth Rotation Theorem (PRT)", `main.tex:260-381`) of
Prajwal Panth, *Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge
Environments* (`arXiv:2605.22039`).

## Main definitions

- `Papers.arxiv_2605_22039.rotate90`, `rotate180`, `rotate270`, `rotate360`: clockwise
  quarter-turn rotations of an `n × n` matrix matching `main.tex:281-321, 328-375`.
- `Papers.arxiv_2605_22039.rotateQuarter`: iterated `k`-fold clockwise `90°` rotation.

## Main results

- `Papers.arxiv_2605_22039.det_rotate90`: `det (R_{90°}(X)) = (-1)^(n / 2) * det X`
  (`main.tex:334`).
- `Papers.arxiv_2605_22039.det_rotate180`: `det (R_{180°}(X)) = det X` (`main.tex:351`).
- `Papers.arxiv_2605_22039.det_rotate270`: `det (R_{270°}(X)) = (-1)^(n / 2) * det X`
  (`main.tex:361`).
- `Papers.arxiv_2605_22039.det_rotate360`: `det (R_{360°}(X)) = det X` (`main.tex:374`).
- `Papers.arxiv_2605_22039.det_rotateQuarter`: unified `(-1)^(k * (n / 2)) * det X` formula.
- `Papers.arxiv_2605_22039.panth_rotation_theorem`: full modulo-4 sign classification
  (`main.tex:264-277`).
- `Papers.arxiv_2605_22039.abs_det_rotateQuarter`: invariance of `|det X|` under all
  quarter-turn rotations (`main.tex:261, 380`).
-/

public section

namespace Papers.arxiv_2605_22039

section Definitions

variable {n : ℕ} {R : Type*}

/-- Clockwise `90°` rotation of an `n × n` matrix: transpose followed by column reversal,
`(R_{90°}(X))_{i,j} = X_{rev j, i}` (`main.tex:294-300, 328`). -/
def rotate90 (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ X (Fin.rev j) i

/-- Clockwise `180°` rotation of an `n × n` matrix: reversal of both rows and columns,
`(R_{180°}(X))_{i,j} = X_{rev i, rev j}` (`main.tex:304-310, 345`). -/
def rotate180 (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ X (Fin.rev i) (Fin.rev j)

/-- Clockwise `270°` rotation of an `n × n` matrix: `(R_{270°}(X))_{i,j} = X_{j, rev i}`
(`main.tex:314-320, 357`). -/
def rotate270 (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ X j (Fin.rev i)

/-- Clockwise `360°` rotation of an `n × n` matrix, returning `X` (`main.tex:372`). -/
def rotate360 (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  X

/-- Iterated `k`-fold clockwise `90°` rotation of an `n × n` matrix. -/
def rotateQuarter (k : ℕ) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  rotate90^[k] X

/-- Entry formula for `rotate90`. -/
theorem rotate90_apply (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rotate90 X i j = X (Fin.rev j) i := by
  rfl

/-- Entry formula for `rotate180`. -/
theorem rotate180_apply (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rotate180 X i j = X (Fin.rev i) (Fin.rev j) := by
  rfl

/-- Entry formula for `rotate270`. -/
theorem rotate270_apply (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rotate270 X i j = X j (Fin.rev i) := by
  rfl

/-- Entry formula for `rotate360`. -/
theorem rotate360_apply (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rotate360 X i j = X i j := by
  rfl

/-- `rotate90` equals transpose followed by column reversal (`main.tex:328`). -/
theorem rotate90_eq_transpose_submatrix (X : Matrix (Fin n) (Fin n) R) :
    rotate90 X = X.transpose.submatrix id Fin.revPerm := by
  ext i j
  rfl

/-- `rotate180` equals reversing both rows and columns (`main.tex:345`). -/
theorem rotate180_eq_submatrix (X : Matrix (Fin n) (Fin n) R) :
    rotate180 X = X.submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  rfl

/-- Applying `rotate90` twice produces `rotate180`. -/
theorem rotate90_rotate90 (X : Matrix (Fin n) (Fin n) R) :
    rotate90 (rotate90 X) = rotate180 X := by
  ext i j
  rfl

/-- Applying `rotate90` after `rotate180` produces `rotate270`. -/
theorem rotate90_rotate180 (X : Matrix (Fin n) (Fin n) R) :
    rotate90 (rotate180 X) = rotate270 X := by
  ext i j
  simp only [rotate90_apply, rotate180_apply, rotate270_apply, Fin.rev_rev]

/-- Applying `rotate90` after `rotate270` returns the original matrix (`rotate360`). -/
theorem rotate90_rotate270 (X : Matrix (Fin n) (Fin n) R) :
    rotate90 (rotate270 X) = X := by
  ext i j
  simp only [rotate90_apply, rotate270_apply, Fin.rev_rev]

/-- Applying `rotate270` after `rotate90` returns the original matrix. -/
theorem rotate270_rotate90 (X : Matrix (Fin n) (Fin n) R) :
    rotate270 (rotate90 X) = X := by
  ext i j
  simp only [rotate270_apply, rotate90_apply, Fin.rev_rev]

/-- `rotate180` is an involution. -/
theorem rotate180_rotate180 (X : Matrix (Fin n) (Fin n) R) :
    rotate180 (rotate180 X) = X := by
  ext i j
  simp only [rotate180_apply, Fin.rev_rev]

/-- Zero quarter-turn rotations leave `X` unchanged. -/
@[simp]
theorem rotateQuarter_zero (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter 0 X = X := by
  rfl

/-- Successor step of iterated `90°` rotation. -/
@[simp]
theorem rotateQuarter_succ (k : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter (k + 1) X = rotate90 (rotateQuarter k X) :=
  Function.iterate_succ_apply' rotate90 k X

/-- One quarter-turn rotation equals `rotate90`. -/
theorem rotateQuarter_one (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter 1 X = rotate90 X := by
  rfl

/-- Two quarter-turn rotations equal `rotate180`. -/
theorem rotateQuarter_two (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter 2 X = rotate180 X :=
  rotate90_rotate90 X

/-- Three quarter-turn rotations equal `rotate270`. -/
theorem rotateQuarter_three (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter 3 X = rotate270 X :=
  rotate90_rotate180 X

/-- Four quarter-turn rotations return `X` (`rotate360`). -/
theorem rotateQuarter_four (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter 4 X = X := by
  rw [rotateQuarter_succ, rotateQuarter_three, rotate90_rotate270]

/-- Composition law for iterated quarter-turn rotations. -/
theorem rotateQuarter_add (j k : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter (j + k) X = rotateQuarter j (rotateQuarter k X) :=
  Function.iterate_add_apply rotate90 j k X

/-- Iterated quarter-turn rotation depends only on `k % 4`. -/
theorem rotateQuarter_mod_four (k : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    rotateQuarter k X = rotateQuarter (k % 4) X := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 4
    · rw [Nat.mod_eq_of_lt hk]
    · have hk4 : k = (k - 4) + 4 := by omega
      have hlt : k - 4 < k := by omega
      have hmod : (k - 4) % 4 = k % 4 := by omega
      calc
        rotateQuarter k X = rotateQuarter ((k - 4) + 4) X := by rw [← hk4]
        _ = rotateQuarter (k - 4) (rotateQuarter 4 X) := rotateQuarter_add (k - 4) 4 X
        _ = rotateQuarter (k - 4) X := by rw [rotateQuarter_four]
        _ = rotateQuarter ((k - 4) % 4) X := ih (k - 4) hlt
        _ = rotateQuarter (k % 4) X := by rw [hmod]

end Definitions

section Determinant

private lemma choose_two_mod_two (n : ℕ) : n.choose 2 % 2 = (n / 2) % 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hstep, Nat.add_mod, ih]
    clear hstep ih
    set q := k / 4
    set r := k % 4
    have hk : k = 4 * q + r := (Nat.div_add_mod k 4).symm
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rw [hk]
    rcases hr with h | h | h | h <;> rw [h] <;> omega

private lemma neg_one_pow_choose_two {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ n.choose 2 = (-1 : R) ^ (n / 2) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n / 2), choose_two_mod_two]

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Panth Rotation Theorem — Case 1 (`90°` rotation)** (`main.tex:327-340`):
`det (R_{90°}(X)) = (-1)^(n / 2) * det X`. -/
theorem det_rotate90 (X : Matrix (Fin n) (Fin n) R) :
    (rotate90 X).det = (-1 : R) ^ (n / 2) * X.det := by
  rw [rotate90_eq_transpose_submatrix, Matrix.det_permute', Matrix.det_transpose,
    Fin.sign_revPerm]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, neg_one_pow_choose_two]

/-- **Panth Rotation Theorem — Case 2 (`180°` rotation)** (`main.tex:344-352`):
`det (R_{180°}(X)) = det X`. -/
theorem det_rotate180 (X : Matrix (Fin n) (Fin n) R) :
    (rotate180 X).det = X.det := by
  rw [← rotate90_rotate90, det_rotate90, det_rotate90, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Panth Rotation Theorem — Case 3 (`270°` rotation)** (`main.tex:356-367`):
`det (R_{270°}(X)) = (-1)^(n / 2) * det X`. -/
theorem det_rotate270 (X : Matrix (Fin n) (Fin n) R) :
    (rotate270 X).det = (-1 : R) ^ (n / 2) * X.det := by
  rw [← rotate90_rotate180, det_rotate90, det_rotate180]

/-- **Panth Rotation Theorem — Case 4 (`360°` rotation)** (`main.tex:371-376`):
`det (R_{360°}(X)) = det X`. -/
theorem det_rotate360 (X : Matrix (Fin n) (Fin n) R) :
    (rotate360 X).det = X.det := by
  rfl

/-- Unified determinant formula for `k`-fold clockwise `90°` rotation:
`det (R_{90°}^k(X)) = (-1)^(k * (n / 2)) * det X`. -/
theorem det_rotateQuarter (k : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    (rotateQuarter k X).det = (-1 : R) ^ (k * (n / 2)) * X.det := by
  induction k with
  | zero =>
    simp only [rotateQuarter_zero, zero_mul, pow_zero, one_mul]
  | succ k ih =>
    rw [rotateQuarter_succ, det_rotate90, ih, ← mul_assoc, ← pow_add, add_mul, one_mul, add_comm]

/-- For `n ≡ 2 (mod 4)` or `n ≡ 3 (mod 4)`, `90°` rotation negates the determinant
(`main.tex:266-270`). -/
theorem det_rotate90_of_mod_four_eq_two_or_three (hn : n % 4 = 2 ∨ n % 4 = 3)
    (X : Matrix (Fin n) (Fin n) R) :
    (rotate90 X).det = -X.det := by
  rw [det_rotate90, neg_one_pow_eq_pow_mod_two]
  have hodd : (n / 2) % 2 = 1 := by omega
  rw [hodd, pow_one, neg_one_mul]

/-- For `n ≡ 2 (mod 4)` or `n ≡ 3 (mod 4)`, `270°` rotation negates the determinant
(`main.tex:266-270`). -/
theorem det_rotate270_of_mod_four_eq_two_or_three (hn : n % 4 = 2 ∨ n % 4 = 3)
    (X : Matrix (Fin n) (Fin n) R) :
    (rotate270 X).det = -X.det := by
  rw [det_rotate270, neg_one_pow_eq_pow_mod_two]
  have hodd : (n / 2) % 2 = 1 := by omega
  rw [hodd, pow_one, neg_one_mul]

/-- For `n ≡ 0 (mod 4)` or `n ≡ 1 (mod 4)`, `90°` rotation preserves the determinant
(`main.tex:273-277`). -/
theorem det_rotate90_of_mod_four_eq_zero_or_one (hn : n % 4 = 0 ∨ n % 4 = 1)
    (X : Matrix (Fin n) (Fin n) R) :
    (rotate90 X).det = X.det := by
  rw [det_rotate90, neg_one_pow_eq_pow_mod_two]
  have heven : (n / 2) % 2 = 0 := by omega
  rw [heven, pow_zero, one_mul]

/-- For `n ≡ 0 (mod 4)` or `n ≡ 1 (mod 4)`, `270°` rotation preserves the determinant
(`main.tex:273-277`). -/
theorem det_rotate270_of_mod_four_eq_zero_or_one (hn : n % 4 = 0 ∨ n % 4 = 1)
    (X : Matrix (Fin n) (Fin n) R) :
    (rotate270 X).det = X.det := by
  rw [det_rotate270, neg_one_pow_eq_pow_mod_two]
  have heven : (n / 2) % 2 = 0 := by omega
  rw [heven, pow_zero, one_mul]

/-- **Panth Rotation Theorem (PRT)** (`main.tex:263-277`): complete modulo-4 classification of
determinant sign behavior under `90°`, `180°`, `270°`, and `360°` rotations. -/
theorem panth_rotation_theorem (X : Matrix (Fin n) (Fin n) R) :
    ((n % 4 = 2 ∨ n % 4 = 3) →
      (rotate90 X).det = -X.det ∧ (rotate270 X).det = -X.det ∧
      (rotate180 X).det = X.det ∧ (rotate360 X).det = X.det) ∧
    ((n % 4 = 0 ∨ n % 4 = 1) →
      (rotate90 X).det = X.det ∧ (rotate180 X).det = X.det ∧
      (rotate270 X).det = X.det ∧ (rotate360 X).det = X.det) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨det_rotate90_of_mod_four_eq_two_or_three h X,
      det_rotate270_of_mod_four_eq_two_or_three h X,
      det_rotate180 X, det_rotate360 X⟩
  · exact ⟨det_rotate90_of_mod_four_eq_zero_or_one h X,
      det_rotate180 X, det_rotate270_of_mod_four_eq_zero_or_one h X,
      det_rotate360 X⟩

/-- Absolute value of the determinant is invariant under every quarter-turn rotation
(`main.tex:261, 380`). -/
theorem abs_det_rotateQuarter {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    (k : ℕ) (X : Matrix (Fin n) (Fin n) S) :
    |(rotateQuarter k X).det| = |X.det| := by
  rw [det_rotateQuarter, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Explicit `4 × 4` illustrative check (`main.tex:279-321`): for `n = 4`, all four rotations
preserve the determinant and satisfy the displayed top-row / bottom-row entry identities. -/
theorem rotate_four_by_four_illustration (X : Matrix (Fin 4) (Fin 4) R) :
    (rotate90 X).det = X.det ∧ (rotate180 X).det = X.det ∧ (rotate270 X).det = X.det ∧
    rotate90 X 0 0 = X 3 0 ∧ rotate90 X 0 3 = X 0 0 ∧
    rotate180 X 0 0 = X 3 3 ∧ rotate270 X 0 0 = X 0 3 := by
  refine ⟨det_rotate90_of_mod_four_eq_zero_or_one (Or.inl rfl) X, det_rotate180 X,
    det_rotate270_of_mod_four_eq_zero_or_one (Or.inl rfl) X, rfl, rfl, rfl, rfl⟩

end Determinant

end Papers.arxiv_2605_22039
