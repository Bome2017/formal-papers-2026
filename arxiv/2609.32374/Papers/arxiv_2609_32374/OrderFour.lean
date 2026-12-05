module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadhin Moharana, Pabitra Kumar Jena,
   "Matrix Solutions to the Diophantine equation $X^4+ Y^4=2Z^4$", arXiv:2609.32374,
   https://arxiv.org/abs/2609.32374v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32374.Reduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $4 \times 4$ Integer Matrix Solutions to $X^4 + Y^4 = 2Z^4$

This module formalizes the integer matrix portion of Section 4 (`main.tex` lines 308--396) of
Moharana and Jena (`arXiv:2609.32374v1`), establishing $4 \times 4$ integer matrix solutions and
analyzing the all-ones matrix obstruction in $M_4(\mathbb{Z})$.

## Main declarations

- `Papers.arxiv_2609_32374.allOnesMat4`, `Papers.arxiv_2609_32374.HasZeroRowColSum`,
  `Papers.arxiv_2609_32374.companion4`, `Papers.arxiv_2609_32374.antiCycle4`,
  `Papers.arxiv_2609_32374.cycle4` (with fourth-power formulas `companion4_pow_four`,
  `antiCycle4_pow_four`, `cycle4_pow_four`).
- `Papers.arxiv_2609_32374.thm4_1_block_upper_triangular`,
  `Papers.arxiv_2609_32374.thm4_1_block_upper_triangular_of_zero_lowerLeft`:
  block-upper-triangular solutions in $M_4(\mathbb{Z})$ for
  $V = \begin{pmatrix} 0_2 & kI_2 \\ 0_2 & 0_2 \end{pmatrix}$.
- `Papers.arxiv_2609_32374.thm4_2_allOnes_zeroRowColSum_eval`,
  `Papers.arxiv_2609_32374.thm4_2_sum_entries_reduced_lhs`,
  `Papers.arxiv_2609_32374.thm4_2_not_isReducedUVEq_allOnes`,
  `Papers.arxiv_2609_32374.thm4_2_not_isFermatFourTwoEq_allOnes`: exact evaluation and universal
  impossibility over $M_4(\mathbb{Z})$ for $V = J_4$.
- `Papers.arxiv_2609_32374.thm4_4_base_matrices`, `Papers.arxiv_2609_32374.thm4_4_family`,
  `Papers.arxiv_2609_32374.thm4_4_infinite_solutions`: infinitely many solutions in
  $M_4(\mathbb{Z})$ from $4 \times 4$ permutation involutions.
- `Papers.arxiv_2609_32374.thm4_5_companion_family`,
  `Papers.arxiv_2609_32374.thm4_5_infinite_solutions`: companion-matrix family
  $(C_{\zeta,\eta}, D_\eta, E_\zeta)$ in $M_4(\mathbb{Z})$.

## Source correspondence

- `main.tex` (`arXiv:2609.32374v1`, Section 4):
  - Theorem 4.1 (lines 311--330): `thm4_1_block_upper_triangular`,
    `thm4_1_block_upper_triangular_of_zero_lowerLeft`.
  - Theorem 4.2 (lines 335--345) and Example 4.3 (lines 347--351):
    `thm4_2_allOnes_zeroRowColSum_eval`, `thm4_2_sum_entries_reduced_lhs`,
    `thm4_2_not_isReducedUVEq_allOnes`, `thm4_2_not_isFermatFourTwoEq_allOnes`.
  - Theorem 4.4 (lines 353--374): `thm4_4_base_matrices`, `thm4_4_family`,
    `thm4_4_infinite_solutions`.
  - Theorem 4.5 (lines 377--396): `thm4_5_companion_family`, `thm4_5_infinite_solutions`.

## Formalization Notes

See `README.md#formalization-notes` (Item 8) and
`Papers.arxiv_2609_32374.ErrataWitnesses` for the nonzero $V^4 = 64 J_4$ obstruction in
Theorem 4.2 and Example 4.3.
-/

public section

namespace Papers.arxiv_2609_32374

open Matrix

section Matrix4Definitions

/-- The $4 \times 4$ all-ones matrix $J_4$. -/
def allOnesMat4 {R : Type*} [One R] : Matrix (Fin 4) (Fin 4) R :=
  mat4 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1

/-- Unfolding equation for `allOnesMat4`. -/
lemma allOnesMat4_def {R : Type*} [One R] :
    (allOnesMat4 : Matrix (Fin 4) (Fin 4) R) = mat4 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 := by rfl

/-- Every entry of `allOnesMat4` equals `1`. -/
@[simp]
lemma allOnesMat4_apply {R : Type*} [One R] (i j : Fin 4) :
    (allOnesMat4 : Matrix (Fin 4) (Fin 4) R) i j = 1 := by
  rw [allOnesMat4_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Predicate stating that every row sum and every column sum of a $4 \times 4$ matrix is zero. -/
def HasZeroRowColSum {R : Type*} [AddCommMonoid R] (U : Matrix (Fin 4) (Fin 4) R) : Prop :=
  (∀ i : Fin 4, ∑ j : Fin 4, U i j = 0) ∧ (∀ j : Fin 4, ∑ i : Fin 4, U i j = 0)

/-- Propositional unfolding equation for `HasZeroRowColSum`. -/
lemma hasZeroRowColSum_def {R : Type*} [AddCommMonoid R] (U : Matrix (Fin 4) (Fin 4) R) :
    HasZeroRowColSum U =
      ((∀ i : Fin 4, ∑ j : Fin 4, U i j = 0) ∧ (∀ j : Fin 4, ∑ i : Fin 4, U i j = 0)) := by rfl

/-- Unfolding equivalence for `HasZeroRowColSum`. -/
@[simp, grind =]
lemma hasZeroRowColSum_iff {R : Type*} [AddCommMonoid R] {U : Matrix (Fin 4) (Fin 4) R} :
    HasZeroRowColSum U ↔
      (∀ i : Fin 4, ∑ j : Fin 4, U i j = 0) ∧ (∀ j : Fin 4, ∑ i : Fin 4, U i j = 0) := by rfl

/-- Companion matrix $C_c = \begin{pmatrix} 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \\
c & 0 & 0 & 0 \end{pmatrix}$ of $X^4 - c$. -/
def companion4 {R : Type*} [Zero R] [One R] (c : R) : Matrix (Fin 4) (Fin 4) R :=
  mat4 0 1 0 0 0 0 1 0 0 0 0 1 c 0 0 0

/-- Unfolding equation for `companion4`. -/
lemma companion4_def {R : Type*} [Zero R] [One R] (c : R) :
    companion4 c = mat4 0 1 0 0 0 0 1 0 0 0 0 1 c 0 0 0 := by rfl

/-- Entry evaluation lemma for `companion4`. -/
@[simp]
lemma companion4_apply {R : Type*} [Zero R] [One R] (c : R) (i j : Fin 4) :
    companion4 c i j = mat4 0 1 0 0 0 0 1 0 0 0 0 1 c 0 0 0 i j := by
  rw [companion4_def]

/-- Anti-diagonal cyclic matrix $D_\eta = \begin{pmatrix} 0 & 0 & \eta & 0 \\ 0 & 0 & 0 & \eta \\
\eta & 0 & 0 & 0 \\ 0 & \eta & 0 & 0 \end{pmatrix}$ satisfying $D_\eta^4 = \eta^4 I_4$. -/
def antiCycle4 {R : Type*} [Zero R] (η : R) : Matrix (Fin 4) (Fin 4) R :=
  mat4 0 0 η 0 0 0 0 η η 0 0 0 0 η 0 0

/-- Unfolding equation for `antiCycle4`. -/
lemma antiCycle4_def {R : Type*} [Zero R] (η : R) :
    antiCycle4 η = mat4 0 0 η 0 0 0 0 η η 0 0 0 0 η 0 0 := by rfl

/-- Entry evaluation lemma for `antiCycle4`. -/
@[simp]
lemma antiCycle4_apply {R : Type*} [Zero R] (η : R) (i j : Fin 4) :
    antiCycle4 η i j = mat4 0 0 η 0 0 0 0 η η 0 0 0 0 η 0 0 i j := by
  rw [antiCycle4_def]

/-- Cyclic permutation-scaled matrix $E_\zeta = \begin{pmatrix} 0 & 0 & 0 & \zeta \\
\zeta & 0 & 0 & 0 \\ 0 & \zeta & 0 & 0 \\ 0 & 0 & \zeta & 0 \end{pmatrix}$ satisfying
$E_\zeta^4 = \zeta^4 I_4$. -/
def cycle4 {R : Type*} [Zero R] (ζ : R) : Matrix (Fin 4) (Fin 4) R :=
  mat4 0 0 0 ζ ζ 0 0 0 0 ζ 0 0 0 0 ζ 0

/-- Unfolding equation for `cycle4`. -/
lemma cycle4_def {R : Type*} [Zero R] (ζ : R) :
    cycle4 ζ = mat4 0 0 0 ζ ζ 0 0 0 0 ζ 0 0 0 0 ζ 0 := by rfl

/-- Entry evaluation lemma for `cycle4`. -/
@[simp]
lemma cycle4_apply {R : Type*} [Zero R] (ζ : R) (i j : Fin 4) :
    cycle4 ζ i j = mat4 0 0 0 ζ ζ 0 0 0 0 ζ 0 0 0 0 ζ 0 i j := by
  rw [cycle4_def]

end Matrix4Definitions

section Helpers

private lemma mat4_pow_four {R : Type*} [Ring R] (M : Matrix (Fin 4) (Fin 4) R) :
    M ^ 4 = (M ^ 2) ^ 2 :=
  pow_mul M 2 2

private lemma blockMat4_zero {R : Type*} [Zero R] :
    (0 : Matrix (Fin 4) (Fin 4) R) = blockMat4 0 0 0 0 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma blockMat4_add {R : Type*} [Add R]
    (A11 A12 A21 A22 B11 B12 B21 B22 : Matrix (Fin 2) (Fin 2) R) :
    blockMat4 A11 A12 A21 A22 + blockMat4 B11 B12 B21 B22 =
      blockMat4 (A11 + B11) (A12 + B12) (A21 + B21) (A22 + B22) := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma blockMat4_mul {R : Type*} [Ring R]
    (A11 A12 A21 A22 B11 B12 B21 B22 : Matrix (Fin 2) (Fin 2) R) :
    blockMat4 A11 A12 A21 A22 * blockMat4 B11 B12 B21 B22 =
      blockMat4 (A11 * B11 + A12 * B21) (A11 * B12 + A12 * B22)
        (A21 * B11 + A22 * B21) (A21 * B12 + A22 * B22) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, add_assoc]

/-- The fourth power of the $4 \times 4$ companion matrix `companion4 c` equals $c I_4$. -/
lemma companion4_pow_four {R : Type*} [CommRing R] (c : R) :
    companion4 c ^ 4 = c • (1 : Matrix (Fin 4) (Fin 4) R) := by
  have h2 : companion4 c ^ 2 = mat4 0 0 1 0 0 0 0 1 c 0 0 0 0 c 0 0 := by
    rw [sq, companion4_def]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  rw [mat4_pow_four, h2, sq]
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The fourth power of `antiCycle4 η` equals $\eta^4 I_4$. -/
lemma antiCycle4_pow_four {R : Type*} [CommRing R] (η : R) :
    antiCycle4 η ^ 4 = η ^ 4 • (1 : Matrix (Fin 4) (Fin 4) R) := by
  have h2 : antiCycle4 η ^ 2 = η ^ 2 • (1 : Matrix (Fin 4) (Fin 4) R) := by
    rw [sq, antiCycle4_def]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sq]
  rw [mat4_pow_four, h2, sq, smul_mul_smul_comm, mul_one, ← pow_add]

/-- The fourth power of `cycle4 ζ` equals $\zeta^4 I_4$. -/
lemma cycle4_pow_four {R : Type*} [CommRing R] (ζ : R) :
    cycle4 ζ ^ 4 = ζ ^ 4 • (1 : Matrix (Fin 4) (Fin 4) R) := by
  have h2 : cycle4 ζ ^ 2 = mat4 0 0 (ζ ^ 2) 0 0 0 0 (ζ ^ 2) (ζ ^ 2) 0 0 0 0 (ζ ^ 2) 0 0 := by
    rw [sq, cycle4_def]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sq]
  rw [mat4_pow_four, h2, sq]
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, pow_succ] <;> ring

private def mat4Sum (A : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  ∑ i : Fin 4, ∑ j : Fin 4, A i j

private lemma mat4Sum_add (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    mat4Sum (A + B) = mat4Sum A + mat4Sum B := by
  simp only [mat4Sum, Matrix.add_apply, Finset.sum_add_distrib]

private lemma mat4Sum_smul (c : ℤ) (A : Matrix (Fin 4) (Fin 4) ℤ) :
    mat4Sum (c • A) = c * mat4Sum A := by
  simp only [mat4Sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma mat4Sum_allOnes :
    mat4Sum (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) = 16 := by
  simp [mat4Sum]

private lemma mat4Sum_mul_allOnes (A : Matrix (Fin 4) (Fin 4) ℤ) :
    mat4Sum (A * allOnesMat4) = 4 * mat4Sum A := by
  have hentry : ∀ i j : Fin 4,
      (A * (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ)) i j = ∑ k : Fin 4, A i k := by
    intro i j
    simp [Matrix.mul_apply]
  simp only [mat4Sum, hentry]
  simp [Finset.mul_sum]

private lemma mat4Sum_allOnes_mul (A : Matrix (Fin 4) (Fin 4) ℤ) :
    mat4Sum (allOnesMat4 * A) = 4 * mat4Sum A := by
  have hentry : ∀ i j : Fin 4,
      ((allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) * A) i j = ∑ k : Fin 4, A k j := by
    intro i j
    simp [Matrix.mul_apply]
  simp only [mat4Sum, hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  congr 1
  exact Finset.sum_comm

private lemma mat4Sum_mul_allOnes_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    mat4Sum (A * allOnesMat4 * B) = mat4Sum A * mat4Sum B := by
  have hentry : ∀ i j : Fin 4,
      (A * (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) * B) i j =
        (∑ k : Fin 4, A i k) * (∑ l : Fin 4, B l j) := by
    intro i j
    simp only [Matrix.mul_apply, allOnesMat4_apply, mul_one, ← Finset.mul_sum]
  simp only [mat4Sum, hentry]
  rw [← Finset.sum_mul_sum]
  congr 1
  rw [Finset.sum_comm]

private lemma allOnesMat4_sq :
    (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) ^ 2 = (4 : ℤ) • allOnesMat4 := by
  rw [sq]; ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply]

private lemma allOnesMat4_pow_four :
    (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) ^ 4 = (64 : ℤ) • allOnesMat4 := by
  have hsq2 : (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) * allOnesMat4 = (4 : ℤ) • allOnesMat4 := by
    rw [← sq]
    exact allOnesMat4_sq
  rw [mat4_pow_four, allOnesMat4_sq, sq, smul_mul_smul_comm, hsq2, smul_smul]
  norm_num

end Helpers

section IntegerOrderFour

/-- For $V = \begin{pmatrix} 0 & 0 & k & 0 \\ 0 & 0 & 0 & k \\ 0 & 0 & 0 & 0 \\
0 & 0 & 0 & 0 \end{pmatrix} = \begin{pmatrix} 0_2 & kI_2 \\ 0_2 & 0_2 \end{pmatrix} \in
M_4(\mathbb{Z})$, every block-upper-triangular matrix
$U = \begin{pmatrix} U_{11} & U_{12} \\ 0_2 & U_{22} \end{pmatrix}$ satisfies `IsReducedUVEq U V`
and yields a solution $(U + V, U - V, U)$ to $X^4 + Y^4 = 2Z^4$. -/
theorem thm4_1_block_upper_triangular (k : ℤ)
    (U11 U12 U22 : Matrix (Fin 2) (Fin 2) ℤ) :
    let U := blockMat4 U11 U12 0 U22
    let V := mat4 0 0 k 0 0 0 0 k 0 0 0 0 0 0 0 0
    IsReducedUVEq U V ∧ IsFermatFourTwoEq (U + V) (U - V) U := by
  dsimp only
  have hV_eq : mat4 0 0 k 0 0 0 0 k 0 0 0 0 0 0 0 0 =
      blockMat4 0 (mat2 k 0 0 k) 0 0 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  have hV2 : mat4 0 0 k 0 0 0 0 k 0 0 0 0 0 0 0 0 ^ 2 = 0 := by
    rw [hV_eq, sq, blockMat4_mul, blockMat4_zero]; simp
  have hred : IsReducedUVEq (blockMat4 U11 U12 0 U22)
      (mat4 0 0 k 0 0 0 0 k 0 0 0 0 0 0 0 0) := by
    rw [isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero hV2, hV_eq, sq,
      blockMat4_mul, blockMat4_mul, blockMat4_add, blockMat4_mul, blockMat4_zero]
    simp
  exact ⟨hred, (isFermatFourTwoEq_add_sub_iff_isReducedUVEq _ _).mpr hred⟩

/-- Matrix-entry characterization: any matrix $U \in M_4(\mathbb{Z})$ whose lower-left
$2 \times 2$ block vanishes ($U_{2,0} = U_{2,1} = U_{3,0} = U_{3,1} = 0$) satisfies
`IsReducedUVEq U V` and `IsFermatFourTwoEq (U + V) (U - V) U` for
$V = \begin{pmatrix} 0_2 & kI_2 \\ 0_2 & 0_2 \end{pmatrix}$. -/
theorem thm4_1_block_upper_triangular_of_zero_lowerLeft (k : ℤ)
    {U : Matrix (Fin 4) (Fin 4) ℤ}
    (h20 : U 2 0 = 0) (h21 : U 2 1 = 0) (h30 : U 3 0 = 0) (h31 : U 3 1 = 0) :
    let V := mat4 0 0 k 0 0 0 0 k 0 0 0 0 0 0 0 0
    IsReducedUVEq U V ∧ IsFermatFourTwoEq (U + V) (U - V) U := by
  have hU : U = blockMat4 (mat2 (U 0 0) (U 0 1) (U 1 0) (U 1 1))
      (mat2 (U 0 2) (U 0 3) (U 1 2) (U 1 3)) 0
      (mat2 (U 2 2) (U 2 3) (U 3 2) (U 3 3)) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [h20, h21, h30, h31]
  rw [hU]
  exact thm4_1_block_upper_triangular k _ _ _

/-- For $V = J_4$ (the $4 \times 4$ all-ones matrix) and any $U \in M_4(\mathbb{Z})$ with zero
row and column sums, $UV = VU = 0$, the reduced quartic expression evaluates to
$V^4 = 64 J_4 \ne 0$, and $(U + V)^4 + (U - V)^4 = 2U^4 + 128 J_4 \ne 2U^4$. -/
theorem thm4_2_allOnes_zeroRowColSum_eval {U : Matrix (Fin 4) (Fin 4) ℤ}
    (hU : HasZeroRowColSum U) :
    let V : Matrix (Fin 4) (Fin 4) ℤ := allOnesMat4
    U * V = 0 ∧ V * U = 0 ∧
      U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
        V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 + V ^ 4 = (64 : ℤ) • V ∧
      (U + V) ^ 4 + (U - V) ^ 4 = 2 • U ^ 4 + (128 : ℤ) • V ∧
      ¬ IsReducedUVEq U V ∧ ¬ IsFermatFourTwoEq (U + V) (U - V) U := by
  dsimp only
  have hUV : U * allOnesMat4 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have hrow : ∑ k : Fin 4, U i k = 0 := hU.1 i
    convert hrow using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hVU : allOnesMat4 * U = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have hcol : ∑ k : Fin 4, U k j = 0 := hU.2 j
    convert hcol using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hred_eq : U ^ 2 * allOnesMat4 ^ 2 + U * allOnesMat4 * U * allOnesMat4 +
      U * allOnesMat4 ^ 2 * U + allOnesMat4 * U ^ 2 * allOnesMat4 +
      allOnesMat4 * U * allOnesMat4 * U + allOnesMat4 ^ 2 * U ^ 2 + allOnesMat4 ^ 4 =
      (64 : ℤ) • allOnesMat4 := by
    calc U ^ 2 * allOnesMat4 ^ 2 + U * allOnesMat4 * U * allOnesMat4 +
          U * allOnesMat4 ^ 2 * U + allOnesMat4 * U ^ 2 * allOnesMat4 +
          allOnesMat4 * U * allOnesMat4 * U + allOnesMat4 ^ 2 * U ^ 2 + allOnesMat4 ^ 4
        = U * (U * allOnesMat4) * allOnesMat4 +
          (U * allOnesMat4) * (U * allOnesMat4) +
          (U * allOnesMat4) * (allOnesMat4 * U) +
          (allOnesMat4 * U) * (U * allOnesMat4) +
          (allOnesMat4 * U) * (allOnesMat4 * U) +
          allOnesMat4 * (allOnesMat4 * U) * U + allOnesMat4 ^ 4 := by
            simp only [sq, mul_assoc]
      _ = allOnesMat4 ^ 4 := by rw [hUV, hVU]; simp
      _ = (64 : ℤ) • allOnesMat4 := allOnesMat4_pow_four
  have hfermat_eq : (U + allOnesMat4) ^ 4 + (U - allOnesMat4) ^ 4 =
      2 • U ^ 4 + (128 : ℤ) • allOnesMat4 := by
    have hexp := add_pow_four_add_sub_pow_four_sub_two_nsmul_pow_four U allOnesMat4
    rw [hred_eq, sub_eq_iff_eq_add] at hexp
    rw [hexp, add_comm]
    congr 1
    rw [two_nsmul, ← add_smul]
    norm_num
  have hne64 : ((64 : ℤ) • (allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ)) ≠ 0 := by
    intro h0
    have h00 : (64 : ℤ) * 1 = 0 := by
      simpa using congr_fun (congr_fun h0 0) 0
    norm_num at h00
  have hnot_red : ¬ IsReducedUVEq U allOnesMat4 := by
    rw [isReducedUVEq_iff, hred_eq]
    exact hne64
  have hnot_ferm : ¬ IsFermatFourTwoEq (U + allOnesMat4) (U - allOnesMat4) U := by
    rw [isFermatFourTwoEq_add_sub_iff_isReducedUVEq]
    exact hnot_red
  exact ⟨hUV, hVU, hred_eq, hfermat_eq, hnot_red, hnot_ferm⟩

/-- Exact total-entry sum identity for $V = J_4$: for every $U \in M_4(\mathbb{Z})$, the sum of
all 16 entries of the seven-term reduced expression equals
$48 \sum_{i,j} (U^2)_{i,j} + 12 (\sum_{i,j} U_{i,j})^2 + 1024 \equiv 1 \pmod 3$. -/
theorem thm4_2_sum_entries_reduced_lhs (U : Matrix (Fin 4) (Fin 4) ℤ) :
    let J : Matrix (Fin 4) (Fin 4) ℤ := allOnesMat4
    (∑ i : Fin 4, ∑ j : Fin 4,
      (U ^ 2 * J ^ 2 + U * J * U * J + U * J ^ 2 * U +
        J * U ^ 2 * J + J * U * J * U + J ^ 2 * U ^ 2 + J ^ 4) i j) =
      48 * (∑ i : Fin 4, ∑ j : Fin 4, (U ^ 2) i j) +
        12 * (∑ i : Fin 4, ∑ j : Fin 4, U i j) ^ 2 + 1024 := by
  dsimp only
  change mat4Sum (U ^ 2 * allOnesMat4 ^ 2 + U * allOnesMat4 * U * allOnesMat4 +
      U * allOnesMat4 ^ 2 * U + allOnesMat4 * U ^ 2 * allOnesMat4 +
      allOnesMat4 * U * allOnesMat4 * U + allOnesMat4 ^ 2 * U ^ 2 + allOnesMat4 ^ 4) =
    48 * mat4Sum (U ^ 2) + 12 * (mat4Sum U) ^ 2 + 1024
  have ht1 : mat4Sum (U ^ 2 * allOnesMat4 ^ 2) = 16 * mat4Sum (U ^ 2) := by
    rw [allOnesMat4_sq, mul_smul_comm, mat4Sum_smul, mat4Sum_mul_allOnes]; ring
  have ht2 : mat4Sum (U * allOnesMat4 * U * allOnesMat4) = (mat4Sum U) ^ 2 * 4 := by
    rw [mat4Sum_mul_allOnes, mat4Sum_mul_allOnes_mul]; ring
  have ht3 : mat4Sum (U * allOnesMat4 ^ 2 * U) = 4 * (mat4Sum U) ^ 2 := by
    rw [allOnesMat4_sq, mul_smul_comm, smul_mul_assoc, mat4Sum_smul, mat4Sum_mul_allOnes_mul]
    ring
  have ht4 : mat4Sum (allOnesMat4 * U ^ 2 * allOnesMat4) = 16 * mat4Sum (U ^ 2) := by
    rw [mat4Sum_mul_allOnes, mat4Sum_allOnes_mul]; ring
  have ht5 : mat4Sum (allOnesMat4 * U * allOnesMat4 * U) = 4 * (mat4Sum U) ^ 2 := by
    have hassoc : allOnesMat4 * U * allOnesMat4 * U = allOnesMat4 * (U * allOnesMat4 * U) := by
      simp only [mul_assoc]
    rw [hassoc, mat4Sum_allOnes_mul, mat4Sum_mul_allOnes_mul]; ring
  have ht6 : mat4Sum (allOnesMat4 ^ 2 * U ^ 2) = 16 * mat4Sum (U ^ 2) := by
    rw [allOnesMat4_sq, smul_mul_assoc, mat4Sum_smul, mat4Sum_allOnes_mul]; ring
  have ht7 : mat4Sum ((allOnesMat4 : Matrix (Fin 4) (Fin 4) ℤ) ^ 4) = 1024 := by
    rw [allOnesMat4_pow_four, mat4Sum_smul, mat4Sum_allOnes]; norm_num
  simp only [mat4Sum_add, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  ring

/-- Universal impossibility for $V = J_4$: **no** integer matrix $U \in M_4(\mathbb{Z})$ satisfies
the reduced equation `IsReducedUVEq U allOnesMat4`. -/
theorem thm4_2_not_isReducedUVEq_allOnes (U : Matrix (Fin 4) (Fin 4) ℤ) :
    ¬ IsReducedUVEq U allOnesMat4 := by
  intro h
  have hsum := thm4_2_sum_entries_reduced_lhs U
  dsimp only at hsum
  rw [isReducedUVEq_iff.mp h] at hsum
  simp only [Matrix.zero_apply, Finset.sum_const_zero] at hsum
  omega

/-- Universal impossibility for $V = J_4$: **no** integer matrix $U \in M_4(\mathbb{Z})$ yields a
solution $(U + J_4, U - J_4, U)$ to $X^4 + Y^4 = 2Z^4$. -/
theorem thm4_2_not_isFermatFourTwoEq_allOnes (U : Matrix (Fin 4) (Fin 4) ℤ) :
    ¬ IsFermatFourTwoEq (U + allOnesMat4) (U - allOnesMat4) U := by
  rw [isFermatFourTwoEq_add_sub_iff_isReducedUVEq]
  exact thm4_2_not_isReducedUVEq_allOnes U

/-- The three $4 \times 4$ permutation involutions $P, Q, R \in M_4(\mathbb{Z})$ satisfy
$P^2 = Q^2 = R^2 = I_4$ and $P^4 + Q^4 = 2R^4$. -/
theorem thm4_4_base_matrices :
    let P := mat4 (0 : ℤ) 1 0 0 1 0 0 0 0 0 0 1 0 0 1 0
    let Q := mat4 (0 : ℤ) 0 1 0 0 0 0 1 1 0 0 0 0 1 0 0
    let R := mat4 (0 : ℤ) 0 0 1 0 0 1 0 0 1 0 0 1 0 0 0
    P ^ 2 = 1 ∧ Q ^ 2 = 1 ∧ R ^ 2 = 1 ∧ IsFermatFourTwoEq P Q R := by
  dsimp only
  have hP2 : mat4 (0 : ℤ) 1 0 0 1 0 0 0 0 0 0 1 0 0 1 0 ^ 2 = 1 := by
    rw [sq]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hQ2 : mat4 (0 : ℤ) 0 1 0 0 0 0 1 1 0 0 0 0 1 0 0 ^ 2 = 1 := by
    rw [sq]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hR2 : mat4 (0 : ℤ) 0 0 1 0 0 1 0 0 1 0 0 1 0 0 0 ^ 2 = 1 := by
    rw [sq]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hP2, hQ2, hR2, ?_⟩
  rw [isFermatFourTwoEq_iff, mat4_pow_four, mat4_pow_four, mat4_pow_four,
    hP2, hQ2, hR2, one_pow, two_nsmul]

/-- For every $t \in \mathbb{Z}$, $X = tP$, $Y = tQ$, and $Z = tR$ satisfy $X^4 + Y^4 = 2Z^4$ in
$M_4(\mathbb{Z})$. -/
theorem thm4_4_family (t : ℤ) :
    IsFermatFourTwoEq
      (mat4 0 t 0 0 t 0 0 0 0 0 0 t 0 0 t 0)
      (mat4 0 0 t 0 0 0 0 t t 0 0 0 0 t 0 0)
      (mat4 0 0 0 t 0 0 t 0 0 t 0 0 t 0 0 0) := by
  have hX : mat4 0 t 0 0 t 0 0 0 0 0 0 t 0 0 t 0 =
      t • mat4 0 1 0 0 1 0 0 0 0 0 0 1 0 0 1 0 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  have hY : mat4 0 0 t 0 0 0 0 t t 0 0 0 0 t 0 0 =
      t • mat4 0 0 1 0 0 0 0 1 1 0 0 0 0 1 0 0 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  have hZ : mat4 0 0 0 t 0 0 t 0 0 t 0 0 t 0 0 0 =
      t • mat4 0 0 0 1 0 0 1 0 0 1 0 0 1 0 0 0 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  rw [hX, hY, hZ]
  exact thm4_4_base_matrices.2.2.2.smul_scalar t

/-- The Diophantine equation $X^4 + Y^4 = 2Z^4$ has infinitely many solutions in
$M_4(\mathbb{Z})$. -/
theorem thm4_4_infinite_solutions :
    {T : Matrix (Fin 4) (Fin 4) ℤ × Matrix (Fin 4) (Fin 4) ℤ × Matrix (Fin 4) (Fin 4) ℤ |
      IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite := by
  refine infinite_isFermatFourTwoEq_of_ne_zero thm4_4_base_matrices.2.2.2 (Or.inl ?_)
  intro h0
  have h01 : (1 : ℤ) = 0 := by simpa using congr_fun (congr_fun h0 0) 1
  norm_num at h01

/-- For all $\zeta, \eta \in \mathbb{Z}$, the matrices
$C_{\zeta,\eta} = \mathrm{companion4}(2\zeta^4 - \eta^4)$, $D_\eta = \mathrm{antiCycle4}(\eta)$,
and $E_\zeta = \mathrm{cycle4}(\zeta)$ satisfy $C_{\zeta,\eta}^4 + D_\eta^4 = 2E_\zeta^4$ in
$M_4(\mathbb{Z})$. -/
theorem thm4_5_companion_family (ζ η : ℤ) :
    IsFermatFourTwoEq (companion4 (2 * ζ ^ 4 - η ^ 4)) (antiCycle4 η) (cycle4 ζ) := by
  rw [isFermatFourTwoEq_iff, companion4_pow_four, antiCycle4_pow_four, cycle4_pow_four,
    ← add_smul, sub_add_cancel, two_nsmul, ← two_smul ℤ, smul_smul]

/-- Varying $\zeta, \eta \in \mathbb{Z} \setminus \{0\}$ with $2\zeta^4 - \eta^4 \ne 0, 1$ yields
infinitely many solutions to $X^4 + Y^4 = 2Z^4$ in $M_4(\mathbb{Z})$. -/
theorem thm4_5_infinite_solutions :
    {T : Matrix (Fin 4) (Fin 4) ℤ × Matrix (Fin 4) (Fin 4) ℤ × Matrix (Fin 4) (Fin 4) ℤ |
      IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite := by
  let f : ℕ → Matrix (Fin 4) (Fin 4) ℤ × Matrix (Fin 4) (Fin 4) ℤ × Matrix (Fin 4) (Fin 4) ℤ :=
    fun m ↦ (companion4 (2 * (1 : ℤ) ^ 4 - ((m + 2 : ℕ) : ℤ) ^ 4),
      antiCycle4 ((m + 2 : ℕ) : ℤ), cycle4 (1 : ℤ))
  have hinj : Function.Injective f := by
    intro m₁ m₂ hm
    have h02 : ((m₁ + 2 : ℕ) : ℤ) = ((m₂ + 2 : ℕ) : ℤ) := by
      have h := congr_fun (congr_fun (congrArg (fun p ↦ p.2.1) hm) 0) 2
      simpa [f] using h
    exact Nat.add_right_cancel (Int.ofNat.inj h02)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨m, rfl⟩
  exact thm4_5_companion_family 1 ((m + 2 : ℕ) : ℤ)

end IntegerOrderFour

end Papers.arxiv_2609_32374
