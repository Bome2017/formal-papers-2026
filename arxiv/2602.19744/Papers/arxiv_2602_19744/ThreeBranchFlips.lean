module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "Invariant measures for
   piecewise fractional linear maps", arXiv:2602.19744 (v1), https://arxiv.org/abs/2602.19744.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19744.MobiusMaps
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Branch Fractional Linear Maps and Flipped Branches (Theorems 1–3)

Formalization of Sections 1, 2, and 3 of Fritz Schweiger, *Invariant measures for piecewise
fractional linear maps* (`arXiv:2602.19744`), analyzing the three-branch Möbius map
$T(\lambda, \mu, \nu)$ on $[0, 1]$ and the seven related maps obtained by replacing one, two,
or all three inverse branches $V_\lambda, V_\mu, V_\nu$ with their flipped counterparts
$W_\lambda, W_\mu, W_\nu$ (corresponding to $1 - T$).

## Main declarations

- `Papers.«arxiv-2602.19744».branchMatL`, `Papers.«arxiv-2602.19744».branchMatM`,
  `Papers.«arxiv-2602.19744».branchMatN`, `Papers.«arxiv-2602.19744».flipMat`,
  `Papers.«arxiv-2602.19744».flippedMatL`, `Papers.«arxiv-2602.19744».flippedMatM`,
  `Papers.«arxiv-2602.19744».flippedMatN`: inverse branch matrices of $T$ and $1 - T$.
- `Papers.«arxiv-2602.19744».condCT`, `Papers.«arxiv-2602.19744».condCS1`,
  `Papers.«arxiv-2602.19744».condCS2`, `Papers.«arxiv-2602.19744».condCS3`,
  `Papers.«arxiv-2602.19744».condCS12`, `Papers.«arxiv-2602.19744».condCS23`,
  `Papers.«arxiv-2602.19744».condCS13`, `Papers.«arxiv-2602.19744».condCS123`:
  polynomial natural-dual compatibility conditions.
- `Papers.«arxiv-2602.19744».exists_naturalDual_T`,
  `Papers.«arxiv-2602.19744».naturalDual_T_implies_condCT`,
  `Papers.«arxiv-2602.19744».naturalDual_S123_implies_condCS123`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_T_unique`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_S1_unique`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_S2_unique`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_S3_unique`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_S12_unique`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_S23_unique`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_S13_unique`,
  `Papers.«arxiv-2602.19744».hasNaturalDual_S123_unique`,
  `Papers.«arxiv-2602.19744».endpoints_scale_invariant`,
  `Papers.«arxiv-2602.19744».same_dualIntervalDensity_of_same_endpoints`:
  natural dual characterizations, scalar uniqueness, and equal-endpoint density invariance.
- `Papers.«arxiv-2602.19744».theorem_1_1`, `Papers.«arxiv-2602.19744».theorem_1_2`,
  `Papers.«arxiv-2602.19744».theorem_1_3`: single-flip natural duals and common invariant
  densities for $S_1, S_2, S_3$ (Theorem 1).
- `Papers.«arxiv-2602.19744».theorem_2_1`, `Papers.«arxiv-2602.19744».theorem_2_2`,
  `Papers.«arxiv-2602.19744».theorem_2_3`,
  `Papers.«arxiv-2602.19744».thm2_3_nu_three_linear`,
  `Papers.«arxiv-2602.19744».thm2_1_hyp_witness`,
  `Papers.«arxiv-2602.19744».thm2_2_hyp_witness`,
  `Papers.«arxiv-2602.19744».thm2_3_hyp_witness`,
  `Papers.«arxiv-2602.19744».thm2_2_S12_counterexample`: double-flip natural duals,
  unordered endpoint matching, parameter witnesses, and reduction analysis (Theorem 2).
- `Papers.«arxiv-2602.19744».theorem_3_naturalDual`,
  `Papers.«arxiv-2602.19744».theorem_3_naturalDual_iff`,
  `Papers.«arxiv-2602.19744».theorem_3_same_invariant_measure`,
  `Papers.«arxiv-2602.19744».theorem_3_same_invariant_measure_all`,
  `Papers.«arxiv-2602.19744».condCS123_of_m_eq_three_and_mul_eq_three`,
  `Papers.«arxiv-2602.19744».theorem_3_same_invariant_measure_projective`,
  `Papers.«arxiv-2602.19744».thm3_hyp_witness`,
  `Papers.«arxiv-2602.19744».remark_thm3_exceptional_dual`: triple-flip characterization for
  $S_{123}$ (Theorem 3) and the algebraic exceptional-dual example.

## Source correspondence

- `InvariantMeasures.tex` (Sections 1–3, lines 73–156):
  flipped branch matrices $W_\lambda, W_\mu, W_\nu$, Theorem 1 (lines 78–100), Theorem 2
  (lines 104–132), Theorem 3 (lines 136–152), and Remark (lines 153–155).

## Formalization notes

- In Theorem 2(2) (`InvariantMeasures.tex`, line 110), the text reads "then the maps $T$ and
  $S_{12}$ both have a natural dual" in place of $S_{23}$. `theorem_2_2` proves the sharp
  result for $S_{23}$, and `thm2_2_S12_counterexample` exhibits a counterexample for
  $S_{12}$ at the paper's witness $(\lambda, \mu, \nu) = (1, 9/2, 6)$.
- In Theorem 2(3) (`InvariantMeasures.tex`, line 113), the statement asserts that $T$ and
  $S_{13}$ have the same invariant measure only in the linear case $(\lambda, \mu, \nu) =
  (1, 3, 3)$, whereas the proof (line 131) derives the reversed-orientation branch $\mu = 3$,
  $\lambda \nu = 3$, which admits a one-parameter family of non-linear solutions including the
  paper's witness $(\lambda, \mu, \nu) = (2, 3, 3/2)$. `theorem_2_3` characterizes this
  reversed-orientation branch bidirectionally (`↔`), and `ThreeBranchMeasures.lean` proves
  that $T$ and $S_{13}$ indeed share a positive finite invariant measure on $[0, 1]$ at
  $(\lambda, \mu, \nu) = (2, 3, 3/2)$ and throughout the family $\lambda \in (0, 3)$, $\mu = 3$,
  $\nu = 3 / \lambda$.
-/

@[expose] public section

namespace Papers.arxiv_2602_19744

open MeasureTheory Set
open scoped Matrix

section ThreeBranchDefinitions

variable {K : Type*} [CommRing K]

/-- Flip matrix $F = \bigl(\begin{smallmatrix} 1 & 0 \\ 1 & -1 \end{smallmatrix}\bigr)$
implementing $t \mapsto 1 - t$ on the right: $M F$ represents $x \mapsto V_M(1 - x)$, the inverse
branch of $1 - T$. -/
def flipMat : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => -1

/-- First inverse branch matrix $V_\lambda = \bigl(\begin{smallmatrix} 3 & 3\lambda - 3 \\ 0 &
\lambda \end{smallmatrix}\bigr)$ of the three-branch map $T(\lambda, \mu, \nu)$. -/
def branchMatL (l : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => 3 * l - 3 | 1, 0 => 0 | 1, 1 => l

@[simp] lemma branchMatL_00 (l : K) : branchMatL l 0 0 = 3 := rfl
@[simp] lemma branchMatL_01 (l : K) : branchMatL l 0 1 = 3 * l - 3 := rfl
@[simp] lemma branchMatL_10 (l : K) : branchMatL l 1 0 = 0 := rfl
@[simp] lemma branchMatL_11 (l : K) : branchMatL l 1 1 = l := rfl

/-- Second inverse branch matrix $V_\mu = \bigl(\begin{smallmatrix} 9 & 3\mu - 9 \\ 3 & 2\mu - 3
\end{smallmatrix}\bigr)$ of the three-branch map $T(\lambda, \mu, \nu)$. -/
def branchMatM (m : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => 9 | 0, 1 => 3 * m - 9 | 1, 0 => 3 | 1, 1 => 2 * m - 3

@[simp] lemma branchMatM_00 (m : K) : branchMatM m 0 0 = 9 := rfl
@[simp] lemma branchMatM_01 (m : K) : branchMatM m 0 1 = 3 * m - 9 := rfl
@[simp] lemma branchMatM_10 (m : K) : branchMatM m 1 0 = 3 := rfl
@[simp] lemma branchMatM_11 (m : K) : branchMatM m 1 1 = 2 * m - 3 := rfl

/-- Third inverse branch matrix $V_\nu = \bigl(\begin{smallmatrix} 3 & \nu - 3 \\ 2 & \nu - 2
\end{smallmatrix}\bigr)$ of the three-branch map $T(\lambda, \mu, \nu)$. -/
def branchMatN (n : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => n - 3 | 1, 0 => 2 | 1, 1 => n - 2

@[simp] lemma branchMatN_00 (n : K) : branchMatN n 0 0 = 3 := rfl
@[simp] lemma branchMatN_01 (n : K) : branchMatN n 0 1 = n - 3 := rfl
@[simp] lemma branchMatN_10 (n : K) : branchMatN n 1 0 = 2 := rfl
@[simp] lemma branchMatN_11 (n : K) : branchMatN n 1 1 = n - 2 := rfl

/-- Flipped first inverse branch matrix
$W_\lambda = \bigl(\begin{smallmatrix} 3\lambda & -3\lambda + 3 \\ \lambda & -\lambda
\end{smallmatrix}\bigr)$. -/
def flippedMatL (l : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 * l | 0, 1 => -3 * l + 3 | 1, 0 => l | 1, 1 => -l

@[simp] lemma flippedMatL_00 (l : K) : flippedMatL l 0 0 = 3 * l := rfl
@[simp] lemma flippedMatL_01 (l : K) : flippedMatL l 0 1 = -3 * l + 3 := rfl
@[simp] lemma flippedMatL_10 (l : K) : flippedMatL l 1 0 = l := rfl
@[simp] lemma flippedMatL_11 (l : K) : flippedMatL l 1 1 = -l := rfl

/-- Flipped second inverse branch matrix
$W_\mu = \bigl(\begin{smallmatrix} 3\mu & -3\mu + 9 \\ 2\mu & -2\mu + 3
\end{smallmatrix}\bigr)$. -/
def flippedMatM (m : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => 3 * m | 0, 1 => -3 * m + 9 | 1, 0 => 2 * m | 1, 1 => -2 * m + 3

@[simp] lemma flippedMatM_00 (m : K) : flippedMatM m 0 0 = 3 * m := rfl
@[simp] lemma flippedMatM_01 (m : K) : flippedMatM m 0 1 = -3 * m + 9 := rfl
@[simp] lemma flippedMatM_10 (m : K) : flippedMatM m 1 0 = 2 * m := rfl
@[simp] lemma flippedMatM_11 (m : K) : flippedMatM m 1 1 = -2 * m + 3 := rfl

/-- Flipped third inverse branch matrix
$W_\nu = \bigl(\begin{smallmatrix} \nu & -\nu + 3 \\ \nu & -\nu + 2
\end{smallmatrix}\bigr)$. -/
def flippedMatN (n : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => n | 0, 1 => -n + 3 | 1, 0 => n | 1, 1 => -n + 2

@[simp] lemma flippedMatN_00 (n : K) : flippedMatN n 0 0 = n := rfl
@[simp] lemma flippedMatN_01 (n : K) : flippedMatN n 0 1 = -n + 3 := rfl
@[simp] lemma flippedMatN_10 (n : K) : flippedMatN n 1 0 = n := rfl
@[simp] lemma flippedMatN_11 (n : K) : flippedMatN n 1 1 = -n + 2 := rfl

@[simp]
lemma branchMatL_mul_flipMat (l : K) : branchMatL l * flipMat = flippedMatL l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [branchMatL, flipMat, flippedMatL, Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp]
lemma branchMatM_mul_flipMat (m : K) : branchMatM m * flipMat = flippedMatM m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [branchMatM, flipMat, flippedMatM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
lemma branchMatN_mul_flipMat (n : K) : branchMatN n * flipMat = flippedMatN n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [branchMatN, flipMat, flippedMatN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Compatibility polynomial $(CT)$: $\lambda \mu + \mu - (\lambda \nu + 3\lambda)$. -/
def condCT (l m n : K) : K := l * m + m - (l * n + 3 * l)

lemma condCT_def (l m n : K) : condCT l m n = l * m + m - (l * n + 3 * l) := rfl

/-- Compatibility polynomial $(CS_1)$: $\lambda \mu \nu + 3\lambda \mu + 12\mu - (9\nu + 27)$. -/
def condCS1 (l m n : K) : K := l * m * n + 3 * l * m + 12 * m - (9 * n + 27)

/-- Compatibility polynomial $(CS_2)$: $\lambda \mu \nu - 9$. -/
def condCS2 (l m n : K) : K := l * m * n - 9

/-- Compatibility polynomial $(CS_3)$: $4\lambda \nu - \mu \nu - \lambda \mu \nu + 3\lambda + 3$. -/
def condCS3 (l m n : K) : K := 4 * l * n - m * n - l * m * n + 3 * l + 3

/-- Compatibility polynomial $(CS_{12})$: $\mu \nu - \lambda \nu - 3\lambda - 3$. -/
def condCS12 (l m n : K) : K := m * n - l * n - 3 * l - 3

/-- Compatibility polynomial $(CS_{23})$: $\lambda \mu \nu + 3\mu - 9\nu + 3\lambda \mu$. -/
def condCS23 (l m n : K) : K := l * m * n + 3 * m - 9 * n + 3 * l * m

/-- Compatibility polynomial $(CS_{13})$: $\lambda \mu \nu + 3\mu \nu - 9\nu - 9$. -/
def condCS13 (l m n : K) : K := l * m * n + 3 * m * n - 9 * n - 9

lemma condCS13_def (l m n : K) : condCS13 l m n = l * m * n + 3 * m * n - 9 * n - 9 := rfl

/-- Compatibility polynomial $(CS_{123})$:
$\lambda \mu - 4\lambda \nu + \mu \nu - 3\lambda + 4\mu - 3\nu$. -/
def condCS123 (l m n : K) : K := l * m - 4 * l * n + m * n - 3 * l + 4 * m - 3 * n

end ThreeBranchDefinitions

section BranchCharacterization

variable {K : Type*} [Field K]

lemma hasNaturalDualMat_branchMatL_iff (l A B D : K) :
    HasNaturalDualMat (branchMatL l) A B D ↔ A * (3 * l - 3) + B * l = 3 * B := by
  rw [hasNaturalDualMat_iff]
  simp only [branchMatL, Matrix.of_apply]
  constructor <;> intro h <;> linear_combination h

lemma hasNaturalDualMat_branchMatM_iff (m A B D : K) :
    HasNaturalDualMat (branchMatM m) A B D ↔ (3 * m - 9) * A + (2 * m - 12) * B - 3 * D = 0 := by
  rw [hasNaturalDualMat_iff]
  simp only [branchMatM, Matrix.of_apply]
  constructor <;> intro h <;> linear_combination h

lemma hasNaturalDualMat_branchMatN_iff (n A B D : K) :
    HasNaturalDualMat (branchMatN n) A B D ↔ (n - 3) * A + (n - 5) * B - 2 * D = 0 := by
  rw [hasNaturalDualMat_iff]
  simp only [branchMatN, Matrix.of_apply]
  constructor <;> intro h <;> linear_combination h

lemma hasNaturalDualMat_flippedMatL_iff (l A B D : K) :
    HasNaturalDualMat (flippedMatL l) A B D ↔ A * (3 - 3 * l) - 4 * l * B - l * D = 0 := by
  rw [hasNaturalDualMat_iff]
  simp only [flippedMatL, Matrix.of_apply]
  constructor <;> intro h <;> linear_combination h

lemma hasNaturalDualMat_flippedMatM_iff (m A B D : K) :
    HasNaturalDualMat (flippedMatM m) A B D ↔
      A * (-3 * m + 9) + B * (-5 * m + 3) - 2 * m * D = 0 := by
  rw [hasNaturalDualMat_iff]
  simp only [flippedMatM, Matrix.of_apply]
  constructor <;> intro h <;> linear_combination h

lemma hasNaturalDualMat_flippedMatN_iff (n A B D : K) :
    HasNaturalDualMat (flippedMatN n) A B D ↔ A * (3 - n) + B * (2 - 2 * n) - n * D = 0 := by
  rw [hasNaturalDualMat_iff]
  simp only [flippedMatN, Matrix.of_apply]
  constructor <;> intro h <;> linear_combination h

/-- The unflipped three-branch map $T(\lambda, \mu, \nu)$ admits a nontrivial natural dual
$\Psi(A, B, D)$ whenever $(CT) = 0$, explicitly via $(A, B, D) = (3 - \lambda, 3\lambda - 3,
3 + \lambda\nu - 6\lambda)$. -/
theorem exists_naturalDual_T [CharZero K] {l m n : K} (hCT : condCT l m n = 0) :
    ∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D := by
  refine ⟨3 - l, 3 * l - 3, 3 + l * n - 6 * l, ?_, ?_, ?_, ?_⟩
  · by_cases hl : l = 3
    · right; left; subst hl; norm_num
    · left; exact sub_ne_zero.mpr (Ne.symm hl)
  · rw [hasNaturalDualMat_branchMatL_iff]; ring
  · rw [hasNaturalDualMat_branchMatM_iff]
    unfold condCT at hCT
    linear_combination 3 * hCT
  · rw [hasNaturalDualMat_branchMatN_iff]; ring

/-- Converse direction for $T(\lambda, \mu, \nu)$: if $T$ admits a nontrivial natural dual
$\Psi(A, B, D)$ with $(A, B, D) \neq (0, 0, 0)$, then $(CT) = 0$. -/
theorem naturalDual_T_implies_condCT [CharZero K] {l m n A B D : K}
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hL : HasNaturalDualMat (branchMatL l) A B D)
    (hM : HasNaturalDualMat (branchMatM m) A B D)
    (hN : HasNaturalDualMat (branchMatN n) A B D) :
    condCT l m n = 0 := by
  rw [hasNaturalDualMat_branchMatL_iff] at hL
  rw [hasNaturalDualMat_branchMatM_iff] at hM
  rw [hasNaturalDualMat_branchMatN_iff] at hN
  by_contra hCT
  have h6 : (6 : K) * condCT l m n ≠ 0 := mul_ne_zero (by norm_num) hCT
  have h12 : (12 : K) * condCT l m n ≠ 0 := mul_ne_zero (by norm_num) hCT
  have hA_mul : 6 * condCT l m n * A = 0 := by
    unfold condCT
    linear_combination (4 * m - 3 * n - 9) * hL - (l - 3) * (2 * hM - 3 * hN)
  have hB_mul : 6 * condCT l m n * B = 0 := by
    unfold condCT
    linear_combination -(6 * m - 3 * n - 9) * hL + (3 * l - 3) * (2 * hM - 3 * hN)
  have hA : A = 0 := (mul_eq_zero.mp hA_mul).resolve_left h6
  have hB : B = 0 := (mul_eq_zero.mp hB_mul).resolve_left h6
  have hD_mul : 12 * condCT l m n * D = 0 := by
    linear_combination (n - 3) * hA_mul + (n - 5) * hB_mul - 6 * condCT l m n * hN
  have hD : D = 0 := (mul_eq_zero.mp hD_mul).resolve_left h12
  rcases hne with h | h | h
  · exact h hA
  · exact h hB
  · exact h hD

/-- Converse direction for the triple-flipped map $S_{123}$: if $S_{123}$ admits a nontrivial
natural dual $\Psi(A', B', D')$ with $(A', B', D') \neq (0, 0, 0)$ and $\lambda \neq 0$,
then $(CS_{123}) = 0$. -/
theorem naturalDual_S123_implies_condCS123 [CharZero K] {l m n A' B' D' : K}
    (hl0 : l ≠ 0)
    (hne : A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0)
    (hL : HasNaturalDualMat (flippedMatL l) A' B' D')
    (hM : HasNaturalDualMat (flippedMatM m) A' B' D')
    (hN : HasNaturalDualMat (flippedMatN n) A' B' D') :
    condCS123 l m n = 0 := by
  rw [hasNaturalDualMat_flippedMatL_iff] at hL
  rw [hasNaturalDualMat_flippedMatM_iff] at hM
  rw [hasNaturalDualMat_flippedMatN_iff] at hN
  by_contra hCS
  have h3l : -3 * l * condCS123 l m n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hl0) hCS
  have h3l2 : -3 * l ^ 2 * condCS123 l m n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0)) hCS
  have hE1 : (-3 * l * m + 6 * m - 9 * l) * A' + (-3 * l * m - 3 * l) * B' = 0 := by
    linear_combination 2 * m * hL - l * hM
  have hE2 : (-2 * l * n + 3 * n - 3 * l) * A' + (-2 * l * n - 2 * l) * B' = 0 := by
    linear_combination n * hL - l * hN
  have hA'_mul : -3 * l * condCS123 l m n * A' = 0 := by
    unfold condCS123
    linear_combination (-2 * l * n - 2 * l) * hE1 - (-3 * l * m - 3 * l) * hE2
  have hB'_mul : -3 * l * condCS123 l m n * B' = 0 := by
    unfold condCS123
    linear_combination -(-2 * l * n + 3 * n - 3 * l) * hE1 + (-3 * l * m + 6 * m - 9 * l) * hE2
  have hD'_mul : -3 * l ^ 2 * condCS123 l m n * D' = 0 := by
    linear_combination (3 - 3 * l) * hA'_mul - 4 * l * hB'_mul + 3 * l * condCS123 l m n * hL
  have hA' : A' = 0 := (mul_eq_zero.mp hA'_mul).resolve_left h3l
  have hB' : B' = 0 := (mul_eq_zero.mp hB'_mul).resolve_left h3l
  have hD' : D' = 0 := (mul_eq_zero.mp hD'_mul).resolve_left h3l2
  rcases hne with h | h | h
  · exact h hA'
  · exact h hB'
  · exact h hD'

/-- Dual interval endpoints for $T(\lambda, \mu, \nu)$ with $(A, B, D) = (3 - \lambda, 3\lambda - 3,
3 + \lambda\nu - 6\lambda)$ when $\lambda \neq 0$:
$B / A = (3\lambda - 3)/(3 - \lambda)$ and $(B + D)/(A + B) = (\nu - 3)/2$. -/
lemma dual_endpoints_T [CharZero K] {l n : K} (hl0 : l ≠ 0) :
    let A := 3 - l
    let B := 3 * l - 3
    let D := 3 + l * n - 6 * l
    B / A = (3 * l - 3) / (3 - l) ∧ (B + D) / (A + B) = (n - 3) / 2 := by
  intro A B D
  refine ⟨rfl, ?_⟩
  have hAB : A + B = 2 * l := by simp only [A, B]; ring
  have hBD : B + D = l * (n - 3) := by simp only [B, D]; ring
  rw [hAB, hBD]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  field_simp [hl0, h2]

section Uniqueness

variable [CharZero K]

private lemma six_ne_zero : (6 : K) ≠ 0 := by norm_num

/-- Uniqueness up to scalar of natural duals for $T$: every triple $(A, B, D)$ satisfying the
$V_\lambda$ and $V_\nu$ equations is a scalar multiple of
$(3 - \lambda, 3\lambda - 3, 3 + \lambda\nu - 6\lambda)$. -/
theorem hasNaturalDual_T_unique {l m n A B D : K}
    (hL : HasNaturalDualMat (branchMatL l) A B D)
    (_hM : HasNaturalDualMat (branchMatM m) A B D)
    (hN : HasNaturalDualMat (branchMatN n) A B D) :
    ∃ c : K, A = c * (3 - l) ∧ B = c * (3 * l - 3) ∧ D = c * (3 + l * n - 6 * l) := by
  rw [hasNaturalDualMat_branchMatL_iff] at hL
  rw [hasNaturalDualMat_branchMatN_iff] at hN
  refine ⟨(3 * A + B) / 6, ?_, ?_, ?_⟩ <;> field_simp [six_ne_zero]
  · linear_combination hL
  · linear_combination -3 * hL
  · linear_combination -3 * hN + (6 - n) * hL

/-- Uniqueness up to scalar of natural duals for $S_1$ when $\mu \neq 0$. -/
theorem hasNaturalDual_S1_unique {l m n A' B' D' : K} (hm0 : m ≠ 0)
    (_hL : HasNaturalDualMat (flippedMatL l) A' B' D')
    (hM : HasNaturalDualMat (branchMatM m) A' B' D')
    (hN : HasNaturalDualMat (branchMatN n) A' B' D') :
    ∃ c : K, A' = c * (4 * m - 3 * n - 9) ∧ B' = c * (-6 * m + 3 * n + 9) ∧
      D' = c * (-m * n + 9 * m - 3 * n - 9) := by
  rw [hasNaturalDualMat_branchMatM_iff] at hM; rw [hasNaturalDualMat_branchMatN_iff] at hN
  have hm2 : (-2 : K) * m ≠ 0 := mul_ne_zero (by norm_num) hm0
  refine ⟨(A' + B') / (-2 * m), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hm2]; linear_combination 3 * hN - 2 * hM
  · rw [div_mul_eq_mul_div, eq_div_iff hm2]; linear_combination 2 * hM - 3 * hN
  · rw [div_mul_eq_mul_div, eq_div_iff hm2]; linear_combination (m + 3) * hN - 2 * hM

/-- Uniqueness up to scalar of natural duals for $S_2$. -/
theorem hasNaturalDual_S2_unique {l m n A' B' D' : K}
    (hL : HasNaturalDualMat (branchMatL l) A' B' D')
    (_hM : HasNaturalDualMat (flippedMatM m) A' B' D')
    (hN : HasNaturalDualMat (branchMatN n) A' B' D') :
    ∃ c : K, A' = c * (3 - l) ∧ B' = c * (3 * l - 3) ∧ D' = c * (3 + l * n - 6 * l) := by
  rw [hasNaturalDualMat_branchMatL_iff] at hL; rw [hasNaturalDualMat_branchMatN_iff] at hN
  refine ⟨(3 * A' + B') / 6, ?_, ?_, ?_⟩ <;> field_simp [six_ne_zero]
  · linear_combination hL
  · linear_combination -3 * hL
  · linear_combination -3 * hN + (6 - n) * hL

/-- Uniqueness up to scalar of natural duals for $S_3$. -/
theorem hasNaturalDual_S3_unique {l m n A' B' D' : K}
    (hL : HasNaturalDualMat (branchMatL l) A' B' D')
    (hM : HasNaturalDualMat (branchMatM m) A' B' D')
    (_hN : HasNaturalDualMat (flippedMatN n) A' B' D') :
    ∃ c : K, A' = c * (3 - l) ∧ B' = c * (3 * l - 3) ∧
      D' = c * (l * m - 9 * l + m + 3) := by
  rw [hasNaturalDualMat_branchMatL_iff] at hL; rw [hasNaturalDualMat_branchMatM_iff] at hM
  refine ⟨(3 * A' + B') / 6, ?_, ?_, ?_⟩ <;> field_simp [six_ne_zero]
  · linear_combination hL
  · linear_combination -3 * hL
  · linear_combination -2 * hM + (9 - m) * hL

/-- Uniqueness up to scalar of natural duals for $S_{12}$. -/
theorem hasNaturalDual_S12_unique {l m n A' B' D' : K}
    (_hL : HasNaturalDualMat (flippedMatL l) A' B' D')
    (hM : HasNaturalDualMat (flippedMatM m) A' B' D')
    (hN : HasNaturalDualMat (branchMatN n) A' B' D') :
    ∃ c : K, A' = c * (m * n - 3) ∧ B' = c * (9 - m * n) ∧
      D' = c * (-18 + 3 * n + m * n) := by
  rw [hasNaturalDualMat_flippedMatM_iff] at hM; rw [hasNaturalDualMat_branchMatN_iff] at hN
  refine ⟨(A' + B') / 6, ?_, ?_, ?_⟩ <;> field_simp [six_ne_zero]
  · linear_combination hM - m * hN
  · linear_combination -hM + m * hN
  · linear_combination hM - (m + 3) * hN

/-- Uniqueness up to scalar of natural duals for $S_{23}$ when $\mu \neq 0$. -/
theorem hasNaturalDual_S23_unique {l m n A' B' D' : K} (hm0 : m ≠ 0)
    (hL : HasNaturalDualMat (branchMatL l) A' B' D')
    (hM : HasNaturalDualMat (flippedMatM m) A' B' D')
    (_hN : HasNaturalDualMat (flippedMatN n) A' B' D') :
    ∃ c : K, A' = c * (3 - l) ∧ B' = c * (3 * l - 3) ∧
      D' = c * ((9 - 6 * l * m + 3 * m) / m) := by
  rw [hasNaturalDualMat_branchMatL_iff] at hL; rw [hasNaturalDualMat_flippedMatM_iff] at hM
  refine ⟨(3 * A' + B') / 6, ?_, ?_, ?_⟩
  · field_simp [six_ne_zero]; linear_combination hL
  · field_simp [six_ne_zero]; linear_combination -3 * hL
  · field_simp [six_ne_zero, hm0]; linear_combination 6 * m * hL - 3 * hM

omit [CharZero K] in
/-- Uniqueness up to scalar of natural duals for $S_{13}$ when $2\lambda \nu + 2\lambda \neq 0$. -/
theorem hasNaturalDual_S13_unique {l m n A' B' D' : K} (h2ln : 2 * l * n + 2 * l ≠ 0)
    (hL : HasNaturalDualMat (flippedMatL l) A' B' D')
    (_hM : HasNaturalDualMat (branchMatM m) A' B' D')
    (hN : HasNaturalDualMat (flippedMatN n) A' B' D') :
    ∃ c : K, A' = c * (2 * l * n + 2 * l) ∧ B' = c * (-2 * l * n + 3 * n - 3 * l) ∧
      D' = c * (2 * l * n + 6 * l - 6 * n + 6) := by
  rw [hasNaturalDualMat_flippedMatL_iff] at hL; rw [hasNaturalDualMat_flippedMatN_iff] at hN
  refine ⟨A' / (2 * l * n + 2 * l), ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ h2ln]
  · rw [div_mul_eq_mul_div, eq_div_iff h2ln]; linear_combination -n * hL + l * hN
  · rw [div_mul_eq_mul_div, eq_div_iff h2ln]; linear_combination 2 * (n - 1) * hL - 4 * l * hN

/-- Uniqueness up to scalar of natural duals for $S_{123}$ when $\lambda \neq 0$ and
$\mu + 1 \neq 0$. -/
theorem hasNaturalDual_S123_unique {l m n A' B' D' : K} (hl0 : l ≠ 0) (hm1 : m + 1 ≠ 0)
    (hL : HasNaturalDualMat (flippedMatL l) A' B' D')
    (hM : HasNaturalDualMat (flippedMatM m) A' B' D')
    (_hN : HasNaturalDualMat (flippedMatN n) A' B' D') :
    ∃ c : K, A' = c * (l + l * m) ∧ B' = c * (-3 * l + 2 * m - l * m) ∧
      D' = c * (9 * l - 5 * m + l * m + 3) := by
  rw [hasNaturalDualMat_flippedMatL_iff] at hL; rw [hasNaturalDualMat_flippedMatM_iff] at hM
  have hlm1 : l + l * m ≠ 0 := by
    have hfac : l + l * m = l * (m + 1) := by ring
    rw [hfac]; exact mul_ne_zero hl0 hm1
  refine ⟨A' / (l + l * m), ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hlm1]
  · rw [div_mul_eq_mul_div, eq_div_iff hlm1]; linear_combination (-2 * m * hL + l * hM) / 3
  · rw [div_mul_eq_mul_div, eq_div_iff hlm1]; linear_combination ((5 * m - 3) * hL - 4 * l * hM) / 3

end Uniqueness

/-- Dual interval endpoints $B / A$ and $(B + D) / (A + B)$ are invariant under nonzero scaling
$(A, B, D) \mapsto (c A, c B, c D)$. -/
theorem endpoints_scale_invariant {c A B D : K} (hc : c ≠ 0) :
    (c * B) / (c * A) = B / A ∧ (c * B + c * D) / (c * A + c * B) = (B + D) / (A + B) := by
  constructor
  · exact mul_div_mul_left B A hc
  · rw [← mul_add c B D, ← mul_add c A B]; exact mul_div_mul_left (B + D) (A + B) hc

/-- Equal dual interval endpoints $\{\eta, \theta\} = \{\eta', \theta'\}$ (in either orientation)
yield identical unsigned invariant densities $\lvert h_{\eta,\theta}(x) \rvert =
\lvert h_{\eta',\theta'}(x) \rvert$ for all $x \in \mathbb{R}$. -/
theorem same_dualIntervalDensity_of_same_endpoints {η θ η' θ' : ℝ}
    (h : ({η, θ} : Set ℝ) = {η', θ'}) (x : ℝ) :
    |dualIntervalDensity η θ x| = |dualIntervalDensity η' θ' x| := by
  have hη : η ∈ ({η', θ'} : Set ℝ) := by rw [← h]; exact mem_insert η {θ}
  have hθ : θ ∈ ({η', θ'} : Set ℝ) := by rw [← h]; exact mem_insert_of_mem η (mem_singleton θ)
  have hη' : η' ∈ ({η, θ} : Set ℝ) := by rw [h]; exact mem_insert η' {θ'}
  have hθ' : θ' ∈ ({η, θ} : Set ℝ) := by rw [h]; exact mem_insert_of_mem η' (mem_singleton θ')
  simp only [mem_insert_iff, mem_singleton_iff] at hη hθ hη' hθ'
  rcases hη with rfl | rfl <;> rcases hθ with rfl | rfl
  · rcases hθ' with h' | h' <;> · subst h'; rfl
  · rfl
  · have hflip : dualIntervalDensity η θ x = -dualIntervalDensity θ η x := by
      simp only [dualIntervalDensity_def]; ring
    rw [hflip, abs_neg]
  · rcases hη' with rfl | rfl <;> rfl

/-- Equal dual interval endpoints $\{\eta, \theta\} = \{\eta', \theta'\}$ induce the exact same
`MeasureTheory.Measure.withDensity` measure on $[0, 1]$. -/
theorem same_dualIntervalMeasure_of_same_endpoints {η θ η' θ' : ℝ}
    (h : ({η, θ} : Set ℝ) = {η', θ'}) :
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal |dualIntervalDensity η θ x|) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal |dualIntervalDensity η' θ' x|) := by
  congr 1; ext x; rw [same_dualIntervalDensity_of_same_endpoints h x]

end BranchCharacterization

section Theorem1

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 1(1)**: If $(CT) = 0$ and $(CS_1) = 0$ with $\mu \neq 0$, then $\lambda \neq 0$ and
$\lambda \neq 3$, both $T$ and $S_1$ (with $V_\lambda$ replaced by $W_\lambda$) admit nontrivial
natural duals with nonzero denominators and identical dual interval endpoints (hence the same
invariant density), and eliminating $\nu$ yields $\lambda^2 \mu + \lambda(\mu + 3) - 9 = 0$. -/
theorem theorem_1_1 {l m n : K} (hm0 : m ≠ 0)
    (hCT : condCT l m n = 0) (hCS1 : condCS1 l m n = 0) :
    (∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D ∧
      A ≠ 0 ∧ A + B ≠ 0 ∧
      ∃ A' B' D' : K, (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
        HasNaturalDualMat (flippedMatL l) A' B' D' ∧
        HasNaturalDualMat (branchMatM m) A' B' D' ∧
        HasNaturalDualMat (branchMatN n) A' B' D' ∧
        A' ≠ 0 ∧ A' + B' ≠ 0 ∧
        B' / A' = B / A ∧
        (B' + D') / (A' + B') = (B + D) / (A + B)) ∧
    l ^ 2 * m + l * (m + 3) - 9 = 0 := by
  have hpoly : l ^ 2 * m + l * (m + 3) - 9 = 0 := by
    have hmul : m * (l ^ 2 * m + l * (m + 3) - 9) = 0 := by
      unfold condCT at hCT; unfold condCS1 at hCS1
      linear_combination l * hCS1 + (l * m - 9) * hCT
    exact (mul_eq_zero.mp hmul).resolve_left hm0
  have hl0 : l ≠ 0 := by intro h0; rw [h0] at hpoly; norm_num at hpoly
  have hl3 : l ≠ 3 := by intro h3; rw [h3] at hpoly; exact hm0 (by linear_combination hpoly / 12)
  have hl3_ne : 3 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl3)
  have h2l : 2 * l ≠ 0 := mul_ne_zero two_ne_zero hl0
  refine ⟨⟨3 - l, 3 * l - 3, 3 + l * n - 6 * l, Or.inl hl3_ne, ?_, ?_, ?_, hl3_ne, ?_, ?_⟩, hpoly⟩
  · rw [hasNaturalDualMat_branchMatL_iff]; ring
  · rw [hasNaturalDualMat_branchMatM_iff]; unfold condCT at hCT; linear_combination 3 * hCT
  · rw [hasNaturalDualMat_branchMatN_iff]; ring
  · have hAB : (3 - l) + (3 * l - 3) = 2 * l := by ring
    rw [hAB]; exact h2l
  · have hBA' : (-6 * m + 3 * n + 9) * (3 - l) = (3 * l - 3) * (4 * m - 3 * n - 9) := by
      unfold condCT at hCT; linear_combination -6 * hCT
    have hA'0 : 4 * m - 3 * n - 9 ≠ 0 := by
      intro hA0
      have hB0 : -6 * m + 3 * n + 9 = 0 :=
        (mul_eq_zero.mp (by linear_combination hBA' + (3 * l - 3) * hA0)).resolve_right hl3_ne
      exact hm0 (by linear_combination (-hA0 - hB0) / 2)
    refine ⟨4 * m - 3 * n - 9, -6 * m + 3 * n + 9, -m * n + 9 * m - 3 * n - 9, Or.inl hA'0,
      ?_, ?_, ?_, hA'0, ?_, ?_, ?_⟩
    · rw [hasNaturalDualMat_flippedMatL_iff]; unfold condCS1 at hCS1; linear_combination hCS1
    · rw [hasNaturalDualMat_branchMatM_iff]; ring
    · rw [hasNaturalDualMat_branchMatN_iff]; ring
    · have hAB' : (4 * m - 3 * n - 9) + (-6 * m + 3 * n + 9) = -2 * m := by ring
      rw [hAB']; exact mul_ne_zero (by norm_num) hm0
    · rw [div_eq_div_iff hA'0 hl3_ne]; exact hBA'
    · have hAB' : (4 * m - 3 * n - 9) + (-6 * m + 3 * n + 9) = -2 * m := by ring
      have hBD' : (-6 * m + 3 * n + 9) + (-m * n + 9 * m - 3 * n - 9) = -m * (n - 3) := by ring
      have hAB : (3 - l) + (3 * l - 3) = 2 * l := by ring
      have hBD : (3 * l - 3) + (3 + l * n - 6 * l) = l * (n - 3) := by ring
      rw [hAB', hBD', hAB, hBD]; field_simp [hm0, hl0, two_ne_zero]

/-- Exact rational witness for Theorem 1(1): $(\lambda, \mu, \nu) = (3/4, 36/7, 9)$. -/
theorem thm1_1_witness :
    condCT (3 / 4 : ℚ) (36 / 7) 9 = 0 ∧ condCS1 (3 / 4 : ℚ) (36 / 7) 9 = 0 := by
  unfold condCT condCS1; constructor <;> norm_num

/-- Non-vacuity witness showing $(3/4, 36/7, 9) : \mathbb{Q}^3$ satisfies all hypotheses of
`theorem_1_1`. -/
theorem thm1_1_hyp_witness :
    (36 / 7 : ℚ) ≠ 0 ∧ condCT (3 / 4 : ℚ) (36 / 7) 9 = 0 ∧
      condCS1 (3 / 4 : ℚ) (36 / 7) 9 = 0 := by
  refine ⟨by norm_num, thm1_1_witness.1, thm1_1_witness.2⟩

/-- **Theorem 1(2)**: If $(CT) = 0$ and $(CS_2) = 0$, then both $T$ and $S_2$ (with $V_\mu$
replaced by $W_\mu$) share the exact same nontrivial natural dual $\Psi(A, B, D)$ (even at
$(3, 3, 1)$), when $\lambda \neq 3$ they share identical dual interval endpoints, and
eliminating $\lambda$ yields $\mu^2 \nu + 9\mu - 9\nu - 27 = 0$. -/
theorem theorem_1_2 {l m n : K} (hCT : condCT l m n = 0) (hCS2 : condCS2 l m n = 0) :
    (∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D ∧
      HasNaturalDualMat (flippedMatM m) A B D ∧
      (l ≠ 3 →
        B / A = (3 * l - 3) / (3 - l) ∧
        (B + D) / (A + B) = (n - 3) / 2)) ∧
    m ^ 2 * n + 9 * m - 9 * n - 27 = 0 := by
  have hl0 : l ≠ 0 := by intro h0; unfold condCS2 at hCS2; rw [h0] at hCS2; norm_num at hCS2
  refine ⟨⟨3 - l, 3 * l - 3, 3 + l * n - 6 * l, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · by_cases hl : l = 3
    · right; left; subst hl; norm_num
    · left; exact sub_ne_zero.mpr (Ne.symm hl)
  · rw [hasNaturalDualMat_branchMatL_iff]; ring
  · rw [hasNaturalDualMat_branchMatM_iff]; unfold condCT at hCT; linear_combination 3 * hCT
  · rw [hasNaturalDualMat_branchMatN_iff]; ring
  · rw [hasNaturalDualMat_flippedMatM_iff]; unfold condCS2 at hCS2; linear_combination -2 * hCS2
  · intro _; exact dual_endpoints_T hl0
  · unfold condCT at hCT; unfold condCS2 at hCS2
    linear_combination m * n * hCT + (-m + n + 3) * hCS2

/-- Exact rational witness for Theorem 1(2): $(\lambda, \mu, \nu) = (3, 3, 1)$. -/
theorem thm1_2_witness :
    condCT (3 : ℚ) 3 1 = 0 ∧ condCS2 (3 : ℚ) 3 1 = 0 := by
  unfold condCT condCS2; constructor <;> norm_num

/-- Non-vacuity witness showing $(3, 3, 1) : \mathbb{Q}^3$ satisfies all hypotheses of
`theorem_1_2`. -/
theorem thm1_2_hyp_witness :
    condCT (3 : ℚ) 3 1 = 0 ∧ condCS2 (3 : ℚ) 3 1 = 0 :=
  thm1_2_witness

/-- **Theorem 1(3)**: If $(CT) = 0$ and $(CS_3) = 0$, then both $T$ and $S_3$ (with $V_\nu$
replaced by $W_\nu$) share the exact same nontrivial natural dual $\Psi(A, B, D)$, when
$\lambda \neq 3$ they share identical dual interval endpoints, and adding $\nu \cdot (CT)$ to
$(CS_3)$ yields $\lambda \nu^2 - \lambda \nu - 3\lambda - 3 = 0$. -/
theorem theorem_1_3 {l m n : K} (hCT : condCT l m n = 0) (hCS3 : condCS3 l m n = 0) :
    (∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D ∧
      HasNaturalDualMat (flippedMatN n) A B D ∧
      (l ≠ 3 →
        B / A = (3 * l - 3) / (3 - l) ∧
        (B + D) / (A + B) = (n - 3) / 2)) ∧
    l * n ^ 2 - l * n - 3 * l - 3 = 0 := by
  have hpoly : l * n ^ 2 - l * n - 3 * l - 3 = 0 := by
    unfold condCT at hCT; unfold condCS3 at hCS3
    linear_combination -n * hCT - hCS3
  have hl0 : l ≠ 0 := by intro h0; rw [h0] at hpoly; norm_num at hpoly
  refine ⟨⟨3 - l, 3 * l - 3, l * m - 9 * l + m + 3, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpoly⟩
  · by_cases hl : l = 3
    · right; left; subst hl; norm_num
    · left; exact sub_ne_zero.mpr (Ne.symm hl)
  · rw [hasNaturalDualMat_branchMatL_iff]; ring
  · rw [hasNaturalDualMat_branchMatM_iff]; ring
  · rw [hasNaturalDualMat_branchMatN_iff]; unfold condCT at hCT; linear_combination -2 * hCT
  · rw [hasNaturalDualMat_flippedMatN_iff]; unfold condCS3 at hCS3; linear_combination hCS3
  · intro _
    have hD_eq : l * m - 9 * l + m + 3 = 3 + l * n - 6 * l := by
      unfold condCT at hCT; linear_combination hCT
    rw [hD_eq]; exact dual_endpoints_T hl0

/-- Exact rational witness for Theorem 1(3): $(\lambda, \mu, \nu) = (27/13, 153/40, 8/3)$. -/
theorem thm1_3_witness :
    condCT (27 / 13 : ℚ) (153 / 40) (8 / 3) = 0 ∧
      condCS3 (27 / 13 : ℚ) (153 / 40) (8 / 3) = 0 := by
  unfold condCT condCS3; constructor <;> norm_num

/-- Non-vacuity witness showing $(27/13, 153/40, 8/3) : \mathbb{Q}^3$ satisfies all hypotheses of
`theorem_1_3`. -/
theorem thm1_3_hyp_witness :
    condCT (27 / 13 : ℚ) (153 / 40) (8 / 3) = 0 ∧
      condCS3 (27 / 13 : ℚ) (153 / 40) (8 / 3) = 0 :=
  thm1_3_witness

end Theorem1

section Theorem2

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 2(1)**: If $(CT) = 0$ and $(CS_{12}) = 0$, then both $T$ and $S_{12}$ admit
nontrivial natural duals, $\mu^2(1 + \lambda) - \mu(4\lambda + \lambda^2) - 3\lambda = 0$,
and for $\lambda \notin \{3, -3\}$ and $\nu \neq -3$, matching dual interval endpoints for any
nontrivial natural duals $(A, B, D)$ of $T$ and $(A', B', D')$ of $S_{12}$ forces the second
quadratic $(1 + \lambda)\mu^2 - 3\lambda \mu - 9 = 0$ (when $B/A = B'/A'$) and the linear case
$(\lambda, \mu, \nu) = (1, 3, 3)$. -/
theorem theorem_2_1 {l m n : K} (hl3 : l ≠ 3) (hlm3 : l + 3 ≠ 0) (hn3 : n + 3 ≠ 0)
    (hCT : condCT l m n = 0) (hCS12 : condCS12 l m n = 0) :
    (∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D) ∧
    (∃ A' B' D' : K, (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
      HasNaturalDualMat (flippedMatL l) A' B' D' ∧
      HasNaturalDualMat (flippedMatM m) A' B' D' ∧
      HasNaturalDualMat (branchMatN n) A' B' D') ∧
    (∀ A B D A' B' D' : K,
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) →
      HasNaturalDualMat (branchMatL l) A B D →
      HasNaturalDualMat (branchMatM m) A B D →
      HasNaturalDualMat (branchMatN n) A B D →
      (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) →
      HasNaturalDualMat (flippedMatL l) A' B' D' →
      HasNaturalDualMat (flippedMatM m) A' B' D' →
      HasNaturalDualMat (branchMatN n) A' B' D' →
      (({B / A, (B + D) / (A + B)} : Set K) = {B' / A', (B' + D') / (A' + B')} →
        (B / A = B' / A' → (1 + l) * m ^ 2 - 3 * l * m - 9 = 0) ∧
        (l = 1 ∧ m = 3 ∧ n = 3))) ∧
    m ^ 2 * (1 + l) - m * (4 * l + l ^ 2) - 3 * l = 0 := by
  have hl0 : l ≠ 0 := by
    intro h0; unfold condCT at hCT; unfold condCS12 at hCS12; rw [h0] at hCT hCS12
    have hm0 : m = 0 := by linear_combination hCT
    rw [hm0] at hCS12; norm_num at hCS12
  have hmn3 : m * n ≠ 3 := by
    intro hmn; unfold condCT at hCT; unfold condCS12 at hCS12
    exact hl0 ((mul_eq_zero.mp (by linear_combination -hCS12 + hmn : l * (n + 3) = 0)).resolve_right
      hn3)
  have hmn3' : m * n - 3 ≠ 0 := sub_ne_zero.mpr hmn3
  have hl3' : 3 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl3)
  have hquad1 : m ^ 2 * (1 + l) - m * (4 * l + l ^ 2) - 3 * l = 0 := by
    unfold condCT at hCT; unfold condCS12 at hCS12
    linear_combination l * hCS12 + (m - l) * hCT
  refine ⟨exists_naturalDual_T hCT, ?_, ?_, hquad1⟩
  · refine ⟨m * n - 3, 9 - m * n, -18 + 3 * n + m * n, Or.inl hmn3', ?_, ?_, ?_⟩
    · rw [hasNaturalDualMat_flippedMatL_iff]; unfold condCS12 at hCS12
      linear_combination 3 * hCS12
    · rw [hasNaturalDualMat_flippedMatM_iff]; ring
    · rw [hasNaturalDualMat_branchMatN_iff]; ring
  · intro A B D A' B' D' hne hL hM hN hne' hL' hM' hN' hset
    obtain ⟨c, rfl, rfl, rfl⟩ := hasNaturalDual_T_unique hL hM hN
    obtain ⟨c', rfl, rfl, rfl⟩ := hasNaturalDual_S12_unique hL' hM' hN'
    have hc : c ≠ 0 := fun h0 ↦ by subst h0; rcases hne with h | h | h <;> exact h (by ring)
    have hc' : c' ≠ 0 := fun h0 ↦ by subst h0; rcases hne' with h | h | h <;> exact h (by ring)
    obtain ⟨hsc1, hsc2⟩ := endpoints_scale_invariant hc (A := 3 - l) (B := 3 * l - 3)
      (D := 3 + l * n - 6 * l)
    obtain ⟨hsc1', hsc2'⟩ := endpoints_scale_invariant hc' (A := m * n - 3) (B := 9 - m * n)
      (D := -18 + 3 * n + m * n)
    obtain ⟨_, hT2⟩ := dual_endpoints_T hl0
    have hAB' : (m * n - 3) + (9 - m * n) = 6 := by ring
    have hBD' : (9 - m * n) + (-18 + 3 * n + m * n) = 3 * (n - 3) := by ring
    have hS2 : ((9 - m * n) + (-18 + 3 * n + m * n)) / ((m * n - 3) + (9 - m * n)) =
        (n - 3) / 2 := by
      rw [hAB', hBD']; field_simp [six_ne_zero, two_ne_zero]; ring
    rw [hsc1, hsc2, hT2, hsc1', hsc2', hS2] at hset
    have heq_case : (3 * l - 3) / (3 - l) = (9 - m * n) / (m * n - 3) →
        (1 + l) * m ^ 2 - 3 * l * m - 9 = 0 ∧ l = 1 ∧ m = 3 ∧ n = 3 := by
      intro heq
      rw [div_eq_div_iff hl3' hmn3'] at heq
      have hlmn : l * m * n = 9 := by linear_combination heq / 2
      have hquad2 : (1 + l) * m ^ 2 - 3 * l * m - 9 = 0 := by
        unfold condCT at hCT; linear_combination m * hCT + hlmn
      have hm_eq : (l ^ 2 + l) * m = 9 - 3 * l := by linear_combination hquad2 - hquad1
      have hm3 : m = 3 := by
        have h9m : 9 * (m - 3) = 0 := by linear_combination l * hquad2 - (m - 3) * hm_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h9m).resolve_left (by norm_num))
      have hfac_l : -3 * (l - 1) * (l + 3) = 0 := by rw [hm3] at hquad1; linear_combination hquad1
      have hl1 : l = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp hfac_l).resolve_right hlm3)).resolve_left (by norm_num))
      have hn3_val : n = 3 := by rw [hl1, hm3] at hlmn; linear_combination hlmn / 3
      exact ⟨hquad2, hl1, hm3, hn3_val⟩
    have hmem : (9 - m * n) / (m * n - 3) ∈
        ({(3 * l - 3) / (3 - l), (n - 3) / 2} : Set K) := by rw [hset]; exact mem_insert _ _
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    have hlin : l = 1 ∧ m = 3 ∧ n = 3 := by
      rcases hmem with h1 | h2
      · exact (heq_case h1.symm).2
      · rw [div_eq_div_iff hmn3' two_ne_zero] at h2
        have h2_diff : (n - 3) * (m * n - 3) - (9 - m * n) * 2 = 0 := by linear_combination -h2
        have hmn0 : m * n ≠ 0 := by
          intro hzero
          have h9 : (-9 : K) = 0 := by
            unfold condCS12 at hCS12
            linear_combination 3 * hCS12 + l * ((n - 1) * hzero - h2_diff) - 3 * hzero
          norm_num at h9
        have hm3_mul : m * n * (m - 3) = 0 := by
          unfold condCT at hCT; unfold condCS12 at hCS12
          linear_combination (n + 3) * hCT + (m - n - 3) * hCS12 + h2_diff
        have hm3 : m = 3 := sub_eq_zero.mp ((mul_eq_zero.mp hm3_mul).resolve_left hmn0)
        rw [hm3] at h2_diff
        have hn_fac : 3 * (n - 3) * (n + 1) = 0 := by linear_combination h2_diff
        have hn_or : n - 3 = 0 ∨ n + 1 = 0 := by
          rcases mul_eq_zero.mp hn_fac with h3n | hn1
          · left; exact (mul_eq_zero.mp h3n).resolve_left three_ne_zero
          · right; exact hn1
        rcases hn_or with hn3_sub | hn1
        · have hn3_val : n = 3 := sub_eq_zero.mp hn3_sub
          unfold condCS12 at hCS12; rw [hm3, hn3_val] at hCS12
          exact ⟨by linear_combination -hCS12 / 6, hm3, hn3_val⟩
        · have hn_val : n = -1 := eq_neg_of_add_eq_zero_left hn1
          unfold condCT at hCT; rw [hm3, hn_val] at hCT
          exact False.elim (hlm3 (by linear_combination hCT))
    refine ⟨fun heq ↦ (heq_case ?_).1, hlin⟩
    rw [hsc1, hsc1'] at heq; exact heq

/-- Exact rational witness for Theorem 2(1): $(\lambda, \mu, \nu) = (1/2, 2, 3)$. -/
theorem thm2_1_witness :
    condCT (1 / 2 : ℚ) 2 3 = 0 ∧ condCS12 (1 / 2 : ℚ) 2 3 = 0 := by
  unfold condCT condCS12; constructor <;> norm_num

/-- Non-vacuity witness showing $(1/2, 2, 3) : \mathbb{Q} \times \mathbb{Q} \times \mathbb{Q}$
satisfies all hypotheses of `theorem_2_1`. -/
theorem thm2_1_hyp_witness :
    (1 / 2 : ℚ) ≠ 3 ∧ (1 / 2 : ℚ) + 3 ≠ 0 ∧ (3 : ℚ) + 3 ≠ 0 ∧
      condCT (1 / 2 : ℚ) 2 3 = 0 ∧ condCS12 (1 / 2 : ℚ) 2 3 = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, thm2_1_witness.1, thm2_1_witness.2⟩

/-- **Theorem 2(2)** (repaired for $S_{23}$): If $(CT) = 0$ and $(CS_{23}) = 0$, then both $T$
and $S_{23}$ admit nontrivial natural duals, and for $\lambda \notin \{0, 3, -3\}$ and
$\mu, \nu \neq 0$, matching dual interval endpoints for any nontrivial natural duals $(A, B, D)$
of $T$ and $(A', B', D')$ of $S_{23}$ forces the second quadratic
$(\lambda^2 + \lambda)\mu^2 - (6\lambda + 9)\mu + 27\lambda = 0$ (when same-oriented) and the
linear case $(\lambda, \mu, \nu) = (1, 3, 3)$. -/
theorem theorem_2_2 {l m n : K} (hl0 : l ≠ 0) (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hl3 : l ≠ 3) (hlm3 : l + 3 ≠ 0)
    (hCT : condCT l m n = 0) (hCS23 : condCS23 l m n = 0) :
    (∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D) ∧
    (∃ A' B' D' : K, (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A' B' D' ∧
      HasNaturalDualMat (flippedMatM m) A' B' D' ∧
      HasNaturalDualMat (flippedMatN n) A' B' D') ∧
    (∀ A B D A' B' D' : K,
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) →
      HasNaturalDualMat (branchMatL l) A B D →
      HasNaturalDualMat (branchMatM m) A B D →
      HasNaturalDualMat (branchMatN n) A B D →
      (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) →
      HasNaturalDualMat (branchMatL l) A' B' D' →
      HasNaturalDualMat (flippedMatM m) A' B' D' →
      HasNaturalDualMat (flippedMatN n) A' B' D' →
      (({B / A, (B + D) / (A + B)} : Set K) = {B' / A', (B' + D') / (A' + B')} →
        ((B / A = B' / A' ∧ (B + D) / (A + B) = (B' + D') / (A' + B')) →
          (l ^ 2 + l) * m ^ 2 - (6 * l + 9) * m + 27 * l = 0) ∧
        (l = 1 ∧ m = 3 ∧ n = 3))) := by
  have hl3' : 3 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl3)
  refine ⟨exists_naturalDual_T hCT, ?_, ?_⟩
  · refine ⟨3 - l, 3 * l - 3, (9 - 6 * l * m + 3 * m) / m, Or.inl hl3', ?_, ?_, ?_⟩
    · rw [hasNaturalDualMat_branchMatL_iff]; ring
    · rw [hasNaturalDualMat_flippedMatM_iff]; field_simp [hm0]; ring
    · rw [hasNaturalDualMat_flippedMatN_iff]; unfold condCS23 at hCS23
      field_simp [hm0]; linear_combination hCS23
  · intro A B D A' B' D' hne hL hM hN hne' hL' hM' hN' hset
    obtain ⟨c, rfl, rfl, rfl⟩ := hasNaturalDual_T_unique hL hM hN
    obtain ⟨c', rfl, rfl, rfl⟩ := hasNaturalDual_S23_unique hm0 hL' hM' hN'
    have hc : c ≠ 0 := fun h0 ↦ by subst h0; rcases hne with h | h | h <;> exact h (by ring)
    have hc' : c' ≠ 0 := fun h0 ↦ by subst h0; rcases hne' with h | h | h <;> exact h (by ring)
    obtain ⟨hsc1, hsc2⟩ := endpoints_scale_invariant hc (A := 3 - l) (B := 3 * l - 3)
      (D := 3 + l * n - 6 * l)
    obtain ⟨hsc1', hsc2'⟩ := endpoints_scale_invariant hc' (A := 3 - l) (B := 3 * l - 3)
      (D := (9 - 6 * l * m + 3 * m) / m)
    obtain ⟨_, hT2⟩ := dual_endpoints_T hl0
    have hAB : (3 - l) + (3 * l - 3) = 2 * l := by ring
    have hBD' : (3 * l - 3) + (9 - 6 * l * m + 3 * m) / m = (9 - 3 * l * m) / m := by
      field_simp [hm0]; ring
    have hS2 : ((3 * l - 3) + (9 - 6 * l * m + 3 * m) / m) / ((3 - l) + (3 * l - 3)) =
        (9 - 3 * l * m) / (2 * l * m) := by rw [hAB, hBD', div_div, mul_comm m (2 * l)]
    have h2lm : 2 * l * m ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hl0) hm0
    have hquad2 : (l ^ 2 + l) * m ^ 2 - (6 * l + 9) * m + 27 * l = 0 := by
      unfold condCT at hCT; unfold condCS23 at hCS23
      linear_combination l * hCS23 + (l * m - 9) * hCT
    rw [hsc1, hsc2, hT2, hsc1', hsc2', hS2] at hset
    have hmem : (9 - 3 * l * m) / (2 * l * m) ∈
        ({(3 * l - 3) / (3 - l), (n - 3) / 2} : Set K) := by
      rw [hset]; exact mem_insert_of_mem _ (mem_singleton _)
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    refine ⟨fun _ ↦ hquad2, ?_⟩
    rcases hmem with h1 | heq
    · rw [div_eq_div_iff h2lm hl3'] at h1
      have eqA : l * m * (l + 1) - 3 * (3 - l) = 0 := by linear_combination -h1 / 3
      have eqB : l ^ 2 * (n + 3) - 3 * (3 - l) = 0 := by
        unfold condCT at hCT; linear_combination eqA - l * hCT
      have eqC : 4 * l ^ 2 * n - 3 * (3 - l) * (l + 1) = 0 := by
        unfold condCS23 at hCS23
        linear_combination -(l * (l + 1) * hCS23 - (l * n + 3 * l + 3) * eqA) / 3
      have eqD : 9 * (l - 1) * (l + 3) = 0 := by linear_combination 4 * eqB - eqC
      have hl1 : l = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp eqD).resolve_right hlm3)).resolve_left (by norm_num))
      rw [hl1] at eqA
      have hm3 : m = 3 := by linear_combination eqA / 2
      unfold condCT at hCT; rw [hl1, hm3] at hCT
      exact ⟨hl1, hm3, by linear_combination -hCT⟩
    · rw [div_eq_div_iff h2lm two_ne_zero] at heq
      have hlmn : l * m * n = 9 := by linear_combination -heq / 2
      have hm_rel : (l + 1) * m = 3 * n - 3 := by
        unfold condCS23 at hCS23; linear_combination (hCS23 - hlmn) / 3
      have hn_rel : (3 - l) * n = 3 * l + 3 := by
        unfold condCT at hCT; linear_combination hCT - hm_rel
      have hln3 : l * n = 3 := by
        have hfac : -3 * n * (l * n - 3) = 0 := by
          linear_combination l * n * hm_rel - (l + 1) * hlmn + 3 * hn_rel
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hn0))
      have hn_lin : n = l + 2 := by linear_combination (hn_rel + hln3) / 3
      have hl_quad : (l - 1) * (l + 3) = 0 := by rw [hn_lin] at hln3; linear_combination hln3
      have hl1 : l = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hl_quad).resolve_right hlm3)
      have hn3 : n = 3 := by rw [hl1] at hn_lin; linear_combination hn_lin
      rw [hl1, hn3] at hlmn
      exact ⟨hl1, by linear_combination hlmn / 3, hn3⟩

/-- Exact rational witness for Theorem 2(2): $(\lambda, \mu, \nu) = (1, 9/2, 6)$. -/
theorem thm2_2_witness :
    condCT (1 : ℚ) (9 / 2) 6 = 0 ∧ condCS23 (1 : ℚ) (9 / 2) 6 = 0 := by
  unfold condCT condCS23; constructor <;> norm_num

/-- Non-vacuity witness showing $(1, 9/2, 6) : \mathbb{Q} \times \mathbb{Q} \times \mathbb{Q}$
satisfies all hypotheses of `theorem_2_2`. -/
theorem thm2_2_hyp_witness :
    (1 : ℚ) ≠ 0 ∧ (9 / 2 : ℚ) ≠ 0 ∧ (6 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 3 ∧ (1 : ℚ) + 3 ≠ 0 ∧
      condCT (1 : ℚ) (9 / 2) 6 = 0 ∧ condCS23 (1 : ℚ) (9 / 2) 6 = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    thm2_2_witness.1, thm2_2_witness.2⟩

/-- **Counterexample for Theorem 2(2)** (`InvariantMeasures.tex`, line 110): at the paper's
witness $(\lambda, \mu, \nu) = (1, 9/2, 6)$, both $(CT) = 0$ and $(CS_{23}) = 0$ hold, yet
$S_{12}$ (whose branches are $W_\lambda, W_\mu, V_\nu$) admits **no** nonzero natural dual matrix
$\Psi(A', B', D')$, whereas $S_{23}$ does. -/
theorem thm2_2_S12_counterexample :
    condCT (1 : ℚ) (9 / 2) 6 = 0 ∧
    condCS23 (1 : ℚ) (9 / 2) 6 = 0 ∧
    ¬ ∃ A' B' D' : ℚ, (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
      HasNaturalDualMat (flippedMatL 1) A' B' D' ∧
      HasNaturalDualMat (flippedMatM (9 / 2)) A' B' D' ∧
      HasNaturalDualMat (branchMatN 6) A' B' D' := by
  refine ⟨thm2_2_witness.1, thm2_2_witness.2, ?_⟩
  rintro ⟨A', B', D', hne, h1, h2, h3⟩
  rw [hasNaturalDualMat_flippedMatL_iff] at h1
  rw [hasNaturalDualMat_flippedMatM_iff] at h2
  rw [hasNaturalDualMat_branchMatN_iff] at h3
  have hB' : B' = 0 := by linear_combination (2 * h2 + 3 * h3 - 24 * h1) / 60
  have hD' : D' = 0 := by linear_combination -h1 - 4 * hB'
  have hA' : A' = 0 := by linear_combination (h3 - hB' + 2 * hD') / 3
  rcases hne with h | h | h
  · exact h hA'
  · exact h hB'
  · exact h hD'

/-- **Theorem 2(3)**: If $(CT) = 0$ and $(CS_{13}) = 0$, then both $T$ and $S_{13}$ admit
nontrivial natural duals; for all nontrivial natural duals $(A, B, D)$ of $T$ and $(A', B', D')$
of $S_{13}$, same-orientation endpoint matching forces the quintic
$(\nu - 3)(\nu^2 - 3)(\nu + 1)^2 = 0$, whereas reversed-orientation endpoint matching holds if
and only if $\mu = 3$ and $\lambda \nu = 3$ (a one-parameter family of non-linear solutions
including $(\lambda, \mu, \nu) = (2, 3, 3/2)$). -/
theorem theorem_2_3 {l m n : K} (hl0 : l ≠ 0) (hl3 : l ≠ 3)
    (hn1 : n + 1 ≠ 0) (h3nl : 3 * n - l ≠ 0) (h2ln : 2 * l * n + 2 * l ≠ 0)
    (hCT : condCT l m n = 0) (hCS13 : condCS13 l m n = 0) :
    (∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D) ∧
    (∃ A' B' D' : K, (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
      HasNaturalDualMat (flippedMatL l) A' B' D' ∧
      HasNaturalDualMat (branchMatM m) A' B' D' ∧
      HasNaturalDualMat (flippedMatN n) A' B' D') ∧
    (∀ A B D A' B' D' : K,
      (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) →
      HasNaturalDualMat (branchMatL l) A B D →
      HasNaturalDualMat (branchMatM m) A B D →
      HasNaturalDualMat (branchMatN n) A B D →
      (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) →
      HasNaturalDualMat (flippedMatL l) A' B' D' →
      HasNaturalDualMat (branchMatM m) A' B' D' →
      HasNaturalDualMat (flippedMatN n) A' B' D' →
      (((B + D) / (A + B) = (B' + D') / (A' + B') ∧ B / A = B' / A') →
        (n - 3) * (n ^ 2 - 3) * (n + 1) ^ 2 = 0) ∧
      ((B / A = (B' + D') / (A' + B') ∧ (B + D) / (A + B) = B' / A') ↔
        (m = 3 ∧ l * n = 3))) := by
  refine ⟨exists_naturalDual_T hCT, ?_, ?_⟩
  · refine ⟨2 * l * n + 2 * l, -2 * l * n + 3 * n - 3 * l, 2 * l * n + 6 * l - 6 * n + 6,
      Or.inl h2ln, ?_, ?_, ?_⟩
    · rw [hasNaturalDualMat_flippedMatL_iff]; ring
    · rw [hasNaturalDualMat_branchMatM_iff]; unfold condCS13 at hCS13
      linear_combination 2 * hCS13
    · rw [hasNaturalDualMat_flippedMatN_iff]; ring
  · intro A B D A' B' D' hne hL hM hN hne' hL' hM' hN'
    obtain ⟨c, rfl, rfl, rfl⟩ := hasNaturalDual_T_unique hL hM hN
    obtain ⟨c', rfl, rfl, rfl⟩ := hasNaturalDual_S13_unique h2ln hL' hM' hN'
    have hc : c ≠ 0 := fun h0 ↦ by subst h0; rcases hne with h | h | h <;> exact h (by ring)
    have hc' : c' ≠ 0 := fun h0 ↦ by subst h0; rcases hne' with h | h | h <;> exact h (by ring)
    obtain ⟨hsc1, hsc2⟩ := endpoints_scale_invariant hc (A := 3 - l) (B := 3 * l - 3)
      (D := 3 + l * n - 6 * l)
    obtain ⟨hsc1', hsc2'⟩ := endpoints_scale_invariant hc'
      (A := 2 * l * n + 2 * l) (B := -2 * l * n + 3 * n - 3 * l)
      (D := 2 * l * n + 6 * l - 6 * n + 6)
    obtain ⟨_, hT2⟩ := dual_endpoints_T hl0
    have hAB' : (2 * l * n + 2 * l) + (-2 * l * n + 3 * n - 3 * l) = 3 * n - l := by ring
    have hBD' : (-2 * l * n + 3 * n - 3 * l) + (2 * l * n + 6 * l - 6 * n + 6) =
        3 * l - 3 * n + 6 := by ring
    have hl3' : 3 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl3)
    rw [hsc1, hsc2, hT2, hsc1', hsc2', hAB', hBD']
    constructor
    · rintro ⟨heq1, heq2⟩
      rw [div_eq_div_iff two_ne_zero h3nl] at heq1
      have hl_eq : l * (n + 3) = 3 * n ^ 2 - 3 * n - 12 := by linear_combination -heq1
      rw [div_eq_div_iff hl3' h2ln] at heq2
      have h_elim : 36 * ((n - 3) * (n ^ 2 - 3) * (n + 1) ^ 2) = 0 := by
        linear_combination (n + 3) ^ 2 * heq2 -
          ((4 * n + 3) * (l * (n + 3) + (3 * n ^ 2 - 3 * n - 12)) +
            (3 * n ^ 2 + 12 * n + 9)) * hl_eq
      exact (mul_eq_zero.mp h_elim).resolve_left (by norm_num)
    · constructor
      · rintro ⟨heq, _⟩
        rw [div_eq_div_iff hl3' h3nl] at heq
        have hln : l * n = 3 := by linear_combination heq / 6
        have hm_rel : 3 * ((m - 3) * (n + 1)) = 0 := by
          unfold condCS13 at hCS13; linear_combination hCS13 - m * hln
        have hm3 : m = 3 := sub_eq_zero.mp ((mul_eq_zero.mp
          ((mul_eq_zero.mp hm_rel).resolve_left three_ne_zero)).resolve_right hn1)
        exact ⟨hm3, hln⟩
      · rintro ⟨_, hln⟩
        refine ⟨?_, ?_⟩
        · rw [div_eq_div_iff hl3' h3nl]; linear_combination 6 * hln
        · rw [div_eq_div_iff two_ne_zero h2ln]; linear_combination 2 * n * hln

/-- At the root $\nu = 3$ of the same-orientation quintic in Theorem 2(3), $(CT) = 0$ and the
first same-orientation endpoint match force the linear case $(\lambda, \mu, \nu) = (1, 3, 3)$. -/
theorem thm2_3_nu_three_linear {l m n : K} (h3nl : 3 * n - l ≠ 0)
    (hCT : condCT l m n = 0) (_hCS13 : condCS13 l m n = 0)
    (hn3 : n = 3)
    (heq : (n - 3) / 2 =
      ((-2 * l * n + 3 * n - 3 * l) + (2 * l * n + 6 * l - 6 * n + 6)) /
        ((2 * l * n + 2 * l) + (-2 * l * n + 3 * n - 3 * l)) ∧
      (3 * l - 3) / (3 - l) = (-2 * l * n + 3 * n - 3 * l) / (2 * l * n + 2 * l)) :
    l = 1 ∧ m = 3 ∧ n = 3 := by
  have hAB' : (2 * l * n + 2 * l) + (-2 * l * n + 3 * n - 3 * l) = 3 * n - l := by ring
  have hBD' : (-2 * l * n + 3 * n - 3 * l) + (2 * l * n + 6 * l - 6 * n + 6) =
      3 * l - 3 * n + 6 := by ring
  have h1 := heq.1
  rw [hAB', hBD', div_eq_div_iff two_ne_zero h3nl, hn3] at h1
  have hl1 : l = 1 := by linear_combination (-h1) / 6
  unfold condCT at hCT; rw [hl1, hn3] at hCT
  exact ⟨hl1, by linear_combination hCT / 2, hn3⟩

/-- Exact rational witness for Theorem 2(3): $(\lambda, \mu, \nu) = (2, 3, 3/2)$. -/
theorem thm2_3_witness :
    condCT (2 : ℚ) 3 (3 / 2) = 0 ∧ condCS13 (2 : ℚ) 3 (3 / 2) = 0 := by
  unfold condCT condCS13; constructor <;> norm_num

/-- Non-vacuity witness showing $(2, 3, 3/2) : \mathbb{Q} \times \mathbb{Q} \times \mathbb{Q}$
satisfies all hypotheses of `theorem_2_3` as well as the reversed-orientation equal-endpoint
condition $\mu = 3 \wedge \lambda \nu = 3$. -/
theorem thm2_3_hyp_witness :
    (2 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 3 ∧ (3 / 2 : ℚ) + 1 ≠ 0 ∧ 3 * (3 / 2 : ℚ) - 2 ≠ 0 ∧
      2 * (2 : ℚ) * (3 / 2) + 2 * 2 ≠ 0 ∧
      condCT (2 : ℚ) 3 (3 / 2) = 0 ∧ condCS13 (2 : ℚ) 3 (3 / 2) = 0 ∧
      (3 : ℚ) = 3 ∧ (2 : ℚ) * (3 / 2) = 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    thm2_3_witness.1, thm2_3_witness.2, rfl, by norm_num⟩

/-- Non-positivity of $\lambda$ at the root $\nu = \sqrt{3}$ in Theorem 2(3):
$\lambda = (3\nu^2 - 3\nu - 12)/(\nu + 3) = (-3 - 3\sqrt{3})/(\sqrt{3} + 3) < 0$. -/
theorem thm2_3_sqrt3_lambda_neg :
    let n : ℝ := Real.sqrt 3
    (3 * n ^ 2 - 3 * n - 12) / (n + 3) < 0 := by
  intro n
  have hsq : n ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < n + 3 := by linarith
  rw [div_neg_iff]; right; refine ⟨?_, hden⟩; nlinarith

end Theorem2

section Theorem3

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 3(a)**: If $(CT) = 0$ and $(CS_{123}) = 0$, then both $T$ and $S_{123}$ (with all
three branches flipped to $W_\lambda, W_\mu, W_\nu$) admit nontrivial natural duals. -/
theorem theorem_3_naturalDual {l m n : K} (hl0 : l ≠ 0) (hm1 : m + 1 ≠ 0)
    (hCT : condCT l m n = 0) (hCS123 : condCS123 l m n = 0) :
    (∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D) ∧
    (∃ A' B' D' : K, (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
      HasNaturalDualMat (flippedMatL l) A' B' D' ∧
      HasNaturalDualMat (flippedMatM m) A' B' D' ∧
      HasNaturalDualMat (flippedMatN n) A' B' D') := by
  refine ⟨exists_naturalDual_T hCT, ?_⟩
  refine ⟨l + l * m, -3 * l + 2 * m - l * m, 9 * l - 5 * m + l * m + 3, ?_, ?_, ?_, ?_⟩
  · left
    have : l + l * m = l * (m + 1) := by ring
    rw [this]; exact mul_ne_zero hl0 hm1
  · rw [hasNaturalDualMat_flippedMatL_iff]; ring
  · rw [hasNaturalDualMat_flippedMatM_iff]; ring
  · rw [hasNaturalDualMat_flippedMatN_iff]; unfold condCS123 at hCS123
    linear_combination hCS123

/-- Bidirectional characterization of natural duals in **Theorem 3**: for $\lambda \neq 0$ and
$\mu + 1 \neq 0$, both $T$ and $S_{123}$ admit nontrivial natural duals if and only if
$(CT) = 0$ and $(CS_{123}) = 0$. -/
theorem theorem_3_naturalDual_iff {l m n : K} (hl0 : l ≠ 0) (hm1 : m + 1 ≠ 0) :
    ((∃ A B D : K, (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
      HasNaturalDualMat (branchMatL l) A B D ∧
      HasNaturalDualMat (branchMatM m) A B D ∧
      HasNaturalDualMat (branchMatN n) A B D) ∧
    (∃ A' B' D' : K, (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
      HasNaturalDualMat (flippedMatL l) A' B' D' ∧
      HasNaturalDualMat (flippedMatM m) A' B' D' ∧
      HasNaturalDualMat (flippedMatN n) A' B' D')) ↔
      (condCT l m n = 0 ∧ condCS123 l m n = 0) := by
  constructor
  · rintro ⟨⟨A, B, D, hne, hL, hM, hN⟩, ⟨A', B', D', hne', hL', hM', hN'⟩⟩
    exact ⟨naturalDual_T_implies_condCT hne hL hM hN,
      naturalDual_S123_implies_condCS123 hl0 hne' hL' hM' hN'⟩
  · rintro ⟨hCT, hCS123⟩; exact theorem_3_naturalDual hl0 hm1 hCT hCS123

/-- Exact rational witness for Theorem 3(a): $(\lambda, \mu, \nu) = (2, 6, 6)$. -/
theorem thm3_witness_2_6_6 :
    condCT (2 : ℚ) 6 6 = 0 ∧ condCS123 (2 : ℚ) 6 6 = 0 := by
  unfold condCT condCS123; constructor <;> norm_num

omit [CharZero K] in
/-- Whenever $\mu = 3$ and $\lambda \nu = 3$, both $(CT) = 0$ and $(CS_{123}) = 0$ hold
automatically. -/
theorem condCS123_of_m_eq_three_and_mul_eq_three {l m n : K} (hm : m = 3) (hln : l * n = 3) :
    condCT l m n = 0 ∧ condCS123 l m n = 0 := by
  unfold condCT condCS123; rw [hm]
  constructor
  · linear_combination -hln
  · linear_combination -4 * hln

/-- **Theorem 3(b)**: Under $(CT) = 0$ with $\lambda \neq 3$, $\lambda + 1 \neq 0$,
$\mu \neq 0$, $\mu + 1 \neq 0$, and $2\mu - 2\lambda \neq 0$, $T$ and $S_{123}$ share
the same dual interval endpoints (in either orientation) if and only if $\mu = 3$ and
$\lambda \nu = 3$. -/
theorem theorem_3_same_invariant_measure {l m n : K}
    (hl0 : l ≠ 0) (hl3 : l ≠ 3) (hl1 : l + 1 ≠ 0) (hm0 : m ≠ 0) (hm1 : m + 1 ≠ 0)
    (h2ml : 2 * m - 2 * l ≠ 0)
    (hCT : condCT l m n = 0) :
    let A := 3 - l
    let B := 3 * l - 3
    let D := 3 + l * n - 6 * l
    let A' := l + l * m
    let B' := -3 * l + 2 * m - l * m
    let D' := 9 * l - 5 * m + l * m + 3
    ((B / A = (B' + D') / (A' + B') ∧ (B + D) / (A + B) = B' / A') ∨
     (B / A = B' / A' ∧ (B + D) / (A + B) = (B' + D') / (A' + B'))) ↔
      (m = 3 ∧ l * n = 3) := by
  intro A B D A' B' D'
  have hl3' : 3 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl3)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hA'_ne : A' ≠ 0 := by
    have : A' = l * (m + 1) := by simp only [A']; ring
    rw [this]; exact mul_ne_zero hl0 hm1
  have hAB : A + B = 2 * l := by simp only [A, B]; ring
  have hBD : B + D = l * (n - 3) := by simp only [B, D]; ring
  have hAB' : A' + B' = 2 * m - 2 * l := by simp only [A', B']; ring
  have hBD' : B' + D' = 6 * l - 3 * m + 3 := by simp only [B', D']; ring
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, h2_eq⟩)
    · simp only [A, B, hAB', hBD'] at h1
      rw [div_eq_div_iff hl3' h2ml] at h1
      have hm_fac : (l + 1) * (m - 3) = 0 := by linear_combination h1 / 3
      have hm3 : m = 3 := sub_eq_zero.mp ((mul_eq_zero.mp hm_fac).resolve_left hl1)
      unfold condCT at hCT; rw [hm3] at hCT
      exact ⟨hm3, by linear_combination -hCT⟩
    · simp only [A, B, A', B'] at h1
      rw [div_eq_div_iff hl3' hA'_ne] at h1
      have heq1 : l ^ 2 * m + l * m + 3 * l - 3 * m = 0 := by linear_combination h1 / 2
      rw [hAB, hBD, hAB', hBD'] at h2_eq
      rw [div_eq_div_iff (mul_ne_zero h2 hl0) h2ml] at h2_eq
      have heq2 : l * m ^ 2 + m ^ 2 - 4 * l * m - l ^ 2 * m - 3 * l = 0 := by
        unfold condCT at hCT; linear_combination h2_eq / 2 + (m - l) * hCT
      have hm_fac : (l + 1) * m * (m - 3) = 0 := by linear_combination heq2 + heq1
      have hm3 : m = 3 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hm_fac).resolve_left (mul_ne_zero hl1 hm0))
      unfold condCT at hCT; rw [hm3] at hCT
      exact ⟨hm3, by linear_combination -hCT⟩
  · rintro ⟨hm3, hln⟩
    left
    refine ⟨?_, ?_⟩
    · simp only [A, B, hAB', hBD', hm3]
      rw [div_eq_div_iff hl3' (by rw [hm3] at h2ml; exact h2ml)]; ring
    · rw [hAB, hBD]; simp only [A', B', hm3]
      have hA'3 : l + l * 3 ≠ 0 := by
        have h := hA'_ne; simp only [A', hm3] at h; exact h
      rw [div_eq_div_iff (mul_ne_zero h2 hl0) hA'3]
      linear_combination 4 * l * hln

/-- **Theorem 3(b) (quantified over all natural duals)**: Under $\lambda \notin \{0, 3, -1\}$,
$\mu \notin \{0, -1\}$, $2\mu - 2\lambda \neq 0$, and $(CT) = 0, (CS_{123}) = 0$, every pair of
nontrivial natural duals $(A, B, D)$ of $T$ and $(A', B', D')$ of $S_{123}$ shares identical
dual interval endpoints (in either orientation) if and only if $\mu = 3$ and $\lambda \nu = 3$. -/
theorem theorem_3_same_invariant_measure_all {l m n : K}
    (hl0 : l ≠ 0) (hl3 : l ≠ 3) (hl1 : l + 1 ≠ 0) (hm0 : m ≠ 0) (hm1 : m + 1 ≠ 0)
    (h2ml : 2 * m - 2 * l ≠ 0) :
    ((condCT l m n = 0 ∧ condCS123 l m n = 0) ∧
      (∀ A B D A' B' D' : K,
        (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) →
        HasNaturalDualMat (branchMatL l) A B D →
        HasNaturalDualMat (branchMatM m) A B D →
        HasNaturalDualMat (branchMatN n) A B D →
        (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) →
        HasNaturalDualMat (flippedMatL l) A' B' D' →
        HasNaturalDualMat (flippedMatM m) A' B' D' →
        HasNaturalDualMat (flippedMatN n) A' B' D' →
        ((B / A = (B' + D') / (A' + B') ∧ (B + D) / (A + B) = B' / A') ∨
         (B / A = B' / A' ∧ (B + D) / (A + B) = (B' + D') / (A' + B')))) ∧
      (∃ A B D A' B' D' : K,
        (A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) ∧
        HasNaturalDualMat (branchMatL l) A B D ∧
        HasNaturalDualMat (branchMatM m) A B D ∧
        HasNaturalDualMat (branchMatN n) A B D ∧
        (A' ≠ 0 ∨ B' ≠ 0 ∨ D' ≠ 0) ∧
        HasNaturalDualMat (flippedMatL l) A' B' D' ∧
        HasNaturalDualMat (flippedMatM m) A' B' D' ∧
        HasNaturalDualMat (flippedMatN n) A' B' D')) ↔
      (m = 3 ∧ l * n = 3) := by
  constructor
  · rintro ⟨⟨hCT, _⟩, hall, A, B, D, A', B', D', hne, hL, hM, hN, hne', hL', hM', hN'⟩
    have heq := hall A B D A' B' D' hne hL hM hN hne' hL' hM' hN'
    obtain ⟨c, rfl, rfl, rfl⟩ := hasNaturalDual_T_unique hL hM hN
    obtain ⟨c', rfl, rfl, rfl⟩ := hasNaturalDual_S123_unique hl0 hm1 hL' hM' hN'
    have hc : c ≠ 0 := fun h0 ↦ by subst h0; rcases hne with h | h | h <;> exact h (by ring)
    have hc' : c' ≠ 0 := fun h0 ↦ by subst h0; rcases hne' with h | h | h <;> exact h (by ring)
    obtain ⟨hsc1, hsc2⟩ := endpoints_scale_invariant hc (A := 3 - l) (B := 3 * l - 3)
      (D := 3 + l * n - 6 * l)
    obtain ⟨hsc1', hsc2'⟩ := endpoints_scale_invariant hc' (A := l + l * m)
      (B := -3 * l + 2 * m - l * m) (D := 9 * l - 5 * m + l * m + 3)
    have heq' :
        ((3 * l - 3) / (3 - l) =
            ((-3 * l + 2 * m - l * m) + (9 * l - 5 * m + l * m + 3)) /
              ((l + l * m) + (-3 * l + 2 * m - l * m)) ∧
          ((3 * l - 3) + (3 + l * n - 6 * l)) / ((3 - l) + (3 * l - 3)) =
            (-3 * l + 2 * m - l * m) / (l + l * m)) ∨
        ((3 * l - 3) / (3 - l) = (-3 * l + 2 * m - l * m) / (l + l * m) ∧
          ((3 * l - 3) + (3 + l * n - 6 * l)) / ((3 - l) + (3 * l - 3)) =
            ((-3 * l + 2 * m - l * m) + (9 * l - 5 * m + l * m + 3)) /
              ((l + l * m) + (-3 * l + 2 * m - l * m))) := by
      simpa only [hsc1, hsc2, hsc1', hsc2'] using heq
    exact (theorem_3_same_invariant_measure hl0 hl3 hl1 hm0 hm1 h2ml hCT).mp heq'
  · rintro ⟨hm3, hln⟩
    obtain ⟨hCT, hCS123⟩ := condCS123_of_m_eq_three_and_mul_eq_three hm3 hln
    have hcanon := (theorem_3_same_invariant_measure hl0 hl3 hl1 hm0 hm1 h2ml hCT).mpr ⟨hm3, hln⟩
    refine ⟨⟨hCT, hCS123⟩, ?_, 3 - l, 3 * l - 3, 3 + l * n - 6 * l,
      l + l * m, -3 * l + 2 * m - l * m, 9 * l - 5 * m + l * m + 3,
      Or.inl (sub_ne_zero.mpr (Ne.symm hl3)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B D A' B' D' hne hL hM hN hne' hL' hM' hN'
      obtain ⟨c, rfl, rfl, rfl⟩ := hasNaturalDual_T_unique hL hM hN
      obtain ⟨c', rfl, rfl, rfl⟩ := hasNaturalDual_S123_unique hl0 hm1 hL' hM' hN'
      have hc : c ≠ 0 := fun h0 ↦ by subst h0; rcases hne with h | h | h <;> exact h (by ring)
      have hc' : c' ≠ 0 := fun h0 ↦ by subst h0; rcases hne' with h | h | h <;> exact h (by ring)
      obtain ⟨hsc1, hsc2⟩ := endpoints_scale_invariant hc (A := 3 - l) (B := 3 * l - 3)
        (D := 3 + l * n - 6 * l)
      obtain ⟨hsc1', hsc2'⟩ := endpoints_scale_invariant hc' (A := l + l * m)
        (B := -3 * l + 2 * m - l * m) (D := 9 * l - 5 * m + l * m + 3)
      simpa only [hsc1, hsc2, hsc1', hsc2'] using hcanon
    · rw [hasNaturalDualMat_branchMatL_iff]; ring
    · rw [hasNaturalDualMat_branchMatM_iff]; unfold condCT at hCT; linear_combination 3 * hCT
    · rw [hasNaturalDualMat_branchMatN_iff]; ring
    · left; have hfac : l + l * m = l * (m + 1) := by ring
      rw [hfac]; exact mul_ne_zero hl0 hm1
    · rw [hasNaturalDualMat_flippedMatL_iff]; ring
    · rw [hasNaturalDualMat_flippedMatM_iff]; ring
    · rw [hasNaturalDualMat_flippedMatN_iff]; unfold condCS123 at hCS123
      linear_combination hCS123

omit [CharZero K] in
/-- Pole-free projective form of Theorem 3(b): when $\mu = 3$ and $\lambda \nu = 3$, the
cross-multiplied reversed-orientation endpoint identities hold without denominator restrictions,
covering the paper's witness $(\lambda, \mu, \nu) = (3, 3, 1)$ where $A = 0$ and
$A' + B' = 0$. -/
theorem theorem_3_same_invariant_measure_projective {l m n : K}
    (hm3 : m = 3) (hln : l * n = 3) :
    let A := 3 - l; let B := 3 * l - 3; let D := 3 + l * n - 6 * l
    let A' := l + l * m; let B' := -3 * l + 2 * m - l * m; let D' := 9 * l - 5 * m + l * m + 3
    B * (A' + B') = A * (B' + D') ∧ (B + D) * A' = (A + B) * B' := by
  intro A B D A' B' D'; dsimp only [A, B, D, A', B', D']; rw [hm3]
  exact ⟨by ring, by linear_combination 4 * l * hln⟩

/-- Exact rational witness for Theorem 3(b): $(\lambda, \mu, \nu) = (3, 3, 1)$. -/
theorem thm3_witness_3_3_1 :
    condCT (3 : ℚ) 3 1 = 0 ∧ condCS123 (3 : ℚ) 3 1 = 0 ∧ (3 : ℚ) * 1 = 3 := by
  unfold condCT condCS123; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Non-vacuity witness showing $(2, 3, 3/2) : \mathbb{Q} \times \mathbb{Q} \times \mathbb{Q}$
satisfies all hypotheses of `theorem_3_same_invariant_measure`. -/
theorem thm3_hyp_witness :
    (2 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 3 ∧ (2 : ℚ) + 1 ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧ (3 : ℚ) + 1 ≠ 0 ∧
      2 * (3 : ℚ) - 2 * 2 ≠ 0 ∧ condCT (2 : ℚ) 3 (3 / 2) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    thm2_3_witness.1⟩

/-- **Remark after Theorem 3**: Taking $\lambda = (-283 + \sqrt{2074585})/896 > 0$ (the positive
root of $448\lambda^2 + 283\lambda - 1113 = 0$), $\mu = 63/16$, and $\nu = (7\lambda + 7)/4$,
$(CS_{123}) = 0$ holds so $S_{123}$ admits a natural dual while $(CT) \neq 0$ (so $T$ admits no
natural dual), and $\xi = (3\lambda - 3)/(3 - \lambda) = (-257 + 448\lambda)/628$ and $\eta = 1/2$
form an exceptional dual interval $[\eta, \xi]$ of type $\mu\nu\lambda$ whose density
`dualIntervalDensity (1/2) ξ` satisfies Kuzmin's equation for $T$ on $[0, 1]$. -/
theorem remark_thm3_exceptional_dual :
    let l : ℝ := (-283 + Real.sqrt 2074585) / 896
    let m : ℝ := 63 / 16
    let n : ℝ := (7 * l + 7) / 4
    let η : ℝ := 1 / 2
    let ξ : ℝ := (3 * l - 3) / (3 - l)
    0 < l ∧
    448 * l ^ 2 + 283 * l - 1113 = 0 ∧
    condCS123 l m n = 0 ∧
    condCT l m n ≠ 0 ∧
    ξ = (-257 + 448 * l) / 628 ∧
    η < ξ ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      |dualIntervalDensity η ξ (mobiusEval (branchMatM m) x)| *
          mobiusJacobian (branchMatM m) x +
        |dualIntervalDensity η ξ (mobiusEval (branchMatN n) x)| *
          mobiusJacobian (branchMatN n) x +
        |dualIntervalDensity η ξ (mobiusEval (branchMatL l) x)| *
          mobiusJacobian (branchMatL l) x =
        |dualIntervalDensity η ξ x| := by
  intro l m n η ξ
  have hsq : Real.sqrt 2074585 ^ 2 = 2074585 := Real.sq_sqrt (by norm_num)
  have hquad : 448 * l ^ 2 + 283 * l - 1113 = 0 := by
    simp only [l]; linear_combination hsq / 1792
  have hl_pos : 0 < l := by
    have hlt : (283 : ℝ) < Real.sqrt 2074585 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 283)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [l]; linarith
  have hl_gt : 9 / 7 < l := by
    have hlt : (1435 : ℝ) < Real.sqrt 2074585 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1435)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [l]; linarith
  have hl_lt2 : l < 2 := by
    have hgt : Real.sqrt 2074585 < 2075 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2075)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [l]; linarith
  have h3l_ne : 3 - l ≠ 0 := by linarith
  have hCS : condCS123 l m n = 0 := by
    unfold condCS123; simp only [m, n]; linear_combination (-1 / 64 : ℝ) * hquad
  have hCT_ne : condCT l m n ≠ 0 := by
    unfold condCT; simp only [m, n]
    have hct_eq : l * (63 / 16) + 63 / 16 - (l * ((7 * l + 7) / 4) + 3 * l) =
        (75 * l - 105) / 256 := by
      have hquad_div : (1 / 256 : ℝ) * (448 * l ^ 2 + 283 * l - 1113) = 0 := by
        rw [hquad, mul_zero]
      linear_combination -hquad_div
    have hgt_sqrt : Real.sqrt 2074585 < 1441 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1441)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hl_lt : l < 1158 / 896 := by simp only [l]; linarith
    rw [hct_eq]
    intro h0
    have hlin : (75 : ℝ) * l - 105 = 0 := (div_eq_zero_iff.mp h0).resolve_right (by norm_num)
    linarith
  have hxi : ξ = (-257 + 448 * l) / 628 := by
    simp only [ξ]; rw [div_eq_div_iff h3l_ne (by norm_num : (628 : ℝ) ≠ 0)]
    linear_combination hquad
  set y₁ : ℝ := (21 * l - 11) / 32
  set y₂ : ℝ := (7 * l - 6) / 6
  have hy01 : η < y₁ := by simp only [η, y₁]; linarith
  have hy12 : y₁ < y₂ := by simp only [y₁, y₂]; linarith
  have hy23 : y₂ < ξ := by
    simp only [y₂, ξ]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by linarith : 0 < 3 - l)]
    nlinarith
  have hM_η : mobiusEval ((branchMatM m)ᵀ) η = η := by
    simp only [mobiusEval_def, Matrix.transpose_apply, branchMatM, Matrix.of_apply, m, η]; norm_num
  have hM_ξ : mobiusEval ((branchMatM m)ᵀ) ξ = y₁ := by
    simp only [mobiusEval_def, Matrix.transpose_apply, branchMatM, Matrix.of_apply, m, ξ, y₁]
    have hd1 : 9 + 3 * ((3 * l - 3) / (3 - l)) ≠ 0 := by
      rw [mul_div_assoc', add_div' _ _ _ h3l_ne]; exact div_ne_zero (by linarith) h3l_ne
    rw [div_eq_div_iff hd1 (by norm_num : (32 : ℝ) ≠ 0)]; field_simp [h3l_ne]; ring
  have hN_η : mobiusEval ((branchMatN n)ᵀ) η = y₁ := by
    simp only [mobiusEval_def, Matrix.transpose_apply, branchMatN, Matrix.of_apply, n, η, y₁]
    field_simp; ring
  have hN_ξ : mobiusEval ((branchMatN n)ᵀ) ξ = y₂ := by
    simp only [mobiusEval_def, Matrix.transpose_apply, branchMatN, Matrix.of_apply, n, ξ, y₂]
    have hd1 : 3 + 2 * ((3 * l - 3) / (3 - l)) ≠ 0 := by
      rw [mul_div_assoc', add_div' _ _ _ h3l_ne]; exact div_ne_zero (by linarith) h3l_ne
    rw [div_eq_div_iff hd1 (by norm_num : (6 : ℝ) ≠ 0)]; field_simp [h3l_ne]; ring
  have hL_η : mobiusEval ((branchMatL l)ᵀ) η = y₂ := by
    simp only [mobiusEval_def, Matrix.transpose_apply, branchMatL, Matrix.of_apply, η, y₂]; ring
  have hL_ξ : mobiusEval ((branchMatL l)ᵀ) ξ = ξ := by
    simp only [mobiusEval_def, Matrix.transpose_apply, branchMatL, Matrix.of_apply, ξ]
    field_simp [h3l_ne]; ring
  refine ⟨hl_pos, hquad, hCS, hCT_ne, hxi, by linarith, fun x ⟨hx0, hx1⟩ ↦ ?_⟩
  have hVM : mobiusEval (branchMatM m) x = (3 + (2 * m - 3) * x) / (9 + (3 * m - 9) * x) := by
    simp [mobiusEval_def, branchMatM, Matrix.of_apply]
  have hVN : mobiusEval (branchMatN n) x = (2 + (n - 2) * x) / (3 + (n - 3) * x) := by
    simp [mobiusEval_def, branchMatN, Matrix.of_apply]
  have hVL : mobiusEval (branchMatL l) x = (l * x) / (3 + (3 * l - 3) * x) := by
    simp [mobiusEval_def, branchMatL, Matrix.of_apply]
  have hdM : 0 < 9 + (3 * m - 9) * x := by simp only [m]; nlinarith
  have hdN : 0 < 3 + (n - 3) * x := by simp only [n]; nlinarith
  have hdL : 0 < 3 + (3 * l - 3) * x := by nlinarith
  have hVM_nonneg : 0 ≤ mobiusEval (branchMatM m) x := by
    rw [hVM]; apply div_nonneg _ (le_of_lt hdM); simp only [m]; nlinarith
  have hVN_nonneg : 0 ≤ mobiusEval (branchMatN n) x := by
    rw [hVN]; apply div_nonneg _ (le_of_lt hdN); simp only [n]; nlinarith
  have hVL_nonneg : 0 ≤ mobiusEval (branchMatL l) x := by
    rw [hVL]; exact div_nonneg (mul_nonneg (le_of_lt hl_pos) hx0) (le_of_lt hdL)
  have hη_pos : 0 < η := by simp only [η]; norm_num
  have hy₁_pos : 0 < y₁ := lt_trans hη_pos hy01
  have hy₂_pos : 0 < y₂ := lt_trans hy₁_pos hy12
  have hξ_pos : 0 < ξ := lt_trans hy₂_pos hy23
  refine kuzmin_naturalDual_threeBranch (branchMatM m) (branchMatN n) (branchMatL l)
    (Or.inl ⟨le_of_lt hy01, le_of_lt hy12, le_of_lt hy23⟩)
    (Or.inl ⟨hM_η, hM_ξ⟩) (Or.inl ⟨hN_η, hN_ξ⟩) (Or.inl ⟨hL_η, hL_ξ⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [branchMatM, Matrix.of_apply]; linarith
  · simp only [branchMatN, Matrix.of_apply]; linarith
  · simp only [branchMatL, Matrix.of_apply]; linarith
  · simp only [branchMatM, Matrix.of_apply, η]; norm_num
  · simp only [branchMatM, Matrix.of_apply, ξ]
    rw [mul_div_assoc', add_div' _ _ _ h3l_ne]; exact div_ne_zero (by linarith) h3l_ne
  · simp only [branchMatN, Matrix.of_apply, η]; norm_num
  · simp only [branchMatN, Matrix.of_apply, ξ]
    rw [mul_div_assoc', add_div' _ _ _ h3l_ne]; exact div_ne_zero (by linarith) h3l_ne
  · simp only [branchMatL, Matrix.of_apply]; norm_num
  · simp only [branchMatL, Matrix.of_apply]; norm_num
  all_goals positivity

end Theorem3

end Papers.arxiv_2602_19744
