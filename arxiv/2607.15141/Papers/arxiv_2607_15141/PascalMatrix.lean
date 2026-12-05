module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov, "Perfectly equidistributed
Quasi-Monte Carlo sequences from Artin-Schreier polynomials", arXiv:2607.15141 (v1),
https://arxiv.org/abs/2607.15141v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PascalMatrix
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Upper-Triangular Pascal Power Matrices and Self-Similarity

This module formalizes the upper-triangular Pascal power matrices $\mathcal{P}^\alpha$, their entry
recurrences, group composition law, diagonal conjugation rescaling, polynomial shift action, and
Kronecker self-similarity over $\mathrm{GF}(b)$ for prime $b$ from Sections 4, 5, and 6 of
Bonneel, Coeurjolly, and Ostromoukhov (arXiv:2607.15141v1).

## Main declarations

* `Papers.arxiv_2607_15141.pascalMatrix`: the $m \times m$ upper-triangular Pascal power matrix
  $\mathcal{P}^\alpha$ with entries $\binom{j}{i} \alpha^{j - i}$ (0-indexed).
* `Papers.arxiv_2607_15141.blockTriangular_pascalMatrix`,
  `Papers.arxiv_2607_15141.det_pascalMatrix`, `Papers.arxiv_2607_15141.isUnit_pascalMatrix`:
  upper-triangularity and unit determinant of $\mathcal{P}^\alpha$.
* `Papers.arxiv_2607_15141.pascalMatrix_zero_zero`,
  `Papers.arxiv_2607_15141.pascalMatrix_succ_zero`,
  `Papers.arxiv_2607_15141.pascalMatrix_zero_succ`,
  `Papers.arxiv_2607_15141.pascalMatrix_succ_succ`: the Pascal power matrix entry recurrence
  ($\mathcal{P}^\alpha_{i, j+1} = \alpha \mathcal{P}^\alpha_{i, j} + \mathcal{P}^\alpha_{i-1, j}$).
* `Papers.arxiv_2607_15141.pascalMatrix_zero`,
  `Papers.arxiv_2607_15141.pascalMatrix_one_eq_upperPascal`,
  `Papers.arxiv_2607_15141.pascalMatrix_mul`, `Papers.arxiv_2607_15141.inv_pascalMatrix`,
  `Papers.arxiv_2607_15141.pascalMatrix_pow`: group and power laws $\mathcal{P}^0 = I$,
  $\mathcal{P}^1 = \mathrm{upperPascal}$, $\mathcal{P}^a \mathcal{P}^{a'} = \mathcal{P}^{a + a'}$,
  and $(\mathcal{P}^a)^{-1} = \mathcal{P}^{-a}$.
* `Papers.arxiv_2607_15141.geomDiag`, `Papers.arxiv_2607_15141.signDiag`,
  `Papers.arxiv_2607_15141.signDiag_eq_altSignDiag`,
  `Papers.arxiv_2607_15141.geomDiag_mul_pascalMatrix_mul_geomDiag`,
  `Papers.arxiv_2607_15141.signDiag_mul_pascalMatrix_mul_signDiag`,
  `Papers.arxiv_2607_15141.conj_pascalMatrix_mul_inv_eq`: conjugation of Pascal power matrices by
  geometric and alternating-sign diagonal matrices (bridged to `Matrix.altSignDiag`).
* `Papers.arxiv_2607_15141.polyCoeffVec`, `Papers.arxiv_2607_15141.vecToPoly`,
  `Papers.arxiv_2607_15141.pascalMatrix_mulVec_eq_coeff_comp`,
  `Papers.arxiv_2607_15141.pascalMatrix_mulVec_polyCoeffVec`: action of $\mathcal{P}^y$ on
  polynomial coefficient vectors as coordinate shift $p(x) \mapsto p(x + y)$.
* `Papers.arxiv_2607_15141.finProdEquiv`,
  `Papers.arxiv_2607_15141.pascalMatrix_self_similar_fine`,
  `Papers.arxiv_2607_15141.pascalMatrix_mul_eq_kronecker_fine`,
  `Papers.arxiv_2607_15141.pascalMatrix_self_similar_coarse`: fine and coarse Kronecker
  self-similarity of Pascal power matrices over $\mathrm{GF}(b)$ for prime $b$.

## Source correspondence

* `\label{lemma:pascal}` (Section 4, Eq. `\label{eq:rec}`, lines 390–428): Pascal power matrix
  definition (`Papers.arxiv_2607_15141.pascalMatrix`) and entry recurrence
  (`Papers.arxiv_2607_15141.pascalMatrix_zero_zero`,
  `Papers.arxiv_2607_15141.pascalMatrix_succ_zero`,
  `Papers.arxiv_2607_15141.pascalMatrix_zero_succ`,
  `Papers.arxiv_2607_15141.pascalMatrix_succ_succ`).
* Section 5, proof of `\label{thm:main}` (line 569): polynomial shift identity for Pascal power
  matrices (`Papers.arxiv_2607_15141.pascalMatrix_mulVec_eq_coeff_comp`,
  `Papers.arxiv_2607_15141.pascalMatrix_mulVec_polyCoeffVec`).
* `\label{lemma:tensor}` (Section 6, Eqs. `\label{eq:tensor-fine}` and `\label{eq:tensor-coarse}`,
  lines 638–668): fine and coarse Kronecker self-similarity over $\mathrm{GF}(b)$
  (`Papers.arxiv_2607_15141.pascalMatrix_self_similar_fine`,
  `Papers.arxiv_2607_15141.pascalMatrix_mul_eq_kronecker_fine`,
  `Papers.arxiv_2607_15141.pascalMatrix_self_similar_coarse`).
* Section 6, proof of `\label{prop:init}` (lines 679–689): composition law and geometric/sign
  diagonal conjugation (`Papers.arxiv_2607_15141.pascalMatrix_mul`,
  `Papers.arxiv_2607_15141.geomDiag_mul_pascalMatrix_mul_geomDiag`,
  `Papers.arxiv_2607_15141.conj_pascalMatrix_mul_inv_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15141

open Matrix Polynomial

/-! ### Upper-Triangular Pascal Power Matrices -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The $m \times m$ upper-triangular Pascal power matrix $\mathcal{P}^\alpha$ over a commutative
ring $R$, with 0-indexed $(i, j)$ entry $\binom{j}{i} \alpha^{j - i}$. -/
def pascalMatrix (m : ℕ) (α : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ ((Nat.choose (j : ℕ) (i : ℕ) : ℕ) : R) * α ^ ((j : ℕ) - (i : ℕ))

/-- Defining equation for `pascalMatrix`. -/
theorem pascalMatrix_def (m : ℕ) (α : R) :
    pascalMatrix m α =
      Matrix.of fun i j : Fin m ↦
        ((Nat.choose (j : ℕ) (i : ℕ) : ℕ) : R) * α ^ ((j : ℕ) - (i : ℕ)) := by
  rfl

@[simp, grind =]
theorem pascalMatrix_apply (m : ℕ) (α : R) (i j : Fin m) :
    pascalMatrix m α i j = ((Nat.choose (j : ℕ) (i : ℕ) : ℕ) : R) * α ^ ((j : ℕ) - (i : ℕ)) := by
  rfl

/-- Entries strictly below the main diagonal of `pascalMatrix` vanish. -/
theorem pascalMatrix_apply_of_gt {m : ℕ} (α : R) {i j : Fin m} (h : j < i) :
    pascalMatrix m α i j = 0 := by
  rw [pascalMatrix_apply, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

/-- Every diagonal entry of `pascalMatrix` is equal to $1$. -/
theorem pascalMatrix_apply_self {m : ℕ} (α : R) (i : Fin m) :
    pascalMatrix m α i i = 1 := by
  simp [pascalMatrix_apply]

/-- The Pascal power matrix `pascalMatrix m α` is upper-triangular. -/
theorem blockTriangular_pascalMatrix (m : ℕ) (α : R) :
    (pascalMatrix m α).BlockTriangular id := by
  intro i j h
  exact pascalMatrix_apply_of_gt α h

/-- The determinant of `pascalMatrix m α` is equal to $1$. -/
@[simp]
theorem det_pascalMatrix (m : ℕ) (α : R) :
    (pascalMatrix m α).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_pascalMatrix m α)]
  simp

/-- The Pascal power matrix `pascalMatrix m α` is an invertible matrix over any commutative ring. -/
theorem isUnit_pascalMatrix (m : ℕ) (α : R) :
    IsUnit (pascalMatrix m α) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_pascalMatrix]
  exact isUnit_one

/-- Truncating `pascalMatrix m₂ α` to the top-left $m₁ \times m₁$ principal submatrix yields
`pascalMatrix m₁ α`. -/
@[simp]
theorem submatrix_castLE_pascalMatrix {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (α : R) :
    (pascalMatrix m₂ α).submatrix (Fin.castLE h) (Fin.castLE h) = pascalMatrix m₁ α := by
  ext i j
  simp [pascalMatrix_apply]

/-- The $(0, 0)$ entry of `pascalMatrix (m + 1) α` is $1$. -/
theorem pascalMatrix_zero_zero (m : ℕ) (α : R) :
    pascalMatrix (m + 1) α 0 0 = 1 :=
  pascalMatrix_apply_self α 0

/-- Entries in column $0$ below row $0$ of `pascalMatrix (m + 1) α` vanish. -/
theorem pascalMatrix_succ_zero (m : ℕ) (α : R) (i : Fin m) :
    pascalMatrix (m + 1) α i.succ 0 = 0 :=
  pascalMatrix_apply_of_gt α (Fin.succ_pos i)

/-- First-row recurrence for `pascalMatrix (m + 1) α`:
$\mathcal{P}^\alpha_{0, j+1} = \alpha \mathcal{P}^\alpha_{0, j}$. -/
theorem pascalMatrix_zero_succ (m : ℕ) (α : R) (j : Fin m) :
    pascalMatrix (m + 1) α 0 j.succ = α * pascalMatrix (m + 1) α 0 j.castSucc := by
  simp [pascalMatrix_apply, pow_succ']

/-- Pascal power matrix entry recurrence:
$\mathcal{P}^\alpha_{i+1, j+1} = \alpha \mathcal{P}^\alpha_{i+1, j} + \mathcal{P}^\alpha_{i, j}$. -/
theorem pascalMatrix_succ_succ (m : ℕ) (α : R) (i j : Fin m) :
    pascalMatrix (m + 1) α i.succ j.succ =
      α * pascalMatrix (m + 1) α i.succ j.castSucc +
        pascalMatrix (m + 1) α i.castSucc j.castSucc := by
  simp only [pascalMatrix_apply, Fin.val_succ, Fin.val_castSucc, Nat.succ_sub_succ]
  rw [Nat.choose_succ_succ' (j : ℕ) (i : ℕ), Nat.cast_add, add_mul, add_comm]
  congr 1
  by_cases h : (i : ℕ) + 1 ≤ (j : ℕ)
  · have hsub : (j : ℕ) - (i : ℕ) = (j : ℕ) - ((i : ℕ) + 1) + 1 := by omega
    rw [hsub, pow_succ', mul_left_comm]
  · have hlt : (j : ℕ) < (i : ℕ) + 1 := Nat.lt_of_not_ge h
    simp [Nat.choose_eq_zero_of_lt hlt]

/-! ### Group / Composition Law and Diagonal Conjugation -/

/-- The $0$-th Pascal power matrix $\mathcal{P}^0$ is the identity matrix. -/
@[simp]
theorem pascalMatrix_zero (m : ℕ) :
    pascalMatrix m (0 : R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.one_apply_ne hij, pascalMatrix_apply]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsub : (j : ℕ) - (i : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
      rw [zero_pow hsub, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]

/-- At parameter $\alpha = 1$, the Pascal power matrix $\mathcal{P}^1$ coincides with the
canonical upper-triangular Pascal matrix `Matrix.upperPascal m R`. -/
@[simp]
theorem pascalMatrix_one_eq_upperPascal (m : ℕ) :
    pascalMatrix m (1 : R) = Matrix.upperPascal m R := by
  ext i j
  simp

private lemma sum_choose_mul_pow_eq (m i k : ℕ) (hk : k < m) (a a' : R) :
    ∑ j ∈ Finset.range m,
      (((j.choose i : ℕ) : R) * a ^ (j - i)) * (((k.choose j : ℕ) : R) * a' ^ (k - j)) =
      ((k.choose i : ℕ) : R) * (a + a') ^ (k - i) := by
  by_cases hik : i ≤ k
  · have hsub : Finset.range (k + 1) ⊆ Finset.range m :=
      Finset.range_mono (Nat.succ_le_of_lt hk)
    rw [← Finset.sum_subset hsub]
    · have hsplit : k + 1 = i + (k - i + 1) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hzero :
          ∑ j ∈ Finset.range i,
            (((j.choose i : ℕ) : R) * a ^ (j - i)) *
              (((k.choose j : ℕ) : R) * a' ^ (k - j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [Nat.choose_eq_zero_of_lt hj]
      rw [hzero, zero_add, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have h1 : i + t - i = t := Nat.add_sub_cancel_left i t
      have h2 : k - (i + t) = k - i - t := by omega
      have hchoose :
          ((k.choose (i + t) : ℕ) : R) * (((i + t).choose i : ℕ) : R) =
            ((k.choose i : ℕ) : R) * (((k - i).choose t : ℕ) : R) := by
        have hnat := Nat.choose_mul (n := k) (Nat.le_add_right i t)
        rw [h1] at hnat
        simpa only [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → R) hnat
      rw [h1, h2]
      calc
        ((((i + t).choose i : ℕ) : R) * a ^ t) *
            (((k.choose (i + t) : ℕ) : R) * a' ^ (k - i - t))
          = (((k.choose (i + t) : ℕ) : R) * (((i + t).choose i : ℕ) : R)) *
              (a ^ t * a' ^ (k - i - t)) := by ring
        _ = (((k.choose i : ℕ) : R) * (((k - i).choose t : ℕ) : R)) *
              (a ^ t * a' ^ (k - i - t)) := by rw [hchoose]
        _ = ((k.choose i : ℕ) : R) *
              (a ^ t * a' ^ (k - i - t) * (((k - i).choose t : ℕ) : R)) := by ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
      simp [Nat.choose_eq_zero_of_lt hj]
  · have hlt : k < i := Nat.lt_of_not_ge hik
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j < i
    · simp [Nat.choose_eq_zero_of_lt hji]
    · have hkj : k < j := lt_of_lt_of_le hlt (le_of_not_gt hji)
      simp [Nat.choose_eq_zero_of_lt hkj]

/-- Composition law for Pascal power matrices:
$\mathcal{P}^a \mathcal{P}^{a'} = \mathcal{P}^{a + a'}$. -/
@[simp]
theorem pascalMatrix_mul (m : ℕ) (a a' : R) :
    pascalMatrix m a * pascalMatrix m a' = pascalMatrix m (a + a') := by
  ext i k
  simp only [Matrix.mul_apply, pascalMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (((j.choose (i : ℕ) : ℕ) : R) * a ^ (j - (i : ℕ))) *
      ((((k : ℕ).choose j : ℕ) : R) * a' ^ ((k : ℕ) - j)))]
  exact sum_choose_mul_pow_eq m (i : ℕ) (k : ℕ) k.2 a a'

/-- Multiplying $\mathcal{P}^{-a}$ on the left by $\mathcal{P}^a$ yields the identity matrix. -/
theorem pascalMatrix_neg_mul (m : ℕ) (a : R) :
    pascalMatrix m (-a) * pascalMatrix m a = 1 := by
  rw [pascalMatrix_mul, neg_add_cancel, pascalMatrix_zero]

/-- Multiplying $\mathcal{P}^a$ on the right by $\mathcal{P}^{-a}$ yields the identity matrix. -/
theorem pascalMatrix_mul_neg (m : ℕ) (a : R) :
    pascalMatrix m a * pascalMatrix m (-a) = 1 := by
  rw [pascalMatrix_mul, add_neg_cancel, pascalMatrix_zero]

/-- The inverse of the Pascal power matrix $\mathcal{P}^a$ is $\mathcal{P}^{-a}$. -/
@[simp]
theorem inv_pascalMatrix (m : ℕ) (a : R) :
    (pascalMatrix m a)⁻¹ = pascalMatrix m (-a) :=
  Matrix.inv_eq_right_inv (pascalMatrix_mul_neg m a)

/-- Natural powers of the Pascal power matrix $\mathcal{P}^a$ satisfy
$(\mathcal{P}^a)^k = \mathcal{P}^{k a}$. -/
@[simp]
theorem pascalMatrix_pow (m : ℕ) (a : R) (k : ℕ) :
    (pascalMatrix m a) ^ k = pascalMatrix m ((k : R) * a) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih, pascalMatrix_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The $m \times m$ geometric diagonal matrix $\mathrm{diag}(\mu^u)_{0 \le u < m}$. -/
def geomDiag (m : ℕ) (μ : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.diagonal fun u : Fin m ↦ μ ^ (u : ℕ)

/-- Defining equation for `geomDiag`. -/
theorem geomDiag_def (m : ℕ) (μ : R) :
    geomDiag m μ = Matrix.diagonal fun u : Fin m ↦ μ ^ (u : ℕ) := by
  rfl

@[simp, grind =]
theorem geomDiag_apply (m : ℕ) (μ : R) (i j : Fin m) :
    geomDiag m μ i j = if i = j then μ ^ (i : ℕ) else 0 := by
  rfl

/-- Geometric diagonal matrices multiply by multiplying their base parameters. -/
@[simp]
theorem geomDiag_mul_geomDiag (m : ℕ) (μ ν : R) :
    geomDiag m μ * geomDiag m ν = geomDiag m (μ * ν) := by
  simp [geomDiag_def, Matrix.diagonal_mul_diagonal, mul_pow]

/-- The geometric diagonal matrix with base $1$ is the identity matrix. -/
@[simp]
theorem geomDiag_one (m : ℕ) :
    geomDiag m (1 : R) = 1 := by
  simp [geomDiag_def]

/-- Conjugating $\mathcal{P}^a$ by the geometric diagonal matrix $\mathrm{diag}(\mu^u)_u$ on the
right and $\mathrm{diag}(\mu^{-u})_u$ on the left rescales the Pascal parameter to $a \mu$. -/
theorem geomDiag_mul_pascalMatrix_mul_geomDiag (m : ℕ) (a : R) (μ : Rˣ) :
    geomDiag m (↑μ⁻¹ : R) * pascalMatrix m a * geomDiag m (↑μ : R) =
      pascalMatrix m (a * (↑μ : R)) := by
  ext i j
  simp only [geomDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal, pascalMatrix_apply]
  by_cases h : (i : ℕ) ≤ (j : ℕ)
  · have hj : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_of_le h).symm
    have hpow : (↑μ : R) ^ (j : ℕ) = (↑μ : R) ^ (i : ℕ) * (↑μ : R) ^ ((j : ℕ) - (i : ℕ)) := by
      conv_lhs => rw [hj]
      exact pow_add (↑μ : R) (i : ℕ) ((j : ℕ) - (i : ℕ))
    have hcancel : (↑μ⁻¹ : R) ^ (i : ℕ) * (↑μ : R) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    rw [hpow, mul_pow a (↑μ : R) ((j : ℕ) - (i : ℕ))]
    calc
      (↑μ⁻¹ : R) ^ (i : ℕ) * (((Nat.choose (j : ℕ) (i : ℕ) : ℕ) : R) * a ^ ((j : ℕ) - (i : ℕ))) *
          ((↑μ : R) ^ (i : ℕ) * (↑μ : R) ^ ((j : ℕ) - (i : ℕ)))
        = ((↑μ⁻¹ : R) ^ (i : ℕ) * (↑μ : R) ^ (i : ℕ)) *
            (((Nat.choose (j : ℕ) (i : ℕ) : ℕ) : R) *
              (a ^ ((j : ℕ) - (i : ℕ)) * (↑μ : R) ^ ((j : ℕ) - (i : ℕ)))) := by ring
      _ = ((Nat.choose (j : ℕ) (i : ℕ) : ℕ) : R) *
            (a ^ ((j : ℕ) - (i : ℕ)) * (↑μ : R) ^ ((j : ℕ) - (i : ℕ))) := by
          rw [hcancel, one_mul]
  · have hlt : j < i := Nat.lt_of_not_ge h
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Conjugating $\mathcal{P}^a$ by $\mathrm{diag}(\mu^u)_u$ on the left and
$\mathrm{diag}(\mu^{-u})_u$ on the right rescales the Pascal parameter to $a \mu^{-1}$. -/
theorem geomDiag_mul_pascalMatrix_mul_geomDiag_inv (m : ℕ) (a : R) (μ : Rˣ) :
    geomDiag m (↑μ : R) * pascalMatrix m a * geomDiag m (↑μ⁻¹ : R) =
      pascalMatrix m (a * (↑μ⁻¹ : R)) :=
  geomDiag_mul_pascalMatrix_mul_geomDiag m a μ⁻¹

/-- The $m \times m$ alternating-sign diagonal matrix
$S = \mathrm{diag}((-1)^u)_{0 \le u < m}$. -/
def signDiag (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  geomDiag m (-1 : R)

/-- Defining equation for `signDiag`. -/
theorem signDiag_def (m : ℕ) :
    signDiag (R := R) m = geomDiag m (-1 : R) := by
  rfl

@[simp, grind =]
theorem signDiag_apply (m : ℕ) (i j : Fin m) :
    signDiag (R := R) m i j = if i = j then (-1 : R) ^ (i : ℕ) else 0 := by
  rfl

/-- The alternating-sign diagonal matrix `signDiag` coincides with the canonical PaperLib
carrier `Matrix.altSignDiag`. -/
theorem signDiag_eq_altSignDiag (m : ℕ) :
    signDiag (R := R) m = Matrix.altSignDiag m R := by
  rw [signDiag_def, geomDiag_def, Matrix.altSignDiag_def]

/-- The alternating-sign diagonal matrix $S$ is an involution: $S^2 = I$. -/
@[simp]
theorem signDiag_mul_signDiag (m : ℕ) :
    signDiag (R := R) m * signDiag m = 1 := by
  rw [signDiag_def, geomDiag_mul_geomDiag, neg_one_mul, neg_neg, geomDiag_one]

/-- The alternating-sign diagonal matrix $S$ is its own inverse. -/
@[simp]
theorem inv_signDiag (m : ℕ) :
    (signDiag (R := R) m)⁻¹ = signDiag m :=
  Matrix.inv_eq_right_inv (signDiag_mul_signDiag m)

/-- Conjugating $\mathcal{P}^a$ by the alternating-sign diagonal matrix $S$ negates the Pascal
parameter: $S \mathcal{P}^a S = \mathcal{P}^{-a}$. -/
@[simp]
theorem signDiag_mul_pascalMatrix_mul_signDiag (m : ℕ) (a : R) :
    signDiag m * pascalMatrix m a * signDiag m = pascalMatrix m (-a) := by
  simpa [signDiag_def] using geomDiag_mul_pascalMatrix_mul_geomDiag m a (-1 : Rˣ)

/-- For any invertible $m \times m$ matrix $D$, the conjugate $D \mathcal{P}^c D^{-1}$ has inverse
$D \mathcal{P}^{-c} D^{-1}$. -/
theorem inv_conj_pascalMatrix {m : ℕ} (D : Matrix (Fin m) (Fin m) R) (hD : IsUnit D.det)
    (c : R) :
    (D * pascalMatrix m c * D⁻¹)⁻¹ = D * pascalMatrix m (-c) * D⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc
    (D * pascalMatrix m c * D⁻¹) * (D * pascalMatrix m (-c) * D⁻¹)
      = D * pascalMatrix m c * (D⁻¹ * D) * pascalMatrix m (-c) * D⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = D * (pascalMatrix m c * pascalMatrix m (-c)) * D⁻¹ := by
        rw [Matrix.nonsing_inv_mul D hD, Matrix.mul_one, Matrix.mul_assoc D]
    _ = 1 := by
        rw [pascalMatrix_mul_neg, Matrix.mul_one, Matrix.mul_nonsing_inv D hD]

/-- Exact diagonal-conjugation identity for conjugated Pascal powers: for any invertible matrix $D$
and $W(c) = D \mathcal{P}^c D^{-1}$,
$W(c_2) W(c_1)^{-1} = (D S) \mathcal{P}^{c_1 - c_2} (D S)^{-1}$ where $S = \mathrm{diag}((-1)^u)_u$.
-/
theorem conj_pascalMatrix_mul_inv_eq {m : ℕ} (D : Matrix (Fin m) (Fin m) R) (hD : IsUnit D.det)
    (c₁ c₂ : R) :
    (D * pascalMatrix m c₂ * D⁻¹) * (D * pascalMatrix m c₁ * D⁻¹)⁻¹ =
      (D * signDiag m) * pascalMatrix m (c₁ - c₂) * (D * signDiag m)⁻¹ := by
  have hDS_inv : (D * signDiag m)⁻¹ = signDiag m * D⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (D * signDiag m) * (signDiag m * D⁻¹)
        = D * (signDiag m * signDiag m) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [signDiag_mul_signDiag, Matrix.mul_one, Matrix.mul_nonsing_inv D hD]
  have hsub : c₂ + -c₁ = -(c₁ - c₂) := by ring
  rw [inv_conj_pascalMatrix D hD c₁, hDS_inv]
  calc
    (D * pascalMatrix m c₂ * D⁻¹) * (D * pascalMatrix m (-c₁) * D⁻¹)
      = D * pascalMatrix m c₂ * (D⁻¹ * D) * pascalMatrix m (-c₁) * D⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = D * (pascalMatrix m c₂ * pascalMatrix m (-c₁)) * D⁻¹ := by
        rw [Matrix.nonsing_inv_mul D hD, Matrix.mul_one, Matrix.mul_assoc D]
    _ = D * pascalMatrix m (-(c₁ - c₂)) * D⁻¹ := by
        rw [pascalMatrix_mul, hsub]
    _ = D * (signDiag m * pascalMatrix m (c₁ - c₂) * signDiag m) * D⁻¹ := by
        rw [signDiag_mul_pascalMatrix_mul_signDiag]
    _ = (D * signDiag m) * pascalMatrix m (c₁ - c₂) * (signDiag m * D⁻¹) := by
        simp only [Matrix.mul_assoc]

/-! ### Polynomial Shift Action -/

/-- The truncated coefficient vector $(p_0, p_1, \dots, p_{m-1}) \in R^m$ of a polynomial
$p \in R[X]$. -/
def polyCoeffVec (m : ℕ) (p : R[X]) : Fin m → R :=
  fun i ↦ p.coeff (i : ℕ)

/-- Defining equation for `polyCoeffVec`. -/
theorem polyCoeffVec_def (m : ℕ) (p : R[X]) :
    polyCoeffVec m p = fun i : Fin m ↦ p.coeff (i : ℕ) := by
  rfl

@[simp, grind =]
theorem polyCoeffVec_apply (m : ℕ) (p : R[X]) (i : Fin m) :
    polyCoeffVec m p i = p.coeff (i : ℕ) := by
  rfl

/-- The polynomial $\sum_{j < m} v_j X^j \in R[X]$ associated to a coefficient vector
$v \in R^m$. -/
noncomputable def vecToPoly (m : ℕ) (v : Fin m → R) : R[X] :=
  ∑ j : Fin m, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)

/-- Defining equation for `vecToPoly`. -/
theorem vecToPoly_def (m : ℕ) (v : Fin m → R) :
    vecToPoly m v = ∑ j : Fin m, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ) := by
  rfl

private lemma coeff_X_add_C_pow (y : R) (n k : ℕ) :
    ((Polynomial.X + Polynomial.C y) ^ n).coeff k = ((n.choose k : ℕ) : R) * y ^ (n - k) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  simp_rw [← Polynomial.C_pow, Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k
    (fun m ↦ y ^ (n - m) * ((n.choose m : ℕ) : R))]
  by_cases h : k ∈ Finset.range (n + 1)
  · simp [h, mul_comm]
  · simp only [h, ↓reduceIte]
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at h
    simp [Nat.choose_eq_zero_of_lt h]

/-- Multiplying a coefficient vector $v \in R^m$ by the Pascal power matrix $\mathcal{P}^y$ computes
the coefficients of the shifted polynomial $P(X + y)$ where $P(X) = \sum_{j < m} v_j X^j$. -/
theorem pascalMatrix_mulVec_eq_coeff_comp {m : ℕ} (y : R) (v : Fin m → R) (i : Fin m) :
    (pascalMatrix m y).mulVec v i =
      ((vecToPoly m v).comp (Polynomial.X + Polynomial.C y)).coeff (i : ℕ) := by
  rw [vecToPoly_def, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp only [Matrix.mulVec, dotProduct, pascalMatrix_apply, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, coeff_X_add_C_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Reconstructing a polynomial from its first $m$ coefficients via `vecToPoly` recovers $p$
whenever all coefficients of degree $\ge m$ vanish. -/
theorem vecToPoly_polyCoeffVec_of_coeff_eq_zero {m : ℕ} (p : R[X])
    (hp : ∀ k ≥ m, p.coeff k = 0) :
    vecToPoly m (polyCoeffVec m p) = p := by
  ext k
  rw [vecToPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [polyCoeffVec_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · rw [hp k (le_of_not_gt hk)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ (j : ℕ) := ne_of_gt (lt_of_lt_of_le j.2 (le_of_not_gt hk))
    simp [hne]

/-- Action of $\mathcal{P}^y$ on the truncated coefficient vector of a polynomial $p \in R[X]$ of
degree $< m$: $\mathcal{P}^y \mathbf{a}$ is the coefficient vector of the shifted polynomial
$p(X + y)$. -/
theorem pascalMatrix_mulVec_polyCoeffVec {m : ℕ} (y : R) (p : R[X])
    (hp : ∀ k ≥ m, p.coeff k = 0) :
    (pascalMatrix m y).mulVec (polyCoeffVec m p) =
      polyCoeffVec m (p.comp (Polynomial.X + Polynomial.C y)) := by
  ext i
  rw [pascalMatrix_mulVec_eq_coeff_comp, vecToPoly_polyCoeffVec_of_coeff_eq_zero p hp,
    polyCoeffVec_apply]

end CommRing

/-! ### Self-Similarity of Pascal Powers over $\mathrm{GF}(b)$ (Lemma 4) -/

/-- The canonical row-major / base-$n$ digit equivalence `Fin m × Fin n ≃ Fin (m * n)` sending
$(q, r) \mapsto q n + r$ with inverse $k \mapsto (k / n, k \bmod n)$. -/
def finProdEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun qr :=
    ⟨(qr.1 : ℕ) * n + (qr.2 : ℕ),
      calc
        (qr.1 : ℕ) * n + (qr.2 : ℕ) < (qr.1 : ℕ) * n + n := Nat.add_lt_add_left qr.2.2 _
        _ = ((qr.1 : ℕ) + 1) * n := (Nat.succ_mul (qr.1 : ℕ) n).symm
        _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt qr.1.2)⟩
  invFun k :=
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
      have hk := k.2
      simp [h] at hk
    (⟨(k : ℕ) / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.2 (Nat.mul_comm m n))⟩,
     ⟨(k : ℕ) % n, Nat.mod_lt (k : ℕ) hn⟩)
  left_inv := fun ⟨q, r⟩ ↦ by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero r.1 (h ▸ r.2)
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt r.2, Nat.zero_add]
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
  right_inv k := by
    ext
    dsimp
    exact Nat.div_add_mod' (k : ℕ) n

@[simp, grind =]
theorem finProdEquiv_apply (m n : ℕ) (qr : Fin m × Fin n) :
    ((finProdEquiv m n qr : Fin (m * n)) : ℕ) = (qr.1 : ℕ) * n + (qr.2 : ℕ) := by
  rfl

@[simp, grind =]
theorem finProdEquiv_symm_apply (m n : ℕ) (k : Fin (m * n)) :
    (finProdEquiv m n).symm k =
      (⟨(k : ℕ) / n,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.2 (Nat.mul_comm m n))⟩,
       ⟨(k : ℕ) % n,
        Nat.mod_lt (k : ℕ) (Nat.pos_of_ne_zero fun h ↦ by
          have hk := k.2
          simp [h] at hk)⟩) := by
  rfl

private lemma choose_mul_add_cast_zmod {b : ℕ} [Fact b.Prime] (iq jq ir jr : ℕ)
    (hir : ir < b) (hjr : jr < b) :
    ((Nat.choose (jq * b + jr) (iq * b + ir) : ℕ) : ZMod b) =
      ((Nat.choose jq iq : ℕ) : ZMod b) * ((Nat.choose jr ir : ℕ) : ZMod b) := by
  have hb : 0 < b := (Fact.out : b.Prime).pos
  have hmod :=
    @Choose.choose_modEq_choose_mod_mul_choose_div_nat (jq * b + jr) (iq * b + ir) b _
  have hj_mod : (jq * b + jr) % b = jr := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjr]
  have hj_div : (jq * b + jr) / b = jq := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hjr, Nat.zero_add]
  have hi_mod : (iq * b + ir) % b = ir := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hir]
  have hi_div : (iq * b + ir) / b = iq := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hir, Nat.zero_add]
  rw [hj_mod, hj_div, hi_mod, hi_div] at hmod
  rw [(ZMod.natCast_eq_natCast_iff _ _ b).mpr hmod, Nat.cast_mul, mul_comm]

private lemma choose_mul_pow_add_cast_zmod {b : ℕ} [Fact b.Prime] (k : ℕ) :
    ∀ (iq jq ir jr : ℕ), ir < b ^ k → jr < b ^ k →
      ((Nat.choose (jq * b ^ k + jr) (iq * b ^ k + ir) : ℕ) : ZMod b) =
        ((Nat.choose jq iq : ℕ) : ZMod b) * ((Nat.choose jr ir : ℕ) : ZMod b) := by
  induction k with
  | zero =>
    intro iq jq ir jr hir hjr
    rw [pow_zero, Nat.lt_one_iff] at hir hjr
    subst hir hjr
    simp
  | succ k ih =>
    intro iq jq ir jr hir hjr
    have hb : 0 < b := (Fact.out : b.Prime).pos
    have hir_mod : ir % b < b := Nat.mod_lt ir hb
    have hjr_mod : jr % b < b := Nat.mod_lt jr hb
    have hir_div : ir / b < b ^ k :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hir)
    have hjr_div : jr / b < b ^ k :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hjr)
    have hj_split : jq * b ^ (k + 1) + jr = (jq * b ^ k + jr / b) * b + jr % b := by
      calc
        jq * b ^ (k + 1) + jr = jq * b ^ k * b + (jr / b * b + jr % b) := by
          rw [pow_succ, ← Nat.mul_assoc, Nat.div_add_mod']
        _ = (jq * b ^ k + jr / b) * b + jr % b := by ring
    have hi_split : iq * b ^ (k + 1) + ir = (iq * b ^ k + ir / b) * b + ir % b := by
      calc
        iq * b ^ (k + 1) + ir = iq * b ^ k * b + (ir / b * b + ir % b) := by
          rw [pow_succ, ← Nat.mul_assoc, Nat.div_add_mod']
        _ = (iq * b ^ k + ir / b) * b + ir % b := by ring
    rw [hj_split, hi_split,
      choose_mul_add_cast_zmod (iq * b ^ k + ir / b) (jq * b ^ k + jr / b) (ir % b) (jr % b)
        hir_mod hjr_mod,
      ih iq jq (ir / b) (jr / b) hir_div hjr_div, mul_assoc,
      ← choose_mul_add_cast_zmod (ir / b) (jr / b) (ir % b) (jr % b) hir_mod hjr_mod,
      Nat.div_add_mod', Nat.div_add_mod']

/-- General self-similarity of Pascal power matrices over $\mathrm{GF}(b)$ for prime $b$:
$\mathcal{P}^a_{[m b^k \times m b^k]} = \mathcal{P}^a_{[m \times m]} \otimes
\mathcal{P}^a_{[b^k \times b^k]}$. -/
theorem pascalMatrix_self_similar_pow {b : ℕ} [Fact b.Prime] (a : ZMod b) (m k : ℕ) :
    (pascalMatrix (m * b ^ k) a).submatrix (finProdEquiv m (b ^ k)) (finProdEquiv m (b ^ k)) =
      Matrix.kroneckerMap (· * ·) (pascalMatrix m a) (pascalMatrix (b ^ k) a) := by
  ext ⟨iq, ir⟩ ⟨jq, jr⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pascalMatrix_apply,
    finProdEquiv_apply]
  rw [choose_mul_pow_add_cast_zmod k (iq : ℕ) (jq : ℕ) (ir : ℕ) (jr : ℕ) ir.2 jr.2]
  by_cases h : (iq : ℕ) ≤ (jq : ℕ) ∧ (ir : ℕ) ≤ (jr : ℕ)
  · rcases h with ⟨hq, hr⟩
    have hsub :
        ((jq : ℕ) * b ^ k + (jr : ℕ)) - ((iq : ℕ) * b ^ k + (ir : ℕ)) =
          ((jq : ℕ) - (iq : ℕ)) * b ^ k + ((jr : ℕ) - (ir : ℕ)) := by
      have h1 : (iq : ℕ) * b ^ k ≤ (jq : ℕ) * b ^ k := Nat.mul_le_mul_right (b ^ k) hq
      rw [Nat.sub_mul]
      omega
    rw [hsub, pow_add, mul_comm ((jq : ℕ) - (iq : ℕ)) (b ^ k), pow_mul, ZMod.pow_card_pow]
    ring
  · rw [not_and_or] at h
    rcases h with hq | hr
    · have hlt : (jq : ℕ) < (iq : ℕ) := Nat.lt_of_not_ge hq
      simp [Nat.choose_eq_zero_of_lt hlt]
    · have hlt : (jr : ℕ) < (ir : ℕ) := Nat.lt_of_not_ge hr
      simp [Nat.choose_eq_zero_of_lt hlt]

/-- Fine self-similarity of Pascal power matrices over $\mathrm{GF}(b)$ for prime $b$:
$\mathcal{P}^a_{[m b \times m b]} = \mathcal{P}^a_{[m \times m]} \otimes
\mathcal{P}^a_{[b \times b]}$. -/
theorem pascalMatrix_self_similar_fine {b : ℕ} [Fact b.Prime] (a : ZMod b) (m : ℕ) :
    (pascalMatrix (m * b) a).submatrix (finProdEquiv m b) (finProdEquiv m b) =
      Matrix.kroneckerMap (· * ·) (pascalMatrix m a) (pascalMatrix b a) := by
  ext ⟨iq, ir⟩ ⟨jq, jr⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pascalMatrix_apply,
    finProdEquiv_apply]
  rw [choose_mul_add_cast_zmod (iq : ℕ) (jq : ℕ) (ir : ℕ) (jr : ℕ) ir.2 jr.2]
  by_cases h : (iq : ℕ) ≤ (jq : ℕ) ∧ (ir : ℕ) ≤ (jr : ℕ)
  · rcases h with ⟨hq, hr⟩
    have hsub :
        ((jq : ℕ) * b + (jr : ℕ)) - ((iq : ℕ) * b + (ir : ℕ)) =
          ((jq : ℕ) - (iq : ℕ)) * b + ((jr : ℕ) - (ir : ℕ)) := by
      have h1 : (iq : ℕ) * b ≤ (jq : ℕ) * b := Nat.mul_le_mul_right b hq
      rw [Nat.sub_mul]
      omega
    rw [hsub, pow_add, mul_comm ((jq : ℕ) - (iq : ℕ)) b, pow_mul, ZMod.pow_card]
    ring
  · rw [not_and_or] at h
    rcases h with hq | hr
    · have hlt : (jq : ℕ) < (iq : ℕ) := Nat.lt_of_not_ge hq
      simp [Nat.choose_eq_zero_of_lt hlt]
    · have hlt : (jr : ℕ) < (ir : ℕ) := Nat.lt_of_not_ge hr
      simp [Nat.choose_eq_zero_of_lt hlt]

/-- Fine self-similarity of Pascal power matrices over $\mathrm{GF}(b)$ expressed directly on
`Fin (m * b)` via `(finProdEquiv m b).symm`. -/
theorem pascalMatrix_mul_eq_kronecker_fine {b : ℕ} [Fact b.Prime] (a : ZMod b) (m : ℕ) :
    pascalMatrix (m * b) a =
      (Matrix.kroneckerMap (· * ·) (pascalMatrix m a) (pascalMatrix b a)).submatrix
        (finProdEquiv m b).symm (finProdEquiv m b).symm := by
  rw [← pascalMatrix_self_similar_fine a m, Matrix.submatrix_submatrix,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- Coarse self-similarity of Pascal power matrices over $\mathrm{GF}(b)$ for prime $b$ when
$m = b^k$:
$\mathcal{P}^a_{[b \cdot b^k \times b \cdot b^k]} = \mathcal{P}^a_{[b \times b]} \otimes
\mathcal{P}^a_{[b^k \times b^k]}$. -/
theorem pascalMatrix_self_similar_coarse {b : ℕ} [Fact b.Prime] (a : ZMod b) (k : ℕ) :
    (pascalMatrix (b * b ^ k) a).submatrix (finProdEquiv b (b ^ k)) (finProdEquiv b (b ^ k)) =
      Matrix.kroneckerMap (· * ·) (pascalMatrix b a) (pascalMatrix (b ^ k) a) :=
  pascalMatrix_self_similar_pow a b k

end Papers.arxiv_2607_15141
