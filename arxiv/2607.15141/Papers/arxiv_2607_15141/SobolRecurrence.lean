module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov, "Perfectly equidistributed
Quasi-Monte Carlo sequences from Artin-Schreier polynomials", arXiv:2607.15141 (v1),
https://arxiv.org/abs/2607.15141v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2607_15141.ArtinSchreierPoly
public import Papers.arxiv_2607_15141.PascalMatrix

import Mathlib.Tactic

/-!
# Faure–Lemieux Matrices and Block Sobol' Recurrence

This module formalizes the Faure–Lemieux block Sobol' matrix construction from Section 2
(Equations `\label{eq:faurelemieux}`), its constant-shift
identities used in Section 4 (Lemma 1 `\label{lemma:pascal}`), and the upper-triangularity,
unit-determinant, and digital-sequence non-degeneracy properties of the resulting generator
matrices from Bonneel, Coeurjolly, and Ostromoukhov (arXiv:2607.15141v1), using standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2607_15141.faureLemieuxQ`, `Papers.arxiv_2607_15141.faureLemieuxFInv`,
  `Papers.arxiv_2607_15141.faureLemieuxF`: the $e \times e$ Toeplitz matrices $Q_p$, $F_p^{-1}$,
  and $F_p = (F_p^{-1})^{-1}$, their upper-triangularity, unit determinants, and shift identities
  $Q_{p + c} = Q_p - c I_e$ and $F_{p + c} = F_p$.
* `Papers.arxiv_2607_15141.sobolBlock`, `Papers.arxiv_2607_15141.blockToScalar`,
  `Papers.arxiv_2607_15141.sobolInfinite`, `Papers.arxiv_2607_15141.sobolMatrix`: the
  0-indexed block Sobol' recurrence $M_{i, j} = (M_{i, j-1} Q_p + M_{i-1, j-1}) F_p$, its diagonal
  blocks $W F_p^j$, left-initialization factorization, scalar flattening, and top-left truncation
  via `QMC.subMatrix`.
* `Papers.arxiv_2607_15141.sobolMatrix_eq_init`,
  `Papers.arxiv_2607_15141.sobolInfinite_eq_zero_of_div_gt`,
  `Papers.arxiv_2607_15141.isDigitalSeqNonDegenerate_sobolInfinite`: initial block recovery
  $M_{[e \times e]} = W$, finite column support, and digital-sequence non-degeneracy over
  `ZMod b`.
* `Papers.arxiv_2607_15141.det_sobolMatrix_mul`,
  `Papers.arxiv_2607_15141.isUnit_det_sobolMatrix_mul`,
  `Papers.arxiv_2607_15141.blockTriangular_sobolMatrix`,
  `Papers.arxiv_2607_15141.isUnit_det_sobolMatrix_of_blockTriangular`,
  `Papers.arxiv_2607_15141.isUnit_det_sobolMatrix_one`: block and scalar upper-triangularity
  and unit-determinant properties.

## Source correspondence

* Section 2, Eqs. `\label{eq:faurelemieux}`, `\label{eq:f}` (lines 254–290):
  `faureLemieuxQ`, `faureLemieuxFInv`, `faureLemieuxF`, `sobolBlock`, `sobolBlock_diag`,
  `sobolInfinite`, `sobolMatrix`, `sobolMatrix_eq_init`, `isDigitalSeqNonDegenerate_sobolInfinite`.
* Section 4, proof of Lemma 1 (`\label{lemma:pascal}`, line 412):
  `faureLemieuxQ_shiftedPoly`, `faureLemieuxFInv_shiftedPoly`, `faureLemieuxF_shiftedPoly`.
* Section 6, proof of Proposition 3 (`\label{prop:init}`, line 674): `sobolBlock_eq_mul_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15141

open Matrix Polynomial

/-! ### 1. Faure–Lemieux Matrices $Q_p$, $F_p^{-1}$, and $F_p$ -/

section FaureLemieuxMatrices

variable {R : Type*} [CommRing R]

/-- The $e \times e$ lower-triangular Toeplitz matrix $Q_p$ from the Faure–Lemieux block Sobol'
recurrence, with 0-indexed $(r, c)$ entry $-a_{r - c}$ for $c \le r$ and $0$ for $r < c$. -/
def faureLemieuxQ (e : ℕ) (p : R[X]) : Matrix (Fin e) (Fin e) R :=
  Matrix.of fun r c ↦ if (c : ℕ) ≤ (r : ℕ) then -p.coeff ((r : ℕ) - (c : ℕ)) else 0

/-- Defining equation for `faureLemieuxQ`. -/
theorem faureLemieuxQ_def (e : ℕ) (p : R[X]) :
    faureLemieuxQ e p =
      Matrix.of fun r c : Fin e ↦
        if (c : ℕ) ≤ (r : ℕ) then -p.coeff ((r : ℕ) - (c : ℕ)) else 0 := by rfl

/-- Entry formula for `faureLemieuxQ`. -/
@[simp, grind =]
theorem faureLemieuxQ_apply (e : ℕ) (p : R[X]) (r c : Fin e) :
    faureLemieuxQ e p r c = if (c : ℕ) ≤ (r : ℕ) then -p.coeff ((r : ℕ) - (c : ℕ)) else 0 := by
  rfl

/-- Entries on or below the main diagonal of `faureLemieuxQ e p` equal $-p_{r - c}$. -/
theorem faureLemieuxQ_apply_of_le (e : ℕ) (p : R[X]) {r c : Fin e} (h : (c : ℕ) ≤ (r : ℕ)) :
    faureLemieuxQ e p r c = -p.coeff ((r : ℕ) - (c : ℕ)) := by simp [faureLemieuxQ_apply, h]

/-- Entries strictly above the main diagonal of `faureLemieuxQ e p` vanish. -/
theorem faureLemieuxQ_apply_of_lt (e : ℕ) (p : R[X]) {r c : Fin e} (h : (r : ℕ) < (c : ℕ)) :
    faureLemieuxQ e p r c = 0 := by
  have hnot : ¬ ((c : ℕ) ≤ (r : ℕ)) := Nat.not_le_of_gt h
  simp [faureLemieuxQ_apply, hnot]

/-- Shifting a polynomial $p$ by a constant $c$ shifts $Q_p$ by $-c I_e$:
$Q_{p + c} = Q_p - c I_e$. -/
@[simp]
theorem faureLemieuxQ_shiftedPoly (e : ℕ) (p : R[X]) (c : R) :
    faureLemieuxQ e (shiftedPoly p c) =
      faureLemieuxQ e p - c • (1 : Matrix (Fin e) (Fin e) R) := by
  ext r col
  simp only [faureLemieuxQ_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hrc : r = col
  · subst hrc; simp [sub_eq_add_neg, add_comm]
  · rw [Matrix.one_apply_ne hrc, mul_zero, sub_zero]
    by_cases hle : (col : ℕ) ≤ (r : ℕ)
    · have hpos : 0 < (r : ℕ) - (col : ℕ) :=
        Nat.sub_pos_of_lt (lt_of_le_of_ne hle fun h ↦ hrc (Fin.ext h.symm))
      simp [hle, coeff_shiftedPoly_of_pos p c hpos]
    · simp [hle]

/-- The $e \times e$ unit upper-triangular Toeplitz matrix $F_p^{-1}$ from the Faure–Lemieux block
Sobol' recurrence, with $1$ on the diagonal, $-a_{e - (c - r)}$ for $r < c$, and $0$ for $c < r$.
-/
def faureLemieuxFInv (e : ℕ) (p : R[X]) : Matrix (Fin e) (Fin e) R :=
  Matrix.of fun r c ↦
    if (r : ℕ) = (c : ℕ) then 1
    else if (r : ℕ) < (c : ℕ) then -p.coeff (e - ((c : ℕ) - (r : ℕ)))
    else 0

/-- Defining equation for `faureLemieuxFInv`. -/
theorem faureLemieuxFInv_def (e : ℕ) (p : R[X]) :
    faureLemieuxFInv e p =
      Matrix.of fun r c : Fin e ↦
        if (r : ℕ) = (c : ℕ) then 1
        else if (r : ℕ) < (c : ℕ) then -p.coeff (e - ((c : ℕ) - (r : ℕ)))
        else 0 := by rfl

/-- Entry formula for `faureLemieuxFInv`. -/
@[simp, grind =]
theorem faureLemieuxFInv_apply (e : ℕ) (p : R[X]) (r c : Fin e) :
    faureLemieuxFInv e p r c =
      if (r : ℕ) = (c : ℕ) then 1
      else if (r : ℕ) < (c : ℕ) then -p.coeff (e - ((c : ℕ) - (r : ℕ)))
      else 0 := by rfl

/-- Every diagonal entry of `faureLemieuxFInv e p` is $1$. -/
theorem faureLemieuxFInv_apply_self (e : ℕ) (p : R[X]) (i : Fin e) :
    faureLemieuxFInv e p i i = 1 := by simp [faureLemieuxFInv_apply]

/-- Entries strictly above the main diagonal of `faureLemieuxFInv e p` equal $-p_{e - (c - r)}$. -/
theorem faureLemieuxFInv_apply_of_lt (e : ℕ) (p : R[X]) {r c : Fin e} (h : (r : ℕ) < (c : ℕ)) :
    faureLemieuxFInv e p r c = -p.coeff (e - ((c : ℕ) - (r : ℕ))) := by
  have hne : (r : ℕ) ≠ (c : ℕ) := ne_of_lt h
  simp [faureLemieuxFInv_apply, hne, h]

/-- Entries strictly below the main diagonal of `faureLemieuxFInv e p` vanish. -/
theorem faureLemieuxFInv_apply_of_gt (e : ℕ) (p : R[X]) {r c : Fin e} (h : (c : ℕ) < (r : ℕ)) :
    faureLemieuxFInv e p r c = 0 := by
  have hne : (r : ℕ) ≠ (c : ℕ) := ne_of_gt h
  have hnot_lt : ¬ ((r : ℕ) < (c : ℕ)) := Nat.not_lt_of_gt h
  simp [faureLemieuxFInv_apply, hne, hnot_lt]

/-- The matrix `faureLemieuxFInv e p` is upper-triangular. -/
theorem blockTriangular_faureLemieuxFInv (e : ℕ) (p : R[X]) :
    (faureLemieuxFInv e p).BlockTriangular id :=
  fun _ _ h ↦ faureLemieuxFInv_apply_of_gt e p h

/-- The determinant of the unit upper-triangular matrix `faureLemieuxFInv e p` is $1$. -/
@[simp]
theorem det_faureLemieuxFInv (e : ℕ) (p : R[X]) : (faureLemieuxFInv e p).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_faureLemieuxFInv e p)]; simp

/-- The matrix `faureLemieuxFInv e p` is invertible over any commutative ring. -/
theorem isUnit_faureLemieuxFInv (e : ℕ) (p : R[X]) : IsUnit (faureLemieuxFInv e p) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_faureLemieuxFInv]; exact isUnit_one

/-- The $e \times e$ matrix $F_p = (F_p^{-1})^{-1}$ from the Faure–Lemieux block Sobol'
recurrence. -/
noncomputable def faureLemieuxF (e : ℕ) (p : R[X]) : Matrix (Fin e) (Fin e) R :=
  (faureLemieuxFInv e p)⁻¹

/-- Defining equation for `faureLemieuxF`. -/
theorem faureLemieuxF_def (e : ℕ) (p : R[X]) :
    faureLemieuxF e p = (faureLemieuxFInv e p)⁻¹ := by rfl

/-- Multiplying `faureLemieuxF e p` on the right by `faureLemieuxFInv e p` yields `1`. -/
@[simp]
theorem faureLemieuxF_mul_faureLemieuxFInv (e : ℕ) (p : R[X]) :
    faureLemieuxF e p * faureLemieuxFInv e p = 1 := by
  rw [faureLemieuxF_def]; exact Matrix.nonsing_inv_mul (faureLemieuxFInv e p) (by simp)

/-- Multiplying `faureLemieuxFInv e p` on the right by `faureLemieuxF e p` yields `1`. -/
@[simp]
theorem faureLemieuxFInv_mul_faureLemieuxF (e : ℕ) (p : R[X]) :
    faureLemieuxFInv e p * faureLemieuxF e p = 1 := by
  rw [faureLemieuxF_def]; exact Matrix.mul_nonsing_inv (faureLemieuxFInv e p) (by simp)

/-- The determinant of `faureLemieuxF e p` is $1$. -/
@[simp]
theorem det_faureLemieuxF (e : ℕ) (p : R[X]) : (faureLemieuxF e p).det = 1 := by
  have hdet := congr_arg Matrix.det (faureLemieuxFInv_mul_faureLemieuxF e p)
  rw [Matrix.det_mul, det_faureLemieuxFInv, one_mul, Matrix.det_one] at hdet
  exact hdet

/-- The matrix `faureLemieuxF e p` is invertible over any commutative ring. -/
theorem isUnit_faureLemieuxF (e : ℕ) (p : R[X]) : IsUnit (faureLemieuxF e p) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_faureLemieuxF]; exact isUnit_one

/-- The inverse matrix `faureLemieuxF e p` is upper-triangular. -/
theorem blockTriangular_faureLemieuxF (e : ℕ) (p : R[X]) :
    (faureLemieuxF e p).BlockTriangular id := by
  intro r c hcr
  have hmain :
      ∀ n : ℕ, ∀ col : Fin e, (col : ℕ) = n → col < r → faureLemieuxF e p r col = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro col hcol_eq hcol_lt
      have hmul : (faureLemieuxF e p * faureLemieuxFInv e p) r col = 0 := by
        rw [faureLemieuxF_mul_faureLemieuxFInv]
        exact Matrix.one_apply_ne (ne_of_gt hcol_lt)
      rw [Matrix.mul_apply, Finset.sum_eq_single col] at hmul
      · simpa [faureLemieuxFInv_apply_self] using hmul
      · intro k _ hk_ne
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · rw [ih (k : ℕ) (hcol_eq ▸ hlt) k rfl (lt_trans hlt hcol_lt), zero_mul]
        · rw [faureLemieuxFInv_apply_of_gt e p hgt, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ col))
  exact hmain (c : ℕ) c rfl hcr

/-- Entries strictly below the main diagonal of `faureLemieuxF e p` vanish. -/
theorem faureLemieuxF_apply_of_gt (e : ℕ) (p : R[X]) {r c : Fin e} (h : c < r) :
    faureLemieuxF e p r c = 0 := blockTriangular_faureLemieuxF e p h

/-- Every diagonal entry of `faureLemieuxF e p` is $1$. -/
@[simp]
theorem faureLemieuxF_apply_self (e : ℕ) (p : R[X]) (i : Fin e) :
    faureLemieuxF e p i i = 1 := by
  have hmul : (faureLemieuxF e p * faureLemieuxFInv e p) i i = 1 := by
    rw [faureLemieuxF_mul_faureLemieuxFInv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
  · simpa [faureLemieuxFInv_apply_self] using hmul
  · intro k _ hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · rw [faureLemieuxF_apply_of_gt e p hlt, zero_mul]
    · rw [faureLemieuxFInv_apply_of_gt e p hgt, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Shifting a polynomial $p$ by a constant $c_0$ leaves $F_p^{-1}$ unchanged because $F_p^{-1}$
depends only on coefficients of degree $1, \dots, e - 1$. -/
@[simp]
theorem faureLemieuxFInv_shiftedPoly (e : ℕ) (p : R[X]) (c₀ : R) :
    faureLemieuxFInv e (shiftedPoly p c₀) = faureLemieuxFInv e p := by
  ext r c
  simp only [faureLemieuxFInv_apply]
  split_ifs with h1 h2
  · rfl
  · have hpos : 0 < e - ((c : ℕ) - (r : ℕ)) := by have hc := c.2; omega
    rw [coeff_shiftedPoly_of_pos p c₀ hpos]
  · rfl

/-- Shifting a polynomial $p$ by a constant $c_0$ leaves $F_p$ unchanged: $F_{p + c_0} = F_p$. -/
@[simp]
theorem faureLemieuxF_shiftedPoly (e : ℕ) (p : R[X]) (c₀ : R) :
    faureLemieuxF e (shiftedPoly p c₀) = faureLemieuxF e p := by
  rw [faureLemieuxF_def, faureLemieuxFInv_shiftedPoly, ← faureLemieuxF_def]

end FaureLemieuxMatrices

/-! ### 2. Faure–Lemieux Block Sobol' Recurrence -/

section SobolBlock

variable {R : Type*} [CommRing R]

/-- The 0-indexed $(i, j)$-th $e \times e$ block $M_{i, j}$ of the Faure–Lemieux block Sobol'
matrix associated to polynomial $p \in R[X]$ and initialization block $W \in R^{e \times e}$. -/
noncomputable def sobolBlock (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) :
    ℕ → ℕ → Matrix (Fin e) (Fin e) R
  | 0, 0 => W
  | _ + 1, 0 => 0
  | 0, j + 1 => sobolBlock e p W 0 j * faureLemieuxQ e p * faureLemieuxF e p
  | i + 1, j + 1 =>
      (sobolBlock e p W (i + 1) j * faureLemieuxQ e p + sobolBlock e p W i j) *
        faureLemieuxF e p

/-- The $(0, 0)$ block of `sobolBlock e p W` is the initialization matrix `W`. -/
@[grind =]
theorem sobolBlock_zero_zero (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) :
    sobolBlock e p W 0 0 = W := by rfl

/-- Blocks in block-column $0$ strictly below block-row $0$ vanish. -/
@[simp, grind =]
theorem sobolBlock_succ_zero (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (i : ℕ) :
    sobolBlock e p W (i + 1) 0 = 0 := by rfl

/-- Top block-row recurrence for `sobolBlock`: $M_{0, j+1} = M_{0, j} Q_p F_p$. -/
@[simp, grind =]
theorem sobolBlock_zero_succ (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (j : ℕ) :
    sobolBlock e p W 0 (j + 1) =
      sobolBlock e p W 0 j * faureLemieuxQ e p * faureLemieuxF e p := by rfl

/-- General Faure–Lemieux block Sobol' recurrence:
$M_{i+1, j+1} = (M_{i+1, j} Q_p + M_{i, j}) F_p$. -/
@[simp, grind =]
theorem sobolBlock_succ_succ (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (i j : ℕ) :
    sobolBlock e p W (i + 1) (j + 1) =
      (sobolBlock e p W (i + 1) j * faureLemieuxQ e p + sobolBlock e p W i j) *
        faureLemieuxF e p := by rfl

/-- The block Sobol' matrix is block upper-triangular: $M_{i, j} = 0$ for $j < i$. -/
theorem sobolBlock_eq_zero_of_gt (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R)
    {i j : ℕ} (h : j < i) : sobolBlock e p W i j = 0 := by
  induction j generalizing i with
  | zero =>
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    exact sobolBlock_succ_zero e p W i'
  | succ j ih =>
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    have hi' : j < i' := Nat.lt_of_succ_lt_succ h
    rw [sobolBlock_succ_succ, ih (Nat.lt_succ_of_lt hi'), ih hi',
      Matrix.zero_mul, add_zero, Matrix.zero_mul]

/-- The $j$-th diagonal block of `sobolBlock e p W` is $W F_p^j$. -/
@[simp]
theorem sobolBlock_diag (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (j : ℕ) :
    sobolBlock e p W j j = W * (faureLemieuxF e p) ^ j := by
  induction j with
  | zero => rw [sobolBlock_zero_zero, pow_zero, Matrix.mul_one]
  | succ j ih =>
    rw [sobolBlock_succ_succ, sobolBlock_eq_zero_of_gt e p W (Nat.lt_succ_self j),
      Matrix.zero_mul, zero_add, ih, pow_succ, Matrix.mul_assoc]

/-- Left-initialization factorization: initializing with $W$ equals left-multiplying every block
of the identity-initialized Sobol' recurrence by $W$. -/
theorem sobolBlock_eq_mul_one (e : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (i j : ℕ) :
    sobolBlock e p W i j = W * sobolBlock e p 1 i j := by
  induction j generalizing i with
  | zero => cases i <;> simp
  | succ j ih =>
    cases i with
    | zero => rw [sobolBlock_zero_succ, sobolBlock_zero_succ, ih 0]; simp only [Matrix.mul_assoc]
    | succ i =>
      rw [sobolBlock_succ_succ, sobolBlock_succ_succ, ih (i + 1), ih i, Matrix.mul_assoc W,
        ← Matrix.mul_add, Matrix.mul_assoc]

end SobolBlock

/-- Flattening of an infinite block matrix `B : ℕ → ℕ → Matrix (Fin e) (Fin e) R` (with `e ≥ 1`)
to an infinite scalar matrix `ℕ → ℕ → R` via Euclidean division and remainder modulo `e`. -/
def blockToScalar {R : Type*} {e : ℕ} (he : 1 ≤ e)
    (B : ℕ → ℕ → Matrix (Fin e) (Fin e) R) (u v : ℕ) : R :=
  B (u / e) (v / e) ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩

/-- Defining equation for `blockToScalar`. -/
theorem blockToScalar_def {R : Type*} {e : ℕ} (he : 1 ≤ e)
    (B : ℕ → ℕ → Matrix (Fin e) (Fin e) R) :
    blockToScalar he B = fun u v ↦
      B (u / e) (v / e) ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩ := by rfl

/-- Entry formula for `blockToScalar`. -/
@[simp, grind =]
theorem blockToScalar_apply {R : Type*} {e : ℕ} (he : 1 ≤ e)
    (B : ℕ → ℕ → Matrix (Fin e) (Fin e) R) (u v : ℕ) :
    blockToScalar he B u v =
      B (u / e) (v / e) ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩ := by rfl

private lemma add_mul_div_of_lt {e : ℕ} (he : 1 ≤ e) (q : ℕ) {r : ℕ} (hr : r < e) :
    (q * e + r) / e = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt hr, Nat.zero_add]

private lemma add_mul_mod_of_lt {e : ℕ} (q : ℕ) {r : ℕ} (hr : r < e) :
    (q * e + r) % e = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Evaluating `blockToScalar he B` at indices encoded by `finProdEquiv m e` recovers the
corresponding block entry directly. -/
theorem blockToScalar_finProdEquiv {R : Type*} {e : ℕ} (he : 1 ≤ e) (m : ℕ)
    (B : ℕ → ℕ → Matrix (Fin e) (Fin e) R) (p q : Fin m × Fin e) :
    blockToScalar he B (finProdEquiv m e p) (finProdEquiv m e q) =
      B (p.1 : ℕ) (q.1 : ℕ) p.2 q.2 := by
  simp only [blockToScalar_apply, finProdEquiv_apply]
  have hp_div : ((p.1 : ℕ) * e + (p.2 : ℕ)) / e = (p.1 : ℕ) :=
    add_mul_div_of_lt he (p.1 : ℕ) p.2.2
  have hq_div : ((q.1 : ℕ) * e + (q.2 : ℕ)) / e = (q.1 : ℕ) :=
    add_mul_div_of_lt he (q.1 : ℕ) q.2.2
  have hp_mod :
      (⟨((p.1 : ℕ) * e + (p.2 : ℕ)) % e,
        Nat.mod_lt ((p.1 : ℕ) * e + (p.2 : ℕ)) he⟩ : Fin e) = p.2 :=
    Fin.ext (add_mul_mod_of_lt (p.1 : ℕ) p.2.2)
  have hq_mod :
      (⟨((q.1 : ℕ) * e + (q.2 : ℕ)) % e,
        Nat.mod_lt ((q.1 : ℕ) * e + (q.2 : ℕ)) he⟩ : Fin e) = q.2 :=
    Fin.ext (add_mul_mod_of_lt (q.1 : ℕ) q.2.2)
  rw [hp_div, hq_div, hp_mod, hq_mod]

/-- The infinite scalar Sobol' matrix `ℕ → ℕ → R` generated by the Faure–Lemieux block Sobol'
recurrence with block size `e ≥ 1`, polynomial `p`, and initialization matrix `W`. -/
noncomputable def sobolInfinite {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) : ℕ → ℕ → R :=
  blockToScalar he (sobolBlock e p W)

/-- Defining equation for `sobolInfinite`. -/
theorem sobolInfinite_def {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) :
    sobolInfinite he p W = blockToScalar he (sobolBlock e p W) := by rfl

/-- Entry formula for `sobolInfinite`. -/
@[simp, grind =]
theorem sobolInfinite_apply {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (u v : ℕ) :
    sobolInfinite he p W u v =
      sobolBlock e p W (u / e) (v / e) ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩ := by
  rfl

/-- The $m \times m$ top-left truncated Sobol' matrix $M_{[m \times m]}$ generated by the
Faure–Lemieux block Sobol' recurrence, defined via `QMC.subMatrix`. -/
noncomputable def sobolMatrix {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  QMC.subMatrix (sobolInfinite he p W) m

/-- Defining equation for `sobolMatrix`. -/
theorem sobolMatrix_def {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (m : ℕ) :
    sobolMatrix he p W m = QMC.subMatrix (sobolInfinite he p W) m := by rfl

/-- Entry formula for `sobolMatrix`. -/
@[simp, grind =]
theorem sobolMatrix_apply {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) (m : ℕ) (i j : Fin m) :
    sobolMatrix he p W m i j = sobolInfinite he p W (i : ℕ) (j : ℕ) := by
  rw [sobolMatrix_def, QMC.subMatrix_apply]

/-- The top-left $e \times e$ truncation of the block Sobol' matrix recovers the initialization
block `W`. -/
@[simp]
theorem sobolMatrix_eq_init {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) : sobolMatrix he p W e = W := by
  ext u v
  simp only [sobolMatrix_apply, sobolInfinite_apply,
    Nat.div_eq_of_lt u.2, Nat.div_eq_of_lt v.2, sobolBlock_zero_zero]
  have hu : (⟨(u : ℕ) % e, Nat.mod_lt (u : ℕ) he⟩ : Fin e) = u := Fin.ext (Nat.mod_eq_of_lt u.2)
  have hv : (⟨(v : ℕ) % e, Nat.mod_lt (v : ℕ) he⟩ : Fin e) = v := Fin.ext (Nat.mod_eq_of_lt v.2)
  rw [hu, hv]

/-- Entries of `sobolInfinite he p W` strictly below the main block diagonal vanish for any
initialization matrix `W`. -/
theorem sobolInfinite_eq_zero_of_div_gt {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e)
    (p : R[X]) (W : Matrix (Fin e) (Fin e) R) {u v : ℕ} (h : v / e < u / e) :
    sobolInfinite he p W u v = 0 := by
  rw [sobolInfinite_apply, sobolBlock_eq_zero_of_gt e p W h, Matrix.zero_apply]

/-- Any family of block Sobol' infinite generator matrices over `ZMod b` (with `1 < b`) is
non-degenerate in the sense of `QMC.IsDigitalSeqNonDegenerate`. -/
theorem isDigitalSeqNonDegenerate_sobolInfinite {b s e : ℕ} (hb : 1 < b) (he : 1 ≤ e)
    (p : Fin s → (ZMod b)[X]) (W : Fin s → Matrix (Fin e) (Fin e) (ZMod b)) :
    QMC.IsDigitalSeqNonDegenerate b s (fun i ↦ sobolInfinite he (p i) (W i)) := by
  refine QMC.isDigitalSeqNonDegenerate_of_finite_col_support hb fun j r ↦ ?_
  refine ⟨(r / e + 1) * e, fun i hi ↦ ?_⟩
  apply sobolInfinite_eq_zero_of_div_gt he (p j) (W j)
  have hdiv : r / e + 1 ≤ i / e := by
    calc r / e + 1 = ((r / e + 1) * e) / e := (Nat.mul_div_cancel _ he).symm
      _ ≤ i / e := Nat.div_le_div_right hi
  omega

/-! ### 3. Block and Scalar Upper-Triangularity and Unit Determinants -/

section TriangularAndDeterminant

variable {R : Type*} [CommRing R]

/-- On size $m e \times m e$, reindexed by `finProdEquiv m e`, the Sobol' matrix is block
upper-triangular with respect to the block index `Prod.fst : Fin m × Fin e → Fin m`. -/
theorem blockTriangular_sobolMatrix_submatrix_finProdEquiv
    {e : ℕ} (he : 1 ≤ e) (m : ℕ) (p : R[X]) (W : Matrix (Fin e) (Fin e) R) :
    ((sobolMatrix he p W (m * e)).submatrix
      (finProdEquiv m e) (finProdEquiv m e)).BlockTriangular Prod.fst := by
  intro p_idx q_idx hlt
  simp only [Matrix.submatrix_apply, sobolMatrix_apply, sobolInfinite_def,
    blockToScalar_finProdEquiv]
  rw [sobolBlock_eq_zero_of_gt e p W hlt, Matrix.zero_apply]

/-- The determinant of the $m e \times m e$ Sobol' matrix `sobolMatrix he p W (m * e)` is
$(\det W)^m$. -/
@[simp]
theorem det_sobolMatrix_mul {e : ℕ} (he : 1 ≤ e) (m : ℕ) (p : R[X])
    (W : Matrix (Fin e) (Fin e) R) : (sobolMatrix he p W (m * e)).det = W.det ^ m := by
  set M := (sobolMatrix he p W (m * e)).submatrix (finProdEquiv m e) (finProdEquiv m e)
  have hdet_sub : M.det = (sobolMatrix he p W (m * e)).det :=
    Matrix.det_submatrix_equiv_self (finProdEquiv m e) (sobolMatrix he p W (m * e))
  have htri : M.BlockTriangular Prod.fst :=
    blockTriangular_sobolMatrix_submatrix_finProdEquiv he m p W
  rw [← hdet_sub, htri.det]
  have hblock : ∀ k : Fin m, (Matrix.toSquareBlock M Prod.fst k).det = W.det := by
    intro k
    let e_k : {a : Fin m × Fin e // Prod.fst a = k} ≃ Fin e :=
      { toFun := fun a ↦ a.1.2
        invFun := fun r ↦ ⟨(k, r), rfl⟩
        left_inv := fun ⟨⟨k', r⟩, hk'⟩ ↦ by subst hk'; rfl
        right_inv := fun _ ↦ rfl }
    have hsub_eq :
        (Matrix.toSquareBlock M Prod.fst k).submatrix e_k.symm e_k.symm =
          sobolBlock e p W (k : ℕ) (k : ℕ) := by
      ext r c
      simp only [e_k, M, Matrix.submatrix_apply, Matrix.toSquareBlock_def, sobolMatrix_apply,
        sobolInfinite_def, blockToScalar_finProdEquiv]
      rfl
    have hdet_ek := Matrix.det_submatrix_equiv_self e_k.symm (Matrix.toSquareBlock M Prod.fst k)
    rw [← hdet_ek, hsub_eq, sobolBlock_diag, Matrix.det_mul, Matrix.det_pow,
      det_faureLemieuxF, one_pow, mul_one]
  have himg : Finset.image Prod.fst (Finset.univ : Finset (Fin m × Fin e)) = Finset.univ := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(k, ⟨0, he⟩), rfl⟩
  simp only [himg, hblock, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Whenever `IsUnit W.det`, the $m e \times m e$ Sobol' matrix has unit determinant. -/
theorem isUnit_det_sobolMatrix_mul {e : ℕ} (he : 1 ≤ e) (m : ℕ) (p : R[X])
    {W : Matrix (Fin e) (Fin e) R} (hW : IsUnit W.det) :
    IsUnit (sobolMatrix he p W (m * e)).det := by
  rw [det_sobolMatrix_mul]; exact hW.pow m

private lemma blockTriangular_pow {e : ℕ} {A : Matrix (Fin e) (Fin e) R}
    (hA : A.BlockTriangular id) (k : ℕ) : (A ^ k).BlockTriangular id := by
  induction k with
  | zero => exact blockTriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul hA

private lemma upperTriangular_mul_apply_self {e : ℕ} {A B : Matrix (Fin e) (Fin e) R}
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : Fin e) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · rw [hA hlt, zero_mul]
    · rw [hB hgt, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private lemma faureLemieuxF_pow_apply_self (e : ℕ) (p : R[X]) (k : ℕ) (i : Fin e) :
    ((faureLemieuxF e p) ^ k) i i = 1 := by
  induction k with
  | zero => exact Matrix.one_apply_eq i
  | succ k ih =>
    rw [pow_succ, upperTriangular_mul_apply_self
      (blockTriangular_pow (blockTriangular_faureLemieuxF e p) k)
      (blockTriangular_faureLemieuxF e p) i, ih, faureLemieuxF_apply_self, mul_one]

/-- When `W` is upper-triangular, the infinite flattened Sobol' matrix `sobolInfinite he p W`
is scalar upper-triangular: entries strictly below the main diagonal vanish. -/
theorem sobolInfinite_eq_zero_of_gt {e : ℕ} (he : 1 ≤ e) (p : R[X])
    {W : Matrix (Fin e) (Fin e) R} (hW_tri : W.BlockTriangular id) {u v : ℕ} (h : v < u) :
    sobolInfinite he p W u v = 0 := by
  simp only [sobolInfinite_apply]
  have hdiv_le : v / e ≤ u / e := Nat.div_le_div_right (le_of_lt h)
  rcases eq_or_lt_of_le hdiv_le with hdiv_eq | hdiv_lt
  · have hmod_lt : v % e < u % e := by
      have hu := Nat.div_add_mod u e; have hv := Nat.div_add_mod v e; rw [hdiv_eq] at hv; omega
    rw [← hdiv_eq, sobolBlock_diag]
    have htri : (W * (faureLemieuxF e p) ^ (v / e)).BlockTriangular id :=
      hW_tri.mul (blockTriangular_pow (blockTriangular_faureLemieuxF e p) (v / e))
    exact htri (Fin.mk_lt_mk.mpr hmod_lt)
  · rw [sobolBlock_eq_zero_of_gt e p W hdiv_lt, Matrix.zero_apply]

/-- When `W` is upper-triangular, the $u$-th diagonal entry of `sobolInfinite he p W` equals the
$(u \bmod e)$-th diagonal entry of `W`. -/
theorem sobolInfinite_diag_of_blockTriangular {e : ℕ} (he : 1 ≤ e) (p : R[X])
    {W : Matrix (Fin e) (Fin e) R} (hW_tri : W.BlockTriangular id) (u : ℕ) :
    sobolInfinite he p W u u = W ⟨u % e, Nat.mod_lt u he⟩ ⟨u % e, Nat.mod_lt u he⟩ := by
  simp only [sobolInfinite_apply, sobolBlock_diag]
  rw [upperTriangular_mul_apply_self hW_tri
    (blockTriangular_pow (blockTriangular_faureLemieuxF e p) (u / e)),
    faureLemieuxF_pow_apply_self, mul_one]

/-- When `W` is upper-triangular, every $m \times m$ top-left truncation `sobolMatrix he p W m`
is upper-triangular. -/
theorem blockTriangular_sobolMatrix {e : ℕ} (he : 1 ≤ e) (m : ℕ) (p : R[X])
    {W : Matrix (Fin e) (Fin e) R} (hW_tri : W.BlockTriangular id) :
    (sobolMatrix he p W m).BlockTriangular id :=
  fun _ _ hij ↦ sobolInfinite_eq_zero_of_gt he p hW_tri hij

/-- When `W` is upper-triangular and `IsUnit W.det`, every $m \times m$ top-left truncation
`sobolMatrix he p W m` has unit determinant. -/
theorem isUnit_det_sobolMatrix_of_blockTriangular {e : ℕ} (he : 1 ≤ e) (m : ℕ) (p : R[X])
    {W : Matrix (Fin e) (Fin e) R} (hW_tri : W.BlockTriangular id) (hW : IsUnit W.det) :
    IsUnit (sobolMatrix he p W m).det := by
  have hW_diag : ∀ r : Fin e, IsUnit (W r r) :=
    IsUnit.prod_univ_iff.mp (Matrix.det_of_isUpperTriangular hW_tri ▸ hW)
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_sobolMatrix he m p hW_tri),
    IsUnit.prod_univ_iff]
  intro i
  rw [sobolMatrix_apply, sobolInfinite_diag_of_blockTriangular he p hW_tri]
  exact hW_diag _

/-- Every $m \times m$ top-left truncation of the identity-initialized Sobol' matrix has unit
determinant. -/
@[simp]
theorem isUnit_det_sobolMatrix_one {e : ℕ} (he : 1 ≤ e) (m : ℕ) (p : R[X]) :
    IsUnit (sobolMatrix he p 1 m).det :=
  isUnit_det_sobolMatrix_of_blockTriangular he m p blockTriangular_one
    (by rw [Matrix.det_one]; exact isUnit_one)

end TriangularAndDeterminant

end Papers.arxiv_2607_15141

end
