module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import Papers.arxiv_2602_12710.MatrixAutoregression
public import Papers.arxiv_2602_12710.Rearrangement

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Multi-Term Matrix Autoregression Factor Matrices, Parameter Counts, and QR Identifiability

This module formalizes the factor-matrix and parameter-counting identifiability theory of
multi-term matrix autoregressive models $\mathrm{MAR}_j(p)$ via the Van Loan–Pitsianis
rearrangement operator, together with QR factor identifiability conditions, proved under standard
Lean axioms. (SVD factor identifiability and blockwise Kronecker term bounds are formalized in
`Papers.arxiv_2602_12710.SVDIdentifiability` and
`Papers.arxiv_2602_12710.BlockKroneckerBounds`.)

## Main declarations

- `Papers.arxiv_2602_12710.marFactorA`, `Papers.arxiv_2602_12710.marFactorB`,
  `Papers.arxiv_2602_12710.marUnfactorA`, `Papers.arxiv_2602_12710.marUnfactorB`: stacked
  factor matrices $\mathcal{A} = [\mathrm{vec}(A_1), \dots, \mathrm{vec}(A_J)]$ and
  $\mathcal{B} = [\mathrm{vec}(B_1), \dots, \mathrm{vec}(B_J)]$ and inverse extraction maps.
- `Papers.arxiv_2602_12710.kroneckerRearrange_marLagMatrix_eq_sum_vecMulVec`,
  `Papers.arxiv_2602_12710.kroneckerRearrange_marLagMatrix_eq_marFactor_mul_transpose`,
  `Papers.arxiv_2602_12710.kronecker_fin_two_block_entries`,
  `Papers.arxiv_2602_12710.kroneckerRearrange_kronecker_fin_two_matrix`: rearrangement identities
  for `marLagMatrix` and explicit $M = N = 2$ four-by-four Kronecker and rearrangement formulas.
- `Papers.arxiv_2602_12710.mar_identifiable_param_count`,
  `Papers.arxiv_2602_12710.var_sub_mar_param_count_int`,
  `Papers.arxiv_2602_12710.mar_param_count_lt_var_iff`,
  `Papers.arxiv_2602_12710.mar_param_count_eq_var_iff`: exact Stiefel plus upper-trapezoidal
  parameter count, $(M^2 - J)(N^2 - J)$ factorization, and strict restriction criterion.
- `Papers.arxiv_2602_12710.IsQRIdentified`, `Papers.arxiv_2602_12710.IsQRIdentifiedFin`,
  `Papers.arxiv_2602_12710.qr_factors_unique`, `Papers.arxiv_2602_12710.qr_factors_fin_unique`,
  `Papers.arxiv_2602_12710.existsUnique_qr_factors_of_leadingCols_linIndep`,
  `Papers.arxiv_2602_12710.exists_cpqr_factors_of_rank_eq`: QR identifiability, unconditional
  uniqueness, unpivoted existence and uniqueness, and unconditional CPQR factorization.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{sec:Intro}`, line 218) and Section 3 (`\label{sec:MArJP}`, lines 354–356):
  `mar_identifiable_param_count`, `var_sub_mar_param_count_int`,
  `mar_param_count_le_var_param_count`, `mar_param_count_lt_var_iff`, `mar_param_count_eq_var_iff`.
- Section 3 (`\label{sec:MArJP}`, Tool 1, lines 314–356): `marFactorA`, `marFactorB`,
  `kroneckerRearrange_marLagMatrix_eq_sum_vecMulVec`,
  `kroneckerRearrange_marLagMatrix_eq_marFactor_mul_transpose`, `kronecker_fin_two_block_entries`,
  `kroneckerRearrange_kronecker_fin_two_matrix` (note that in line 331 of `main.tex`, the display
  for $B \otimes A$ writes $a_{12}, a_{11}, a_{12}$ in place of $a_{22}, a_{21}, a_{22}$ in the
  second row of $B \otimes A$, whereas the rearranged matrix $\mathcal{R}(B \otimes A)$ on lines
  335–341 is exact), `IsQRIdentified`, `IsQRIdentifiedFin`, `qr_factors_unique`,
  `existsUnique_qr_factors_of_leadingCols_linIndep`, and `exists_cpqr_factors_of_rank_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2602_12710

/-! ### 1. Tool 1: Factor Matrices and Rearrangement of $\mathrm{MAR}_j(p)$ Lag Matrices -/

section FactorMatrices

variable {m n R : Type*} {J : ℕ}

/-- Stacked left factor matrix $\mathcal{A} = [\mathrm{vec}(A_1), \dots, \mathrm{vec}(A_J)] \in
R^{(m \times m) \times \mathrm{Fin}\,J}$ whose $j$-th column is `(A j).vec`. -/
def marFactorA (A : Fin J → Matrix m m R) : Matrix (m × m) (Fin J) R :=
  Matrix.of fun p j ↦ (A j).vec p

/-- Definitional expansion of `marFactorA`. -/
theorem marFactorA_def (A : Fin J → Matrix m m R) :
    marFactorA A = Matrix.of fun p j ↦ (A j).vec p := rfl

/-- Entrywise evaluation of `marFactorA`. -/
@[simp, grind =]
theorem marFactorA_apply (A : Fin J → Matrix m m R) (p : m × m) (j : Fin J) :
    marFactorA A p j = (A j).vec p := rfl

/-- Stacked right factor matrix $\mathcal{B} = [\mathrm{vec}(B_1), \dots, \mathrm{vec}(B_J)] \in
R^{(n \times n) \times \mathrm{Fin}\,J}$ whose $j$-th column is `(B j).vec`. -/
def marFactorB (B : Fin J → Matrix n n R) : Matrix (n × n) (Fin J) R :=
  Matrix.of fun q j ↦ (B j).vec q

/-- Definitional expansion of `marFactorB`. -/
theorem marFactorB_def (B : Fin J → Matrix n n R) :
    marFactorB B = Matrix.of fun q j ↦ (B j).vec q := rfl

/-- Entrywise evaluation of `marFactorB`. -/
@[simp, grind =]
theorem marFactorB_apply (B : Fin J → Matrix n n R) (q : n × n) (j : Fin J) :
    marFactorB B q j = (B j).vec q := rfl

/-- Inverse extraction recovering `Fin J → Matrix m m R` from a stacked factor matrix `𝒜`. -/
def marUnfactorA (𝒜 : Matrix (m × m) (Fin J) R) : Fin J → Matrix m m R :=
  fun j ↦ Matrix.of fun r c ↦ 𝒜 (c, r) j

/-- Definitional expansion of `marUnfactorA`. -/
theorem marUnfactorA_def (𝒜 : Matrix (m × m) (Fin J) R) :
    marUnfactorA 𝒜 = fun j ↦ Matrix.of fun r c ↦ 𝒜 (c, r) j := rfl

/-- Entrywise evaluation of `marUnfactorA`. -/
@[simp, grind =]
theorem marUnfactorA_apply (𝒜 : Matrix (m × m) (Fin J) R) (j : Fin J) (r c : m) :
    marUnfactorA 𝒜 j r c = 𝒜 (c, r) j := rfl

/-- Inverse extraction recovering `Fin J → Matrix n n R` from a stacked factor matrix `ℬ`. -/
def marUnfactorB (ℬ : Matrix (n × n) (Fin J) R) : Fin J → Matrix n n R :=
  fun j ↦ Matrix.of fun r c ↦ ℬ (c, r) j

/-- Definitional expansion of `marUnfactorB`. -/
theorem marUnfactorB_def (ℬ : Matrix (n × n) (Fin J) R) :
    marUnfactorB ℬ = fun j ↦ Matrix.of fun r c ↦ ℬ (c, r) j := rfl

/-- Entrywise evaluation of `marUnfactorB`. -/
@[simp, grind =]
theorem marUnfactorB_apply (ℬ : Matrix (n × n) (Fin J) R) (j : Fin J) (r c : n) :
    marUnfactorB ℬ j r c = ℬ (c, r) j := rfl

@[simp, grind =] theorem marUnfactorA_marFactorA (A : Fin J → Matrix m m R) :
    marUnfactorA (marFactorA A) = A := by ext j r c; rfl

@[simp, grind =] theorem marFactorA_marUnfactorA (𝒜 : Matrix (m × m) (Fin J) R) :
    marFactorA (marUnfactorA 𝒜) = 𝒜 := by ext ⟨c, r⟩ j; rfl

@[simp, grind =] theorem marUnfactorB_marFactorB (B : Fin J → Matrix n n R) :
    marUnfactorB (marFactorB B) = B := by ext j r c; rfl

@[simp, grind =] theorem marFactorB_marUnfactorB (ℬ : Matrix (n × n) (Fin J) R) :
    marFactorB (marUnfactorB ℬ) = ℬ := by ext ⟨c, r⟩ j; rfl

@[simp, grind =] theorem vec_marUnfactorA (𝒜 : Matrix (m × m) (Fin J) R) (j : Fin J) :
    (marUnfactorA 𝒜 j).vec = fun p ↦ 𝒜 p j := by ext ⟨c, r⟩; rfl

@[simp, grind =] theorem vec_marUnfactorB (ℬ : Matrix (n × n) (Fin J) R) (j : Fin J) :
    (marUnfactorB ℬ j).vec = fun q ↦ ℬ q j := by ext ⟨c, r⟩; rfl

/-- Rearranging a finite sum of Kronecker products yields `marFactorA A * (marFactorB B)ᵀ`. -/
theorem kroneckerRearrange_sum_eq_marFactor_mul_transpose [CommSemiring R]
    (A : Fin J → Matrix m m R) (B : Fin J → Matrix n n R) :
    Matrix.kroneckerRearrange R n m n m (∑ j : Fin J, B j ⊗ₖ A j) =
      marFactorA A * (marFactorB B)ᵀ :=
  kroneckerRearrange_sum_kronecker_eq_mul_transpose B A

/-- Inverse rearrangement of `𝒜 * ℬᵀ` reconstructs the Kronecker sum of `marUnfactorB ℬ j ⊗ₖ
marUnfactorA 𝒜 j`. -/
theorem kroneckerUnrearrange_mul_transpose_eq_sum_kronecker [CommSemiring R]
    (𝒜 : Matrix (m × m) (Fin J) R) (ℬ : Matrix (n × n) (Fin J) R) :
    (Matrix.kroneckerRearrange R n m n m).symm (𝒜 * ℬᵀ) =
      ∑ j : Fin J, marUnfactorB ℬ j ⊗ₖ marUnfactorA 𝒜 j := by
  apply (Matrix.kroneckerRearrange R n m n m).injective
  rw [LinearEquiv.apply_symm_apply, kroneckerRearrange_sum_eq_marFactor_mul_transpose,
    marFactorA_marUnfactorA, marFactorB_marUnfactorB]

/-- Rearranging the $r$-th lag matrix `marLagMatrix A B r` yields the sum of outer products
$\sum_{j=1}^{J_r} \mathrm{vec}(A_{r,j}) \mathrm{vec}(B_{r,j})'$. -/
theorem kroneckerRearrange_marLagMatrix_eq_sum_vecMulVec [CommSemiring R] {p : ℕ}
    {J : Fin p → ℕ} (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p) :
    Matrix.kroneckerRearrange R n m n m (marLagMatrix A B r) =
      ∑ j : Fin (J r), vecMulVec (A r j).vec (B r j).vec := by
  rw [marLagMatrix_def, kroneckerRearrange_sum_kronecker]

/-- Factor-matrix representation of the rearranged $\mathrm{MAR}_j(p)$ lag matrix:
$\mathcal{R}(\mathcal{A}_{r+1}) = \mathcal{A}_r \mathcal{B}_r'$. -/
theorem kroneckerRearrange_marLagMatrix_eq_marFactor_mul_transpose [CommSemiring R] {p : ℕ}
    {J : Fin p → ℕ} (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p) :
    Matrix.kroneckerRearrange R n m n m (marLagMatrix A B r) =
      marFactorA (A r) * (marFactorB (B r))ᵀ := by
  rw [marLagMatrix_def, kroneckerRearrange_sum_eq_marFactor_mul_transpose]

/-- Selector-matrix identity for `marLagMatrix`: multiplying `(marLagMatrix A B r).vec` by
`kroneckerRearrangeSelector` yields `(marFactorA (A r) * (marFactorB (B r))ᵀ).vec`. -/
theorem kroneckerRearrangeSelector_mulVec_vec_marLagMatrix [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R] {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p) :
    kroneckerRearrangeSelector R n m n m *ᵥ (marLagMatrix A B r).vec =
      (marFactorA (A r) * (marFactorB (B r))ᵀ).vec := by
  rw [kroneckerRearrangeSelector_mulVec_vec,
    kroneckerRearrange_marLagMatrix_eq_marFactor_mul_transpose]

/-- Explicit $M = N = 2$ `4 × 4` Kronecker product matrix formula on `Fin 4` via `finProdFinEquiv`,
displaying all sixteen entries of $B \otimes A$ with exact second-row entries
$a_{21} b_{11}, a_{22} b_{11}, a_{21} b_{12}, a_{22} b_{12}$. -/
theorem kronecker_fin_two_block_entries [CommMagma R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (B ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv =
      !![A 0 0 * B 0 0, A 0 1 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 1;
         A 1 0 * B 0 0, A 1 1 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 1;
         A 0 0 * B 1 0, A 0 1 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 1;
         A 1 0 * B 1 0, A 1 1 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 1] := by
  ext r c
  obtain ⟨⟨i₁, v₁⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨i₂, v₂⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.kronecker_apply, mul_comm]
  fin_cases i₁ <;> fin_cases v₁ <;> fin_cases i₂ <;> fin_cases v₂ <;> rfl

/-- Explicit $M = N = 2$ `4 × 4` rearranged matrix formula for $\mathcal{R}(B \otimes A)$ on `Fin 4`
via `finProdFinEquiv`. -/
theorem kroneckerRearrange_kronecker_fin_two_matrix [CommSemiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.kroneckerRearrange R (Fin 2) (Fin 2) (Fin 2) (Fin 2) (B ⊗ₖ A)).reindex
        finProdFinEquiv finProdFinEquiv =
      !![A 0 0 * B 0 0, A 0 0 * B 1 0, A 0 0 * B 0 1, A 0 0 * B 1 1;
         A 1 0 * B 0 0, A 1 0 * B 1 0, A 1 0 * B 0 1, A 1 0 * B 1 1;
         A 0 1 * B 0 0, A 0 1 * B 1 0, A 0 1 * B 0 1, A 0 1 * B 1 1;
         A 1 1 * B 0 0, A 1 1 * B 1 0, A 1 1 * B 0 1, A 1 1 * B 1 1] := by
  rw [reindex_kroneckerRearrange_kronecker_fin_two]
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

end FactorMatrices

/-! ### 2. Parameter Counting and Restriction Characterization -/

section ParameterCounting

private lemma even_mul_succ (J : ℕ) : 2 ∣ J * (J + 1) := by
  rcases Nat.even_or_odd J with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma even_mul_pred (J : ℕ) : 2 ∣ J * (J - 1) := by
  cases J with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact even_mul_succ k

/-- Exact identifiability parameter count: an $M^2 \times J$ orthonormal factor matrix $\mathcal{A}$
($M^2 J - J(J+1)/2$ free parameters) and a $J \times N^2$ positive upper-trapezoidal factor matrix
$\mathcal{B}'$ ($N^2 J - J(J-1)/2$ free parameters) together have $(M^2 + N^2) J - J^2$ free
parameters whenever $J \le M^2$ and $J \le N^2$. -/
theorem mar_identifiable_param_count {M N J : ℕ} (hJM : J ≤ M ^ 2) (hJN : J ≤ N ^ 2) :
    (M ^ 2 * J - J * (J + 1) / 2) + (N ^ 2 * J - J * (J - 1) / 2) =
      (M ^ 2 + N ^ 2) * J - J ^ 2 := by
  obtain ⟨a, ha⟩ := even_mul_succ J
  obtain ⟨b, hb⟩ := even_mul_pred J
  have ha_le : a ≤ M ^ 2 * J := by
    cases M with
    | zero => have hJ0 : J = 0 := by { omega }; subst hJ0; simp at ha; omega
    | succ m =>
        have hm : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
        have : 2 * a ≤ 2 * ((m + 1) ^ 2 * J) := by nlinarith
        omega
  have hb_le : b ≤ N ^ 2 * J := by
    cases J with
    | zero => simp at hb; omega
    | succ k =>
        rw [Nat.add_sub_cancel] at hb
        have : 2 * b ≤ 2 * (N ^ 2 * (k + 1)) := by nlinarith
        omega
  have hab : 2 * (a + b) = 2 * J ^ 2 := by
    cases J with | zero => simp at ha hb; omega | succ k => rw [Nat.add_sub_cancel] at hb; linarith
  rw [ha, hb, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  have hadd : (M ^ 2 + N ^ 2) * J = M ^ 2 * J + N ^ 2 * J := Nat.add_mul _ _ _
  omega

/-- Exact integer polynomial identity for the degree-of-freedom reduction of $\mathrm{MAR}_j$
relative to an unrestricted $MN$-dimensional $\mathrm{VAR}$ lag matrix:
$(MN)^2 - ((M^2 + N^2) J - J^2) = (M^2 - J)(N^2 - J)$. -/
theorem var_sub_mar_param_count_int (M N J : ℤ) :
    (M * N) ^ 2 - ((M ^ 2 + N ^ 2) * J - J ^ 2) = (M ^ 2 - J) * (N ^ 2 - J) := by
  ring

private lemma min_sq_eq (M N : ℕ) : (min M N) ^ 2 = min (M ^ 2) (N ^ 2) := by
  rcases le_total M N with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_left h 2)]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_left h 2)]

/-- For $J \le (\min(M, N))^2$, the $\mathrm{MAR}_j$ parameter count equals $(MN)^2$ if and only if
$J = (\min(M, N))^2$. -/
theorem mar_param_count_eq_var_iff {M N J : ℕ} (hJ : J ≤ (min M N) ^ 2) :
    (M ^ 2 + N ^ 2) * J - J ^ 2 = (M * N) ^ 2 ↔ J = (min M N) ^ 2 := by
  have hJM : J ≤ M ^ 2 := hJ.trans (Nat.pow_le_pow_left (min_le_left M N) 2)
  have hJN : J ≤ N ^ 2 := hJ.trans (Nat.pow_le_pow_left (min_le_right M N) 2)
  have hJsq : J ^ 2 ≤ (M ^ 2 + N ^ 2) * J :=
    calc J ^ 2 = J * J := sq J
      _ ≤ (M ^ 2 + N ^ 2) * J := Nat.mul_le_mul_right J (hJM.trans (Nat.le_add_right _ _))
  refine ⟨fun heq ↦ ?_, fun hJeq ↦ ?_⟩
  · have hz : ((M : ℤ) * (N : ℤ)) ^ 2 -
        (((M : ℤ) ^ 2 + (N : ℤ) ^ 2) * (J : ℤ) - (J : ℤ) ^ 2) = 0 := by
      zify [hJsq] at heq; linarith
    rw [var_sub_mar_param_count_int] at hz
    rw [min_sq_eq] at hJ ⊢
    rcases mul_eq_zero.mp hz with hM0 | hN0
    · have hJM_eq : M ^ 2 = J := by exact_mod_cast sub_eq_zero.mp hM0
      exact le_antisymm hJ ((min_le_left _ _).trans_eq hJM_eq)
    · have hJN_eq : N ^ 2 = J := by exact_mod_cast sub_eq_zero.mp hN0
      exact le_antisymm hJ ((min_le_right _ _).trans_eq hJN_eq)
  · subst hJeq
    rcases le_total M N with h | h
    · rw [min_eq_left h]
      have hsub : (M ^ 2) ^ 2 ≤ (M ^ 2 + N ^ 2) * M ^ 2 := by nlinarith
      zify [hsub]; ring
    · rw [min_eq_right h]
      have hsub : (N ^ 2) ^ 2 ≤ (M ^ 2 + N ^ 2) * N ^ 2 := by nlinarith
      zify [hsub]; ring

/-- For $J \le (\min(M, N))^2$, the $\mathrm{MAR}_j$ model imposes a strict parameter restriction
$(M^2 + N^2) J - J^2 < (MN)^2$ if and only if $J < (\min(M, N))^2$. -/
theorem mar_param_count_lt_var_iff {M N J : ℕ} (hJ : J ≤ (min M N) ^ 2) :
    (M ^ 2 + N ^ 2) * J - J ^ 2 < (M * N) ^ 2 ↔ J < (min M N) ^ 2 := by
  have hle := mar_param_count_le_var_param_count hJ
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  exact and_congr (iff_of_true hle hJ) (not_congr (mar_param_count_eq_var_iff hJ))

end ParameterCounting

/-! ### 3. QR Identifiability of $\mathrm{MAR}_j(p)$ Factor Matrices -/

section QRIdentifiability

/-- Coordinate-general QR identifiability predicate with respect to a leading-column map
`e : Fin J → n × n`: `𝒜` has orthonormal columns (`𝒜ᵀ * 𝒜 = 1`) and the `J × J` submatrix
`ℬᵀ.submatrix id e` is upper triangular with strictly positive diagonal. -/
def IsQRIdentified {m n : Type*} [Fintype m] {J : ℕ}
    (e : Fin J → n × n) (𝒜 : Matrix (m × m) (Fin J) ℝ) (ℬ : Matrix (n × n) (Fin J) ℝ) : Prop :=
  𝒜ᵀ * 𝒜 = 1 ∧ (ℬᵀ.submatrix id e).IsUpperTriangular ∧ ∀ j : Fin J, 0 < ℬᵀ j (e j)

/-- Definitional expansion of `IsQRIdentified`. -/
theorem isQRIdentified_def {m n : Type*} [Fintype m] {J : ℕ}
    (e : Fin J → n × n) (𝒜 : Matrix (m × m) (Fin J) ℝ) (ℬ : Matrix (n × n) (Fin J) ℝ) :
    IsQRIdentified e 𝒜 ℬ =
      (𝒜ᵀ * 𝒜 = 1 ∧ (ℬᵀ.submatrix id e).IsUpperTriangular ∧ ∀ j : Fin J, 0 < ℬᵀ j (e j)) := rfl

/-- Logical characterization of `IsQRIdentified`. -/
@[simp, grind =] theorem isQRIdentified_iff {m n : Type*} [Fintype m] {J : ℕ}
    {e : Fin J → n × n} {𝒜 : Matrix (m × m) (Fin J) ℝ} {ℬ : Matrix (n × n) (Fin J) ℝ} :
    IsQRIdentified e 𝒜 ℬ ↔
      𝒜ᵀ * 𝒜 = 1 ∧ (ℬᵀ.submatrix id e).IsUpperTriangular ∧ ∀ j : Fin J, 0 < ℬᵀ j (e j) := Iff.rfl

/-- Canonical `Fin M` / `Fin N` QR identifiability predicate (`J ≤ N * N`): `𝒜` has orthonormal
columns and `ℬᵀ` reindexed along `finProdFinEquiv : Fin N × Fin N ≃ Fin (N * N)` is upper
trapezoidal with strictly positive diagonal. -/
def IsQRIdentifiedFin {M N J : ℕ} (hJN : J ≤ N * N)
    (𝒜 : Matrix (Fin M × Fin M) (Fin J) ℝ) (ℬ : Matrix (Fin N × Fin N) (Fin J) ℝ) : Prop :=
  𝒜ᵀ * 𝒜 = 1 ∧
    (ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv).IsUpperTrapezoidal ∧
    ∀ j : Fin J, 0 < (ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv) j (Fin.castLE hJN j)

/-- Definitional expansion of `IsQRIdentifiedFin`. -/
theorem isQRIdentifiedFin_def {M N J : ℕ} (hJN : J ≤ N * N)
    (𝒜 : Matrix (Fin M × Fin M) (Fin J) ℝ) (ℬ : Matrix (Fin N × Fin N) (Fin J) ℝ) :
    IsQRIdentifiedFin hJN 𝒜 ℬ =
      (𝒜ᵀ * 𝒜 = 1 ∧
        (ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv).IsUpperTrapezoidal ∧
        ∀ j : Fin J, 0 < (ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv) j (Fin.castLE hJN j)) :=
  rfl

/-- Logical characterization of `IsQRIdentifiedFin`. -/
@[simp, grind =] theorem isQRIdentifiedFin_iff {M N J : ℕ} {hJN : J ≤ N * N}
    {𝒜 : Matrix (Fin M × Fin M) (Fin J) ℝ} {ℬ : Matrix (Fin N × Fin N) (Fin J) ℝ} :
    IsQRIdentifiedFin hJN 𝒜 ℬ ↔
      𝒜ᵀ * 𝒜 = 1 ∧
        (ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv).IsUpperTrapezoidal ∧
        ∀ j : Fin J, 0 < (ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv) j (Fin.castLE hJN j) :=
  Iff.rfl

/-- `IsQRIdentifiedFin` coincides with `IsQRIdentified` along
`fun j ↦ finProdFinEquiv.symm (Fin.castLE hJN j)`. -/
theorem isQRIdentifiedFin_iff_isQRIdentified {M N J : ℕ} (hJN : J ≤ N * N)
    (𝒜 : Matrix (Fin M × Fin M) (Fin J) ℝ) (ℬ : Matrix (Fin N × Fin N) (Fin J) ℝ) :
    IsQRIdentifiedFin hJN 𝒜 ℬ ↔
      IsQRIdentified (fun j ↦ finProdFinEquiv.symm (Fin.castLE hJN j)) 𝒜 ℬ := by
  rw [isQRIdentifiedFin_iff, isQRIdentified_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (forall_congr' fun j ↦ Iff.rfl)
  rw [Matrix.isUpperTrapezoidal_iff]
  refine ⟨fun h i j hij ↦ h i (Fin.castLE hJN j) hij, fun h i k hki ↦ ?_⟩
  have hkJ : (k : ℕ) < J := lt_trans hki i.isLt
  have hk_eq : Fin.castLE hJN ⟨k.1, hkJ⟩ = k := Fin.ext rfl
  have htri : ℬᵀ i (finProdFinEquiv.symm (Fin.castLE hJN ⟨k.1, hkJ⟩)) = 0 := @h i ⟨k.1, hkJ⟩ hki
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, ← hk_eq]
  exact htri

/-- Unconditional uniqueness of QR-identified factors: if `𝒜₁ * ℬ₁ᵀ = 𝒜₂ * ℬ₂ᵀ` and both pairs
satisfy `IsQRIdentified e`, then `𝒜₁ = 𝒜₂` and `ℬ₁ = ℬ₂`. -/
theorem qr_factors_unique {m n : Type*} [Fintype m] {J : ℕ}
    (e : Fin J → n × n)
    {𝒜₁ 𝒜₂ : Matrix (m × m) (Fin J) ℝ} {ℬ₁ ℬ₂ : Matrix (n × n) (Fin J) ℝ}
    (h₁ : IsQRIdentified e 𝒜₁ ℬ₁) (h₂ : IsQRIdentified e 𝒜₂ ℬ₂)
    (hprod : 𝒜₁ * ℬ₁ᵀ = 𝒜₂ * ℬ₂ᵀ) :
    𝒜₁ = 𝒜₂ ∧ ℬ₁ = ℬ₂ := by
  obtain ⟨hA₁, hR₁_tri, hR₁_pos⟩ := h₁
  obtain ⟨hA₂, hR₂_tri, hR₂_pos⟩ := h₂
  let R₁ : Matrix (Fin J) (Fin J) ℝ := ℬ₁ᵀ.submatrix id e
  let R₂ : Matrix (Fin J) (Fin J) ℝ := ℬ₂ᵀ.submatrix id e
  have hcol : 𝒜₁ * R₁ = 𝒜₂ * R₂ := by
    ext p j; simpa [R₁, R₂, Matrix.mul_apply] using congr_fun (congr_fun hprod p) (e j)
  have hgram : R₁ᵀ * (R₁ᵀ)ᵀ = R₂ᵀ * (R₂ᵀ)ᵀ := by
    have h₁g : (𝒜₁ * R₁)ᵀ * (𝒜₁ * R₁) = R₁ᵀ * R₁ := by
      calc (𝒜₁ * R₁)ᵀ * (𝒜₁ * R₁) = R₁ᵀ * (𝒜₁ᵀ * 𝒜₁) * R₁ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = R₁ᵀ * R₁ := by rw [hA₁, Matrix.mul_one]
    have h₂g : (𝒜₂ * R₂)ᵀ * (𝒜₂ * R₂) = R₂ᵀ * R₂ := by
      calc (𝒜₂ * R₂)ᵀ * (𝒜₂ * R₂) = R₂ᵀ * (𝒜₂ᵀ * 𝒜₂) * R₂ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = R₂ᵀ * R₂ := by rw [hA₂, Matrix.mul_one]
    simpa only [Matrix.transpose_transpose] using h₁g.symm.trans (by rw [hcol, h₂g])
  have hL_eq : R₁ᵀ = R₂ᵀ :=
    Matrix.IsLowerTriangular.eq_of_mul_transpose_self_eq (fun _ _ hij ↦ hR₁_tri hij)
      (fun _ _ hij ↦ hR₂_tri hij) hR₁_pos hR₂_pos hgram
  have hR_eq : R₁ = R₂ := by
    rw [← Matrix.transpose_transpose R₁, hL_eq, Matrix.transpose_transpose]
  have hR₁_det : IsUnit R₁.det := by
    rw [Matrix.det_of_isUpperTriangular hR₁_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR₁_pos j).ne'
  have hA_eq : 𝒜₁ = 𝒜₂ := by
    calc 𝒜₁ = (𝒜₁ * R₁) * R₁⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R₁ hR₁_det, Matrix.mul_one]
      _ = (𝒜₂ * R₁) * R₁⁻¹ := by rw [hcol, hR_eq]
      _ = 𝒜₂ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R₁ hR₁_det, Matrix.mul_one]
  have hBt_eq : ℬ₁ᵀ = ℬ₂ᵀ := by
    calc ℬ₁ᵀ = 𝒜₁ᵀ * (𝒜₁ * ℬ₁ᵀ) := by rw [← Matrix.mul_assoc, hA₁, Matrix.one_mul]
      _ = 𝒜₂ᵀ * (𝒜₂ * ℬ₂ᵀ) := by rw [hprod, hA_eq]
      _ = ℬ₂ᵀ := by rw [← Matrix.mul_assoc, hA₂, Matrix.one_mul]
  exact ⟨hA_eq, by rw [← Matrix.transpose_transpose ℬ₁, hBt_eq, Matrix.transpose_transpose]⟩

/-- Unconditional uniqueness of `IsQRIdentifiedFin` factors on `Fin M` and `Fin N`. -/
theorem qr_factors_fin_unique {M N J : ℕ} (hJN : J ≤ N * N)
    {𝒜₁ 𝒜₂ : Matrix (Fin M × Fin M) (Fin J) ℝ}
    {ℬ₁ ℬ₂ : Matrix (Fin N × Fin N) (Fin J) ℝ}
    (h₁ : IsQRIdentifiedFin hJN 𝒜₁ ℬ₁) (h₂ : IsQRIdentifiedFin hJN 𝒜₂ ℬ₂)
    (hprod : 𝒜₁ * ℬ₁ᵀ = 𝒜₂ * ℬ₂ᵀ) :
    𝒜₁ = 𝒜₂ ∧ ℬ₁ = ℬ₂ :=
  qr_factors_unique (fun j ↦ finProdFinEquiv.symm (Fin.castLE hJN j))
    ((isQRIdentifiedFin_iff_isQRIdentified hJN 𝒜₁ ℬ₁).mp h₁)
    ((isQRIdentifiedFin_iff_isQRIdentified hJN 𝒜₂ ℬ₂).mp h₂) hprod

/-- Kronecker-factor uniqueness corollary: two QR-identified lag families with equal lag matrix
`∑ j, B₁ j ⊗ₖ A₁ j = ∑ j, B₂ j ⊗ₖ A₂ j` coincide entrywise. -/
theorem mar_factors_unique_of_isQRIdentifiedFin {M N J : ℕ} (hJN : J ≤ N * N)
    {A₁ A₂ : Fin J → Matrix (Fin M) (Fin M) ℝ}
    {B₁ B₂ : Fin J → Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsQRIdentifiedFin hJN (marFactorA A₁) (marFactorB B₁))
    (h₂ : IsQRIdentifiedFin hJN (marFactorA A₂) (marFactorB B₂))
    (hlag : (∑ j : Fin J, B₁ j ⊗ₖ A₁ j) = ∑ j : Fin J, B₂ j ⊗ₖ A₂ j) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hre : marFactorA A₁ * (marFactorB B₁)ᵀ = marFactorA A₂ * (marFactorB B₂)ᵀ := by
    rw [← kroneckerRearrange_sum_eq_marFactor_mul_transpose,
      ← kroneckerRearrange_sum_eq_marFactor_mul_transpose, hlag]
  obtain ⟨hA, hB⟩ := qr_factors_fin_unique hJN h₁ h₂ hre
  exact ⟨by rw [← marUnfactorA_marFactorA A₁, hA, marUnfactorA_marFactorA],
    by rw [← marUnfactorB_marFactorB B₁, hB, marUnfactorB_marFactorB]⟩

private lemma rank_reindex_eq {α β α' β' K : Type*} [Field K] [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (M : Matrix α β K) :
    (M.reindex e₁ e₂).rank = M.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le M e₁.symm e₂.symm) ?_
  have hback : M = (M.reindex e₁ e₂).submatrix e₁ e₂ := by ext i j; simp
  conv_lhs => rw [hback]
  exact Matrix.rank_submatrix_le (M.reindex e₁ e₂) e₁ e₂

private abbrev kroneckerRearrangeFin {M N : ℕ}
    (C : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ) :
    Matrix (Fin (M * M)) (Fin (N * N)) ℝ :=
  (Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C).reindex
    finProdFinEquiv finProdFinEquiv

private lemma rank_kroneckerRearrangeFin {M N J : ℕ}
    {C : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ}
    (hrank : (Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C).rank = J) :
    (kroneckerRearrangeFin C).rank = J :=
  (rank_reindex_eq finProdFinEquiv finProdFinEquiv _).trans hrank

private lemma exists_qr_of_leadingCols_linIndep_aux {m n J : ℕ} (hJN : J ≤ n)
    (X : Matrix (Fin m) (Fin n) ℝ) (hX_rank : X.rank = J)
    (hX_L_li : LinearIndependent ℝ (X.submatrix id (Fin.castLE hJN)).col) :
    ∃ (Q₁ : Matrix (Fin m) (Fin J) ℝ) (R : Matrix (Fin J) (Fin n) ℝ),
      Q₁ᵀ * Q₁ = 1 ∧ R.IsUpperTrapezoidal ∧
        (∀ j : Fin J, 0 < R j (Fin.castLE hJN j)) ∧ X = Q₁ * R := by
  have hJM : J ≤ m := hX_rank ▸ X.rank_le_height
  let X_L : Matrix (Fin m) (Fin J) ℝ := X.submatrix id (Fin.castLE hJN)
  have hX_L_rank : X_L.rank = J := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective X_L).mpr
      (Matrix.mulVec_injective_iff.mpr hX_L_li), Fintype.card_fin]
  obtain ⟨Q₁, R₁₁, hQ₁_unit, hR₁₁_tri, -, hX_L_eq, hR₁₁_pos_imp⟩ :=
    Matrix.exists_thin_qr_factorization hJM X_L
  have hR₁₁_pos : ∀ j : Fin J, 0 < R₁₁ j j := hR₁₁_pos_imp hX_L_rank
  have hrange_Q₁ : LinearMap.range Q₁.mulVecLin = LinearMap.range X_L.mulVecLin :=
    Matrix.range_left_factor_eq (by simpa using hX_L_rank) hX_L_eq
  have hrange_XL_le : LinearMap.range X_L.mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun k : Fin n ↦ if hk : (k : ℕ) < J then v ⟨k.1, hk⟩ else 0, ?_⟩
    ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, X_L,
      Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hJN)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hJN hab]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    · intro k _ hk
      simp [show ¬ (k : ℕ) < J from
        fun hlt ↦ hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]
  have hrange_eq : LinearMap.range Q₁.mulVecLin = LinearMap.range X.mulVecLin := by
    rw [hrange_Q₁]
    exact Submodule.eq_of_le_of_finrank_eq hrange_XL_le (hX_L_rank.trans hX_rank.symm)
  let R : Matrix (Fin J) (Fin n) ℝ := Q₁ᵀ * X
  have hQ₁t : Q₁ᴴ = Q₁ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial Q₁
  have hQ₁tQ₁ : Q₁ᵀ * Q₁ = 1 := by rwa [← hQ₁t, ← Matrix.isUnitaryCols_iff]
  have hXR : X = Q₁ * R := by
    ext i k
    have hmem : (fun r ↦ X r k) ∈ LinearMap.range X.mulVecLin := ⟨Pi.single k 1, by ext r; simp⟩
    obtain ⟨w, hw⟩ := hrange_eq ▸ hmem
    have hRk : (fun j ↦ R j k) = w := by
      calc (fun j ↦ R j k) = Q₁ᵀ *ᵥ (fun r ↦ X r k) := by
            ext j; simp [R, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        _ = Q₁ᵀ *ᵥ (Q₁ *ᵥ w) := by rw [← hw]; rfl
        _ = (Q₁ᵀ * Q₁) *ᵥ w := Matrix.mulVec_mulVec _ _ _
        _ = w := by rw [hQ₁tQ₁, Matrix.one_mulVec]
    calc X i k = (fun r ↦ X r k) i := rfl
      _ = Q₁.mulVecLin w i := by rw [← hw]
      _ = (Q₁ *ᵥ fun j ↦ R j k) i := by rw [hRk]; rfl
      _ = (Q₁ * R) i k := rfl
  have hR_lead : R.submatrix id (Fin.castLE hJN) = R₁₁ := by
    have hmat : Q₁ᵀ * X_L = R₁₁ := by rw [hX_L_eq, ← Matrix.mul_assoc, hQ₁tQ₁, Matrix.one_mul]
    ext i j; simpa only [R, X_L, Matrix.submatrix_apply, id_eq, Matrix.mul_apply] using
      congr_fun (congr_fun hmat i) j
  have hR_trap : R.IsUpperTrapezoidal := by
    rw [Matrix.isUpperTrapezoidal_iff]; intro i k hki
    have hkJ : (k : ℕ) < J := lt_trans hki i.isLt
    have hk_eq : Fin.castLE hJN ⟨k.1, hkJ⟩ = k := Fin.ext rfl
    rw [← hk_eq, show R i (Fin.castLE hJN ⟨k.1, hkJ⟩) =
        (R.submatrix id (Fin.castLE hJN)) i ⟨k.1, hkJ⟩ from rfl, hR_lead]
    exact hR₁₁_tri hki
  have hR_pos : ∀ j : Fin J, 0 < R j (Fin.castLE hJN j) := fun j ↦ by
    rw [show R j (Fin.castLE hJN j) = (R.submatrix id (Fin.castLE hJN)) j j from rfl, hR_lead]
    exact hR₁₁_pos j
  exact ⟨Q₁, R, hQ₁tQ₁, hR_trap, hR_pos, hXR⟩

/-- Exact existence and uniqueness of unpivoted QR-identified factor matrices $(\mathcal{A},
\mathcal{B})$ for any matrix $C \in \mathbb{R}^{(N \times M) \times (N \times M)}$ whose
rearrangement $\mathcal{R}(C)$ has rank $J$ and linearly independent leading $J$ columns along
`finProdFinEquiv`. -/
theorem existsUnique_qr_factors_of_leadingCols_linIndep {M N J : ℕ}
    (C : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ) (hJN : J ≤ N * N)
    (hrank : (Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C).rank = J)
    (hlin : LinearIndependent ℝ
      (fun j : Fin J ↦ fun p : Fin M × Fin M ↦
        Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C p
          (finProdFinEquiv.symm (Fin.castLE hJN j)))) :
    ∃! pair : Matrix (Fin M × Fin M) (Fin J) ℝ × Matrix (Fin N × Fin N) (Fin J) ℝ,
      IsQRIdentifiedFin hJN pair.1 pair.2 ∧
      Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C = pair.1 * pair.2ᵀ := by
  let eM : Fin M × Fin M ≃ Fin (M * M) := finProdFinEquiv
  let eN : Fin N × Fin N ≃ Fin (N * N) := finProdFinEquiv
  let X := kroneckerRearrangeFin C
  have hX_rank : X.rank = J := rank_kroneckerRearrangeFin hrank
  have hX_L_li : LinearIndependent ℝ (X.submatrix id (Fin.castLE hJN)).col :=
    ((LinearEquiv.funCongrLeft ℝ ℝ eM.symm).toLinearMap.linearIndependent_iff
      (LinearEquiv.ker _)).mpr hlin
  obtain ⟨Q₁, R, hQ₁tQ₁, hR_trap, hR_pos, hXR⟩ :=
    exists_qr_of_leadingCols_linIndep_aux hJN X hX_rank hX_L_li
  let 𝒜 : Matrix (Fin M × Fin M) (Fin J) ℝ := Q₁.submatrix eM id
  let ℬ : Matrix (Fin N × Fin N) (Fin J) ℝ := Rᵀ.submatrix eN id
  have h𝒜_orth : 𝒜ᵀ * 𝒜 = 1 := by
    ext i j; have h := congr_fun (congr_fun hQ₁tQ₁ i) j
    simpa only [𝒜, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      ← eM.sum_comp] using h
  have hℬ_re : ℬᵀ.reindex (Equiv.refl (Fin J)) eN = R := by ext j k; simp [ℬ]
  have hC_eq : Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C = 𝒜 * ℬᵀ := by
    ext p q; have h := congr_fun (congr_fun hXR (eM p)) (eN q)
    have hX_entry : X (eM p) (eN q) =
        Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C p q := by
      simp only [X, eM, eN, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [hX_entry] at h
    simpa only [𝒜, ℬ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      using h
  refine ⟨(𝒜, ℬ), ⟨⟨h𝒜_orth, by simpa only [eN, hℬ_re] using hR_trap,
    fun j ↦ by simpa only [eN, hℬ_re] using hR_pos j⟩, hC_eq⟩, ?_⟩
  rintro ⟨𝒜', ℬ'⟩ ⟨hQR', hC_eq'⟩
  have hpair := qr_factors_fin_unique hJN hQR'
    ⟨h𝒜_orth, by simpa only [eN, hℬ_re] using hR_trap,
      fun j ↦ by simpa only [eN, hℬ_re] using hR_pos j⟩ (hC_eq'.symm.trans hC_eq)
  exact Prod.ext hpair.1 hpair.2

/-- Unconditional column-pivoted QR identifiability for **every** matrix
$C \in \mathbb{R}^{(N \times M) \times (N \times M)}$ whose rearrangement has rank $J$: there
exist a permutation $\sigma \in \mathfrak{S}_{N^2}$ and factor matrices
$(\mathcal{A}, \mathcal{B})$ such that $\mathcal{R}(C) = \mathcal{A} \mathcal{B}'$,
$\mathcal{A}' \mathcal{A} = I_J$, and $\mathcal{B}' P_\sigma^\top$ is upper trapezoidal with
strictly positive diagonal. -/
theorem exists_cpqr_factors_of_rank_eq {M N J : ℕ}
    (C : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ)
    (hrank : (Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C).rank = J) :
    ∃ (hJN : J ≤ N * N) (σ : Equiv.Perm (Fin (N * N)))
      (𝒜 : Matrix (Fin M × Fin M) (Fin J) ℝ) (ℬ : Matrix (Fin N × Fin N) (Fin J) ℝ),
      IsQRIdentified (fun j ↦ finProdFinEquiv.symm (σ (Fin.castLE hJN j))) 𝒜 ℬ ∧
      ((ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv) * (σ.permMatrix ℝ)ᵀ).IsUpperTrapezoidal ∧
      (∀ j : Fin J,
        0 < ((ℬᵀ.reindex (Equiv.refl (Fin J)) finProdFinEquiv) * (σ.permMatrix ℝ)ᵀ)
          j (Fin.castLE hJN j)) ∧
      Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C = 𝒜 * ℬᵀ ∧
      C = ∑ j : Fin J, marUnfactorB ℬ j ⊗ₖ marUnfactorA 𝒜 j := by
  let eM : Fin M × Fin M ≃ Fin (M * M) := finProdFinEquiv
  let eN : Fin N × Fin N ≃ Fin (N * N) := finProdFinEquiv
  let X := kroneckerRearrangeFin C
  have hX_rank : X.rank = J := rank_kroneckerRearrangeFin hrank
  have hJN : J ≤ N * N := hX_rank ▸ X.rank_le_width
  obtain ⟨Q₁, R₁, π, hQ₁, hR₁_trap, hR₁_pos, -, -, hX_eq, -, -, -⟩ :=
    Matrix.exists_thin_cpqr_factorization X
  let ec : Fin X.rank ≃ Fin J := finCongr hX_rank
  let 𝒜 : Matrix (Fin M × Fin M) (Fin J) ℝ := Q₁.submatrix eM ec.symm
  let B_re : Matrix (Fin J) (Fin (N * N)) ℝ := (R₁ * (π.permMatrix ℝ)ᴴ).submatrix ec.symm id
  let ℬ : Matrix (Fin N × Fin N) (Fin J) ℝ := B_reᵀ.submatrix eN id
  have hQ₁t : Q₁ᴴ = Q₁ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial Q₁
  have h𝒜_orth : 𝒜ᵀ * 𝒜 = 1 := by
    ext i j
    have h := congr_fun (congr_fun (Matrix.isUnitaryCols_iff.mp hQ₁) (ec.symm i)) (ec.symm j)
    rw [hQ₁t] at h
    simpa only [𝒜, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      ← eM.sum_comp, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using h
  have hℬ_re : ℬᵀ.reindex (Equiv.refl (Fin J)) eN = B_re := by ext j k; simp [ℬ]
  let σ : Equiv.Perm (Fin (N * N)) := π⁻¹
  have hσ_perm : (σ.permMatrix ℝ)ᵀ = π.permMatrix ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_permMatrix, inv_inv]
  have hB_perm : B_re * (σ.permMatrix ℝ)ᵀ = R₁.submatrix ec.symm id := by
    rw [hσ_perm]
    have hmul : (R₁ * (π.permMatrix ℝ)ᴴ) * π.permMatrix ℝ = R₁ := by
      rw [Matrix.mul_assoc, Matrix.conjTranspose_permMatrix_mul, Matrix.mul_one]
    ext j k; simpa [B_re, Matrix.mul_apply] using congr_fun (congr_fun hmul (ec.symm j)) k
  have htrap : (B_re * (σ.permMatrix ℝ)ᵀ).IsUpperTrapezoidal := by
    rw [hB_perm, Matrix.isUpperTrapezoidal_iff]
    intro j k hkj; exact (Matrix.isUpperTrapezoidal_iff.mp hR₁_trap) (ec.symm j) k hkj
  have hpos : ∀ j : Fin J, 0 < (B_re * (σ.permMatrix ℝ)ᵀ) j (Fin.castLE hJN j) := fun j ↦ by
    rw [hB_perm, Matrix.submatrix_apply, id_eq]
    have hcast : Fin.castLE hJN j = Fin.castLE X.rank_le_width (ec.symm j) := rfl
    rw [hcast]; exact hR₁_pos (ec.symm j)
  have hB_perm_apply : ∀ (j : Fin J) (k : Fin (N * N)),
      (B_re * (σ.permMatrix ℝ)ᵀ) j k = ℬᵀ j (eN.symm (σ k)) := fun j k ↦ by
    rw [hσ_perm, Matrix.mul_permMatrix, Matrix.submatrix_apply, id_eq, ← hℬ_re]; rfl
  have hQR_piv : IsQRIdentified (fun j ↦ eN.symm (σ (Fin.castLE hJN j))) 𝒜 ℬ :=
    ⟨h𝒜_orth, fun i j hij ↦ by
      rw [Matrix.submatrix_apply, id_eq, ← hB_perm_apply]
      exact (Matrix.isUpperTrapezoidal_iff.mp htrap) i (Fin.castLE hJN j) hij,
      fun j ↦ by rw [← hB_perm_apply]; exact hpos j⟩
  have hX_AB : X = Q₁ * (R₁ * (π.permMatrix ℝ)ᴴ) := hX_eq.trans (Matrix.mul_assoc _ _ _)
  have hC_re : Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C = 𝒜 * ℬᵀ := by
    ext p q; have h := congr_fun (congr_fun hX_AB (eM p)) (eN q)
    have hX_entry : X (eM p) (eN q) =
        Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C p q := by
      simp only [X, eM, eN, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [hX_entry, Matrix.mul_apply] at h; rw [h, Matrix.mul_apply, ← ec.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hB_entry : ℬᵀ j q = (R₁ * (π.permMatrix ℝ)ᴴ) (ec.symm j) (eN q) := rfl
    have hA_entry : 𝒜 p j = Q₁ (eM p) (ec.symm j) := rfl
    rw [hA_entry, hB_entry]
  have hC_sum : C = ∑ j : Fin J, marUnfactorB ℬ j ⊗ₖ marUnfactorA 𝒜 j := by
    rw [← (Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M)).symm_apply_apply C,
      hC_re, kroneckerUnrearrange_mul_transpose_eq_sum_kronecker]
  exact ⟨hJN, σ, 𝒜, ℬ, hQR_piv, by simpa only [eN, hℬ_re] using htrap,
    fun j ↦ by simpa only [eN, hℬ_re] using hpos j, hC_re, hC_sum⟩

end QRIdentifiability

end Papers.arxiv_2602_12710
