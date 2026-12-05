module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Harold Nieuwboer, Akshay
   Ramachandran, Michael Walter, "Robustness of Hidden-Variable Theories and Matrix Scaling",
   arXiv:2609.14519 (v1), https://arxiv.org/abs/2609.14519v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Foundations of Hidden-Variable Theories, Aaronson's Axioms, and Transportation Polytopes

This module formalizes the foundational definitions and basic algebraic properties from Sections 1
and 2 of Malavolta, Nieuwboer, Ramachandran, and Walter, *Robustness of Hidden-Variable Theories
and Matrix Scaling* (`arXiv:2609.14519v1`):

1. **Quantum states, Born marginals, and tensor products**: Born marginals `bornMarginal`, rank-one
   pure states `pureState`, lexicographic Kronecker products `kronProd` and `kronVec`, entrywise
   max-norm `maxNorm`, entrywise $\ell^1$-norm `l1Norm`, and total variation distance `tvDist`.
2. **Hidden-variable theories (`HiddenVariableTheory`)**: maps assigning a column-stochastic
   transition matrix $S(\rho, U)$ to every $N \times N$ density matrix $\rho$ and unitary matrix $U$
   such that the joint distribution $P(\rho, U) = S(\rho, U)\,\mathrm{diag}(\rho_{11}, \dots,
   \rho_{NN})$ reproduces the initial and final Born marginals, together with the concrete
   `productTheory` witness.
3. **Aaronson's axioms**: Symmetry (`IsSymmetric`), matrix blocks and Indifference (`IsBlock`,
   `IsMinimalBlock`, `IsIndifferent`), Robustness and Block Robustness (`IsRobust`,
   `IsBlockRobust`), Decomposition Invariance (`IsDecompositionInvariant`), and the four
   commutativity properties (`IsCommutative`, `IsProductCommutative`,
   `IsDistributionalCommutative`, `IsDistributionalProductCommutative`).
4. **Transportation and capacity-constrained polytopes**: `transportPolytope`,
   `cappedTransportPolytope`, `capacityMatrix`, and `cstPolytope`.

## Main declarations

- `Papers.arxiv_2609_14519.bornMarginal`, `Papers.arxiv_2609_14519.pureState`,
  `Papers.arxiv_2609_14519.kronProd`, `Papers.arxiv_2609_14519.kronVec`
- `Papers.arxiv_2609_14519.maxNorm`, `Papers.arxiv_2609_14519.l1Norm`,
  `Papers.arxiv_2609_14519.tvDist`
- `Papers.arxiv_2609_14519.HiddenVariableTheory`,
  `Papers.arxiv_2609_14519.HiddenVariableTheory.jointDist`,
  `Papers.arxiv_2609_14519.productTheory`
- `Papers.arxiv_2609_14519.IsSymmetric`, `Papers.arxiv_2609_14519.IsBlock`,
  `Papers.arxiv_2609_14519.card_eq_of_isBlock_unitary`,
  `Papers.arxiv_2609_14519.IsMinimalBlock`, `Papers.arxiv_2609_14519.IsIndifferent`,
  `Papers.arxiv_2609_14519.IsPositivePoly`, `Papers.arxiv_2609_14519.IsRobust`,
  `Papers.arxiv_2609_14519.IsBlockRobust`, `Papers.arxiv_2609_14519.IsDecompositionInvariant`,
  `Papers.arxiv_2609_14519.IsCommutative`, `Papers.arxiv_2609_14519.IsProductCommutative`,
  `Papers.arxiv_2609_14519.IsDistributionalCommutative`,
  `Papers.arxiv_2609_14519.IsDistributionalProductCommutative`,
  `Papers.arxiv_2609_14519.trans_comm_iff_jointDist_comm_of_pos_bornMarginal`
- `Papers.arxiv_2609_14519.isSymmetric_productTheory`,
  `Papers.arxiv_2609_14519.isDecompositionInvariant_productTheory`,
  `Papers.arxiv_2609_14519.isCommutative_productTheory`,
  `Papers.arxiv_2609_14519.not_isIndifferent_productTheory`
- `Papers.arxiv_2609_14519.transportPolytope`,
  `Papers.arxiv_2609_14519.cappedTransportPolytope`,
  `Papers.arxiv_2609_14519.capacityMatrix`, `Papers.arxiv_2609_14519.cstPolytope`

## Source correspondence

- `draft.tex` (`arXiv:2609.14519v1`):
  - `\label{sec:hiddenv}`, `\label{tab:comparison}`: `HiddenVariableTheory`,
    `HiddenVariableTheory.jointDist`, `HiddenVariableTheory.jointDist_hasMarginals`,
    `productTheory`, `isSymmetric_productTheory`, `isDecompositionInvariant_productTheory`,
    `isCommutative_productTheory`, `not_isIndifferent_productTheory`,
    `IsSymmetric`, `IsBlock`, `card_eq_of_isBlock_unitary`, `IsMinimalBlock`, `IsIndifferent`,
    `IsPositivePoly`, `IsRobust`, `IsBlockRobust`, `IsDecompositionInvariant`
  - `\label{eq:oldcomm}`, `\label{eq:propercomm}`: `IsCommutative`, `IsProductCommutative`,
    `IsDistributionalCommutative`, `IsDistributionalProductCommutative`,
    `trans_comm_iff_jointDist_comm_of_pos_bornMarginal`
  - `\label{sec:preliminaries}`, `\label{eq:p q C}`:
    `maxNorm`, `l1Norm`, `tvDist`, `transportPolytope`, `cappedTransportPolytope`,
    `capacityMatrix`, `cstPolytope`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_14519

open Finset Matrix
open scoped BigOperators Kronecker ComplexOrder

/-! ### Quantum states, Born marginals, and tensor products -/

section QuantumBasics

/-- The Born marginal probability vector $p_i = \mathrm{Re}(\rho_{ii})$ of a matrix $\rho$. -/
def bornMarginal {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℝ :=
  fun i ↦ (ρ i i).re

@[simp]
theorem bornMarginal_apply {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    bornMarginal ρ i = (ρ i i).re :=
  rfl

/-- Every Born marginal entry of a positive semidefinite matrix is nonnegative. -/
theorem bornMarginal_nonneg {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.PosSemidef)
    (i : Fin N) : 0 ≤ bornMarginal ρ i :=
  (Complex.nonneg_iff.mp hρ.diag_nonneg).1

/-- For a positive semidefinite matrix, diagonal entries have zero imaginary part. -/
theorem diag_im_eq_zero_of_posSemidef {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.PosSemidef) (i : Fin N) : (ρ i i).im = 0 :=
  (Complex.nonneg_iff.mp hρ.diag_nonneg).2.symm

/-- The Born marginal of a density matrix sums to $1$. -/
theorem sum_bornMarginal {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ i : Fin N, bornMarginal ρ i = 1 := by
  have htr : (ρ.trace).re = 1 := by rw [hρ.trace, Complex.one_re]
  simpa [bornMarginal, Matrix.trace, Matrix.diag] using htr

/-- Conjugating a density matrix by a unitary matrix yields a density matrix. -/
theorem isDensityMatrix_conj_unitary {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (U * ρ * Uᴴ).IsDensityMatrix :=
  hρ.conj_of_conjTranspose_mul_self hU.1

/-- The rank-one operator $|\psi\rangle\langle\psi|$ associated to $\psi \in \mathbb{C}^N$. -/
def pureState {N : ℕ} (ψ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec ψ (star ψ)

@[simp]
theorem pureState_apply {N : ℕ} (ψ : Fin N → ℂ) (j i : Fin N) :
    pureState ψ j i = ψ j * star (ψ i) :=
  rfl

/-- A unit vector $\psi \in \mathbb{C}^N$ defines a density matrix $|\psi\rangle\langle\psi|$. -/
theorem isDensityMatrix_pureState {N : ℕ} {ψ : Fin N → ℂ}
    (hψ : ∑ i : Fin N, Complex.normSq (ψ i) = 1) :
    (pureState ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [pureState, Matrix.trace_vecMulVec, dotProduct]
  have hsum : ∑ i : Fin N, ψ i * star ψ i = ↑(∑ i : Fin N, Complex.normSq (ψ i)) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.mul_conj (ψ i)
  rw [hsum, hψ, Complex.ofReal_one]

/-- Lexicographically ordered Kronecker product of matrices on $\mathrm{Fin}(A \cdot B)$. -/
def kronProd {A B : ℕ} {R : Type*} [Mul R]
    (M_A : Matrix (Fin A) (Fin A) R) (M_B : Matrix (Fin B) (Fin B) R) :
    Matrix (Fin (A * B)) (Fin (A * B)) R :=
  (M_A ⊗ₖ M_B).reindex finProdFinEquiv finProdFinEquiv

@[simp]
theorem kronProd_apply {A B : ℕ} {R : Type*} [Mul R]
    (M_A : Matrix (Fin A) (Fin A) R) (M_B : Matrix (Fin B) (Fin B) R)
    (j i : Fin (A * B)) :
    kronProd M_A M_B j i =
      M_A (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).1 *
        M_B (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2 :=
  rfl

/-- Multiplication distributes over `kronProd`. -/
theorem mul_kronProd_mul {A B : ℕ} {R : Type*} [CommSemiring R]
    (M₁ M₂ : Matrix (Fin A) (Fin A) R) (N₁ N₂ : Matrix (Fin B) (Fin B) R) :
    kronProd (M₁ * M₂) (N₁ * N₂) = kronProd M₁ N₁ * kronProd M₂ N₂ := by
  simp only [kronProd, Matrix.mul_kronecker_mul, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]

/-- Conjugate transpose commutes with `kronProd`. -/
theorem conjTranspose_kronProd {A B : ℕ} {R : Type*} [CommMagma R] [StarMul R]
    (M_A : Matrix (Fin A) (Fin A) R) (M_B : Matrix (Fin B) (Fin B) R) :
    (kronProd M_A M_B)ᴴ = kronProd M_Aᴴ M_Bᴴ := by
  simp only [kronProd, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]

/-- Lexicographically ordered tensor product of vectors on $\mathrm{Fin}(A \cdot B)$. -/
def kronVec {A B : ℕ} (ψ_A : Fin A → ℂ) (ψ_B : Fin B → ℂ) : Fin (A * B) → ℂ :=
  fun k ↦ ψ_A (finProdFinEquiv.symm k).1 * ψ_B (finProdFinEquiv.symm k).2

@[simp]
theorem kronVec_apply {A B : ℕ} (ψ_A : Fin A → ℂ) (ψ_B : Fin B → ℂ) (k : Fin (A * B)) :
    kronVec ψ_A ψ_B k = ψ_A (finProdFinEquiv.symm k).1 * ψ_B (finProdFinEquiv.symm k).2 :=
  rfl

/-- The pure state of a product vector is the Kronecker product of the factor pure states. -/
theorem pureState_kronVec {A B : ℕ} (ψ_A : Fin A → ℂ) (ψ_B : Fin B → ℂ) :
    pureState (kronVec ψ_A ψ_B) = kronProd (pureState ψ_A) (pureState ψ_B) := by
  ext j i
  simp only [pureState_apply, kronVec_apply, kronProd_apply, star_mul]
  ring

/-- The tensor product of two normalized vectors has unit squared $\ell^2$-norm. -/
theorem sum_normSq_kronVec {A B : ℕ} {ψ_A : Fin A → ℂ} {ψ_B : Fin B → ℂ}
    (hA : ∑ i : Fin A, Complex.normSq (ψ_A i) = 1)
    (hB : ∑ j : Fin B, Complex.normSq (ψ_B j) = 1) :
    ∑ k : Fin (A * B), Complex.normSq (kronVec ψ_A ψ_B k) = 1 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kronVec_apply, Equiv.symm_apply_apply, map_mul, ← Finset.mul_sum, hB, mul_one, hA]

/-- Kronecker product of unitary matrices is unitary. -/
theorem kronProd_mem_unitaryGroup {A B : ℕ}
    {U_A : Matrix (Fin A) (Fin A) ℂ} {U_B : Matrix (Fin B) (Fin B) ℂ}
    (hUA : U_A ∈ Matrix.unitaryGroup (Fin A) ℂ)
    (hUB : U_B ∈ Matrix.unitaryGroup (Fin B) ℂ) :
    kronProd U_A U_B ∈ Matrix.unitaryGroup (Fin (A * B)) ℂ := by
  rw [kronProd, Matrix.reindex_apply, Matrix.submatrix_equiv_mem_unitary]
  exact Matrix.kronecker_mem_unitary hUA hUB

private lemma posSemidef_exists_factor {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.PosSemidef) : ∃ R : Matrix (Fin N) (Fin N) ℂ, ρ = R * Rᴴ := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hρ.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let d : Fin N → ℂ := fun i ↦ (Real.sqrt (hρ.1.eigenvalues i) : ℂ)
  refine ⟨U * Matrix.diagonal d, ?_⟩
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.1.spectral_theorem
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  have hd : (fun i ↦ d i * star d i) = RCLike.ofReal ∘ hρ.1.eigenvalues := by
    ext i
    simp only [d, Pi.star_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
  rw [hd]
  exact hspec

/-- Kronecker product of density matrices is a density matrix. -/
theorem kronProd_isDensityMatrix {A B : ℕ}
    {ρ_A : Matrix (Fin A) (Fin A) ℂ} {ρ_B : Matrix (Fin B) (Fin B) ℂ}
    (hA : ρ_A.IsDensityMatrix) (hB : ρ_B.IsDensityMatrix) :
    (kronProd ρ_A ρ_B).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨R_A, rfl⟩ := posSemidef_exists_factor hA.posSemidef
    obtain ⟨R_B, rfl⟩ := posSemidef_exists_factor hB.posSemidef
    rw [mul_kronProd_mul, ← conjTranspose_kronProd]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · have htr : (kronProd ρ_A ρ_B).trace = (ρ_A ⊗ₖ ρ_B).trace := by
      simp only [kronProd, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin A × Fin B ↦ (ρ_A ⊗ₖ ρ_B) p p)
    rw [htr, Matrix.trace_kronecker (α := ℂ) ρ_A ρ_B, hA.trace, hB.trace, mul_one]

end QuantumBasics

/-! ### Entrywise norms and total variation distance -/

section MatrixNorms

/-- Entrywise max-norm $\|M\|_{\max} = \max_{j, i} \|M_{ji}\|$ on nonempty matrix index types. -/
def maxNorm {m n α : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] [Norm α]
    (M : Matrix m n α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : m × n ↦ ‖M p.1 p.2‖

/-- Every entry norm is bounded by `maxNorm`. -/
theorem norm_entry_le_maxNorm {m n α : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    [Norm α] (M : Matrix m n α) (j : m) (i : n) : ‖M j i‖ ≤ maxNorm M :=
  Finset.le_sup' (fun p : m × n ↦ ‖M p.1 p.2‖) (Finset.mem_univ (j, i))

/-- `maxNorm M ≤ c` when every entry satisfies `‖M j i‖ ≤ c`. -/
theorem maxNorm_le {m n α : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] [Norm α]
    {M : Matrix m n α} {c : ℝ} (h : ∀ j i, ‖M j i‖ ≤ c) :
    maxNorm M ≤ c :=
  Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2

/-- `maxNorm` is always nonnegative. -/
theorem maxNorm_nonneg {m n α : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    [SeminormedAddGroup α] (M : Matrix m n α) : 0 ≤ maxNorm M := by
  inhabit m
  inhabit n
  exact le_trans (norm_nonneg (M default default)) (norm_entry_le_maxNorm M default default)

/-- Symmetry of `maxNorm (A - B)`. -/
theorem maxNorm_sub_comm {m n α : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    [SeminormedAddCommGroup α] (A B : Matrix m n α) : maxNorm (A - B) = maxNorm (B - A) := by
  simp only [maxNorm, Matrix.sub_apply, norm_sub_rev]

/-- Entrywise $\ell^1$-norm $\|M\|_1 = \sum_{j, i} |M_{ji}|$ of a real matrix. -/
def l1Norm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ j : m, ∑ i : n, |M j i|

@[simp]
theorem l1Norm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    l1Norm M = ∑ j : m, ∑ i : n, |M j i| :=
  rfl

/-- `l1Norm` is always nonnegative. -/
theorem l1Norm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ l1Norm M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Symmetry of `l1Norm (A - B)`. -/
theorem l1Norm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    l1Norm (A - B) = l1Norm (B - A) := by
  simp only [l1Norm_def, Matrix.sub_apply, abs_sub_comm]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_triangle {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    l1Norm (A - C) ≤ l1Norm (A - B) + l1Norm (B - C) := by
  simp only [l1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  simpa using abs_sub_le (A j i) (B j i) (C j i)

/-- Total variation distance $d_{\mathrm{TV}}(P, Q) = \frac{1}{2} \|P - Q\|_1$. -/
noncomputable def tvDist {m n : Type*} [Fintype m] [Fintype n] (P Q : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * l1Norm (P - Q)

@[simp]
theorem tvDist_def {m n : Type*} [Fintype m] [Fintype n] (P Q : Matrix m n ℝ) :
    tvDist P Q = (1 / 2 : ℝ) * l1Norm (P - Q) :=
  rfl

/-- When two matrices have equal column sums, each entry difference is bounded by
$\frac{1}{2} \|P - Q\|_1$. -/
theorem maxNorm_sub_le_half_l1Norm_of_col_sum_eq {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n]
    {P Q : Matrix m n ℝ} (hcol : ∀ i : n, ∑ j : m, P j i = ∑ j : m, Q j i) :
    maxNorm (P - Q) ≤ (1 / 2 : ℝ) * l1Norm (P - Q) := by
  classical
  refine maxNorm_le fun j₀ i₀ ↦ ?_
  rw [Real.norm_eq_abs, Matrix.sub_apply]
  have hcol0 : ∑ j : m, (P j i₀ - Q j i₀) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact hcol i₀
  have hsplit : ∑ j : m, |P j i₀ - Q j i₀| =
      |P j₀ i₀ - Q j₀ i₀| + ∑ j ∈ Finset.univ.erase j₀, |P j i₀ - Q j i₀| :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ |P j i₀ - Q j i₀|) (Finset.mem_univ j₀)).symm
  have hrest : |P j₀ i₀ - Q j₀ i₀| ≤ ∑ j ∈ Finset.univ.erase j₀, |P j i₀ - Q j i₀| := by
    have heq : P j₀ i₀ - Q j₀ i₀ = -∑ j ∈ Finset.univ.erase j₀, (P j i₀ - Q j i₀) := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ P j i₀ - Q j i₀) (Finset.mem_univ j₀)
      linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hcol_le : ∑ j : m, |P j i₀ - Q j i₀| ≤ l1Norm (P - Q) := by
    calc ∑ j : m, |P j i₀ - Q j i₀|
        ≤ ∑ j : m, ∑ i : n, |P j i - Q j i| :=
          Finset.sum_le_sum fun j _ ↦
            Finset.single_le_sum (f := fun i ↦ |P j i - Q j i|)
              (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
      _ = l1Norm (P - Q) := rfl
  linarith

end MatrixNorms

/-! ### Hidden-variable theories and Aaronson's axioms -/

section HiddenVariableTheories

/-- A *hidden-variable theory* assigns to every dimension $N \ge 1$, density matrix $\rho$, and
unitary matrix $U$ a column-stochastic transition matrix $S(\rho, U)$ whose induced joint
distribution $P(\rho, U) = S(\rho, U)\,\mathrm{diag}(\rho_{11}, \dots, \rho_{NN})$ reproduces
the final Born marginals $(U \rho U^\dagger)_{jj}$. -/
structure HiddenVariableTheory where
  /-- Transition matrix $S(\rho, U)$ for dimension $N \ge 1$, state $\rho$, and unitary $U$. -/
  trans : ∀ (N : ℕ) [NeZero N],
    Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℝ
  /-- $S(\rho, U)$ is column-stochastic whenever $\rho$ is a density matrix and $U$ is unitary. -/
  colStochastic : ∀ (N : ℕ) [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ},
    ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    trans N ρ U ∈ Matrix.colStochastic ℝ (Fin N)
  /-- Marginal consistency: $\sum_i S(\rho, U)_{ji}\,\rho_{ii} = (U \rho U^\dagger)_{jj}$. -/
  final_marginal : ∀ (N : ℕ) [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ},
    ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    ∀ j : Fin N, ∑ i : Fin N, trans N ρ U j i * bornMarginal ρ i =
      bornMarginal (U * ρ * Uᴴ) j

namespace HiddenVariableTheory

/-- Joint probability distribution $P(\rho, U) = S(\rho, U)\,\mathrm{diag}(\rho_{11}, \dots,
\rho_{NN})$ associated with a hidden-variable theory $S$. -/
def jointDist (S : HiddenVariableTheory) (N : ℕ) [NeZero N]
    (ρ U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℝ :=
  S.trans N ρ U * Matrix.diagonal (bornMarginal ρ)

@[simp]
theorem jointDist_apply (S : HiddenVariableTheory) (N : ℕ) [NeZero N]
    (ρ U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    S.jointDist N ρ U j i = S.trans N ρ U j i * bornMarginal ρ i := by
  simp [jointDist, Matrix.mul_diagonal]

/-- Every entry of $P(\rho, U)$ is nonnegative. -/
theorem jointDist_nonneg (S : HiddenVariableTheory) (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j i : Fin N) :
    0 ≤ S.jointDist N ρ U j i := by
  rw [jointDist_apply]
  exact mul_nonneg (Matrix.nonneg_of_mem_colStochastic (S.colStochastic N hρ hU))
    (bornMarginal_nonneg hρ.posSemidef i)

/-- $P(\rho, U)$ has row marginals $(U \rho U^\dagger)_{jj}$ and column marginals $\rho_{ii}$. -/
theorem jointDist_hasMarginals (S : HiddenVariableTheory) (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.HasMarginals (S.jointDist N ρ U) (bornMarginal (U * ρ * Uᴴ)) (bornMarginal ρ) := by
  rw [Matrix.hasMarginals_def]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · simp_rw [jointDist_apply]
    exact S.final_marginal N hρ hU j
  · simp_rw [jointDist_apply, ← Finset.sum_mul,
      Matrix.sum_col_of_mem_colStochastic (S.colStochastic N hρ hU) i, one_mul]

/-- The total entrywise $\ell^1$-norm of $P(\rho, U)$ equals $1$. -/
theorem l1Norm_jointDist (S : HiddenVariableTheory) (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    l1Norm (S.jointDist N ρ U) = 1 := by
  simp only [l1Norm_def]
  have habs : ∀ j i : Fin N, |S.jointDist N ρ U j i| = S.jointDist N ρ U j i := fun j i ↦
    abs_of_nonneg (S.jointDist_nonneg N hρ hU j i)
  simp_rw [habs]
  rw [Finset.sum_comm (f := fun j i ↦ S.jointDist N ρ U j i)]
  simp_rw [((Matrix.hasMarginals_def _ _ _).mp (S.jointDist_hasMarginals N hρ hU)).2]
  exact sum_bornMarginal hρ

end HiddenVariableTheory

/-- **Product Theory** $S_{\mathrm{prod}}(\rho, U)_{ji} = (U \rho U^\dagger)_{jj}$, a concrete
witness inhabiting `HiddenVariableTheory`. -/
def productTheory : HiddenVariableTheory where
  trans N _ ρ U := Matrix.of fun j _ ↦ bornMarginal (U * ρ * Uᴴ) j
  colStochastic N _ ρ U hρ hU := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun j _ ↦ bornMarginal_nonneg (isDensityMatrix_conj_unitary hρ hU).posSemidef j,
      fun _ ↦ sum_bornMarginal (isDensityMatrix_conj_unitary hρ hU)⟩
  final_marginal N _ ρ U hρ _ j := by
    simp only [Matrix.of_apply, ← Finset.mul_sum, sum_bornMarginal hρ, mul_one]

private lemma permMatrix_conj_eq_submatrix {N : ℕ} {α : Type*} [CommRing α]
    (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) α) :
    σ.permMatrix α * M * (σ⁻¹).permMatrix α = M.submatrix σ σ := by
  ext a b
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_eq]

private lemma inv_permMatrix_conj_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (M : Matrix (Fin N) (Fin N) ℝ) (j i : Fin N) :
    ((σ⁻¹).permMatrix ℝ * M * σ.permMatrix ℝ) (σ j) (σ i) = M j i := by
  have h := permMatrix_conj_eq_submatrix σ⁻¹ M
  rw [inv_inv] at h
  rw [h]
  simp [Matrix.submatrix_apply]

/-- **Axiom 1 (Symmetry)**: $S(\rho, U) = Q S(Q^{-1}\rho Q, Q^{-1} U Q) Q^{-1}$ for every
permutation matrix $Q = (\sigma^{-1}).\mathrm{permMatrix}$. -/
def IsSymmetric (S : HiddenVariableTheory) : Prop :=
  ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
    ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    ∀ σ : Equiv.Perm (Fin N),
      S.trans N ρ U =
        (σ⁻¹).permMatrix ℝ *
          S.trans N (σ.permMatrix ℂ * ρ * (σ⁻¹).permMatrix ℂ)
            (σ.permMatrix ℂ * U * (σ⁻¹).permMatrix ℂ) *
          σ.permMatrix ℝ

/-- Entrywise characterization of `IsSymmetric`:
$S(\rho, U)_{\sigma(j), \sigma(i)} = S(\rho^{\sigma}, U^{\sigma})_{j, i}$ where
$M^{\sigma}_{ab} = M_{\sigma(a), \sigma(b)}$. -/
theorem isSymmetric_iff_submatrix (S : HiddenVariableTheory) :
    IsSymmetric S ↔
      ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
        ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
        ∀ (σ : Equiv.Perm (Fin N)) (j i : Fin N),
          S.trans N ρ U (σ j) (σ i) =
            S.trans N (ρ.submatrix σ σ) (U.submatrix σ σ) j i := by
  constructor
  · intro hsym N _ ρ U hρ hU σ j i
    have h := hsym N ρ U hρ hU σ
    rw [h, inv_permMatrix_conj_apply σ, permMatrix_conj_eq_submatrix σ ρ,
      permMatrix_conj_eq_submatrix σ U]
  · intro hsub N _ ρ U hρ hU σ
    ext j' i'
    obtain ⟨j, rfl⟩ := σ.surjective j'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    rw [inv_permMatrix_conj_apply σ, permMatrix_conj_eq_submatrix σ ρ,
      permMatrix_conj_eq_submatrix σ U]
    exact hsub N ρ U hρ hU σ j i

/-- A pair $(I, J)$ of nonempty subsets of $\mathrm{Fin}\,N$ is a *block* of $M$ if $M_{ji} = 0$
whenever ($i \in I$ and $j \notin J$) or ($i \notin I$ and $j \in J$). -/
def IsBlock {N : ℕ} {α : Type*} [Zero α] (M : Matrix (Fin N) (Fin N) α)
    (I J : Finset (Fin N)) : Prop :=
  I.Nonempty ∧ J.Nonempty ∧
    ∀ i j : Fin N, (i ∈ I → j ∉ J → M j i = 0) ∧ (i ∉ I → j ∈ J → M j i = 0)

/-- A block $(I, J)$ of $M$ is *minimal* if no other block $(I', J')$ satisfies
$I' \subsetneq I$ or $J' \subsetneq J$. -/
def IsMinimalBlock {N : ℕ} {α : Type*} [Zero α] (M : Matrix (Fin N) (Fin N) α)
    (I J : Finset (Fin N)) : Prop :=
  IsBlock M I J ∧
    ∀ I' J' : Finset (Fin N), IsBlock M I' J' →
      ¬ (I' ⊂ I ∨ J' ⊂ J)

/-- **Axiom 2 (Indifference)**: Every block $(I, J)$ of $U$ is also a block of $S(\rho, U)$. -/
def IsIndifferent (S : HiddenVariableTheory) : Prop :=
  ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
    ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    ∀ I J : Finset (Fin N), IsBlock U I J → IsBlock (S.trans N ρ U) I J

/-- A polynomial $p \in \mathbb{R}[X]$ is *positive* if $p(N) > 0$ for all $N \ge 1$. -/
def IsPositivePoly (p : Polynomial ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → 0 < p.eval (N : ℝ)

/-- **Axiom 3 (Robustness)**: For every positive polynomial $r$, there is a positive polynomial $s$
such that $\| \rho_0 - \rho_1 \|_{\max}, \| U_0 - U_1 \|_{\max} \le 1/s(N)$ implies
$\| P(\rho_0, U_0) - P(\rho_1, U_1) \|_{\max} \le 1/r(N)$ in every dimension $N \ge 1$. -/
def IsRobust (S : HiddenVariableTheory) : Prop :=
  ∀ r : Polynomial ℝ, IsPositivePoly r →
    ∃ s : Polynomial ℝ, IsPositivePoly s ∧
      ∀ (N : ℕ) [NeZero N] (ρ₀ ρ₁ U₀ U₁ : Matrix (Fin N) (Fin N) ℂ),
        ρ₀.IsDensityMatrix → ρ₁.IsDensityMatrix →
        U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ → U₁ ∈ Matrix.unitaryGroup (Fin N) ℂ →
        maxNorm (ρ₀ - ρ₁) ≤ (s.eval (N : ℝ))⁻¹ →
        maxNorm (U₀ - U₁) ≤ (s.eval (N : ℝ))⁻¹ →
        maxNorm (S.jointDist N ρ₀ U₀ - S.jointDist N ρ₁ U₁) ≤ (r.eval (N : ℝ))⁻¹

/-- **Axiom 3' (Block Robustness)**: Robustness restricted to unitaries $U_0, U_1$ having the same
minimal blocks. -/
def IsBlockRobust (S : HiddenVariableTheory) : Prop :=
  ∀ r : Polynomial ℝ, IsPositivePoly r →
    ∃ s : Polynomial ℝ, IsPositivePoly s ∧
      ∀ (N : ℕ) [NeZero N] (ρ₀ ρ₁ U₀ U₁ : Matrix (Fin N) (Fin N) ℂ),
        ρ₀.IsDensityMatrix → ρ₁.IsDensityMatrix →
        U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ → U₁ ∈ Matrix.unitaryGroup (Fin N) ℂ →
        (∀ I J : Finset (Fin N), IsMinimalBlock U₀ I J ↔ IsMinimalBlock U₁ I J) →
        maxNorm (ρ₀ - ρ₁) ≤ (s.eval (N : ℝ))⁻¹ →
        maxNorm (U₀ - U₁) ≤ (s.eval (N : ℝ))⁻¹ →
        maxNorm (S.jointDist N ρ₀ U₀ - S.jointDist N ρ₁ U₁) ≤ (r.eval (N : ℝ))⁻¹

/-- Robustness implies block robustness. -/
theorem IsRobust.isBlockRobust {S : HiddenVariableTheory} (hS : IsRobust S) :
    IsBlockRobust S := by
  intro r hr
  obtain ⟨s, hs, hbound⟩ := hS r hr
  exact ⟨s, hs, fun N _ ρ₀ ρ₁ U₀ U₁ hρ₀ hρ₁ hU₀ hU₁ _ hρ U ↦
    hbound N ρ₀ ρ₁ U₀ U₁ hρ₀ hρ₁ hU₀ hU₁ hρ U⟩

/-- **Axiom 4 (Decomposition Invariance)**: For any convex decomposition of $\rho$ into pure
states $\rho = \sum_k \lambda_k |\psi_k\rangle\langle\psi_k|$,
$S(\rho, U) = \sum_k \lambda_k S(|\psi_k\rangle\langle\psi_k|, U)$. -/
def IsDecompositionInvariant (S : HiddenVariableTheory) : Prop :=
  ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
    ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    ∀ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → (Fin N → ℂ)),
      (∀ m : Fin k, 0 ≤ w m) →
      (∑ m : Fin k, w m = 1) →
      (∀ m : Fin k, ∑ i : Fin N, Complex.normSq (ψ m i) = 1) →
      ρ = ∑ m : Fin k, (w m : ℂ) • pureState (ψ m) →
      S.trans N ρ U = ∑ m : Fin k, w m • S.trans N (pureState (ψ m)) U

/-- **Axiom 5 (Commutativity)**: For local unitaries $\mathcal{U} = U_A \otimes I_B$ and
$\mathcal{V} = I_A \otimes U_B$ and every state $\rho$ on $\mathbb{C}^A \otimes \mathbb{C}^B$,
$S(\mathcal{U}\rho\mathcal{U}^\dagger, \mathcal{V}) S(\rho, \mathcal{U}) =
S(\mathcal{V}\rho\mathcal{V}^\dagger, \mathcal{U}) S(\rho, \mathcal{V})$. -/
def IsCommutative (S : HiddenVariableTheory) : Prop :=
  ∀ (A B : ℕ) [NeZero A] [NeZero B]
    (ρ : Matrix (Fin (A * B)) (Fin (A * B)) ℂ)
    (U_A : Matrix (Fin A) (Fin A) ℂ) (U_B : Matrix (Fin B) (Fin B) ℂ),
    ρ.IsDensityMatrix →
    U_A ∈ Matrix.unitaryGroup (Fin A) ℂ →
    U_B ∈ Matrix.unitaryGroup (Fin B) ℂ →
    let U := kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ)
    let V := kronProd (1 : Matrix (Fin A) (Fin A) ℂ) U_B
    S.trans (A * B) (U * ρ * Uᴴ) V * S.trans (A * B) ρ U =
      S.trans (A * B) (V * ρ * Vᴴ) U * S.trans (A * B) ρ V

/-- **Product Commutativity**: Commutativity restricted to pure product states
$\rho = |\psi_A \otimes \psi_B\rangle\langle\psi_A \otimes \psi_B|$. -/
def IsProductCommutative (S : HiddenVariableTheory) : Prop :=
  ∀ (A B : ℕ) [NeZero A] [NeZero B]
    (ψ_A : Fin A → ℂ) (ψ_B : Fin B → ℂ)
    (U_A : Matrix (Fin A) (Fin A) ℂ) (U_B : Matrix (Fin B) (Fin B) ℂ),
    (∑ i : Fin A, Complex.normSq (ψ_A i) = 1) →
    (∑ j : Fin B, Complex.normSq (ψ_B j) = 1) →
    U_A ∈ Matrix.unitaryGroup (Fin A) ℂ →
    U_B ∈ Matrix.unitaryGroup (Fin B) ℂ →
    let ρ := pureState (kronVec ψ_A ψ_B)
    let U := kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ)
    let V := kronProd (1 : Matrix (Fin A) (Fin A) ℂ) U_B
    S.trans (A * B) (U * ρ * Uᴴ) V * S.trans (A * B) ρ U =
      S.trans (A * B) (V * ρ * Vᴴ) U * S.trans (A * B) ρ V

/-- **Axiom 5' (Distributional Commutativity)**: For local unitaries $\mathcal{U}, \mathcal{V}$
and every state $\rho$,
$S(\mathcal{U}\rho\mathcal{U}^\dagger, \mathcal{V}) P(\rho, \mathcal{U}) =
S(\mathcal{V}\rho\mathcal{V}^\dagger, \mathcal{U}) P(\rho, \mathcal{V})$. -/
def IsDistributionalCommutative (S : HiddenVariableTheory) : Prop :=
  ∀ (A B : ℕ) [NeZero A] [NeZero B]
    (ρ : Matrix (Fin (A * B)) (Fin (A * B)) ℂ)
    (U_A : Matrix (Fin A) (Fin A) ℂ) (U_B : Matrix (Fin B) (Fin B) ℂ),
    ρ.IsDensityMatrix →
    U_A ∈ Matrix.unitaryGroup (Fin A) ℂ →
    U_B ∈ Matrix.unitaryGroup (Fin B) ℂ →
    let U := kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ)
    let V := kronProd (1 : Matrix (Fin A) (Fin A) ℂ) U_B
    S.trans (A * B) (U * ρ * Uᴴ) V * S.jointDist (A * B) ρ U =
      S.trans (A * B) (V * ρ * Vᴴ) U * S.jointDist (A * B) ρ V

/-- **Distributional Product Commutativity**: Distributional commutativity restricted to pure
product states $\rho = |\psi_A \otimes \psi_B\rangle\langle\psi_A \otimes \psi_B|$. -/
def IsDistributionalProductCommutative (S : HiddenVariableTheory) : Prop :=
  ∀ (A B : ℕ) [NeZero A] [NeZero B]
    (ψ_A : Fin A → ℂ) (ψ_B : Fin B → ℂ)
    (U_A : Matrix (Fin A) (Fin A) ℂ) (U_B : Matrix (Fin B) (Fin B) ℂ),
    (∑ i : Fin A, Complex.normSq (ψ_A i) = 1) →
    (∑ j : Fin B, Complex.normSq (ψ_B j) = 1) →
    U_A ∈ Matrix.unitaryGroup (Fin A) ℂ →
    U_B ∈ Matrix.unitaryGroup (Fin B) ℂ →
    let ρ := pureState (kronVec ψ_A ψ_B)
    let U := kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ)
    let V := kronProd (1 : Matrix (Fin A) (Fin A) ℂ) U_B
    S.trans (A * B) (U * ρ * Uᴴ) V * S.jointDist (A * B) ρ U =
      S.trans (A * B) (V * ρ * Vᴴ) U * S.jointDist (A * B) ρ V

/-- Commutativity implies product commutativity. -/
theorem IsCommutative.isProductCommutative {S : HiddenVariableTheory} (hS : IsCommutative S) :
    IsProductCommutative S := by
  intro A B _ _ ψ_A ψ_B U_A U_B hA hB hUA hUB
  exact hS A B (pureState (kronVec ψ_A ψ_B)) U_A U_B
    (isDensityMatrix_pureState (sum_normSq_kronVec hA hB)) hUA hUB

/-- Commutativity implies distributional commutativity. -/
theorem IsCommutative.isDistributionalCommutative {S : HiddenVariableTheory}
    (hS : IsCommutative S) : IsDistributionalCommutative S := by
  intro A B _ _ ρ U_A U_B hρ hUA hUB
  dsimp only [HiddenVariableTheory.jointDist]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS A B ρ U_A U_B hρ hUA hUB]

/-- Distributional commutativity implies distributional product commutativity. -/
theorem IsDistributionalCommutative.isDistributionalProductCommutative
    {S : HiddenVariableTheory} (hS : IsDistributionalCommutative S) :
    IsDistributionalProductCommutative S := by
  intro A B _ _ ψ_A ψ_B U_A U_B hA hB hUA hUB
  exact hS A B (pureState (kronVec ψ_A ψ_B)) U_A U_B
    (isDensityMatrix_pureState (sum_normSq_kronVec hA hB)) hUA hUB

/-- When every Born marginal entry of $\rho$ is strictly positive, transition-matrix commutativity
and distributional commutativity coincide. -/
theorem trans_comm_iff_jointDist_comm_of_pos_bornMarginal (S : HiddenVariableTheory)
    {N : ℕ} [NeZero N] {ρ U V : Matrix (Fin N) (Fin N) ℂ}
    (hpos : ∀ i : Fin N, 0 < bornMarginal ρ i) :
    S.trans N (U * ρ * Uᴴ) V * S.trans N ρ U =
      S.trans N (V * ρ * Vᴴ) U * S.trans N ρ V ↔
    S.trans N (U * ρ * Uᴴ) V * S.jointDist N ρ U =
      S.trans N (V * ρ * Vᴴ) U * S.jointDist N ρ V := by
  dsimp only [HiddenVariableTheory.jointDist]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  ext j i
  have hji := congr_fun (congr_fun h j) i
  simp only [Matrix.mul_diagonal] at hji
  exact mul_right_cancel₀ (hpos i).ne' hji

private lemma re_mul_conjTranspose_self_def {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    (U j i * Uᴴ i j).re = ‖U j i‖ ^ 2 := by
  have h := congrArg Complex.re (Complex.mul_conj (U j i))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
  exact h

/-- Any block $(I, J)$ of a unitary matrix $U$ has $|I| = |J|$. -/
theorem card_eq_of_isBlock_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {I J : Finset (Fin N)}
    (hblk : IsBlock U I J) : I.card = J.card := by
  have hrow (j : Fin N) : ∑ i : Fin N, ‖U j i‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) j) j)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at hre
    exact (Finset.sum_congr rfl fun i _ ↦ (re_mul_conjTranspose_self_def U j i).symm).trans hre
  have hcol (i : Fin N) : ∑ j : Fin N, ‖U j i‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) i) i)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at hre
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hre
    rw [← re_mul_conjTranspose_self_def U j i]
    simp [Matrix.conjTranspose_apply, mul_comm]
  have hsumI : ∑ i ∈ I, ∑ j ∈ J, ‖U j i‖ ^ 2 = (I.card : ℝ) := by
    have h1 : ∀ i ∈ I, ∑ j ∈ J, ‖U j i‖ ^ 2 = 1 := fun i hi ↦ by
      rw [Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by
        rw [(hblk.2.2 i j).1 hi hj, norm_zero, sq, mul_zero]]
      exact hcol i
    simp [Finset.sum_congr rfl h1]
  have hsumJ : ∑ j ∈ J, ∑ i ∈ I, ‖U j i‖ ^ 2 = (J.card : ℝ) := by
    have h1 : ∀ j ∈ J, ∑ i ∈ I, ‖U j i‖ ^ 2 = 1 := fun j hj ↦ by
      rw [Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
        rw [(hblk.2.2 i j).2 hi hj, norm_zero, sq, mul_zero]]
      exact hrow j
    simp [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm] at hsumI
  exact Nat.cast_injective (R := ℝ) (hsumI.symm.trans hsumJ)

/-- The product hidden-variable theory satisfies symmetry. -/
theorem isSymmetric_productTheory : IsSymmetric productTheory := by
  rw [isSymmetric_iff_submatrix]
  intro N _ ρ U _ _ σ j _
  simp only [productTheory, Matrix.of_apply, bornMarginal_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1
  simp_rw [fun k ↦ Equiv.sum_comp σ (fun l ↦ U (σ j) l * ρ l (σ k))]
  exact (Equiv.sum_comp σ
    (fun k ↦ (∑ l : Fin N, U (σ j) l * ρ l k) * star (U (σ j) k))).symm

/-- The product hidden-variable theory satisfies decomposition invariance. -/
theorem isDecompositionInvariant_productTheory : IsDecompositionInvariant productTheory := by
  intro N _ ρ U _ _ k w ψ _ hw1 _ hρ_eq
  ext j i
  simp only [productTheory, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    hρ_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    bornMarginal_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Complex.mul_re]

/-- The product hidden-variable theory satisfies commutativity. -/
theorem isCommutative_productTheory : IsCommutative productTheory := by
  intro A B _ _ ρ U_A U_B hρ hUA hUB
  let U := kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ)
  let V := kronProd (1 : Matrix (Fin A) (Fin A) ℂ) U_B
  have hUV : V * U = U * V := by
    simp only [U, V, ← mul_kronProd_mul, Matrix.one_mul, Matrix.mul_one]
  have hU : U ∈ Matrix.unitaryGroup (Fin (A * B)) ℂ :=
    kronProd_mem_unitaryGroup hUA (Submonoid.one_mem _)
  have hV : V ∈ Matrix.unitaryGroup (Fin (A * B)) ℂ :=
    kronProd_mem_unitaryGroup (Submonoid.one_mem _) hUB
  have h1 : V * (U * ρ * Uᴴ) * Vᴴ = (V * U) * ρ * (V * U)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h2 : U * (V * ρ * Vᴴ) * Uᴴ = (U * V) * ρ * (U * V)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  ext j i
  change (productTheory.trans (A * B) (U * ρ * Uᴴ) V * productTheory.trans (A * B) ρ U) j i =
    (productTheory.trans (A * B) (V * ρ * Vᴴ) U * productTheory.trans (A * B) ρ V) j i
  simp only [Matrix.mul_apply, productTheory, Matrix.of_apply, ← Finset.mul_sum,
    sum_bornMarginal (isDensityMatrix_conj_unitary hρ hU),
    sum_bornMarginal (isDensityMatrix_conj_unitary hρ hV), mul_one, h1, h2, hUV]

/-- The product hidden-variable theory does not satisfy indifference. -/
theorem not_isIndifferent_productTheory : ¬ IsIndifferent productTheory := by
  intro hind
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := pureState ![0, 1]
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_pureState (by simp [Fin.sum_univ_two])
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.one_mem _
  have hblk : IsBlock (1 : Matrix (Fin 2) (Fin 2) ℂ) {0} {0} := by
    refine ⟨by simp, by simp, fun i j ↦ ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all
  have h0 := ((hind 2 ρ 1 hρ hU {0} {0} hblk).2.2 0 1).1 (by simp) (by simp)
  simp [productTheory, ρ, pureState_apply] at h0

end HiddenVariableTheories

/-! ### Transportation polytopes and capacity constraints -/

section TransportationPolytopes

/-- The *transportation polytope* $\mathcal{T}(r, s)$ of nonnegative $N \times N$ matrices
$P_{ji}$ with column sums $\sum_j P_{ji} = r_i$ and row sums $\sum_i P_{ji} = s_j$. -/
def transportPolytope {N : ℕ} (r s : Fin N → ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {P | (∀ j i : Fin N, 0 ≤ P j i) ∧ Matrix.HasMarginals P s r}

@[simp]
theorem mem_transportPolytope {N : ℕ} {r s : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℝ} :
    P ∈ transportPolytope r s ↔ (∀ j i : Fin N, 0 ≤ P j i) ∧ Matrix.HasMarginals P s r :=
  Iff.rfl

/-- The *capacity-constrained transportation polytope* $\mathcal{T}(r, s \mid C)$ of nonnegative
$N \times N$ matrices $P_{ji}$ with column sums $r_i$, row sums $s_j$, and $P_{ji} \le C_{ji}$. -/
def cappedTransportPolytope {N : ℕ} (r s : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  {P | (∀ j i : Fin N, 0 ≤ P j i) ∧ Matrix.HasMarginals P s r ∧ ∀ j i : Fin N, P j i ≤ C j i}

@[simp]
theorem mem_cappedTransportPolytope {N : ℕ} {r s : Fin N → ℝ} {C P : Matrix (Fin N) (Fin N) ℝ} :
    P ∈ cappedTransportPolytope r s C ↔
      (∀ j i : Fin N, 0 ≤ P j i) ∧ Matrix.HasMarginals P s r ∧ ∀ j i : Fin N, P j i ≤ C j i :=
  Iff.rfl

/-- Capacity matrix $C_{ji} = 2 |U_{ji}| \sqrt{(U \rho U^\dagger)_{jj}\,\rho_{ii}}$ for the
capped Schrödinger theory. -/
noncomputable def capacityMatrix {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j i ↦ 2 * ‖U j i‖ * Real.sqrt (bornMarginal (U * ρ * Uᴴ) j * bornMarginal ρ i)

@[simp]
theorem capacityMatrix_apply {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    capacityMatrix ρ U j i =
      2 * ‖U j i‖ * Real.sqrt (bornMarginal (U * ρ * Uᴴ) j * bornMarginal ρ i) :=
  rfl

/-- Every entry of `capacityMatrix` is nonnegative. -/
theorem capacityMatrix_nonneg {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    0 ≤ capacityMatrix ρ U j i := by
  rw [capacityMatrix_apply]
  positivity

/-- The feasible polytope $\mathcal{C}(\rho, U) = \mathcal{T}(p, q \mid C)$ of the capped
Schrödinger theory. -/
noncomputable def cstPolytope {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  cappedTransportPolytope (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ)) (capacityMatrix ρ U)

@[simp]
theorem mem_cstPolytope {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ} {P : Matrix (Fin N) (Fin N) ℝ} :
    P ∈ cstPolytope ρ U ↔
      (∀ j i : Fin N, 0 ≤ P j i) ∧
      Matrix.HasMarginals P (bornMarginal (U * ρ * Uᴴ)) (bornMarginal ρ) ∧
      ∀ j i : Fin N, P j i ≤ capacityMatrix ρ U j i :=
  Iff.rfl

end TransportationPolytopes

end Papers.arxiv_2609_14519
