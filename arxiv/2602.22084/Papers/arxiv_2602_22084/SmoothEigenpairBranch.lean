module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Smooth Eigenpair Branches and Commutator Partners in the Isospectral Tangent Space

This module formalizes the diagonal tangent space characterization, commutator partner formulas,
and smooth perturbed eigenpair branch from Section 3.1 of Francesco Hrobat and Yuji Nakatsukasa,
*Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices* (`arXiv:2602.22084`):

1. **Diagonal commutator characterization and commutator partner**: characterization of matrices
   `E = D * B - B * D` in the tangent space of a diagonal matrix `D = diagonal d` with simple
   eigenvalues by `∀ i, E i i = 0`, explicit zero-diagonal partner `canonicalCommutatorPartner`,
   Moore–Penrose pseudoinverse column formula `(D - d i • 1).pinv *ᵥ E(:, i)`, and group
   inverse formula `drazinInverse (A - d i • 1) *ᵥ E x_i` for diagonalizable `A = X * D * X⁻¹`.
2. **Vector helpers, orthogonal projection, and spectral gap**: column and conjugate-row embeddings
   `colVec` and `rowVec`, orthogonal complement projection `orthProjComplement`, and spectral gap
   `eigGap d i = min_{j ≠ i} ‖d i - d j‖`.
3. **Smooth eigenpair branch and eigenvalue derivative**: construction of the smooth eigenpair
   branch `(eigBranchVal, eigBranchRightVec, eigBranchLeftVec)` for `D + t • E` via Banach
   contraction on the orthogonal complement of `e_i`, `C^∞` regularity via the implicit function
   theorem, Bauer–Fike localization `norm_sub_le_of_eigenpair`, and the left/right eigenvector
   derivative formula `dλ/dt = (y(t)^* E x(t)) / (y(t)^* x(t))`.

## Main declarations

- `canonicalCommutatorPartner`, `diagonal_mul_canonicalCommutatorPartner_sub`,
  `exists_diagonal_commutator_iff`, `pinv_diagonal`, `canonicalCommutatorPartner_col_eq_pinv`:
  diagonal tangent space characterization and explicit pseudoinverse partner formula.
- `mulVec_col_eq_drazinInverse`, `exists_commutator_and_mulVec_col_eq_drazinInverse`: group
  inverse representation for diagonalizable matrices (explicitly recording the zero-diagonal
  convention `(X⁻¹ * B * X) i i = 0` from `lem:compB`).
- `colVec`, `rowVec`, `orthProjComplement`, `eigGap`,
  `norm_colVec_canonicalCommutatorPartner_le`, `norm_rowVec_canonicalCommutatorPartner_le`,
  `eigGap_mul_norm_le_norm_diagonal_sub`, `norm_pinv_diagonal_sub_mulVec_le`: vector helpers and
  spectral gap estimates.
- `eigBranchRightVec`, `eigBranchVal`, `eigBranchLeftVec`, `eigBranchRightVec_mulVec`,
  `eigBranchLeftVec_mulVec`, `inner_eigBranchLeftVec_eigBranchRightVec_ne_zero`,
  `norm_sub_le_of_eigenpair`, `norm_eigBranchVal_sub_le`, `contDiffAt_eigBranchRightVec`,
  `contDiffAt_eigBranchLeftVec`, `contDiffAt_eigBranchVal`,
  `hasDerivAt_eigenvalue_of_eigenvectors`, `hasDerivAt_eigBranchVal`: smooth perturbed eigenpair
  curve and eigenvalue derivative formula.

## Source correspondence

- Subsection `\label{sub:preli}` (`main.tex`, lines 296–406):
  - `\label{lem:zerodiag}`: `exists_diagonal_commutator_iff`.
  - `\label{lem:compB}` and `\label{eq:Bi}`: `canonicalCommutatorPartner`,
    `diagonal_mul_canonicalCommutatorPartner_sub`, `canonicalCommutatorPartner_col_eq_pinv`.
  - `\label{lem:groupinv}`: `mulVec_col_eq_drazinInverse`,
    `exists_commutator_and_mulVec_col_eq_drazinInverse`.
  - `\label{def:t}`: `eigBranchVal`, `eigBranchRightVec`, `eigBranchLeftVec`.
  - `\label{lem:derivative}`: `hasDerivAt_eigenvalue_of_eigenvectors`, `hasDerivAt_eigBranchVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_22084

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology ComplexOrder NNReal

/-! ### Diagonal Commutators, Pseudoinverse Partner, and Group Inverse -/

section CommutatorPartner

variable {n 𝕜 : Type*} [Field 𝕜] [DecidableEq n]

/-- Explicit zero-diagonal matrix `B` solving `diagonal d * B - B * diagonal d = E` when `d` has
pairwise distinct entries and `E` has zero diagonal. -/
@[expose]
def canonicalCommutatorPartner (d : n → 𝕜) (E : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ if i = j then 0 else E i j / (d i - d j)

/-- Definitional unfolding of `canonicalCommutatorPartner`. -/
theorem canonicalCommutatorPartner_def (d : n → 𝕜) (E : Matrix n n 𝕜) :
    canonicalCommutatorPartner d E =
      Matrix.of fun i j ↦ if i = j then 0 else E i j / (d i - d j) := rfl

/-- Entrywise evaluation of `canonicalCommutatorPartner`. -/
@[simp, grind =]
theorem canonicalCommutatorPartner_apply (d : n → 𝕜) (E : Matrix n n 𝕜) (i j : n) :
    canonicalCommutatorPartner d E i j = if i = j then 0 else E i j / (d i - d j) := rfl

/-- The diagonal entries of `canonicalCommutatorPartner d E` vanish. -/
theorem canonicalCommutatorPartner_diag (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    canonicalCommutatorPartner d E i i = 0 := by simp

variable [Fintype n]

/-- If `d` has pairwise distinct entries and `E` has zero diagonal, `canonicalCommutatorPartner`
solves the commutator equation `E = diagonal d * B - B * diagonal d`. -/
theorem diagonal_mul_canonicalCommutatorPartner_sub {d : n → 𝕜} {E : Matrix n n 𝕜}
    (hd : Pairwise (fun i j ↦ d i ≠ d j)) (hE : ∀ i : n, E i i = 0) :
    E = Matrix.diagonal d * canonicalCommutatorPartner d E -
      canonicalCommutatorPartner d E * Matrix.diagonal d := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    canonicalCommutatorPartner_apply]
  split_ifs with hij
  · subst hij; simp [hE i]
  · field_simp [sub_ne_zero.mpr (hd hij)]

/-- A matrix `E` is a commutator `diagonal d * B - B * diagonal d` for a diagonal matrix with
pairwise distinct diagonal entries if and only if every diagonal entry of `E` vanishes. -/
theorem exists_diagonal_commutator_iff {d : n → 𝕜} (hd : Pairwise (fun i j ↦ d i ≠ d j))
    (E : Matrix n n 𝕜) :
    (∃ B : Matrix n n 𝕜, E = Matrix.diagonal d * B - B * Matrix.diagonal d) ↔
      ∀ i : n, E i i = 0 := by
  refine ⟨?_, fun hE ↦ ⟨canonicalCommutatorPartner d E,
    diagonal_mul_canonicalCommutatorPartner_sub hd hE⟩⟩
  rintro ⟨B, rfl⟩ i; simp [mul_comm (d i) (B i i)]

end CommutatorPartner

section PseudoinverseAndGroupInverse

private lemma diag_mul_inv_diag {n 𝕜 : Type*} [Field 𝕜] [Fintype n] [DecidableEq n] (v : n → 𝕜) :
    Matrix.diagonal v * Matrix.diagonal (fun j ↦ (v j)⁻¹) =
      Matrix.diagonal (fun j ↦ v j * (v j)⁻¹) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma inv_diag_mul_diag {n 𝕜 : Type*} [Field 𝕜] [Fintype n] [DecidableEq n] (v : n → 𝕜) :
    Matrix.diagonal (fun j ↦ (v j)⁻¹) * Matrix.diagonal v =
      Matrix.diagonal (fun j ↦ v j * (v j)⁻¹) := by
  ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]

private lemma diag_mul_inv_mul_inv {n 𝕜 : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]
    (v : n → 𝕜) :
    Matrix.diagonal v * Matrix.diagonal (fun j ↦ (v j)⁻¹) * Matrix.diagonal (fun j ↦ (v j)⁻¹) =
      Matrix.diagonal (fun j ↦ (v j)⁻¹) := by
  ext a b; by_cases hab : a = b
  · subst hab; by_cases ha : v a = 0 <;> simp [ha, mul_inv_cancel₀]
  · simp [hab]

/-- Over an `RCLike` field, the Moore–Penrose pseudoinverse of `diagonal v` is
`diagonal (fun j ↦ (v j)⁻¹)`. -/
@[simp, grind =]
theorem pinv_diagonal {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (v : n → 𝕜) :
    (Matrix.diagonal v).pinv = Matrix.diagonal (fun j ↦ (v j)⁻¹) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr ?_)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diag_mul_inv_diag]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : v i = 0 <;> simp [hi]
    · simp [hij]
  · rw [inv_diag_mul_diag]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : v i = 0 <;> simp [hi]
    · simp [hij]
  · rw [diag_mul_inv_diag]; exact Matrix.isHermitian_diagonal_of_self_adjoint _
      (funext fun i ↦ by by_cases hi : v i = 0 <;> simp [hi])
  · rw [inv_diag_mul_diag]; exact Matrix.isHermitian_diagonal_of_self_adjoint _
      (funext fun i ↦ by by_cases hi : v i = 0 <;> simp [hi])

/-- Each column `B(:, i)` of `B = canonicalCommutatorPartner d E` equals
`(diagonal d - d i • 1).pinv *ᵥ E(:, i)`. -/
theorem canonicalCommutatorPartner_col_eq_pinv {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    WithLp.toLp 2 (fun j ↦ canonicalCommutatorPartner d E j i) =
      WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
        (E *ᵥ Pi.single i 1)) := by
  have hdiag : Matrix.diagonal d - d i • (1 : Matrix n n 𝕜) =
      Matrix.diagonal (fun j ↦ d j - d i) := by ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hdiag, pinv_diagonal]; ext j
  simp only [canonicalCommutatorPartner_apply, Matrix.mulVec_diagonal, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply]
  by_cases hj : j = i <;> simp [hj, div_eq_inv_mul]

private lemma drazinInverse_conj_diagonal {n 𝕜 : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]
    (X Xinv : Matrix n n 𝕜) (hXX' : Xinv * X = 1) (v : n → 𝕜) :
    drazinInverse (X * Matrix.diagonal v * Xinv) =
      X * Matrix.diagonal (fun j ↦ (v j)⁻¹) * Xinv := by
  set D := Matrix.diagonal v; set Dinv := Matrix.diagonal (fun j ↦ (v j)⁻¹)
  have h12 : (X * D * Xinv) * (X * Dinv * Xinv) = X * (D * Dinv) * Xinv := by
    calc (X * D * Xinv) * (X * Dinv * Xinv) = X * D * (Xinv * X) * Dinv * Xinv := by
          simp only [Matrix.mul_assoc]
      _ = X * (D * Dinv) * Xinv := by rw [hXX', Matrix.mul_one, Matrix.mul_assoc X D Dinv]
  have h21 : (X * Dinv * Xinv) * (X * D * Xinv) = X * (D * Dinv) * Xinv := by
    calc (X * Dinv * Xinv) * (X * D * Xinv) = X * Dinv * (Xinv * X) * D * Xinv := by
          simp only [Matrix.mul_assoc]
      _ = X * (Dinv * D) * Xinv := by rw [hXX', Matrix.mul_one, Matrix.mul_assoc X Dinv D]
      _ = X * (D * Dinv) * Xinv := by rw [inv_diag_mul_diag, diag_mul_inv_diag]
  symm; refine Matrix.eq_drazinInverse_of_group_inverse ?_ ?_ (h12.trans h21.symm)
  · rw [h12]
    calc (X * (D * Dinv) * Xinv) * (X * D * Xinv)
        = X * (D * Dinv) * (Xinv * X) * D * Xinv := by simp only [Matrix.mul_assoc]
      _ = X * (D * Dinv * D) * Xinv := by rw [hXX', Matrix.mul_one, Matrix.mul_assoc X (D * Dinv) D]
      _ = X * D * Xinv := by
            congr 1; ext a b; by_cases hab : a = b
            · subst hab; by_cases ha : v a = 0 <;> simp [D, Dinv, ha]
            · simp [D, Dinv]
  · rw [h21]
    calc (X * (D * Dinv) * Xinv) * (X * Dinv * Xinv)
        = X * (D * Dinv) * (Xinv * X) * Dinv * Xinv := by simp only [Matrix.mul_assoc]
      _ = X * (D * Dinv * Dinv) * Xinv := by
            rw [hXX', Matrix.mul_one, Matrix.mul_assoc X (D * Dinv) Dinv]
      _ = X * Dinv * Xinv := by rw [diag_mul_inv_mul_inv]

/-- Group-inverse representation `B x_i = drazinInverse (A - d i • 1) *ᵥ E x_i` for a
diagonalizable matrix `A = X * diagonal d * Xinv` with distinct eigenvalues, where `x_i` is the
`i`-th column of `X` and `(Xinv * B * X) i i = 0`. -/
theorem mulVec_col_eq_drazinInverse {n 𝕜 : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]
    {A X Xinv E B : Matrix n n 𝕜} {d : n → 𝕜} (hA : A = X * Matrix.diagonal d * Xinv)
    (hXX : X * Xinv = 1) (hXX' : Xinv * X = 1) (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (hE : E = A * B - B * A) (i : n) (hBdiag : (Xinv * B * X) i i = 0) :
    B *ᵥ (fun r ↦ X r i) = drazinInverse (A - d i • (1 : Matrix n n 𝕜)) *ᵥ
      (E *ᵥ (fun r ↦ X r i)) := by
  have hcol : (fun r ↦ X r i) = X *ᵥ Pi.single i 1 := by ext r; simp
  have hAdi : A - d i • (1 : Matrix n n 𝕜) = X * Matrix.diagonal (fun j ↦ d j - d i) * Xinv := by
    rw [hA]
    calc X * Matrix.diagonal d * Xinv - d i • (1 : Matrix n n 𝕜)
        = X * (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) * Xinv := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              hXX]
      _ = X * Matrix.diagonal (fun j ↦ d j - d i) * Xinv := by
            congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  let B₀ : Matrix n n 𝕜 := Xinv * B * X; let E₀ : Matrix n n 𝕜 := Xinv * E * X
  have hE₀ : E₀ = Matrix.diagonal d * B₀ - B₀ * Matrix.diagonal d := by
    dsimp [E₀, B₀]; rw [hE, hA]
    calc Xinv * ((X * Matrix.diagonal d * Xinv) * B - B * (X * Matrix.diagonal d * Xinv)) * X
        = (Xinv * X) * Matrix.diagonal d * (Xinv * B * X) -
            (Xinv * B * X) * Matrix.diagonal d * (Xinv * X) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal d * B₀ - B₀ * Matrix.diagonal d := by
            rw [hXX', Matrix.one_mul, Matrix.mul_one]
  have hinner : Matrix.diagonal (fun j ↦ (d j - d i)⁻¹) *ᵥ (E₀ *ᵥ Pi.single i 1) =
      B₀ *ᵥ Pi.single i 1 := by
    ext j; simp only [Matrix.mulVec_diagonal, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply]
    rw [hE₀]; simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hj : j = i
    · subst hj; have hB0 : B₀ j j = 0 := hBdiag; simp [hB0]
    · rw [mul_comm (B₀ j i) (d i), ← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr (hd hj))]
  rw [hcol, hAdi, drazinInverse_conj_diagonal X Xinv hXX']
  calc B *ᵥ (X *ᵥ Pi.single i 1)
      = ((X * Xinv) * (B * X)) *ᵥ Pi.single i 1 := by rw [hXX, Matrix.one_mul, Matrix.mulVec_mulVec]
    _ = X *ᵥ (B₀ *ᵥ Pi.single i 1) := by simp only [B₀, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = X *ᵥ (Matrix.diagonal (fun j ↦ (d j - d i)⁻¹) *ᵥ (E₀ *ᵥ Pi.single i 1)) := by rw [hinner]
    _ = (X * Matrix.diagonal (fun j ↦ (d j - d i)⁻¹) * Xinv) *ᵥ (E *ᵥ (X *ᵥ Pi.single i 1)) := by
          simp only [E₀, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Whenever `E` lies in the tangent space of a diagonalizable matrix `A = X * diagonal d * Xinv`
with distinct eigenvalues, there exists a commutator partner `B` satisfying `E = A * B - B * A` and
`B x_i = drazinInverse (A - d i • 1) *ᵥ E x_i` for every column `x_i` of `X`. -/
theorem exists_commutator_and_mulVec_col_eq_drazinInverse {n 𝕜 : Type*} [Field 𝕜] [Fintype n]
    [DecidableEq n] {A X Xinv E : Matrix n n 𝕜} {d : n → 𝕜}
    (hA : A = X * Matrix.diagonal d * Xinv) (hXX : X * Xinv = 1) (hXX' : Xinv * X = 1)
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) (hE : ∃ B₀ : Matrix n n 𝕜, E = A * B₀ - B₀ * A) :
    ∃ B : Matrix n n 𝕜, E = A * B - B * A ∧
      ∀ i : n, B *ᵥ (fun r ↦ X r i) = drazinInverse (A - d i • (1 : Matrix n n 𝕜)) *ᵥ
        (E *ᵥ (fun r ↦ X r i)) := by
  obtain ⟨B₁, hB₁⟩ := hE; let E₀ : Matrix n n 𝕜 := Xinv * E * X
  have hE₀_comm : ∃ B₀ : Matrix n n 𝕜, E₀ = Matrix.diagonal d * B₀ - B₀ * Matrix.diagonal d := by
    refine ⟨Xinv * B₁ * X, ?_⟩; dsimp [E₀]; rw [hB₁, hA]
    calc Xinv * ((X * Matrix.diagonal d * Xinv) * B₁ - B₁ * (X * Matrix.diagonal d * Xinv)) * X
        = (Xinv * X) * Matrix.diagonal d * (Xinv * B₁ * X) -
            (Xinv * B₁ * X) * Matrix.diagonal d * (Xinv * X) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal d * (Xinv * B₁ * X) - (Xinv * B₁ * X) * Matrix.diagonal d := by
            rw [hXX', Matrix.one_mul, Matrix.mul_one]
  let B₀ : Matrix n n 𝕜 := canonicalCommutatorPartner d E₀
  have hB₀ : E₀ = Matrix.diagonal d * B₀ - B₀ * Matrix.diagonal d :=
    diagonal_mul_canonicalCommutatorPartner_sub hd
      ((exists_diagonal_commutator_iff hd E₀).mp hE₀_comm)
  let B : Matrix n n 𝕜 := X * B₀ * Xinv
  have hAB : E = A * B - B * A := by
    rw [hA]
    calc E = (X * Xinv) * E * (X * Xinv) := by rw [hXX, Matrix.one_mul, Matrix.mul_one]
      _ = X * (Matrix.diagonal d * B₀ - B₀ * Matrix.diagonal d) * Xinv := by
            rw [← hB₀]; simp only [E₀, Matrix.mul_assoc]
      _ = X * Matrix.diagonal d * B₀ * Xinv - X * B₀ * Matrix.diagonal d * Xinv := by
            rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = X * Matrix.diagonal d * (Xinv * X) * B₀ * Xinv -
            X * B₀ * (Xinv * X) * Matrix.diagonal d * Xinv := by
              rw [hXX', Matrix.mul_one, Matrix.mul_one]
      _ = (X * Matrix.diagonal d * Xinv) * (X * B₀ * Xinv) -
            (X * B₀ * Xinv) * (X * Matrix.diagonal d * Xinv) := by simp only [Matrix.mul_assoc]
  refine ⟨B, hAB, fun i ↦ mulVec_col_eq_drazinInverse hA hXX hXX' hd hAB i ?_⟩
  have hXBX : Xinv * B * X = B₀ := by
    calc Xinv * (X * B₀ * Xinv) * X = (Xinv * X) * B₀ * (Xinv * X) := by
          simp only [Matrix.mul_assoc]
      _ = B₀ := by rw [hXX', Matrix.one_mul, Matrix.mul_one]
  rw [hXBX]; exact canonicalCommutatorPartner_diag d E₀ i

end PseudoinverseAndGroupInverse

/-! ### Vector Helpers, Orthogonal Complement Projection, and Spectral Gap -/

section VectorAndSpectralGap

/-- The `j`-th column of `M : Matrix m n 𝕜` viewed in `EuclideanSpace 𝕜 m`. -/
@[expose]
def colVec {m n 𝕜 : Type*} (M : Matrix m n 𝕜) (j : n) : EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 (fun i ↦ M i j)

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {m n 𝕜 : Type*} (M : Matrix m n 𝕜) (j : n) :
    colVec M j = WithLp.toLp 2 (fun i ↦ M i j) := rfl

/-- Entrywise evaluation of `colVec`. -/
@[simp, grind =]
theorem colVec_apply {m n 𝕜 : Type*} (M : Matrix m n 𝕜) (j : n) (i : m) : colVec M j i = M i j :=
  rfl

/-- Conjugate-transposed `i`-th row of `M : Matrix m n 𝕜` viewed in `EuclideanSpace 𝕜 n`, so that
`⟪rowVec M i, x⟫_𝕜 = (M *ᵥ x.ofLp) i`. -/
@[expose]
def rowVec {m n 𝕜 : Type*} [Star 𝕜] (M : Matrix m n 𝕜) (i : m) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 (fun j ↦ star (M i j))

/-- Definitional unfolding of `rowVec`. -/
theorem rowVec_def {m n 𝕜 : Type*} [Star 𝕜] (M : Matrix m n 𝕜) (i : m) :
    rowVec M i = WithLp.toLp 2 (fun j ↦ star (M i j)) := rfl

/-- Entrywise evaluation of `rowVec`. -/
@[simp, grind =]
theorem rowVec_apply {m n 𝕜 : Type*} [Star 𝕜] (M : Matrix m n 𝕜) (i : m) (j : n) :
    rowVec M i j = star (M i j) := rfl

/-- `rowVec M i` equals `colVec Mᴴ i`. -/
theorem rowVec_eq_colVec_conjTranspose {m n 𝕜 : Type*} [Star 𝕜] (M : Matrix m n 𝕜) (i : m) :
    rowVec M i = colVec Mᴴ i := rfl

/-- Inner product with `rowVec M i` computes the `i`-th coordinate of `M *ᵥ x.ofLp`. -/
@[simp]
theorem inner_rowVec {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (M : Matrix m n 𝕜) (i : m)
    (x : EuclideanSpace 𝕜 n) : ⟪rowVec M i, x⟫_𝕜 = (M *ᵥ x.ofLp) i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, ← RCLike.star_def, star_star,
    Matrix.mulVec, dotProduct]
  simp_rw [mul_comm]

/-- Orthogonal projection `Π_i[z] = (I - e_i e_i^*) z` onto the coordinate hyperplane `z i = 0`. -/
@[expose]
def orthProjComplement {n 𝕜 : Type*} [Zero 𝕜] [DecidableEq n]
    (i : n) (z : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 (fun j ↦ if j = i then 0 else z j)

/-- Definitional unfolding of `orthProjComplement`. -/
theorem orthProjComplement_def {n 𝕜 : Type*} [Zero 𝕜] [DecidableEq n]
    (i : n) (z : EuclideanSpace 𝕜 n) :
    orthProjComplement i z = WithLp.toLp 2 (fun j ↦ if j = i then 0 else z j) := rfl

/-- Entrywise evaluation of `orthProjComplement`. -/
@[simp, grind =]
theorem orthProjComplement_apply {n 𝕜 : Type*} [Zero 𝕜] [DecidableEq n]
    (i : n) (z : EuclideanSpace 𝕜 n) (j : n) :
    orthProjComplement i z j = if j = i then 0 else z j := rfl

/-- Explicit rank-one formula `Π_i[z] = z - ⟪e_i, z⟫_𝕜 • e_i`. -/
theorem orthProjComplement_eq_sub_inner {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (i : n) (z : EuclideanSpace 𝕜 n) :
    orthProjComplement i z =
      z - ⟪WithLp.toLp 2 (Pi.single i (1 : 𝕜)), z⟫_𝕜 • WithLp.toLp 2 (Pi.single i (1 : 𝕜)) := by
  ext j; by_cases hj : j = i
  · subst hj; simp [PiLp.inner_apply, RCLike.inner_apply]
  · simp [hj]

/-- `orthProjComplement i` is a contraction in the Euclidean norm. -/
theorem norm_orthProjComplement_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (i : n) (z : EuclideanSpace 𝕜 n) : ‖orthProjComplement i z‖ ≤ ‖z‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_; by_cases hj : j = i <;> simp [hj]

/-- Every column of `M : Matrix m n 𝕜` has Euclidean norm bounded by `‖M‖`. -/
theorem norm_colVec_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) (j : n) : ‖colVec M j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace 𝕜 n := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hcol : colVec M j = WithLp.toLp 2 (M *ᵥ e.ofLp) := by ext i; simp [e, Matrix.mulVec_single]
  rw [hcol]; simpa [he] using M.l2_opNorm_mulVec e

/-- Every conjugate-transposed row `rowVec M i` has Euclidean norm bounded by `‖M‖`. -/
theorem norm_rowVec_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) (i : m) : ‖rowVec M i‖ ≤ ‖M‖ := by
  classical
  rw [rowVec_eq_colVec_conjTranspose, ← Matrix.l2_opNorm_conjTranspose M]; exact norm_colVec_le Mᴴ i

/-- Spectral gap `η_i = min_{j ≠ i} ‖d i - d j‖` associated with the `i`-th diagonal entry. -/
@[expose]
def eigGap {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
    (d : n → 𝕜) (i : n) : ℝ :=
  (Finset.univ.erase i).inf'
    ⟨(exists_ne i).choose, Finset.mem_erase.mpr ⟨(exists_ne i).choose_spec, Finset.mem_univ _⟩⟩
    fun j ↦ ‖d i - d j‖

/-- Definitional unfolding of `eigGap`. -/
theorem eigGap_def {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
    (d : n → 𝕜) (i : n) :
    eigGap d i = (Finset.univ.erase i).inf'
      ⟨(exists_ne i).choose, Finset.mem_erase.mpr ⟨(exists_ne i).choose_spec, Finset.mem_univ _⟩⟩
      fun j ↦ ‖d i - d j‖ := rfl

/-- For every `j ≠ i`, `eigGap d i ≤ ‖d i - d j‖`. -/
theorem eigGap_le_norm_sub {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
    (d : n → 𝕜) {i j : n} (hij : j ≠ i) : eigGap d i ≤ ‖d i - d j‖ :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

/-- `eigGap d i` is always nonnegative. -/
theorem eigGap_nonneg {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
    (d : n → 𝕜) (i : n) : 0 ≤ eigGap d i :=
  Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _

/-- When `d` has pairwise distinct entries, `eigGap d i > 0`. -/
theorem eigGap_pos {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
    {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b)) (i : n) : 0 < eigGap d i :=
  (Finset.lt_inf'_iff _).mpr fun _ hj ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hd (Finset.mem_erase.mp hj).1.symm))

/-- Conjugating `d` preserves `eigGap`. -/
theorem eigGap_conj {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
    (d : n → 𝕜) (i : n) : eigGap (star ∘ d) i = eigGap d i := by
  simp only [eigGap_def]; congr 1; ext j
  rw [Function.comp_apply, Function.comp_apply, ← star_sub, norm_star]

/-- Conjugating `d` via `starRingEnd` preserves `eigGap`. -/
@[simp]
theorem eigGap_starRingEnd {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
    (d : n → 𝕜) (i : n) : eigGap (starRingEnd 𝕜 ∘ d) i = eigGap d i :=
  eigGap_conj d i

/-- Bound `‖B(:, i)‖ ≤ ‖E‖ / eigGap d i` for `B = canonicalCommutatorPartner d E`. -/
theorem norm_colVec_canonicalCommutatorPartner_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Nontrivial n] {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) :
    ‖colVec (canonicalCommutatorPartner d E) i‖ ≤ ‖E‖ / eigGap d i := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq, div_pow]
  have hsum : ∑ j : n, ‖colVec (canonicalCommutatorPartner d E) i j‖ ^ 2 ≤
      ∑ j : n, ‖E j i‖ ^ 2 / eigGap d i ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp only [colVec_apply, canonicalCommutatorPartner_apply, ↓reduceIte, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have hle : eigGap d i ≤ ‖d j - d i‖ := norm_sub_rev (d i) (d j) ▸ eigGap_le_norm_sub d hj
      simp only [colVec_apply, canonicalCommutatorPartner_apply, hj, ↓reduceIte, norm_div, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hgap)
        ((sq_le_sq₀ hgap.le (norm_nonneg _)).mpr hle)
  have hcol : ∑ j : n, ‖E j i‖ ^ 2 = ‖colVec E i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  calc ∑ j : n, ‖colVec (canonicalCommutatorPartner d E) i j‖ ^ 2
      ≤ ∑ j : n, ‖E j i‖ ^ 2 / eigGap d i ^ 2 := hsum
    _ = ‖colVec E i‖ ^ 2 / eigGap d i ^ 2 := by rw [← Finset.sum_div, hcol]
    _ ≤ ‖E‖ ^ 2 / eigGap d i ^ 2 := by gcongr; exact norm_colVec_le E i

/-- Bound `‖B(i, :)‖ ≤ ‖E‖ / eigGap d i` for `B = canonicalCommutatorPartner d E`. -/
theorem norm_rowVec_canonicalCommutatorPartner_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Nontrivial n] {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) :
    ‖rowVec (canonicalCommutatorPartner d E) i‖ ≤ ‖E‖ / eigGap d i := by
  have hrow : rowVec (canonicalCommutatorPartner d E) i =
      - colVec (canonicalCommutatorPartner (star ∘ d) Eᴴ) i := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp only [rowVec_apply, canonicalCommutatorPartner_apply, hj, Ne.symm hj, ↓reduceIte,
        PiLp.neg_apply, colVec_apply, Matrix.conjTranspose_apply, Function.comp_apply]
      rw [star_div₀, star_sub, ← neg_sub (star (d j)) (star (d i)), div_neg]
  rw [hrow, norm_neg]
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have h1 := norm_colVec_canonicalCommutatorPartner_le hd' Eᴴ i
  rwa [Matrix.l2_opNorm_conjTranspose, eigGap_conj] at h1

/-- Lower bound `eigGap d i * ‖v‖ ≤ ‖(diagonal d - d i • 1) *ᵥ v‖` for any vector `v` with
`v i = 0`. -/
theorem eigGap_mul_norm_le_norm_diagonal_sub {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] (d : n → 𝕜) {i : n} {v : EuclideanSpace 𝕜 n} (hv : v i = 0) :
    eigGap d i * ‖v‖ ≤ ‖WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
      v.ofLp)‖ := by
  have hgap : 0 ≤ eigGap d i := eigGap_nonneg d i
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [hv]
  · have hle : eigGap d i ≤ ‖d j - d i‖ := norm_sub_rev (d i) (d j) ▸ eigGap_le_norm_sub d hj
    have hcoord : (WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ v.ofLp)) j =
        (d j - d i) * v j := by
      simp [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, sub_mul]
    rw [hcoord, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hgap (norm_nonneg _)).mpr hle) (sq_nonneg _)

/-- Upper bound `‖(diagonal d - d i • 1).pinv *ᵥ w‖ ≤ ‖w‖ / eigGap d i` when `0 < eigGap d i`. -/
theorem norm_pinv_diagonal_sub_mulVec_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {i : n} (hgap : 0 < eigGap d i) (w : EuclideanSpace 𝕜 n) :
    ‖WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ w.ofLp)‖ ≤
      ‖w‖ / eigGap d i := by
  have hdiag : Matrix.diagonal d - d i • (1 : Matrix n n 𝕜) =
      Matrix.diagonal (fun j ↦ d j - d i) := by ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hdiag, pinv_diagonal]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [div_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [Matrix.mulVec_diagonal, sub_self, inv_zero, zero_mul, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · have hle : eigGap d i ≤ ‖d j - d i‖ := norm_sub_rev (d i) (d j) ▸ eigGap_le_norm_sub d hj
    simp only [Matrix.mulVec_diagonal, norm_mul, norm_inv, mul_pow, inv_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hgap) ((sq_le_sq₀ hgap.le (norm_nonneg _)).mpr hle)) (sq_nonneg _)

end VectorAndSpectralGap

/-! ### Smooth Eigenpair Branch and Eigenvalue Derivative -/

section SmoothEigenpairBranch

@[nolint unusedArguments]
private def orthComplementSubmodule (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] (i : n) :
    Submodule 𝕜 (EuclideanSpace 𝕜 n) where
  carrier := {v : EuclideanSpace 𝕜 n | v i = 0}
  zero_mem' := rfl
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
  smul_mem' c _ ha := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero]

private instance instCompleteSpaceOrthComplement {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (i : n) :
    CompleteSpace (orthComplementSubmodule 𝕜 n i) :=
  (isClosed_eq (PiLp.continuous_apply 2 (fun _ : n ↦ 𝕜) i) continuous_const).isComplete
    |>.completeSpace_coe

private instance instCompleteSpaceOrthClosedBall {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (i : n) : CompleteSpace (Metric.closedBall (0 : orthComplementSubmodule 𝕜 n i) 1) :=
  Metric.isClosed_closedBall.isComplete.completeSpace_coe

private instance instNonemptyOrthClosedBall {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (i : n) :
    Nonempty (Metric.closedBall (0 : orthComplementSubmodule 𝕜 n i) 1) :=
  ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

private noncomputable def mulVecRealCLM {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 m :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun r v ↦ by
        ext j; simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
    ‖A‖ fun v ↦ A.l2_opNorm_mulVec v

private noncomputable def resolventShiftOp {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (i : n) : EuclideanSpace 𝕜 n →L[𝕜] orthComplementSubmodule 𝕜 n i := by
  refine LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨WithLp.toLp 2 (fun j ↦ if j = i then 0 else (d j - d i)⁻¹ * w j),
        by change (WithLp.toLp 2 (fun j ↦ if j = i then (0 : 𝕜) else (d j - d i)⁻¹ * w j)) i = 0
           simp⟩
      map_add' := fun x y ↦ by ext j; by_cases hj : j = i <;> simp [hj, mul_add]
      map_smul' := fun c x ↦ by ext j; by_cases hj : j = i <;> simp [hj, mul_left_comm] }
    (∑ j : n, ‖(d j - d i)⁻¹‖) fun w ↦ ?_
  change ‖WithLp.toLp 2 (fun j ↦ if j = i then (0 : 𝕜) else (d j - d i)⁻¹ * w j)‖ ≤
    (∑ j : n, ‖(d j - d i)⁻¹‖) * ‖w‖
  have h1 : ‖WithLp.toLp 2 (fun j ↦ if j = i then (0 : 𝕜) else (d j - d i)⁻¹ * w j)‖
      ≤ ∑ j : n, ‖if j = i then (0 : 𝕜) else (d j - d i)⁻¹ * w j‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  refine h1.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp only [hj, ↓reduceIte, norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (norm_nonneg _)

@[simp]
private lemma resolventShiftOp_apply {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (i : n) (w : EuclideanSpace 𝕜 n) (j : n) :
    ((resolventShiftOp d i w : orthComplementSubmodule 𝕜 n i) : EuclideanSpace 𝕜 n) j =
      if j = i then 0 else (d j - d i)⁻¹ * w j := rfl

private lemma norm_resolventShiftOp_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {i : n} (hgap : 0 < eigGap d i) (w : EuclideanSpace 𝕜 n) :
    ‖resolventShiftOp d i w‖ ≤ (eigGap d i)⁻¹ * ‖w‖ := by
  change ‖(resolventShiftOp d i w : EuclideanSpace 𝕜 n)‖ ≤ (eigGap d i)⁻¹ * ‖w‖
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [resolventShiftOp_apply, ↓reduceIte, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · have hle : eigGap d i ≤ ‖d j - d i‖ := norm_sub_rev (d i) (d j) ▸ eigGap_le_norm_sub d hj
    have hinv : ‖(d j - d i)⁻¹‖ ≤ (eigGap d i)⁻¹ := by rw [norm_inv]; exact inv_anti₀ hgap hle
    simp only [resolventShiftOp_apply, hj, ↓reduceIte, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hgap.le)).mpr hinv)
      (sq_nonneg _)

private lemma diagonal_sub_mulVec_resolventShiftOp {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (i : n) (w : EuclideanSpace 𝕜 n) :
    (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
        ((resolventShiftOp d i w : orthComplementSubmodule 𝕜 n i) : EuclideanSpace 𝕜 n).ofLp =
      (orthProjComplement i w).ofLp := by
  ext j
  simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, orthProjComplement_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp only [hj, ↓reduceIte, resolventShiftOp_apply]
    rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hd hj)), one_mul]

private noncomputable def branchStepMap {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ)
    (v : orthComplementSubmodule 𝕜 n i) : orthComplementSubmodule 𝕜 n i :=
  t • resolventShiftOp d i
    ((E *ᵥ (v : EuclideanSpace 𝕜 n).ofLp) i • (v : EuclideanSpace 𝕜 n) -
      WithLp.toLp 2 (E *ᵥ (v : EuclideanSpace 𝕜 n).ofLp) - colVec E i)

private lemma norm_branchLin_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (E : Matrix n n 𝕜) (i : n) {u v : EuclideanSpace 𝕜 n} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h : EuclideanSpace 𝕜 n) :
    ‖(E *ᵥ h.ofLp) i • u + (E *ᵥ v.ofLp) i • h - WithLp.toLp 2 (E *ᵥ h.ofLp)‖ ≤
      3 * ‖E‖ * ‖h‖ := by
  have ht1 : ‖(E *ᵥ h.ofLp) i • u‖ ≤ ‖E‖ * ‖h‖ := by
    rw [norm_smul]; exact (mul_le_mul ((PiLp.norm_apply_le (WithLp.toLp 2 (E *ᵥ h.ofLp)) i).trans
      (E.l2_opNorm_mulVec h)) hu (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have ht2 : ‖(E *ᵥ v.ofLp) i • h‖ ≤ ‖E‖ * ‖h‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (((PiLp.norm_apply_le (WithLp.toLp 2
      (E *ᵥ v.ofLp)) i).trans (E.l2_opNorm_mulVec v)).trans (mul_le_of_le_one_right
      (norm_nonneg E) hv)) (norm_nonneg h)
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add ht1 ht2) (E.l2_opNorm_mulVec h)).trans_eq (by ring))

private lemma norm_branchStepMap_sub_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {i : n} (hgap : 0 < eigGap d i) (E : Matrix n n 𝕜) (t : ℝ)
    {u v : orthComplementSubmodule 𝕜 n i} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖branchStepMap d E i t u - branchStepMap d E i t v‖ ≤
      (3 * |t| * ‖E‖ / eigGap d i) * ‖u - v‖ := by
  set diff : EuclideanSpace 𝕜 n := (u : EuclideanSpace 𝕜 n) - (v : EuclideanSpace 𝕜 n)
  have hdiff : branchStepMap d E i t u - branchStepMap d E i t v =
      t • resolventShiftOp d i ((E *ᵥ diff.ofLp) i • (u : EuclideanSpace 𝕜 n) +
        (E *ᵥ (v : EuclideanSpace 𝕜 n).ofLp) i • diff - WithLp.toLp 2 (E *ᵥ diff.ofLp)) := by
    simp only [branchStepMap, ← smul_sub, ← map_sub]; congr 2; ext j
    simp only [diff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_resolventShiftOp_le hgap _).trans
    (mul_le_mul_of_nonneg_left (norm_branchLin_le E i hu hv diff) (inv_nonneg.mpr hgap.le)))
    (abs_nonneg t)).trans_eq (by change _ = (3 * |t| * ‖E‖ / eigGap d i) * ‖diff‖; ring)

private lemma norm_branchStepMap_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {i : n} (hgap : 0 < eigGap d i) (E : Matrix n n 𝕜) (t : ℝ)
    {v : orthComplementSubmodule 𝕜 n i} (hv : ‖v‖ ≤ 1) :
    ‖branchStepMap d E i t v‖ ≤ 3 * |t| * ‖E‖ / eigGap d i := by
  have ha : ‖(E *ᵥ v.1.ofLp) i • v.1‖ ≤ ‖E‖ := by
    rw [norm_smul]; exact (mul_le_mul (((PiLp.norm_apply_le (WithLp.toLp 2 (E *ᵥ v.1.ofLp)) i).trans
      (E.l2_opNorm_mulVec v.1)).trans (mul_le_of_le_one_right (norm_nonneg E) hv))
      hv (norm_nonneg _) (norm_nonneg E)).trans_eq (mul_one _)
  have hb : ‖WithLp.toLp 2 (E *ᵥ v.1.ofLp)‖ ≤ ‖E‖ :=
    (E.l2_opNorm_mulVec v.1).trans (mul_le_of_le_one_right (norm_nonneg E) hv)
  have hw : ‖(E *ᵥ v.1.ofLp) i • v.1 - WithLp.toLp 2 (E *ᵥ v.1.ofLp) - colVec E i‖ ≤ 3 * ‖E‖ :=
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ha hb) (norm_colVec_le E i)).trans_eq (by ring))
  change ‖t • resolventShiftOp d i _‖ ≤ _; rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_resolventShiftOp_le hgap _).trans
    (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hgap.le))) (abs_nonneg t)).trans_eq (by ring)

private lemma branchStepMap_mapsTo {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {E : Matrix n n 𝕜} {i : n} {t : ℝ}
    (ht : Pairwise (fun a b ↦ d a ≠ d b) ∧ 3 * |t| * ‖E‖ < eigGap d i) :
    Set.MapsTo (branchStepMap d E i t)
      (Metric.closedBall (0 : orthComplementSubmodule 𝕜 n i) 1)
      (Metric.closedBall (0 : orthComplementSubmodule 𝕜 n i) 1) := fun v hv ↦ by
  rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  exact (norm_branchStepMap_le (eigGap_pos ht.1 i) E t hv).trans
    ((div_lt_one (eigGap_pos ht.1 i)).mpr ht.2).le

private lemma contractingWith_branchStepMap {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {E : Matrix n n 𝕜} {i : n} {t : ℝ}
    (ht : Pairwise (fun a b ↦ d a ≠ d b) ∧ 3 * |t| * ‖E‖ < eigGap d i) :
    ContractingWith
      (⟨3 * |t| * ‖E‖ / eigGap d i, div_nonneg (by positivity) (eigGap_nonneg d i)⟩ : NNReal)
      ((branchStepMap_mapsTo ht).restrict (branchStepMap d E i t) _ _) := by
  have hgap : 0 < eigGap d i := eigGap_pos ht.1 i
  refine ⟨(div_lt_one hgap).mpr ht.2, fun u v ↦ ?_⟩
  rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, Subtype.dist_eq, dist_eq_norm,
    dist_eq_norm]
  let k : NNReal := ⟨3 * |t| * ‖E‖ / eigGap d i, div_nonneg (by positivity) (eigGap_nonneg d i)⟩
  have hk : (k : ENNReal) = ENNReal.ofReal (3 * |t| * ‖E‖ / eigGap d i) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  change ENNReal.ofReal ‖(branchStepMap d E i t u.1 : EuclideanSpace 𝕜 n) -
      (branchStepMap d E i t v.1 : EuclideanSpace 𝕜 n)‖ ≤
    (k : ENNReal) * ENNReal.ofReal ‖u.1.1 - v.1.1‖
  rw [hk, ← ENNReal.ofReal_mul (div_nonneg (by positivity) hgap.le)]
  exact ENNReal.ofReal_le_ofReal (norm_branchStepMap_sub_le hgap E t
    (mem_closedBall_zero_iff.mp u.2) (mem_closedBall_zero_iff.mp v.2))

private noncomputable def branchFixedShift {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ)
    (ht : Pairwise (fun a b ↦ d a ≠ d b) ∧ 3 * |t| * ‖E‖ < eigGap d i) :
    orthComplementSubmodule 𝕜 n i :=
  ((contractingWith_branchStepMap ht).fixedPoint _).1

private lemma branchFixedShift_isFixedPt {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {E : Matrix n n 𝕜} {i : n} {t : ℝ}
    (ht : Pairwise (fun a b ↦ d a ≠ d b) ∧ 3 * |t| * ‖E‖ < eigGap d i) :
    branchStepMap d E i t (branchFixedShift d E i t ht) = branchFixedShift d E i t ht :=
  congrArg Subtype.val ((contractingWith_branchStepMap ht).fixedPoint_isFixedPt)

private lemma norm_branchFixedShift_lt_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {E : Matrix n n 𝕜} {i : n} {t : ℝ}
    (ht : Pairwise (fun a b ↦ d a ≠ d b) ∧ 3 * |t| * ‖E‖ < eigGap d i) :
    ‖branchFixedShift d E i t ht‖ < 1 := by
  have hmem : ‖branchFixedShift d E i t ht‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp ((contractingWith_branchStepMap ht).fixedPoint _).2
  rw [← branchFixedShift_isFixedPt ht]
  exact (norm_branchStepMap_le (eigGap_pos ht.1 i) E t hmem).trans_lt
    ((div_lt_one (eigGap_pos ht.1 i)).mpr ht.2)

private lemma eq_branchFixedShift_of_isFixedPt {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] {d : n → 𝕜} {E : Matrix n n 𝕜} {i : n} {t : ℝ}
    (ht : Pairwise (fun a b ↦ d a ≠ d b) ∧ 3 * |t| * ‖E‖ < eigGap d i)
    {w : orthComplementSubmodule 𝕜 n i} (hw_norm : ‖w‖ ≤ 1)
    (hw_fix : branchStepMap d E i t w = w) :
    w = branchFixedShift d E i t ht :=
  congrArg Subtype.val ((contractingWith_branchStepMap ht).fixedPoint_unique
    (Subtype.ext hw_fix : Function.IsFixedPt _ ⟨w, mem_closedBall_zero_iff.mpr hw_norm⟩))

/-- Conjugate transpose of `diagonal d + (t : 𝕜) • E` for real `t`. -/
theorem conjTranspose_diagonal_add_smul {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (t : ℝ) :
    (Matrix.diagonal d + (t : 𝕜) • E)ᴴ = Matrix.diagonal (star ∘ d) + (t : 𝕜) • Eᴴ := by
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Matrix.diagonal_apply_ne d (Ne.symm hab)]

private lemma inner_toLp_mulVec_eq_mulVec_conjTranspose {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (M : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    ⟪y, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_𝕜 = ⟪WithLp.toLp 2 (Mᴴ *ᵥ y.ofLp), x⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, ← RCLike.star_def, star_sum, star_mul', star_star, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; ring

private lemma isBoundedBilinearMap_real_smul_orth {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (i : n) :
    IsBoundedBilinearMap ℝ (fun p : ℝ × orthComplementSubmodule 𝕜 n i ↦ p.1 • p.2) where
  add_left r₁ r₂ v := add_smul r₁ r₂ v
  smul_left r₁ r₂ v := smul_assoc r₁ r₂ v
  add_right r u v := smul_add r u v
  smul_right r₁ r₂ v := by simp [smul_comm r₁ r₂ v]
  bound := ⟨1, zero_lt_one, fun r v ↦ by simp [norm_smul]⟩

/-- Eigenvalue derivative formula: for any differentiable family `x(t)` satisfying
`(A + t • E) *ᵥ x(t) = lam(t) • x(t)` near `t₀` and left eigenvector `y(t₀)` satisfying
`(A + t₀ • E)ᴴ *ᵥ y(t₀) = star (lam t₀) • y(t₀)` with `⟪y(t₀), x(t₀)⟫_𝕜 ≠ 0`,
`lam` is differentiable at `t₀` with derivative `⟪y(t₀), E *ᵥ x(t₀)⟫_𝕜 / ⟪y(t₀), x(t₀)⟫_𝕜`. -/
theorem hasDerivAt_eigenvalue_of_eigenvectors {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (A E : Matrix n n 𝕜) (x y : ℝ → EuclideanSpace 𝕜 n) (lam : ℝ → 𝕜) (t₀ : ℝ)
    (hx : DifferentiableAt ℝ x t₀)
    (hx_eq : ∀ᶠ t : ℝ in 𝓝 t₀, (A + (t : 𝕜) • E) *ᵥ (x t).ofLp = (lam t) • (x t).ofLp)
    (hy_eq : (A + (t₀ : 𝕜) • E)ᴴ *ᵥ (y t₀).ofLp = star (lam t₀) • (y t₀).ofLp)
    (hyx : ⟪y t₀, x t₀⟫_𝕜 ≠ 0) :
    HasDerivAt lam (⟪y t₀, WithLp.toLp 2 (E *ᵥ (x t₀).ofLp)⟫_𝕜 / ⟪y t₀, x t₀⟫_𝕜) t₀ := by
  classical
  set y₀ := y t₀
  let innerY : EuclideanSpace 𝕜 n →L[ℝ] 𝕜 := (innerSL 𝕜 y₀).restrictScalars ℝ
  let mulA := mulVecRealCLM A; let mulE := mulVecRealCLM E
  let ofRealCLM : ℝ →L[ℝ] 𝕜 :=
    { toFun := fun r ↦ (r : 𝕜), map_add' := RCLike.ofReal_add,
      map_smul' := fun r s ↦ by simp, cont := RCLike.continuous_ofReal }
  let mulK : 𝕜 →L[ℝ] 𝕜 →L[ℝ] 𝕜 :=
    LinearMap.mkContinuous₂
      { toFun := fun a ↦
          { toFun := fun b ↦ a * b
            map_add' := fun b₁ b₂ ↦ mul_add a b₁ b₂
            map_smul' := fun r b ↦ by
              simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
              ring }
        map_add' := fun a₁ a₂ ↦ by ext b; simp [add_mul]
        map_smul' := fun r a ↦ by
          ext b; simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]; ring }
      1 fun a b ↦ by simp [norm_mul]
  have hx' : HasDerivAt x (deriv x t₀) t₀ := hx.hasDerivAt
  have hd_denom : HasDerivAt (fun t : ℝ ↦ innerY (x t)) (innerY (deriv x t₀)) t₀ :=
    innerY.hasFDerivAt.comp_hasDerivAt t₀ hx'
  let num : ℝ → 𝕜 := fun t ↦ innerY (mulA (x t)) + (t : 𝕜) * innerY (mulE (x t))
  have hd1 : HasDerivAt (fun t : ℝ ↦ innerY (mulA (x t))) (innerY (mulA (deriv x t₀))) t₀ :=
    (innerY.comp mulA).hasFDerivAt.comp_hasDerivAt t₀ hx'
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t : 𝕜) * innerY (mulE (x t)))
      ((t₀ : 𝕜) * innerY (mulE (deriv x t₀)) + 1 * innerY (mulE (x t₀))) t₀ := by
    have hbil := mulK.isBoundedBilinearMap.hasFDerivAt (ofRealCLM t₀, innerY (mulE (x t₀)))
    have hcomp := (hbil.comp t₀
      (ofRealCLM.hasFDerivAt.prodMk
        ((innerY.comp mulE).hasFDerivAt.comp t₀ hx.hasFDerivAt))).hasDerivAt
    convert hcomp
    · rfl
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply]
      simp [ofRealCLM, mulK]
  have hd_num : HasDerivAt num
      (innerY (mulA (deriv x t₀)) +
        ((t₀ : 𝕜) * innerY (mulE (deriv x t₀)) + 1 * innerY (mulE (x t₀))))
      t₀ := hd1.add hd2
  have hinner_add : ∀ (t : ℝ) (v : EuclideanSpace 𝕜 n),
      innerY (mulA v) + (t : 𝕜) * innerY (mulE v) =
        ⟪y₀, WithLp.toLp 2 ((A + (t : 𝕜) • E) *ᵥ v.ofLp)⟫_𝕜 := fun t v ↦ by
    change ⟪y₀, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_𝕜 + (t : 𝕜) * ⟪y₀, WithLp.toLp 2 (E *ᵥ v.ofLp)⟫_𝕜 = _
    rw [← inner_smul_right, ← inner_add_right]
    congr 1; ext j; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  have hadj : innerY (mulA (deriv x t₀)) + (t₀ : 𝕜) * innerY (mulE (deriv x t₀)) =
      lam t₀ * innerY (deriv x t₀) := by
    rw [hinner_add t₀ (deriv x t₀), inner_toLp_mulVec_eq_mulVec_conjTranspose, hy_eq,
      WithLp.toLp_smul, inner_smul_left, RCLike.star_def, WithLp.toLp_ofLp,
      RCLike.conj_conj]; rfl
  have hd_num' : HasDerivAt num (lam t₀ * innerY (deriv x t₀) + innerY (mulE (x t₀))) t₀ := by
    have hderiv_eq : innerY (mulA (deriv x t₀)) +
        ((t₀ : 𝕜) * innerY (mulE (deriv x t₀)) + 1 * innerY (mulE (x t₀))) =
        lam t₀ * innerY (deriv x t₀) + innerY (mulE (x t₀)) := by
      calc _ = (innerY (mulA (deriv x t₀)) + (t₀ : 𝕜) * innerY (mulE (deriv x t₀))) +
              innerY (mulE (x t₀)) := by ring
        _ = lam t₀ * innerY (deriv x t₀) + innerY (mulE (x t₀)) := by rw [hadj]
    rwa [hderiv_eq] at hd_num
  have hnum_eq : ∀ᶠ t : ℝ in 𝓝 t₀, num t = lam t * innerY (x t) := by
    filter_upwards [hx_eq] with t ht
    change innerY (mulA (x t)) + (t : 𝕜) * innerY (mulE (x t)) = _
    rw [hinner_add t (x t), ht, WithLp.toLp_smul, inner_smul_right]; rfl
  have hnum_t₀ : num t₀ = lam t₀ * innerY (x t₀) := hnum_eq.self_of_nhds
  have h_ev : (fun t ↦ num t / innerY (x t)) =ᶠ[𝓝 t₀] lam := by
    filter_upwards [hnum_eq, hd_denom.continuousAt.eventually_ne hyx] with t hnt hdt
    rw [hnt, mul_div_cancel_right₀ _ hdt]
  refine ((HasDerivAt.div hd_num' hd_denom hyx).congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
  rw [hnum_t₀]
  have hsimp : ((lam t₀ * innerY (deriv x t₀) + innerY (mulE (x t₀))) * innerY (x t₀) -
      (lam t₀ * innerY (x t₀)) * innerY (deriv x t₀)) / (innerY (x t₀)) ^ 2 =
      innerY (mulE (x t₀)) / innerY (x t₀) := by field_simp [hyx]; ring
  rw [hsimp]; rfl

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]

/-- Smooth perturbed right eigenvector `x_i(t)` of `D + t • E` normalized by `x_i(t) i = 1`,
constructed via Banach contraction on `{v | v i = 0}` for `3 * |t| * ‖E‖ < eigGap d i`. -/
noncomputable def eigBranchRightVec (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    EuclideanSpace 𝕜 n := by
  classical
  exact if ht : Pairwise (fun a b ↦ d a ≠ d b) ∧ 3 * |t| * ‖E‖ < eigGap d i then
    WithLp.toLp 2 (Pi.single i 1) + (branchFixedShift d E i t ht).1
  else
    WithLp.toLp 2 (Pi.single i 1)

/-- Smooth perturbed eigenvalue `λ_i(t)` of `D + t • E` associated with `eigBranchRightVec d E i t`,
defined via the `i`-th coordinate Rayleigh identity `d i + t * (E *ᵥ x_i(t)) i`. -/
noncomputable def eigBranchVal (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) : 𝕜 :=
  d i + (t : 𝕜) * (E *ᵥ (eigBranchRightVec d E i t).ofLp) i

/-- Smooth perturbed left eigenvector `y_i(t)` of `D + t • E` normalized by `y_i(t) i = 1`,
constructed as the right eigenvector branch of `Dᴴ + t • Eᴴ`. -/
@[expose]
noncomputable def eigBranchLeftVec (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    EuclideanSpace 𝕜 n :=
  eigBranchRightVec (star ∘ d) Eᴴ i t

/-- Definitional unfolding of `eigBranchLeftVec`. -/
theorem eigBranchLeftVec_def (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    eigBranchLeftVec d E i t = eigBranchRightVec (star ∘ d) Eᴴ i t := rfl

/-- Normalization `(eigBranchRightVec d E i t) i = 1`. -/
@[simp]
theorem eigBranchRightVec_apply_self (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    eigBranchRightVec d E i t i = 1 := by
  dsimp only [eigBranchRightVec]; split
  · rename_i ht
    rw [PiLp.add_apply, PiLp.toLp_apply, Pi.single_eq_same, (branchFixedShift d E i t ht).2,
      add_zero]
  · simp

/-- Normalization `(eigBranchLeftVec d E i t) i = 1`. -/
@[simp]
theorem eigBranchLeftVec_apply_self (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    eigBranchLeftVec d E i t i = 1 :=
  eigBranchRightVec_apply_self (star ∘ d) Eᴴ i t

/-- At `t = 0`, `eigBranchRightVec d E i 0` is the `i`-th standard basis vector `e_i`. -/
@[simp]
theorem eigBranchRightVec_zero (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    eigBranchRightVec d E i 0 = WithLp.toLp 2 (Pi.single i 1) := by
  dsimp only [eigBranchRightVec]; split
  · rename_i ht0
    have hfix : (0 : orthComplementSubmodule 𝕜 n i) = branchFixedShift d E i 0 ht0 :=
      eq_branchFixedShift_of_isFixedPt ht0 (by simp) (by simp [branchStepMap])
    rw [← hfix, ZeroMemClass.coe_zero, add_zero]
  · rfl

/-- At `t = 0`, `eigBranchLeftVec d E i 0` is the `i`-th standard basis vector `e_i`. -/
@[simp]
theorem eigBranchLeftVec_zero (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    eigBranchLeftVec d E i 0 = WithLp.toLp 2 (Pi.single i 1) :=
  eigBranchRightVec_zero (star ∘ d) Eᴴ i

/-- At `t = 0`, `eigBranchVal d E i 0 = d i`. -/
@[simp]
theorem eigBranchVal_zero (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    eigBranchVal d E i 0 = d i := by simp [eigBranchVal]

private lemma eigBranchRightVec_eq_add_of_lt {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {t : ℝ} (ht : 3 * |t| * ‖E‖ < eigGap d i) :
    eigBranchRightVec d E i t =
      WithLp.toLp 2 (Pi.single i 1) + (branchFixedShift d E i t ⟨hd, ht⟩).1 := by
  dsimp only [eigBranchRightVec]; exact dite_eq_left_of_eq_true (eq_true ⟨hd, ht⟩)

/-- Right eigenvector equation `(D + t • E) *ᵥ x_i(t) = λ_i(t) • x_i(t)` on
`3 * |t| * ‖E‖ < eigGap d i`. -/
theorem eigBranchRightVec_mulVec {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : 3 * |t| * ‖E‖ < eigGap d i) :
    (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ (eigBranchRightVec d E i t).ofLp =
      (eigBranchVal d E i t) • (eigBranchRightVec d E i t).ofLp := by
  have hx := eigBranchRightVec_eq_add_of_lt hd E i ht
  set v := branchFixedShift d E i t ⟨hd, ht⟩
  have hv_mem : v.1 i = 0 := v.2
  set w : EuclideanSpace 𝕜 n :=
    (E *ᵥ v.1.ofLp) i • v.1 - WithLp.toLp 2 (E *ᵥ v.1.ofLp) - colVec E i
  have hdiag_v : (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ v.1.ofLp =
      (t : 𝕜) • (orthProjComplement i w).ofLp := by
    have hv_coe : v.1 = (t : 𝕜) • (resolventShiftOp d i w : EuclideanSpace 𝕜 n) := by
      have h1 := congrArg Subtype.val (branchFixedShift_isFixedPt ⟨hd, ht⟩).symm
      change v.1 = t • (resolventShiftOp d i w : EuclideanSpace 𝕜 n) at h1
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h1; exact h1
    rw [hv_coe]
    change (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
        ((t : 𝕜) • (resolventShiftOp d i w : EuclideanSpace 𝕜 n).ofLp) = _
    rw [Matrix.mulVec_smul, diagonal_sub_mulVec_resolventShiftOp hd i w]
  have hcoord_i : (E *ᵥ (eigBranchRightVec d E i t).ofLp) i = (E *ᵥ v.1.ofLp) i := by
    rw [hx, WithLp.ofLp_add, Matrix.mulVec_add]; simp [hE i]
  have hlam : eigBranchVal d E i t = d i + (t : 𝕜) * (E *ᵥ v.1.ofLp) i := by
    rw [eigBranchVal, hcoord_i]
  ext j; have hdiag_j := congrFun hdiag_v j
  simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, orthProjComplement_apply] at hdiag_j
  simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hlam]
  rw [hx]; simp only [PiLp.add_apply, WithLp.ofLp_add]
  by_cases hj : j = i
  · subst hj; simp [Pi.single_eq_same, hv_mem, hE j, Matrix.mulVec_add]
  · have hpi : (Pi.single i (1 : 𝕜) : n → 𝕜) j = 0 := Pi.single_eq_of_ne hj 1
    have hwj : w j = (E *ᵥ v.1.ofLp) i * v.1 j - (E *ᵥ v.1.ofLp) j - E j i := by simp [w]
    have hEj : (E *ᵥ (Pi.single i (1 : 𝕜) + v.1.ofLp)) j = E j i + (E *ᵥ v.1.ofLp) j := by
      simp [Matrix.mulVec_add]
    simp only [hj, ↓reduceIte, hwj] at hdiag_j
    rw [hpi, hEj]; linear_combination hdiag_j

/-- Inner product `⟪y_i(t), x_i(t)⟫_𝕜` is nonzero on `3 * |t| * ‖E‖ < eigGap d i`. -/
theorem inner_eigBranchLeftVec_eigBranchRightVec_ne_zero {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) (E : Matrix n n 𝕜) (i : n) {t : ℝ}
    (ht : 3 * |t| * ‖E‖ < eigGap d i) :
    ⟪eigBranchLeftVec d E i t, eigBranchRightVec d E i t⟫_𝕜 ≠ 0 := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have ht' : 3 * |t| * ‖Eᴴ‖ < eigGap (star ∘ d) i := by
    rw [Matrix.l2_opNorm_conjTranspose, eigGap_conj]; exact ht
  have hrx := eigBranchRightVec_eq_add_of_lt hd E i ht
  have hry := eigBranchRightVec_eq_add_of_lt hd' Eᴴ i ht'
  set vx := branchFixedShift d E i t ⟨hd, ht⟩
  set vy := branchFixedShift (star ∘ d) Eᴴ i t ⟨hd', ht'⟩
  have hinner : ⟪eigBranchLeftVec d E i t, eigBranchRightVec d E i t⟫_𝕜 = 1 + ⟪vy.1, vx.1⟫_𝕜 := by
    rw [eigBranchLeftVec, hry, hrx, inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪WithLp.toLp 2 (Pi.single i (1 : 𝕜) : n → 𝕜),
        WithLp.toLp 2 (Pi.single i (1 : 𝕜) : n → 𝕜)⟫_𝕜 = 1 := by simp
    have h2 : ⟪WithLp.toLp 2 (Pi.single i (1 : 𝕜) : n → 𝕜), vx.1⟫_𝕜 = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, RCLike.inner_apply, map_one, mul_one]; exact vx.2
      · intro b _ hb; simp [hb]
      · simp
    have h3 : ⟪vy.1, WithLp.toLp 2 (Pi.single i (1 : 𝕜) : n → 𝕜)⟫_𝕜 = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, RCLike.inner_apply, one_mul, map_eq_zero]; exact vy.2
      · intro b _ hb; simp [hb]
      · simp
    rw [h1, h2, h3]; ring
  have hnorm_lt : ‖⟪vy.1, vx.1⟫_𝕜‖ < 1 :=
    (norm_inner_le_norm vy.1 vx.1).trans_lt
      ((mul_lt_mul'' (norm_branchFixedShift_lt_one ⟨hd', ht'⟩)
        (norm_branchFixedShift_lt_one ⟨hd, ht⟩) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_one 1))
  intro hzero; rw [hinner] at hzero
  linarith [show ‖⟪vy.1, vx.1⟫_𝕜‖ = 1 from by
    rw [eq_neg_of_add_eq_zero_right hzero, norm_neg, norm_one]]

/-- Left eigenvector equation `(D + t • E)ᴴ *ᵥ y_i(t) = star (λ_i(t)) • y_i(t)` on
`3 * |t| * ‖E‖ < eigGap d i`. -/
theorem eigBranchLeftVec_mulVec {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : 3 * |t| * ‖E‖ < eigGap d i) :
    (Matrix.diagonal d + (t : 𝕜) • E)ᴴ *ᵥ (eigBranchLeftVec d E i t).ofLp =
      star (eigBranchVal d E i t) • (eigBranchLeftVec d E i t).ofLp := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have ht' : 3 * |t| * ‖Eᴴ‖ < eigGap (star ∘ d) i := by
    rw [Matrix.l2_opNorm_conjTranspose, eigGap_conj]; exact ht
  have hleft := eigBranchRightVec_mulVec hd' (fun j ↦ by simp [hE j]) i ht'
  rw [← conjTranspose_diagonal_add_smul d E t] at hleft
  change (Matrix.diagonal d + (t : 𝕜) • E)ᴴ *ᵥ (eigBranchLeftVec d E i t).ofLp =
    (eigBranchVal (star ∘ d) Eᴴ i t) • (eigBranchLeftVec d E i t).ofLp at hleft
  have hright := eigBranchRightVec_mulVec hd hE i ht
  set M := Matrix.diagonal d + (t : 𝕜) • E
  set x := eigBranchRightVec d E i t; set y := eigBranchLeftVec d E i t
  set lam := eigBranchVal d E i t; set mu := eigBranchVal (star ∘ d) Eᴴ i t
  have hinner_eq : lam * ⟪y, x⟫_𝕜 = star mu * ⟪y, x⟫_𝕜 := by
    have h1 : ⟪y, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_𝕜 = lam * ⟪y, x⟫_𝕜 := by
      rw [hright, WithLp.toLp_smul, inner_smul_right]
    have h3 : ⟪WithLp.toLp 2 (Mᴴ *ᵥ y.ofLp), x⟫_𝕜 = star mu * ⟪y, x⟫_𝕜 := by
      rw [hleft, WithLp.toLp_smul, inner_smul_left, RCLike.star_def]
    exact h1.symm.trans ((inner_toLp_mulVec_eq_mulVec_conjTranspose M x y).trans h3)
  have hmu : mu = star lam := by
    rw [mul_right_cancel₀ (inner_eigBranchLeftVec_eigBranchRightVec_ne_zero hd E i ht) hinner_eq,
      star_star]
  rwa [hmu] at hleft

/-- Bauer–Fike localization: any eigenvalue `lam` of `D + t • E` within distance `eigGap d i / 2`
of `d i` satisfies `‖lam - d i‖ ≤ |t| * ‖E‖`. -/
theorem norm_sub_le_of_eigenpair {d : n → 𝕜} (E : Matrix n n 𝕜) {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_ne : x ≠ 0)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖lam - d i‖ ≤ |t| * ‖E‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  set v : EuclideanSpace 𝕜 n :=
    WithLp.toLp 2 ((Matrix.diagonal d - lam • (1 : Matrix n n 𝕜)) *ᵥ x.ofLp)
  have hv_eq : v = -((t : 𝕜) • WithLp.toLp 2 (E *ᵥ x.ofLp)) := by
    ext j; have hj := congrFun hx_eq j
    simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hj
    simp only [v, Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.neg_apply, PiLp.smul_apply]
    linear_combination hj
  have hv_le : ‖v‖ ≤ |t| * ‖E‖ * ‖x‖ := by
    rw [hv_eq, norm_neg, norm_smul, RCLike.norm_ofReal]
    exact (mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec x) (abs_nonneg t)).trans_eq
      (mul_assoc _ _ _).symm
  have hlower : ‖lam - d i‖ * ‖x‖ ≤ ‖v‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hvj : v j = (d j - lam) * x j := by
      simp [v, Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, sub_mul]
    have hdj : ‖lam - d i‖ ≤ ‖d j - lam‖ := by
      by_cases hj : j = i
      · subst hj; rw [norm_sub_rev]
      · have hgap_le : eigGap d i ≤ ‖d i - d j‖ := eigGap_le_norm_sub d hj
        have htri : ‖d i - d j‖ ≤ ‖d i - lam‖ + ‖lam - d j‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev (d i) lam] at htri; rw [norm_sub_rev (d j) lam]; linarith
    rw [hvj, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hdj) (sq_nonneg _)
  exact le_of_mul_le_mul_right (hlower.trans hv_le) hx_pos

/-- Perturbation bound `‖eigBranchVal d E i t - d i‖ ≤ |t| * ‖E‖` on
`3 * |t| * ‖E‖ < eigGap d i`. -/
theorem norm_eigBranchVal_sub_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t : ℝ}
    (ht : 3 * |t| * ‖E‖ < eigGap d i) :
    ‖eigBranchVal d E i t - d i‖ ≤ |t| * ‖E‖ := by
  have hx_ne : eigBranchRightVec d E i t ≠ 0 := fun h0 ↦ by
    have h1 := eigBranchRightVec_apply_self d E i t; rw [h0] at h1; simp at h1
  have hlam_half : ‖eigBranchVal d E i t - d i‖ ≤ eigGap d i / 2 := by
    have hx := eigBranchRightVec_eq_add_of_lt hd E i ht
    set v := branchFixedShift d E i t ⟨hd, ht⟩
    have hcoord : eigBranchVal d E i t - d i = (t : 𝕜) * (E *ᵥ v.1.ofLp) i := by
      rw [eigBranchVal, hx, WithLp.ofLp_add, Matrix.mulVec_add]; simp [hE i]
    rw [hcoord, norm_mul, RCLike.norm_ofReal]
    have hEv : ‖(E *ᵥ v.1.ofLp) i‖ ≤ ‖E‖ :=
      ((PiLp.norm_apply_le (WithLp.toLp 2 (E *ᵥ v.1.ofLp)) i).trans
        (E.l2_opNorm_mulVec v.1)).trans
        (mul_le_of_le_one_right (norm_nonneg E) (norm_branchFixedShift_lt_one ⟨hd, ht⟩).le)
    have hnn : 0 ≤ |t| * ‖E‖ := by positivity
    linarith [mul_le_mul_of_nonneg_left hEv (abs_nonneg t)]
  exact norm_sub_le_of_eigenpair E hx_ne (eigBranchRightVec_mulVec hd hE i ht) hlam_half

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `eigBranchRightVec d E i` on
`{t | 3 * |t| * ‖E‖ < eigGap d i}`. -/
theorem contDiffAt_eigBranchRightVec {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {t₀ : ℝ} (ht₀ : 3 * |t₀| * ‖E‖ < eigGap d i) :
    ContDiffAt ℝ ⊤ (eigBranchRightVec d E i) t₀ := by
  let V := orthComplementSubmodule 𝕜 n i
  let inclV : V →L[ℝ] EuclideanSpace 𝕜 n := LinearMap.mkContinuous
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by simp
  let evalE : V →L[ℝ] EuclideanSpace 𝕜 n := (mulVecRealCLM E).comp inclV
  let coordI : EuclideanSpace 𝕜 n →L[ℝ] 𝕜 := LinearMap.mkContinuous
    { toFun := fun w ↦ w i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun w ↦ by change ‖w i‖ ≤ 1 * ‖w‖; rw [one_mul]; exact PiLp.norm_apply_le w i
  let shiftCLM : EuclideanSpace 𝕜 n →L[ℝ] V := (resolventShiftOp d i).restrictScalars ℝ
  let F : ℝ × V → V := fun p ↦
    p.2 - p.1 • shiftCLM ((coordI (evalE p.2)) • inclV p.2 - evalE p.2 - colVec E i)
  have hF_smooth : ContDiff ℝ ⊤ F := by
    have h2 : ContDiff ℝ ⊤ (fun p : ℝ × V ↦ coordI (evalE p.2)) :=
      (coordI.comp evalE).contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ⊤ (fun p : ℝ × V ↦ (coordI (evalE p.2)) • inclV p.2) :=
      h2.smul (inclV.contDiff.comp contDiff_snd)
    have h4 : ContDiff ℝ ⊤ (fun p : ℝ × V ↦
        shiftCLM ((coordI (evalE p.2)) • inclV p.2 - evalE p.2 - colVec E i)) :=
      shiftCLM.contDiff.comp ((h3.sub (evalE.contDiff.comp contDiff_snd)).sub contDiff_const)
    exact contDiff_snd.sub
      ((isBoundedBilinearMap_real_smul_orth (𝕜 := 𝕜) i).contDiff.comp (contDiff_fst.prodMk h4))
  set v₀ : V := branchFixedShift d E i t₀ ⟨hd, ht₀⟩
  have hv₀_norm : ‖v₀‖ < 1 := norm_branchFixedShift_lt_one ⟨hd, ht₀⟩
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  let Lfun : V →ₗ[ℝ] V :=
    { toFun := fun h ↦
        t₀ • shiftCLM ((coordI (evalE h)) • inclV v₀ + (coordI (evalE v₀)) • inclV h - evalE h)
      map_add' := fun h₁ h₂ ↦ by
        simp only [map_add, add_smul, smul_add]
        rw [← smul_add t₀, ← map_add shiftCLM]; congr 2; abel
      map_smul' := fun r h ↦ by
        simp only [map_smul, RingHom.id_apply]
        rw [smul_comm r t₀, ← map_smul shiftCLM r _]; congr 2; rw [smul_sub, smul_add]
        have h1 :
            (r • coordI (evalE h)) • inclV v₀ = r • (coordI (evalE h) • inclV v₀) := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, mul_smul,
            ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        rw [h1, smul_comm (coordI (evalE v₀)) r (inclV h)] }
  have hL_bound : ∀ h : V, ‖Lfun h‖ ≤ (3 * |t₀| * ‖E‖ / eigGap d i) * ‖h‖ := fun h ↦ by
    have hw : ‖(E *ᵥ h.1.ofLp) i • v₀.1 + (E *ᵥ v₀.1.ofLp) i • h.1 -
        WithLp.toLp 2 (E *ᵥ h.1.ofLp)‖ ≤ 3 * ‖E‖ * ‖h‖ :=
      norm_branchLin_le E i hv₀_norm.le hv₀_norm.le h.1
    change ‖t₀ • shiftCLM _‖ ≤ _; rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((norm_resolventShiftOp_le hgap _).trans
      (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hgap.le))) (abs_nonneg t₀)).trans_eq (by ring)
  let L : V →L[ℝ] V := Lfun.mkContinuous (3 * |t₀| * ‖E‖ / eigGap d i) hL_bound
  have hL_norm : ‖L‖ < 1 :=
    (ContinuousLinearMap.opNorm_le_bound L (div_nonneg (by positivity) hgap.le) hL_bound).trans_lt
      ((div_lt_one hgap).mpr ht₀)
  have hderiv_inr : fderiv ℝ F (t₀, v₀) ∘L ContinuousLinearMap.inr ℝ ℝ V =
      ContinuousLinearMap.id ℝ V - L := by
    have h_comp : HasFDerivAt (fun v : V ↦ F (t₀, v))
        (fderiv ℝ F (t₀, v₀) ∘L ContinuousLinearMap.inr ℝ ℝ V) v₀ :=
      (hF_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp v₀
        (hasFDerivAt_prodMk_right t₀ v₀)
    have h_direct : HasFDerivAt (fun v : V ↦ F (t₀, v)) (ContinuousLinearMap.id ℝ V - L) v₀ := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hrem : ∀ h : V,
          F (t₀, v₀ + h) - F (t₀, v₀) - (ContinuousLinearMap.id ℝ V - L) h =
            -(t₀ • shiftCLM ((coordI (evalE h)) • inclV h)) := fun h ↦ by
        have hsub : (coordI (evalE (v₀ + h))) • inclV (v₀ + h) - evalE (v₀ + h) - colVec E i -
            ((coordI (evalE v₀)) • inclV v₀ - evalE v₀ - colVec E i) =
            ((coordI (evalE h)) • inclV v₀ + (coordI (evalE v₀)) • inclV h - evalE h) +
              (coordI (evalE h)) • inclV h := by simp only [map_add, add_smul, smul_add]; abel
        have hsmul_sub :
            t₀ • shiftCLM ((coordI (evalE (v₀ + h))) • inclV (v₀ + h) - evalE (v₀ + h) -
                colVec E i) -
              t₀ • shiftCLM ((coordI (evalE v₀)) • inclV v₀ - evalE v₀ - colVec E i) =
            L h + t₀ • shiftCLM ((coordI (evalE h)) • inclV h) := by
          rw [← smul_sub, ← map_sub, hsub, map_add, smul_add]; rfl
        set A := t₀ • shiftCLM ((coordI (evalE (v₀ + h))) • inclV (v₀ + h) - evalE (v₀ + h) -
          colVec E i)
        set B := t₀ • shiftCLM ((coordI (evalE v₀)) • inclV v₀ - evalE v₀ - colVec E i)
        change (v₀ + h - A) - (v₀ - B) - (h - L h) = -(t₀ • shiftCLM ((coordI (evalE h)) • inclV h))
        calc (v₀ + h - A) - (v₀ - B) - (h - L h) = L h - (A - B) := by abel
          _ = L h - (L h + t₀ • shiftCLM ((coordI (evalE h)) • inclV h)) := by rw [hsmul_sub]
          _ = -(t₀ • shiftCLM ((coordI (evalE h)) • inclV h)) := by abel
      simp_rw [hrem]; rw [Asymptotics.isLittleO_iff]; intro c hc
      set M : ℝ := |t₀| * (eigGap d i)⁻¹ * ‖E‖; have hM : 0 ≤ M := by positivity
      refine Metric.eventually_nhds_iff.mpr ⟨c / (M + 1), by positivity, fun {h} hh ↦ ?_⟩
      rw [dist_zero_right] at hh
      have hbound : ‖-(t₀ • shiftCLM ((coordI (evalE h)) • inclV h))‖ ≤ M * ‖h‖ * ‖h‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        have h2 : ‖(coordI (evalE h)) • inclV h‖ ≤ ‖E‖ * ‖h‖ * ‖h‖ := by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right
            ((PiLp.norm_apply_le (WithLp.toLp 2 (E *ᵥ h.1.ofLp)) i).trans (E.l2_opNorm_mulVec h.1))
            (norm_nonneg h)
        exact (mul_le_mul_of_nonneg_left ((norm_resolventShiftOp_le hgap _).trans
          (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hgap.le))) (abs_nonneg t₀)).trans_eq
          (by simp only [M]; ring)
      calc ‖-(t₀ • shiftCLM ((coordI (evalE h)) • inclV h))‖ ≤ M * ‖h‖ * ‖h‖ := hbound
        _ ≤ M * (c / (M + 1)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.le hM) (norm_nonneg h)
        _ ≤ c * ‖h‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact h_comp.unique h_direct
  have hinv : (fderiv ℝ F (t₀, v₀) ∘L ContinuousLinearMap.inr ℝ ℝ V).IsInvertible := by
    rw [hderiv_inr]; obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hL_norm
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (show (1 - L) * (u.inv : V →L[ℝ] V) = 1 from by rw [← hu]; exact u.mul_inv)
      (show (u.inv : V →L[ℝ] V) * (1 - L) = 1 from by rw [← hu]; exact u.inv_mul)
  set ψ := (hF_smooth.contDiffAt (x := (t₀, v₀))).implicitFunction (by simp) hinv
  have hψ_self : ψ t₀ = v₀ :=
    (hF_smooth.contDiffAt (x := (t₀, v₀))).implicitFunction_apply_self (by simp) hinv
  have hψ_smooth : ContDiffAt ℝ ⊤ ψ t₀ :=
    (hF_smooth.contDiffAt (x := (t₀, v₀))).contDiffAt_implicitFunction (by simp) hinv
  have hψ_eq : ∀ᶠ t in 𝓝 t₀, F (t, ψ t) = F (t₀, v₀) :=
    (hF_smooth.contDiffAt (x := (t₀, v₀))).eventually_apply_implicitFunction (by simp) hinv
  have hFv₀ : F (t₀, v₀) = 0 := sub_eq_zero.mpr (branchFixedShift_isFixedPt ⟨hd, ht₀⟩).symm
  have h_open : IsOpen {t : ℝ | 3 * |t| * ‖E‖ < eigGap d i} :=
    isOpen_lt (by fun_prop) continuous_const
  have h_nhds_norm : ∀ᶠ t in 𝓝 t₀, ‖ψ t‖ < 1 :=
    hψ_smooth.continuousAt.norm.eventually_lt continuousAt_const (by simpa [hψ_self] using hv₀_norm)
  have h_ev_eq : eigBranchRightVec d E i =ᶠ[𝓝 t₀]
      fun t ↦ WithLp.toLp 2 (Pi.single i 1) + (ψ t).1 := by
    filter_upwards [hψ_eq, h_open.mem_nhds ht₀, h_nhds_norm] with t hFt ht hnt
    have hfix : branchStepMap d E i t (ψ t) = ψ t := (sub_eq_zero.mp (hFt.trans hFv₀)).symm
    rw [eigBranchRightVec_eq_add_of_lt hd E i ht,
      eq_branchFixedShift_of_isFixedPt ⟨hd, ht⟩ hnt.le hfix]
  exact (contDiffAt_const.add (inclV.contDiff.contDiffAt.comp t₀ hψ_smooth)).congr_of_eventuallyEq
    h_ev_eq

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `eigBranchLeftVec d E i` on
`{t | 3 * |t| * ‖E‖ < eigGap d i}`. -/
theorem contDiffAt_eigBranchLeftVec {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {t₀ : ℝ} (ht₀ : 3 * |t₀| * ‖E‖ < eigGap d i) :
    ContDiffAt ℝ ⊤ (eigBranchLeftVec d E i) t₀ := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have ht₀' : 3 * |t₀| * ‖Eᴴ‖ < eigGap (star ∘ d) i := by
    rw [Matrix.l2_opNorm_conjTranspose, eigGap_conj]; exact ht₀
  exact contDiffAt_eigBranchRightVec hd' Eᴴ i ht₀'

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `eigBranchVal d E i` on `{t | 3 * |t| * ‖E‖ < eigGap d i}`. -/
theorem contDiffAt_eigBranchVal {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {t₀ : ℝ} (ht₀ : 3 * |t₀| * ‖E‖ < eigGap d i) :
    ContDiffAt ℝ ⊤ (eigBranchVal d E i) t₀ := by
  let evalCoord : EuclideanSpace 𝕜 n →L[ℝ] 𝕜 := LinearMap.mkContinuous
    { toFun := fun x ↦ (E *ᵥ x.ofLp) i
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), WithLp.ofLp_smul,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
    ‖E‖ fun x ↦ (PiLp.norm_apply_le (WithLp.toLp 2 (E *ᵥ x.ofLp)) i).trans (E.l2_opNorm_mulVec x)
  let ofRealCLM : ℝ →L[ℝ] 𝕜 :=
    { toFun := fun r ↦ (r : 𝕜), map_add' := RCLike.ofReal_add,
      map_smul' := fun r s ↦ by simp, cont := RCLike.continuous_ofReal }
  exact contDiffAt_const.add (ofRealCLM.contDiff.contDiffAt.mul
    (evalCoord.contDiff.contDiffAt.comp t₀ (contDiffAt_eigBranchRightVec hd E i ht₀)))

/-- Derivative formula for the smooth eigenvalue branch `eigBranchVal d E i` on
`3 * |t₀| * ‖E‖ < eigGap d i`. -/
theorem hasDerivAt_eigBranchVal {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n) {t₀ : ℝ}
    (ht₀ : 3 * |t₀| * ‖E‖ < eigGap d i) :
    HasDerivAt (eigBranchVal d E i)
      (⟪eigBranchLeftVec d E i t₀, WithLp.toLp 2 (E *ᵥ (eigBranchRightVec d E i t₀).ofLp)⟫_𝕜 /
        ⟪eigBranchLeftVec d E i t₀, eigBranchRightVec d E i t₀⟫_𝕜)
      t₀ := by
  have hx : DifferentiableAt ℝ (eigBranchRightVec d E i) t₀ :=
    (contDiffAt_eigBranchRightVec hd E i ht₀).differentiableAt (by simp)
  have h_open : IsOpen {t : ℝ | 3 * |t| * ‖E‖ < eigGap d i} :=
    isOpen_lt (by fun_prop) continuous_const
  have h_nhds : ∀ᶠ t : ℝ in 𝓝 t₀, 3 * |t| * ‖E‖ < eigGap d i := h_open.eventually_mem ht₀
  have hx_eq : ∀ᶠ t : ℝ in 𝓝 t₀,
      (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ (eigBranchRightVec d E i t).ofLp =
        (eigBranchVal d E i t) • (eigBranchRightVec d E i t).ofLp :=
    h_nhds.mono fun t ht ↦ eigBranchRightVec_mulVec hd hE i ht
  exact hasDerivAt_eigenvalue_of_eigenvectors (Matrix.diagonal d) E
    (eigBranchRightVec d E i) (eigBranchLeftVec d E i) (eigBranchVal d E i) t₀
    hx hx_eq (eigBranchLeftVec_mulVec hd hE i ht₀)
    (inner_eigBranchLeftVec_eigBranchRightVec_ne_zero hd E i ht₀)

end SmoothEigenpairBranch

end Papers.arxiv_2602_22084
