module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2610_30662.Automata

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# Level Adjacency Operators, Mean-Zero Subspace, and Singular-Value Comparison

This module defines the level-$n$ directed and undirected adjacency matrices and normalized
random-walk operators for the Aleshin and Bellaterra level graphs (`\eqref{eq:adjacency}`,
`\eqref{eq:M}`), restricts them to the orthogonal complement $H_n = \mathbf{1}^\perp$ of the
constant functions, and establishes Lemma `\ref{lem:comparison}` (`\eqref{eq:operators}`) and
Proposition `\ref{cmp:singular}` (`\eqref{cmp:factorization}`–`\eqref{cmp:exact-norm}`).

## Main declarations

- **Adjacency and walk matrices**:
  `aleshinDirAdj`, `aleshinAdj`, `aleshinWalk`, `aleshinDirWalk`,
  `bellaterraAdj`, `bellaterraWalk`, `bitComplementMat`, `bellPaperAdj`, `bellPaperWalk`.
- **Mean-zero subspace and restricted operators**:
  `meanZeroSubspace`, `meanZeroSubspaceComplex`, `restrictMeanZero`, `restrictMeanZeroComplex`,
  `aleshinAdjH`, `aleshinWalkH`, `aleshinDirWalkH`, `bellaterraAdjH`, `bellaterraWalkH`,
  `bellPaperAdjH`, `bitComplementH`.
- **Matrix comparison (`\ref{lem:comparison}`)**:
  `aleshinDirAdj_eq`, `aleshinDirAdj_transpose_eq`, `aleshinAdj_eq`.
- **Singular-value and operator-norm comparison (`\ref{cmp:singular}`)**:
  `aleshinDirWalk_eq`, `aleshinDirWalk_transpose_eq`, `aleshinWalk_eq`,
  `aleshinDirWalk_transpose_mul_self`, `aleshinDirWalk_mul_transpose_self`,
  `aleshinDirWalkH_adjoint_mul_self_eigenvector`, `norm_aleshinDirWalkH_eq`,
  `norm_aleshinDirWalkH_adjoint_eq`.

## Source correspondence

Corresponds to `aleshin_graphs_are_expanders.tex`
(`arXiv:2610.30662`):
- `\eqref{eq:adjacency}`: `aleshinDirAdj`, `aleshinAdj`, `aleshinWalk`, `aleshinDirWalk`.
- `\eqref{eq:M}`: `bellaterraAdj`, `bellaterraWalk`, `isSymm_bellaterraAdj`.
- `\ref{lem:comparison}` (`\eqref{eq:operators}`):
  `aleshinDirAdj_eq`, `aleshinDirAdj_transpose_eq`, `aleshinAdj_eq`.
- `\ref{cmp:singular}` (`\eqref{cmp:factorization}`, `\eqref{cmp:squares}`,
  `\eqref{cmp:exact-norm}`):
  `aleshinDirWalk_eq`, `aleshinDirWalk_transpose_eq`, `aleshinWalk_eq`,
  `aleshinDirWalk_transpose_mul_self`, `aleshinDirWalk_mul_transpose_self`,
  `aleshinDirWalkH_adjoint_mul_self_eigenvector`, `norm_aleshinDirWalkH_eq`,
  `norm_aleshinDirWalkH_adjoint_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

open Finset Matrix
open scoped InnerProductSpace ComplexConjugate

/-! ### 1. Permutation Matrix Helpers and Level-$n$ Adjacency Matrices -/

section Matrices

/-- Column permutation matrix $P_\sigma$ satisfying $P_\sigma e_w = e_{\sigma(w)}$, i.e.,
$(P_\sigma)_{u, w} = 1$ if $u = \sigma(w)$ and $0$ otherwise. -/
noncomputable def permMat (R : Type*) [NonAssocSemiring R] {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Equiv.Perm V) : Matrix V V R :=
  Matrix.permMatrixHom σ

/-- Entry formula for `permMat R σ`. -/
theorem permMat_apply (R : Type*) [NonAssocSemiring R] {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Equiv.Perm V) (u w : V) :
    permMat R σ u w = if u = σ w then 1 else 0 := by
  simp [permMat, Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.symm_apply_eq]

/-- `permMat` maps `1` to the identity matrix. -/
@[simp]
theorem permMat_one (R : Type*) [NonAssocSemiring R] {V : Type*} [Fintype V]
    [DecidableEq V] : permMat R (1 : Equiv.Perm V) = 1 :=
  map_one Matrix.permMatrixHom

/-- `permMat` is a multiplicative homomorphism: $P_{\sigma \tau} = P_\sigma P_\tau$. -/
@[simp]
theorem permMat_mul (R : Type*) [NonAssocSemiring R] {V : Type*} [Fintype V]
    [DecidableEq V] (σ τ : Equiv.Perm V) :
    permMat R (σ * τ) = permMat R σ * permMat R τ :=
  map_mul Matrix.permMatrixHom σ τ

/-- Transpose of `permMat` equals `permMat` of the inverse permutation. -/
@[simp]
theorem permMat_transpose (R : Type*) [NonAssocSemiring R] {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Equiv.Perm V) :
    (permMat R σ)ᵀ = permMat R σ⁻¹ := by
  simp [permMat, Matrix.permMatrixHom_apply]

/-- Conjugate transpose of `permMat` equals `permMat` of the inverse permutation. -/
@[simp]
theorem permMat_conjTranspose (R : Type*) [NonAssocSemiring R] [StarRing R] {V : Type*}
    [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    (permMat R σ)ᴴ = permMat R σ⁻¹ := by
  simp [permMat, Matrix.permMatrixHom_apply]

/-- Action of `permMat` on a vector: $(P_\sigma f)(u) = f(\sigma^{-1}(u))$. -/
theorem permMat_mulVec (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (f : V → R) (u : V) :
    (permMat R σ *ᵥ f) u = f (σ⁻¹ u) := by
  simp [permMat, Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec]

/-- Permuting coordinates preserves their total sum. -/
theorem sum_permMat_mulVec (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (f : V → R) :
    ∑ u : V, (permMat R σ *ᵥ f) u = ∑ u : V, f u := by
  simp_rw [permMat_mulVec]
  exact Equiv.sum_comp σ⁻¹ f

/-- Column permutation matrix of Aleshin generator `s` on $V_n$. -/
noncomputable def aleshinPermMat (n : ℕ) (s : AutomatonState) :
    Matrix (WordVec n) (WordVec n) ℝ :=
  permMat ℝ (aleshinLevelPerm n s)

/-- Definitional unfolding of `aleshinPermMat n s`. -/
theorem aleshinPermMat_def (n : ℕ) (s : AutomatonState) :
    aleshinPermMat n s = permMat ℝ (aleshinLevelPerm n s) := rfl

/-- Column permutation matrix of Bellaterra generator `s` on $V_n$. -/
noncomputable def bellaterraPermMat (n : ℕ) (s : AutomatonState) :
    Matrix (WordVec n) (WordVec n) ℝ :=
  permMat ℝ (bellaterraLevelPerm n s)

/-- Definitional unfolding of `bellaterraPermMat n s`. -/
theorem bellaterraPermMat_def (n : ℕ) (s : AutomatonState) :
    bellaterraPermMat n s = permMat ℝ (bellaterraLevelPerm n s) := rfl

/-- Column permutation matrix of `\cite{Bell}` generator `s` on $V_n$. -/
noncomputable def bellPaperPermMat (n : ℕ) (s : AutomatonState) :
    Matrix (WordVec n) (WordVec n) ℝ :=
  permMat ℝ (bellPaperLevelPerm n s)

/-- Definitional unfolding of `bellPaperPermMat n s`. -/
theorem bellPaperPermMat_def (n : ℕ) (s : AutomatonState) :
    bellPaperPermMat n s = permMat ℝ (bellPaperLevelPerm n s) := rfl

/-- Bit-complementation permutation matrix $D_n = P_{\delta_n}$ on $V_n$. -/
noncomputable def bitComplementMat (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  permMat ℝ (bitComplementLevelPerm n)

/-- Definitional unfolding of `bitComplementMat n`. -/
theorem bitComplementMat_def (n : ℕ) :
    bitComplementMat n = permMat ℝ (bitComplementLevelPerm n) := rfl

/-- Directed Aleshin adjacency matrix $N_n = P_a + P_b + P_c$ (`\eqref{eq:adjacency}`). -/
noncomputable def aleshinDirAdj (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  aleshinPermMat n .a + aleshinPermMat n .b + aleshinPermMat n .c

/-- Definitional unfolding of `aleshinDirAdj n`. -/
theorem aleshinDirAdj_def (n : ℕ) :
    aleshinDirAdj n = aleshinPermMat n .a + aleshinPermMat n .b + aleshinPermMat n .c := rfl

/-- Undirected Aleshin adjacency matrix $K_n = N_n + N_n^{\mathsf{T}}$
(`\eqref{eq:adjacency}`). -/
noncomputable def aleshinAdj (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  aleshinDirAdj n + (aleshinDirAdj n)ᵀ

/-- Definitional unfolding of `aleshinAdj n`. -/
theorem aleshinAdj_def (n : ℕ) :
    aleshinAdj n = aleshinDirAdj n + (aleshinDirAdj n)ᵀ := rfl

/-- Normalized undirected Aleshin random-walk operator $P_n = K_n / 6$
(`\eqref{eq:adjacency}`). -/
noncomputable def aleshinWalk (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  (1 / 6 : ℝ) • aleshinAdj n

/-- Definitional unfolding of `aleshinWalk n`. -/
theorem aleshinWalk_def (n : ℕ) :
    aleshinWalk n = (1 / 6 : ℝ) • aleshinAdj n := rfl

/-- Normalized directed Aleshin random-walk operator $Q_n = N_n / 3$. -/
noncomputable def aleshinDirWalk (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  (1 / 3 : ℝ) • aleshinDirAdj n

/-- Definitional unfolding of `aleshinDirWalk n`. -/
theorem aleshinDirWalk_def (n : ℕ) :
    aleshinDirWalk n = (1 / 3 : ℝ) • aleshinDirAdj n := rfl

/-- Undirected Bellaterra adjacency matrix $M_n = P_{\beta_a} + P_{\beta_b} + P_{\beta_c}$
(`\eqref{eq:M}`). -/
noncomputable def bellaterraAdj (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  bellaterraPermMat n .a + bellaterraPermMat n .b + bellaterraPermMat n .c

/-- Definitional unfolding of `bellaterraAdj n`. -/
theorem bellaterraAdj_def (n : ℕ) :
    bellaterraAdj n =
      bellaterraPermMat n .a + bellaterraPermMat n .b + bellaterraPermMat n .c := rfl

/-- Normalized Bellaterra random-walk operator $R_n = M_n / 3$. -/
noncomputable def bellaterraWalk (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  (1 / 3 : ℝ) • bellaterraAdj n

/-- Definitional unfolding of `bellaterraWalk n`. -/
theorem bellaterraWalk_def (n : ℕ) :
    bellaterraWalk n = (1 / 3 : ℝ) • bellaterraAdj n := rfl

/-- Adjacency matrix $\widehat{M}_n = P_{\gamma_a} + P_{\gamma_b} + P_{\gamma_c}$ of the
conjugated Bellaterra graph from `\cite{Bell}`. -/
noncomputable def bellPaperAdj (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  bellPaperPermMat n .a + bellPaperPermMat n .b + bellPaperPermMat n .c

/-- Definitional unfolding of `bellPaperAdj n`. -/
theorem bellPaperAdj_def (n : ℕ) :
    bellPaperAdj n =
      bellPaperPermMat n .a + bellPaperPermMat n .b + bellPaperPermMat n .c := rfl

/-- Normalized walk operator $\widehat{R}_n = \widehat{M}_n / 3$ from `\cite{Bell}`. -/
noncomputable def bellPaperWalk (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  (1 / 3 : ℝ) • bellPaperAdj n

/-- `bitComplementMat n` is symmetric: $D_n^{\mathsf{T}} = D_n$. -/
@[simp]
theorem transpose_bitComplementMat (n : ℕ) : (bitComplementMat n)ᵀ = bitComplementMat n := by
  simp [bitComplementMat]

/-- `bitComplementMat n` is an involution: $D_n^2 = I$. -/
@[simp]
theorem bitComplementMat_sq (n : ℕ) : bitComplementMat n ^ 2 = 1 := by
  rw [sq, bitComplementMat, ← permMat_mul, ← sq, bitComplementLevelPerm_sq, permMat_one]

/-- Each Bellaterra generator matrix is symmetric. -/
@[simp]
theorem transpose_bellaterraPermMat (n : ℕ) (s : AutomatonState) :
    (bellaterraPermMat n s)ᵀ = bellaterraPermMat n s := by
  simp [bellaterraPermMat]

/-- The Bellaterra adjacency matrix $M_n$ is symmetric (`\eqref{eq:M}`). -/
theorem isSymm_bellaterraAdj (n : ℕ) : (bellaterraAdj n).IsSymm := by
  simp [Matrix.IsSymm, bellaterraAdj]

/-- The normalized Bellaterra walk matrix $R_n$ is symmetric. -/
theorem isSymm_bellaterraWalk (n : ℕ) : (bellaterraWalk n).IsSymm :=
  (isSymm_bellaterraAdj n).smul (1 / 3 : ℝ)

/-- The undirected Aleshin adjacency matrix $K_n$ is symmetric. -/
theorem isSymm_aleshinAdj (n : ℕ) : (aleshinAdj n).IsSymm := by
  simp [Matrix.IsSymm, aleshinAdj, add_comm]

/-- The normalized undirected Aleshin walk matrix $P_n$ is symmetric. -/
theorem isSymm_aleshinWalk (n : ℕ) : (aleshinWalk n).IsSymm :=
  (isSymm_aleshinAdj n).smul (1 / 6 : ℝ)

/-! ### 2. Lemma `\ref{lem:comparison}` and Matrix Factorizations (`\ref{cmp:singular}`) -/

/-- Matrix comparison for individual generators: $P_s = D_n P_{\beta_s}$ on $V_n$. -/
theorem aleshinPermMat_eq (n : ℕ) (s : AutomatonState) :
    aleshinPermMat n s = bitComplementMat n * bellaterraPermMat n s := by
  rw [aleshinPermMat, aleshinLevelPerm_eq_bitComplement_mul_bellaterraLevelPerm,
    permMat_mul, bitComplementMat, bellaterraPermMat]

/-- Lemma `\ref{lem:comparison}` (`\eqref{eq:operators}`): $N_n = D_n M_n$. -/
theorem aleshinDirAdj_eq (n : ℕ) :
    aleshinDirAdj n = bitComplementMat n * bellaterraAdj n := by
  simp [aleshinDirAdj, bellaterraAdj, aleshinPermMat_eq, mul_add]

/-- Lemma `\ref{lem:comparison}` (`\eqref{eq:operators}`): $N_n^{\mathsf{T}} = M_n D_n$. -/
theorem aleshinDirAdj_transpose_eq (n : ℕ) :
    (aleshinDirAdj n)ᵀ = bellaterraAdj n * bitComplementMat n := by
  rw [aleshinDirAdj_eq, Matrix.transpose_mul, transpose_bitComplementMat,
    (isSymm_bellaterraAdj n).eq]

/-- Lemma `\ref{lem:comparison}` (`\eqref{eq:operators}`):
$K_n = D_n M_n + M_n D_n$. -/
theorem aleshinAdj_eq (n : ℕ) :
    aleshinAdj n =
      bitComplementMat n * bellaterraAdj n + bellaterraAdj n * bitComplementMat n := by
  rw [aleshinAdj, aleshinDirAdj_transpose_eq, aleshinDirAdj_eq]

/-- Proposition `\ref{cmp:singular}` (`\eqref{cmp:factorization}`): $Q_n = D_n R_n$. -/
theorem aleshinDirWalk_eq (n : ℕ) :
    aleshinDirWalk n = bitComplementMat n * bellaterraWalk n := by
  rw [aleshinDirWalk, bellaterraWalk, aleshinDirAdj_eq, Matrix.mul_smul]

/-- Proposition `\ref{cmp:singular}` (`\eqref{cmp:factorization}`):
$Q_n^{\mathsf{T}} = R_n D_n$. -/
theorem aleshinDirWalk_transpose_eq (n : ℕ) :
    (aleshinDirWalk n)ᵀ = bellaterraWalk n * bitComplementMat n := by
  rw [aleshinDirWalk_eq, Matrix.transpose_mul, transpose_bitComplementMat,
    (isSymm_bellaterraWalk n).eq]

/-- Proposition `\ref{cmp:singular}` (`\eqref{cmp:factorization}`):
$P_n = \frac{1}{2}(D_n R_n + R_n D_n)$. -/
theorem aleshinWalk_eq (n : ℕ) :
    aleshinWalk n =
      (1 / 2 : ℝ) •
        (bitComplementMat n * bellaterraWalk n + bellaterraWalk n * bitComplementMat n) := by
  rw [aleshinWalk, aleshinAdj_eq, bellaterraWalk, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    smul_smul]
  norm_num

/-- Proposition `\ref{cmp:singular}` (`\eqref{cmp:squares}`):
$Q_n^{\mathsf{T}} Q_n = R_n^2$. -/
theorem aleshinDirWalk_transpose_mul_self (n : ℕ) :
    (aleshinDirWalk n)ᵀ * aleshinDirWalk n = bellaterraWalk n ^ 2 := by
  calc
    (aleshinDirWalk n)ᵀ * aleshinDirWalk n
        = (bellaterraWalk n * bitComplementMat n) * (bitComplementMat n * bellaterraWalk n) := by
          rw [aleshinDirWalk_transpose_eq, aleshinDirWalk_eq]
    _ = bellaterraWalk n * (bitComplementMat n * bitComplementMat n) * bellaterraWalk n := by
          simp only [Matrix.mul_assoc]
    _ = bellaterraWalk n ^ 2 := by
          rw [← sq, bitComplementMat_sq, Matrix.mul_one, sq]

/-- Proposition `\ref{cmp:singular}` (`\eqref{cmp:squares}`):
$Q_n Q_n^{\mathsf{T}} = D_n R_n^2 D_n$. -/
theorem aleshinDirWalk_mul_transpose_self (n : ℕ) :
    aleshinDirWalk n * (aleshinDirWalk n)ᵀ =
      bitComplementMat n * bellaterraWalk n ^ 2 * bitComplementMat n := by
  rw [aleshinDirWalk_transpose_eq, aleshinDirWalk_eq, sq]
  simp only [Matrix.mul_assoc]

/-! ### 3. Mean-Zero Subspace $H_n = \mathbf{1}^\perp$ and Operator Norms -/

/-- The continuous linear operator on `EuclideanSpace 𝕜 V` associated to a matrix `A`. -/
noncomputable def matCLM {V : Type*} {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    (A : Matrix V V 𝕜) : EuclideanSpace 𝕜 V →L[𝕜] EuclideanSpace 𝕜 V :=
  Matrix.toEuclideanCLM (n := V) (𝕜 := 𝕜) A

/-- Definitional unfolding of `matCLM A`. -/
theorem matCLM_def {V : Type*} {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    (A : Matrix V V 𝕜) : matCLM A = Matrix.toEuclideanCLM (n := V) (𝕜 := 𝕜) A := rfl

/-- Coordinate evaluation of `matCLM A f`. -/
@[simp]
theorem matCLM_apply_ofLp {V : Type*} {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    (A : Matrix V V 𝕜) (f : EuclideanSpace 𝕜 V) (w : V) :
    (matCLM A f).ofLp w = (A *ᵥ f.ofLp) w := by
  change (Matrix.toLpLin 2 2 A f).ofLp w = (A *ᵥ f.ofLp) w
  rfl

/-- `matCLM` preserves matrix addition. -/
@[simp]
theorem matCLM_add {V : Type*} {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    (A B : Matrix V V 𝕜) : matCLM (A + B) = matCLM A + matCLM B :=
  map_add (Matrix.toEuclideanCLM (n := V) (𝕜 := 𝕜)) A B

/-- `matCLM` preserves scalar multiplication. -/
@[simp]
theorem matCLM_smul {V : Type*} {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    (c : 𝕜) (A : Matrix V V 𝕜) : matCLM (c • A) = c • matCLM A :=
  map_smul (Matrix.toEuclideanCLM (n := V) (𝕜 := 𝕜)) c A

/-- `matCLM` preserves matrix multiplication. -/
@[simp]
theorem matCLM_mul {V : Type*} {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    (A B : Matrix V V 𝕜) : matCLM (A * B) = matCLM A * matCLM B :=
  map_mul (Matrix.toEuclideanCLM (n := V) (𝕜 := 𝕜)) A B

/-- The real mean-zero subspace $H_{n, \mathbb{R}} = \{f : V_n \to \mathbb{R} \mid
\sum_{w \in V_n} f(w) = 0\}$ inside `EuclideanSpace ℝ (WordVec n)`. -/
def meanZeroSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (WordVec n)) where
  carrier := {f | ∑ w : WordVec n, f w = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change ∑ w, (f w + g w) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change ∑ w, c * f w = 0
    rw [← Finset.mul_sum, hf, mul_zero]

/-- The complex mean-zero subspace $H_n = \{f : V_n \to \mathbb{C} \mid
\sum_{w \in V_n} f(w) = 0\}$ inside `EuclideanSpace ℂ (WordVec n)`. -/
def meanZeroSubspaceComplex (n : ℕ) : Submodule ℂ (EuclideanSpace ℂ (WordVec n)) where
  carrier := {f | ∑ w : WordVec n, f w = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change ∑ w, (f w + g w) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change ∑ w, c * f w = 0
    rw [← Finset.mul_sum, hf, mul_zero]

/-- Membership criterion for `meanZeroSubspace n`. -/
@[simp]
theorem mem_meanZeroSubspace_iff {n : ℕ} {f : EuclideanSpace ℝ (WordVec n)} :
    f ∈ meanZeroSubspace n ↔ ∑ w : WordVec n, f w = 0 := Iff.rfl

/-- Membership criterion for `meanZeroSubspaceComplex n`. -/
@[simp]
theorem mem_meanZeroSubspaceComplex_iff {n : ℕ} {f : EuclideanSpace ℂ (WordVec n)} :
    f ∈ meanZeroSubspaceComplex n ↔ ∑ w : WordVec n, f w = 0 := Iff.rfl

/-- Complexification of a real matrix `A : Matrix V V ℝ`. -/
noncomputable def toComplexMat {V : Type*} (A : Matrix V V ℝ) : Matrix V V ℂ :=
  A.map Complex.ofReal

/-- Definitional unfolding of `toComplexMat A`. -/
theorem toComplexMat_def {V : Type*} (A : Matrix V V ℝ) :
    toComplexMat A = A.map Complex.ofReal := rfl

/-- `toComplexMat` preserves matrix addition. -/
@[simp]
theorem toComplexMat_add {V : Type*} (A B : Matrix V V ℝ) :
    toComplexMat (A + B) = toComplexMat A + toComplexMat B := by
  ext i j; simp [toComplexMat]

/-- `toComplexMat` preserves scalar multiplication by `ℝ`. -/
@[simp]
theorem toComplexMat_smul {V : Type*} (c : ℝ) (A : Matrix V V ℝ) :
    toComplexMat (c • A) = (c : ℂ) • toComplexMat A := by
  ext i j; simp [toComplexMat]

/-- `toComplexMat` preserves matrix multiplication. -/
@[simp]
theorem toComplexMat_mul {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    toComplexMat (A * B) = toComplexMat A * toComplexMat B := by
  ext i j; simp [toComplexMat, Matrix.mul_apply]

/-- Conjugate transpose of `toComplexMat A` equals `toComplexMat Aᵀ`. -/
@[simp]
theorem toComplexMat_conjTranspose {V : Type*} (A : Matrix V V ℝ) :
    (toComplexMat A)ᴴ = toComplexMat Aᵀ := by
  ext i j; simp [toComplexMat]

/-- Symmetry of a real matrix implies Hermitianness of its complexification. -/
theorem IsSymm.isHermitian_toComplexMat {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (toComplexMat A).IsHermitian := by
  rw [Matrix.IsHermitian, toComplexMat_conjTranspose, hA.eq]

/-- A real matrix `A` preserves `meanZeroSubspace n` iff every column sum of `A` is constant. -/
theorem matCLM_mem_meanZeroSubspace_of_colSum_const {n : ℕ}
    {A : Matrix (WordVec n) (WordVec n) ℝ} (d : ℝ)
    (hcol : ∀ w : WordVec n, ∑ u : WordVec n, A u w = d)
    {f : EuclideanSpace ℝ (WordVec n)} (hf : f ∈ meanZeroSubspace n) :
    matCLM A f ∈ meanZeroSubspace n := by
  rw [mem_meanZeroSubspace_iff] at hf ⊢
  change ∑ u : WordVec n, (matCLM A f).ofLp u = 0
  simp_rw [matCLM_apply_ofLp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hcol, ← Finset.mul_sum, hf, mul_zero]

/-- Complexification preserves `meanZeroSubspaceComplex n` whenever the real matrix preserves
`meanZeroSubspace n`. -/
theorem matCLM_toComplexMat_mem_meanZeroSubspaceComplex {n : ℕ}
    {A : Matrix (WordVec n) (WordVec n) ℝ}
    (hA : ∀ f : EuclideanSpace ℝ (WordVec n), f ∈ meanZeroSubspace n →
      matCLM A f ∈ meanZeroSubspace n)
    (f : EuclideanSpace ℂ (WordVec n)) (hf : f ∈ meanZeroSubspaceComplex n) :
    matCLM (toComplexMat A) f ∈ meanZeroSubspaceComplex n := by
  let reF : EuclideanSpace ℝ (WordVec n) := WithLp.toLp 2 (fun w ↦ (f w).re)
  let imF : EuclideanSpace ℝ (WordVec n) := WithLp.toLp 2 (fun w ↦ (f w).im)
  have hre : reF ∈ meanZeroSubspace n := by
    rw [mem_meanZeroSubspace_iff]
    have h0 := congrArg Complex.re (mem_meanZeroSubspaceComplex_iff.mp hf)
    simpa [reF] using h0
  have him : imF ∈ meanZeroSubspace n := by
    rw [mem_meanZeroSubspace_iff]
    have h0 := congrArg Complex.im (mem_meanZeroSubspaceComplex_iff.mp hf)
    simpa [imF] using h0
  rw [mem_meanZeroSubspaceComplex_iff]
  apply Complex.ext
  · have h1 := mem_meanZeroSubspace_iff.mp (hA reF hre)
    simpa [toComplexMat, reF, Matrix.mulVec, dotProduct] using h1
  · have h2 := mem_meanZeroSubspace_iff.mp (hA imF him)
    simpa [toComplexMat, imF, Matrix.mulVec, dotProduct] using h2

/-- Restrict a real matrix preserving `meanZeroSubspace n` to a continuous linear operator on
`meanZeroSubspace n`. -/
noncomputable def restrictMeanZero {n : ℕ} (A : Matrix (WordVec n) (WordVec n) ℝ)
    (hA : ∀ f ∈ meanZeroSubspace n, matCLM A f ∈ meanZeroSubspace n) :
    meanZeroSubspace n →L[ℝ] meanZeroSubspace n :=
  (matCLM A).restrict hA

/-- Restrict a complex matrix preserving `meanZeroSubspaceComplex n` to a continuous linear
operator on `meanZeroSubspaceComplex n`. -/
noncomputable def restrictMeanZeroComplex {n : ℕ} (A : Matrix (WordVec n) (WordVec n) ℂ)
    (hA : ∀ f ∈ meanZeroSubspaceComplex n, matCLM A f ∈ meanZeroSubspaceComplex n) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  (matCLM A).restrict hA

/-- Every permutation matrix `permMat ℝ σ` preserves `meanZeroSubspace n`. -/
theorem permMat_mem_meanZeroSubspace {n : ℕ} (σ : Equiv.Perm (WordVec n))
    {f : EuclideanSpace ℝ (WordVec n)} (hf : f ∈ meanZeroSubspace n) :
    matCLM (permMat ℝ σ) f ∈ meanZeroSubspace n := by
  rw [mem_meanZeroSubspace_iff] at hf ⊢
  change ∑ u : WordVec n, (matCLM (permMat ℝ σ) f).ofLp u = 0
  simp_rw [matCLM_apply_ofLp]
  rw [sum_permMat_mulVec, hf]

/-- Column permutation matrices are orthogonal on `EuclideanSpace ℝ V`. -/
theorem norm_matCLM_permMat {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (f : EuclideanSpace ℝ V) :
    ‖matCLM (permMat ℝ σ) f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [matCLM_apply_ofLp, permMat_mulVec, Real.norm_eq_abs, sq_abs]
  exact Equiv.sum_comp σ⁻¹ (fun u ↦ (f.ofLp u) ^ 2)

/-- Complexified column permutation matrices are unitary on `EuclideanSpace ℂ V`. -/
theorem norm_matCLM_toComplexMat_permMat {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (f : EuclideanSpace ℂ V) :
    ‖matCLM (toComplexMat (permMat ℝ σ)) f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have hentry : ∀ u : V,
      (matCLM (toComplexMat (permMat ℝ σ)) f).ofLp u = f.ofLp (σ⁻¹ u) := by
    intro u
    rw [matCLM_apply_ofLp]
    simp only [toComplexMat, Matrix.map_apply, Matrix.mulVec, dotProduct, permMat_apply,
      apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
    rw [Finset.sum_eq_single (σ⁻¹ u)]
    · simp
    · intro x _ hx
      have hux : u ≠ σ x := fun h ↦ hx (by simp [h])
      simp [hux]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hentry]
  exact Equiv.sum_comp σ⁻¹ (fun u ↦ ‖f.ofLp u‖ ^ 2)

/-- For any real matrix `A` preserving `meanZeroSubspace n`, the operator norm of its
complexification on `meanZeroSubspaceComplex n` equals the operator norm of `A` on
`meanZeroSubspace n`. -/
theorem norm_restrictMeanZeroComplex_toComplexMat_eq {n : ℕ}
    (A : Matrix (WordVec n) (WordVec n) ℝ)
    (hA : ∀ f ∈ meanZeroSubspace n, matCLM A f ∈ meanZeroSubspace n) :
    ‖restrictMeanZeroComplex (toComplexMat A)
        (matCLM_toComplexMat_mem_meanZeroSubspaceComplex hA)‖ =
      ‖restrictMeanZero A hA‖ := by
  set TC := restrictMeanZeroComplex (toComplexMat A)
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex hA)
  set TR := restrictMeanZero A hA
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound TC (norm_nonneg TR) fun f ↦ ?_
    let reF : EuclideanSpace ℝ (WordVec n) := WithLp.toLp 2 (fun w ↦ (f.1 w).re)
    let imF : EuclideanSpace ℝ (WordVec n) := WithLp.toLp 2 (fun w ↦ (f.1 w).im)
    have hre : reF ∈ meanZeroSubspace n := by
      rw [mem_meanZeroSubspace_iff]
      simpa [reF] using congrArg Complex.re (mem_meanZeroSubspaceComplex_iff.mp f.2)
    have him : imF ∈ meanZeroSubspace n := by
      rw [mem_meanZeroSubspace_iff]
      simpa [imF] using congrArg Complex.im (mem_meanZeroSubspaceComplex_iff.mp f.2)
    have hnorm_f : ‖f‖ ^ 2 = ‖reF‖ ^ 2 + ‖imF‖ ^ 2 := by
      change ‖f.1‖ ^ 2 = ‖reF‖ ^ 2 + ‖imF‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [reF, imF, sq]
    have hnorm_Tf : ‖TC f‖ ^ 2 = ‖TR ⟨reF, hre⟩‖ ^ 2 + ‖TR ⟨imF, him⟩‖ ^ 2 := by
      change ‖matCLM (toComplexMat A) f.1‖ ^ 2 =
        ‖matCLM A reF‖ ^ 2 + ‖matCLM A imF‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hre_w : ((matCLM (toComplexMat A) f.1).ofLp w).re =
          (matCLM A reF).ofLp w := by
        simp [toComplexMat, reF, Matrix.mulVec, dotProduct]
      have him_w : ((matCLM (toComplexMat A) f.1).ofLp w).im =
          (matCLM A imF).ofLp w := by
        simp [toComplexMat, imF, Matrix.mulVec, dotProduct]
      rw [Complex.sq_norm, Complex.normSq_apply, ← hre_w, ← him_w]
      simp [Real.norm_eq_abs, sq]
    have h1 : ‖TR ⟨reF, hre⟩‖ ≤ ‖TR‖ * ‖reF‖ := TR.le_opNorm ⟨reF, hre⟩
    have h2 : ‖TR ⟨imF, him⟩‖ ≤ ‖TR‖ * ‖imF‖ := TR.le_opNorm ⟨imF, him⟩
    have hsq : ‖TC f‖ ^ 2 ≤ (‖TR‖ * ‖f‖) ^ 2 := by
      calc
        ‖TC f‖ ^ 2 = ‖TR ⟨reF, hre⟩‖ ^ 2 + ‖TR ⟨imF, him⟩‖ ^ 2 := hnorm_Tf
        _ ≤ (‖TR‖ * ‖reF‖) ^ 2 + (‖TR‖ * ‖imF‖) ^ 2 := by gcongr
        _ = ‖TR‖ ^ 2 * (‖reF‖ ^ 2 + ‖imF‖ ^ 2) := by ring
        _ = (‖TR‖ * ‖f‖) ^ 2 := by rw [← hnorm_f]; ring
    nlinarith [norm_nonneg (TC f), mul_nonneg (norm_nonneg TR) (norm_nonneg f)]
  · refine ContinuousLinearMap.opNorm_le_bound TR (norm_nonneg TC) fun g ↦ ?_
    let gC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun w ↦ (g.1 w : ℂ))
    have hgC : gC ∈ meanZeroSubspaceComplex n := by
      rw [mem_meanZeroSubspaceComplex_iff]
      have hsum : (∑ w : WordVec n, (g.1 w : ℂ)) = ((∑ w : WordVec n, g.1 w : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsum, mem_meanZeroSubspace_iff.mp g.2, Complex.ofReal_zero]
    have hnorm_g : ‖gC‖ = ‖g‖ := by
      change ‖gC‖ = ‖g.1‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [gC]
    have hnorm_Tg : ‖TC ⟨gC, hgC⟩‖ = ‖TR g‖ := by
      change ‖matCLM (toComplexMat A) gC‖ = ‖matCLM A g.1‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hw : (matCLM (toComplexMat A) gC).ofLp w =
          ((matCLM A g.1).ofLp w : ℂ) := by
        simp [toComplexMat, gC, Matrix.mulVec, dotProduct]
      rw [hw, Complex.norm_real]
    calc
      ‖TR g‖ = ‖TC ⟨gC, hgC⟩‖ := hnorm_Tg.symm
      _ ≤ ‖TC‖ * ‖(⟨gC, hgC⟩ : meanZeroSubspaceComplex n)‖ := TC.le_opNorm ⟨gC, hgC⟩
      _ = ‖TC‖ * ‖g‖ := by rw [show ‖(⟨gC, hgC⟩ : meanZeroSubspaceComplex n)‖ = ‖gC‖ from rfl,
          hnorm_g]

/-! ### 4. Restricted Operators on $H_n$ and Proposition `\ref{cmp:singular}` -/

/-- `bitComplementMat n` preserves `meanZeroSubspace n`. -/
theorem bitComplementMat_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (bitComplementMat n) f ∈ meanZeroSubspace n :=
  permMat_mem_meanZeroSubspace (bitComplementLevelPerm n) hf

/-- `bellaterraAdj n` preserves `meanZeroSubspace n`. -/
theorem bellaterraAdj_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (bellaterraAdj n) f ∈ meanZeroSubspace n := by
  simp only [bellaterraAdj, matCLM_add, add_apply]
  exact add_mem (add_mem (permMat_mem_meanZeroSubspace _ hf) (permMat_mem_meanZeroSubspace _ hf))
    (permMat_mem_meanZeroSubspace _ hf)

/-- `bellaterraWalk n` preserves `meanZeroSubspace n`. -/
theorem bellaterraWalk_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (bellaterraWalk n) f ∈ meanZeroSubspace n := by
  simp only [bellaterraWalk, matCLM_smul, smul_apply]
  exact Submodule.smul_mem _ _ (bellaterraAdj_mem_meanZeroSubspace n f hf)

/-- `aleshinDirAdj n` preserves `meanZeroSubspace n`. -/
theorem aleshinDirAdj_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (aleshinDirAdj n) f ∈ meanZeroSubspace n := by
  simp only [aleshinDirAdj, matCLM_add, add_apply]
  exact add_mem (add_mem (permMat_mem_meanZeroSubspace _ hf) (permMat_mem_meanZeroSubspace _ hf))
    (permMat_mem_meanZeroSubspace _ hf)

/-- `(aleshinDirAdj n)ᵀ` preserves `meanZeroSubspace n`. -/
theorem aleshinDirAdj_transpose_mem_meanZeroSubspace (n : ℕ)
    (f : EuclideanSpace ℝ (WordVec n)) (hf : f ∈ meanZeroSubspace n) :
    matCLM (aleshinDirAdj n)ᵀ f ∈ meanZeroSubspace n := by
  rw [aleshinDirAdj_transpose_eq, matCLM_mul]
  exact bellaterraAdj_mem_meanZeroSubspace n _ (bitComplementMat_mem_meanZeroSubspace n f hf)

/-- `aleshinAdj n` preserves `meanZeroSubspace n`. -/
theorem aleshinAdj_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (aleshinAdj n) f ∈ meanZeroSubspace n := by
  simp only [aleshinAdj, matCLM_add, add_apply]
  exact add_mem (aleshinDirAdj_mem_meanZeroSubspace n f hf)
    (aleshinDirAdj_transpose_mem_meanZeroSubspace n f hf)

/-- `aleshinWalk n` preserves `meanZeroSubspace n`. -/
theorem aleshinWalk_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (aleshinWalk n) f ∈ meanZeroSubspace n := by
  simp only [aleshinWalk, matCLM_smul, smul_apply]
  exact Submodule.smul_mem _ _ (aleshinAdj_mem_meanZeroSubspace n f hf)

/-- `aleshinDirWalk n` preserves `meanZeroSubspace n`. -/
theorem aleshinDirWalk_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (aleshinDirWalk n) f ∈ meanZeroSubspace n := by
  simp only [aleshinDirWalk, matCLM_smul, smul_apply]
  exact Submodule.smul_mem _ _ (aleshinDirAdj_mem_meanZeroSubspace n f hf)

/-- `(aleshinDirWalk n)ᵀ` preserves `meanZeroSubspace n`. -/
theorem aleshinDirWalk_transpose_mem_meanZeroSubspace (n : ℕ)
    (f : EuclideanSpace ℝ (WordVec n)) (hf : f ∈ meanZeroSubspace n) :
    matCLM (aleshinDirWalk n)ᵀ f ∈ meanZeroSubspace n := by
  rw [aleshinDirWalk_transpose_eq, matCLM_mul]
  exact bellaterraWalk_mem_meanZeroSubspace n _ (bitComplementMat_mem_meanZeroSubspace n f hf)

/-- `bellPaperAdj n` preserves `meanZeroSubspace n`. -/
theorem bellPaperAdj_mem_meanZeroSubspace (n : ℕ) (f : EuclideanSpace ℝ (WordVec n))
    (hf : f ∈ meanZeroSubspace n) :
    matCLM (bellPaperAdj n) f ∈ meanZeroSubspace n := by
  simp only [bellPaperAdj, matCLM_add, add_apply]
  exact add_mem (add_mem (permMat_mem_meanZeroSubspace _ hf) (permMat_mem_meanZeroSubspace _ hf))
    (permMat_mem_meanZeroSubspace _ hf)

/-- Restriction $P_n|_{H_n}$ of the normalized undirected Aleshin walk operator to $H_n$. -/
noncomputable def aleshinWalkH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (aleshinWalk n))
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex (aleshinWalk_mem_meanZeroSubspace n))

/-- Restriction $Q_n|_{H_n}$ of the normalized directed Aleshin walk operator to $H_n$. -/
noncomputable def aleshinDirWalkH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (aleshinDirWalk n))
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex
      (aleshinDirWalk_mem_meanZeroSubspace n))

/-- Restriction $Q_n^*|_{H_n}$ of the adjoint normalized directed Aleshin walk operator to
$H_n$. -/
noncomputable def aleshinDirWalkAdjH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (aleshinDirWalk n)ᵀ)
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex
      (aleshinDirWalk_transpose_mem_meanZeroSubspace n))

/-- Restriction $R_n|_{H_n}$ of the normalized Bellaterra walk operator to $H_n$. -/
noncomputable def bellaterraWalkH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (bellaterraWalk n))
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex
      (bellaterraWalk_mem_meanZeroSubspace n))

/-- Restriction $M_n|_{H_n}$ of the Bellaterra adjacency operator to $H_n$. -/
noncomputable def bellaterraAdjH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (bellaterraAdj n))
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex
      (bellaterraAdj_mem_meanZeroSubspace n))

/-- Restriction $K_n|_{H_n}$ of the undirected Aleshin adjacency operator to $H_n$. -/
noncomputable def aleshinAdjH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (aleshinAdj n))
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex
      (aleshinAdj_mem_meanZeroSubspace n))

/-- Restriction $\widehat{M}_n|_{H_n}$ of the `\cite{Bell}` adjacency operator to $H_n$. -/
noncomputable def bellPaperAdjH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (bellPaperAdj n))
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex
      (bellPaperAdj_mem_meanZeroSubspace n))

/-- Restriction $D_n|_{H_n}$ of bit-complementation to $H_n$. -/
noncomputable def bitComplementH (n : ℕ) :
    meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n :=
  restrictMeanZeroComplex (toComplexMat (bitComplementMat n))
    (matCLM_toComplexMat_mem_meanZeroSubspaceComplex
      (bitComplementMat_mem_meanZeroSubspace n))

/-- `bitComplementH n` is an isometry on $H_n$: $\|D_n f\| = \|f\|$. -/
theorem norm_bitComplementH_apply (n : ℕ) (f : meanZeroSubspaceComplex n) :
    ‖bitComplementH n f‖ = ‖f‖ :=
  norm_matCLM_toComplexMat_permMat (bitComplementLevelPerm n) f.1

/-- `bitComplementH n` is an involution: $(D_n|_{H_n})^2 = 1$. -/
@[simp]
theorem bitComplementH_sq (n : ℕ) : bitComplementH n ^ 2 = 1 := by
  ext f w
  have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
    (T f.1).ofLp w) (by
      calc
        matCLM (toComplexMat (bitComplementMat n)) *
            matCLM (toComplexMat (bitComplementMat n))
            = matCLM (toComplexMat (bitComplementMat n ^ 2)) := by
                rw [← matCLM_mul, ← toComplexMat_mul, sq]
        _ = 1 := by simp [bitComplementMat_sq, toComplexMat, matCLM])
  exact h

/-- Relation between `bellaterraWalkH n` and `bellaterraAdjH n`:
$R_n|_{H_n} = \frac{1}{3} M_n|_{H_n}$. -/
theorem bellaterraWalkH_eq (n : ℕ) :
    bellaterraWalkH n = ((1 / 3 : ℝ) : ℂ) • bellaterraAdjH n := by
  ext f w
  have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
    (T f.1).ofLp w) (by
      calc
        matCLM (toComplexMat (bellaterraWalk n))
            = ((1 / 3 : ℝ) : ℂ) • matCLM (toComplexMat (bellaterraAdj n)) := by
                rw [bellaterraWalk, toComplexMat_smul, matCLM_smul])
  exact h

/-- Norm identity $\|R_n|_{H_n}\| = \frac{1}{3} \|M_n|_{H_n}\|$. -/
theorem norm_bellaterraWalkH_eq (n : ℕ) :
    ‖bellaterraWalkH n‖ = (1 / 3 : ℝ) * ‖bellaterraAdjH n‖ := by
  rw [bellaterraWalkH_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

/-- Relation between `aleshinWalkH n` and `aleshinAdjH n`:
$P_n|_{H_n} = \frac{1}{6} K_n|_{H_n}$. -/
theorem aleshinWalkH_eq_sixth (n : ℕ) :
    aleshinWalkH n = ((1 / 6 : ℝ) : ℂ) • aleshinAdjH n := by
  ext f w
  have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
    (T f.1).ofLp w) (by
      calc
        matCLM (toComplexMat (aleshinWalk n))
            = ((1 / 6 : ℝ) : ℂ) • matCLM (toComplexMat (aleshinAdj n)) := by
                rw [aleshinWalk, toComplexMat_smul, matCLM_smul])
  exact h

/-- Operator identities on $H_n$: $Q_n|_{H_n} = D_n|_{H_n} R_n|_{H_n}$. -/
theorem aleshinDirWalkH_eq (n : ℕ) :
    aleshinDirWalkH n = bitComplementH n * bellaterraWalkH n := by
  ext f w
  have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
    (T f.1).ofLp w) (by
      calc
        matCLM (toComplexMat (aleshinDirWalk n))
            = matCLM (toComplexMat (bitComplementMat n)) *
                matCLM (toComplexMat (bellaterraWalk n)) := by
                rw [aleshinDirWalk_eq, toComplexMat_mul, matCLM_mul])
  exact h

/-- Adjoint factorization on $H_n$: $Q_n^*|_{H_n} = R_n|_{H_n} D_n|_{H_n}$. -/
theorem aleshinDirWalkAdjH_eq (n : ℕ) :
    aleshinDirWalkAdjH n = bellaterraWalkH n * bitComplementH n := by
  ext f w
  have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
    (T f.1).ofLp w) (by
      calc
        matCLM (toComplexMat (aleshinDirWalk n)ᵀ)
            = matCLM (toComplexMat (bellaterraWalk n)) *
                matCLM (toComplexMat (bitComplementMat n)) := by
                rw [aleshinDirWalk_transpose_eq, toComplexMat_mul, matCLM_mul])
  exact h

/-- Average decomposition on $H_n$:
$P_n|_{H_n} = \frac{1}{2}(Q_n|_{H_n} + Q_n^*|_{H_n})$. -/
theorem aleshinWalkH_eq_avg (n : ℕ) :
    aleshinWalkH n = ((1 / 2 : ℝ) : ℂ) • (aleshinDirWalkH n + aleshinDirWalkAdjH n) := by
  ext f w
  have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
    (T f.1).ofLp w) (by
      calc
        matCLM (toComplexMat (aleshinWalk n))
            = ((1 / 2 : ℝ) : ℂ) • (matCLM (toComplexMat (aleshinDirWalk n)) +
                matCLM (toComplexMat (aleshinDirWalk n)ᵀ)) := by
                simp only [aleshinWalk, aleshinAdj, aleshinDirWalk, Matrix.transpose_smul,
                  toComplexMat_smul, toComplexMat_add, matCLM_smul, matCLM_add, smul_add,
                  smul_smul]
                norm_num)
  exact h

/-- Proposition `\ref{cmp:singular}` (singular values with multiplicity): for any eigenvector
$f \in H_n$ of $R_n|_{H_n}$ with eigenvalue $\lambda \in \mathbb{R}$,
$(Q_n^* Q_n)|_{H_n} f = \lambda^2 f$. -/
theorem aleshinDirWalkH_adjoint_mul_self_eigenvector (n : ℕ) {f : meanZeroSubspaceComplex n}
    {lam : ℝ} (hf : bellaterraWalkH n f = (lam : ℂ) • f) :
    (aleshinDirWalkAdjH n * aleshinDirWalkH n) f = ((lam ^ 2 : ℝ) : ℂ) • f := by
  have hsq : aleshinDirWalkAdjH n * aleshinDirWalkH n = bellaterraWalkH n ^ 2 := by
    ext g w
    have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
      (T g.1).ofLp w) (by
        calc
          matCLM (toComplexMat (aleshinDirWalk n)ᵀ) *
              matCLM (toComplexMat (aleshinDirWalk n))
              = matCLM (toComplexMat (bellaterraWalk n)) *
                  matCLM (toComplexMat (bellaterraWalk n)) := by
                  rw [← matCLM_mul, ← toComplexMat_mul, aleshinDirWalk_transpose_mul_self, sq,
                    toComplexMat_mul, matCLM_mul])
    exact h
  rw [hsq, sq]
  change bellaterraWalkH n (bellaterraWalkH n f) = ((lam ^ 2 : ℝ) : ℂ) • f
  rw [hf, map_smul, hf, smul_smul]
  push_cast
  ring_nf

/-- Proposition `\ref{cmp:singular}` (`\eqref{cmp:exact-norm}`):
$\|Q_n|_{H_n}\| = \|R_n|_{H_n}\|$. -/
theorem norm_aleshinDirWalkH_eq (n : ℕ) :
    ‖aleshinDirWalkH n‖ = ‖bellaterraWalkH n‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [aleshinDirWalkH_eq]
    change ‖bitComplementH n (bellaterraWalkH n f)‖ ≤ ‖bellaterraWalkH n‖ * ‖f‖
    rw [norm_bitComplementH_apply]
    exact (bellaterraWalkH n).le_opNorm f
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have h1 : bellaterraWalkH n f = bitComplementH n (aleshinDirWalkH n f) := by
      have hsq : (bitComplementH n ^ 2) (bellaterraWalkH n f) = bellaterraWalkH n f := by
        rw [bitComplementH_sq]; rfl
      simpa [sq, aleshinDirWalkH_eq] using hsq.symm
    rw [h1, norm_bitComplementH_apply]
    exact (aleshinDirWalkH n).le_opNorm f

/-- Proposition `\ref{cmp:singular}` (`\eqref{cmp:exact-norm}`):
$\|Q_n^*|_{H_n}\| = \|R_n|_{H_n}\|$. -/
theorem norm_aleshinDirWalkAdjH_eq (n : ℕ) :
    ‖aleshinDirWalkAdjH n‖ = ‖bellaterraWalkH n‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [aleshinDirWalkAdjH_eq]
    change ‖bellaterraWalkH n (bitComplementH n f)‖ ≤ ‖bellaterraWalkH n‖ * ‖f‖
    calc
      ‖bellaterraWalkH n (bitComplementH n f)‖
          ≤ ‖bellaterraWalkH n‖ * ‖bitComplementH n f‖ := (bellaterraWalkH n).le_opNorm _
      _ = ‖bellaterraWalkH n‖ * ‖f‖ := by rw [norm_bitComplementH_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have h1 : bellaterraWalkH n f = aleshinDirWalkAdjH n (bitComplementH n f) := by
      have hsq : bellaterraWalkH n ((bitComplementH n ^ 2) f) = bellaterraWalkH n f := by
        rw [bitComplementH_sq]; rfl
      simpa [sq, aleshinDirWalkAdjH_eq] using hsq.symm
    rw [h1]
    calc
      ‖aleshinDirWalkAdjH n (bitComplementH n f)‖
          ≤ ‖aleshinDirWalkAdjH n‖ * ‖bitComplementH n f‖ := (aleshinDirWalkAdjH n).le_opNorm _
      _ = ‖aleshinDirWalkAdjH n‖ * ‖f‖ := by rw [norm_bitComplementH_apply]

end Matrices

end Papers.arxiv_2610_30662
