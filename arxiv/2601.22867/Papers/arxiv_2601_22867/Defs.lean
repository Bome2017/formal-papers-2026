module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Oehme, "Randomized Methods for
   Kernelized DMD", arXiv:2601.22867, https://arxiv.org/abs/2601.22867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Shared Definitions and Canonical Carriers for `arXiv:2601.22867`

This module defines the shared structures, thin-SVD predicates, observable/Gramian definitions,
and algorithm output bundles used across the formalization of Peter Oehme, *Randomized Methods
for Kernelized DMD* (`arXiv:2601.22867`, `paper.tex`).
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2601_22867

open Matrix

/-- Predicate expressing that `A = U * Σ * Vᴴ` is a rank-`R` thin singular value decomposition
with orthonormal columns (`Uᴴ * U = 1`, `Vᴴ * V = 1`) and Hermitian invertible `Σ`. -/
@[expose]
def IsThinSVD {M L R : ℕ}
    (A : Matrix (Fin M) (Fin L) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (V : Matrix (Fin L) (Fin R) ℂ) : Prop :=
  A = U * Sigma * (V)ᴴ ∧ (U)ᴴ * U = 1 ∧ (V)ᴴ * V = 1 ∧ Sigma.IsHermitian ∧ IsUnit Sigma

/-- Definitional expansion of `IsThinSVD`. -/
theorem isThinSVD_def {M L R : ℕ}
    (A : Matrix (Fin M) (Fin L) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (V : Matrix (Fin L) (Fin R) ℂ) :
    IsThinSVD A U Sigma V ↔
      A = U * Sigma * (V)ᴴ ∧ (U)ᴴ * U = 1 ∧ (V)ᴴ * V = 1 ∧ Sigma.IsHermitian ∧ IsUnit Sigma :=
  Iff.rfl

/-- The `M × L` observable snapshot matrix `Ψ_X` whose `m`-th row is `Ψ(X.col m)` for a dictionary
of observables `Ψ : (Fin N → ℂ) → Fin L → ℂ` and snapshot matrix
`X : Matrix (Fin N) (Fin M) ℂ`. -/
@[expose]
def observableSnapshotMatrix {N M L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun m l ↦ Psi (X.col m) l

/-- Definitional expansion of `observableSnapshotMatrix`. -/
theorem observableSnapshotMatrix_def {N M L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) :
    observableSnapshotMatrix Psi X = Matrix.of fun m l ↦ Psi (X.col m) l := rfl

/-- Entrywise evaluation of `observableSnapshotMatrix`. -/
@[simp, grind =]
theorem observableSnapshotMatrix_apply {N M L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (l : Fin L) :
    observableSnapshotMatrix Psi X m l = Psi (X.col m) l := rfl

/-- The positive semidefinite kernel `k(x, y) = Ψ(y) · star (Ψ(x))` induced by a feature map
`Ψ : (Fin N → ℂ) → Fin L → ℂ`. -/
@[expose]
def featureKernel {N L : ℕ} (Psi : (Fin N → ℂ) → Fin L → ℂ) (x y : Fin N → ℂ) : ℂ :=
  dotProduct (Psi y) (star (Psi x))

/-- Definitional expansion of `featureKernel`. -/
theorem featureKernel_def {N L : ℕ} (Psi : (Fin N → ℂ) → Fin L → ℂ) (x y : Fin N → ℂ) :
    featureKernel Psi x y = dotProduct (Psi y) (star (Psi x)) := rfl

/-- The `M × M` kernel Gram matrix `G = k(X, X)` with entries `G i j = k (X.col j) (X.col i)`. -/
@[expose]
def gramMatrix {N M : ℕ} (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ k (X.col j) (X.col i)

/-- Definitional expansion of `gramMatrix`. -/
theorem gramMatrix_def {N M : ℕ} (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) :
    gramMatrix k X = Matrix.of fun i j ↦ k (X.col j) (X.col i) := rfl

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {N M : ℕ} (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (i j : Fin M) :
    gramMatrix k X i j = k (X.col j) (X.col i) := rfl

/-- The `M × M` cross-Gram matrix `A = k(X, Y)` with entries `A i j = k (X.col j) (Y.col i)`. -/
@[expose]
def crossGramMatrix {N M : ℕ} (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (X Y : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ k (X.col j) (Y.col i)

/-- Definitional expansion of `crossGramMatrix`. -/
theorem crossGramMatrix_def {N M : ℕ} (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (X Y : Matrix (Fin N) (Fin M) ℂ) :
    crossGramMatrix k X Y = Matrix.of fun i j ↦ k (X.col j) (Y.col i) := rfl

/-- Entrywise evaluation of `crossGramMatrix`. -/
@[simp, grind =]
theorem crossGramMatrix_apply {N M : ℕ} (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (X Y : Matrix (Fin N) (Fin M) ℂ) (i j : Fin M) :
    crossGramMatrix k X Y i j = k (X.col j) (Y.col i) := rfl

/-- For the feature kernel `k(x, y) = Ψ(y) · star (Ψ(x))`, `G = k(X, X) = Ψ_X * Ψ_Xᴴ`. -/
theorem gramMatrix_featureKernel_eq {N M L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) :
    gramMatrix (featureKernel Psi) X =
      observableSnapshotMatrix Psi X * (observableSnapshotMatrix Psi X)ᴴ := by
  ext i j
  simp [gramMatrix_apply, featureKernel_def, Matrix.mul_apply, dotProduct]

/-- For the feature kernel `k(x, y) = Ψ(y) · star (Ψ(x))`, `A = k(X, Y) = Ψ_Y * Ψ_Xᴴ`. -/
theorem crossGramMatrix_featureKernel_eq {N M L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X Y : Matrix (Fin N) (Fin M) ℂ) :
    crossGramMatrix (featureKernel Psi) X Y =
      observableSnapshotMatrix Psi Y * (observableSnapshotMatrix Psi X)ᴴ := by
  ext i j
  simp [crossGramMatrix_apply, featureKernel_def, Matrix.mul_apply, dotProduct]

/-- The feature-kernel Gram matrix `G = k(X, X)` is Hermitian positive semidefinite. -/
theorem gramMatrix_featureKernel_posSemidef {N M L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) :
    (gramMatrix (featureKernel Psi) X).PosSemidef := by
  rw [gramMatrix_featureKernel_eq]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (observableSnapshotMatrix Psi X)ᴴ

/-- Output bundle of Algorithm 1 (`KDMD`): eigenvalues `Λ`, evaluated
eigenfunctions `Φ(X) = U * Σ * V ∈ ℂ^{M × R}`, DMD modes `Ξ = X * U * Σ⁺ * W ∈ ℂ^{N × R}`, and
data-driven residuals `r : Fin R → ℝ`. -/
@[ext]
structure KdmdOutput (N M R : ℕ) where
  /-- Ritz eigenvalues `λ_1, …, λ_R`. -/
  eigenvalues : Fin R → ℂ
  /-- Evaluated Koopman eigenfunctions `Φ(X) = U * Σ * V`. -/
  eigenfunctions : Matrix (Fin M) (Fin R) ℂ
  /-- Spatial DMD modes `Ξ = X * U * Σ⁺ * W`. -/
  modes : Matrix (Fin N) (Fin R) ℂ
  /-- Data-driven residuals `r(i)` from `\label{eq:kdmd-residual}`. -/
  residuals : Fin R → ℝ

/-- Output bundle of Algorithm 2 (`KDMD with randomized sampling`,
`paper.tex:191–204`). -/
@[ext]
structure RandomizedKdmdOutput (N M R : ℕ) where
  /-- Ritz eigenvalues `λ_1, …, λ_R`. -/
  eigenvalues : Fin R → ℂ
  /-- Evaluated Koopman eigenfunctions `Φ(X) = U * Σ * V`. -/
  eigenfunctions : Matrix (Fin M) (Fin R) ℂ
  /-- Spatial DMD modes `Ξ = X * U * Σ⁺ * W`. -/
  modes : Matrix (Fin N) (Fin R) ℂ
  /-- Pivot-subsampled data-driven residuals `r(i)` from `\label{eq:rkdmd-residual}`. -/
  residuals : Fin R → ℝ

end Papers.arxiv_2601_22867
