module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Loucheur, P. -A. Absil, Michel
   Journée, "Graph-Regularized Low-Rank Matrix Completion by Variable Projection",
   arXiv:2607.09546 (v1), https://arxiv.org/abs/2607.09546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Ring

/-!
# Graph-Regularized Low-Rank Matrix Completion: Core Operators and Objective

This module defines the matrix completion observation projections, $\Omega$-seminorms, Frobenius
inner product and squared norm, graph Dirichlet seminorms, column-major matrix vectorization,
and the graph-regularized Riemannian trust-region matrix completion (GR-RTRMC) objective
function together with its Stiefel Frobenius reformulation and quadratic inner system.

## Main declarations

- `Papers.arxiv_2607_09546.projOmega`, `Papers.arxiv_2607_09546.projOmegaCompl`: entry
  restriction operators $\mathcal{P}_\Omega$ and $\mathcal{P}_{\overline{\Omega}}$.
- `Papers.arxiv_2607_09546.omegaNormSq`, `Papers.arxiv_2607_09546.omegaComplNormSq`:
  squared $\Omega$-seminorm and complement seminorm.
- `Papers.arxiv_2607_09546.frobInner`, `Papers.arxiv_2607_09546.frobNormSq`:
  Frobenius inner product and squared Frobenius norm.
- `Papers.arxiv_2607_09546.dirichletSeminormSq`: graph Laplacian Dirichlet seminorm
  $\mathrm{Tr}(U^T L U)$.
- `Papers.arxiv_2607_09546.vec`, `Papers.arxiv_2607_09546.unvec`: column-major matrix
  vectorization and inverse.
- `Papers.arxiv_2607_09546.fullObjective`, `Papers.arxiv_2607_09546.stiefelObjective`:
  the GR-RTRMC objective $h(U, W)$ and its orthonormal-column reformulation.
- `Papers.arxiv_2607_09546.innerSystemMatrix`, `Papers.arxiv_2607_09546.innerSystemRhs`:
  the quadratic Hessian matrix $A(U)$ and right-hand side $b(U)$ for minimizing $h(U, \cdot)$.

## Source correspondence

- Section 1 (Equations (1)–(10))
- Section 2 (Equations (11), (16)–(17), (19)–(20), and (31)–(37)). The formalization uses
  consistent linear graph regularization weights $\lambda_u, \lambda_w$ throughout, matching
  Equations (10)–(11), (16), (20), (31), and the paragraph after Equation (37) rather than the
  transient squared weights printed in the intermediate derivation leading to Equations (33)
  and (35).
-/

@[expose] public section

namespace Papers.arxiv_2607_09546

open Matrix
open scoped Kronecker

section Projections

variable {m n : ℕ}

/-- Indicator matrix of the observed index set $\Omega \subseteq \mathrm{Fin}\, m \times
\mathrm{Fin}\, n$. -/
def maskMatrix (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ Ω then 1 else 0

theorem maskMatrix_def (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] :
    maskMatrix Ω = Matrix.of fun i j ↦ if (i, j) ∈ Ω then 1 else 0 := rfl

@[simp]
theorem maskMatrix_apply (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (i : Fin m) (j : Fin n) :
    maskMatrix Ω i j = if (i, j) ∈ Ω then 1 else 0 := rfl

/-- Observation sampling projection $\mathcal{P}_\Omega(X)$ restricting $X$ to entries in
$\Omega$. -/
def projOmega (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ Ω then X i j else 0

theorem projOmega_def (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    projOmega Ω X = Matrix.of fun i j ↦ if (i, j) ∈ Ω then X i j else 0 := rfl

@[simp]
theorem projOmega_apply (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    projOmega Ω X i j = if (i, j) ∈ Ω then X i j else 0 := rfl

/-- Complement sampling projection $\mathcal{P}_{\overline{\Omega}}(X)$ restricting $X$ to
$\Omega^c$. -/
def projOmegaCompl (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ Ω then 0 else X i j

theorem projOmegaCompl_def (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    projOmegaCompl Ω X = Matrix.of fun i j ↦ if (i, j) ∈ Ω then 0 else X i j := rfl

@[simp]
theorem projOmegaCompl_apply (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    projOmegaCompl Ω X i j = if (i, j) ∈ Ω then 0 else X i j := rfl

theorem projOmega_eq_maskMatrix_hadamard (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    projOmega Ω X = maskMatrix Ω ⊙ X := by
  ext i j
  simp only [projOmega_apply, hadamard_apply, maskMatrix_apply]
  split_ifs <;> ring

theorem projOmega_add_projOmegaCompl (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    projOmega Ω X + projOmegaCompl Ω X = X := by
  ext i j
  change projOmega Ω X i j + projOmegaCompl Ω X i j = X i j
  simp only [projOmega_apply, projOmegaCompl_apply]
  split_ifs <;> ring

@[simp]
theorem projOmega_idem (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    projOmega Ω (projOmega Ω X) = projOmega Ω X := by
  ext i j
  simp only [projOmega_apply]
  split_ifs <;> rfl

/-- Squared $\Omega$-seminorm $\|X\|_\Omega^2 = \sum_{(i,j)\in\Omega} X_{ij}^2$. -/
def omegaNormSq (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, if (i, j) ∈ Ω then (X i j) ^ 2 else 0

theorem omegaNormSq_def (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    omegaNormSq Ω X = ∑ i : Fin m, ∑ j : Fin n, if (i, j) ∈ Ω then (X i j) ^ 2 else 0 := rfl

/-- Squared complement $\overline{\Omega}$-seminorm
$\|X\|_{\overline{\Omega}}^2 = \sum_{(i,j)\notin\Omega} X_{ij}^2$. -/
def omegaComplNormSq (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, if (i, j) ∈ Ω then 0 else (X i j) ^ 2

theorem omegaComplNormSq_def (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    omegaComplNormSq Ω X = ∑ i : Fin m, ∑ j : Fin n, if (i, j) ∈ Ω then 0 else (X i j) ^ 2 := rfl

theorem omegaNormSq_nonneg (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ omegaNormSq Ω X := by
  rw [omegaNormSq_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

theorem omegaComplNormSq_nonneg (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ omegaComplNormSq Ω X := by
  rw [omegaComplNormSq_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

/-- Frobenius inner product $\langle A, B \rangle_F = \sum_{i,j} A_{ij} B_{ij}$. -/
def frobInner (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

theorem frobInner_def (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := rfl

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$. -/
def frobNormSq (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  frobInner A A

theorem frobNormSq_def (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, A i j * A i j := rfl

theorem frobInner_comm (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_def, mul_comm]

theorem frobInner_eq_trace_transpose_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  simp only [frobInner_def, trace, diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  rfl

theorem frobInner_eq_trace_mul_transpose (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = (A * Bᵀ).trace := by
  simp only [frobInner_def, trace, diag, Matrix.mul_apply]
  rfl

theorem frobNormSq_nonneg (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

theorem frobNormSq_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_def]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, A i j' * A i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg _).mp h i (Finset.mem_univ i)
    have hj : A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ mul_self_nonneg _).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    simp

theorem frobNormSq_eq_omegaNormSq_add_omegaComplNormSq
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq X = omegaNormSq Ω X + omegaComplNormSq Ω X := by
  simp only [frobNormSq_def, omegaNormSq_def, omegaComplNormSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

theorem omegaNormSq_eq_frobNormSq_projOmega
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin m) (Fin n) ℝ) :
    omegaNormSq Ω X = frobNormSq (projOmega Ω X) := by
  simp only [omegaNormSq_def, frobNormSq_def, projOmega_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

theorem omegaComplNormSq_eq_frobNormSq_projOmegaCompl
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (X : Matrix (Fin m) (Fin n) ℝ) :
    omegaComplNormSq Ω X = frobNormSq (projOmegaCompl Ω X) := by
  simp only [omegaComplNormSq_def, frobNormSq_def, projOmegaCompl_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Orthonormal columns preserve the squared Frobenius norm: $\|U W\|_F^2 = \|W\|_F^2$ when
$U^T U = I_r$. -/
theorem frobNormSq_mul_eq_of_isStiefel {r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (W : Matrix (Fin r) (Fin n) ℝ) :
    frobNormSq (U * W) = frobNormSq W := by
  rw [frobNormSq, frobInner_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U W, hU, Matrix.one_mul, ← frobInner_eq_trace_transpose_mul, ← frobNormSq]

/-- Decomposition of the unobserved-entry norm on the Stiefel manifold:
$\|U W\|_{\overline{\Omega}}^2 = \|W\|_F^2 - \|U W\|_\Omega^2$ when $U^T U = I_r$. -/
theorem omegaComplNormSq_mul_eq_of_isStiefel {r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (W : Matrix (Fin r) (Fin n) ℝ) :
    omegaComplNormSq Ω (U * W) = frobNormSq W - omegaNormSq Ω (U * W) := by
  have h1 := frobNormSq_eq_omegaNormSq_add_omegaComplNormSq Ω (U * W)
  rw [frobNormSq_mul_eq_of_isStiefel hU W] at h1
  linarith

end Projections

section GraphLaplacian

/-- Graph Dirichlet seminorm squared $\|U\|_{\mathcal{D}}^2 = \mathrm{Tr}(U^T L U)$. -/
def dirichletSeminormSq {m r : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  (Uᵀ * L * U).trace

theorem dirichletSeminormSq_def {m r : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    dirichletSeminormSq L U = (Uᵀ * L * U).trace := rfl

theorem dirichletSeminormSq_eq_sum_cols {m r : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    dirichletSeminormSq L U =
      ∑ k : Fin r, (fun i ↦ U i k) ⬝ᵥ (L *ᵥ fun i ↦ U i k) := by
  simp only [dirichletSeminormSq_def, trace, diag, Matrix.mul_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  rfl

theorem dirichletSeminormSq_nonneg {m r : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L.PosSemidef) (U : Matrix (Fin m) (Fin r) ℝ) :
    0 ≤ dirichletSeminormSq L U := by
  rw [dirichletSeminormSq_eq_sum_cols]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  let f : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ U i k)
  have hk := hL.2 f
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hk
  have hk' : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, f i * (L i j * f j) := by
    refine hk.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [star_trivial, mul_assoc]
  simpa [f, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hk'

/-- Expansion of the graph Dirichlet seminorm for the combinatorial Laplacian of a simple
graph: $\mathrm{Tr}(U^T L_G U) = \frac{1}{2} \sum_{k=1}^r \sum_{i,j} \mathbf{1}_{i \sim j}
(U_{ik} - U_{jk})^2$. -/
theorem dirichletSeminormSq_lapMatrix_eq {m r : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (U : Matrix (Fin m) (Fin r) ℝ) :
    dirichletSeminormSq (G.lapMatrix ℝ) U =
      (∑ k : Fin r, ∑ i : Fin m, ∑ j : Fin m,
        if G.Adj i j then (U i k - U j k) ^ 2 else 0) / 2 := by
  rw [dirichletSeminormSq_eq_sum_cols, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := G.lapMatrix_toLinearMap₂' (R := ℝ) (fun i ↦ U i k)
  simpa [Matrix.toLinearMap₂'_apply'] using h

/-- Weighted graph Laplacian $L = D - A$ with diagonal degree matrix $D_{ii} = \sum_j A_{ij}$. -/
def weightedLaplacian {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ ∑ j : Fin m, A i j) - A

theorem weightedLaplacian_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    weightedLaplacian A = Matrix.diagonal (fun i ↦ ∑ j : Fin m, A i j) - A := rfl

theorem weightedLaplacian_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    (weightedLaplacian A).IsSymm := by
  ext i j
  rw [weightedLaplacian_def]
  change (Matrix.diagonal (fun i' ↦ ∑ j' : Fin m, A i' j') j i - A j i) =
    Matrix.diagonal (fun i' ↦ ∑ j' : Fin m, A i' j') i j - A i j
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  by_cases h : j = i
  · subst h; rfl
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', hij]

theorem dirichletSeminormSq_weightedLaplacian_eq {m r : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (U : Matrix (Fin m) (Fin r) ℝ) :
    dirichletSeminormSq (weightedLaplacian A) U =
      (∑ k : Fin r, ∑ i : Fin m, ∑ j : Fin m, A i j * (U i k - U j k) ^ 2) / 2 := by
  rw [dirichletSeminormSq_eq_sum_cols, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set u : Fin m → ℝ := fun i ↦ U i k
  have h1 : u ⬝ᵥ (weightedLaplacian A *ᵥ u) =
      (∑ i : Fin m, ∑ j : Fin m, A i j * u i ^ 2) -
        ∑ i : Fin m, ∑ j : Fin m, A i j * u i * u j := by
    simp only [weightedLaplacian_def, dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ j : Fin m,
        u i * ((Matrix.diagonal (fun i' ↦ ∑ j' : Fin m, A i' j') i j - A i j) * u j) =
      (∑ j : Fin m, A i j * u i ^ 2) - ∑ j : Fin m, A i j * u i * u j
    simp only [diagonal_apply, sub_mul, ite_mul, zero_mul, mul_sub, mul_ite, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun j _ ↦ by ring)
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin m, ∑ j : Fin m, A i j * u i ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, A i j * u j ^ 2 := by
    refine (Finset.sum_comm (f := fun (i j : Fin m) ↦ A i j * u i ^ 2)).trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : A j i = A i j := congrFun (congrFun hA i) j
    rw [hij]
  have h3 : ∑ i : Fin m, ∑ j : Fin m, A i j * (u i - u j) ^ 2 =
      (∑ i : Fin m, ∑ j : Fin m, A i j * u i ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, A i j * u j ^ 2) -
        2 * ∑ i : Fin m, ∑ j : Fin m, A i j * u i * u j := by
    have ha :
        (∑ i : Fin m, ∑ j : Fin m, A i j * u i ^ 2) +
          (∑ i : Fin m, ∑ j : Fin m, A i j * u j ^ 2) -
          2 * ∑ i : Fin m, ∑ j : Fin m, A i j * u i * u j =
        ∑ i : Fin m, ∑ j : Fin m,
          (A i j * u i ^ 2 + A i j * u j ^ 2 - 2 * (A i j * u i * u j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [ha]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

theorem weightedLaplacian_posSemidef {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) :
    (weightedLaplacian A).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    exact congrFun (congrFun (weightedLaplacian_isSymm hA) i) j
  · let U : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
    have hU := dirichletSeminormSq_weightedLaplacian_eq hA U
    rw [dirichletSeminormSq_eq_sum_cols] at hU
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hU
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hU' : ((fun i ↦ x i) ⬝ᵥ (weightedLaplacian A *ᵥ fun i ↦ x i)) =
        (∑ i : Fin m, ∑ j : Fin m, A i j * (U i 0 - U j 0) ^ 2) / 2 := hU
    have hx : (∑ i : Fin m, x.sum fun j xj ↦ star (x i) * weightedLaplacian A i j * xj) =
        (fun i ↦ x i) ⬝ᵥ (weightedLaplacian A *ᵥ fun i ↦ x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, mul_assoc]
    rw [hx, hU']
    have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, A i j * (U i 0 - U j 0) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hAnonneg i j) (sq_nonneg _)
    linarith

end GraphLaplacian

section Vectorization

/-- Column-major vectorization $\mathrm{vec}(X) \in \mathbb{R}^{n \times m}$ stacking the
columns of $X \in \mathbb{R}^{m \times n}$. -/
def vec {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) : Fin q × Fin p → ℝ :=
  fun ji ↦ X ji.2 ji.1

theorem vec_def {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    vec X = fun ji ↦ X ji.2 ji.1 := rfl

@[simp]
theorem vec_apply {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (ji : Fin q × Fin p) :
    vec X ji = X ji.2 ji.1 := rfl

/-- Inverse of column-major vectorization reshaping $v \in \mathbb{R}^{q \times p}$ to
$\mathbb{R}^{p \times q}$. -/
def unvec {p q : ℕ} (v : Fin q × Fin p → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ v (j, i)

theorem unvec_def {p q : ℕ} (v : Fin q × Fin p → ℝ) :
    unvec v = Matrix.of fun i j ↦ v (j, i) := rfl

@[simp]
theorem unvec_apply {p q : ℕ} (v : Fin q × Fin p → ℝ) (i : Fin p) (j : Fin q) :
    unvec v i j = v (j, i) := rfl

@[simp]
theorem unvec_vec {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    unvec (vec X) = X := by
  ext i j
  rfl

@[simp]
theorem vec_unvec {p q : ℕ} (v : Fin q × Fin p → ℝ) :
    vec (unvec v) = v := by
  ext ⟨j, i⟩
  rfl

@[simp]
theorem vec_zero {p q : ℕ} : vec (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := rfl

@[simp]
theorem vec_add {p q : ℕ} (X Y : Matrix (Fin p) (Fin q) ℝ) :
    vec (X + Y) = vec X + vec Y := rfl

@[simp]
theorem vec_sub {p q : ℕ} (X Y : Matrix (Fin p) (Fin q) ℝ) :
    vec (X - Y) = vec X - vec Y := rfl

@[simp]
theorem vec_neg {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    vec (-X) = -vec X := rfl

@[simp]
theorem vec_smul {p q : ℕ} (c : ℝ) (X : Matrix (Fin p) (Fin q) ℝ) :
    vec (c • X) = c • vec X := rfl

theorem dotProduct_vec {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    vec A ⬝ᵥ vec B = frobInner A B := by
  simp only [dotProduct, Fintype.sum_prod_type, vec_apply, frobInner_def]
  rw [Finset.sum_comm]

/-- Roth's Kronecker-vectorization identity:
$\mathrm{vec}(A X B) = (B^T \otimes A)\,\mathrm{vec}(X)$. -/
theorem vec_mul_mul {p q s t : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (X : Matrix (Fin q) (Fin s) ℝ) (B : Matrix (Fin s) (Fin t) ℝ) :
    vec (A * X * B) = (Bᵀ ⊗ₖ A) *ᵥ vec X := by
  ext ⟨j, i⟩
  simp only [vec_apply, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, transpose_apply]
  calc
    ∑ k : Fin s, (∑ l : Fin q, A i l * X l k) * B k j
      = ∑ k : Fin s, ∑ l : Fin q, (B k j * A i l) * X l k := by
        refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
        calc
          (∑ l : Fin q, A i l * X l k) * B k j
            = ∑ l : Fin q, (A i l * X l k) * B k j := Finset.sum_mul _ _ _
          _ = ∑ l : Fin q, (B k j * A i l) * X l k := Finset.sum_congr rfl fun l _ ↦ by ring

theorem vec_mul_left {m r n : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) :
    vec (U * W) = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ U) *ᵥ vec W := by
  have h := vec_mul_mul U W (1 : Matrix (Fin n) (Fin n) ℝ)
  simpa using h

theorem vec_mul_right {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    vec (W * L) = (Lᵀ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vec W := by
  have h := vec_mul_mul (1 : Matrix (Fin r) (Fin r) ℝ) W L
  simpa using h

theorem diagonal_vec_mulVec {p q : ℕ}
    (C X : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.diagonal (vec C) *ᵥ vec X = vec (C ⊙ X) := by
  ext ⟨j, i⟩
  simp [mulVec_diagonal, hadamard_apply]

theorem quadForm_kronecker_right {r n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsSymm) (W : Matrix (Fin r) (Fin n) ℝ) :
    vec W ⬝ᵥ ((L ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vec W) =
      dirichletSeminormSq L Wᵀ := by
  have hL' : Lᵀ = L := hL
  calc
    vec W ⬝ᵥ ((L ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vec W)
      = vec W ⬝ᵥ ((Lᵀ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vec W) := by rw [hL']
    _ = vec W ⬝ᵥ vec (W * L) := by rw [← vec_mul_right]
    _ = (Wᵀ * (W * L)).trace := by rw [dotProduct_vec, frobInner_eq_trace_transpose_mul]
    _ = (W * L * Wᵀ).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = dirichletSeminormSq L Wᵀ := by simp [dirichletSeminormSq_def, Matrix.mul_assoc]

end Vectorization

section Objective

/-- Confidence support condition on $\Omega$: $C_{ij} > 0$ for $(i,j) \in \Omega$ and
$C_{ij} = 0$ for $(i,j) \notin \Omega$. -/
def ConfidenceSupport {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (C : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ p ∈ Ω, 0 < C p.1 p.2) ∧ (∀ p ∉ Ω, C p.1 p.2 = 0)

theorem confidenceSupport_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (C : Matrix (Fin m) (Fin n) ℝ) :
    ConfidenceSupport Ω C ↔ (∀ p ∈ Ω, 0 < C p.1 p.2) ∧ (∀ p ∉ Ω, C p.1 p.2 = 0) := Iff.rfl

theorem ConfidenceSupport.hadamard_eq_hadamard_projOmega {m n : ℕ}
    {Ω : Set (Fin m × Fin n)} [DecidablePred (· ∈ Ω)] {C : Matrix (Fin m) (Fin n) ℝ}
    (hC : ConfidenceSupport Ω C) (X : Matrix (Fin m) (Fin n) ℝ) :
    C ⊙ X = C ⊙ projOmega Ω X := by
  ext i j
  simp only [hadamard_apply, projOmega_apply]
  by_cases h : (i, j) ∈ Ω
  · simp [h]
  · simp [h, hC.2 (i, j) h]

/-- Mask matrix $\Lambda \in \mathbb{R}^{m \times n}$ with $\Lambda_{ij} = \lambda$ on $\Omega$
and $0$ elsewhere. -/
def lambdaMask {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (lam : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ Ω then lam else 0

theorem lambdaMask_def {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (lam : ℝ) :
    lambdaMask Ω lam = Matrix.of fun i j ↦ if (i, j) ∈ Ω then lam else 0 := rfl

@[simp]
theorem lambdaMask_apply {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (lam : ℝ) (i : Fin m) (j : Fin n) :
    lambdaMask Ω lam i j = if (i, j) ∈ Ω then lam else 0 := rfl

/-- Adjusted squared confidence matrix $\hat{C} = C^{(2)} - \Lambda^{(2)}$. -/
def cHat {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  C ⊙ C - lambdaMask Ω lam ⊙ lambdaMask Ω lam

theorem cHat_def {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    cHat Ω C lam = C ⊙ C - lambdaMask Ω lam ⊙ lambdaMask Ω lam := rfl

@[simp]
theorem cHat_apply {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (i : Fin m) (j : Fin n) :
    cHat Ω C lam i j = (C i j) ^ 2 - if (i, j) ∈ Ω then lam ^ 2 else 0 := by
  simp only [cHat_def]
  change (C i j * C i j) - (lambdaMask Ω lam i j * lambdaMask Ω lam i j) = _
  simp only [lambdaMask_apply]
  split_ifs <;> ring

theorem cHat_hadamard_projOmega_add {m n : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    cHat Ω C lam ⊙ projOmega Ω M + lam ^ 2 • projOmega Ω M =
      (C ⊙ C) ⊙ projOmega Ω M := by
  ext i j
  simp only [hadamard_apply, projOmega_apply]
  change cHat Ω C lam i j * (if (i, j) ∈ Ω then M i j else 0) +
      lam ^ 2 * (if (i, j) ∈ Ω then M i j else 0) =
    C i j * C i j * (if (i, j) ∈ Ω then M i j else 0)
  rw [cHat_apply]
  split_ifs <;> ring

/-- Full GR-RTRMC objective $h(U, W)$ over factor matrices $U \in \mathbb{R}^{m \times r}$ and
$W \in \mathbb{R}^{r \times n}$. -/
noncomputable def fullObjective {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (1 / 2) * omegaNormSq Ω (C ⊙ (U * W - M)) +
    (lam ^ 2 / 2) * omegaComplNormSq Ω (U * W) +
    (lamU / 2) * dirichletSeminormSq Lu U +
    (lamW / 2) * dirichletSeminormSq Lw Wᵀ

theorem fullObjective_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) :
    fullObjective Ω C M Lu Lw lam lamU lamW U W =
      (1 / 2) * omegaNormSq Ω (C ⊙ (U * W - M)) +
        (lam ^ 2 / 2) * omegaComplNormSq Ω (U * W) +
        (lamU / 2) * dirichletSeminormSq Lu U +
        (lamW / 2) * dirichletSeminormSq Lw Wᵀ := rfl

/-- Frobenius-norm form of the GR-RTRMC objective on the Stiefel manifold $U^T U = I_r$. -/
noncomputable def stiefelObjective {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (1 / 2) * frobNormSq (C ⊙ (U * W - projOmega Ω M)) +
    (lam ^ 2 / 2) * frobNormSq W -
    (1 / 2) * frobNormSq (lambdaMask Ω lam ⊙ (U * W)) +
    (lamU / 2) * dirichletSeminormSq Lu U +
    (lamW / 2) * dirichletSeminormSq Lw Wᵀ

theorem stiefelObjective_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) :
    stiefelObjective Ω C M Lu Lw lam lamU lamW U W =
      (1 / 2) * frobNormSq (C ⊙ (U * W - projOmega Ω M)) +
        (lam ^ 2 / 2) * frobNormSq W -
        (1 / 2) * frobNormSq (lambdaMask Ω lam ⊙ (U * W)) +
        (lamU / 2) * dirichletSeminormSq Lu U +
        (lamW / 2) * dirichletSeminormSq Lw Wᵀ := rfl

/-- Equivalence of `fullObjective` and `stiefelObjective` whenever $U^T U = I_r$ and $C$
vanishes outside $\Omega$. -/
theorem fullObjective_eq_stiefelObjective {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ∀ p ∉ Ω, C p.1 p.2 = 0)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (W : Matrix (Fin r) (Fin n) ℝ) :
    fullObjective Ω C M Lu Lw lam lamU lamW U W =
      stiefelObjective Ω C M Lu Lw lam lamU lamW U W := by
  have h1 : omegaNormSq Ω (C ⊙ (U * W - M)) = frobNormSq (C ⊙ (U * W - projOmega Ω M)) := by
    simp only [omegaNormSq_def, frobNormSq_def, hadamard_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (if (i, j) ∈ Ω then (C i j * ((U * W) i j - M i j)) ^ 2 else 0) =
      (C i j * ((U * W) i j - projOmega Ω M i j)) * (C i j * ((U * W) i j - projOmega Ω M i j))
    rw [projOmega_apply]
    by_cases hij : (i, j) ∈ Ω
    · simp [hij, sq]
    · simp [hij, hC (i, j) hij]
  have h2 : (lam ^ 2 / 2) * omegaComplNormSq Ω (U * W) =
      (lam ^ 2 / 2) * frobNormSq W - (1 / 2) * frobNormSq (lambdaMask Ω lam ⊙ (U * W)) := by
    rw [omegaComplNormSq_mul_eq_of_isStiefel Ω hU W]
    have hlam : lam ^ 2 * omegaNormSq Ω (U * W) = frobNormSq (lambdaMask Ω lam ⊙ (U * W)) := by
      simp only [omegaNormSq_def, frobNormSq_def, hadamard_apply, lambdaMask_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    linarith
  rw [fullObjective_def, stiefelObjective_def, h1, h2]
  ring

/-- System matrix $A(U) \in \mathbb{R}^{(rn) \times (rn)}$ of the inner least-squares problem:
$A(U) = (I_n \otimes U^T)\,\mathrm{diag}(\mathrm{vec}(\hat{C}))\,(I_n \otimes U) +
\lambda^2 I_{rn} + \lambda_w (L_w \otimes I_r)$. -/
def innerSystemMatrix {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ :=
  ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) *
    Matrix.diagonal (vec (cHat Ω C lam)) *
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ U) +
    (lam ^ 2) • (1 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) +
    lamW • (Lw ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))

theorem innerSystemMatrix_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    innerSystemMatrix Ω C Lw lam lamW U =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) *
        Matrix.diagonal (vec (cHat Ω C lam)) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ U) +
        (lam ^ 2) • (1 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) +
        lamW • (Lw ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) := rfl

/-- Right-hand side vector
$b(U) = (I_n \otimes U^T)\,\mathrm{vec}(C^{(2)} \odot M_\Omega) =
\mathrm{vec}(U^T(C^{(2)} \odot M_\Omega))$. -/
def innerSystemRhs {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Fin n × Fin r → ℝ :=
  vec (Uᵀ * ((C ⊙ C) ⊙ projOmega Ω M))

theorem innerSystemRhs_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    innerSystemRhs Ω C M U = vec (Uᵀ * ((C ⊙ C) ⊙ projOmega Ω M)) := rfl

theorem innerSystemRhs_eq_kronecker_mulVec {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    innerSystemRhs Ω C M U =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) *ᵥ vec ((C ⊙ C) ⊙ projOmega Ω M) := by
  rw [innerSystemRhs_def, vec_mul_left]

/-- Constant term $c(U) = \frac{1}{2}\|C \odot M_\Omega\|_F^2 +
\frac{\lambda_u}{2}\mathrm{Tr}(U^T L_u U)$ independent of $W$. -/
noncomputable def innerConstant {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lu : Matrix (Fin m) (Fin m) ℝ)
    (lamU : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  (1 / 2) * frobNormSq (C ⊙ projOmega Ω M) + (lamU / 2) * dirichletSeminormSq Lu U

theorem innerConstant_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lu : Matrix (Fin m) (Fin m) ℝ)
    (lamU : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    innerConstant Ω C M Lu lamU U =
      (1 / 2) * frobNormSq (C ⊙ projOmega Ω M) + (lamU / 2) * dirichletSeminormSq Lu U := rfl

/-- Action of $A(U)$ on $\mathrm{vec}(W)$ in matrix coordinates. -/
theorem innerSystemMatrix_mulVec_vec {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) :
    innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec W =
      vec (Uᵀ * (cHat Ω C lam ⊙ (U * W)) + (lam ^ 2) • W + lamW • (W * Lw)) := by
  rw [innerSystemMatrix_def, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← vec_mul_left, diagonal_vec_mulVec, ← vec_mul_left, smul_mulVec, one_mulVec,
    smul_mulVec]
  have hLw' : Lwᵀ = Lw := hLw
  have h3 : (Lw ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vec W = vec (W * Lw) := by
    calc
      (Lw ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vec W
        = (Lwᵀ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vec W := by rw [hLw']
      _ = vec (W * Lw) := by rw [← vec_mul_right]
  rw [h3, ← vec_smul, ← vec_smul, ← vec_add, ← vec_add]

/-- Quadratic expansion of `stiefelObjective`:
$h(U, W) = \frac{1}{2} \mathrm{vec}(W)^T A(U) \mathrm{vec}(W) - b(U)^T \mathrm{vec}(W) + c(U)$. -/
theorem stiefelObjective_eq_quadForm {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamU lamW : ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) :
    stiefelObjective Ω C M Lu Lw lam lamU lamW U W =
      (1 / 2) * (vec W ⬝ᵥ (innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec W)) -
        innerSystemRhs Ω C M U ⬝ᵥ vec W +
        innerConstant Ω C M Lu lamU U := by
  rw [innerSystemMatrix_mulVec_vec Ω C hLw, dotProduct_vec, innerSystemRhs_def, dotProduct_vec,
    stiefelObjective_def, innerConstant_def]
  have hData :
      (1 / 2) * frobNormSq (C ⊙ (U * W - projOmega Ω M)) -
        (1 / 2) * frobNormSq (lambdaMask Ω lam ⊙ (U * W)) =
      (1 / 2) * frobInner W (Uᵀ * (cHat Ω C lam ⊙ (U * W))) -
        frobInner (Uᵀ * ((C ⊙ C) ⊙ projOmega Ω M)) W +
        (1 / 2) * frobNormSq (C ⊙ projOmega Ω M) := by
    have hUW :
        frobInner W (Uᵀ * (cHat Ω C lam ⊙ (U * W))) =
          frobInner (U * W) (cHat Ω C lam ⊙ (U * W)) := by
      rw [frobInner_eq_trace_transpose_mul, frobInner_eq_trace_transpose_mul,
        Matrix.transpose_mul, Matrix.mul_assoc]
    have hLin :
        frobInner (Uᵀ * ((C ⊙ C) ⊙ projOmega Ω M)) W =
          frobInner (U * W) ((C ⊙ C) ⊙ projOmega Ω M) := by
      rw [frobInner_comm, frobInner_eq_trace_transpose_mul,
        frobInner_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hUW, hLin]
    simp only [frobNormSq_def, frobInner_def, hadamard_apply, cHat_apply,
      lambdaMask_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (1 / 2) * ((C i j * ((U * W) i j - projOmega Ω M i j)) *
        (C i j * ((U * W) i j - projOmega Ω M i j))) -
        (1 / 2) * (((if (i, j) ∈ Ω then lam else 0) * (U * W) i j) *
          ((if (i, j) ∈ Ω then lam else 0) * (U * W) i j)) =
      (1 / 2) * ((U * W) i j * (((C i j) ^ 2 - if (i, j) ∈ Ω then lam ^ 2 else 0) * (U * W) i j)) -
        (U * W) i j * (C i j * C i j * projOmega Ω M i j) +
        (1 / 2) * ((C i j * projOmega Ω M i j) * (C i j * projOmega Ω M i j))
    split_ifs <;> ring
  have hLinQuad :
      frobInner W (Uᵀ * (cHat Ω C lam ⊙ (U * W)) + (lam ^ 2) • W + lamW • (W * Lw)) =
        frobInner W (Uᵀ * (cHat Ω C lam ⊙ (U * W))) +
          lam ^ 2 * frobNormSq W +
          lamW * dirichletSeminormSq Lw Wᵀ := by
    simp only [frobInner_def, frobNormSq_def, dirichletSeminormSq_def, trace, diag,
      transpose_transpose, Finset.mul_sum]
    have hsplit :
        (∑ k : Fin r, ∑ j : Fin n,
            W k j * ((Uᵀ * (cHat Ω C lam ⊙ (U * W))) k j + lam ^ 2 * W k j +
              lamW * (W * Lw) k j)) =
          (∑ k : Fin r, ∑ j : Fin n, W k j * (Uᵀ * (cHat Ω C lam ⊙ (U * W))) k j) +
            (∑ k : Fin r, ∑ j : Fin n, lam ^ 2 * (W k j * W k j)) +
            ∑ k : Fin r, ∑ j : Fin n, lamW * ((W * Lw) k j * Wᵀ j k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·)
        (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          ring)) ?_
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change W k j * (lamW * (W * Lw) k j) = lamW * ((W * Lw) k j * W k j)
      ring
    refine hsplit.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (∑ j : Fin n, lamW * ((W * Lw) k j * Wᵀ j k)) = lamW * (W * Lw * Wᵀ) k k
    rw [Matrix.mul_apply, Finset.mul_sum]
  linarith

end Objective

end Papers.arxiv_2607_09546
