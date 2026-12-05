module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2607_23192.MatrixOperator

/-!
# Basis Independence and Orthogonal Similarity of the Matrix Operator `CL`

This module formalizes the second half of Section 4.2 (`main.tex` lines 1198–1285) of
Alvaro Almeida Gomez and Jorge Duque Franco, *Data-Driven Diffusion Processes on Differential Forms
via the Projected Ambient Connection Laplacian* (`arXiv:2607.23192`).

Changing between any two families of local orthonormal frames `O` and `Ohat` spanning the same
tangent subspaces `span (range (O i)) = span (range (Ohat i))` conjugates the block matrix
`connectionLaplacianBlockMatrix` (`CL`) by the block-diagonal orthogonal matrix
`changeOfBasisMatrix O Ohat` (`Q = O_kᵀ Ô_k`), leaving `projectedGenMatrix` and
`discreteAmbientLaplacianMatrix` gauge-invariant and preserving the characteristic polynomial,
trace, determinant, and real and complex spectra of `CL`.

## Main declarations

* `Papers.«arxiv-2607.23192».DifferentialArray.changeOfBasisMatrix`,
  `Papers.«arxiv-2607.23192».DifferentialArray.changeOfBasisMatrix_mem_orthogonalGroup`:
  block-diagonal orthogonal change-of-basis matrix `Q = O_kᵀ Ô_k`.
* `Papers.«arxiv-2607.23192».DifferentialArray.projectedGenMatrix_eq_of_span_eq`,
  `Papers.«arxiv-2607.23192».DifferentialArray.discreteAmbientLaplacianMatrix_eq_of_span_eq`:
  gauge invariance of the ambient matrix operators `(1 / t²) O_k (I - CL) O_kᵀ` and
  `(2 / t²) O_k (I - CL) O_kᵀ`.
* `Papers.«arxiv-2607.23192».DifferentialArray.connectionLaplacian_eq_conj_of_span_eq`,
  `Papers.«arxiv-2607.23192».DifferentialArray.one_sub_connectionLaplacian_eq_conj_of_span_eq`,
  `Papers.«arxiv-2607.23192».DifferentialArray.charpoly_connectionLaplacian_eq_of_span_eq`,
  `Papers.«arxiv-2607.23192».DifferentialArray.trace_connectionLaplacian_eq_of_span_eq`,
  `Papers.«arxiv-2607.23192».DifferentialArray.det_connectionLaplacian_eq_of_span_eq`,
  `Papers.«arxiv-2607.23192».DifferentialArray.spectrum_connectionLaplacian_eq_of_span_eq`,
  `Papers.«arxiv-2607.23192».DifferentialArray.spectrum_complex_connectionLaplacian_eq_of_span_eq`:
  orthogonal similarity `CL(O) = Q * CL(Ohat) * Qᵀ` and basis independence of spectral invariants.
* `Papers.«arxiv-2607.23192».DifferentialArray.sphereSamplePoints`,
  `Papers.«arxiv-2607.23192».DifferentialArray.sphereFrame`,
  `Papers.«arxiv-2607.23192».DifferentialArray.sphereFrameRot`,
  `Papers.«arxiv-2607.23192».DifferentialArray.sphere_connectionLaplacian_eq_conj`:
  concrete 2-point witness on `S² ⊂ ℝ³` (`n = 3, d = 2, k = 1`) with a nontrivial `90°` local
  frame rotation.

## Source correspondence

* `eqexpaorto`, `CLsimilaridadorto` (`main.tex` lines 1198–1285):
  `changeOfBasisMatrix`, `changeOfBasisMatrix_mem_orthogonalGroup`,
  `projectedGenMatrix_eq_of_span_eq`, `discreteAmbientLaplacianMatrix_eq_of_span_eq`,
  `connectionLaplacian_eq_conj_of_span_eq`, `one_sub_connectionLaplacian_eq_conj_of_span_eq`,
  `charpoly_connectionLaplacian_eq_of_span_eq`, `trace_connectionLaplacian_eq_of_span_eq`,
  `det_connectionLaplacian_eq_of_span_eq`, `spectrum_connectionLaplacian_eq_of_span_eq`,
  `spectrum_complex_connectionLaplacian_eq_of_span_eq`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_23192.DifferentialArray

section GaugeInvariance

variable {n d k N : ℕ}

/-- Componentwise ambient diffusion operator `D_t((i, I), (j, K)) = δ_{I,K} w_{ij}` on stacked
ambient `k`-arrays. -/
private def ambientDiffusionMatrix (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Matrix (Fin N × (Fin k → Fin n)) (Fin N × (Fin k → Fin n)) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then diffusionWeight x t p.1 q.1 else 0

/-- Exact factorization `CL = O_kᵀ * D_t * O_k` expressing `connectionLaplacianBlockMatrix` as the
compression of the frame-independent ambient diffusion operator `D_t` by `O_k`. -/
private theorem connectionLaplacian_eq_transpose_mul_ambientDiffusion_mul
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    connectionLaplacianBlockMatrix (k := k) x O t =
      (basisBlockMatrix (k := k) O)ᵀ * ambientDiffusionMatrix (k := k) x t *
        basisBlockMatrix (k := k) O := by
  ext ⟨i, L⟩ ⟨j, J⟩
  rw [connectionLaplacianBlockMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [basisBlockMatrix_apply, ↓reduceIte]
    have hinner (K : Fin k → Fin n) :
        ((basisBlockMatrix (k := k) O)ᵀ * ambientDiffusionMatrix (k := k) x t) (i, L) (j, K) =
          localWedgeBasis O i L K * diffusionWeight x t i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single K]
        · simp [Matrix.transpose_apply, basisBlockMatrix_apply, ambientDiffusionMatrix]
        · intro I _ hIK
          simp [ambientDiffusionMatrix, hIK]
        · intro hK
          exact absurd (Finset.mem_univ K) hK
      · intro r _ hri
        exact Finset.sum_eq_zero fun I _ ↦ by
          simp [Matrix.transpose_apply, basisBlockMatrix_apply, hri]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    rw [← inner_localWedgeBasis_eq_det, frobInner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ by ring
  · intro s _ hsj
    exact Finset.sum_eq_zero fun K _ ↦ by simp [basisBlockMatrix_apply, hsj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The block-diagonal change-of-basis matrix `Q = O_kᵀ * Ô_k` between two choices of local
orthonormal frames `O` and `Ohat` (`main.tex` lines 1243–1255). -/
def changeOfBasisMatrix (O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N × MultiIndex d k) (Fin N × MultiIndex d k) ℝ :=
  (basisBlockMatrix O)ᵀ * basisBlockMatrix Ohat

/-- Definitional formula for `changeOfBasisMatrix`. -/
theorem changeOfBasisMatrix_def (O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) :
    changeOfBasisMatrix (k := k) O Ohat =
      (basisBlockMatrix (k := k) O)ᵀ * basisBlockMatrix (k := k) Ohat :=
  rfl

/-- `changeOfBasisMatrix O Ohat` is block-diagonal: off-diagonal blocks (`i ≠ j`) vanish. -/
theorem changeOfBasisMatrix_apply_of_ne (O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    {i j : Fin N} (hij : i ≠ j) (L J : MultiIndex d k) :
    changeOfBasisMatrix O Ohat (i, L) (j, J) = 0 := by
  rw [changeOfBasisMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun I _ ↦ ?_
  by_cases hri : r = i
  · subst hri; simp [Matrix.transpose_apply, basisBlockMatrix_apply, hij]
  · simp [Matrix.transpose_apply, basisBlockMatrix_apply, hri]

/-- Diagonal block entries of `changeOfBasisMatrix O Ohat` are the Frobenius inner products
`⟪O_L(x_i), Ô_J(x_i)⟫_F`. -/
theorem changeOfBasisMatrix_apply_diag (O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (i : Fin N) (L J : MultiIndex d k) :
    changeOfBasisMatrix O Ohat (i, L) (i, J) =
      ⟪localWedgeBasis O i L, localWedgeBasis Ohat i J⟫ := by
  rw [changeOfBasisMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type, frobInner_eq_sum]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun I _ ↦ by simp [Matrix.transpose_apply, basisBlockMatrix_apply]
  · intro r _ hri
    exact Finset.sum_eq_zero fun I _ ↦ by simp [Matrix.transpose_apply, basisBlockMatrix_apply, hri]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- If two families of local orthonormal frames `O` and `Ohat` span the same subspaces at every
sample point, then their fiberwise orthogonal projection matrices coincide:
`O_k * O_kᵀ = Ô_k * Ô_kᵀ`. -/
theorem basisBlockMatrix_mul_transpose_eq_of_span_eq
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i))) :
    basisBlockMatrix (k := k) O * (basisBlockMatrix (k := k) O)ᵀ =
      basisBlockMatrix (k := k) Ohat * (basisBlockMatrix (k := k) Ohat)ᵀ := by
  have hwedge_span (i : Fin N) :
      Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i)) =
        Submodule.span ℝ (Set.range (localWedgeBasis (k := k) Ohat i)) := by
    rw [span_localWedgeBasis_eq_alternatingArraySubspace hO,
      span_localWedgeBasis_eq_alternatingArraySubspace hOhat, hspan i]
  apply Matrix.ext_of_mulVec_single
  intro p
  funext ⟨i, I⟩
  rw [basisBlockMatrix_mul_transpose_mulVec hO, basisBlockMatrix_mul_transpose_mulVec hOhat,
    hwedge_span i]

/-- Right-orthogonality `Q * Qᵀ = 1` of the change-of-basis matrix `Q = O_kᵀ * Ô_k`. -/
theorem changeOfBasisMatrix_mul_transpose_self {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i))) :
    changeOfBasisMatrix (k := k) O Ohat * (changeOfBasisMatrix (k := k) O Ohat)ᵀ = 1 := by
  rw [changeOfBasisMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (basisBlockMatrix (k := k) O)ᵀ * basisBlockMatrix (k := k) Ohat *
        ((basisBlockMatrix (k := k) Ohat)ᵀ * basisBlockMatrix (k := k) O) =
      (basisBlockMatrix (k := k) O)ᵀ *
        (basisBlockMatrix (k := k) Ohat * (basisBlockMatrix (k := k) Ohat)ᵀ) *
        basisBlockMatrix (k := k) O := by simp [Matrix.mul_assoc]
    _ = (basisBlockMatrix (k := k) O)ᵀ *
        (basisBlockMatrix (k := k) O * (basisBlockMatrix (k := k) O)ᵀ) *
        basisBlockMatrix (k := k) O := by
      rw [basisBlockMatrix_mul_transpose_eq_of_span_eq hO hOhat hspan]
    _ = ((basisBlockMatrix (k := k) O)ᵀ * basisBlockMatrix (k := k) O) *
        ((basisBlockMatrix (k := k) O)ᵀ * basisBlockMatrix (k := k) O) := by
      simp [Matrix.mul_assoc]
    _ = 1 := by rw [basisBlockMatrix_transpose_mul_self hO, mul_one]

/-- Left-orthogonality `Qᵀ * Q = 1` of the change-of-basis matrix `Q = O_kᵀ * Ô_k`. -/
theorem changeOfBasisMatrix_transpose_mul_self {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i))) :
    (changeOfBasisMatrix (k := k) O Ohat)ᵀ * changeOfBasisMatrix (k := k) O Ohat = 1 := by
  have hQ : (changeOfBasisMatrix (k := k) O Ohat)ᵀ = changeOfBasisMatrix (k := k) Ohat O := by
    rw [changeOfBasisMatrix_def, changeOfBasisMatrix_def, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hQ, ← Matrix.transpose_transpose (changeOfBasisMatrix (k := k) O Ohat), hQ]
  exact changeOfBasisMatrix_mul_transpose_self hOhat hO (fun i ↦ (hspan i).symm)

/-- The change-of-basis matrix `Q = O_kᵀ * Ô_k` belongs to `Matrix.orthogonalGroup _ ℝ`. -/
theorem changeOfBasisMatrix_mem_orthogonalGroup {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i))) :
    changeOfBasisMatrix (k := k) O Ohat ∈
      Matrix.orthogonalGroup (Fin N × MultiIndex d k) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin N × MultiIndex d k) ℝ).mpr
    (changeOfBasisMatrix_mul_transpose_self hO hOhat hspan)

/-- **Gauge invariance of the projected generator matrix** (`main.tex` lines 1215–1230):
`projectedGenMatrix x O t` depends only on the local tangent subspaces, not on the choice of
orthonormal bases `O`. -/
theorem projectedGenMatrix_eq_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    projectedGenMatrix (k := k) x O t = projectedGenMatrix (k := k) x Ohat t := by
  have hrewrite (F : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) :
      basisBlockMatrix (k := k) F * (1 - connectionLaplacianBlockMatrix (k := k) x F t) *
          (basisBlockMatrix (k := k) F)ᵀ =
        basisBlockMatrix (k := k) F * (basisBlockMatrix (k := k) F)ᵀ -
          (basisBlockMatrix (k := k) F * (basisBlockMatrix (k := k) F)ᵀ) *
            ambientDiffusionMatrix (k := k) x t *
            (basisBlockMatrix (k := k) F * (basisBlockMatrix (k := k) F)ᵀ) := by
    rw [connectionLaplacian_eq_transpose_mul_ambientDiffusion_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [projectedGenMatrix_def, projectedGenMatrix_def, hrewrite O, hrewrite Ohat,
    basisBlockMatrix_mul_transpose_eq_of_span_eq hO hOhat hspan]

/-- **Gauge invariance of the discrete projected ambient connection Laplacian matrix**:
`discreteAmbientLaplacianMatrix x O t` is independent of the choice of local orthonormal frames
spanning the same tangent subspaces. -/
theorem discreteAmbientLaplacianMatrix_eq_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    discreteAmbientLaplacianMatrix (k := k) x O t =
      discreteAmbientLaplacianMatrix (k := k) x Ohat t := by
  rw [discreteAmbientLaplacianMatrix_eq_two_smul, discreteAmbientLaplacianMatrix_eq_two_smul,
    projectedGenMatrix_eq_of_span_eq x hO hOhat hspan t]

/-- **Main Theorem 2 — Orthogonal similarity of `CL`** (`CLsimilaridadorto`,
`main.tex` lines 1267–1274): changing between local orthonormal frames `O` and `Ohat` spanning the
same subspaces conjugates `CL` by the orthogonal matrix `Q = O_kᵀ * Ô_k`:
`CL(O) = Q * CL(Ohat) * Qᵀ`. -/
theorem connectionLaplacian_eq_conj_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    connectionLaplacianBlockMatrix (k := k) x O t =
      changeOfBasisMatrix (k := k) O Ohat *
        connectionLaplacianBlockMatrix (k := k) x Ohat t *
        (changeOfBasisMatrix (k := k) O Ohat)ᵀ := by
  let A := basisBlockMatrix (k := k) O
  let B := basisBlockMatrix (k := k) Ohat
  let D := ambientDiffusionMatrix (k := k) x t
  have hP : A * Aᵀ = B * Bᵀ := basisBlockMatrix_mul_transpose_eq_of_span_eq hO hOhat hspan
  have hAO : Aᵀ * A = 1 := basisBlockMatrix_transpose_mul_self hO
  rw [connectionLaplacian_eq_transpose_mul_ambientDiffusion_mul,
    connectionLaplacian_eq_transpose_mul_ambientDiffusion_mul,
    changeOfBasisMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  change Aᵀ * D * A = Aᵀ * B * (Bᵀ * D * B) * (Bᵀ * A)
  calc
    Aᵀ * D * A = (Aᵀ * A) * (Aᵀ * D * A) * (Aᵀ * A) := by rw [hAO, one_mul, mul_one]
    _ = ((Aᵀ * (A * Aᵀ)) * D) * ((A * Aᵀ) * A) := by simp only [Matrix.mul_assoc]
    _ = ((Aᵀ * (B * Bᵀ)) * D) * ((B * Bᵀ) * A) := by rw [hP]
    _ = Aᵀ * B * (Bᵀ * D * B) * (Bᵀ * A) := by simp only [Matrix.mul_assoc]

/-- **Orthogonal similarity of `1 - CL`** (`eqexpaorto`, `main.tex` lines 1234–1264):
`1 - CL(O) = Q * (1 - CL(Ohat)) * Qᵀ`. -/
theorem one_sub_connectionLaplacian_eq_conj_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    1 - connectionLaplacianBlockMatrix (k := k) x O t =
      changeOfBasisMatrix (k := k) O Ohat *
        (1 - connectionLaplacianBlockMatrix (k := k) x Ohat t) *
        (changeOfBasisMatrix (k := k) O Ohat)ᵀ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    changeOfBasisMatrix_mul_transpose_self hO hOhat hspan,
    ← connectionLaplacian_eq_conj_of_span_eq x hO hOhat hspan t]

/-- **Basis independence of the characteristic polynomial of `CL`** (`main.tex` lines 1276–1284). -/
theorem charpoly_connectionLaplacian_eq_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    (connectionLaplacianBlockMatrix (k := k) x O t).charpoly =
      (connectionLaplacianBlockMatrix (k := k) x Ohat t).charpoly := by
  rw [connectionLaplacian_eq_conj_of_span_eq x hO hOhat hspan t, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, changeOfBasisMatrix_transpose_mul_self hO hOhat hspan, one_mul]

/-- **Basis independence of the trace of `CL`** (`main.tex` lines 1276–1284). -/
theorem trace_connectionLaplacian_eq_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    (connectionLaplacianBlockMatrix (k := k) x O t).trace =
      (connectionLaplacianBlockMatrix (k := k) x Ohat t).trace := by
  rw [connectionLaplacian_eq_conj_of_span_eq x hO hOhat hspan t, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, changeOfBasisMatrix_transpose_mul_self hO hOhat hspan, one_mul]

/-- **Basis independence of the determinant of `CL`** (`main.tex` lines 1276–1284). -/
theorem det_connectionLaplacian_eq_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    (connectionLaplacianBlockMatrix (k := k) x O t).det =
      (connectionLaplacianBlockMatrix (k := k) x Ohat t).det := by
  have hQdet : (changeOfBasisMatrix (k := k) O Ohat).det *
      (changeOfBasisMatrix (k := k) O Ohat)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, changeOfBasisMatrix_mul_transpose_self hO hOhat hspan, Matrix.det_one]
  rw [connectionLaplacian_eq_conj_of_span_eq x hO hOhat hspan t, Matrix.det_mul, Matrix.det_mul]
  calc
    (changeOfBasisMatrix (k := k) O Ohat).det *
        (connectionLaplacianBlockMatrix (k := k) x Ohat t).det *
        (changeOfBasisMatrix (k := k) O Ohat)ᵀ.det =
      ((changeOfBasisMatrix (k := k) O Ohat).det *
        (changeOfBasisMatrix (k := k) O Ohat)ᵀ.det) *
        (connectionLaplacianBlockMatrix (k := k) x Ohat t).det := by ring
    _ = (connectionLaplacianBlockMatrix (k := k) x Ohat t).det := by rw [hQdet, one_mul]

/-- Conjugating a square matrix over a commutative ring by an invertible matrix preserves its
spectrum. -/
private theorem spectrum_conj_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (Q Qinv B : Matrix ι ι R) (h1 : Q * Qinv = 1) (h2 : Qinv * Q = 1) :
    spectrum R (Q * B * Qinv) = spectrum R B := by
  let u : (Matrix ι ι R)ˣ := ⟨Q, Qinv, h1, h2⟩
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have hsub : algebraMap R (Matrix ι ι R) μ - Q * B * Qinv =
      (u : Matrix ι ι R) * (algebraMap R (Matrix ι ι R) μ - B) * (↑u⁻¹ : Matrix ι ι R) := by
    change algebraMap R (Matrix ι ι R) μ - Q * B * Qinv =
      Q * (algebraMap R (Matrix ι ι R) μ - B) * Qinv
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, h1]
  rw [hsub, Units.isUnit_mul_units, Units.isUnit_units_mul]

/-- **Basis independence of the real spectrum of `CL`** (`main.tex` lines 1276–1284). -/
theorem spectrum_connectionLaplacian_eq_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    spectrum ℝ (connectionLaplacianBlockMatrix (k := k) x O t) =
      spectrum ℝ (connectionLaplacianBlockMatrix (k := k) x Ohat t) := by
  rw [connectionLaplacian_eq_conj_of_span_eq x hO hOhat hspan t]
  exact spectrum_conj_eq _ _ _
    (changeOfBasisMatrix_mul_transpose_self hO hOhat hspan)
    (changeOfBasisMatrix_transpose_mul_self hO hOhat hspan)

/-- **Basis independence of the complex spectrum of `CL`** (`main.tex` lines 1276–1284). -/
theorem spectrum_complex_connectionLaplacian_eq_of_span_eq (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O Ohat : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (hOhat : ∀ i, Orthonormal ℝ (Ohat i))
    (hspan : ∀ i, Submodule.span ℝ (Set.range (O i)) = Submodule.span ℝ (Set.range (Ohat i)))
    (t : ℝ) :
    spectrum ℂ ((connectionLaplacianBlockMatrix (k := k) x O t).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((connectionLaplacianBlockMatrix (k := k) x Ohat t).map (algebraMap ℝ ℂ)) := by
  let f : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hQ1 : (changeOfBasisMatrix (k := k) O Ohat).map f *
      ((changeOfBasisMatrix (k := k) O Ohat)ᵀ).map f = 1 := by
    rw [← Matrix.map_mul, changeOfBasisMatrix_mul_transpose_self hO hOhat hspan,
      Matrix.map_one f (map_zero f) (map_one f)]
  have hQ2 : ((changeOfBasisMatrix (k := k) O Ohat)ᵀ).map f *
      (changeOfBasisMatrix (k := k) O Ohat).map f = 1 := by
    rw [← Matrix.map_mul, changeOfBasisMatrix_transpose_mul_self hO hOhat hspan,
      Matrix.map_one f (map_zero f) (map_one f)]
  rw [connectionLaplacian_eq_conj_of_span_eq x hO hOhat hspan t, Matrix.map_mul, Matrix.map_mul]
  exact spectrum_conj_eq _ _ _ hQ1 hQ2

end GaugeInvariance

/-! ### Concrete intended-domain witness on `S² ⊂ ℝ³` -/

/-- Two distinct sample points on the unit sphere `S² ⊂ ℝ³`: the north pole `(0, 0, 1)` and the
equatorial point `(1, 0, 0)`. -/
def sphereSamplePoints : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 1]
  | 1 => WithLp.toLp 2 ![1, 0, 0]

/-- Explicit local orthonormal tangent frames on `S²` at `sphereSamplePoints`:
`{(1, 0, 0), (0, 1, 0)}` at `(0, 0, 1)` and `{(0, 1, 0), (0, 0, 1)}` at `(1, 0, 0)`. -/
def sphereFrame : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => WithLp.toLp 2 ![1, 0, 0]
  | 0, 1 => WithLp.toLp 2 ![0, 1, 0]
  | 1, 0 => WithLp.toLp 2 ![0, 1, 0]
  | 1, 1 => WithLp.toLp 2 ![0, 0, 1]

/-- Local orthonormal tangent frames obtained by rotating `sphereFrame` by `90°` inside each
tangent plane `T_{x_i} S²`. -/
def sphereFrameRot : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => WithLp.toLp 2 ![0, 1, 0]
  | 0, 1 => WithLp.toLp 2 ![-1, 0, 0]
  | 1, 0 => WithLp.toLp 2 ![0, 0, 1]
  | 1, 1 => WithLp.toLp 2 ![0, -1, 0]

/-- Both sample points of `sphereSamplePoints` lie on the unit sphere `S² ⊂ ℝ³`. -/
theorem norm_sphereSamplePoints (i : Fin 2) : ‖sphereSamplePoints i‖ = 1 := by
  fin_cases i <;>
    simp [sphereSamplePoints, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Every vector of `sphereFrame i` is orthogonal to `sphereSamplePoints i` (tangent to `S²`). -/
theorem inner_sphereSamplePoints_sphereFrame (i r : Fin 2) :
    ⟪sphereSamplePoints i, sphereFrame i r⟫ = 0 := by
  fin_cases i <;> fin_cases r <;>
    simp [sphereSamplePoints, sphereFrame, PiLp.inner_apply, Fin.sum_univ_three]

/-- Every vector of `sphereFrameRot i` is orthogonal to `sphereSamplePoints i` (tangent to `S²`). -/
theorem inner_sphereSamplePoints_sphereFrameRot (i r : Fin 2) :
    ⟪sphereSamplePoints i, sphereFrameRot i r⟫ = 0 := by
  fin_cases i <;> fin_cases r <;>
    simp [sphereSamplePoints, sphereFrameRot, PiLp.inner_apply, Fin.sum_univ_three]

/-- `sphereFrame i` is orthonormal at every sample point `i : Fin 2`. -/
theorem orthonormal_sphereFrame (i : Fin 2) : Orthonormal ℝ (sphereFrame i) := by
  rw [orthonormal_iff_ite]
  intro r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [sphereFrame, PiLp.inner_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- `sphereFrameRot i` is orthonormal at every sample point `i : Fin 2`. -/
theorem orthonormal_sphereFrameRot (i : Fin 2) : Orthonormal ℝ (sphereFrameRot i) := by
  rw [orthonormal_iff_ite]
  intro r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [sphereFrameRot, PiLp.inner_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The original and `90°`-rotated local frames span the exact same tangent plane at every sample
point of `S²`. -/
theorem span_sphereFrame_eq_sphereFrameRot (i : Fin 2) :
    Submodule.span ℝ (Set.range (sphereFrame i)) =
      Submodule.span ℝ (Set.range (sphereFrameRot i)) := by
  have hrel0 : sphereFrameRot i 0 = sphereFrame i 1 := by
    fin_cases i <;> ext a <;> fin_cases a <;> simp [sphereFrame, sphereFrameRot]
  have hrel1 : sphereFrameRot i 1 = -sphereFrame i 0 := by
    fin_cases i <;> ext a <;> fin_cases a <;> simp [sphereFrame, sphereFrameRot]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    fin_cases r
    · change sphereFrame i 0 ∈ Submodule.span ℝ (Set.range (sphereFrameRot i))
      have h0 : sphereFrame i 0 = -sphereFrameRot i 1 := by rw [hrel1, neg_neg]
      rw [h0]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
    · change sphereFrame i 1 ∈ Submodule.span ℝ (Set.range (sphereFrameRot i))
      rw [← hrel0]
      exact Submodule.subset_span ⟨0, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    fin_cases r
    · change sphereFrameRot i 0 ∈ Submodule.span ℝ (Set.range (sphereFrame i))
      rw [hrel0]
      exact Submodule.subset_span ⟨1, rfl⟩
    · change sphereFrameRot i 1 ∈ Submodule.span ℝ (Set.range (sphereFrame i))
      rw [hrel1]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Instantiation on `S² ⊂ ℝ³` (`k = 1`): the change-of-basis matrix `Q` between `sphereFrame` and
`sphereFrameRot` is orthogonal. -/
theorem sphere_changeOfBasisMatrix_mem_orthogonalGroup :
    changeOfBasisMatrix (k := 1) sphereFrame sphereFrameRot ∈
      Matrix.orthogonalGroup (Fin 2 × MultiIndex 2 1) ℝ :=
  changeOfBasisMatrix_mem_orthogonalGroup orthonormal_sphereFrame orthonormal_sphereFrameRot
    span_sphereFrame_eq_sphereFrameRot

/-- Non-triviality of the `90°` gauge transformation on `S²`: `Q ≠ 1`. -/
theorem sphere_changeOfBasisMatrix_ne_one :
    changeOfBasisMatrix (k := 1) sphereFrame sphereFrameRot ≠ 1 := by
  intro hQ
  let J0 : MultiIndex 2 1 := ⟨{0}, by simp [Set.powersetCard.mem_iff]⟩
  have hdiag := congrArg (fun M : Matrix (Fin 2 × MultiIndex 2 1) (Fin 2 × MultiIndex 2 1) ℝ ↦
    M (0, J0) (0, J0)) hQ
  rw [changeOfBasisMatrix_apply_diag, localWedgeBasis_def, localWedgeBasis_def,
    inner_wedgeArray_wedgeArray, Matrix.one_apply_eq] at hdiag
  have hdet0 : (Matrix.of fun p q : Fin 1 ↦
      ⟪(sphereFrame 0 ∘ multiIndexFun J0) p, (sphereFrameRot 0 ∘ multiIndexFun J0) q⟫).det = 0 := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply, Function.comp_apply]
    generalize multiIndexFun J0 0 = r
    fin_cases r <;> simp [sphereFrame, sphereFrameRot, PiLp.inner_apply, Fin.sum_univ_three]
  rw [hdet0] at hdiag
  norm_num at hdiag

/-- Instantiation of Main Theorem 2 on `S² ⊂ ℝ³` (`k = 1`): `CL` transforms by orthogonal
similarity `Q * CL_hat * Qᵀ` and `projectedGenMatrix` is gauge-invariant. -/
theorem sphere_connectionLaplacian_eq_conj (t : ℝ) :
    connectionLaplacianBlockMatrix (k := 1) sphereSamplePoints sphereFrame t =
      changeOfBasisMatrix (k := 1) sphereFrame sphereFrameRot *
        connectionLaplacianBlockMatrix (k := 1) sphereSamplePoints sphereFrameRot t *
        (changeOfBasisMatrix (k := 1) sphereFrame sphereFrameRot)ᵀ ∧
      projectedGenMatrix (k := 1) sphereSamplePoints sphereFrame t =
        projectedGenMatrix (k := 1) sphereSamplePoints sphereFrameRot t :=
  ⟨connectionLaplacian_eq_conj_of_span_eq sphereSamplePoints orthonormal_sphereFrame
      orthonormal_sphereFrameRot span_sphereFrame_eq_sphereFrameRot t,
    projectedGenMatrix_eq_of_span_eq sphereSamplePoints orthonormal_sphereFrame
      orthonormal_sphereFrameRot span_sphereFrame_eq_sphereFrameRot t⟩

end Papers.arxiv_2607_23192.DifferentialArray

end
