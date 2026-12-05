module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2607_23192.MusicalIsomorphism

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

/-!
# Data-Driven Matrix Representation of the Projected Ambient Connection Laplacian

This module formalizes Section 4.1 and the first part of Section 4.2 (`main.tex` lines 656–1154,
1333–1343) of Alvaro Almeida Gomez and Jorge Duque Franco, *Data-Driven Diffusion Processes on
Differential Forms via the Projected Ambient Connection Laplacian* (`arXiv:2607.23192`).

Given a finite point cloud `x : Fin N → EuclideanSpace ℝ (Fin n)` equipped with local orthonormal
`d`-frames `O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)`, the local wedge arrays
`localWedgeBasis O i J` form an orthonormal basis of `Λ^k (span (range (O i)))`. Assembling these
bases into the block-diagonal basis matrix `basisBlockMatrix O` (`O_k`) and multiplying normalized
Gaussian weights by the `k × k` frame-alignment Gram determinants
`(alignmentGramMatrix O i j L J).det` yields the `N C(d, k) × N C(d, k)` block matrix
`connectionLaplacianBlockMatrix x O t` (`CL`). This gives an exact matrix representation of the
projected discrete infinitesimal generator `projectedDiscreteGen x O t` (`P_{Λ^k T M} L_t^{dis}`)
and the discrete ambient connection Laplacian `discreteAmbientLaplacianMatrix x O t`.

## Main declarations

* `Papers.«arxiv-2607.23192».DifferentialArray.localWedgeBasis`,
  `Papers.«arxiv-2607.23192».DifferentialArray.orthonormal_localWedgeBasis`,
  `Papers.«arxiv-2607.23192».DifferentialArray.span_localWedgeBasis_eq_alternatingArraySubspace`,
  `Papers.«arxiv-2607.23192».DifferentialArray.starProjection_span_localWedgeBasis`:
  local wedge-product orthonormal basis and fiberwise orthogonal projection formula.
* `Papers.«arxiv-2607.23192».DifferentialArray.frameSubmatrix`,
  `Papers.«arxiv-2607.23192».DifferentialArray.alignmentGramMatrix`,
  `Papers.«arxiv-2607.23192».DifferentialArray.alignmentGramMatrix_eq_transpose_mul`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_localWedgeBasis_eq_det`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_localExpansion_eq_sum_det`:
  alignment minor matrices `A^{L,J}(i,j)` and their Gram-determinant pairing identity.
* `Papers.«arxiv-2607.23192».DifferentialArray.basisBlockMatrix`,
  `Papers.«arxiv-2607.23192».DifferentialArray.basisBlockMatrix_transpose_mul_self`,
  `Papers.«arxiv-2607.23192».DifferentialArray.basisBlockMatrix_transpose_mulVec_mulVec`,
  `Papers.«arxiv-2607.23192».DifferentialArray.basisBlockMatrix_mulVec_apply`,
  `Papers.«arxiv-2607.23192».DifferentialArray.basisBlockMatrix_mul_transpose_mulVec`:
  block-diagonal basis matrix `O_k`, left-orthogonality `O_kᵀ * O_k = 1`, and projection
  `O_k * O_kᵀ`.
* `Papers.«arxiv-2607.23192».DifferentialArray.gaussianKernel`,
  `Papers.«arxiv-2607.23192».DifferentialArray.discreteDegree`,
  `Papers.«arxiv-2607.23192».DifferentialArray.diffusionWeight`,
  `Papers.«arxiv-2607.23192».DifferentialArray.projectedDiscreteGen`,
  `Papers.«arxiv-2607.23192».DifferentialArray.connectionLaplacianBlockMatrix`,
  `Papers.«arxiv-2607.23192».DifferentialArray.projectedGenMatrix`,
  `Papers.«arxiv-2607.23192».DifferentialArray.discreteAmbientLaplacianMatrix`,
  `Papers.«arxiv-2607.23192».DifferentialArray.projectedDiscreteGen_eq_basisBlockMatrix_mul`,
  `Papers.«arxiv-2607.23192».DifferentialArray.projectedDiscreteGen_eq_projectedGenMatrix_mulVec`,
  `Papers.«arxiv-2607.23192».DifferentialArray.mem_spectrum_one_sub_connectionLaplacian_iff`,
  `Papers.«arxiv-2607.23192».DifferentialArray
    .mem_spectrum_complex_one_sub_connectionLaplacian_iff`:
  discrete generator, connection Laplacian matrix representations, and spectral shift.

## Source correspondence

* `definicionnuevaO`, `eqproye2` (`main.tex` lines 718–731, 878–895):
  `localWedgeBasis`, `orthonormal_localWedgeBasis`,
  `span_localWedgeBasis_eq_alternatingArraySubspace`, `starProjection_span_localWedgeBasis`.
* `expprod` (`main.tex` lines 914–1028): `frameSubmatrix`,
  `alignmentGramMatrix`, `alignmentGramMatrix_eq_transpose_mul`,
  `inner_localWedgeBasis_eq_det`, `inner_localExpansion_eq_sum_det`.
* `def:negritaO`, `localW` (`main.tex` lines 746–788, 1104–1122):
  `basisBlockMatrix`, `basisBlockMatrix_transpose_mul_self`,
  `basisBlockMatrix_transpose_mulVec_mulVec`,
  `basisBlockMatrix_mulVec_apply`, `basisBlockMatrix_mul_transpose_mulVec`.
* `eqproye1`, `expansiongrande`, `matrixambientlaplacian`, `eq:blockCL`,
  `matrixlaplacianocompleta`, `matrixrepresentaciondiffusion`
  (`main.tex` lines 846–1154, 1333–1343): `gaussianKernel`,
  `discreteDegree`, `diffusionWeight`,
  `projectedDiscreteGen`, `connectionLaplacianBlockMatrix`,
  `projectedGenMatrix`, `discreteAmbientLaplacianMatrix`,
  `projectedDiscreteGen_eq_basisBlockMatrix_mul`,
  `projectedDiscreteGen_eq_projectedGenMatrix_mulVec`,
  `mem_spectrum_one_sub_connectionLaplacian_iff`,
  `mem_spectrum_complex_one_sub_connectionLaplacian_iff`.

## Formalization notes

Note: `main.tex` line 1008 writes `O^M(x_l) ∈ ℝ^{d × k}` for the column submatrix of
`O(x_l) = [O_1(x_l), …, O_d(x_l)]`; since each column `O_m(x_l)` lies in the ambient space `ℝⁿ`,
the matrix has shape `n × k`, formalized canonically as `Matrix (Fin n) (Fin k) ℝ`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_23192.DifferentialArray

/-! ### 1. Local wedge basis and fiberwise orthogonal projection -/

section LocalBasis

variable {n d k N : ℕ}

/-- The local wedge-product basis array `O_J(x_i) = O_{j₁}(x_i) ∧ ⋯ ∧ O_{jₖ}(x_i)` associated to a
local `d`-frame `O` at sample point `i` and strictly increasing multi-index `J : MultiIndex d k`
(`definicionnuevaO`, `main.tex` lines 718–731). -/
def localWedgeBasis (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (J : MultiIndex d k) : KArray n k :=
  wedgeArray (O i ∘ multiIndexFun J)

/-- Definitional formula for `localWedgeBasis`. -/
theorem localWedgeBasis_def (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (J : MultiIndex d k) :
    localWedgeBasis O i J = wedgeArray (O i ∘ multiIndexFun J) :=
  rfl

/-- If `O i` is an orthonormal `d`-frame at every sample point `i`, then `localWedgeBasis O i` is an
orthonormal family of `k`-arrays indexed by `MultiIndex d k`. -/
theorem orthonormal_localWedgeBasis {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (i : Fin N) :
    Orthonormal ℝ (localWedgeBasis (k := k) O i) :=
  orthonormal_wedgeArray_of_orthonormal (hO i)

/-- The linear span of `localWedgeBasis O i` coincides with `alternatingArraySubspace V_i k`, where
`V_i = span ℝ (range (O i))` is the `d`-dimensional subspace spanned by the local frame `O i`. -/
theorem span_localWedgeBasis_eq_alternatingArraySubspace
    {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (i : Fin N) :
    Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i)) =
      alternatingArraySubspace (Submodule.span ℝ (Set.range (O i))) k := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range (O i))
  let v : Fin d → V := fun r ↦ ⟨O i r, Submodule.subset_span ⟨r, rfl⟩⟩
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp (hO i)
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro w _
    have hw_map : (w : EuclideanSpace ℝ (Fin n)) ∈ Submodule.map V.subtype
        (Submodule.span ℝ (Set.range v)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact w.2
    obtain ⟨u, hu, huw⟩ := hw_map
    rwa [← Subtype.ext huw]
  let b : OrthonormalBasis (Fin d) ℝ V := OrthonormalBasis.mk hv_orth hv_span
  have hmap := congrArg (Submodule.map (alternatingArraySubspace V k).subtype)
    (span_basisWedgeElem (k := k) b)
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at hmap
  have hcomp : ((alternatingArraySubspace V k).subtype ∘ basisWedgeElem (k := k) b) =
      localWedgeBasis (k := k) O i := by
    funext J
    change (basisWedgeElem (k := k) b J : KArray n k) = localWedgeBasis O i J
    rw [coe_basisWedgeElem, localWedgeBasis_def]
    congr 1
    funext r
    change (OrthonormalBasis.mk hv_orth hv_span (multiIndexFun J r) :
      EuclideanSpace ℝ (Fin n)) = O i (multiIndexFun J r)
    rw [OrthonormalBasis.coe_mk]
  rwa [hcomp] at hmap

/-- **Local orthogonal projection formula** (`eqproye2`, `main.tex` lines 878–895): for any
`k`-array `W : KArray n k`, its orthogonal projection onto `span ℝ (range (localWedgeBasis O i))`
equals `∑ L, ⟪W, localWedgeBasis O i L⟫ • localWedgeBasis O i L`. -/
theorem starProjection_span_localWedgeBasis {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (i : Fin N) (W : KArray n k) :
    (Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i))).starProjection W =
      ∑ L : MultiIndex d k, ⟪W, localWedgeBasis O i L⟫ • localWedgeBasis O i L := by
  let S : Submodule ℝ (KArray n k) := Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i))
  let v : MultiIndex d k → S := fun L ↦ ⟨localWedgeBasis O i L, Submodule.subset_span ⟨L, rfl⟩⟩
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp (orthonormal_localWedgeBasis hO i)
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro w _
    have hw_map : (w : KArray n k) ∈ Submodule.map S.subtype (Submodule.span ℝ (Set.range v)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact w.2
    obtain ⟨u, hu, huw⟩ := hw_map
    rwa [← Subtype.ext huw]
  let b : OrthonormalBasis (MultiIndex d k) ℝ S := OrthonormalBasis.mk hv_orth hv_span
  rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [SetLike.val_smul, real_inner_comm]
  change ⟪W, (OrthonormalBasis.mk hv_orth hv_span L : KArray n k)⟫ •
      (OrthonormalBasis.mk hv_orth hv_span L : KArray n k) = _
  rw [OrthonormalBasis.coe_mk]

/-! ### 2. Frame submatrices, alignment Gram minors, and determinant pairing -/

/-- The `n × k` column submatrix `O^M(x_i) = [O_{m₁}(x_i), …, O_{mₖ}(x_i)]` of the local frame at
sample point `i` selected by a multi-index `M : MultiIndex d k` (`main.tex` lines 1002–1028). -/
def frameSubmatrix (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (M : MultiIndex d k) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun a r ↦ O i (multiIndexFun M r) a

/-- Definitional formula for `frameSubmatrix`. -/
theorem frameSubmatrix_def (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (M : MultiIndex d k) :
    frameSubmatrix O i M = Matrix.of fun a r ↦ O i (multiIndexFun M r) a :=
  rfl

@[simp, grind =]
theorem frameSubmatrix_apply (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (M : MultiIndex d k) (a : Fin n) (r : Fin k) :
    frameSubmatrix O i M a r = O i (multiIndexFun M r) a :=
  rfl

/-- The `k × k` frame-alignment Gram minor matrix
`A^{L,J}(i,j) = (⟪O_{l_p}(x_i), O_{j_q}(x_j)⟫)_{p,q=1}^k` (`main.tex` lines 930–940). -/
def alignmentGramMatrix (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i j : Fin N)
    (L J : MultiIndex d k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun p q ↦ ⟪O i (multiIndexFun L p), O j (multiIndexFun J q)⟫

/-- Definitional formula for `alignmentGramMatrix`. -/
theorem alignmentGramMatrix_def (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i j : Fin N)
    (L J : MultiIndex d k) :
    alignmentGramMatrix O i j L J =
      Matrix.of fun p q ↦ ⟪O i (multiIndexFun L p), O j (multiIndexFun J q)⟫ :=
  rfl

@[simp, grind =]
theorem alignmentGramMatrix_apply (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (i j : Fin N)
    (L J : MultiIndex d k) (p q : Fin k) :
    alignmentGramMatrix O i j L J p q =
      ⟪O i (multiIndexFun L p), O j (multiIndexFun J q)⟫ :=
  rfl

/-- Matrix factorization `A^{L,J}(i,j) = (O^L(x_i))ᵀ O^J(x_j)` (`main.tex` lines 995–1001). -/
theorem alignmentGramMatrix_eq_transpose_mul (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (i j : Fin N) (L J : MultiIndex d k) :
    alignmentGramMatrix O i j L J = (frameSubmatrix O i L)ᵀ * frameSubmatrix O j J := by
  ext p q
  rw [alignmentGramMatrix_apply, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [frameSubmatrix_apply, mul_comm]

/-- **Determinant identity for local wedge-basis inner products** (`main.tex` lines 914–983):
`⟪O_J(x_j), O_L(x_i)⟫_F = det (A^{L,J}(i,j))`. -/
theorem inner_localWedgeBasis_eq_det (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (i j : Fin N) (L J : MultiIndex d k) :
    ⟪localWedgeBasis O j J, localWedgeBasis O i L⟫ = (alignmentGramMatrix O i j L J).det := by
  rw [localWedgeBasis_def, localWedgeBasis_def, inner_wedgeArray_wedgeArray,
    ← Matrix.det_transpose]
  congr 1
  ext p q
  simp [alignmentGramMatrix_apply, real_inner_comm]

/-- **Frobenius inner product of a local expansion against a local wedge basis element**
(`expprod`, `main.tex` lines 984–993):
`⟪∑_J f_J(x_j) O_J(x_j), O_L(x_i)⟫_F = ∑_J f_J(x_j) det (A^{L,J}(i,j))`. -/
theorem inner_localExpansion_eq_sum_det (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (f : Fin N → MultiIndex d k → ℝ) (i j : Fin N) (L : MultiIndex d k) :
    ⟪∑ J : MultiIndex d k, f j J • localWedgeBasis O j J, localWedgeBasis O i L⟫ =
      ∑ J : MultiIndex d k, f j J * (alignmentGramMatrix O i j L J).det := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [real_inner_smul_left, inner_localWedgeBasis_eq_det]

/-! ### 3. Block-diagonal basis matrix `O_k` and discrete array representation -/

/-- The `N n^k × N C(d, k)` block-diagonal basis matrix `O_k` (`def:negritaO`, `main.tex` lines
768–788), whose `i`-th diagonal block has the local wedge basis arrays `localWedgeBasis O i L` as
columns. -/
def basisBlockMatrix (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N × (Fin k → Fin n)) (Fin N × MultiIndex d k) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then localWedgeBasis O p.1 q.2 p.2 else 0

/-- Definitional formula for `basisBlockMatrix`. -/
theorem basisBlockMatrix_def (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) :
    basisBlockMatrix (k := k) O =
      Matrix.of fun p q ↦ if p.1 = q.1 then localWedgeBasis O p.1 q.2 p.2 else 0 :=
  rfl

@[simp, grind =]
theorem basisBlockMatrix_apply (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (i : Fin N) (I : Fin k → Fin n) (j : Fin N) (L : MultiIndex d k) :
    basisBlockMatrix O (i, I) (j, L) = if i = j then localWedgeBasis O i L I else 0 :=
  rfl

/-- **Left-orthogonality of `O_k`** (`main.tex` lines 1104–1110):
when each local frame `O i` is orthonormal, `O_kᵀ * O_k = 1`. -/
theorem basisBlockMatrix_transpose_mul_self {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) :
    (basisBlockMatrix (k := k) O)ᵀ * basisBlockMatrix (k := k) O = 1 := by
  classical
  ext ⟨i, L⟩ ⟨j, J⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, basisBlockMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ r : Fin N, ∑ I : Fin k → Fin n,
        (if r = i then localWedgeBasis O r L I else 0) *
          (if r = i then localWedgeBasis O r J I else 0)) =
        ∑ I : Fin k → Fin n, localWedgeBasis O i L I * localWedgeBasis O i J I := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        simp [hri]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, ← frobInner_eq_sum, orthonormal_iff_ite.mp (orthonormal_localWedgeBasis hO i) L J]
    simp
  · have hzero : (∑ r : Fin N, ∑ I : Fin k → Fin n,
        (if r = i then localWedgeBasis O r L I else 0) *
          (if r = j then localWedgeBasis O r J I else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun I _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp [hij]
      · simp [hri]
    have hne : (i, L) ≠ (j, J) := fun h ↦ hij (congrArg Prod.fst h)
    rw [hzero]
    simp [hne]

/-- **Left-inverse property on represented arrays** (`main.tex` lines 1111–1122):
`O_kᵀ * (O_k * f) = f`. -/
theorem basisBlockMatrix_transpose_mulVec_mulVec {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i)) (f : Fin N × MultiIndex d k → ℝ) :
    (basisBlockMatrix (k := k) O)ᵀ.mulVec ((basisBlockMatrix (k := k) O).mulVec f) = f := by
  rw [Matrix.mulVec_mulVec, basisBlockMatrix_transpose_mul_self hO, Matrix.one_mulVec]

private theorem karray_sum_apply {ι : Type*} (s : Finset ι) (g : ι → KArray n k)
    (I : Fin k → Fin n) :
    (∑ x ∈ s, g x) I = ∑ x ∈ s, g x I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Applying `basisBlockMatrix O` to a coefficient vector `f` recovers the pointwise local
expansion `W(x_i) = ∑_L f_L(x_i) O_L(x_i)` (`localW`, `main.tex` lines 718–788). -/
theorem basisBlockMatrix_mulVec_apply (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (f : Fin N × MultiIndex d k → ℝ) (i : Fin N) (I : Fin k → Fin n) :
    (basisBlockMatrix O).mulVec f (i, I) =
      (∑ L : MultiIndex d k, f (i, L) • localWedgeBasis O i L) I := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [karray_sum_apply]
    simp only [basisBlockMatrix_apply, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun L _ ↦ mul_comm _ _
  · intro j _ hji
    exact Finset.sum_eq_zero fun L _ ↦ by simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Applying `(basisBlockMatrix O)ᵀ` to a stacked array vector `W` extracts the fiberwise Frobenius
inner products `⟪W(x_i), O_L(x_i)⟫_F`. -/
theorem basisBlockMatrix_transpose_mulVec_apply (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (W : Fin N × (Fin k → Fin n) → ℝ) (i : Fin N) (L : MultiIndex d k) :
    ((basisBlockMatrix O)ᵀ.mulVec W) (i, L) =
      ⟪WithLp.toLp 2 (fun I : Fin k → Fin n ↦ W (i, I)), localWedgeBasis O i L⟫ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, frobInner_eq_sum]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp [Matrix.transpose_apply, basisBlockMatrix_apply, mul_comm]
  · intro j _ hji
    exact Finset.sum_eq_zero fun I _ ↦ by simp [Matrix.transpose_apply, basisBlockMatrix_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The block-diagonal matrix `O_k * O_kᵀ` acts fiberwise as the orthogonal projection onto
`span ℝ (range (localWedgeBasis O i))` at every sample point `i`. -/
theorem basisBlockMatrix_mul_transpose_mulVec {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)}
    (hO : ∀ i, Orthonormal ℝ (O i))
    (W : Fin N × (Fin k → Fin n) → ℝ) (i : Fin N) (I : Fin k → Fin n) :
    ((basisBlockMatrix (k := k) O * (basisBlockMatrix (k := k) O)ᵀ).mulVec W) (i, I) =
      ((Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i))).starProjection
        (WithLp.toLp 2 fun J : Fin k → Fin n ↦ W (i, J))) I := by
  rw [← Matrix.mulVec_mulVec, basisBlockMatrix_mulVec_apply,
    starProjection_span_localWedgeBasis hO]
  refine congrArg (fun A : KArray n k ↦ A I) (Finset.sum_congr rfl fun L _ ↦ ?_)
  rw [basisBlockMatrix_transpose_mulVec_apply]

end LocalBasis

/-! ### 4. Gaussian weights, projected discrete generator, and the block matrix `CL` -/

section DiscreteWeights

variable {n N : ℕ}

/-- The Gaussian kernel `G_t(u, v) = exp(-‖u - v‖² / (2 t²))` on `ℝⁿ`
(`main.tex` lines 528–530). -/
def gaussianKernel (t : ℝ) (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖u - v‖ ^ 2 / (2 * t ^ 2))

/-- Definitional formula for `gaussianKernel`. -/
theorem gaussianKernel_def (t : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel t u v = Real.exp (-‖u - v‖ ^ 2 / (2 * t ^ 2)) :=
  rfl

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos (t : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianKernel t u v :=
  Real.exp_pos _

/-- The Gaussian kernel is symmetric in its spatial arguments. -/
theorem gaussianKernel_symm (t : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel t u v = gaussianKernel t v u := by
  rw [gaussianKernel_def, gaussianKernel_def, norm_sub_rev]

/-- The discrete degree normalization `d_t^{dis}(x_i) = ∑_j G_t(x_i, x_j)`
(`main.tex` lines 855–860). -/
def discreteDegree (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, gaussianKernel t (x i) (x j)

/-- Definitional formula for `discreteDegree`. -/
theorem discreteDegree_def (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin N) :
    discreteDegree x t i = ∑ j : Fin N, gaussianKernel t (x i) (x j) :=
  rfl

/-- At every sample index `i : Fin N`, the discrete degree `d_t^{dis}(x_i)` is strictly positive. -/
theorem discreteDegree_pos (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin N) :
    0 < discreteDegree x t i :=
  Finset.sum_pos (fun j _ ↦ gaussianKernel_pos t (x i) (x j)) ⟨i, Finset.mem_univ i⟩

/-- Normalized row-stochastic diffusion weights `G_t(x_i, x_j) / d_t^{dis}(x_i)`. -/
def diffusionWeight (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i j : Fin N) : ℝ :=
  gaussianKernel t (x i) (x j) / discreteDegree x t i

/-- Definitional formula for `diffusionWeight`. -/
theorem diffusionWeight_def (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i j : Fin N) :
    diffusionWeight x t i j = gaussianKernel t (x i) (x j) / discreteDegree x t i :=
  rfl

/-- Every normalized diffusion weight is strictly positive. -/
theorem diffusionWeight_pos (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i j : Fin N) :
    0 < diffusionWeight x t i j :=
  div_pos (gaussianKernel_pos t (x i) (x j)) (discreteDegree_pos x t i)

/-- The normalized diffusion weights sum to `1` along each row `i`. -/
theorem sum_diffusionWeight (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin N) :
    ∑ j : Fin N, diffusionWeight x t i j = 1 := by
  simp only [diffusionWeight_def, ← Finset.sum_div, ← discreteDegree_def]
  exact div_self (discreteDegree_pos x t i).ne'

end DiscreteWeights

section ConnectionLaplacian

variable {n d k N : ℕ}

/-- The projected discrete infinitesimal generator (`eqproye1`, `main.tex` lines 864–874):
`P_{Λ^k T_{x_i} M} (L_t^{dis} W(x_i)) = (t² d_t^{dis}(x_i))⁻¹ ∑_j G_t(x_i, x_j) P_i (W_i - W_j)`.
-/
def projectedDiscreteGen (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (W : Fin N → KArray n k) (i : Fin N) : KArray n k :=
  (t ^ 2 * discreteDegree x t i)⁻¹ •
    ∑ j : Fin N, gaussianKernel t (x i) (x j) •
      (Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i))).starProjection (W i - W j)

/-- Definitional formula for `projectedDiscreteGen`. -/
theorem projectedDiscreteGen_def (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (W : Fin N → KArray n k) (i : Fin N) :
    projectedDiscreteGen x O t W i =
      (t ^ 2 * discreteDegree x t i)⁻¹ •
        ∑ j : Fin N, gaussianKernel t (x i) (x j) •
          (Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i))).starProjection
            (W i - W j) :=
  rfl

/-- The `N C(d, k) × N C(d, k)` connection Laplacian block matrix `CL`
(`eq:blockCL`, `main.tex` lines 1081–1100), with entry
`CL((i, L), (j, J)) = (G_t(x_i, x_j) / d_t^{dis}(x_i)) * det (A^{L,J}(i, j))`. -/
def connectionLaplacianBlockMatrix (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Matrix (Fin N × MultiIndex d k) (Fin N × MultiIndex d k) ℝ :=
  Matrix.of fun p q ↦
    diffusionWeight x t p.1 q.1 * (alignmentGramMatrix O p.1 q.1 p.2 q.2).det

/-- Definitional formula for `connectionLaplacianBlockMatrix`. -/
theorem connectionLaplacianBlockMatrix_def (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    connectionLaplacianBlockMatrix (k := k) x O t =
      Matrix.of fun p q ↦
        diffusionWeight x t p.1 q.1 * (alignmentGramMatrix O p.1 q.1 p.2 q.2).det :=
  rfl

@[simp, grind =]
theorem connectionLaplacianBlockMatrix_apply (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (i : Fin N) (L : MultiIndex d k) (j : Fin N) (J : MultiIndex d k) :
    connectionLaplacianBlockMatrix x O t (i, L) (j, J) =
      diffusionWeight x t i j * (alignmentGramMatrix O i j L J).det :=
  rfl

/-- The `N n^k × N n^k` matrix representation of the projected discrete generator
`(1 / t²) O_k (I - CL) O_kᵀ` (`matrixlaplacianocompleta`, `main.tex` lines 1124–1145). -/
def projectedGenMatrix (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Matrix (Fin N × (Fin k → Fin n)) (Fin N × (Fin k → Fin n)) ℝ :=
  (1 / t ^ 2) •
    (basisBlockMatrix O * (1 - connectionLaplacianBlockMatrix x O t) * (basisBlockMatrix O)ᵀ)

/-- Definitional formula for `projectedGenMatrix`. -/
theorem projectedGenMatrix_def (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    projectedGenMatrix (k := k) x O t =
      (1 / t ^ 2) •
        (basisBlockMatrix (k := k) O * (1 - connectionLaplacianBlockMatrix (k := k) x O t) *
          (basisBlockMatrix (k := k) O)ᵀ) :=
  rfl

/-- The `N n^k × N n^k` matrix representation of the discrete projected ambient connection
Laplacian `(2 / t²) O_k (I - CL) O_kᵀ` (`matrixrepresentaciondiffusion`, `main.tex` lines 809–811,
1333–1343). -/
def discreteAmbientLaplacianMatrix (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Matrix (Fin N × (Fin k → Fin n)) (Fin N × (Fin k → Fin n)) ℝ :=
  (2 / t ^ 2) •
    (basisBlockMatrix O * (1 - connectionLaplacianBlockMatrix x O t) * (basisBlockMatrix O)ᵀ)

/-- Definitional formula for `discreteAmbientLaplacianMatrix`. -/
theorem discreteAmbientLaplacianMatrix_def (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    discreteAmbientLaplacianMatrix (k := k) x O t =
      (2 / t ^ 2) •
        (basisBlockMatrix (k := k) O * (1 - connectionLaplacianBlockMatrix (k := k) x O t) *
          (basisBlockMatrix (k := k) O)ᵀ) :=
  rfl

/-- `discreteAmbientLaplacianMatrix` is twice `projectedGenMatrix`. -/
theorem discreteAmbientLaplacianMatrix_eq_two_smul (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    discreteAmbientLaplacianMatrix (k := k) x O t =
      (2 : ℝ) • projectedGenMatrix (k := k) x O t := by
  rw [discreteAmbientLaplacianMatrix_def, projectedGenMatrix_def, smul_smul]
  congr 1
  ring

/-- **Main Theorem 1 (coefficient form)** (`matrixambientlaplacian`, `main.tex` lines 1057–1103):
for any locally orthonormal frame family `O` and discrete differential `k`-array represented as
`W = O_k * f`, evaluating the projected discrete generator `projectedDiscreteGen x O t` at `(i, I)`
matches `((1 / t²) O_k (I - CL) f)_{i, I}`. -/
theorem projectedDiscreteGen_eq_basisBlockMatrix_mul (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)} (hO : ∀ i, Orthonormal ℝ (O i))
    (t : ℝ) (f : Fin N × MultiIndex d k → ℝ) (i : Fin N) (I : Fin k → Fin n) :
    projectedDiscreteGen x O t
        (fun j ↦ WithLp.toLp 2 fun K : Fin k → Fin n ↦ ((basisBlockMatrix O).mulVec f) (j, K))
        i I =
      (((1 / t ^ 2) •
          (basisBlockMatrix O * (1 - connectionLaplacianBlockMatrix x O t))).mulVec f) (i, I) := by
  let W : Fin N → KArray n k :=
    fun j ↦ WithLp.toLp 2 fun K : Fin k → Fin n ↦ ((basisBlockMatrix O).mulVec f) (j, K)
  have hW_eq (j : Fin N) : W j = ∑ J : MultiIndex d k, f (j, J) • localWedgeBasis O j J := by
    ext K
    exact basisBlockMatrix_mulVec_apply O f j K
  have hWi_inner (L : MultiIndex d k) : ⟪W i, localWedgeBasis O i L⟫ = f (i, L) := by
    classical
    rw [hW_eq i, sum_inner]
    simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp (orthonormal_localWedgeBasis hO i)]
    simp
  have hproj (j : Fin N) :
      (Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i))).starProjection (W i - W j) =
        ∑ L : MultiIndex d k,
          (f (i, L) - ∑ J : MultiIndex d k, f (j, J) * (alignmentGramMatrix O i j L J).det) •
            localWedgeBasis O i L := by
    rw [starProjection_span_localWedgeBasis hO]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [inner_sub_left, hWi_inner L, hW_eq j,
      inner_localExpansion_eq_sum_det O (fun r J ↦ f (r, J))]
  have hgen : projectedDiscreteGen x O t W i =
      (1 / t ^ 2) • ∑ L : MultiIndex d k,
        (((1 - connectionLaplacianBlockMatrix x O t).mulVec f) (i, L)) •
          localWedgeBasis O i L := by
    rw [projectedDiscreteGen_def, mul_inv, ← smul_smul, one_div]
    congr 1
    simp_rw [hproj, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    have hcoeff :
        (discreteDegree x t i)⁻¹ *
          ∑ j : Fin N, gaussianKernel t (x i) (x j) *
            (f (i, L) - ∑ J : MultiIndex d k, f (j, J) * (alignmentGramMatrix O i j L J).det) =
          ∑ j : Fin N, diffusionWeight x t i j * f (i, L) -
            ∑ j : Fin N, ∑ J : MultiIndex d k,
              (diffusionWeight x t i j * (alignmentGramMatrix O i j L J).det) * f (j, J) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diffusionWeight_def]
      have hterm :
          (discreteDegree x t i)⁻¹ * (gaussianKernel t (x i) (x j) *
            (f (i, L) - ∑ J : MultiIndex d k, f (j, J) * (alignmentGramMatrix O i j L J).det)) =
            gaussianKernel t (x i) (x j) / discreteDegree x t i * f (i, L) -
              (gaussianKernel t (x i) (x j) / discreteDegree x t i) *
                ∑ J : MultiIndex d k, f (j, J) * (alignmentGramMatrix O i j L J).det := by
        ring
      rw [hterm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun J _ ↦ by ring
    rw [← Finset.mul_sum, hcoeff, ← Finset.sum_mul, sum_diffusionWeight, one_mul]
    congr 1
  rw [congrArg (fun A : KArray n k ↦ A I) hgen]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Pi.smul_apply]
  rw [← Matrix.mulVec_mulVec, basisBlockMatrix_mulVec_apply]

/-- **Main Theorem 1 (ambient matrix form)** (`matrixlaplacianocompleta`,
`main.tex` lines 1124–1145): for `W = O_k * f`, applying `projectedGenMatrix x O t` reproduces
the projected discrete infinitesimal generator `projectedDiscreteGen x O t`. -/
theorem projectedDiscreteGen_eq_projectedGenMatrix_mulVec (x : Fin N → EuclideanSpace ℝ (Fin n))
    {O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)} (hO : ∀ i, Orthonormal ℝ (O i))
    (t : ℝ) (f : Fin N × MultiIndex d k → ℝ) (i : Fin N) (I : Fin k → Fin n) :
    projectedDiscreteGen x O t
        (fun j ↦ WithLp.toLp 2 fun K : Fin k → Fin n ↦ ((basisBlockMatrix O).mulVec f) (j, K))
        i I =
      ((projectedGenMatrix x O t).mulVec ((basisBlockMatrix O).mulVec f)) (i, I) := by
  rw [projectedDiscreteGen_eq_basisBlockMatrix_mul x hO t f i I, projectedGenMatrix_def,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    basisBlockMatrix_transpose_mulVec_mulVec hO, ← Matrix.mulVec_mulVec]

/-- **Spectral shift property over `ℝ`** (`main.tex` lines 1147–1154):
`μ` belongs to the real spectrum of `1 - CL` if and only if `1 - μ` belongs to the real spectrum
of `CL`. -/
theorem mem_spectrum_one_sub_connectionLaplacian_iff (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t μ : ℝ) :
    μ ∈ spectrum ℝ (1 - connectionLaplacianBlockMatrix (k := k) x O t) ↔
      1 - μ ∈ spectrum ℝ (connectionLaplacianBlockMatrix (k := k) x O t) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, ← IsUnit.neg_iff]
  have h : -(algebraMap ℝ _ μ - (1 - connectionLaplacianBlockMatrix (k := k) x O t)) =
      algebraMap ℝ _ (1 - μ) - connectionLaplacianBlockMatrix (k := k) x O t := by
    rw [map_sub, map_one]; abel
  rw [h]

/-- **Spectral shift property over `ℂ`** (`main.tex` lines 1147–1154):
`μ` belongs to the complex spectrum of `(1 - CL).map (algebraMap ℝ ℂ)` if and only if `1 - μ`
belongs to the complex spectrum of `CL.map (algebraMap ℝ ℂ)`. -/
theorem mem_spectrum_complex_one_sub_connectionLaplacian_iff (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((1 - connectionLaplacianBlockMatrix (k := k) x O t).map (algebraMap ℝ ℂ)) ↔
      1 - μ ∈ spectrum ℂ ((connectionLaplacianBlockMatrix (k := k) x O t).map (algebraMap ℝ ℂ)) :=
  by
  rw [Matrix.map_sub _ (map_sub (algebraMap ℝ ℂ)),
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _),
    spectrum.mem_iff, spectrum.mem_iff, ← IsUnit.neg_iff]
  have h : -(algebraMap ℂ _ μ -
        (1 - (connectionLaplacianBlockMatrix (k := k) x O t).map (algebraMap ℝ ℂ))) =
      algebraMap ℂ _ (1 - μ) -
        (connectionLaplacianBlockMatrix (k := k) x O t).map (algebraMap ℝ ℂ) := by
    rw [map_sub, map_one]; abel
  rw [h]

end ConnectionLaplacian

end Papers.arxiv_2607_23192.DifferentialArray

end
