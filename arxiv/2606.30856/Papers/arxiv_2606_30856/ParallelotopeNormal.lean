module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30856.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Normal Vectors to Lattice Parallelotopes, Adjoint Transport, and Facet Sublattices

Formalizes the normal-vector construction, volume-preserving linear transformation identities,
and sublattice basis transport for facets in Travis Dillon's note
*Small lattice polytopes have few vertices* (`arXiv:2606.30856`):

- **Cofactor normal vector (matrix method, Section A.3)**: constructs `cofactorNormal v` from the
  `d × d` minors of `[u | v₁ ⋯ v_d]`, proves orthogonality (`inner_cofactorNormal_eq_zero`),
  integrality (`cofactorNormal_mem_zLattice`), the norm-volume identity
  `‖cofactorNormal v‖ = (μHE[d] (parallelepiped v)).toReal`, and nonvanishing under linear
  independence (`cofactorNormal_ne_zero_of_linearIndependent`).
- **Geometric method (Section A.3)**: proves the primitive lattice vector projection lemma
  (`exists_zLattice_inner_eq_one_of_primitive`) and integrality of the scaled unit normal
  (`geometric_normal_mem_zLattice`).
- **Adjoint-inverse transformation `A^{-\top}` (Section A.5)**: defines `invAdjoint A` and proves
  orthogonality preservation (`inner_invAdjoint_apply_eq_zero`) and the transformed parallelotope
  volume identity `‖invAdjoint A h‖ = (μHE[d] (parallelepiped (A ∘ v))).toReal`.
- **Facet sublattice `ℤ`-basis transport (Section 1)**: constructs an integer basepoint `x₀ ∈ F`
  and `ℤ`-basis `b` of `(vectorSpan ℝ F) ⊓ (zLattice (d + 1)).toIntSubmodule`, showing that the
  pulled-back facet `F_tilde` is a `d`-dimensional lattice polytope with the same vertex count and
  `(μHE[d] (A '' F)).toReal / (μHE[d] (parallelepiped (A ∘ b))).toReal = volume.real F_tilde`.

## Main declarations

- `Papers.«arxiv-2606.30856».augMat`, `Papers.«arxiv-2606.30856».cofactorNormal`,
  `Papers.«arxiv-2606.30856».linOfCols`
- `Papers.«arxiv-2606.30856».inner_cofactorNormal_eq_det`,
  `Papers.«arxiv-2606.30856».cofactorNormal_mem_zLattice`,
  `Papers.«arxiv-2606.30856».inner_cofactorNormal_eq_zero`,
  `Papers.«arxiv-2606.30856».hausdorffMeasure_parallelepiped_eq_normDet`,
  `Papers.«arxiv-2606.30856».norm_cofactorNormal_eq_hausdorffMeasure_parallelepiped`,
  `Papers.«arxiv-2606.30856».cofactorNormal_ne_zero_of_linearIndependent`
- `Papers.«arxiv-2606.30856».exists_zLattice_inner_eq_one_of_primitive`,
  `Papers.«arxiv-2606.30856».geometric_normal_mem_zLattice`
- `Papers.«arxiv-2606.30856».invAdjoint`,
  `Papers.«arxiv-2606.30856».inner_invAdjoint_apply_eq_zero`,
  `Papers.«arxiv-2606.30856».norm_invAdjoint_eq_hausdorffMeasure_image_parallelepiped`
- `Papers.«arxiv-2606.30856».exists_facet_sublattice_basis`

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{eq:induction-ineq}`, lines 49–68): `exists_facet_sublattice_basis`.
  - Section A.3 (`\label{thm:normal-vector}`, lines 242–252): `augMat`, `cofactorNormal`,
    `inner_cofactorNormal_eq_det`, `cofactorNormal_mem_zLattice`, `inner_cofactorNormal_eq_zero`,
    `norm_cofactorNormal_eq_hausdorffMeasure_parallelepiped`.
  - Section A.3 (geometric method, lines 254–261): `exists_zLattice_inner_eq_one_of_primitive`,
    `geometric_normal_mem_zLattice`.
  - Section A.5 (`\label{sec:applying-A}`, lines 288–311): `invAdjoint`,
    `inner_invAdjoint_apply_eq_zero`, `norm_invAdjoint_eq_hausdorffMeasure_image_parallelepiped`.
-/

@[expose] public section

open Convex Finset MeasureTheory Module Set
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2606_30856

/-! ### 1. Cofactor normal vector (matrix method) -/

section CofactorNormal

/-- The `(d + 1) × (d + 1)` real matrix with column `0` equal to `u` and column `j.succ` equal
to `v j`. -/
def augMat {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cases (u i) (fun j ↦ v j i)

/-- Definitional unfolding of `augMat`. -/
theorem augMat_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    augMat u v = Matrix.of fun i ↦ Fin.cases (u i) (fun j ↦ v j i) :=
  rfl

@[simp]
theorem augMat_apply_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    augMat u v i 0 = u i :=
  rfl

@[simp]
theorem augMat_apply_succ {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) (j : Fin d) :
    augMat u v i j.succ = v j i :=
  rfl

private theorem augMat_submatrix_succ {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    (augMat u v).submatrix i.succAbove Fin.succ = (augMat 0 v).submatrix i.succAbove Fin.succ :=
  rfl

/-- Cofactor normal vector `h` to a `d`-tuple `v` in `ℝ^{d + 1}`, whose `i`-th coordinate is
`(-1)^i` times the determinant of the `d × d` submatrix obtained by deleting row `i`. -/
noncomputable def cofactorNormal {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i : Fin (d + 1) ↦
    (-1 : ℝ) ^ (i : ℕ) * ((augMat 0 v).submatrix i.succAbove Fin.succ).det

/-- Definitional unfolding of `cofactorNormal`. -/
theorem cofactorNormal_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    cofactorNormal v = WithLp.toLp 2 fun i : Fin (d + 1) ↦
      (-1 : ℝ) ^ (i : ℕ) * ((augMat 0 v).submatrix i.succAbove Fin.succ).det :=
  rfl

@[simp]
theorem cofactorNormal_apply {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin (d + 1)) :
    cofactorNormal v i =
      (-1 : ℝ) ^ (i : ℕ) * ((augMat 0 v).submatrix i.succAbove Fin.succ).det :=
  rfl

/-- Cofactor expansion along column `0`: `⟪cofactorNormal v, u⟫_ℝ = det [u | v]`. -/
theorem inner_cofactorNormal_eq_det {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin (d + 1)))
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪cofactorNormal v, u⟫_ℝ = (augMat u v).det := by
  rw [Matrix.det_succ_column_zero (augMat u v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, cofactorNormal_apply, augMat_apply_zero,
    augMat_submatrix_succ]
  ring

/-- If `v₁, …, v_d ∈ ℤ^{d + 1}`, then `cofactorNormal v ∈ ℤ^{d + 1}`. -/
theorem cofactorNormal_mem_zLattice {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin (d + 1))}
    (hv : ∀ j, v j ∈ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    cofactorNormal v ∈ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  classical
  choose k hk using fun j ↦ (mem_zLattice_iff.mp (hv j))
  let M₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.of fun i ↦ Fin.cases 0 (fun j ↦ k j i)
  refine ⟨fun i ↦ (-1 : ℤ) ^ (i : ℕ) * (M₀.submatrix i.succAbove Fin.succ).det, ?_⟩
  ext i
  have hmap : ((M₀.submatrix i.succAbove Fin.succ).det : ℝ) =
      ((augMat 0 v).submatrix i.succAbove Fin.succ).det := by
    rw [Int.cast_det]
    congr 1
    ext r j
    simp [M₀, augMat, ← hk j]
  simp [hmap]

/-- `cofactorNormal v` is orthogonal to every vector `v j`. -/
theorem inner_cofactorNormal_eq_zero {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin (d + 1)))
    (j : Fin d) :
    ⟪cofactorNormal v, v j⟫_ℝ = 0 := by
  rw [inner_cofactorNormal_eq_det]
  exact Matrix.det_zero_of_column_eq (i := (0 : Fin (d + 1))) (j := j.succ)
    (Fin.succ_ne_zero j).symm fun _ ↦ rfl

/-- The linear map `ℝ^d →ₗ[ℝ] ℝ^m` sending the standard basis vectors `e_j` to `v j`. -/
noncomputable def linOfCols {d m : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ v

/-- Definitional unfolding of `linOfCols`. -/
theorem linOfCols_def {d m : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    linOfCols v = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ v :=
  rfl

/-- `linOfCols v` maps the `j`-th standard basis vector to `v j`. -/
theorem linOfCols_basisFun {d m : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin m)) (j : Fin d) :
    linOfCols v (EuclideanSpace.basisFun (Fin d) ℝ j) = v j := by
  simp [linOfCols]

theorem linOfCols_apply {d m : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    linOfCols v x = ∑ j, x j • v j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, linOfCols_basisFun, EuclideanSpace.basisFun_repr]

private theorem injective_linOfCols_iff {d m : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    Function.Injective (linOfCols v) ↔ LinearIndependent ℝ v := by
  rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  refine ⟨fun h c hc ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h (WithLp.toLp 2 c) (by simpa [linOfCols_apply] using hc)
    exact fun j ↦ congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) h0
  · ext j
    exact h (fun i ↦ x i) (by simpa [linOfCols_apply] using hx) j

private theorem parallelepiped_basisFun_eq_unitCube (d : ℕ) :
    parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ).toBasis = unitCubeIcc d := by
  rw [parallelepiped_basis_eq]
  ext x
  simp

private theorem linOfCols_image_unitCube {d m : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    linOfCols v '' unitCubeIcc d = parallelepiped v := by
  rw [← parallelepiped_basisFun_eq_unitCube, image_parallelepiped]
  have hfun : (⇑(linOfCols v) ∘ ⇑(EuclideanSpace.basisFun (Fin d) ℝ).toBasis) = v :=
    funext fun j ↦ linOfCols_basisFun v j
  rw [hfun]

private theorem linOfCols_cons_toMatrix {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis (linOfCols (Fin.cons u v)) =
      augMat u v := by
  ext i k
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, linOfCols_basisFun]
  change ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).repr
    ((Fin.cons u v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) k)).ofLp i = augMat u v i k
  rw [EuclideanSpace.basisFun_repr]
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp

private theorem linOfCols_cons_det {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    (linOfCols (Fin.cons u v)).det = (augMat u v).det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis,
    linOfCols_cons_toMatrix]

/-- The `d`-dimensional Hausdorff volume of the parallelotope generated by `v` equals
`(linOfCols v).normDet`. -/
theorem hausdorffMeasure_parallelepiped_eq_normDet {d m : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    (μHE[d] (parallelepiped v)).toReal = (linOfCols v).normDet := by
  have hvol := (linOfCols v).euclideanHausdorffMeasure_image_eq_normDet_mul_volume (unitCubeIcc d)
  rw [finrank_euclideanSpace_fin, linOfCols_image_unitCube, volume_unitCubeIcc, mul_one] at hvol
  rw [hvol, ENNReal.toReal_ofReal (linOfCols v).normDet_nonneg]

/-- If `v₁, …, v_d` are linearly independent in `ℝ^{d + 1}`, then `cofactorNormal v ≠ 0`. -/
theorem cofactorNormal_ne_zero_of_linearIndependent {d : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin (d + 1))} (hv : LinearIndependent ℝ v) :
    cofactorNormal v ≠ 0 := by
  intro hzero
  have hspan_ne : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro htop
    have hfr := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) ↦
      Module.finrank ℝ S) htop
    rw [finrank_span_eq_card hv, Fintype.card_fin, finrank_top,
      finrank_euclideanSpace_fin] at hfr
    omega
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (d + 1)), u ∉ Submodule.span ℝ (Set.range v) := by
    by_contra hall
    push Not at hall
    exact hspan_ne (eq_top_iff.mpr fun x _ ↦ hall x)
  have hlin_cons : LinearIndependent ℝ (Fin.cons u v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hc
    have hc0 : c 0 = 0 := by
      by_contra hne
      apply hu
      have heq : u = ∑ i : Fin d, (-(c i.succ / c 0)) • v i := by
        have h1 : c 0 • u = -∑ i : Fin d, c i.succ • v i := eq_neg_of_add_eq_zero_left hc
        calc u = (c 0)⁻¹ • (c 0 • u) := by rw [inv_smul_smul₀ hne]
          _ = (c 0)⁻¹ • (-∑ i : Fin d, c i.succ • v i) := by rw [h1]
          _ = ∑ i : Fin d, (-(c i.succ / c 0)) • v i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, neg_smul, div_eq_inv_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hc0, zero_smul, zero_add] at hc
    exact Fin.cases hc0 (Fintype.linearIndependent_iff.mp hv (fun i ↦ c i.succ) hc)
  have hinj : Function.Injective (linOfCols (Fin.cons u v)) :=
    (injective_linOfCols_iff _).mpr hlin_cons
  have hdet_ne : (linOfCols (Fin.cons u v)).det ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
    exact not_not.mpr hinj
  have hdet_zero : (linOfCols (Fin.cons u v)).det = 0 := by
    rw [linOfCols_cons_det, ← inner_cofactorNormal_eq_det, hzero, inner_zero_left]
  exact hdet_ne hdet_zero

private theorem det_gram_cons_orth {d : ℕ} (h : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) (horth : ∀ j, ⟪h, v j⟫_ℝ = 0) :
    (Matrix.gram ℝ (Fin.cons h v)).det = ‖h‖ ^ 2 * (Matrix.gram ℝ v).det := by
  rw [Matrix.det_succ_column_zero (Matrix.gram ℝ (Fin.cons h v)), Fin.sum_univ_succ]
  have hrest : ∑ i : Fin d, (-1 : ℝ) ^ (i.succ : ℕ) * (Matrix.gram ℝ (Fin.cons h v)) i.succ 0 *
      ((Matrix.gram ℝ (Fin.cons h v)).submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.gram_apply, real_inner_comm, horth i]
  rw [hrest, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.gram_apply, Fin.cons_zero,
    real_inner_self_eq_norm_sq]
  congr 2

private theorem normDet_linOfCols_sq_eq_det_gram {d m : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    (linOfCols v).normDet ^ 2 = (Matrix.gram ℝ v).det := by
  have h := (linOfCols v).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin d) ℝ)
  have hfun : (fun x ↦ (linOfCols v) ((EuclideanSpace.basisFun (Fin d) ℝ) x)) = v :=
    funext (linOfCols_basisFun v)
  rwa [hfun] at h

/-- The Euclidean norm of `cofactorNormal v` equals the `d`-dimensional Hausdorff volume of the
parallelotope generated by `v`. -/
theorem norm_cofactorNormal_eq_hausdorffMeasure_parallelepiped {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    ‖cofactorNormal v‖ = (μHE[d] (parallelepiped v)).toReal := by
  rw [hausdorffMeasure_parallelepiped_eq_normDet]
  set h := cofactorNormal v
  by_cases hv : LinearIndependent ℝ v
  · have hnorm_ne : ‖h‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (cofactorNormal_ne_zero_of_linearIndependent hv))
    have hdet_h : (linOfCols (Fin.cons h v)).det = ‖h‖ ^ 2 := by
      rw [linOfCols_cons_det, ← inner_cofactorNormal_eq_det, real_inner_self_eq_norm_sq]
    have hgram_lhs : (Matrix.gram ℝ (Fin.cons h v)).det = ‖h‖ ^ 2 * ‖h‖ ^ 2 := by
      rw [← normDet_linOfCols_sq_eq_det_gram, LinearMap.normDet_eq_abs_det, hdet_h,
        abs_of_nonneg (sq_nonneg _), sq]
    have hgram_rhs : (Matrix.gram ℝ (Fin.cons h v)).det = ‖h‖ ^ 2 * (linOfCols v).normDet ^ 2 := by
      rw [det_gram_cons_orth h v (inner_cofactorNormal_eq_zero v), normDet_linOfCols_sq_eq_det_gram]
    have hsq : ‖h‖ ^ 2 = (linOfCols v).normDet ^ 2 :=
      mul_left_cancel₀ hnorm_ne (hgram_lhs.symm.trans hgram_rhs)
    nlinarith [norm_nonneg h, (linOfCols v).normDet_nonneg]
  · have hnormDet_zero : (linOfCols v).normDet = 0 := by
      rw [(linOfCols v).normDet_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot,
        injective_linOfCols_iff]
      exact hv
    have hdet_zero : (linOfCols (Fin.cons h v)).det = 0 := by
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot,
        injective_linOfCols_iff]
      exact fun hlin ↦ hv (hlin.comp Fin.succ (Fin.succ_injective d))
    have hh_zero : ‖h‖ = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← real_inner_self_eq_norm_sq, inner_cofactorNormal_eq_det, ← linOfCols_cons_det,
        hdet_zero]
    rw [hh_zero, hnormDet_zero]

end CofactorNormal

/-! ### 2. Geometric method for lattice normal vectors -/

section GeometricNormal

/-- If `k : Fin (d + 1) → ℤ` is primitive (`Finset.univ.gcd k = 1`), there exists an integer
lattice vector `w ∈ ℤ^{d + 1}` with `⟪w, zLatticeVec k⟫_ℝ = 1`. -/
theorem exists_zLattice_inner_eq_one_of_primitive {d : ℕ} {k : Fin (d + 1) → ℤ}
    (hgcd : Finset.univ.gcd k = (1 : ℤ)) :
    ∃ w ∈ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ⟪w, zLatticeVec k⟫_ℝ = 1 := by
  let I : Ideal ℤ := Ideal.span (Set.range k)
  let g : ℤ := Submodule.IsPrincipal.generator I
  have hg_dvd : ∀ i : Fin (d + 1), g ∣ k i := by
    intro i
    have hmem : k i ∈ Ideal.span ({g} : Set ℤ) := by
      rw [Ideal.span_singleton_generator]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mp hmem
  have hg_one : g ∣ (1 : ℤ) := by
    rw [← hgcd]
    exact Finset.dvd_gcd_iff.mpr fun i _ ↦ hg_dvd i
  have hone_mem : (1 : ℤ) ∈ Ideal.span (Set.range k) := by
    change (1 : ℤ) ∈ I
    rw [← Ideal.span_singleton_generator I,
      Ideal.span_singleton_eq_top.mpr (isUnit_of_dvd_one hg_one)]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hone_mem
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hc
  refine ⟨zLatticeVec fun i ↦ c i, ⟨fun i ↦ c i, rfl⟩, ?_⟩
  rw [PiLp.inner_apply]
  have hsum : (∑ i : Fin (d + 1), (c i : ℝ) * (k i : ℝ)) = ((∑ i, c i * k i : ℤ) : ℝ) := by
    push_cast
    rfl
  simp only [RCLike.inner_apply, conj_trivial, zLatticeVec_apply, mul_comm (k _ : ℝ)]
  rw [hsum, hc, Int.cast_one]

/-- Geometric method for `thm:normal-vector`: if `u` is a unit vector orthogonal to `v`, the
orthogonal projection of `ℤ^{d + 1}` onto `ℝ ∙ u` lies in `(1 / B_f) ℤ u` with `B_f > 0`, and
`B = m₀ * B_f` for `m₀ : ℤ`, then `B • u ∈ ℤ^{d + 1}`. -/
theorem geometric_normal_mem_zLattice {d : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin (d + 1))} {u : EuclideanSpace ℝ (Fin (d + 1))}
    (_hu_norm : ‖u‖ = 1) (_hu_orth : ∀ j, ⟪v j, u⟫_ℝ = 0)
    {B_f B : ℝ} (hBf : 0 < B_f)
    (hproj : ∀ w ∈ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ∃ m : ℤ, ⟪w, u⟫_ℝ = (m : ℝ) / B_f)
    {m₀ : ℤ} (hB : B = (m₀ : ℝ) * B_f) :
    B • u ∈ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  classical
  have hcoord : ∀ i : Fin (d + 1), ∃ m : ℤ, u i = (m : ℝ) / B_f := by
    intro i
    obtain ⟨m, hm⟩ := hproj _ ⟨Pi.single i 1, zLatticeVec_single_one i⟩
    have hinner : ⟪(EuclideanSpace.single i (1 : ℝ)), u⟫_ℝ = u i := by
      simp only [PiLp.inner_apply, PiLp.single_apply, RCLike.inner_apply, conj_trivial]
      simp
    exact ⟨m, hinner ▸ hm⟩
  choose m hm using hcoord
  refine ⟨fun i ↦ m₀ * m i, ?_⟩
  ext i
  simp only [zLatticeVec_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_mul, hB, hm i]
  field_simp [hBf.ne']

end GeometricNormal

/-! ### 3. Linear transformation `A^{-\top}` lemmas (`sec:applying-A`) -/

section InvAdjoint

/-- The inverse adjoint `A^{-\top} = (A^{-1})^\top` of an invertible linear endomorphism `A` on a
finite-dimensional real inner product space. -/
noncomputable def invAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint A.symm.toLinearMap) (LinearMap.adjoint A.toLinearMap)
    (by rw [← LinearMap.adjoint_comp]; ext x; simp)
    (by rw [← LinearMap.adjoint_comp]; ext x; simp)

/-- Definitional unfolding of `invAdjoint`. -/
theorem invAdjoint_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] E) :
    (invAdjoint A : E →ₗ[ℝ] E) = LinearMap.adjoint A.symm.toLinearMap :=
  rfl

@[simp]
theorem invAdjoint_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] E) (x : E) :
    invAdjoint A x = LinearMap.adjoint A.symm.toLinearMap x :=
  rfl

/-- `⟪A^{-\top} v, A u⟫_ℝ = ⟪v, u⟫_ℝ`. -/
theorem inner_invAdjoint_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] E) (u v : E) :
    ⟪invAdjoint A v, A u⟫_ℝ = ⟪v, u⟫_ℝ := by
  rw [invAdjoint_apply, LinearMap.adjoint_inner_left]
  simp

/-- If `u` and `v` are orthogonal, then `A^{-\top} v` is orthogonal to `A u`. -/
theorem inner_invAdjoint_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] E) {u v : E} (huv : ⟪u, v⟫_ℝ = 0) :
    ⟪invAdjoint A v, A u⟫_ℝ = 0 := by
  rw [inner_invAdjoint_apply, real_inner_comm, huv]

private theorem linOfCols_comp_left {d m k : ℕ} (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin k)) (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    linOfCols (T ∘ v) = T ∘ₗ linOfCols v := by
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro j
  rw [OrthonormalBasis.coe_toBasis, linOfCols_basisFun, Function.comp_apply,
    LinearMap.comp_apply, linOfCols_basisFun]

private theorem linOfCols_cons_comp_left {d : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u : EuclideanSpace ℝ (Fin (d + 1))) (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    linOfCols (Fin.cons (T u) (T ∘ v)) = T ∘ₗ linOfCols (Fin.cons u v) := by
  have hfun : Fin.cons (T u) (T ∘ v) = T ∘ Fin.cons u v := by
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> rfl
  rw [hfun, linOfCols_comp_left]

private theorem normDet_eq_abs_det_toMatrix_orthonormal {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (e : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (horth : ∀ j : Fin d, ⟪e 0, T (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ = 0) :
    T.normDet =
      |((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis e.toBasis T).submatrix
        Fin.succ id).det| := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let p : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    Submodule.span ℝ (Set.range fun i : Fin d ↦ e i.succ)
  let vp : Fin d → p := fun i ↦ ⟨e i.succ, Submodule.subset_span ⟨i, rfl⟩⟩
  have hvp_on : Orthonormal ℝ vp := e.orthonormal.comp Fin.succ (Fin.succ_injective d)
  have hvp_sp : ⊤ ≤ Submodule.span ℝ (Set.range vp) := by
    rintro ⟨y, hy⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun] at hy ⊢
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, Subtype.ext (by simp [vp])⟩
  let bp : OrthonormalBasis (Fin d) ℝ p := OrthonormalBasis.mk hvp_on hvp_sp
  have hmem_p : ∀ x : EuclideanSpace ℝ (Fin d), T x ∈ p := by
    intro x
    rw [← e.sum_repr (T x), Fin.sum_univ_succ]
    have h0 : e.repr (T x) 0 = 0 := by
      rw [e.repr_apply_apply, ← b.sum_repr x, map_sum, inner_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, inner_smul_right, horth j, mul_zero]
    rw [h0, zero_smul, zero_add]
    exact Submodule.sum_mem p fun i _ ↦ Submodule.smul_mem p _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← T.normDet_codRestrict hmem_p,
    (T.codRestrict p hmem_p).normDet_eq_norm_det_toMatrix b bp, Real.norm_eq_abs]
  congr 2
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.submatrix_apply, id_eq, LinearMap.toMatrix_apply]
  change (bp.repr ((T.codRestrict p hmem_p) (b.toBasis j))).ofLp i =
    (e.repr (T (b.toBasis j))).ofLp i.succ
  rw [bp.repr_apply_apply, e.repr_apply_apply]
  have hbp : (bp i : EuclideanSpace ℝ (Fin (d + 1))) = e i.succ := by
    simp [bp, OrthonormalBasis.coe_mk, vp]
  rw [Submodule.coe_inner, hbp]
  rfl

/-- If `|det A| = 1`, `h` is orthogonal to `v₁, …, v_d`, and `‖h‖ = Vol_d(Q)`, then `A^{-\top} h`
is orthogonal to `A v₁, …, A v_d` and `‖A^{-\top} h‖ = Vol_d(A(Q))`. -/
theorem norm_invAdjoint_eq_hausdorffMeasure_image_parallelepiped {d : ℕ}
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin d → EuclideanSpace ℝ (Fin (d + 1))) (h : EuclideanSpace ℝ (Fin (d + 1)))
    (hdet : |LinearMap.det A.toLinearMap| = 1)
    (horth : ∀ j : Fin d, ⟪h, v j⟫_ℝ = 0)
    (hnorm : ‖h‖ = (μHE[d] (parallelepiped v)).toReal) :
    (∀ j : Fin d, ⟪invAdjoint A h, A (v j)⟫_ℝ = 0) ∧
      ‖invAdjoint A h‖ = (μHE[d] (parallelepiped (A ∘ v))).toReal := by
  refine ⟨fun j ↦ inner_invAdjoint_apply_eq_zero A (by rw [real_inner_comm]; exact horth j), ?_⟩
  rw [hausdorffMeasure_parallelepiped_eq_normDet] at hnorm ⊢
  by_cases hh : h = 0
  · subst hh
    simp only [map_zero, norm_zero] at hnorm ⊢
    have hnot_lin : ¬ LinearIndependent ℝ v := by
      rw [← injective_linOfCols_iff, ← LinearMap.ker_eq_bot, ← ne_eq,
        ← (linOfCols v).normDet_eq_zero_iff_ker_ne_bot]
      exact hnorm.symm
    symm
    rw [(linOfCols (A ∘ v)).normDet_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot,
      injective_linOfCols_iff]
    exact fun hlin ↦ hnot_lin (hlin.of_comp A.toLinearMap)
  · set h' := invAdjoint A h
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hh'_pos : 0 < ‖h'‖ :=
      norm_pos_iff.mpr fun h0 ↦ hh ((invAdjoint A).injective (by simpa [h'] using h0))
    set n' : EuclideanSpace ℝ (Fin (d + 1)) := ‖h'‖⁻¹ • h'
    have hn'_norm : ‖n'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh'_pos),
        inv_mul_cancel₀ hh'_pos.ne']
    have hn'_orth : ∀ j : Fin d, ⟪n', A (v j)⟫_ℝ = 0 := fun j ↦ by
      rw [inner_smul_left, RCLike.conj_to_real,
        inner_invAdjoint_apply_eq_zero A (by rw [real_inner_comm]; exact horth j), mul_zero]
    have hAh_inner : ⟪n', A h⟫_ℝ = ‖h‖ ^ 2 / ‖h'‖ := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_invAdjoint_apply,
        real_inner_self_eq_norm_sq, div_eq_inv_mul]
    have hvol_lhs : |(linOfCols (Fin.cons (A h) (A ∘ v))).det| = ‖h‖ ^ 2 := by
      change |LinearMap.det (linOfCols (Fin.cons (A.toLinearMap h) (A.toLinearMap ∘ v)))| = ‖h‖ ^ 2
      rw [linOfCols_cons_comp_left, LinearMap.det_comp, abs_mul, hdet, one_mul,
        ← LinearMap.normDet_eq_abs_det]
      have hsq : (linOfCols (Fin.cons h v)).normDet ^ 2 = (‖h‖ ^ 2) ^ 2 := by
        rw [normDet_linOfCols_sq_eq_det_gram, det_gram_cons_orth h v horth,
          ← normDet_linOfCols_sq_eq_det_gram, ← hnorm]
        ring
      nlinarith [(linOfCols (Fin.cons h v)).normDet_nonneg, sq_nonneg ‖h‖]
    let u₀ : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := Fin.cons n' 0
    have hu₀_orth : Orthonormal ℝ (({0} : Set (Fin (d + 1))).domRestrict u₀) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simp [u₀, hn'_norm]
    obtain ⟨e, he0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace_fin.trans (Fintype.card_fin (d + 1)).symm) hu₀_orth
    have he_zero : e 0 = n' := he0 0 (Set.mem_singleton 0)
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis e.toBasis
      (linOfCols (Fin.cons (A h) (A ∘ v)))
    have hM00 : M 0 0 = ‖h‖ ^ 2 / ‖h'‖ := by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, linOfCols_basisFun,
        Fin.cons_zero, show e.toBasis.repr (A h) 0 = (e.repr (A h)).ofLp 0 from rfl,
        e.repr_apply_apply, he_zero, hAh_inner]
    have hM0j : ∀ j : Fin d, M 0 j.succ = 0 := fun j ↦ by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, linOfCols_basisFun,
        Fin.cons_succ, Function.comp_apply,
        show e.toBasis.repr (A (v j)) 0 = (e.repr (A (v j))).ofLp 0 from rfl,
        e.repr_apply_apply, he_zero, hn'_orth j]
    have hsub_norm : |(M.submatrix Fin.succ Fin.succ).det| = (linOfCols (A ∘ v)).normDet := by
      rw [normDet_eq_abs_det_toMatrix_orthonormal (linOfCols (A ∘ v)) e fun j ↦ by
        rw [he_zero, linOfCols_basisFun]; exact hn'_orth j]
      congr 2
      ext i j
      dsimp only [M]
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, linOfCols_basisFun,
        OrthonormalBasis.coe_toBasis, linOfCols_basisFun, Fin.cons_succ, Function.comp_apply]
    have hvol_rhs : |(linOfCols (Fin.cons (A h) (A ∘ v))).det| =
        (‖h‖ ^ 2 / ‖h'‖) * (linOfCols (A ∘ v)).normDet := by
      rw [← LinearMap.normDet_eq_abs_det,
        (linOfCols (Fin.cons (A h) (A ∘ v))).normDet_eq_norm_det_toMatrix
          (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) e, Real.norm_eq_abs,
        Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
      simp [hM00, hM0j, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hh_pos) hh'_pos), hsub_norm]
    have heq : (‖h‖ ^ 2 / ‖h'‖) * (linOfCols (A ∘ v)).normDet = ‖h‖ ^ 2 :=
      hvol_rhs.symm.trans hvol_lhs
    have hdiv : (linOfCols (A ∘ v)).normDet / ‖h'‖ = 1 :=
      mul_left_cancel₀ (sq_pos_of_pos hh_pos).ne'
        (by linear_combination heq)
    exact ((div_eq_one_iff_eq hh'_pos.ne').mp hdiv).symm

end InvAdjoint

/-! ### 4. Sublattice `ℤ`-basis for a facet (`eq:induction-ineq`) -/

section FacetSublattice

private lemma discreteTopology_zLattice (d : ℕ) :
    DiscreteTopology (zLattice d).toIntSubmodule := by
  refine discreteTopology_iff_isOpen_singleton_zero.mpr ⟨Metric.ball 0 1, Metric.isOpen_ball, ?_⟩
  ext x
  simp only [Set.mem_preimage, mem_ball_zero_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ Subtype.ext ?_, fun hx ↦ by simp [hx]⟩
  obtain ⟨k, hk⟩ := x.2
  ext i
  have hle : |(k i : ℝ)| ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
    have hi := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin d)) i
    nth_rw 1 [← hk] at hi
    rwa [zLatticeVec_apply, Real.norm_eq_abs] at hi
  have hki0 : k i = 0 := by
    have hlt : |(k i : ℝ)| < 1 := lt_of_le_of_lt hle hx
    rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
  have hxi : (x : EuclideanSpace ℝ (Fin d)) i = (k i : ℝ) :=
    congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hk.symm
  simp [hxi, hki0]

private lemma image_extremePoints_of_injective {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (f : E₁ →ᵃ[ℝ] E₂) (hf : Function.Injective f) (s : Set E₁) :
    (f '' s).extremePoints ℝ = f '' (s.extremePoints ℝ) := by
  ext y
  simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx, hxy⟩, h⟩
    refine ⟨x, ⟨hx, fun {a} ha {b} hb hs ↦ ?_⟩, hxy⟩
    have hs' : y ∈ openSegment ℝ (f a) (f b) := by
      rw [← hxy, ← image_openSegment ℝ f a b]
      exact ⟨x, hs, rfl⟩
    exact hf ((h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hs').trans hxy.symm)
  · rintro ⟨x, ⟨hx, h⟩, hxy⟩
    refine ⟨⟨x, hx, hxy⟩, fun {y₁} ⟨a, ha, hfa⟩ {y₂} ⟨b, hb, hfb⟩ hs ↦ ?_⟩
    have hs' : x ∈ openSegment ℝ a b := by
      have hy : f x ∈ openSegment ℝ (f a) (f b) := by rwa [hxy, hfa, hfb]
      rw [← image_openSegment ℝ f a b] at hy
      obtain ⟨z, hz, hfz⟩ := hy
      exact hf hfz ▸ hz
    rw [← hfa, ← hxy, h ha hb hs']

private lemma hausdorffMeasure_vadd_linOfCols_image {d m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (w : Fin d → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    (μHE[d] (x +ᵥ (linOfCols w '' S))).toReal =
      (μHE[d] (parallelepiped w)).toReal * volume.real S := by
  have h1 : μHE[d] (x +ᵥ (linOfCols w '' S)) = μHE[d] (linOfCols w '' S) :=
    (isometry_add_left x).euclideanHausdorffMeasure_image _
  have h2 := (linOfCols w).euclideanHausdorffMeasure_image_eq_normDet_mul_volume S
  rw [finrank_euclideanSpace_fin] at h2
  rw [h1, h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (linOfCols w).normDet_nonneg,
    hausdorffMeasure_parallelepiped_eq_normDet]
  rfl

/-- Sublattice `ℤ`-basis transport for a facet `F` of a `(d + 1)`-dimensional lattice polytope
`P`: produces a lattice basepoint `x₀ ∈ F ∩ ℤ^{d + 1}` and a linearly independent `ℤ`-basis `b`
of `(vectorSpan ℝ F) ⊓ (zLattice (d + 1)).toIntSubmodule` such that pulling back `F - x₀` along
`Φ : e_j ↦ b j` yields a `d`-dimensional lattice polytope `F_tilde` with the same vertex count
and `(μHE[d] (A '' F)).toReal / (μHE[d] (parallelepiped (A ∘ b))).toReal = volume.real F_tilde`. -/
theorem exists_facet_sublattice_basis {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hP : IsLatticePolytope P) (hdim : affineDim P = d + 1)
    {F : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hF : F ∈ facetsFinset hP.isPolytope) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) (b : Fin d → EuclideanSpace ℝ (Fin (d + 1))),
      x₀ ∈ F ∩ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      LinearIndependent ℝ b ∧
      (∀ j : Fin d, b j ∈ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1))))) ∧
      Submodule.span ℝ (Set.range b) = vectorSpan ℝ F ∧
      (∀ y ∈ F ∩ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ∃ c : Fin d → ℤ, y - x₀ = ∑ j, (c j : ℝ) • b j) ∧
      let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := linOfCols b
      let F_tilde : Set (EuclideanSpace ℝ (Fin d)) := Φ ⁻¹' ((fun y ↦ y - x₀) '' F)
      IsLatticePolytope F_tilde ∧
      affineDim F_tilde = d ∧
      vertexCount F_tilde = vertexCount F ∧
      (μHE[d] F).toReal = (μHE[d] (parallelepiped b)).toReal * volume.real F_tilde ∧
      (∀ A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
        (μHE[d] (A '' F)).toReal / (μHE[d] (parallelepiped (A ∘ b))).toReal =
          volume.real F_tilde) := by
  classical
  have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP.isPolytope).mp hF
  have hF_ne : F.Nonempty := hF_fac.2.1
  have hF_dim : affineDim F = d := by
    have := IsFacet.affineDim_add_one hF_fac
    omega
  have hF_lat : IsLatticePolytope F := hP.of_isFace hF_fac.1
  have hv_pos : 0 < vertexCount F := vertexCount_pos_of_nonempty hF_lat.isPolytope hF_ne
  obtain ⟨x₀, hx₀_ext⟩ := Set.nonempty_of_ncard_ne_zero hv_pos.ne'
  have hx₀_mem : x₀ ∈ F := extremePoints_subset hx₀_ext
  have hx₀_z : x₀ ∈ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hF_lat.extremePoints_subset hx₀_ext
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := vectorSpan ℝ F
  have hV_finrank : Module.finrank ℝ V = d := (affineDim_def F).symm.trans hF_dim
  let L₀ : Submodule ℤ V :=
    (zLattice (d + 1)).toIntSubmodule.comap (V.subtype.restrictScalars ℤ)
  have : DiscreteTopology (zLattice (d + 1)).toIntSubmodule := discreteTopology_zLattice (d + 1)
  have : DiscreteTopology L₀ :=
    ZLattice.comap_discreteTopology ℝ (zLattice (d + 1)).toIntSubmodule
      V.subtype.continuous_of_finiteDimensional Subtype.coe_injective
  have hL₀_span_top : Submodule.span ℝ (L₀ : Set V) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := V.subtype) Subtype.coe_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (Submodule.span_le.mpr fun y ⟨u, _, huy⟩ ↦ huy ▸ u.2) ?_
    have hV_hull : vectorSpan ℝ F = vectorSpan ℝ (F.extremePoints ℝ) := by
      conv_lhs => rw [hF_lat.isPolytope.convexHull_extremePoints]
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    have hV_eq : vectorSpan ℝ F = Submodule.span ℝ ((fun v ↦ v - x₀) '' F.extremePoints ℝ) := by
      rw [hV_hull, vectorSpan_eq_span_vsub_set_right ℝ hx₀_ext]
      rfl
    change vectorSpan ℝ F ≤ Submodule.span ℝ (⇑V.subtype '' ↑L₀)
    rw [hV_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨v, hv_ext, rfl⟩
    have hvx₀_V : v - x₀ ∈ V := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (extremePoints_subset hv_ext) hx₀_mem
    exact ⟨⟨v - x₀, hvx₀_V⟩, sub_mem (hF_lat.extremePoints_subset hv_ext) hx₀_z, rfl⟩
  have : IsZLattice ℝ L₀ := ⟨hL₀_span_top⟩
  have : Module.Free ℤ L₀ := ZLattice.module_free ℝ L₀
  have hcard_L₀ : Fintype.card (Module.Free.ChooseBasisIndex ℤ L₀) = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L₀, hV_finrank]
  let bL : Basis (Fin d) ℤ L₀ :=
    (Module.Free.chooseBasis ℤ L₀).reindex (Fintype.equivFinOfCardEq hcard_L₀)
  let b : Fin d → EuclideanSpace ℝ (Fin (d + 1)) := fun j ↦ (bL j : EuclideanSpace ℝ (Fin (d + 1)))
  have hb_lin : LinearIndependent ℝ b := by
    have hli := (bL.ofZLatticeBasis ℝ).linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    exact hli c (by simpa [b, Basis.ofZLatticeBasis_apply] using hc)
  have hb_span : Submodule.span ℝ (Set.range b) = vectorSpan ℝ F := by
    have h1 := congrArg (Submodule.map V.subtype) (bL.ofZLatticeBasis ℝ).span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
    convert h1 using 2
    ext x
    simp [b]
  have hb_int : ∀ y ∈ F ∩ (zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ∃ c : Fin d → ℤ, y - x₀ = ∑ j, (c j : ℝ) • b j := by
    rintro y ⟨hyF, hyz⟩
    have hyx₀_V : y - x₀ ∈ V := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyF hx₀_mem
    let u : L₀ := ⟨⟨y - x₀, hyx₀_V⟩, sub_mem hyz hx₀_z⟩
    have h1 := congrArg (fun w : L₀ ↦ ((w : V) : EuclideanSpace ℝ (Fin (d + 1)))) (bL.sum_repr u)
    simp only [Submodule.coe_sum] at h1
    refine ⟨fun j ↦ bL.repr u j, h1.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
    change (bL.repr u j) • b j = (bL.repr u j : ℝ) • b j
    rw [Int.cast_smul_eq_zsmul ℝ]
  refine ⟨x₀, b, ⟨hx₀_mem, hx₀_z⟩, hb_lin, fun j ↦ (bL j).2, hb_span, hb_int, ?_⟩
  dsimp only
  let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := linOfCols b
  let F_tilde : Set (EuclideanSpace ℝ (Fin d)) := Φ ⁻¹' ((fun y ↦ y - x₀) '' F)
  have hΦ_inj : Function.Injective Φ := (injective_linOfCols_iff b).mpr hb_lin
  have hΦ_range : LinearMap.range Φ = V := by
    change LinearMap.range Φ = vectorSpan ℝ F
    rw [← hb_span]
    ext y
    rw [LinearMap.mem_range, Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm z, ?_⟩,
      fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, ?_⟩⟩
    · rw [Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm z) (fun i a ↦ a • b i)
        (fun _ ↦ zero_smul ℝ _)]
      simpa [Φ, linOfCols_apply] using hz
    · rw [Finsupp.sum_fintype c (fun i a ↦ a • b i) (fun _ ↦ zero_smul ℝ _)] at hc
      simpa [Φ, linOfCols_apply] using hc
  let F₀ : Set (EuclideanSpace ℝ (Fin (d + 1))) := (fun y ↦ y - x₀) '' F
  have hF₀_sub : F₀ ⊆ V := by
    rintro _ ⟨y, hyF, rfl⟩
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyF hx₀_mem
  have hΦ_img : Φ '' F_tilde = F₀ := by
    rw [Set.image_preimage_eq_inter_range, ← LinearMap.coe_range, hΦ_range, Set.inter_eq_left]
    exact hF₀_sub
  have hF_eq_vadd : F = x₀ +ᵥ (Φ '' F_tilde) := by
    rw [hΦ_img]
    ext y
    simp only [F₀, Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
    refine ⟨fun hy ↦ ⟨y - x₀, ⟨y, hy, rfl⟩, by abel⟩, ?_⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, hyz⟩
    have hzy : z = y := by simpa [add_sub_cancel] using hyz
    rwa [← hzy]
  let ψ_lin : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] V :=
    (LinearEquiv.ofInjective Φ hΦ_inj).trans (LinearEquiv.ofEq (LinearMap.range Φ) V hΦ_range)
  let F_V : Set V := V.subtype ⁻¹' F₀
  have hFV_img : V.subtype '' F_V = F₀ := by
    rw [Set.image_preimage_eq_inter_range, Submodule.coe_subtype, Subtype.range_coe,
      Set.inter_eq_left]
    exact hF₀_sub
  have hψ_F_tilde : ψ_lin '' F_tilde = F_V := by
    ext ⟨y, hy⟩
    simp only [F_tilde, F_V, F₀, Set.mem_image, Set.mem_preimage, Submodule.coe_subtype]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hyF₀ ↦ ?_⟩
    · have hy_eq : Φ z = y := congrArg Subtype.val hzy
      change Φ z ∈ F₀ at hz
      rwa [hy_eq] at hz
    · obtain ⟨z, hz⟩ := hΦ_range.ge hy
      exact ⟨z, by rwa [hz], Subtype.ext hz⟩
  let τ : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    AffineEquiv.vaddConst ℝ (-x₀)
  have hF₀_eq_τ : F₀ = τ '' F := by
    ext y
    simp [F₀, τ, vadd_eq_add, sub_eq_add_neg, add_comm]
  have hF_tilde_poly : IsPolytope F_tilde := by
    obtain ⟨S, hS⟩ := hF_lat.isPolytope
    let S₀ : Finset (EuclideanSpace ℝ (Fin (d + 1))) := S.image (fun y ↦ y - x₀)
    have hS₀_hull : convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin (d + 1)))) = F₀ := by
      have hS₀_img :
          (S₀ : Set (EuclideanSpace ℝ (Fin (d + 1)))) = τ.toAffineMap '' (S : Set _) := by
        ext y
        simp [S₀, τ, vadd_eq_add, sub_eq_add_neg, add_comm]
      rw [hS₀_img, ← τ.toAffineMap.image_convexHull, hS, hF₀_eq_τ]
      rfl
    let S_V : Finset V := S₀.preimage V.subtype Subtype.coe_injective.injOn
    have hSV_img : V.subtype '' (S_V : Set V) = (S₀ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      ext y
      simp only [S_V, Finset.coe_preimage, Set.mem_image, Set.mem_preimage, Finset.mem_coe,
        Submodule.coe_subtype]
      refine ⟨fun ⟨p, hp, hpy⟩ ↦ hpy ▸ hp, fun hyS₀ ↦ ?_⟩
      have hyF₀ : y ∈ F₀ := hS₀_hull ▸ subset_convexHull ℝ
        (S₀ : Set (EuclideanSpace ℝ (Fin (d + 1)))) (Finset.mem_coe.mpr hyS₀)
      exact ⟨⟨y, hF₀_sub hyF₀⟩, hyS₀, rfl⟩
    refine ⟨S_V.image ψ_lin.symm, ?_⟩
    have hconv_V : convexHull ℝ (S_V : Set V) = F_V := by
      apply Set.image_injective.mpr Subtype.coe_injective
      change V.subtype '' convexHull ℝ (S_V : Set V) = V.subtype '' F_V
      rw [hFV_img, ← hS₀_hull, ← hSV_img]
      exact V.subtype.image_convexHull (S_V : Set V)
    rw [Finset.coe_image]
    change convexHull ℝ (ψ_lin.symm.toLinearMap '' (S_V : Set V)) = F_tilde
    rw [← LinearMap.image_convexHull, hconv_V, ← hψ_F_tilde]
    ext z
    simp
  have hF_tilde_lat : IsLatticePolytope F_tilde := by
    refine ⟨hF_tilde_poly, fun z hz ↦ ?_⟩
    have hz_V : ψ_lin z ∈ F_V.extremePoints ℝ := by
      rw [← hψ_F_tilde]
      change ψ_lin.toAffineMap z ∈ (ψ_lin.toAffineMap '' F_tilde).extremePoints ℝ
      rw [image_extremePoints_of_injective ψ_lin.toAffineMap ψ_lin.injective]
      exact ⟨z, hz, rfl⟩
    have hz_F₀ : Φ z ∈ F₀.extremePoints ℝ := by
      rw [← hFV_img]
      change V.subtype.toAffineMap (ψ_lin z) ∈ (V.subtype.toAffineMap '' F_V).extremePoints ℝ
      rw [image_extremePoints_of_injective V.subtype.toAffineMap Subtype.coe_injective]
      exact ⟨ψ_lin z, hz_V, rfl⟩
    have hz_F : x₀ + Φ z ∈ F.extremePoints ℝ := by
      have hF_img : F = τ.symm '' F₀ := by
        rw [hF₀_eq_τ, ← Set.image_comp]
        ext y
        simp
      rw [hF_img]
      change x₀ + Φ z ∈ (τ.symm.toAffineMap '' F₀).extremePoints ℝ
      rw [image_extremePoints_of_injective τ.symm.toAffineMap τ.symm.injective]
      exact ⟨Φ z, hz_F₀, by simp [τ, add_comm]⟩
    obtain ⟨c, hc⟩ :=
      hb_int (x₀ + Φ z) ⟨extremePoints_subset hz_F, hF_lat.extremePoints_subset hz_F⟩
    have hΦ_eq : Φ z = Φ (zLatticeVec c) := by
      have h1 : ∑ j, z j • b j = ∑ j, (c j : ℝ) • b j := by
        simpa [Φ, linOfCols_apply, add_sub_cancel_left] using hc
      dsimp only [Φ]
      rw [linOfCols_apply, linOfCols_apply]
      simpa using h1
    exact ⟨c, (hΦ_inj hΦ_eq).symm⟩
  have hF_tilde_dim : affineDim F_tilde = d := by
    have hmap_span : Submodule.map V.subtype (vectorSpan ℝ F_V) = vectorSpan ℝ F₀ := by
      rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
      congr 1
      ext w
      simp only [Set.mem_image, Set.mem_vsub, Submodule.coe_subtype, F_V, Set.mem_preimage]
      refine ⟨fun ⟨_, ⟨a, ha, b', hb', h1⟩, h2⟩ ↦ ⟨(a : EuclideanSpace ℝ (Fin (d + 1))), ha,
          (b' : EuclideanSpace ℝ (Fin (d + 1))), hb', by rw [← h2, ← h1]; rfl⟩,
        fun ⟨a, ha, b', hb', h1⟩ ↦ ⟨(⟨a, hF₀_sub ha⟩ : V) -ᵥ (⟨b', hF₀_sub hb'⟩ : V),
          ⟨⟨a, hF₀_sub ha⟩, ha, ⟨b', hF₀_sub hb'⟩, hb', rfl⟩, h1⟩⟩
    have hfr_eq : Module.finrank ℝ (vectorSpan ℝ F_V) = Module.finrank ℝ (vectorSpan ℝ F₀) := by
      rw [← hmap_span]
      exact ((vectorSpan ℝ F_V).equivMapOfInjective V.subtype Subtype.coe_injective).finrank_eq
    have h1 : affineDim F_tilde = affineDim F_V := by
      rw [← hψ_F_tilde]
      exact (affineDim_image_affineEquiv ψ_lin.toAffineEquiv F_tilde).symm
    have h2 : affineDim F_V = affineDim F₀ := by
      rw [affineDim_def, affineDim_def, hfr_eq]
    rw [h1, h2, hF₀_eq_τ, affineDim_image_affineEquiv, hF_dim]
  have hF_tilde_vert : vertexCount F_tilde = vertexCount F := by
    have hv2 : vertexCount F_V = vertexCount F₀ := by
      rw [← hFV_img, vertexCount_def, vertexCount_def]
      have hsub : (⇑V.subtype '' F_V) = (V.subtype.toAffineMap '' F_V) := rfl
      have hnc : (V.subtype.toAffineMap '' extremePoints ℝ F_V).ncard =
          (extremePoints ℝ F_V).ncard :=
        Set.ncard_image_of_injective _
          (Subtype.coe_injective : Function.Injective V.subtype.toAffineMap)
      rw [hsub, image_extremePoints_of_injective V.subtype.toAffineMap Subtype.coe_injective, hnc]
    have hv3 : vertexCount F_tilde = vertexCount F_V := by
      rw [← hψ_F_tilde]
      exact (vertexCount_image_affineEquiv ψ_lin.toAffineEquiv F_tilde).symm
    rw [hv3, hv2, hF₀_eq_τ, vertexCount_image_affineEquiv]
  have hvol_eq :
      (μHE[d] F).toReal = (μHE[d] (parallelepiped b)).toReal * volume.real F_tilde := by
    rw [hF_eq_vadd, hausdorffMeasure_vadd_linOfCols_image]
  refine ⟨hF_tilde_lat, hF_tilde_dim, hF_tilde_vert, hvol_eq, fun A ↦ ?_⟩
  have hcomp : linOfCols (A ∘ b) = A.toLinearMap ∘ₗ Φ :=
    linOfCols_comp_left A.toLinearMap b
  have hAF_eq : A '' F = A x₀ +ᵥ (linOfCols (A ∘ b) '' F_tilde) := by
    rw [hF_eq_vadd, hcomp]
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply]
    refine ⟨fun ⟨_, ⟨_, ⟨z, hz, h1⟩, h2⟩, h3⟩ ↦ ⟨A (Φ z), ⟨z, hz, rfl⟩, ?_⟩,
      fun ⟨_, ⟨z, hz, h1⟩, h2⟩ ↦ ⟨x₀ + Φ z, ⟨Φ z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩⟩
    · rw [← h3, ← h2, ← h1, map_add]
    · rw [← h2, ← h1, map_add]
  have hAb_pos : 0 < (μHE[d] (parallelepiped (A ∘ b))).toReal := by
    rw [← norm_cofactorNormal_eq_hausdorffMeasure_parallelepiped]
    exact norm_pos_iff.mpr (cofactorNormal_ne_zero_of_linearIndependent
      (hb_lin.map' A.toLinearMap (LinearEquiv.ker A)))
  rw [hAF_eq, hausdorffMeasure_vadd_linOfCols_image, mul_div_cancel_left₀ _ hAb_pos.ne']

end FacetSublattice

end Papers.arxiv_2606_30856
