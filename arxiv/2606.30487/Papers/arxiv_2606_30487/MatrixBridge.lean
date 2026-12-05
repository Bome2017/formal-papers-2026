module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import Mathlib.Analysis.InnerProductSpace.Positive

import PaperLib.Analysis.ODE.OperatorRiccati
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Euclidean-Matrix Operator Bridge and Extremal Spectral Bounds

Continuous linear operator bridge between finite real matrices `Matrix (Fin m) (Fin n) ℝ` and
Euclidean spaces `EuclideanSpace ℝ (Fin n)`, together with Loewner positivity equivalences,
variational smallest and largest Rayleigh eigenvalues `Matrix.minEigenvalue` and `maxEigenvalue`,
operator-norm identifications, and positive-definite inverse spectral formulas.

## Main declarations

* `matCLM`, `matCLM_def`, `matCLMEquiv`: continuous linear map and equivalence induced by finite
  real matrices on `EuclideanSpace ℝ (Fin _)`.
* `isSymm_iff_isSelfAdjoint_matCLM`, `posSemidef_iff_isPositive_matCLM`,
  `posSemidef_iff_nonneg_matCLM`, `posSemidef_transpose_mul_self`,
  `posDef_iff_posSemidef_and_isUnit`: symmetry, Loewner positivity, congruence, and definiteness
  bridges between matrices and Euclidean operators.
* `maxEigenvalue`, `maxEigenvalue_def`, `minEigenvalue_mul_norm_sq_le_inner`,
  `inner_le_maxEigenvalue_mul_norm_sq`, `opNorm_matCLM_eq_maxEigenvalue`,
  `norm_matCLM_apply_le_maxEigenvalue_mul_norm`, `abs_inner_matCLM_le_maxEigenvalue`,
  `maxEigenvalue_inv_of_posDef`, `minEigenvalue_inv_of_posDef`: variational largest Rayleigh
  eigenvalue, Rayleigh sandwiches, operator-norm and bilinear bounds, and inverse spectra.

## Source correspondence

Supports the matrix-operator and eigenvalue-bound machinery across Sections II–III of
Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section MatrixBridge

/-- Continuous linear operator on Euclidean $L^2$ spaces induced by a real $m \times n$ matrix. -/
noncomputable def matCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Definitional unfolding of `matCLM`. -/
theorem matCLM_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := rfl

/-- Coordinate action of `matCLM` via `WithLp.ofLp` and matrix-vector multiplication. -/
@[simp, grind =]
theorem matCLM_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matCLM M x).ofLp = M *ᵥ x.ofLp := rfl

/-- Action of `matCLM` wrapped in `WithLp.toLp 2`. -/
theorem matCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

private lemma matCLM_eq_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matCLM M = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M := by
  ext x i
  simp [Matrix.mulVec, dotProduct]

private lemma norm_sq_eq_dotProduct {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The zero matrix induces the zero continuous linear map. -/
@[simp, grind =]
theorem matCLM_zero {m n : ℕ} :
    matCLM (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext x i
  simp [matCLM_apply]

/-- The identity matrix induces the identity continuous linear map on `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem matCLM_one {n : ℕ} :
    matCLM (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simp [matCLM_apply]

/-- Addition of matrices maps to addition of continuous linear operators. -/
@[simp, grind =]
theorem matCLM_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A + B) = matCLM A + matCLM B := by
  ext x i
  simp [matCLM_apply, Matrix.add_mulVec]

/-- Negation of matrices maps to negation of continuous linear operators. -/
@[simp, grind =]
theorem matCLM_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (-A) = -matCLM A := by
  ext x i
  simp [matCLM_apply, Matrix.neg_mulVec]

/-- Subtraction of matrices maps to subtraction of continuous linear operators. -/
@[simp, grind =]
theorem matCLM_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A - B) = matCLM A - matCLM B := by
  rw [sub_eq_add_neg, matCLM_add, matCLM_neg, sub_eq_add_neg]

/-- Scalar multiplication of matrices maps to scalar multiplication of operators. -/
@[simp, grind =]
theorem matCLM_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (c • A) = c • matCLM A := by
  ext x i
  simp [matCLM_apply, Matrix.smul_mulVec]

/-- Matrix multiplication maps to composition of continuous linear operators. -/
@[simp, grind =]
theorem matCLM_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A * B) = matCLM A ∘L matCLM B := by
  ext x i
  simp [matCLM_apply, Matrix.mulVec_mulVec]

/-- Euclidean inner product with `matCLM M x` on the right equals the coordinate dot product. -/
@[grind =]
theorem inner_matCLM_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪y, matCLM M x⟫_ℝ = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matCLM_ofLp, dotProduct_comm]

/-- Euclidean inner product with `matCLM M x` on the left equals the coordinate dot product. -/
@[grind =]
theorem inner_matCLM_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪matCLM M x, y⟫_ℝ = (M *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by
  rw [real_inner_comm, inner_matCLM_right, dotProduct_comm]

/-- The Hilbert-space adjoint of `matCLM M` is `matCLM Mᵀ`. -/
@[simp, grind =]
theorem matCLM_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (matCLM M).adjoint = matCLM Mᵀ := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_matCLM_left, inner_matCLM_right,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Injectivity of `matCLM` on rectangular real matrices. -/
theorem matCLM_injective {m n : ℕ} :
    Function.Injective (matCLM (m := m) (n := n)) := by
  intro A B hAB
  ext i j
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i)
    (DFunLike.congr_fun hAB (EuclideanSpace.single j 1))
  simpa [EuclideanSpace.single, PiLp.ofLp_single] using h

/-- Equality of `matCLM` operators is equivalent to equality of the underlying matrices. -/
@[simp, grind =]
theorem matCLM_inj {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} :
    matCLM A = matCLM B ↔ A = B :=
  matCLM_injective.eq_iff

/-- Continuity of `matCLM` between finite-dimensional spaces. -/
@[fun_prop]
theorem continuous_matCLM {m n : ℕ} :
    Continuous (matCLM (m := m) (n := n)) := by
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := matCLM
      map_add' := matCLM_add
      map_smul' := matCLM_smul }
  exact L.continuous_of_finiteDimensional

/-- Continuous linear equivalence between square real matrices and bounded linear operators on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matCLMEquiv (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := matCLM
      invFun := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
      left_inv := fun M ↦ by
        rw [matCLM_eq_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm_apply_apply M
      right_inv := fun T ↦ by
        rw [matCLM_eq_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply T
      map_add' := matCLM_add
      map_smul' := matCLM_smul }

@[simp, grind =]
theorem matCLMEquiv_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matCLMEquiv d M = matCLM M := rfl

@[simp, grind =]
theorem matCLM_matCLMEquiv_symm {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    matCLM ((matCLMEquiv d).symm T) = T :=
  (matCLMEquiv d).apply_symm_apply T

/-- Left-inverse operator identity `matCLM M⁻¹ ∘L matCLM M = id` for invertible `M`. -/
theorem matCLM_inv_comp_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    matCLM M⁻¹ ∘L matCLM M = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [← matCLM_mul, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), matCLM_one]

/-- Right-inverse operator identity `matCLM M ∘L matCLM M⁻¹ = id` for invertible `M`. -/
theorem matCLM_comp_inv_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    matCLM M ∘L matCLM M⁻¹ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [← matCLM_mul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM), matCLM_one]

/-- Pointwise left-inverse cancellation for `matCLM M⁻¹`. -/
@[simp]
theorem matCLM_inv_apply_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ (Fin n)) :
    matCLM M⁻¹ (matCLM M x) = x := by
  simpa using DFunLike.congr_fun (matCLM_inv_comp_self hM) x

/-- Pointwise right-inverse cancellation for `matCLM M⁻¹`. -/
@[simp]
theorem matCLM_apply_inv_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ (Fin n)) :
    matCLM M (matCLM M⁻¹ x) = x := by
  simpa using DFunLike.congr_fun (matCLM_comp_inv_self hM) x

/-- Invertibility of `matCLM M` is equivalent to invertibility of the square matrix `M`. -/
theorem isUnit_matCLM_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsUnit (matCLM M) ↔ IsUnit M := by
  rw [matCLM_eq_toEuclideanCLM]
  exact ⟨fun h ↦ by
      simpa using h.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toMulEquiv,
    fun h ↦ h.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toMulEquiv⟩

/-- Matrix symmetry is equivalent to self-adjointness of `matCLM M`. -/
theorem isSymm_iff_isSelfAdjoint_matCLM {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M.IsSymm ↔ IsSelfAdjoint (matCLM M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', matCLM_adjoint, matCLM_inj, Matrix.IsSymm]

/-- Positive semidefiniteness of `M` is equivalent to operator positivity of `matCLM M`. -/
theorem posSemidef_iff_isPositive_matCLM {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M.PosSemidef ↔ (matCLM M).IsPositive := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, ContinuousLinearMap.isPositive_def',
    Matrix.isHermitian_iff_isSymm, isSymm_iff_isSelfAdjoint_matCLM]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h v ↦ ?_⟩
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, inner_matCLM_left,
      dotProduct_comm]
    simpa using h x.ofLp
  · have hv := h (WithLp.toLp 2 v)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, inner_matCLM_left,
      dotProduct_comm] at hv
    simpa using hv

/-- Positive semidefiniteness of `M` is equivalent to `0 ≤ matCLM M` in the Loewner order. -/
theorem posSemidef_iff_nonneg_matCLM {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M.PosSemidef ↔ 0 ≤ matCLM M := by
  rw [posSemidef_iff_isPositive_matCLM, ContinuousLinearMap.nonneg_iff_isPositive]

/-- Congruence preservation of `PosSemidef`: if `M` is positive semidefinite, then `Cᵀ * M * C`
is positive semidefinite for any rectangular `C`. -/
theorem posSemidef_transpose_mul_self {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (C : Matrix (Fin m) (Fin n) ℝ) :
    (Cᵀ * M * C).PosSemidef := by
  rw [posSemidef_iff_isPositive_matCLM, matCLM_mul, matCLM_mul, ← matCLM_adjoint]
  exact (posSemidef_iff_isPositive_matCLM.mp hM).adjoint_conj (matCLM C)

/-- A positive-definite real matrix is invertible, has a positive-definite inverse, and is
positive semidefinite. -/
theorem posDef_imp_isUnit_inv_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    IsUnit M ∧ M⁻¹.PosDef ∧ M.PosSemidef :=
  ⟨hM.isUnit, hM.inv, hM.posSemidef⟩

/-- Characterization of `PosDef` as `PosSemidef` plus invertibility `IsUnit`. -/
theorem posDef_iff_posSemidef_and_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M.PosDef ↔ M.PosSemidef ∧ IsUnit M := by
  refine ⟨fun h ↦ ⟨h.posSemidef, h.isUnit⟩, fun ⟨hpsd, hunit⟩ ↦ ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  have hge : 0 ≤ star x ⬝ᵥ (M *ᵥ x) := hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hge fun h0 ↦ hx ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hinner : RCLike.re ⟪matCLM M v, v⟫_ℝ = 0 := by
    rw [RCLike.re_to_real, inner_matCLM_left, dotProduct_comm]
    simpa [v] using h0.symm
  have hsq := ContinuousLinearMap.norm_apply_sq_le_opNorm_mul_re_inner
    (posSemidef_iff_nonneg_matCLM.mp hpsd) v
  rw [hinner, mul_zero] at hsq
  have hMv : matCLM M v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hv0 : v = 0 := by
    rw [← matCLM_inv_apply_self hunit v, hMv, map_zero]
  exact congrArg WithLp.ofLp hv0

/-- Variational largest Rayleigh quotient (and, for symmetric matrices, largest eigenvalue) of a
real $d \times d$ matrix, defined as `-Matrix.minEigenvalue (-A)`. -/
noncomputable def maxEigenvalue {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -Matrix.minEigenvalue (-A)

/-- Definitional unfolding of `maxEigenvalue`. -/
theorem maxEigenvalue_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue A = -Matrix.minEigenvalue (-A) := rfl

@[simp, grind =]
theorem maxEigenvalue_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue (-A) = -Matrix.minEigenvalue A := by
  simp [maxEigenvalue]

@[simp, grind =]
theorem maxEigenvalue_zero {d : ℕ} [NeZero d] :
    maxEigenvalue (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [maxEigenvalue]

@[simp, grind =]
theorem maxEigenvalue_one {d : ℕ} [NeZero d] :
    maxEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := Matrix.minEigenvalue_add_smul_one (0 : Matrix (Fin d) (Fin d) ℝ) (-1)
  have h1 : (0 : Matrix (Fin d) (Fin d) ℝ) + (-1 : ℝ) • 1 = -1 := by simp
  rw [h1, Matrix.minEigenvalue_zero, zero_add] at h
  simp [maxEigenvalue, h]

/-- For a real symmetric (Hermitian) matrix in nonzero dimension, `maxEigenvalue A` agrees with
`IsHermitian.maxEigenvalue`. -/
theorem maxEigenvalue_eq_isHermitian_maxEigenvalue {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    maxEigenvalue A = hA.maxEigenvalue := by
  rw [maxEigenvalue_def, Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hA.neg,
    hA.minEigenvalue_neg, neg_neg]

/-- Continuity of `maxEigenvalue` on `Matrix (Fin d) (Fin d) ℝ` for `[NeZero d]`. -/
@[fun_prop]
theorem continuous_maxEigenvalue {d : ℕ} [NeZero d] :
    Continuous (maxEigenvalue (d := d)) := by
  unfold maxEigenvalue
  exact Matrix.continuous_minEigenvalue.comp continuous_neg |>.neg

/-- Rayleigh lower bound: `Matrix.minEigenvalue A * ‖x‖ ^ 2 ≤ ⟪x, matCLM A x⟫_ℝ` for all `x`. -/
theorem minEigenvalue_mul_norm_sq_le_inner {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.minEigenvalue A * ‖x‖ ^ 2 ≤ ⟪x, matCLM A x⟫_ℝ := by
  rw [inner_matCLM_right, norm_sq_eq_dotProduct]
  exact Matrix.minEigenvalue_mul_dotProduct_le A x.ofLp

/-- Rayleigh upper bound: `⟪x, matCLM A x⟫_ℝ ≤ maxEigenvalue A * ‖x‖ ^ 2` for all `x`. -/
theorem inner_le_maxEigenvalue_mul_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, matCLM A x⟫_ℝ ≤ maxEigenvalue A * ‖x‖ ^ 2 := by
  have h := minEigenvalue_mul_norm_sq_le_inner (-A) x
  rw [matCLM_neg, neg_apply, inner_neg_right] at h
  rw [maxEigenvalue_def]
  linarith

/-- In nonzero dimension, `Matrix.minEigenvalue A ≤ maxEigenvalue A`. -/
theorem minEigenvalue_le_maxEigenvalue {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.minEigenvalue A ≤ maxEigenvalue A := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he : ‖e‖ ^ 2 = 1 := by simp [e]
  have hlow := minEigenvalue_mul_norm_sq_le_inner A e
  have hhigh := inner_le_maxEigenvalue_mul_norm_sq A e
  rw [he, mul_one] at hlow hhigh
  linarith

/-- Strict positivity of `Matrix.minEigenvalue A` for positive-definite `A` in nonzero dimension. -/
theorem minEigenvalue_pos_of_posDef {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    0 < Matrix.minEigenvalue A :=
  (Matrix.minEigenvalue_pos_iff_posDef (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)).mpr hA

/-- Strict positivity of `maxEigenvalue A` for positive-definite `A` in nonzero dimension. -/
theorem maxEigenvalue_pos_of_posDef {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    0 < maxEigenvalue A :=
  (minEigenvalue_pos_of_posDef hA).trans_le (minEigenvalue_le_maxEigenvalue A)

/-- Nonnegativity of `maxEigenvalue A` for positive-semidefinite `A` in nonzero dimension. -/
theorem maxEigenvalue_nonneg_of_posSemidef {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    0 ≤ maxEigenvalue A := by
  have hmin : 0 ≤ Matrix.minEigenvalue A :=
    (Matrix.minEigenvalue_nonneg_iff_posSemidef
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)).mpr hA
  exact hmin.trans (minEigenvalue_le_maxEigenvalue A)

/-- Operator norm of `matCLM A` equals `maxEigenvalue A` when `A.PosSemidef` and `[NeZero d]`. -/
theorem opNorm_matCLM_eq_maxEigenvalue {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    ‖matCLM A‖ = maxEigenvalue A := by
  open scoped Matrix.Norms.L2Operator in
  rw [matCLM_eq_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM,
    hA.l2_opNorm_eq_maxEigenvalue, maxEigenvalue_eq_isHermitian_maxEigenvalue hA.isHermitian]

/-- Operator-action bound `‖matCLM A x‖ ≤ maxEigenvalue A * ‖x‖` for symmetric `A` with
`0 ≤ maxEigenvalue A` in nonzero dimension. -/
theorem norm_matCLM_apply_le_of_isSymm {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : A.IsSymm) (hmax : 0 ≤ maxEigenvalue A)
    (hmin : -maxEigenvalue A ≤ Matrix.minEigenvalue A)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖matCLM A x‖ ≤ maxEigenvalue A * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hop : ‖matCLM A‖ ≤ maxEigenvalue A := by
    rw [matCLM_eq_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM,
      hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue,
      ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hH,
      ← maxEigenvalue_eq_isHermitian_maxEigenvalue hH]
    refine max_le (abs_le.mpr ⟨hmin, ?_⟩) (by rw [abs_of_nonneg hmax])
    exact minEigenvalue_le_maxEigenvalue A
  exact ((matCLM A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))

/-- Operator-action bound `‖matCLM A x‖ ≤ maxEigenvalue A * ‖x‖` for positive-semidefinite `A`
(valid for every dimension `d : ℕ`). -/
theorem norm_matCLM_apply_le_maxEigenvalue_mul_norm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    ‖matCLM A x‖ ≤ maxEigenvalue A * ‖x‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  · have : NeZero d := ⟨hd.ne'⟩
    rw [← opNorm_matCLM_eq_maxEigenvalue hA]
    exact (matCLM A).le_opNorm x

/-- Bilinear Cauchy–Schwarz bound `|⟪y, matCLM A x⟫_ℝ| ≤ maxEigenvalue A * ‖y‖ * ‖x‖` for
positive-semidefinite `A`. -/
theorem abs_inner_matCLM_le_maxEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (y x : EuclideanSpace ℝ (Fin d)) :
    |⟪y, matCLM A x⟫_ℝ| ≤ maxEigenvalue A * ‖y‖ * ‖x‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hx : x = 0 := Subsingleton.elim _ _
    have hy : y = 0 := Subsingleton.elim _ _
    simp [hx, hy]
  · calc |⟪y, matCLM A x⟫_ℝ|
        ≤ ‖y‖ * ‖matCLM A x‖ := abs_real_inner_le_norm y (matCLM A x)
      _ ≤ ‖y‖ * (maxEigenvalue A * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_matCLM_apply_le_maxEigenvalue_mul_norm hA x)
            (norm_nonneg y)
      _ = maxEigenvalue A * ‖y‖ * ‖x‖ := by ring

/-- Largest eigenvalue of `A⁻¹` equals `(Matrix.minEigenvalue A)⁻¹` for `A.PosDef`. -/
theorem maxEigenvalue_inv_of_posDef {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    maxEigenvalue A⁻¹ = (Matrix.minEigenvalue A)⁻¹ := by
  rw [maxEigenvalue_eq_isHermitian_maxEigenvalue hA.inv.isHermitian, hA.maxEigenvalue_inv,
    Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hA.isHermitian]

/-- Smallest eigenvalue of `A⁻¹` equals `(maxEigenvalue A)⁻¹` for `A.PosDef`. -/
theorem minEigenvalue_inv_of_posDef {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    Matrix.minEigenvalue A⁻¹ = (maxEigenvalue A)⁻¹ := by
  rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hA.inv.isHermitian, hA.minEigenvalue_inv,
    maxEigenvalue_eq_isHermitian_maxEigenvalue hA.isHermitian]

end MatrixBridge

end Papers.arxiv_2606_30487
