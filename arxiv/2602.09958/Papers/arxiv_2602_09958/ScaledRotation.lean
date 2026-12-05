module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Complex Endomorphisms as `2 × 2` Real Matrices and Scaled Rotations

This module develops the real-linear matrix identification `ℂ →L[ℝ] ℂ ≃ Matrix (Fin 2) (Fin 2) ℝ`
in the basis `{1, i}` and the algebra and geometry of scaled-rotation matrices used in Sections 3
and 4 of Albert Chern and Sadashige Ishida, *l'Hôpital rules for complex-valued functions in higher
dimensions* (`arXiv:2602.09958v1`).

## Main declarations

- `Papers.arxiv_2602_09958.toComplexMatrix`, `Papers.arxiv_2602_09958.ofComplexMatrix`:
  mutually inverse continuous `ℝ`-linear maps identifying `ℂ →L[ℝ] ℂ` with `2 × 2` real matrices
  in `Complex.basisOneI`, agreeing with `Matrix.toEuclideanLin` via
  `Complex.orthonormalBasisOneI`.
- `Papers.arxiv_2602_09958.scaledRotationMatrix`, `Papers.arxiv_2602_09958.IsScaledRotation`:
  matrices of the form `[[u, -v], [v, u]]` (`eq:ScaledRotation`), together with their entrywise,
  complex-multiplication, polar, and equal-singular-values / positive-determinant
  characterizations.

## Source correspondence

- Section 3 (lines 223–228): real `2 × 2` matrix representation of endomorphisms of `ℂ ≅ ℝ²`.
- Section 4 (lines 260–286, `eq:ScaledRotation`): scaled-rotation matrices, polar form,
  equivalence with complex multiplication, and equal-singular-value / positive-determinant
  characterization.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2602_09958

/-- The `2 × 2` real matrix of a real-linear map `A : ℂ →L[ℝ] ℂ` in the basis `{1, i}`. -/
noncomputable def toComplexMatrix (A : ℂ →L[ℝ] ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix Complex.basisOneI Complex.basisOneI A.toLinearMap

/-- Definitional equation for `toComplexMatrix`. -/
theorem toComplexMatrix_def (A : ℂ →L[ℝ] ℂ) :
    toComplexMatrix A = LinearMap.toMatrix Complex.basisOneI Complex.basisOneI A.toLinearMap := by
  rfl

/-- The continuous real-linear map `ℂ →L[ℝ] ℂ` represented by a `2 × 2` real matrix `M` in the
basis `{1, i}`. -/
noncomputable def ofComplexMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ →L[ℝ] ℂ :=
  ((LinearMap.toMatrix Complex.basisOneI Complex.basisOneI).symm M).toContinuousLinearMap

/-- Definitional equation for `ofComplexMatrix`. -/
theorem ofComplexMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ofComplexMatrix M =
      ((LinearMap.toMatrix Complex.basisOneI Complex.basisOneI).symm M).toContinuousLinearMap := by
  rfl

/-- Explicit `(0, 0)` entry of `toComplexMatrix A`. -/
@[simp]
theorem toComplexMatrix_apply_00 (A : ℂ →L[ℝ] ℂ) : toComplexMatrix A 0 0 = (A 1).re := by
  simp [toComplexMatrix_def, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- Explicit `(0, 1)` entry of `toComplexMatrix A`. -/
@[simp]
theorem toComplexMatrix_apply_01 (A : ℂ →L[ℝ] ℂ) : toComplexMatrix A 0 1 = (A Complex.I).re := by
  simp [toComplexMatrix_def, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- Explicit `(1, 0)` entry of `toComplexMatrix A`. -/
@[simp]
theorem toComplexMatrix_apply_10 (A : ℂ →L[ℝ] ℂ) : toComplexMatrix A 1 0 = (A 1).im := by
  simp [toComplexMatrix_def, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- Explicit `(1, 1)` entry of `toComplexMatrix A`. -/
@[simp]
theorem toComplexMatrix_apply_11 (A : ℂ →L[ℝ] ℂ) : toComplexMatrix A 1 1 = (A Complex.I).im := by
  simp [toComplexMatrix_def, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- Round-trip identity `toComplexMatrix (ofComplexMatrix M) = M`. -/
@[simp]
theorem toComplexMatrix_ofComplexMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) :
    toComplexMatrix (ofComplexMatrix M) = M := by
  simp [toComplexMatrix_def, ofComplexMatrix_def]

/-- Round-trip identity `ofComplexMatrix (toComplexMatrix A) = A`. -/
@[simp]
theorem ofComplexMatrix_toComplexMatrix (A : ℂ →L[ℝ] ℂ) :
    ofComplexMatrix (toComplexMatrix A) = A := by
  ext z
  simp [toComplexMatrix_def, ofComplexMatrix_def]

/-- Explicit formula for the action of `ofComplexMatrix M` on `z : ℂ`. -/
@[simp]
theorem ofComplexMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    ofComplexMatrix M z =
      ((M 0 0 * z.re + M 0 1 * z.im : ℝ) : ℂ) +
        ((M 1 0 * z.re + M 1 1 * z.im : ℝ) : ℂ) * Complex.I := by
  have h1 : ofComplexMatrix M 1 = (M 0 0 : ℂ) + (M 1 0 : ℂ) * Complex.I := by
    apply Complex.ext
    · have h := toComplexMatrix_apply_00 (ofComplexMatrix M)
      rw [toComplexMatrix_ofComplexMatrix] at h
      simpa using h.symm
    · have h := toComplexMatrix_apply_10 (ofComplexMatrix M)
      rw [toComplexMatrix_ofComplexMatrix] at h
      simpa using h.symm
  have hI : ofComplexMatrix M Complex.I = (M 0 1 : ℂ) + (M 1 1 : ℂ) * Complex.I := by
    apply Complex.ext
    · have h := toComplexMatrix_apply_01 (ofComplexMatrix M)
      rw [toComplexMatrix_ofComplexMatrix] at h
      simpa using h.symm
    · have h := toComplexMatrix_apply_11 (ofComplexMatrix M)
      rw [toComplexMatrix_ofComplexMatrix] at h
      simpa using h.symm
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, h1, hI]
  apply Complex.ext <;> simp <;> ring

/-- Agreement of `ofComplexMatrix` with Euclidean matrix action via
`Complex.orthonormalBasisOneI`. -/
theorem ofComplexMatrix_eq_toEuclideanLin (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    ofComplexMatrix M z =
      Complex.orthonormalBasisOneI.repr.symm
        (Matrix.toEuclideanLin M (Complex.orthonormalBasisOneI.repr z)) := by
  rw [ofComplexMatrix_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
  have h0 : (Matrix.toEuclideanLin M (Complex.orthonormalBasisOneI.repr z)) 0 =
      M 0 0 * z.re + M 0 1 * z.im := by
    change (M.mulVec (Complex.orthonormalBasisOneI.repr z).ofLp) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (Matrix.toEuclideanLin M (Complex.orthonormalBasisOneI.repr z)) 1 =
      M 1 0 * z.re + M 1 1 * z.im := by
    change (M.mulVec (Complex.orthonormalBasisOneI.repr z).ofLp) 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0, h1]

/-- `toComplexMatrix` sends the identity endomorphism to the identity matrix. -/
@[simp]
theorem toComplexMatrix_id : toComplexMatrix (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `toComplexMatrix` turns composition into matrix multiplication. -/
@[simp]
theorem toComplexMatrix_comp (A B : ℂ →L[ℝ] ℂ) :
    toComplexMatrix (A.comp B) = toComplexMatrix A * toComplexMatrix B := by
  rw [toComplexMatrix_def, toComplexMatrix_def, toComplexMatrix_def]
  exact LinearMap.toMatrix_comp Complex.basisOneI Complex.basisOneI Complex.basisOneI
    A.toLinearMap B.toLinearMap

/-- `ofComplexMatrix` sends the identity matrix to the identity endomorphism. -/
@[simp]
theorem ofComplexMatrix_one : ofComplexMatrix 1 = ContinuousLinearMap.id ℝ ℂ := by
  rw [← toComplexMatrix_id, ofComplexMatrix_toComplexMatrix]

/-- `ofComplexMatrix` turns matrix multiplication into composition. -/
@[simp]
theorem ofComplexMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    ofComplexMatrix (M * N) = (ofComplexMatrix M).comp (ofComplexMatrix N) := by
  rw [← toComplexMatrix_ofComplexMatrix M, ← toComplexMatrix_ofComplexMatrix N,
    ← toComplexMatrix_comp, ofComplexMatrix_toComplexMatrix, toComplexMatrix_ofComplexMatrix,
    toComplexMatrix_ofComplexMatrix]

/-- `toComplexMatrix` preserves addition. -/
@[simp]
theorem toComplexMatrix_add (A B : ℂ →L[ℝ] ℂ) :
    toComplexMatrix (A + B) = toComplexMatrix A + toComplexMatrix B := by
  simp [toComplexMatrix_def]

/-- `toComplexMatrix` preserves real scalar multiplication. -/
@[simp]
theorem toComplexMatrix_smul (c : ℝ) (A : ℂ →L[ℝ] ℂ) :
    toComplexMatrix (c • A) = c • toComplexMatrix A := by
  simp [toComplexMatrix_def]

/-- `ofComplexMatrix` preserves addition. -/
@[simp]
theorem ofComplexMatrix_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    ofComplexMatrix (M + N) = ofComplexMatrix M + ofComplexMatrix N := by
  ext z
  simp [ofComplexMatrix_apply]
  ring

/-- `ofComplexMatrix` preserves real scalar multiplication. -/
@[simp]
theorem ofComplexMatrix_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ofComplexMatrix (c • M) = c • ofComplexMatrix M := by
  ext z
  simp [ofComplexMatrix_apply]
  ring

/-- Continuity of `toComplexMatrix` into `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem continuous_toComplexMatrix : Continuous toComplexMatrix := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · have h : (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 0 0) = fun A ↦ (A 1).re :=
      funext toComplexMatrix_apply_00
    change Continuous (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 0 0)
    rw [h]
    exact Complex.continuous_re.comp (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous
  · have h : (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 0 1) = fun A ↦ (A Complex.I).re :=
      funext toComplexMatrix_apply_01
    change Continuous (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 0 1)
    rw [h]
    exact Complex.continuous_re.comp (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous
  · have h : (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 1 0) = fun A ↦ (A 1).im :=
      funext toComplexMatrix_apply_10
    change Continuous (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 1 0)
    rw [h]
    exact Complex.continuous_im.comp (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous
  · have h : (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 1 1) = fun A ↦ (A Complex.I).im :=
      funext toComplexMatrix_apply_11
    change Continuous (fun A : ℂ →L[ℝ] ℂ ↦ toComplexMatrix A 1 1)
    rw [h]
    exact Complex.continuous_im.comp (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous

/-- Continuity of `ofComplexMatrix` from `Matrix (Fin 2) (Fin 2) ℝ` to `ℂ →L[ℝ] ℂ`. -/
theorem continuous_ofComplexMatrix : Continuous ofComplexMatrix := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (ℂ →L[ℝ] ℂ) :=
    { toFun := ofComplexMatrix
      map_add' := ofComplexMatrix_add
      map_smul' := fun c M ↦ ofComplexMatrix_smul c M }
  exact L.continuous_of_finiteDimensional

/-- `toComplexMatrix A` is invertible iff `A` is bijective. -/
theorem isUnit_toComplexMatrix_iff_bijective (A : ℂ →L[ℝ] ℂ) :
    IsUnit (toComplexMatrix A) ↔ Function.Bijective A := by
  constructor
  · rintro ⟨u, hu⟩
    have hinv : (ofComplexMatrix u⁻¹.val).comp A = ContinuousLinearMap.id ℝ ℂ := by
      rw [← ofComplexMatrix_toComplexMatrix A, ← hu, ← ofComplexMatrix_mul, Units.inv_mul,
        ofComplexMatrix_one]
    have hinv' : A.comp (ofComplexMatrix u⁻¹.val) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← ofComplexMatrix_toComplexMatrix A, ← hu, ← ofComplexMatrix_mul, Units.mul_inv,
        ofComplexMatrix_one]
    have hL : Function.LeftInverse (ofComplexMatrix u⁻¹.val) A := fun z ↦
      DFunLike.congr_fun hinv z
    have hR : Function.RightInverse (ofComplexMatrix u⁻¹.val) A := fun z ↦
      DFunLike.congr_fun hinv' z
    exact ⟨hL.injective, hR.surjective⟩
  · intro hbij
    let e := (LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv
    refine ⟨⟨toComplexMatrix A, toComplexMatrix e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← toComplexMatrix_comp]
      convert toComplexMatrix_id
      ext z
      exact e.apply_symm_apply z
    · rw [← toComplexMatrix_comp]
      convert toComplexMatrix_id
      ext z
      exact e.symm_apply_apply z

/-- The `2 × 2` scaled-rotation matrix `[[u, -v], [v, u]]` representing complex multiplication by
`u + i v`. -/
def scaledRotationMatrix (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => u
    | 0, 1 => -v
    | 1, 0 => v
    | 1, 1 => u

/-- Definitional equation for `scaledRotationMatrix`. -/
theorem scaledRotationMatrix_def (u v : ℝ) :
    scaledRotationMatrix u v = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => u
      | 0, 1 => -v
      | 1, 0 => v
      | 1, 1 => u := by
  rfl

/-- `(0, 0)` entry of `scaledRotationMatrix u v`. -/
@[simp] theorem scaledRotationMatrix_00 (u v : ℝ) : scaledRotationMatrix u v 0 0 = u := by rfl

/-- `(0, 1)` entry of `scaledRotationMatrix u v`. -/
@[simp] theorem scaledRotationMatrix_01 (u v : ℝ) : scaledRotationMatrix u v 0 1 = -v := by rfl

/-- `(1, 0)` entry of `scaledRotationMatrix u v`. -/
@[simp] theorem scaledRotationMatrix_10 (u v : ℝ) : scaledRotationMatrix u v 1 0 = v := by rfl

/-- `(1, 1)` entry of `scaledRotationMatrix u v`. -/
@[simp] theorem scaledRotationMatrix_11 (u v : ℝ) : scaledRotationMatrix u v 1 1 = u := by rfl

/-- Applying `scaledRotationMatrix u v` to `z : ℂ` is complex multiplication by `u + i v`. -/
theorem ofComplexMatrix_scaledRotationMatrix (u v : ℝ) (z : ℂ) :
    ofComplexMatrix (scaledRotationMatrix u v) z = ((u : ℂ) + (v : ℂ) * Complex.I) * z := by
  rw [ofComplexMatrix_apply]
  apply Complex.ext <;> simp <;> ring

/-- The matrix of complex scalar multiplication `c • id` is `scaledRotationMatrix c.re c.im`. -/
@[simp]
theorem toComplexMatrix_complexSmul (c : ℂ) :
    toComplexMatrix (c • ContinuousLinearMap.id ℝ ℂ) = scaledRotationMatrix c.re c.im := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Determinant of a scaled rotation matrix: `det [[u, -v], [v, u]] = u ^ 2 + v ^ 2`. -/
@[simp]
theorem det_scaledRotationMatrix (u v : ℝ) :
    (scaledRotationMatrix u v).det = u ^ 2 + v ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [scaledRotationMatrix_00, scaledRotationMatrix_01, scaledRotationMatrix_10,
    scaledRotationMatrix_11]
  ring

/-- Product of two scaled rotation matrices. -/
@[simp]
theorem scaledRotationMatrix_mul (u₁ v₁ u₂ v₂ : ℝ) :
    scaledRotationMatrix u₁ v₁ * scaledRotationMatrix u₂ v₂ =
      scaledRotationMatrix (u₁ * u₂ - v₁ * v₂) (u₁ * v₂ + v₁ * u₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A `2 × 2` real matrix is a scaled rotation if it has the form `[[u, -v], [v, u]]` for some
`u, v : ℝ`. -/
def IsScaledRotation (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ u v : ℝ, M = scaledRotationMatrix u v

/-- Unfolding lemma for `IsScaledRotation`. -/
theorem isScaledRotation_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsScaledRotation M ↔ ∃ u v : ℝ, M = scaledRotationMatrix u v := by rfl

/-- Every matrix `scaledRotationMatrix u v` is a scaled rotation. -/
@[simp]
theorem isScaledRotation_scaledRotationMatrix (u v : ℝ) :
    IsScaledRotation (scaledRotationMatrix u v) :=
  ⟨u, v, rfl⟩

/-- Entrywise characterization of `IsScaledRotation`. -/
theorem isScaledRotation_iff_entries (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsScaledRotation M ↔ M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 := by
  constructor
  · rintro ⟨u, v, rfl⟩
    simp
  · rintro ⟨hdiag, hoff⟩
    refine ⟨M 0 0, M 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, hoff]

/-- A matrix `M` is a scaled rotation iff its action on `ℂ` is complex multiplication by some
`c : ℂ`. -/
theorem isScaledRotation_iff_mulLeft (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsScaledRotation M ↔ ∃ c : ℂ, ∀ z : ℂ, ofComplexMatrix M z = c * z := by
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨(u : ℂ) + (v : ℂ) * Complex.I, ofComplexMatrix_scaledRotationMatrix u v⟩
  · rintro ⟨c, hc⟩
    refine ⟨c.re, c.im, ?_⟩
    have hmap : ofComplexMatrix M = c • ContinuousLinearMap.id ℝ ℂ := by
      ext z
      simpa using hc z
    rw [← toComplexMatrix_ofComplexMatrix M, hmap, toComplexMatrix_complexSmul]

/-- Polar characterization of scaled rotation matrices: `M = r • R(θ)` with `r ≥ 0`. -/
theorem isScaledRotation_iff_polar (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsScaledRotation M ↔
      ∃ r : ℝ, 0 ≤ r ∧ ∃ θ : ℝ, M = r • scaledRotationMatrix (Real.cos θ) (Real.sin θ) := by
  constructor
  · rintro ⟨u, v, rfl⟩
    let c : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    refine ⟨‖c‖, norm_nonneg c, Complex.arg c, ?_⟩
    ext i j
    have hre : ‖c‖ * Real.cos (Complex.arg c) = u := by
      have h := Complex.norm_mul_cos_arg c
      rw [h]
      simp [c]
    have him : ‖c‖ * Real.sin (Complex.arg c) = v := by
      have h := Complex.norm_mul_sin_arg c
      rw [h]
      simp [c]
    fin_cases i <;> fin_cases j <;> simp [hre, him]
  · rintro ⟨r, _, θ, rfl⟩
    refine ⟨r * Real.cos θ, r * Real.sin θ, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Equal-singular-values and positive-determinant characterization of nonzero scaled rotations:
`M` is a nonzero scaled rotation iff `Mᵀ * M = c • 1` for some `c > 0` and `0 < M.det`. -/
theorem isScaledRotation_and_ne_zero_iff_transpose_mul_self_and_det_pos
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (IsScaledRotation M ∧ M ≠ 0) ↔ (∃ c : ℝ, 0 < c ∧ Mᵀ * M = c • 1) ∧ 0 < M.det := by
  constructor
  · rintro ⟨⟨u, v, rfl⟩, hne⟩
    have hpos : 0 < u ^ 2 + v ^ 2 := by
      have hne0 : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h.1, h.2]
      rcases hne0 with hu | hv
      · positivity
      · positivity
    refine ⟨⟨u ^ 2 + v ^ 2, hpos, ?_⟩, by simpa using hpos⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rintro ⟨⟨c, hc, hgram⟩, hdet⟩
    have h00 : M 0 0 ^ 2 + M 1 0 ^ 2 = c := by
      have := congr_fun (congr_fun hgram 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using this
    have h11 : M 0 1 ^ 2 + M 1 1 ^ 2 = c := by
      have := congr_fun (congr_fun hgram 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using this
    have h01 : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
      have := congr_fun (congr_fun hgram 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [Matrix.det_fin_two] at hdet
    have hsq : (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 = c ^ 2 := by
      calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2
          = (M 0 0 ^ 2 + M 1 0 ^ 2) * (M 0 1 ^ 2 + M 1 1 ^ 2) -
              (M 0 0 * M 0 1 + M 1 0 * M 1 1) ^ 2 := by ring
        _ = c * c - 0 ^ 2 := by rw [h00, h11, h01]
        _ = c ^ 2 := by ring
    have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = c := by nlinarith
    have hsum : (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 = 0 := by
      calc (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2
          = (M 0 0 ^ 2 + M 1 0 ^ 2) + (M 0 1 ^ 2 + M 1 1 ^ 2) -
              2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
        _ = c + c - 2 * c := by rw [h00, h11, hdet_eq]
        _ = 0 := by ring
    have h1 : M 0 0 = M 1 1 := by nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
    have h2 : M 0 1 = -M 1 0 := by nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
    refine ⟨(isScaledRotation_iff_entries M).mpr ⟨h1, h2⟩, ?_⟩
    intro h0
    subst h0
    simp at hdet

/-- The identity matrix is a scaled rotation. -/
theorem isScaledRotation_one : IsScaledRotation 1 := by
  rw [isScaledRotation_iff_entries]
  simp

/-- The product of two scaled rotations is a scaled rotation. -/
theorem IsScaledRotation.mul {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsScaledRotation M) (hN : IsScaledRotation N) :
    IsScaledRotation (M * N) := by
  rcases hM with ⟨u₁, v₁, rfl⟩
  rcases hN with ⟨u₂, v₂, rfl⟩
  exact ⟨u₁ * u₂ - v₁ * v₂, u₁ * v₂ + v₁ * u₂, scaledRotationMatrix_mul u₁ v₁ u₂ v₂⟩

/-- The inverse of an invertible scaled rotation is a scaled rotation. -/
theorem IsScaledRotation.inv {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsScaledRotation M) (hdet : M.det ≠ 0) :
    IsScaledRotation M⁻¹ := by
  rcases hM with ⟨u, v, rfl⟩
  have hd : u ^ 2 + v ^ 2 ≠ 0 := by simpa using hdet
  refine ⟨u / (u ^ 2 + v ^ 2), -v / (u ^ 2 + v ^ 2), ?_⟩
  apply Matrix.inv_eq_right_inv
  rw [scaledRotationMatrix_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

end Papers.arxiv_2602_09958
