module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianlong Lu, "The Type-I Seesaw as a
   Relativistic Fermionic Proximity Effect: Spectral Moments, EFT Consistency, and
   Sterile-Sector Reconstruction", arXiv:2609.00888 (v1), https://arxiv.org/abs/2609.00888.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Sterile Nambu--Gorkov Embedding Kernel and Schur-Complement Structure

This module formalizes the exact block-elimination, Nambu--Gorkov propagator inversion,
Euclidean Weyl algebra, and flavor-space response kernels for the type-I seesaw proximity
formulation:

1. **Hermitian and Grassmann Schur complements**: the active-sector effective kernel
   `schurProximityKernel K_A T K_S = K_A - T * K_S⁻¹ * Tᴴ`, its block UDL factorization and
   explicit block inverse when `K_S` and the Schur complement are units, and the skew-symmetric
   Grassmann Schur complement `grassmannSchurKernel K_A V K_S = K_A + V * K_S⁻¹ * Vᵀ` derived both
   by completing the square in the quadratic form and by `(2,2)` block elimination on
   `Matrix.fromBlocks K_A V (-Vᵀ) K_S`.
2. **Sterile Nambu--Gorkov inverse kernel and Euclidean Weyl matrices**: the `4 × 4` block
   operator `sterileNambuKernel`, its explicit rational inverse `sterileNambuInverse` with
   denominator `Qsq + M ^ 2`, and concrete Euclidean Weyl matrices `euclidSigma` and
   `euclidSigmaBar` built from `TauCeti.pauli` satisfying `(Q · σ̄)(Q · σ) = Q² 1`.
3. **Anomalous and normal flavor response kernels**: universe-polymorphic definitions of
   `anomalousKernel` and `normalKernel`, transpose symmetry of the anomalous response,
   Hermitian positive semidefiniteness of the normal response for `0 ≤ Qsq`, active-flavor
   transformation laws under `Y ↦ V_Lᴴ * Y`, and equivalence with the weak-basis resolvent
   expressions via Takagi factorization `Wᵀ * M_R * W = diag(M)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00888

open scoped Matrix ComplexOrder

/-! ### 1. Hermitian Block Schur Complement and Inverse Factorization -/

section HermitianSchur

variable {𝕜 m n : Type*} [CommRing 𝕜] [StarRing 𝕜] [Fintype n] [DecidableEq n]

/-- Active-sector effective kernel `K_A - T * K_S⁻¹ * Tᴴ` obtained by eliminating a coupled
reservoir block `K_S` across hybridization `T`. -/
def schurProximityKernel (K_A : Matrix m m 𝕜) (T : Matrix m n 𝕜) (K_S : Matrix n n 𝕜) :
    Matrix m m 𝕜 :=
  K_A - T * K_S⁻¹ * Tᴴ

/-- Definitional expansion of `schurProximityKernel`. -/
theorem schurProximityKernel_def (K_A : Matrix m m 𝕜) (T : Matrix m n 𝕜) (K_S : Matrix n n 𝕜) :
    schurProximityKernel K_A T K_S = K_A - T * K_S⁻¹ * Tᴴ :=
  rfl

/-- Entrywise formula for `schurProximityKernel`. -/
@[simp, grind =]
theorem schurProximityKernel_apply (K_A : Matrix m m 𝕜) (T : Matrix m n 𝕜) (K_S : Matrix n n 𝕜)
    (i j : m) :
    schurProximityKernel K_A T K_S i j = K_A i j - (T * K_S⁻¹ * Tᴴ) i j :=
  rfl

/-- `schurProximityKernel` agrees with the generalized `(2,2)` Schur complement with respect to
`K_S⁻¹`. -/
theorem schurProximityKernel_eq_genSchurComplement₂₂ (K_A : Matrix m m 𝕜) (T : Matrix m n 𝕜)
    (K_S : Matrix n n 𝕜) :
    schurProximityKernel K_A T K_S = Matrix.genSchurComplement₂₂ K_A T Tᴴ K_S⁻¹ :=
  rfl

/-- When `K_A` and `K_S` are Hermitian, the Schur proximity kernel is Hermitian. -/
theorem IsHermitian.schurProximityKernel {K_A : Matrix m m 𝕜} {K_S : Matrix n n 𝕜}
    (hA : K_A.IsHermitian) (hS : K_S.IsHermitian) (T : Matrix m n 𝕜) :
    (schurProximityKernel K_A T K_S).IsHermitian := by
  have hinv : (K_S⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS.eq]
  rw [Matrix.IsHermitian, schurProximityKernel_def, Matrix.conjTranspose_sub, hA.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hinv.eq, Matrix.mul_assoc]

/-- Block UDL factorization of `Matrix.fromBlocks K_A T Tᴴ K_S` when `K_S` is a unit. -/
theorem fromBlocks_eq_udl_schurProximityKernel [Fintype m] [DecidableEq m] (K_A : Matrix m m 𝕜)
    (T : Matrix m n 𝕜) {K_S : Matrix n n 𝕜} (hS : IsUnit K_S) :
    Matrix.fromBlocks K_A T Tᴴ K_S =
      Matrix.fromBlocks 1 (T * K_S⁻¹) 0 1 *
        Matrix.fromBlocks (schurProximityKernel K_A T K_S) 0 0 K_S *
        Matrix.fromBlocks 1 0 (K_S⁻¹ * Tᴴ) 1 := by
  have hSdet : IsUnit K_S.det := (Matrix.isUnit_iff_isUnit_det K_S).mp hS
  have hmul : K_S * (K_S⁻¹ * Tᴴ) = Tᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv K_S hSdet, Matrix.one_mul]
  have hmul' : T * K_S⁻¹ * K_S = T := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul K_S hSdet, Matrix.mul_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, hmul, hmul', schurProximityKernel_def]
  congr 1
  rw [← Matrix.mul_assoc, sub_add_cancel]

/-- Explicit `2 × 2` block inverse matrix for `Matrix.fromBlocks K_A T Tᴴ K_S` in terms of
`K_S⁻¹` and the Schur proximity kernel inverse. -/
def schurProximityInverse [Fintype m] [DecidableEq m] (K_A : Matrix m m 𝕜) (T : Matrix m n 𝕜)
    (K_S : Matrix n n 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  let S_eff := schurProximityKernel K_A T K_S
  Matrix.fromBlocks S_eff⁻¹ (-(S_eff⁻¹ * T * K_S⁻¹))
    (-(K_S⁻¹ * Tᴴ * S_eff⁻¹)) (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹)

/-- Definitional expansion of `schurProximityInverse`. -/
theorem schurProximityInverse_def [Fintype m] [DecidableEq m] (K_A : Matrix m m 𝕜)
    (T : Matrix m n 𝕜) (K_S : Matrix n n 𝕜) :
    schurProximityInverse K_A T K_S =
      Matrix.fromBlocks (schurProximityKernel K_A T K_S)⁻¹
        (-((schurProximityKernel K_A T K_S)⁻¹ * T * K_S⁻¹))
        (-(K_S⁻¹ * Tᴴ * (schurProximityKernel K_A T K_S)⁻¹))
        (K_S⁻¹ + K_S⁻¹ * Tᴴ * (schurProximityKernel K_A T K_S)⁻¹ * T * K_S⁻¹) :=
  rfl

/-- Right-inverse identity for `Matrix.fromBlocks K_A T Tᴴ K_S` and `schurProximityInverse` when
both `K_S` and `schurProximityKernel K_A T K_S` are units. -/
theorem fromBlocks_mul_schurProximityInverse [Fintype m] [DecidableEq m] (K_A : Matrix m m 𝕜)
    (T : Matrix m n 𝕜) {K_S : Matrix n n 𝕜} (hS : IsUnit K_S)
    (hEff : IsUnit (schurProximityKernel K_A T K_S)) :
    Matrix.fromBlocks K_A T Tᴴ K_S * schurProximityInverse K_A T K_S = 1 := by
  set S_eff := schurProximityKernel K_A T K_S
  have hS1 : K_S * K_S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv K_S ((Matrix.isUnit_iff_isUnit_det K_S).mp hS)
  have hEff1 : S_eff * S_eff⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S_eff ((Matrix.isUnit_iff_isUnit_det S_eff).mp hEff)
  have h11 : K_A * S_eff⁻¹ + T * -(K_S⁻¹ * Tᴴ * S_eff⁻¹) = 1 := by
    have halg : K_A * S_eff⁻¹ + T * -(K_S⁻¹ * Tᴴ * S_eff⁻¹) =
        (K_A - T * K_S⁻¹ * Tᴴ) * S_eff⁻¹ := by
      simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
      rw [sub_eq_add_neg]
    rw [halg]; exact hEff1
  have h12 : K_A * -(S_eff⁻¹ * T * K_S⁻¹) +
      T * (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) = 0 := by
    have halg : K_A * -(S_eff⁻¹ * T * K_S⁻¹) +
        T * (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) =
        -((K_A - T * K_S⁻¹ * Tᴴ) * S_eff⁻¹) * T * K_S⁻¹ + T * K_S⁻¹ := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
      abel_nf
    rw [halg]; change -(S_eff * S_eff⁻¹) * T * K_S⁻¹ + T * K_S⁻¹ = 0
    rw [hEff1]; simp
  have h21 : Tᴴ * S_eff⁻¹ + K_S * -(K_S⁻¹ * Tᴴ * S_eff⁻¹) = 0 := by
    simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hS1, Matrix.one_mul, add_neg_cancel]
  have h22 : Tᴴ * -(S_eff⁻¹ * T * K_S⁻¹) +
      K_S * (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) = 1 := by
    have halg : Tᴴ * -(S_eff⁻¹ * T * K_S⁻¹) +
        K_S * (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) =
        -(Tᴴ * S_eff⁻¹ * T * K_S⁻¹) + K_S * K_S⁻¹ +
          (K_S * K_S⁻¹) * (Tᴴ * S_eff⁻¹ * T * K_S⁻¹) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rw [halg, hS1, Matrix.one_mul, neg_add_cancel_comm]
  rw [schurProximityInverse_def, Matrix.fromBlocks_multiply, h11, h12, h21, h22,
    Matrix.fromBlocks_one]

/-- Left-inverse identity for `schurProximityInverse` and `Matrix.fromBlocks K_A T Tᴴ K_S` when
both `K_S` and `schurProximityKernel K_A T K_S` are units. -/
theorem schurProximityInverse_mul_fromBlocks [Fintype m] [DecidableEq m] (K_A : Matrix m m 𝕜)
    (T : Matrix m n 𝕜) {K_S : Matrix n n 𝕜} (hS : IsUnit K_S)
    (hEff : IsUnit (schurProximityKernel K_A T K_S)) :
    schurProximityInverse K_A T K_S * Matrix.fromBlocks K_A T Tᴴ K_S = 1 := by
  set S_eff := schurProximityKernel K_A T K_S
  have hS1 : K_S⁻¹ * K_S = 1 :=
    Matrix.nonsing_inv_mul K_S ((Matrix.isUnit_iff_isUnit_det K_S).mp hS)
  have hEff1 : S_eff⁻¹ * S_eff = 1 :=
    Matrix.nonsing_inv_mul S_eff ((Matrix.isUnit_iff_isUnit_det S_eff).mp hEff)
  have h11 : S_eff⁻¹ * K_A + -(S_eff⁻¹ * T * K_S⁻¹) * Tᴴ = 1 := by
    have halg : S_eff⁻¹ * K_A + -(S_eff⁻¹ * T * K_S⁻¹) * Tᴴ =
        S_eff⁻¹ * (K_A - T * K_S⁻¹ * Tᴴ) := by
      simp only [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
      rw [sub_eq_add_neg]
    rw [halg]; exact hEff1
  have h12 : S_eff⁻¹ * T + -(S_eff⁻¹ * T * K_S⁻¹) * K_S = 0 := by
    have halg : S_eff⁻¹ * T + -(S_eff⁻¹ * T * K_S⁻¹) * K_S =
        S_eff⁻¹ * T + -((S_eff⁻¹ * T) * (K_S⁻¹ * K_S)) := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [halg, hS1, Matrix.mul_one, add_neg_cancel]
  have h21 : -(K_S⁻¹ * Tᴴ * S_eff⁻¹) * K_A +
      (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) * Tᴴ = 0 := by
    have halg : -(K_S⁻¹ * Tᴴ * S_eff⁻¹) * K_A +
        (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) * Tᴴ =
        -(K_S⁻¹ * Tᴴ * (S_eff⁻¹ * (K_A - T * K_S⁻¹ * Tᴴ))) + K_S⁻¹ * Tᴴ := by
      simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel_nf
    rw [halg]; change -(K_S⁻¹ * Tᴴ * (S_eff⁻¹ * S_eff)) + K_S⁻¹ * Tᴴ = 0
    rw [hEff1]; simp
  have h22 : -(K_S⁻¹ * Tᴴ * S_eff⁻¹) * T +
      (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) * K_S = 1 := by
    have halg : -(K_S⁻¹ * Tᴴ * S_eff⁻¹) * T +
        (K_S⁻¹ + K_S⁻¹ * Tᴴ * S_eff⁻¹ * T * K_S⁻¹) * K_S =
        -(K_S⁻¹ * Tᴴ * S_eff⁻¹ * T) + K_S⁻¹ * K_S +
          (K_S⁻¹ * Tᴴ * S_eff⁻¹ * T) * (K_S⁻¹ * K_S) := by
      simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
    rw [halg, hS1, Matrix.mul_one, neg_add_cancel_comm]
  rw [schurProximityInverse_def, Matrix.fromBlocks_multiply, h11, h12, h21, h22,
    Matrix.fromBlocks_one]

/-- When `K_S` and `schurProximityKernel K_A T K_S` are units, the partitioned block matrix
`Matrix.fromBlocks K_A T Tᴴ K_S` is a unit with inverse `schurProximityInverse K_A T K_S`. -/
theorem isUnit_fromBlocks_proximity [Fintype m] [DecidableEq m] (K_A : Matrix m m 𝕜)
    (T : Matrix m n 𝕜) {K_S : Matrix n n 𝕜} (hS : IsUnit K_S)
    (hEff : IsUnit (schurProximityKernel K_A T K_S)) :
    IsUnit (Matrix.fromBlocks K_A T Tᴴ K_S) :=
  ⟨⟨Matrix.fromBlocks K_A T Tᴴ K_S, schurProximityInverse K_A T K_S,
    fromBlocks_mul_schurProximityInverse K_A T hS hEff,
    schurProximityInverse_mul_fromBlocks K_A T hS hEff⟩, rfl⟩

/-- Explicit formula for `(Matrix.fromBlocks K_A T Tᴴ K_S)⁻¹` when `K_S` and
`schurProximityKernel K_A T K_S` are units. -/
theorem fromBlocks_proximity_inv_eq [Fintype m] [DecidableEq m] (K_A : Matrix m m 𝕜)
    (T : Matrix m n 𝕜) {K_S : Matrix n n 𝕜} (hS : IsUnit K_S)
    (hEff : IsUnit (schurProximityKernel K_A T K_S)) :
    (Matrix.fromBlocks K_A T Tᴴ K_S)⁻¹ = schurProximityInverse K_A T K_S :=
  Matrix.inv_eq_right_inv (fromBlocks_mul_schurProximityInverse K_A T hS hEff)

end HermitianSchur

/-! ### 2. Grassmann / Skew-Symmetric Schur Complement -/

section GrassmannSchur

variable {𝕜 m n : Type*} [CommRing 𝕜] [Fintype n]

/-- Active-sector effective kernel `K_A + V * K_S⁻¹ * Vᵀ` arising from Gaussian elimination of a
skew-symmetric Grassmann reservoir block `K_S`. -/
def grassmannSchurKernel [DecidableEq n] (K_A : Matrix m m 𝕜) (V : Matrix m n 𝕜)
    (K_S : Matrix n n 𝕜) : Matrix m m 𝕜 :=
  K_A + V * K_S⁻¹ * Vᵀ

/-- Definitional expansion of `grassmannSchurKernel`. -/
theorem grassmannSchurKernel_def [DecidableEq n] (K_A : Matrix m m 𝕜) (V : Matrix m n 𝕜)
    (K_S : Matrix n n 𝕜) :
    grassmannSchurKernel K_A V K_S = K_A + V * K_S⁻¹ * Vᵀ :=
  rfl

/-- Entrywise formula for `grassmannSchurKernel`. -/
@[simp, grind =]
theorem grassmannSchurKernel_apply [DecidableEq n] (K_A : Matrix m m 𝕜) (V : Matrix m n 𝕜)
    (K_S : Matrix n n 𝕜) (i j : m) :
    grassmannSchurKernel K_A V K_S i j = K_A i j + (V * K_S⁻¹ * Vᵀ) i j :=
  rfl

/-- For the commuting block matrix `Matrix.fromBlocks K_A V (-Vᵀ) K_S`, the `(2,2)` Schur
complement equals `grassmannSchurKernel K_A V K_S`. -/
theorem genSchurComplement₂₂_grassmann_eq [DecidableEq n] (K_A : Matrix m m 𝕜) (V : Matrix m n 𝕜)
    (K_S : Matrix n n 𝕜) :
    Matrix.genSchurComplement₂₂ K_A V (-Vᵀ) K_S⁻¹ = grassmannSchurKernel K_A V K_S := by
  rw [Matrix.genSchurComplement₂₂_def, grassmannSchurKernel_def, Matrix.mul_neg, sub_eq_add_neg,
    neg_neg]

/-- Block UDL factorization of `Matrix.fromBlocks K_A V (-Vᵀ) K_S` when `K_S` is a unit. -/
theorem fromBlocks_grassmann_eq_udl [Fintype m] [DecidableEq m] [DecidableEq n]
    (K_A : Matrix m m 𝕜) (V : Matrix m n 𝕜) {K_S : Matrix n n 𝕜} (hS : IsUnit K_S) :
    Matrix.fromBlocks K_A V (-Vᵀ) K_S =
      Matrix.fromBlocks 1 (V * K_S⁻¹) 0 1 *
        Matrix.fromBlocks (grassmannSchurKernel K_A V K_S) 0 0 K_S *
        Matrix.fromBlocks 1 0 (-(K_S⁻¹ * Vᵀ)) 1 := by
  have hSdet : IsUnit K_S.det := (Matrix.isUnit_iff_isUnit_det K_S).mp hS
  have hmul : K_S * -(K_S⁻¹ * Vᵀ) = -Vᵀ := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv K_S hSdet, Matrix.one_mul]
  have hmul' : V * K_S⁻¹ * K_S = V := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul K_S hSdet, Matrix.mul_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, hmul, hmul', grassmannSchurKernel_def]
  congr 1
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, add_neg_cancel_right]

/-- For a skew-symmetric matrix `K_Sᵀ = -K_S`, the bilinear form `x ⬝ᵥ (K_S *ᵥ y)` is
antisymmetric. -/
theorem skew_dotProduct_mulVec_add_symm {K_S : Matrix n n 𝕜} (hSkew : K_Sᵀ = -K_S) (x y : n → 𝕜) :
    x ⬝ᵥ (K_S *ᵥ y) + y ⬝ᵥ (K_S *ᵥ x) = 0 := by
  have h1 : x ⬝ᵥ (K_S *ᵥ y) = -(y ⬝ᵥ (K_S *ᵥ x)) := by
    calc
      x ⬝ᵥ (K_S *ᵥ y) = (x ᵥ* K_S) ⬝ᵥ y := Matrix.dotProduct_mulVec x K_S y
      _ = (K_Sᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = (-K_S *ᵥ x) ⬝ᵥ y := by rw [hSkew]
      _ = -(y ⬝ᵥ (K_S *ᵥ x)) := by
        rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [h1, neg_add_cancel]

/-- Cross-term cancellation for a skew-symmetric matrix `K_S`. -/
theorem skew_dotProduct_mulVec_inv_add_symm [DecidableEq n] {K_S : Matrix n n 𝕜}
    (hSkew : K_Sᵀ = -K_S) (ξ_S' w : n → 𝕜) :
    ξ_S' ⬝ᵥ (K_S *ᵥ (K_S⁻¹ *ᵥ w)) + (K_S⁻¹ *ᵥ w) ⬝ᵥ (K_S *ᵥ ξ_S') = 0 :=
  skew_dotProduct_mulVec_add_symm hSkew ξ_S' (K_S⁻¹ *ᵥ w)

/-- Completing the square for the skew-symmetric block quadratic form with
`ξ_S = ξ_S' + K_S⁻¹ *ᵥ (Vᵀ *ᵥ ξ_A)` decouples `ξ_S'` and produces `grassmannSchurKernel K_A V K_S`
on the active vector `ξ_A`. -/
theorem grassmann_complete_square [Fintype m] [DecidableEq n] (K_A : Matrix m m 𝕜)
    (V : Matrix m n 𝕜) {K_S : Matrix n n 𝕜} (hSkew : K_Sᵀ = -K_S) (hS : IsUnit K_S)
    (ξ_A : m → 𝕜) (ξ_S ξ_S' : n → 𝕜) (hShift : ξ_S = ξ_S' + K_S⁻¹ *ᵥ (Vᵀ *ᵥ ξ_A)) :
    ξ_A ⬝ᵥ (K_A *ᵥ ξ_A) + ξ_A ⬝ᵥ (V *ᵥ ξ_S) - ξ_S ⬝ᵥ (Vᵀ *ᵥ ξ_A) + ξ_S ⬝ᵥ (K_S *ᵥ ξ_S) =
      ξ_A ⬝ᵥ (grassmannSchurKernel K_A V K_S *ᵥ ξ_A) + ξ_S' ⬝ᵥ (K_S *ᵥ ξ_S') := by
  have hSdet : IsUnit K_S.det := (Matrix.isUnit_iff_isUnit_det K_S).mp hS
  set u : n → 𝕜 := K_S⁻¹ *ᵥ (Vᵀ *ᵥ ξ_A)
  have hKu : K_S *ᵥ u = Vᵀ *ᵥ ξ_A := by
    calc
      K_S *ᵥ (K_S⁻¹ *ᵥ (Vᵀ *ᵥ ξ_A)) = (K_S * K_S⁻¹) *ᵥ (Vᵀ *ᵥ ξ_A) :=
        Matrix.mulVec_mulVec (Vᵀ *ᵥ ξ_A) K_S K_S⁻¹
      _ = Vᵀ *ᵥ ξ_A := by rw [Matrix.mul_nonsing_inv K_S hSdet, Matrix.one_mulVec]
  have hVu : V *ᵥ u = (V * K_S⁻¹ * Vᵀ) *ᵥ ξ_A := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hAcross : ξ_A ⬝ᵥ (V *ᵥ ξ_S') - ξ_S' ⬝ᵥ (Vᵀ *ᵥ ξ_A) = 0 := by
    have h1 : ξ_A ⬝ᵥ (V *ᵥ ξ_S') = ξ_S' ⬝ᵥ (Vᵀ *ᵥ ξ_A) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [h1, sub_self]
  have hScross : u ⬝ᵥ (K_S *ᵥ ξ_S') + ξ_S' ⬝ᵥ (K_S *ᵥ u) = 0 :=
    skew_dotProduct_mulVec_add_symm hSkew u ξ_S'
  have hUquad : ξ_A ⬝ᵥ (V *ᵥ u) - u ⬝ᵥ (Vᵀ *ᵥ ξ_A) + u ⬝ᵥ (K_S *ᵥ u) =
      ξ_A ⬝ᵥ ((V * K_S⁻¹ * Vᵀ) *ᵥ ξ_A) := by
    rw [hKu, hVu, sub_add_cancel]
  subst hShift
  simp only [Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add, add_dotProduct,
    grassmannSchurKernel_def]
  linear_combination hAcross + hScross + hUquad

end GrassmannSchur

/-! ### 3. Sterile Nambu--Gorkov Kernel and Euclidean Weyl Matrices -/

section SterileNambu

/-- Two-by-two block sterile Nambu--Gorkov inverse propagator with normal kinetic blocks
`i S̄`, `i S` and off-diagonal Majorana mass blocks `-M`. -/
def sterileNambuKernel (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (Complex.I • Sbar) (-(M : ℂ) • 1) (-(M : ℂ) • 1) (Complex.I • S)

/-- Definitional expansion of `sterileNambuKernel`. -/
theorem sterileNambuKernel_def (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M : ℝ) :
    sterileNambuKernel S Sbar M =
      Matrix.fromBlocks (Complex.I • Sbar) (-(M : ℂ) • 1) (-(M : ℂ) • 1) (Complex.I • S) :=
  rfl

/-- Explicit Euclidean inverse `(Q² + M²)⁻¹ [[ -i S, -M ], [ -M, -i S̄ ]]` of the sterile
Nambu--Gorkov kernel. -/
def sterileNambuInverse (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M Qsq : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  ((Qsq + M ^ 2 : ℝ) : ℂ)⁻¹ •
    Matrix.fromBlocks ((-Complex.I) • S) (-(M : ℂ) • 1) (-(M : ℂ) • 1) ((-Complex.I) • Sbar)

/-- Definitional expansion of `sterileNambuInverse`. -/
theorem sterileNambuInverse_def (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M Qsq : ℝ) :
    sterileNambuInverse S Sbar M Qsq =
      ((Qsq + M ^ 2 : ℝ) : ℂ)⁻¹ •
        Matrix.fromBlocks ((-Complex.I) • S) (-(M : ℂ) • 1) (-(M : ℂ) • 1) ((-Complex.I) • Sbar) :=
  rfl

private lemma nambu_diag_block {A B : Matrix (Fin 2) (Fin 2) ℂ} (M Qsq : ℝ)
    (hAB : A * B = (Qsq : ℂ) • 1) :
    (Complex.I • A) * ((-Complex.I) • B) + (-(M : ℂ) • 1) * (-(M : ℂ) • 1) =
      ((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAB, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← add_smul]
  congr 1; push_cast; ring_nf; simp [Complex.I_sq]

private lemma nambu_offdiag_block (A : Matrix (Fin 2) (Fin 2) ℂ) (M : ℝ) :
    (Complex.I • A) * (-(M : ℂ) • 1) + (-(M : ℂ) • 1) * ((-Complex.I) • A) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← add_smul]
  have hc : Complex.I * -(M : ℂ) + -(M : ℂ) * -Complex.I = 0 := by ring
  rw [hc, zero_smul]

/-- Right-inverse verification `K(Q) G(Q) = 1` for the sterile Nambu--Gorkov kernel whenever
`S̄ S = Q² 1`, `S S̄ = Q² 1`, and `Q² + M² ≠ 0`. -/
theorem sterileNambuKernel_mul_sterileNambuInverse (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M Qsq : ℝ)
    (h1 : Sbar * S = (Qsq : ℂ) • 1) (h2 : S * Sbar = (Qsq : ℂ) • 1)
    (hne : Qsq + M ^ 2 ≠ 0) :
    sterileNambuKernel S Sbar M * sterileNambuInverse S Sbar M Qsq = 1 := by
  have h11 := nambu_diag_block M Qsq h1
  have h12 := nambu_offdiag_block Sbar M
  have h21 : (-(M : ℂ) • 1) * ((-Complex.I) • S) + (Complex.I • S) * (-(M : ℂ) • 1) = 0 := by
    rw [add_comm]; exact nambu_offdiag_block S M
  have h22 : (-(M : ℂ) • 1) * (-(M : ℂ) • 1) + (Complex.I • S) * ((-Complex.I) • Sbar) =
      ((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [add_comm]; exact nambu_diag_block M Qsq h2
  have hdenom : ((Qsq + M ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hblk : Matrix.fromBlocks (((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
      (((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [sterileNambuKernel_def, sterileNambuInverse_def, Matrix.mul_smul,
    Matrix.fromBlocks_multiply, h11, h12, h21, h22, hblk, smul_smul,
    inv_mul_cancel₀ hdenom, one_smul]

/-- Left-inverse verification `G(Q) K(Q) = 1` for the sterile Nambu--Gorkov kernel whenever
`S̄ S = Q² 1`, `S S̄ = Q² 1`, and `Q² + M² ≠ 0`. -/
theorem sterileNambuInverse_mul_sterileNambuKernel (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M Qsq : ℝ)
    (h1 : Sbar * S = (Qsq : ℂ) • 1) (h2 : S * Sbar = (Qsq : ℂ) • 1)
    (hne : Qsq + M ^ 2 ≠ 0) :
    sterileNambuInverse S Sbar M Qsq * sterileNambuKernel S Sbar M = 1 := by
  have h11 : ((-Complex.I) • S) * (Complex.I • Sbar) + (-(M : ℂ) • 1) * (-(M : ℂ) • 1) =
      ((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := nambu_diag_block M Qsq h2
    rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm Complex.I (-Complex.I),
      ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul] at h
  have h12 : ((-Complex.I) • S) * (-(M : ℂ) • 1) + (-(M : ℂ) • 1) * (Complex.I • S) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← add_smul]
    have hc : -Complex.I * -(M : ℂ) + -(M : ℂ) * Complex.I = 0 := by ring
    rw [hc, zero_smul]
  have h21 : (-(M : ℂ) • 1) * (Complex.I • Sbar) + ((-Complex.I) • Sbar) * (-(M : ℂ) • 1) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, ← add_smul]
    have hc : -(M : ℂ) * Complex.I + -Complex.I * -(M : ℂ) = 0 := by ring
    rw [hc, zero_smul]
  have h22 : (-(M : ℂ) • 1) * (-(M : ℂ) • 1) + ((-Complex.I) • Sbar) * (Complex.I • S) =
      ((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := nambu_diag_block M Qsq h1
    rw [add_comm]
    rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm Complex.I (-Complex.I),
      ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul] at h
  have hdenom : ((Qsq + M ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hblk : Matrix.fromBlocks (((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
      (((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((Qsq + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [sterileNambuKernel_def, sterileNambuInverse_def, Matrix.smul_mul,
    Matrix.fromBlocks_multiply, h11, h12, h21, h22, hblk, smul_smul,
    inv_mul_cancel₀ hdenom, one_smul]

/-- `sterileNambuKernel S Sbar M` is a unit whenever `S̄ S = Q² 1`, `S S̄ = Q² 1`, and
`Q² + M² ≠ 0`. -/
theorem isUnit_sterileNambuKernel (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M Qsq : ℝ)
    (h1 : Sbar * S = (Qsq : ℂ) • 1) (h2 : S * Sbar = (Qsq : ℂ) • 1)
    (hne : Qsq + M ^ 2 ≠ 0) :
    IsUnit (sterileNambuKernel S Sbar M) :=
  ⟨⟨sterileNambuKernel S Sbar M, sterileNambuInverse S Sbar M Qsq,
    sterileNambuKernel_mul_sterileNambuInverse S Sbar M Qsq h1 h2 hne,
    sterileNambuInverse_mul_sterileNambuKernel S Sbar M Qsq h1 h2 hne⟩, rfl⟩

/-- Matrix inverse equality `(sterileNambuKernel S Sbar M)⁻¹ = sterileNambuInverse S Sbar M Qsq`. -/
theorem sterileNambuKernel_inv_eq (S Sbar : Matrix (Fin 2) (Fin 2) ℂ) (M Qsq : ℝ)
    (h1 : Sbar * S = (Qsq : ℂ) • 1) (h2 : S * Sbar = (Qsq : ℂ) • 1)
    (hne : Qsq + M ^ 2 ≠ 0) :
    (sterileNambuKernel S Sbar M)⁻¹ = sterileNambuInverse S Sbar M Qsq :=
  Matrix.inv_eq_right_inv (sterileNambuKernel_mul_sterileNambuInverse S Sbar M Qsq h1 h2 hne)

/-- Spatial three-vector part `(Q₁, Q₂, Q₃)` of a four-momentum `Q : Fin 4 → ℝ`. -/
def euclidSpatial (Q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ Q k.succ

/-- Concrete Euclidean Weyl matrix contraction `Q · σ_E = Q₀ 1 + i (Q₁ σ₁ + Q₂ σ₂ + Q₃ σ₃)`
formed from the identity and the Pauli matrices `TauCeti.pauli`. -/
def euclidSigma (Q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Q 0 : ℂ) • 1 + Complex.I • TauCeti.pauli (euclidSpatial Q)

/-- Concrete conjugate Euclidean Weyl matrix contraction
`Q · σ̄_E = Q₀ 1 - i (Q₁ σ₁ + Q₂ σ₂ + Q₃ σ₃)`. -/
def euclidSigmaBar (Q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Q 0 : ℂ) • 1 - Complex.I • TauCeti.pauli (euclidSpatial Q)

/-- Definitional expansion of `euclidSigma`. -/
theorem euclidSigma_def (Q : Fin 4 → ℝ) :
    euclidSigma Q = (Q 0 : ℂ) • 1 + Complex.I • TauCeti.pauli (euclidSpatial Q) :=
  rfl

/-- Definitional expansion of `euclidSigmaBar`. -/
theorem euclidSigmaBar_def (Q : Fin 4 → ℝ) :
    euclidSigmaBar Q = (Q 0 : ℂ) • 1 - Complex.I • TauCeti.pauli (euclidSpatial Q) :=
  rfl

/-- `euclidSigmaBar Q` is the conjugate transpose of `euclidSigma Q`. -/
theorem euclidSigmaBar_eq_conjTranspose (Q : Fin 4 → ℝ) :
    euclidSigmaBar Q = (euclidSigma Q)ᴴ := by
  have hH : (TauCeti.pauli (euclidSpatial Q))ᴴ = TauCeti.pauli (euclidSpatial Q) :=
    (TauCeti.isHermitian_pauli (euclidSpatial Q)).eq
  rw [euclidSigmaBar_def, euclidSigma_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH]
  simp [sub_eq_add_neg]

private lemma four_norm_sq_eq (Q : Fin 4 → ℝ) :
    (Q 0) ^ 2 + euclidSpatial Q ⬝ᵥ euclidSpatial Q = ∑ μ : Fin 4, (Q μ) ^ 2 := by
  simp [euclidSpatial, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- Euclidean Clifford normalization `(Q · σ̄_E)(Q · σ_E) = (∑ μ, Q_μ²) 1`. -/
theorem euclidSigmaBar_mul_euclidSigma (Q : Fin 4 → ℝ) :
    euclidSigmaBar Q * euclidSigma Q = ((∑ μ : Fin 4, (Q μ) ^ 2 : ℝ) : ℂ) • 1 := by
  set P := TauCeti.pauli (euclidSpatial Q)
  have hP2 : P * P = ((euclidSpatial Q ⬝ᵥ euclidSpatial Q : ℝ) : ℂ) • 1 :=
    TauCeti.pauli_mul_self (euclidSpatial Q)
  calc
    euclidSigmaBar Q * euclidSigma Q =
        ((Q 0 : ℂ) • 1 - Complex.I • P) * ((Q 0 : ℂ) • 1 + Complex.I • P) := rfl
    _ = ((Q 0 : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I ^ 2) • (P * P) := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, sq,
        sub_eq_add_neg, mul_comm Complex.I]
      abel_nf
    _ = (((Q 0) ^ 2 + euclidSpatial Q ⬝ᵥ euclidSpatial Q : ℝ) : ℂ) • 1 := by
      rw [hP2, Complex.I_sq, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    _ = ((∑ μ : Fin 4, (Q μ) ^ 2 : ℝ) : ℂ) • 1 := by
      rw [four_norm_sq_eq]

/-- Euclidean Clifford normalization `(Q · σ_E)(Q · σ̄_E) = (∑ μ, Q_μ²) 1`. -/
theorem euclidSigma_mul_euclidSigmaBar (Q : Fin 4 → ℝ) :
    euclidSigma Q * euclidSigmaBar Q = ((∑ μ : Fin 4, (Q μ) ^ 2 : ℝ) : ℂ) • 1 := by
  set P := TauCeti.pauli (euclidSpatial Q)
  have hP2 : P * P = ((euclidSpatial Q ⬝ᵥ euclidSpatial Q : ℝ) : ℂ) • 1 :=
    TauCeti.pauli_mul_self (euclidSpatial Q)
  calc
    euclidSigma Q * euclidSigmaBar Q =
        ((Q 0 : ℂ) • 1 + Complex.I • P) * ((Q 0 : ℂ) • 1 - Complex.I • P) := rfl
    _ = ((Q 0 : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I ^ 2) • (P * P) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, sq,
        sub_eq_add_neg, mul_comm Complex.I]
      abel_nf
    _ = (((Q 0) ^ 2 + euclidSpatial Q ⬝ᵥ euclidSpatial Q : ℝ) : ℂ) • 1 := by
      rw [hP2, Complex.I_sq, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    _ = ((∑ μ : Fin 4, (Q μ) ^ 2 : ℝ) : ℂ) • 1 := by
      rw [four_norm_sq_eq]

/-- Concrete Euclidean Weyl instantiation of the sterile Nambu--Gorkov kernel inverse check. -/
theorem sterileNambuKernel_euclid_mul_inverse (Q : Fin 4 → ℝ) (M : ℝ)
    (hne : (∑ μ : Fin 4, (Q μ) ^ 2) + M ^ 2 ≠ 0) :
    sterileNambuKernel (euclidSigma Q) (euclidSigmaBar Q) M *
      sterileNambuInverse (euclidSigma Q) (euclidSigmaBar Q) M (∑ μ : Fin 4, (Q μ) ^ 2) = 1 :=
  sterileNambuKernel_mul_sterileNambuInverse (euclidSigma Q) (euclidSigmaBar Q) M
    (∑ μ : Fin 4, (Q μ) ^ 2) (euclidSigmaBar_mul_euclidSigma Q)
    (euclidSigma_mul_euclidSigmaBar Q) hne

end SterileNambu

/-! ### 4. Anomalous and Normal Flavor Response Kernels -/

section FlavorKernels

variable {α ι : Type*}

/-- Lepton-number-violating anomalous flavor response kernel
`A(Q²) = ∑ i, (M_i / (Q² + M_i²)) • (y_i y_iᵀ)` in the sterile Takagi basis. -/
def anomalousKernel [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) : Matrix α α ℂ :=
  ∑ i : ι, (((M i / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) • Matrix.vecMulVec (Y.col i) (Y.col i)

/-- Lepton-number-conserving normal flavor response kernel
`B(Q²) = ∑ i, (1 / (Q² + M_i²)) • (y_i y_i†)` in the sterile Takagi basis. -/
def normalKernel [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) : Matrix α α ℂ :=
  ∑ i : ι, (((1 / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) • Matrix.vecMulVec (Y.col i) (star (Y.col i))

/-- Definitional expansion of `anomalousKernel`. -/
theorem anomalousKernel_def [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) :
    anomalousKernel M Y Qsq =
      ∑ i : ι, (((M i / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) • Matrix.vecMulVec (Y.col i) (Y.col i) :=
  rfl

/-- Entrywise formula for `anomalousKernel`. -/
@[simp, grind =]
theorem anomalousKernel_apply [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) (a b : α) :
    anomalousKernel M Y Qsq a b =
      ∑ i : ι, (((M i / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) * Y a i * Y b i := by
  simp [anomalousKernel, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Definitional expansion of `normalKernel`. -/
theorem normalKernel_def [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) :
    normalKernel M Y Qsq =
      ∑ i : ι, (((1 / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) •
        Matrix.vecMulVec (Y.col i) (star (Y.col i)) :=
  rfl

/-- Entrywise formula for `normalKernel`. -/
@[simp, grind =]
theorem normalKernel_apply [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) (a b : α) :
    normalKernel M Y Qsq a b =
      ∑ i : ι, (((1 / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) * Y a i * star (Y b i) := by
  simp [normalKernel, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- The anomalous flavor kernel is complex symmetric: `A(Q²)ᵀ = A(Q²)`. -/
theorem anomalousKernel_transpose [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) :
    (anomalousKernel M Y Qsq)ᵀ = anomalousKernel M Y Qsq := by
  ext a b
  simp only [Matrix.transpose_apply, anomalousKernel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The normal flavor kernel is Hermitian for real `Q²`: `B(Q²)ᴴ = B(Q²)`. -/
theorem isHermitian_normalKernel [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (Qsq : ℝ) :
    (normalKernel M Y Qsq).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, normalKernel_apply, star_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For Euclidean momentum `0 ≤ Qsq`, the normal flavor kernel is positive semidefinite. -/
theorem posSemidef_normalKernel [Finite α] [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ)
    {Qsq : ℝ} (hQ : 0 ≤ Qsq) :
    (normalKernel M Y Qsq).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [normalKernel_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have hw : 0 ≤ 1 / (Qsq + (M i) ^ 2) :=
    one_div_nonneg.mpr (add_nonneg hQ (sq_nonneg (M i)))
  have hrank1 : (Matrix.vecMulVec (Y.col i) (star (Y.col i))).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (Y.col i)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hrank1 ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hrank1.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hx := hrank1.2 x
    positivity

/-- Active-flavor transformation law for `anomalousKernel` under `Y ↦ V_Lᴴ * Y`. -/
theorem anomalousKernel_conjTranspose_mul {β : Type*} [Fintype α] [Fintype ι]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) (Qsq : ℝ) :
    anomalousKernel M (V_Lᴴ * Y) Qsq = V_Lᴴ * anomalousKernel M Y Qsq * V_L.map star := by
  ext b₁ b₂
  simp only [anomalousKernel_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by ring

/-- Active-flavor transformation law for `normalKernel` under `Y ↦ V_Lᴴ * Y`. -/
theorem normalKernel_conjTranspose_mul {β : Type*} [Fintype α] [Fintype ι]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) (Qsq : ℝ) :
    normalKernel M (V_Lᴴ * Y) Qsq = V_Lᴴ * normalKernel M Y Qsq * V_L := by
  ext b₁ b₂
  simp only [normalKernel_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, star_star]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by ring

private lemma conjTranspose_map_star (W : Matrix ι ι ℂ) : (W.map star)ᴴ = Wᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]

private lemma transpose_map_star (W : Matrix ι ι ℂ) : (W.map star)ᵀ = Wᴴ := by
  ext i j; simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply]

private lemma unitary_transpose_mul_map_star [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    Wᵀ * W.map star = 1 := by
  have h2 := congrArg Matrix.transpose ((Matrix.mem_unitaryGroup_iff').mp hW)
  rwa [Matrix.transpose_mul, Matrix.transpose_one] at h2

private lemma unitary_map_star_mul_transpose [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    W.map star * Wᵀ = 1 := by
  have h2 := congrArg Matrix.transpose ((Matrix.mem_unitaryGroup_iff).mp hW)
  rwa [Matrix.transpose_mul, Matrix.transpose_one] at h2

private lemma diagonal_real_conjTranspose [DecidableEq ι] (M : ι → ℝ) :
    (Matrix.diagonal (fun i ↦ (M i : ℂ)))ᴴ = Matrix.diagonal (fun i ↦ (M i : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

private lemma inv_diagonal_mass_sq [Fintype ι] [DecidableEq ι] (M : ι → ℝ) {Qsq : ℝ}
    (hQ : 0 ≤ Qsq) (hM : ∀ i, M i ≠ 0) :
    (Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ =
      Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hpos : 0 < (M i) ^ 2 + Qsq := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hM i)) hQ
    have hne : (((M i) ^ 2 + Qsq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hne
  · simp [hij]

/-- Equivalence between the two standard forms of the Takagi factorization for unitary `W`:
`Wᵀ * M_R * W = diag(M)` if and only if `M_R = W.map star * diag(M) * Wᴴ`. -/
theorem takagi_iff [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    (M_R : Matrix ι ι ℂ) (M : ι → ℝ) :
    Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)) ↔
      M_R = W.map star * Matrix.diagonal (fun i ↦ (M i : ℂ)) * Wᴴ := by
  have hWW : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW
  have hWW' : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hWT : Wᵀ * W.map star = 1 := unitary_transpose_mul_map_star hW
  have hWT' : W.map star * Wᵀ = 1 := unitary_map_star_mul_transpose hW
  constructor
  · intro h
    calc
      M_R = (W.map star * Wᵀ) * M_R * (W * Wᴴ) := by rw [hWT', hWW, Matrix.one_mul, Matrix.mul_one]
      _ = W.map star * (Wᵀ * M_R * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W.map star * Matrix.diagonal (fun i ↦ (M i : ℂ)) * Wᴴ := by rw [h]
  · intro h
    calc
      Wᵀ * M_R * W = (Wᵀ * W.map star) * Matrix.diagonal (fun i ↦ (M i : ℂ)) * (Wᴴ * W) := by
        rw [h]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (M i : ℂ)) := by rw [hWT, hWW', Matrix.one_mul, Matrix.mul_one]

/-- A matrix admitting a Takagi factorization `Wᵀ * M_R * W = diag(M)` with unitary `W` is
complex symmetric (`M_Rᵀ = M_R`). -/
theorem isSymm_of_takagi [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ))) :
    M_Rᵀ = M_R := by
  have hMR := (takagi_iff hW M_R M).mp hTakagi
  calc
    M_Rᵀ = (W.map star * Matrix.diagonal (fun i ↦ (M i : ℂ)) * Wᴴ)ᵀ := by rw [hMR]
    _ = (Wᴴ)ᵀ * (Matrix.diagonal (fun i ↦ (M i : ℂ)))ᵀ * (W.map star)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = W.map star * Matrix.diagonal (fun i ↦ (M i : ℂ)) * Wᴴ := by
      rw [Matrix.diagonal_transpose, transpose_map_star]; rfl
    _ = M_R := hMR.symm

private lemma takagi_resolvent_inv [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    {Qsq : ℝ} (hQ : 0 ≤ Qsq) (hM : ∀ i, M i ≠ 0) :
    (M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ =
      W * (Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ * Wᴴ := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (M i : ℂ))
  set E : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ))
  have hWW : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW
  have hWW' : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hWT : Wᵀ * W.map star = 1 := unitary_transpose_mul_map_star hW
  have hMR : M_R = W.map star * D * Wᴴ := (takagi_iff hW M_R M).mp hTakagi
  have hMRH : M_Rᴴ = W * D * Wᵀ := by
    rw [hMR, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diagonal_real_conjTranspose, conjTranspose_map_star, Matrix.mul_assoc]
  have hQuad : M_Rᴴ * M_R + (Qsq : ℂ) • 1 = W * E * Wᴴ := by
    have hDD : D * D + Matrix.diagonal (fun _ : ι ↦ (Qsq : ℂ)) = E := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D, E]; ring
      · simp [D, E, hij]
    have hScalar : (Qsq : ℂ) • (1 : Matrix ι ι ℂ) =
        W * Matrix.diagonal (fun _ : ι ↦ (Qsq : ℂ)) * Wᴴ := by
      have hdiag : Matrix.diagonal (fun _ : ι ↦ (Qsq : ℂ)) = (Qsq : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWW]
    calc
      M_Rᴴ * M_R + (Qsq : ℂ) • 1 =
          (W * D * Wᵀ) * (W.map star * D * Wᴴ) +
            W * Matrix.diagonal (fun _ : ι ↦ (Qsq : ℂ)) * Wᴴ := by rw [hMRH, hMR, hScalar]
      _ = W * (D * (Wᵀ * W.map star) * D + Matrix.diagonal (fun _ : ι ↦ (Qsq : ℂ))) * Wᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = W * E * Wᴴ := by rw [hWT, Matrix.mul_one, hDD]
  have hEE : E * E⁻¹ = 1 := by
    rw [inv_diagonal_mass_sq M hQ hM, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < (M i) ^ 2 + Qsq := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hM i)) hQ
      have hne : (((M i) ^ 2 + Qsq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ hne
    · simp [hij]
  rw [hQuad]
  refine Matrix.inv_eq_right_inv ?_
  calc
    (W * E * Wᴴ) * (W * E⁻¹ * Wᴴ) = W * E * (Wᴴ * W) * E⁻¹ * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (E * E⁻¹) * Wᴴ := by rw [hWW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hEE, Matrix.mul_one, hWW]

/-- Takagi diagonalization identity for the weak-basis resolvent factor
`(M_Rᴴ * M_R + Q² 1)⁻¹ * M_Rᴴ = W * (M̂² + Q² 1)⁻¹ * M̂ * Wᵀ`. -/
theorem takagi_resolvent_conjTranspose_eq [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    {Qsq : ℝ} (hQ : 0 ≤ Qsq) (hM : ∀ i, M i ≠ 0) :
    ((M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ * M_Rᴴ) =
      W * (Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ *
        Matrix.diagonal (fun i ↦ (M i : ℂ)) * Wᵀ := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (M i : ℂ))
  have hWW' : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hMR : M_R = W.map star * D * Wᴴ := (takagi_iff hW M_R M).mp hTakagi
  have hMRH : M_Rᴴ = W * D * Wᵀ := by
    rw [hMR, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      diagonal_real_conjTranspose, conjTranspose_map_star, Matrix.mul_assoc]
  rw [takagi_resolvent_inv hW hTakagi hQ hM, hMRH]
  calc
    (W * (Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ * Wᴴ) * (W * D * Wᵀ) =
        W * (Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ * (Wᴴ * W) * D * Wᵀ := by
      simp only [Matrix.mul_assoc]
    _ = W * (Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ * D * Wᵀ := by
      rw [hWW', Matrix.mul_one]

/-- Weak-basis formula for the anomalous flavor kernel:
`A(Q²) = Y_weak * (M_Rᴴ * M_R + Q² 1)⁻¹ * M_Rᴴ * Y_weakᵀ`. -/
theorem anomalousKernel_weak [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    (Y_weak : Matrix α ι ℂ) {Qsq : ℝ} (hQ : 0 ≤ Qsq) (hM : ∀ i, M i ≠ 0) :
    anomalousKernel M (Y_weak * W) Qsq =
      Y_weak * (M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ * M_Rᴴ * Y_weakᵀ := by
  have hres := takagi_resolvent_conjTranspose_eq hW hTakagi hQ hM
  set G : Matrix α ι ℂ := Y_weak * W
  have hrhs : Y_weak * (M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ * M_Rᴴ * Y_weakᵀ =
      G * ((Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ *
        Matrix.diagonal (fun i ↦ (M i : ℂ))) * Gᵀ := by
    calc
      Y_weak * (M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ * M_Rᴴ * Y_weakᵀ =
          Y_weak * ((M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ * M_Rᴴ) * Y_weakᵀ := by
        simp only [Matrix.mul_assoc]
      _ = G * ((Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ *
            Matrix.diagonal (fun i ↦ (M i : ℂ))) * Gᵀ := by
        rw [hres]; simp only [G, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hrhs]
  ext a b
  rw [anomalousKernel_apply, inv_diagonal_mass_sq M hQ hM, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hcoeff : (((((M i) ^ 2 + Qsq)⁻¹ * M i : ℝ)) : ℂ) =
        (((M i / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) := by
      congr 1; rw [add_comm Qsq ((M i) ^ 2), div_eq_inv_mul]
    rw [hcoeff]; ring
  · intro x _ hxi; simp [Ne.symm hxi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Weak-basis formula for the normal flavor kernel:
`B(Q²) = Y_weak * (M_Rᴴ * M_R + Q² 1)⁻¹ * Y_weakᴴ`. -/
theorem normalKernel_weak [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    {M_R : Matrix ι ι ℂ} {M : ι → ℝ}
    (hTakagi : Wᵀ * M_R * W = Matrix.diagonal (fun i ↦ (M i : ℂ)))
    (Y_weak : Matrix α ι ℂ) {Qsq : ℝ} (hQ : 0 ≤ Qsq) (hM : ∀ i, M i ≠ 0) :
    normalKernel M (Y_weak * W) Qsq =
      Y_weak * (M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ * Y_weakᴴ := by
  have hres := takagi_resolvent_inv hW hTakagi hQ hM
  set G : Matrix α ι ℂ := Y_weak * W
  have hrhs : Y_weak * (M_Rᴴ * M_R + (Qsq : ℂ) • 1)⁻¹ * Y_weakᴴ =
      G * (Matrix.diagonal (fun i ↦ (((M i) ^ 2 + Qsq : ℝ) : ℂ)))⁻¹ * Gᴴ := by
    simp only [G, hres, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hrhs]
  ext a b
  rw [normalKernel_apply, inv_diagonal_mass_sq M hQ hM]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, ← Complex.ofReal_inv]
    have hcoeff : (((((M i) ^ 2 + Qsq)⁻¹ : ℝ)) : ℂ) =
        (((1 / (Qsq + (M i) ^ 2)) : ℝ) : ℂ) := by
      congr 1; rw [add_comm Qsq ((M i) ^ 2), one_div]
    rw [hcoeff]; ring
  · intro x _ hxi; simp [Ne.symm hxi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

end FlavorKernels

end Papers.arxiv_2609_00888
