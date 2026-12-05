module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Loe, Longxiu Huang, Deanna Needell,
   "A Geometric View of Adaptive Cross Approximation via Exterior Algebra", arXiv:2609.17947,
   https://arxiv.org/abs/2609.17947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import PaperLib.Analysis.TotalPositivity.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Gram

/-!
# Exterior-Algebraic Framework for Adaptive Cross Approximation

This module develops the singular-value-weighted inner product, exterior-blade inner product,
Cauchy--Binet and Hadamard--Gram bounds on simple blades, and the exterior-algebraic residual
formulas (both unnormalized and normalized) for adaptive cross approximation (ACA) and CUR
decompositions.

## Main declarations

- `weightedInner`, `weightedNormSq`, `weightedNorm`, `weightedCos`, `weightedAngle`:
  singular-value-weighted inner product, norm, cosine, and angle on `Fin r → ℝ`.
- `weightedBladeInner`, `weightedBladeNormSq`, `weightedBladeNorm`:
  induced singular-value-weighted bilinear form and norm on `⋀[ℝ]^s (Fin r → ℝ)`.
- `curResidual`, `normalizedPivotBlock`:
  CUR skeleton residual `A - A(:, J) A(I, J)⁻¹ A(I, :)` and normalized pivot cross-Gram block.
- `weightedBladeInner_ιMulti_eq_sum`, `weightedBladeNormSq_ιMulti_eq_sum`:
  coordinate expansion of weighted blade inner products and norms.
- `det_gram_le_prod_normSq`, `weightedBladeNormSq_ιMulti_le_prod`:
  Hadamard--Gram determinant and simple-blade volume inequalities.
- `curResidual_eq_weightedBladeInner_div_det`,
  `curResidual_eq_normalized_weightedBladeInner_div_det`:
  unnormalized and normalized exterior-algebraic CUR residual formulas.

## Source correspondence

Formalizes Section 2.1 (`sec:main_res_and_prelim`) and Section 2.2 (`sec:main_useful_lemma`,
including `thm:basic_res_form` and `lem:k_blade_inner_form`) of `arXiv:2609.17947` under standard
Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_17947

open scoped BigOperators ExteriorAlgebra Matrix RealInnerProductSpace

public section

section WeightedInner

/-- Singular-value-weighted inner product `∑ q, σ q * x q * y q` on `Fin r → ℝ`. -/
@[expose] def weightedInner {r : ℕ} (σ x y : Fin r → ℝ) : ℝ :=
  ∑ q : Fin r, σ q * x q * y q

theorem weightedInner_def {r : ℕ} (σ x y : Fin r → ℝ) :
    weightedInner σ x y = ∑ q : Fin r, σ q * x q * y q := rfl

theorem weightedInner_comm {r : ℕ} (σ x y : Fin r → ℝ) :
    weightedInner σ x y = weightedInner σ y x := by
  simp only [weightedInner, mul_right_comm]

@[simp]
theorem weightedInner_zero_left {r : ℕ} (σ y : Fin r → ℝ) :
    weightedInner σ 0 y = 0 := by
  simp [weightedInner]

@[simp]
theorem weightedInner_zero_right {r : ℕ} (σ x : Fin r → ℝ) :
    weightedInner σ x 0 = 0 := by
  simp [weightedInner]

@[simp]
theorem weightedInner_add_left {r : ℕ} (σ x₁ x₂ y : Fin r → ℝ) :
    weightedInner σ (x₁ + x₂) y = weightedInner σ x₁ y + weightedInner σ x₂ y := by
  simp only [weightedInner, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

@[simp]
theorem weightedInner_add_right {r : ℕ} (σ x y₁ y₂ : Fin r → ℝ) :
    weightedInner σ x (y₁ + y₂) = weightedInner σ x y₁ + weightedInner σ x y₂ := by
  rw [weightedInner_comm, weightedInner_add_left, weightedInner_comm σ y₁, weightedInner_comm σ y₂]

@[simp]
theorem weightedInner_smul_left {r : ℕ} (σ : Fin r → ℝ) (c : ℝ) (x y : Fin r → ℝ) :
    weightedInner σ (c • x) y = c * weightedInner σ x y := by
  simp only [weightedInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

@[simp]
theorem weightedInner_smul_right {r : ℕ} (σ : Fin r → ℝ) (c : ℝ) (x y : Fin r → ℝ) :
    weightedInner σ x (c • y) = c * weightedInner σ x y := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

/-- Squared singular-value-weighted norm `weightedInner σ x x`. -/
@[expose] def weightedNormSq {r : ℕ} (σ x : Fin r → ℝ) : ℝ :=
  weightedInner σ x x

theorem weightedNormSq_def {r : ℕ} (σ x : Fin r → ℝ) :
    weightedNormSq σ x = weightedInner σ x x := rfl

theorem weightedNormSq_eq_sum {r : ℕ} (σ x : Fin r → ℝ) :
    weightedNormSq σ x = ∑ q : Fin r, σ q * x q ^ 2 := by
  simp only [weightedNormSq, weightedInner]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

theorem weightedNormSq_nonneg {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (x : Fin r → ℝ) :
    0 ≤ weightedNormSq σ x := by
  rw [weightedNormSq_eq_sum]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hσ q) (sq_nonneg _)

@[simp]
theorem weightedNormSq_smul {r : ℕ} (σ : Fin r → ℝ) (c : ℝ) (x : Fin r → ℝ) :
    weightedNormSq σ (c • x) = c ^ 2 * weightedNormSq σ x := by
  simp only [weightedNormSq, weightedInner_smul_left, weightedInner_smul_right]
  ring

/-- Singular-value-weighted norm `√(weightedNormSq σ x)`. -/
@[expose] noncomputable def weightedNorm {r : ℕ} (σ x : Fin r → ℝ) : ℝ :=
  Real.sqrt (weightedNormSq σ x)

theorem weightedNorm_def {r : ℕ} (σ x : Fin r → ℝ) :
    weightedNorm σ x = Real.sqrt (weightedNormSq σ x) := rfl

theorem weightedNorm_nonneg {r : ℕ} (σ x : Fin r → ℝ) : 0 ≤ weightedNorm σ x :=
  Real.sqrt_nonneg _

@[simp]
theorem weightedNorm_sq {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (x : Fin r → ℝ) :
    weightedNorm σ x ^ 2 = weightedNormSq σ x :=
  Real.sq_sqrt (weightedNormSq_nonneg hσ x)

@[simp]
theorem weightedNorm_smul {r : ℕ} (σ : Fin r → ℝ) (c : ℝ) (x : Fin r → ℝ) :
    weightedNorm σ (c • x) = |c| * weightedNorm σ x := by
  rw [weightedNorm, weightedNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← weightedNorm]

/-- Weighted Cauchy--Schwarz inequality on `Fin r → ℝ`. -/
theorem abs_weightedInner_le {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (x y : Fin r → ℝ) :
    |weightedInner σ x y| ≤ weightedNorm σ x * weightedNorm σ y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun q ↦ Real.sqrt (σ q) * x q) (fun q ↦ Real.sqrt (σ q) * y q)
  have h1 : (∑ q : Fin r, (Real.sqrt (σ q) * x q) * (Real.sqrt (σ q) * y q)) =
      weightedInner σ x y := by
    rw [weightedInner_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc
      Real.sqrt (σ q) * x q * (Real.sqrt (σ q) * y q)
          = (Real.sqrt (σ q) * Real.sqrt (σ q)) * x q * y q := by ring
      _ = σ q * x q * y q := by rw [Real.mul_self_sqrt (hσ q)]
  have h2 : (∑ q : Fin r, (Real.sqrt (σ q) * x q) ^ 2) = weightedNormSq σ x := by
    rw [weightedNormSq_eq_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hσ q)]
  have h3 : (∑ q : Fin r, (Real.sqrt (σ q) * y q) ^ 2) = weightedNormSq σ y := by
    rw [weightedNormSq_eq_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hσ q)]
  rw [h1, h2, h3] at hcs
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (weightedNorm_nonneg σ x) (weightedNorm_nonneg σ y)))
  calc
    weightedInner σ x y ^ 2 ≤ weightedNormSq σ x * weightedNormSq σ y := hcs
    _ = weightedNorm σ x ^ 2 * weightedNorm σ y ^ 2 := by
      rw [weightedNorm_sq hσ x, weightedNorm_sq hσ y]
    _ = (weightedNorm σ x * weightedNorm σ y) ^ 2 := by ring

/-- Weighted cosine `⟨x, y⟩_σ / (‖x‖_σ ‖y‖_σ)` between vectors in `Fin r → ℝ`. -/
@[expose] noncomputable def weightedCos {r : ℕ} (σ x y : Fin r → ℝ) : ℝ :=
  weightedInner σ x y / (weightedNorm σ x * weightedNorm σ y)

theorem weightedCos_def {r : ℕ} (σ x y : Fin r → ℝ) :
    weightedCos σ x y = weightedInner σ x y / (weightedNorm σ x * weightedNorm σ y) := rfl

theorem weightedCos_comm {r : ℕ} (σ x y : Fin r → ℝ) :
    weightedCos σ x y = weightedCos σ y x := by
  simp only [weightedCos, weightedInner_comm, mul_comm]

theorem abs_weightedCos_le_one {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (x y : Fin r → ℝ) :
    |weightedCos σ x y| ≤ 1 := by
  rw [weightedCos_def, abs_div, abs_of_nonneg
    (mul_nonneg (weightedNorm_nonneg σ x) (weightedNorm_nonneg σ y))]
  rcases eq_or_lt_of_le (mul_nonneg (weightedNorm_nonneg σ x) (weightedNorm_nonneg σ y)) with
    h0 | hpos
  · rw [← h0, div_zero]
    norm_num
  · exact (div_le_one hpos).mpr (abs_weightedInner_le hσ x y)

/-- Weighted angle `arccos (weightedCos σ x y)` induced by `weightedInner σ`. -/
@[expose] noncomputable def weightedAngle {r : ℕ} (σ x y : Fin r → ℝ) : ℝ :=
  Real.arccos (weightedCos σ x y)

theorem weightedAngle_def {r : ℕ} (σ x y : Fin r → ℝ) :
    weightedAngle σ x y = Real.arccos (weightedCos σ x y) := rfl

@[simp]
theorem cos_weightedAngle {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (x y : Fin r → ℝ) :
    Real.cos (weightedAngle σ x y) = weightedCos σ x y := by
  have h := abs_le.mp (abs_weightedCos_le_one hσ x y)
  exact Real.cos_arccos h.1 h.2

theorem sin_weightedAngle_sq {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (x y : Fin r → ℝ) :
    Real.sin (weightedAngle σ x y) ^ 2 = 1 - weightedCos σ x y ^ 2 := by
  have h := abs_le.mp (abs_weightedCos_le_one hσ x y)
  rw [weightedAngle_def, Real.sin_arccos, Real.sq_sqrt]
  nlinarith [h.1, h.2]

theorem weightedCos_self {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) {x : Fin r → ℝ}
    (hx : weightedNorm σ x ≠ 0) : weightedCos σ x x = 1 := by
  rw [weightedCos_def, ← sq, weightedNorm_sq hσ x, ← weightedNormSq_def]
  have hsq : weightedNormSq σ x ≠ 0 := by
    intro h0
    apply hx
    rw [weightedNorm_def, h0, Real.sqrt_zero]
  exact div_self hsq

/-- Normalize a vector by its singular-value-weighted norm. -/
@[expose] noncomputable def normalizedVec {r : ℕ} (σ x : Fin r → ℝ) : Fin r → ℝ :=
  (weightedNorm σ x)⁻¹ • x

theorem normalizedVec_def {r : ℕ} (σ x : Fin r → ℝ) :
    normalizedVec σ x = (weightedNorm σ x)⁻¹ • x := rfl

@[simp]
theorem weightedNorm_normalizedVec {r : ℕ} (σ : Fin r → ℝ) {x : Fin r → ℝ}
    (hx : weightedNorm σ x ≠ 0) : weightedNorm σ (normalizedVec σ x) = 1 := by
  rw [normalizedVec_def, weightedNorm_smul, abs_inv, abs_of_nonneg (weightedNorm_nonneg σ x),
    inv_mul_cancel₀ hx]

@[simp]
theorem weightedInner_normalizedVec {r : ℕ} (σ x y : Fin r → ℝ) :
    weightedInner σ (normalizedVec σ x) (normalizedVec σ y) = weightedCos σ x y := by
  simp only [normalizedVec_def, weightedInner_smul_left, weightedInner_smul_right,
    weightedCos_def]
  ring

end WeightedInner

section BladeInner

/-- Canonical basis of `⋀[ℝ]^s (Fin r → ℝ)` indexed by `s`-element subsets of `Fin r`. -/
@[expose] noncomputable def stdExteriorBasis (r s : ℕ) :
    Module.Basis (Set.powersetCard (Fin r) s) ℝ (⋀[ℝ]^s (Fin r → ℝ)) :=
  (Pi.basisFun ℝ (Fin r)).exteriorPower s

theorem stdExteriorBasis_def (r s : ℕ) :
    stdExteriorBasis r s = (Pi.basisFun ℝ (Fin r)).exteriorPower s := rfl

/-- Singular-value-weighted inner product on `⋀[ℝ]^s (Fin r → ℝ)`, defined in the standard
multi-index basis `e_K` by `∑ K, (∏ q ∈ K, σ q) * α_K * β_K`. -/
@[expose] noncomputable def weightedBladeInner {r : ℕ} (σ : Fin r → ℝ) (s : ℕ) :
    ⋀[ℝ]^s (Fin r → ℝ) →ₗ[ℝ] ⋀[ℝ]^s (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun α β ↦ ∑ K : Set.powersetCard (Fin r) s,
      (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K * (stdExteriorBasis r s).repr β K)
    (fun α₁ α₂ β ↦ by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      ring)
    (fun c α β ↦ by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      ring)
    (fun α β₁ β₂ ↦ by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      ring)
    (fun c α β ↦ by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      ring)

theorem weightedBladeInner_apply {r : ℕ} (σ : Fin r → ℝ) (s : ℕ)
    (α β : ⋀[ℝ]^s (Fin r → ℝ)) :
    weightedBladeInner σ s α β =
      ∑ K : Set.powersetCard (Fin r) s,
        (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K * (stdExteriorBasis r s).repr β K :=
  rfl

theorem weightedBladeInner_comm {r : ℕ} (σ : Fin r → ℝ) (s : ℕ)
    (α β : ⋀[ℝ]^s (Fin r → ℝ)) :
    weightedBladeInner σ s α β = weightedBladeInner σ s β α := by
  rw [weightedBladeInner_apply, weightedBladeInner_apply]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

/-- Squared singular-value-weighted norm on `⋀[ℝ]^s (Fin r → ℝ)`. -/
@[expose] noncomputable def weightedBladeNormSq {r : ℕ} (σ : Fin r → ℝ) (s : ℕ)
    (α : ⋀[ℝ]^s (Fin r → ℝ)) : ℝ :=
  weightedBladeInner σ s α α

theorem weightedBladeNormSq_def {r : ℕ} (σ : Fin r → ℝ) (s : ℕ) (α : ⋀[ℝ]^s (Fin r → ℝ)) :
    weightedBladeNormSq σ s α = weightedBladeInner σ s α α := rfl

theorem weightedBladeNormSq_eq_sum {r : ℕ} (σ : Fin r → ℝ) (s : ℕ)
    (α : ⋀[ℝ]^s (Fin r → ℝ)) :
    weightedBladeNormSq σ s α =
      ∑ K : Set.powersetCard (Fin r) s,
        (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K ^ 2 := by
  rw [weightedBladeNormSq_def, weightedBladeInner_apply]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  ring

theorem weightedBladeNormSq_nonneg {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (s : ℕ)
    (α : ⋀[ℝ]^s (Fin r → ℝ)) : 0 ≤ weightedBladeNormSq σ s α := by
  rw [weightedBladeNormSq_eq_sum]
  exact Finset.sum_nonneg fun K _ ↦
    mul_nonneg (Finset.prod_nonneg fun q _ ↦ hσ q) (sq_nonneg _)

@[simp]
theorem weightedBladeNormSq_smul {r : ℕ} (σ : Fin r → ℝ) (s : ℕ) (c : ℝ)
    (α : ⋀[ℝ]^s (Fin r → ℝ)) :
    weightedBladeNormSq σ s (c • α) = c ^ 2 * weightedBladeNormSq σ s α := by
  simp only [weightedBladeNormSq_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Singular-value-weighted norm on `⋀[ℝ]^s (Fin r → ℝ)`. -/
@[expose] noncomputable def weightedBladeNorm {r : ℕ} (σ : Fin r → ℝ) (s : ℕ)
    (α : ⋀[ℝ]^s (Fin r → ℝ)) : ℝ :=
  Real.sqrt (weightedBladeNormSq σ s α)

theorem weightedBladeNorm_def {r : ℕ} (σ : Fin r → ℝ) (s : ℕ) (α : ⋀[ℝ]^s (Fin r → ℝ)) :
    weightedBladeNorm σ s α = Real.sqrt (weightedBladeNormSq σ s α) := rfl

theorem weightedBladeNorm_nonneg {r : ℕ} (σ : Fin r → ℝ) (s : ℕ)
    (α : ⋀[ℝ]^s (Fin r → ℝ)) : 0 ≤ weightedBladeNorm σ s α :=
  Real.sqrt_nonneg _

@[simp]
theorem weightedBladeNorm_sq {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (s : ℕ)
    (α : ⋀[ℝ]^s (Fin r → ℝ)) : weightedBladeNorm σ s α ^ 2 = weightedBladeNormSq σ s α :=
  Real.sq_sqrt (weightedBladeNormSq_nonneg hσ s α)

/-- Weighted Cauchy--Schwarz inequality on `⋀[ℝ]^s (Fin r → ℝ)`. -/
theorem abs_weightedBladeInner_le {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q) (s : ℕ)
    (α β : ⋀[ℝ]^s (Fin r → ℝ)) :
    |weightedBladeInner σ s α β| ≤ weightedBladeNorm σ s α * weightedBladeNorm σ s β := by
  have hprod : ∀ K : Set.powersetCard (Fin r) s, 0 ≤ ∏ q ∈ K.1, σ q :=
    fun K ↦ Finset.prod_nonneg fun q _ ↦ hσ q
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Set.powersetCard (Fin r) s))
    (fun K ↦ Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K)
    (fun K ↦ Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr β K)
  have h1 : (∑ K : Set.powersetCard (Fin r) s,
      (Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K) *
      (Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr β K)) =
      weightedBladeInner σ s α β := by
    rw [weightedBladeInner_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    calc
      Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K *
          (Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr β K)
          = (Real.sqrt (∏ q ∈ K.1, σ q) * Real.sqrt (∏ q ∈ K.1, σ q)) *
            (stdExteriorBasis r s).repr α K * (stdExteriorBasis r s).repr β K := by ring
      _ = (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K *
            (stdExteriorBasis r s).repr β K := by
          rw [Real.mul_self_sqrt (hprod K)]
  have h2 : (∑ K : Set.powersetCard (Fin r) s,
      (Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr α K) ^ 2) =
      weightedBladeNormSq σ s α := by
    rw [weightedBladeNormSq_eq_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hprod K)]
  have h3 : (∑ K : Set.powersetCard (Fin r) s,
      (Real.sqrt (∏ q ∈ K.1, σ q) * (stdExteriorBasis r s).repr β K) ^ 2) =
      weightedBladeNormSq σ s β := by
    rw [weightedBladeNormSq_eq_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hprod K)]
  rw [h1, h2, h3] at hcs
  have hmul_nn := mul_nonneg (weightedBladeNorm_nonneg σ s α) (weightedBladeNorm_nonneg σ s β)
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hmul_nn)
  calc
    weightedBladeInner σ s α β ^ 2 ≤ weightedBladeNormSq σ s α * weightedBladeNormSq σ s β := hcs
    _ = weightedBladeNorm σ s α ^ 2 * weightedBladeNorm σ s β ^ 2 := by
      rw [weightedBladeNorm_sq hσ s α, weightedBladeNorm_sq hσ s β]
    _ = (weightedBladeNorm σ s α * weightedBladeNorm σ s β) ^ 2 := by ring

/-- Coordinate expansion of the weighted inner product of two simple `s`-blades:
`⟨x_1 ∧ ⋯ ∧ x_s, y_1 ∧ ⋯ ∧ y_s⟩_σ = ∑_{|K|=s} σ_K det X(K, :) det Y(K, :)`. -/
theorem weightedBladeInner_ιMulti_eq_sum {r s : ℕ} (σ : Fin r → ℝ)
    (x y : Fin s → Fin r → ℝ) :
    weightedBladeInner σ s
        (_root_.exteriorPower.ιMulti ℝ s x) (_root_.exteriorPower.ιMulti ℝ s y) =
      ∑ K : Set.powersetCard (Fin r) s,
        (∏ q ∈ K.1, σ q) * TauCeti.plucker x K * TauCeti.plucker y K := by
  rw [weightedBladeInner_apply]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [stdExteriorBasis_def, ← TauCeti.plucker_eq_repr_ιMulti x K,
    ← TauCeti.plucker_eq_repr_ιMulti y K]

/-- Coordinate expansion of the squared weighted norm of a simple `s`-blade:
`‖x_1 ∧ ⋯ ∧ x_s‖_σ^2 = ∑_{|K|=s} σ_K det X(K, :)^2`. -/
theorem weightedBladeNormSq_ιMulti_eq_sum {r s : ℕ} (σ : Fin r → ℝ)
    (x : Fin s → Fin r → ℝ) :
    weightedBladeNormSq σ s (_root_.exteriorPower.ιMulti ℝ s x) =
      ∑ K : Set.powersetCard (Fin r) s, (∏ q ∈ K.1, σ q) * TauCeti.plucker x K ^ 2 := by
  rw [weightedBladeNormSq_def, weightedBladeInner_ιMulti_eq_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  ring

/-- Weighted Cauchy--Binet / cross-Gram determinant identity on simple `s`-blades:
`⟨x_1 ∧ ⋯ ∧ x_s, y_1 ∧ ⋯ ∧ y_s⟩_σ = det [⟨x_a, y_b⟩_σ]_{a,b=1}^s`. -/
theorem weightedBladeInner_ιMulti_eq_det {r s : ℕ} (σ : Fin r → ℝ)
    (x y : Fin s → Fin r → ℝ) :
    weightedBladeInner σ s
        (_root_.exteriorPower.ιMulti ℝ s x) (_root_.exteriorPower.ιMulti ℝ s y) =
      (Matrix.of fun a b ↦ weightedInner σ (x a) (y b)).det := by
  have hmat : (Matrix.of fun a b ↦ weightedInner σ (x a) (y b)) =
      (Matrix.of x * Matrix.diagonal σ) * (Matrix.of y)ᵀ := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply, weightedInner_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hmat]
  have hcb := Matrix.det_submatrix_mul_eq_sum_powersetCard
    (Matrix.of x * Matrix.diagonal σ) (Matrix.of y)ᵀ (id : Fin s → Fin s) (id : Fin s → Fin s)
  simp only [Matrix.submatrix_id_id] at hcb
  rw [hcb, weightedBladeInner_ιMulti_eq_sum]
  refine Finset.sum_bij'
    (fun K _ ↦ (⟨K.1, K.2⟩ : Set.powersetCard (Fin r) s))
    (fun K _ ↦ (⟨K.1, K.2⟩ : {s_1 : Finset (Fin r) // s_1.card = s}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun K _ ↦ ?_
  let e : Fin s ↪o Fin r := Set.powersetCard.ofFinEmbEquiv.symm K
  have he_eq : (⇑e : Fin s → Fin r) = ⇑(K.1.orderEmbOfFin K.2) := rfl
  change (∏ q ∈ K.1, σ q) * TauCeti.plucker x K * TauCeti.plucker y K =
      ((Matrix.of x * Matrix.diagonal σ).submatrix id e).det *
      ((Matrix.of y)ᵀ.submatrix e id).det
  have hdet1 : ((Matrix.of x * Matrix.diagonal σ).submatrix id e).det =
      (∏ b : Fin s, σ (e b)) * TauCeti.plucker x K := by
    let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun a b ↦ x a (e b)
    have hsub1' : ((Matrix.of x * Matrix.diagonal σ).submatrix id e) =
        Matrix.of (fun a b ↦ σ (e b) * M a b) := by
      ext a b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.mul_diagonal, M, mul_comm]
    rw [hsub1', Matrix.det_mul_row (fun b ↦ σ (e b)) M, TauCeti.plucker_apply]
  have hprod : (∏ b : Fin s, σ (e b)) = ∏ q ∈ K.1, σ q := by
    have heq : (Finset.univ.map e.toEmbedding) = K.1 :=
      congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply K)
    rw [← heq, Finset.prod_map]
    rfl
  have hsub2 : ((Matrix.of y)ᵀ.submatrix e id) =
      (Matrix.of fun b a ↦ y b (e a))ᵀ := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, Matrix.of_apply]
  have hdet2 : ((Matrix.of y)ᵀ.submatrix e id).det = TauCeti.plucker y K := by
    rw [hsub2, Matrix.det_transpose, TauCeti.plucker_apply]
  rw [hdet1, hprod, hdet2]

/-- Gram determinant identity on simple `s`-blades:
`‖x_1 ∧ ⋯ ∧ x_s‖_σ^2 = det [⟨x_a, x_b⟩_σ]_{a,b=1}^s`. -/
theorem weightedBladeNormSq_ιMulti_eq_det {r s : ℕ} (σ : Fin r → ℝ)
    (x : Fin s → Fin r → ℝ) :
    weightedBladeNormSq σ s (_root_.exteriorPower.ιMulti ℝ s x) =
      (Matrix.of fun a b ↦ weightedInner σ (x a) (x b)).det :=
  weightedBladeInner_ιMulti_eq_det σ x x

end BladeInner

section HadamardGram

private lemma gramMatrix_eq_mul_transpose {r s : ℕ} (f : Fin s → Fin r → ℝ) :
    (Matrix.of fun a b ↦ f a ⬝ᵥ f b) = Matrix.of f * (Matrix.of f)ᵀ := by
  ext a b
  simp [Matrix.mul_apply, dotProduct]

/-- Hadamard--Gram determinant inequality: for any `s` vectors `f_0, …, f_{s-1}` in `ℝ^r`,
`det [⟨f_a, f_b⟩]_{a,b} ≤ ∏ a, ‖f_a‖_2^2`. -/
theorem det_gram_le_prod_normSq {r s : ℕ} (f : Fin s → Fin r → ℝ) :
    (Matrix.of fun a b ↦ f a ⬝ᵥ f b).det ≤ ∏ a : Fin s, ∑ q : Fin r, f a q ^ 2 := by
  have hprod_nn : 0 ≤ ∏ a : Fin s, ∑ q : Fin r, f a q ^ 2 :=
    Finset.prod_nonneg fun a _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  by_cases hli : LinearIndependent ℝ f
  · let eqv : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
      (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
    let e : Fin s → EuclideanSpace ℝ (Fin r) := fun a ↦ eqv (f a)
    have hli_e : LinearIndependent ℝ e := hli.map' eqv.toLinearMap eqv.ker
    let g : Fin s → EuclideanSpace ℝ (Fin r) := InnerProductSpace.gramSchmidt ℝ e
    let c : Fin s → Fin s → ℝ := fun a b ↦
      inner ℝ (g b) (e a) / ‖g b‖ ^ 2
    let L : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun a b ↦
      if b = a then 1 else if b < a then c a b else 0
    have hL_tri : (Lᵀ).BlockTriangular id := by
      intro a b hab
      simp only [id_eq] at hab
      have hne : a ≠ b := ne_of_gt hab
      have hnlt : ¬ (a < b) := not_lt_of_gt hab
      simp [L, hne, hnlt]
    have hL_det : L.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hL_tri]
      simp [L]
    have he_decomp : ∀ a : Fin s, e a = g a + ∑ b ∈ Finset.Iio a, c a b • g b :=
      fun a ↦ InnerProductSpace.gramSchmidt_def'' ℝ e a
    have hG_eq : (Matrix.of fun a b ↦ f a ⬝ᵥ f b) =
        L * Matrix.diagonal (fun b ↦ ‖g b‖ ^ 2) * Lᵀ := by
      ext a₁ a₂
      simp only [Matrix.of_apply]
      have hdot : f a₁ ⬝ᵥ f a₂ = inner ℝ (e a₁) (e a₂) := by
        simp [e, eqv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hdot, he_decomp a₁, he_decomp a₂]
      have hg_orth : ∀ u v : Fin s, u ≠ v → inner ℝ (g u) (g v) = 0 :=
        fun u v huv ↦ InnerProductSpace.gramSchmidt_orthogonal ℝ e huv
      have hL_apply : ∀ a b : Fin s,
          L a b = (if b = a then 1 else 0) + (if b ∈ Finset.Iio a then c a b else 0) := by
        intro a b
        by_cases h1 : b = a
        · subst h1; simp [L]
        · by_cases h2 : b < a
          · simp [L, h1, h2]
          · simp [L, h1, h2]
      have hLHS : inner ℝ (g a₁ + ∑ b₁ ∈ Finset.Iio a₁, c a₁ b₁ • g b₁)
          (g a₂ + ∑ b₂ ∈ Finset.Iio a₂, c a₂ b₂ • g b₂) =
          ∑ b : Fin s, L a₁ b * (‖g b‖ ^ 2 * L a₂ b) := by
        have hexp : ∀ a : Fin s,
            g a + ∑ b ∈ Finset.Iio a, c a b • g b = ∑ b : Fin s, L a b • g b := by
          intro a
          have hsum : (∑ b : Fin s, L a b • g b) =
              (∑ b : Fin s, (if b = a then (1 : ℝ) else 0) • g b) +
              (∑ b : Fin s, (if b ∈ Finset.Iio a then c a b else 0) • g b) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hL_apply a b, add_smul]
          rw [hsum]
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hexp a₁, hexp a₂, sum_inner]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [inner_sum]
        have hsingle : (∑ b₂ : Fin s, inner ℝ (L a₁ b₁ • g b₁) (L a₂ b₂ • g b₂)) =
            inner ℝ (L a₁ b₁ • g b₁) (L a₂ b₁ • g b₁) := by
          refine Finset.sum_eq_single b₁ (fun b₂ _ hb₂ ↦ ?_) (fun h ↦ (h (Finset.mem_univ b₁)).elim)
          rw [real_inner_smul_left, real_inner_smul_right, hg_orth b₁ b₂ hb₂.symm, mul_zero,
            mul_zero]
        rw [hsingle, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      rw [hLHS, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det,
      Matrix.det_diagonal, one_mul, mul_one]
    refine Finset.prod_le_prod₀ (fun a _ ↦ sq_nonneg ‖g a‖) fun a _ ↦ ?_
    have horth_sum : inner ℝ (g a) (∑ b ∈ Finset.Iio a, c a b • g b) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [real_inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ e
        (ne_of_gt (Finset.mem_Iio.mp hb)), mul_zero]
    have hpyth : ‖e a‖ ^ 2 = ‖g a‖ ^ 2 + ‖∑ b ∈ Finset.Iio a, c a b • g b‖ ^ 2 := by
      rw [he_decomp a]
      simp only [sq, norm_add_mul_self_real, horth_sum]
      ring
    have he_normSq : ‖e a‖ ^ 2 = ∑ q : Fin r, f a q ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [e, eqv]
    linarith [sq_nonneg ‖∑ b ∈ Finset.Iio a, c a b • g b‖]
  · rw [gramMatrix_eq_mul_transpose]
    have h0 : (Matrix.of f * (Matrix.of f)ᵀ).det = 0 := by
      by_contra hne
      exact hli (Matrix.det_mul_transpose_ne_zero_iff.mp hne)
    rw [h0]
    exact hprod_nn

/-- Unweighted simple-blade volume inequality:
`‖x_1 ∧ ⋯ ∧ x_s‖_2^2 ≤ ∏ a, ‖x_a‖_2^2`. -/
theorem sum_plucker_sq_le_prod {r s : ℕ} (x : Fin s → Fin r → ℝ) :
    ∑ K : Set.powersetCard (Fin r) s, TauCeti.plucker x K ^ 2 ≤
      ∏ a : Fin s, ∑ q : Fin r, x a q ^ 2 := by
  have hG : (Matrix.of fun a b ↦ x a ⬝ᵥ x b) =
      Matrix.of fun a b ↦ weightedInner (fun _ ↦ 1) (x a) (x b) := by
    ext a b
    simp [weightedInner_def, dotProduct]
  have h1 : (∑ K : Set.powersetCard (Fin r) s, TauCeti.plucker x K ^ 2) =
      (Matrix.of fun a b ↦ x a ⬝ᵥ x b).det := by
    rw [hG, ← weightedBladeNormSq_ιMulti_eq_det (fun _ ↦ 1) x, weightedBladeNormSq_ιMulti_eq_sum]
    simp
  rw [h1]
  exact det_gram_le_prod_normSq x

/-- Singular-value-weighted simple-blade volume inequality:
when `∀ q, 0 ≤ σ q`, `‖x_1 ∧ ⋯ ∧ x_s‖_σ^2 ≤ ∏ a, ‖x_a‖_σ^2`. -/
theorem weightedBladeNormSq_ιMulti_le_prod {r s : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q)
    (x : Fin s → Fin r → ℝ) :
    weightedBladeNormSq σ s (_root_.exteriorPower.ιMulti ℝ s x) ≤
      ∏ a : Fin s, weightedNormSq σ (x a) := by
  let xtilde : Fin s → Fin r → ℝ := fun a q ↦ Real.sqrt (σ q) * x a q
  have hG : (Matrix.of fun a b ↦ weightedInner σ (x a) (x b)) =
      Matrix.of fun a b ↦ xtilde a ⬝ᵥ xtilde b := by
    ext a b
    simp only [Matrix.of_apply, weightedInner_def, dotProduct, xtilde]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc
      σ q * x a q * x b q = (Real.sqrt (σ q) * Real.sqrt (σ q)) * x a q * x b q := by
        rw [Real.mul_self_sqrt (hσ q)]
      _ = Real.sqrt (σ q) * x a q * (Real.sqrt (σ q) * x b q) := by ring
  have hnorm : ∀ a : Fin s, (∑ q : Fin r, xtilde a q ^ 2) = weightedNormSq σ (x a) := by
    intro a
    rw [weightedNormSq_eq_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [xtilde, mul_pow, Real.sq_sqrt (hσ q)]
  rw [weightedBladeNormSq_ιMulti_eq_det, hG]
  calc
    (Matrix.of fun a b ↦ xtilde a ⬝ᵥ xtilde b).det
        ≤ ∏ a : Fin s, ∑ q : Fin r, xtilde a q ^ 2 := det_gram_le_prod_normSq xtilde
    _ = ∏ a : Fin s, weightedNormSq σ (x a) :=
        Finset.prod_congr rfl fun a _ ↦ hnorm a

end HadamardGram

section ResidualFormula

/-- CUR skeleton residual `A - A(:, J) * A(I, J)⁻¹ * A(I, :)` for ordered pivot tuples
`I : Fin k → Fin n` and `J : Fin k → Fin m`. -/
@[expose] noncomputable def curResidual {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) : Matrix (Fin n) (Fin m) ℝ :=
  A - A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id

theorem curResidual_def {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) :
    curResidual A I J = A - A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id := rfl

@[simp]
theorem curResidual_apply {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) (ℓ : Fin n) (p : Fin m) :
    curResidual A I J ℓ p =
      A ℓ p - (A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id) ℓ p := rfl

/-- Normalized pivot cross-Gram block `S̄_{ab} = ⟨û_{i_a}, v̂_{j_b}⟩_σ`. -/
@[expose] noncomputable def normalizedPivotBlock {n m r k : ℕ} (σ : Fin r → ℝ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ weightedInner σ (normalizedVec σ (u (I a))) (normalizedVec σ (v (J b)))

theorem normalizedPivotBlock_def {n m r k : ℕ} (σ : Fin r → ℝ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) :
    normalizedPivotBlock σ u v I J =
      Matrix.of fun a b ↦
        weightedInner σ (normalizedVec σ (u (I a))) (normalizedVec σ (v (J b))) := rfl

@[simp]
theorem normalizedPivotBlock_apply {n m r k : ℕ} (σ : Fin r → ℝ)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) (a b : Fin k) :
    normalizedPivotBlock σ u v I J a b = weightedCos σ (u (I a)) (v (J b)) := by
  simp [normalizedPivotBlock, weightedInner_normalizedVec]

private lemma snoc_castAdd_one {α : Type*} {k : ℕ} (f : Fin k → α) (x : α) (a : Fin k) :
    Fin.snoc (α := fun _ ↦ α) f x (Fin.castAdd 1 a) = f a := by
  change Fin.snoc (α := fun _ ↦ α) f x a.castSucc = f a
  simp

private lemma snoc_natAdd_zero {α : Type*} {k : ℕ} (f : Fin k → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) f x (Fin.natAdd k (0 : Fin 1)) = x := by
  have h : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext rfl
  rw [h, Fin.snoc_last]

/-- Determinant of the `(k + 1) × (k + 1)` bordered pivot submatrix equals
`det A(I, J) * (A - A(:, J) A(I, J)⁻¹ A(I, :))_{ℓ, p}` (Schur complement identity). -/
theorem det_appendPivot_eq_det_mul_curResidual {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (ℓ : Fin n) (p : Fin m) :
    (A.submatrix (Fin.snoc I ℓ) (Fin.snoc J p)).det =
      (A.submatrix I J).det * curResidual A I J ℓ p := by
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hre : ((A.submatrix (Fin.snoc I ℓ) (Fin.snoc J p)).reindex e.symm e.symm).det =
      (A.submatrix (Fin.snoc I ℓ) (Fin.snoc J p)).det :=
    Matrix.det_reindex_self e.symm _
  have hblock : (A.submatrix (Fin.snoc I ℓ) (Fin.snoc J p)).reindex e.symm e.symm =
      Matrix.fromBlocks (A.submatrix I J)
        (A.submatrix I (fun _ : Fin 1 ↦ p))
        (A.submatrix (fun _ : Fin 1 ↦ ℓ) J)
        (Matrix.of fun (_ _ : Fin 1) ↦ A ℓ p) := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · simp [e, snoc_castAdd_one]
    · obtain rfl : b = 0 := Subsingleton.elim b 0
      simp [e, snoc_castAdd_one, snoc_natAdd_zero]
    · obtain rfl : a = 0 := Subsingleton.elim a 0
      simp [e, snoc_castAdd_one, snoc_natAdd_zero]
    · obtain rfl : a = 0 := Subsingleton.elim a 0
      obtain rfl : b = 0 := Subsingleton.elim b 0
      simp [e, snoc_natAdd_zero]
  have invS : Invertible (A.submatrix I J) := Matrix.invertibleOfIsUnitDet _ hS
  have hschur := Matrix.det_fromBlocks₁₁ (A.submatrix I J)
    (A.submatrix I (fun _ : Fin 1 ↦ p))
    (A.submatrix (fun _ : Fin 1 ↦ ℓ) J)
    (Matrix.of fun (_ _ : Fin 1) ↦ A ℓ p)
  rw [← hre, hblock, hschur]
  congr 1
  rw [Matrix.det_unique]
  simp only [Fin.default_eq_zero, Fin.isValue, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.of_apply, curResidual_apply, Matrix.mul_apply, Matrix.invOf_eq_nonsing_inv, id_eq]

/-- Unnormalized exterior-algebraic formula for the CUR residual entry `E_{ℓ, p}`:
when `A_{ij} = ⟨u_i, v_j⟩_σ` and `A(I, J)` is nonsingular,
`E_{ℓ, p} = ⟨u_I ∧ u_ℓ, v_J ∧ v_p⟩_σ / det A(I, J)`. -/
theorem curResidual_eq_weightedBladeInner_div_det {n m r k : ℕ}
    (σ : Fin r → ℝ) (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (ℓ : Fin n) (p : Fin m) :
    curResidual A I J ℓ p =
      weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (u ∘ I) (u ℓ)))
        (_root_.exteriorPower.ιMulti ℝ (k + 1) (Fin.snoc (v ∘ J) (v p))) /
        (A.submatrix I J).det := by
  let u' : Fin (k + 1) → Fin r → ℝ := Fin.snoc (u ∘ I) (u ℓ)
  let v' : Fin (k + 1) → Fin r → ℝ := Fin.snoc (v ∘ J) (v p)
  have hgram : (A.submatrix (Fin.snoc I ℓ) (Fin.snoc J p)) =
      Matrix.of fun a b ↦ weightedInner σ (u' a) (v' b) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hA]
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
      simp [u', v']
  change curResidual A I J ℓ p =
    weightedBladeInner σ (k + 1)
      (_root_.exteriorPower.ιMulti ℝ (k + 1) u')
      (_root_.exteriorPower.ιMulti ℝ (k + 1) v') / (A.submatrix I J).det
  rw [weightedBladeInner_ιMulti_eq_det, ← hgram,
    det_appendPivot_eq_det_mul_curResidual A I J hS ℓ p,
    mul_div_cancel_left₀ _ hS.ne_zero]

/-- Determinant relation between the pivot block `S = A(I, J)` and the normalized pivot block
`S̄_{ab} = cos ∠_σ(u_{i_a}, v_{j_b})`:
`det S = (∏ a, ‖u_{i_a}‖_σ) * (∏ b, ‖v_{j_b}‖_σ) * det S̄`. -/
theorem det_submatrix_eq_prod_norm_mul_det_normalizedPivotBlock {n m r k : ℕ}
    (σ : Fin r → ℝ) (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m)
    (hu : ∀ a, weightedNorm σ (u (I a)) ≠ 0) (hv : ∀ b, weightedNorm σ (v (J b)) ≠ 0) :
    (A.submatrix I J).det =
      (∏ a : Fin k, weightedNorm σ (u (I a))) *
      (∏ b : Fin k, weightedNorm σ (v (J b))) *
      (normalizedPivotBlock σ u v I J).det := by
  let nu : Fin k → ℝ := fun a ↦ weightedNorm σ (u (I a))
  let nv : Fin k → ℝ := fun b ↦ weightedNorm σ (v (J b))
  have hmat : A.submatrix I J =
      Matrix.diagonal nu * normalizedPivotBlock σ u v I J * Matrix.diagonal nv := by
    ext a b
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Matrix.submatrix_apply, hA, normalizedPivotBlock_def, Matrix.of_apply,
      normalizedVec_def, weightedInner_smul_left, weightedInner_smul_right, nu, nv]
    have ha : weightedNorm σ (u (I a)) ≠ 0 := hu a
    have hb : weightedNorm σ (v (J b)) ≠ 0 := hv b
    field_simp
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  ring

/-- Normalized exterior-algebraic formula for the CUR residual entry `E_{ℓ, p}`:
`E_{ℓ, p} = (‖u_ℓ‖_σ ‖v_p‖_σ ⟨û_I ∧ û_ℓ, v̂_J ∧ v̂_p⟩_σ) / det S̄`. -/
theorem curResidual_eq_normalized_weightedBladeInner_div_det {n m r k : ℕ}
    (σ : Fin r → ℝ) (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (I : Fin k → Fin n) (J : Fin k → Fin m) (hS : IsUnit (A.submatrix I J).det)
    (huI : ∀ a, weightedNorm σ (u (I a)) ≠ 0) (hvJ : ∀ b, weightedNorm σ (v (J b)) ≠ 0)
    (ℓ : Fin n) (p : Fin m)
    (huℓ : weightedNorm σ (u ℓ) ≠ 0) (hvp : weightedNorm σ (v p) ≠ 0) :
    curResidual A I J ℓ p =
      (weightedNorm σ (u ℓ) * weightedNorm σ (v p) *
        weightedBladeInner σ (k + 1)
          (_root_.exteriorPower.ιMulti ℝ (k + 1)
            (Fin.snoc (normalizedVec σ ∘ u ∘ I) (normalizedVec σ (u ℓ))))
          (_root_.exteriorPower.ιMulti ℝ (k + 1)
            (Fin.snoc (normalizedVec σ ∘ v ∘ J) (normalizedVec σ (v p))))) /
        (normalizedPivotBlock σ u v I J).det := by
  have hraw := curResidual_eq_weightedBladeInner_div_det σ u v A hA I J hS ℓ p
  have hdet := det_submatrix_eq_prod_norm_mul_det_normalizedPivotBlock σ u v A hA I J huI hvJ
  let nu : Fin (k + 1) → ℝ := Fin.snoc (fun a ↦ weightedNorm σ (u (I a))) (weightedNorm σ (u ℓ))
  let nv : Fin (k + 1) → ℝ := Fin.snoc (fun b ↦ weightedNorm σ (v (J b))) (weightedNorm σ (v p))
  let u0 : Fin (k + 1) → Fin r → ℝ := Fin.snoc (u ∘ I) (u ℓ)
  let v0 : Fin (k + 1) → Fin r → ℝ := Fin.snoc (v ∘ J) (v p)
  let uhat : Fin (k + 1) → Fin r → ℝ :=
    Fin.snoc (normalizedVec σ ∘ u ∘ I) (normalizedVec σ (u ℓ))
  let vhat : Fin (k + 1) → Fin r → ℝ :=
    Fin.snoc (normalizedVec σ ∘ v ∘ J) (normalizedVec σ (v p))
  have hnum_mat : (Matrix.of fun a b : Fin (k + 1) ↦ weightedInner σ (u0 a) (v0 b)) =
      Matrix.diagonal nu *
        (Matrix.of fun a b : Fin (k + 1) ↦ weightedInner σ (uhat a) (vhat b)) *
        Matrix.diagonal nv := by
    ext a b
    have hus : u0 a = nu a • uhat a := by
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp [u0, nu, uhat, normalizedVec_def, smul_smul, mul_inv_cancel₀ huℓ]
      · simp [u0, nu, uhat, normalizedVec_def, smul_smul, mul_inv_cancel₀ (huI i)]
    have hvs : v0 b = nv b • vhat b := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · simp [v0, nv, vhat, normalizedVec_def, smul_smul, mul_inv_cancel₀ hvp]
      · simp [v0, nv, vhat, normalizedVec_def, smul_smul, mul_inv_cancel₀ (hvJ j)]
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Matrix.of_apply]
    rw [hus, hvs, weightedInner_smul_left, weightedInner_smul_right]
    ring
  have hnum : weightedBladeInner σ (k + 1)
      (_root_.exteriorPower.ιMulti ℝ (k + 1) u0)
      (_root_.exteriorPower.ιMulti ℝ (k + 1) v0) =
      ((∏ a : Fin k, weightedNorm σ (u (I a))) * weightedNorm σ (u ℓ)) *
      ((∏ b : Fin k, weightedNorm σ (v (J b))) * weightedNorm σ (v p)) *
      weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) uhat)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) vhat) := by
    rw [weightedBladeInner_ιMulti_eq_det, hnum_mat, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, ← weightedBladeInner_ιMulti_eq_det]
    have hpu : (∏ a : Fin (k + 1), nu a) =
        (∏ a : Fin k, weightedNorm σ (u (I a))) * weightedNorm σ (u ℓ) := by
      rw [Fin.prod_univ_castSucc]
      simp [nu]
    have hpv : (∏ b : Fin (k + 1), nv b) =
        (∏ b : Fin k, weightedNorm σ (v (J b))) * weightedNorm σ (v p) := by
      rw [Fin.prod_univ_castSucc]
      simp [nv]
    rw [hpu, hpv]
    ring
  have hpu_ne : (∏ a : Fin k, weightedNorm σ (u (I a))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ huI a
  have hpv_ne : (∏ b : Fin k, weightedNorm σ (v (J b))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ hvJ b
  change curResidual A I J ℓ p =
    (weightedNorm σ (u ℓ) * weightedNorm σ (v p) *
      weightedBladeInner σ (k + 1)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) uhat)
        (_root_.exteriorPower.ιMulti ℝ (k + 1) vhat)) /
      (normalizedPivotBlock σ u v I J).det
  change curResidual A I J ℓ p =
    weightedBladeInner σ (k + 1)
      (_root_.exteriorPower.ιMulti ℝ (k + 1) u0)
      (_root_.exteriorPower.ιMulti ℝ (k + 1) v0) / (A.submatrix I J).det at hraw
  rw [hraw, hnum, hdet]
  field_simp

end ResidualFormula

end

end Papers.arxiv_2609_17947
