module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, "Vector Invariance and
   Structural Closure of Julia-Type Iterations in Clifford Algebra", arXiv:2605.20252 (v1),
   https://arxiv.org/abs/2605.20252v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20252.Defs

/-!
# Explicit Low-Dimensional Cases (`ℝ²` and `ℝ³`)

This module formalizes Section 2 (*Explicit Low-Dimensional Cases*) of Orgest Zaka's
*Vector Invariance and Structural Closure of Julia-Type Iterations in Clifford Algebra*
(`arXiv:2605.20252v1`), establishing the explicit `p = 2` coordinate formulas, trivector
cancellation in `ℝ³`, and vector invariance for all exponents `p ≥ 2` in `ℝ²` and `ℝ³`.

## Main declarations

- `Papers.arxiv_2605_20252.cliffordJulia_sq_coord_real2`,
  `Papers.arxiv_2605_20252.cliffordJulia_sq_real2`: explicit `p = 2` coordinate expansion in
  `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), reproducing complex squaring `(x₀ + i x₁)²`.
- `Papers.arxiv_2605_20252.proposition1_vectorInvariance_real2`: Proposition 1 (Vector
  Invariance in `ℝ²`) for all `x, n, c ∈ ℝ²` with `‖n‖ = 1` and `p ≥ 2`.
- `Papers.arxiv_2605_20252.cliffordJulia_trivector_cancel_real3`,
  `Papers.arxiv_2605_20252.cliffordJulia_sq_coord_real3`,
  `Papers.arxiv_2605_20252.cliffordJulia_sq_real3`: trivector antisymmetry cancellation and
  explicit `p = 2` coordinate expansion in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`).
- `Papers.arxiv_2605_20252.proposition2_vectorInvariance_real3`: Proposition 2 (Vector
  Invariance in `ℝ³`) for all `x, n, c ∈ ℝ³` with `‖n‖ = 1` and `p ≥ 2`.

## Source correspondence

- `Zaka_Paper_15_May_2026..tex` (Section 2, lines 126–670):
  - Lines 140–349 (`Proposition [Vector Invariance in \mathbb{R}^2]`):
    `cliffordJulia_sq_coord_real2`, `cliffordJulia_sq_real2`, `proposition1_vectorInvariance_real2`.
  - Lines 352–667 (`Proposition [Vector Invariance in \mathbb{R}^3]`):
    `cliffordJulia_trivector_cancel_real3`, `cliffordJulia_sq_coord_real3`,
    `cliffordJulia_sq_real3`, `proposition2_vectorInvariance_real3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_20252

section Real2

/-- Explicit `p = 2` coordinate formula in `ℝ²` along the first standard orthonormal basis
vector `e₀ = EuclideanSpace.basisFun (Fin 2) ℝ 0`:
`(ι Q x * ι Q e₀) ^ 2 * ι Q e₀ = (x 0 ^ 2 - x 1 ^ 2) • ι Q e₀ + (2 * x 0 * x 1) • ι Q e₁`. -/
theorem cliffordJulia_sq_coord_real2 (x : EuclideanSpace ℝ (Fin 2)) :
    (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2))) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ^ 2 *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      (x 0 ^ 2 - x 1 ^ 2) •
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      (2 * x 0 * x 1) •
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  have h :=
    CliffordAlgebra.sandwich_orthonormalBasis_eq (EuclideanSpace.basisFun (Fin 2) ℝ) 0 x
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.sum_singleton, Finset.sum_singleton] at h
  simpa only [EuclideanSpace.inner_basisFun_real, smul_smul, mul_assoc] using h

/-- Vector-level `p = 2` coordinate formula for `cliffordJulia` in `ℝ²` along `e₀`:
`cliffordJulia e₀ c 2 x = (x 0 ^ 2 - x 1 ^ 2) • e₀ + (2 * x 0 * x 1) • e₁ + c`. -/
theorem cliffordJulia_sq_real2 (x c : EuclideanSpace ℝ (Fin 2)) :
    cliffordJulia (EuclideanSpace.basisFun (Fin 2) ℝ 0) c 2 x =
      (x 0 ^ 2 - x 1 ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (2 * x 0 * x 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 + c := by
  refine (eq_cliffordJulia_of_ι_eq ?_).symm
  rw [cliffordJuliaCl_apply, cliffordJulia_sq_coord_real2, map_add, map_add, map_smul, map_smul]

/-- **Proposition 1 (Vector Invariance in `ℝ²`)**: for all `x, n, c ∈ ℝ²` with `n` a unit
vector (`‖n‖ = 1`, equivalently `ι Q n * ι Q n = 1` via `CliffordAlgebra.norm_eq_one_iff_ι_sq_one`)
and every integer `p ≥ 2`, `(ι Q x * ι Q n) ^ p * ι Q n` and `cliffordJuliaCl n c p x` belong to
the grade-1 vector subspace `LinearMap.range (ι Q)`, `cliffordJulia n c p : ℝ² → ℝ²` realizes the
map faithfully, and every iterate of `cliffordJuliaOrbit n c p x` remains inside `ℝ²`. -/
theorem proposition1_vectorInvariance_real2
    (x n c : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) (p : ℕ) (hp : 2 ≤ p) :
    (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2))) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2))) n) ^ p *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2))) n ∈
      LinearMap.range
        (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))) ∧
    cliffordJuliaCl n c p x ∈
      LinearMap.range
        (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))) ∧
    CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))
        (cliffordJulia n c p x) =
      cliffordJuliaCl n c p x ∧
    ∀ k : ℕ,
      cliffordJuliaClOrbit n c p x k ∈
        LinearMap.range
          (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))) ∧
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))
          (cliffordJuliaOrbit n c p x k) =
        cliffordJuliaClOrbit n c p x k := by
  have hpow := pow_ι_mul_ι_mul_ι_mem_range_ι_of_two_le x n hn p hp
  have hf :
      cliffordJuliaCl n c p x ∈
        LinearMap.range
          (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 2)))) := by
    rw [cliffordJuliaCl_apply]
    exact Submodule.add_mem _ hpow (LinearMap.mem_range_self _ c)
  refine ⟨hpow, hf, ι_cliffordJulia n c p x, fun k ↦ ?_⟩
  rw [← ι_cliffordJuliaOrbit]
  exact ⟨LinearMap.mem_range_self _ _, rfl⟩

end Real2

section Real3

/-- Trivector cancellation identity in `ℝ³`: for standard orthonormal basis vectors
`e₀, e₁, e₂`, `(bivector Q e₂ e₀) * ι Q e₁ + (bivector Q e₁ e₀) * ι Q e₂ = 0`. -/
theorem cliffordJulia_trivector_cancel_real3 :
    CliffordAlgebra.bivector (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
    CliffordAlgebra.bivector (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.basisFun (Fin 3) ℝ 1)
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 :=
  CliffordAlgebra.bivector_orthonormalBasis_mul_ι_add_symm
    (EuclideanSpace.basisFun (Fin 3) ℝ) (by decide) (by decide) (by decide)

/-- Explicit `p = 2` coordinate formula in `ℝ³` along `e₀`:
`(ι Q x * ι Q e₀) ^ 2 * ι Q e₀ =
  (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) • ι Q e₀ + (2 * x 0 * x 1) • ι Q e₁ +
    (2 * x 0 * x 2) • ι Q e₂`. -/
theorem cliffordJulia_sq_coord_real3 (x : EuclideanSpace ℝ (Fin 3)) :
    (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace.basisFun (Fin 3) ℝ 0)) ^ 2 *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) •
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
      (2 * x 0 * x 1) •
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
      (2 * x 0 * x 2) •
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  have h :=
    CliffordAlgebra.sandwich_orthonormalBasis_eq (EuclideanSpace.basisFun (Fin 3) ℝ) 0 x
  have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [herase, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h
  simp only [EuclideanSpace.inner_basisFun_real, smul_add, smul_smul] at h
  rw [h, sub_add_eq_sub_sub, add_assoc, mul_assoc 2 (x 0) (x 1), mul_assoc 2 (x 0) (x 2)]

/-- Vector-level `p = 2` coordinate formula for `cliffordJulia` in `ℝ³` along `e₀`. -/
theorem cliffordJulia_sq_real3 (x c : EuclideanSpace ℝ (Fin 3)) :
    cliffordJulia (EuclideanSpace.basisFun (Fin 3) ℝ 0) c 2 x =
      (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (2 * x 0 * x 1) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        (2 * x 0 * x 2) • EuclideanSpace.basisFun (Fin 3) ℝ 2 + c := by
  refine (eq_cliffordJulia_of_ι_eq ?_).symm
  rw [cliffordJuliaCl_apply, cliffordJulia_sq_coord_real3, map_add, map_add, map_add,
    map_smul, map_smul, map_smul]

/-- **Proposition 2 (Vector Invariance in `ℝ³`)**: for all `x, n, c ∈ ℝ³` with `n` a unit
vector (`‖n‖ = 1`, equivalently `ι Q n * ι Q n = 1` via `CliffordAlgebra.norm_eq_one_iff_ι_sq_one`)
and every integer `p ≥ 2`, `(ι Q x * ι Q n) ^ p * ι Q n` and `cliffordJuliaCl n c p x` belong to
the grade-1 vector subspace `LinearMap.range (ι Q)` of `CliffordAlgebra (QuadraticForm.ofRealInner
ℝ³)`, and `cliffordJulia n c p : ℝ³ → ℝ³` realizes the operator faithfully. -/
theorem proposition2_vectorInvariance_real3
    (x n c : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (p : ℕ) (hp : 2 ≤ p) :
    (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) x *
        CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) n) ^ p *
      CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) n ∈
      LinearMap.range
        (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))) ∧
    cliffordJuliaCl n c p x ∈
      LinearMap.range
        (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))) ∧
    CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))
        (cliffordJulia n c p x) =
      cliffordJuliaCl n c p x := by
  have hpow := pow_ι_mul_ι_mul_ι_mem_range_ι_of_two_le x n hn p hp
  have hf :
      cliffordJuliaCl n c p x ∈
        LinearMap.range
          (CliffordAlgebra.ι (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))) := by
    rw [cliffordJuliaCl_apply]
    exact Submodule.add_mem _ hpow (LinearMap.mem_range_self _ c)
  exact ⟨hpow, hf, ι_cliffordJulia n c p x⟩

end Real3

end Papers.arxiv_2605_20252
