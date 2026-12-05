module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniele A. Di Pietro, Simon Mendez,
Aurelio E. Spadotto, "Numerical simulation of biological capsules based on interface-fitted
polygonal meshes", arXiv:2610.18172 (v1), https://arxiv.org/abs/2610.18172.
Original paper copyright (c) 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete Polygonal Membrane Spaces, Mass Matrix, and Elastic/Bending Forces

Discretization of closed planar capsule membranes as cyclic polygonal chains `\Gamma` from
Section 3.1 of Di Pietro, Mendez, and Spadotto
(`arXiv:2610.18172v1`): broken `\mathcal{P}^0(\Gamma, E)` and continuous nodal
`\mathbb{P}^1(\Gamma, E)` spaces, piecewise-constant intrinsic gradients, exact and
mass-lumped curvilinear `L^2(\Gamma)` inner products via the consistent tridiagonal mass matrix
`M_\Gamma`, discrete elastic strain force density `f_{\mathrm{str},h}` and Remark 1 spring-model
equivalence, discrete intrinsic Laplace operator `\Delta_\Gamma` with Remark 2 tridiagonal and
mass-lumped discrete curvature, and discrete bending/total membrane force densities
`f_{\mathrm{bnd},h}` and `f_\Gamma`.

## Main declarations

- **Polygonal chain geometry**: `polyEdgeVec`, `polyEdgeLen`, `HasPositiveEdgeLengths`,
  `polyUnitTangent`, `sum_polyEdgeVec`, `norm_polyUnitTangent`, `inner_polyUnitTangent_self`.
- **Discrete spaces & intrinsic gradients**: `Poly0Gamma`, `P1Gamma`, `polyOuter`,
  `discreteGradScalar`, `discreteGradVec`, `discreteGradVec_add`, `discreteGradVec_smul`.
- **Curvilinear `L^2(\Gamma)` inner products & mass matrix**: `p0L2InnerVec`, `p0L2InnerTensor`,
  `p1L2InnerVec`, `p1L2InnerVec_symm`, `p1L2InnerVec_self_nonneg`, `p1L2InnerVec_self_pos`,
  `p1MassMatrix`, `p1MassMatrix_isSymm`, `rowSum_p1MassMatrix`, `p1L2InnerVec_eq_massMatrix`,
  `posDef_p1MassMatrix`, `isUnit_p1MassMatrix`, `massMatrixSolve`,
  `p1L2InnerVec_massMatrixSolve`.
- **Discrete elastic force & Remark 1**: `nodalSpringForce`, `sum_nodalSpringForce`,
  `discreteStrainStress`, `discreteStrainForce`, `p1L2InnerVec_discreteStrainForce`,
  `p1L2InnerVec_discreteStrainForce_single`.
- **Discrete intrinsic Laplacian, Remark 2 & bending force**: `discreteLaplacianRHS`,
  `discreteIntrinsicLaplacian`, `p1L2InnerVec_discreteIntrinsicLaplacian`,
  `p1L2InnerVec_discreteIntrinsicLaplacian_symm`,
  `p1L2InnerVec_discreteIntrinsicLaplacian_self_nonpos`,
  `p1L2InnerVec_discreteIntrinsicLaplacian_self_eq_zero_iff`,
  `discreteIntrinsicLaplacian_tridiagonal_system`, `lumpedCurvatureVec`,
  `lumpedCurvatureVec_balance`, `sum_lumpedCurvatureVec_weighted`, `discreteVertexNormal`,
  `norm_discreteVertexNormal`, `discreteBendingForce`, `discreteMembraneForce`.

## Source correspondence

- `capsHHO.tex`, Section 3.1 (`\label{subsec:intf.disc}`,
  lines 435-520), Equations `\label{eq:f.str.h}`,
  and Remarks 1 and 2.

## Formalization Notes

1. **Discrete bending force normal factor (`\label{eq:f.bnd.h}`, line 501)**: printed as
   `\lambda_{\mathrm{bnd}}(\|(\Delta_\Gamma \Gamma)_V\|^3 + \frac{1}{2}(\Delta_\Gamma^2 \Gamma)_V)`,
   adding the scalar `\|(\Delta_\Gamma \Gamma)_V\|^3` directly to the vector
   `\frac{1}{2}(\Delta_\Gamma^2 \Gamma)_V \in \mathbb{R}^2` without multiplying the cubic
   curvature term by the unit vertex normal `\hat{n}_V` (cf. `\label{eq:f.bnd}` at line 351).
   Formalized in `discreteBendingForce` with `discreteVertexNormal`; see
   `bending_force_missing_normal_counterexample`.
2. **Remark 2 tridiagonal off-diagonal weight & mass-lumped sign (lines 509 & 513)**: line 509
   prints `\frac{1}{6}|E^{(+)}|\hat{k}_{(-)}` instead of `\frac{1}{6}|E^{(-)}|\hat{k}_{(-)}`
   (`discreteIntrinsicLaplacian_tridiagonal_system`,
   `remark2_tridiagonal_left_weight_counterexample`), and line 513 prints
   `\hat{t}_{(+)} - \hat{t}_{(+)} = 0` instead of `\hat{t}_{(+)} - \hat{t}_{(-)}`
   (`lumpedCurvatureVec_balance`, `remark2_lumped_tangent_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2610_18172

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private noncomputable def polyPlaneVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]
private lemma polyNormSqPlaneVec (x y : ℝ) : ‖polyPlaneVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [polyPlaneVec, Real.norm_eq_abs, sq_abs]
private noncomputable def polyOutwardNormalRot (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := polyPlaneVec (v 1) (-v 0)
private lemma norm_polyOutwardNormalRot (v : EuclideanSpace ℝ (Fin 2)) :
    ‖polyOutwardNormalRot v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [polyOutwardNormalRot, polyNormSqPlaneVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, add_comm]
private lemma inner_polyOutwardNormalRot_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪polyOutwardNormalRot v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [polyOutwardNormalRot, polyPlaneVec, mul_comm]

private lemma finRotate_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : finRotate N i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [finRotate_apply]; intro heq
  have h1 : (1 : Fin (m + 1)) = 0 := by simpa [add_comm] using congrArg (· - i) heq
  have hval := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma finRotate_ne_symm {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    finRotate N i ≠ (finRotate N).symm i := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  intro h
  have h2 : finRotate (m + 1) (finRotate (m + 1) i) = i := by rw [h, Equiv.apply_symm_apply]
  rw [finRotate_apply, finRotate_apply] at h2
  have htwo : (1 + 1 : Fin (m + 1)) = 0 := by
    have := congrArg (· - i) h2; simpa [add_assoc, add_left_comm, add_comm] using this
  have hval := congrArg Fin.val htwo
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
    Nat.mod_eq_of_lt (show 1 < m + 1 by omega),
    Nat.mod_eq_of_lt (show 1 + 1 < m + 1 by omega)] at hval; omega

private lemma finRotate_symm_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (finRotate N).symm i ≠ i := fun h ↦
  finRotate_ne_self hN i ((Equiv.symm_apply_eq (finRotate N)).mp h).symm

private lemma sum_edge_diff_inner {N : ℕ} (w z : Fin N → EuclideanSpace ℝ (Fin 2)) :
    -(∑ i : Fin N, (⟪w i, z (finRotate N i)⟫_ℝ - ⟪w i, z i⟫_ℝ)) =
      ∑ i : Fin N, ⟪w i - w ((finRotate N).symm i), z i⟫_ℝ := by
  rw [Finset.sum_sub_distrib, neg_sub,
    ← Equiv.sum_comp (finRotate N).symm fun i ↦ ⟪w i, z (finRotate N i)⟫_ℝ]
  simp only [Equiv.apply_symm_apply, ← Finset.sum_sub_distrib, inner_sub_left]

/-! ### 1. Closed Polygonal Chain, Edge Lengths, and Unit Tangents -/

section PolygonalChain
variable {N : ℕ} (V : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N)

/-- Directed edge vector `E_i = V_{i+1} - V_i` of the closed cyclic polygonal chain `V`. -/
def polyEdgeVec : EuclideanSpace ℝ (Fin 2) := V (finRotate N i) - V i
theorem polyEdgeVec_def : polyEdgeVec V = fun i ↦ V (finRotate N i) - V i := by rfl
@[simp, grind =] theorem polyEdgeVec_apply : polyEdgeVec V i = V (finRotate N i) - V i := by rfl
/-- Euclidean edge length `|E_i| = ‖V_{i+1} - V_i‖`. -/
noncomputable def polyEdgeLen : ℝ := ‖polyEdgeVec V i‖
theorem polyEdgeLen_def : polyEdgeLen V = fun i ↦ ‖polyEdgeVec V i‖ := by rfl
@[simp, grind =] theorem polyEdgeLen_apply : polyEdgeLen V i = ‖V (finRotate N i) - V i‖ := by rfl
theorem polyEdgeLen_nonneg : 0 ≤ polyEdgeLen V i := norm_nonneg _
/-- Non-degeneracy predicate requiring every polygonal edge to have strictly positive length. -/
def HasPositiveEdgeLengths : Prop := ∀ j : Fin N, 0 < polyEdgeLen V j
theorem hasPositiveEdgeLengths_iff :
    HasPositiveEdgeLengths V ↔ ∀ j : Fin N, 0 < polyEdgeLen V j := by rfl
/-- Unit tangent vector `\hat{t}_i = |E_i|⁻¹ • (V_{i+1} - V_i)` along edge `E_i`. -/
noncomputable def polyUnitTangent : EuclideanSpace ℝ (Fin 2) :=
  (polyEdgeLen V i)⁻¹ • polyEdgeVec V i
theorem polyUnitTangent_def :
    polyUnitTangent V = fun i ↦ (polyEdgeLen V i)⁻¹ • polyEdgeVec V i := by rfl
@[simp, grind =] theorem polyUnitTangent_apply :
    polyUnitTangent V i = (polyEdgeLen V i)⁻¹ • (V (finRotate N i) - V i) := by rfl
/-- Along any non-degenerate edge `0 < |E_i|`, `‖\hat{t}_i‖ = 1`. -/
theorem norm_polyUnitTangent (h : 0 < polyEdgeLen V i) : ‖polyUnitTangent V i‖ = 1 := by
  rw [polyUnitTangent_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), polyEdgeLen_def]
  dsimp only; exact inv_mul_cancel₀ h.ne'
/-- Along any non-degenerate edge `0 < |E_i|`, `⟪\hat{t}_i, \hat{t}_i⟫ = 1`. -/
theorem inner_polyUnitTangent_self (h : 0 < polyEdgeLen V i) :
    ⟪polyUnitTangent V i, polyUnitTangent V i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_polyUnitTangent V i h, one_pow]
/-- Scaling the unit tangent by the edge length recovers the edge vector
`|E_i| • \hat{t}_i = E_i`. -/
theorem polyEdgeLen_smul_polyUnitTangent (h : 0 < polyEdgeLen V i) :
    polyEdgeLen V i • polyUnitTangent V i = polyEdgeVec V i := by
  rw [polyUnitTangent_def, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
/-- Telescoping edge-vector closure `∑_i (V_{i+1} - V_i) = 0` around a closed polygonal chain. -/
theorem sum_polyEdgeVec : ∑ j : Fin N, polyEdgeVec V j = 0 := by
  simp only [polyEdgeVec_apply, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate N) V, sub_self]
end PolygonalChain

/-! ### 2. Broken `P^0(\Gamma, E)` and Continuous Nodal `P^1(\Gamma, E)` Spaces -/

section DiscreteSpaces
/-- Piecewise-constant edge space `\mathcal{P}^0(\Gamma, E)` indexed by the `N` cyclic edges. -/
abbrev Poly0Gamma (N : ℕ) (E : Type*) : Type _ := Fin N → E
theorem poly0Gamma_def (N : ℕ) (E : Type*) : Poly0Gamma N E = (Fin N → E) := rfl
/-- Continuous piecewise-linear nodal space `\mathbb{P}^1(\Gamma, E)` parametrized by the `N`
vertex degrees of freedom. -/
abbrev P1Gamma (N : ℕ) (E : Type*) : Type _ := Fin N → E
theorem p1Gamma_def (N : ℕ) (E : Type*) : P1Gamma N E = (Fin N → E) := rfl
/-- Rank-one planar tensor product `(u ⊗ v)_{a b} = u_a v_b` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def polyOuter (u v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ u a * v b
theorem polyOuter_def (u v : EuclideanSpace ℝ (Fin 2)) :
    polyOuter u v = Matrix.of fun a b ↦ u a * v b := by rfl
@[simp, grind =] theorem polyOuter_apply (u v : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    polyOuter u v a b = u a * v b := by rfl

private lemma frobenius_inner_polyOuter (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪polyOuter u₁ v₁, polyOuter u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [Matrix.frobenius_inner_def, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, polyOuter_apply, Fin.sum_univ_two]; ring

variable {N : ℕ} (V : Fin N → EuclideanSpace ℝ (Fin 2))

/-- Piecewise-constant intrinsic tangential derivative `(\nabla_\Gamma z)|_{E_i}` of a scalar
nodal function `z ∈ \mathbb{P}^1(\Gamma, \mathbb{R})`. -/
noncomputable def discreteGradScalar (z : P1Gamma N ℝ) (i : Fin N) : ℝ :=
  (polyEdgeLen V i)⁻¹ * (z (finRotate N i) - z i)
theorem discreteGradScalar_def (z : P1Gamma N ℝ) :
    discreteGradScalar V z = fun i ↦ (polyEdgeLen V i)⁻¹ * (z (finRotate N i) - z i) := by rfl
@[simp, grind =] theorem discreteGradScalar_apply (z : P1Gamma N ℝ) (i : Fin N) :
    discreteGradScalar V z i = (polyEdgeLen V i)⁻¹ * (z (finRotate N i) - z i) := by rfl
/-- Piecewise-constant intrinsic gradient tensor
`(\nabla_\Gamma z)|_{E_i} = |E_i|⁻¹ (z_{i+1} - z_i) \otimes \hat{t}_i` of a vector nodal field
`z ∈ \mathbb{P}^1(\Gamma, \mathbb{R}^2)`. -/
noncomputable def discreteGradVec (z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  polyOuter ((polyEdgeLen V i)⁻¹ • (z (finRotate N i) - z i)) (polyUnitTangent V i)
theorem discreteGradVec_def (z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    discreteGradVec V z =
      fun i ↦ polyOuter ((polyEdgeLen V i)⁻¹ • (z (finRotate N i) - z i)) (polyUnitTangent V i) :=
  by rfl
@[simp, grind =] theorem discreteGradVec_apply (z : P1Gamma N (EuclideanSpace ℝ (Fin 2)))
    (i : Fin N) (a b : Fin 2) :
    discreteGradVec V z i a b =
      ((polyEdgeLen V i)⁻¹ • (z (finRotate N i) - z i)) a * polyUnitTangent V i b := by rfl
/-- Additivity of the discrete intrinsic gradient `z ↦ \nabla_\Gamma z`. -/
theorem discreteGradVec_add (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    discreteGradVec V (u + z) i = discreteGradVec V u i + discreteGradVec V z i := by
  ext a b; simp only [discreteGradVec_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.add_apply]; ring
/-- Homogeneity of the discrete intrinsic gradient `z ↦ \nabla_\Gamma (c • z)`. -/
theorem discreteGradVec_smul (c : ℝ) (z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    discreteGradVec V (c • z) i = c • discreteGradVec V z i := by
  ext a b; simp only [discreteGradVec_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.smul_apply]; ring
end DiscreteSpaces

/-! ### 3. Curvilinear `L^2(\Gamma)` Inner Products and Consistent Mass Matrix `M_\Gamma` -/

section InnerProductsAndMassMatrix
variable {N : ℕ} (V : Fin N → EuclideanSpace ℝ (Fin 2))

/-- Edge-wise `L^2(\Gamma)` inner product on `\mathcal{P}^0(\Gamma, \mathbb{R}^2)`. -/
noncomputable def p0L2InnerVec (p q : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ i : Fin N, polyEdgeLen V i * ⟪p i, q i⟫_ℝ
theorem p0L2InnerVec_def (p q : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p0L2InnerVec V p q = ∑ i : Fin N, polyEdgeLen V i * ⟪p i, q i⟫_ℝ := by rfl
@[simp, grind =] theorem p0L2InnerVec_apply (p q : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p0L2InnerVec V p q = ∑ i : Fin N, polyEdgeLen V i * ⟪p i, q i⟫_ℝ := by rfl
/-- Edge-wise Frobenius `L^2(\Gamma)` inner product on `\mathcal{P}^0(\Gamma, \mathbb{R}^{2×2})`. -/
noncomputable def p0L2InnerTensor (A B : Poly0Gamma N (Matrix (Fin 2) (Fin 2) ℝ)) : ℝ :=
  ∑ i : Fin N, polyEdgeLen V i * ⟪A i, B i⟫_ℝ
theorem p0L2InnerTensor_def (A B : Poly0Gamma N (Matrix (Fin 2) (Fin 2) ℝ)) :
    p0L2InnerTensor V A B = ∑ i : Fin N, polyEdgeLen V i * ⟪A i, B i⟫_ℝ := by rfl
@[simp, grind =] theorem p0L2InnerTensor_apply (A B : Poly0Gamma N (Matrix (Fin 2) (Fin 2) ℝ)) :
    p0L2InnerTensor V A B = ∑ i : Fin N, polyEdgeLen V i * ⟪A i, B i⟫_ℝ := by rfl
/-- Exact curvilinear `L^2(\Gamma)` inner product on `\mathbb{P}^1(\Gamma, \mathbb{R}^2)` via
Simpson/trapezoidal integration of affine edge interpolants. -/
noncomputable def p1L2InnerVec (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ i : Fin N, (polyEdgeLen V i / 6) *
    (2 * ⟪u i, z i⟫_ℝ + ⟪u i, z (finRotate N i)⟫_ℝ +
      ⟪u (finRotate N i), z i⟫_ℝ + 2 * ⟪u (finRotate N i), z (finRotate N i)⟫_ℝ)
theorem p1L2InnerVec_def (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V u z = ∑ i : Fin N, (polyEdgeLen V i / 6) *
      (2 * ⟪u i, z i⟫_ℝ + ⟪u i, z (finRotate N i)⟫_ℝ +
        ⟪u (finRotate N i), z i⟫_ℝ + 2 * ⟪u (finRotate N i), z (finRotate N i)⟫_ℝ) := by rfl
@[simp, grind =] theorem p1L2InnerVec_apply (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V u z = ∑ i : Fin N, (polyEdgeLen V i / 6) *
      (2 * ⟪u i, z i⟫_ℝ + ⟪u i, z (finRotate N i)⟫_ℝ +
        ⟪u (finRotate N i), z i⟫_ℝ + 2 * ⟪u (finRotate N i), z (finRotate N i)⟫_ℝ) := by rfl
/-- Symmetry `(u, z)_\Gamma = (z, u)_\Gamma` of the `\mathbb{P}^1(\Gamma)` inner product. -/
theorem p1L2InnerVec_symm (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V u z = p1L2InnerVec V z u := by
  simp only [p1L2InnerVec_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (u i) (z i), real_inner_comm (u i) (z (finRotate N i)),
    real_inner_comm (u (finRotate N i)) (z i),
    real_inner_comm (u (finRotate N i)) (z (finRotate N i))]; ring

private lemma quad_edge_form_eq_norm_sq (a b : EuclideanSpace ℝ (Fin 2)) :
    2 * ⟪a, a⟫_ℝ + ⟪a, b⟫_ℝ + ⟪b, a⟫_ℝ + 2 * ⟪b, b⟫_ℝ = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖a + b‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_add_sq_real a b, real_inner_comm b a]; ring

/-- Non-negativity `0 ≤ (u, u)_\Gamma` of the `\mathbb{P}^1(\Gamma)` quadratic form. -/
theorem p1L2InnerVec_self_nonneg (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ p1L2InnerVec V u u := by
  simp only [p1L2InnerVec_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [polyEdgeLen_nonneg V i]) ?_
  rw [quad_edge_form_eq_norm_sq]; positivity
/-- Strict positive definiteness `0 < (u, u)_\Gamma` for nonzero `u` on a polygonal chain with
strictly positive edge lengths. -/
theorem p1L2InnerVec_self_pos {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hV : HasPositiveEdgeLengths V) {u : P1Gamma N (EuclideanSpace ℝ (Fin 2))} (hu : u ≠ 0) :
    0 < p1L2InnerVec V u u := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, u i₀ ≠ 0 := Function.ne_iff.mp hu
  simp only [p1L2InnerVec_apply]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (by linarith [polyEdgeLen_nonneg V i]) ?_)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (by linarith [hV i₀]) ?_⟩
  · rw [quad_edge_form_eq_norm_sq]; positivity
  · rw [quad_edge_form_eq_norm_sq]
    have hpos : 0 < ‖u i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    have h1 : 0 ≤ ‖u (finRotate N i₀)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖u i₀ + u (finRotate N i₀)‖ ^ 2 := sq_nonneg _; linarith
/-- Consistent cyclic tridiagonal mass matrix `M_\Gamma ∈ \mathbb{R}^{N × N}` of
`\mathbb{P}^1(\Gamma)`. -/
noncomputable def p1MassMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if j = i then (polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 3 else 0) +
    (if j = (finRotate N).symm i then polyEdgeLen V ((finRotate N).symm i) / 6 else 0) +
    (if j = finRotate N i then polyEdgeLen V i / 6 else 0)
theorem p1MassMatrix_def :
    p1MassMatrix V = Matrix.of fun i j ↦
      (if j = i then (polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 3 else 0) +
      (if j = (finRotate N).symm i then polyEdgeLen V ((finRotate N).symm i) / 6 else 0) +
      (if j = finRotate N i then polyEdgeLen V i / 6 else 0) := by rfl
@[simp, grind =] theorem p1MassMatrix_apply (i j : Fin N) :
    p1MassMatrix V i j =
      (if j = i then (polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 3 else 0) +
      (if j = (finRotate N).symm i then polyEdgeLen V ((finRotate N).symm i) / 6 else 0) +
      (if j = finRotate N i then polyEdgeLen V i / 6 else 0) := by rfl
/-- Symmetry `M_\Gammaᵀ = M_\Gamma` of the consistent `\mathbb{P}^1(\Gamma)` mass matrix. -/
theorem p1MassMatrix_isSymm : (p1MassMatrix V).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, p1MassMatrix_apply]
  have h1 : (i = j) ↔ (j = i) := eq_comm
  have h2 : (i = (finRotate N).symm j) ↔ (j = finRotate N i) := by rw [Equiv.eq_symm_apply, eq_comm]
  have h3 : (i = finRotate N j) ↔ (j = (finRotate N).symm i) := by
    rw [← Equiv.symm_apply_eq, eq_comm]
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl, if_congr h3 rfl rfl,
    ite_congr rfl (fun hj : j = i ↦ by rw [hj]) (fun _ ↦ rfl),
    ite_congr rfl (fun hj : j = finRotate N i ↦ by rw [hj, Equiv.symm_apply_apply]) (fun _ ↦ rfl),
    ite_congr rfl (fun hj : j = (finRotate N).symm i ↦ by rw [hj]) (fun _ ↦ rfl)]; ring
/-- Action of row `i` of `M_\Gamma` on a nodal vector field `u : Fin N → E` for `3 ≤ N`. -/
theorem p1MassMatrix_smul_row {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hN : 3 ≤ N) (u : Fin N → E) (i : Fin N) :
    ∑ j : Fin N, p1MassMatrix V i j • u j =
      ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 3) • u i +
      (polyEdgeLen V ((finRotate N).symm i) / 6) • u ((finRotate N).symm i) +
      (polyEdgeLen V i / 6) • u (finRotate N i) := by
  have hd1 : (finRotate N).symm i ≠ i := finRotate_symm_ne_self (by omega) i
  have hd2 : finRotate N i ≠ i := finRotate_ne_self (by omega) i
  have hd3 : finRotate N i ≠ (finRotate N).symm i := finRotate_ne_symm hN i
  simp only [p1MassMatrix_apply, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Exact row-sum mass lumping `∑_j (M_\Gamma)_{i j} = (|E_{i-1}| + |E_i|) / 2` for `3 ≤ N`. -/
theorem rowSum_p1MassMatrix (hN : 3 ≤ N) (i : Fin N) :
    ∑ j : Fin N, p1MassMatrix V i j =
      (polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2 := by
  have h := p1MassMatrix_smul_row V hN (fun _ : Fin N ↦ (1 : ℝ)) i
  simp only [smul_eq_mul, mul_one] at h; linarith
/-- Matrix representation `(u, z)_\Gamma = ∑_i ⟪(M_\Gamma u)_i, z_i⟫` of the `\mathbb{P}^1(\Gamma)`
inner product for `3 ≤ N`. -/
theorem p1L2InnerVec_eq_massMatrix (hN : 3 ≤ N) (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V u z = ∑ i : Fin N, ⟪∑ j : Fin N, p1MassMatrix V i j • u j, z i⟫_ℝ := by
  simp only [p1MassMatrix_smul_row V hN, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib]
  have hshift : ∀ (c : ℝ → ℝ) (f : Fin N → ℝ),
      ∑ i : Fin N, c (polyEdgeLen V ((finRotate N).symm i)) * f i =
        ∑ i : Fin N, c (polyEdgeLen V i) * f (finRotate N i) := fun c f ↦ by
    rw [← Equiv.sum_comp (finRotate N) fun i ↦ c (polyEdgeLen V ((finRotate N).symm i)) * f i]
    simp only [Equiv.symm_apply_apply]
  have hdiag :
      ∑ i : Fin N,
          ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 3) * ⟪u i, z i⟫_ℝ =
        ∑ i : Fin N, (polyEdgeLen V ((finRotate N).symm i) / 3) * ⟪u i, z i⟫_ℝ +
        ∑ i : Fin N, (polyEdgeLen V i / 3) * ⟪u i, z i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiag, hshift (· / 3) (fun i ↦ ⟪u i, z i⟫_ℝ),
    hshift (· / 6) (fun i ↦ ⟪u ((finRotate N).symm i), z i⟫_ℝ)]
  simp only [p1L2InnerVec_apply, Equiv.symm_apply_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def scalarToPlaneP1 (v : Fin N → ℝ) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) := fun i ↦ polyPlaneVec (v i) 0
private lemma p1L2InnerVec_scalarToPlaneP1 (hN : 3 ≤ N) (v : Fin N → ℝ) :
    p1L2InnerVec V (scalarToPlaneP1 v) (scalarToPlaneP1 v) =
      ∑ i : Fin N, ∑ j : Fin N, v i * p1MassMatrix V i j * v j := by
  rw [p1L2InnerVec_eq_massMatrix V hN]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrhs : ∑ j : Fin N, v i * p1MassMatrix V i j * v j =
      v i * ∑ j : Fin N, p1MassMatrix V i j • v j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [smul_eq_mul]; ring
  rw [hrhs, p1MassMatrix_smul_row V hN, p1MassMatrix_smul_row V hN]
  simp only [scalarToPlaneP1, polyPlaneVec, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Positive definiteness of the consistent `\mathbb{P}^1(\Gamma)` mass matrix `M_\Gamma` for
`3 ≤ N` and non-degenerate edge lengths. -/
theorem posDef_p1MassMatrix (hN : 3 ≤ N) {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hV : HasPositiveEdgeLengths V) : (p1MassMatrix V).PosDef := by
  refine ⟨p1MassMatrix_isSymm V, fun v hv ↦ ?_⟩
  have hsum : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * p1MassMatrix V i j * xj) =
      ∑ i : Fin N, ∑ j : Fin N, v i * p1MassMatrix V i j * v j := by
    rw [Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum, ← p1L2InnerVec_scalarToPlaneP1 V hN]
  refine p1L2InnerVec_self_pos hV fun h0 ↦ hv (Finsupp.ext fun i ↦ ?_)
  have hi := congrArg (fun f ↦ f i 0) h0; simpa [scalarToPlaneP1, polyPlaneVec] using hi
/-- Invertibility `IsUnit M_\Gamma` of the consistent `\mathbb{P}^1(\Gamma)` mass matrix for
`3 ≤ N` and non-degenerate edge lengths. -/
theorem isUnit_p1MassMatrix (hN : 3 ≤ N) {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hV : HasPositiveEdgeLengths V) : IsUnit (p1MassMatrix V) :=
  (posDef_p1MassMatrix hN hV).isUnit
/-- Componentwise linear solve `M_\Gamma⁻¹ b` of a nodal load vector `b : Fin N → E`. -/
noncomputable def massMatrixSolve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Fin N → E) (i : Fin N) : E := ∑ j : Fin N, (p1MassMatrix V)⁻¹ i j • b j
theorem massMatrixSolve_def {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Fin N → E) :
    massMatrixSolve V b = fun i ↦ ∑ j : Fin N, (p1MassMatrix V)⁻¹ i j • b j := by rfl
@[simp, grind =] theorem massMatrixSolve_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Fin N → E) (i : Fin N) :
    massMatrixSolve V b i = ∑ j : Fin N, (p1MassMatrix V)⁻¹ i j • b j := by rfl
/-- Left inverse property `∑_j (M_\Gamma)_{i j} • (M_\Gamma⁻¹ b)_j = b_i` when `M_\Gamma` is
invertible. -/
theorem massMatrix_smul_massMatrixSolve {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hM : IsUnit (p1MassMatrix V))
    (b : Fin N → E) (i : Fin N) :
    ∑ j : Fin N, p1MassMatrix V i j • massMatrixSolve V b j = b i := by
  simp only [massMatrixSolve_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hmul : p1MassMatrix V * (p1MassMatrix V)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (p1MassMatrix V)).mp hM)
  have hrow : ∀ k : Fin N,
      ∑ j : Fin N, (p1MassMatrix V i j * (p1MassMatrix V)⁻¹ j k) • b k =
        (1 : Matrix (Fin N) (Fin N) ℝ) i k • b k := fun k ↦ by
    rw [← Finset.sum_smul]; congr 1; exact congrFun (congrFun hmul i) k
  simp_rw [hrow, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq]; simp
/-- Variational equivalence `(M_\Gamma⁻¹ b, z)_\Gamma = ∑_i ⟪b_i, z_i⟫` for `3 ≤ N` and
non-degenerate edge lengths. -/
theorem p1L2InnerVec_massMatrixSolve (hN : 3 ≤ N) {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hV : HasPositiveEdgeLengths V) (b z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V (massMatrixSolve V b) z = ∑ i : Fin N, ⟪b i, z i⟫_ℝ := by
  rw [p1L2InnerVec_eq_massMatrix V hN]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [massMatrix_smul_massMatrixSolve (isUnit_p1MassMatrix hN hV)]
end InnerProductsAndMassMatrix

/-! ### 4. Discrete Elastic Strain Force Density and Remark 1 -/

section DiscreteElasticForce
variable {N : ℕ} (V : Fin N → EuclideanSpace ℝ (Fin 2))

/-- Nodal spring resultant `F_V = T_{(+)} \hat{t}_{(+)} - T_{(-)} \hat{t}_{(-)}` at vertex `i`. -/
noncomputable def nodalSpringForce (T : Poly0Gamma N ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  T i • polyUnitTangent V i - T ((finRotate N).symm i) • polyUnitTangent V ((finRotate N).symm i)
theorem nodalSpringForce_def (T : Poly0Gamma N ℝ) :
    nodalSpringForce V T = fun i ↦
      T i • polyUnitTangent V i -
        T ((finRotate N).symm i) • polyUnitTangent V ((finRotate N).symm i) := by rfl
@[simp, grind =] theorem nodalSpringForce_apply (T : Poly0Gamma N ℝ) (i : Fin N) :
    nodalSpringForce V T i =
      T i • polyUnitTangent V i -
        T ((finRotate N).symm i) • polyUnitTangent V ((finRotate N).symm i) := by rfl
/-- Zero net internal elastic force `∑_i F_i = 0` around a closed polygonal chain. -/
theorem sum_nodalSpringForce (T : Poly0Gamma N ℝ) : ∑ i : Fin N, nodalSpringForce V T i = 0 := by
  simp only [nodalSpringForce_apply, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate N).symm fun i ↦ T i • polyUnitTangent V i, sub_self]
/-- Edge-constant elastic membrane stress tensor `T_i \hat{t}_i \otimes \hat{t}_i` on `E_i`. -/
noncomputable def discreteStrainStress (T : Poly0Gamma N ℝ) (i : Fin N) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  T i • polyOuter (polyUnitTangent V i) (polyUnitTangent V i)
theorem discreteStrainStress_def (T : Poly0Gamma N ℝ) :
    discreteStrainStress V T =
      fun i ↦ T i • polyOuter (polyUnitTangent V i) (polyUnitTangent V i) := by rfl
@[simp, grind =] theorem discreteStrainStress_apply (T : Poly0Gamma N ℝ) (i : Fin N)
    (a b : Fin 2) :
    discreteStrainStress V T i a b =
      T i * (polyUnitTangent V i a * polyUnitTangent V i b) := by rfl
/-- Discrete elastic strain force density `f_{\mathrm{str},h} ∈ \mathbb{P}^1(\Gamma, \mathbb{R}^2)`
defined via the consistent mass matrix `M_\Gamma`. -/
noncomputable def discreteStrainForce (T : Poly0Gamma N ℝ) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) := massMatrixSolve V (nodalSpringForce V T)
theorem discreteStrainForce_def (T : Poly0Gamma N ℝ) :
    discreteStrainForce V T = massMatrixSolve V (nodalSpringForce V T) := by rfl
@[simp, grind =] theorem discreteStrainForce_apply (T : Poly0Gamma N ℝ) (i : Fin N) :
    discreteStrainForce V T i = massMatrixSolve V (nodalSpringForce V T) i := by rfl

private lemma neg_p0L2InnerTensor_discreteStrainStress
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (T : Poly0Gamma N ℝ) (z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    -p0L2InnerTensor V (discreteStrainStress V T) (discreteGradVec V z) =
      ∑ i : Fin N, ⟪nodalSpringForce V T i, z i⟫_ℝ := by
  have hsmul : ∀ (c : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ), ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ :=
    fun c A B ↦ by
      simp only [Matrix.frobenius_inner_def, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial]; ring
  have hterm : ∀ i : Fin N,
      polyEdgeLen V i * ⟪discreteStrainStress V T i, discreteGradVec V z i⟫_ℝ =
        ⟪T i • polyUnitTangent V i, z (finRotate N i)⟫_ℝ -
          ⟪T i • polyUnitTangent V i, z i⟫_ℝ := fun i ↦ by
    rw [discreteStrainStress, discreteGradVec, hsmul, frobenius_inner_polyOuter,
      inner_polyUnitTangent_self V i (hV i), mul_one, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, inner_sub_right, ← mul_assoc,
      mul_comm (polyEdgeLen V i) (T i), mul_assoc, mul_inv_cancel_left₀ (hV i).ne', mul_sub]
  simp only [p0L2InnerTensor_apply, hterm]
  exact sum_edge_diff_inner (fun i ↦ T i • polyUnitTangent V i) z

/-- Variational defining identity (`\label{eq:f.str.h}`, line 474):
`(f_{\mathrm{str},h}, z)_\Gamma = -(T \hat{t}_\Gamma \otimes \hat{t}_\Gamma,
\nabla_\Gamma z)_\Gamma` for all `z ∈ \mathbb{P}^1(\Gamma, \mathbb{R}^2)`. -/
theorem p1L2InnerVec_discreteStrainForce (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (T : Poly0Gamma N ℝ) (z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V (discreteStrainForce V T) z =
      -p0L2InnerTensor V (discreteStrainStress V T) (discreteGradVec V z) := by
  rw [discreteStrainForce_def, p1L2InnerVec_massMatrixSolve hN hV,
    neg_p0L2InnerTensor_discreteStrainStress hV]
/-- Remark 1 spring-model equivalence (lines 476–494): testing `f_{\mathrm{str},h}` against a
nodal hat perturbation `\delta x = \varphi_{V_i} \delta V` yields the virtual work
`⟪T_{(+)} \hat{t}_{(+)} - T_{(-)} \hat{t}_{(-)}, \delta V⟫`. -/
theorem p1L2InnerVec_discreteStrainForce_single (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (T : Poly0Gamma N ℝ) (i : Fin N) (δV : EuclideanSpace ℝ (Fin 2)) :
    p1L2InnerVec V (discreteStrainForce V T)
        (Pi.single (M := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) i δV) =
      ⟪nodalSpringForce V T i, δV⟫_ℝ := by
  rw [discreteStrainForce_def, p1L2InnerVec_massMatrixSolve hN hV,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro x _ hx; simp [hx]
end DiscreteElasticForce

/-! ### 5. Discrete Intrinsic Laplacian, Remark 2, and Bending Force -/

section DiscreteLaplacianAndBending
variable {N : ℕ} (V : Fin N → EuclideanSpace ℝ (Fin 2))

/-- Stiffness load vector `|E_i|⁻¹ (u_{i+1} - u_i) - |E_{i-1}|⁻¹ (u_i - u_{i-1})` of the
discrete intrinsic Laplacian. -/
noncomputable def discreteLaplacianRHS (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  (polyEdgeLen V i)⁻¹ • (u (finRotate N i) - u i) -
    (polyEdgeLen V ((finRotate N).symm i))⁻¹ • (u i - u ((finRotate N).symm i))
theorem discreteLaplacianRHS_def (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    discreteLaplacianRHS V u = fun i ↦
      (polyEdgeLen V i)⁻¹ • (u (finRotate N i) - u i) -
        (polyEdgeLen V ((finRotate N).symm i))⁻¹ • (u i - u ((finRotate N).symm i)) := by rfl
@[simp, grind =] theorem discreteLaplacianRHS_apply (u : P1Gamma N (EuclideanSpace ℝ (Fin 2)))
    (i : Fin N) :
    discreteLaplacianRHS V u i =
      (polyEdgeLen V i)⁻¹ • (u (finRotate N i) - u i) -
        (polyEdgeLen V ((finRotate N).symm i))⁻¹ • (u i - u ((finRotate N).symm i)) := by rfl
/-- On the coordinate map `V`, `discreteLaplacianRHS V V i = \hat{t}_i - \hat{t}_{i-1}`. -/
theorem discreteLaplacianRHS_self (i : Fin N) :
    discreteLaplacianRHS V V i =
      polyUnitTangent V i - polyUnitTangent V ((finRotate N).symm i) := by
  simp only [discreteLaplacianRHS_apply, polyUnitTangent_apply, Equiv.apply_symm_apply]
/-- Discrete intrinsic Laplace operator `\Delta_\Gamma : \mathbb{P}^1(\Gamma, \mathbb{R}^2) →
\mathbb{P}^1(\Gamma, \mathbb{R}^2)`. -/
noncomputable def discreteIntrinsicLaplacian (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) := massMatrixSolve V (discreteLaplacianRHS V u)
theorem discreteIntrinsicLaplacian_def (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    discreteIntrinsicLaplacian V u = massMatrixSolve V (discreteLaplacianRHS V u) := by rfl
@[simp, grind =] theorem discreteIntrinsicLaplacian_apply
    (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    discreteIntrinsicLaplacian V u i = massMatrixSolve V (discreteLaplacianRHS V u) i := by rfl

private lemma neg_p0L2InnerTensor_discreteGradVec
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    -p0L2InnerTensor V (discreteGradVec V u) (discreteGradVec V z) =
      ∑ i : Fin N, ⟪discreteLaplacianRHS V u i, z i⟫_ℝ := by
  have hterm : ∀ i : Fin N,
      polyEdgeLen V i * ⟪discreteGradVec V u i, discreteGradVec V z i⟫_ℝ =
        ⟪(polyEdgeLen V i)⁻¹ • (u (finRotate N i) - u i), z (finRotate N i)⟫_ℝ -
          ⟪(polyEdgeLen V i)⁻¹ • (u (finRotate N i) - u i), z i⟫_ℝ := fun i ↦ by
    rw [discreteGradVec, discreteGradVec, frobenius_inner_polyOuter,
      inner_polyUnitTangent_self V i (hV i), mul_one, real_inner_smul_right, inner_sub_right,
      mul_inv_cancel_left₀ (hV i).ne']
  simp only [p0L2InnerTensor_apply, hterm]
  simpa only [discreteLaplacianRHS_apply, Equiv.apply_symm_apply] using
    sum_edge_diff_inner (fun i ↦ (polyEdgeLen V i)⁻¹ • (u (finRotate N i) - u i)) z

/-- Variational defining identity (`\label{eq:disc-delta}`, line 497):
`(\Delta_\Gamma u, z)_\Gamma = -(\nabla_\Gamma u, \nabla_\Gamma z)_\Gamma` for all
`u, z ∈ \mathbb{P}^1(\Gamma, \mathbb{R}^2)`. -/
theorem p1L2InnerVec_discreteIntrinsicLaplacian (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V (discreteIntrinsicLaplacian V u) z =
      -p0L2InnerTensor V (discreteGradVec V u) (discreteGradVec V z) := by
  rw [discreteIntrinsicLaplacian_def, p1L2InnerVec_massMatrixSolve hN hV,
    neg_p0L2InnerTensor_discreteGradVec hV]
/-- Symmetry `(\Delta_\Gamma u, z)_\Gamma = (\Delta_\Gamma z, u)_\Gamma` of the discrete
intrinsic Laplacian. -/
theorem p1L2InnerVec_discreteIntrinsicLaplacian_symm (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (u z : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V (discreteIntrinsicLaplacian V u) z =
      p1L2InnerVec V (discreteIntrinsicLaplacian V z) u := by
  rw [p1L2InnerVec_discreteIntrinsicLaplacian hN hV, p1L2InnerVec_discreteIntrinsicLaplacian hN hV]
  simp only [p0L2InnerTensor_apply, real_inner_comm]
/-- Negative semidefiniteness `(\Delta_\Gamma u, u)_\Gamma ≤ 0` of the discrete intrinsic
Laplacian. -/
theorem p1L2InnerVec_discreteIntrinsicLaplacian_self_nonpos (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V (discreteIntrinsicLaplacian V u) u ≤ 0 := by
  rw [p1L2InnerVec_discreteIntrinsicLaplacian hN hV, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (polyEdgeLen_nonneg V i) ?_
  rw [real_inner_self_eq_norm_sq]; positivity
/-- Harmonicity characterization `(\Delta_\Gamma u, u)_\Gamma = 0 ↔ ∀ i, u_{i+1} = u_i` on a
non-degenerate closed polygon. -/
theorem p1L2InnerVec_discreteIntrinsicLaplacian_self_eq_zero_iff (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (u : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    p1L2InnerVec V (discreteIntrinsicLaplacian V u) u = 0 ↔
      ∀ i : Fin N, u (finRotate N i) = u i := by
  rw [p1L2InnerVec_discreteIntrinsicLaplacian hN hV, neg_eq_zero]
  simp only [p0L2InnerTensor_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (polyEdgeLen_nonneg V i) real_inner_self_nonneg]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by
    dsimp [discreteGradVec]
    rw [h i, sub_self, smul_zero, frobenius_inner_polyOuter, inner_zero_left, zero_mul, mul_zero]⟩
  have hi := h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with hlen | hgrad
  · exact absurd hlen (hV i).ne'
  · rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hgrad
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hgrad
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hgrad
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hgrad
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hgrad
    simp only [discreteGradVec_apply, Matrix.zero_apply, mul_eq_zero,
      inv_eq_zero.ne.mpr (hV i).ne', PiLp.smul_apply, smul_eq_mul, false_or] at h00 h10 h01 h11
    have htnorm : ‖polyUnitTangent V i‖ = 1 := norm_polyUnitTangent V i (hV i)
    have htne : polyUnitTangent V i 0 ≠ 0 ∨ polyUnitTangent V i 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      have : polyUnitTangent V i = 0 := by ext a; fin_cases a <;> [exact hboth.1; exact hboth.2]
      rw [this, norm_zero] at htnorm; norm_num at htnorm
    ext a; fin_cases a
    · rcases htne with ht0 | ht1
      · exact sub_eq_zero.mp (h00.resolve_right ht0)
      · exact sub_eq_zero.mp (h01.resolve_right ht1)
    · rcases htne with ht0 | ht1
      · exact sub_eq_zero.mp (h10.resolve_right ht0)
      · exact sub_eq_zero.mp (h11.resolve_right ht1)
/-- Remark 2 consistent tridiagonal discrete curvature system (line 509): for
`\hat{k}_\Gamma = \Delta_\Gamma \Gamma`,
`\frac{1}{6}|E_{i-1}|\hat{k}_{i-1} + \frac{1}{3}(|E_{i-1}| + |E_i|)\hat{k}_i +
\frac{1}{6}|E_i|\hat{k}_{i+1} = \hat{t}_i - \hat{t}_{i-1}`. -/
theorem discreteIntrinsicLaplacian_tridiagonal_system (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V) (i : Fin N) :
    (polyEdgeLen V ((finRotate N).symm i) / 6) •
        discreteIntrinsicLaplacian V V ((finRotate N).symm i) +
      ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 3) •
        discreteIntrinsicLaplacian V V i +
      (polyEdgeLen V i / 6) •
        discreteIntrinsicLaplacian V V (finRotate N i) =
      polyUnitTangent V i - polyUnitTangent V ((finRotate N).symm i) := by
  have hrow := massMatrix_smul_massMatrixSolve (isUnit_p1MassMatrix hN hV)
    (discreteLaplacianRHS V V) i
  rw [p1MassMatrix_smul_row V hN, discreteLaplacianRHS_self] at hrow
  rw [add_comm ((polyEdgeLen V ((finRotate N).symm i) / 6) • _)]; exact hrow
/-- Mass-lumped discrete vector curvature `\hat{k}_V^{\mathrm{lump}}` (Remark 2, line 513). -/
noncomputable def lumpedCurvatureVec (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2)⁻¹ •
    (polyUnitTangent V i - polyUnitTangent V ((finRotate N).symm i))
theorem lumpedCurvatureVec_def :
    lumpedCurvatureVec V = fun i ↦
      ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2)⁻¹ •
        (polyUnitTangent V i - polyUnitTangent V ((finRotate N).symm i)) := by rfl
@[simp, grind =] theorem lumpedCurvatureVec_apply (i : Fin N) :
    lumpedCurvatureVec V i =
      ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2)⁻¹ •
        (polyUnitTangent V i - polyUnitTangent V ((finRotate N).symm i)) := by rfl
/-- Mass-lumped discrete curvature identity
`\frac{1}{2}(|E_{i-1}| + |E_i|)\hat{k}_i^{\mathrm{lump}} = \hat{t}_i - \hat{t}_{i-1}`
(Remark 2, line 513). -/
theorem lumpedCurvatureVec_balance {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hV : HasPositiveEdgeLengths V) (i : Fin N) :
    ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2) • lumpedCurvatureVec V i =
      polyUnitTangent V i - polyUnitTangent V ((finRotate N).symm i) := by
  have hpos : 0 < (polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2 := by
    linarith [hV ((finRotate N).symm i), hV i]
  rw [lumpedCurvatureVec_apply, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
/-- Discrete total vector curvature balance `∑_i \frac{1}{2}(|E_{i-1}| + |E_i|)\hat{k}_i = 0`
around any closed non-degenerate polygon. -/
theorem sum_lumpedCurvatureVec_weighted {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hV : HasPositiveEdgeLengths V) :
    ∑ i : Fin N, ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2) •
      lumpedCurvatureVec V i = 0 := by
  simp_rw [lumpedCurvatureVec_balance hV, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate N).symm (polyUnitTangent V), sub_self]
/-- Discrete outward vertex unit normal `\hat{n}_V` obtained by rotating and normalizing the
sum of adjacent unit tangents `\hat{t}_{(-)} + \hat{t}_{(+)}`. -/
noncomputable def discreteVertexNormal (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  let t := polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 1, -t 0]
  ‖w‖⁻¹ • w
theorem discreteVertexNormal_def :
    discreteVertexNormal V = fun i ↦
      let t := polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 1, -t 0]
      ‖w‖⁻¹ • w := by rfl
@[simp, grind =] theorem discreteVertexNormal_apply (i : Fin N) :
    discreteVertexNormal V i =
      let t := polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 1, -t 0]
      ‖w‖⁻¹ • w := by rfl

private lemma discreteVertexNormal_eq_rot (i : Fin N) :
    discreteVertexNormal V i =
      ‖polyOutwardNormalRot (polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i)‖⁻¹ •
        polyOutwardNormalRot (polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i) :=
  rfl

/-- Unit normalization `‖\hat{n}_V‖ = 1` whenever adjacent unit tangents are non-opposite. -/
theorem norm_discreteVertexNormal (i : Fin N)
    (hne : polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i ≠ 0) :
    ‖discreteVertexNormal V i‖ = 1 := by
  have hw : polyOutwardNormalRot
      (polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i) ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [norm_polyOutwardNormalRot, norm_zero, norm_eq_zero] at hn; exact hne hn
  rw [discreteVertexNormal_eq_rot, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
/-- Orthogonality of `\hat{n}_V` to the averaged vertex tangent direction
`\hat{t}_{(-)} + \hat{t}_{(+)}`. -/
theorem inner_discreteVertexNormal_tangent_sum (i : Fin N) :
    ⟪discreteVertexNormal V i,
      polyUnitTangent V ((finRotate N).symm i) + polyUnitTangent V i⟫_ℝ = 0 := by
  rw [discreteVertexNormal_eq_rot, real_inner_smul_left, inner_polyOutwardNormalRot_self, mul_zero]
/-- Discrete bending force density `f_{\mathrm{bnd},h} ∈ \mathbb{P}^1(\Gamma, \mathbb{R}^2)`
(`\label{eq:f.bnd.h}`, line 501, with unit vertex normal `\hat{n}_V`). -/
noncomputable def discreteBendingForce (lamBnd : ℝ) : P1Gamma N (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ lamBnd • (‖discreteIntrinsicLaplacian V V i‖ ^ 3 • discreteVertexNormal V i +
    (1 / 2 : ℝ) • discreteIntrinsicLaplacian V (discreteIntrinsicLaplacian V V) i)
theorem discreteBendingForce_def (lamBnd : ℝ) :
    discreteBendingForce V lamBnd = fun i ↦
      lamBnd • (‖discreteIntrinsicLaplacian V V i‖ ^ 3 • discreteVertexNormal V i +
        (1 / 2 : ℝ) • discreteIntrinsicLaplacian V (discreteIntrinsicLaplacian V V) i) := by rfl
@[simp, grind =] theorem discreteBendingForce_apply (lamBnd : ℝ) (i : Fin N) :
    discreteBendingForce V lamBnd i =
      lamBnd • (‖discreteIntrinsicLaplacian V V i‖ ^ 3 • discreteVertexNormal V i +
        (1 / 2 : ℝ) • discreteIntrinsicLaplacian V (discreteIntrinsicLaplacian V V) i) := by rfl
/-- Total discrete membrane force density `f_\Gamma = f_{\mathrm{str},h} + f_{\mathrm{bnd},h}`
(line 519). -/
noncomputable def discreteMembraneForce (T : Poly0Gamma N ℝ) (lamBnd : ℝ) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ discreteStrainForce V T i + discreteBendingForce V lamBnd i
theorem discreteMembraneForce_def (T : Poly0Gamma N ℝ) (lamBnd : ℝ) :
    discreteMembraneForce V T lamBnd =
      fun i ↦ discreteStrainForce V T i + discreteBendingForce V lamBnd i := by rfl
@[simp, grind =] theorem discreteMembraneForce_apply (T : Poly0Gamma N ℝ) (lamBnd : ℝ)
    (i : Fin N) :
    discreteMembraneForce V T lamBnd i =
      discreteStrainForce V T i + discreteBendingForce V lamBnd i := by rfl
/-- Counterexample witnessing the omitted unit normal factor on the cubic curvature term in
`\label{eq:f.bnd.h}` (line 501): whenever `(\Delta_\Gamma V)_i ≠ 0`, the scalar coefficient
`‖(\Delta_\Gamma V)_i‖^3` is strictly positive and cannot be added directly to a vector in
`\mathbb{R}^2` without a normal vector factor. -/
theorem bending_force_missing_normal_counterexample (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V)
    (hnoncol : ∃ i : Fin N, polyUnitTangent V i ≠ polyUnitTangent V ((finRotate N).symm i)) :
    ∃ i : Fin N, 0 < ‖discreteIntrinsicLaplacian V V i‖ ^ 3 := by
  by_contra hall; push Not at hall
  have hzero : ∀ i : Fin N, discreteIntrinsicLaplacian V V i = 0 := fun i ↦
    norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp
      (le_antisymm (hall i) (pow_nonneg (norm_nonneg _) 3)))
  obtain ⟨i, hi⟩ := hnoncol
  have htri := discreteIntrinsicLaplacian_tridiagonal_system hN hV i
  rw [hzero, hzero, hzero, smul_zero, smul_zero, smul_zero, add_zero, add_zero] at htri
  exact hi (sub_eq_zero.mp htri.symm)
/-- Counterexample witnessing the left-neighbor weight typo in Remark 2 (line 509): when
`|E_{i-1}| ≠ |E_i|` and `\hat{k}_{i-1} ≠ 0`, replacing `\frac{1}{6}|E_{i-1}|\hat{k}_{i-1}` by
`\frac{1}{6}|E_i|\hat{k}_{i-1}` changes the left-hand side. -/
theorem remark2_tridiagonal_left_weight_counterexample
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N}
    (hlen : polyEdgeLen V ((finRotate N).symm i) ≠ polyEdgeLen V i)
    (hk : discreteIntrinsicLaplacian V V ((finRotate N).symm i) ≠ 0) :
    (polyEdgeLen V i / 6) • discreteIntrinsicLaplacian V V ((finRotate N).symm i) ≠
      (polyEdgeLen V ((finRotate N).symm i) / 6) •
        discreteIntrinsicLaplacian V V ((finRotate N).symm i) := by
  intro heq
  have hsub : ((polyEdgeLen V i - polyEdgeLen V ((finRotate N).symm i)) / 6) •
      discreteIntrinsicLaplacian V V ((finRotate N).symm i) = 0 := by
    rw [sub_div, sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hsc | hvec
  · apply hlen; linarith
  · exact hk hvec
/-- Counterexample witnessing the printed `\hat{t}_{(+)} - \hat{t}_{(+)}` typo in Remark 2
(line 513): when consecutive edges are non-collinear, the mass-lumped curvature balance gives
`\hat{t}_{(+)} - \hat{t}_{(-)} ≠ 0`. -/
theorem remark2_lumped_tangent_typo_counterexample
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} (hV : HasPositiveEdgeLengths V) {i : Fin N}
    (hne : polyUnitTangent V i ≠ polyUnitTangent V ((finRotate N).symm i)) :
    ((polyEdgeLen V ((finRotate N).symm i) + polyEdgeLen V i) / 2) • lumpedCurvatureVec V i ≠
      polyUnitTangent V i - polyUnitTangent V i := by
  rw [lumpedCurvatureVec_balance hV i, sub_self]
  exact sub_ne_zero.mpr hne
end DiscreteLaplacianAndBending

end Papers.arxiv_2610_18172
