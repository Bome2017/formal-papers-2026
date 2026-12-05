module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25300.CAREProjection
public import Papers.arxiv_2608_25300.CARESAVScheme
public import Papers.arxiv_2608_25300.SAVFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Operator Graph Spaces, Projected Reference Trajectory, and Spatial Consistency

Formalization of operator graph norms and bundled normed graph spaces $X_{\mathcal{L}}$ and
$X_{\mathcal{G}}$, time-differentiation commutation with the fixed CARE projection $P_K^Q$, exact
algebraic representations of the reduced CARE-SAV spatial consistency defects
$(\boldsymbol{\xi}_{\mathcal{G}}, \boldsymbol{\xi}_{\mathcal{L}, U}, \xi_r)$ without any zero-SAV
defect assumption, dual-testing quadrature projection bounds, and the uniform trajectory spatial
consistency estimate over $[0, T]$.

## Main declarations

- **Operator graph norms and bundled normed graph spaces**:
  `graphNorm`, `GraphSpace`, `toGraphSpace`, `graphLift`, `norm_toGraphSpace`, `norm_graphLift`.
- **Projected reference trajectory and spatial consistency defects**:
  `careProjectedScalar`, `careSAVDirVec`, `hasDerivWithinAt_careCoeffVec`,
  `hasDerivWithinAt_careProj`, `careScalarDefect`, `careScalarDefect_eq`, `careMobilityDefect`,
  `careMobilityDefect_eq`, `carePotentialDefect`, `carePotentialDefect_eq`.
- **Quadrature defects, CARE trajectory error functionals, and spatial consistency bounds**:
  `quadProjDefect`, `norm_careCoeffVec_le`, `carePointwiseApproxError`,
  `careTrajectoryApproxError`, `carePointwiseQuadratureError`, `careQuadratureConsistencyError`,
  `norm_sub_careProj_le_careApproxBound`, `careSpatialConsistencyConst`,
  `care_spatial_consistency_explicit_le`, `care_spatial_consistency_le`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 4.1, Eq. (4.1) (lines 396--399), Section 5.3 (lines 800--817), and Appendix E
    (`\label{sec:Projected Reference Solution and Consistency Estimates}`, lines 1378--1419):
    `graphNorm`, `GraphSpace`, `toGraphSpace`, `graphLift`, `careProjectedScalar`,
    `careSAVDirVec`, `hasDerivWithinAt_careCoeffVec`, `hasDerivWithinAt_careProj`,
    `careScalarDefect`, `careScalarDefect_eq`, `careMobilityDefect`, `careMobilityDefect_eq`,
    `carePotentialDefect`, `carePotentialDefect_eq`, `quadProjDefect`, `norm_careCoeffVec_le`,
    `carePointwiseApproxError`, `careTrajectoryApproxError`, `carePointwiseQuadratureError`,
    `careQuadratureConsistencyError`, `norm_sub_careProj_le_careApproxBound`,
    `careSpatialConsistencyConst`, `care_spatial_consistency_explicit_le`,
    `care_spatial_consistency_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_25300

/-! ### 1. Operator Graph Norms and Normed Graph Spaces -/

section GraphNorm
variable {H : Type*}

section Seminormed
variable [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Operator graph norm `‖v‖ + ‖A v‖` associated with a linear operator `A : H →ₗ[ℝ] H`. -/
def graphNorm (A : H →ₗ[ℝ] H) (v : H) : ℝ := ‖v‖ + ‖A v‖

theorem graphNorm_def (A : H →ₗ[ℝ] H) (v : H) : graphNorm A v = ‖v‖ + ‖A v‖ := by rfl

theorem graphNorm_nonneg (A : H →ₗ[ℝ] H) (v : H) : 0 ≤ graphNorm A v :=
  add_nonneg (norm_nonneg v) (norm_nonneg (A v))

@[simp, grind =] theorem graphNorm_zero (A : H →ₗ[ℝ] H) : graphNorm A 0 = 0 := by
  rw [graphNorm_def, map_zero, norm_zero, add_zero]

@[simp, grind =] theorem graphNorm_neg (A : H →ₗ[ℝ] H) (v : H) :
    graphNorm A (-v) = graphNorm A v := by
  rw [graphNorm_def, graphNorm_def, map_neg, norm_neg, norm_neg]

theorem graphNorm_smul (A : H →ₗ[ℝ] H) (c : ℝ) (v : H) :
    graphNorm A (c • v) = |c| * graphNorm A v := by
  rw [graphNorm_def, graphNorm_def, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, mul_add]

theorem graphNorm_add_le (A : H →ₗ[ℝ] H) (u v : H) :
    graphNorm A (u + v) ≤ graphNorm A u + graphNorm A v := by
  rw [graphNorm_def, graphNorm_def, graphNorm_def, map_add]
  linarith [norm_add_le u v, norm_add_le (A u) (A v)]

theorem graphNorm_sub_le (A : H →ₗ[ℝ] H) (u v w : H) :
    graphNorm A (u - w) ≤ graphNorm A (u - v) + graphNorm A (v - w) := by
  rw [show u - w = (u - v) + (v - w) by abel]
  exact graphNorm_add_le A (u - v) (v - w)

theorem norm_le_graphNorm (A : H →ₗ[ℝ] H) (v : H) : ‖v‖ ≤ graphNorm A v := by
  rw [graphNorm_def]; linarith [norm_nonneg (A v)]

theorem norm_apply_le_graphNorm (A : H →ₗ[ℝ] H) (v : H) : ‖A v‖ ≤ graphNorm A v := by
  rw [graphNorm_def]; linarith [norm_nonneg v]

end Seminormed

section Normed
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

@[simp, grind =] theorem graphNorm_eq_zero_iff (A : H →ₗ[ℝ] H) (v : H) :
    graphNorm A v = 0 ↔ v = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (le_antisymm (by linarith [norm_le_graphNorm A v]) (norm_nonneg v)),
    fun h ↦ h ▸ graphNorm_zero A⟩

end Normed

/-- Bundled vector-space wrapper equipping `H` with the operator graph norm `‖v‖ + ‖A v‖` of
`A : H →ₗ[ℝ] H`, so target-space approximation functionals instantiate directly on graph spaces. -/
@[ext]
structure GraphSpace [SeminormedAddCommGroup H] [NormedSpace ℝ H] (A : H →ₗ[ℝ] H) where
  /-- Underlying vector in `H`. -/
  val : H

section GraphSpaceSeminormed
variable [SeminormedAddCommGroup H] [NormedSpace ℝ H] (A : H →ₗ[ℝ] H)

/-- `SeminormedAddCommGroup` structure on `GraphSpace A` with norm `‖x‖ = ‖x.val‖ + ‖A x.val‖`. -/
noncomputable instance instSeminormedAddCommGroupGraphSpace :
    SeminormedAddCommGroup (GraphSpace A) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext; exact zero_nsmul x.val
  nsmul_succ n x := by ext; exact succ_nsmul x.val n
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.val y.val
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by ext; exact zero_zsmul x.val
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  norm x := graphNorm A x.val
  dist x y := graphNorm A (x.val - y.val)
  dist_self x := by rw [sub_self, graphNorm_zero]
  dist_comm x y := by rw [← neg_sub y.val x.val, graphNorm_neg]
  dist_triangle x y z := graphNorm_sub_le A x.val y.val z.val
  dist_eq x y := by
    change graphNorm A (x.val - y.val) = graphNorm A (-x.val + y.val)
    rw [← graphNorm_neg A (-x.val + y.val), neg_add, neg_neg, sub_eq_add_neg]

@[simp, grind =] theorem GraphSpace.val_zero : (0 : GraphSpace A).val = 0 := rfl
@[simp, grind =] theorem GraphSpace.val_add (x y : GraphSpace A) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem GraphSpace.val_neg (x : GraphSpace A) : (-x).val = -x.val := rfl
@[simp, grind =] theorem GraphSpace.val_sub (x y : GraphSpace A) :
    (x - y).val = x.val - y.val := rfl

/-- `NormedSpace ℝ` structure on `GraphSpace A`. -/
instance instNormedSpaceGraphSpace : NormedSpace ℝ (GraphSpace A) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by ext; exact one_smul ℝ x.val
  mul_smul a b x := by ext; exact mul_smul a b x.val
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.val y.val
  add_smul a b x := by ext; exact add_smul a b x.val
  zero_smul x := by ext; exact zero_smul ℝ x.val
  norm_smul_le c x := by
    change graphNorm A (c • x.val) ≤ ‖c‖ * graphNorm A x.val
    rw [graphNorm_smul, Real.norm_eq_abs]

@[simp, grind =] theorem GraphSpace.val_smul (c : ℝ) (x : GraphSpace A) :
    (c • x).val = c • x.val := rfl
@[simp, grind =] theorem norm_graphSpace (x : GraphSpace A) : ‖x‖ = graphNorm A x.val := rfl

/-- Canonical `ℝ`-linear isomorphism from `H` onto `GraphSpace A`. -/
noncomputable def toGraphSpace : H ≃ₗ[ℝ] GraphSpace A where
  toFun v := ⟨v⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toGraphSpace_def (v : H) : toGraphSpace A v = ⟨v⟩ := by rfl
@[simp, grind =] theorem val_toGraphSpace (v : H) : (toGraphSpace A v).val = v := by rfl
@[simp, grind =] theorem toGraphSpace_symm_apply (x : GraphSpace A) :
    (toGraphSpace A).symm x = x.val := by rfl
@[grind =] theorem norm_toGraphSpace (v : H) : ‖toGraphSpace A v‖ = graphNorm A v := by rfl

/-- Linear lift `(toGraphSpace A).toLinearMap.comp ι` mapping functions on `Ω` into `GraphSpace A`
along a base space embedding `ι : (Ω → ℝ) →ₗ[ℝ] H`. -/
noncomputable def graphLift {Ω : Type*} (ι : (Ω → ℝ) →ₗ[ℝ] H) : (Ω → ℝ) →ₗ[ℝ] GraphSpace A :=
  (toGraphSpace A).toLinearMap.comp ι

theorem graphLift_def {Ω : Type*} (ι : (Ω → ℝ) →ₗ[ℝ] H) :
    graphLift A ι = (toGraphSpace A).toLinearMap.comp ι := by rfl
@[simp, grind =] theorem graphLift_apply {Ω : Type*} (ι : (Ω → ℝ) →ₗ[ℝ] H) (v : Ω → ℝ) :
    graphLift A ι v = toGraphSpace A (ι v) := by rfl
@[grind =] theorem norm_graphLift {Ω : Type*} (ι : (Ω → ℝ) →ₗ[ℝ] H) (v : Ω → ℝ) :
    ‖graphLift A ι v‖ = graphNorm A (ι v) := by rfl

end GraphSpaceSeminormed

section GraphSpaceNormed
variable [NormedAddCommGroup H] [NormedSpace ℝ H] (A : H →ₗ[ℝ] H)

/-- `NormedAddCommGroup` structure on `GraphSpace A` when `H` is a `NormedAddCommGroup`. -/
noncomputable instance instNormedAddCommGroupGraphSpace :
    NormedAddCommGroup (GraphSpace A) :=
  { instSeminormedAddCommGroupGraphSpace A with
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      ext; exact sub_eq_zero.mp ((graphNorm_eq_zero_iff A (x.val - y.val)).mp h) }

end GraphSpaceNormed

end GraphNorm

/-! ### 2. Projected Reference Trajectory and Spatial Consistency Estimates -/

section SpatialConsistency
variable {Ω H : Type*} {N M K : ℕ}

/-- Projected nonlinear SAV scalar `√(E₁_Q φ_K + C₀)` evaluated on a trial function `φ_K : Ω → ℝ`
via quadrature nonlinear energy `E₁_Q`. -/
noncomputable def careProjectedScalar (E₁_Q : (Ω → ℝ) → ℝ) (C₀ : ℝ) (φ_K : Ω → ℝ) : ℝ :=
  Real.sqrt (E₁_Q φ_K + C₀)

theorem careProjectedScalar_def (E₁_Q : (Ω → ℝ) → ℝ) (C₀ : ℝ) (φ_K : Ω → ℝ) :
    careProjectedScalar E₁_Q C₀ φ_K = Real.sqrt (E₁_Q φ_K + C₀) := by rfl

/-- `careProjectedScalar` agrees with `savScalar` instantiated at `E₁_Q`. -/
theorem careProjectedScalar_eq_savScalar (E₁_Q : (Ω → ℝ) → ℝ) (C₀ : ℝ) (φ_K : Ω → ℝ) :
    careProjectedScalar E₁_Q C₀ φ_K = savScalar E₁_Q C₀ φ_K := by
  rw [careProjectedScalar_def, savScalar_def]

theorem careProjectedScalar_nonneg (E₁_Q : (Ω → ℝ) → ℝ) (C₀ : ℝ) (φ_K : Ω → ℝ) :
    0 ≤ careProjectedScalar E₁_Q C₀ φ_K := by
  rw [careProjectedScalar_def]; exact Real.sqrt_nonneg _

theorem careProjectedScalar_pos {E₁_Q : (Ω → ℝ) → ℝ} {C₀ : ℝ} {φ_K : Ω → ℝ}
    (hpos : 0 < E₁_Q φ_K + C₀) : 0 < careProjectedScalar E₁_Q C₀ φ_K := by
  rw [careProjectedScalar_def]; exact Real.sqrt_pos.mpr hpos

/-- Reduced CARE-SAV nonlinear direction vector
`b_K(c) = (√(E₁_Q(ψᵀ c) + C₀))⁻¹ • careNonlinearVec Q ψ U c` in `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def careSAVDirVec (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (careProjectedScalar E₁_Q C₀ (careReconstruct ψ c))⁻¹ • careNonlinearVec Q ψ U c

theorem careSAVDirVec_def (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) :
    careSAVDirVec Q ψ E₁_Q U C₀ c =
      (careProjectedScalar E₁_Q C₀ (careReconstruct ψ c))⁻¹ • careNonlinearVec Q ψ U c := by rfl

@[simp, grind =] theorem careSAVDirVec_apply (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    (careSAVDirVec Q ψ E₁_Q U C₀ c).ofLp i =
      (careProjectedScalar E₁_Q C₀ (careReconstruct ψ c))⁻¹ *
        quadInner Q (U (careReconstruct ψ c)) (ψ i) := by
  simp [careSAVDirVec_def, careNonlinearVec_def, careCoeffVec_apply]

/-- `careSAVDirVec` equals `careCoeffVec` of `savDirection` evaluated on `careReconstruct ψ c`. -/
theorem careSAVDirVec_eq_careCoeffVec_savDirection (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin K)) :
    careSAVDirVec Q ψ E₁_Q U C₀ c =
      careCoeffVec Q ψ (savDirection E₁_Q U C₀ (careReconstruct ψ c)) := by
  rw [careSAVDirVec_def, careNonlinearVec_def, savDirection_def, careCoeffVec_smul,
    careProjectedScalar_def]

/-- Time-invariance differentiation identity `(d/dt) J_K (ϕ t) = J_K (ϕ' t)` for the fixed CARE
basis: nodal differentiability of `ϕ` at quadrature nodes implies within-set differentiability of
`t ↦ careCoeffVec Q ψ (ϕ t)`. -/
theorem hasDerivWithinAt_careCoeffVec (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    {ϕ ϕ' : ℝ → Ω → ℝ} {s : Set ℝ} {t : ℝ}
    (hϕ : ∀ q : Fin N, HasDerivWithinAt (fun τ ↦ ϕ τ (Q.nodes q)) (ϕ' t (Q.nodes q)) s t) :
    HasDerivWithinAt (fun τ ↦ careCoeffVec Q ψ (ϕ τ)) (careCoeffVec Q ψ (ϕ' t)) s t := by
  have hcoord : ∀ j : Fin K, HasDerivWithinAt (fun τ ↦ quadInner Q (ϕ τ) (ψ j))
      (quadInner Q (ϕ' t) (ψ j)) s t := fun j ↦ by
    simp only [quadInner_def]
    exact HasDerivWithinAt.fun_sum fun q _ ↦ by
      simpa only [mul_assoc] using ((hϕ q).const_mul (Q.weights q)).mul_const (ψ j (Q.nodes q))
  have hsum : ∀ v : Ω → ℝ, careCoeffVec Q ψ v =
      ∑ j : Fin K, quadInner Q v (ψ j) • EuclideanSpace.single j 1 := fun v ↦ by
    ext i; simp [careCoeffVec_apply, Pi.single_apply]
  simp_rw [hsum]
  exact HasDerivWithinAt.fun_sum fun j _ ↦ (hcoord j).smul_const (EuclideanSpace.single j 1)

/-- Time-invariance differentiation identity `∂_t (P_K^Q ϕ)(x) = (P_K^Q ∂_t ϕ)(x)` for the fixed
CARE basis at every spatial point `x : Ω`. -/
theorem hasDerivWithinAt_careProj (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    {ϕ ϕ' : ℝ → Ω → ℝ} {s : Set ℝ} {t : ℝ}
    (hϕ : ∀ q : Fin N, HasDerivWithinAt (fun τ ↦ ϕ τ (Q.nodes q)) (ϕ' t (Q.nodes q)) s t)
    (x : Ω) :
    HasDerivWithinAt (fun τ ↦ careProj Q ψ (ϕ τ) x) (careProj Q ψ (ϕ' t) x) s t := by
  simp only [careProj_apply]
  refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
  simp only [quadInner_def]
  exact (HasDerivWithinAt.fun_sum fun q _ ↦ by
    simpa only [mul_assoc] using ((hϕ q).const_mul (Q.weights q)).mul_const (ψ j (Q.nodes q))
    ).mul_const (ψ j x)

/-- Spatial consistency defect `ξ_r(t) = r'(t) - (1 / 2) * ⟪b_K (c_*(t)), c_*'(t)⟫_ℝ` of the
physical SAV scalar trajectory in the reduced scalar ODE. -/
noncomputable def careScalarDefect
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star c_star' : ℝ → EuclideanSpace ℝ (Fin K)) (r' : ℝ → ℝ) (t : ℝ) : ℝ :=
  r' t - (1 / 2 : ℝ) * ⟪b_K (c_star t), c_star' t⟫_ℝ

theorem careScalarDefect_def
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star c_star' : ℝ → EuclideanSpace ℝ (Fin K)) (r' : ℝ → ℝ) (t : ℝ) :
    careScalarDefect b_K c_star c_star' r' t =
      r' t - (1 / 2 : ℝ) * ⟪b_K (c_star t), c_star' t⟫_ℝ := by rfl

/-- Spatial consistency defect `ξ_G(t) = c_*'(t) - G_K d_*(t)` of the projected mobility
equation. -/
noncomputable def careMobilityDefect (G_K : Matrix (Fin K) (Fin K) ℝ)
    (c_star' d_star : ℝ → EuclideanSpace ℝ (Fin K)) (t : ℝ) : EuclideanSpace ℝ (Fin K) :=
  c_star' t - G_K.toEuclideanLin (d_star t)

theorem careMobilityDefect_def (G_K : Matrix (Fin K) (Fin K) ℝ)
    (c_star' d_star : ℝ → EuclideanSpace ℝ (Fin K)) (t : ℝ) :
    careMobilityDefect G_K c_star' d_star t = c_star' t - G_K.toEuclideanLin (d_star t) := by rfl

/-- Spatial consistency defect `ξ_{L, U}(t) = d_*(t) - L_K c_*(t) - r(t) • b_K(c_*(t))` of the
projected chemical-potential equation. -/
noncomputable def carePotentialDefect (L_K : Matrix (Fin K) (Fin K) ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)) (r : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  d_star t - L_K.toEuclideanLin (c_star t) - r t • b_K (c_star t)

theorem carePotentialDefect_def (L_K : Matrix (Fin K) (Fin K) ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)) (r : ℝ → ℝ) (t : ℝ) :
    carePotentialDefect L_K b_K c_star d_star r t =
      d_star t - L_K.toEuclideanLin (c_star t) - r t • b_K (c_star t) := by rfl

private lemma inner_careCoeffVec_eq_quadInner_careProj {Q : QuadratureRule Ω N}
    {ψ : Fin K → Ω → ℝ} (hψ : IsQuadOrthonormal Q ψ) (u v : Ω → ℝ) :
    ⟪careCoeffVec Q ψ u, careCoeffVec Q ψ v⟫_ℝ = quadInner Q u (careProj Q ψ v) := by
  rw [← quadInner_careReconstruct hψ, ← careProj_def, ← careProj_def]
  have horth := quadInner_sub_careProj_eq_zero hψ u (careProj_mem_span Q ψ v)
  rw [quadInner_sub_left] at horth; linarith

/-- Exact algebraic representation of the nonzero SAV scalar spatial consistency defect: under
`IsQuadOrthonormal Q ψ`, `r'(t) = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ`,
`c_*(t) = careCoeffVec Q ψ (ϕ t)`, and `c_*'(t) = careCoeffVec Q ψ (ϕ' t)`, the scalar defect
equals half the difference between the continuous normalized inner product and its projected
quadrature counterpart. -/
theorem careScalarDefect_eq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : QuadratureRule Ω N} {ψ : Fin K → Ω → ℝ} (hψ : IsQuadOrthonormal Q ψ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ : ℝ)
    {ϕ ϕ' : ℝ → Ω → ℝ} {c_star c_star' : ℝ → EuclideanSpace ℝ (Fin K)} {r r' : ℝ → ℝ} {t : ℝ}
    (hr' : r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : c_star t = careCoeffVec Q ψ (ϕ t))
    (hc' : c_star' t = careCoeffVec Q ψ (ϕ' t)) :
    careScalarDefect (careSAVDirVec Q ψ E₁_Q U C₀) c_star c_star' r' t =
      (1 / 2 : ℝ) *
        (⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ / r t -
          quadInner Q (U (careProj Q ψ (ϕ t))) (careProj Q ψ (ϕ' t)) /
            careProjectedScalar E₁_Q C₀ (careProj Q ψ (ϕ t))) := by
  rw [careScalarDefect_def, hr', hc, hc', careSAVDirVec_def, careNonlinearVec_def,
    ← careProj_def, real_inner_smul_left, inner_careCoeffVec_eq_quadInner_careProj hψ,
    careProjectedScalar_def]
  ring

/-- Exact strong-form algebraic identity for the projected mobility consistency defect: when
`G_K = careReducedOpMatrix Q ψ G`, `c_*'(t) = careCoeffVec Q ψ (ϕ' t)`,
`d_*(t) = careCoeffVec Q ψ (μ t)`, and `ϕ' t = G (μ t)`, the mobility defect equals
`careCoeffVec Q ψ (G (μ t - careProj Q ψ (μ t)))`. -/
theorem careMobilityDefect_eq (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    {ϕ' μ : ℝ → Ω → ℝ} {c_star' d_star : ℝ → EuclideanSpace ℝ (Fin K)} {t : ℝ}
    (hϕ' : ϕ' t = G (μ t))
    (hc' : c_star' t = careCoeffVec Q ψ (ϕ' t))
    (hd : d_star t = careCoeffVec Q ψ (μ t)) :
    careMobilityDefect (careReducedOpMatrix Q ψ G) c_star' d_star t =
      careCoeffVec Q ψ (G (μ t - careProj Q ψ (μ t))) := by
  rw [careMobilityDefect_def, hc', hd, hϕ', careReducedOpMatrix_toEuclideanLin,
    ← careProj_def, ← careCoeffVec_sub, ← map_sub]

/-- Exact strong-form algebraic identity for the projected chemical-potential consistency defect:
when `L_K = careReducedOpMatrix Q ψ L`, `μ t = L (ϕ t) + U (ϕ t)`, and
`0 < careProjectedScalar E₁_Q C₀ (careProj Q ψ (ϕ t))`, the potential defect decomposes into the
quadrature projection of `L (ϕ t - P_K^Q ϕ t) + (U (ϕ t) - U (P_K^Q ϕ t))` plus
`(r̂_K(t) - r(t)) • b_K(c_*(t))`. -/
theorem carePotentialDefect_eq (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ : ℝ)
    {ϕ μ : ℝ → Ω → ℝ} {c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)} {r : ℝ → ℝ} {t : ℝ}
    (hμ : μ t = L (ϕ t) + U (ϕ t))
    (hc : c_star t = careCoeffVec Q ψ (ϕ t))
    (hd : d_star t = careCoeffVec Q ψ (μ t))
    (hr_hat : 0 < careProjectedScalar E₁_Q C₀ (careProj Q ψ (ϕ t))) :
    carePotentialDefect (careReducedOpMatrix Q ψ L) (careSAVDirVec Q ψ E₁_Q U C₀)
        c_star d_star r t =
      careCoeffVec Q ψ
        (L (ϕ t - careProj Q ψ (ϕ t)) + (U (ϕ t) - U (careProj Q ψ (ϕ t)))) +
        (careProjectedScalar E₁_Q C₀ (careProj Q ψ (ϕ t)) - r t) •
          careSAVDirVec Q ψ E₁_Q U C₀ (c_star t) := by
  set r_hat := careProjectedScalar E₁_Q C₀ (careProj Q ψ (ϕ t))
  have hb_mul : r_hat • careSAVDirVec Q ψ E₁_Q U C₀ (c_star t) =
      careCoeffVec Q ψ (U (careProj Q ψ (ϕ t))) := by
    rw [hc, careSAVDirVec_def, careNonlinearVec_def, ← careProj_def, smul_smul,
      mul_inv_cancel₀ hr_hat.ne', one_smul]
  rw [carePotentialDefect_def, hd, hμ, careCoeffVec_add, sub_smul, hb_mul]
  nth_rw 1 [hc]
  rw [careReducedOpMatrix_toEuclideanLin, ← careProj_def, map_sub, careCoeffVec_add,
    careCoeffVec_sub, careCoeffVec_sub]
  abel

section ConsistencyBounds
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dual-testing quadrature consistency defect on a function `u : Ω → ℝ` against its normalized
CARE projection direction `v̂ = careReconstruct ψ (‖J_K u‖⁻¹ • J_K u)`. -/
noncomputable def quadProjDefect (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (u : Ω → ℝ) : ℝ :=
  let c := careCoeffVec Q ψ u
  let v_hat := careReconstruct ψ (‖c‖⁻¹ • c)
  |quadInner Q u v_hat - ⟪ι u, ι v_hat⟫_ℝ|

theorem quadProjDefect_def (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (u : Ω → ℝ) :
    quadProjDefect Q ψ ι u =
      |quadInner Q u (careReconstruct ψ (‖careCoeffVec Q ψ u‖⁻¹ • careCoeffVec Q ψ u)) -
        ⟪ι u, ι (careReconstruct ψ (‖careCoeffVec Q ψ u‖⁻¹ • careCoeffVec Q ψ u))⟫_ℝ| := by rfl

theorem quadProjDefect_nonneg (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (u : Ω → ℝ) : 0 ≤ quadProjDefect Q ψ ι u := by
  rw [quadProjDefect_def]; exact abs_nonneg _

/-- Under `IsQuadOrthonormal Q ψ` and `L²`/quadrature norm comparison
`‖ι v_K‖ ≤ C_eq * quadNorm Q v_K` on the CARE space, `‖careCoeffVec Q ψ u‖` is bounded by
`C_eq * ‖ι u‖ + quadProjDefect Q ψ ι u`. -/
theorem norm_careCoeffVec_le {Q : QuadratureRule Ω N} {ψ : Fin K → Ω → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (ι : (Ω → ℝ) →ₗ[ℝ] H) {C_eq : ℝ} (hC_eq : 0 ≤ C_eq)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range ψ), ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    (u : Ω → ℝ) :
    ‖careCoeffVec Q ψ u‖ ≤ C_eq * ‖ι u‖ + quadProjDefect Q ψ ι u := by
  set c := careCoeffVec Q ψ u
  by_cases hc : c = 0
  · rw [hc, norm_zero]
    exact add_nonneg (mul_nonneg hC_eq (norm_nonneg _)) (quadProjDefect_nonneg Q ψ ι u)
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    set c_hat : EuclideanSpace ℝ (Fin K) := ‖c‖⁻¹ • c
    set v_hat : Ω → ℝ := careReconstruct ψ c_hat
    have hc_hat_norm : ‖c_hat‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
    have hv_quad : quadInner Q u v_hat = ‖c‖ := by
      have horth := quadInner_sub_careProj_eq_zero hψ u (careReconstruct_mem_span ψ c_hat)
      rw [quadInner_sub_left] at horth
      rw [show quadInner Q u v_hat = quadInner Q (careProj Q ψ u) v_hat by linarith,
        careProj_def, quadInner_careReconstruct hψ c c_hat, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hc_pos.ne']
    have hv_norm : ‖ι v_hat‖ ≤ C_eq := by
      calc ‖ι v_hat‖ ≤ C_eq * quadNorm Q v_hat := heq_norm v_hat (careReconstruct_mem_span ψ c_hat)
        _ = C_eq * ‖c_hat‖ := by rw [quadNorm_careReconstruct hψ]
        _ = C_eq := by rw [hc_hat_norm, mul_one]
    have hcs : |⟪ι u, ι v_hat⟫_ℝ| ≤ C_eq * ‖ι u‖ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)).trans_eq (mul_comm _ _))
    rw [quadProjDefect_def]
    change ‖c‖ ≤ C_eq * ‖ι u‖ + |quadInner Q u v_hat - ⟪ι u, ι v_hat⟫_ℝ|
    linarith [le_abs_self ⟪ι u, ι v_hat⟫_ℝ, le_abs_self (quadInner Q u v_hat - ⟪ι u, ι v_hat⟫_ℝ)]

/-- Pointwise spatial CARE approximation error
`a^{X_L}(ϕ) + a^{X_G}(μ) + a^{L²}(ϕ')` combining the graph-space and `L²` CARE truncation bounds. -/
noncomputable def carePointwiseApproxError
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L_H G_H : H →ₗ[ℝ] H) (ϕ ϕ' μ : Ω → ℝ) : ℝ :=
  careApproxBound Q Q_K φ (graphLift L_H ι) (graphLift L_H ι ϕ) +
    careApproxBound Q Q_K φ (graphLift G_H ι) (graphLift G_H ι μ) +
    careApproxBound Q Q_K φ ι (ι ϕ')

theorem carePointwiseApproxError_def
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L_H G_H : H →ₗ[ℝ] H) (ϕ ϕ' μ : Ω → ℝ) :
    carePointwiseApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ =
      careApproxBound Q Q_K φ (graphLift L_H ι) (graphLift L_H ι ϕ) +
        careApproxBound Q Q_K φ (graphLift G_H ι) (graphLift G_H ι μ) +
        careApproxBound Q Q_K φ ι (ι ϕ') := by rfl

/-- Trajectory-level CARE approximation error `𝔄_{M,N,K}(T) = sup_{t ∈ [0, T]} (...)`. -/
noncomputable def careTrajectoryApproxError
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L_H G_H : H →ₗ[ℝ] H) (ϕ ϕ' μ : ℝ → Ω → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ carePointwiseApproxError Q Q_K φ ι L_H G_H (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T)

theorem careTrajectoryApproxError_def
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L_H G_H : H →ₗ[ℝ] H) (ϕ ϕ' μ : ℝ → Ω → ℝ) (T : ℝ) :
    careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T =
      sSup ((fun t ↦ carePointwiseApproxError Q Q_K φ ι L_H G_H (ϕ t) (ϕ' t) (μ t)) ''
        Set.Icc 0 T) := by rfl

/-- Pointwise quadrature and reduced-operator assembly consistency defect combining the continuous
versus quadrature inner-product defects, the reduced operator matrix assembly defects relative to
`careReducedOpMatrix`, and the nonlinear energy quadrature defect `|E₁ ϕ - E₁_Q (P_K^Q ϕ)|`. -/
noncomputable def carePointwiseQuadratureError
    (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H)
    (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (ϕ ϕ' μ : Ω → ℝ) : ℝ :=
  quadProjDefect Q ψ ι (G (μ - careProj Q ψ μ)) +
    quadProjDefect Q ψ ι (L (ϕ - careProj Q ψ ϕ)) +
    quadProjDefect Q ψ ι (U ϕ - U (careProj Q ψ ϕ)) +
    |quadInner Q (U (careProj Q ψ ϕ)) (careProj Q ψ ϕ') -
      ⟪ι (U (careProj Q ψ ϕ)), ι (careProj Q ψ ϕ')⟫_ℝ| +
    (‖(careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (careCoeffVec Q ψ μ)‖ +
      ‖(careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ ϕ)‖) +
    |E₁ ϕ - E₁_Q (careProj Q ψ ϕ)|

theorem carePointwiseQuadratureError_def
    (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H)
    (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (ϕ ϕ' μ : Ω → ℝ) :
    carePointwiseQuadratureError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ =
      quadProjDefect Q ψ ι (G (μ - careProj Q ψ μ)) +
        quadProjDefect Q ψ ι (L (ϕ - careProj Q ψ ϕ)) +
        quadProjDefect Q ψ ι (U ϕ - U (careProj Q ψ ϕ)) +
        |quadInner Q (U (careProj Q ψ ϕ)) (careProj Q ψ ϕ') -
          ⟪ι (U (careProj Q ψ ϕ)), ι (careProj Q ψ ϕ')⟫_ℝ| +
        (‖(careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (careCoeffVec Q ψ μ)‖ +
          ‖(careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ ϕ)‖) +
        |E₁ ϕ - E₁_Q (careProj Q ψ ϕ)| := by rfl

/-- Trajectory-level quadrature and assembly consistency error `𝔔_{M,N,K}(T) = sup_{t ∈ [0, T]}`. -/
noncomputable def careQuadratureConsistencyError
    (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H)
    (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (ϕ ϕ' μ : ℝ → Ω → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ carePointwiseQuadratureError Q ψ ι L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) ''
    Set.Icc 0 T)

theorem careQuadratureConsistencyError_def
    (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H)
    (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (ϕ ϕ' μ : ℝ → Ω → ℝ) (T : ℝ) :
    careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T =
      sSup ((fun t ↦
        carePointwiseQuadratureError Q ψ ι L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) ''
          Set.Icc 0 T) := by rfl

private lemma careApproxBound_nonneg {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι_X : (Ω → ℝ) →ₗ[ℝ] X) (f : X) : 0 ≤ careApproxBound Q Q_K φ ι_X f := by
  rw [careApproxBound_def]
  exact Real.iInf_nonneg fun a ↦ add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (samplingLift_nonneg Q φ ι_X) (qrTailBound_nonneg Q_K _))
      (norm_nonneg a))

private lemma careApproxBound_le_norm {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι_X : (Ω → ℝ) →ₗ[ℝ] X) (f : X) : careApproxBound Q Q_K φ ι_X f ≤ ‖f‖ := by
  rw [careApproxBound_def]
  have h0 : ‖f - ι_X (fun y ↦ ∑ j : Fin M, (0 : EuclideanSpace ℝ (Fin M)).ofLp j * φ j y)‖ +
      samplingLift Q φ ι_X * qrTailBound Q_K (weightedFeatureMatrix Q φ) *
        ‖(0 : EuclideanSpace ℝ (Fin M))‖ = ‖f‖ := by
    rw [show (fun y ↦ ∑ j : Fin M, (0 : EuclideanSpace ℝ (Fin M)).ofLp j * φ j y) = 0 from by
      ext y; simp, map_zero, sub_zero, norm_zero, mul_zero, add_zero]
  refine (ciInf_le ⟨0, ?_⟩ (0 : EuclideanSpace ℝ (Fin M))).trans_eq h0
  rintro _ ⟨a, rfl⟩
  exact add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (samplingLift_nonneg Q φ ι_X) (qrTailBound_nonneg Q_K _))
      (norm_nonneg a))

theorem carePointwiseApproxError_nonneg
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L_H G_H : H →ₗ[ℝ] H) (ϕ ϕ' μ : Ω → ℝ) :
    0 ≤ carePointwiseApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ := by
  rw [carePointwiseApproxError_def]
  exact add_nonneg
    (add_nonneg (careApproxBound_nonneg _ _ _ _ _) (careApproxBound_nonneg _ _ _ _ _))
    (careApproxBound_nonneg _ _ _ _ _)

theorem careTrajectoryApproxError_nonneg
    (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ) (φ : Fin M → Ω → ℝ)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L_H G_H : H →ₗ[ℝ] H) (ϕ ϕ' μ : ℝ → Ω → ℝ) (T : ℝ) :
    0 ≤ careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T := by
  rw [careTrajectoryApproxError_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ carePointwiseApproxError_nonneg _ _ _ _ _ _ _ _ _

theorem carePointwiseQuadratureError_nonneg
    (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H)
    (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (ϕ ϕ' μ : Ω → ℝ) :
    0 ≤ carePointwiseQuadratureError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ := by
  rw [carePointwiseQuadratureError_def]
  linarith [quadProjDefect_nonneg Q ψ ι (G (μ - careProj Q ψ μ)),
    quadProjDefect_nonneg Q ψ ι (L (ϕ - careProj Q ψ ϕ)),
    quadProjDefect_nonneg Q ψ ι (U ϕ - U (careProj Q ψ ϕ)),
    abs_nonneg (quadInner Q (U (careProj Q ψ ϕ)) (careProj Q ψ ϕ') -
      ⟪ι (U (careProj Q ψ ϕ)), ι (careProj Q ψ ϕ')⟫_ℝ),
    norm_nonneg ((careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (careCoeffVec Q ψ μ)),
    norm_nonneg ((careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ ϕ)),
    abs_nonneg (E₁ ϕ - E₁_Q (careProj Q ψ ϕ))]

theorem careQuadratureConsistencyError_nonneg
    (Q : QuadratureRule Ω N) (ψ : Fin K → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H)
    (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (ϕ ϕ' μ : ℝ → Ω → ℝ) (T : ℝ) :
    0 ≤ careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T := by
  rw [careQuadratureConsistencyError_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
    h ▸ carePointwiseQuadratureError_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Lebesgue quasi-optimality + CARE truncation bound in any target seminormed space `X`:
on any admissible subspace `D` containing `careSpace φ T` on which
`‖ι_X (careProj Q ψ w)‖ ≤ C_P * ‖ι_X w‖`, under `IsNodalSamplingInjective Q φ ι_X`, every `v ∈ D`
satisfies `‖ι_X (v - careProj Q ψ v)‖ ≤ (1 + C_P) * careApproxBound Q Q_K φ ι_X (ι_X v)`. -/
theorem norm_sub_careProj_le_careApproxBound {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι_X : (Ω → ℝ) →ₗ[ℝ] X) (hinj : IsNodalSamplingInjective Q φ ι_X)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T ≤ D)
    {C_P : ℝ} (hC_P : 0 ≤ C_P)
    (hstab : ∀ w ∈ D, ‖ι_X (careProj Q (careBasisFun φ T) w)‖ ≤ C_P * ‖ι_X w‖)
    (v : Ω → ℝ) (hv : v ∈ D) :
    ‖ι_X (v - careProj Q (careBasisFun φ T) v)‖ ≤
      (1 + C_P) * careApproxBound Q Q_K φ ι_X (ι_X v) := by
  set ψ := careBasisFun φ T
  have hψ : IsQuadOrthonormal Q ψ :=
    isQuadOrthonormal_careBasisFun_of_sqrtWeight_mul_eq Q φ hT hQ_K
  have h1CP_pos : 0 < 1 + C_P := by linarith
  have hdiv_le : ‖ι_X (v - careProj Q ψ v)‖ / (1 + C_P) ≤
      ⨅ v_K : careSpace φ T, ‖ι_X v - ι_X v_K.1‖ := by
    refine le_ciInf fun v_K ↦ (div_le_iff₀ h1CP_pos).mpr ?_
    have hv_span : v_K.1 ∈ Submodule.span ℝ (Set.range ψ) := by rw [← careSpace_def]; exact v_K.2
    have hproj_sub : careProj Q ψ (v - v_K.1) = careProj Q ψ v - v_K.1 := by
      rw [careProj_def, careCoeffVec_sub, careReconstruct_sub, ← careProj_def, ← careProj_def,
        careProj_eq_self_of_mem_span hψ hv_span]
    calc ‖ι_X (v - careProj Q ψ v)‖
        = ‖ι_X (v - v_K.1) - ι_X (careProj Q ψ (v - v_K.1))‖ := by
            rw [show v - careProj Q ψ v = (v - v_K.1) - careProj Q ψ (v - v_K.1) by
              rw [hproj_sub]; abel, map_sub]
      _ ≤ ‖ι_X (v - v_K.1)‖ + C_P * ‖ι_X (v - v_K.1)‖ :=
            (norm_sub_le _ _).trans
              (add_le_add le_rfl (hstab (v - v_K.1) (D.sub_mem hv (hcare_D v_K.2))))
      _ = ‖ι_X v - ι_X v_K.1‖ * (1 + C_P) := by rw [map_sub]; ring
  rw [mul_comm (1 + C_P)]
  exact (div_le_iff₀ h1CP_pos).mp
    (hdiv_le.trans (inf_norm_sub_careSpace_le_careApproxBound Q φ hT ι_X hinj (ι_X v)))

/-- Explicit time-step-independent spatial consistency constant combining the projection stability
constant `C_P`, `L²`/quadrature norm comparison constant `C_eq`, nonlinear Lipschitz constant `L_U`,
SAV lower bound `r_min`, and trajectory bounds `(B_L, B_ϕ', B_U, B_b)`. -/
noncomputable def careSpatialConsistencyConst
    (C_P C_eq L_U r_min B_L B_ϕ' B_U B_b : ℝ) : ℝ :=
  let B_UK := B_U + L_U * (1 + C_P) * B_L
  let C₁ := (1 + C_P) * (C_eq * (1 + L_U) + (L_U * B_ϕ' + B_UK) / (2 * r_min))
  let C₂ := 1 + B_b / (2 * r_min) + B_U * B_ϕ' / (4 * r_min ^ 3) + 1 / (2 * r_min)
  C₁ + C₂

theorem careSpatialConsistencyConst_def
    (C_P C_eq L_U r_min B_L B_ϕ' B_U B_b : ℝ) :
    careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b =
      let B_UK := B_U + L_U * (1 + C_P) * B_L
      let C₁ := (1 + C_P) * (C_eq * (1 + L_U) + (L_U * B_ϕ' + B_UK) / (2 * r_min))
      let C₂ := 1 + B_b / (2 * r_min) + B_U * B_ϕ' / (4 * r_min ^ 3) + 1 / (2 * r_min)
      C₁ + C₂ := by rfl

theorem careSpatialConsistencyConst_nonneg
    {C_P C_eq L_U r_min B_L B_ϕ' B_U B_b : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hB_L : 0 ≤ B_L) (hB_ϕ' : 0 ≤ B_ϕ') (hB_U : 0 ≤ B_U) (hB_b : 0 ≤ B_b) :
    0 ≤ careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b := by
  rw [careSpatialConsistencyConst_def]; dsimp only
  have h1CP : 0 ≤ 1 + C_P := by linarith
  have h2r_pos : 0 < 2 * r_min := by linarith
  have h4r3_pos : 0 < 4 * r_min ^ 3 := mul_pos (by norm_num) (pow_pos hr_min 3)
  have hB_UK_nn : 0 ≤ B_U + L_U * (1 + C_P) * B_L :=
    add_nonneg hB_U (mul_nonneg (mul_nonneg hL_U h1CP) hB_L)
  exact add_nonneg
    (mul_nonneg h1CP (add_nonneg (mul_nonneg hC_eq (by linarith))
      (div_nonneg (add_nonneg (mul_nonneg hL_U hB_ϕ') hB_UK_nn) h2r_pos.le)))
    (add_nonneg (add_nonneg (add_nonneg zero_le_one (div_nonneg hB_b h2r_pos.le))
      (div_nonneg (mul_nonneg hB_U hB_ϕ') h4r3_pos.le))
      (div_nonneg zero_le_one h2r_pos.le))

/-- Explicit-constant uniform spatial consistency bound over `t ∈ Set.Icc 0 T`: under graph/`L²`
projection stability, nodal sampling injectivity, trajectory boundedness, and positivity of `r` and
`r̂_K`, the spatial defects `(ξ_G, ξ_{L, U}, ξ_r)` are uniformly bounded by
`careSpatialConsistencyConst ... * (𝔄_{M,N,K}(T) + 𝔔_{M,N,K}(T))`. -/
theorem care_spatial_consistency_explicit_le
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    (hinj_L : IsNodalSamplingInjective Q φ (graphLift L_H ι))
    (hinj_G : IsNodalSamplingInjective Q φ (graphLift G_H ι))
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U B_b : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hB_L : 0 ≤ B_L) (hB_ϕ' : 0 ≤ B_ϕ') (hB_U : 0 ≤ B_U) (hB_b : 0 ≤ B_b)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ} {c_star c_star' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hb_bdd : ∀ t ∈ Set.Icc 0 T,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ (c_star t)‖ ≤ B_b)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let ψ := careBasisFun φ T_mat
    let b_K := careSAVDirVec Q ψ E₁_Q U C₀
    ‖careMobilityDefect G_K c_star' d_star t‖ +
      ‖carePotentialDefect L_K b_K c_star d_star r t‖ +
      |careScalarDefect b_K c_star c_star' r' t| ≤
        careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b *
          (careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
            careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) := by
  dsimp only
  set ψ := careBasisFun φ T_mat
  set b_K := careSAVDirVec Q ψ E₁_Q U C₀
  have h1CP : 0 ≤ 1 + C_P := by linarith
  have h2r_pos : 0 < 2 * r_min := by linarith
  have h4r3_pos : 0 < 4 * r_min ^ 3 := mul_pos (by norm_num) (pow_pos hr_min 3)
  set B_UK : ℝ := B_U + L_U * (1 + C_P) * B_L
  have hB_UK_nn : 0 ≤ B_UK := add_nonneg hB_U (mul_nonneg (mul_nonneg hL_U h1CP) hB_L)
  set C₁ : ℝ := (1 + C_P) * (C_eq * (1 + L_U) + (L_U * B_ϕ' + B_UK) / (2 * r_min))
  set C₂ : ℝ := 1 + B_b / (2 * r_min) + B_U * B_ϕ' / (4 * r_min ^ 3) + 1 / (2 * r_min)
  set C_sp : ℝ := careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
  have hC_sp_eq : C_sp = C₁ + C₂ := rfl
  have hC_sp_nn : 0 ≤ C_sp :=
    careSpatialConsistencyConst_nonneg hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b
  have hA_bdd : BddAbove ((fun τ ↦ carePointwiseApproxError Q Q_K φ ι L_H G_H
      (ϕ τ) (ϕ' τ) (μ τ)) '' Set.Icc 0 T) := by
    refine ⟨B_L + B_G + B_ϕ', ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [carePointwiseApproxError_def]
    linarith [careApproxBound_le_norm Q Q_K φ (graphLift L_H ι) (graphLift L_H ι (ϕ τ)),
      careApproxBound_le_norm Q Q_K φ (graphLift G_H ι) (graphLift G_H ι (μ τ)),
      careApproxBound_le_norm Q Q_K φ ι (ι (ϕ' τ)), hL_bdd τ hτ, hG_bdd τ hτ, hϕ'_bdd τ hτ]
  have hψ : IsQuadOrthonormal Q ψ :=
    isQuadOrthonormal_careBasisFun_of_sqrtWeight_mul_eq Q φ hT_mat hQ_K
  set ϕ_K := careProj Q ψ (ϕ t); set ϕ'_K := careProj Q ψ (ϕ' t); set μ_K := careProj Q ψ (μ t)
  set r_hat := careProjectedScalar E₁_Q C₀ ϕ_K
  have hr_pos : 0 < r t := lt_of_lt_of_le hr_min (hr_lb t ht)
  have hr_hat_pos : 0 < r_hat := lt_of_lt_of_le hr_min (hr_hat_lb t ht)
  have hErr_L := norm_sub_careProj_le_careApproxBound Q φ hT_mat hQ_K (graphLift L_H ι) hinj_L
    D hcare_D hC_P hstab_L (ϕ t) (hϕ_D t ht)
  have hErr_G := norm_sub_careProj_le_careApproxBound Q φ hT_mat hQ_K (graphLift G_H ι) hinj_G
    D hcare_D hC_P hstab_G (μ t) (hμ_D t ht)
  have hErr_H := norm_sub_careProj_le_careApproxBound Q φ hT_mat hQ_K ι hinj_H
    D hcare_D hC_P hstab_H (ϕ' t) (hϕ'_D t ht)
  set a_L := careApproxBound Q Q_K φ (graphLift L_H ι) (graphLift L_H ι (ϕ t))
  set a_G := careApproxBound Q Q_K φ (graphLift G_H ι) (graphLift G_H ι (μ t))
  set a_H := careApproxBound Q Q_K φ ι (ι (ϕ' t))
  have ha_L_nn : 0 ≤ a_L := careApproxBound_nonneg _ _ _ _ _
  have ha_G_nn : 0 ≤ a_G := careApproxBound_nonneg _ _ _ _ _
  have ha_H_nn : 0 ≤ a_H := careApproxBound_nonneg _ _ _ _ _
  have hϕ_diff : ‖ι (ϕ t - ϕ_K)‖ ≤ (1 + C_P) * a_L := (norm_le_graphNorm L_H _).trans hErr_L
  have hϕ_sub_D : ϕ t - ϕ_K ∈ D :=
    D.sub_mem (hϕ_D t ht) (hcare_D (by rw [careSpace_def]; exact careProj_mem_span Q ψ (ϕ t)))
  have hμ_sub_D : μ t - μ_K ∈ D :=
    D.sub_mem (hμ_D t ht) (hcare_D (by rw [careSpace_def]; exact careProj_mem_span Q ψ (μ t)))
  have hL_diff : ‖ι (L (ϕ t - ϕ_K))‖ ≤ (1 + C_P) * a_L := by
    rw [hL_int _ hϕ_sub_D]; exact (norm_apply_le_graphNorm L_H _).trans hErr_L
  have hG_diff : ‖ι (G (μ t - μ_K))‖ ≤ (1 + C_P) * a_G := by
    rw [hG_int _ hμ_sub_D]; exact (norm_apply_le_graphNorm G_H _).trans hErr_G
  have hU_diff : ‖ι (U (ϕ t) - U ϕ_K)‖ ≤ L_U * (1 + C_P) * a_L :=
    ((hU_lip t ht).trans (mul_le_mul_of_nonneg_left hϕ_diff hL_U)).trans_eq (by ring)
  have hr_diff : |r_hat - r t| ≤ |E₁ (ϕ t) - E₁_Q ϕ_K| / (2 * r_min) := by
    have hr_sq : r t ^ 2 = E₁ (ϕ t) + C₀ := by
      rw [hr_eq t ht]; refine savScalar_sq ?_; by_contra hneg
      have h0 : savScalar E₁ C₀ (ϕ t) = 0 := by
        rw [savScalar_def]; exact Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le
      linarith [hr_eq t ht ▸ hr_pos]
    have hr_hat_sq : r_hat ^ 2 = E₁_Q ϕ_K + C₀ := by
      rw [show r_hat = Real.sqrt (E₁_Q ϕ_K + C₀) from rfl]
      refine Real.sq_sqrt ?_; by_contra hneg
      have h0 : r_hat = 0 := by
        rw [show r_hat = Real.sqrt (E₁_Q ϕ_K + C₀) from rfl]
        exact Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le
      linarith
    have habs : |r_hat - r t| * (r_hat + r t) = |E₁ (ϕ t) - E₁_Q ϕ_K| := by
      rw [← abs_of_pos (by linarith : 0 < r_hat + r t), ← abs_mul,
        show (r_hat - r t) * (r_hat + r t) = E₁_Q ϕ_K - E₁ (ϕ t) by linarith, abs_sub_comm]
    rw [le_div_iff₀ h2r_pos]; nlinarith [abs_nonneg (r_hat - r t), hr_lb t ht, hr_hat_lb t ht]
  have hξ_G : ‖careMobilityDefect G_K c_star' d_star t‖ ≤
      C_eq * (1 + C_P) * a_G + quadProjDefect Q ψ ι (G (μ t - μ_K)) +
        ‖(careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (careCoeffVec Q ψ (μ t))‖ := by
    have hsplit : careMobilityDefect G_K c_star' d_star t =
        careMobilityDefect (careReducedOpMatrix Q ψ G) c_star' d_star t +
          (careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (d_star t) := by
      rw [careMobilityDefect_def, careMobilityDefect_def, map_sub, LinearMap.sub_apply]; abel
    rw [hsplit, careMobilityDefect_eq Q ψ G (hϕ'_eq t ht) (hc' t ht) (hd t ht), hd t ht]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    linarith [norm_careCoeffVec_le hψ ι hC_eq heq_norm (G (μ t - μ_K)),
      mul_le_mul_of_nonneg_left hG_diff hC_eq]
  have hξ_L : ‖carePotentialDefect L_K b_K c_star d_star r t‖ ≤
      C_eq * (1 + L_U) * (1 + C_P) * a_L +
        quadProjDefect Q ψ ι (L (ϕ t - ϕ_K)) + quadProjDefect Q ψ ι (U (ϕ t) - U ϕ_K) +
        ‖(careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ (ϕ t))‖ +
        (B_b / (2 * r_min)) * |E₁ (ϕ t) - E₁_Q ϕ_K| := by
    have hsplit : carePotentialDefect L_K b_K c_star d_star r t =
        carePotentialDefect (careReducedOpMatrix Q ψ L) b_K c_star d_star r t +
          (careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (c_star t) := by
      rw [carePotentialDefect_def, carePotentialDefect_def, map_sub, LinearMap.sub_apply]; abel
    rw [hsplit, carePotentialDefect_eq Q ψ L E₁_Q U C₀ (hμ_eq t ht) (hc t ht) (hd t ht)
      hr_hat_pos, hc t ht, careCoeffVec_add]
    have h1 := norm_careCoeffVec_le hψ ι hC_eq heq_norm (L (ϕ t - ϕ_K))
    have h2 := norm_careCoeffVec_le hψ ι hC_eq heq_norm (U (ϕ t) - U ϕ_K)
    have h3 : ‖(r_hat - r t) • b_K (careCoeffVec Q ψ (ϕ t))‖ ≤
        (B_b / (2 * r_min)) * |E₁ (ϕ t) - E₁_Q ϕ_K| := by
      rw [norm_smul, Real.norm_eq_abs, ← hc t ht]
      exact (mul_le_mul hr_diff (hb_bdd t ht) (norm_nonneg _)
        (div_nonneg (abs_nonneg _) h2r_pos.le)).trans_eq (by ring)
    linarith [norm_add_le
      (careCoeffVec Q ψ (L (ϕ t - ϕ_K)) + careCoeffVec Q ψ (U (ϕ t) - U ϕ_K) +
        (r_hat - r t) • b_K (careCoeffVec Q ψ (ϕ t)))
      ((careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ (ϕ t))),
      norm_add_le (careCoeffVec Q ψ (L (ϕ t - ϕ_K)) + careCoeffVec Q ψ (U (ϕ t) - U ϕ_K))
        ((r_hat - r t) • b_K (careCoeffVec Q ψ (ϕ t))),
      norm_add_le (careCoeffVec Q ψ (L (ϕ t - ϕ_K))) (careCoeffVec Q ψ (U (ϕ t) - U ϕ_K)),
      mul_le_mul_of_nonneg_left hL_diff hC_eq, mul_le_mul_of_nonneg_left hU_diff hC_eq]
  have hU_K_bdd : ‖ι (U ϕ_K)‖ ≤ B_UK := by
    have hϕ_diff_raw : ‖ι (ϕ t - ϕ_K)‖ ≤ (1 + C_P) * B_L := by
      have htri : ‖ι (ϕ t - ϕ_K)‖ ≤ ‖ι (ϕ t)‖ + ‖ι ϕ_K‖ := by rw [map_sub]; exact norm_sub_le _ _
      have hϕ_t : ‖ι (ϕ t)‖ ≤ B_L := (norm_le_graphNorm L_H (ι (ϕ t))).trans (hL_bdd t ht)
      have hϕK_t : ‖ι ϕ_K‖ ≤ C_P * B_L :=
        (hstab_H (ϕ t) (hϕ_D t ht)).trans (mul_le_mul_of_nonneg_left hϕ_t hC_P)
      linarith [htri, hϕ_t, hϕK_t]
    rw [show ι (U ϕ_K) = ι (U (ϕ t)) - ι (U (ϕ t) - U ϕ_K) by rw [map_sub]; abel]
    exact ((norm_sub_le _ _).trans (add_le_add (hU_bdd t ht)
      ((hU_lip t ht).trans (mul_le_mul_of_nonneg_left hϕ_diff_raw hL_U)))).trans_eq (by ring)
  have hξ_r : |careScalarDefect b_K c_star c_star' r' t| ≤
      (L_U * B_ϕ' / (2 * r_min)) * ((1 + C_P) * a_L) +
        (B_UK / (2 * r_min)) * ((1 + C_P) * a_H) +
        (1 / (2 * r_min)) * |quadInner Q (U ϕ_K) ϕ'_K - ⟪ι (U ϕ_K), ι ϕ'_K⟫_ℝ| +
        (B_U * B_ϕ' / (4 * r_min ^ 3)) * |E₁ (ϕ t) - E₁_Q ϕ_K| := by
    rw [careScalarDefect_eq hψ ι E₁_Q U C₀ (hr'_eq t ht) (hc t ht) (hc' t ht)]
    set I := ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ; set I_Q := quadInner Q (U ϕ_K) ϕ'_K
    rw [show (1 / 2 : ℝ) * (I / r t - I_Q / r_hat) =
      (I * (r_hat - r t)) / (2 * r t * r_hat) + (I - I_Q) / (2 * r_hat) by
        field_simp [hr_pos.ne', hr_hat_pos.ne']; ring]
    have hI_bdd : |I| ≤ B_U * B_ϕ' :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hU_bdd t ht) (hϕ'_bdd t ht) (norm_nonneg _) hB_U)
    have hterm1 : |(I * (r_hat - r t)) / (2 * r t * r_hat)| ≤
        (B_U * B_ϕ' / (4 * r_min ^ 3)) * |E₁ (ϕ t) - E₁_Q ϕ_K| := by
      have hden_pos : 0 < 2 * r_min ^ 2 := mul_pos two_pos (pow_pos hr_min 2)
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos two_pos hr_pos) hr_hat_pos)]
      calc |I| * |r_hat - r t| / (2 * r t * r_hat)
          ≤ |I| * |r_hat - r t| / (2 * r_min ^ 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hden_pos
              (by nlinarith [hr_lb t ht, hr_hat_lb t ht])
        _ ≤ (B_U * B_ϕ') * (|E₁ (ϕ t) - E₁_Q ϕ_K| / (2 * r_min)) / (2 * r_min ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hI_bdd hr_diff (abs_nonneg _) (mul_nonneg hB_U hB_ϕ')) hden_pos.le
        _ = (B_U * B_ϕ' / (4 * r_min ^ 3)) * |E₁ (ϕ t) - E₁_Q ϕ_K| := by ring
    have hIdiff_abs : |I - I_Q| ≤
        L_U * B_ϕ' * ((1 + C_P) * a_L) + B_UK * ((1 + C_P) * a_H) +
          |I_Q - ⟪ι (U ϕ_K), ι ϕ'_K⟫_ℝ| := by
      rw [show I - I_Q = ⟪ι (U (ϕ t) - U ϕ_K), ι (ϕ' t)⟫_ℝ + ⟪ι (U ϕ_K), ι (ϕ' t - ϕ'_K)⟫_ℝ -
        (I_Q - ⟪ι (U ϕ_K), ι ϕ'_K⟫_ℝ) by
          rw [map_sub, map_sub, inner_sub_left, inner_sub_right]; ring]
      have hp1 : |⟪ι (U (ϕ t) - U ϕ_K), ι (ϕ' t)⟫_ℝ| ≤ L_U * B_ϕ' * ((1 + C_P) * a_L) :=
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hU_diff (hϕ'_bdd t ht) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hL_U h1CP) ha_L_nn))).trans_eq (by ring)
      have hp2 : |⟪ι (U ϕ_K), ι (ϕ' t - ϕ'_K)⟫_ℝ| ≤ B_UK * ((1 + C_P) * a_H) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hU_K_bdd hErr_H (norm_nonneg _) hB_UK_nn)
      have htri_sub := norm_sub_le
        (⟪ι (U (ϕ t) - U ϕ_K), ι (ϕ' t)⟫_ℝ + ⟪ι (U ϕ_K), ι (ϕ' t - ϕ'_K)⟫_ℝ)
        (I_Q - ⟪ι (U ϕ_K), ι ϕ'_K⟫_ℝ)
      simp only [Real.norm_eq_abs] at htri_sub
      linarith [abs_add_le ⟪ι (U (ϕ t) - U ϕ_K), ι (ϕ' t)⟫_ℝ ⟪ι (U ϕ_K), ι (ϕ' t - ϕ'_K)⟫_ℝ]
    have hterm2 : |(I - I_Q) / (2 * r_hat)| ≤
        (L_U * B_ϕ' / (2 * r_min)) * ((1 + C_P) * a_L) +
          (B_UK / (2 * r_min)) * ((1 + C_P) * a_H) +
          (1 / (2 * r_min)) * |I_Q - ⟪ι (U ϕ_K), ι ϕ'_K⟫_ℝ| := by
      rw [abs_div, abs_of_pos (mul_pos two_pos hr_hat_pos)]
      exact ((div_le_div_of_nonneg_left (abs_nonneg _) h2r_pos
        (by linarith [hr_hat_lb t ht])).trans
        (div_le_div_of_nonneg_right hIdiff_abs h2r_pos.le)).trans_eq (by ring)
    linarith [abs_add_le ((I * (r_hat - r t)) / (2 * r t * r_hat)) ((I - I_Q) / (2 * r_hat))]
  set q_lin := quadProjDefect Q ψ ι (G (μ t - μ_K)) + quadProjDefect Q ψ ι (L (ϕ t - ϕ_K)) +
    quadProjDefect Q ψ ι (U (ϕ t) - U ϕ_K) +
    (‖(careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (careCoeffVec Q ψ (μ t))‖ +
      ‖(careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ (ϕ t))‖)
  set q_iq := |quadInner Q (U ϕ_K) ϕ'_K - ⟪ι (U ϕ_K), ι ϕ'_K⟫_ℝ|
  set q_e1 := |E₁ (ϕ t) - E₁_Q ϕ_K|
  have hq_lin_nn : 0 ≤ q_lin := by
    linarith [quadProjDefect_nonneg Q ψ ι (G (μ t - μ_K)),
      quadProjDefect_nonneg Q ψ ι (L (ϕ t - ϕ_K)), quadProjDefect_nonneg Q ψ ι (U (ϕ t) - U ϕ_K),
      norm_nonneg ((careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (careCoeffVec Q ψ (μ t))),
      norm_nonneg ((careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ (ϕ t)))]
  have hC₂_nn : 0 ≤ C₂ := add_nonneg (add_nonneg (add_nonneg zero_le_one
    (div_nonneg hB_b h2r_pos.le)) (div_nonneg (mul_nonneg hB_U hB_ϕ') h4r3_pos.le))
    (div_nonneg zero_le_one h2r_pos.le)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg h1CP (add_nonneg (mul_nonneg hC_eq (by linarith))
    (div_nonneg (add_nonneg (mul_nonneg hL_U hB_ϕ') hB_UK_nn) h2r_pos.le))
  have haL_le : (C_eq * (1 + L_U) * (1 + C_P) + (L_U * B_ϕ' / (2 * r_min)) * (1 + C_P)) * a_L ≤
      C_sp * a_L := by
    refine mul_le_mul_of_nonneg_right ?_ ha_L_nn
    have hrem : 0 ≤ (1 + C_P) * (B_UK / (2 * r_min)) :=
      mul_nonneg h1CP (div_nonneg hB_UK_nn h2r_pos.le)
    linarith [hC_sp_eq, hC₂_nn,
      show C_eq * (1 + L_U) * (1 + C_P) + (L_U * B_ϕ' / (2 * r_min)) * (1 + C_P) +
        (1 + C_P) * (B_UK / (2 * r_min)) = C₁ by dsimp only [C₁]; ring]
  have haG_le : (C_eq * (1 + C_P)) * a_G ≤ C_sp * a_G := by
    refine mul_le_mul_of_nonneg_right ?_ ha_G_nn
    have hrem : 0 ≤ (1 + C_P) * (C_eq * L_U + (L_U * B_ϕ' + B_UK) / (2 * r_min)) :=
      mul_nonneg h1CP (add_nonneg (mul_nonneg hC_eq hL_U)
        (div_nonneg (add_nonneg (mul_nonneg hL_U hB_ϕ') hB_UK_nn) h2r_pos.le))
    linarith [hC_sp_eq, hC₂_nn,
      show C_eq * (1 + C_P) +
        (1 + C_P) * (C_eq * L_U + (L_U * B_ϕ' + B_UK) / (2 * r_min)) = C₁ by dsimp only [C₁]; ring]
  have haH_le : ((B_UK / (2 * r_min)) * (1 + C_P)) * a_H ≤ C_sp * a_H := by
    refine mul_le_mul_of_nonneg_right ?_ ha_H_nn
    have hrem : 0 ≤ (1 + C_P) * (C_eq * (1 + L_U) + L_U * B_ϕ' / (2 * r_min)) :=
      mul_nonneg h1CP (add_nonneg (mul_nonneg hC_eq (by linarith))
        (div_nonneg (mul_nonneg hL_U hB_ϕ') h2r_pos.le))
    linarith [hC_sp_eq, hC₂_nn,
      show (B_UK / (2 * r_min)) * (1 + C_P) +
        (1 + C_P) * (C_eq * (1 + L_U) + L_U * B_ϕ' / (2 * r_min)) = C₁ by dsimp only [C₁]; ring]
  have hqlin_le : 1 * q_lin ≤ C_sp * q_lin := mul_le_mul_of_nonneg_right (by
    rw [hC_sp_eq]; dsimp only [C₂]
    linarith [hC₁_nn, div_nonneg hB_b h2r_pos.le,
      div_nonneg (mul_nonneg hB_U hB_ϕ') h4r3_pos.le, div_nonneg zero_le_one h2r_pos.le]) hq_lin_nn
  have hqiq_le : (1 / (2 * r_min)) * q_iq ≤ C_sp * q_iq := mul_le_mul_of_nonneg_right (by
    rw [hC_sp_eq]; dsimp only [C₂]
    linarith [hC₁_nn, div_nonneg hB_b h2r_pos.le,
      div_nonneg (mul_nonneg hB_U hB_ϕ') h4r3_pos.le]) (abs_nonneg _)
  have hqe1_le : (B_b / (2 * r_min) + B_U * B_ϕ' / (4 * r_min ^ 3)) * q_e1 ≤ C_sp * q_e1 :=
    mul_le_mul_of_nonneg_right (by
      rw [hC_sp_eq]; dsimp only [C₂]; linarith [hC₁_nn, div_nonneg zero_le_one h2r_pos.le])
      (abs_nonneg _)
  have hpt : ‖careMobilityDefect G_K c_star' d_star t‖ +
      ‖carePotentialDefect L_K b_K c_star d_star r t‖ +
      |careScalarDefect b_K c_star c_star' r' t| ≤
      C_sp * (carePointwiseApproxError Q Q_K φ ι L_H G_H (ϕ t) (ϕ' t) (μ t) +
        carePointwiseQuadratureError Q ψ ι L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) := by
    rw [carePointwiseApproxError_def, carePointwiseQuadratureError_def,
      show (a_L + a_G + a_H) +
          (quadProjDefect Q ψ ι (G (μ t - μ_K)) + quadProjDefect Q ψ ι (L (ϕ t - ϕ_K)) +
            quadProjDefect Q ψ ι (U (ϕ t) - U ϕ_K) + q_iq +
            (‖(careReducedOpMatrix Q ψ G - G_K).toEuclideanLin (careCoeffVec Q ψ (μ t))‖ +
              ‖(careReducedOpMatrix Q ψ L - L_K).toEuclideanLin (careCoeffVec Q ψ (ϕ t))‖) + q_e1) =
          (a_L + a_G + a_H) + (q_lin + q_iq + q_e1) by dsimp only [q_lin]; ring]
    linarith [hξ_G, hξ_L, hξ_r, haL_le, haG_le, haH_le, hqlin_le, hqiq_le, hqe1_le]
  exact hpt.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_csSup hA_bdd ⟨t, ht, rfl⟩) (le_csSup hQ_bdd ⟨t, ht, rfl⟩)) hC_sp_nn)

/-- Uniform spatial consistency bound over `t ∈ Set.Icc 0 T`: under graph/`L²` projection
stability, nodal sampling injectivity, trajectory boundedness, and positivity of `r` and `r̂_K`,
there exists `C ≥ 0` (independent of any time step `dt`) such that for every `t ∈ Set.Icc 0 T`,
`‖ξ_G(t)‖ + ‖ξ_{L, U}(t)‖ + |ξ_r(t)| ≤ C * (𝔄_{M,N,K}(T) + 𝔔_{M,N,K}(T))`. -/
theorem care_spatial_consistency_le
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    (hinj_L : IsNodalSamplingInjective Q φ (graphLift L_H ι))
    (hinj_G : IsNodalSamplingInjective Q φ (graphLift G_H ι))
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U B_b : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hB_L : 0 ≤ B_L) (hB_ϕ' : 0 ≤ B_ϕ') (hB_U : 0 ≤ B_U) (hB_b : 0 ≤ B_b)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ} {c_star c_star' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hb_bdd : ∀ t ∈ Set.Icc 0 T,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ (c_star t)‖ ≤ B_b)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T)) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T,
      let ψ := careBasisFun φ T_mat
      let b_K := careSAVDirVec Q ψ E₁_Q U C₀
      ‖careMobilityDefect G_K c_star' d_star t‖ +
        ‖carePotentialDefect L_K b_K c_star d_star r t‖ +
        |careScalarDefect b_K c_star c_star' r' t| ≤
          C * (careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
            careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) :=
  ⟨careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b,
    careSpatialConsistencyConst_nonneg hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b,
    fun _ ht ↦ care_spatial_consistency_explicit_le Q φ hT_mat hQ_K ι L G L_H G_H D hcare_D
      hL_int hG_int L_K G_K E₁ E₁_Q U C₀ T hinj_H hinj_L hinj_G hC_P hC_eq hL_U hr_min hB_L hB_ϕ'
      hB_U hB_b hstab_H hstab_L hstab_G heq_norm hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq hc hc'
      hd hr_lb hr_hat_lb hU_lip hL_bdd hG_bdd hϕ'_bdd hU_bdd hb_bdd hQ_bdd ht⟩

end ConsistencyBounds

end SpatialConsistency

end Papers.arxiv_2608_25300
