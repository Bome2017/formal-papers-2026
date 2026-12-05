module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21527.LocalElimination

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Viscous Drag Force Example with Kinematic Viscosity Constraint

Formalization of Section 4 of Umpei Miyamoto, *A linear-algebraic formulation of dimensional
analysis with constraints* (`arXiv:2603.21527v2`), demonstrating the framework on viscous drag force
`F_D` with redundant kinematic viscosity `ν = μ / ρ`.

## Main declarations

- `Papers.arxiv_2603_21527.dragA`, `Papers.arxiv_2603_21527.dragA_rank`,
  `Papers.arxiv_2603_21527.dimlessCount_dragA`: the `3 × 6` dimension matrix of
  `(F_D, ρ, U, L, μ, ν)` with `rank A = 3` and `d = 3`.
- `Papers.arxiv_2603_21527.dragE`,
  `Papers.arxiv_2603_21527.dragE_isKernelBasisMatrix`,
  `Papers.arxiv_2603_21527.piVec_dragE_zero`,
  `Papers.arxiv_2603_21527.piVec_dragE_one`,
  `Papers.arxiv_2603_21527.piVec_dragE_two`: explicit kernel basis matrix yielding
  `π₁ = C_D = F_D/(ρ U² L²)`, `π₂ = Re = ρ U L / μ`, and `π₃ = U L / ν`.
- `Papers.arxiv_2603_21527.dragPsi`, `Papers.arxiv_2603_21527.dragPhi`,
  `Papers.arxiv_2603_21527.dragPhi_eq_zero_iff`, `Papers.arxiv_2603_21527.dragJ`,
  `Papers.arxiv_2603_21527.dragJ_scaleInvariant`,
  `Papers.arxiv_2603_21527.drag_effectiveDimlessCount`,
  `Papers.arxiv_2603_21527.constraintManifold_dragPsi_isEmbeddedSubmanifold`,
  `Papers.arxiv_2603_21527.constraintManifold_dragPsi_tangentSubspace`: logarithmic form
  `ψ(y) = y₂ - y₅ + y₆` of `ν = μ / ρ` (0-indexed `y 1 - y 4 + y 5`), scale invariance
  `J Aᵀ = 0`, `5`-dimensional locally flat `C^ω` constraint submanifold with `T_y ℳ = ker dragJ`,
  and effective count `d_eff = 2`.
- `Papers.arxiv_2603_21527.dragC`, `Papers.arxiv_2603_21527.reducedConstraintMatrix_drag`,
  `Papers.arxiv_2603_21527.dragC_isReducedRowEchelon`,
  `Papers.arxiv_2603_21527.dragC_mulVec_eq_zero_iff`,
  `Papers.arxiv_2603_21527.drag_pi_ratio_eq_one_of_constraint`,
  `Papers.arxiv_2603_21527.drag_pi_ratio_deriv_eq_zero`,
  `Papers.arxiv_2603_21527.drag_pi_ratio_const_on_Icc`: explicit reduced matrix
  `C = [0, 1, -1]` in reduced row echelon form with pivot column `π₂`, linearized constraint
  `δ ln π₂ - δ ln π₃ = 0`, elimination `π₂ = π₃`, and constancy of `π₂ / π₃` along constrained
  curves.
- `Papers.arxiv_2603_21527.drag_buckingham_relation`,
  `Papers.arxiv_2603_21527.drag_buckingham_relation_zero`,
  `Papers.arxiv_2603_21527.drag_law_local_contDiffOn`,
  `Papers.arxiv_2603_21527.drag_law_cd_eq_f_re_local`,
  `Papers.arxiv_2603_21527.stokesQuadratic_witness`: global and local reduction to `F(C_D, Re)`,
  `F(C_D, Re) = 0`, and `C_D = f(Re)`, plus an explicit non-degenerate physical drag witness.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2603.21527v2`, Section 4):
  - Equation (46) (`ν = μ / ρ`): `dragPhi`, `dragPhi_eq_zero_iff`.
  - Equation (47) (`(x₁, …, x₆) = (F_D, ρ, U, L, μ, ν)`, `n = 6`): variable indexing in `dragA`.
  - Equation (48): `dragA`, `dragA_rank`, `dimlessCount_dragA`.
  - Equation (49): `dragE`, `dragE_isKernelBasisMatrix`.
  - Equation (50): `piVec_dragE_zero`, `piVec_dragE_one`, `piVec_dragE_two`.
  - Equation (51): `dragPsi`, `dragPhi_eq_dragPsi_logVec`,
    `constraintManifold_dragPsi_isEmbeddedSubmanifold`,
    `constraintManifold_dragPsi_tangentSubspace`.
  - Equation (52): `dragJ`, `jacobianMatrix_dragPsi`, `dragJ_rank`, `dragJ_scaleInvariant`.
  - Equation (53): `drag_effectiveDimlessCount`.
  - Equation (54) (with Eqs. 40–41 for `J = C Eᵀ` and `C = J E (Eᵀ E)⁻¹`): `dragC`,
    `dragC_mul_transpose`, `reducedConstraintMatrix_drag`, `dragC_isLeadingEntry`,
    `dragC_isReducedRowEchelon`.
  - Equation (55) (`δ ln π₂ - δ ln π₃ = 0`): `dragC_mulVec_eq_zero_iff`.
  - Equation (56) (`π₂ / π₃ = const`): `drag_pi_ratio_eq_one_of_constraint`,
    `drag_pi_ratio_deriv_eq_zero`, `drag_pi_ratio_const_on_Icc`.
  - Equation (57) (`C_D = f(Re)`): `drag_buckingham_relation`, `drag_buckingham_relation_zero`,
    `drag_law_local_contDiffOn`, `drag_law_cd_eq_f_re_local`, `stokesQuadraticForce`,
    `stokesQuadratic_witness`.

## Formalization notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Manifold Matrix Module Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Dimension matrix `A`, kernel basis `E`, and candidate dimensionless groups -/

section DragDimensionAndBasis

/-- Dimension matrix `A ∈ ℝ^{3 × 6}` for `(F_D, ρ, U, L, μ, ν)` in `(M, L, T)` (Eqs. 47–48). -/
@[expose] def dragA : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of
    ![![1, 1, 0, 0, 1, 0],
      ![1, -3, 1, 1, -1, 2],
      ![-2, 0, -1, 0, -1, -1]]

/-- `dragA` has full row rank `3` (Eq. 48). -/
theorem dragA_rank : dragA.rank = 3 := by
  have hli : LinearIndependent ℝ dragA.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h3 := congrFun hc 3
    have h5 := congrFun hc 5
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, Matrix.row_apply, dragA,
      Matrix.of_apply, smul_eq_mul, Pi.zero_apply] at h0 h3 h5
    change c 0 * 1 + c 1 * 1 + c 2 * (-2) = 0 at h0
    change c 0 * 0 + c 1 * 1 + c 2 * 0 = 0 at h3
    change c 0 * 0 + c 1 * 2 + c 2 * (-1) = 0 at h5
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hc0 : c 0 = 0 := by linarith
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 3)

/-- Unconstrained number of candidate dimensionless groups `d = 6 - rank A = 3` (Eq. 48). -/
theorem dimlessCount_dragA : dimlessCount dragA = 3 := by
  rw [dimlessCount_eq, dragA_rank]

/-- Explicit kernel basis matrix `E = [e₁, e₂, e₃] ∈ ℝ^{6 × 3}` for `ker dragA` (Eq. 49). -/
@[expose] def dragE : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of
    ![![1, 0, 0],
      ![-1, 1, 0],
      ![-2, 1, 1],
      ![-2, 1, 1],
      ![0, -1, 0],
      ![0, 0, -1]]

/-- Verification that `dragE` is a valid kernel basis matrix of `dragA`. -/
theorem dragE_isKernelBasisMatrix : IsKernelBasisMatrix dragA dragE := by
  refine ⟨dimlessCount_dragA.symm, ?_, ?_⟩
  · ext i k
    fin_cases i <;> fin_cases k <;>
      simp [dragA, dragE, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
  · rw [← Matrix.rank_transpose]
    have hli : LinearIndependent ℝ dragEᵀ.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrFun hc 0
      have h4 := congrFun hc 4
      have h5 := congrFun hc 5
      simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, Matrix.row_apply,
        Matrix.transpose_apply, dragE, Matrix.of_apply, smul_eq_mul, Pi.zero_apply] at h0 h4 h5
      change c 0 * 1 + c 1 * 0 + c 2 * 0 = 0 at h0
      change c 0 * 0 + c 1 * (-1) + c 2 * 0 = 0 at h4
      change c 0 * 0 + c 1 * 0 + c 2 * (-1) = 0 at h5
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by linarith
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 3)

/-- Note that `dragEᵀ * dragE ≠ 1`: the chosen basis of `ker dragA` is not orthonormal. -/
theorem dragE_transpose_mul_self_ne_one : dragEᵀ * dragE ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dragE, Matrix.of_apply,
    Fin.sum_univ_six, Matrix.one_apply_eq] at h00
  norm_num at h00

private lemma rpow_neg_two_eq_inv_sq {a : ℝ} (ha : 0 < a) : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
  rw [Real.rpow_neg ha.le, Real.rpow_two]

private lemma rpow_neg_one_eq_inv {a : ℝ} (ha : 0 < a) : a ^ (-1 : ℝ) = a⁻¹ := by
  rw [Real.rpow_neg ha.le, Real.rpow_one]

/-- First dimensionless candidate `π₁ = F_D / (ρ U² L²)` (drag coefficient `C_D`, Eq. 50). -/
theorem piVec_dragE_zero {x : Fin 6 → ℝ} (hx : IsPosVec x) :
    piVec dragE x 0 = x 0 / (x 1 * x 2 ^ 2 * x 3 ^ 2) := by
  rw [piVec_apply, monomial_def, Fin.prod_univ_six]
  have h0 : (dragEᵀ 0) 0 = (1 : ℝ) := by simp [dragE]
  have h1 : (dragEᵀ 0) 1 = (-1 : ℝ) := by simp [dragE]
  have h2 : (dragEᵀ 0) 2 = (-2 : ℝ) := by simp [dragE]
  have h3 : (dragEᵀ 0) 3 = (-2 : ℝ) := by simp [dragE]
  have h4 : (dragEᵀ 0) 4 = (0 : ℝ) := by simp [dragE]
  have h5 : (dragEᵀ 0) 5 = (0 : ℝ) := by simp [dragE]
  rw [h0, h1, h2, h3, h4, h5, Real.rpow_one, rpow_neg_one_eq_inv (hx 1),
    rpow_neg_two_eq_inv_sq (hx 2), rpow_neg_two_eq_inv_sq (hx 3), Real.rpow_zero, Real.rpow_zero]
  ring

/-- Second dimensionless candidate `π₂ = ρ U L / μ` (Reynolds number `Re`, Eq. 50). -/
theorem piVec_dragE_one {x : Fin 6 → ℝ} (hx : IsPosVec x) :
    piVec dragE x 1 = x 1 * x 2 * x 3 / x 4 := by
  rw [piVec_apply, monomial_def, Fin.prod_univ_six]
  have h0 : (dragEᵀ 1) 0 = (0 : ℝ) := by simp [dragE]
  have h1 : (dragEᵀ 1) 1 = (1 : ℝ) := by simp [dragE]
  have h2 : (dragEᵀ 1) 2 = (1 : ℝ) := by simp [dragE]
  have h3 : (dragEᵀ 1) 3 = (1 : ℝ) := by simp [dragE]
  have h4 : (dragEᵀ 1) 4 = (-1 : ℝ) := by simp [dragE]
  have h5 : (dragEᵀ 1) 5 = (0 : ℝ) := by simp [dragE]
  rw [h0, h1, h2, h3, h4, h5, Real.rpow_zero, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    rpow_neg_one_eq_inv (hx 4), Real.rpow_zero]
  ring

/-- Third dimensionless candidate `π₃ = U L / ν` (Eq. 50). -/
theorem piVec_dragE_two {x : Fin 6 → ℝ} (hx : IsPosVec x) :
    piVec dragE x 2 = x 2 * x 3 / x 5 := by
  rw [piVec_apply, monomial_def, Fin.prod_univ_six]
  have h0 : (dragEᵀ 2) 0 = (0 : ℝ) := by simp [dragE]
  have h1 : (dragEᵀ 2) 1 = (0 : ℝ) := by simp [dragE]
  have h2 : (dragEᵀ 2) 2 = (1 : ℝ) := by simp [dragE]
  have h3 : (dragEᵀ 2) 3 = (1 : ℝ) := by simp [dragE]
  have h4 : (dragEᵀ 2) 4 = (0 : ℝ) := by simp [dragE]
  have h5 : (dragEᵀ 2) 5 = (-1 : ℝ) := by simp [dragE]
  rw [h0, h1, h2, h3, h4, h5, Real.rpow_zero, Real.rpow_zero, Real.rpow_one, Real.rpow_one,
    Real.rpow_zero, rpow_neg_one_eq_inv (hx 5)]
  ring

end DragDimensionAndBasis

/-! ### Constraint `ν = μ / ρ`, scale-invariant Jacobian, and `d_eff = 2` -/

section DragConstraint

/-- Logarithmic form of the kinematic viscosity constraint `ψ(y) = y₂ - y₅ + y₆ = 0`
(0-indexed `y 1 - y 4 + y 5`, Eq. 51). -/
@[expose] noncomputable def dragPsi (y : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ y 1 - y 4 + y 5

/-- Physical constraint `φ(x) = ln ν - ln(μ / ρ)` corresponding to `ν = μ / ρ` (Eq. 46). -/
@[expose] noncomputable def dragPhi (x : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ Real.log (x 5) - Real.log (x 4 / x 1)

/-- Agreement `dragPhi x = dragPsi (logVec x)` on positive vectors `ℝ_{>0}^6` (Eqs. 46, 51). -/
theorem dragPhi_eq_dragPsi_logVec {x : Fin 6 → ℝ} (hx : IsPosVec x) :
    dragPhi x = dragPsi (logVec x) := by
  ext i
  change Real.log (x 5) - Real.log (x 4 / x 1) =
    Real.log (x 1) - Real.log (x 4) + Real.log (x 5)
  rw [Real.log_div (hx 4).ne' (hx 1).ne']
  ring

/-- Equivalence `dragPhi x = 0 ↔ ν = μ / ρ` on `ℝ_{>0}^6` (Eq. 46). -/
theorem dragPhi_eq_zero_iff {x : Fin 6 → ℝ} (hx : IsPosVec x) :
    dragPhi x = 0 ↔ x 5 = x 4 / x 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    change Real.log (x 5) - Real.log (x 4 / x 1) = 0 at h0
    exact Real.log_injOn_pos (hx 5) (div_pos (hx 4) (hx 1)) (sub_eq_zero.1 h0)
  · intro h
    ext i
    change Real.log (x 5) - Real.log (x 4 / x 1) = 0
    rw [h, sub_self]

/-- Smoothness of `dragPsi` as a linear map on `EuclideanSpace ℝ (Fin 6)`. -/
theorem contDiff_dragPsi : ContDiff ℝ ω dragPsi := by
  let e1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  let e6 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).toContinuousLinearMap
  let p1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1).comp e6
  let p4 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4).comp e6
  let p5 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5).comp e6
  have hfun : dragPsi = fun y ↦ e1 (fun _ ↦ p1 y - p4 y + p5 y) := rfl
  rw [hfun]
  exact e1.contDiff.comp (contDiff_pi.2 fun _ ↦ (p1.contDiff.sub p4.contDiff).add p5.contDiff)

/-- Explicit Jacobian matrix `J = [0, 1, 0, 0, -1, 1]` of `dragPsi` (Eq. 52). -/
@[expose] def dragJ : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of ![![0, 1, 0, 0, -1, 1]]

/-- `jacobianMatrix dragPsi y = dragJ` everywhere on `EuclideanSpace ℝ (Fin 6)` (Eq. 52). -/
theorem jacobianMatrix_dragPsi (y : EuclideanSpace ℝ (Fin 6)) :
    jacobianMatrix dragPsi y = dragJ := by
  let e1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
  let e6 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).toContinuousLinearMap
  let p1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1).comp e6
  let p4 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4).comp e6
  let p5 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5).comp e6
  let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    e1.comp (ContinuousLinearMap.pi fun _ ↦ (p1 - p4) + p5)
  have hfun : dragPsi = ⇑L := rfl
  have hfderiv : fderiv ℝ dragPsi y = L := by
    rw [hfun]
    exact L.hasFDerivAt.fderiv
  ext i j
  fin_cases i
  fin_cases j <;> simp [jacobianMatrix_apply, hfderiv, L, e1, p1, p4, p5, e6, dragJ]

/-- `rank dragJ = 1` (Section 4, Eq. 52). -/
theorem dragJ_rank : dragJ.rank = 1 := by
  have hli : LinearIndependent ℝ dragJ.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h1 := congrFun hc 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      Matrix.row_apply, dragJ, Matrix.of_apply, smul_eq_mul, Pi.zero_apply] at h1
    change c 0 * 1 = 0 at h1
    rw [mul_one] at h1
    exact h1
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 1)

/-- Scale invariance `J Aᵀ = 0` for the viscosity constraint (Section 4). -/
theorem dragJ_scaleInvariant : IsScaleInvariantJacobian dragA dragJ := by
  rw [isScaleInvariantJacobian_iff_mul_transpose_eq_zero]
  ext i k
  fin_cases i
  fin_cases k
  · simp [dragJ, dragA, Matrix.mul_apply, Fin.sum_univ_six]
  · simp [dragJ, dragA, Matrix.mul_apply, Fin.sum_univ_six]; norm_num
  · simp [dragJ, dragA, Matrix.mul_apply, Fin.sum_univ_six]

/-- Effective dimensionless count `d_eff = 6 - rank A - rank J = 2` (Eq. 53). -/
theorem drag_effectiveDimlessCount : effectiveDimlessCount dragJ dragE = 2 := by
  rw [effectiveDimlessCount_eq_sub_ranks_of_scaleInvariant dragE_isKernelBasisMatrix
    dragJ_scaleInvariant, dragA_rank, dragJ_rank]

/-- The constraint manifold `dragPsi⁻¹(0)` is a `5`-dimensional locally flat `C^ω` embedded
submanifold of `EuclideanSpace ℝ (Fin 6)` (Eq. 51). -/
theorem constraintManifold_dragPsi_isEmbeddedSubmanifold :
    ∃ C : ChartedSpace (Fin 5 → ℝ) ↥(constraintManifold dragPsi Set.univ),
      let _inst := C
      IsManifold 𝓘(ℝ, Fin 5 → ℝ) ω ↥(constraintManifold dragPsi Set.univ) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) ω
        (Subtype.val : ↥(constraintManifold dragPsi Set.univ) → EuclideanSpace ℝ (Fin 6)) ∧
      TauCeti.IsLocallyFlat (Fin 5 → ℝ) (Fin 1 → ℝ)
        (Subtype.val : ↥(constraintManifold dragPsi Set.univ) → EuclideanSpace ℝ (Fin 6)) := by
  have h5 : 6 - 1 = 5 := rfl
  rw [← h5]
  refine constraintManifold_isEmbeddedSubmanifold (n := 6) (l := 1) (k := 1) le_top
    contDiff_dragPsi.contDiffOn
    fun y _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, Subset.rfl, fun z _ ↦ ?_⟩
  rw [jacobianMatrix_dragPsi, dragJ_rank]

/-- At every point `y ∈ dragPsi⁻¹(0)`, the tangent space
`span ℝ (mtangentConeAt 𝓘(ℝ, ℝ⁶) (dragPsi⁻¹(0)) y)` equals `ker dragJ` (Eqs. 51–52). -/
theorem constraintManifold_dragPsi_tangentSubspace (y : EuclideanSpace ℝ (Fin 6))
    (hy : y ∈ constraintManifold dragPsi Set.univ) :
    Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))
        (constraintManifold dragPsi Set.univ) y) =
      LinearMap.ker (Matrix.toEuclideanLin dragJ) := by
  rw [← jacobianMatrix_dragPsi y]
  exact constraintManifold_tangentSubspace (n := 6) (l := 1) (k := 1) le_top
    contDiff_dragPsi.contDiffOn
    (fun z _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, Subset.rfl, fun w _ ↦ by
      rw [jacobianMatrix_dragPsi, dragJ_rank]⟩)
    hy

end DragConstraint

/-! ### Mechanical elimination `C = [0, 1, -1]` and the reduced drag law `C_D = f(Re)` -/

section DragReduction

/-- Explicit reduced constraint matrix `C = [0, 1, -1]` (Eq. 54). -/
@[expose] def dragC : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, -1]]

/-- Factorization `C Eᵀ = J` for `dragC`, `dragE`, `dragJ` (Eq. 40). -/
theorem dragC_mul_transpose : dragC * dragEᵀ = dragJ := by
  ext i j
  fin_cases i
  fin_cases j <;> simp [dragC, dragE, dragJ, Matrix.mul_apply, Fin.sum_univ_three]

/-- Identification `reducedConstraintMatrix dragJ dragE = dragC` (`C = J E (Eᵀ E)⁻¹`) via
uniqueness (Eqs. 41, 54). -/
theorem reducedConstraintMatrix_drag : reducedConstraintMatrix dragJ dragE = dragC :=
  (eq_reducedConstraintMatrix_of_mul_transpose_eq dragE_isKernelBasisMatrix
    dragC_mul_transpose).symm

/-- Column `1` (`π₂ = Re`) is the leading pivot entry of `dragC`. -/
theorem dragC_isLeadingEntry : dragC.IsLeadingEntry 0 1 := by
  refine ⟨fun j hj ↦ ?_, by simp [dragC]⟩
  fin_cases j
  · simp [dragC]
  · simp at hj
  · simp at hj

/-- `dragC = [0, 1, -1]` is already in reduced row echelon form (Section 4). -/
theorem dragC_isReducedRowEchelon : dragC.IsReducedRowEchelon where
  isRowEchelon := by
    intro i₁ i₂ h
    omega
  eq_one i c hlead := by
    fin_cases i
    fin_cases c
    · exfalso; exact hlead.2 (by simp [dragC])
    · simp [dragC]
    · exfalso
      have h0 : dragC 0 1 = 0 := hlead.1 1 (by decide)
      simp [dragC] at h0
  eq_zero i₁ i₂ c h _ := by omega

/-- Linearized constraint equation `C v = 0 ↔ v₁ = v₂` (in 0-indexed `π`-coordinates, corresponding
to `δ ln π₂ - δ ln π₃ = 0`, Eq. 55). -/
theorem dragC_mulVec_eq_zero_iff (v : Fin 3 → ℝ) : dragC *ᵥ v = 0 ↔ v 1 = v 2 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, dragC, Matrix.of_apply, Fin.sum_univ_three,
      Pi.zero_apply] at h0
    change ![![0, 1, -1]] 0 0 * v 0 + ![![0, 1, -1]] 0 1 * v 1 + ![![0, 1, -1]] 0 2 * v 2 = 0
      at h0
    norm_num at h0
    linarith
  · intro h
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, dragC, Matrix.of_apply, Fin.sum_univ_three,
      Pi.zero_apply]
    change ![![0, 1, -1]] 0 0 * v 0 + ![![0, 1, -1]] 0 1 * v 1 + ![![0, 1, -1]] 0 2 * v 2 = 0
    norm_num
    linarith

/-- On positive variables, `dragPsi (ln x) = 0` holds iff `π₂(x) = π₃(x)` (i.e. `π₂ / π₃ = 1`,
Eq. 56). -/
theorem drag_pi_ratio_eq_one_of_constraint {x : Fin 6 → ℝ} (hx : IsPosVec x) :
    dragPsi (logVec x) = 0 ↔ piVec dragE x 1 = piVec dragE x 2 := by
  rw [← dragPhi_eq_dragPsi_logVec hx, dragPhi_eq_zero_iff hx,
    piVec_dragE_one hx, piVec_dragE_two hx]
  have h1 : (0 : ℝ) < x 1 := hx 1
  have h2 : (0 : ℝ) < x 2 := hx 2
  have h3 : (0 : ℝ) < x 3 := hx 3
  have h4 : (0 : ℝ) < x 4 := hx 4
  have h5 : (0 : ℝ) < x 5 := hx 5
  constructor
  · intro hν
    rw [hν]
    field_simp
  · intro hpi
    field_simp at hpi
    have hmul : x 1 * x 5 = x 4 := by
      have hpos : x 2 * x 3 ≠ 0 := (mul_pos h2 h3).ne'
      nlinarith
    exact (eq_div_iff h1.ne').2 (by linarith)

/-- Along any differentiable curve `x(t)` in `ℝ_{>0}^6` satisfying a constant-level viscosity
constraint `dragPsi (ln x(s)) = c₀`, the logarithmic derivative of `π₂ / π₃` vanishes (so `π₂ / π₃`
is locally constant, Eq. 56). -/
theorem drag_pi_ratio_deriv_eq_zero {x : ℝ → Fin 6 → ℝ} {t : ℝ} {c₀ : EuclideanSpace ℝ (Fin 1)}
    (hx_pos : IsPosVec (x t)) (hx_diff : DifferentiableAt ℝ x t)
    (hcurve : ∀ᶠ s in 𝓝 t, dragPsi (logVec (x s)) = c₀) :
    deriv (fun s ↦ piVec dragE (x s) 1 / piVec dragE (x s) 2) t = 0 := by
  let ψ_shift : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 1) := fun y ↦ dragPsi y - c₀
  have hJ_shift : jacobianMatrix ψ_shift (logVec (x t)) = dragJ := by
    have hsub : HasFDerivAt ψ_shift (fderiv ℝ dragPsi (logVec (x t))) (logVec (x t)) :=
      (contDiff_dragPsi.differentiable (by simp) (logVec (x t))).hasFDerivAt.sub_const c₀
    ext i j
    rw [jacobianMatrix_apply, hsub.fderiv, ← jacobianMatrix_apply]
    exact congrFun (congrFun (jacobianMatrix_dragPsi (logVec (x t))) i) j
  have hC := reducedConstraintMatrix_deriv_logVec_piVec_eq_zero dragE_isKernelBasisMatrix hx_pos
    hx_diff ((contDiff_dragPsi.sub contDiff_const).differentiable (by simp) _)
    (by rw [hJ_shift]; exact dragJ_scaleInvariant)
    (by filter_upwards [hcurve] with s hs; simp [hs])
  rw [hJ_shift, reducedConstraintMatrix_drag, dragC_mulVec_eq_zero_iff] at hC
  have hpos_ev : ∀ᶠ s in 𝓝 t, IsPosVec (x s) :=
    hx_diff.continuousAt.eventually ((isOpen_isPosVec 6).mem_nhds hx_pos)
  have hpi_diff : DifferentiableAt ℝ (fun s ↦ logVec (piVec dragE (x s))) t := by
    have hlog_x : DifferentiableAt ℝ (fun s ↦ logVec (x s)) t :=
      ((contDiffOn_logVec.contDiffAt ((isOpen_isPosVec 6).mem_nhds hx_pos)).differentiableAt
        one_ne_zero).comp t hx_diff
    let LEt := (Matrix.toEuclideanLin dragEᵀ).toContinuousLinearMap
    have hL : DifferentiableAt ℝ (fun s ↦ LEt (logVec (x s))) t :=
      LEt.differentiableAt.comp t hlog_x
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [hpos_ev] with s hs
    exact logVec_piVec dragE hs
  have hx_coord : ∀ j : Fin 6, DifferentiableAt ℝ (fun s ↦ x s j) t :=
    differentiableAt_pi.1 hx_diff
  have hpi1 : DifferentiableAt ℝ (fun s ↦ piVec dragE (x s) 1) t := by
    have hfun : (fun s ↦ piVec dragE (x s) 1) =ᶠ[𝓝 t]
        fun s ↦ x s 1 * x s 2 * x s 3 / x s 4 := by
      filter_upwards [hpos_ev] with s hs
      exact piVec_dragE_one hs
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hfun
    exact (((((hx_coord 1).mul (hx_coord 2)).mul (hx_coord 3))).div
      (hx_coord 4) (hx_pos 4).ne')
  have hpi2 : DifferentiableAt ℝ (fun s ↦ piVec dragE (x s) 2) t := by
    have hfun : (fun s ↦ piVec dragE (x s) 2) =ᶠ[𝓝 t]
        fun s ↦ x s 2 * x s 3 / x s 5 := by
      filter_upwards [hpos_ev] with s hs
      exact piVec_dragE_two hs
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hfun
    exact (((hx_coord 2).mul (hx_coord 3)).div (hx_coord 5) (hx_pos 5).ne')
  have hcoord1 : HasDerivAt (fun s ↦ Real.log (piVec dragE (x s) 1))
      (deriv (fun s ↦ piVec dragE (x s) 1) t / piVec dragE (x t) 1) t :=
    (hpi1.hasDerivAt).log (isPosVec_piVec dragE hx_pos 1).ne'
  have hcoord2 : HasDerivAt (fun s ↦ Real.log (piVec dragE (x s) 2))
      (deriv (fun s ↦ piVec dragE (x s) 2) t / piVec dragE (x t) 2) t :=
    (hpi2.hasDerivAt).log (isPosVec_piVec dragE hx_pos 2).ne'
  let proj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hp1 : deriv (fun s ↦ Real.log (piVec dragE (x s) 1)) t =
      WithLp.ofLp (deriv (fun s ↦ logVec (piVec dragE (x s))) t) 1 := by
    have hd := proj1.hasFDerivAt.comp_hasDerivAt t hpi_diff.hasDerivAt
    exact hd.deriv
  have hp2 : deriv (fun s ↦ Real.log (piVec dragE (x s) 2)) t =
      WithLp.ofLp (deriv (fun s ↦ logVec (piVec dragE (x s))) t) 2 := by
    have hd := proj2.hasFDerivAt.comp_hasDerivAt t hpi_diff.hasDerivAt
    exact hd.deriv
  have hlog_eq : deriv (fun s ↦ piVec dragE (x s) 1) t / piVec dragE (x t) 1 =
      deriv (fun s ↦ piVec dragE (x s) 2) t / piVec dragE (x t) 2 := by
    rw [← hcoord1.deriv, ← hcoord2.deriv, hp1, hp2, hC]
  have hdiv : HasDerivAt (fun s ↦ piVec dragE (x s) 1 / piVec dragE (x s) 2)
      ((deriv (fun s ↦ piVec dragE (x s) 1) t * piVec dragE (x t) 2 -
        piVec dragE (x t) 1 * deriv (fun s ↦ piVec dragE (x s) 2) t) /
        (piVec dragE (x t) 2) ^ 2) t :=
    (hpi1.hasDerivAt).div (hpi2.hasDerivAt) (isPosVec_piVec dragE hx_pos 2).ne'
  rw [hdiv.deriv]
  have hnum : deriv (fun s ↦ piVec dragE (x s) 1) t * piVec dragE (x t) 2 -
      piVec dragE (x t) 1 * deriv (fun s ↦ piVec dragE (x s) 2) t = 0 := by
    have hne1 : piVec dragE (x t) 1 ≠ 0 := (isPosVec_piVec dragE hx_pos 1).ne'
    have hne2 : piVec dragE (x t) 2 ≠ 0 := (isPosVec_piVec dragE hx_pos 2).ne'
    field_simp at hlog_eq
    linarith
  rw [hnum, zero_div]

/-- Along any differentiable curve `x : ℝ → Fin 6 → ℝ` on `[a, b]` lying in `ℝ_{>0}^6` and
satisfying a constant-level viscosity constraint `dragPsi (ln x(s)) = c₀`, the ratio
`π₂(x) / π₃(x)` is constant across `[a, b]` (Eq. 56). -/
theorem drag_pi_ratio_const_on_Icc {a b : ℝ} (hab : a ≤ b) {x : ℝ → Fin 6 → ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 1)}
    (hx_pos : ∀ s ∈ Set.Icc a b, IsPosVec (x s))
    (hx_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ x s)
    (hcurve : ∀ s ∈ Set.Icc a b, dragPsi (logVec (x s)) = c₀) :
    piVec dragE (x b) 1 / piVec dragE (x b) 2 =
      piVec dragE (x a) 1 / piVec dragE (x a) 2 := by
  let g : ℝ → ℝ := fun s ↦ piVec dragE (x s) 1 / piVec dragE (x s) 2
  let g_expr : ℝ → ℝ := fun s ↦ (x s 1 * x s 2 * x s 3 / x s 4) / (x s 2 * x s 3 / x s 5)
  have hg_eq : ∀ s ∈ Set.Icc a b, g s = g_expr s := fun s hs ↦ by
    simp only [g, g_expr, piVec_dragE_one (hx_pos s hs), piVec_dragE_two (hx_pos s hs)]
  have hx_cont : ∀ j : Fin 6, ContinuousOn (fun s ↦ x s j) (Set.Icc a b) := fun j s hs ↦
    ((differentiableAt_pi.1 (hx_diff s hs) j).continuousAt).continuousWithinAt
  have hg_expr_cont : ContinuousOn g_expr (Set.Icc a b) := by
    refine ContinuousOn.div ?_ ?_ fun s hs ↦ ?_
    · refine (((hx_cont 1).mul (hx_cont 2)).mul (hx_cont 3)).div (hx_cont 4) fun s hs ↦ ?_
      exact (hx_pos s hs 4).ne'
    · refine ((hx_cont 2).mul (hx_cont 3)).div (hx_cont 5) fun s hs ↦ ?_
      exact (hx_pos s hs 5).ne'
    · exact (div_pos (mul_pos (hx_pos s hs 2) (hx_pos s hs 3)) (hx_pos s hs 5)).ne'
  have hg_cont : ContinuousOn g (Set.Icc a b) := hg_expr_cont.congr hg_eq
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo a b) := by
    intro s hs
    have hs_icc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    have hx_coord : ∀ j : Fin 6, DifferentiableAt ℝ (fun u ↦ x u j) s :=
      differentiableAt_pi.1 (hx_diff s hs_icc)
    have hg_expr_diff : DifferentiableAt ℝ g_expr s := by
      refine DifferentiableAt.div ?_ ?_ ?_
      · exact (((hx_coord 1).mul (hx_coord 2)).mul (hx_coord 3)).div (hx_coord 4)
          (hx_pos s hs_icc 4).ne'
      · exact ((hx_coord 2).mul (hx_coord 3)).div (hx_coord 5) (hx_pos s hs_icc 5).ne'
      · exact (div_pos (mul_pos (hx_pos s hs_icc 2) (hx_pos s hs_icc 3))
          (hx_pos s hs_icc 5)).ne'
    have hev : g =ᶠ[𝓝 s] g_expr :=
      Filter.eventually_of_mem (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
        Set.Ioo_subset_Icc_self) hg_eq
    exact (hg_expr_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  have hg_deriv : ∀ s ∈ Set.Ioo a b, deriv g s = 0 := fun s hs ↦ by
    have hs_icc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    exact drag_pi_ratio_deriv_eq_zero (hx_pos s hs_icc) (hx_diff s hs_icc)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦
        hcurve u (Set.Ioo_subset_Icc_self hu))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt hg_cont hg_diff
    rw [hg_deriv c hc] at hslope
    have hsub : g b - g a = 0 :=
      (div_eq_zero_iff.1 hslope.symm).resolve_right (sub_ne_zero.2 hlt.ne')
    exact sub_eq_zero.1 hsub

/-- **Constrained Buckingham reduction for viscous drag**: any scaling-invariant physical law
`G : (Fin 6 → ℝ) → β` on `(F_D, ρ, U, L, μ, ν) ∈ ℝ_{>0}^6` reduces under `ν = μ / ρ` to a
function of the drag coefficient `C_D = F_D / (ρ U² L²)` and Reynolds number `Re = ρ U L / μ`
alone (Eq. 57). -/
theorem drag_buckingham_relation {β : Type*} (G : (Fin 6 → ℝ) → β)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ), IsPosVec x →
      G (scaleQuantities dragA lam x) = G x) :
    ∃ F : ℝ → ℝ → β,
      (∀ x : Fin 6 → ℝ, IsPosVec x → x 5 = x 4 / x 1 →
        G x = F (x 0 / (x 1 * x 2 ^ 2 * x 3 ^ 2)) (x 1 * x 2 * x 3 / x 4)) ∧
      (∀ cd re : ℝ, F cd re = G (piLift dragE ![cd, re, re])) := by
  refine ⟨fun cd re ↦ G (piLift dragE ![cd, re, re]), ?_, fun _ _ ↦ rfl⟩
  intro x hx hν
  have hpsi : dragPsi (logVec x) = 0 := by
    rw [← dragPhi_eq_dragPsi_logVec hx, dragPhi_eq_zero_iff hx]
    exact hν
  have hpi23 : piVec dragE x 1 = piVec dragE x 2 :=
    (drag_pi_ratio_eq_one_of_constraint hx).1 hpsi
  have hpi_vec : piVec dragE x = ![piVec dragE x 0, piVec dragE x 1, piVec dragE x 1] := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · exact hpi23.symm
  obtain ⟨F0, hF0x, hF0p⟩ := buckingham_pi_theorem dragE_isKernelBasisMatrix G hinv
  have hGx := hF0x x hx
  have hFp := hF0p (piVec dragE x) (isPosVec_piVec dragE hx)
  rw [hGx, hFp, hpi_vec, piVec_dragE_zero hx, piVec_dragE_one hx]

/-- **Constrained zero-set Buckingham reduction for viscous drag**: any physical law `G(x) = 0`
on `(F_D, ρ, U, L, μ, ν) ∈ ℝ_{>0}^6` whose zero set is scaling-invariant reduces under
`ν = μ / ρ` to `F(C_D, Re) = 0` in terms of the drag coefficient `C_D = F_D / (ρ U² L²)` and
Reynolds number `Re = ρ U L / μ` alone (Eq. 57). -/
theorem drag_buckingham_relation_zero (G : (Fin 6 → ℝ) → ℝ)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ), IsPosVec x →
      (G (scaleQuantities dragA lam x) = 0 ↔ G x = 0)) :
    ∃ F : ℝ → ℝ → ℝ,
      (∀ x : Fin 6 → ℝ, IsPosVec x → x 5 = x 4 / x 1 →
        (G x = 0 ↔ F (x 0 / (x 1 * x 2 ^ 2 * x 3 ^ 2)) (x 1 * x 2 * x 3 / x 4) = 0)) ∧
      (∀ cd re : ℝ, F cd re = G (piLift dragE ![cd, re, re])) := by
  refine ⟨fun cd re ↦ G (piLift dragE ![cd, re, re]), ?_, fun _ _ ↦ rfl⟩
  intro x hx hν
  have hpsi : dragPsi (logVec x) = 0 := by
    rw [← dragPhi_eq_dragPsi_logVec hx, dragPhi_eq_zero_iff hx]
    exact hν
  have hpi23 : piVec dragE x 1 = piVec dragE x 2 :=
    (drag_pi_ratio_eq_one_of_constraint hx).1 hpsi
  have hpi_vec : piVec dragE x = ![piVec dragE x 0, piVec dragE x 1, piVec dragE x 1] := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · exact hpi23.symm
  obtain ⟨F0, hF0x, hF0p⟩ := buckingham_pi_relation dragE_isKernelBasisMatrix G hinv
  have hGx := hF0x x hx
  have hFp := hF0p (piVec dragE x) (isPosVec_piVec dragE hx)
  rw [hGx, hFp, hpi_vec, piVec_dragE_zero hx, piVec_dragE_one hx]

/-- Applying the general `C^r` local elimination theorem (`exists_local_reduced_law`) to the drag
system recovers a local `C^r` law in `d_eff = 2` dimensionless variables around any positive
constrained state (Eq. 57). -/
theorem drag_law_local_contDiffOn {E_cod : Type*}
    [NormedAddCommGroup E_cod] [NormedSpace ℝ E_cod] {r : ℕ∞ω} (hr : 1 ≤ r)
    {x₀ : Fin 6 → ℝ} (hx₀ : IsPosVec x₀) (hν₀ : x₀ 5 = x₀ 4 / x₀ 1)
    {G : (Fin 6 → ℝ) → E_cod} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hGinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ), IsPosVec x →
      G (scaleQuantities dragA lam x) = G x) :
    let J₀ := jacobianMatrix dragPsi (logVec x₀)
    ∃ (freeIdx : Fin (effectiveDimlessCount J₀ dragE) → Fin 3)
      (V_x : Set (Fin 6 → ℝ)) (W_pos : Set (Fin (effectiveDimlessCount J₀ dragE) → ℝ))
      (F_eff : (Fin (effectiveDimlessCount J₀ dragE) → ℝ) → E_cod),
      Function.Injective freeIdx ∧
      IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ Set.univ) ∧
      IsOpen W_pos ∧ (fun i ↦ piVec dragE x₀ (freeIdx i)) ∈ W_pos ∧
      ContDiffOn ℝ r F_eff W_pos ∧
      (∀ x ∈ V_x, dragPsi (logVec x) = 0 →
        G x = F_eff (fun i ↦ piVec dragE x (freeIdx i))) := by
  refine exists_local_reduced_law hr dragE_isKernelBasisMatrix isOpen_univ
    (contDiff_dragPsi.of_le le_top).contDiffOn (fun z _ ↦ by
      rw [jacobianMatrix_dragPsi]
      exact dragJ_scaleInvariant) hx₀ (Set.mem_univ _) ?_ ?_ hG hGinv
  · rw [← dragPhi_eq_dragPsi_logVec hx₀, dragPhi_eq_zero_iff hx₀]
    exact hν₀
  · rw [jacobianMatrix_dragPsi, dragJ_rank]

/-- **Local explicit drag law `C_D = f(Re)` (Eq. 57)**: if a `C^r` (`1 ≤ r`) scaling-invariant
physical relation `G(x) = 0` holds at a constrained positive state `x₀` (`ν₀ = μ₀ / ρ₀`) with
nonvanishing partial sensitivity `∂_CD (G ∘ piLift dragE)(C_{D0}, Re_0, Re_0) ≠ 0` (i.e.
nonvanishing `∂G/∂F_D(x₀)`), then in a neighborhood of `x₀` satisfying `ν = μ / ρ`, the relation
`G(x) = 0` holds if and only if `C_D(x) = f(Re(x))` for a `C^r` function `f`. -/
theorem drag_law_cd_eq_f_re_local {r : ℕ∞ω} (hr : 1 ≤ r)
    {x₀ : Fin 6 → ℝ} (hx₀ : IsPosVec x₀) (hν₀ : x₀ 5 = x₀ 4 / x₀ 1)
    {G : (Fin 6 → ℝ) → ℝ} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hGinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ), IsPosVec x →
      G (scaleQuantities dragA lam x) = G x)
    (hGx₀ : G x₀ = 0)
    (hnondeg : fderiv ℝ (fun p : ℝ × ℝ ↦ G (piLift dragE ![p.2, p.1, p.1]))
      (x₀ 1 * x₀ 2 * x₀ 3 / x₀ 4, x₀ 0 / (x₀ 1 * x₀ 2 ^ 2 * x₀ 3 ^ 2))
      (0, 1) ≠ 0) :
    ∃ (W_re : Set ℝ) (V_x : Set (Fin 6 → ℝ)) (f : ℝ → ℝ),
      IsOpen W_re ∧ (x₀ 1 * x₀ 2 * x₀ 3 / x₀ 4) ∈ W_re ∧
      ContDiffOn ℝ r f W_re ∧
      IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x) ∧
      (∀ x ∈ V_x, x 5 = x 4 / x 1 →
        (G x = 0 ↔ x 0 / (x 1 * x 2 ^ 2 * x 3 ^ 2) = f (x 1 * x 2 * x 3 / x 4))) := by
  let F2 : ℝ × ℝ → ℝ := fun p ↦ G (piLift dragE ![p.2, p.1, p.1])
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
  have hS : IsOpen S := (isOpen_Ioi.preimage continuous_fst).inter
    (isOpen_Ioi.preimage continuous_snd)
  let cd₀ := x₀ 0 / (x₀ 1 * x₀ 2 ^ 2 * x₀ 3 ^ 2)
  let re₀ := x₀ 1 * x₀ 2 * x₀ 3 / x₀ 4
  have hre₀_pos : 0 < re₀ := by
    dsimp only [re₀]
    exact div_pos (mul_pos (mul_pos (hx₀ 1) (hx₀ 2)) (hx₀ 3)) (hx₀ 4)
  have hcd₀_pos : 0 < cd₀ := by
    dsimp only [cd₀]
    exact div_pos (hx₀ 0) (mul_pos (mul_pos (hx₀ 1) (pow_pos (hx₀ 2) 2)) (pow_pos (hx₀ 3) 2))
  have hp₀S : (re₀, cd₀) ∈ S := ⟨hre₀_pos, hcd₀_pos⟩
  have hlift_smooth : ContDiffOn ℝ r (fun p : ℝ × ℝ ↦ G (piLift dragE ![p.2, p.1, p.1])) S := by
    have hmap : ContDiffOn ℝ r (fun p : ℝ × ℝ ↦ (![p.2, p.1, p.1] : Fin 3 → ℝ)) S := by
      refine contDiffOn_pi.2 fun k ↦ ?_
      fin_cases k
      · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffOn
      · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffOn
      · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffOn
    have hbuck := (buckingham_pi_theorem_contDiffOn dragE_isKernelBasisMatrix hG hGinv).1
    refine hbuck.comp hmap fun p hp k ↦ ?_
    fin_cases k
    · exact hp.2
    · exact hp.1
    · exact hp.1
  have hF2_smooth : ContDiffOn ℝ r F2 S := hlift_smooth
  let d01 : ℝ := fderiv ℝ F2 (re₀, cd₀) (0, 1)
  have hd01_ne : d01 ≠ 0 := hnondeg
  let e_inv : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ d01 * v
      invFun := fun w ↦ d01⁻¹ * w
      left_inv := fun v ↦ by simp [hd01_ne]
      right_inv := fun w ↦ by simp [hd01_ne]
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun c v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hinr : fderiv ℝ F2 (re₀, cd₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ = (e_inv : ℝ →L[ℝ] ℝ) := by
    ext
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inr_apply]
    change fderiv ℝ F2 (re₀, cd₀) (0, 1) = d01 * 1
    rw [mul_one]
  have hi : (fderiv ℝ F2 (re₀, cd₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨e_inv, hinr.symm⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  obtain ⟨W_re, hW_re_open, hre₀_W, hf_smooth⟩ :=
    hF2_smooth.exists_isOpen_contDiffOn_implicitFunction hS hp₀S hr0 hi
  let hF2_at := hF2_smooth.contDiffAt (hS.mem_nhds hp₀S)
  let f := hF2_at.implicitFunction hr0 hi
  have hev := hF2_at.eventually_apply_eq_iff_implicitFunction hr0 hi
  have hF2_zero : F2 (re₀, cd₀) = 0 := by
    obtain ⟨F0, hF0x, hF0p⟩ := drag_buckingham_relation G hGinv
    have h1 := hF0x x₀ hx₀ hν₀
    have h2 := hF0p cd₀ re₀
    dsimp only [F2, cd₀, re₀]
    rw [← h2, ← h1, hGx₀]
  let pairMap : (Fin 6 → ℝ) → ℝ × ℝ :=
    fun x ↦ (x 1 * x 2 * x 3 / x 4, x 0 / (x 1 * x 2 ^ 2 * x 3 ^ 2))
  have hpair_cont : ContinuousOn pairMap {x | IsPosVec x} := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact ((((continuous_apply 1).mul (continuous_apply 2)).mul
        (continuous_apply 3)).continuousOn.div
        (continuous_apply 4).continuousOn fun x hx ↦ (hx 4).ne')
    · refine (continuous_apply 0).continuousOn.div ?_ fun x hx ↦ ?_
      · exact (((continuous_apply 1).mul ((continuous_apply 2).pow 2)).mul
          ((continuous_apply 3).pow 2)).continuousOn
      · exact (mul_pos (mul_pos (hx 1) (pow_pos (hx 2) 2)) (pow_pos (hx 3) 2)).ne'
  have hpair_nhds : {x | IsPosVec x} ∩
      (pairMap ⁻¹' {p | F2 p = F2 (re₀, cd₀) ↔ f p.1 = p.2}) ∈ 𝓝 x₀ := by
    refine Filter.inter_mem ((isOpen_isPosVec 6).mem_nhds hx₀) ?_
    exact (hpair_cont.continuousAt ((isOpen_isPosVec 6).mem_nhds hx₀)).preimage_mem_nhds hev
  obtain ⟨V_x, hVx_sub, hVx_open, hx₀_Vx⟩ := mem_nhds_iff.1 hpair_nhds
  obtain ⟨F0, hF0x, hF0p⟩ := drag_buckingham_relation G hGinv
  refine ⟨W_re, V_x, f, hW_re_open, hre₀_W, hf_smooth, hVx_open, hx₀_Vx,
    fun x hx ↦ (hVx_sub hx).1, fun x hx hν ↦ ?_⟩
  have hG_F2 : G x = F2 (pairMap x) := by
    rw [hF0x x (hVx_sub hx).1 hν, hF0p]
  have hiff : F2 (pairMap x) = F2 (re₀, cd₀) ↔ f (pairMap x).1 = (pairMap x).2 := (hVx_sub hx).2
  rw [hG_F2, ← hF2_zero, hiff, eq_comm]

/-- Concrete smooth physical drag-law observable `G(x) = C_D - (1 / Re + 1)` modeling linear
Stokes plus quadratic inertial drag `F_D = μ U L + ρ U² L²`, written in the original physical
variables `(F_D, ρ, U, L, μ, ν)`. -/
@[expose] noncomputable def stokesQuadraticForce (x : Fin 6 → ℝ) : ℝ :=
  x 0 / (x 1 * x 2 ^ 2 * x 3 ^ 2) - (x 4 / (x 1 * x 2 * x 3) + 1)

/-- Non-vacuous intended-domain witness verifying that the Section 4 hypotheses hold jointly on
`x₀ = (2, 1, 1, 1, 1, 1)` with `ν₀ = μ₀ / ρ₀`, nondegenerate derivative, and explicit reduction
`G x = 0 ↔ C_D = 1 / Re + 1`. -/
theorem stokesQuadratic_witness :
    let x₀ : Fin 6 → ℝ := ![2, 1, 1, 1, 1, 1]
    IsPosVec x₀ ∧ x₀ 5 = x₀ 4 / x₀ 1 ∧
    dragPsi (logVec x₀) = 0 ∧
    stokesQuadraticForce x₀ = 0 ∧
    ContDiffOn ℝ ω stokesQuadraticForce {x | IsPosVec x} ∧
    (∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ), IsPosVec x →
      stokesQuadraticForce (scaleQuantities dragA lam x) = stokesQuadraticForce x) ∧
    fderiv ℝ (fun p : ℝ × ℝ ↦ stokesQuadraticForce (piLift dragE ![p.2, p.1, p.1]))
      (x₀ 1 * x₀ 2 * x₀ 3 / x₀ 4, x₀ 0 / (x₀ 1 * x₀ 2 ^ 2 * x₀ 3 ^ 2)) (0, 1) ≠ 0 ∧
    (∀ x : Fin 6 → ℝ, IsPosVec x → x 5 = x 4 / x 1 →
      (stokesQuadraticForce x = 0 ↔
        x 0 / (x 1 * x 2 ^ 2 * x 3 ^ 2) = 1 / (x 1 * x 2 * x 3 / x 4) + 1)) := by
  intro x₀
  have hx₀ : IsPosVec x₀ := fun j ↦ by fin_cases j <;> norm_num [x₀]
  have hν₀ : x₀ 5 = x₀ 4 / x₀ 1 := by norm_num [x₀]
  refine ⟨hx₀, hν₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← dragPhi_eq_dragPsi_logVec hx₀, dragPhi_eq_zero_iff hx₀]
    exact hν₀
  · norm_num [stokesQuadraticForce, x₀]
  · refine ContDiffOn.sub ?_ (ContDiffOn.add ?_ contDiffOn_const)
    · refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0).contDiff.contDiffOn.div
        ?_ fun x hx ↦ (mul_pos (mul_pos (hx 1) (pow_pos (hx 2) 2)) (pow_pos (hx 3) 2)).ne'
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1).contDiff.contDiffOn.mul
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 6 ↦ ℝ) 2).contDiff.contDiffOn.pow 2)).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3).contDiff.contDiffOn.pow 2)
    · refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4).contDiff.contDiffOn.div
        ?_ fun x hx ↦ (mul_pos (mul_pos (hx 1) (hx 2)) (hx 3)).ne'
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1).contDiff.contDiffOn.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2).contDiff.contDiffOn).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3).contDiff.contDiffOn
  · intro lam x hx
    have hpi : piVec dragE (scaleQuantities dragA lam x) = piVec dragE x :=
      piVec_scale_invariant dragE_isKernelBasisMatrix.mul_eq_zero lam hx
    have hhs := isPosVec_scaleQuantities dragA lam hx
    have h0 := congrFun hpi 0
    have h1 := congrFun hpi 1
    rw [piVec_dragE_zero hhs, piVec_dragE_zero hx] at h0
    rw [piVec_dragE_one hhs, piVec_dragE_one hx] at h1
    have hinv_re :
        scaleQuantities dragA lam x 4 /
          (scaleQuantities dragA lam x 1 * scaleQuantities dragA lam x 2 *
            scaleQuantities dragA lam x 3) =
        x 4 / (x 1 * x 2 * x 3) := by
      have h1' := congrArg Inv.inv h1
      simpa only [inv_div] using h1'
    simp only [stokesQuadraticForce, h0, hinv_re]
  · have hp0 : (x₀ 1 * x₀ 2 * x₀ 3 / x₀ 4, x₀ 0 / (x₀ 1 * x₀ 2 ^ 2 * x₀ 3 ^ 2)) =
        ((1 : ℝ), (2 : ℝ)) := by norm_num [x₀]
    rw [hp0]
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
    have hS : IsOpen S := (isOpen_Ioi.preimage continuous_fst).inter
      (isOpen_Ioi.preimage continuous_snd)
    have hmemS : ((1 : ℝ), (2 : ℝ)) ∈ S := ⟨by norm_num, by norm_num⟩
    have hev : (fun p : ℝ × ℝ ↦ stokesQuadraticForce (piLift dragE ![p.2, p.1, p.1])) =ᶠ[𝓝 (1, 2)]
        fun p : ℝ × ℝ ↦ p.2 - (p.1⁻¹ + 1) := by
      filter_upwards [hS.mem_nhds hmemS] with p hp
      let y := piLift dragE ![p.2, p.1, p.1]
      have hy : IsPosVec y := isPosVec_piLift dragE _
      have hp_pos : IsPosVec (![p.2, p.1, p.1] : Fin 3 → ℝ) := fun k ↦ by
        fin_cases k <;> [exact hp.2; exact hp.1; exact hp.1]
      have hpi := piVec_piLift_eq_self dragE_isKernelBasisMatrix hp_pos
      have h0 : y 0 / (y 1 * y 2 ^ 2 * y 3 ^ 2) = p.2 := by
        rw [← piVec_dragE_zero hy]
        exact congrFun hpi 0
      have h1 : y 1 * y 2 * y 3 / y 4 = p.1 := by
        rw [← piVec_dragE_one hy]
        exact congrFun hpi 1
      have h1' : y 4 / (y 1 * y 2 * y 3) = p.1⁻¹ := by
        rw [← h1, inv_div]
      change y 0 / (y 1 * y 2 ^ 2 * y 3 ^ 2) - (y 4 / (y 1 * y 2 * y 3) + 1) = p.2 - (p.1⁻¹ + 1)
      rw [h0, h1']
    have hinv_at : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 : ℝ) ^ 2)⁻¹)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (1, 2) :=
      (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).hasFDerivAt.comp (1, 2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - (p.1⁻¹ + 1))
        (ContinuousLinearMap.snd ℝ ℝ ℝ -
          (ContinuousLinearMap.toSpanSingleton ℝ (-((1 : ℝ) ^ 2)⁻¹)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) (1, 2) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub (hinv_at.add_const (1 : ℝ))
    rw [hev.fderiv_eq, hderiv.fderiv]
    simp
  · intro x hx _
    have hx4 : x 4 ≠ 0 := (hx 4).ne'
    have hx123 : x 1 * x 2 * x 3 ≠ 0 := (mul_pos (mul_pos (hx 1) (hx 2)) (hx 3)).ne'
    have heq : x 4 / (x 1 * x 2 * x 3) = 1 / (x 1 * x 2 * x 3 / x 4) := by
      field_simp
    rw [stokesQuadraticForce, sub_eq_zero, heq]

end DragReduction

end Papers.arxiv_2603_21527
