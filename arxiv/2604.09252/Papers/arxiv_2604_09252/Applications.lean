module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit,
Efe C. Balta, and John Lygeros, "A Unified Control-Theoretic Framework for Saddle-Point
Dynamics in Constrained Optimization", arXiv:2604.09252 (v2),
https://arxiv.org/abs/2604.09252. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2604_09252.SaddleMatrix
public import Papers.arxiv_2604_09252.UnifiedFramework

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Equality-Constrained Quadratic Programming and Bilevel Optimization Applications

This module formalizes the equality-constrained quadratic programming benchmark, the strongly
convex bilevel optimization first-order reduction, the risk-aware leader-follower log-sum-exp /
quadratic game, and the derivative-gain primal disturbance attenuation under bounded constraint
noise from Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros, *"A Unified
Control-Theoretic Framework for Saddle-Point Dynamics in Constrained Optimization"*
(`arXiv:2604.09252v2`).

## Main declarations

- `Papers.arxiv_2604_09252.quadraticProgramObjective`, `Papers.arxiv_2604_09252.quadraticProgram`,
  `Papers.arxiv_2604_09252.hasGradientAt_quadraticProgramObjective`,
  `Papers.arxiv_2604_09252.gradient_quadraticProgramObjective`,
  `Papers.arxiv_2604_09252.contDiff_quadraticProgramObjective`,
  `Papers.arxiv_2604_09252.strongConvexOn_and_lipschitz_gradient_quadraticProgramObjective`.
- `Papers.arxiv_2604_09252.quadraticProgramDualOpt`,
  `Papers.arxiv_2604_09252.quadraticProgramPrimalOpt`,
  `Papers.arxiv_2604_09252.posDef_mul_inv_mul_transpose`,
  `Papers.arxiv_2604_09252.isStationaryPoint_quadraticProgram_iff`,
  `Papers.arxiv_2604_09252.primalOpt_mem_feasibleSet_quadraticProgram`,
  `Papers.arxiv_2604_09252.isMinOn_quadraticProgramPrimalOpt`,
  `Papers.arxiv_2604_09252.isMinOn_feasibleSet_quadraticProgram_iff`,
  `Papers.arxiv_2604_09252.existsUnique_isMinOn_feasibleSet_quadraticProgram`.
- `Papers.arxiv_2604_09252.tenVarQPMatrixQ`, `Papers.arxiv_2604_09252.tenVarQPMatrixA`,
  `Papers.arxiv_2604_09252.loewner_bounds_tenVarQPMatrixQ`,
  `Papers.arxiv_2604_09252.strongConvexOn_and_lipschitz_tenVarQPMatrixQ`,
  `Papers.arxiv_2604_09252.tenVarQPMatrixA_mul_transpose`,
  `Papers.arxiv_2604_09252.loewner_bounds_tenVarQPMatrixA`,
  `Papers.arxiv_2604_09252.tenVarQP_saddleRate_strict_decrease_unpenalized`,
  `Papers.arxiv_2604_09252.tenVarQP_saddleRate_strict_decrease_penalized`.
- `Papers.arxiv_2604_09252.bilevelSplitEquiv`, `Papers.arxiv_2604_09252.norm_sq_bilevelSplitEquiv`,
  `Papers.arxiv_2604_09252.BilevelProblem`,
  `Papers.arxiv_2604_09252.BilevelProblem.IsLowerLevelMin`,
  `Papers.arxiv_2604_09252.BilevelProblem.IsBilevelGlobalMin`,
  `Papers.arxiv_2604_09252.BilevelProblem.toEqConstrainedProblem`,
  `Papers.arxiv_2604_09252.BilevelProblem.stronglyConvex_bilevel_reduction`.
- `Papers.arxiv_2604_09252.logSumExpUpperObjective`, `Papers.arxiv_2604_09252.sum_exp_pos`,
  `Papers.arxiv_2604_09252.contDiff_logSumExpUpperObjective`,
  `Papers.arxiv_2604_09252.convexOn_logSumExp`,
  `Papers.arxiv_2604_09252.convexOn_logSumExpUpperObjective`,
  `Papers.arxiv_2604_09252.quadraticLowerObjective`,
  `Papers.arxiv_2604_09252.leaderFollowerBilevelProblem`,
  `Papers.arxiv_2604_09252.gradient_quadraticLowerObjective`,
  `Papers.arxiv_2604_09252.strongConvexOn_quadraticLowerObjective`,
  `Papers.arxiv_2604_09252.isMinOn_quadraticLowerObjective_iff`,
  `Papers.arxiv_2604_09252.bilevelCoupledMatrix`,
  `Papers.arxiv_2604_09252.toEuclideanLin_bilevelCoupledMatrix_add_eq_gradient`,
  `Papers.arxiv_2604_09252.bilevelCoupledMatrix_mul_transpose`,
  `Papers.arxiv_2604_09252.smul_one_le_bilevelCoupledMatrix_mul_transpose`,
  `Papers.arxiv_2604_09252.posDef_bilevelCoupledMatrix_mul_transpose`.
- `Papers.arxiv_2604_09252.inv_one_add_smul_transpose_mul_mul_transpose`,
  `Papers.arxiv_2604_09252.norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le`,
  `Papers.arxiv_2604_09252.norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le_of_norm_le`,
  `Papers.arxiv_2604_09252.tendsto_noise_attenuation_bound_atTop`,
  `Papers.arxiv_2604_09252.tendsto_inv_one_add_smul_transpose_mul_toEuclideanLin_atTop`,
  `Papers.arxiv_2604_09252.riemannianSaddleVectorField_noisy_affine_sub`.

## Source correspondence

- `\label{sec:numerical_example}` (Quadratic Programming), `\label{fig:QPRes}`:
  `Papers.arxiv_2604_09252.quadraticProgramObjective`, `Papers.arxiv_2604_09252.quadraticProgram`,
  `Papers.arxiv_2604_09252.strongConvexOn_and_lipschitz_gradient_quadraticProgramObjective`,
  `Papers.arxiv_2604_09252.quadraticProgramDualOpt`,
  `Papers.arxiv_2604_09252.quadraticProgramPrimalOpt`,
  `Papers.arxiv_2604_09252.isStationaryPoint_quadraticProgram_iff`,
  `Papers.arxiv_2604_09252.existsUnique_isMinOn_feasibleSet_quadraticProgram`,
  `Papers.arxiv_2604_09252.tenVarQPMatrixQ`, `Papers.arxiv_2604_09252.tenVarQPMatrixA`,
  `Papers.arxiv_2604_09252.strongConvexOn_and_lipschitz_tenVarQPMatrixQ`,
  `Papers.arxiv_2604_09252.loewner_bounds_tenVarQPMatrixA`,
  `Papers.arxiv_2604_09252.tenVarQP_saddleRate_strict_decrease_unpenalized`,
  `Papers.arxiv_2604_09252.tenVarQP_saddleRate_strict_decrease_penalized`.
- `\label{op:bilevel-opt}`, `\label{op:bilevel_constrained}`:
  `Papers.arxiv_2604_09252.bilevelSplitEquiv`, `Papers.arxiv_2604_09252.BilevelProblem`,
  `Papers.arxiv_2604_09252.BilevelProblem.IsLowerLevelMin`,
  `Papers.arxiv_2604_09252.BilevelProblem.IsBilevelGlobalMin`,
  `Papers.arxiv_2604_09252.BilevelProblem.toEqConstrainedProblem`,
  `Papers.arxiv_2604_09252.BilevelProblem.stronglyConvex_bilevel_reduction`.
- `\label{sec:numerical_example}` (Bilevel Game & Uncertain Optimality), `\label{fig:BilevelRes}`:
  `Papers.arxiv_2604_09252.logSumExpUpperObjective`,
  `Papers.arxiv_2604_09252.contDiff_logSumExpUpperObjective`,
  `Papers.arxiv_2604_09252.convexOn_logSumExpUpperObjective`,
  `Papers.arxiv_2604_09252.quadraticLowerObjective`,
  `Papers.arxiv_2604_09252.leaderFollowerBilevelProblem`,
  `Papers.arxiv_2604_09252.isMinOn_quadraticLowerObjective_iff`,
  `Papers.arxiv_2604_09252.bilevelCoupledMatrix`,
  `Papers.arxiv_2604_09252.smul_one_le_bilevelCoupledMatrix_mul_transpose`,
  `Papers.arxiv_2604_09252.inv_one_add_smul_transpose_mul_mul_transpose`,
  `Papers.arxiv_2604_09252.norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le_of_norm_le`,
  `Papers.arxiv_2604_09252.tendsto_inv_one_add_smul_transpose_mul_toEuclideanLin_atTop`,
  `Papers.arxiv_2604_09252.riemannianSaddleVectorField_noisy_affine_sub`.
-/

public section

noncomputable section

open Filter InnerProductSpace PaperLib.Optimization.FirstOrder Set
open scoped ContDiff Gradient InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2604_09252

section MatrixEuclideanHelpers

private lemma inner_eq_dotProduct {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y.ofLp i) (x.ofLp i)

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by rw [inner_eq_dotProduct]; rfl

private lemma toEuclideanLin_mul_apply {k m n : ℕ} (M₁ : Matrix (Fin k) (Fin m) ℝ)
    (M₂ : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by ext i; simp

private lemma toEuclideanLin_inv_mul_cancel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
    toEuclideanLin_one_apply]

private lemma toEuclideanLin_mul_inv_cancel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
    toEuclideanLin_one_apply]

private lemma posDef_of_smul_one_le_local {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 < c) (hM : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) : M.PosDef := by
  rw [show M = c • (1 : Matrix (Fin n) (Fin n) ℝ) + (M - c • 1) by abel]
  exact (Matrix.PosDef.one.smul hc).add_posSemidef (Matrix.le_iff.mp hM)

private lemma isSymm_of_smul_one_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hM : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) : M.IsSymm := by
  have htr : Mᵀ - c • (1 : Matrix (Fin n) (Fin n) ℝ) = M - c • 1 := by
    simpa only [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one] using (Matrix.le_iff.mp hM).isHermitian.isSymm
  exact sub_left_injective htr

private lemma le_inner_toEuclideanLin_of_smul_one_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hM : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have hnn : 0 ≤ x.ofLp ⬝ᵥ ((M - c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp) := by
    simpa using (Matrix.le_iff.mp hM).dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← inner_toEuclideanLin_eq_dotProduct, ← inner_eq_dotProduct,
    real_inner_self_eq_norm_sq] at hnn; linarith

private lemma inner_toEuclideanLin_le_of_le_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hM : M ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
  have hnn : 0 ≤ x.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ) - M) *ᵥ x.ofLp) := by
    simpa using (Matrix.le_iff.mp hM).dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← inner_toEuclideanLin_eq_dotProduct, ← inner_eq_dotProduct,
    real_inner_self_eq_norm_sq] at hnn; linarith

private lemma sq_le_smul_one_of_symm_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hlow : (-c) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q)
    (hup : Q ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Q * Q ≤ (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  set S : Matrix (Fin n) (Fin n) ℝ := Q + c • 1
  have hS_psd : S.PosSemidef :=
    (show S = Q - (-c) • (1 : Matrix (Fin n) (Fin n) ℝ) by
      dsimp [S]; rw [neg_smul, sub_neg_eq_add]) ▸ Matrix.le_iff.mp hlow
  have hS_up : S ≤ (2 * c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff]
    refine (?_ : (2 * c) • (1 : Matrix (Fin n) (Fin n) ℝ) - S = c • 1 - Q).symm ▸
      Matrix.le_iff.mp hup
    ext i j; simp only [S, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsq := Matrix.le_iff.mp (sq_le_smul_of_posSemidef_le_smul hS_psd hS_up)
  have hc1 : (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * (c • 1) = (c ^ 2) • 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  rw [Matrix.le_iff]
  have hexp : (2 * c) • S - S * S = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Q * Q := by
    dsimp only [S]
    rw [smul_add, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hc1,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rwa [← hexp]

private lemma convexOn_of_strongConvexOn_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) {f : E → ℝ} (hf : StrongConvexOn Set.univ μ f) :
    ConvexOn ℝ Set.univ f :=
  hf.convexOn fun r ↦ mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg r)

end MatrixEuclideanHelpers

/-! ### Equality-Constrained Quadratic Programming -/

section QuadraticProgramming

variable {n m : ℕ}

/-- Quadratic objective $f(x) = \langle x, Q x \rangle = x^\top Q x$. -/
def quadraticProgramObjective (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪x, Q.toEuclideanLin x⟫_ℝ

lemma quadraticProgramObjective_def (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticProgramObjective Q x = ⟪x, Q.toEuclideanLin x⟫_ℝ := by rfl
@[simp, grind =] lemma quadraticProgramObjective_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticProgramObjective Q x = ⟪x, Q.toEuclideanLin x⟫_ℝ := by rfl

/-- Equality-constrained quadratic program $\min_x x^\top Q x$ subject to $A x - b = 0_m$. -/
def quadraticProgram (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EqConstrainedProblem n m where
  f := quadraticProgramObjective Q
  h x := A.toEuclideanLin x - b

lemma quadraticProgram_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    quadraticProgram Q A b =
      { f := quadraticProgramObjective Q, h := fun x ↦ A.toEuclideanLin x - b } := by rfl
@[simp, grind =] lemma quadraticProgram_f (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (quadraticProgram Q A b).f = quadraticProgramObjective Q := by rfl
/-- Constraint-map projection of `Papers.arxiv_2604_09252.quadraticProgram`. -/
lemma quadraticProgram_h (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (quadraticProgram Q A b).h = fun x ↦ A.toEuclideanLin x - b := by rfl
@[simp, grind =] lemma quadraticProgram_h_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    (quadraticProgram Q A b).h x = A.toEuclideanLin x - b := by rfl
@[simp, grind =] lemma jacobian_quadraticProgram_h (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobian (quadraticProgram Q A b).h x = A := jacobian_affine A b x

/-- Smoothness ($C^\infty$) of `Papers.arxiv_2604_09252.quadraticProgramObjective Q`. -/
theorem contDiff_quadraticProgramObjective (Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (quadraticProgramObjective Q) :=
  contDiff_id.inner ℝ Q.toEuclideanLin.toContinuousLinearMap.contDiff

/-- Differentiability of `Papers.arxiv_2604_09252.quadraticProgramObjective Q`. -/
theorem differentiable_quadraticProgramObjective (Q : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (quadraticProgramObjective Q) :=
  (contDiff_quadraticProgramObjective Q).differentiable (by simp)

/-- For symmetric `Q`, `quadraticProgramObjective Q` has gradient `(2 : ℝ) • Q.toEuclideanLin x`. -/
theorem hasGradientAt_quadraticProgramObjective {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadraticProgramObjective Q) ((2 : ℝ) • Q.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.toEuclideanLin.toContinuousLinearMap
  refine ((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).congr_fderiv ?_
  ext v
  have htr : ⟪x, Q.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin x, v⟫_ℝ := by
    rw [← inner_toEuclideanLin_transpose, hQ.eq]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
    toDual_apply_apply, id_eq, htr, real_inner_comm v (Q.toEuclideanLin x), real_inner_smul_left]
  ring

/-- For symmetric `Q`, `gradient (quadraticProgramObjective Q) x = (2 : ℝ) • Q.toEuclideanLin x`. -/
theorem gradient_quadraticProgramObjective {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadraticProgramObjective Q) x = (2 : ℝ) • Q.toEuclideanLin x :=
  (hasGradientAt_quadraticProgramObjective hQ x).gradient

/-- If `(ρ / 2) • 1 ≤ Q`, then `quadraticProgramObjective Q` is `ρ`-strongly convex on `Set.univ`.
-/
theorem strongConvexOn_quadraticProgramObjective {Q : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hQ_low : (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q) :
    StrongConvexOn Set.univ ρ (quadraticProgramObjective Q) := by
  have hQ_symm : Q.IsSymm := isSymm_of_smul_one_le hQ_low
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_quadraticProgramObjective hQ_symm x)]
  intro x _ y _; rw [← smul_sub, ← map_sub, real_inner_smul_left, real_inner_comm]
  linarith [le_inner_toEuclideanLin_of_smul_one_le hQ_low (y - x)]

/-- If `-(L / 2) • 1 ≤ Q ≤ (L / 2) • 1` with `0 ≤ L`, then `gradient (quadraticProgramObjective Q)`
is `L`-Lipschitz. -/
theorem norm_gradient_quadraticProgramObjective_sub_le {Q : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hQ_low : (-(L / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q)
    (hQ_up : Q ≤ (L / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (quadraticProgramObjective Q) x - gradient (quadraticProgramObjective Q) y‖ ≤
      L * ‖x - y‖ := by
  have hQ_symm : Q.IsSymm := isSymm_of_smul_one_le hQ_low
  rw [gradient_quadraticProgramObjective hQ_symm, gradient_quadraticProgramObjective hQ_symm,
    ← smul_sub, ← map_sub]
  have hQQ := sq_le_smul_one_of_symm_bounds hQ_low hQ_up
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg (x - y)))).mp ?_
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, ← real_inner_self_eq_norm_sq,
    ← inner_toEuclideanLin_transpose, hQ_symm.eq, ← toEuclideanLin_mul_apply, real_inner_comm]
  nlinarith [inner_toEuclideanLin_le_of_le_smul_one hQQ (x - y)]

/-- Strong convexity and $L$-smoothness characterization for `quadraticProgramObjective Q` under
`0 ≤ ρ`, `0 ≤ L`, `(ρ / 2) • 1 ≤ Q`, and `Q ≤ (L / 2) • 1`. -/
theorem strongConvexOn_and_lipschitz_gradient_quadraticProgramObjective
    {Q : Matrix (Fin n) (Fin n) ℝ} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hQ_low : (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q)
    (hQ_up : Q ≤ (L / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    StrongConvexOn Set.univ ρ (quadraticProgramObjective Q) ∧
      Differentiable ℝ (quadraticProgramObjective Q) ∧
      ∀ x y, ‖gradient (quadraticProgramObjective Q) x -
        gradient (quadraticProgramObjective Q) y‖ ≤ L * ‖x - y‖ := by
  have hneg_le : (-(L / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q :=
    (by rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by linarith) :
      (-(L / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (ρ / 2) • 1).trans hQ_low
  exact ⟨strongConvexOn_quadraticProgramObjective hQ_low,
    differentiable_quadraticProgramObjective Q,
    norm_gradient_quadraticProgramObjective_sub_le hL hneg_le hQ_up⟩

/-- Optimal Lagrange multiplier $\lambda^\star = -2 (A Q^{-1} A^\top)^{-1} b$ for
`quadraticProgram Q A b`. -/
def quadraticProgramDualOpt (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -(2 : ℝ) • (A * Q⁻¹ * Aᵀ)⁻¹.toEuclideanLin b

lemma quadraticProgramDualOpt_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    quadraticProgramDualOpt Q A b = -(2 : ℝ) • (A * Q⁻¹ * Aᵀ)⁻¹.toEuclideanLin b := by rfl
@[simp, grind =] lemma quadraticProgramDualOpt_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    quadraticProgramDualOpt Q A b = -(2 : ℝ) • (A * Q⁻¹ * Aᵀ)⁻¹.toEuclideanLin b := by rfl

/-- Optimal primal solution $x^\star = Q^{-1} A^\top (A Q^{-1} A^\top)^{-1} b$ for
`quadraticProgram Q A b`. -/
def quadraticProgramPrimalOpt (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (Q⁻¹ * Aᵀ * (A * Q⁻¹ * Aᵀ)⁻¹).toEuclideanLin b

lemma quadraticProgramPrimalOpt_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    quadraticProgramPrimalOpt Q A b = (Q⁻¹ * Aᵀ * (A * Q⁻¹ * Aᵀ)⁻¹).toEuclideanLin b := by rfl
@[simp, grind =] lemma quadraticProgramPrimalOpt_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    quadraticProgramPrimalOpt Q A b = (Q⁻¹ * Aᵀ * (A * Q⁻¹ * Aᵀ)⁻¹).toEuclideanLin b := by rfl

/-- If `Q` and `A * Aᵀ` are positive definite, then `A * Q⁻¹ * Aᵀ` is positive definite. -/
theorem posDef_mul_inv_mul_transpose {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hQ : Q.PosDef) (hA : (A * Aᵀ).PosDef) :
    (A * Q⁻¹ * Aᵀ).PosDef := by
  have hpsd : (A * Q⁻¹ * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.inv.posSemidef.mul_mul_conjTranspose_same A
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]; refine ⟨hpsd, fun u v huv ↦ ?_⟩
  by_contra hne
  have hsub : (A * Q⁻¹ * Aᵀ) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hAu_ne : Aᵀ *ᵥ (u - v) ≠ 0 := fun h0 ↦ by
    have hpos : 0 < (u - v) ⬝ᵥ ((A * Aᵀ) *ᵥ (u - v)) := by
      simpa using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hQpos : 0 < (Aᵀ *ᵥ (u - v)) ⬝ᵥ (Q⁻¹ *ᵥ (Aᵀ *ᵥ (u - v))) := by
    simpa using hQ.inv.dotProduct_mulVec_pos hAu_ne
  have hzero : (u - v) ⬝ᵥ ((A * Q⁻¹ * Aᵀ) *ᵥ (u - v)) =
      (Aᵀ *ᵥ (u - v)) ⬝ᵥ (Q⁻¹ *ᵥ (Aᵀ *ᵥ (u - v))) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hsub, dotProduct_zero] at hzero; linarith

/-- When `Q` and `A * Aᵀ` are positive definite, `(x, lam)` is a stationary point of
`quadraticProgram Q A b` iff `x = quadraticProgramPrimalOpt Q A b` and
`lam = quadraticProgramDualOpt Q A b`. -/
theorem isStationaryPoint_quadraticProgram_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    (hQ : Q.PosDef) (hA : (A * Aᵀ).PosDef)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    (quadraticProgram Q A b).IsStationaryPoint x lam ↔
      x = quadraticProgramPrimalOpt Q A b ∧ lam = quadraticProgramDualOpt Q A b := by
  have hS : (A * Q⁻¹ * Aᵀ).PosDef := posDef_mul_inv_mul_transpose hQ hA
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hSdet : IsUnit (A * Q⁻¹ * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [EqConstrainedProblem.isStationaryPoint_iff, quadraticProgram_f,
    gradient_quadraticProgramObjective hQ.isHermitian.isSymm, jacobian_quadraticProgram_h,
    quadraticProgram_h_apply, sub_eq_zero]
  constructor
  · rintro ⟨hgrad, hfeas⟩
    have hx_lam : (2 : ℝ) • x = -(Q⁻¹ * Aᵀ).toEuclideanLin lam := by
      have h1 := congr_arg Q⁻¹.toEuclideanLin (eq_neg_of_add_eq_zero_left hgrad)
      rwa [map_smul, toEuclideanLin_inv_mul_cancel hQ, map_neg, ← toEuclideanLin_mul_apply] at h1
    have hSlam : (A * Q⁻¹ * Aᵀ).toEuclideanLin lam = -(2 : ℝ) • b := by
      have h2 := congr_arg A.toEuclideanLin hx_lam
      rw [map_smul, hfeas, map_neg, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc] at h2
      simpa only [neg_smul] using (neg_eq_iff_eq_neg.mp h2.symm)
    have hlam_eq : lam = quadraticProgramDualOpt Q A b := by
      have h3 := congr_arg (A * Q⁻¹ * Aᵀ)⁻¹.toEuclideanLin hSlam
      rwa [toEuclideanLin_inv_mul_cancel hS, neg_smul, map_neg, map_smul, ← neg_smul] at h3
    have hx2 : (2 : ℝ) • x = (2 : ℝ) • quadraticProgramPrimalOpt Q A b := by
      rw [hx_lam, hlam_eq, quadraticProgramDualOpt_def, neg_smul, map_neg, neg_neg, map_smul,
        ← toEuclideanLin_mul_apply, quadraticProgramPrimalOpt_def]
    exact ⟨smul_right_injective (EuclideanSpace ℝ (Fin n)) (two_ne_zero : (2 : ℝ) ≠ 0) hx2,
      hlam_eq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [quadraticProgramPrimalOpt_def, quadraticProgramDualOpt_def, ← toEuclideanLin_mul_apply,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mul,
        neg_smul, map_neg, map_smul, ← toEuclideanLin_mul_apply, add_neg_cancel]
    · rw [quadraticProgramPrimalOpt_def, ← toEuclideanLin_mul_apply]
      have hmul : A * (Q⁻¹ * Aᵀ * (A * Q⁻¹ * Aᵀ)⁻¹) = 1 := by
        simpa only [Matrix.mul_assoc] using Matrix.mul_nonsing_inv (A * Q⁻¹ * Aᵀ) hSdet
      rw [hmul, toEuclideanLin_one_apply]

/-- Feasibility of `quadraticProgramPrimalOpt Q A b` when `Q` and `A * Aᵀ` are positive definite. -/
theorem primalOpt_mem_feasibleSet_quadraticProgram {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    (hQ : Q.PosDef) (hA : (A * Aᵀ).PosDef) :
    quadraticProgramPrimalOpt Q A b ∈ (quadraticProgram Q A b).feasibleSet :=
  (EqConstrainedProblem.mem_feasibleSet_iff _ _).mpr
    ((EqConstrainedProblem.isStationaryPoint_iff _ _ _).mp
      ((isStationaryPoint_quadraticProgram_iff b hQ hA _ _).mpr ⟨rfl, rfl⟩)).2

private lemma quadraticProgramObjective_feasible_decomp {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    (hQ : Q.PosDef) (hA : (A * Aᵀ).PosDef) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (quadraticProgram Q A b).feasibleSet) :
    quadraticProgramObjective Q x =
      quadraticProgramObjective Q (quadraticProgramPrimalOpt Q A b) +
        quadraticProgramObjective Q (x - quadraticProgramPrimalOpt Q A b) := by
  set xStar := quadraticProgramPrimalOpt Q A b
  set lamStar := quadraticProgramDualOpt Q A b
  set d := x - xStar
  have hstat := (isStationaryPoint_quadraticProgram_iff b hQ hA xStar lamStar).mpr ⟨rfl, rfl⟩
  rw [EqConstrainedProblem.isStationaryPoint_iff, quadraticProgram_f,
    gradient_quadraticProgramObjective hQ.isHermitian.isSymm, jacobian_quadraticProgram_h,
    quadraticProgram_h_apply, sub_eq_zero] at hstat
  have hx_feas : A.toEuclideanLin x = b := by
    rwa [EqConstrainedProblem.mem_feasibleSet_iff, quadraticProgram_h_apply, sub_eq_zero] at hx
  have hAd : A.toEuclideanLin d = 0 := by rw [map_sub, hx_feas, hstat.2, sub_self]
  have horth : ⟪d, (2 : ℝ) • Q.toEuclideanLin xStar⟫_ℝ = 0 := by
    rw [eq_neg_of_add_eq_zero_left hstat.1, inner_neg_right, real_inner_comm,
      inner_toEuclideanLin_transpose, hAd, inner_zero_right, neg_zero]
  have hx_split : x = xStar + d := (add_sub_cancel xStar x).symm
  have hsymm : ⟪xStar, Q.toEuclideanLin d⟫_ℝ = ⟪d, Q.toEuclideanLin xStar⟫_ℝ := by
    rw [← inner_toEuclideanLin_transpose, hQ.isHermitian.isSymm.eq, real_inner_comm]
  conv_lhs => rw [hx_split]
  simp only [quadraticProgramObjective_apply, map_add, inner_add_left, inner_add_right]
  rw [hsymm]; rw [real_inner_smul_right] at horth; linarith

/-- Global minimality of `quadraticProgramPrimalOpt Q A b` on `(quadraticProgram Q A b).feasibleSet`
when `Q` and `A * Aᵀ` are positive definite. -/
theorem isMinOn_quadraticProgramPrimalOpt {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    (hQ : Q.PosDef) (hA : (A * Aᵀ).PosDef) :
    IsMinOn (quadraticProgramObjective Q) (quadraticProgram Q A b).feasibleSet
      (quadraticProgramPrimalOpt Q A b) := fun x hx ↦ by
  change quadraticProgramObjective Q (quadraticProgramPrimalOpt Q A b) ≤
    quadraticProgramObjective Q x
  rw [quadraticProgramObjective_feasible_decomp b hQ hA hx]
  have hnn : 0 ≤ quadraticProgramObjective Q (x - quadraticProgramPrimalOpt Q A b) := by
    rw [quadraticProgramObjective_apply, inner_toEuclideanLin_eq_dotProduct]
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (x - quadraticProgramPrimalOpt Q A b).ofLp
  linarith

/-- Characterization of feasible global minimizers of `quadraticProgram Q A b` when `Q` and `A * Aᵀ`
are positive definite. -/
theorem isMinOn_feasibleSet_quadraticProgram_iff {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    (hQ : Q.PosDef) (hA : (A * Aᵀ).PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ (quadraticProgram Q A b).feasibleSet ∧
        IsMinOn (quadraticProgramObjective Q) (quadraticProgram Q A b).feasibleSet x) ↔
      x = quadraticProgramPrimalOpt Q A b := by
  refine ⟨fun ⟨hx_feas, hx_min⟩ ↦ ?_, ?_⟩
  · have hle : quadraticProgramObjective Q x ≤
        quadraticProgramObjective Q (quadraticProgramPrimalOpt Q A b) :=
      hx_min (primalOpt_mem_feasibleSet_quadraticProgram b hQ hA)
    rw [quadraticProgramObjective_feasible_decomp b hQ hA hx_feas] at hle
    by_contra hne
    have hpos : 0 < quadraticProgramObjective Q (x - quadraticProgramPrimalOpt Q A b) := by
      rw [quadraticProgramObjective_apply, inner_toEuclideanLin_eq_dotProduct]
      simpa using hQ.dotProduct_mulVec_pos
        (fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)))
    linarith
  · rintro rfl
    exact ⟨primalOpt_mem_feasibleSet_quadraticProgram b hQ hA,
      isMinOn_quadraticProgramPrimalOpt b hQ hA⟩

/-- Existence and uniqueness of the constrained global minimizer of `quadraticProgram Q A b` when
`Q` and `A * Aᵀ` are positive definite. -/
theorem existsUnique_isMinOn_feasibleSet_quadraticProgram {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    (hQ : Q.PosDef) (hA : (A * Aᵀ).PosDef) :
    ∃! x, x ∈ (quadraticProgram Q A b).feasibleSet ∧
      IsMinOn (quadraticProgramObjective Q) (quadraticProgram Q A b).feasibleSet x :=
  ⟨quadraticProgramPrimalOpt Q A b,
    (isMinOn_feasibleSet_quadraticProgram_iff b hQ hA _).mpr rfl,
    fun x hx ↦ (isMinOn_feasibleSet_quadraticProgram_iff b hQ hA x).mp hx⟩

end QuadraticProgramming

/-! ### Concrete $(n, m) = (10, 2)$ Quadratic Programming Benchmark -/

section TenVarQPBenchmark

/-- Concrete $10 \times 10$ diagonal matrix $Q = \mathrm{diag}(3/2, 2, \dots, 2)$ realizing
$(\rho, L) = (3, 4)$ for $f(x) = x^\top Q x$. -/
def tenVarQPMatrixQ : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.diagonal fun i ↦ if i.val = 0 then (3 / 2 : ℝ) else 2

lemma tenVarQPMatrixQ_def :
    tenVarQPMatrixQ = Matrix.diagonal fun i ↦ if i.val = 0 then (3 / 2 : ℝ) else 2 := by rfl
@[simp, grind =] lemma tenVarQPMatrixQ_apply (i j : Fin 10) :
    tenVarQPMatrixQ i j =
      if i = j then (if i.val = 0 then (3 / 2 : ℝ) else 2) else 0 := by
  simp [tenVarQPMatrixQ_def, Matrix.diagonal_apply]

/-- Concrete $2 \times 10$ full-row-rank constraint matrix $A = [I_2 \;\; 0_{2 \times 8}]$. -/
def tenVarQPMatrixA : Matrix (Fin 2) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

lemma tenVarQPMatrixA_def :
    tenVarQPMatrixA = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := by rfl
@[simp, grind =] lemma tenVarQPMatrixA_apply (i : Fin 2) (j : Fin 10) :
    tenVarQPMatrixA i j = if i.val = j.val then 1 else 0 := by rfl

private lemma posSemidef_diagonal_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  · simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, mul_self_nonneg (x i)]

/-- Sharp Loewner sandwich `(3 / 2 : ℝ) • 1 ≤ tenVarQPMatrixQ ≤ (2 : ℝ) • 1`. -/
theorem loewner_bounds_tenVarQPMatrixQ :
    (3 / 2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) ≤ tenVarQPMatrixQ ∧
      tenVarQPMatrixQ ≤ (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  constructor <;> rw [Matrix.le_iff]
  · have hdiag : tenVarQPMatrixQ - (3 / 2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) =
        Matrix.diagonal fun i ↦ (if i.val = 0 then (3 / 2 : ℝ) else 2) - 3 / 2 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]; refine posSemidef_diagonal_of_nonneg fun i ↦ ?_
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi]; norm_num
  · have hdiag : (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - tenVarQPMatrixQ =
        Matrix.diagonal fun i ↦ (2 : ℝ) - (if i.val = 0 then (3 / 2 : ℝ) else 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]; refine posSemidef_diagonal_of_nonneg fun i ↦ ?_
    by_cases hi : i.val = 0
    · simp [hi]; norm_num
    · simp [hi]

/-- Positive definiteness of `tenVarQPMatrixQ`. -/
theorem posDef_tenVarQPMatrixQ : tenVarQPMatrixQ.PosDef :=
  posDef_of_smul_one_le_local (by norm_num) loewner_bounds_tenVarQPMatrixQ.1

/-- The concrete $(n = 10)$ objective `quadraticProgramObjective tenVarQPMatrixQ` is $3$-strongly
convex on `Set.univ`, differentiable, and has a $4$-Lipschitz gradient. -/
theorem strongConvexOn_and_lipschitz_tenVarQPMatrixQ :
    StrongConvexOn Set.univ 3 (quadraticProgramObjective tenVarQPMatrixQ) ∧
      Differentiable ℝ (quadraticProgramObjective tenVarQPMatrixQ) ∧
      ∀ x y, ‖gradient (quadraticProgramObjective tenVarQPMatrixQ) x -
        gradient (quadraticProgramObjective tenVarQPMatrixQ) y‖ ≤ 4 * ‖x - y‖ := by
  obtain ⟨hlow, hup⟩ := loewner_bounds_tenVarQPMatrixQ
  exact strongConvexOn_and_lipschitz_gradient_quadraticProgramObjective (by norm_num) (by norm_num)
    hlow (by norm_num; exact hup)

/-- Orthonormal row identity `tenVarQPMatrixA * tenVarQPMatrixAᵀ = 1`. -/
@[simp, grind =] theorem tenVarQPMatrixA_mul_transpose :
    tenVarQPMatrixA * tenVarQPMatrixAᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  let i10 : Fin 10 := Fin.castLE (by decide : 2 ≤ 10) i
  have hsum : (∑ k : Fin 10, tenVarQPMatrixA i k * tenVarQPMatrixAᵀ k j) =
      tenVarQPMatrixA i i10 * tenVarQPMatrixAᵀ i10 j := by
    refine Finset.sum_eq_single i10 (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i10) hi)
    simp [tenVarQPMatrixA_apply, show i.val ≠ k.val from fun heq ↦ hki (Fin.ext heq.symm)]
  rw [hsum, Matrix.transpose_apply, tenVarQPMatrixA_apply, tenVarQPMatrixA_apply]
  simp only [show i10.val = i.val from rfl, ↓reduceIte, one_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show j.val ≠ i.val from fun heq ↦ hij (Fin.ext heq.symm)]

/-- Exact unit Loewner sandwich and positive definiteness of `tenVarQPMatrixA * tenVarQPMatrixAᵀ`.
-/
theorem loewner_bounds_tenVarQPMatrixA :
    ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ tenVarQPMatrixA * tenVarQPMatrixAᵀ ∧
      tenVarQPMatrixA * tenVarQPMatrixAᵀ ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (tenVarQPMatrixA * tenVarQPMatrixAᵀ).PosDef := by
  rw [tenVarQPMatrixA_mul_transpose, one_smul]; exact ⟨⟨le_rfl, le_rfl⟩, Matrix.PosDef.one⟩

/-- Strict decrease of `saddleRate` across $k_d \in \{0, 4, 8\}$ at
$(\rho, L, k_p, k_i, a_{\min}, a_{\max}) = (3, 4, 15, 100, 1, 1)$ with $b_{\min} = 3$. -/
theorem tenVarQP_saddleRate_strict_decrease_unpenalized :
    saddleRate (1 + 8 * 1) (1 + 8 * 1) 3 (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ <
      saddleRate (1 + 4 * 1) (1 + 4 * 1) 3 (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ ∧
    saddleRate (1 + 4 * 1) (1 + 4 * 1) 3 (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ <
      saddleRate 1 1 3 (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ := by
  norm_num [saddleRate_def, saddleAlpha_def]

/-- Strict decrease of `saddleRate` across $k_d \in \{0, 4, 8\}$ at
$(\rho, L, k_p, k_i, a_{\min}, a_{\max}) = (3, 4, 15, 100, 1, 1)$ with $b_{\min} = 3 + 15 \cdot 1$.
-/
theorem tenVarQP_saddleRate_strict_decrease_penalized :
    saddleRate (1 + 8 * 1) (1 + 8 * 1) (3 + 15 * 1) (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ <
      saddleRate (1 + 4 * 1) (1 + 4 * 1) (3 + 15 * 1) (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ ∧
    saddleRate (1 + 4 * 1) (1 + 4 * 1) (3 + 15 * 1) (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ <
      saddleRate 1 1 (3 + 15 * 1) (4 + 15 * 1) 1 1 (100 : ℝ)⁻¹ := by
  norm_num [saddleRate_def, saddleAlpha_def]

end TenVarQPBenchmark

/-! ### Coordinate Splitting and General Strongly Convex Bilevel Reduction -/

section BilevelReduction

/-- Canonical linear equivalence splitting `EuclideanSpace ℝ (Fin (n + m))` into
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` via `Fin.castAdd` and `Fin.natAdd`. -/
def bilevelSplitEquiv (n m : ℕ) :
    EuclideanSpace ℝ (Fin (n + m)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) where
  toFun z := (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd m i),
    WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd n j))
  invFun p := WithLp.toLp 2 (Fin.addCases p.1.ofLp p.2.ofLp)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv z := by ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  right_inv p := by ext1 <;> (ext k; simp)

lemma bilevelSplitEquiv_def (n m : ℕ) (z : EuclideanSpace ℝ (Fin (n + m))) :
    bilevelSplitEquiv n m z = (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd m i),
      WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd n j)) := by rfl
@[simp, grind =] lemma bilevelSplitEquiv_apply (n m : ℕ) (z : EuclideanSpace ℝ (Fin (n + m))) :
    bilevelSplitEquiv n m z = (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd m i),
      WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd n j)) := by rfl
@[simp, grind =] lemma bilevelSplitEquiv_symm_apply (n m : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (bilevelSplitEquiv n m).symm p = WithLp.toLp 2 (Fin.addCases p.1.ofLp p.2.ofLp) := by rfl

/-- Pythagorean norm-square preservation for `Papers.arxiv_2604_09252.bilevelSplitEquiv`. -/
theorem norm_sq_bilevelSplitEquiv (n m : ℕ) (z : EuclideanSpace ℝ (Fin (n + m))) :
    ‖(bilevelSplitEquiv n m z).1‖ ^ 2 + ‖(bilevelSplitEquiv n m z).2‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, bilevelSplitEquiv_apply]
  exact (Fin.sum_univ_add fun k ↦ ‖z.ofLp k‖ ^ 2).symm

/-- Bilevel optimization problem $\min_{x \in \mathbb{R}^n} f(x, y^\star(x))$ subject to
$y^\star(x) \in \arg\min_{y \in \mathbb{R}^m} g(x, y)$. -/
@[ext] structure BilevelProblem (n m : ℕ) where
  /-- Upper-level (leader) objective $f : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}$. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Lower-level (follower) objective $g : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}$. -/
  g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ

namespace BilevelProblem

variable {n m : ℕ} (BP : BilevelProblem n m)

/-- Point `y` is a global lower-level minimizer for leader decision `x`. -/
def IsLowerLevelMin (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMinOn (BP.g x) Set.univ y

lemma isLowerLevelMin_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    BP.IsLowerLevelMin x y ↔ IsMinOn (BP.g x) Set.univ y := by rfl
@[simp, grind =] lemma isLowerLevelMin_iff (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    BP.IsLowerLevelMin x y ↔ IsMinOn (BP.g x) Set.univ y := by rfl

/-- Pair `(xStar, yStar)` is a global bilevel solution of `BP`. -/
def IsBilevelGlobalMin (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  BP.IsLowerLevelMin xStar yStar ∧ ∀ x y, BP.IsLowerLevelMin x y → BP.f xStar yStar ≤ BP.f x y

lemma isBilevelGlobalMin_def (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin m)) :
    BP.IsBilevelGlobalMin xStar yStar ↔ BP.IsLowerLevelMin xStar yStar ∧
      ∀ x y, BP.IsLowerLevelMin x y → BP.f xStar yStar ≤ BP.f x y := by rfl
@[simp, grind =] lemma isBilevelGlobalMin_iff (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin m)) :
    BP.IsBilevelGlobalMin xStar yStar ↔ BP.IsLowerLevelMin xStar yStar ∧
      ∀ x y, BP.IsLowerLevelMin x y → BP.f xStar yStar ≤ BP.f x y := by rfl

/-- Single-level equality-constrained reformulation on $\mathbb{R}^{n+m}$ with constraint
$\nabla_y g(x, y) = 0_m$. -/
def toEqConstrainedProblem : EqConstrainedProblem (n + m) m where
  f z := BP.f (bilevelSplitEquiv n m z).1 (bilevelSplitEquiv n m z).2
  h z := gradient (BP.g (bilevelSplitEquiv n m z).1) (bilevelSplitEquiv n m z).2

lemma toEqConstrainedProblem_def :
    BP.toEqConstrainedProblem =
      { f := fun z ↦ BP.f (bilevelSplitEquiv n m z).1 (bilevelSplitEquiv n m z).2
        h := fun z ↦ gradient (BP.g (bilevelSplitEquiv n m z).1) (bilevelSplitEquiv n m z).2 } := by
  rfl
@[simp, grind =] lemma toEqConstrainedProblem_f_apply (z : EuclideanSpace ℝ (Fin (n + m))) :
    BP.toEqConstrainedProblem.f z =
      BP.f (bilevelSplitEquiv n m z).1 (bilevelSplitEquiv n m z).2 := by rfl
@[simp, grind =] lemma toEqConstrainedProblem_h_apply (z : EuclideanSpace ℝ (Fin (n + m))) :
    BP.toEqConstrainedProblem.h z =
      gradient (BP.g (bilevelSplitEquiv n m z).1) (bilevelSplitEquiv n m z).2 := by rfl

/-- Unique lower-level minimizer for `μ`-strongly convex `BP.g x` (`0 < μ`). -/
theorem existsUnique_isLowerLevelMin {μ : ℝ} (hμ : 0 < μ)
    (hg_sc : ∀ x, StrongConvexOn Set.univ μ (BP.g x)) (x : EuclideanSpace ℝ (Fin n)) :
    ∃! y, BP.IsLowerLevelMin x y := existsUnique_isMinOn_of_strongConvexOn hμ (hg_sc x)

/-- First-order lower-level optimality characterization for convex differentiable `BP.g x`. -/
theorem isLowerLevelMin_iff_gradient_eq_zero (hg_conv : ∀ x, ConvexOn ℝ Set.univ (BP.g x))
    (hg_diff : ∀ x, Differentiable ℝ (BP.g x)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    BP.IsLowerLevelMin x y ↔ gradient (BP.g x) y = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn (hg_conv x) (fun w ↦ (hg_diff x w).hasGradientAt) y

/-- Feasible-set coincidence for `BP.toEqConstrainedProblem` under convex differentiable `BP.g x`.
-/
theorem mem_feasibleSet_toEqConstrainedProblem_iff (hg_conv : ∀ x, ConvexOn ℝ Set.univ (BP.g x))
    (hg_diff : ∀ x, Differentiable ℝ (BP.g x)) (z : EuclideanSpace ℝ (Fin (n + m))) :
    z ∈ BP.toEqConstrainedProblem.feasibleSet ↔
      BP.IsLowerLevelMin (bilevelSplitEquiv n m z).1 (bilevelSplitEquiv n m z).2 := by
  rw [EqConstrainedProblem.mem_feasibleSet_iff, toEqConstrainedProblem_h_apply,
    BP.isLowerLevelMin_iff_gradient_eq_zero hg_conv hg_diff]

/-- Global optimality equivalence between `BP.IsBilevelGlobalMin` and constrained optimality of
`BP.toEqConstrainedProblem`. -/
theorem isBilevelGlobalMin_iff_toEqConstrainedProblem (hg_conv : ∀ x, ConvexOn ℝ Set.univ (BP.g x))
    (hg_diff : ∀ x, Differentiable ℝ (BP.g x)) (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin m)) :
    BP.IsBilevelGlobalMin xStar yStar ↔
      (bilevelSplitEquiv n m).symm (xStar, yStar) ∈ BP.toEqConstrainedProblem.feasibleSet ∧
        IsMinOn BP.toEqConstrainedProblem.f BP.toEqConstrainedProblem.feasibleSet
          ((bilevelSplitEquiv n m).symm (xStar, yStar)) := by
  set zStar := (bilevelSplitEquiv n m).symm (xStar, yStar)
  have hzStar : bilevelSplitEquiv n m zStar = (xStar, yStar) :=
    (bilevelSplitEquiv n m).apply_symm_apply (xStar, yStar)
  rw [BP.isBilevelGlobalMin_iff,
    BP.mem_feasibleSet_toEqConstrainedProblem_iff hg_conv hg_diff zStar, hzStar]
  refine and_congr_right fun _ ↦ ⟨fun hmin z hz ↦ ?_, fun hmin x y hxy ↦ ?_⟩
  · rw [BP.mem_feasibleSet_toEqConstrainedProblem_iff hg_conv hg_diff] at hz
    change BP.toEqConstrainedProblem.f zStar ≤ BP.toEqConstrainedProblem.f z
    rw [toEqConstrainedProblem_f_apply, toEqConstrainedProblem_f_apply, hzStar]
    exact hmin _ _ hz
  · let z := (bilevelSplitEquiv n m).symm (x, y)
    have hz_split : bilevelSplitEquiv n m z = (x, y) :=
      (bilevelSplitEquiv n m).apply_symm_apply (x, y)
    have hz_feas : z ∈ BP.toEqConstrainedProblem.feasibleSet := by
      rw [BP.mem_feasibleSet_toEqConstrainedProblem_iff hg_conv hg_diff, hz_split]; exact hxy
    have hle : BP.toEqConstrainedProblem.f zStar ≤ BP.toEqConstrainedProblem.f z := hmin hz_feas
    rwa [toEqConstrainedProblem_f_apply, toEqConstrainedProblem_f_apply, hzStar, hz_split] at hle

/-- Strongly convex lower-level reduction theorem: for `0 < μ`,
`StrongConvexOn Set.univ μ (BP.g x)`, and `Differentiable ℝ (BP.g x)`, the lower-level problem has
a unique minimizer characterized by `gradient (BP.g x) y = 0`, and global bilevel optimality is
equivalent to constrained global optimality of `BP.toEqConstrainedProblem`. -/
theorem stronglyConvex_bilevel_reduction {μ : ℝ} (hμ : 0 < μ)
    (hg_sc : ∀ x, StrongConvexOn Set.univ μ (BP.g x))
    (hg_diff : ∀ x, Differentiable ℝ (BP.g x)) :
    (∀ x, ∃! y, BP.IsLowerLevelMin x y) ∧
      (∀ x y, BP.IsLowerLevelMin x y ↔ gradient (BP.g x) y = 0) ∧
      (∀ z, z ∈ BP.toEqConstrainedProblem.feasibleSet ↔
        BP.IsLowerLevelMin (bilevelSplitEquiv n m z).1 (bilevelSplitEquiv n m z).2) ∧
      (∀ xStar yStar, BP.IsBilevelGlobalMin xStar yStar ↔
        (bilevelSplitEquiv n m).symm (xStar, yStar) ∈ BP.toEqConstrainedProblem.feasibleSet ∧
          IsMinOn BP.toEqConstrainedProblem.f BP.toEqConstrainedProblem.feasibleSet
            ((bilevelSplitEquiv n m).symm (xStar, yStar))) := by
  have hg_conv := fun x ↦ convexOn_of_strongConvexOn_nonneg hμ.le (hg_sc x)
  exact ⟨BP.existsUnique_isLowerLevelMin hμ hg_sc,
    BP.isLowerLevelMin_iff_gradient_eq_zero hg_conv hg_diff,
    BP.mem_feasibleSet_toEqConstrainedProblem_iff hg_conv hg_diff,
    BP.isBilevelGlobalMin_iff_toEqConstrainedProblem hg_conv hg_diff⟩

end BilevelProblem

end BilevelReduction

/-! ### Leader-Follower Log-Sum-Exp / Quadratic Bilevel Game -/

section LeaderFollowerGame

variable {n m : ℕ}

/-- Risk-aware upper-level objective $f(x, y) = \log(\sum_{i=1}^n e^{x_i}) + \lambda \|C x - y\|^2$.
-/
def logSumExpUpperObjective (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.log (∑ i : Fin n, Real.exp (x i)) + lamReg * ‖C.toEuclideanLin x - y‖ ^ 2

lemma logSumExpUpperObjective_def (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    logSumExpUpperObjective C lamReg x y =
      Real.log (∑ i : Fin n, Real.exp (x i)) + lamReg * ‖C.toEuclideanLin x - y‖ ^ 2 := by rfl
@[simp, grind =] lemma logSumExpUpperObjective_apply (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    logSumExpUpperObjective C lamReg x y =
      Real.log (∑ i : Fin n, Real.exp (x i)) + lamReg * ‖C.toEuclideanLin x - y‖ ^ 2 := by rfl

/-- Strict positivity guard `0 < ∑ i : Fin n, Real.exp (x i)` when `[NeZero n]`. -/
theorem sum_exp_pos [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ i : Fin n, Real.exp (x i) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (x i)) Finset.univ_nonempty

/-- Joint smoothness ($C^\infty$) of `logSumExpUpperObjective` when `[NeZero n]`. -/
theorem contDiff_logSumExpUpperObjective [NeZero n] (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      logSumExpUpperObjective C lamReg z.1 z.2) := by
  have hsum : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ∑ i : Fin n, Real.exp (z.1 i)) :=
    ContDiff.sum fun i _ ↦ Real.contDiff_exp.comp
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst)
  let u : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    C.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) -
      ContinuousLinearMap.snd ℝ _ _
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      lamReg * ‖C.toEuclideanLin z.1 - z.2‖ ^ 2) = fun z ↦ lamReg * ⟪u z, u z⟫_ℝ := by
    ext z; rw [real_inner_self_eq_norm_sq]; rfl
  exact (hsum.log fun z ↦ (sum_exp_pos z.1).ne').add
    (heq ▸ contDiff_const.mul (u.contDiff.inner ℝ u.contDiff))

/-- Convexity of `x ↦ Real.log (∑ i : Fin n, Real.exp (x i))` when `[NeZero n]`. -/
theorem convexOn_logSumExp [NeZero n] :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (∑ i : Fin n, Real.exp (x i))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    · set p : ℝ := 1 / a; set q : ℝ := 1 / b
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]; refine ⟨(one_lt_div ha_pos).mpr (by linarith), ?_⟩
        dsimp only [p, q]; field_simp [ha_pos.ne', hb_pos.ne']; exact hab
      let f : Fin n → ℝ := fun i ↦ Real.exp (a * x i)
      let g : Fin n → ℝ := fun i ↦ Real.exp (b * y i)
      have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin n)) f g hpq
      have hlhs : ∑ i : Fin n, Real.exp ((a • x + b • y) i) = ∑ i : Fin n, f i * g i :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [f, g]; rw [← Real.exp_add]
      have hfp : ∀ i : Fin n, |f i| ^ p = Real.exp (x i) := fun i ↦ by
        dsimp only [f, p]; rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 1; field_simp [ha_pos.ne']
      have hgq : ∀ i : Fin n, |g i| ^ q = Real.exp (y i) := fun i ↦ by
        dsimp only [g, q]; rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 1; field_simp [hb_pos.ne']
      have hrhs : (∑ i : Fin n, |f i| ^ p) ^ (1 / p) * (∑ i : Fin n, |g i| ^ q) ^ (1 / q) =
          (∑ i : Fin n, Real.exp (x i)) ^ a * (∑ i : Fin n, Real.exp (y i)) ^ b := by
        simp only [hfp, hgq, p, q, one_div_one_div]
      have hpos_x := sum_exp_pos x; have hpos_y := sum_exp_pos y
      have hlog_le := Real.log_le_log (sum_exp_pos (a • x + b • y))
        (hlhs.trans_le (hholder.trans_eq hrhs))
      rwa [Real.log_mul (Real.rpow_pos_of_pos hpos_x a).ne' (Real.rpow_pos_of_pos hpos_y b).ne',
        Real.log_rpow hpos_x, Real.log_rpow hpos_y] at hlog_le

/-- Joint convexity of `logSumExpUpperObjective C lamReg` when `[NeZero n]` and `0 ≤ lamReg`. -/
theorem convexOn_logSumExpUpperObjective [NeZero n] (C : Matrix (Fin m) (Fin n) ℝ)
    {lamReg : ℝ} (hlam : 0 ≤ lamReg) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      logSumExpUpperObjective C lamReg z.1 z.2) := by
  have h1 := convexOn_logSumExp.comp_linearMap
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
  have hnorm_sq : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
      (norm_add_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
        a * b * (‖u‖ - ‖v‖) ^ 2 := by
      calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2
          = (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - (a * ‖u‖ + b * ‖v‖) ^ 2 := by
            rw [hab, one_mul]
        _ = a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
    dsimp only [smul_eq_mul]
    exact hsq.trans (by linarith [show 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 by positivity])
  let Ldiff : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    C.toEuclideanLin.comp (LinearMap.fst ℝ _ _) - LinearMap.snd ℝ _ _
  exact h1.add ((hnorm_sq.comp_linearMap Ldiff).smul hlam)

/-- Quadratic lower-level follower objective
$g(x, y) = \frac{1}{2} \langle y, Q y \rangle + \langle A x + b, y \rangle$. -/
def quadraticLowerObjective (Q : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, Q.toEuclideanLin y⟫_ℝ + ⟪A.toEuclideanLin x + b, y⟫_ℝ

lemma quadraticLowerObjective_def (Q : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    quadraticLowerObjective Q A b x y =
      (1 / 2 : ℝ) * ⟪y, Q.toEuclideanLin y⟫_ℝ + ⟪A.toEuclideanLin x + b, y⟫_ℝ := by rfl
@[simp, grind =] lemma quadraticLowerObjective_apply (Q : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    quadraticLowerObjective Q A b x y =
      (1 / 2 : ℝ) * ⟪y, Q.toEuclideanLin y⟫_ℝ + ⟪A.toEuclideanLin x + b, y⟫_ℝ := by rfl

/-- Leader-follower `BilevelProblem` pairing `logSumExpUpperObjective C lamReg` with
`quadraticLowerObjective Q A b`. -/
def leaderFollowerBilevelProblem (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : BilevelProblem n m where
  f := logSumExpUpperObjective C lamReg
  g := quadraticLowerObjective Q A b

lemma leaderFollowerBilevelProblem_def (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    leaderFollowerBilevelProblem C lamReg Q A b =
      { f := logSumExpUpperObjective C lamReg, g := quadraticLowerObjective Q A b } := by rfl
@[simp, grind =] lemma leaderFollowerBilevelProblem_f (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (leaderFollowerBilevelProblem C lamReg Q A b).f = logSumExpUpperObjective C lamReg := by rfl
@[simp, grind =] lemma leaderFollowerBilevelProblem_g (C : Matrix (Fin m) (Fin n) ℝ) (lamReg : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (leaderFollowerBilevelProblem C lamReg Q A b).g = quadraticLowerObjective Q A b := by rfl

/-- Differentiability of `y ↦ quadraticLowerObjective Q A b x y`. -/
theorem differentiable_quadraticLowerObjective (Q : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (quadraticLowerObjective Q A b x) :=
  ((differentiable_quadraticProgramObjective Q).const_mul (1 / 2 : ℝ)).add
    (innerSL ℝ (A.toEuclideanLin x + b)).differentiable

/-- For symmetric `Q`, `y ↦ quadraticLowerObjective Q A b x y` has gradient
`A.toEuclideanLin x + Q.toEuclideanLin y + b` at `y`. -/
theorem hasGradientAt_quadraticLowerObjective {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (quadraticLowerObjective Q A b x)
      (A.toEuclideanLin x + Q.toEuclideanLin y + b) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasGradientAt_quadraticProgramObjective hQ y).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have h2 := (toDual ℝ (EuclideanSpace ℝ (Fin m)) (A.toEuclideanLin x + b)).hasFDerivAt (x := y)
  refine (h1.add h2).congr_fderiv ?_; ext v
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, toDual_apply_apply,
    real_inner_smul_left, inner_add_left, smul_eq_mul]; ring

/-- For symmetric `Q`, `gradient (quadraticLowerObjective Q A b x) y = A x + Q y + b`. -/
theorem gradient_quadraticLowerObjective {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gradient (quadraticLowerObjective Q A b x) y =
      A.toEuclideanLin x + Q.toEuclideanLin y + b :=
  (hasGradientAt_quadraticLowerObjective hQ A b x y).gradient

/-- If `qMin • 1 ≤ Q`, then `quadraticLowerObjective Q A b x` is `qMin`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_quadraticLowerObjective {Q : Matrix (Fin m) (Fin m) ℝ} {qMin : ℝ}
    (hQ_low : qMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Q)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ qMin (quadraticLowerObjective Q A b x) := by
  have hQ_symm : Q.IsSymm := isSymm_of_smul_one_le hQ_low
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun y _ ↦ hasGradientAt_quadraticLowerObjective hQ_symm A b x y)]
  intro y₁ _ y₂ _
  have hdiff : (A.toEuclideanLin x + Q.toEuclideanLin y₂ + b) -
      (A.toEuclideanLin x + Q.toEuclideanLin y₁ + b) = Q.toEuclideanLin (y₂ - y₁) := by
    calc (A.toEuclideanLin x + Q.toEuclideanLin y₂ + b) -
          (A.toEuclideanLin x + Q.toEuclideanLin y₁ + b)
        = Q.toEuclideanLin y₂ - Q.toEuclideanLin y₁ := by abel
      _ = Q.toEuclideanLin (y₂ - y₁) := (map_sub Q.toEuclideanLin y₂ y₁).symm
  rw [hdiff, real_inner_comm]; exact le_inner_toEuclideanLin_of_smul_one_le hQ_low (y₂ - y₁)

/-- When `qMin • 1 ≤ Q` with `0 < qMin`, `y` globally minimizes `quadraticLowerObjective Q A b x`
iff `y = -Q⁻¹.toEuclideanLin (A.toEuclideanLin x + b)`. -/
theorem isMinOn_quadraticLowerObjective_iff {Q : Matrix (Fin m) (Fin m) ℝ} {qMin : ℝ}
    (hqMin : 0 < qMin) (hQ_low : qMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Q)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (quadraticLowerObjective Q A b x) Set.univ y ↔
      y = -Q⁻¹.toEuclideanLin (A.toEuclideanLin x + b) := by
  have hQ_pd : Q.PosDef := posDef_of_smul_one_le_local hqMin hQ_low
  have hconv := convexOn_of_strongConvexOn_nonneg hqMin.le
    (strongConvexOn_quadraticLowerObjective hQ_low A b x)
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hconv
    (fun w ↦ hasGradientAt_quadraticLowerObjective hQ_pd.isHermitian.isSymm A b x w)]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hQy : Q.toEuclideanLin y = -(A.toEuclideanLin x + b) := by
      calc Q.toEuclideanLin y
          = (A.toEuclideanLin x + Q.toEuclideanLin y + b) - (A.toEuclideanLin x + b) := by abel
        _ = -(A.toEuclideanLin x + b) := by rw [h0, zero_sub]
    have hinv := congr_arg Q⁻¹.toEuclideanLin hQy
    rwa [toEuclideanLin_inv_mul_cancel hQ_pd, map_neg] at hinv
  · rintro rfl; rw [map_neg, toEuclideanLin_mul_inv_cancel hQ_pd]; abel

/-- Coupled $m \times (n + m)$ lower-level constraint matrix $A' = [A \;\; Q]$ via `Fin.addCases`.
-/
def bilevelCoupledMatrix (A : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin (n + m)) ℝ := Matrix.of fun i ↦ Fin.addCases (A i) (Q i)

lemma bilevelCoupledMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) :
    bilevelCoupledMatrix A Q = Matrix.of fun i ↦ Fin.addCases (A i) (Q i) := by rfl
@[simp, grind =] lemma bilevelCoupledMatrix_castAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    bilevelCoupledMatrix A Q i (Fin.castAdd m j) = A i j := by simp [bilevelCoupledMatrix_def]
@[simp, grind =] lemma bilevelCoupledMatrix_natAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (i l : Fin m) :
    bilevelCoupledMatrix A Q i (Fin.natAdd n l) = Q i l := by simp [bilevelCoupledMatrix_def]

/-- For symmetric `Q`, `(bilevelCoupledMatrix A Q) [x; y] + b = ∇_y g(x, y)`. -/
theorem toEuclideanLin_bilevelCoupledMatrix_add_eq_gradient {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (bilevelCoupledMatrix A Q).toEuclideanLin ((bilevelSplitEquiv n m).symm (x, y)) + b =
      gradient (quadraticLowerObjective Q A b x) y := by
  rw [gradient_quadraticLowerObjective hQ]; congr 1; ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
    bilevelSplitEquiv_symm_apply]
  rw [Fin.sum_univ_add fun k ↦ bilevelCoupledMatrix A Q i k * Fin.addCases x.ofLp y.ofLp k]; simp

/-- Block Gram identity `bilevelCoupledMatrix A Q * (bilevelCoupledMatrix A Q)ᵀ = A * Aᵀ + Q * Qᵀ`.
-/
@[simp, grind =] theorem bilevelCoupledMatrix_mul_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    bilevelCoupledMatrix A Q * (bilevelCoupledMatrix A Q)ᵀ = A * Aᵀ + Q * Qᵀ := by
  ext i l; rw [Matrix.mul_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add fun k ↦ bilevelCoupledMatrix A Q i k * (bilevelCoupledMatrix A Q)ᵀ k l]
  simp [Matrix.mul_apply]

/-- If `qMin • 1 ≤ Q` with `0 < qMin`, then `(qMin ^ 2) • 1 ≤ A' * A'ᵀ` where
`A' = bilevelCoupledMatrix A Q`. -/
theorem smul_one_le_bilevelCoupledMatrix_mul_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} {qMin : ℝ} (hqMin : 0 < qMin)
    (hQ_low : qMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Q) :
    (qMin ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
      bilevelCoupledMatrix A Q * (bilevelCoupledMatrix A Q)ᵀ := by
  have hQ_symm : Q.IsSymm := isSymm_of_smul_one_le hQ_low
  rw [bilevelCoupledMatrix_mul_transpose, Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]
  · simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg]
    have hAA_nn : 0 ≤ u ⬝ᵥ ((A * Aᵀ) *ᵥ u) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hQ_quad : qMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u) := by
      have hnn : 0 ≤ u ⬝ᵥ ((Q - qMin • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u) := by
        simpa using (Matrix.le_iff.mp hQ_low).dotProduct_mulVec_nonneg u
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hnn; linarith
    have hQQ_eq : u ⬝ᵥ ((Q * Qᵀ) *ᵥ u) = (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm.eq]
    have hcs : (u ⬝ᵥ (Q *ᵥ u)) ^ 2 ≤ (u ⬝ᵥ u) * ((Q *ᵥ u) ⬝ᵥ (Q *ᵥ u)) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (Q *ᵥ u)
    have hQQ_low : qMin ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Q * Qᵀ) *ᵥ u) := by
      rw [hQQ_eq]; rcases eq_or_lt_of_le huu_nn with hu0 | hu_pos
      · rw [← hu0, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      · have hsq := pow_le_pow_left₀ (by positivity) hQ_quad 2
        exact le_of_mul_le_mul_right (by nlinarith : (qMin ^ 2 * (u ⬝ᵥ u)) * (u ⬝ᵥ u) ≤
          ((Q *ᵥ u) ⬝ᵥ (Q *ᵥ u)) * (u ⬝ᵥ u)) hu_pos
    linarith

/-- If `qMin • 1 ≤ Q` with `0 < qMin`, then `bilevelCoupledMatrix A Q * (bilevelCoupledMatrix A Q)ᵀ`
is positive definite and `(bilevelCoupledMatrix A Q).mulVecLin` is surjective. -/
theorem posDef_bilevelCoupledMatrix_mul_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} {qMin : ℝ} (hqMin : 0 < qMin)
    (hQ_low : qMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Q) :
    (bilevelCoupledMatrix A Q * (bilevelCoupledMatrix A Q)ᵀ).PosDef ∧
      Function.Surjective (bilevelCoupledMatrix A Q).mulVecLin := by
  obtain ⟨hpd, -, hsurj, -⟩ := row_le_col_of_pos_le_mul_transpose (sq_pos_of_pos hqMin)
    (smul_one_le_bilevelCoupledMatrix_mul_transpose A hqMin hQ_low)
  exact ⟨hpd, hsurj⟩

end LeaderFollowerGame

/-! ### Derivative-Gain Primal Disturbance Attenuation under Bounded Constraint Noise -/

section NoiseAttenuation

variable {n m : ℕ}

/-- Push-through identity `(1 + kd • (Aᵀ * A))⁻¹ * Aᵀ = Aᵀ * (1 + kd • (A * Aᵀ))⁻¹` for `0 ≤ kd`.
-/
theorem inv_one_add_smul_transpose_mul_mul_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    {kd : ℝ} (hkd : 0 ≤ kd) :
    (1 + kd • (Aᵀ * A))⁻¹ * Aᵀ = Aᵀ * (1 + kd • (A * Aᵀ))⁻¹ := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + kd • (Aᵀ * A)
  let N : Matrix (Fin m) (Fin m) ℝ := 1 + kd • (A * Aᵀ)
  have hM_pd : M.PosDef := Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self A).smul hkd)
  have hN_pd : N.PosDef := Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      (Matrix.posSemidef_conjTranspose_mul_self Aᵀ).smul hkd)
  have hintertwine : M * Aᵀ = Aᵀ * N := by
    dsimp only [M, N]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_assoc]
  calc M⁻¹ * Aᵀ
      = M⁻¹ * ((Aᵀ * N) * N⁻¹) := by
          rw [Matrix.mul_assoc,
            Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det _).mp hN_pd.isUnit),
            Matrix.mul_one]
    _ = (M⁻¹ * M) * Aᵀ * N⁻¹ := by rw [← hintertwine]; simp only [Matrix.mul_assoc]
    _ = Aᵀ * N⁻¹ := by
          rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit),
            Matrix.one_mul]

/-- Pointwise operator-norm attenuation bound: under `0 ≤ kd`, `0 < aMin`, `0 ≤ aMax`, and
`aMin • 1 ≤ A * Aᵀ ≤ aMax • 1`,
`‖((1 + kd • (Aᵀ * A))⁻¹ * Aᵀ).toEuclideanLin w‖ ≤ (Real.sqrt aMax / (1 + kd * aMin)) * ‖w‖`. -/
theorem norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le
    {A : Matrix (Fin m) (Fin n) ℝ} {kd aMin aMax : ℝ}
    (hkd : 0 ≤ kd) (haMin : 0 < aMin) (haMax : 0 ≤ aMax)
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖((1 + kd • (Aᵀ * A))⁻¹ * Aᵀ).toEuclideanLin w‖ ≤
      (Real.sqrt aMax / (1 + kd * aMin)) * ‖w‖ := by
  rw [inv_one_add_smul_transpose_mul_mul_transpose A hkd, toEuclideanLin_mul_apply]
  let N : Matrix (Fin m) (Fin m) ℝ := 1 + kd • (A * Aᵀ)
  set mMin : ℝ := 1 + kd * aMin
  have hmMin : 0 < mMin := by positivity
  have hN_low : mMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ N := by
    rw [Matrix.le_iff]
    refine (?_ : N - mMin • (1 : Matrix (Fin m) (Fin m) ℝ) = kd • (A * Aᵀ - aMin • 1)) ▸
      (Matrix.le_iff.mp hA_low).smul hkd
    dsimp only [N, mMin]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hN_pd : N.PosDef := posDef_of_smul_one_le_local hmMin hN_low
  have hNinv_up : N⁻¹ ≤ mMin⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hinv := (Matrix.PosDef.one.smul hmMin).inv_le_inv hN_low
    let _ : Invertible mMin := invertibleOfNonzero hmMin.ne'
    rwa [Matrix.inv_smul 1 mMin (by simp), invOf_eq_inv, inv_one] at hinv
  have hNinv_sq : N⁻¹ * N⁻¹ ≤ (mMin⁻¹ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    (sq_le_smul_of_posSemidef_le_smul hN_pd.inv.posSemidef hNinv_up).trans
      (by simpa only [smul_smul, sq] using
        smul_le_smul_of_nonneg_left hNinv_up (inv_pos.mpr hmMin).le)
  set u : EuclideanSpace ℝ (Fin m) := N⁻¹.toEuclideanLin w
  have hu_norm : ‖u‖ ≤ mMin⁻¹ * ‖w‖ := by
    refine (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_transpose,
      hN_pd.inv.isHermitian.isSymm.eq, ← toEuclideanLin_mul_apply, real_inner_comm, mul_pow]
    exact inner_toEuclideanLin_le_of_le_smul_one hNinv_sq w
  have hAt_norm : ‖Aᵀ.toEuclideanLin u‖ ≤ Real.sqrt aMax * ‖u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, ← toEuclideanLin_mul_apply,
      mul_pow, Real.sq_sqrt haMax]
    exact inner_toEuclideanLin_le_of_le_smul_one hA_up u
  calc ‖Aᵀ.toEuclideanLin u‖ ≤ Real.sqrt aMax * ‖u‖ := hAt_norm
    _ ≤ Real.sqrt aMax * (mMin⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_left hu_norm (Real.sqrt_nonneg aMax)
    _ = (Real.sqrt aMax / mMin) * ‖w‖ := by rw [div_eq_mul_inv, mul_assoc]

/-- Uniform disturbance attenuation bound under bounded constraint noise `‖w‖ ≤ W`. -/
theorem norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le_of_norm_le
    {A : Matrix (Fin m) (Fin n) ℝ} {kd aMin aMax W : ℝ}
    (hkd : 0 ≤ kd) (haMin : 0 < aMin) (haMax : 0 ≤ aMax)
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ ≤ W) :
    ‖((1 + kd • (Aᵀ * A))⁻¹ * Aᵀ).toEuclideanLin w‖ ≤
      (Real.sqrt aMax / (1 + kd * aMin)) * W :=
  (norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le hkd haMin haMax hA_low hA_up w).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))

/-- As $k_d \to \infty$, `(Real.sqrt aMax / (1 + kd * aMin)) * W` converges to `0` for `0 < aMin`.
-/
theorem tendsto_noise_attenuation_bound_atTop {aMin : ℝ} (haMin : 0 < aMin) (aMax W : ℝ) :
    Tendsto (fun kd : ℝ ↦ (Real.sqrt aMax / (1 + kd * aMin)) * W) atTop (𝓝 0) := by
  have hinv : Tendsto (fun kd : ℝ ↦ (1 + kd * aMin)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const haMin))
  have hmul := (hinv.const_mul (Real.sqrt aMax)).mul_const W
  rw [mul_zero, zero_mul] at hmul; exact hmul.congr fun _ ↦ by rw [div_eq_mul_inv]

/-- Uniform primal disturbance vanishing as $k_d \to \infty$ for any bounded disturbance family
`∀ kd, 0 ≤ kd → ‖w kd‖ ≤ W`. -/
theorem tendsto_inv_one_add_smul_transpose_mul_toEuclideanLin_atTop
    {A : Matrix (Fin m) (Fin n) ℝ} {aMin aMax W : ℝ}
    (haMin : 0 < aMin) (haMax : 0 ≤ aMax)
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ))
    {w : ℝ → EuclideanSpace ℝ (Fin m)} (hw : ∀ kd, 0 ≤ kd → ‖w kd‖ ≤ W) :
    Tendsto (fun kd : ℝ ↦ ((1 + kd • (Aᵀ * A))⁻¹ * Aᵀ).toEuclideanLin (w kd))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_noise_attenuation_bound_atTop haMin aMax W)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with kd hkd
  exact norm_inv_one_add_smul_transpose_mul_toEuclideanLin_le_of_norm_le
    hkd haMin haMax hA_low hA_up (hw kd hkd)

/-- Perturbing an affine constraint `h(x) = A x - b` by noise `w` to `h̃(x) = A x - b + w` shifts
the primal Riemannian saddle-point velocity by
`-(kp • ((1 + kd • (Aᵀ * A))⁻¹ * Aᵀ).toEuclideanLin w)`. -/
theorem riemannianSaddleVectorField_noisy_affine_sub
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b w : EuclideanSpace ℝ (Fin m)) (kp ki kd : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (xi : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) :
    let P : EqConstrainedProblem n m := { f := f, h := fun y ↦ A.toEuclideanLin y - b }
    let P_noisy : EqConstrainedProblem n m := { f := f, h := fun y ↦ A.toEuclideanLin y - b + w }
    (P_noisy.riemannianSaddleVectorField kp ki kd (x, xi)).1 -
        (P.riemannianSaddleVectorField kp ki kd (x, xi)).1 =
      -(kp • ((1 + kd • (Aᵀ * A))⁻¹ * Aᵀ).toEuclideanLin w) := by
  intro P P_noisy
  have hh : DifferentiableAt ℝ P.h x :=
    (A.toEuclideanLin.toContinuousLinearMap.differentiableAt).sub (differentiableAt_const b)
  have hh_noisy : DifferentiableAt ℝ P_noisy.h x := hh.add (differentiableAt_const w)
  have hjac_P : jacobian P.h x = A := jacobian_affine A b x
  have hjac_noisy : jacobian P_noisy.h x = A :=
    (show P_noisy.h = fun y ↦ A.toEuclideanLin y - (b - w) by ext y i; dsimp [P_noisy]; ring) ▸
      jacobian_affine A (b - w) x
  rw [EqConstrainedProblem.riemannianSaddleVectorField_fst,
    EqConstrainedProblem.riemannianSaddleVectorField_fst,
    P_noisy.gradient_augLagrangian_fst kp xi hf hh_noisy,
    P.gradient_augLagrangian_fst kp xi hf hh, pidMetric_def, pidMetric_def, hjac_P, hjac_noisy]
  dsimp only [P, P_noisy]
  have hgrad_sub :
      (gradient f x + Aᵀ.toEuclideanLin xi + kp • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b + w)) -
        (gradient f x + Aᵀ.toEuclideanLin xi + kp • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) =
        kp • Aᵀ.toEuclideanLin w := by rw [map_add, smul_add]; abel
  have hL : ∀ a c : EuclideanSpace ℝ (Fin n),
      -((1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin a) - -((1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin c) =
        -((1 + kd • (Aᵀ * A))⁻¹.toEuclideanLin (a - c)) := fun a c ↦ by rw [map_sub]; abel
  rw [hL, hgrad_sub, map_smul, ← toEuclideanLin_mul_apply]

end NoiseAttenuation

end Papers.arxiv_2604_09252
