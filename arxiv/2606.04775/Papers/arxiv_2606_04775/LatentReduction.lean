module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihoon Hong, Alice Chan, Qiyue Dai, Julian
   Skifstad, Glen Chou, "Activation Steering of Video Generation Models via Reduced-Order Linear
   Optimal Control", arXiv:2606.04775 (v1), https://arxiv.org/abs/2606.04775. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.TimeVaryingLQR
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2606_04775.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Latent Subspace Reduction, Linear Feature Setpoints, and Latent Activation LQR

Formalization of reduced-order latent activation projection geometry, contrastive energy and
Frobenius Jacobian diagnostics, Fréchet chain-rule reduced-order linearization and matrix-free
JVP/VJP identities, minimum-norm Latent Linear Feature Setpoint (LLFS) hyperplane projection, and
finite-horizon Latent Activation LQR (LA-LQR) feedback optimality (`arXiv:2606.04775v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_04775.isRowOrthonormal_transpose_iff`,
  `Papers.arxiv_2606_04775.retainedProjector_mul_self`,
  `Papers.arxiv_2606_04775.nullProjector_mul_self`,
  `Papers.arxiv_2606_04775.orthogonal_decomposition_unique`,
  `Papers.arxiv_2606_04775.norm_toLp_sq_eq_projected_add_nullComponent`,
  `Papers.arxiv_2606_04775.l2_opNorm_le_one`, `Papers.arxiv_2606_04775.l2_opNorm_eq_one`.
- `Papers.arxiv_2606_04775.latentContrastiveMean_eq_mulVec`,
  `Papers.arxiv_2606_04775.unitDirection_latentContrastiveMean_eq_projectedFeatureDirection`,
  `Papers.arxiv_2606_04775.capturedMeanEnergy_eq_one_iff`,
  `Papers.arxiv_2606_04775.capturedMatrixEnergy_le_one`,
  `Papers.arxiv_2606_04775.normalizedFrobeniusDist_triangle`.
- `Papers.arxiv_2606_04775.mulVec_eq_projectedStepMap_add_projectedNullDiscrepancy`,
  `Papers.arxiv_2606_04775.norm_toLp_projectedNullDiscrepancy_le`,
  `Papers.arxiv_2606_04775.linearizedStepCLM`,
  `Papers.arxiv_2606_04775.hasFDerivAt_projectedStepMap`,
  `Papers.arxiv_2606_04775.projectedStateJacobian_transpose_mulVec`,
  `Papers.arxiv_2606_04775.projectedInputJacobian_transpose_mulVec`.
- `Papers.arxiv_2606_04775.featureStrength_llfsTargetState`,
  `Papers.arxiv_2606_04775.norm_toLp_llfsTargetState_sub_le`,
  `Papers.arxiv_2606_04775.norm_toLp_sub_eq_llfsTargetState_iff`,
  `Papers.arxiv_2606_04775.laLqrControl_eq_add_sub_dotProduct_smul`,
  `Papers.arxiv_2606_04775.laLqr_ltvLqrIcoTrackingCost_optimal`,
  `Papers.arxiv_2606_04775.exists_fin3_to_fin2_laLqr_witness`.

## Source correspondence

Compiled `arxiv.tex` (`arXiv:2606.04775v1`):
- `\label{sec:prelim_lqr}`, `\label{eq:lqr_tracking}` (L197--237):
  `ltvLqrTrackingOptimalControl_eq_laLqrControl`, `laLqr_ltvLqrIcoTrackingCost_optimal`.
- `\label{subsec:latentactivationdynamics}`,
  `\label{eq:latentdynamics}` (L356--436): row-orthonormal projectors, orthogonal decomposition,
  captured mean energy, `linearizedStepCLM`, `hasFDerivAt_projectedStepMap`, and JVP/VJP lemmas.
- `\label{subsec:linearfeaturesetpoint}`, `\label{eq:lfs}`
  (L440--459): `latentContrastiveMean_eq_mulVec`, `norm_toLp_unitDirection`, and
  `unitDirection_latentContrastiveMean_eq_projectedFeatureDirection`.
- `\label{subsec:latent_activation_lqr}`, `\label{eq:alqr}` (L461--508):
  minimum-norm hyperplane theorems for `llfsTargetState` and online forms of `laLqrControl`.
- `\label{sec:theory}`, `\label{eq:projected_exact_dynamics}` (L515--590): exact projected step
  decomposition and Lipschitz bounds on `projectedNullDiscrepancy`.
- `\label{sec:results}`, `\label{fig:energy}` (L796--809): `capturedMatrixEnergy_le_one` and
  metric properties of `normalizedFrobeniusDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_04775

open scoped Matrix InnerProductSpace
variable {dAct dLat dCtrl dState α r m n : Type*}

section PrivateHelpers
private lemma norm_toLp_sq_eq_dotProduct [Fintype α] (v : α → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma norm_toLp_pos_of_ne_zero [Fintype α] {v : α → ℝ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr fun h0 ↦ hv ((WithLp.toLp_eq_zero 2).mp h0)

private lemma unitDirection_pos_smul [Fintype α] {c : ℝ} (hc : 0 < c) (v : α → ℝ) :
    unitDirection (c • v) = unitDirection v := by
  have hnorm : ‖WithLp.toLp 2 (c • v)‖ = c * ‖WithLp.toLp 2 v‖ := by
    change ‖c • WithLp.toLp 2 v‖ = c * ‖WithLp.toLp 2 v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hc0 : c ≠ 0 := hc.ne'
  ext i; rw [unitDirection_apply, unitDirection_apply, hnorm, Pi.smul_apply, smul_eq_mul,
    mul_inv_rev]; field_simp

private noncomputable def matrixEuclideanCLM [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }

@[simp] private lemma matrixEuclideanCLM_apply [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : matrixEuclideanCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl
end PrivateHelpers

/-! ### Row-Orthonormal Projections and Orthogonal Activation Decomposition -/

section RowOrthonormalProjections
/-- Transpose bridge between row-orthonormal `Vᵀ` and column-orthonormal bases `Vᵀ V = I`. -/
theorem isRowOrthonormal_transpose_iff [Fintype dAct] [DecidableEq dLat]
    (V : Matrix dAct dLat ℝ) : IsRowOrthonormal Vᵀ ↔ Vᵀ * V = 1 := by
  rw [isRowOrthonormal_iff, Matrix.transpose_transpose]
/-- The retained-subspace projector `Π = Pᵀ P` is symmetric. -/
theorem retainedProjector_transpose [Fintype dLat] (P : Matrix dLat dAct ℝ) :
    (retainedProjector P)ᵀ = retainedProjector P := by
  rw [retainedProjector_def, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Under `IsRowOrthonormal P`, `retainedProjector P` is idempotent (`Π² = Π`). -/
theorem retainedProjector_mul_self [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) :
    retainedProjector P * retainedProjector P = retainedProjector P := by
  rw [retainedProjector_def]
  calc (Pᵀ * P) * (Pᵀ * P) = Pᵀ * (P * Pᵀ) * P := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * (1 : Matrix dLat dLat ℝ) * P := by rw [(isRowOrthonormal_iff P).mp hP]
    _ = Pᵀ * P := by rw [Matrix.mul_one]
/-- The complementary null-space projector `I - Π` is symmetric. -/
theorem nullProjector_transpose [Fintype dLat] [DecidableEq dAct] (P : Matrix dLat dAct ℝ) :
    (nullProjector P)ᵀ = nullProjector P := by
  rw [nullProjector_def, Matrix.transpose_sub, Matrix.transpose_one, retainedProjector_transpose]
/-- Under `IsRowOrthonormal P`, `nullProjector P` is idempotent (`(I - Π)² = I - Π`). -/
theorem nullProjector_mul_self [Fintype dLat] [Fintype dAct] [DecidableEq dLat] [DecidableEq dAct]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) :
    nullProjector P * nullProjector P = nullProjector P := by
  rw [nullProjector_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, retainedProjector_mul_self hP, sub_self, sub_zero]
/-- Projecting after `retainedProjector P` recovers `P` (`P Π = P`) under `IsRowOrthonormal P`. -/
theorem mul_retainedProjector [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) : P * retainedProjector P = P := by
  rw [retainedProjector_def, ← Matrix.mul_assoc, (isRowOrthonormal_iff P).mp hP, Matrix.one_mul]
/-- `P` annihilates `nullProjector P` (`P (I - Π) = 0`) under `IsRowOrthonormal P`. -/
theorem mul_nullProjector [Fintype dLat] [Fintype dAct] [DecidableEq dLat] [DecidableEq dAct]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) : P * nullProjector P = 0 := by
  rw [nullProjector_def, Matrix.mul_sub, Matrix.mul_one, mul_retainedProjector hP, sub_self]
/-- Mutual annihilation `Π (I - Π) = 0` of the retained and null-space projectors. -/
theorem retainedProjector_mul_nullProjector [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    [DecidableEq dAct] {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) :
    retainedProjector P * nullProjector P = 0 := by
  rw [nullProjector_def, Matrix.mul_sub, Matrix.mul_one, retainedProjector_mul_self hP, sub_self]
/-- Every raw activation vector splits as `x = nullComponent P x + retainedComponent P x`. -/
theorem eq_nullComponent_add_retainedComponent [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) : x = nullComponent P x + retainedComponent P x := by
  rw [nullComponent_eq_sub, sub_add_cancel]
/-- The retained component equals the transposed lift `Pᵀ z` of `z = latentActivation P x`. -/
theorem retainedComponent_eq_transpose_mulVec_latentActivation [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) :
    retainedComponent P x = Pᵀ *ᵥ latentActivation P x := by
  rw [retainedComponent_def, latentActivation_eq_mulVec]
/-- Under `IsRowOrthonormal P`, `nullComponent P x` lies in the null space of `P`. -/
theorem mulVec_nullComponent [Fintype dLat] [Fintype dAct] [DecidableEq dLat] [DecidableEq dAct]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) (x : dAct → ℝ) :
    P *ᵥ nullComponent P x = 0 := by
  rw [nullComponent_def, Matrix.mulVec_mulVec, mul_nullProjector hP, Matrix.zero_mulVec]
/-- Under `IsRowOrthonormal P`, `nullComponent P x` and `retainedComponent P x` are orthogonal. -/
theorem nullComponent_dotProduct_retainedComponent [Fintype dLat] [Fintype dAct]
    [DecidableEq dLat] [DecidableEq dAct] {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P)
    (x : dAct → ℝ) : nullComponent P x ⬝ᵥ retainedComponent P x = 0 := by
  rw [retainedComponent_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    mulVec_nullComponent hP, zero_dotProduct]
/-- Uniqueness of `x = n + Pᵀ z` with `P n = 0` under `IsRowOrthonormal P`: necessarily
`z = latentActivation P x` and `n = nullComponent P x`. -/
theorem orthogonal_decomposition_unique [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    [DecidableEq dAct] {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) {x n : dAct → ℝ}
    {z : dLat → ℝ} (hx : x = n + Pᵀ *ᵥ z) (hn : P *ᵥ n = 0) :
    z = latentActivation P x ∧ n = nullComponent P x := by
  have hz : latentActivation P x = z := by
    rw [latentActivation_eq_mulVec, hx, Matrix.mulVec_add, hn, zero_add,
      Matrix.mulVec_mulVec, (isRowOrthonormal_iff P).mp hP, Matrix.one_mulVec]
  exact ⟨hz.symm, by rw [nullComponent_eq_sub,
    retainedComponent_eq_transpose_mulVec_latentActivation, hz, hx, add_sub_cancel_right]⟩
/-- Isometric `ℓ²` lift property: for row-orthonormal `P`, `‖Pᵀ z‖₂ = ‖z‖₂`. -/
theorem norm_toLp_transpose_mulVec [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) (z : dLat → ℝ) :
    ‖WithLp.toLp 2 (Pᵀ *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec, (isRowOrthonormal_iff P).mp hP,
    Matrix.one_mulVec]
/-- Under `IsRowOrthonormal P`, `‖retainedProjector P *ᵥ x‖₂ = ‖P *ᵥ x‖₂`. -/
theorem norm_toLp_retainedProjector_mulVec [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) (x : dAct → ℝ) :
    ‖WithLp.toLp 2 (retainedProjector P *ᵥ x)‖ = ‖WithLp.toLp 2 (P *ᵥ x)‖ := by
  rw [retainedProjector_mulVec, norm_toLp_transpose_mulVec hP]
/-- Pythagorean identity `‖x‖₂² = ‖P x‖₂² + ‖nullComponent P x‖₂²` under `IsRowOrthonormal P`. -/
theorem norm_toLp_sq_eq_projected_add_nullComponent [Fintype dLat] [Fintype dAct]
    [DecidableEq dLat] [DecidableEq dAct] {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P)
    (x : dAct → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 =
      ‖WithLp.toLp 2 (P *ᵥ x)‖ ^ 2 + ‖WithLp.toLp 2 (nullComponent P x)‖ ^ 2 := by
  have hret : ‖WithLp.toLp 2 (retainedComponent P x)‖ ^ 2 = ‖WithLp.toLp 2 (P *ᵥ x)‖ ^ 2 := by
    rw [retainedComponent_eq_mulVec, norm_toLp_retainedProjector_mulVec hP]
  rw [← hret, norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct]
  conv_lhs => rw [eq_nullComponent_add_retainedComponent P x]
  simp only [add_dotProduct, dotProduct_add, nullComponent_dotProduct_retainedComponent hP,
    dotProduct_comm (retainedComponent P x) (nullComponent P x)]; ring
/-- Euclidean non-expansiveness `‖P x‖₂ ≤ ‖x‖₂` of a row-orthonormal projection `P`. -/
theorem norm_toLp_mulVec_le [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) (x : dAct → ℝ) :
    ‖WithLp.toLp 2 (P *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sq_eq_projected_add_nullComponent hP x]
  linarith [sq_nonneg ‖WithLp.toLp 2 (nullComponent P x)‖]

section L2OperatorNorm
open scoped Matrix.Norms.L2Operator
/-- Every row-orthonormal projection matrix has `ℓ²` operator norm bounded by `1`. -/
theorem l2_opNorm_le_one [Fintype dLat] [Fintype dAct] [DecidableEq dLat] [DecidableEq dAct]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) : ‖P‖ ≤ 1 := by
  let T := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P
  rw [Matrix.l2_opNorm_def P]
  exact T.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul]; exact norm_toLp_mulVec_le hP x.ofLp
/-- Every row-orthonormal projection onto a nonempty latent type has `ℓ²` operator norm `1`. -/
theorem l2_opNorm_eq_one [Fintype dLat] [Fintype dAct] [DecidableEq dLat] [DecidableEq dAct]
    [Nonempty dLat] {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) : ‖P‖ = 1 := by
  refine le_antisymm (l2_opNorm_le_one hP) ?_
  let ⟨i₀⟩ := ‹Nonempty dLat›
  let e : EuclideanSpace ℝ dLat := PiLp.single 2 i₀ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let x : EuclideanSpace ℝ dAct := WithLp.toLp 2 (Pᵀ *ᵥ e.ofLp)
  have hx : ‖x‖ = 1 := by
    change ‖WithLp.toLp 2 (Pᵀ *ᵥ e.ofLp)‖ = 1
    rw [norm_toLp_transpose_mulVec hP, WithLp.toLp_ofLp, he]
  let T := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P
  have hTx : T x = e := by
    change WithLp.toLp 2 (P *ᵥ (Pᵀ *ᵥ e.ofLp)) = e
    rw [Matrix.mulVec_mulVec, (isRowOrthonormal_iff P).mp hP, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hle := T.le_opNorm x
  rwa [hTx, he, hx, mul_one, ← Matrix.l2_opNorm_def P] at hle
end L2OperatorNorm
end RowOrthonormalProjections

/-! ### Contrastive Vectors, Subspace Energy, and Normalized Frobenius Metric -/

section ContrastiveAndEnergy

/-- The mean raw contrastive vector equals `(1 / N) Cᵀ 1` for `contrastiveMatrix xPos xNeg`. -/
theorem meanContrastiveVector_eq_contrastiveMatrix_transpose_mulVec {N : ℕ}
    (xPos xNeg : Fin N → dAct → ℝ) :
    (N : ℝ)⁻¹ • ((contrastiveMatrix xPos xNeg)ᵀ *ᵥ fun _ : Fin N ↦ (1 : ℝ)) =
      meanContrastiveVector xPos xNeg := by
  ext j; simp [Matrix.mulVec, dotProduct, meanContrastiveVector_apply, contrastiveMatrix_apply]
/-- Linearity of projection over prompt averaging: `latentContrastiveMean = P *ᵥ μ`. -/
theorem latentContrastiveMean_eq_mulVec [Fintype dAct] {N : ℕ} (P : Matrix dLat dAct ℝ)
    (xPos xNeg : Fin N → dAct → ℝ) :
    latentContrastiveMean P xPos xNeg = P *ᵥ meanContrastiveVector xPos xNeg := by
  rw [latentContrastiveMean_def, meanContrastiveVector_def, Matrix.mulVec_smul]; congr 1; ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.sub_apply, Finset.mul_sum]
  exact Finset.sum_comm
/-- For any nonzero vector `v`, `unitDirection v` has unit Euclidean norm. -/
theorem norm_toLp_unitDirection [Fintype α] {v : α → ℝ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 (unitDirection v)‖ = 1 := by
  have hpos : 0 < ‖WithLp.toLp 2 v‖ := norm_toLp_pos_of_ne_zero hv
  rw [unitDirection_def]; change ‖(‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
/-- When `0 < projectionRetentionFactor P vx`, `projectedFeatureDirection P vx` has norm `1`. -/
theorem norm_toLp_projectedFeatureDirection [Fintype dLat] [Fintype dAct]
    {P : Matrix dLat dAct ℝ} {vx : dAct → ℝ} (hγ : 0 < projectionRetentionFactor P vx) :
    ‖WithLp.toLp 2 (projectedFeatureDirection P vx)‖ = 1 := by
  rw [projectedFeatureDirection_def, projectionRetentionFactor_def, ← unitDirection_def]
  exact norm_toLp_unitDirection fun h0 ↦ by simp [projectionRetentionFactor_def, h0] at hγ
/-- The retention factor of `unitDirection μ` is strictly positive if and only if `P *ᵥ μ ≠ 0`. -/
theorem projectionRetentionFactor_unitDirection_pos_iff [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (μ : dAct → ℝ) :
    0 < projectionRetentionFactor P (unitDirection μ) ↔ P *ᵥ μ ≠ 0 := by
  rw [projectionRetentionFactor_def, unitDirection_def, Matrix.mulVec_smul]
  refine ⟨fun hpos h0 ↦ by simp [h0] at hpos, fun hne ↦ ?_⟩
  have hμ : μ ≠ 0 := fun h0 ↦ hne (by rw [h0, Matrix.mulVec_zero])
  exact norm_toLp_pos_of_ne_zero
    (smul_ne_zero (inv_ne_zero (norm_toLp_pos_of_ne_zero hμ).ne') hne)
/-- For `μ ≠ 0`, `projectionRetentionFactor P (unitDirection μ) = √(capturedMeanEnergy P μ)`. -/
theorem projectionRetentionFactor_eq_sqrt_capturedMeanEnergy [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) {μ : dAct → ℝ} (hμ : μ ≠ 0) :
    projectionRetentionFactor P (unitDirection μ) = Real.sqrt (capturedMeanEnergy P μ) := by
  have hn : 0 < ‖WithLp.toLp 2 μ‖ := norm_toLp_pos_of_ne_zero hμ
  rw [projectionRetentionFactor_def, unitDirection_def, Matrix.mulVec_smul,
    capturedMeanEnergy_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq hn.le, div_eq_inv_mul]
  change ‖(‖WithLp.toLp 2 μ‖)⁻¹ • WithLp.toLp 2 (P *ᵥ μ)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
/-- Consistency between normalizing `latentContrastiveMean` directly and projecting the normalized
raw contrastive mean whenever `0 < projectionRetentionFactor P (unitDirection μ)`. -/
theorem unitDirection_latentContrastiveMean_eq_projectedFeatureDirection [Fintype dLat]
    [Fintype dAct] {N : ℕ} (P : Matrix dLat dAct ℝ) (xPos xNeg : Fin N → dAct → ℝ)
    (hγ : 0 < projectionRetentionFactor P (unitDirection (meanContrastiveVector xPos xNeg))) :
    unitDirection (latentContrastiveMean P xPos xNeg) =
      projectedFeatureDirection P (unitDirection (meanContrastiveVector xPos xNeg)) := by
  have hPμ := (projectionRetentionFactor_unitDirection_pos_iff P _).mp hγ
  have hμ : meanContrastiveVector xPos xNeg ≠ 0 := fun h0 ↦ hPμ (by rw [h0, Matrix.mulVec_zero])
  have hn : 0 < ‖WithLp.toLp 2 (meanContrastiveVector xPos xNeg)‖ := norm_toLp_pos_of_ne_zero hμ
  rw [projectedFeatureDirection_def, projectionRetentionFactor_def, ← unitDirection_def,
    unitDirection_def (meanContrastiveVector _ _), Matrix.mulVec_smul,
    unitDirection_pos_smul (inv_pos.mpr hn), latentContrastiveMean_eq_mulVec]
/-- Captured mean-contrast energy is always nonnegative. -/
theorem capturedMeanEnergy_nonneg [Fintype dLat] [Fintype dAct] (P : Matrix dLat dAct ℝ)
    (μ : dAct → ℝ) : 0 ≤ capturedMeanEnergy P μ := by
  rw [capturedMeanEnergy_def]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- Under `IsRowOrthonormal P` and `μ ≠ 0`, captured mean-contrast energy satisfies `ρ ≤ 1`. -/
theorem capturedMeanEnergy_le_one [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) {μ : dAct → ℝ} (hμ : μ ≠ 0) :
    capturedMeanEnergy P μ ≤ 1 := by
  rw [capturedMeanEnergy_def, div_le_one (sq_pos_of_pos (norm_toLp_pos_of_ne_zero hμ))]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_toLp_mulVec_le hP μ)
/-- For `IsRowOrthonormal P` and `μ ≠ 0`, `capturedMeanEnergy P μ = 1 ↔ nullComponent P μ = 0`. -/
theorem capturedMeanEnergy_eq_one_iff [Fintype dLat] [Fintype dAct] [DecidableEq dLat]
    [DecidableEq dAct] {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P) {μ : dAct → ℝ}
    (hμ : μ ≠ 0) : capturedMeanEnergy P μ = 1 ↔ nullComponent P μ = 0 := by
  have hpos : 0 < ‖WithLp.toLp 2 μ‖ ^ 2 := sq_pos_of_pos (norm_toLp_pos_of_ne_zero hμ)
  rw [capturedMeanEnergy_def, div_eq_one_iff_eq hpos.ne',
    norm_toLp_sq_eq_projected_add_nullComponent hP μ]
  refine ⟨fun heq ↦ ?_, fun hn ↦ by simp [hn]⟩
  exact (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
section MatrixFrobenius
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Captured matrix Frobenius energy is always nonnegative. -/
theorem capturedMatrixEnergy_nonneg [Fintype r] [Fintype dAct] [Fintype dLat]
    (C : Matrix r dAct ℝ) (V : Matrix dAct dLat ℝ) : 0 ≤ capturedMatrixEnergy C V := by
  rw [capturedMatrixEnergy_def]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For column-orthonormal `V` (`Vᵀ V = I`) and `C ≠ 0`, `capturedMatrixEnergy C V ≤ 1`. -/
theorem capturedMatrixEnergy_le_one [Fintype r] [Fintype dAct] [Fintype dLat] [DecidableEq dLat]
    {C : Matrix r dAct ℝ} {V : Matrix dAct dLat ℝ} (hV : Vᵀ * V = 1) (hC : C ≠ 0) :
    capturedMatrixEnergy C V ≤ 1 := by
  have hP : IsRowOrthonormal Vᵀ := (isRowOrthonormal_transpose_iff V).mpr hV
  have hCpos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC)
  rw [capturedMatrixEnergy_def, div_le_one hCpos, frobenius_norm_sq_eq_sum,
    frobenius_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (C * V) i = Vᵀ *ᵥ C i := by
    ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ((C * V) i)),
    ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (C i)), hrow]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_toLp_mulVec_le hP (C i))

/-- Nonnegativity of `normalizedFrobeniusDist`. -/
theorem normalizedFrobeniusDist_nonneg [Fintype m] [Fintype n] {M : ℕ}
    (A : Fin M → Matrix m n ℝ) (i j : Fin M) : 0 ≤ normalizedFrobeniusDist A i j := by
  rw [normalizedFrobeniusDist_def]
  exact div_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k)))

/-- Symmetry of `normalizedFrobeniusDist`. -/
theorem normalizedFrobeniusDist_symm [Fintype m] [Fintype n] {M : ℕ} (A : Fin M → Matrix m n ℝ)
    (i j : Fin M) : normalizedFrobeniusDist A i j = normalizedFrobeniusDist A j i := by
  rw [normalizedFrobeniusDist_def, normalizedFrobeniusDist_def, norm_sub_rev]

/-- Zero self-distance of `normalizedFrobeniusDist`. -/
@[simp, grind =] theorem normalizedFrobeniusDist_self [Fintype m] [Fintype n] {M : ℕ}
    (A : Fin M → Matrix m n ℝ) (i : Fin M) : normalizedFrobeniusDist A i i = 0 := by
  rw [normalizedFrobeniusDist_def, sub_self, norm_zero, zero_div]

/-- Under positive average Frobenius norm, `normalizedFrobeniusDist A i j = 0 ↔ A i = A j`. -/
theorem normalizedFrobeniusDist_eq_zero_iff [Fintype m] [Fintype n] {M : ℕ}
    (A : Fin M → Matrix m n ℝ) (i j : Fin M)
    (hpos : 0 < (M : ℝ)⁻¹ * ∑ k : Fin M, ‖A k‖) :
    normalizedFrobeniusDist A i j = 0 ↔ A i = A j := by
  rw [normalizedFrobeniusDist_def, div_eq_zero_iff, or_iff_left hpos.ne',
    norm_eq_zero, sub_eq_zero]

/-- Triangle inequality for `normalizedFrobeniusDist` under positive average Frobenius norm. -/
theorem normalizedFrobeniusDist_triangle [Fintype m] [Fintype n] {M : ℕ}
    (A : Fin M → Matrix m n ℝ) (i j k : Fin M)
    (hpos : 0 < (M : ℝ)⁻¹ * ∑ r : Fin M, ‖A r‖) :
    normalizedFrobeniusDist A i k ≤
      normalizedFrobeniusDist A i j + normalizedFrobeniusDist A j k := by
  rw [normalizedFrobeniusDist_def, normalizedFrobeniusDist_def, normalizedFrobeniusDist_def,
    ← add_div, div_le_div_iff_of_pos_right hpos]
  simpa only [sub_add_sub_cancel] using norm_add_le (A i - A j) (A j - A k)

end MatrixFrobenius

end ContrastiveAndEnergy

/-! ### Chain-Rule Reduced-Order Jacobians, Matrix-Free JVP/VJP, and Null Discrepancy -/

section ReducedOrderJacobians

/-- Exact decomposition of `PNext *ᵥ f x u` into `projectedStepMap` plus
`projectedNullDiscrepancy`. -/
theorem mulVec_eq_projectedStepMap_add_projectedNullDiscrepancy [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ) (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ))
    (nBar x : dAct → ℝ) (u : dCtrl → ℝ) :
    PNext *ᵥ f x u = projectedStepMap PNext PCurr f nBar (PCurr *ᵥ x) u +
      projectedNullDiscrepancy PNext PCurr f nBar x u := by
  ext i; rw [Pi.add_apply, projectedNullDiscrepancy_apply, add_sub_cancel]
/-- Whenever `nullComponent P x = nBar`, the unmodeled null-space discrepancy vanishes. -/
theorem projectedNullDiscrepancy_eq_zero_of_nullComponent_eq [Fintype dAct] [Fintype dLat]
    [DecidableEq dAct] (PNext P : Matrix dLat dAct ℝ)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) {nBar x : dAct → ℝ} (u : dCtrl → ℝ)
    (hn : nullComponent P x = nBar) : projectedNullDiscrepancy PNext P f nBar x u = 0 := by
  have hx : Pᵀ *ᵥ (P *ᵥ x) + nBar = x := by
    rw [← hn]; ext j; rw [Pi.add_apply, nullComponent_apply, Pi.sub_apply, add_sub_cancel]
  ext i; rw [projectedNullDiscrepancy_apply, projectedStepMap_apply, hx, sub_self, Pi.zero_apply]
/-- On any lifted state `x = Pᵀ z + nBar` with `IsRowOrthonormal P` and `P *ᵥ nBar = 0`, the
unmodeled null-space discrepancy vanishes. -/
theorem projectedNullDiscrepancy_lift_eq_zero [Fintype dAct] [Fintype dLat] [DecidableEq dLat]
    (PNext : Matrix dLat dAct ℝ) {P : Matrix dLat dAct ℝ} (hP : IsRowOrthonormal P)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) {nBar : dAct → ℝ} (hnBar : P *ᵥ nBar = 0)
    (z : dLat → ℝ) (u : dCtrl → ℝ) :
    projectedNullDiscrepancy PNext P f nBar (Pᵀ *ᵥ z + nBar) u = 0 := by
  classical
  refine projectedNullDiscrepancy_eq_zero_of_nullComponent_eq PNext P f u ?_
  exact (orthogonal_decomposition_unique hP (x := Pᵀ *ᵥ z + nBar) (by rw [add_comm]) hnBar).2.symm
/-- Lipschitz bound on `projectedNullDiscrepancy` under `IsRowOrthonormal PNext` and `ℓ²`
Lipschitz raw transition `f`. -/
theorem norm_toLp_projectedNullDiscrepancy_le [Fintype dAct] [Fintype dLat] [DecidableEq dLat]
    [DecidableEq dAct] {PNext : Matrix dLat dAct ℝ} (hPNext : IsRowOrthonormal PNext)
    (P : Matrix dLat dAct ℝ) {f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)} {Kf : NNReal}
    {u : dCtrl → ℝ}
    (hf : LipschitzWith Kf (fun x' : EuclideanSpace ℝ dAct ↦ WithLp.toLp 2 (f x'.ofLp u)))
    (nBar x : dAct → ℝ) :
    ‖WithLp.toLp 2 (projectedNullDiscrepancy PNext P f nBar x u)‖ ≤
      (Kf : ℝ) * ‖WithLp.toLp 2 (nullComponent P x - nBar)‖ := by
  have hsub : projectedNullDiscrepancy PNext P f nBar x u =
      PNext *ᵥ (f x u - f (Pᵀ *ᵥ (P *ᵥ x) + nBar) u) := by
    ext i; rw [projectedNullDiscrepancy_apply, projectedStepMap_apply, ← Pi.sub_apply,
      ← Matrix.mulVec_sub]
  have hdiff : x - (Pᵀ *ᵥ (P *ᵥ x) + nBar) = nullComponent P x - nBar := by
    ext j; simp only [Pi.sub_apply, Pi.add_apply, nullComponent_apply]; ring
  rw [hsub]; refine (norm_toLp_mulVec_le hPNext _).trans ?_
  have hlip := hf.dist_le_mul (WithLp.toLp 2 x) (WithLp.toLp 2 (Pᵀ *ᵥ (P *ᵥ x) + nBar))
  simp only [dist_eq_norm] at hlip
  have hdom : WithLp.toLp 2 x - WithLp.toLp 2 (Pᵀ *ᵥ (P *ᵥ x) + nBar) =
      WithLp.toLp 2 (nullComponent P x - nBar) := by rw [← hdiff]; rfl
  exact hdom ▸ hlip
/-- Continuous linear map `(dx, du) ↦ A dx + B du` on the `ℓ²` state-control product space. -/
noncomputable def linearizedStepCLM [Fintype dState] [Fintype dCtrl]
    (A : Matrix dState dState ℝ) (B : Matrix dState dCtrl ℝ) :
    (EuclideanSpace ℝ dState × EuclideanSpace ℝ dCtrl) →L[ℝ] EuclideanSpace ℝ dState :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 (A *ᵥ p.1.ofLp + B *ᵥ p.2.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add, add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }
/-- Function-coercion characterization of `linearizedStepCLM`. -/
theorem linearizedStepCLM_def [Fintype dState] [Fintype dCtrl] (A : Matrix dState dState ℝ)
    (B : Matrix dState dCtrl ℝ) :
    ⇑(linearizedStepCLM A B) = fun p ↦ WithLp.toLp 2 (A *ᵥ p.1.ofLp + B *ᵥ p.2.ofLp) := by rfl
/-- Pointwise evaluation of `linearizedStepCLM` on a state-control perturbation pair. -/
@[simp, grind =] theorem linearizedStepCLM_apply [Fintype dState] [Fintype dCtrl]
    (A : Matrix dState dState ℝ) (B : Matrix dState dCtrl ℝ)
    (p : EuclideanSpace ℝ dState × EuclideanSpace ℝ dCtrl) :
    linearizedStepCLM A B p = WithLp.toLp 2 (A *ᵥ p.1.ofLp + B *ᵥ p.2.ofLp) := by rfl
/-- Fréchet chain-rule derivation of the reduced-order latent Jacobians: if `f` has Fréchet
derivative `linearizedStepCLM A B` at `(xBar, uBar)` with `xBar = PCurrᵀ *ᵥ zBar + nBar`, then
`projectedStepMap PNext PCurr f nBar` has Fréchet derivative
`linearizedStepCLM (projectedStateJacobian PNext PCurr A) (projectedInputJacobian PNext B)` at
`(zBar, uBar)`. -/
theorem hasFDerivAt_projectedStepMap [Fintype dAct] [Fintype dLat] [Fintype dCtrl]
    (PNext PCurr : Matrix dLat dAct ℝ) (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ))
    (A : Matrix dAct dAct ℝ) (B : Matrix dAct dCtrl ℝ) {xBar nBar : dAct → ℝ}
    {zBar : dLat → ℝ} {uBar : dCtrl → ℝ} (hxBar : xBar = PCurrᵀ *ᵥ zBar + nBar)
    (hf : HasFDerivAt
      (fun p : EuclideanSpace ℝ dAct × EuclideanSpace ℝ dCtrl ↦
        WithLp.toLp 2 (f p.1.ofLp p.2.ofLp))
      (linearizedStepCLM A B) (WithLp.toLp 2 xBar, WithLp.toLp 2 uBar)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ dLat × EuclideanSpace ℝ dCtrl ↦
        WithLp.toLp 2 (projectedStepMap PNext PCurr f nBar q.1.ofLp q.2.ofLp))
      (linearizedStepCLM (projectedStateJacobian PNext PCurr A)
        (projectedInputJacobian PNext B))
      (WithLp.toLp 2 zBar, WithLp.toLp 2 uBar) := by
  let L_out := matrixEuclideanCLM PNext
  let φ_fst : (EuclideanSpace ℝ dLat × EuclideanSpace ℝ dCtrl) →L[ℝ] EuclideanSpace ℝ dAct :=
    (matrixEuclideanCLM PCurrᵀ).comp (ContinuousLinearMap.fst ℝ _ _)
  let φ_snd : (EuclideanSpace ℝ dLat × EuclideanSpace ℝ dCtrl) →L[ℝ] EuclideanSpace ℝ dCtrl :=
    ContinuousLinearMap.snd ℝ _ _
  let φ := fun q : EuclideanSpace ℝ dLat × EuclideanSpace ℝ dCtrl ↦
    (φ_fst q + WithLp.toLp 2 nBar, φ_snd q)
  have hφ : HasFDerivAt φ (φ_fst.prod φ_snd) (WithLp.toLp 2 zBar, WithLp.toLp 2 uBar) :=
    (φ_fst.hasFDerivAt.add_const (WithLp.toLp 2 nBar)).prodMk φ_snd.hasFDerivAt
  have hpt : φ (WithLp.toLp 2 zBar, WithLp.toLp 2 uBar) =
      (WithLp.toLp 2 xBar, WithLp.toLp 2 uBar) := by rw [hxBar]; rfl
  have hcomp := L_out.hasFDerivAt.comp (WithLp.toLp 2 zBar, WithLp.toLp 2 uBar)
    ((hpt ▸ hf).comp (WithLp.toLp 2 zBar, WithLp.toLp 2 uBar) hφ)
  have hclm : L_out.comp ((linearizedStepCLM A B).comp (φ_fst.prod φ_snd)) =
      linearizedStepCLM (projectedStateJacobian PNext PCurr A)
        (projectedInputJacobian PNext B) :=
    ContinuousLinearMap.ext fun q ↦ by
      ext i; simp [L_out, φ_fst, φ_snd, linearizedStepCLM_apply, Matrix.mulVec_add,
        projectedStateJacobian_mulVec, projectedInputJacobian_mulVec]
  rw [hclm] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
    ext i; simp [L_out, φ, φ_fst, φ_snd, projectedStepMap_apply])
/-- Chain-rule reduced-order Jacobian theorem for any continuous linear derivative `f'` matching
`(dx, du) ↦ A dx + B du` pointwise. -/
theorem hasFDerivAt_projectedStepMap_of_apply [Fintype dAct] [Fintype dLat] [Fintype dCtrl]
    (PNext PCurr : Matrix dLat dAct ℝ) (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ))
    (A : Matrix dAct dAct ℝ) (B : Matrix dAct dCtrl ℝ)
    {f' : (EuclideanSpace ℝ dAct × EuclideanSpace ℝ dCtrl) →L[ℝ] EuclideanSpace ℝ dAct}
    {xBar nBar : dAct → ℝ} {zBar : dLat → ℝ} {uBar : dCtrl → ℝ}
    (hxBar : xBar = PCurrᵀ *ᵥ zBar + nBar)
    (hf' : ∀ dx du,
      f' (WithLp.toLp 2 dx, WithLp.toLp 2 du) = WithLp.toLp 2 (A *ᵥ dx + B *ᵥ du))
    (hf : HasFDerivAt
      (fun p : EuclideanSpace ℝ dAct × EuclideanSpace ℝ dCtrl ↦
        WithLp.toLp 2 (f p.1.ofLp p.2.ofLp))
      f' (WithLp.toLp 2 xBar, WithLp.toLp 2 uBar)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ dLat × EuclideanSpace ℝ dCtrl ↦
        WithLp.toLp 2 (projectedStepMap PNext PCurr f nBar q.1.ofLp q.2.ofLp))
      (linearizedStepCLM (projectedStateJacobian PNext PCurr A)
        (projectedInputJacobian PNext B))
      (WithLp.toLp 2 zBar, WithLp.toLp 2 uBar) := by
  have heq : f' = linearizedStepCLM A B := ContinuousLinearMap.ext fun p ↦ by
    simpa [linearizedStepCLM_apply] using hf' p.1.ofLp p.2.ofLp
  exact hasFDerivAt_projectedStepMap PNext PCurr f A B hxBar (heq ▸ hf)
/-- Matrix-free Jacobian-vector product (JVP) identity for `projectedStateJacobian`. -/
theorem projectedStateJacobian_jvp [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ) (A : Matrix dAct dAct ℝ) (dz : dLat → ℝ) :
    projectedStateJacobian PNext PCurr A *ᵥ dz = PNext *ᵥ (A *ᵥ (PCurrᵀ *ᵥ dz)) :=
  projectedStateJacobian_mulVec PNext PCurr A dz
/-- Matrix-free Jacobian-vector product (JVP) identity for `projectedInputJacobian`. -/
theorem projectedInputJacobian_jvp [Fintype dAct] [Fintype dCtrl] (PNext : Matrix dLat dAct ℝ)
    (B : Matrix dAct dCtrl ℝ) (du : dCtrl → ℝ) :
    projectedInputJacobian PNext B *ᵥ du = PNext *ᵥ (B *ᵥ du) :=
  projectedInputJacobian_mulVec PNext B du
/-- Matrix-free vector-Jacobian product (VJP) identity for `projectedStateJacobian`. -/
theorem projectedStateJacobian_transpose_mulVec [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ) (A : Matrix dAct dAct ℝ) (w : dLat → ℝ) :
    (projectedStateJacobian PNext PCurr A)ᵀ *ᵥ w = PCurr *ᵥ (Aᵀ *ᵥ (PNextᵀ *ᵥ w)) := by
  rw [projectedStateJacobian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
/-- Matrix-free vector-Jacobian product (VJP) identity for `projectedInputJacobian`. -/
theorem projectedInputJacobian_transpose_mulVec [Fintype dAct] [Fintype dLat]
    (PNext : Matrix dLat dAct ℝ) (B : Matrix dAct dCtrl ℝ) (w : dLat → ℝ) :
    (projectedInputJacobian PNext B)ᵀ *ᵥ w = Bᵀ *ᵥ (PNextᵀ *ᵥ w) := by
  rw [projectedInputJacobian_def, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
end ReducedOrderJacobians

/-! ### Minimum-Norm LLFS Hyperplane Projection and LA-LQR Riccati Optimality -/

section LlfsAndLaLqr
/-- For unit-norm `vz`, `llfsTargetState betaStar vz z` achieves feature strength `betaStar`. -/
theorem featureStrength_llfsTargetState [Fintype dLat] (betaStar : ℝ) {vz : dLat → ℝ}
    (hvz : ‖WithLp.toLp 2 vz‖ = 1) (z : dLat → ℝ) :
    featureStrength vz (llfsTargetState betaStar vz z) = betaStar := by
  have hdot : vz ⬝ᵥ vz = 1 := by rw [← norm_toLp_sq_eq_dotProduct, hvz, one_pow]
  rw [featureStrength_apply, llfsTargetState_def, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hdot, mul_one, add_sub_cancel]
/-- The LLFS state deviation `z - z'` equals `-(llfsTrackingError betaStar vz z • vz)`. -/
theorem llfsStateDeviation_eq_neg_smul [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) :
    llfsStateDeviation betaStar vz z = -(llfsTrackingError betaStar vz z • vz) := by
  ext i; simp [llfsStateDeviation_apply, llfsTrackingError_eq]
/-- Perturbation `llfsTargetState betaStar vz z - z` along `vz` scaled by `llfsTrackingError`. -/
theorem llfsTargetState_sub_self [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) :
    llfsTargetState betaStar vz z - z = llfsTrackingError betaStar vz z • vz := by
  ext i; simp [llfsTargetState_apply, llfsTrackingError_eq]
/-- For unit-norm `vz`, the distance to `llfsTargetState` equals `|llfsTrackingError|`. -/
theorem norm_toLp_llfsTargetState_sub [Fintype dLat] (betaStar : ℝ) {vz : dLat → ℝ}
    (hvz : ‖WithLp.toLp 2 vz‖ = 1) (z : dLat → ℝ) :
    ‖WithLp.toLp 2 (llfsTargetState betaStar vz z - z)‖ = |llfsTrackingError betaStar vz z| := by
  rw [llfsTargetState_sub_self]; change ‖llfsTrackingError betaStar vz z • WithLp.toLp 2 vz‖ = _
  rw [norm_smul, Real.norm_eq_abs, hvz, mul_one]
/-- Orthogonal Pythagorean identity on `{w | featureStrength vz w = betaStar}` (`‖vz‖₂ = 1`). -/
theorem norm_toLp_sub_sq_eq_of_featureStrength_eq [Fintype dLat] {betaStar : ℝ} {vz w : dLat → ℝ}
    (hvz : ‖WithLp.toLp 2 vz‖ = 1) (hw : featureStrength vz w = betaStar) (z : dLat → ℝ) :
    ‖WithLp.toLp 2 (w - z)‖ ^ 2 =
      ‖WithLp.toLp 2 (w - llfsTargetState betaStar vz z)‖ ^ 2 +
        ‖WithLp.toLp 2 (llfsTargetState betaStar vz z - z)‖ ^ 2 := by
  set z' := llfsTargetState betaStar vz z
  have hz' : featureStrength vz z' = betaStar := featureStrength_llfsTargetState betaStar hvz z
  have horth_vz : (w - z') ⬝ᵥ vz = 0 := by
    rw [dotProduct_comm, dotProduct_sub, ← featureStrength_apply, ← featureStrength_apply,
      hw, hz', sub_self]
  have horth : (w - z') ⬝ᵥ (z' - z) = 0 := by
    rw [llfsTargetState_sub_self, dotProduct_smul, smul_eq_mul, horth_vz, mul_zero]
  have hsplit : w - z = (w - z') + (z' - z) := (sub_add_sub_cancel w z' z).symm
  rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, hsplit,
    add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm (z' - z) (w - z'),
    horth]; ring
/-- Minimum-norm hyperplane optimality of `llfsTargetState` for `featureStrength vz w = β*`. -/
theorem norm_toLp_llfsTargetState_sub_le [Fintype dLat] {betaStar : ℝ} {vz w : dLat → ℝ}
    (hvz : ‖WithLp.toLp 2 vz‖ = 1) (hw : featureStrength vz w = betaStar) (z : dLat → ℝ) :
    ‖WithLp.toLp 2 (llfsTargetState betaStar vz z - z)‖ ≤ ‖WithLp.toLp 2 (w - z)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sub_sq_eq_of_featureStrength_eq hvz hw z]
  linarith [sq_nonneg ‖WithLp.toLp 2 (w - llfsTargetState betaStar vz z)‖]
/-- Strict uniqueness of the minimum-norm LLFS target for `featureStrength vz w = betaStar`. -/
theorem norm_toLp_sub_eq_llfsTargetState_iff [Fintype dLat] {betaStar : ℝ} {vz w : dLat → ℝ}
    (hvz : ‖WithLp.toLp 2 vz‖ = 1) (hw : featureStrength vz w = betaStar) (z : dLat → ℝ) :
    ‖WithLp.toLp 2 (w - z)‖ = ‖WithLp.toLp 2 (llfsTargetState betaStar vz z - z)‖ ↔
      w = llfsTargetState betaStar vz z := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : ‖WithLp.toLp 2 (w - z)‖ ^ 2 =
      ‖WithLp.toLp 2 (llfsTargetState betaStar vz z - z)‖ ^ 2 := by rw [heq]
  rw [norm_toLp_sub_sq_eq_of_featureStrength_eq hvz hw z] at hsq
  exact sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith))))
/-- Equivalent rank-one tracking-error form `ū + α (K v^z)` of `laLqrControl`. -/
theorem laLqrControl_eq_add_trackingError_smul [Fintype dLat] (uBar : dCtrl → ℝ)
    (K : Matrix dCtrl dLat ℝ) (betaStar : ℝ) (vz z : dLat → ℝ) :
    laLqrControl uBar K betaStar vz z = uBar + llfsTrackingError betaStar vz z • (K *ᵥ vz) := by
  rw [laLqrControl_def, llfsStateDeviation_eq_neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul,
    sub_neg_eq_add]
/-- Expanded online feedback form `ū + (β^* - v^z ⬝ᵥ z) • (K *ᵥ v^z)` of `laLqrControl`. -/
theorem laLqrControl_eq_add_sub_dotProduct_smul [Fintype dLat] (uBar : dCtrl → ℝ)
    (K : Matrix dCtrl dLat ℝ) (betaStar : ℝ) (vz z : dLat → ℝ) :
    laLqrControl uBar K betaStar vz z = uBar + (betaStar - vz ⬝ᵥ z) • (K *ᵥ vz) := by
  rw [laLqrControl_eq_add_trackingError_smul, llfsTrackingError_eq]
/-- Zero-nominal specialization `laLqrControl 0 K β* vz z = (β* - v^z ⬝ᵥ z) • (K *ᵥ v^z)`. -/
theorem laLqrControl_zero_uBar [Fintype dLat] (K : Matrix dCtrl dLat ℝ) (betaStar : ℝ)
    (vz z : dLat → ℝ) : laLqrControl 0 K betaStar vz z = (betaStar - vz ⬝ᵥ z) • (K *ᵥ vz) := by
  rw [laLqrControl_eq_add_sub_dotProduct_smul, zero_add]
/-- When `uBar = 0`, `‖laLqrControl 0 K betaStar vz z‖₂ = |β^* - v^z ⬝ᵥ z| * ‖K *ᵥ v^z‖₂`. -/
theorem norm_toLp_laLqrControl_zero_uBar [Fintype dLat] [Fintype dCtrl] (K : Matrix dCtrl dLat ℝ)
    (betaStar : ℝ) (vz z : dLat → ℝ) :
    ‖WithLp.toLp 2 (laLqrControl 0 K betaStar vz z)‖ =
      |betaStar - vz ⬝ᵥ z| * ‖WithLp.toLp 2 (K *ᵥ vz)‖ := by
  rw [laLqrControl_zero_uBar]; change ‖(betaStar - vz ⬝ᵥ z) • WithLp.toLp 2 (K *ᵥ vz)‖ = _
  rw [norm_smul, Real.norm_eq_abs]
/-- At any horizon step `s < H` where `zBar s = llfsTargetState betaStar vz z_s` for the optimal
tracking state `z_s`, `Matrix.ltvLqrTrackingOptimalControl` evaluates to `laLqrControl`. -/
theorem ltvLqrTrackingOptimalControl_eq_laLqrControl [Fintype dLat] [Fintype dCtrl]
    [DecidableEq dCtrl] (Atilde : ℕ → Matrix dLat dLat ℝ) (Btilde : ℕ → Matrix dLat dCtrl ℝ)
    (Q : ℕ → Matrix dLat dLat ℝ) (R : ℕ → Matrix dCtrl dCtrl ℝ) (QH : Matrix dLat dLat ℝ) (H : ℕ)
    (z₀ : dLat → ℝ) (zBar : ℕ → dLat → ℝ) (uBar : ℕ → dCtrl → ℝ) (betaStar : ℝ) (vz : dLat → ℝ)
    {s : ℕ} (hs : s < H)
    (href : zBar s = llfsTargetState betaStar vz
      (Matrix.ltvTrajectory Atilde Btilde z₀
        (Matrix.ltvLqrTrackingOptimalControl Atilde Btilde Q R QH H z₀ zBar uBar) s)) :
    Matrix.ltvLqrTrackingOptimalControl Atilde Btilde Q R QH H z₀ zBar uBar s =
      laLqrControl (uBar s) (Matrix.ltvLqrGain Atilde Btilde Q R QH H s) betaStar vz
        (Matrix.ltvTrajectory Atilde Btilde z₀
          (Matrix.ltvLqrTrackingOptimalControl Atilde Btilde Q R QH H z₀ zBar uBar) s) := by
  rw [Matrix.ltvLqrTrackingOptimalControl_of_lt Atilde Btilde Q R QH H z₀ zBar uBar hs,
    ← Matrix.ltvTrajectory_ltvLqrTrackingOptimalControl Atilde Btilde Q R QH H z₀ zBar uBar s,
    href, laLqrControl_def, llfsStateDeviation_def]
/-- Finite-horizon LTV LQR optimality and uniqueness for reduced-order LA-LQR steering over
`Matrix.ltvLqrIcoTrackingCost`, evaluating at any LLFS step `s < H` to `laLqrControl`. -/
theorem laLqr_ltvLqrIcoTrackingCost_optimal [Fintype dLat] [Fintype dCtrl] [DecidableEq dCtrl]
    (Atilde : ℕ → Matrix dLat dLat ℝ) (Btilde : ℕ → Matrix dLat dCtrl ℝ)
    {Q : ℕ → Matrix dLat dLat ℝ} {R : ℕ → Matrix dCtrl dCtrl ℝ} {QH : Matrix dLat dLat ℝ}
    {H : ℕ} (hQ : ∀ k ∈ Finset.Ico 1 H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef)
    (hQH : QH.PosSemidef) (z₀ : dLat → ℝ) {zBar : ℕ → dLat → ℝ} {uBar : ℕ → dCtrl → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = Atilde k *ᵥ zBar k + Btilde k *ᵥ uBar k) :
    let uStar := Matrix.ltvLqrTrackingOptimalControl Atilde Btilde Q R QH H z₀ zBar uBar
    (∀ u : ℕ → dCtrl → ℝ,
      Matrix.ltvLqrIcoTrackingCost Atilde Btilde Q R QH H z₀ zBar uBar uStar ≤
        Matrix.ltvLqrIcoTrackingCost Atilde Btilde Q R QH H z₀ zBar uBar u) ∧
    (∀ u : ℕ → dCtrl → ℝ,
      Matrix.ltvLqrIcoTrackingCost Atilde Btilde Q R QH H z₀ zBar uBar u =
        Matrix.ltvLqrIcoTrackingCost Atilde Btilde Q R QH H z₀ zBar uBar uStar ↔
          ∀ k < H, u k = uStar k) ∧
    (∀ s < H, ∀ (betaStar : ℝ) (vz : dLat → ℝ),
      zBar s = llfsTargetState betaStar vz (Matrix.ltvTrajectory Atilde Btilde z₀ uStar s) →
        uStar s = laLqrControl (uBar s) (Matrix.ltvLqrGain Atilde Btilde Q R QH H s)
          betaStar vz (Matrix.ltvTrajectory Atilde Btilde z₀ uStar s)) :=
  ⟨Matrix.ltvLqrIcoTrackingCost_ltvLqrTrackingOptimalControl_le Atilde Btilde hQ hR hQH z₀ hzBar,
    Matrix.ltvLqrIcoTrackingCost_eq_optimal_iff Atilde Btilde hQ hR hQH z₀ hzBar,
    fun _ hs betaStar vz href ↦
      ltvLqrTrackingOptimalControl_eq_laLqrControl Atilde Btilde Q R QH H z₀ zBar uBar
        betaStar vz hs href⟩
/-- Non-degenerate `Fin 3 → Fin 2` witness jointly instantiating row-orthonormal projection with
`0 < ρ < 1`, unit latent feature direction, and time-varying LA-LQR with `uStar 0 ≠ 0`. -/
theorem exists_fin3_to_fin2_laLqr_witness :
    ∃ (P : Matrix (Fin 2) (Fin 3) ℝ) (μ : Fin 3 → ℝ)
      (Atilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (Btilde : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
      (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (QH : Matrix (Fin 2) (Fin 2) ℝ) (z₀ vz : Fin 2 → ℝ),
      IsRowOrthonormal P ∧ 0 < capturedMeanEnergy P μ ∧ capturedMeanEnergy P μ < 1 ∧
      ‖WithLp.toLp 2 vz‖ = 1 ∧ (∀ k ∈ Finset.Ico 1 2, (Q k).PosSemidef) ∧
      (∀ k < 2, (R k).PosDef) ∧ QH.PosSemidef ∧
      Matrix.ltvLqrTrackingOptimalControl Atilde Btilde Q R QH 2 z₀ 0 0 0 =
        laLqrControl 0 (Matrix.ltvLqrGain Atilde Btilde Q R QH 2 0) 0 vz z₀ ∧
      Matrix.ltvLqrTrackingOptimalControl Atilde Btilde Q R QH 2 z₀ 0 0 0 ≠ 0 := by
  let P : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let μ : Fin 3 → ℝ := ![1, 0, 1]
  let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Atilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then 1 else 0
  let Btilde : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ B₀
  let z₀ : Fin 2 → ℝ := ![1, 0]
  have hρ : capturedMeanEnergy P μ = 1 / 2 := by
    have hPμ : P *ᵥ μ = ![1, 0] := by
      ext i; fin_cases i <;> simp [P, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hnPμ : ‖WithLp.toLp 2 (P *ᵥ μ)‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_dotProduct, hPμ]; simp [dotProduct, Fin.sum_univ_two]
    have hnμ : ‖WithLp.toLp 2 μ‖ ^ 2 = 2 := by
      rw [norm_toLp_sq_eq_dotProduct]; simp [μ, dotProduct, Fin.sum_univ_three]; norm_num
    rw [capturedMeanEnergy_def, hnPμ, hnμ]
  refine ⟨P, μ, Atilde, Btilde, fun _ ↦ 1, fun _ ↦ 1, 1, z₀, z₀, ?_, by linarith, by linarith,
    ?_, fun _ _ ↦ Matrix.PosDef.one.posSemidef, fun _ _ ↦ Matrix.PosDef.one,
    Matrix.PosDef.one.posSemidef, ?_, ?_⟩
  · rw [isRowOrthonormal_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  · have hvz_sq : ‖WithLp.toLp 2 z₀‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_dotProduct]; simp [z₀, dotProduct, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 z₀)]
  · refine ltvLqrTrackingOptimalControl_eq_laLqrControl Atilde Btilde (fun _ ↦ 1) (fun _ ↦ 1)
      1 2 z₀ 0 0 0 z₀ (by decide) ?_
    rw [Matrix.ltvTrajectory_zero]
    ext i; fin_cases i <;> simp [llfsTargetState_apply, z₀, dotProduct, Fin.sum_univ_two]
  · rw [Matrix.ltvLqrTrackingOptimalControl_of_lt Atilde Btilde (fun _ ↦ 1) (fun _ ↦ 1) 1 2 z₀
      0 0 (by decide), Matrix.ltvLqrTrackingOptimalTrajectory_zero]
    simp only [Pi.zero_apply, sub_zero, zero_sub, ne_eq, neg_eq_zero]; intro hK0
    have hP1 : Matrix.ltvRiccatiValue Atilde Btilde (fun _ ↦ 1) (fun _ ↦ 1) 1 2 1 = 1 := by
      rw [Matrix.ltvRiccatiValue_lt Atilde Btilde (fun _ ↦ 1) (fun _ ↦ 1) 1 (by decide),
        Matrix.ltvRiccatiValue_self Atilde Btilde (fun _ ↦ 1) (fun _ ↦ 1) 1 le_rfl,
        Matrix.riccatiStep_def]; simp [Atilde]
    have hS : IsUnit (Matrix.lqrControlHessian B₀ 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
      (Matrix.posDef_lqrControlHessian B₀ Matrix.PosDef.one Matrix.PosDef.one.posSemidef).isUnit
    have hmul := congrArg (Matrix.lqrControlHessian B₀ 1 1 *ᵥ ·) hK0
    rw [Matrix.ltvLqrGain_def, hP1, Matrix.mulVec_mulVec,
      Matrix.lqrControlHessian_mul_lqrGain (Atilde 0) B₀ hS, Matrix.mulVec_zero] at hmul
    have hval := congr_fun hmul 0
    simp [Atilde, B₀, z₀, Matrix.mulVec, dotProduct] at hval

end LlfsAndLaLqr

end Papers.arxiv_2606_04775
