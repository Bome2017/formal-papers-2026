module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomaan A. Kherani, Urbashi Mitra,
   "MaxModShift: Model Privacy via Designed Shifts", arXiv:2608.09328 (v1),
   https://arxiv.org/abs/2608.09328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2608_09328.SystemModel

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# MaxModShift Optimization, Closed-Form Shift Designs, and Power Scaling

This module formalizes the MaxModShift optimization problems, the spectral norm of the rank-one
shift operator at Fisher Information Matrix singularity, the closed-form per-round maximizing and
minimizing shift designs, their radial Jacobian orthogonality, the zero-shift angle condition, the
strong convexity of the empirical linear regression mean-square error objective, and the average
transmission power comparison against additive isotropic Gaussian noise injection.

## Main declarations

* `Papers.arxiv_2608_09328.shiftLinearOp`,
  `Papers.arxiv_2608_09328.norm_shiftLinearOp_sq_eq_max`,
  `Papers.arxiv_2608_09328.shiftLinearOp_eq_zero_of_dim_one`: continuous linear shift operator
  `S_k(n)` and exact spectral-norm identity `‖S_k(n)‖² = max 1 (‖u‖² ‖γ‖²)` for `d ≥ 2` at the
  singular-FIM hyperplane `⟪γ, u⟫_ℝ = -1` (together with `S_k(n) = 0` at `d = 1`).
* `Papers.arxiv_2608_09328.maxModShiftObjective`, `Papers.arxiv_2608_09328.IsFeasibleP`,
  `Papers.arxiv_2608_09328.IsFeasibleP1`,
  `Papers.arxiv_2608_09328.power_constraint_of_isFeasibleP1`,
  `Papers.arxiv_2608_09328.alphaPrime`,
  `Papers.arxiv_2608_09328.nonempty_isFeasibleP1_iff`: multi-round MaxModShift trajectory
  objective, feasibility predicates for problems `𝒫` and `𝒫₁`, power-constraint relaxation, and
  sharp feasibility threshold `1 ≤ α'`.
* `Papers.arxiv_2608_09328.chiScalar`, `Papers.arxiv_2608_09328.gammaMax`,
  `Papers.arxiv_2608_09328.gammaMin`,
  `Papers.arxiv_2608_09328.inner_le_gammaMax_and_gammaMin_le`,
  `Papers.arxiv_2608_09328.inner_eq_gammaMax_iff`,
  `Papers.arxiv_2608_09328.inner_eq_gammaMin_iff`,
  `Papers.arxiv_2608_09328.maxModShiftObjective_le_max_allMax_allMin`: closed-form unique
  optimizers for the per-round problems `𝒫_{k,n}^{max}` and `𝒫_{k,n}^{min}`, and global separation
  of `𝒫₁` into all-`gammaMax` versus all-`gammaMin`.
* `Papers.arxiv_2608_09328.vecMul_jacobianMatrix_gammaMax_eq_zero`,
  `Papers.arxiv_2608_09328.vecMul_jacobianMatrix_gammaMin_eq_zero`,
  `Papers.arxiv_2608_09328.isFeasibleP_gammaMax`,
  `Papers.arxiv_2608_09328.isFeasibleP_gammaMin`: radial Jacobian orthogonality
  `δᵀ ∇ h(δ) = 0` and full `𝒫`-feasibility of both closed-form designs.
* `Papers.arxiv_2608_09328.gammaMax_or_gammaMin_shift_eq_zero_iff`,
  `Papers.arxiv_2608_09328.gammaMax_and_gammaMin_shift_ne_zero`: exact angle condition for zero
  scalar shift and power-budget tuning away from the zero-shift locus.
* `Papers.arxiv_2608_09328.localLinearRegressionLoss`,
  `Papers.arxiv_2608_09328.globalLinearRegressionLoss`,
  `Papers.arxiv_2608_09328.strongConvexOn_localLinearRegressionLoss`,
  `Papers.arxiv_2608_09328.strongConvexOn_globalLinearRegressionLoss`: exact gradients, quadratic
  Taylor remainder, and uniform `μ`-strong convexity of empirical linear regression risk.
* `Papers.arxiv_2608_09328.isotropicGaussianNoise`, `Papers.arxiv_2608_09328.powerAvg`,
  `Papers.arxiv_2608_09328.powerAvg_le_of_isFeasibleP`,
  `Papers.arxiv_2608_09328.gaussianNoisePowerRatio_ge_geom`,
  `Papers.arxiv_2608_09328.gaussianNoise_powerAvg_ge`: uniform `P_avg ≤ α` bound for MaxModShift
  versus inverse-decay power growth for additive isotropic Gaussian noise.

## Source correspondence

* `main.tex` (`arXiv:2608.09328v1`):
  - `\label{maxmod}` (Section V, `\label{c1}`–`\label{c5}`): `maxModShiftObjective`, `IsFeasibleP`,
    `IsFeasibleP1`, `norm_shiftLinearOp_sq_eq_max`, `power_constraint_of_isFeasibleP1`,
    `isFeasibleP_of_isFeasibleP1`, `maxModShiftObjective_le_max_allMax_allMin`.
  - `\label{obj1}`, `\label{opt}` (Proposition 3, lines 265–311): `chiScalar`,
    `gammaMax`, `gammaMin`, `isFeasibleP1_gammaMax`, `isFeasibleP1_gammaMin`,
    `inner_le_gammaMax_and_gammaMin_le`, `inner_eq_gammaMax_iff`, `inner_eq_gammaMin_iff`,
    `vecMul_jacobianMatrix_gammaMax_eq_zero`, `vecMul_jacobianMatrix_gammaMin_eq_zero`,
    `isFeasibleP_gammaMax`, `isFeasibleP_gammaMin`, `gammaMax_or_gammaMin_shift_eq_zero_iff`,
    `gammaMax_and_gammaMin_shift_ne_zero`.
  - `\label{results}` (Section VI, lines 314–350): `localLinearRegressionLoss`,
    `sampleGramMatrix`, `globalLinearRegressionLoss`, `strongConvexOn_localLinearRegressionLoss`,
    `strongConvexOn_globalLinearRegressionLoss`, `isotropicGaussianNoise`,
    `integral_norm_add_sq_isotropicGaussianNoise`, `powerAvg`, `powerAvg_le_of_isFeasibleP`,
    `gaussianNoisePowerRatio_ge_geom`, `gaussianNoise_powerAvg_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2608_09328

/-! ### Section V: Spectral Norm of the Shift Operator and Power Constraint Relaxation -/

section SpectralAndRelaxation

/-- Continuous linear shift operator `S_k(n) : ℝ^d →L[ℝ] ℝ^d` given by `x ↦ x + ⟪γ, x⟫_ℝ u`. -/
def shiftLinearOp {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin (shiftMatrix u γ)).toContinuousLinearMap

/-- Definitional formula for `shiftLinearOp`. -/
theorem shiftLinearOp_def {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) :
    shiftLinearOp u γ = (Matrix.toEuclideanLin (shiftMatrix u γ)).toContinuousLinearMap := rfl

/-- Applying `shiftLinearOp u γ` to `x` yields `shiftedDiff u γ x = x + ⟪γ, x⟫_ℝ • u`. -/
@[simp, grind =]
theorem shiftLinearOp_apply {d : ℕ} (u γ x : EuclideanSpace ℝ (Fin d)) :
    shiftLinearOp u γ x = shiftedDiff u γ x := by
  simp [shiftLinearOp_def]

/-- Orthogonal-projection squared-norm contraction `‖orthProjCompl u x‖² ≤ ‖x‖²` for all `u, x`. -/
theorem norm_sq_orthProjCompl_le {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    ‖orthProjCompl u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [orthProjCompl_def, hu]
  · rw [norm_sq_orthProjCompl hu]
    linarith [div_nonneg (sq_nonneg ⟪x, u⟫_ℝ) (sq_nonneg ‖u‖)]

/-- Orthogonal decomposition `‖u‖² ‖γ‖² = 1 + ‖u‖² ‖orthProjCompl u γ‖²` at the singular-FIM
hyperplane `⟪γ, u⟫_ℝ = -1`. -/
theorem mul_norm_sq_eq_one_add_of_inner_eq_neg_one {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) :
    ‖u‖ ^ 2 * ‖γ‖ ^ 2 = 1 + ‖u‖ ^ 2 * ‖orthProjCompl u γ‖ ^ 2 := by
  have hu : u ≠ 0 := by rintro rfl; simp at hγu
  have hlag := mul_norm_sq_orthProjCompl hu γ
  rw [hγu] at hlag; linarith

/-- At the singular-FIM hyperplane `⟪γ, u⟫_ℝ = -1`, Cauchy–Schwarz forces `1 ≤ ‖u‖² ‖γ‖²`. -/
theorem one_le_mul_norm_sq_of_inner_eq_neg_one {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) :
    1 ≤ ‖u‖ ^ 2 * ‖γ‖ ^ 2 := by
  rw [mul_norm_sq_eq_one_add_of_inner_eq_neg_one hγu]
  linarith [mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖orthProjCompl u γ‖)]

/-- Consequently `max 1 (‖u‖² ‖γ‖²) = ‖u‖² ‖γ‖²` whenever `⟪γ, u⟫_ℝ = -1`. -/
theorem max_one_mul_norm_sq_of_inner_eq_neg_one {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) :
    max 1 (‖u‖ ^ 2 * ‖γ‖ ^ 2) = ‖u‖ ^ 2 * ‖γ‖ ^ 2 :=
  max_eq_right (one_le_mul_norm_sq_of_inner_eq_neg_one hγu)

/-- Pointwise squared-norm bound `‖shiftedDiff u γ x‖² ≤ (‖u‖² ‖γ‖²) ‖x‖²` at `⟪γ, u⟫_ℝ = -1`
in arbitrary dimension `d : ℕ`. -/
theorem norm_sq_shiftedDiff_le_of_inner_eq_neg_one {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖shiftedDiff u γ x‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖γ‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_shiftedDiff_of_inner_eq_neg_one hγu, mul_norm_sq_eq_one_add_of_inner_eq_neg_one hγu]
  have hcs : ⟪orthProjCompl u γ, orthProjCompl u x⟫_ℝ ^ 2 ≤
      ‖orthProjCompl u γ‖ ^ 2 * ‖orthProjCompl u x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (orthProjCompl u γ) (orthProjCompl u x)) 2
    rwa [sq_abs, mul_pow] at hsq
  have h1 : ‖orthProjCompl u x‖ ^ 2 + ⟪orthProjCompl u γ, orthProjCompl u x⟫_ℝ ^ 2 * ‖u‖ ^ 2 ≤
      (1 + ‖u‖ ^ 2 * ‖orthProjCompl u γ‖ ^ 2) * ‖orthProjCompl u x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u‖]
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_sq_orthProjCompl_le u x) (by positivity))

/-- Operator-norm upper bound `‖shiftLinearOp u γ‖² ≤ ‖u‖² ‖γ‖²` at `⟪γ, u⟫_ℝ = -1` for every
dimension `d : ℕ`. -/
theorem norm_shiftLinearOp_sq_le {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) :
    ‖shiftLinearOp u γ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖γ‖ ^ 2 := by
  have hnorm_le : ‖shiftLinearOp u γ‖ ≤ ‖u‖ * ‖γ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsq := norm_sq_shiftedDiff_le_of_inner_eq_neg_one hγu x
    rw [← shiftLinearOp_apply,
      show ‖u‖ ^ 2 * ‖γ‖ ^ 2 * ‖x‖ ^ 2 = (‖u‖ * ‖γ‖ * ‖x‖) ^ 2 by ring] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  have hsq := mul_self_le_mul_self (norm_nonneg _) hnorm_le
  nlinarith

private lemma exists_ne_zero_inner_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), w ≠ 0 ∧ ⟪w, u⟫_ℝ = 0 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  by_cases hu0 : u i0 = 0
  · refine ⟨EuclideanSpace.single i0 1, fun h ↦ ?_, by simp [EuclideanSpace.inner_single_left, hu0]⟩
    have hval : (EuclideanSpace.single i0 (1 : ℝ)) i0 = 0 := by rw [h]; simp
    simp at hval
  · refine ⟨u i1 • EuclideanSpace.single i0 1 - u i0 • EuclideanSpace.single i1 1, fun h ↦ ?_, ?_⟩
    · have hval : (u i1 • EuclideanSpace.single i0 (1 : ℝ) -
          u i0 • EuclideanSpace.single i1 (1 : ℝ)) i1 = 0 := by rw [h]; simp
      exact hu0 (by simpa [h01.symm] using hval)
    · simp [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]; ring

/-- In dimension `d = 1`, when `⟪γ, u⟫_ℝ = -1`, `shiftLinearOp u γ = 0` whereas
`max 1 (‖u‖² ‖γ‖²) = 1`. -/
theorem shiftLinearOp_eq_zero_of_dim_one {u γ : EuclideanSpace ℝ (Fin 1)}
    (hγu : ⟪γ, u⟫_ℝ = -1) :
    shiftLinearOp u γ = 0 := by
  ext x i; fin_cases i
  have hgu : γ 0 * u 0 = -1 := by simpa [PiLp.inner_apply, Fintype.sum_unique, mul_comm] using hγu
  simp only [shiftLinearOp_apply, shiftedDiff_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    zero_apply, PiLp.zero_apply, PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply,
    conj_trivial]
  calc x 0 + x 0 * γ 0 * u 0 = x 0 * (1 + γ 0 * u 0) := by ring
    _ = 0 := by rw [hgu]; ring

/-- Exact largest-singular-value squared identity
`‖shiftLinearOp u γ‖² = max 1 (‖u‖² ‖γ‖²)` when `2 ≤ d` and `⟪γ, u⟫_ℝ = -1`. -/
theorem norm_shiftLinearOp_sq_eq_max {d : ℕ} (hd : 2 ≤ d) {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) :
    ‖shiftLinearOp u γ‖ ^ 2 = max 1 (‖u‖ ^ 2 * ‖γ‖ ^ 2) := by
  rw [max_one_mul_norm_sq_of_inner_eq_neg_one hγu]
  refine le_antisymm (norm_shiftLinearOp_sq_le hγu) ?_
  have hu : u ≠ 0 := by rintro rfl; simp at hγu
  by_cases hγperp : orthProjCompl u γ = 0
  · have hprod : ‖u‖ ^ 2 * ‖γ‖ ^ 2 = 1 := by
      rw [mul_norm_sq_eq_one_add_of_inner_eq_neg_one hγu, hγperp, norm_zero]; ring
    rw [hprod]
    obtain ⟨w, hw0, hwu⟩ := exists_ne_zero_inner_eq_zero hd u
    have hsw : shiftLinearOp u γ w = w := by
      rw [shiftLinearOp_apply, shiftedDiff_eq_orthProjCompl_add hγu w, hγperp, inner_zero_left,
        zero_smul, add_zero, orthProjCompl_def, hwu, zero_div, zero_smul, sub_zero]
    have hle := ContinuousLinearMap.le_opNorm (shiftLinearOp u γ) w
    rw [hsw] at hle
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h1 : 1 ≤ ‖shiftLinearOp u γ‖ := by nlinarith
    nlinarith
  · set v := orthProjCompl u γ
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hγperp
    have hvu : ⟪v, u⟫_ℝ = 0 := inner_orthProjCompl_self hu γ
    have hvproj : orthProjCompl u v = v := by simp [orthProjCompl_def, hvu]
    have hnorm_sq : ‖shiftLinearOp u γ v‖ ^ 2 = (‖u‖ ^ 2 * ‖γ‖ ^ 2) * ‖v‖ ^ 2 := by
      rw [shiftLinearOp_apply, norm_sq_shiftedDiff_of_inner_eq_neg_one hγu v, hvproj,
        real_inner_self_eq_norm_sq, mul_norm_sq_eq_one_add_of_inner_eq_neg_one hγu]; ring
    have hop : ‖shiftLinearOp u γ v‖ ^ 2 ≤ ‖shiftLinearOp u γ‖ ^ 2 * ‖v‖ ^ 2 := by
      have hle := ContinuousLinearMap.le_opNorm (shiftLinearOp u γ) v
      have hsq := mul_self_le_mul_self (norm_nonneg _) hle
      nlinarith
    rw [hnorm_sq] at hop
    exact le_of_mul_le_mul_right hop (sq_pos_of_pos hvpos)

/-- Companion form `‖shiftLinearOp u γ‖² = ‖u‖² ‖γ‖²` when `2 ≤ d` and `⟪γ, u⟫_ℝ = -1`. -/
theorem norm_shiftLinearOp_sq_eq_mul_norm_sq {d : ℕ} (hd : 2 ≤ d)
    {u γ : EuclideanSpace ℝ (Fin d)} (hγu : ⟪γ, u⟫_ℝ = -1) :
    ‖shiftLinearOp u γ‖ ^ 2 = ‖u‖ ^ 2 * ‖γ‖ ^ 2 := by
  rw [norm_shiftLinearOp_sq_eq_max hd hγu, max_one_mul_norm_sq_of_inner_eq_neg_one hγu]

/-- Multi-round cumulative squared model-shift objective
`(1 / m²) (∑_k ∑_{n=0}^{N-1} m_k ⟪h_{k,n}(δ_k(n)), δ_k(n)⟫_ℝ)² ‖u‖²` for MaxModShift. -/
def maxModShiftObjective {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (totalSamples m : ℝ) ^ 2) *
    (∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪H k n (δ k n), δ k n⟫_ℝ) ^ 2 * ‖u‖ ^ 2

/-- Definitional formula for `maxModShiftObjective`. -/
theorem maxModShiftObjective_def {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) :
    maxModShiftObjective m u N H δ =
      (1 / (totalSamples m : ℝ) ^ 2) *
        (∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪H k n (δ k n), δ k n⟫_ℝ) ^ 2 * ‖u‖ ^ 2 := rfl

/-- Exact identification of `maxModShiftObjective` with the squared Euclidean distance between Eve's
and Bob's expected model trajectories after `N` communication rounds. -/
theorem maxModShiftObjective_eq_norm_sq_trajectory_diff {K d : ℕ} (m : Fin K → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    maxModShiftObjective m u N H δ =
      ‖eveExpectedTrajectory m u (fun k n ↦ H k n (δ k n)) δ w₀ N -
        bobExpectedTrajectory m δ w₀ N‖ ^ 2 :=
  (norm_sq_eveExpectedTrajectory_sub_bobExpectedTrajectory m u
    (fun k n ↦ H k n (δ k n)) δ w₀ N).symm

/-- Per-round feasibility predicate for the original shift-design problem `𝒫`: singular FIM
(`⟪h δ, u⟫_ℝ = -1`), radial Jacobian orthogonality (`δᵀ ∇ h(δ) = 0`), and total uplink plus
secret-channel transmission power bound `‖S_k(n) δ‖² + ⟪h δ, δ⟫_ℝ² ≤ α ‖δ‖²`. -/
def IsFeasibleP {d : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ⟪h δ, u⟫_ℝ = -1 ∧
    Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0 ∧
    ‖shiftedDiff u (h δ) δ‖ ^ 2 + ⟪h δ, δ⟫_ℝ ^ 2 ≤ α * ‖δ‖ ^ 2

/-- Definitional formula for `IsFeasibleP`. -/
theorem isFeasibleP_def {d : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) :
    IsFeasibleP α u h δ =
      (⟪h δ, u⟫_ℝ = -1 ∧
        Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0 ∧
        ‖shiftedDiff u (h δ) δ‖ ^ 2 + ⟪h δ, δ⟫_ℝ ^ 2 ≤ α * ‖δ‖ ^ 2) := rfl

@[simp, grind =]
theorem isFeasibleP_iff {d : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) :
    IsFeasibleP α u h δ ↔
      ⟪h δ, u⟫_ℝ = -1 ∧
        Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0 ∧
        ‖shiftedDiff u (h δ) δ‖ ^ 2 + ⟪h δ, δ⟫_ℝ ^ 2 ≤ α * ‖δ‖ ^ 2 := Iff.rfl

/-- Per-round feasibility predicate for the relaxed shift-design problem `𝒫₁`: singular FIM
(`⟪γ, u⟫_ℝ = -1`) and fixed shift-vector norm `‖γ‖² = α / (1 + ‖u‖²)`. -/
def IsFeasibleP1 {d : ℕ} (α : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ⟪γ, u⟫_ℝ = -1 ∧ ‖γ‖ ^ 2 = α / (1 + ‖u‖ ^ 2)

/-- Definitional formula for `IsFeasibleP1`. -/
theorem isFeasibleP1_def {d : ℕ} (α : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) :
    IsFeasibleP1 α u γ = (⟪γ, u⟫_ℝ = -1 ∧ ‖γ‖ ^ 2 = α / (1 + ‖u‖ ^ 2)) := rfl

@[simp, grind =]
theorem isFeasibleP1_iff {d : ℕ} (α : ℝ) (u γ : EuclideanSpace ℝ (Fin d)) :
    IsFeasibleP1 α u γ ↔ ⟪γ, u⟫_ℝ = -1 ∧ ‖γ‖ ^ 2 = α / (1 + ‖u‖ ^ 2) := Iff.rfl

/-- Power-relaxation inequality chain: when `⟪γ, u⟫_ℝ = -1`, for every update difference `δ`,
`‖shiftedDiff u γ δ‖² + ⟪γ, δ⟫_ℝ² ≤ ‖shiftLinearOp u γ‖² ‖δ‖² + (‖γ‖ ‖δ‖)²`
`≤ ‖γ‖² ‖δ‖² (‖u‖² + 1)`. -/
theorem power_bound_chain_of_inner_eq_neg_one {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) (δ : EuclideanSpace ℝ (Fin d)) :
    ‖shiftedDiff u γ δ‖ ^ 2 + ⟪γ, δ⟫_ℝ ^ 2 ≤
        ‖shiftLinearOp u γ‖ ^ 2 * ‖δ‖ ^ 2 + (‖γ‖ * ‖δ‖) ^ 2 ∧
      ‖shiftLinearOp u γ‖ ^ 2 * ‖δ‖ ^ 2 + (‖γ‖ * ‖δ‖) ^ 2 ≤
        ‖γ‖ ^ 2 * ‖δ‖ ^ 2 * (‖u‖ ^ 2 + 1) := by
  constructor
  · have hop : ‖shiftedDiff u γ δ‖ ^ 2 ≤ ‖shiftLinearOp u γ‖ ^ 2 * ‖δ‖ ^ 2 := by
      rw [← shiftLinearOp_apply]
      have hle := ContinuousLinearMap.le_opNorm (shiftLinearOp u γ) δ
      have hsq := mul_self_le_mul_self (norm_nonneg _) hle
      nlinarith
    have hcs : ⟪γ, δ⟫_ℝ ^ 2 ≤ (‖γ‖ * ‖δ‖) ^ 2 := by
      have hsq := mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm γ δ)
      simpa only [sq, abs_mul_abs_self] using hsq
    linarith
  · have hmul := mul_le_mul_of_nonneg_right (norm_shiftLinearOp_sq_le hγu) (sq_nonneg ‖δ‖)
    nlinarith

/-- Every `γ` satisfying `IsFeasibleP1 α u γ` satisfies the per-round transmission power constraint
`‖shiftedDiff u γ δ‖² + ⟪γ, δ⟫_ℝ² ≤ α ‖δ‖²` for all `δ`. -/
theorem power_constraint_of_isFeasibleP1 {d : ℕ} {α : ℝ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hfeas : IsFeasibleP1 α u γ) (δ : EuclideanSpace ℝ (Fin d)) :
    ‖shiftedDiff u γ δ‖ ^ 2 + ⟪γ, δ⟫_ℝ ^ 2 ≤ α * ‖δ‖ ^ 2 := by
  have hchain := power_bound_chain_of_inner_eq_neg_one hfeas.1 δ
  have hpos : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hrhs : ‖γ‖ ^ 2 * ‖δ‖ ^ 2 * (‖u‖ ^ 2 + 1) = α * ‖δ‖ ^ 2 := by
    rw [hfeas.2]; field_simp [hpos]; ring
  exact (hchain.1.trans hchain.2).trans_eq hrhs

/-- Any map `h` satisfying `IsFeasibleP1 α u (h δ)` and the radial Jacobian condition
`δᵀ ∇ h(δ) = 0` automatically satisfies `IsFeasibleP α u h δ`. -/
theorem isFeasibleP_of_isFeasibleP1 {d : ℕ} {α : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hfeas : IsFeasibleP1 α u (h δ))
    (hpde : Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0) :
    IsFeasibleP α u h δ :=
  ⟨hfeas.1, hpde, power_constraint_of_isFeasibleP1 hfeas δ⟩

/-- Effective rescaled power parameter `α' = α ‖u‖² / (1 + ‖u‖²)`. -/
def alphaPrime {d : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * (‖u‖ ^ 2 / (1 + ‖u‖ ^ 2))

/-- Definitional formula for `alphaPrime`. -/
theorem alphaPrime_def {d : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    alphaPrime α u = α * (‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)) := rfl

/-- Strict monotonicity of `α ↦ alphaPrime α u` whenever `u ≠ 0`. -/
theorem strictMono_alphaPrime {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    StrictMono (fun α ↦ alphaPrime α u) := fun _ _ hlt ↦
  mul_lt_mul_of_pos_right hlt (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) (by positivity))

/-- Identity `‖u‖² ‖γ‖² = alphaPrime α u` whenever `‖γ‖² = α / (1 + ‖u‖²)`. -/
theorem mul_norm_sq_eq_alphaPrime {d : ℕ} {α : ℝ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hnorm : ‖γ‖ ^ 2 = α / (1 + ‖u‖ ^ 2)) :
    ‖u‖ ^ 2 * ‖γ‖ ^ 2 = alphaPrime α u := by
  rw [hnorm, alphaPrime_def]; ring

/-- Necessary condition `1 ≤ alphaPrime α u` (and `1 < α` since `‖u‖² / (1 + ‖u‖²) < 1`) whenever
`IsFeasibleP1 α u γ` holds. -/
theorem one_le_alphaPrime_of_isFeasibleP1 {d : ℕ} {α : ℝ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hfeas : IsFeasibleP1 α u γ) : 1 ≤ alphaPrime α u := by
  rw [← mul_norm_sq_eq_alphaPrime hfeas.2]
  exact one_le_mul_norm_sq_of_inner_eq_neg_one hfeas.1

/-- Whenever `IsFeasibleP1 α u γ` holds, `1 < α`. -/
theorem one_lt_alpha_of_isFeasibleP1 {d : ℕ} {α : ℝ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hfeas : IsFeasibleP1 α u γ) : 1 < α := by
  have hge := one_le_alphaPrime_of_isFeasibleP1 hfeas
  rw [alphaPrime_def] at hge
  have hden : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hmul : 1 + ‖u‖ ^ 2 ≤ α * ‖u‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hge hden.le
    rwa [one_mul, mul_assoc, div_mul_cancel₀ _ hden.ne'] at h
  have hu : u ≠ 0 := by rintro rfl; simp [IsFeasibleP1] at hfeas
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hu)]

/-- Necessary and sufficient condition for nonemptiness of `{γ | IsFeasibleP1 α u γ}` in dimension
`2 ≤ d` when `u ≠ 0`: there exists a feasible `γ` if and only if `1 ≤ alphaPrime α u`. -/
theorem nonempty_isFeasibleP1_iff {d : ℕ} (hd : 2 ≤ d) {α : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) :
    (∃ γ, IsFeasibleP1 α u γ) ↔ 1 ≤ alphaPrime α u := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ one_le_alphaPrime_of_isFeasibleP1 hγ, fun hα ↦ ?_⟩
  obtain ⟨w, hw0, hwu⟩ := exists_ne_zero_inner_eq_zero hd u
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  let c : ℝ := √((alphaPrime α u - 1) / (‖u‖ ^ 2 * ‖w‖ ^ 2))
  refine ⟨-(1 / ‖u‖ ^ 2) • u + c • w, ?_, ?_⟩
  · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hwu]
    field_simp [hu2.ne']; ring
  · have horth : ⟪-(1 / ‖u‖ ^ 2) • u, c • w⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, real_inner_comm w u, hwu]; simp
    have hpyth : ‖-(1 / ‖u‖ ^ 2) • u + c • w‖ ^ 2 =
        ‖-(1 / ‖u‖ ^ 2) • u‖ ^ 2 + ‖c • w‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have ht1 : ‖-(1 / ‖u‖ ^ 2) • u‖ ^ 2 = 1 / ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hu2.ne']
    have hc_nn : 0 ≤ (alphaPrime α u - 1) / (‖u‖ ^ 2 * ‖w‖ ^ 2) :=
      div_nonneg (sub_nonneg.mpr hα) (by positivity)
    have ht2 : ‖c • w‖ ^ 2 = (alphaPrime α u - 1) / ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hc_nn]
      field_simp [hu2.ne', hw2.ne']
    have hden : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hpyth, ht1, ht2, alphaPrime_def]; field_simp [hu2.ne', hden]; ring

end SpectralAndRelaxation

/-! ### Section V: Closed-Form MaxModShift Optimizers, PDE Satisfaction, and Zero-Shift Angle -/

section ClosedFormOptimizers

/-- Scaling factor `χ_k(n) = √((α' - 1) / (‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²))` of the closed-form
MaxModShift solutions. -/
def chiScalar {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √((alphaPrime α u - 1) / (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2))

/-- Definitional formula for `chiScalar`. -/
theorem chiScalar_def {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) :
    chiScalar α u δ = √((alphaPrime α u - 1) / (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2)) :=
  rfl

/-- Closed-form maximizer `γ_k^{max}(n) = χ δ - ((1 + ⟪δ, u⟫_ℝ χ) / ‖u‖²) u` of the per-round
shift-maximization problem `𝒫_{k,n}^{max}`. -/
def gammaMax {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  chiScalar α u δ • δ - ((1 + ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2) • u

/-- Definitional formula for `gammaMax`. -/
theorem gammaMax_def {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) :
    gammaMax α u δ =
      chiScalar α u δ • δ - ((1 + ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2) • u :=
  rfl

/-- Closed-form minimizer `γ_k^{min}(n) = -χ δ - ((1 - ⟪δ, u⟫_ℝ χ) / ‖u‖²) u` of the per-round
shift-minimization problem `𝒫_{k,n}^{min}`. -/
def gammaMin {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(chiScalar α u δ) • δ - ((1 - ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2) • u

/-- Definitional formula for `gammaMin`. -/
theorem gammaMin_def {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) :
    gammaMin α u δ =
      -(chiScalar α u δ) • δ - ((1 - ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2) • u :=
  rfl

/-- Orthogonal decomposition `gammaMax α u δ = -(1 / ‖u‖²) u + χ orthProjCompl u δ`. -/
theorem gammaMax_eq_orthProjCompl {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) :
    gammaMax α u δ = -(1 / ‖u‖ ^ 2) • u + chiScalar α u δ • orthProjCompl u δ := by
  rw [gammaMax_def, orthProjCompl_def, smul_sub, smul_smul]
  have hcoef : (1 + ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2 =
      1 / ‖u‖ ^ 2 + chiScalar α u δ * (⟪δ, u⟫_ℝ / ‖u‖ ^ 2) := by
    ring
  rw [hcoef, add_smul, neg_smul]
  abel

/-- Orthogonal decomposition `gammaMin α u δ = -(1 / ‖u‖²) u - χ orthProjCompl u δ`. -/
theorem gammaMin_eq_orthProjCompl {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) :
    gammaMin α u δ = -(1 / ‖u‖ ^ 2) • u - chiScalar α u δ • orthProjCompl u δ := by
  rw [gammaMin_def, orthProjCompl_def, smul_sub, smul_smul, neg_smul]
  have hcoef : (1 - ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2 =
      1 / ‖u‖ ^ 2 - chiScalar α u δ * (⟪δ, u⟫_ℝ / ‖u‖ ^ 2) := by
    ring
  rw [hcoef, sub_smul, neg_smul]
  abel

/-- Cauchy–Schwarz nonnegativity `0 ≤ ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²`. -/
theorem cauchySchwarzGap_nonneg {d : ℕ} (u δ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2 := by
  have h := abs_real_inner_le_norm δ u
  have hsq : |⟪δ, u⟫_ℝ| ^ 2 ≤ (‖δ‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hsq
  linarith

/-- Characterization of strict Cauchy–Schwarz positivity:
`0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ² ↔ u ≠ 0 ∧ orthProjCompl u δ ≠ 0`. -/
theorem cauchySchwarzGap_pos_iff {d : ℕ} {u δ : EuclideanSpace ℝ (Fin d)} :
    0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2 ↔ u ≠ 0 ∧ orthProjCompl u δ ≠ 0 := by
  by_cases hu : u = 0
  · subst hu
    simp
  · rw [← mul_norm_sq_orthProjCompl hu δ]
    have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    constructor
    · intro hpos
      refine ⟨hu, fun h0 ↦ ?_⟩
      rw [h0, norm_zero] at hpos
      norm_num at hpos
    · rintro ⟨_, h0⟩
      exact mul_pos hu2 (sq_pos_of_pos (norm_pos_iff.mpr h0))

/-- Equivalence between strict Cauchy–Schwarz positivity `0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²` and real
linear independence of `u` and `δ`. -/
theorem cauchySchwarzGap_pos_iff_linearIndependent {d : ℕ} {u δ : EuclideanSpace ℝ (Fin d)} :
    0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2 ↔ LinearIndependent ℝ ![u, δ] := by
  rw [cauchySchwarzGap_pos_iff, LinearIndependent.pair_iff]
  constructor
  · rintro ⟨hu, hperp⟩ a b hab
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right hu, rfl⟩
    · exfalso
      have hδ : δ = -(a / b) • u := by
        have h1 : b • δ = (-a) • u := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hab
        have h2 := congrArg ((b⁻¹ : ℝ) • ·) h1
        simpa [smul_smul, inv_mul_cancel₀ hb, div_eq_inv_mul, neg_mul] using h2
      apply hperp
      rw [hδ, orthProjCompl_def, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hu2, sub_self]
  · intro hli
    refine ⟨?_, ?_⟩
    · intro hu0
      subst hu0
      exact absurd (hli 1 0 (by simp)).1 one_ne_zero
    · intro hperp
      have hrel : -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) • u + (1 : ℝ) • δ = 0 := by
        rw [one_smul, neg_smul]
        calc
          -((⟪δ, u⟫_ℝ / ‖u‖ ^ 2) • u) + δ = orthProjCompl u δ := by
            rw [orthProjCompl_def]; abel
          _ = 0 := hperp
      exact one_ne_zero (hli _ 1 hrel).2

/-- Nonnegativity of `chiScalar α u δ` for all parameters. -/
theorem chiScalar_nonneg {d : ℕ} (α : ℝ) (u δ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ chiScalar α u δ :=
  Real.sqrt_nonneg _

/-- Strict positivity of `chiScalar α u δ` when `0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²` and
`1 < alphaPrime α u`. -/
theorem chiScalar_pos {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 < alphaPrime α u) :
    0 < chiScalar α u δ :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hα) hgap)

/-- At the boundary `alphaPrime α u = 1`, `chiScalar α u δ = 0` for all `δ`, so both `gammaMax`
and `gammaMin` collapse to the constant vector `-(1 / ‖u‖²) • u`. -/
theorem chiScalar_eq_zero_of_alphaPrime_eq_one {d : ℕ} {α : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hα : alphaPrime α u = 1) (δ : EuclideanSpace ℝ (Fin d)) :
    chiScalar α u δ = 0 := by
  simp [chiScalar_def, hα]

/-- Squared-`chiScalar` identity `χ² (‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²) = α' - 1` when
`0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²` and `1 ≤ alphaPrime α u`. -/
theorem sq_chiScalar_mul_gap {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    chiScalar α u δ ^ 2 * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) = alphaPrime α u - 1 := by
  have hnn : 0 ≤ (alphaPrime α u - 1) / (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) :=
    div_nonneg (sub_nonneg.mpr hα) hgap.le
  rw [chiScalar_def, Real.sq_sqrt hnn, div_mul_cancel₀ _ hgap.ne']

/-- Orthogonal-component norm identity `χ² ‖orthProjCompl u δ‖² = (α' - 1) / ‖u‖²` when
`0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²` and `1 ≤ alphaPrime α u`. -/
theorem sq_chiScalar_mul_norm_sq_orthProjCompl {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    chiScalar α u δ ^ 2 * ‖orthProjCompl u δ‖ ^ 2 = (alphaPrime α u - 1) / ‖u‖ ^ 2 := by
  have hu := (cauchySchwarzGap_pos_iff.mp hgap).1
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hmul : ‖u‖ ^ 2 * (chiScalar α u δ ^ 2 * ‖orthProjCompl u δ‖ ^ 2) = alphaPrime α u - 1 := by
    calc ‖u‖ ^ 2 * (chiScalar α u δ ^ 2 * ‖orthProjCompl u δ‖ ^ 2) =
          chiScalar α u δ ^ 2 * (‖u‖ ^ 2 * ‖orthProjCompl u δ‖ ^ 2) := by ring
      _ = chiScalar α u δ ^ 2 * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) := by
          rw [mul_norm_sq_orthProjCompl hu δ]
      _ = alphaPrime α u - 1 := sq_chiScalar_mul_gap hgap hα
  exact eq_div_of_mul_eq hu2 (by linarith)

/-- Singular-FIM constraint `⟪gammaMax α u δ, u⟫_ℝ = -1` whenever `u ≠ 0`. -/
theorem inner_gammaMax_self {d : ℕ} (α : ℝ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (δ : EuclideanSpace ℝ (Fin d)) :
    ⟪gammaMax α u δ, u⟫_ℝ = -1 := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [gammaMax_eq_orthProjCompl, inner_add_left, inner_smul_left, inner_smul_left,
    inner_orthProjCompl_self hu, mul_zero, add_zero, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  field_simp [hu2]

/-- Singular-FIM constraint `⟪gammaMin α u δ, u⟫_ℝ = -1` whenever `u ≠ 0`. -/
theorem inner_gammaMin_self {d : ℕ} (α : ℝ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (δ : EuclideanSpace ℝ (Fin d)) :
    ⟪gammaMin α u δ, u⟫_ℝ = -1 := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [gammaMin_eq_orthProjCompl, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_orthProjCompl_self hu, mul_zero, sub_zero, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  field_simp [hu2]

private lemma norm_sq_orth_shift_aux {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖-(1 / ‖u‖ ^ 2) • u + (s * chiScalar α u δ) • orthProjCompl u δ‖ ^ 2 = α / (1 + ‖u‖ ^ 2) := by
  have hu := (cauchySchwarzGap_pos_iff.mp hgap).1
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have horth : ⟪-(1 / ‖u‖ ^ 2) • u, (s * chiScalar α u δ) • orthProjCompl u δ⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_self_orthProjCompl hu]; simp
  have hpyth : ‖-(1 / ‖u‖ ^ 2) • u + (s * chiScalar α u δ) • orthProjCompl u δ‖ ^ 2 =
      ‖-(1 / ‖u‖ ^ 2) • u‖ ^ 2 + ‖(s * chiScalar α u δ) • orthProjCompl u δ‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have ht1 : ‖-(1 / ‖u‖ ^ 2) • u‖ ^ 2 = 1 / ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hu2]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht2 : ‖(s * chiScalar α u δ) • orthProjCompl u δ‖ ^ 2 = (alphaPrime α u - 1) / ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, hs2, one_mul]
    exact sq_chiScalar_mul_norm_sq_orthProjCompl hgap hα
  have hden : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [hpyth, ht1, ht2, alphaPrime_def]
  field_simp [hu2, hden]; ring

/-- Exact norm constraint `‖gammaMax α u δ‖² = α / (1 + ‖u‖²)` under non-collinearity and
`1 ≤ alphaPrime α u`. -/
theorem norm_gammaMax_sq {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    ‖gammaMax α u δ‖ ^ 2 = α / (1 + ‖u‖ ^ 2) := by
  simpa [gammaMax_eq_orthProjCompl] using norm_sq_orth_shift_aux hgap hα 1 (Or.inl rfl)

/-- Exact norm constraint `‖gammaMin α u δ‖² = α / (1 + ‖u‖²)` under non-collinearity and
`1 ≤ alphaPrime α u`. -/
theorem norm_gammaMin_sq {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    ‖gammaMin α u δ‖ ^ 2 = α / (1 + ‖u‖ ^ 2) := by
  simpa [gammaMin_eq_orthProjCompl, sub_eq_add_neg, neg_smul] using
    norm_sq_orth_shift_aux hgap hα (-1) (Or.inr rfl)

/-- `gammaMax α u δ` satisfies `IsFeasibleP1 α u` whenever `0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²` and
`1 ≤ alphaPrime α u`. -/
theorem isFeasibleP1_gammaMax {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    IsFeasibleP1 α u (gammaMax α u δ) :=
  ⟨inner_gammaMax_self α (cauchySchwarzGap_pos_iff.mp hgap).1 δ, norm_gammaMax_sq hgap hα⟩

/-- `gammaMin α u δ` satisfies `IsFeasibleP1 α u` whenever `0 < ‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²` and
`1 ≤ alphaPrime α u`. -/
theorem isFeasibleP1_gammaMin {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    IsFeasibleP1 α u (gammaMin α u δ) :=
  ⟨inner_gammaMin_self α (cauchySchwarzGap_pos_iff.mp hgap).1 δ, norm_gammaMin_sq hgap hα⟩

private lemma inner_orthProjCompl_right {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (δ : EuclideanSpace ℝ (Fin d)) :
    ⟪orthProjCompl u δ, δ⟫_ℝ = ‖orthProjCompl u δ‖ ^ 2 := by
  have h1 : ⟪orthProjCompl u δ, orthProjCompl u δ⟫_ℝ = ⟪orthProjCompl u δ, δ⟫_ℝ := by
    calc ⟪orthProjCompl u δ, orthProjCompl u δ⟫_ℝ =
          ⟪orthProjCompl u δ, δ - (⟪δ, u⟫_ℝ / ‖u‖ ^ 2) • u⟫_ℝ := by rw [orthProjCompl_def]
      _ = ⟪orthProjCompl u δ, δ⟫_ℝ := by
          rw [inner_sub_right, inner_smul_right, inner_orthProjCompl_self hu, mul_zero, sub_zero]
  rw [← h1, real_inner_self_eq_norm_sq]

/-- Closed-form maximum scalar shift
`⟪gammaMax α u δ, δ⟫_ℝ = -⟪δ, u⟫_ℝ / ‖u‖² + χ ‖orthProjCompl u δ‖²` for `u ≠ 0`. -/
theorem inner_gammaMax_self_right {d : ℕ} (α : ℝ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (δ : EuclideanSpace ℝ (Fin d)) :
    ⟪gammaMax α u δ, δ⟫_ℝ =
      -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) + chiScalar α u δ * ‖orthProjCompl u δ‖ ^ 2 := by
  rw [gammaMax_eq_orthProjCompl, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm u δ, inner_orthProjCompl_right hu δ]
  ring

/-- Closed-form minimum scalar shift
`⟪gammaMin α u δ, δ⟫_ℝ = -⟪δ, u⟫_ℝ / ‖u‖² - χ ‖orthProjCompl u δ‖²` for `u ≠ 0`. -/
theorem inner_gammaMin_self_right {d : ℕ} (α : ℝ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (δ : EuclideanSpace ℝ (Fin d)) :
    ⟪gammaMin α u δ, δ⟫_ℝ =
      -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) - chiScalar α u δ * ‖orthProjCompl u δ‖ ^ 2 := by
  rw [gammaMin_eq_orthProjCompl, inner_sub_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm u δ, inner_orthProjCompl_right hu δ]
  ring

/-- Radical closed-form value of `⟪gammaMax α u δ, δ⟫_ℝ`:
`-(⟪δ, u⟫_ℝ / ‖u‖²) + √((α' - 1) (‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²)) / ‖u‖²`. -/
theorem inner_gammaMax_eq_sqrt {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    ⟪gammaMax α u δ, δ⟫_ℝ =
      -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) +
        √((alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2)) / ‖u‖ ^ 2 := by
  have hu := (cauchySchwarzGap_pos_iff.mp hgap).1
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [inner_gammaMax_self_right α hu δ]
  congr 1
  refine (sq_eq_sq₀ (mul_nonneg (chiScalar_nonneg α u δ) (sq_nonneg _))
    (div_nonneg (Real.sqrt_nonneg _) hu2.le)).mp ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hα) hgap.le)]
  calc chiScalar α u δ ^ 2 * (‖orthProjCompl u δ‖ ^ 2) ^ 2 =
        (chiScalar α u δ ^ 2 * ‖orthProjCompl u δ‖ ^ 2) * ‖orthProjCompl u δ‖ ^ 2 := by ring
    _ = ((alphaPrime α u - 1) / ‖u‖ ^ 2) * ‖orthProjCompl u δ‖ ^ 2 := by
        rw [sq_chiScalar_mul_norm_sq_orthProjCompl hgap hα]
    _ = (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖orthProjCompl u δ‖ ^ 2) / (‖u‖ ^ 2) ^ 2 := by
        field_simp [hu2.ne']
    _ = (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) / (‖u‖ ^ 2) ^ 2 := by
        rw [mul_norm_sq_orthProjCompl hu δ]

/-- Radical closed-form value of `⟪gammaMin α u δ, δ⟫_ℝ`:
`-(⟪δ, u⟫_ℝ / ‖u‖²) - √((α' - 1) (‖u‖² ‖δ‖² - ⟪δ, u⟫_ℝ²)) / ‖u‖²`. -/
theorem inner_gammaMin_eq_sqrt {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    ⟪gammaMin α u δ, δ⟫_ℝ =
      -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) -
        √((alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2)) / ‖u‖ ^ 2 := by
  have hu := (cauchySchwarzGap_pos_iff.mp hgap).1
  have hmax := inner_gammaMax_eq_sqrt hgap hα
  rw [inner_gammaMax_self_right α hu δ] at hmax
  rw [inner_gammaMin_self_right α hu δ]
  linarith

/-- Global optimality of `gammaMax α u δ` and `gammaMin α u δ`: for every `γ` satisfying
`⟪γ, u⟫_ℝ = -1` and `‖γ‖² ≤ α / (1 + ‖u‖²)` (in particular every `IsFeasibleP1 α u γ`),
`⟪gammaMin α u δ, δ⟫_ℝ ≤ ⟪γ, δ⟫_ℝ ≤ ⟪gammaMax α u δ, δ⟫_ℝ`. -/
theorem inner_le_gammaMax_and_gammaMin_le {d : ℕ} {α : ℝ} {u δ γ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hγu : ⟪γ, u⟫_ℝ = -1)
    (hγnorm : ‖γ‖ ^ 2 ≤ α / (1 + ‖u‖ ^ 2)) :
    ⟪gammaMin α u δ, δ⟫_ℝ ≤ ⟪γ, δ⟫_ℝ ∧ ⟪γ, δ⟫_ℝ ≤ ⟪gammaMax α u δ, δ⟫_ℝ := by
  have hu : u ≠ 0 := (cauchySchwarzGap_pos_iff.mp hgap).1
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hα : 1 ≤ alphaPrime α u := by
    have h1 := one_le_mul_norm_sq_of_inner_eq_neg_one hγu
    have h2 : ‖u‖ ^ 2 * ‖γ‖ ^ 2 ≤ alphaPrime α u := by
      rw [alphaPrime_def]
      have hmul := mul_le_mul_of_nonneg_left hγnorm hu2.le
      linarith [show ‖u‖ ^ 2 * (α / (1 + ‖u‖ ^ 2)) = α * (‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)) by ring]
    exact h1.trans h2
  have hγ_decomp : ⟪γ, δ⟫_ℝ =
      -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) + ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ := by
    have h1 : ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ = ⟪γ, orthProjCompl u δ⟫_ℝ := by
      rw [orthProjCompl_def (u := u) (x := γ), inner_sub_left, inner_smul_left,
        inner_self_orthProjCompl hu, mul_zero, sub_zero]
    rw [h1, orthProjCompl_def, inner_sub_right, inner_smul_right, hγu]; ring
  have hγperp_sq : ‖orthProjCompl u γ‖ ^ 2 ≤ (alphaPrime α u - 1) / ‖u‖ ^ 2 := by
    rw [norm_sq_orthProjCompl hu γ, hγu]
    have hden : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hrhs : α / (1 + ‖u‖ ^ 2) - 1 / ‖u‖ ^ 2 = (alphaPrime α u - 1) / ‖u‖ ^ 2 := by
      rw [alphaPrime_def]; field_simp [hu2.ne', hden]
    linarith
  have hcs_sq : ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ ^ 2 ≤
      (chiScalar α u δ * ‖orthProjCompl u δ‖ ^ 2) ^ 2 := by
    have hsq : ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ ^ 2 ≤
        ‖orthProjCompl u γ‖ ^ 2 * ‖orthProjCompl u δ‖ ^ 2 := by
      have h := abs_real_inner_le_norm (orthProjCompl u γ) (orthProjCompl u δ)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, mul_pow] at h2
    have hmul := mul_le_mul_of_nonneg_right hγperp_sq (sq_nonneg ‖orthProjCompl u δ‖)
    calc ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ ^ 2 ≤
          ((alphaPrime α u - 1) / ‖u‖ ^ 2) * ‖orthProjCompl u δ‖ ^ 2 := hsq.trans hmul
      _ = (chiScalar α u δ ^ 2 * ‖orthProjCompl u δ‖ ^ 2) * ‖orthProjCompl u δ‖ ^ 2 := by
        rw [← sq_chiScalar_mul_norm_sq_orthProjCompl hgap hα]
      _ = (chiScalar α u δ * ‖orthProjCompl u δ‖ ^ 2) ^ 2 := by ring
  have habs : |⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ| ≤
      chiScalar α u δ * ‖orthProjCompl u δ‖ ^ 2 :=
    nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (chiScalar_nonneg α u δ) (sq_nonneg _))
      (by simpa only [← sq, sq_abs] using hcs_sq)
  rw [abs_le] at habs
  rw [inner_gammaMin_self_right α hu δ, inner_gammaMax_self_right α hu δ, hγ_decomp]
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private lemma inner_eq_gamma_aux {d : ℕ} {α : ℝ} {u δ γ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hfeas : IsFeasibleP1 α u γ) (s : ℝ)
    (hs : s = 1 ∨ s = -1)
    (heq : ⟪γ, δ⟫_ℝ =
      -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) + s * (chiScalar α u δ * ‖orthProjCompl u δ‖ ^ 2)) :
    γ = -(1 / ‖u‖ ^ 2) • u + (s * chiScalar α u δ) • orthProjCompl u δ := by
  have hα := one_le_alphaPrime_of_isFeasibleP1 hfeas
  have hu := (cauchySchwarzGap_pos_iff.mp hgap).1
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hγ_decomp : γ = -(1 / ‖u‖ ^ 2) • u + orthProjCompl u γ := by
    rw [orthProjCompl_def, hfeas.1, neg_div, neg_smul, sub_neg_eq_add, add_comm]; abel
  have hγperp_sq :
      ‖orthProjCompl u γ‖ ^ 2 = (s * chiScalar α u δ) ^ 2 * ‖orthProjCompl u δ‖ ^ 2 := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [mul_pow, hs2, one_mul, sq_chiScalar_mul_norm_sq_orthProjCompl hgap hα,
      norm_sq_orthProjCompl hu γ, hfeas.1, hfeas.2, alphaPrime_def]
    have hden : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hu2.ne', hden]
  have hinner_perp : ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ =
      (s * chiScalar α u δ) * ‖orthProjCompl u δ‖ ^ 2 := by
    have h1 : ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ = ⟪γ, orthProjCompl u δ⟫_ℝ := by
      rw [orthProjCompl_def (u := u) (x := γ), inner_sub_left, inner_smul_left,
        inner_self_orthProjCompl hu, mul_zero, sub_zero]
    have hγ_inner : ⟪γ, δ⟫_ℝ =
        -(⟪δ, u⟫_ℝ / ‖u‖ ^ 2) + ⟪orthProjCompl u γ, orthProjCompl u δ⟫_ℝ := by
      rw [h1, orthProjCompl_def, inner_sub_right, inner_smul_right, hfeas.1]; ring
    linarith
  have hdiff_sq : ‖orthProjCompl u γ - (s * chiScalar α u δ) • orthProjCompl u δ‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hγperp_sq, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      inner_smul_right, hinner_perp]; ring
  rw [hγ_decomp, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))]

/-- Strict uniqueness of `gammaMax α u δ` as the maximizer of `𝒫_{k,n}^{max}`: for any `γ`
satisfying `IsFeasibleP1 α u γ`, `⟪γ, δ⟫_ℝ = ⟪gammaMax α u δ, δ⟫_ℝ ↔ γ = gammaMax α u δ`. -/
theorem inner_eq_gammaMax_iff {d : ℕ} {α : ℝ} {u δ γ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hfeas : IsFeasibleP1 α u γ) :
    ⟪γ, δ⟫_ℝ = ⟪gammaMax α u δ, δ⟫_ℝ ↔ γ = gammaMax α u δ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hu := (cauchySchwarzGap_pos_iff.mp hgap).1
  rw [inner_gammaMax_self_right α hu δ] at heq
  have h := inner_eq_gamma_aux hgap hfeas 1 (Or.inl rfl) (by simpa using heq)
  simpa [gammaMax_eq_orthProjCompl] using h

/-- Strict uniqueness of `gammaMin α u δ` as the minimizer of `𝒫_{k,n}^{min}`: for any `γ`
satisfying `IsFeasibleP1 α u γ`, `⟪γ, δ⟫_ℝ = ⟪gammaMin α u δ, δ⟫_ℝ ↔ γ = gammaMin α u δ`. -/
theorem inner_eq_gammaMin_iff {d : ℕ} {α : ℝ} {u δ γ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hfeas : IsFeasibleP1 α u γ) :
    ⟪γ, δ⟫_ℝ = ⟪gammaMin α u δ, δ⟫_ℝ ↔ γ = gammaMin α u δ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hu := (cauchySchwarzGap_pos_iff.mp hgap).1
  rw [inner_gammaMin_self_right α hu δ] at heq
  have h := inner_eq_gamma_aux hgap hfeas (-1) (Or.inr rfl) (by linarith)
  simpa [gammaMin_eq_orthProjCompl, sub_eq_add_neg] using h

/-- Global separation of `𝒫₁` into all-`gammaMax` versus all-`gammaMin`: because each client weight
`m_k ≥ 0` and `(∑_{k,n} m_k s_{k,n})²` is convex on the box `∏ [s_{k,n}^{min}, s_{k,n}^{max}]`, the
maximum of `maxModShiftObjective` over all `𝒫₁`-feasible families `H` is attained by either
uniformly applying `gammaMax α u` or uniformly applying `gammaMin α u`. -/
theorem maxModShiftObjective_le_max_allMax_allMin {K d : ℕ} (m : Fin K → ℕ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (hgap : ∀ k, ∀ n ∈ Finset.range N, 0 < ‖u‖ ^ 2 * ‖δ k n‖ ^ 2 - ⟪δ k n, u⟫_ℝ ^ 2)
    (hfeas : ∀ k, ∀ n ∈ Finset.range N, IsFeasibleP1 α u (H k n (δ k n))) :
    maxModShiftObjective m u N H δ ≤
      max (maxModShiftObjective m u N (fun _ _ ↦ gammaMax α u) δ)
        (maxModShiftObjective m u N (fun _ _ ↦ gammaMin α u) δ) := by
  let S := ∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪H k n (δ k n), δ k n⟫_ℝ
  let Smax := ∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪gammaMax α u (δ k n), δ k n⟫_ℝ
  let Smin := ∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪gammaMin α u (δ k n), δ k n⟫_ℝ
  have hle_max : S ≤ Smax := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n hn ↦
    mul_le_mul_of_nonneg_left
      (inner_le_gammaMax_and_gammaMin_le (hgap k n hn) (hfeas k n hn).1 (hfeas k n hn).2.le).2
      (Nat.cast_nonneg _)
  have hmin_le : Smin ≤ S := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n hn ↦
    mul_le_mul_of_nonneg_left
      (inner_le_gammaMax_and_gammaMin_le (hgap k n hn) (hfeas k n hn).1 (hfeas k n hn).2.le).1
      (Nat.cast_nonneg _)
  have hsq : S ^ 2 ≤ max (Smax ^ 2) (Smin ^ 2) := by
    rcases le_total 0 S with hS0 | hS0
    · exact (pow_le_pow_left₀ hS0 hle_max 2).trans (le_max_left _ _)
    · have h2 := pow_le_pow_left₀ (neg_nonneg.mpr hS0) (neg_le_neg hmin_le) 2
      simpa only [even_two.neg_pow] using h2.trans (le_max_right _ _)
  have hfac : 0 ≤ (1 / (totalSamples m : ℝ) ^ 2) * ‖u‖ ^ 2 := by positivity
  calc maxModShiftObjective m u N H δ = ((1 / (totalSamples m : ℝ) ^ 2) * ‖u‖ ^ 2) * S ^ 2 := by
        dsimp [maxModShiftObjective, S]; ring
    _ ≤ ((1 / (totalSamples m : ℝ) ^ 2) * ‖u‖ ^ 2) * max (Smax ^ 2) (Smin ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hfac
    _ = max (maxModShiftObjective m u N (fun _ _ ↦ gammaMax α u) δ)
          (maxModShiftObjective m u N (fun _ _ ↦ gammaMin α u) δ) := by
        rw [mul_max_of_nonneg _ _ hfac]; dsimp [maxModShiftObjective, Smax, Smin]; ring_nf

/-- Openness of the non-collinear update locus `{x | 0 < ‖u‖² ‖x‖² - ⟪x, u⟫_ℝ²}`. -/
theorem isOpen_cauchySchwarzGap_pos {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | 0 < ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2} :=
  isOpen_lt continuous_const ((continuous_const.mul (continuous_norm.pow 2)).sub
    ((continuous_id.inner continuous_const).pow 2))

private lemma differentiableAt_chiScalar {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    DifferentiableAt ℝ (chiScalar α u) δ := by
  rcases eq_or_lt_of_le hα with hα_eq | hα_lt
  · have hconst : chiScalar α u = Function.const _ 0 :=
      funext (chiScalar_eq_zero_of_alphaPrime_eq_one hα_eq.symm)
    rw [hconst]
    exact differentiableAt_const 0
  · have hgap_diff : DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2) δ := by
      have hnorm2 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) δ := by
        have h : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ :=
          funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
        rw [h]
        exact differentiableAt_id.inner ℝ differentiableAt_id
      have hinner2 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫_ℝ ^ 2) δ :=
        (differentiableAt_id.inner ℝ (differentiableAt_const u)).pow 2
      exact ((differentiableAt_const (‖u‖ ^ 2)).mul hnorm2).sub hinner2
    have hquot_diff : DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (alphaPrime α u - 1) / (‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2)) δ := by
      simpa only [div_eq_mul_inv] using
        (hgap_diff.fun_inv hgap.ne').const_mul (alphaPrime α u - 1)
    have hquot_pos : 0 < (alphaPrime α u - 1) / (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) :=
      div_pos (sub_pos.mpr hα_lt) hgap
    exact hquot_diff.sqrt hquot_pos.ne'

private lemma differentiableAt_orthProjCompl {d : ℕ} (u δ : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (orthProjCompl u) δ := by
  have hinner : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫_ℝ) δ :=
    differentiableAt_id.inner ℝ (differentiableAt_const u)
  exact differentiableAt_id.sub ((hinner.mul_const (‖u‖ ^ 2)⁻¹).smul_const u)

/-- Fréchet differentiability of `gammaMax α u` at any non-collinear update `δ` when
`1 ≤ alphaPrime α u`. -/
theorem differentiableAt_gammaMax {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    DifferentiableAt ℝ (gammaMax α u) δ := by
  have heq : gammaMax α u = fun x ↦ -(1 / ‖u‖ ^ 2) • u + chiScalar α u x • orthProjCompl u x :=
    funext (gammaMax_eq_orthProjCompl α u)
  rw [heq]
  exact (differentiableAt_const _).add
    ((differentiableAt_chiScalar hgap hα).smul (differentiableAt_orthProjCompl u δ))

/-- Fréchet differentiability of `gammaMin α u` at any non-collinear update `δ` when
`1 ≤ alphaPrime α u`. -/
theorem differentiableAt_gammaMin {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    DifferentiableAt ℝ (gammaMin α u) δ := by
  have heq : gammaMin α u = fun x ↦ -(1 / ‖u‖ ^ 2) • u - chiScalar α u x • orthProjCompl u x :=
    funext (gammaMin_eq_orthProjCompl α u)
  rw [heq]
  exact (differentiableAt_const _).sub
    ((differentiableAt_chiScalar hgap hα).smul (differentiableAt_orthProjCompl u δ))

private lemma vecMul_jacobianMatrix_gamma_aux {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_diff : DifferentiableAt ℝ g δ)
    (hg_const : alphaPrime α u = 1 → g = Function.const _ (-(1 / ‖u‖ ^ 2) • u))
    (hg_inner : ∀ x, ⟪g x, u⟫_ℝ = -1)
    (hg_norm : ∀ x, 0 < ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2 → ‖g x‖ ^ 2 = α / (1 + ‖u‖ ^ 2))
    (hg_span : 1 < alphaPrime α u →
      δ ∈ Submodule.span ℝ ({u, g δ} : Set (EuclideanSpace ℝ (Fin d)))) :
    Matrix.vecMul δ.ofLp (jacobianMatrix g δ) = 0 := by
  rw [vecMul_jacobianMatrix_eq_zero_iff]
  intro v
  rcases eq_or_lt_of_le hα with hα_eq | hα_lt
  · rw [hg_const hα_eq.symm, fderiv_const, Pi.zero_apply, zero_apply, inner_zero_right]
  · have hU : {x : EuclideanSpace ℝ (Fin d) | 0 < ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2} ∈ 𝓝 δ :=
      (isOpen_cauchySchwarzGap_pos u).mem_nhds hgap
    have hf1_eq : (fun x ↦ ⟪g x, u⟫_ℝ) =ᶠ[𝓝 δ] Function.const _ (-1 : ℝ) := by
      filter_upwards [hU] with x _; exact hg_inner x
    have hf2_eq : (fun x ↦ ⟪g x, g x⟫_ℝ) =ᶠ[𝓝 δ] Function.const _ (α / (1 + ‖u‖ ^ 2)) := by
      filter_upwards [hU] with x hx; rw [real_inner_self_eq_norm_sq]; exact hg_norm x hx
    have hd1 := hg_diff.hasFDerivAt.inner ℝ (hasFDerivAt_const u δ)
    have hu_orth : ⟪u, fderiv ℝ g δ v⟫_ℝ = 0 := by
      have h0 : fderiv ℝ (fun x ↦ ⟪g x, u⟫_ℝ) δ v = 0 := by
        rw [hf1_eq.fderiv_eq, fderiv_const, Pi.zero_apply, zero_apply]
      rw [hd1.fderiv] at h0
      simpa [fderivInnerCLM_apply, real_inner_comm] using h0
    have hd2 := hg_diff.hasFDerivAt.inner ℝ hg_diff.hasFDerivAt
    have hγ_orth : ⟪g δ, fderiv ℝ g δ v⟫_ℝ = 0 := by
      have h0 : fderiv ℝ (fun x ↦ ⟪g x, g x⟫_ℝ) δ v = 0 := by
        rw [hf2_eq.fderiv_eq, fderiv_const, Pi.zero_apply, zero_apply]
      rw [hd2.fderiv] at h0
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply] at h0
      have h0' : ⟪g δ, fderiv ℝ g δ v⟫_ℝ + ⟪fderiv ℝ g δ v, g δ⟫_ℝ = 0 := h0
      rw [real_inner_comm (fderiv ℝ g δ v) (g δ)] at h0'
      linarith
    rcases Submodule.mem_span_pair.mp (hg_span hα_lt) with ⟨a, b, hab⟩
    set w := fderiv ℝ g δ v
    change ⟪δ, w⟫_ℝ = 0
    rw [← hab, inner_add_left, inner_smul_left, inner_smul_left, hu_orth, hγ_orth]
    simp

/-- Radial Jacobian orthogonality `δᵀ ∇ gammaMax(δ) = 0` at every non-collinear update `δ` when
`1 ≤ alphaPrime α u`, establishing that `gammaMax` leaves Eve's Fisher Information Matrix
unchanged. -/
theorem vecMul_jacobianMatrix_gammaMax_eq_zero {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    Matrix.vecMul δ.ofLp (jacobianMatrix (gammaMax α u) δ) = 0 := by
  have hu : u ≠ 0 := (cauchySchwarzGap_pos_iff.mp hgap).1
  refine vecMul_jacobianMatrix_gamma_aux hgap hα (gammaMax α u)
    (differentiableAt_gammaMax hgap hα) ?_ (fun x ↦ inner_gammaMax_self α hu x)
    (fun _ hx ↦ norm_gammaMax_sq hx hα) ?_
  · intro h1
    funext x
    rw [gammaMax_eq_orthProjCompl, chiScalar_eq_zero_of_alphaPrime_eq_one h1 x, zero_smul, add_zero]
    rfl
  · intro hα_lt
    have hchi_pos : 0 < chiScalar α u δ := chiScalar_pos hgap hα_lt
    rw [Submodule.mem_span_pair]
    refine ⟨(chiScalar α u δ)⁻¹ * ((1 + ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2),
      (chiScalar α u δ)⁻¹, ?_⟩
    rw [gammaMax_def, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hchi_pos.ne', one_smul]
    abel

/-- Radial Jacobian orthogonality `δᵀ ∇ gammaMin(δ) = 0` at every non-collinear update `δ` when
`1 ≤ alphaPrime α u`, establishing that `gammaMin` leaves Eve's Fisher Information Matrix
unchanged. -/
theorem vecMul_jacobianMatrix_gammaMin_eq_zero {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    Matrix.vecMul δ.ofLp (jacobianMatrix (gammaMin α u) δ) = 0 := by
  have hu : u ≠ 0 := (cauchySchwarzGap_pos_iff.mp hgap).1
  refine vecMul_jacobianMatrix_gamma_aux hgap hα (gammaMin α u)
    (differentiableAt_gammaMin hgap hα) ?_ (fun x ↦ inner_gammaMin_self α hu x)
    (fun _ hx ↦ norm_gammaMin_sq hx hα) ?_
  · intro h1
    funext x
    rw [gammaMin_eq_orthProjCompl, chiScalar_eq_zero_of_alphaPrime_eq_one h1 x, zero_smul, sub_zero]
    rfl
  · intro hα_lt
    have hchi_pos : 0 < chiScalar α u δ := chiScalar_pos hgap hα_lt
    rw [Submodule.mem_span_pair]
    refine ⟨-(chiScalar α u δ)⁻¹ * ((1 - ⟪δ, u⟫_ℝ * chiScalar α u δ) / ‖u‖ ^ 2),
      -(chiScalar α u δ)⁻¹, ?_⟩
    rw [gammaMin_def, smul_sub, neg_smul, smul_smul, smul_smul, mul_neg,
      inv_mul_cancel₀ hchi_pos.ne', neg_smul, one_smul, neg_neg]
    abel

/-- Full `𝒫`-feasibility of `gammaMax α u` at every non-collinear update `δ` when
`1 ≤ alphaPrime α u`. -/
theorem isFeasibleP_gammaMax {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    IsFeasibleP α u (gammaMax α u) δ :=
  isFeasibleP_of_isFeasibleP1 (isFeasibleP1_gammaMax hgap hα)
    (vecMul_jacobianMatrix_gammaMax_eq_zero hgap hα)

/-- Full `𝒫`-feasibility of `gammaMin α u` at every non-collinear update `δ` when
`1 ≤ alphaPrime α u`. -/
theorem isFeasibleP_gammaMin {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    IsFeasibleP α u (gammaMin α u) δ :=
  isFeasibleP_of_isFeasibleP1 (isFeasibleP1_gammaMin hgap hα)
    (vecMul_jacobianMatrix_gammaMin_eq_zero hgap hα)

/-- Exact zero-shift characterization for `gammaMax`: under non-collinearity and
`1 ≤ alphaPrime α u`, `⟪gammaMax α u δ, δ⟫_ℝ = 0` holds if and only if `0 ≤ ⟪δ, u⟫_ℝ` and
`⟪δ, u⟫_ℝ² / (‖u‖² ‖δ‖²) = 1 - 1 / alphaPrime α u`. -/
theorem gammaMax_shift_eq_zero_iff {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    ⟪gammaMax α u δ, δ⟫_ℝ = 0 ↔
      0 ≤ ⟪δ, u⟫_ℝ ∧ ⟪δ, u⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖δ‖ ^ 2) = 1 - 1 / alphaPrime α u := by
  have hu : u ≠ 0 := (cauchySchwarzGap_pos_iff.mp hgap).1
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hprod_pos : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 := by linarith [sq_nonneg ⟪δ, u⟫_ℝ]
  have hα_pos : 0 < alphaPrime α u := lt_of_lt_of_le zero_lt_one hα
  rw [inner_gammaMax_eq_sqrt hgap hα]
  set R := √((alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hα) hgap.le)
  constructor
  · intro h0
    have heq : ⟪δ, u⟫_ℝ = R := by
      have hmul := congrArg (· * ‖u‖ ^ 2) h0
      simp only [zero_mul, add_mul, neg_mul, div_mul_cancel₀ _ hu2.ne'] at hmul
      linarith
    refine ⟨heq.symm ▸ hR_nn, ?_⟩
    have hsq : ⟪δ, u⟫_ℝ ^ 2 = (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) := by
      calc ⟪δ, u⟫_ℝ ^ 2 = R ^ 2 := by rw [heq]
        _ = (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) := hR_sq
    have hlin : alphaPrime α u * ⟪δ, u⟫_ℝ ^ 2 = (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2) := by
      linarith
    rw [div_eq_iff hprod_pos.ne', show (1 - 1 / alphaPrime α u) * (‖u‖ ^ 2 * ‖δ‖ ^ 2) =
        (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2) / alphaPrime α u by field_simp [hα_pos.ne'],
      ← hlin, mul_div_cancel_left₀ _ hα_pos.ne']
  · rintro ⟨hsign, hratio⟩
    have h1 := (div_eq_iff hprod_pos.ne').mp hratio
    have hlin : alphaPrime α u * ⟪δ, u⟫_ℝ ^ 2 = (alphaPrime α u - 1) * (‖u‖ ^ 2 * ‖δ‖ ^ 2) := by
      rw [h1]; field_simp [hα_pos.ne']
    have heq : ⟪δ, u⟫_ℝ = R := (sq_eq_sq₀ hsign hR_nn).mp (by rw [hR_sq]; linarith)
    rw [heq]; ring

/-- Exact zero-shift characterization for `gammaMin`: under non-collinearity and
`1 ≤ alphaPrime α u`, `⟪gammaMin α u δ, δ⟫_ℝ = 0` holds if and only if `⟪δ, u⟫_ℝ ≤ 0` and
`⟪δ, u⟫_ℝ² / (‖u‖² ‖δ‖²) = 1 - 1 / alphaPrime α u`. -/
theorem gammaMin_shift_eq_zero_iff {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    ⟪gammaMin α u δ, δ⟫_ℝ = 0 ↔
      ⟪δ, u⟫_ℝ ≤ 0 ∧ ⟪δ, u⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖δ‖ ^ 2) = 1 - 1 / alphaPrime α u := by
  have hneg : 0 < ‖u‖ ^ 2 * ‖-δ‖ ^ 2 - ⟪-δ, u⟫_ℝ ^ 2 := by
    simpa [norm_neg, inner_neg_left] using hgap
  have h0 : ⟪gammaMin α u δ, δ⟫_ℝ = -⟪gammaMax α u (-δ), -δ⟫_ℝ := by
    rw [inner_gammaMin_eq_sqrt hgap hα, inner_gammaMax_eq_sqrt hneg hα]
    simp only [inner_neg_left, norm_neg, neg_sq]
    ring
  rw [h0, neg_eq_zero, gammaMax_shift_eq_zero_iff hneg hα]
  simp [inner_neg_left, norm_neg]

/-- Combined zero-shift angle condition: at least one of `gammaMax α u δ` or `gammaMin α u δ`
produces zero scalar shift if and only if `⟪δ, u⟫_ℝ² / (‖u‖² ‖δ‖²) = 1 - 1 / alphaPrime α u`. -/
theorem gammaMax_or_gammaMin_shift_eq_zero_iff {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u) :
    (⟪gammaMax α u δ, δ⟫_ℝ = 0 ∨ ⟪gammaMin α u δ, δ⟫_ℝ = 0) ↔
      ⟪δ, u⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖δ‖ ^ 2) = 1 - 1 / alphaPrime α u := by
  rw [gammaMax_shift_eq_zero_iff hgap hα, gammaMin_shift_eq_zero_iff hgap hα]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro h
    rcases le_total 0 ⟪δ, u⟫_ℝ with h0 | h0
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr ⟨h0, h⟩

/-- Changing the power budget `α₁ ≠ α₂` strictly changes `1 - 1 / alphaPrime α u`, so at most one
feasible power budget can hit the zero-shift angle for a given non-collinear update `δ`. -/
theorem one_sub_one_div_alphaPrime_injective {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    {α₁ α₂ : ℝ} (heq : 1 - 1 / alphaPrime α₁ u = 1 - 1 / alphaPrime α₂ u) :
    alphaPrime α₁ u = 0 ∧ alphaPrime α₂ u = 0 ∨ α₁ = α₂ := by
  have hdiv : 1 / alphaPrime α₁ u = 1 / alphaPrime α₂ u := by linarith
  by_cases h1 : alphaPrime α₁ u = 0
  · by_cases h2 : alphaPrime α₂ u = 0
    · exact Or.inl ⟨h1, h2⟩
    · exfalso; rw [h1, div_zero] at hdiv; exact one_div_ne_zero h2 hdiv.symm
  · have h2 : alphaPrime α₂ u ≠ 0 := fun h20 ↦ by
      rw [h20, div_zero] at hdiv; exact one_div_ne_zero h1 hdiv
    exact Or.inr ((strictMono_alphaPrime hu).injective (by
      simpa only [one_div] using inv_inj.mp (by simpa only [one_div] using hdiv)))

/-- Strict injectivity of `α ↦ 1 - 1 / alphaPrime α u` on the positive range
`0 < alphaPrime α u`. -/
theorem eq_of_one_sub_one_div_alphaPrime_eq {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    {α₁ α₂ : ℝ} (hα₁ : 0 < alphaPrime α₁ u) (_hα₂ : 0 < alphaPrime α₂ u)
    (heq : 1 - 1 / alphaPrime α₁ u = 1 - 1 / alphaPrime α₂ u) :
    α₁ = α₂ := by
  rcases one_sub_one_div_alphaPrime_injective hu heq with ⟨h1, _⟩ | h
  · exact absurd h1 hα₁.ne'
  · exact h

/-- Consequently, whenever `⟪δ, u⟫_ℝ² / (‖u‖² ‖δ‖²) ≠ 1 - 1 / alphaPrime α u`, both `gammaMax` and
`gammaMin` yield strictly nonzero scalar shifts. -/
theorem gammaMax_and_gammaMin_shift_ne_zero {d : ℕ} {α : ℝ} {u δ : EuclideanSpace ℝ (Fin d)}
    (hgap : 0 < ‖u‖ ^ 2 * ‖δ‖ ^ 2 - ⟪δ, u⟫_ℝ ^ 2) (hα : 1 ≤ alphaPrime α u)
    (hne : ⟪δ, u⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖δ‖ ^ 2) ≠ 1 - 1 / alphaPrime α u) :
    ⟪gammaMax α u δ, δ⟫_ℝ ≠ 0 ∧ ⟪gammaMin α u δ, δ⟫_ℝ ≠ 0 :=
  not_or.mp (mt (gammaMax_or_gammaMin_shift_eq_zero_iff hgap hα).mp hne)

end ClosedFormOptimizers

/-! ### Section VI: Linear Regression Empirical Risk Strong Convexity -/

section LinearRegressionStrongConvexity

/-- Client `k`'s local empirical linear regression mean-square error objective
`F_k(w) = (1 / (2 m_k)) ∑_{j=0}^{m_k - 1} (y_{k,j} - ⟪x_{k,j}, w⟫_ℝ)²`. -/
def localLinearRegressionLoss {d : ℕ} (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (2 * (m : ℝ))) * ∑ j : Fin m, (y j - ⟪x j, w⟫_ℝ) ^ 2

/-- Definitional formula for `localLinearRegressionLoss`. -/
theorem localLinearRegressionLoss_def {d : ℕ} (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localLinearRegressionLoss m x y w =
      (1 / (2 * (m : ℝ))) * ∑ j : Fin m, (y j - ⟪x j, w⟫_ℝ) ^ 2 := rfl

/-- Sample Gram matrix `(1 / m) ∑_j x_j x_jᵀ` in `Matrix (Fin d) (Fin d) ℝ`. -/
def sampleGramMatrix {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (m : ℝ)) • ∑ j : Fin m, Matrix.vecMulVec (x j).ofLp (x j).ofLp

/-- Definitional formula for `sampleGramMatrix`. -/
theorem sampleGramMatrix_def {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleGramMatrix x = (1 / (m : ℝ)) • ∑ j : Fin m, Matrix.vecMulVec (x j).ofLp (x j).ofLp :=
  rfl

/-- Quadratic form identity `⟪w, sampleGramMatrix x *ᵥ w⟫_ℝ = (1 / m) ∑_j ⟪x_j, w⟫_ℝ²`. -/
theorem inner_toEuclideanLin_sampleGramMatrix {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪w, (sampleGramMatrix x).toEuclideanLin w⟫_ℝ =
      (1 / (m : ℝ)) * ∑ j : Fin m, ⟪x j, w⟫_ℝ ^ 2 := by
  simp only [sampleGramMatrix_def, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.sum_mulVec,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  calc
    ∑ i : Fin d, (∑ j : Fin m, (x j).ofLp i * ∑ k : Fin d, (x j).ofLp k * w.ofLp k) * w.ofLp i =
        ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
          ((x j).ofLp i * w.ofLp i) * ((x j).ofLp k * w.ofLp k) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin m, (∑ i : Fin d, w.ofLp i * (x j).ofLp i) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Second-order Taylor expansion of `localLinearRegressionLoss`:
`F_k(w) - F_k(v) - ⟪∇ F_k(v), w - v⟫_ℝ = (1 / (2 m_k)) ∑_j ⟪x_{k,j}, w - v⟫_ℝ²`. -/
theorem localLinearRegressionLoss_taylor {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    localLinearRegressionLoss m x y w - localLinearRegressionLoss m x y v -
        ⟪(1 / (m : ℝ)) • ∑ j : Fin m, (⟪x j, v⟫_ℝ - y j) • x j, w - v⟫_ℝ =
      (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ⟪x j, w - v⟫_ℝ ^ 2 := by
  have hdiff : ∀ j : Fin m, ⟪x j, w⟫_ℝ = ⟪x j, v⟫_ℝ + ⟪x j, w - v⟫_ℝ := fun j ↦ by
    rw [← inner_add_right, add_sub_cancel]
  simp only [localLinearRegressionLoss_def, inner_smul_left, RCLike.conj_to_real, sum_inner]
  calc
    1 / (2 * (m : ℝ)) * ∑ j : Fin m, (y j - ⟪x j, w⟫_ℝ) ^ 2 -
        1 / (2 * (m : ℝ)) * ∑ j : Fin m, (y j - ⟪x j, v⟫_ℝ) ^ 2 -
        1 / (m : ℝ) * ∑ j : Fin m, (⟪x j, v⟫_ℝ - y j) * ⟪x j, w - v⟫_ℝ =
      1 / (2 * (m : ℝ)) *
        ((∑ j : Fin m, (y j - ⟪x j, w⟫_ℝ) ^ 2 - ∑ j : Fin m, (y j - ⟪x j, v⟫_ℝ) ^ 2) -
          2 * ∑ j : Fin m, (⟪x j, v⟫_ℝ - y j) * ⟪x j, w - v⟫_ℝ) := by ring
    _ = 1 / (2 * (m : ℝ)) * ∑ j : Fin m, ⟪x j, w - v⟫_ℝ ^ 2 := by
      congr 1; rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hdiff j]; ring

/-- Exact Fréchet derivative / Euclidean gradient of `localLinearRegressionLoss`:
`∇ F_k(v) = (1 / m_k) ∑_j (⟪x_{k,j}, v⟫_ℝ - y_{k,j}) x_{k,j}`. -/
theorem hasGradientAt_localLinearRegressionLoss {d m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (localLinearRegressionLoss m x y)
      ((1 / (m : ℝ)) • ∑ j : Fin m, (⟪x j, v⟫_ℝ - y j) • x j) v := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hterm : ∀ j : Fin m,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (y j - ⟪x j, w⟫_ℝ) ^ 2)
        (innerSL ℝ ((2 * (⟪x j, v⟫_ℝ - y j)) • x j)) v := fun j ↦ by
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ y j - ⟪x j, w⟫_ℝ)
        (0 - innerSL ℝ (x j)) v :=
      (hasFDerivAt_const (y j) v).sub (innerSL ℝ (x j)).hasFDerivAt
    have hpow := hsub.pow 2
    convert hpow using 1
    ext z
    simp only [smul_apply, zero_sub, neg_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hfin := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j
  have hmul := hfin.const_mul (1 / (2 * (m : ℝ)))
  convert hmul using 1
  · ext w; simp [localLinearRegressionLoss_def]
  · ext z
    simp only [innerSL_apply_apply, smul_apply, sum_apply, inner_smul_left, RCLike.conj_to_real,
      sum_inner, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `StrongConvexOn Set.univ μ (localLinearRegressionLoss m x y)` whenever the sample Gram
matrix satisfies the uniform quadratic lower bound `(1 / m) ∑_j ⟪x_j, z⟫_ℝ² ≥ μ ‖z‖²` for all
`z`. -/
theorem strongConvexOn_localLinearRegressionLoss {d m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) {μ : ℝ}
    (hgram : ∀ z : EuclideanSpace ℝ (Fin d),
      μ * ‖z‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ j : Fin m, ⟪x j, z⟫_ℝ ^ 2) :
    StrongConvexOn Set.univ μ (localLinearRegressionLoss m x y) := by
  refine (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun v _ ↦ hasGradientAt_localLinearRegressionLoss x y v)).mpr fun v _ w _ ↦ ?_
  have htl := localLinearRegressionLoss_taylor x y v w
  have hg := hgram (w - v)
  have hhalf : μ / 2 * ‖w - v‖ ^ 2 ≤ (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ⟪x j, w - v⟫_ℝ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hL : (1 / 2 : ℝ) * (μ * ‖w - v‖ ^ 2) = μ / 2 * ‖w - v‖ ^ 2 := by ring
    have hR : (1 / 2 : ℝ) * ((1 / (m : ℝ)) * ∑ j : Fin m, ⟪x j, w - v⟫_ℝ ^ 2) =
        1 / (2 * (m : ℝ)) * ∑ j : Fin m, ⟪x j, w - v⟫_ℝ ^ 2 := by ring
    linarith
  linarith

/-- Global empirical linear regression risk `F(w) = ∑_k (m_k / m) F_k(w)`. -/
def globalLinearRegressionLoss {K d : ℕ} (m : Fin K → ℕ)
    (x : ∀ k : Fin K, Fin (m k) → EuclideanSpace ℝ (Fin d))
    (y : ∀ k : Fin K, Fin (m k) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, ((m k : ℝ) / (totalSamples m : ℝ)) * localLinearRegressionLoss (m k) (x k) (y k) w

/-- Definitional formula for `globalLinearRegressionLoss`. -/
theorem globalLinearRegressionLoss_def {K d : ℕ} (m : Fin K → ℕ)
    (x : ∀ k : Fin K, Fin (m k) → EuclideanSpace ℝ (Fin d))
    (y : ∀ k : Fin K, Fin (m k) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    globalLinearRegressionLoss m x y w =
      ∑ k : Fin K, ((m k : ℝ) / (totalSamples m : ℝ)) *
        localLinearRegressionLoss (m k) (x k) (y k) w :=
  rfl

/-- Exact gradient of `globalLinearRegressionLoss`. -/
theorem hasGradientAt_globalLinearRegressionLoss {K d : ℕ} (m : Fin K → ℕ)
    (x : ∀ k : Fin K, Fin (m k) → EuclideanSpace ℝ (Fin d))
    (y : ∀ k : Fin K, Fin (m k) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (globalLinearRegressionLoss m x y)
      (∑ k : Fin K, ((m k : ℝ) / (totalSamples m : ℝ)) •
        ((1 / (m k : ℝ)) • ∑ j : Fin (m k), (⟪x k j, v⟫_ℝ - y k j) • x k j)) v := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ ↦
    ((hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_localLinearRegressionLoss (x k) (y k) v)).const_mul
      ((m k : ℝ) / (totalSamples m : ℝ)))
  convert hsum using 1
  · ext w; simp [globalLinearRegressionLoss_def]
  · ext z
    simp only [innerSL_apply_apply, sum_apply, smul_apply, sum_inner, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]

/-- `StrongConvexOn Set.univ μ (globalLinearRegressionLoss m x y)` when every client's sample
Gram matrix satisfies the `μ`-lower bound and `totalSamples m ≠ 0`. -/
theorem strongConvexOn_globalLinearRegressionLoss {K d : ℕ} (m : Fin K → ℕ)
    (x : ∀ k : Fin K, Fin (m k) → EuclideanSpace ℝ (Fin d))
    (y : ∀ k : Fin K, Fin (m k) → ℝ) (hm_pos : 0 < totalSamples m) {μ : ℝ}
    (hgram : ∀ k (z : EuclideanSpace ℝ (Fin d)),
      μ * ‖z‖ ^ 2 ≤ (1 / (m k : ℝ)) * ∑ j : Fin (m k), ⟪x k j, z⟫_ℝ ^ 2) :
    StrongConvexOn Set.univ μ (globalLinearRegressionLoss m x y) := by
  have hsum_weights : ∑ k : Fin K, (m k : ℝ) / (totalSamples m : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hne : (totalSamples m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simpa [totalSamples_def] using div_self hne
  have h_loc : ∀ k : Fin K,
      StrongConvexOn Set.univ μ (localLinearRegressionLoss (m k) (x k) (y k)) :=
    fun k ↦ strongConvexOn_localLinearRegressionLoss (x k) (y k) (hgram k)
  refine (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun v _ ↦ hasGradientAt_globalLinearRegressionLoss m x y v)).mpr fun v _ w _ ↦ ?_
  have hpt : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ((m k : ℝ) / (totalSamples m : ℝ)) *
          (localLinearRegressionLoss (m k) (x k) (y k) v +
            ⟪(1 / (m k : ℝ)) • ∑ j : Fin (m k), (⟪x k j, v⟫_ℝ - y k j) • x k j, w - v⟫_ℝ +
            μ / 2 * ‖w - v‖ ^ 2) ≤
        ((m k : ℝ) / (totalSamples m : ℝ)) *
          localLinearRegressionLoss (m k) (x k) (y k) w := fun k _ ↦ by
    have hk := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun u _ ↦ hasGradientAt_localLinearRegressionLoss (x k) (y k) u)).mp (h_loc k)
      v (Set.mem_univ v) w (Set.mem_univ w)
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have hsum := Finset.sum_le_sum hpt
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_weights, one_mul] at hsum
  simp only [globalLinearRegressionLoss_def, sum_inner, inner_smul_left,
    RCLike.conj_to_real] at hsum ⊢
  exact hsum

end LinearRegressionStrongConvexity

/-! ### Section VI-B: Expected Transmission Power vs. Additive Gaussian Noise -/

section PowerScalingVsNoise

/-- Isotropic Gaussian noise measure `𝓝(0, σ² I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
def isotropicGaussianNoise (d : ℕ) (σsq : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (σsq • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional formula for `isotropicGaussianNoise`. -/
theorem isotropicGaussianNoise_def (d : ℕ) (σsq : ℝ) :
    isotropicGaussianNoise d σsq =
      multivariateGaussian 0 (σsq • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Second moment of the isotropic Gaussian noise perturbation `𝓝(0, σ² I_d)` equals `d * σ²`
whenever `0 ≤ σ²`. -/
theorem integral_norm_sq_isotropicGaussianNoise {d : ℕ} {σsq : ℝ} (hσ : 0 ≤ σsq) :
    ∫ z, ‖z‖ ^ 2 ∂(isotropicGaussianNoise d σsq) = (d : ℝ) * σsq := by
  have hS : (σsq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hσ
  have hmem : MemLp id 2 (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σsq • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    ProbabilityTheory.IsGaussian.memLp_id _ 2 (by simp)
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (σsq • (1 : Matrix (Fin d) (Fin d) ℝ)))
    hmem 0
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at h
  simp only [sub_zero, integral_id_multivariateGaussian, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at h
  rw [isotropicGaussianNoise_def, h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- Second moment of the noisy uplink transmission `δ + z` for `z ~ 𝓝(0, σ² I_d)` equals
`‖δ‖² + d * σ²` whenever `0 ≤ σ²`. -/
theorem integral_norm_add_sq_isotropicGaussianNoise {d : ℕ} {σsq : ℝ} (hσ : 0 ≤ σsq)
    (δ : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ‖δ + z‖ ^ 2 ∂(isotropicGaussianNoise d σsq) = ‖δ‖ ^ 2 + (d : ℝ) * σsq := by
  have hmem : MemLp id 2 (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σsq • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    ProbabilityTheory.IsGaussian.memLp_id _ 2 (by simp)
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (σsq • (1 : Matrix (Fin d) (Fin d) ℝ)))
    hmem (-δ)
  have hS : (σsq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hσ
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at h
  simp only [sub_neg_eq_add, integral_id_multivariateGaussian, zero_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
  have hcomm : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖δ + z‖ ^ 2) = fun z ↦ ‖z + δ‖ ^ 2 :=
    funext fun z ↦ by rw [add_comm]
  rw [hcomm, isotropicGaussianNoise_def, h, mul_comm]

/-- Average transmission power ratio `(1 / N) ∑_{n=0}^{N-1} (‖δ(n)‖² + d σ²) / ‖δ(n)‖²` for the
additive Gaussian noise privacy baseline. -/
def gaussianNoisePowerRatio (d N : ℕ) (σsq : ℝ) (δ : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (‖δ n‖ ^ 2 + (d : ℝ) * σsq) / ‖δ n‖ ^ 2

/-- Definitional formula for `gaussianNoisePowerRatio`. -/
theorem gaussianNoisePowerRatio_def (d N : ℕ) (σsq : ℝ) (δ : ℕ → EuclideanSpace ℝ (Fin d)) :
    gaussianNoisePowerRatio d N σsq δ =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (‖δ n‖ ^ 2 + (d : ℝ) * σsq) / ‖δ n‖ ^ 2 := rfl

/-- Exponential-decay lower bound on the noisy transmission power ratio: if `‖δ(n)‖² ≤ M ρⁿ`
with `M > 0`, `0 < ρ < 1`, and `0 ≤ σ²`, then for `N ≥ 1`,
`gaussianNoisePowerRatio d N σsq δ ≥ 1 + (d σ² / (M N)) ((ρ⁻ᴺ - 1) / (ρ⁻¹ - 1))`. -/
theorem gaussianNoisePowerRatio_ge_geom {d N : ℕ} (hN : 1 ≤ N) {σsq M ρ : ℝ}
    (hσ : 0 ≤ σsq) (hM : 0 < M) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (δ : ℕ → EuclideanSpace ℝ (Fin d))
    (hδ_pos : ∀ n ∈ Finset.range N, 0 < ‖δ n‖ ^ 2)
    (hδ_decay : ∀ n ∈ Finset.range N, ‖δ n‖ ^ 2 ≤ M * ρ ^ n) :
    1 + (d : ℝ) * σsq / (M * (N : ℝ)) * ((ρ⁻¹ ^ N - 1) / (ρ⁻¹ - 1)) ≤
      gaussianNoisePowerRatio d N σsq δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ n ∈ Finset.range N,
      1 + (d : ℝ) * σsq / M * (ρ⁻¹) ^ n ≤ (‖δ n‖ ^ 2 + (d : ℝ) * σsq) / ‖δ n‖ ^ 2 := by
    intro n hn
    have h1 := hδ_pos n hn
    have hpow := pow_pos hρ0 n
    have hinv_le : (M * ρ ^ n)⁻¹ ≤ (‖δ n‖ ^ 2)⁻¹ := inv_anti₀ h1 (hδ_decay n hn)
    have hrhs : (‖δ n‖ ^ 2 + (d : ℝ) * σsq) / ‖δ n‖ ^ 2 = 1 + (d : ℝ) * σsq * (‖δ n‖ ^ 2)⁻¹ := by
      rw [add_div, div_self h1.ne', div_eq_mul_inv]
    have hlhs : 1 + (d : ℝ) * σsq / M * (ρ⁻¹) ^ n = 1 + (d : ℝ) * σsq * (M * ρ ^ n)⁻¹ := by
      rw [inv_pow, mul_inv]; ring
    rw [hlhs, hrhs]
    linarith [mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ (d : ℝ) * σsq)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, geom_sum_eq (ne_of_gt (one_lt_inv₀ hρ0 |>.mpr hρ1))] at hsum
  have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  have hlhs_eq : (1 / (N : ℝ)) * ((N : ℝ) + (d : ℝ) * σsq / M * ((ρ⁻¹ ^ N - 1) / (ρ⁻¹ - 1))) =
      1 + (d : ℝ) * σsq / (M * (N : ℝ)) * ((ρ⁻¹ ^ N - 1) / (ρ⁻¹ - 1)) := by
    field_simp [hNpos.ne', hM.ne']
  exact hlhs_eq.symm ▸ hdiv

/-- Network-wide average transmission power ratio
`P_avg = (∑_{n=0}^{N-1} ∑_{k} (‖δ_k^E(n)‖² + s_{k,n}²)) / (∑_{n=0}^{N-1} ∑_{k} ‖δ_k(n)‖²)`
comparing shifted uplink plus secret-channel power against unshifted uplink power. -/
def powerAvg {K d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d))
    (H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ n ∈ Finset.range N, ∑ k : Fin K,
    (‖shiftedDiff u (H k n (δ k n)) (δ k n)‖ ^ 2 + ⟪H k n (δ k n), δ k n⟫_ℝ ^ 2)) /
  (∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2)

/-- Definitional formula for `powerAvg`. -/
theorem powerAvg_def {K d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d))
    (H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) :
    powerAvg N u H δ =
      (∑ n ∈ Finset.range N, ∑ k : Fin K,
        (‖shiftedDiff u (H k n (δ k n)) (δ k n)‖ ^ 2 + ⟪H k n (δ k n), δ k n⟫_ℝ ^ 2)) /
      (∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2) := rfl

/-- Any roundwise `𝒫`-feasible MaxModShift policy satisfies `powerAvg N u H δ ≤ α`, and
roundwise average power ratio `(1 / N) ∑_n (...) / ‖δ(n)‖² ≤ α`, independently of `N`, `d`, and
the decay of `‖δ_k(n)‖²`. -/
theorem powerAvg_le_of_isFeasibleP {K d : ℕ} (N : ℕ) (α : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (H : Fin K → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (hden : 0 < ∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2)
    (hfeas : ∀ k, ∀ n ∈ Finset.range N, IsFeasibleP α u (H k n) (δ k n)) :
    powerAvg N u H δ ≤ α := by
  rw [powerAvg_def, div_le_iff₀ hden, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ by linarith [(hfeas k n hn).2.2]

/-- Single-agent per-round average transmission power ratio bound `≤ α`. -/
theorem maxModShift_avg_power_ratio_le {d N : ℕ} (hN : 1 ≤ N) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (h : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℕ → EuclideanSpace ℝ (Fin d))
    (hfeas : ∀ n ∈ Finset.range N, IsFeasibleP α u (h n) (δ n))
    (hδ_pos : ∀ n ∈ Finset.range N, 0 < ‖δ n‖ ^ 2) :
    (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        (‖shiftedDiff u (h n (δ n)) (δ n)‖ ^ 2 + ⟪h n (δ n), δ n⟫_ℝ ^ 2) / ‖δ n‖ ^ 2 ≤ α := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := Finset.sum_le_sum fun n hn ↦ (div_le_iff₀ (hδ_pos n hn)).mpr (hfeas n hn).2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))).trans_eq
    (by field_simp [hNpos.ne'])

/-- Network-wide expected noisy transmission power ratio `(∑∑ (‖δ_k(n)‖² + d σ²)) / (∑∑ ‖δ_k(n)‖²)`
for the additive Gaussian noise baseline, showing the lower bound
`1 + (K N d σ²) / (∑∑ ‖δ_k(n)‖²)`. -/
theorem gaussianNoise_powerAvg_ge {K d N : ℕ} (σsq : ℝ)
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (hden : 0 < ∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2) :
    1 + ((N : ℝ) * (K : ℝ) * ((d : ℝ) * σsq)) /
        (∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2) ≤
      (∑ n ∈ Finset.range N, ∑ k : Fin K, (‖δ k n‖ ^ 2 + (d : ℝ) * σsq)) /
        (∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2) := by
  have hnum : (∑ n ∈ Finset.range N, ∑ k : Fin K, (‖δ k n‖ ^ 2 + (d : ℝ) * σsq)) =
      (∑ n ∈ Finset.range N, ∑ k : Fin K, ‖δ k n‖ ^ 2) +
        (N : ℝ) * (K : ℝ) * ((d : ℝ) * σsq) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [hnum, add_div, div_self hden.ne']

end PowerScalingVsNoise
end Papers.arxiv_2608_09328
end
