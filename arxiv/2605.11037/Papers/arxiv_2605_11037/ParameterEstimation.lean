module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui
   Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui, "Annotation-Free Indoor
   Radio Mapping via Physics-Informed Trajectory Inference", arXiv:2605.11037 (v1),
   https://arxiv.org/abs/2605.11037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11037.BayesianFormulation
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Alternating Parameter Estimation Updates (Section III-D.2)

This module formalizes the parameter-estimation subproblem of Section III-D.2 (`subsec:algorithm`,
`main.tex:601-686`) of `arXiv:2605.11037v1`:
- **Path-loss OLS update**: design matrix `B_q = [1, -u_q]` bridged to
  `ProbabilityTheory.designMatrixTwo`, closed-form OLS estimator `pathLossOlsEstimate` bridged to
  `ProbabilityTheory.multipleOlsEstimate`, exact Gram-determinant invertibility and positive
  definiteness iff `u` is non-constant, Cramer's rule formulas, Pythagorean excess identity, and
  unique global least-squares optimality;
- **RSS & angular variance MLE updates (Equations (14) and (15))**: global log-likelihood
  maximization theorems for `rssVarianceUpdate` and `angleVarianceUpdate` over strictly positive
  variances via `Real.log_le_sub_one_of_pos`, plus the `π^2` upper bound on `σ̂_θ^2`;
- **PADP continuity updates (Equations (16) and (17))**: stabilized ridge slope update
  `gamma1Update` with unique global ridge-optimality, and clipped variance coefficient update
  `gamma2Update` bounded below by `γ_min > 0`.

## Main declarations

- `Papers.«arxiv-2605.11037».rssDesignMatrix` / `pathLossOlsEstimate` / `rssResidualSumSq`:
  path-loss OLS design matrix `B_q`, OLS estimator, and residual sum of squares, with
  `rssGramDet_pos_iff`, `posDef_gramMatrix_rssDesignMatrix`, and
  `isMinOn_rssResidualSumSq_iff_eq_pathLossOlsEstimate`.
- `Papers.«arxiv-2605.11037».rssVarianceUpdate` / `rssVarianceUpdate_maximizes_logLikelihood`:
  empirical RSS variance update `σ̂_{s,q}^2` (`eq:rss_var_update`) and its global Gaussian MLE
  optimality.
- `Papers.«arxiv-2605.11037».angleVarianceUpdate` / `angleVarianceUpdate_le_pi_sq` /
  `angleVarianceUpdate_maximizes_logLikelihood`: empirical angular variance update `σ̂_θ^2`
  (`eq:angle_var_update`), `π^2` upper bound, and global Gaussian MLE optimality.
- `Papers.«arxiv-2605.11037».gamma1Update` / `gamma1RidgeObjective` /
  `isMinOn_gamma1RidgeObjective_iff`: PADP slope update `γ̂_{1,q}` (`eq:gamma1_update`) and its
  unique global ridge-optimality characterization.
- `Papers.«arxiv-2605.11037».gamma2Update` / `le_gamma2Update` / `gamma2Update_pos`: clipped PADP
  variance coefficient update `γ̂_{2,q}` (`eq:gamma2_update`).

## Source correspondence

- Section III-D.2 (`main.tex:601-686`):
  - Path-loss OLS update (lines 605-609) -> `rssDesignMatrix`, `rssResidualSumSq`,
    `pathLossOlsEstimate`, `det_gramMatrix_rssDesignMatrix`, `rssGramDet_pos_iff`,
    `posDef_gramMatrix_rssDesignMatrix`, `pathLossOlsEstimate_eq_cramer`,
    `rssResidualSumSq_eq_add_of_normalEq`, `rssResidualSumSq_le_of_normalEq`,
    `pathLossOlsEstimate_minimizes_rssResidualSumSq`,
    `isMinOn_rssResidualSumSq_iff_eq_pathLossOlsEstimate`.
  - Equation (14) (`eq:rss_var_update`, lines 611-624) -> `rssVarianceUpdate`,
    `rssVarianceUpdate_nonneg`, `rssVarianceUpdate_le_of_normalEq`,
    `rssVarianceUpdate_maximizes_logLikelihood`.
  - Equation (15) (`eq:angle_var_update`, lines 626-641) -> `angleVarianceUpdate`,
    `angleVarianceUpdate_nonneg`, `angleVarianceUpdate_le_pi_sq`,
    `angleVarianceUpdate_maximizes_logLikelihood`.
  - Equation (16) (`eq:gamma1_update`, lines 643-660) -> `gamma1Update`,
    `gamma1Update_denom_pos`, `gamma1Update_nonneg`, `gamma1RidgeObjective`,
    `gamma1RidgeObjective_eq_add_sq`, `gamma1Update_minimizes_ridge`,
    `isMinOn_gamma1RidgeObjective_iff`.
  - Equation (17) (`eq:gamma2_update`, lines 661-686) -> `gamma2Update`, `le_gamma2Update`,
    `gamma2Update_pos`.
-/

public section

namespace Papers.arxiv_2605_11037

open Complex Matrix
open scoped Real InnerProductSpace Matrix

/-! ### Path-Loss Ordinary Least Squares (`B_q` Design Matrix and Normal Equations) -/

/-- Path-loss regression design matrix `B_q ∈ ℝ^{T × 2}` whose `t`-th row is `[1, -u_{t,q}^{(k-1)}]`
from Section III-D.2 (`main.tex:605-609`), instantiated as `ProbabilityTheory.designMatrixTwo`. -/
@[expose] def rssDesignMatrix {T : ℕ} (u : Fin T → ℝ) : Matrix (Fin T) (Fin 2) ℝ :=
  ProbabilityTheory.designMatrixTwo (fun _ ↦ 1) (fun t ↦ -u t)

lemma rssDesignMatrix_def {T : ℕ} (u : Fin T → ℝ) :
    rssDesignMatrix u = ProbabilityTheory.designMatrixTwo (fun _ ↦ 1) (fun t ↦ -u t) :=
  rfl

@[simp]
lemma rssDesignMatrix_apply_zero {T : ℕ} (u : Fin T → ℝ) (t : Fin T) :
    rssDesignMatrix u t 0 = 1 := rfl

@[simp]
lemma rssDesignMatrix_apply_one {T : ℕ} (u : Fin T → ℝ) (t : Fin T) :
    rssDesignMatrix u t 1 = -u t := rfl

/-- Sum of squared path-loss residuals `∑_{t=1}^T (r_{t,q} - β_q + α_q u_{t,q}^{(k-1)})^2`
minimized by the path-loss parameter update (`main.tex:605-624`). -/
@[expose] def rssResidualSumSq {T : ℕ} (r u : Fin T → ℝ) (βq αq : ℝ) : ℝ :=
  ∑ t : Fin T, (r t - βq + αq * u t) ^ 2

lemma rssResidualSumSq_def {T : ℕ} (r u : Fin T → ℝ) (βq αq : ℝ) :
    rssResidualSumSq r u βq αq = ∑ t : Fin T, (r t - βq + αq * u t) ^ 2 :=
  rfl

theorem rssResidualSumSq_nonneg {T : ℕ} (r u : Fin T → ℝ) (βq αq : ℝ) :
    0 ≤ rssResidualSumSq r u βq αq :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact bridge identifying `rssResidualSumSq r u βq αq` with `PaperLib`'s multivariate
least-squares objective `ProbabilityTheory.olsObjective (rssDesignMatrix u) r ![βq, αq]`. -/
theorem rssResidualSumSq_eq_olsObjective {T : ℕ} (r u : Fin T → ℝ) (βq αq : ℝ) :
    rssResidualSumSq r u βq αq =
      ProbabilityTheory.olsObjective (rssDesignMatrix u) r ![βq, αq] := by
  rw [rssResidualSumSq_def, ProbabilityTheory.olsObjective_def, rssDesignMatrix_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ProbabilityTheory.designMatrixTwo_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg]
  ring

/-- Closed-form OLS path-loss parameter estimator `[β̂_q, α̂_q]^T = (B_q^T B_q)^{-1} B_q^T s_q`
from Section III-D.2 (`main.tex:606-609`), backed by `ProbabilityTheory.multipleOlsEstimate`. -/
@[expose] noncomputable def pathLossOlsEstimate {T : ℕ} (u r : Fin T → ℝ) : Fin 2 → ℝ :=
  ProbabilityTheory.multipleOlsEstimate (rssDesignMatrix u) r

lemma pathLossOlsEstimate_def {T : ℕ} (u r : Fin T → ℝ) :
    pathLossOlsEstimate u r = ProbabilityTheory.multipleOlsEstimate (rssDesignMatrix u) r :=
  rfl

/-- Explicit determinant formula `det(B_q^T B_q) = T (∑_t u_t^2) - (∑_t u_t)^2` for the
path-loss Gram matrix. -/
theorem det_gramMatrix_rssDesignMatrix {T : ℕ} (u : Fin T → ℝ) :
    (ProbabilityTheory.gramMatrix (rssDesignMatrix u)).det =
      (T : ℝ) * (∑ t : Fin T, u t ^ 2) - (∑ t : Fin T, u t) ^ 2 := by
  rw [rssDesignMatrix_def, ProbabilityTheory.det_gramMatrix_designMatrixTwo,
    ProbabilityTheory.gramDetTwo_def]
  have h1 : (∑ _t : Fin T, (1 : ℝ) ^ 2) = (T : ℝ) := by simp
  have h2 : (∑ t : Fin T, (-u t) ^ 2) = ∑ t : Fin T, u t ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ neg_sq (u t)
  have h12 : (∑ t : Fin T, (1 : ℝ) * (-u t)) ^ 2 = (∑ t : Fin T, u t) ^ 2 := by
    have hneg : (∑ t : Fin T, (1 : ℝ) * (-u t)) = -∑ t : Fin T, u t := by
      simp [Finset.sum_neg_distrib]
    rw [hneg, neg_sq]
  rw [h1, h2, h12]

/-- The two-predictor path-loss Gram determinant is strictly positive if and only if the
log-distance regressor `u` takes at least two distinct values across time steps `Fin T`. -/
theorem rssGramDet_pos_iff {T : ℕ} (u : Fin T → ℝ) :
    0 < ProbabilityTheory.gramDetTwo (fun _ : Fin T ↦ (1 : ℝ)) (fun t ↦ -u t) ↔
      ∃ t₁ t₂ : Fin T, u t₁ ≠ u t₂ := by
  rw [ProbabilityTheory.gramDetTwo_pos_iff]
  constructor
  · intro hind
    by_contra hnone
    push Not at hnone
    by_cases hT : Nonempty (Fin T)
    · obtain ⟨t₀⟩ := hT
      have hc : ∀ t : Fin T, (u t₀) * 1 + 1 * (-u t) = 0 := fun t ↦ by
        rw [hnone t₀ t]
        ring
      have hzero := (hind (u t₀) 1 hc).2
      norm_num at hzero
    · have hc : ∀ t : Fin T, (1 : ℝ) * 1 + 1 * (-u t) = 0 := fun t ↦ (hT ⟨t⟩).elim
      have hzero := (hind 1 1 hc).2
      norm_num at hzero
  · rintro ⟨t₁, t₂, hne⟩ c₁ c₂ hc
    have h1 := hc t₁
    have h2 := hc t₂
    have hc₂_mul : c₂ * (u t₂ - u t₁) = 0 := by linarith
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp hc₂_mul).resolve_right (sub_ne_zero.mpr hne.symm)
    rw [hc₂, zero_mul, add_zero, mul_one] at h1
    exact ⟨h1, hc₂⟩

/-- The path-loss Gram matrix `B_q^T B_q` has an invertible determinant whenever `u` assumes at
least two distinct values. -/
theorem isUnit_det_gramMatrix_rssDesignMatrix {T : ℕ} {u : Fin T → ℝ}
    (hne : ∃ t₁ t₂ : Fin T, u t₁ ≠ u t₂) :
    IsUnit (ProbabilityTheory.gramMatrix (rssDesignMatrix u)).det := by
  rw [rssDesignMatrix_def, ProbabilityTheory.det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
  exact ((rssGramDet_pos_iff u).mpr hne).ne'

/-- When the log-distance regressor `u` assumes at least two distinct values, the normal-equation
matrix `B_q^T B_q` is strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_gramMatrix_rssDesignMatrix {T : ℕ} {u : Fin T → ℝ}
    (hne : ∃ t₁ t₂ : Fin T, u t₁ ≠ u t₂) :
    ((rssDesignMatrix u)ᵀ * rssDesignMatrix u).PosDef := by
  rw [← ProbabilityTheory.gramMatrix_def]
  exact (ProbabilityTheory.gramMatrix_posSemidef _).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_gramMatrix_rssDesignMatrix hne))

/-- Under full column rank (`∃ t₁ t₂, u t₁ ≠ u t₂`), `pathLossOlsEstimate u r` coincides
coordinatewise with the explicit two-predictor Cramer's rule formulas. -/
theorem pathLossOlsEstimate_eq_cramer {T : ℕ} {u r : Fin T → ℝ}
    (hne : ∃ t₁ t₂ : Fin T, u t₁ ≠ u t₂) :
    pathLossOlsEstimate u r 0 =
        ProbabilityTheory.olsTwoEstimate₁ (fun _ ↦ 1) (fun t ↦ -u t) r ∧
      pathLossOlsEstimate u r 1 =
        ProbabilityTheory.olsTwoEstimate₂ (fun _ ↦ 1) (fun t ↦ -u t) r := by
  have hdet := (rssGramDet_pos_iff u).mpr hne
  rw [pathLossOlsEstimate_def, rssDesignMatrix_def]
  exact ⟨ProbabilityTheory.multipleOlsEstimate_designMatrixTwo_zero hdet r,
    ProbabilityTheory.multipleOlsEstimate_designMatrixTwo_one hdet r⟩

/-- Exact Pythagorean decomposition of the path-loss residual sum of squares around any solution
`θhat = ![β̂_q, α̂_q]` of the normal equation `(B_q^T B_q) θhat = B_q^T s_q`
(`main.tex:606-609`), derived from `ProbabilityTheory.olsObjective_eq_add_of_normalEq`. -/
theorem rssResidualSumSq_eq_add_of_normalEq {T : ℕ} (r u : Fin T → ℝ)
    (θhat : Fin 2 → ℝ)
    (hnorm : ((rssDesignMatrix u)ᵀ * rssDesignMatrix u) *ᵥ θhat =
      (rssDesignMatrix u)ᵀ *ᵥ r)
    (βq αq : ℝ) :
    rssResidualSumSq r u βq αq =
      rssResidualSumSq r u (θhat 0) (θhat 1) +
        ∑ t : Fin T, ((θhat 0 - βq) - (θhat 1 - αq) * u t) ^ 2 := by
  have hθ : θhat = ![θhat 0, θhat 1] := by
    ext j
    rcases j with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · omega
  rw [rssResidualSumSq_eq_olsObjective, rssResidualSumSq_eq_olsObjective]
  have hnorm' : ProbabilityTheory.gramMatrix (rssDesignMatrix u) *ᵥ ![θhat 0, θhat 1] =
      (rssDesignMatrix u)ᵀ *ᵥ r := by
    rw [← hθ, ProbabilityTheory.gramMatrix_def]
    exact hnorm
  rw [ProbabilityTheory.olsObjective_eq_add_of_normalEq hnorm' ![βq, αq]]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [rssDesignMatrix_def, ProbabilityTheory.designMatrixTwo_mulVec]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg]
  have hsq : (-(θhat 0 - βq) + (θhat 1 - αq) * u t) ^ 2 =
      ((θhat 0 - βq) - (θhat 1 - αq) * u t) ^ 2 := by ring
  linarith [hsq]

/-- Any solution `θhat = ![β̂_q, α̂_q]` of the normal equation `(B_q^T B_q) θhat = B_q^T s_q`
globally minimizes the path-loss residual sum of squares `rssResidualSumSq r u β_q α_q` over all
`(β_q, α_q) ∈ ℝ^2` (`main.tex:606-609`). -/
theorem rssResidualSumSq_le_of_normalEq {T : ℕ} (r u : Fin T → ℝ)
    (θhat : Fin 2 → ℝ)
    (hnorm : ((rssDesignMatrix u)ᵀ * rssDesignMatrix u) *ᵥ θhat =
      (rssDesignMatrix u)ᵀ *ᵥ r)
    (βq αq : ℝ) :
    rssResidualSumSq r u (θhat 0) (θhat 1) ≤ rssResidualSumSq r u βq αq := by
  rw [rssResidualSumSq_eq_add_of_normalEq r u θhat hnorm βq αq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Global optimality of `pathLossOlsEstimate u r` under distinct regressors `u t₁ ≠ u t₂`. -/
theorem pathLossOlsEstimate_minimizes_rssResidualSumSq {T : ℕ} (r : Fin T → ℝ) {u : Fin T → ℝ}
    (hne : ∃ t₁ t₂ : Fin T, u t₁ ≠ u t₂) (βq αq : ℝ) :
    rssResidualSumSq r u (pathLossOlsEstimate u r 0) (pathLossOlsEstimate u r 1) ≤
      rssResidualSumSq r u βq αq := by
  have hunit := isUnit_det_gramMatrix_rssDesignMatrix hne
  have hnorm := ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hunit r
  rw [ProbabilityTheory.gramMatrix_def, ← pathLossOlsEstimate_def] at hnorm
  exact rssResidualSumSq_le_of_normalEq r u (pathLossOlsEstimate u r) hnorm βq αq

/-- Strict uniqueness of the path-loss OLS estimator when `u` takes at least two distinct values:
`θ : Fin 2 → ℝ` globally minimizes `rssResidualSumSq r u (θ 0) (θ 1)` if and only if
`θ = pathLossOlsEstimate u r`. -/
theorem isMinOn_rssResidualSumSq_iff_eq_pathLossOlsEstimate {T : ℕ} (r : Fin T → ℝ)
    {u : Fin T → ℝ} (hne : ∃ t₁ t₂ : Fin T, u t₁ ≠ u t₂) (θ : Fin 2 → ℝ) :
    IsMinOn (fun v : Fin 2 → ℝ ↦ rssResidualSumSq r u (v 0) (v 1)) Set.univ θ ↔
      θ = pathLossOlsEstimate u r := by
  have hunit := isUnit_det_gramMatrix_rssDesignMatrix hne
  have hfn : (fun v : Fin 2 → ℝ ↦ rssResidualSumSq r u (v 0) (v 1)) =
      ProbabilityTheory.olsObjective (rssDesignMatrix u) r := by
    ext v
    have hv : v = ![v 0, v 1] := by
      ext j
      rcases j with ⟨_ | _ | k, hk⟩
      · rfl
      · rfl
      · omega
    rw [rssResidualSumSq_eq_olsObjective, ← hv]
  rw [hfn, pathLossOlsEstimate_def]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit r θ

/-! ### Equations (14) and (15): Gaussian Variance MLE Updates -/

private lemma gaussian_mle_sum_le {n vhat v : ℝ} (hn : 0 < n) (hvhat : 0 < vhat)
    (hv : 0 < v) :
    -(n * vhat) / (2 * v) - (n / 2) * Real.log (2 * Real.pi * v) ≤
      -(n * vhat) / (2 * vhat) - (n / 2) * Real.log (2 * Real.pi * vhat) := by
  have hratio_pos : 0 < vhat / v := div_pos hvhat hv
  have hlog_sub : Real.log (2 * Real.pi * vhat) - Real.log (2 * Real.pi * v) =
      Real.log (vhat / v) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hineq := Real.log_le_sub_one_of_pos hratio_pos
  have hhalf : 0 ≤ n / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hineq) hhalf
  have hdiff :
      (-(n * vhat) / (2 * vhat) - (n / 2) * Real.log (2 * Real.pi * vhat)) -
          (-(n * vhat) / (2 * v) - (n / 2) * Real.log (2 * Real.pi * v)) =
        (n / 2) * (vhat / v - 1 - Real.log (vhat / v)) := by
    rw [← hlog_sub]
    field_simp [hvhat.ne', hv.ne']
    ring
  linarith

/-- Empirical RSS variance update
`σ̂_{s,q}^2 = (1 / T) ∑_{t=1}^T (r_{t,q} - β̂_q + α̂_q u_{t,q}^{(k-1)})^2`
from Equation (14) (`eq:rss_var_update`, `main.tex:611-624`). -/
@[expose] noncomputable def rssVarianceUpdate {T : ℕ} (r u : Fin T → ℝ) (βhat αhat : ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (r t - βhat + αhat * u t) ^ 2

lemma rssVarianceUpdate_def {T : ℕ} (r u : Fin T → ℝ) (βhat αhat : ℝ) :
    rssVarianceUpdate r u βhat αhat =
      (1 / (T : ℝ)) * ∑ t : Fin T, (r t - βhat + αhat * u t) ^ 2 :=
  rfl

theorem rssVarianceUpdate_eq {T : ℕ} (r u : Fin T → ℝ) (βhat αhat : ℝ) :
    rssVarianceUpdate r u βhat αhat = (1 / (T : ℝ)) * rssResidualSumSq r u βhat αhat :=
  rfl

/-- The updated RSS variance `σ̂_{s,q}^2` from Equation (14) is always non-negative. -/
theorem rssVarianceUpdate_nonneg {T : ℕ} (r u : Fin T → ℝ) (βhat αhat : ℝ) :
    0 ≤ rssVarianceUpdate r u βhat αhat :=
  mul_nonneg (by positivity) (rssResidualSumSq_nonneg r u βhat αhat)

/-- The OLS path-loss estimates `(β̂_q, α̂_q)` simultaneously minimize the empirical RSS variance
`rssVarianceUpdate r u β_q α_q`. -/
theorem rssVarianceUpdate_le_of_normalEq {T : ℕ} (r u : Fin T → ℝ)
    (θhat : Fin 2 → ℝ)
    (hnorm : ((rssDesignMatrix u)ᵀ * rssDesignMatrix u) *ᵥ θhat =
      (rssDesignMatrix u)ᵀ *ᵥ r)
    (βq αq : ℝ) :
    rssVarianceUpdate r u (θhat 0) (θhat 1) ≤ rssVarianceUpdate r u βq αq :=
  mul_le_mul_of_nonneg_left (rssResidualSumSq_le_of_normalEq r u θhat hnorm βq αq) (by positivity)

/-- **Global Gaussian MLE optimality of Equation (14) (`eq:rss_var_update`)**: for any fixed
path-loss parameters `(β_q, α_q)` with positive residual variance `σ̂_{s,q}^2 > 0`, choosing
`σ_{s,q}^2 = rssVarianceUpdate` globally maximizes the total RSS log-likelihood
`∑_{t=1}^T log p(r_{t,q} | x̂_t)` over all variances `σ_{s,q}^2 > 0`. -/
theorem rssVarianceUpdate_maximizes_logLikelihood {T : ℕ} [NeZero T]
    (r : Fin T → ℝ) (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (oq : EuclideanSpace ℝ (Fin 2))
    (d0 βq αq : ℝ)
    (hhat : 0 < rssVarianceUpdate r (fun t ↦ logDistanceFeature (xhat t) oq d0) βq αq)
    {σSq : ℝ} (hσ : 0 < σSq) :
    (∑ t : Fin T, rssLogLikelihood (r t) βq αq σSq d0 (xhat t) oq) ≤
      ∑ t : Fin T,
        rssLogLikelihood (r t) βq αq
          (rssVarianceUpdate r (fun t ↦ logDistanceFeature (xhat t) oq d0) βq αq)
          d0 (xhat t) oq := by
  let u : Fin T → ℝ := fun t ↦ logDistanceFeature (xhat t) oq d0
  let vhat := rssVarianceUpdate r u βq αq
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hsum_res :
      (∑ t : Fin T, (r t - rssPathLossMean βq αq d0 (xhat t) oq) ^ 2) = (T : ℝ) * vhat := by
    have hres : (∑ t : Fin T, (r t - rssPathLossMean βq αq d0 (xhat t) oq) ^ 2) =
        rssResidualSumSq r u βq αq := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [rssPathLossMean_def]
      ring
    rw [hres]
    dsimp [vhat, u]
    rw [rssVarianceUpdate_eq]
    field_simp [hT_pos.ne']
  have hrewrite : ∀ v : ℝ,
      (∑ t : Fin T, rssLogLikelihood (r t) βq αq v d0 (xhat t) oq) =
        -((T : ℝ) * vhat) / (2 * v) - ((T : ℝ) / 2) * Real.log (2 * Real.pi * v) := by
    intro v
    simp_rw [rssLogLikelihood_def, Finset.sum_sub_distrib, neg_div, Finset.sum_neg_distrib,
      ← Finset.sum_div, hsum_res, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hrewrite σSq, hrewrite vhat]
  exact gaussian_mle_sum_le hT_pos hhat hσ

/-- Empirical angular noise variance update
`σ̂_θ^2 = (1 / (T Q)) ∑_{t=1}^T ∑_{q=1}^Q wrap^2(θ̂_{t,q} - ϕ(x̂_t^{(k-1)}, o_q))`
from Equation (15) (`eq:angle_var_update`, `main.tex:628-641`). -/
@[expose] noncomputable def angleVarianceUpdate {T Q : ℕ}
    (θhat : Fin T → Fin Q → ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / ((T : ℝ) * (Q : ℝ))) *
    ∑ t : Fin T, ∑ q : Fin Q,
      wrapAngle (θhat t q - geometricBearing (xhat t) (o q)) ^ 2

lemma angleVarianceUpdate_def {T Q : ℕ}
    (θhat : Fin T → Fin Q → ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2)) :
    angleVarianceUpdate θhat xhat o =
      (1 / ((T : ℝ) * (Q : ℝ))) *
        ∑ t : Fin T, ∑ q : Fin Q,
          wrapAngle (θhat t q - geometricBearing (xhat t) (o q)) ^ 2 :=
  rfl

/-- The updated angular noise variance `σ̂_θ^2` from Equation (15) is non-negative. -/
theorem angleVarianceUpdate_nonneg {T Q : ℕ}
    (θhat : Fin T → Fin Q → ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ angleVarianceUpdate θhat xhat o :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Because `wrap(·)` maps every angle difference into `(-π, π]`, the updated angular noise
variance `σ̂_θ^2` is universally bounded above by `π^2`. -/
theorem angleVarianceUpdate_le_pi_sq {T Q : ℕ}
    (θhat : Fin T → Fin Q → ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2)) :
    angleVarianceUpdate θhat xhat o ≤ Real.pi ^ 2 := by
  by_cases hTQ : T = 0 ∨ Q = 0
  · rcases hTQ with rfl | rfl <;>
      · simp only [angleVarianceUpdate_def, Nat.cast_zero, zero_mul, mul_zero, div_zero]
        exact sq_nonneg Real.pi
  · push Not at hTQ
    have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hTQ.1)
    have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hTQ.2)
    rw [angleVarianceUpdate_def]
    have hsum :
        (∑ t : Fin T, ∑ q : Fin Q,
            wrapAngle (θhat t q - geometricBearing (xhat t) (o q)) ^ 2) ≤
          ((T : ℝ) * (Q : ℝ)) * Real.pi ^ 2 := by
      calc
        (∑ t : Fin T, ∑ q : Fin Q,
            wrapAngle (θhat t q - geometricBearing (xhat t) (o q)) ^ 2) ≤
            ∑ _t : Fin T, ∑ _q : Fin Q, Real.pi ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun q _ ↦
            wrapAngle_sq_le_pi_sq _
        _ = ((T : ℝ) * (Q : ℝ)) * Real.pi ^ 2 := by
          simp [mul_assoc]
    calc
      (1 / ((T : ℝ) * (Q : ℝ))) *
          (∑ t : Fin T, ∑ q : Fin Q,
            wrapAngle (θhat t q - geometricBearing (xhat t) (o q)) ^ 2) ≤
          (1 / ((T : ℝ) * (Q : ℝ))) * (((T : ℝ) * (Q : ℝ)) * Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Real.pi ^ 2 := by
        field_simp

/-- **Global Gaussian MLE optimality of Equation (15) (`eq:angle_var_update`)**: whenever
`σ̂_θ^2 = angleVarianceUpdate θhat xhat o > 0`, choosing `σ_θ^2 = σ̂_θ^2` globally maximizes the
total angular log-likelihood `∑_{t=1}^T ∑_{q=1}^Q log p(θ̂_{t,q} | x̂_t)` over all variances
`σ_θ^2 > 0`. -/
theorem angleVarianceUpdate_maximizes_logLikelihood {T Q : ℕ} [NeZero T] [NeZero Q]
    (θhat : Fin T → Fin Q → ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (hhat : 0 < angleVarianceUpdate θhat xhat o) {σθSq : ℝ} (hσ : 0 < σθSq) :
    (∑ t : Fin T, ∑ q : Fin Q, angleLogLikelihood (θhat t q) (xhat t) (o q) σθSq) ≤
      ∑ t : Fin T, ∑ q : Fin Q,
        angleLogLikelihood (θhat t q) (xhat t) (o q) (angleVarianceUpdate θhat xhat o) := by
  let vhat := angleVarianceUpdate θhat xhat o
  have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hTQ : (0 : ℝ) < (T : ℝ) * (Q : ℝ) := mul_pos hT hQ
  have hsum_sq :
      (∑ t : Fin T, ∑ q : Fin Q,
          wrapAngle (θhat t q - geometricBearing (xhat t) (o q)) ^ 2) =
        ((T : ℝ) * (Q : ℝ)) * vhat := by
    dsimp [vhat]
    rw [angleVarianceUpdate_def]
    field_simp [hTQ.ne']
  have hrewrite : ∀ v : ℝ,
      (∑ t : Fin T, ∑ q : Fin Q, angleLogLikelihood (θhat t q) (xhat t) (o q) v) =
        -(((T : ℝ) * (Q : ℝ)) * vhat) / (2 * v) -
          (((T : ℝ) * (Q : ℝ)) / 2) * Real.log (2 * Real.pi * v) := by
    intro v
    have hker :
        (∑ t : Fin T, ∑ q : Fin Q, angleLogKernel (θhat t q) (xhat t) (o q) v) =
          -(((T : ℝ) * (Q : ℝ)) * vhat) / (2 * v) := by
      simp_rw [angleLogKernel_def, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, hsum_sq]
    simp_rw [angleLogLikelihood_def, Finset.sum_sub_distrib, hker, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hrewrite σθSq, hrewrite vhat]
  exact gaussian_mle_sum_le hTQ hhat hσ

/-! ### Equations (16) and (17): PADP Continuity Parameter Updates -/

/-- Stabilized PADP continuity slope update
`γ̂_{1,q} = (∑_{t=2}^T g_{t,t-1,q} d̂_t^{(k-1)}) / (∑_{t=2}^T (d̂_t^{(k-1)})^2 + ε_d)`
from Equation (16) (`eq:gamma1_update`, `main.tex:646-660`). -/
@[expose] noncomputable def gamma1Update {m : ℕ} (g d : Fin m → ℝ) (εd : ℝ) : ℝ :=
  (∑ t : Fin m, g t * d t) / ((∑ t : Fin m, (d t) ^ 2) + εd)

lemma gamma1Update_def {m : ℕ} (g d : Fin m → ℝ) (εd : ℝ) :
    gamma1Update g d εd = (∑ t : Fin m, g t * d t) / ((∑ t : Fin m, (d t) ^ 2) + εd) :=
  rfl

/-- The denominator `∑_{t=2}^T (d̂_t^{(k-1)})^2 + ε_d` of the `γ̂_{1,q}` update in Equation (16) is
strictly positive for every `ε_d > 0`, even along stationary trajectories where all `d̂_t = 0`. -/
theorem gamma1Update_denom_pos {m : ℕ} (d : Fin m → ℝ) {εd : ℝ} (hε : 0 < εd) :
    0 < (∑ t : Fin m, (d t) ^ 2) + εd :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hε

/-- When the PADP distances `g_t` and physical displacements `d_t` are non-negative and `ε_d > 0`,
the updated PADP slope `γ̂_{1,q}` is non-negative. -/
theorem gamma1Update_nonneg {m : ℕ} {g d : Fin m → ℝ}
    (hg : ∀ t, 0 ≤ g t) (hd : ∀ t, 0 ≤ d t) {εd : ℝ} (hε : 0 < εd) :
    0 ≤ gamma1Update g d εd :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hg t) (hd t))
    (le_of_lt (gamma1Update_denom_pos d hε))

/-- Ridge-regularized least-squares objective
`∑_{t=2}^T (g_{t,t-1,q} - γ d̂_t^{(k-1)})^2 + ε_d γ^2` whose unique minimizer is the closed-form
PADP slope update `gamma1Update` of Equation (16). -/
@[expose] def gamma1RidgeObjective {m : ℕ} (g d : Fin m → ℝ) (εd γ : ℝ) : ℝ :=
  (∑ t : Fin m, (g t - γ * d t) ^ 2) + εd * γ ^ 2

lemma gamma1RidgeObjective_def {m : ℕ} (g d : Fin m → ℝ) (εd γ : ℝ) :
    gamma1RidgeObjective g d εd γ = (∑ t : Fin m, (g t - γ * d t) ^ 2) + εd * γ ^ 2 :=
  rfl

/-- Exact quadratic completion of the square for `gamma1RidgeObjective` around the closed-form
update `γ̂_{1,q} = gamma1Update g d ε_d` of Equation (16). -/
theorem gamma1RidgeObjective_eq_add_sq {m : ℕ} (g d : Fin m → ℝ) {εd : ℝ} (hε : 0 < εd) (γ : ℝ) :
    gamma1RidgeObjective g d εd γ =
      gamma1RidgeObjective g d εd (gamma1Update g d εd) +
        ((∑ t : Fin m, (d t) ^ 2) + εd) * (γ - gamma1Update g d εd) ^ 2 := by
  set D : ℝ := (∑ t : Fin m, (d t) ^ 2) + εd
  set N : ℝ := ∑ t : Fin m, g t * d t
  set γhat : ℝ := gamma1Update g d εd
  have hD : D ≠ 0 := ne_of_gt (gamma1Update_denom_pos d hε)
  have hN : N = D * γhat := by
    dsimp [γhat, D, N]
    rw [gamma1Update_def]
    exact (mul_div_cancel₀ _ hD).symm
  have hexpand : ∀ c : ℝ,
      gamma1RidgeObjective g d εd c =
        (∑ t : Fin m, (g t) ^ 2) - 2 * c * N + D * c ^ 2 := by
    intro c
    rw [gamma1RidgeObjective_def]
    dsimp [D, N]
    have hsum :
        (∑ t : Fin m, (g t - c * d t) ^ 2) =
          (∑ t : Fin m, (g t) ^ 2) - 2 * c * (∑ t : Fin m, g t * d t) +
            c ^ 2 * (∑ t : Fin m, (d t) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsum]
    ring
  rw [hexpand γ, hexpand γhat, hN]
  ring

/-- The closed-form update `γ̂_{1,q} = gamma1Update g d ε_d` from Equation (16) globally minimizes
the ridge-regularized PADP continuity objective `gamma1RidgeObjective g d ε_d`. -/
theorem gamma1Update_minimizes_ridge {m : ℕ} (g d : Fin m → ℝ) {εd : ℝ} (hε : 0 < εd) (γ : ℝ) :
    gamma1RidgeObjective g d εd (gamma1Update g d εd) ≤
      gamma1RidgeObjective g d εd γ := by
  rw [gamma1RidgeObjective_eq_add_sq g d hε γ]
  have hD : 0 < (∑ t : Fin m, (d t) ^ 2) + εd := gamma1Update_denom_pos d hε
  exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hD) (sq_nonneg _))

/-- Unique global minimizer characterization for Equation (16): `γ` minimizes
`gamma1RidgeObjective g d ε_d` on `ℝ` if and only if `γ = gamma1Update g d ε_d`. -/
theorem isMinOn_gamma1RidgeObjective_iff {m : ℕ} (g d : Fin m → ℝ) {εd : ℝ} (hε : 0 < εd)
    (γ : ℝ) :
    IsMinOn (gamma1RidgeObjective g d εd) Set.univ γ ↔ γ = gamma1Update g d εd := by
  constructor
  · intro hmin
    have hle := hmin (Set.mem_univ (gamma1Update g d εd))
    change gamma1RidgeObjective g d εd γ ≤ gamma1RidgeObjective g d εd (gamma1Update g d εd) at hle
    rw [gamma1RidgeObjective_eq_add_sq g d hε γ] at hle
    have hD : 0 < (∑ t : Fin m, (d t) ^ 2) + εd := gamma1Update_denom_pos d hε
    have hsq_nonpos : (γ - gamma1Update g d εd) ^ 2 ≤ 0 := by
      have hmul : ((∑ t : Fin m, (d t) ^ 2) + εd) * (γ - gamma1Update g d εd) ^ 2 ≤ 0 := by
        linarith
      by_contra hpos
      push Not at hpos
      exact absurd (mul_pos hD hpos) (not_lt.mpr hmul)
    have hsq_zero : (γ - gamma1Update g d εd) ^ 2 = 0 :=
      le_antisymm hsq_nonpos (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · intro hγ c _
    subst hγ
    exact gamma1Update_minimizes_ridge g d hε c

/-- Clipped PADP continuity variance coefficient update
`γ̂_{2,q} = max { γ_min, (∑_{t=2}^T (g_{t,t-1,q} - γ̂_{1,q} d̂_t^{(k-1)})^2) /
(∑_{t=2}^T d̂_t^{(k-1)} + ε_d) }` from Equation (17) (`eq:gamma2_update`, `main.tex:662-685`). -/
@[expose] noncomputable def gamma2Update {m : ℕ} (g d : Fin m → ℝ) (γ1hat εd γmin : ℝ) : ℝ :=
  max γmin ((∑ t : Fin m, (g t - γ1hat * d t) ^ 2) / ((∑ t : Fin m, d t) + εd))

lemma gamma2Update_def {m : ℕ} (g d : Fin m → ℝ) (γ1hat εd γmin : ℝ) :
    gamma2Update g d γ1hat εd γmin =
      max γmin ((∑ t : Fin m, (g t - γ1hat * d t) ^ 2) / ((∑ t : Fin m, d t) + εd)) :=
  rfl

/-- The denominator `∑_{t=2}^T d̂_t + ε_d` of Equation (17) is strictly positive whenever `d_t ≥ 0`
and `ε_d > 0`. -/
theorem gamma2Update_denom_pos {m : ℕ} {d : Fin m → ℝ} (hd : ∀ t, 0 ≤ d t)
    {εd : ℝ} (hε : 0 < εd) :
    0 < (∑ t : Fin m, d t) + εd :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun t _ ↦ hd t) hε

/-- The updated variance coefficient `γ̂_{2,q}` is bounded below by the variance floor `γ_min`. -/
theorem le_gamma2Update {m : ℕ} (g d : Fin m → ℝ) (γ1hat εd γmin : ℝ) :
    γmin ≤ gamma2Update g d γ1hat εd γmin :=
  le_max_left _ _

/-- For `γ_min > 0`, the updated PADP variance coefficient `γ̂_{2,q}` is strictly positive,
preventing degenerate variance estimates in the pairwise energy (`main.tex:685`). -/
theorem gamma2Update_pos {m : ℕ} (g d : Fin m → ℝ) (γ1hat εd : ℝ) {γmin : ℝ} (hγmin : 0 < γmin) :
    0 < gamma2Update g d γ1hat εd γmin :=
  lt_of_lt_of_le hγmin (le_gamma2Update g d γ1hat εd γmin)

end Papers.arxiv_2605_11037
