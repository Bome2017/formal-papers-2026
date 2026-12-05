module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Budhraja, Aditya Gangrade, Alex
   Olshevsky, Venkatesh Saligrama, "Data Deletion Can Help in Adaptive RL", arXiv:2605.00298
   (v1), https://arxiv.org/abs/2605.00298v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_00298.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Ridge Regression Test Risk, Gram Spectrum, and Deletion Path (`arXiv:2605.00298v1`)

Population test-risk identities, Gram-matrix spectral properties, Euclidean gradients and Hessians
of the squared linear-prediction loss and norm-squared regularizer, and the closed-form rational
representation, derivatives, and Taylor integral identity for the leave-one-out deletion path
`w_i(t)` and path test loss `f_i(t)` for ridge regression.

## Main declarations

* `Papers.arxiv_2605_00298.testRisk_ridgeLoss_eq`, `gradient_testRisk_ridgeLoss`: exact
  squared-distance formula `L(w) = ‖w - w_⋆‖²` and gradient `∇L(w) = 2 (w - w_⋆)` under a clean
  isotropic test distribution.
* `Papers.arxiv_2605_00298.eigenvalues_ridgeGramMatrix_nonneg`,
  `sum_inner_eigenvector_sq_eq_eigenvalue`, `sum_eigenvalues_ridgeGramMatrix`: spectral
  nonnegativity and sphere trace identity `∑_j μ_j = N R²` for `M = X Xᵀ`.
* `Papers.arxiv_2605_00298.ridgeFullOp`, `ridgeFullInv`, `ridgePathOp`, `ridgePathInv`,
  `norm_ridgeFullInv_apply_le`, `norm_ridgePathInv_apply_le`,
  `inner_ridgeFullInv_eq_sum_eigenvectorBasis`: regularized Gram operators `M + λ I_d` and
  `M - t x_i x_iᵀ + λ I_d`, continuous linear inverses, norm bounds, and eigenbasis expansions.
* `Papers.arxiv_2605_00298.fullMinimizer_ridge_sub_eq`, `pathMinimizer_ridge_sub_eq`,
  `deletionDescentScalar_ridge_eq`: closed-form characterization of `ŵ - w_⋆`, `w_i(t) - w_⋆`, and
  the deterministic descent scalar `D`.
* `Papers.arxiv_2605_00298.hasDerivAt_pathTestLoss_ridge_zero`,
  `deriv2_pathTestLoss_ridge_eq`, `continuousOn_deriv_deriv_pathTestLoss_ridge`,
  `pathTestLoss_sub_eq_integral_ridge`: first and second derivatives on `t ≤ 1`, continuity of
  `f_i''` on `[0, 1]`, and the second-order Taylor integral identity on `[0, 1]`.

## Source correspondence

* Section VI ridge-regression setup (`root.tex:779-784`): `testRisk_ridgeLoss_eq`,
  `gradient_testRisk_ridgeLoss`, `eigenvalues_ridgeGramMatrix_nonneg`,
  `eigenvalues_le_ridgeMaxEigenvalue`.
* Appendix B Gram trace identity (`root.tex:1301`): `sum_eigenvalues_ridgeGramMatrix`.
* Section VI & Appendix B deletion-path calculus (`root.tex:743, 1275-1281`): `ridgeFullOp`,
  `ridgeFullInv`, `ridgePathOp`, `ridgePathInv`, `fullMinimizer_ridge_sub_eq`,
  `pathMinimizer_ridge_sub_eq`, `deletionDescentScalar_ridge_eq`,
  `hasDerivAt_pathTestLoss_ridge_zero`, `deriv2_pathTestLoss_ridge_eq`,
  `continuousOn_deriv_deriv_pathTestLoss_ridge`, `pathTestLoss_sub_eq_integral_ridge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_00298

open MeasureTheory
open scoped RealInnerProductSpace

/-! ### Clean Isotropic Test Risk and Gradient -/

/-- Under a clean isotropic test distribution, the population test risk of squared linear loss
equals `‖w - w_⋆‖²`. -/
theorem testRisk_ridgeLoss_eq {d : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (w : EuclideanSpace ℝ (Fin d)) :
    testRisk ridgeLoss P_test w = ‖w - w_star‖ ^ 2 := by
  rw [testRisk_apply]
  have hae : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ridgeLoss w z) =ᵐ[P_test]
      fun z ↦ ⟪w - w_star, z.1⟫ * ⟪w - w_star, z.1⟫ := by
    filter_upwards [hTest.label_ae_eq] with z hz
    rw [ridgeLoss_apply, hz, ← inner_sub_left]
    ring
  rw [integral_congr_ae hae, hTest.cov_isotropic (w - w_star) (w - w_star),
    real_inner_self_eq_norm_sq]

private theorem hasFDerivAt_inner_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ u) u := by
  have h1 : (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) = fun w ↦ ⟪w, w⟫ := by
    funext w; exact (real_inner_self_eq_norm_sq w).symm
  rw [h1]
  refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [innerSL_apply_apply, real_inner_comm, two_mul]

private theorem gradient_norm_sub_sq {d : ℕ} (w_star w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ ‖u - w_star‖ ^ 2) w = (2 : ℝ) • (w - w_star) := by
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u - w_star)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w :=
    (hasFDerivAt_id w).sub_const w_star
  have hcomp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u - w_star‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (w - w_star)) w := by
    have hc := (hasFDerivAt_inner_self (w - w_star)).comp w hsub
    exact hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv]
  simp [innerSL_apply_apply, real_inner_smul_left, inner_sub_left]

/-- Under a clean isotropic test distribution, `∇L(w) = 2 (w - w_⋆)` for squared linear loss. -/
theorem gradient_testRisk_ridgeLoss {d : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (testRisk ridgeLoss P_test) w = (2 : ℝ) • (w - w_star) := by
  have heq : testRisk ridgeLoss P_test = fun u ↦ ‖u - w_star‖ ^ 2 := by
    funext u; exact testRisk_ridgeLoss_eq hTest u
  rw [heq]
  exact gradient_norm_sub_sq w_star w

/-! ### Gram Matrix Spectrum and Trace Identity -/

/-- Each eigenvalue `μ_j` of `M = X Xᵀ` equals the sum of squared projections
`∑_{i=1}^N ⟨x_i, u_j⟩²` onto the corresponding unit eigenvector `u_j`. -/
theorem sum_inner_eigenvector_sq_eq_eigenvalue {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i : Fin N, ⟪x i, (ridgeGramMatrix_isHermitian x).eigenvectorBasis j⟫ ^ 2) =
      (ridgeGramMatrix_isHermitian x).eigenvalues j := by
  set hM := ridgeGramMatrix_isHermitian x
  set u := hM.eigenvectorBasis j
  rw [hM.eigenvalues_eq j]
  simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec,
    ridgeGramMatrix_apply]
  calc ∑ i : Fin N, ⟪x i, u⟫ ^ 2
      = ∑ i : Fin N, (∑ a : Fin d, x i a * u a) * (∑ b : Fin d, x i b * u b) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hin : ⟪x i, u⟫ = ∑ a : Fin d, x i a * u a := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [mul_comm]
        rw [hin, sq]
    _ = ∑ a : Fin d, u a * ∑ b : Fin d, (∑ i : Fin N, x i a * x i b) * u b := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Every eigenvalue of the feature Gram matrix `M = X Xᵀ` is nonnegative. -/
theorem eigenvalues_ridgeGramMatrix_nonneg {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 ≤ (ridgeGramMatrix_isHermitian x).eigenvalues j := by
  rw [← sum_inner_eigenvector_sq_eq_eigenvalue x j]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Every eigenvalue of `M = X Xᵀ` is bounded above by `ridgeMaxEigenvalue x` when `d ≥ 1`. -/
theorem eigenvalues_le_ridgeMaxEigenvalue {d N : ℕ} [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (ridgeGramMatrix_isHermitian x).eigenvalues j ≤ ridgeMaxEigenvalue x := by
  rw [ridgeMaxEigenvalue_def]
  exact Finset.le_sup' (ridgeGramMatrix_isHermitian x).eigenvalues (Finset.mem_univ j)

/-- The largest eigenvalue `μ_max` of `M = X Xᵀ` is nonnegative when `d ≥ 1`. -/
theorem ridgeMaxEigenvalue_nonneg {d N : ℕ} [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ridgeMaxEigenvalue x :=
  (eigenvalues_ridgeGramMatrix_nonneg x 0).trans (eigenvalues_le_ridgeMaxEigenvalue x 0)

/-- When every feature vector satisfies `‖x_i‖ = R_feat`, the sum of the eigenvalues of `M = X Xᵀ`
equals `N R_feat²`. -/
theorem sum_eigenvalues_ridgeGramMatrix {d N : ℕ} {R_feat : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ = R_feat) :
    (∑ j : Fin d, (ridgeGramMatrix_isHermitian x).eigenvalues j) = (N : ℝ) * R_feat ^ 2 := by
  have htr := (ridgeGramMatrix_isHermitian x).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr, Matrix.trace]
  simp only [Matrix.diag_apply, ridgeGramMatrix_apply]
  rw [Finset.sum_comm]
  have hnorm : ∀ i : Fin N, (∑ a : Fin d, x i a * x i a) = R_feat ^ 2 := fun i ↦ by
    rw [← hx i, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp [hnorm]

/-- On an empty sample (`N = 0`), `ridgeExpectedDescentScalar` vanishes. -/
theorem ridgeExpectedDescentScalar_zero_left {d : ℕ}
    (x : Fin 0 → EuclideanSpace ℝ (Fin d)) (w_star : EuclideanSpace ℝ (Fin d))
    (lam σ : ℝ) :
    ridgeExpectedDescentScalar x w_star lam σ = 0 := by
  rw [ridgeExpectedDescentScalar_def]
  have heig : ∀ j : Fin d, (ridgeGramMatrix_isHermitian x).eigenvalues j = 0 := fun j ↦ by
    rw [← sum_inner_eigenvector_sq_eq_eigenvalue x j]
    simp
  simp [heig]

/-! ### Ridge Loss and Regularizer Gradients and Hessians -/

/-- `ridgeLoss` is smooth (`C²`) in the parameter vector `w`. -/
theorem contDiff_ridgeLoss {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    ContDiff ℝ 2 (fun w ↦ ridgeLoss w z) := by
  rw [ridgeLoss_def]
  exact ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const).pow 2

/-- Gradient of `ridgeLoss`: `∇_w (⟨w, x⟩ - y)² = 2 (⟨w, x⟩ - y) x`. -/
theorem gradient_ridgeLoss {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ ridgeLoss u z) w = (2 * (⟪w, z.1⟫ - z.2)) • z.1 := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z.1⟫ - z.2)
      (innerSL ℝ z.1) w :=
    (((hasFDerivAt_id w).inner ℝ (hasFDerivAt_const z.1 w)).sub_const z.2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply, real_inner_comm])
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (⟪w, z.1⟫ - z.2)) (⟪w, z.1⟫ - z.2) :=
    (hasDerivAt_pow 2 (⟪w, z.1⟫ - z.2)).congr_deriv (by ring)
  have hfun : (fun u ↦ ridgeLoss u z) =
      (fun r : ℝ ↦ r ^ 2) ∘ (fun u ↦ ⟪u, z.1⟫ - z.2) := by
    ext u; exact ridgeLoss_apply u z
  have hcomp : HasFDerivAt (fun u ↦ ridgeLoss u z)
      ((2 * (⟪w, z.1⟫ - z.2)) • innerSL ℝ z.1) w := by
    rw [hfun]
    exact hsq.comp_hasFDerivAt w h1
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv]
  simp [innerSL_apply_apply, real_inner_smul_left]

/-- Hessian of `ridgeLoss`: `∇²_w (⟨w, x⟩ - y)² v = 2 ⟨x, v⟩ x`. -/
theorem hessianOp_ridgeLoss {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun u ↦ ridgeLoss u z) w = (2 : ℝ) • (innerSL ℝ z.1).smulRight z.1 := by
  have hgrad : gradient (fun u ↦ ridgeLoss u z) =
      fun u ↦ ((2 : ℝ) • innerSL ℝ z.1 u - 2 * z.2) • z.1 := by
    funext u
    rw [gradient_ridgeLoss]
    congr 1
    simp [innerSL_apply_apply, real_inner_comm]
    ring
  rw [hessianOp_apply_eq_fderiv, hgrad]
  have hsc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • innerSL ℝ z.1 u - 2 * z.2)
      ((2 : ℝ) • innerSL ℝ z.1) w :=
    ((innerSL ℝ z.1).hasFDerivAt.const_smul (2 : ℝ)).sub_const (2 * z.2)
  rw [(hsc.smul_const z.1).fderiv]
  exact ContinuousLinearMap.ext fun v ↦ by simp [smul_smul]

/-- `ridgeRegularizer` is smooth (`C²`). -/
theorem contDiff_ridgeRegularizer {d : ℕ} :
    ContDiff ℝ 2 (ridgeRegularizer (d := d)) := by
  have heq : ridgeRegularizer (d := d) = fun w ↦ ⟪w, w⟫ := by
    funext w; rw [ridgeRegularizer_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

/-- Gradient of `ridgeRegularizer`: `∇(‖w‖²) = 2 w`. -/
theorem gradient_ridgeRegularizer {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    gradient ridgeRegularizer w = (2 : ℝ) • w := by
  simpa [ridgeRegularizer_def] using gradient_norm_sub_sq 0 w

/-- Hessian of `ridgeRegularizer`: `∇²(‖w‖²) = 2 I_d`. -/
theorem hessianOp_ridgeRegularizer {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp ridgeRegularizer w =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hgrad : gradient (ridgeRegularizer (d := d)) = fun u ↦ (2 : ℝ) • u := by
    funext u; exact gradient_ridgeRegularizer u
  rw [hessianOp_apply_eq_fderiv, hgrad]
  exact ((hasFDerivAt_id w).const_smul (2 : ℝ)).fderiv

/-! ### Regularized Gram Operators Along the Deletion Path -/

/-- Full-sample regularized Gram operator `A_0 := ∑_{j=1}^N x_j x_jᵀ + λ I_d` on `ℝ^d`. -/
noncomputable def ridgeFullOp {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin N, (innerSL ℝ (x j)).smulRight (x j)) +
    lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))

theorem ridgeFullOp_def {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ridgeFullOp x lam =
      (∑ j : Fin N, (innerSL ℝ (x j)).smulRight (x j)) +
        lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by rfl

@[simp]
theorem ridgeFullOp_apply {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ridgeFullOp x lam v = (∑ j : Fin N, ⟪x j, v⟫ • x j) + lam • v := by
  simp [ridgeFullOp_def]

/-- Leave-one-out deletion-path Gram operator `A_{i,t} := A_0 - t x_i x_iᵀ` on `ℝ^d`. -/
noncomputable def ridgePathOp {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ridgeFullOp x lam - t • (innerSL ℝ (x i)).smulRight (x i)

theorem ridgePathOp_def {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) (t : ℝ) :
    ridgePathOp x lam i t =
      ridgeFullOp x lam - t • (innerSL ℝ (x i)).smulRight (x i) := by rfl

@[simp]
theorem ridgePathOp_apply {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ridgePathOp x lam i t v =
      (∑ j : Fin N, ⟪x j, v⟫ • x j) + lam • v - t • (⟪x i, v⟫ • x i) := by
  simp [ridgePathOp_def]

@[simp]
theorem ridgePathOp_zero {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) :
    ridgePathOp x lam i 0 = ridgeFullOp x lam := by
  exact ContinuousLinearMap.ext fun v ↦ by simp

/-- Self-adjointness of `ridgeFullOp`. -/
theorem inner_ridgeFullOp_left {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪ridgeFullOp x lam u, v⟫ = ⟪u, ridgeFullOp x lam v⟫ := by
  simp only [ridgeFullOp_apply, inner_add_left, inner_add_right, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm u (x j), mul_comm]

/-- Self-adjointness of `ridgePathOp`. -/
theorem inner_ridgePathOp_left {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) (t : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪ridgePathOp x lam i t u, v⟫ = ⟪u, ridgePathOp x lam i t v⟫ := by
  simp only [ridgePathOp_def, sub_apply, smul_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_ridgeFullOp_left]
  congr 2
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm u (x i), mul_comm]

/-- Quadratic form of `ridgePathOp` split into `j ≠ i` and `j = i`. -/
theorem inner_ridgePathOp_self {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪ridgePathOp x lam i t v, v⟫ =
      (∑ j ∈ Finset.univ.erase i, ⟪x j, v⟫ ^ 2) + (1 - t) * ⟪x i, v⟫ ^ 2 + lam * ‖v‖ ^ 2 := by
  rw [ridgePathOp_apply, inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp_rw [real_inner_smul_left]
  have hsum : (∑ j : Fin N, ⟪x j, v⟫ * ⟪x j, v⟫) =
      (∑ j ∈ Finset.univ.erase i, ⟪x j, v⟫ ^ 2) + ⟪x i, v⟫ ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ (sq _).symm
    · exact (sq _).symm
  rw [hsum]
  ring

/-- Coercivity `λ ‖v‖² ≤ ⟨A_0 v, v⟩` of `ridgeFullOp`. -/
theorem coercive_ridgeFullOp {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    lam * ‖v‖ ^ 2 ≤ ⟪ridgeFullOp x lam v, v⟫ := by
  rw [ridgeFullOp_apply, inner_add_left, sum_inner, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ ∑ j : Fin N, ⟪x j, v⟫ * ⟪x j, v⟫ :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hsum : ∀ j : Fin N, ⟪⟪x j, v⟫ • x j, v⟫ = ⟪x j, v⟫ * ⟪x j, v⟫ := fun j ↦ by
    rw [real_inner_smul_left]
  simp_rw [hsum]
  linarith

/-- Coercivity `λ ‖v‖² ≤ ⟨A_{i,t} v, v⟩` of `ridgePathOp` for all `t ≤ 1`. -/
theorem coercive_ridgePathOp_of_le_one {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (i : Fin N) {t : ℝ} (ht : t ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    lam * ‖v‖ ^ 2 ≤ ⟪ridgePathOp x lam i t v, v⟫ := by
  rw [inner_ridgePathOp_self]
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, ⟪x j, v⟫ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ (1 - t) * ⟪x i, v⟫ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)
  linarith

/-- Coercivity `(λ / 2) ‖v‖² ≤ ⟨A_{i,t} v, v⟩` on the open half-line
`t < 1 + λ / (2 (‖x_i‖² + 1))` when `λ > 0`. -/
theorem coercive_ridgePathOp_of_lt_open_bound {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin N) {t : ℝ} (ht : t < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)))
    (v : EuclideanSpace ℝ (Fin d)) :
    lam / 2 * ‖v‖ ^ 2 ≤ ⟪ridgePathOp x lam i t v, v⟫ := by
  by_cases ht1 : t ≤ 1
  · have hle := coercive_ridgePathOp_of_le_one x lam i ht1 v
    nlinarith [sq_nonneg ‖v‖]
  · rw [inner_ridgePathOp_self]
    have hgt : 1 < t := not_le.mp ht1
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, ⟪x j, v⟫ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs : ⟪x i, v⟫ ^ 2 ≤ ‖x i‖ ^ 2 * ‖v‖ ^ 2 := by
      have habs := abs_real_inner_le_norm (x i) v
      have hsq : |⟪x i, v⟫| ^ 2 ≤ (‖x i‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs, mul_pow] using hsq
    have hden : 0 < 2 * (‖x i‖ ^ 2 + 1) := by positivity
    have htb : (t - 1) * (2 * (‖x i‖ ^ 2 + 1)) < lam :=
      (lt_div_iff₀ hden).mp (by linarith)
    have hcoef : (t - 1) * ‖x i‖ ^ 2 ≤ lam / 2 := by
      have : 0 ≤ t - 1 := by linarith
      nlinarith [sq_nonneg ‖x i‖]
    have hpert : (t - 1) * ⟪x i, v⟫ ^ 2 ≤ lam / 2 * ‖v‖ ^ 2 := by
      calc (t - 1) * ⟪x i, v⟫ ^ 2
          ≤ (t - 1) * (‖x i‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (by linarith)
        _ = ((t - 1) * ‖x i‖ ^ 2) * ‖v‖ ^ 2 := by ring
        _ ≤ lam / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
    linarith

/-- Action of `ridgeFullOp` on each Gram eigenvector `u_j`. -/
theorem ridgeFullOp_eigenvectorBasis {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (j : Fin d) :
    ridgeFullOp x lam ((ridgeGramMatrix_isHermitian x).eigenvectorBasis j) =
      ((ridgeGramMatrix_isHermitian x).eigenvalues j + lam) •
        (ridgeGramMatrix_isHermitian x).eigenvectorBasis j := by
  set hM := ridgeGramMatrix_isHermitian x
  set u := hM.eigenvectorBasis j
  rw [ridgeFullOp_apply, add_smul]
  congr 1
  have hmul := hM.mulVec_eigenvectorBasis j
  ext a
  have ha := congr_fun hmul a
  simp only [Matrix.mulVec, dotProduct, ridgeGramMatrix_apply, Pi.smul_apply,
    smul_eq_mul] at ha
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← ha]
  calc ∑ i : Fin N, ⟪x i, u⟫ * x i a
      = ∑ i : Fin N, (∑ b : Fin d, x i b * u b) * x i a := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [mul_comm]
    _ = ∑ b : Fin d, (∑ i : Fin N, x i a * x i b) * u b := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-! ### Empirical and Path Objective Regularity, Hessians, and Strong Convexity -/

/-- `empiricalObjective ridgeLoss ridgeRegularizer` is `C²`. -/
theorem contDiff_empiricalObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) :
    ContDiff ℝ 2 (empiricalObjective ridgeLoss ridgeRegularizer lam S) := by
  rw [empiricalObjective_def]
  exact (ContDiff.sum fun j _ ↦ contDiff_ridgeLoss (S j)).add
    (contDiff_const.mul contDiff_ridgeRegularizer)

/-- `pathObjective ridgeLoss ridgeRegularizer` is `C²`. -/
theorem contDiff_pathObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin N) (t : ℝ) :
    ContDiff ℝ 2 (pathObjective ridgeLoss ridgeRegularizer lam S i t) := by
  rw [pathObjective_def]
  exact (contDiff_empiricalObjective_ridge lam S).sub
    (contDiff_const.mul (contDiff_ridgeLoss (S i)))

/-- Gradient of `empiricalObjective` for ridge regression. -/
theorem gradient_empiricalObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (empiricalObjective ridgeLoss ridgeRegularizer lam S) w =
      (∑ j : Fin N, (2 * (⟪w, (S j).1⟫ - (S j).2)) • (S j).1) + (2 * lam) • w := by
  have hsum : ContDiff ℝ 2 (fun u ↦ ∑ j : Fin N, ridgeLoss u (S j)) :=
    ContDiff.sum fun j _ ↦ contDiff_ridgeLoss (S j)
  rw [empiricalObjective_def,
    gradient_add_of_contDiff_two hsum (contDiff_const.mul contDiff_ridgeRegularizer) w,
    gradient_finset_sum_of_contDiff_two Finset.univ (fun j _ ↦ contDiff_ridgeLoss (S j)) w,
    gradient_const_mul_of_contDiff_two lam contDiff_ridgeRegularizer w,
    gradient_ridgeRegularizer, smul_smul, mul_comm lam 2]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ gradient_ridgeLoss (S j) w

/-- Gradient of `pathObjective` for ridge regression. -/
theorem gradient_pathObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin N) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (pathObjective ridgeLoss ridgeRegularizer lam S i t) w =
      gradient (empiricalObjective ridgeLoss ridgeRegularizer lam S) w -
        t • ((2 * (⟪w, (S i).1⟫ - (S i).2)) • (S i).1) := by
  rw [pathObjective_def,
    gradient_sub_of_contDiff_two (contDiff_empiricalObjective_ridge lam S)
      (contDiff_const.mul (contDiff_ridgeLoss (S i))) w,
    gradient_const_mul_of_contDiff_two t (contDiff_ridgeLoss (S i)) w,
    gradient_ridgeLoss]

/-- Hessian of `empiricalObjective` for ridge regression: `∇²F_S(w) = 2 A_0`. -/
theorem hessianOp_empiricalObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (empiricalObjective ridgeLoss ridgeRegularizer lam S) w =
      (2 : ℝ) • ridgeFullOp (fun j ↦ (S j).1) lam := by
  have hsum : ContDiff ℝ 2 (fun u ↦ ∑ j : Fin N, ridgeLoss u (S j)) :=
    ContDiff.sum fun j _ ↦ contDiff_ridgeLoss (S j)
  rw [empiricalObjective_def,
    hessianOp_add_of_contDiff_two hsum (contDiff_const.mul contDiff_ridgeRegularizer) w,
    hessianOp_finset_sum_of_contDiff_two Finset.univ (fun j _ ↦ contDiff_ridgeLoss (S j)) w,
    hessianOp_const_mul_of_contDiff_two lam contDiff_ridgeRegularizer w,
    hessianOp_ridgeRegularizer]
  simp_rw [hessianOp_ridgeLoss]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [ridgeFullOp_apply, sum_apply, smul_add, Finset.smul_sum, smul_smul, mul_comm]

/-- Hessian of `pathObjective` for ridge regression: `∇²F_{S,t,i}(w) = 2 A_{i,t}`. -/
theorem hessianOp_pathObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin N) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (pathObjective ridgeLoss ridgeRegularizer lam S i t) w =
      (2 : ℝ) • ridgePathOp (fun j ↦ (S j).1) lam i t := by
  rw [pathObjective_def,
    hessianOp_sub_of_contDiff_two (contDiff_empiricalObjective_ridge lam S)
      (contDiff_const.mul (contDiff_ridgeLoss (S i))) w,
    hessianOp_const_mul_of_contDiff_two t (contDiff_ridgeLoss (S i)) w,
    hessianOp_empiricalObjective_ridge, hessianOp_ridgeLoss]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [ridgePathOp_def, smul_sub, smul_smul, mul_comm]

/-- Full-sample ridge objective `F_S` is `(2 λ)`-strongly convex. -/
theorem stronglyConvex_empiricalObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsStronglyConvexHessian (empiricalObjective ridgeLoss ridgeRegularizer lam S) (2 * lam) := by
  rw [isStronglyConvexHessian_iff]
  intro w v
  rw [hessianOp_empiricalObjective_ridge, smul_apply, real_inner_smul_left]
  have hle := coercive_ridgeFullOp (fun j ↦ (S j).1) lam v
  linarith

/-- Deletion-path ridge objective `F_{S,t,i}` is `(2 λ)`-strongly convex for all `t ≤ 1`. -/
theorem stronglyConvex_pathObjective_ridge {d N : ℕ} (lam : ℝ)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    IsStronglyConvexHessian (pathObjective ridgeLoss ridgeRegularizer lam S i t) (2 * lam) := by
  rw [isStronglyConvexHessian_iff]
  intro w v
  rw [hessianOp_pathObjective_ridge, smul_apply, real_inner_smul_left]
  have hle := coercive_ridgePathOp_of_le_one (fun j ↦ (S j).1) lam i ht v
  linarith

private theorem stronglyConvex_pathObjective_ridge_open {d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin N) {t : ℝ}
    (ht : t < 1 + lam / (2 * (‖(S i).1‖ ^ 2 + 1))) :
    IsStronglyConvexHessian (pathObjective ridgeLoss ridgeRegularizer lam S i t) lam := by
  rw [isStronglyConvexHessian_iff]
  intro w v
  rw [hessianOp_pathObjective_ridge, smul_apply, real_inner_smul_left]
  have hle := coercive_ridgePathOp_of_lt_open_bound (fun j ↦ (S j).1) hlam i ht v
  linarith

/-! ### Inverse Regularized Gram Operators and Closed-Form Path Minimizers -/

private theorem bijective_of_coercive {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : 0 < c) (hL : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪L v, v⟫) :
    Function.Bijective L := by
  have hinj : Function.Injective L.toLinearMap := by
    intro u v huv
    have h0 : L (u - v) = 0 := by
      have huv' : L u = L v := huv
      rw [map_sub, huv', sub_self]
    have hle := hL (u - v)
    rw [h0, inner_zero_left] at hle
    have hsq : ‖u - v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u - v)]))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Continuous linear inverse `A_0⁻¹` of `ridgeFullOp x lam` when bijective, and `0` otherwise. -/
noncomputable def ridgeFullInv {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  @dite _ (Function.Bijective (ridgeFullOp x lam)) (Classical.propDecidable _)
    (fun h ↦
      (LinearEquiv.ofBijective (ridgeFullOp x lam).toLinearMap h).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap)
    (fun _ ↦ 0)

/-- Continuous linear inverse `A_{i,t}⁻¹` of `ridgePathOp x lam i t` when bijective, and `0`
otherwise. -/
noncomputable def ridgePathInv {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  @dite _ (Function.Bijective (ridgePathOp x lam i t)) (Classical.propDecidable _)
    (fun h ↦
      (LinearEquiv.ofBijective (ridgePathOp x lam i t).toLinearMap h).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap)
    (fun _ ↦ 0)

@[simp]
theorem ridgePathInv_zero {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (i : Fin N) :
    ridgePathInv x lam i 0 = ridgeFullInv x lam := by
  rw [ridgePathInv, ridgePathOp_zero, ridgeFullInv]

/-- Left-inverse identity `A_0⁻¹ (A_0 v) = v` for `λ > 0`. -/
theorem ridgeFullInv_ridgeFullOp {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) (v : EuclideanSpace ℝ (Fin d)) :
    ridgeFullInv x lam (ridgeFullOp x lam v) = v := by
  have hbij := bijective_of_coercive hlam (coercive_ridgeFullOp x lam)
  have heq : ridgeFullInv x lam =
      ((LinearEquiv.ofBijective (ridgeFullOp x lam).toLinearMap hbij).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap) := by
    simpa [ridgeFullInv] using dite_eq_left_of_eq_true (eq_true hbij)
  rw [heq]
  exact (LinearEquiv.ofBijective (ridgeFullOp x lam).toLinearMap hbij).symm_apply_apply v

/-- Right-inverse identity `A_0 (A_0⁻¹ v) = v` for `λ > 0`. -/
theorem ridgeFullOp_ridgeFullInv {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) (v : EuclideanSpace ℝ (Fin d)) :
    ridgeFullOp x lam (ridgeFullInv x lam v) = v := by
  have hbij := bijective_of_coercive hlam (coercive_ridgeFullOp x lam)
  have heq : ridgeFullInv x lam =
      ((LinearEquiv.ofBijective (ridgeFullOp x lam).toLinearMap hbij).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap) := by
    simpa [ridgeFullInv] using dite_eq_left_of_eq_true (eq_true hbij)
  rw [heq]
  exact (LinearEquiv.ofBijective (ridgeFullOp x lam).toLinearMap hbij).apply_symm_apply v

/-- Self-adjointness of `ridgeFullInv` for `λ > 0`. -/
theorem inner_ridgeFullInv_left {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪ridgeFullInv x lam u, v⟫ = ⟪u, ridgeFullInv x lam v⟫ := by
  conv_lhs => rw [← ridgeFullOp_ridgeFullInv x hlam v]
  rw [← inner_ridgeFullOp_left, ridgeFullOp_ridgeFullInv x hlam u]

/-- Action of `ridgeFullInv` on each Gram eigenvector `u_j` for `λ > 0`. -/
theorem ridgeFullInv_eigenvectorBasis {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (j : Fin d) :
    ridgeFullInv x lam ((ridgeGramMatrix_isHermitian x).eigenvectorBasis j) =
      ((ridgeGramMatrix_isHermitian x).eigenvalues j + lam)⁻¹ •
        (ridgeGramMatrix_isHermitian x).eigenvectorBasis j := by
  set hM := ridgeGramMatrix_isHermitian x
  have hpos : 0 < hM.eigenvalues j + lam :=
    add_pos_of_nonneg_of_pos (eigenvalues_ridgeGramMatrix_nonneg x j) hlam
  have hinj : ridgeFullOp x lam (ridgeFullInv x lam (hM.eigenvectorBasis j)) =
      ridgeFullOp x lam ((hM.eigenvalues j + lam)⁻¹ • hM.eigenvectorBasis j) := by
    rw [ridgeFullOp_ridgeFullInv x hlam, map_smul, ridgeFullOp_eigenvectorBasis, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]
  have h := congr_arg (ridgeFullInv x lam) hinj
  rwa [ridgeFullInv_ridgeFullOp x hlam, ridgeFullInv_ridgeFullOp x hlam] at h

/-- Projection of `A_0 v` onto each Gram eigenvector `u_j` equals `(μ_j + λ) ⟨u_j, v⟩`. -/
theorem inner_eigenvectorBasis_ridgeFullOp {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, ridgeFullOp x lam v⟫ =
      ((ridgeGramMatrix_isHermitian x).eigenvalues j + lam) *
        ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, v⟫ := by
  rw [← inner_ridgeFullOp_left, ridgeFullOp_eigenvectorBasis, real_inner_smul_left]

/-- Projection of `A_0⁻¹ v` onto each Gram eigenvector `u_j` equals `(μ_j + λ)⁻¹ ⟨u_j, v⟩`
for `λ > 0`. -/
theorem inner_eigenvectorBasis_ridgeFullInv {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, ridgeFullInv x lam v⟫ =
      ((ridgeGramMatrix_isHermitian x).eigenvalues j + lam)⁻¹ *
        ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, v⟫ := by
  rw [← inner_ridgeFullInv_left x hlam, ridgeFullInv_eigenvectorBasis x hlam,
    real_inner_smul_left]

/-- Spectral expansion `⟨u, A_0⁻¹ v⟩ = ∑_j (μ_j + λ)⁻¹ ⟨u_j, u⟩ ⟨u_j, v⟩` in the Gram
eigenbasis for `λ > 0`. -/
theorem inner_ridgeFullInv_eq_sum_eigenvectorBasis {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, ridgeFullInv x lam v⟫ =
      ∑ j : Fin d,
        ((ridgeGramMatrix_isHermitian x).eigenvalues j + lam)⁻¹ *
          ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, u⟫ *
          ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, v⟫ := by
  set b := (ridgeGramMatrix_isHermitian x).eigenvectorBasis
  rw [← b.sum_inner_mul_inner u (ridgeFullInv x lam v)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_eigenvectorBasis_ridgeFullInv x hlam j v, real_inner_comm u (b j)]
  ring

/-- Inverse coercivity `λ ‖A_0⁻¹ u‖² ≤ ⟨u, A_0⁻¹ u⟩` and norm bound `λ ‖A_0⁻¹ u‖ ≤ ‖u‖` for
`λ > 0`. -/
theorem coercive_ridgeFullInv {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (u : EuclideanSpace ℝ (Fin d)) :
    lam * ‖ridgeFullInv x lam u‖ ^ 2 ≤ ⟪u, ridgeFullInv x lam u⟫ ∧
      lam * ‖ridgeFullInv x lam u‖ ≤ ‖u‖ := by
  have hcoerc := coercive_ridgeFullOp x lam (ridgeFullInv x lam u)
  rw [ridgeFullOp_ridgeFullInv x hlam u] at hcoerc
  refine ⟨hcoerc, ?_⟩
  set w := ridgeFullInv x lam u
  by_cases hw : w = 0
  · simp [hw]
  · exact le_of_mul_le_mul_right (by nlinarith [real_inner_le_norm u w]) (norm_pos_iff.mpr hw)

/-- Pointwise norm bound `‖A_0⁻¹ u‖ ≤ ‖u‖ / λ` for `λ > 0`. -/
theorem norm_ridgeFullInv_apply_le {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (u : EuclideanSpace ℝ (Fin d)) :
    ‖ridgeFullInv x lam u‖ ≤ ‖u‖ / lam :=
  (le_div_iff₀' hlam).mpr (coercive_ridgeFullInv x hlam u).2

/-- Operator-norm bound `‖A_0⁻¹‖_op ≤ 1 / λ` for `λ > 0`. -/
theorem norm_ridgeFullInv_le {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeFullInv x lam‖ ≤ 1 / lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [one_div_mul_eq_div]
  exact norm_ridgeFullInv_apply_le x hlam u

/-- Relation between `hessianInv (empiricalObjective ...)` and `ridgeFullInv` for `λ > 0`. -/
theorem hessianInv_empiricalObjective_ridge {d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (S : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    hessianInv (empiricalObjective ridgeLoss ridgeRegularizer lam S) w =
      (2⁻¹ : ℝ) • ridgeFullInv (fun j ↦ (S j).1) lam := by
  have hSC := stronglyConvex_empiricalObjective_ridge lam S
  have h2lam : 0 < 2 * lam := by positivity
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := hessianOp_hessianInv hSC h2lam w v
  rw [hessianOp_empiricalObjective_ridge] at h1
  have h2 : ridgeFullOp (fun j ↦ (S j).1) lam
      (hessianInv (empiricalObjective ridgeLoss ridgeRegularizer lam S) w v) =
      (2⁻¹ : ℝ) • v := by
    calc ridgeFullOp (fun j ↦ (S j).1) lam
          (hessianInv (empiricalObjective ridgeLoss ridgeRegularizer lam S) w v)
        = (2⁻¹ : ℝ) • ((2 : ℝ) • ridgeFullOp (fun j ↦ (S j).1) lam)
            (hessianInv (empiricalObjective ridgeLoss ridgeRegularizer lam S) w v) := by
          simp [smul_smul]
      _ = (2⁻¹ : ℝ) • v := by rw [h1]
  have h3 := congr_arg (ridgeFullInv (fun j ↦ (S j).1) lam) h2
  rw [ridgeFullInv_ridgeFullOp _ hlam, map_smul] at h3
  exact h3

/-- Left-inverse identity `A_{i,t}⁻¹ (A_{i,t} v) = v` for `λ > 0` and `t ≤ 1`. -/
theorem ridgePathInv_ridgePathOp {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) (i : Fin N) {t : ℝ} (ht : t ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    ridgePathInv x lam i t (ridgePathOp x lam i t v) = v := by
  have hbij := bijective_of_coercive hlam (coercive_ridgePathOp_of_le_one x lam i ht)
  let e := LinearEquiv.ofBijective (ridgePathOp x lam i t).toLinearMap hbij
  have heq : ridgePathInv x lam i t =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    simpa [ridgePathInv, e] using dite_eq_left_of_eq_true (eq_true hbij)
  rw [heq]
  exact e.symm_apply_apply v

/-- Right-inverse identity `A_{i,t} (A_{i,t}⁻¹ v) = v` for `λ > 0` and `t ≤ 1`. -/
theorem ridgePathOp_ridgePathInv {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) (i : Fin N) {t : ℝ} (ht : t ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    ridgePathOp x lam i t (ridgePathInv x lam i t v) = v := by
  have hbij := bijective_of_coercive hlam (coercive_ridgePathOp_of_le_one x lam i ht)
  let e := LinearEquiv.ofBijective (ridgePathOp x lam i t).toLinearMap hbij
  have heq : ridgePathInv x lam i t =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    simpa [ridgePathInv, e] using dite_eq_left_of_eq_true (eq_true hbij)
  rw [heq]
  exact e.apply_symm_apply v

/-- Self-adjointness of `ridgePathInv` for `λ > 0` and `t ≤ 1`. -/
theorem inner_ridgePathInv_left {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) (i : Fin N) {t : ℝ} (ht : t ≤ 1) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪ridgePathInv x lam i t u, v⟫ = ⟪u, ridgePathInv x lam i t v⟫ := by
  conv_lhs => rw [← ridgePathOp_ridgePathInv x hlam i ht v]
  rw [← inner_ridgePathOp_left, ridgePathOp_ridgePathInv x hlam i ht u]

/-- Inverse coercivity `λ ‖A_{i,t}⁻¹ u‖² ≤ ⟨u, A_{i,t}⁻¹ u⟩` and norm bound
`λ ‖A_{i,t}⁻¹ u‖ ≤ ‖u‖` for `λ > 0` and `t ≤ 1`. -/
theorem coercive_ridgePathInv_of_le_one {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin N) {t : ℝ} (ht : t ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    lam * ‖ridgePathInv x lam i t u‖ ^ 2 ≤ ⟪u, ridgePathInv x lam i t u⟫ ∧
      lam * ‖ridgePathInv x lam i t u‖ ≤ ‖u‖ := by
  have hcoerc := coercive_ridgePathOp_of_le_one x lam i ht (ridgePathInv x lam i t u)
  rw [ridgePathOp_ridgePathInv x hlam i ht u] at hcoerc
  refine ⟨hcoerc, ?_⟩
  set w := ridgePathInv x lam i t u
  by_cases hw : w = 0
  · simp [hw]
  · exact le_of_mul_le_mul_right (by nlinarith [real_inner_le_norm u w]) (norm_pos_iff.mpr hw)

/-- Pointwise norm bound `‖A_{i,t}⁻¹ u‖ ≤ ‖u‖ / λ` for `λ > 0` and `t ≤ 1`. -/
theorem norm_ridgePathInv_apply_le {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin N) {t : ℝ} (ht : t ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖ridgePathInv x lam i t u‖ ≤ ‖u‖ / lam :=
  (le_div_iff₀' hlam).mpr (coercive_ridgePathInv_of_le_one x hlam i ht u).2

/-- Operator-norm bound `‖A_{i,t}⁻¹‖_op ≤ 1 / λ` for `λ > 0` and `t ≤ 1`. -/
theorem norm_ridgePathInv_le_of_le_one {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    ‖ridgePathInv x lam i t‖ ≤ 1 / lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [one_div_mul_eq_div]
  exact norm_ridgePathInv_apply_le x hlam i ht u

/-- Noise-weighted feature sum `u_{i,t}(η) := (∑_j η_j x_j) - t η_i x_i` along the deletion
path. -/
noncomputable def ridgePathNoiseVec {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) (η : Fin N → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin N, η j • x j) - t • (η i • x i)

@[simp]
theorem ridgePathNoiseVec_apply {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) (η : Fin N → ℝ) :
    ridgePathNoiseVec x i t η = (∑ j : Fin N, η j • x j) - t • (η i • x i) := by rfl

/-- Closed-form equation `ŵ - w_⋆ = A_0⁻¹ ((∑_j η_j x_j) - λ w_⋆)` for the full-sample ridge
estimator (`λ > 0`). -/
theorem fullMinimizer_ridge_sub_eq {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ) :
    fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star =
      ridgeFullInv x lam ((∑ j : Fin N, η j • x j) - lam • w_star) := by
  set S := ridgeSample x w_star η
  have hgrad0 : gradient (empiricalObjective ridgeLoss ridgeRegularizer lam S)
      (fullMinimizer ridgeLoss ridgeRegularizer lam S) = 0 := by
    rw [fullMinimizer_def]
    exact gradient_globalMinimizer (contDiff_empiricalObjective_ridge lam S)
      (stronglyConvex_empiricalObjective_ridge lam S) (by positivity)
  rw [gradient_empiricalObjective_ridge] at hgrad0
  set w_hat := fullMinimizer ridgeLoss ridgeRegularizer lam S
  have hA : ridgeFullOp x lam (w_hat - w_star) = (∑ j : Fin N, η j • x j) - lam • w_star := by
    have hhalf : (2⁻¹ : ℝ) •
        ((∑ j : Fin N, (2 * (⟪w_hat, (S j).1⟫ - (S j).2)) • (S j).1) + (2 * lam) • w_hat) = 0 := by
      rw [hgrad0, smul_zero]
    have hexpand : (2⁻¹ : ℝ) •
        ((∑ j : Fin N, (2 * (⟪w_hat, (S j).1⟫ - (S j).2)) • (S j).1) + (2 * lam) • w_hat) =
        ridgeFullOp x lam (w_hat - w_star) - ((∑ j : Fin N, η j • x j) - lam • w_star) := by
      have hsum_eq : (2⁻¹ : ℝ) • ∑ j : Fin N, (2 * (⟪w_hat, (S j).1⟫ - (S j).2)) • (S j).1 =
          (∑ j : Fin N, ⟪x j, w_hat - w_star⟫ • x j) - ∑ j : Fin N, η j • x j := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [S, ridgeSample_apply, inner_sub_right, real_inner_comm w_hat,
          real_inner_comm w_star, smul_smul, ← sub_smul]
        congr 1; ring
      rw [smul_add, hsum_eq, ridgeFullOp_apply, smul_sub, smul_smul,
        show (2⁻¹ : ℝ) * (2 * lam) = lam by ring]
      abel
    exact sub_eq_zero.mp (hexpand ▸ hhalf)
  have h := congr_arg (ridgeFullInv x lam) hA
  rwa [ridgeFullInv_ridgeFullOp x hlam] at h

/-- Exact deterministic formula `D = 2 ⟨ŵ - w_⋆, A_0⁻¹ ŵ⟩` for the ridge deletion descent
scalar (`λ > 0`). -/
theorem deletionDescentScalar_ridge_eq {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ) :
    deletionDescentScalar ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) =
      2 * ⟪fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star,
        ridgeFullInv x lam
          (fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η))⟫ := by
  set S := ridgeSample x w_star η
  set w_hat := fullMinimizer ridgeLoss ridgeRegularizer lam S
  have hgrad0 : gradient (empiricalObjective ridgeLoss ridgeRegularizer lam S) w_hat = 0 := by
    rw [show w_hat = globalMinimizer (empiricalObjective ridgeLoss ridgeRegularizer lam S) from
      fullMinimizer_def _ _ _ _]
    exact gradient_globalMinimizer (contDiff_empiricalObjective_ridge lam S)
      (stronglyConvex_empiricalObjective_ridge lam S) (by positivity)
  rw [gradient_empiricalObjective_ridge] at hgrad0
  have hsum : ∑ j : Fin N, gradient (fun u ↦ ridgeLoss u (S j)) w_hat =
      -((2 * lam) • w_hat) := by
    have hsum' := eq_neg_of_add_eq_zero_left hgrad0
    calc ∑ j : Fin N, gradient (fun u ↦ ridgeLoss u (S j)) w_hat
        = ∑ j : Fin N, (2 * (⟪w_hat, (S j).1⟫ - (S j).2)) • (S j).1 :=
          Finset.sum_congr rfl fun j _ ↦ gradient_ridgeLoss (S j) w_hat
      _ = -((2 * lam) • w_hat) := hsum'
  have hsmul : (-1 / lam) • ∑ j : Fin N, gradient (fun u ↦ ridgeLoss u (S j)) w_hat =
      (2 : ℝ) • w_hat := by
    rw [hsum, smul_neg, smul_smul, ← neg_smul,
      show -((-1 / lam) * (2 * lam)) = 2 by field_simp [hlam.ne']]
  rw [deletionDescentScalar_def, gradient_testRisk_ridgeLoss hTest, hsmul,
    hessianInv_empiricalObjective_ridge hlam S w_hat]
  have hxS : (fun j : Fin N ↦ (S j).1) = x := by funext j; simp [S, ridgeSample_apply]
  rw [hxS, smul_apply, map_smul, smul_smul,
    show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul, real_inner_smul_left]

/-- Spectral expansion of `deletionDescentScalar` for ridge regression (`λ > 0`):
`D = 2 ∑_j (μ_j + λ)⁻³ (Z_j - λ w̃_j) (Z_j + μ_j w̃_j)` where `Z_j = ⟨u_j, ∑_k η_k x_k⟩` and
`w̃_j = ⟨u_j, w_⋆⟩`. -/
theorem deletionDescentScalar_ridge_eq_sum_eigenvectorBasis {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ) :
    let hM := ridgeGramMatrix_isHermitian x
    let u := hM.eigenvectorBasis
    let z := ∑ k : Fin N, η k • x k
    deletionDescentScalar ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) =
      2 * ∑ j : Fin d,
        (hM.eigenvalues j + lam)⁻¹ ^ 3 *
          (⟪u j, z⟫ - lam * ⟪u j, w_star⟫) * (⟪u j, z⟫ + hM.eigenvalues j * ⟪u j, w_star⟫) := by
  intro hM u z
  set w_hat := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η)
  have hsub := fullMinimizer_ridge_sub_eq x w_star hlam η
  change w_hat - w_star = ridgeFullInv x lam (z - lam • w_star) at hsub
  have hw_sub : ∀ j : Fin d, ⟪u j, w_hat - w_star⟫ =
      (hM.eigenvalues j + lam)⁻¹ * (⟪u j, z⟫ - lam * ⟪u j, w_star⟫) := fun j ↦ by
    rw [hsub, inner_eigenvectorBasis_ridgeFullInv x hlam j, inner_sub_right, real_inner_smul_right]
  have hw_hat : ∀ j : Fin d, ⟪u j, w_hat⟫ =
      (hM.eigenvalues j + lam)⁻¹ * (⟪u j, z⟫ + hM.eigenvalues j * ⟪u j, w_star⟫) := fun j ↦ by
    have hpos : hM.eigenvalues j + lam ≠ 0 :=
      (add_pos_of_nonneg_of_pos (eigenvalues_ridgeGramMatrix_nonneg x j) hlam).ne'
    have hsplit : ⟪u j, w_hat⟫ = ⟪u j, w_hat - w_star⟫ + ⟪u j, w_star⟫ := by
      rw [← inner_add_right, sub_add_cancel]
    rw [hsplit, hw_sub j]; field_simp [hpos]; ring
  rw [deletionDescentScalar_ridge_eq hTest x hlam η,
    inner_ridgeFullInv_eq_sum_eigenvectorBasis x hlam]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hw_sub j, hw_hat j]; ring

private theorem pathMinimizer_ridge_open_eq {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ) (i : Fin N)
    {t : ℝ} (ht : t < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)))
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : ridgePathOp x lam i t (w - w_star) = ridgePathNoiseVec x i t η - lam • w_star) :
    w = pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t := by
  set S := ridgeSample x w_star η
  have hC2 := contDiff_pathObjective_ridge lam S i t
  have hSC : IsStronglyConvexHessian (pathObjective ridgeLoss ridgeRegularizer lam S i t) lam := by
    apply stronglyConvex_pathObjective_ridge_open hlam S i
    simpa [S] using ht
  rw [pathMinimizer_def, eq_globalMinimizer_iff_gradient_eq_zero hC2 hSC hlam]
  rw [gradient_pathObjective_ridge]
  have h2 : gradient (empiricalObjective ridgeLoss ridgeRegularizer lam S) w -
      t • ((2 * (⟪w, (S i).1⟫ - (S i).2)) • (S i).1) =
      (2 : ℝ) • (ridgePathOp x lam i t (w - w_star) -
        (ridgePathNoiseVec x i t η - lam • w_star)) := by
    rw [gradient_empiricalObjective_ridge, ridgePathOp_apply, ridgePathNoiseVec_apply]
    have hsum_eq : (∑ j : Fin N, (2 * (⟪w, (S j).1⟫ - (S j).2)) • (S j).1) =
        (2 : ℝ) • ((∑ j : Fin N, ⟪x j, w - w_star⟫ • x j) - ∑ j : Fin N, η j • x j) := by
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [S, ridgeSample_apply, inner_sub_right, real_inner_comm w,
        real_inner_comm w_star, smul_smul, ← sub_smul]
      congr 1
      ring
    have hi_eq : t • ((2 * (⟪w, (S i).1⟫ - (S i).2)) • (S i).1) =
        (2 : ℝ) • (t • (⟪x i, w - w_star⟫ • x i) - t • (η i • x i)) := by
      simp only [S, ridgeSample_apply, inner_sub_right, real_inner_comm w,
        real_inner_comm w_star, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [hsum_eq, hi_eq]
    simp only [smul_add, smul_sub, smul_smul, mul_comm (2 : ℝ) lam]
    abel
  rw [h2, hw, sub_self, smul_zero]

/-- Linear optimality system `A_{i,t} (w_i(t) - w_⋆) = u_{i,t}(η) - λ w_⋆` along the deletion
path (`λ > 0`, `t ≤ 1`). -/
theorem ridgePathOp_pathMinimizer_sub_eq {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    ridgePathOp x lam i t
        (pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t - w_star) =
      ridgePathNoiseVec x i t η - lam • w_star := by
  set w_cand := w_star + ridgePathInv x lam i t (ridgePathNoiseVec x i t η - lam • w_star)
  have hcand : ridgePathOp x lam i t (w_cand - w_star) =
      ridgePathNoiseVec x i t η - lam • w_star := by
    dsimp only [w_cand]
    rw [add_sub_cancel_left, ridgePathOp_ridgePathInv x hlam i ht]
  have ht_open : t < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)) := by
    have : 0 < lam / (2 * (‖x i‖ ^ 2 + 1)) := by positivity
    linarith
  have heq := pathMinimizer_ridge_open_eq x w_star hlam η i ht_open hcand
  rwa [← heq]

/-- Closed-form formula `w_i(t) - w_⋆ = A_{i,t}⁻¹ (u_{i,t}(η) - λ w_⋆)` for `λ > 0` and
`t ≤ 1`. -/
theorem pathMinimizer_ridge_sub_eq {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t - w_star =
      ridgePathInv x lam i t (ridgePathNoiseVec x i t η - lam • w_star) := by
  have h := ridgePathOp_pathMinimizer_sub_eq x w_star hlam η i ht
  have h2 := congr_arg (ridgePathInv x lam i t) h
  rwa [ridgePathInv_ridgePathOp x hlam i ht] at h2

/-! ### Sherman–Morrison Rational Representation and Derivatives of `pathTestLoss` -/

/-- Leverage score `s_{i,0} := ⟨x_i, A_0⁻¹ x_i⟩` satisfies `0 ≤ s_{i,0} < 1` whenever `λ > 0`. -/
theorem leverage_ridgeFullInv_bounds {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin N) :
    0 ≤ ⟪x i, ridgeFullInv x lam (x i)⟫ ∧ ⟪x i, ridgeFullInv x lam (x i)⟫ < 1 := by
  set v₀ := ridgeFullInv x lam (x i)
  set s₀ := ⟪x i, v₀⟫
  have hAv₀ : ridgeFullOp x lam v₀ = x i := ridgeFullOp_ridgeFullInv x hlam (x i)
  have hquad : s₀ = (∑ j ∈ Finset.univ.erase i, ⟪x j, v₀⟫ ^ 2) + s₀ ^ 2 + lam * ‖v₀‖ ^ 2 := by
    have h0 := inner_ridgePathOp_self x lam i 0 v₀
    rw [ridgePathOp_zero, hAv₀] at h0
    simpa [s₀] using h0
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ⟪x j, v₀⟫ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn : 0 ≤ s₀ := by nlinarith [sq_nonneg s₀, sq_nonneg ‖v₀‖]
  refine ⟨hnn, ?_⟩
  by_contra hge
  have hs1 : 1 ≤ s₀ := not_lt.mp hge
  have hsq_ge : s₀ ≤ s₀ ^ 2 := by nlinarith
  have hv0_sq : ‖v₀‖ ^ 2 ≤ 0 := by
    have : lam * ‖v₀‖ ^ 2 ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this hlam
  have hv0 : v₀ = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg v₀])
  have hs0_zero : s₀ = 0 := by simp [s₀, hv0]
  linarith

/-- Rank-one Sherman–Morrison formula for `pathMinimizer` on the open domain around `(-∞, 1]`. -/
theorem pathMinimizer_ridge_sherman_morrison {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ) (i : Fin N)
    {t : ℝ} (ht_open : t < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)))
    (hts : t * ⟪x i, ridgeFullInv x lam (x i)⟫ < 1) :
    let d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
    let v₀ := ridgeFullInv x lam (x i)
    let s₀ := ⟪x i, v₀⟫
    let r₀ := ⟪d₀, x i⟫ - η i
    pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t - w_star =
      d₀ + (t / (1 - t * s₀) * r₀) • v₀ := by
  intro d₀ v₀ s₀ r₀
  have hden : 1 - t * s₀ ≠ 0 := by linarith
  have hd0_eq : ridgeFullOp x lam d₀ = (∑ j : Fin N, η j • x j) - lam • w_star := by
    dsimp [d₀]
    rw [fullMinimizer_ridge_sub_eq x w_star hlam η, ridgeFullOp_ridgeFullInv x hlam]
  have hv0_eq : ridgeFullOp x lam v₀ = x i := ridgeFullOp_ridgeFullInv x hlam (x i)
  set c := t / (1 - t * s₀) * r₀
  have hA : ridgePathOp x lam i t ((w_star + (d₀ + c • v₀)) - w_star) =
      ridgePathNoiseVec x i t η - lam • w_star := by
    rw [add_sub_cancel_left, ridgePathOp_def, sub_apply, map_add, map_smul,
      hd0_eq, hv0_eq]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_add_right, real_inner_smul_right, ridgePathNoiseVec_apply]
    have hsc : c * (1 - t * s₀) - t * ⟪x i, d₀⟫ = -(t * η i) := by
      have hc1 : c * (1 - t * s₀) = t * r₀ := by
        dsimp [c]; field_simp
      rw [hc1]
      dsimp [r₀]
      rw [real_inner_comm d₀ (x i)]
      ring
    ext a
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ha := congr_arg (· * x i a) hsc
    dsimp at ha
    dsimp [s₀] at ha ⊢
    linarith
  have heq := pathMinimizer_ridge_open_eq x w_star hlam η i ht_open hA
  rw [← heq, add_sub_cancel_left]

private theorem sherman_morrison_open_nhd {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin N) :
    IsOpen {s : ℝ | s < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)) ∧
      s * ⟪x i, ridgeFullInv x lam (x i)⟫ < 1} ∧
    ∀ t ≤ (1 : ℝ), t ∈ {s : ℝ | s < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)) ∧
      s * ⟪x i, ridgeFullInv x lam (x i)⟫ < 1} := by
  refine ⟨(isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const), fun t ht ↦ ⟨?_, ?_⟩⟩
  · have : 0 < lam / (2 * (‖x i‖ ^ 2 + 1)) := by positivity
    linarith
  · obtain ⟨hs0_nn, hs0_lt⟩ := leverage_ridgeFullInv_bounds x hlam i
    by_cases ht0 : t ≤ 0
    · have : t * ⟪x i, ridgeFullInv x lam (x i)⟫ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ht0 hs0_nn
      linarith
    · nlinarith

/-- Exact rational formula for `pathTestLoss` on the open domain around `(-∞, 1]`. -/
theorem pathTestLoss_ridge_eq_quad_rational {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht_open : t < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)))
    (hts : t * ⟪x i, ridgeFullInv x lam (x i)⟫ < 1) :
    let d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
    let v₀ := ridgeFullInv x lam (x i)
    let s₀ := ⟪x i, v₀⟫
    let r₀ := ⟪d₀, x i⟫ - η i
    let φ := t / (1 - t * s₀)
    pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i t =
      ‖d₀‖ ^ 2 + 2 * r₀ * ⟪d₀, v₀⟫ * φ + r₀ ^ 2 * ‖v₀‖ ^ 2 * φ ^ 2 := by
  intro d₀ v₀ s₀ r₀ φ
  rw [pathTestLoss_apply, testRisk_ridgeLoss_eq hTest,
    pathMinimizer_ridge_sherman_morrison x w_star hlam η i ht_open hts]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  dsimp [φ]
  ring

private theorem hasDerivAt_rational_phi (s₀ t : ℝ) (hden : 1 - t * s₀ ≠ 0) :
    HasDerivAt (fun s ↦ s / (1 - s * s₀)) (1 / (1 - t * s₀) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * s₀) (-s₀) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const s₀)).congr_deriv (by ring)
  exact ((hasDerivAt_id t).div h1 hden).congr_deriv (by simp only [id_eq]; field_simp; ring)

private theorem hasDerivAt_rational_phi_deriv (s₀ t : ℝ) (hden : 1 - t * s₀ ≠ 0) :
    HasDerivAt (fun s ↦ 1 / (1 - s * s₀) ^ 2) (2 * s₀ / (1 - t * s₀) ^ 3) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * s₀) (-s₀) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const s₀)).congr_deriv (by ring)
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s * s₀) ^ 2) (2 * (1 - t * s₀) * (-s₀)) t :=
    (h1.pow 2).congr_deriv (by ring)
  simp_rw [one_div]
  exact (hpow.inv (pow_ne_zero 2 hden)).congr_deriv (by field_simp)

/-- First derivative of `pathTestLoss` on the open domain around `(-∞, 1]`. -/
theorem hasDerivAt_pathTestLoss_ridge_open {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht_open : t < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)))
    (hts : t * ⟪x i, ridgeFullInv x lam (x i)⟫ < 1) :
    let d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
    let v₀ := ridgeFullInv x lam (x i)
    let s₀ := ⟪x i, v₀⟫
    let r₀ := ⟪d₀, x i⟫ - η i
    HasDerivAt (pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i)
      (2 * r₀ * ⟪d₀, v₀⟫ * (1 / (1 - t * s₀) ^ 2) +
        2 * (r₀ ^ 2 * ‖v₀‖ ^ 2) * (t / (1 - t * s₀)) * (1 / (1 - t * s₀) ^ 2)) t := by
  intro d₀ v₀ s₀ r₀
  obtain ⟨hU_open, _⟩ := sherman_morrison_open_nhd x hlam i
  have htU : t ∈ {s : ℝ | s < 1 + lam / (2 * (‖x i‖ ^ 2 + 1)) ∧ s * s₀ < 1} := ⟨ht_open, hts⟩
  have hev : pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i =ᶠ[
      nhds t] fun s ↦
      ‖d₀‖ ^ 2 + 2 * r₀ * ⟪d₀, v₀⟫ * (s / (1 - s * s₀)) +
        r₀ ^ 2 * ‖v₀‖ ^ 2 * (s / (1 - s * s₀)) ^ 2 := by
    filter_upwards [hU_open.mem_nhds htU] with s hs
    exact pathTestLoss_ridge_eq_quad_rational hTest x hlam η i hs.1 hs.2
  have hden : 1 - t * s₀ ≠ 0 := by linarith
  have hphi := hasDerivAt_rational_phi s₀ t hden
  have hphi2 : HasDerivAt (fun s ↦ (s / (1 - s * s₀)) ^ 2)
      (2 * (t / (1 - t * s₀)) * (1 / (1 - t * s₀) ^ 2)) t :=
    (hphi.pow 2).congr_deriv (by ring)
  have hd := ((hasDerivAt_const t (‖d₀‖ ^ 2)).add (hphi.const_mul (2 * r₀ * ⟪d₀, v₀⟫))).add
    (hphi2.const_mul (r₀ ^ 2 * ‖v₀‖ ^ 2))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- First derivative of `pathTestLoss` at `t = 0`:
`f_i'(0) = 2 (⟨ŵ - w_⋆, x_i⟩ - η_i) ⟨ŵ - w_⋆, A_0⁻¹ x_i⟩`. -/
theorem hasDerivAt_pathTestLoss_ridge_zero {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) :
    let d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
    HasDerivAt (pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i)
      (2 * (⟪d₀, x i⟫ - η i) * ⟪d₀, ridgeFullInv x lam (x i)⟫) 0 := by
  intro d₀
  obtain ⟨_, hmem⟩ := sherman_morrison_open_nhd x hlam i
  obtain ⟨h0_open, h0_s⟩ := hmem 0 zero_le_one
  have hd := hasDerivAt_pathTestLoss_ridge_open hTest x hlam η i h0_open h0_s
  refine hd.congr_deriv ?_
  dsimp only [d₀]
  simp

/-- First derivative of `pathTestLoss` for all `t ≤ 1` (`λ > 0`). -/
theorem hasDerivAt_pathTestLoss_ridge_of_le_one {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    let d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
    let v₀ := ridgeFullInv x lam (x i)
    let s₀ := ⟪x i, v₀⟫
    let r₀ := ⟪d₀, x i⟫ - η i
    HasDerivAt (pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i)
      (2 * r₀ * ⟪d₀, v₀⟫ * (1 / (1 - t * s₀) ^ 2) +
        2 * (r₀ ^ 2 * ‖v₀‖ ^ 2) * (t / (1 - t * s₀)) * (1 / (1 - t * s₀) ^ 2)) t := by
  obtain ⟨_, hmem⟩ := sherman_morrison_open_nhd x hlam i
  obtain ⟨ht_open, hts⟩ := hmem t ht
  exact hasDerivAt_pathTestLoss_ridge_open hTest x hlam η i ht_open hts

/-- Derivative of `t ↦ f_i'(t)` for all `t ≤ 1` (`λ > 0`). -/
theorem hasDerivAt_deriv_pathTestLoss_ridge_of_le_one {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    let d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
    let v₀ := ridgeFullInv x lam (x i)
    let s₀ := ⟪x i, v₀⟫
    let r₀ := ⟪d₀, x i⟫ - η i
    HasDerivAt
      (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i))
      (2 * r₀ * ⟪d₀, v₀⟫ * (2 * s₀ / (1 - t * s₀) ^ 3) +
        2 * (r₀ ^ 2 * ‖v₀‖ ^ 2) *
          (1 / (1 - t * s₀) ^ 2 * (1 / (1 - t * s₀) ^ 2) +
            t / (1 - t * s₀) * (2 * s₀ / (1 - t * s₀) ^ 3)))
      t := by
  intro d₀ v₀ s₀ r₀
  obtain ⟨hU_open, hU_mem⟩ := sherman_morrison_open_nhd x hlam i
  have htU := hU_mem t ht
  have hev1 : deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
      (ridgeSample x w_star η) i) =ᶠ[nhds t] fun s ↦
      2 * r₀ * ⟪d₀, v₀⟫ * (1 / (1 - s * s₀) ^ 2) +
        2 * (r₀ ^ 2 * ‖v₀‖ ^ 2) * ((s / (1 - s * s₀)) * (1 / (1 - s * s₀) ^ 2)) := by
    filter_upwards [hU_open.mem_nhds htU] with s hs
    rw [(hasDerivAt_pathTestLoss_ridge_open hTest x hlam η i hs.1 hs.2).deriv]
    ring
  have hden : 1 - t * s₀ ≠ 0 := by linarith [htU.2]
  have hphi := hasDerivAt_rational_phi s₀ t hden
  have hphi' := hasDerivAt_rational_phi_deriv s₀ t hden
  have hprod := hphi.mul hphi'
  have hd2 := (hphi'.const_mul (2 * r₀ * ⟪d₀, v₀⟫)).add
    (hprod.const_mul (2 * (r₀ ^ 2 * ‖v₀‖ ^ 2)))
  exact hd2.congr_of_eventuallyEq hev1

/-- Second derivative of `pathTestLoss` for `t ≤ 1` (`λ > 0`), in operator form along
`(v_t, s_t, r_t)`. -/
theorem deriv2_pathTestLoss_ridge_eq {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    let v_t := ridgePathInv x lam i t (x i)
    let s_t := ⟪x i, v_t⟫
    let r_t := ⟪v_t, ridgePathNoiseVec x i t η - lam • w_star⟫ - η i
    deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i)) t =
      2 * (r_t ^ 2 * ‖v_t‖ ^ 2 + 2 * r_t * s_t *
        ⟪pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t - w_star,
          v_t⟫) := by
  intro v_t s_t r_t
  set d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
  set v₀ := ridgeFullInv x lam (x i)
  set s₀ := ⟪x i, v₀⟫
  set r₀ := ⟪d₀, x i⟫ - η i
  obtain ⟨_, hU_mem⟩ := sherman_morrison_open_nhd x hlam i
  have htU := hU_mem t ht
  have hden : 1 - t * s₀ ≠ 0 := by linarith [htU.2]
  rw [(hasDerivAt_deriv_pathTestLoss_ridge_of_le_one hTest x hlam η i ht).deriv]
  have hv_t : v_t = (1 - t * s₀)⁻¹ • v₀ := by
    have hA : ridgePathOp x lam i t ((1 - t * s₀)⁻¹ • v₀) = x i := by
      rw [map_smul, ridgePathOp_def, sub_apply, ridgeFullOp_ridgeFullInv x hlam]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      dsimp [s₀] at hden ⊢
      rw [smul_sub, smul_smul, smul_smul, ← sub_smul]
      have hsc : (1 - t * ⟪x i, v₀⟫)⁻¹ - (1 - t * ⟪x i, v₀⟫)⁻¹ * t * ⟪x i, v₀⟫ = 1 := by
        field_simp
      rw [hsc, one_smul]
    dsimp [v_t]
    have h2 := (congr_arg (ridgePathInv x lam i t) hA).symm
    rwa [ridgePathInv_ridgePathOp x hlam i ht] at h2
  have hs_t : s_t = s₀ / (1 - t * s₀) := by
    dsimp [s_t]; rw [hv_t, real_inner_smul_right]; ring
  have hw_t : pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t - w_star =
      d₀ + (t / (1 - t * s₀) * r₀) • v₀ :=
    pathMinimizer_ridge_sherman_morrison x w_star hlam η i htU.1 htU.2
  have hr_t : r_t = r₀ / (1 - t * s₀) := by
    have hinner : ⟪v_t, ridgePathNoiseVec x i t η - lam • w_star⟫ =
        ⟪pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t - w_star,
          x i⟫ := by
      dsimp [v_t]
      rw [inner_ridgePathInv_left x hlam i ht, real_inner_comm (x i),
        ← pathMinimizer_ridge_sub_eq x w_star hlam η i ht]
    dsimp [r_t]
    rw [hinner, hw_t, inner_add_left, real_inner_smul_left, real_inner_comm (x i) v₀]
    have hden' : 1 - t * ⟪x i, v₀⟫ ≠ 0 := hden
    dsimp [r₀, s₀]
    field_simp [hden']
    ring
  rw [hw_t, hv_t, hs_t, hr_t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hden' : 1 - t * ⟪x i, v₀⟫ ≠ 0 := hden
  change
    2 * r₀ * ⟪d₀, v₀⟫ * (2 * s₀ / (1 - t * s₀) ^ 3) +
      2 * (r₀ ^ 2 * ‖v₀‖ ^ 2) *
        (1 / (1 - t * s₀) ^ 2 * (1 / (1 - t * s₀) ^ 2) +
          t / (1 - t * s₀) * (2 * s₀ / (1 - t * s₀) ^ 3)) =
    2 * ((r₀ / (1 - t * s₀)) ^ 2 * ((1 - t * s₀)⁻¹ ^ 2 * ‖v₀‖ ^ 2) +
      2 * (r₀ / (1 - t * s₀)) * (s₀ / (1 - t * s₀)) *
        ((1 - t * s₀)⁻¹ * ⟪d₀, v₀⟫ + t / (1 - t * s₀) * r₀ * ((1 - t * s₀)⁻¹ * ‖v₀‖ ^ 2)))
  have halg : ∀ a b s' r' t' : ℝ, 1 - t' * s' ≠ 0 →
      2 * r' * a * (2 * s' / (1 - t' * s') ^ 3) +
        2 * (r' ^ 2 * b) *
          (1 / (1 - t' * s') ^ 2 * (1 / (1 - t' * s') ^ 2) +
            t' / (1 - t' * s') * (2 * s' / (1 - t' * s') ^ 3)) =
      2 * ((r' / (1 - t' * s')) ^ 2 * ((1 - t' * s')⁻¹ ^ 2 * b) +
        2 * (r' / (1 - t' * s')) * (s' / (1 - t' * s')) *
          ((1 - t' * s')⁻¹ * a + t' / (1 - t' * s') * r' * ((1 - t' * s')⁻¹ * b))) := by
    intro a b s' r' t' hne
    field_simp [hne]
    ring
  exact halg ⟪d₀, v₀⟫ (‖v₀‖ ^ 2) s₀ r₀ t hden'

/-- Continuity of `t ↦ f_i''(t)` on `[0, 1]` for ridge regression (`λ > 0`). -/
theorem continuousOn_deriv_deriv_pathTestLoss_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) :
    ContinuousOn
      (deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i)))
      (Set.Icc (0 : ℝ) 1) := by
  set d₀ := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
  set v₀ := ridgeFullInv x lam (x i)
  set s₀ := ⟪x i, v₀⟫
  set r₀ := ⟪d₀, x i⟫ - η i
  obtain ⟨_, hU_mem⟩ := sherman_morrison_open_nhd x hlam i
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t * s₀ ≠ 0 := fun t ht ↦ by
    linarith [(hU_mem t ht.2).2]
  let g : ℝ → ℝ := fun t ↦
    2 * r₀ * ⟪d₀, v₀⟫ * (2 * s₀ / (1 - t * s₀) ^ 3) +
      2 * (r₀ ^ 2 * ‖v₀‖ ^ 2) *
        (1 / (1 - t * s₀) ^ 2 * (1 / (1 - t * s₀) ^ 2) +
          t / (1 - t * s₀) * (2 * s₀ / (1 - t * s₀) ^ 3))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have hden_cont : ContinuousOn (fun t : ℝ ↦ 1 - t * s₀) (Set.Icc 0 1) :=
      continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
    have h1 : ContinuousOn (fun t : ℝ ↦ 1 / (1 - t * s₀) ^ 2) (Set.Icc 0 1) :=
      continuousOn_const.div (hden_cont.pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
    have h2 : ContinuousOn (fun t : ℝ ↦ 2 * s₀ / (1 - t * s₀) ^ 3) (Set.Icc 0 1) :=
      continuousOn_const.div (hden_cont.pow 3) fun t ht ↦ pow_ne_zero 3 (hne t ht)
    have h3 : ContinuousOn (fun t : ℝ ↦ t / (1 - t * s₀)) (Set.Icc 0 1) :=
      continuousOn_id.div hden_cont hne
    exact (continuousOn_const.mul h2).add
      (continuousOn_const.mul ((h1.mul h1).add (h3.mul h2)))
  refine hg_cont.congr fun t ht ↦ ?_
  exact (hasDerivAt_deriv_pathTestLoss_ridge_of_le_one hTest x hlam η i ht.2).deriv

/-- Second-order Taylor identity with integral remainder on `[0, 1]` for the ridge deletion-path
test loss: `f_i(1) - f_i(0) = f_i'(0) + ∫ t in (0 : ℝ)..1, (1 - t) f_i''(t) dt`. -/
theorem pathTestLoss_sub_eq_integral_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ)
    (i : Fin N) :
    pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i 1 -
        pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i 0 =
      deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i) 0 +
        ∫ t in (0 : ℝ)..1, (1 - t) *
          deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
            (ridgeSample x w_star η) i)) t := by
  let f := pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i
  have hf_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (deriv f t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hasDerivAt_pathTestLoss_ridge_of_le_one hTest x hlam η i ht.2).differentiableAt
      |>.hasDerivAt
  have hf'_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hasDerivAt_deriv_pathTestLoss_ridge_of_le_one hTest x hlam η i ht.2).differentiableAt
      |>.hasDerivAt
  have hf''_cont : ContinuousOn (deriv (deriv f)) (Set.Icc 0 1) :=
    continuousOn_deriv_deriv_pathTestLoss_ridge hTest x hlam η i
  have hf''_int : IntervalIntegrable (deriv (deriv f)) volume 0 1 :=
    hf''_cont.intervalIntegrable_of_Icc zero_le_one
  have hf'_cont : ContinuousOn (deriv f) (Set.Icc 0 1) := fun t ht ↦
    (hf'_deriv t (by rwa [Set.uIcc_of_le zero_le_one])).continuousAt.continuousWithinAt
  have hf'_int : IntervalIntegrable (deriv f) volume 0 1 :=
    hf'_cont.intervalIntegrable_of_Icc zero_le_one
  have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hf'_deriv
    intervalIntegrable_const hf''_int
  have hftc : ∫ t in (0 : ℝ)..1, deriv f t = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf'_int
  simp only [sub_self, zero_mul, sub_zero, one_mul, zero_sub, neg_mul,
    intervalIntegral.integral_neg, sub_neg_eq_add] at hibp
  linarith

end Papers.arxiv_2605_00298
