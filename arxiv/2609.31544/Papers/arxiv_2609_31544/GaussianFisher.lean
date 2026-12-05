module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_31544.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gaussian Fisher Information Correspondence for Stimulus-Dependent Affine Flows

This module formalizes entrywise matrix derivatives, scalar and multivariate Gaussian Fisher
information functionals, linear Fisher information, matrix perturbation asymptotic estimates,
and the local Gaussian Fisher curvature expansion of Jeffreys divergence from Zeyuan Ye and
Xue-Xin Wei, *A Flow Matching Framework for Neural Representational Dissimilarity*
(`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.matrixDeriv`, `Papers.arxiv_2609_31544.matrixPartialDeriv`,
  `Papers.arxiv_2609_31544.gaussianFisherInfo`,
  `Papers.arxiv_2609_31544.gaussianFisherMatrix`,
  `Papers.arxiv_2609_31544.linearFisherInfo`: entrywise matrix derivatives, scalar and
  multivariate Gaussian Fisher information, and linear Fisher information.
- `Papers.arxiv_2609_31544.inv_mul_add_inv_mul_sub_two_smul_one`,
  `Papers.arxiv_2609_31544.flowJeffreysReal_sub_gaussianFisherInfo_isBigO`,
  `Papers.arxiv_2609_31544.tendsto_flowJeffreysReal_div_sq_gaussianFisherInfo`,
  `Papers.arxiv_2609_31544.flowJeffreysReal_sub_gaussianFisherMatrix_isBigO`: exact covariance
  trace factorization and scalar/vector Gaussian Fisher curvature expansions.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A: `\label{prop:app-fm-gaussian-fisher}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Asymptotics Filter InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Matrix Derivatives and Local Fisher Information Functionals -/

section MatrixDerivativesAndFisherInfo

/-- Entrywise derivative $\theta \mapsto M'(\theta)$ of a matrix-valued curve
`M : ℝ → Matrix ι ι ℝ`. -/
def matrixDeriv {ι : Type*} (M : ℝ → Matrix ι ι ℝ) (θ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ deriv (fun ξ ↦ M ξ i j) θ

lemma matrixDeriv_def {ι : Type*} (M : ℝ → Matrix ι ι ℝ) (θ : ℝ) :
    matrixDeriv M θ = Matrix.of fun i j ↦ deriv (fun ξ ↦ M ξ i j) θ := by rfl

@[simp, grind =]
theorem matrixDeriv_apply {ι : Type*} (M : ℝ → Matrix ι ι ℝ) (θ : ℝ) (i j : ι) :
    matrixDeriv M θ i j = deriv (fun ξ ↦ M ξ i j) θ := by rfl

/-- Entrywise coordinate partial derivative $\partial_k M(\theta)$ of a matrix-valued field
`M : (κ → ℝ) → Matrix ι ι ℝ` along the $k$-th standard basis vector. -/
def matrixPartialDeriv {κ ι : Type*} [DecidableEq κ]
    (M : (κ → ℝ) → Matrix ι ι ℝ) (θ : κ → ℝ) (k : κ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun ξ ↦ M ξ i j) θ (Pi.single k 1)

lemma matrixPartialDeriv_def {κ ι : Type*} [DecidableEq κ]
    (M : (κ → ℝ) → Matrix ι ι ℝ) (θ : κ → ℝ) (k : κ) :
    matrixPartialDeriv M θ k =
      Matrix.of fun i j ↦ fderiv ℝ (fun ξ ↦ M ξ i j) θ (Pi.single k 1) := by rfl

@[simp, grind =]
theorem matrixPartialDeriv_apply {κ ι : Type*} [DecidableEq κ]
    (M : (κ → ℝ) → Matrix ι ι ℝ) (θ : κ → ℝ) (k : κ) (i j : ι) :
    matrixPartialDeriv M θ k i j = fderiv ℝ (fun ξ ↦ M ξ i j) θ (Pi.single k 1) := by rfl

/-- Scalar Gaussian Fisher information
$J_{\mathrm{Gauss}}(\theta) = \mu'(\theta)^\top S(\theta)^{-1} \mu'(\theta) +
\frac{1}{2} \mathrm{tr}\!\left(S(\theta)^{-1} S'(\theta) S(\theta)^{-1} S'(\theta)\right)$. -/
def gaussianFisherInfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) (θ : ℝ) : ℝ :=
  ⟪deriv μ θ, (S θ)⁻¹.toEuclideanLin (deriv μ θ)⟫ +
    (2 : ℝ)⁻¹ * ((S θ)⁻¹ * matrixDeriv S θ * (S θ)⁻¹ * matrixDeriv S θ).trace

lemma gaussianFisherInfo_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) (θ : ℝ) :
    gaussianFisherInfo μ S θ =
      ⟪deriv μ θ, (S θ)⁻¹.toEuclideanLin (deriv μ θ)⟫ +
        (2 : ℝ)⁻¹ * ((S θ)⁻¹ * matrixDeriv S θ * (S θ)⁻¹ * matrixDeriv S θ).trace := by rfl

/-- Multivariate Gaussian Fisher information matrix with $(k, l)$-entry
$(\partial_k \mu_\theta)^\top S_\theta^{-1} (\partial_l \mu_\theta) +
\frac{1}{2} \mathrm{tr}\!\left(S_\theta^{-1} (\partial_k S_\theta) S_\theta^{-1}
(\partial_l S_\theta)\right)$. -/
def gaussianFisherMatrix {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (μ : (κ → ℝ) → EuclideanSpace ℝ ι) (S : (κ → ℝ) → Matrix ι ι ℝ) (θ : κ → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun k l ↦
    ⟪fderiv ℝ μ θ (Pi.single k 1), (S θ)⁻¹.toEuclideanLin (fderiv ℝ μ θ (Pi.single l 1))⟫ +
      (2 : ℝ)⁻¹ *
        ((S θ)⁻¹ * matrixPartialDeriv S θ k * (S θ)⁻¹ * matrixPartialDeriv S θ l).trace

lemma gaussianFisherMatrix_def {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (μ : (κ → ℝ) → EuclideanSpace ℝ ι) (S : (κ → ℝ) → Matrix ι ι ℝ) (θ : κ → ℝ) :
    gaussianFisherMatrix μ S θ = Matrix.of fun k l ↦
      ⟪fderiv ℝ μ θ (Pi.single k 1), (S θ)⁻¹.toEuclideanLin (fderiv ℝ μ θ (Pi.single l 1))⟫ +
        (2 : ℝ)⁻¹ *
          ((S θ)⁻¹ * matrixPartialDeriv S θ k * (S θ)⁻¹ * matrixPartialDeriv S θ l).trace :=
  by rfl

@[simp, grind =]
theorem gaussianFisherMatrix_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (μ : (κ → ℝ) → EuclideanSpace ℝ ι) (S : (κ → ℝ) → Matrix ι ι ℝ) (θ : κ → ℝ) (k l : κ) :
    gaussianFisherMatrix μ S θ k l =
      ⟪fderiv ℝ μ θ (Pi.single k 1), (S θ)⁻¹.toEuclideanLin (fderiv ℝ μ θ (Pi.single l 1))⟫ +
        (2 : ℝ)⁻¹ *
          ((S θ)⁻¹ * matrixPartialDeriv S θ k * (S θ)⁻¹ * matrixPartialDeriv S θ l).trace :=
  by rfl

/-- Scalar linear Fisher information $J_{\mathrm{lin}}(\theta) =
\mu'(\theta)^\top S(\theta)^{-1} \mu'(\theta)$. -/
def linearFisherInfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) (θ : ℝ) : ℝ :=
  ⟪deriv μ θ, (S θ)⁻¹.toEuclideanLin (deriv μ θ)⟫

lemma linearFisherInfo_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ → EuclideanSpace ℝ ι) (S : ℝ → Matrix ι ι ℝ) (θ : ℝ) :
    linearFisherInfo μ S θ = ⟪deriv μ θ, (S θ)⁻¹.toEuclideanLin (deriv μ θ)⟫ := by rfl

end MatrixDerivativesAndFisherInfo

/-! ### 2. Taylor Expansion, Matrix Operator Bounds, and Inverse Perturbation -/

section AnalyticHelpers

/-- Second-order Taylor remainder $f(\theta + h) - f(\theta) - D f(\theta)(h) = O(\|h\|^2)$
for a $C^2$ map on an open neighborhood $U$ of $\theta$. -/
theorem isBigO_sub_sub_fderiv_of_contDiffOn_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {θ : E} (hθ : θ ∈ U) {f : E → F} (hf : ContDiffOn ℝ 2 f U) :
    (fun h : E ↦ f (θ + h) - f θ - fderiv ℝ f θ h) =O[𝓝 (0 : E)] fun h ↦ ‖h‖ ^ 2 := by
  have hf_at : ContDiffAt ℝ 2 f θ := hf.contDiffAt (hU.mem_nhds hθ)
  obtain ⟨C₀, hC₀⟩ := (hf_at.fderiv_right_succ.differentiableAt one_ne_zero).isBigO_sub.bound
  set C := max C₀ 0
  have hmem : ∀ᶠ y in 𝓝 θ, y ∈ U ∧ ‖fderiv ℝ f y - fderiv ℝ f θ‖ ≤ C * ‖y - θ‖ := by
    filter_upwards [hU.mem_nhds hθ, hC₀] with y hyU hyb
    exact ⟨hyU, hyb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  refine IsBigO.of_bound C (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩)
  have hsub : Metric.closedBall θ ‖h‖ ⊆ Metric.ball θ δ := fun y hy ↦ by
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hy ⊢
    exact hy.trans_lt (by simpa [dist_zero_right] using hh)
  have hdiff_on : ∀ y ∈ Metric.closedBall θ ‖h‖, DifferentiableAt ℝ f y := fun y hy ↦
    ((hf.differentiableOn (by norm_num)) y (hδ (hsub hy)).1).differentiableAt
      (hU.mem_nhds (hδ (hsub hy)).1)
  have hbound : ∀ y ∈ Metric.closedBall θ ‖h‖, ‖fderiv ℝ f y - fderiv ℝ f θ‖ ≤ C * ‖h‖ := by
    intro y hy
    exact (hδ (hsub hy)).2.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy) (le_max_right _ _))
  have hx_mem : θ + h ∈ Metric.closedBall θ ‖h‖ := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hmvt : ‖f (θ + h) - f θ - fderiv ℝ f θ ((θ + h) - θ)‖ ≤ (C * ‖h‖) * ‖(θ + h) - θ‖ :=
    (convex_closedBall θ ‖h‖).norm_image_sub_le_of_norm_fderiv_le' hdiff_on hbound
      (Metric.mem_closedBall_self (norm_nonneg h)) hx_mem
  simpa only [add_sub_cancel_left,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h)), sq, mul_assoc] using hmvt

/-- First-order Lipschitz increment bound $f(\theta + h) - f(\theta) = O(h)$ for a $C^2$ map
on an open neighborhood $U$ of $\theta$. -/
theorem isBigO_sub_of_contDiffOn_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {θ : E} (hθ : θ ∈ U) {f : E → F} (hf : ContDiffOn ℝ 2 f U) :
    (fun h : E ↦ f (θ + h) - f θ) =O[𝓝 (0 : E)] fun h ↦ h := by
  have hdiff : DifferentiableAt ℝ f θ :=
    (hf.contDiffAt (hU.mem_nhds hθ)).differentiableAt (by norm_num)
  have ht : Tendsto (fun h : E ↦ θ + h) (𝓝 (0 : E)) (𝓝 θ) := by
    simpa only [add_zero] using (continuous_const_add θ).continuousAt (x := (0 : E)) |>.tendsto
  simpa only [Function.comp_def, add_sub_cancel_left] using hdiff.isBigO_sub.comp_tendsto ht

private def matOpCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ι → ℝ) →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  { toFun := fun M ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.of M)
    map_add' := fun A B ↦
      map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) (Matrix.of A) (Matrix.of B)
    map_smul' := fun c A ↦
      map_smul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) c (Matrix.of A)
    cont := Matrix.continuous_toEuclideanCLM.comp continuous_id.matrixOf }

private def matToOp (ι : Type*) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M

private lemma matToOp_add {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    matToOp ι (A + B) = matToOp ι A + matToOp ι B :=
  map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A B

private lemma matToOp_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    matToOp ι (A - B) = matToOp ι A - matToOp ι B :=
  map_sub (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A B

private lemma matToOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    matToOp ι (A * B) = matToOp ι A * matToOp ι B :=
  map_mul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A B

private lemma matToOp_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    matToOp ι (c • A) = c • matToOp ι A :=
  map_smul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) c A

/-- Entrywise $O(g)$ control implies operator-norm $O(g)$ control via `Matrix.toEuclideanCLM`. -/
theorem isBigO_toEuclideanCLM_of_entries {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {M : α → Matrix ι ι ℝ} {g : α → ℝ}
    (hM : ∀ i j, (fun x ↦ M x i j) =O[l] g) :
    (fun x ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M x)) =O[l] g := by
  choose C hC using fun i j ↦ (hM i j).bound
  let Cmax : ℝ := ∑ i : ι, ∑ j : ι, max (C i j) 0
  have hCmax : 0 ≤ Cmax :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hpi : (fun x (i j : ι) ↦ M x i j) =O[l] g := by
    refine IsBigO.of_bound Cmax ?_
    have hall : ∀ᶠ x in l, ∀ i j : ι, ‖M x i j‖ ≤ Cmax * ‖g x‖ :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ (hC i j).mono fun x hx ↦ hx.trans <|
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans <|
          (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
              (Finset.mem_univ i))) (norm_nonneg _)
    exact hall.mono fun x hx ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr fun i ↦
        (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr (hx i)
  exact (IsBigO.of_bound ‖matOpCLM ι‖ (.of_forall fun x ↦
    (matOpCLM ι).le_opNorm (fun i j ↦ M x i j))).trans hpi

/-- Each matrix entry is bounded in absolute value by the Euclidean operator norm. -/
theorem abs_entry_le_norm_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) : |M i j| ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ := by
  have heq : M i j = ⟪EuclideanSpace.single i (1 : ℝ),
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M) (EuclideanSpace.single j (1 : ℝ))⟫ := by
    change M i j = ⟪EuclideanSpace.single i (1 : ℝ), M.toEuclideanLin (EuclideanSpace.single j 1)⟫
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, PiLp.single_apply]
  rw [heq]
  exact (abs_real_inner_le_norm _ _).trans <| by
    simpa [PiLp.norm_single] using
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M).le_opNorm (EuclideanSpace.single j (1 : ℝ))

private lemma norm_matToOp_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B) :
    ‖matToOp ι M‖ ≤ ‖matOpCLM ι‖ * B :=
  ((matOpCLM ι).le_opNorm (fun i j ↦ M i j)).trans <| mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hB).mpr fun j ↦ by
      simpa [Real.norm_eq_abs] using hM i j) (norm_nonneg (matOpCLM ι))

/-- Uniform bound on the Euclidean operator norm of a matrix in terms of its entrywise sup bound. -/
theorem exists_norm_toEuclideanCLM_le_entry_mul (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ C ≥ 0, ∀ (M : Matrix ι ι ℝ) (B : ℝ), 0 ≤ B → (∀ i j, |M i j| ≤ B) →
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ ≤ C * B :=
  ⟨‖matOpCLM ι‖, norm_nonneg _, fun _ _ hB hM ↦ norm_matToOp_le_of_entry_le hB hM⟩

private lemma abs_trace_le_norm_matToOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : |M.trace| ≤ (Fintype.card ι : ℝ) * ‖matToOp ι M‖ :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
    abs_entry_le_norm_toEuclideanCLM M i i).trans_eq <| by
      simp [matToOp, Finset.sum_const, nsmul_eq_mul]

private lemma isBigO_inner_toEuclideanLin {E ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter E} {u v : E → EuclideanSpace ℝ ι} {M : E → Matrix ι ι ℝ}
    {a b c : E → ℝ} (hu : u =O[l] a) (hM : (fun x ↦ matToOp ι (M x)) =O[l] b) (hv : v =O[l] c) :
    (fun x ↦ ⟪u x, (M x).toEuclideanLin (v x)⟫) =O[l] fun x ↦ a x * b x * c x := by
  have hbound : ∀ x, ‖⟪u x, (M x).toEuclideanLin (v x)⟫‖ ≤
      ‖u x‖ * ‖matToOp ι (M x)‖ * ‖v x‖ := fun x ↦
    (abs_real_inner_le_norm (u x) ((matToOp ι (M x)) (v x))).trans <|
      (mul_le_mul_of_nonneg_left ((matToOp ι (M x)).le_opNorm (v x)) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm
  exact (IsBigO.of_bound 1 (.of_forall fun x ↦ by simpa using hbound x)).trans
    ((hu.norm_left.mul hM.norm_left).mul hv.norm_left)

private lemma continuousAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) A := by
  have hinv_eq : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun M : Matrix ι ι ℝ ↦ (M.det)⁻¹ • M.adjugate := funext fun M ↦ by simp [Matrix.inv_def]
  rw [hinv_eq]
  exact (continuous_id.matrix_det.continuousAt.inv₀ hA).smul
    continuous_id.matrix_adjugate.continuousAt

private lemma matrix_inv_sub_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    B⁻¹ - A⁻¹ = -(B⁻¹ * (B - A) * A⁻¹) := by
  calc B⁻¹ - A⁻¹
      = B⁻¹ * A * A⁻¹ - B⁻¹ * B * A⁻¹ := by
          rw [mul_assoc, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), mul_one,
            Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), one_mul]
    _ = -(B⁻¹ * (B - A) * A⁻¹) := by noncomm_ring

/-- Smooth inverse perturbation bound $(S_2(x)^{-1} - S_1^{-1}) = O(g(x))$ in Euclidean
operator norm. -/
theorem isBigO_inv_sub_inv {E ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter E} {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) {S₂ : E → Matrix ι ι ℝ}
    (hS₂_pos : ∀ᶠ x in l, (S₂ x).PosDef) {g : E → ℝ}
    (hg : (fun x ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (S₂ x - S₁)) =O[l] g)
    (htend : Tendsto S₂ l (𝓝 S₁)) :
    (fun x ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((S₂ x)⁻¹ - S₁⁻¹)) =O[l] g := by
  have h2_O1 : (fun x ↦ matToOp ι ((S₂ x)⁻¹ : Matrix ι ι ℝ)) =O[l] fun _ ↦ (1 : ℝ) :=
    (Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp
      ((continuousAt_matrix_inv hS₁.det_pos.ne').tendsto.comp htend)).isBigO_one ℝ
  have h1_O1 : (fun _ : E ↦ matToOp ι (S₁⁻¹ : Matrix ι ι ℝ)) =O[l] fun _ ↦ (1 : ℝ) :=
    isBigO_const_one ℝ _ _
  refine (h2_O1.mul (hg.mul h1_O1)).neg_left.congr' (hS₂_pos.mono fun x hx ↦ ?_)
    (.of_forall fun x ↦ by ring)
  dsimp only
  rw [matrix_inv_sub_inv hS₁.det_pos.ne' hx.det_pos.ne']
  simp only [matToOp, map_neg, map_mul, mul_assoc]

/-- Quadratic-form perturbation estimate for first-order mean increments against perturbed
inverse covariances. -/
theorem isBigO_inner_quadratic_perturbation {E ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter E} {δμ dμ : E → EuclideanSpace ℝ ι} {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef)
    {M : E → Matrix ι ι ℝ} {g : E → ℝ} (hδμ : δμ =O[l] g) (hdμ : dμ =O[l] g)
    (hrem : (fun x ↦ δμ x - dμ x) =O[l] fun x ↦ g x ^ 2)
    (hM : (fun x ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M x - S₁⁻¹)) =O[l] g) :
    (fun x ↦ ⟪δμ x, (M x).toEuclideanLin (δμ x)⟫ - ⟪dμ x, S₁⁻¹.toEuclideanLin (dμ x)⟫) =O[l]
      fun x ↦ g x ^ 3 := by
  have h1_O1 : (fun _ : E ↦ matToOp ι (S₁⁻¹ : Matrix ι ι ℝ)) =O[l] fun _ ↦ (1 : ℝ) :=
    isBigO_const_one ℝ _ _
  have t1 : (fun x ↦ ⟪δμ x - dμ x, S₁⁻¹.toEuclideanLin (δμ x)⟫) =O[l] fun x ↦ g x ^ 3 :=
    (isBigO_inner_toEuclideanLin hrem h1_O1 hδμ).congr_right fun x ↦ by ring
  have t2 : (fun x ↦ ⟪dμ x, S₁⁻¹.toEuclideanLin (δμ x - dμ x)⟫) =O[l] fun x ↦ g x ^ 3 :=
    (isBigO_inner_toEuclideanLin hdμ h1_O1 hrem).congr_right fun x ↦ by ring
  have t3 : (fun x ↦ ⟪δμ x, (M x - S₁⁻¹).toEuclideanLin (δμ x)⟫) =O[l] fun x ↦ g x ^ 3 :=
    (isBigO_inner_toEuclideanLin hδμ hM hδμ).congr_right fun x ↦ by ring
  refine ((t1.add t2).add t3).congr (fun x ↦ ?_) (fun _ ↦ rfl)
  have hsym : (S₁⁻¹).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₁.inv.isHermitian
  have hcross : ⟪dμ x, S₁⁻¹.toEuclideanLin (δμ x)⟫ = ⟪δμ x, S₁⁻¹.toEuclideanLin (dμ x)⟫ :=
    (hsym (dμ x) (δμ x)).symm.trans (real_inner_comm _ _)
  simp only [map_sub, LinearMap.sub_apply, inner_sub_left, inner_sub_right] at hcross ⊢
  linarith

/-- Quadratic $O(h^3)$ remainder expansion implies the second-order limit $f(h) / h^2 \to L$. -/
theorem tendsto_div_sq_of_sub_mul_sq_isBigO {f : ℝ → ℝ} {L : ℝ}
    (hf : (fun h : ℝ ↦ f h - L * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3) :
    Tendsto (fun h : ℝ ↦ f h / h ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  have hlittle : (fun h : ℝ ↦ f h - L * h ^ 2) =o[𝓝 0] fun h ↦ h ^ 2 :=
    hf.trans_isLittleO (isLittleO_pow_pow (by norm_num))
  have htL : Tendsto (fun h : ℝ ↦ (f h - L * h ^ 2) / h ^ 2 + L) (𝓝[≠] 0) (𝓝 (0 + L)) :=
    (hlittle.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  rw [zero_add] at htL
  refine htL.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun h hh ↦ ?_)
  rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hh), sub_add_cancel]

end AnalyticHelpers

/-! ### 3. Proposition A.7: Stimulus-Dependent Affine Flows Give Gaussian Fisher Information -/

section GaussianFisherCorrespondence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact algebraic factorization of the covariance contribution to multivariate Gaussian Jeffreys
divergence, avoiding fractional matrix powers:
$A^{-1} B + B^{-1} A - 2 I = B^{-1} (B - A) A^{-1} (B - A)$. -/
theorem inv_mul_add_inv_mul_sub_two_smul_one {A B : Matrix ι ι ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    A⁻¹ * B + B⁻¹ * A - (2 : ℝ) • (1 : Matrix ι ι ℝ) =
      B⁻¹ * (B - A) * A⁻¹ * (B - A) := by
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have h2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have h3 : B⁻¹ * A * A⁻¹ * B = 1 := by
    calc B⁻¹ * A * A⁻¹ * B = B⁻¹ * (A * A⁻¹) * B := by simp only [mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), mul_one, h1]
  have hfact : B⁻¹ * (B - A) * A⁻¹ * (B - A) =
      A⁻¹ * B + B⁻¹ * A - (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    calc B⁻¹ * (B - A) * A⁻¹ * (B - A)
        = (B⁻¹ * B) * (A⁻¹ * B) - (B⁻¹ * B) * (A⁻¹ * A) - (B⁻¹ * A * A⁻¹ * B) +
            B⁻¹ * A * (A⁻¹ * A) := by noncomm_ring
      _ = A⁻¹ * B + B⁻¹ * A - (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
            rw [h1, h2, h3]; simp only [one_mul, mul_one, two_smul]; abel
  exact hfact.symm

private lemma flowJeffreysReal_sub_fisher_general_isBigO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {θ : E} (hθ : θ ∈ U)
    {μ : E → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U)
    {S : E → Matrix ι ι ℝ} (hS_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U)
    (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef) :
    (fun h : E ↦
      flowJeffreysReal (fun ξ ↦ multivariateGaussian (μ ξ) (S ξ)) θ (θ + h) -
        (⟪fderiv ℝ μ θ h, (S θ)⁻¹.toEuclideanLin (fderiv ℝ μ θ h)⟫ +
          (2 : ℝ)⁻¹ * ((S θ)⁻¹ *
            (Matrix.of fun i j ↦ fderiv ℝ (fun ξ ↦ S ξ i j) θ h) * (S θ)⁻¹ *
            (Matrix.of fun i j ↦ fderiv ℝ (fun ξ ↦ S ξ i j) θ h)).trace)) =O[𝓝 (0 : E)]
      fun h ↦ ‖h‖ ^ 3 := by
  let dμ : E → EuclideanSpace ℝ ι := fun h ↦ fderiv ℝ μ θ h
  let δμ : E → EuclideanSpace ℝ ι := fun h ↦ μ (θ + h) - μ θ
  let dS : E → Matrix ι ι ℝ := fun h ↦ Matrix.of fun i j ↦ fderiv ℝ (fun ξ ↦ S ξ i j) θ h
  let Δ : E → Matrix ι ι ℝ := fun h ↦ S (θ + h) - S θ
  have hδμ_O : δμ =O[𝓝 (0 : E)] fun h ↦ ‖h‖ :=
    (isBigO_sub_of_contDiffOn_two hU hθ hμ).norm_right
  have hdμ_O : dμ =O[𝓝 (0 : E)] fun h ↦ ‖h‖ :=
    IsBigO.of_bound ‖fderiv ℝ μ θ‖ (.of_forall fun h ↦ by simpa using (fderiv ℝ μ θ).le_opNorm h)
  have hrem_μ : (fun h ↦ δμ h - dμ h) =O[𝓝 (0 : E)] fun h ↦ ‖h‖ ^ 2 :=
    isBigO_sub_sub_fderiv_of_contDiffOn_two hU hθ hμ
  have hΔ_O : (fun h ↦ matToOp ι (Δ h)) =O[𝓝 (0 : E)] fun h ↦ ‖h‖ :=
    isBigO_toEuclideanCLM_of_entries fun i j ↦
      (isBigO_sub_of_contDiffOn_two hU hθ (hS_smooth i j)).norm_right
  have hdS_O : (fun h ↦ matToOp ι (dS h)) =O[𝓝 (0 : E)] fun h ↦ ‖h‖ :=
    isBigO_toEuclideanCLM_of_entries fun i j ↦
      IsBigO.of_bound ‖fderiv ℝ (fun ξ ↦ S ξ i j) θ‖
        (.of_forall fun h ↦ by simpa [dS] using (fderiv ℝ (fun ξ ↦ S ξ i j) θ).le_opNorm h)
  have hrem_S : (fun h ↦ matToOp ι (Δ h - dS h)) =O[𝓝 (0 : E)] fun h ↦ ‖h‖ ^ 2 :=
    isBigO_toEuclideanCLM_of_entries fun i j ↦
      isBigO_sub_sub_fderiv_of_contDiffOn_two hU hθ (hS_smooth i j)
  have hS1_pos : (S θ).PosDef := hS_pos θ hθ
  have hS_cont : ContinuousAt S θ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (hS_smooth i j).continuousOn.continuousAt (hU.mem_nhds hθ)
  have htend_S : Tendsto (fun h : E ↦ S (θ + h)) (𝓝 0) (𝓝 (S θ)) :=
    hS_cont.tendsto.comp <| by
      simpa only [add_zero] using (continuous_const_add θ).continuousAt (x := (0 : E)) |>.tendsto
  have hS_nhds : ∀ᶠ h in 𝓝 (0 : E), (S (θ + h)).PosDef :=
    ((continuous_const_add θ).continuousAt.eventually_mem
      (by simpa using hU.mem_nhds hθ)).mono fun h hh ↦ hS_pos (θ + h) hh
  have hinv_diff_O := isBigO_inv_sub_inv hS1_pos hS_nhds hΔ_O htend_S
  have hS1_inv_O1 :
      (fun _ : E ↦ matToOp ι ((S θ)⁻¹ : Matrix ι ι ℝ)) =O[𝓝 (0 : E)] fun _ ↦ (1 : ℝ) :=
    isBigO_const_one ℝ _ _
  have hM_diff : (fun h ↦ matToOp ι ((2 : ℝ)⁻¹ • ((S θ)⁻¹ + (S (θ + h))⁻¹) - (S θ)⁻¹)) =O[𝓝 (0 : E)]
      fun h ↦ ‖h‖ := by
    have heq : ∀ h, matToOp ι ((2 : ℝ)⁻¹ • ((S θ)⁻¹ + (S (θ + h))⁻¹) - (S θ)⁻¹) =
        (2 : ℝ)⁻¹ • matToOp ι ((S (θ + h))⁻¹ - (S θ)⁻¹) := fun h ↦ by
      rw [← matToOp_smul]; congr 1; ext i j; simp; ring
    obtain ⟨C, hC⟩ := hinv_diff_O.bound
    refine IsBigO.of_bound (|(2 : ℝ)⁻¹| * C) (hC.mono fun h hh ↦ ?_)
    rw [heq, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have hmean := isBigO_inner_quadratic_perturbation hS1_pos hδμ_O hdμ_O hrem_μ hM_diff
  have htrace_O : ∀ (A B C D : E → Matrix ι ι ℝ) (a b c d : ℕ),
      (fun h ↦ matToOp ι (A h)) =O[𝓝 (0 : E)] (fun h ↦ ‖h‖ ^ a) →
      (fun h ↦ matToOp ι (B h)) =O[𝓝 (0 : E)] (fun h ↦ ‖h‖ ^ b) →
      (fun h ↦ matToOp ι (C h)) =O[𝓝 (0 : E)] (fun h ↦ ‖h‖ ^ c) →
      (fun h ↦ matToOp ι (D h)) =O[𝓝 (0 : E)] (fun h ↦ ‖h‖ ^ d) →
      a + b + c + d = 3 →
      (fun h ↦ (A h * B h * C h * D h).trace) =O[𝓝 (0 : E)] fun h ↦ ‖h‖ ^ 3 := by
    intro A B C D a b c d hA hB hC hD hsum
    have hm : (fun h ↦ ‖matToOp ι (A h * B h * C h * D h)‖) =O[𝓝 (0 : E)] fun h ↦ ‖h‖ ^ 3 :=
      (((hA.mul hB).mul hC).mul hD).norm_left.congr
        (fun h ↦ by simp only [matToOp_mul])
        (fun h ↦ by simp only [← pow_add, hsum])
    exact (IsBigO.of_bound (Fintype.card ι : ℝ) (.of_forall fun h ↦ by
      simpa using abs_trace_le_norm_matToOp (A h * B h * C h * D h))).trans hm
  have hcov1 : (fun h ↦ (((S (θ + h))⁻¹ - (S θ)⁻¹) * Δ h * (S θ)⁻¹ * Δ h).trace) =O[𝓝 (0 : E)]
      fun h ↦ ‖h‖ ^ 3 :=
    htrace_O _ _ _ _ 1 1 0 1 (by simpa [matToOp] using hinv_diff_O) (by simpa using hΔ_O)
      (by simpa using hS1_inv_O1) (by simpa using hΔ_O) rfl
  have hcov2 : (fun h ↦ ((S θ)⁻¹ * (Δ h - dS h) * (S θ)⁻¹ * Δ h).trace) =O[𝓝 (0 : E)]
      fun h ↦ ‖h‖ ^ 3 :=
    htrace_O _ _ _ _ 0 2 0 1 (by simpa using hS1_inv_O1) hrem_S (by simpa using hS1_inv_O1)
      (by simpa using hΔ_O) rfl
  have hcov3 : (fun h ↦ ((S θ)⁻¹ * dS h * (S θ)⁻¹ * (Δ h - dS h)).trace) =O[𝓝 (0 : E)]
      fun h ↦ ‖h‖ ^ 3 :=
    htrace_O _ _ _ _ 0 1 0 2 (by simpa using hS1_inv_O1) (by simpa using hdS_O)
      (by simpa using hS1_inv_O1) hrem_S rfl
  refine (hmean.add (((hcov1.add hcov2).add hcov3).const_mul_left (2 : ℝ)⁻¹)).congr' ?_
    (.of_forall fun _ ↦ rfl)
  filter_upwards [hS_nhds] with h hh
  rw [flowJeffreysReal_apply, toReal_jeffreysDiv_multivariateGaussian _ _ hS1_pos hh]
  have htr : ((S (θ + h))⁻¹ * S θ).trace + ((S θ)⁻¹ * S (θ + h)).trace - 2 * (Fintype.card ι : ℝ) =
      ((S (θ + h))⁻¹ * Δ h * (S θ)⁻¹ * Δ h).trace := by
    have hcard : (2 * (Fintype.card ι : ℝ)) = ((2 : ℝ) • (1 : Matrix ι ι ℝ)).trace := by
      simp [Matrix.trace_smul, Matrix.trace_one]
    rw [hcard, add_comm ((S (θ + h))⁻¹ * S θ).trace, ← Matrix.trace_add, ← Matrix.trace_sub,
      inv_mul_add_inv_mul_sub_two_smul_one hS1_pos.det_pos.ne' hh.det_pos.ne']
  have hcov_split : (S (θ + h))⁻¹ * Δ h * (S θ)⁻¹ * Δ h - (S θ)⁻¹ * dS h * (S θ)⁻¹ * dS h =
      ((S (θ + h))⁻¹ - (S θ)⁻¹) * Δ h * (S θ)⁻¹ * Δ h +
        (S θ)⁻¹ * (Δ h - dS h) * (S θ)⁻¹ * Δ h + (S θ)⁻¹ * dS h * (S θ)⁻¹ * (Δ h - dS h) := by
    noncomm_ring
  have hsmul_lin : ⟪δμ h, ((2 : ℝ)⁻¹ • ((S θ)⁻¹ + (S (θ + h))⁻¹)).toEuclideanLin (δμ h)⟫ =
      2⁻¹ * ⟪δμ h, ((S θ)⁻¹ + (S (θ + h))⁻¹).toEuclideanLin (δμ h)⟫ := by
    rw [← Matrix.toEuclideanCLM_apply, map_smul, smul_apply, Matrix.toEuclideanCLM_apply,
      inner_smul_right]
  have htr_diff : ((S (θ + h))⁻¹ * Δ h * (S θ)⁻¹ * Δ h).trace -
      ((S θ)⁻¹ * dS h * (S θ)⁻¹ * dS h).trace =
      (((S (θ + h))⁻¹ - (S θ)⁻¹) * Δ h * (S θ)⁻¹ * Δ h).trace +
        ((S θ)⁻¹ * (Δ h - dS h) * (S θ)⁻¹ * Δ h).trace +
        ((S θ)⁻¹ * dS h * (S θ)⁻¹ * (Δ h - dS h)).trace := by
    rw [← Matrix.trace_sub, hcov_split, Matrix.trace_add, Matrix.trace_add]
  dsimp only [δμ, dμ, dS, Δ] at hsmul_lin htr htr_diff ⊢
  linarith

/-- **Scalar Gaussian Fisher Information Correspondence**: for a stimulus-dependent affine Gaussian
family $q_\xi = \mathcal{N}(\mu_\xi, S_\xi)$ with $C^2$ mean and positive-definite $C^2$
covariance on an open neighborhood $U$ of $\theta$,
$D_{\mathrm{J}}(q_\theta, q_{\theta+h}) = J_{\mathrm{Gauss}}(\theta)\,h^2 + O(h^3)$ as $h \to 0$. -/
theorem flowJeffreysReal_sub_gaussianFisherInfo_isBigO {U : Set ℝ} (hU : IsOpen U) {θ : ℝ}
    (hθ : θ ∈ U) {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U)
    {S : ℝ → Matrix ι ι ℝ} (hS_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U)
    (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef) :
    (fun h : ℝ ↦
      flowJeffreysReal (fun ξ ↦ multivariateGaussian (μ ξ) (S ξ)) θ (θ + h) -
        gaussianFisherInfo μ S θ * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hgen : (fun h : ℝ ↦
      flowJeffreysReal (fun ξ ↦ multivariateGaussian (μ ξ) (S ξ)) θ (θ + h) -
        gaussianFisherInfo μ S θ * h ^ 2) =O[𝓝 0] fun h ↦ ‖h‖ ^ 3 := by
    refine (flowJeffreysReal_sub_fisher_general_isBigO hU hθ hμ hS_smooth hS_pos).congr_left
      fun h ↦ ?_
    have hf_μ : fderiv ℝ μ θ h = h • deriv μ θ := by simp [fderiv_eq_smul_deriv]
    have hf_S : (Matrix.of fun i j ↦ fderiv ℝ (fun ξ ↦ S ξ i j) θ h) = h • matrixDeriv S θ := by
      ext i j; simp [fderiv_eq_smul_deriv, matrixDeriv_apply]
    rw [hf_μ, hf_S, gaussianFisherInfo_def]
    simp only [map_smul, inner_smul_left, inner_smul_right, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, conj_trivial]
    ring
  exact hgen.trans (IsBigO.of_bound 1 (.of_forall fun h ↦ by simp [Real.norm_eq_abs]))

/-- Limit form of the scalar Gaussian Fisher information correspondence:
$\lim_{h \to 0} D_{\mathrm{J}}(q_\theta, q_{\theta+h}) / h^2 = J_{\mathrm{Gauss}}(\theta)$. -/
theorem tendsto_flowJeffreysReal_div_sq_gaussianFisherInfo {U : Set ℝ} (hU : IsOpen U) {θ : ℝ}
    (hθ : θ ∈ U) {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U)
    {S : ℝ → Matrix ι ι ℝ} (hS_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U)
    (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef) :
    Tendsto (fun h : ℝ ↦
      flowJeffreysReal (fun ξ ↦ multivariateGaussian (μ ξ) (S ξ)) θ (θ + h) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (gaussianFisherInfo μ S θ)) :=
  tendsto_div_sq_of_sub_mul_sq_isBigO
    (flowJeffreysReal_sub_gaussianFisherInfo_isBigO hU hθ hμ hS_smooth hS_pos)

/-- **Multivariate Gaussian Fisher Information Correspondence**: for a vector-parameterized
stimulus-dependent affine Gaussian family $q_\xi = \mathcal{N}(\mu_\xi, S_\xi)$ with $C^2$ mean
and positive-definite $C^2$ covariance on an open neighborhood $U$ of
$\theta \in \mathbb{R}^\kappa$,
$D_{\mathrm{J}}(q_\theta, q_{\theta+h}) = h^\top J_{\mathrm{Gauss}}(\theta) h + O(\|h\|^3)$
as $h \to 0$. -/
theorem flowJeffreysReal_sub_gaussianFisherMatrix_isBigO
    {κ : Type*} [Fintype κ] [DecidableEq κ] {U : Set (κ → ℝ)} (hU : IsOpen U) {θ : κ → ℝ}
    (hθ : θ ∈ U) {μ : (κ → ℝ) → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U)
    {S : (κ → ℝ) → Matrix ι ι ℝ} (hS_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U)
    (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef) :
    (fun h : κ → ℝ ↦
      flowJeffreysReal (fun ξ ↦ multivariateGaussian (μ ξ) (S ξ)) θ (θ + h) -
        h ⬝ᵥ (gaussianFisherMatrix μ S θ *ᵥ h)) =O[𝓝 0] fun h ↦ ‖h‖ ^ 3 := by
  refine (flowJeffreysReal_sub_fisher_general_isBigO hU hθ hμ hS_smooth hS_pos).congr_left
    fun h ↦ ?_
  have hvec : h = ∑ k : κ, h k • Pi.single k (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  have hf_μ : fderiv ℝ μ θ h = ∑ k : κ, h k • fderiv ℝ μ θ (Pi.single k 1) := by
    conv_lhs => rw [hvec]; simp only [map_sum, map_smul]
  have hf_S : (Matrix.of fun i j ↦ fderiv ℝ (fun ξ ↦ S ξ i j) θ h) =
      ∑ k : κ, h k • matrixPartialDeriv S θ k := by
    ext i j; conv_lhs => rw [hvec]
    simp only [Matrix.of_apply, map_sum, map_smul, smul_eq_mul, Matrix.sum_apply,
      Matrix.smul_apply, matrixPartialDeriv_apply]
  congr 1
  rw [hf_μ, hf_S]
  simp only [dotProduct, Matrix.mulVec, gaussianFisherMatrix_apply, Finset.mul_sum, Finset.sum_mul,
    mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, map_sum, map_smul,
      conj_trivial, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end GaussianFisherCorrespondence

end Papers.arxiv_2609_31544
