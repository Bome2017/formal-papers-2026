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

public import Papers.arxiv_2609_31544.AffineFlow
public import Papers.arxiv_2609_31544.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Centered Affine Flow-Matching Decomposition and Normal Equations

This module formalizes the centered affine path covariance and cross-covariance curves, optimal
linear drift `optAffineLin`, centered affine flow map and endpoint law, quadratic population loss
decomposition, matrix square completion, and sufficient Gram positive-definiteness criterion from
Zeyuan Ye and Xue-Xin Wei, *A Flow Matching Framework for Neural Representational Dissimilarity*
(`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.affinePathCov`, `affinePathCrossCov`, `optAffineLin`,
  `centeredAffineFlowMap`, `centeredAffineEndpointLaw`: path covariance $S_t$, cross-covariance
  $R_t$, optimal drift $A_t^\star = R_t S_t^{-1}$, centered affine flow map, and endpoint law.
- `Papers.arxiv_2609_31544.condFmLoss_centeredAffineVel`,
  `sub_optAffineLin_mul_affinePathCov_mul_transpose`,
  `posDef_affineMeanGram_of_deriv_zero_ne_zero`: quadratic loss decomposition, matrix square
  completion, and sufficient schedule criterion for $G(A) \succ 0$.
- `Papers.arxiv_2609_31544.centeredAffineEndpointLaw_optAffineLin`,
  `Papers.arxiv_2609_31544.flowJeffreysReal_same_cov`: Gaussian endpoint recovery and shared
  covariance Jeffreys divergence formula.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A:
    `\label{prop:app-fm-mahalanobis}`, `\label{eq:affine-covariance-ode}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Centered Affine Loss Decomposition, Normal Equations, and Optimal Trajectories -/

section PathCovarianceDefs

variable {ι : Type*} [DecidableEq ι]

/-- Centered interpolant path covariance curve $S_t = \alpha_t^2 I + \beta_t^2 S$. -/
def affinePathCov (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  α t ^ 2 • (1 : Matrix ι ι ℝ) + β t ^ 2 • S

lemma affinePathCov_def (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) :
    affinePathCov α β S = fun t ↦ α t ^ 2 • (1 : Matrix ι ι ℝ) + β t ^ 2 • S := by rfl

@[simp, grind =]
theorem affinePathCov_apply (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) (t : ℝ) :
    affinePathCov α β S t = α t ^ 2 • (1 : Matrix ι ι ℝ) + β t ^ 2 • S := by rfl

/-- Centered path velocity-state cross-covariance curve
$R_t = (\alpha_t \dot\alpha_t) I + (\beta_t \dot\beta_t) S$. -/
def affinePathCrossCov (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (α t * deriv α t) • (1 : Matrix ι ι ℝ) + (β t * deriv β t) • S

lemma affinePathCrossCov_def (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) :
    affinePathCrossCov α β S =
      fun t ↦ (α t * deriv α t) • (1 : Matrix ι ι ℝ) + (β t * deriv β t) • S := by rfl

@[simp, grind =]
theorem affinePathCrossCov_apply (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) (t : ℝ) :
    affinePathCrossCov α β S t =
      (α t * deriv α t) • (1 : Matrix ι ι ℝ) + (β t * deriv β t) • S := by rfl

/-- Symmetry of `affinePathCov` when $S$ is Hermitian/symmetric. -/
theorem isHermitian_affinePathCov (α β : ℝ → ℝ) {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (t : ℝ) : (affinePathCov α β S t).IsHermitian := by
  ext i j
  have hji : S j i = S i j := by simpa using congr_fun (congr_fun hS i) j
  simp [affinePathCov_apply, Matrix.one_apply, hji, eq_comm]

/-- Symmetry of `affinePathCrossCov` when $S$ is Hermitian/symmetric. -/
theorem isHermitian_affinePathCrossCov (α β : ℝ → ℝ) {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (t : ℝ) : (affinePathCrossCov α β S t).IsHermitian := by
  ext i j
  have hji : S j i = S i j := by simpa using congr_fun (congr_fun hS i) j
  simp [affinePathCrossCov_apply, Matrix.one_apply, hji, eq_comm]

/-- Positive semidefiniteness of `affinePathCov α β S t` when $S$ is positive semidefinite. -/
theorem posSemidef_affinePathCov [Finite ι] (α β : ℝ → ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : ℝ) : (affinePathCov α β S t).PosSemidef := by
  have := Fintype.ofFinite ι
  exact ((Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef.smul (sq_nonneg (α t))).add
    (hS.smul (sq_nonneg (β t)))

end PathCovarianceDefs

section CenteredAffineDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Least-squares optimal linear drift matrix $A_t^\star = R_t S_t^{-1}$. -/
def optAffineLin (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  affinePathCrossCov α β S t * (affinePathCov α β S t)⁻¹

lemma optAffineLin_def (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) :
    optAffineLin α β S = fun t ↦ affinePathCrossCov α β S t * (affinePathCov α β S t)⁻¹ := by rfl

@[simp, grind =]
theorem optAffineLin_apply (α β : ℝ → ℝ) (S : Matrix ι ι ℝ) (t : ℝ) :
    optAffineLin α β S t = affinePathCrossCov α β S t * (affinePathCov α β S t)⁻¹ := by rfl

/-- Time-$t$ flow map generated by `centeredAffineVel β A b_c`. -/
def centeredAffineFlowMap (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) (b_c : EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  affineFlowMap A (fun s ↦ deriv β s • b_c - β s • (A s).toEuclideanLin b_c) t x₀

lemma centeredAffineFlowMap_def (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) (b_c : EuclideanSpace ℝ ι) :
    centeredAffineFlowMap β A b_c =
      affineFlowMap A (fun s ↦ deriv β s • b_c - β s • (A s).toEuclideanLin b_c) := by rfl

@[simp, grind =]
theorem centeredAffineFlowMap_apply (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (b_c : EuclideanSpace ℝ ι) (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    centeredAffineFlowMap β A b_c t x₀ =
      affineFlowMap A (fun s ↦ deriv β s • b_c - β s • (A s).toEuclideanLin b_c) t x₀ := by rfl

theorem centeredAffineFlowMap_zero (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (b_c x₀ : EuclideanSpace ℝ ι) : centeredAffineFlowMap β A b_c 0 x₀ = x₀ := by
  simp [centeredAffineFlowMap_apply]

/-- Endpoint pushforward law $q_c = (T_1)_\# \rho_0$ generated by `centeredAffineVel β A b_c` from
the standard Gaussian source $\rho_0 = \mathcal{N}(0, I)$. -/
def centeredAffineEndpointLaw (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (b_c : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  (stdGaussianSource ι).map (centeredAffineFlowMap β A b_c 1)

lemma centeredAffineEndpointLaw_def (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (b_c : EuclideanSpace ℝ ι) :
    centeredAffineEndpointLaw β A b_c =
      (stdGaussianSource ι).map (centeredAffineFlowMap β A b_c 1) := by rfl

private lemma continuousOn_centeredDrift {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (b_c : EuclideanSpace ℝ ι) :
    ContinuousOn (fun s ↦ deriv β s • b_c - β s • (A s).toEuclideanLin b_c) (Icc 0 1) := by
  have hAb : ContinuousOn (fun s ↦ (A s).toEuclideanLin b_c) (Icc 0 1) :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) b_c).continuous.comp
      Matrix.continuous_toEuclideanCLM).comp_continuousOn hA).congr fun _ _ ↦ by
        simp [Matrix.toEuclideanCLM_apply]
  exact ((hβ.continuous_deriv le_rfl).continuousOn.smul continuousOn_const).sub
    (hβ.continuous.continuousOn.smul hAb)

/-- `centeredAffineFlowMap` solves the ODE $\dot X_t = v_c(X_t, t)$ for `centeredAffineVel` on
$[0, 1]$. -/
theorem hasDerivWithinAt_centeredAffineFlowMap {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (b_c x₀ : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s ↦ centeredAffineFlowMap β A b_c s x₀)
      (centeredAffineVel β A b_c t (centeredAffineFlowMap β A b_c t x₀)) (Icc 0 1) t := by
  rw [centeredAffineVel_eq_affineVel]
  exact hasDerivWithinAt_affineFlowMap hA (continuousOn_centeredDrift hβ hA b_c) x₀ ht

/-- Uniqueness of ODE trajectories of `centeredAffineVel` on $[0, 1]$. -/
theorem eq_centeredAffineFlowMap_of_hasDerivWithinAt {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) {b_c : EuclideanSpace ℝ ι}
    {X : ℝ → EuclideanSpace ℝ ι}
    (hX : ∀ t ∈ Icc 0 1, HasDerivWithinAt X (centeredAffineVel β A b_c t (X t)) (Icc 0 1) t) :
    ∀ t ∈ Icc 0 1, X t = centeredAffineFlowMap β A b_c t (X 0) := by
  rw [centeredAffineVel_eq_affineVel] at hX
  exact eq_affineFlowMap_of_hasDerivWithinAt hA (continuousOn_centeredDrift hβ hA b_c) hX

/-- Positive definiteness of `affinePathCov α β S t` from positive semidefiniteness of $S$ and
invertibility of $S_t$. -/
theorem posDef_affinePathCov_of_isUnit (α β : ℝ → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {t : ℝ} (ht : IsUnit (affinePathCov α β S t)) : (affinePathCov α β S t).PosDef :=
  (posSemidef_affinePathCov α β hS t).posDef_iff_isUnit.mpr ht

omit [Fintype ι] in
/-- Positive definiteness of `affinePathCov α β S t` whenever $S \succ 0$ and
$(\alpha_t, \beta_t) \neq (0, 0)$. -/
theorem posDef_affinePathCov_of_ne_zero [Finite ι] {α β : ℝ → ℝ} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {t : ℝ} (hne : α t ≠ 0 ∨ β t ≠ 0) : (affinePathCov α β S t).PosDef := by
  have := Fintype.ofFinite ι
  rw [affinePathCov_apply]
  rcases hne with hα | hβ
  · exact ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul (sq_pos_of_ne_zero hα)).add_posSemidef
      (hS.posSemidef.smul (sq_nonneg (β t)))
  · rw [add_comm]
    exact (hS.smul (sq_pos_of_ne_zero hβ)).add_posSemidef
      ((Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef.smul (sq_nonneg (α t)))

omit [DecidableEq ι] in
private lemma continuousOn_trace {F : ℝ → Matrix ι ι ℝ} {s : Set ℝ} (hF : ContinuousOn F s) :
    ContinuousOn (fun t ↦ (F t).trace) s :=
  (continuous_id (X := Matrix ι ι ℝ)).matrix_trace.comp_continuousOn hF

omit [Fintype ι] in
private lemma continuousOn_affinePathCov {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (S : Matrix ι ι ℝ) : ContinuousOn (affinePathCov α β S) (Icc 0 1) :=
  ((hsched.continuous_left.pow 2).continuousOn.smul continuousOn_const).add
    ((hsched.continuous_right.pow 2).continuousOn.smul continuousOn_const)

omit [Fintype ι] in
private lemma continuousOn_affinePathCrossCov {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (S : Matrix ι ι ℝ) : ContinuousOn (affinePathCrossCov α β S) (Icc 0 1) :=
  ((hsched.continuous_left.mul hsched.continuous_deriv_left).continuousOn.smul
    continuousOn_const).add
    ((hsched.continuous_right.mul hsched.continuous_deriv_right).continuousOn.smul
      continuousOn_const)

/-- Continuity on $[0, 1]$ of the centered affine trace integrand. -/
theorem continuousOn_quad_trace {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (S : Matrix ι ι ℝ) {B : ℝ → Matrix ι ι ℝ} (hB : ContinuousOn B (Icc 0 1)) :
    ContinuousOn (fun t ↦ (B t * affinePathCov α β S t * (B t)ᵀ -
      B t * (affinePathCrossCov α β S t)ᵀ -
      affinePathCrossCov α β S t * (B t)ᵀ).trace) (Icc 0 1) := by
  have hSc := continuousOn_affinePathCov hsched S
  have hRc := continuousOn_affinePathCrossCov hsched S
  have hBT := (continuous_id (X := Matrix ι ι ℝ)).matrix_transpose.comp_continuousOn hB
  have hRT := (continuous_id (X := Matrix ι ι ℝ)).matrix_transpose.comp_continuousOn hRc
  exact continuousOn_trace
    ((((hB.fun_mul hSc).fun_mul hBT).fun_sub (hB.fun_mul hRT)).fun_sub (hRc.fun_mul hBT))

/-- Continuity on $[0, 1]$ of the target-velocity derivative trace term. -/
theorem continuousOn_deriv_trace {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (S : Matrix ι ι ℝ) :
    ContinuousOn (fun t ↦ (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) + deriv β t ^ 2 • S).trace)
      (Icc 0 1) :=
  continuousOn_trace (((hsched.continuous_deriv_left.pow 2).continuousOn.smul
    continuousOn_const).add
    ((hsched.continuous_deriv_right.pow 2).continuousOn.smul continuousOn_const))

private lemma continuousOn_gram_norm_sq {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (u : EuclideanSpace ℝ ι) :
    ContinuousOn
      (fun t ↦ ‖(deriv β t • (1 : Matrix ι ι ℝ) - β t • A t).toEuclideanLin u‖ ^ 2) (Icc 0 1) := by
  have hM : ContinuousOn (fun t ↦ deriv β t • (1 : Matrix ι ι ℝ) - β t • A t) (Icc 0 1) :=
    ((hβ.continuous_deriv le_rfl).continuousOn.smul continuousOn_const).sub
      (hβ.continuous.continuousOn.smul hA)
  have hv := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) u).continuous.comp
    Matrix.continuous_toEuclideanCLM).comp_continuousOn hM
  exact ((continuous_norm.pow 2).comp_continuousOn hv).congr fun _ _ ↦ by
    simp [Matrix.toEuclideanCLM_apply]

private lemma integral_norm_toEuclideanLin_sub_sq {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (B : Matrix ι ι ℝ) :
    ∫ x, ‖B.toEuclideanLin (x - ∫ y, y ∂μ)‖ ^ 2 ∂μ = (B * TauCeti.covMatrix μ * Bᵀ).trace := by
  have hcongr : ∀ x : EuclideanSpace ℝ ι, ‖B.toEuclideanLin (x - ∫ y, y ∂μ)‖ ^ 2 =
      ⟪(Bᵀ * B).toEuclideanLin (x - ∫ y, y ∂μ), x - ∫ y, y ∂μ⟫ := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [Matrix.toLpLin_one, LinearMap.id_apply, mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_comm] using
      Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix ι ι ℝ) (x - ∫ y, y ∂μ)
  simp_rw [hcongr]
  rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ hμ (Bᵀ * B),
    mul_assoc, Matrix.trace_mul_comm Bᵀ]

omit [DecidableEq ι] in
private lemma integral_norm_add_const_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 2 μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (d : EuclideanSpace ℝ ι) :
    ∫ ω, ‖Y ω + d‖ ^ 2 ∂μ = (∫ ω, ‖Y ω‖ ^ 2 ∂μ) + ‖d‖ ^ 2 := by
  have hexp : (fun ω ↦ ‖Y ω + d‖ ^ 2) = fun ω ↦ (‖Y ω‖ ^ 2 + 2 * ⟪Y ω, d⟫) + ‖d‖ ^ 2 :=
    funext fun _ ↦ norm_add_sq_real _ _
  have hi1 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := hY.integrable_norm_pow two_ne_zero
  have hinner_int : Integrable (fun ω ↦ ⟪Y ω, d⟫) μ :=
    ((hY.continuousLinearMap_comp (innerSL ℝ d)).integrable one_le_two).congr
      (.of_forall fun ω ↦ by simp [real_inner_comm d])
  have hi2 : Integrable (fun ω ↦ 2 * ⟪Y ω, d⟫) μ := hinner_int.const_mul 2
  have hi12 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 + 2 * ⟪Y ω, d⟫) μ := hi1.add hi2
  have hcross : ∫ ω, 2 * ⟪Y ω, d⟫ ∂μ = 0 := by
    rw [integral_const_mul]
    have h := (innerSL ℝ d).integral_comp_comm (hY.integrable one_le_two)
    simp only [innerSL_apply_apply] at h
    have hcongr : ∫ ω, ⟪Y ω, d⟫ ∂μ = ∫ ω, ⟪d, Y ω⟫ ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ real_inner_comm _ _)
    rw [hcongr, h, hmean, inner_zero_right, mul_zero]
  rw [hexp, integral_add hi12 (integrable_const _), integral_add hi1 hi2, hcross, integral_const,
    probReal_univ, one_smul, add_zero]

omit [DecidableEq ι] in
private lemma integral_norm_prod_add_sq {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    {g₀ g₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg₀ : MemLp g₀ 2 ρ₀) (hg₁ : MemLp g₁ 2 p_c) (hm₁ : ∫ x₁, g₁ x₁ ∂p_c = 0) :
    ∫ z, ‖g₀ z.1 + g₁ z.2‖ ^ 2 ∂(ρ₀.prod p_c) =
      (∫ x₀, ‖g₀ x₀‖ ^ 2 ∂ρ₀) + ∫ x₁, ‖g₁ x₁‖ ^ 2 ∂p_c := by
  have h0 := hg₀.comp_measurePreserving (measurePreserving_fst (μ := ρ₀) (ν := p_c))
  have h1 := hg₁.comp_measurePreserving (measurePreserving_snd (μ := ρ₀) (ν := p_c))
  have hi0 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖g₀ z.1‖ ^ 2)
      (ρ₀.prod p_c) := h0.integrable_norm_pow two_ne_zero
  have hi1 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖g₁ z.2‖ ^ 2)
      (ρ₀.prod p_c) := h1.integrable_norm_pow two_ne_zero
  have hi_in : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ⟪g₀ z.1, g₁ z.2⟫)
      (ρ₀.prod p_c) := by
    have hcs : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖g₀ z.1‖ * ‖g₁ z.2‖) (ρ₀.prod p_c) := h0.norm.integrable_mul h1.norm
    exact hcs.mono' (h0.aestronglyMeasurable.inner h1.aestronglyMeasurable)
      (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  have hic : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ 2 * ⟪g₀ z.1, g₁ z.2⟫)
      (ρ₀.prod p_c) := hi_in.const_mul 2
  have hi0c : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖g₀ z.1‖ ^ 2 + 2 * ⟪g₀ z.1, g₁ z.2⟫) (ρ₀.prod p_c) := hi0.add hic
  have hexp : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖g₀ z.1 + g₁ z.2‖ ^ 2) =
      fun z ↦ (‖g₀ z.1‖ ^ 2 + 2 * ⟪g₀ z.1, g₁ z.2⟫) + ‖g₁ z.2‖ ^ 2 :=
    funext fun _ ↦ norm_add_sq_real _ _
  have hcross : ∫ z, 2 * ⟪g₀ z.1, g₁ z.2⟫ ∂(ρ₀.prod p_c) = 0 := by
    rw [integral_const_mul, integral_prod _ hi_in]
    have h : ∀ x₀, ∫ x₁, ⟪g₀ x₀, g₁ x₁⟫ ∂p_c = 0 := fun x₀ ↦ by
      simpa [hm₁] using (innerSL ℝ (g₀ x₀)).integral_comp_comm (hg₁.integrable one_le_two)
    simp [h]
  rw [hexp, integral_add hi0c hi1, integral_add hi0 hic, hcross, add_zero, integral_prod _ hi0,
    integral_prod _ hi1]
  simp

/-- Condition-specific flow-matching loss decomposition for centered affine velocities
$v_c(x, t) = \dot\beta_t b_c + A_t(x - \beta_t b_c)$ starting from $\rho_0 = \mathcal{N}(0, I)$. -/
theorem condFmLoss_centeredAffineVel {p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p_c] (hp : MemLp id 2 p_c) {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (b_c : EuclideanSpace ℝ ι) :
    condFmLoss (stdGaussianSource ι) p_c α β (centeredAffineVel β A b_c) =
      (∫ t in (0 : ℝ)..1,
        ((A t * affinePathCov α β (TauCeti.covMatrix p_c) t * (A t)ᵀ -
            A t * (affinePathCrossCov α β (TauCeti.covMatrix p_c) t)ᵀ -
            affinePathCrossCov α β (TauCeti.covMatrix p_c) t * (A t)ᵀ).trace +
          (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) +
            deriv β t ^ 2 • TauCeti.covMatrix p_c).trace)) +
        ⟪b_c - ∫ x, x ∂p_c, (affineMeanGram β A).toEuclideanLin (b_c - ∫ x, x ∂p_c)⟫ := by
  set ρ₀ := stdGaussianSource ι
  set μ_c := ∫ x, x ∂p_c
  set Sc := TauCeti.covMatrix p_c
  set δ := b_c - μ_c
  have hρ₀ : MemLp id 2 ρ₀ := memLp_two_id_stdGaussianSource
  have hSc_ij : ∀ a b : ι, Sc a b = Sc b a := fun a b ↦ TauCeti.covMatrix_apply_comm p_c a b
  have hinner_t : ∀ t : ℝ,
      (∫ z, ‖centeredAffineVel β A b_c t (interpPath α β z.1 z.2 t) -
          interpVel α β z.1 z.2 t‖ ^ 2 ∂(ρ₀.prod p_c)) =
        ((A t * affinePathCov α β Sc t * (A t)ᵀ - A t * (affinePathCrossCov α β Sc t)ᵀ -
            affinePathCrossCov α β Sc t * (A t)ᵀ).trace +
          (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) + deriv β t ^ 2 • Sc).trace) +
          ‖(deriv β t • (1 : Matrix ι ι ℝ) - β t • A t).toEuclideanLin δ‖ ^ 2 := fun t ↦ by
    set P := α t • A t - deriv α t • (1 : Matrix ι ι ℝ)
    set Q := β t • A t - deriv β t • (1 : Matrix ι ι ℝ)
    set M := deriv β t • (1 : Matrix ι ι ℝ) - β t • A t
    set g₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x₀ ↦ P.toEuclideanLin x₀
    set g₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x₁ ↦ Q.toEuclideanLin (x₁ - μ_c)
    have hpt : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖centeredAffineVel β A b_c t (interpPath α β z.1 z.2 t) - interpVel α β z.1 z.2 t‖ ^ 2) =
        fun z ↦ ‖(g₀ z.1 + g₁ z.2) + M.toEuclideanLin δ‖ ^ 2 := funext fun z ↦ congr_arg
      (fun v ↦ ‖v‖ ^ 2) (by
        simp only [centeredAffineVel_apply, interpPath_apply, interpVel_apply, g₀, g₁, P, Q, M, δ,
          map_sub, map_smul, Matrix.toLpLin_one, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, map_add]; abel)
    have hg₀ : MemLp g₀ 2 ρ₀ := by
      refine (hρ₀.norm.const_mul ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P‖).mono
        ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).continuous.aestronglyMeasurable)
        (.of_forall fun x₀ ↦ ?_)
      simpa only [g₀, Matrix.toEuclideanCLM_apply, id_eq, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).le_opNorm x₀
    have hg₁ : MemLp g₁ 2 p_c := by
      have hsub_lp : MemLp (fun x₁ : EuclideanSpace ℝ ι ↦ x₁ - μ_c) 2 p_c :=
        hp.sub (memLp_const μ_c)
      refine (hsub_lp.norm.const_mul ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q‖).mono
        (((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (.of_forall fun x₁ ↦ ?_)
      simpa only [g₁, Matrix.toEuclideanCLM_apply, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q).le_opNorm (x₁ - μ_c)
    have hm₀ : ∫ x₀, g₀ x₀ ∂ρ₀ = 0 := by
      simpa [g₀, ρ₀, Matrix.toEuclideanCLM_apply] using
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).integral_comp_comm (hρ₀.integrable one_le_two)
    have hm₁ : ∫ x₁, g₁ x₁ ∂p_c = 0 := by
      have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Q).integral_comp_comm
        ((hp.integrable one_le_two).sub (integrable_const μ_c))
      have hsub : ∫ x₁, (x₁ - μ_c) ∂p_c = 0 := by
        change ∫ x₁, (id x₁ - (fun _ ↦ μ_c) x₁) ∂p_c = 0
        rw [integral_sub (hp.integrable one_le_two) (integrable_const μ_c), integral_const,
          probReal_univ, one_smul]
        exact sub_self μ_c
      simpa [g₁, Matrix.toEuclideanCLM_apply, hsub] using h
    have hY : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ g₀ z.1 + g₁ z.2) 2
        (ρ₀.prod p_c) :=
      (hg₀.comp_measurePreserving (measurePreserving_fst (μ := ρ₀) (ν := p_c))).add
        (hg₁.comp_measurePreserving (measurePreserving_snd (μ := ρ₀) (ν := p_c)))
    have hY_mean : ∫ z, (g₀ z.1 + g₁ z.2) ∂(ρ₀.prod p_c) = 0 := by
      have hi0 := (hg₀.comp_measurePreserving
        (measurePreserving_fst (μ := ρ₀) (ν := p_c))).integrable one_le_two
      have hi1 := (hg₁.comp_measurePreserving
        (measurePreserving_snd (μ := ρ₀) (ν := p_c))).integrable one_le_two
      change ∫ z, ((g₀ ∘ Prod.fst) z + (g₁ ∘ Prod.snd) z) ∂(ρ₀.prod p_c) = 0
      rw [integral_add hi0 hi1, integral_prod _ hi0, integral_prod _ hi1]
      simp [hm₀, hm₁]
    rw [hpt, integral_norm_add_const_sq hY hY_mean, integral_norm_prod_add_sq hg₀ hg₁ hm₁]
    have hsq0 : ∫ x₀, ‖g₀ x₀‖ ^ 2 ∂ρ₀ = (P * Pᵀ).trace := by
      simpa [g₀, ρ₀] using integral_norm_toEuclideanLin_sub_sq hρ₀ P
    have hsq1 : ∫ x₁, ‖g₁ x₁‖ ^ 2 ∂p_c = (Q * Sc * Qᵀ).trace := by
      simpa [g₁, μ_c, Sc] using integral_norm_toEuclideanLin_sub_sq hp Q
    rw [hsq0, hsq1]; congr 1
    have hScT : Scᵀ = Sc := by ext a b; exact hSc_ij b a
    have hAT : (A t)ᵀ.trace = (A t).trace := Matrix.trace_transpose (A t)
    have hScAT : (Sc * (A t)ᵀ).trace = (A t * Sc).trace := by
      calc (Sc * (A t)ᵀ).trace = ((A t * Sc)ᵀ).trace := by rw [Matrix.transpose_mul, hScT]
        _ = (A t * Sc).trace := Matrix.trace_transpose _
    simp only [P, Q, affinePathCov_apply, affinePathCrossCov_apply,
      Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      hScT, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      one_mul, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      hAT, hScAT]
    ring
  rw [condFmLoss_def]; simp_rw [hinner_t]
  have hint1 : IntervalIntegrable (fun t ↦
      (A t * affinePathCov α β Sc t * (A t)ᵀ - A t * (affinePathCrossCov α β Sc t)ᵀ -
        affinePathCrossCov α β Sc t * (A t)ᵀ).trace +
      (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) + deriv β t ^ 2 • Sc).trace) volume 0 1 :=
    ((continuousOn_quad_trace hsched Sc hA).fun_add
      (continuousOn_deriv_trace hsched Sc)).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t ↦
      ‖(deriv β t • (1 : Matrix ι ι ℝ) - β t • A t).toEuclideanLin δ‖ ^ 2) volume 0 1 :=
    (continuousOn_gram_norm_sq hsched.contDiff_right hA δ).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_add hint1 hint2,
    ← inner_affineMeanGram_self hsched.contDiff_right hA δ]

/-- Matrix completing-the-square identity around `optAffineLin α β S t`. -/
theorem sub_optAffineLin_mul_affinePathCov_mul_transpose (α β : ℝ → ℝ) {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (A : Matrix ι ι ℝ) {t : ℝ} (ht : IsUnit (affinePathCov α β S t)) :
    (A - optAffineLin α β S t) * affinePathCov α β S t * (A - optAffineLin α β S t)ᵀ =
      A * affinePathCov α β S t * Aᵀ - A * (affinePathCrossCov α β S t)ᵀ -
        affinePathCrossCov α β S t * Aᵀ +
        affinePathCrossCov α β S t * (affinePathCov α β S t)⁻¹ *
          (affinePathCrossCov α β S t)ᵀ := by
  set St := affinePathCov α β S t
  set Rt := affinePathCrossCov α β S t
  have hunit : IsUnit St.det := (Matrix.isUnit_iff_isUnit_det _).mp ht
  have hSt_inv_symm : (St⁻¹)ᵀ = St⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,
      Matrix.isHermitian_iff_isSymm.mp (isHermitian_affinePathCov α β hS t)]
  change (A - Rt * St⁻¹) * St * (A - Rt * St⁻¹)ᵀ =
    A * St * Aᵀ - A * Rtᵀ - Rt * Aᵀ + Rt * St⁻¹ * Rtᵀ
  rw [Matrix.transpose_sub, Matrix.transpose_mul, hSt_inv_symm]
  calc (A - Rt * St⁻¹) * St * (Aᵀ - St⁻¹ * Rtᵀ)
      = (A * St - Rt * (St⁻¹ * St)) * (Aᵀ - St⁻¹ * Rtᵀ) := by rw [sub_mul, mul_assoc]
    _ = (A * St - Rt) * (Aᵀ - St⁻¹ * Rtᵀ) := by rw [Matrix.nonsing_inv_mul _ hunit, mul_one]
    _ = A * St * Aᵀ - A * (St * St⁻¹) * Rtᵀ - Rt * Aᵀ + Rt * St⁻¹ * Rtᵀ := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
    _ = A * St * Aᵀ - A * Rtᵀ - Rt * Aᵀ + Rt * St⁻¹ * Rtᵀ := by
        rw [Matrix.mul_nonsing_inv _ hunit, mul_one]

omit [DecidableEq ι] in
private lemma mul_mul_transpose_diag (M Q : Matrix ι ι ℝ) (i : ι) :
    (M * Q * Mᵀ) i i = (M i) ⬝ᵥ Q.mulVec (M i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq ι] in
/-- Trace of $M Q M^\top$ is nonnegative when $Q$ is positive semidefinite. -/
theorem trace_mul_posSemidef_mul_transpose_nonneg (M : Matrix ι ι ℝ) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) : 0 ≤ (M * Q * Mᵀ).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [Matrix.diag_apply, mul_mul_transpose_diag] using hQ.dotProduct_mulVec_nonneg (M i)

omit [DecidableEq ι] in
/-- For positive definite $Q$, $(M Q M^\top).\mathrm{trace} = 0$ if and only if $M = 0$. -/
theorem trace_mul_posDef_mul_transpose_eq_zero_iff (M : Matrix ι ι ℝ) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) : (M * Q * Mᵀ).trace = 0 ↔ M = 0 := by
  constructor
  · intro htr
    rw [Matrix.trace] at htr
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      simpa [Matrix.diag_apply, mul_mul_transpose_diag] using
        hQ.posSemidef.dotProduct_mulVec_nonneg (M i)).mp htr
    ext i j
    have hi : M i = 0 := by
      by_contra hne
      have hpos : 0 < (M i) ⬝ᵥ Q.mulVec (M i) := by simpa using hQ.dotProduct_mulVec_pos hne
      have hz := hall i (Finset.mem_univ i)
      simp only [Matrix.diag_apply, mul_mul_transpose_diag] at hz; linarith
    simp [hi]
  · rintro rfl; simp

omit [Fintype ι] [DecidableEq ι] in
private lemma integral_pos_of_continuousOn_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hnn : ∀ t ∈ Icc 0 1, 0 ≤ f t) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 1) (hpos : 0 < f t₀) :
    0 < ∫ t in (0 : ℝ)..1, f t := by
  rcases Metric.continuousWithinAt_iff.mp (hf t₀ ht₀) (f t₀ / 2) (half_pos hpos)
    with ⟨δ, hδ, hball⟩
  set a := max (0 : ℝ) (t₀ - δ / 2)
  set b := min (1 : ℝ) (t₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := lt_min (max_lt zero_lt_one (by linarith [ht₀.1, ht₀.2, hδ]))
    (max_lt (by linarith [ht₀.1, ht₀.2, hδ]) (by linarith [hδ]))
  have hsub : ∀ s ∈ Icc a b, f t₀ / 2 ≤ f s := fun s hs ↦ by
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (t₀ - δ / 2), hs.1],
        by linarith [min_le_right (1 : ℝ) (t₀ + δ / 2), hs.2]⟩
    linarith [(abs_lt.mp (Real.dist_eq (f s) (f t₀) ▸
      hball ⟨ha0.trans hs.1, hs.2.trans hb1⟩ hdist)).1]
  have hint := fun x y (hxy : Icc x y ⊆ Icc 0 1) (hle : x ≤ y) ↦
    (hf.mono hxy).intervalIntegrable_of_Icc (μ := volume) hle
  have hsplit : (∫ t in (0 : ℝ)..1, f t) =
      ((∫ t in (0 : ℝ)..a, f t) + ∫ t in a..b, f t) + ∫ t in b..1, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 b (Icc_subset_Icc_right hb1) (ha0.trans hab.le))
        (hint b 1 (Icc_subset_Icc_left (ha0.trans hab.le)) hb1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 a (Icc_subset_Icc_right (hab.le.trans hb1)) ha0)
        (hint a b (Icc_subset_Icc ha0 hb1) hab.le)]
  have h1 := intervalIntegral.integral_nonneg (μ := volume) ha0
    fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hab.le.trans hb1)⟩
  have h3 := intervalIntegral.integral_nonneg (μ := volume) hb1
    fun t ht ↦ hnn t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
  have h2 : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
    simpa [smul_eq_mul, mul_div_assoc] using intervalIntegral.integral_mono_on hab.le
      intervalIntegrable_const (hint a b (Icc_subset_Icc ha0 hb1) hab.le) hsub
  rw [hsplit]; linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos)]

/-- Sufficient schedule condition for `affineMeanGram β A` to be positive definite: if $\beta$ is
$C^1$ with $\beta_0 = 0$ and $\dot\beta_0 \neq 0$, then $G(A) \succ 0$ for every continuous $A$ on
$[0, 1]$. -/
theorem posDef_affineMeanGram_of_deriv_zero_ne_zero {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβ0 : β 0 = 0) (hd0 : deriv β 0 ≠ 0) {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) : (affineMeanGram β A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_affineMeanGram β A, fun v hv ↦ ?_⟩
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun h ↦ hv (congr_arg WithLp.ofLp h)
  have hquad : star v ⬝ᵥ (affineMeanGram β A).mulVec v =
      ⟪u, (affineMeanGram β A).toEuclideanLin u⟫ := by
    simp [u, PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hquad, inner_affineMeanGram_self hβ hA u]
  refine integral_pos_of_continuousOn_nonneg (continuousOn_gram_norm_sq hβ hA u)
    (fun _ _ ↦ sq_nonneg _) (left_mem_Icc.mpr zero_le_one) ?_
  have h0 : ‖(deriv β 0 • (1 : Matrix ι ι ℝ) - β 0 • A 0).toEuclideanLin u‖ ^ 2 =
      (|deriv β 0| * ‖u‖) ^ 2 := by simp [hβ0, norm_smul]
  rw [h0]; exact sq_pos_of_pos (mul_pos (abs_pos.mpr hd0) (norm_pos_iff.mpr hu))

/-- Continuity of `optAffineLin α β S` on $[0, 1]$ when `affinePathCov α β S t` is invertible on
$[0, 1]$. -/
theorem continuousOn_optAffineLin {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (S : Matrix ι ι ℝ) (hunit : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β S t)) :
    ContinuousOn (optAffineLin α β S) (Icc 0 1) := by
  have hS := continuousOn_affinePathCov hsched S
  have hdet : ∀ t ∈ Icc 0 1, (affinePathCov α β S t).det ≠ 0 := fun t ht ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)).ne_zero
  have hcramer : ContinuousOn
      (fun t ↦ ((affinePathCov α β S t).det)⁻¹ • (affinePathCov α β S t).adjugate) (Icc 0 1) :=
    (((continuous_id (X := Matrix ι ι ℝ)).matrix_det.comp_continuousOn hS).inv₀ hdet).smul
      ((continuous_id (X := Matrix ι ι ℝ)).matrix_adjugate.comp_continuousOn hS)
  exact (continuousOn_affinePathCrossCov hsched S).mul
    (hcramer.congr fun _ _ ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv'])

/-- Mean trajectory of `centeredAffineVel β A b_c` from zero initial mean equals $\beta_t b_c$ on
$[0, 1]$ for every continuous $A$. -/
theorem affineMean_centeredAffineVel_zero {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (b_c : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    affineMean A (fun s ↦ deriv β s • b_c - β s • (A s).toEuclideanLin b_c) 0 t = β t • b_c := by
  rcases isInterpSchedule_iff.mp hsched with ⟨_, hβ_diff, _, _, hβ0, _⟩
  refine (eq_affineMean_of_hasDerivWithinAt hA (continuousOn_centeredDrift hβ_diff hA b_c)
    (m := fun s ↦ β s • b_c) (by simp [hβ0]) (fun s _ ↦ ?_) t ht).symm
  exact (((hβ_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt).smul_const
    b_c).hasDerivWithinAt.congr_deriv (by simp only [map_smul]; abel)

/-- Covariance trajectory of `optAffineLin α β S` from unit initial covariance equals
`affinePathCov α β S t` on $[0, 1]$. -/
theorem affineCov_optAffineLin_one {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hunit : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β S t)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    affineCov (optAffineLin α β S) 1 t = affinePathCov α β S t := by
  rcases isInterpSchedule_iff.mp hsched with ⟨hα_diff, hβ_diff, hα0, _, hβ0, _⟩
  refine (eq_affineCov_of_hasDerivWithinAt (continuousOn_optAffineLin hsched S hunit)
    (by simp [hα0, hβ0]) (fun s hs i j ↦ ?_) t ht).symm
  have hαd : HasDerivAt α (deriv α s) s :=
    (hα_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hβd : HasDerivAt β (deriv β s) s :=
    (hβ_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hfun : (fun u ↦ (α u * α u) * (1 : Matrix ι ι ℝ) i j + (β u * β u) * S i j) =
      fun u ↦ affinePathCov α β S u i j :=
    funext fun u ↦ by simp [affinePathCov_apply, sq]
  have hd : HasDerivAt (fun u ↦ affinePathCov α β S u i j)
      ((deriv α s * α s + α s * deriv α s) * (1 : Matrix ι ι ℝ) i j +
        (deriv β s * β s + β s * deriv β s) * S i j) s :=
    hfun ▸ (((hαd.mul hαd).mul_const _).add ((hβd.mul hβd).mul_const _))
  have hs_unit : IsUnit (affinePathCov α β S s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hunit s hs)
  have hAS : optAffineLin α β S s * affinePathCov α β S s = affinePathCrossCov α β S s := by
    rw [optAffineLin_apply, mul_assoc, Matrix.nonsing_inv_mul _ hs_unit, mul_one]
  have hSA : affinePathCov α β S s * (optAffineLin α β S s)ᵀ = affinePathCrossCov α β S s := by
    have h1 := congr_arg Matrix.transpose hAS
    rwa [Matrix.transpose_mul,
      Matrix.isHermitian_iff_isSymm.mp (isHermitian_affinePathCov α β hS s),
      Matrix.isHermitian_iff_isSymm.mp (isHermitian_affinePathCrossCov α β hS s)] at h1
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rw [hAS, hSA]
  simp only [affinePathCrossCov_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma affinePropagator_congr_Icc {A₁ A₂ : ℝ → Matrix ι ι ℝ}
    (h : EqOn A₁ A₂ (Icc 0 1)) (t : ℝ) : affinePropagator A₁ t = affinePropagator A₂ t := by
  have hcl : (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (A₁ (Set.projIcc (0 : ℝ) 1 zero_le_one s))) =
      fun s : ℝ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (A₂ (Set.projIcc (0 : ℝ) 1 zero_le_one s)) :=
    funext fun s ↦ congr_arg _ (h (Set.projIcc (0 : ℝ) 1 zero_le_one s).2)
  rw [affinePropagator_def, affinePropagator_def, hcl]

private lemma affineShift_congr_Icc {A₁ A₂ : ℝ → Matrix ι ι ℝ}
    {r₁ r₂ : ℝ → EuclideanSpace ℝ ι} (hA : EqOn A₁ A₂ (Icc 0 1))
    (hr : EqOn r₁ r₂ (Icc 0 1)) (t : ℝ) : affineShift A₁ r₁ t = affineShift A₂ r₂ t := by
  have hclA : (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (A₁ (Set.projIcc (0 : ℝ) 1 zero_le_one s))) =
      fun s : ℝ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (A₂ (Set.projIcc (0 : ℝ) 1 zero_le_one s)) :=
    funext fun s ↦ congr_arg _ (hA (Set.projIcc (0 : ℝ) 1 zero_le_one s).2)
  rw [affineShift_def, affineShift_def]
  simp_rw [hclA, fun s ↦ hr (Set.projIcc (0 : ℝ) 1 zero_le_one s).2]

/-- Endpoint law of `centeredAffineVel β A b_c` equals $\mathcal{N}(b_c, S)$ whenever $A$ agrees
with `optAffineLin α β S` on $[0, 1]$. -/
theorem centeredAffineEndpointLaw_optAffineLin {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hunit : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β S t)) {A : ℝ → Matrix ι ι ℝ}
    (hA_eq : EqOn A (optAffineLin α β S) (Icc 0 1)) (b_c : EuclideanSpace ℝ ι) :
    centeredAffineEndpointLaw β A b_c = multivariateGaussian b_c S := by
  rcases isInterpSchedule_iff.mp hsched with ⟨_, _, _, hα1, _, hβ1⟩
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hm := affineMean_centeredAffineVel_zero hsched
    (continuousOn_optAffineLin hsched S hunit) b_c h1_mem
  rw [affineMean_zero_source, hβ1, one_smul] at hm
  have hcov := affineCov_optAffineLin_one hsched hS hunit h1_mem
  rw [affineCov_one_source, affinePathCov_apply, hα1, hβ1] at hcov
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, one_pow,
    one_smul, zero_add] at hcov
  have hr_eq : EqOn (fun s ↦ deriv β s • b_c - β s • (A s).toEuclideanLin b_c)
      (fun s ↦ deriv β s • b_c - β s • (optAffineLin α β S s).toEuclideanLin b_c) (Icc 0 1) :=
    fun _ hs ↦ by simp [hA_eq hs]
  rw [centeredAffineEndpointLaw_def, centeredAffineFlowMap_def, map_affineFlowMap_stdGaussianSource,
    affinePropagator_congr_Icc hA_eq, affineShift_congr_Icc hA_eq hr_eq, hm, hcov]

/-- Integrated matrix square completion for centered affine drift excess risk on $[0, 1]$. -/
theorem excess_trace_integral {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hunit : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β S t)) {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1,
      (A t * affinePathCov α β S t * (A t)ᵀ - A t * (affinePathCrossCov α β S t)ᵀ -
        affinePathCrossCov α β S t * (A t)ᵀ).trace) -
      (∫ t in (0 : ℝ)..1,
        (optAffineLin α β S t * affinePathCov α β S t * (optAffineLin α β S t)ᵀ -
          optAffineLin α β S t * (affinePathCrossCov α β S t)ᵀ -
          affinePathCrossCov α β S t * (optAffineLin α β S t)ᵀ).trace) =
      ∫ t in (0 : ℝ)..1,
        ((A t - optAffineLin α β S t) * affinePathCov α β S t *
          (A t - optAffineLin α β S t)ᵀ).trace := by
  set A_star := optAffineLin α β S
  rw [← intervalIntegral.integral_sub
    ((continuousOn_quad_trace hsched S hA).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_quad_trace hsched S
      (continuousOn_optAffineLin hsched S hunit)).intervalIntegrable_of_Icc zero_le_one)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h1 := congr_arg Matrix.trace
    (sub_optAffineLin_mul_affinePathCov_mul_transpose α β hS.isHermitian (A t) (hunit t ht))
  have h2 := congr_arg Matrix.trace
    (sub_optAffineLin_mul_affinePathCov_mul_transpose α β hS.isHermitian (A_star t) (hunit t ht))
  simp only [A_star, sub_self, zero_mul, Matrix.trace_zero, Matrix.trace_add,
    Matrix.trace_sub] at h1 h2
  simp only [Matrix.trace_sub]; linarith

/-- Zero excess trace risk forces $A_t = A_t^\star$ everywhere on $[0, 1]$. -/
theorem eqOn_optAffineLin_of_excess_le_zero {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hunit : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β S t)) {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1))
    (hle : ∫ t in (0 : ℝ)..1,
      ((A t - optAffineLin α β S t) * affinePathCov α β S t *
        (A t - optAffineLin α β S t)ᵀ).trace ≤ 0) :
    EqOn A (optAffineLin α β S) (Icc 0 1) := by
  have hD : ContinuousOn (fun t ↦ A t - optAffineLin α β S t) (Icc 0 1) :=
    hA.sub (continuousOn_optAffineLin hsched S hunit)
  have hf_cont : ContinuousOn (fun t ↦ ((A t - optAffineLin α β S t) *
      affinePathCov α β S t * (A t - optAffineLin α β S t)ᵀ).trace) (Icc 0 1) :=
    continuousOn_trace ((hD.fun_mul (continuousOn_affinePathCov hsched S)).fun_mul
      ((continuous_id (X := Matrix ι ι ℝ)).matrix_transpose.comp_continuousOn hD))
  have hnn : ∀ t ∈ Icc 0 1, 0 ≤ ((A t - optAffineLin α β S t) * affinePathCov α β S t *
      (A t - optAffineLin α β S t)ᵀ).trace := fun t _ ↦
    trace_mul_posSemidef_mul_transpose_nonneg _ (posSemidef_affinePathCov α β hS t)
  intro t₀ ht₀; by_contra hne
  have htr_ne : ((A t₀ - optAffineLin α β S t₀) * affinePathCov α β S t₀ *
      (A t₀ - optAffineLin α β S t₀)ᵀ).trace ≠ 0 := by
    rw [ne_eq, trace_mul_posDef_mul_transpose_eq_zero_iff _
      (posDef_affinePathCov_of_isUnit α β hS (hunit t₀ ht₀)), sub_eq_zero]
    exact hne
  linarith [integral_pos_of_continuousOn_nonneg hf_cont hnn ht₀
    (lt_of_le_of_ne (hnn t₀ ht₀) htr_ne.symm)]

/-- Nonnegativity of the quadratic form induced by `affineMeanGram β A`. -/
theorem inner_affineMeanGram_nonneg {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, (affineMeanGram β A).toEuclideanLin v⟫ := by
  rw [inner_affineMeanGram_self hβ hA]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- `affineMeanGram β` depends on `A` only through its values on $[0, 1]$. -/
theorem affineMeanGram_congr_Icc (β : ℝ → ℝ) {A₁ A₂ : ℝ → Matrix ι ι ℝ}
    (h : EqOn A₁ A₂ (Icc 0 1)) : affineMeanGram β A₁ = affineMeanGram β A₂ := by
  ext i j; simp only [affineMeanGram_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht; rw [h ht]

/-- A nonpositive quadratic form against a positive definite matrix forces the vector to
vanish. -/
theorem eq_zero_of_inner_posDef_le_zero {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {v : EuclideanSpace ℝ ι} (hle : ⟪v, G.toEuclideanLin v⟫ ≤ 0) : v = 0 := by
  by_contra hne
  have hne' : v.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
  have hpos : 0 < ⟪v, G.toEuclideanLin v⟫ := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
      hG.dotProduct_mulVec_pos hne'
  linarith

/-- Closed-form Jeffreys representational distance between multivariate Gaussians sharing a
positive definite covariance matrix $S$: squared Mahalanobis distance. -/
theorem flowJeffreysReal_same_cov {C : Type*} (m : C → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (a b : C) :
    flowJeffreysReal (fun c ↦ multivariateGaussian (m c) S) a b =
      ⟪m a - m b, S⁻¹.toEuclideanLin (m a - m b)⟫ := by
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hneg : m b - m a = -(m a - m b) := by abel
  rw [flowJeffreysReal_def, toReal_jeffreysDiv_multivariateGaussian _ _ hS hS,
    Matrix.nonsing_inv_mul _ hunit, Matrix.trace_one, hneg, map_neg, inner_neg_left,
    inner_neg_right, neg_neg, map_add, LinearMap.add_apply, inner_add_right]
  ring

end CenteredAffineDecomposition

end Papers.arxiv_2609_31544
