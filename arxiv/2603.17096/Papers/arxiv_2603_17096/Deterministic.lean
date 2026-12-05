/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Toan Nguyen, César A. Uribe,
   "Intrinsic Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded
   Sectional Curvature", arXiv:2603.17096, https://arxiv.org/abs/2603.17096v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17096.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deterministic Geometric, Spectral, and Series Estimates

This module establishes the deterministic geometric, spectral, and analytic results of Nguyen and
Uribe (*Intrinsic Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded
Sectional Curvature*, `arXiv:2603.17096v1`, Sections 2–3), proved directly under standard Lean
axioms from `PaperLib.Geometry.Riemannian.HingedCosineLaw`,
`PaperLib.Geometry.Riemannian.FrechetStationarity`, and
`PaperLib.LinearAlgebra.Matrix.MixingSpectralGap`:

1. Positivity and contraction bounds for the algorithm constants `s`, `ξ`, `ρ₁`, `ρ₂`, `B`, `C(ξ)`.
2. Canonical normal-domain properties, hinged laws of cosines (`lemma:cosine-law`), Riemannian
   logarithm distortion bounds (`lemma:bound-diff-log`), Lipschitz continuity from bounded
   Riemannian gradients (`assum:bounded-grad`), constrained Fréchet mean existence and first-order
   stationarity (`rem:Frechet-mean-exist`), and well-definedness of the gradient and consensus
   updates (`lemma:stay-in-X`).
3. Network spectral gap `σ₂(W) < 1`, upper/lower Fréchet variance comparison bounds
   (`lemma:y_variance`), pointwise consensus Lyapunov descent, and Fréchet variance contraction
   under the intrinsic consensus update (`prop:var_x_var_y_alg_1`).
4. Harmonic and sublinear step-size sum bounds together with the unrolled `O(1 / t)` consensus
   recurrence.

## Main declarations

* `Papers.arxiv_2603_17096.hinged_cosine_law_upper` and
  `Papers.arxiv_2603_17096.hinged_cosine_law_lower`: Lemma 1.
* `Papers.arxiv_2603_17096.dist_le_logDistortion_norm_sub_logMap` and
  `Papers.arxiv_2603_17096.norm_sub_logMap_le_logDistortion_dist`: Lemma 2.
* `Papers.arxiv_2603_17096.lipschitzOn_of_hasBoundedRiemannianGradient`: Lipschitz consequence of
  Assumption 3.
* `Papers.arxiv_2603_17096.sum_logMap_eq_zero_of_isConstrainedFrechetMean` and
  `exists_isConstrainedFrechetMean_of_isClosed`: Remark 1 and constrained Fréchet mean stationarity.
* `Papers.arxiv_2603_17096.gradientStep_vec_mem_normalBall` and
  `Papers.arxiv_2603_17096.consensusStep_vec_mem_normalBall`: Lemma 3.
* `Papers.arxiv_2603_17096.weighted_pairwise_dist_sq_le_four_mul_frechetVariance` and
  `Papers.arxiv_2603_17096.frechetVariance_le_weighted_pairwise_dist_sq`: Lemma 4.
* `Papers.arxiv_2603_17096.sum_dist_sq_consensusStep_le`: pointwise consensus Lyapunov descent.
* `Papers.arxiv_2603_17096.frechetVariance_consensusStep_le`: Proposition 5.
* `Papers.arxiv_2603_17096.sum_inv_Icc_le_one_add_log`,
  `Papers.arxiv_2603_17096.sqrt_le_sum_inv_sqrt_Icc`, and
  `Papers.arxiv_2603_17096.unroll_consensus_recurrence`: harmonic/sublinear series bounds and
  `O(1 / t)` recurrence unrolling.

## Source correspondence

* `main.tex`:
  * Remark 1 (`\label{rem:Frechet-mean-exist}`, lines 290–292):
    `exists_isConstrainedFrechetMean_of_isClosed`,
    `sum_logMap_eq_zero_of_isConstrainedFrechetMean`.
  * Assumption 3 consequence (`\label{assum:bounded-grad}`, line 296):
    `lipschitzOn_of_hasBoundedRiemannianGradient`.
  * Lemma 1 (`\label{lemma:cosine-law}`, lines 356–364): `hinged_cosine_law_upper`,
    `hinged_cosine_law_lower`.
  * Lemma 2 (`\label{lemma:bound-diff-log}`, lines 366–372):
    `dist_le_logDistortion_norm_sub_logMap`, `norm_sub_logMap_le_logDistortion_dist`.
  * Lemma 3 (`\label{lemma:stay-in-X}`, lines 374–404): `gradientStep_vec_mem_normalBall`,
    `consensusStep_vec_mem_normalBall`, `logMap_gradientStep`, `logMap_consensusStep`.
  * Lemma 4 (`\label{lemma:y_variance}`, lines 408–441):
    `weighted_pairwise_dist_sq_le_four_mul_frechetVariance`,
    `frechetVariance_le_weighted_pairwise_dist_sq`.
  * Proposition 5 (`\label{prop:var_x_var_y_alg_1}`, lines 443–447):
    `sum_dist_sq_consensusStep_le`, `frechetVariance_consensusStep_le`.
  * Equations (7)–(8) & (12) (lines 506–531, 673–687): `unroll_consensus_recurrence`,
    `sum_inv_Icc_le_one_add_log`, `sqrt_le_sum_inv_sqrt_Icc`.

## Formalization Notes

None in this module; see `README.md`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2603_17096

section ParameterLemmas

/-- `η₀ = min {1, D / G} > 0` when `D > 0` and `G > 0`. -/
theorem initialStepSize_pos {D G : ℝ} (hD : 0 < D) (hG : 0 < G) :
    0 < initialStepSize D G := by
  rw [initialStepSize_def]
  exact lt_min zero_lt_one (div_pos hD hG)

/-- `η₀ ≤ 1`. -/
theorem initialStepSize_le_one (D G : ℝ) : initialStepSize D G ≤ 1 := by
  rw [initialStepSize_def]
  exact min_le_left _ _

/-- `η₀ ≤ D / G`. -/
theorem initialStepSize_le_div (D G : ℝ) : initialStepSize D G ≤ D / G := by
  rw [initialStepSize_def]
  exact min_le_right _ _

/-- `η₀ * G ≤ D` when `G > 0`. -/
theorem initialStepSize_mul_le_diam (D : ℝ) {G : ℝ} (hG : 0 < G) :
    initialStepSize D G * G ≤ D :=
  (le_div_iff₀ hG).mp (initialStepSize_le_div D G)

/-- `η_t = η₀ / √t > 0` for `η₀ > 0` and `t ≥ 1`. -/
theorem stepSize_pos {η₀ : ℝ} (hη₀ : 0 < η₀) {t : ℕ} (ht : 1 ≤ t) :
    0 < stepSize η₀ t := by
  rw [stepSize_def]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht)
  exact div_pos hη₀ (Real.sqrt_pos.mpr ht_pos)

/-- `η_t ≤ η₀` for `η₀ ≥ 0` and `t ≥ 1`. -/
theorem stepSize_le_initial {η₀ : ℝ} (hη₀ : 0 ≤ η₀) {t : ℕ} (ht : 1 ≤ t) :
    stepSize η₀ t ≤ η₀ := by
  rw [stepSize_def]
  have ht_ge : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr ht)
  exact div_le_self hη₀ ht_ge

/-- `η_t ^ 2 = η₀ ^ 2 / t`. -/
theorem stepSize_sq (η₀ : ℝ) (t : ℕ) :
    stepSize η₀ t ^ 2 = η₀ ^ 2 / (t : ℝ) := by
  rw [stepSize_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]

/-- `s = C₂ / (2 C₁) > 0` when `C₁ ≥ 1` and `C₂ > 0`. -/
theorem consensusStepSize_pos {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 0 < C₂) :
    0 < consensusStepSize C₁ C₂ := by
  rw [consensusStepSize_def]
  exact div_pos hC₂ (by linarith)

/-- `s = C₂ / (2 C₁) ≤ 1 / 2` when `C₁ ≥ 1` and `C₂ ≤ 1`. -/
theorem consensusStepSize_le_half {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : C₂ ≤ 1) :
    consensusStepSize C₁ C₂ ≤ 1 / 2 := by
  rw [consensusStepSize_def, div_le_div_iff₀ (by linarith) zero_lt_two]
  linarith

/-- `0 < ξ` when `1 ≤ C₁`, `0 < C₂`, `0 ≤ C₄`, and `σ₂ < 1`. -/
theorem xiParam_pos {C₁ C₂ C₄ D σ₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 0 < C₂)
    (hC₄ : 0 ≤ C₄) (hσ₂ : σ₂ < 1) :
    0 < xiParam C₁ C₂ C₄ D σ₂ := by
  rw [xiParam_def]
  have hnum : 0 < C₂ ^ 3 * (1 - σ₂) := mul_pos (pow_pos hC₂ 3) (sub_pos.mpr hσ₂)
  have hbase : 0 < 1 + C₄ * D ^ 2 := by positivity
  have hden : 0 < 4 * C₁ * (1 + C₄ * D ^ 2) ^ 2 := by positivity
  exact div_pos hnum hden

/-- `ξ < 1` when `1 ≤ C₁`, `0 < C₂ ≤ 1`, `0 ≤ C₄`, and `0 ≤ σ₂`. -/
theorem xiParam_lt_one {C₁ C₂ C₄ D σ₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂_pos : 0 < C₂)
    (hC₂_le : C₂ ≤ 1) (hC₄ : 0 ≤ C₄) (hσ₂ : 0 ≤ σ₂) :
    xiParam C₁ C₂ C₄ D σ₂ < 1 := by
  rw [xiParam_def]
  have hbase : 1 ≤ 1 + C₄ * D ^ 2 := by nlinarith [sq_nonneg D]
  have hsq : 1 ≤ (1 + C₄ * D ^ 2) ^ 2 := by nlinarith
  have hden : 4 ≤ 4 * C₁ * (1 + C₄ * D ^ 2) ^ 2 := by nlinarith
  have hc2_pow : C₂ ^ 3 ≤ 1 := pow_le_one₀ hC₂_pos.le hC₂_le
  have hnum : C₂ ^ 3 * (1 - σ₂) ≤ 1 := by nlinarith [pow_nonneg hC₂_pos.le 3]
  rw [div_lt_one (by linarith)]
  linarith

/-- `0 < ρ₁` when `ξ < 1`. -/
theorem rho1Param_pos {ξ : ℝ} (hξ : ξ < 1) : 0 < rho1Param ξ := by
  rw [rho1Param_def]; linarith

/-- `ρ₁ < 1` when `0 < ξ`. -/
theorem rho1Param_lt_one {ξ : ℝ} (hξ : 0 < ξ) : rho1Param ξ < 1 := by
  rw [rho1Param_def]; linarith

/-- `0 < ρ₂` when `0 < ξ` and `ξ < 1`. -/
theorem rho2Param_pos {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) : 0 < rho2Param ξ := by
  rw [rho2Param_def]
  nlinarith

/-- `ρ₂ < 1` when `0 < ξ`. -/
theorem rho2Param_lt_one {ξ : ℝ} (hξ₀ : 0 < ξ) : rho2Param ξ < 1 := by
  rw [rho2Param_def]
  nlinarith

/-- Contraction factor identity `ρ₁ * (1 + ξ) = ρ₂`. -/
theorem rho1_mul_one_add_xi_eq_rho2 (ξ : ℝ) :
    rho1Param ξ * (1 + ξ) = rho2Param ξ := by
  rw [rho1Param_def, rho2Param_def]
  ring

/-- `0 ≤ B` when `1 ≤ C₁` and `0 < ξ < 1`. -/
theorem bParam_nonneg {C₁ ξ σ δ : ℝ} (hC₁ : 1 ≤ C₁) (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) :
    0 ≤ bParam C₁ ξ σ δ := by
  rw [bParam_def]
  have h1 : 0 ≤ 1 - ξ := by linarith
  have h2 : 0 ≤ 2 * C₁ * (σ ^ 2 + δ ^ 2) + ξ⁻¹ * δ ^ 2 := by positivity
  exact mul_nonneg h1 h2

/-- `0 < C(ξ)` when `0 < ξ`. -/
theorem cXiParam_pos {ξ : ℝ} (hξ₀ : 0 < ξ) : 0 < cXiParam ξ := by
  rw [cXiParam_def]
  positivity

/-- Quadratic step-size identity `C₂ * s - C₁ * s^2 = C₂^2 / (4 C₁)` for `s = C₂ / (2 C₁)`. -/
theorem consensus_quadratic_eq {C₁ C₂ : ℝ} (hC₁ : C₁ ≠ 0) :
    C₂ * consensusStepSize C₁ C₂ - C₁ * consensusStepSize C₁ C₂ ^ 2 =
      C₂ ^ 2 / (4 * C₁) := by
  rw [consensusStepSize_def]
  field_simp
  ring

end ParameterLemmas

section GradientStepBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Lemma 3 (gradient step norm bound).** The gradient step tangent vector `-η_t • g_hat` has
norm at most `D`. -/
theorem norm_gradientStep_vec_le_diam {x : M} {η₀ D G : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ D / G) (hG : 0 < G)
    {g_hat : TangentSpace I x} (hg : ‖g_hat‖ ≤ G) :
    ‖-stepSize η₀ t • g_hat‖ ≤ D := by
  have hηt_pos : 0 < stepSize η₀ t := stepSize_pos hη₀_pos ht
  have hηt_le : stepSize η₀ t ≤ η₀ := stepSize_le_initial hη₀_pos.le ht
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hηt_pos]
  calc
    stepSize η₀ t * ‖g_hat‖ ≤ η₀ * G :=
      mul_le_mul hηt_le hg (norm_nonneg _) hη₀_pos.le
    _ ≤ (D / G) * G := mul_le_mul_of_nonneg_right hη₀_le hG.le
    _ = D := div_mul_cancel₀ D hG.ne'

end GradientStepBounds

section NormalDomainAndWellDefinedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The canonical normal-ball radius strictly exceeds the diameter bound `D`. -/
theorem diam_lt_normalRadius {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D) :
    D < normalRadius I M X D := by
  rw [normalRadius_def]
  split_ifs with htop
  · linarith
  · have hlt : D < (injRadiusOn I M X).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hdom.diam_pos.le htop).mp hdom.diam_lt_injOn
    linarith

/-- The canonical normal-ball radius is strictly positive. -/
theorem normalRadius_pos {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D) :
    0 < normalRadius I M X D :=
  lt_trans hdom.diam_pos (diam_lt_normalRadius I M hdom)

/-- At every point `x ∈ X`, the canonical normal-ball radius is strictly less than the
injectivity radius at `x`. -/
theorem normalRadius_lt_injectivityRadiusAt {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D) {x : M} (hx : x ∈ X) :
    ENNReal.ofReal (normalRadius I M X D) < TauCeti.Manifold.injectivityRadiusAt I M x := by
  have hle : injRadiusOn I M X ≤ TauCeti.Manifold.injectivityRadiusAt I M x := by
    rw [injRadiusOn_def]
    exact biInf_le (fun y ↦ TauCeti.Manifold.injectivityRadiusAt I M y) hx
  refine lt_of_lt_of_le ?_ hle
  rw [normalRadius_def]
  split_ifs with htop
  · rw [htop]
    exact ENNReal.ofReal_lt_top
  · have hlt : D < (injRadiusOn I M X).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hdom.diam_pos.le htop).mp hdom.diam_lt_injOn
    have hnonneg : 0 ≤ (D + (injRadiusOn I M X).toReal) / 2 := by linarith [hdom.diam_pos]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hnonneg htop).mpr (by linarith)

private theorem geodConvex_ball {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D) :
    ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      TauCeti.Manifold.riemannianExp I M x
        (t • TauCeti.Manifold.riemannianLog I M x (Metric.ball 0 (normalRadius I M X D)) y) ∈
          X := by
  intro x hx y hy t ht
  simpa only [logMap_def, normalBall_def] using
    (isGeodesicallyConvexSet_iff (I := I) (M := M)).mp hdom.geodConvex x hx y hy t ht

private theorem dist_lt_normalRadius {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D) :
    ∀ x ∈ X, ∀ y ∈ X, dist x y < normalRadius I M X D :=
  fun x hx y hy ↦ lt_of_le_of_lt (hdom.dist_le_diam x hx y hy) (diam_lt_normalRadius I M hdom)

/-- **Lemma 3 (gradient step in normal ball).** `-η_t • g_hat ∈ normalBall I M X D x`. -/
theorem gradientStep_vec_mem_normalBall {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x : M} {η₀ G : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ D / G) (hG : 0 < G)
    {g_hat : TangentSpace I x} (hg : ‖g_hat‖ ≤ G) :
    -stepSize η₀ t • g_hat ∈ normalBall I M X D x := by
  rw [mem_normalBall_iff]
  exact lt_of_le_of_lt (norm_gradientStep_vec_le_diam I M ht hη₀_pos hη₀_le hG hg)
    (diam_lt_normalRadius I M hdom)

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- At every `x ∈ X`, `normalBall I M X D x` is a normal domain. -/
theorem isNormalDomain_normalBall {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x : M} (hx : x ∈ X) :
    TauCeti.Manifold.IsNormalDomain I M x (normalBall I M X D x) := by
  rw [normalBall_def]
  exact TauCeti.Manifold.isNormalDomain_ball_of_lt_injectivityRadiusAt
    (normalRadius_pos I M hdom) (normalRadius_lt_injectivityRadiusAt I M hdom hx)

private theorem isNormalDomain_ball {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D) :
    ∀ x ∈ X, TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 (normalRadius I M X D)) := by
  intro x hx
  simpa only [normalBall_def] using isNormalDomain_normalBall I M hdom hx

/-- `‖log_x(y)‖ = dist x y` for `x, y ∈ X`. -/
theorem norm_logMap_eq_dist {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    ‖logMap I M X D x y‖ = dist x y := by
  rw [logMap_def, normalBall_def]
  have hy_ball : y ∈ Metric.ball x (normalRadius I M X D) := by
    rw [Metric.mem_ball, dist_comm]
    exact dist_lt_normalRadius I M hdom x hx y hy
  exact TauCeti.Manifold.norm_riemannianLog_eq_dist (isNormalDomain_ball I M hdom x hx) hy_ball

/-- `log_x(y) ∈ normalBall I M X D x` for `x, y ∈ X`. -/
theorem logMap_mem_normalBall {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    logMap I M X D x y ∈ normalBall I M X D x := by
  rw [mem_normalBall_iff, norm_logMap_eq_dist I M hdom hx hy]
  exact dist_lt_normalRadius I M hdom x hx y hy

/-- `exp_x(log_x(y)) = y` for `x, y ∈ X`. -/
theorem riemannianExp_logMap {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    TauCeti.Manifold.riemannianExp I M x (logMap I M X D x y) = y := by
  have hy_ball : y ∈ Metric.ball x (normalRadius I M X D) := by
    rw [Metric.mem_ball, dist_comm]
    exact dist_lt_normalRadius I M hdom x hx y hy
  have himg := TauCeti.Manifold.mem_image_riemannianExp_ball_of_mem_ball
    (isNormalDomain_ball I M hdom x hx) hy_ball
  rw [logMap_def, normalBall_def]
  exact TauCeti.Manifold.riemannianExp_riemannianLog himg

/-- `log_x(x) = 0` for `x ∈ X`. -/
theorem logMap_self {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x : M} (hx : x ∈ X) :
    logMap I M X D x x = 0 := by
  rw [logMap_def]
  exact (isNormalDomain_normalBall I M hdom hx).riemannianLog_self

/-- **Lemma 1 (upper hinged law of cosines).** For any geodesic triangle `a, b, c ∈ X` hinged at
`b`, `dist a c ^ 2 ≤ C₁ * dist b c ^ 2 + dist a b ^ 2 - 2 * ⟪log_b a, log_b c⟫`, where
`C₁ = Riemannian.hingedCosineUpperConst K_min D`. -/
theorem hinged_cosine_law_upper {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {a b c : M} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    dist a c ^ 2 ≤
      Riemannian.hingedCosineUpperConst K_min D * dist b c ^ 2 + dist a b ^ 2 -
        2 * inner ℝ (logMap I M X D b a) (logMap I M X D b c) := by
  simpa only [logMap_def, normalBall_def] using
    Riemannian.hinged_cosine_law_le (I := I) (diam_lt_normalRadius I M hdom)
      (isNormalDomain_ball I M hdom) (geodConvex_ball I M hdom) hdom.dist_le_diam
      (fun x hx u v hli ↦ (hdom.curvature_bounds.2 x hx u v hli).1) ha hb hc

/-- **Lemma 1 (lower hinged law of cosines).** For any geodesic triangle `a, b, c ∈ X` hinged at
`b`, `C₂ * dist b c ^ 2 + dist a b ^ 2 - 2 * ⟪log_b a, log_b c⟫ ≤ dist a c ^ 2`, where
`C₂ = Riemannian.hingedCosineLowerConst K_max D`. -/
theorem hinged_cosine_law_lower {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {a b c : M} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    Riemannian.hingedCosineLowerConst K_max D * dist b c ^ 2 + dist a b ^ 2 -
        2 * inner ℝ (logMap I M X D b a) (logMap I M X D b c) ≤
      dist a c ^ 2 := by
  simpa only [logMap_def, normalBall_def] using
    Riemannian.hinged_cosine_law_ge (I := I) (diam_lt_normalRadius I M hdom)
      (isNormalDomain_ball I M hdom) (geodConvex_ball I M hdom) hdom.dist_le_diam
      (fun x hx u v hli ↦ (hdom.curvature_bounds.2 x hx u v hli).2)
      hdom.diam_lt_pi_div_two_sqrt ha hb hc

/-- **Lemma 2 (lower logarithm distortion bound).** For all `x, y, z ∈ X`,
`(1 + C₃ * D ^ 2)⁻¹ * dist y z ≤ ‖log_x y - log_x z‖`, where
`C₃ = Riemannian.logDistortionLowerConst K_min D`. -/
theorem dist_le_logDistortion_norm_sub_logMap {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x y z : M} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    (1 + Riemannian.logDistortionLowerConst K_min D * D ^ 2)⁻¹ * dist y z ≤
      ‖logMap I M X D x y - logMap I M X D x z‖ := by
  simpa only [logMap_def, normalBall_def] using
    Riemannian.dist_le_one_add_logDistortionLowerConst_mul_norm_sub_riemannianLog (I := I)
      (diam_lt_normalRadius I M hdom) (isNormalDomain_ball I M hdom) (geodConvex_ball I M hdom)
      hdom.dist_le_diam (fun q hq u v hli ↦ (hdom.curvature_bounds.2 q hq u v hli).1) hx hy hz

/-- **Lemma 2 (upper logarithm distortion bound).** For all `x, y, z ∈ X`,
`‖log_x y - log_x z‖ ≤ (1 + C₄ * D ^ 2) * dist y z`, where
`C₄ = Riemannian.logDistortionUpperConst K_max D`. -/
theorem norm_sub_logMap_le_logDistortion_dist {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x y z : M} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    ‖logMap I M X D x y - logMap I M X D x z‖ ≤
      (1 + Riemannian.logDistortionUpperConst K_max D * D ^ 2) * dist y z := by
  simpa only [logMap_def, normalBall_def] using
    Riemannian.norm_sub_riemannianLog_le_one_add_logDistortionUpperConst_mul_dist (I := I)
      (diam_lt_normalRadius I M hdom) (isNormalDomain_ball I M hdom) (geodConvex_ball I M hdom)
      hdom.dist_le_diam (fun q hq u v hli ↦ (hdom.curvature_bounds.2 q hq u v hli).2)
      hdom.diam_lt_pi_div_two_sqrt hx hy hz

/-- **Assumption 3 consequence (Lipschitz continuity).** Each local objective `f i` with
Riemannian gradient norm bounded by `δ` on `X` is `δ`-Lipschitz on `X`. -/
theorem lipschitzOn_of_hasBoundedRiemannianGradient {n : ℕ} {X : Set M}
    {K_min K_max D δ : ℝ} {f : Fin n → M → ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hf : HasBoundedRiemannianGradient I M X f δ)
    (i : Fin n) {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    |f i x - f i y| ≤ δ * dist x y :=
  Riemannian.lipschitzOn_of_norm_mgradient_le (I := I)
    (isNormalDomain_ball I M hdom) (geodConvex_ball I M hdom)
    (dist_lt_normalRadius I M hdom) (hf.contMDiffAt i) (hf.grad_norm_le i) x hx y hy

/-- **Constrained Fréchet mean stationarity.** Any constrained Fréchet mean `y_bar ∈ X` of
`{y_i}_{i=1}^n ⊆ X` (`n ≥ 1`) satisfies the vanishing logarithm-sum identity
`∑ i, log_{y_bar}(y_i) = 0`, even on the topological boundary of `X`. -/
theorem sum_logMap_eq_zero_of_isConstrainedFrechetMean {n : ℕ} {X : Set M}
    {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hn : 0 < n) {y : Fin n → M} (hy : ∀ i : Fin n, y i ∈ X)
    {y_bar : M} (hy_bar : IsConstrainedFrechetMean M X y y_bar) :
    ∑ i : Fin n, logMap I M X D y_bar (y i) = 0 := by
  rw [isConstrainedFrechetMean_iff] at hy_bar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmin : IsMinOn (fun x ↦ ∑ i : Fin n, dist (y i) x ^ 2) X y_bar := by
    intro x hx
    have hobj := hy_bar.2 x hx
    rw [frechetObjective_def, frechetObjective_def] at hobj
    exact le_of_mul_le_mul_left hobj (one_div_pos.mpr hn_pos)
  simpa only [logMap_def, normalBall_def] using
    Riemannian.sum_riemannianLog_eq_zero_of_isMinOn_sum_dist_sq (I := I)
      (isNormalDomain_ball I M hdom) (geodConvex_ball I M hdom)
      (dist_lt_normalRadius I M hdom) hy hy_bar.1 hmin

/-- **Remark 1 (existence of constrained Fréchet means).** Whenever `X` is closed in a complete
Riemannian manifold, every finite tuple `y : Fin n → M` admits a constrained Fréchet mean on `X`. -/
theorem exists_isConstrainedFrechetMean_of_isClosed {n : ℕ} {X : Set M}
    {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    (hclosed : IsClosed X) (y : Fin n → M) :
    ∃ y_bar, IsConstrainedFrechetMean M X y y_bar := by
  have hbdd : Bornology.IsBounded X :=
    Metric.isBounded_iff.mpr ⟨D, fun x hx y hy ↦ hdom.dist_le_diam x hx y hy⟩
  obtain ⟨y_bar, hy_bar_mem, hmin⟩ :=
    Riemannian.exists_isMinOn_sum_dist_sq_of_isClosed I hdom.nonempty hclosed hbdd y
  refine ⟨y_bar, (isConstrainedFrechetMean_iff (M := M)).mpr ⟨hy_bar_mem, fun x hx ↦ ?_⟩⟩
  rw [frechetObjective_def, frechetObjective_def]
  exact mul_le_mul_of_nonneg_left (hmin hx) (by positivity)

/-- Identity `log_{x}(gradientStep I M x η_t g_hat) = -η_t • g_hat`. -/
theorem logMap_gradientStep {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {x : M} (hx : x ∈ X) {η₀ G : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ D / G) (hG : 0 < G)
    {g_hat : TangentSpace I x} (hg : ‖g_hat‖ ≤ G) :
    logMap I M X D x (gradientStep I M x (stepSize η₀ t) g_hat) = -stepSize η₀ t • g_hat := by
  rw [logMap_def, gradientStep_def]
  exact (isNormalDomain_normalBall I M hdom hx).riemannianLog_riemannianExp
    (gradientStep_vec_mem_normalBall I M hdom ht hη₀_pos hη₀_le hG hg)

/-- **Lemma 3 (consensus step norm bound).** The consensus step tangent vector
`s • ∑_{j=1}^n W_{ij} • log_{y_i}(y_j)` has norm at most `s * D`. -/
theorem norm_consensusStep_vec_le_mul_diam {n : ℕ} {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {y : Fin n → M} (hy : ∀ j : Fin n, y j ∈ X) (i : Fin n) :
    ‖consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
        (Riemannian.hingedCosineLowerConst K_max D) •
        ∑ j : Fin n, W i j • logMap I M X D (y i) (y j)‖ ≤
      consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
        (Riemannian.hingedCosineLowerConst K_max D) * D := by
  have hC₁ : 1 ≤ Riemannian.hingedCosineUpperConst K_min D :=
    Riemannian.one_le_hingedCosineUpperConst K_min D
  have hC₂_pos : 0 < Riemannian.hingedCosineLowerConst K_max D :=
    Riemannian.hingedCosineLowerConst_pos hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hs_pos :
      0 < consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
        (Riemannian.hingedCosineLowerConst K_max D) :=
    consensusStepSize_pos hC₁ hC₂_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  apply mul_le_mul_of_nonneg_left _ hs_pos.le
  calc
    ‖∑ j : Fin n, W i j • logMap I M X D (y i) (y j)‖
      ≤ ∑ j : Fin n, ‖W i j • logMap I M X D (y i) (y j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, W i j * dist (y i) (y j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_doublyStochastic hW),
        norm_logMap_eq_dist I M hdom (hy i) (hy j)]
    _ ≤ ∑ j : Fin n, W i j * D := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (hdom.dist_le_diam (y i) (hy i) (y j) (hy j)) (nonneg_of_mem_doublyStochastic hW)
    _ = (∑ j : Fin n, W i j) * D := (Finset.sum_mul _ _ _).symm
    _ = 1 * D := by rw [sum_row_of_mem_doublyStochastic hW i]
    _ = D := one_mul D

/-- **Lemma 3 (consensus step in normal ball).** The consensus tangent vector lies in
`normalBall I M X D (y i)`. -/
theorem consensusStep_vec_mem_normalBall {n : ℕ} {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {y : Fin n → M} (hy : ∀ j : Fin n, y j ∈ X) (i : Fin n) :
    consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
        (Riemannian.hingedCosineLowerConst K_max D) •
        ∑ j : Fin n, W i j • logMap I M X D (y i) (y j) ∈
      normalBall I M X D (y i) := by
  rw [mem_normalBall_iff]
  have hs_le :
      consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
        (Riemannian.hingedCosineLowerConst K_max D) ≤ 1 / 2 :=
    consensusStepSize_le_half (Riemannian.one_le_hingedCosineUpperConst K_min D)
      (Riemannian.hingedCosineLowerConst_le_one hdom.diam_lt_pi_div_two_sqrt)
  calc
    ‖consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
        (Riemannian.hingedCosineLowerConst K_max D) •
        ∑ j : Fin n, W i j • logMap I M X D (y i) (y j)‖
      ≤ consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
          (Riemannian.hingedCosineLowerConst K_max D) * D :=
        norm_consensusStep_vec_le_mul_diam I M hdom hW hy i
    _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hs_le hdom.diam_pos.le
    _ < D := by linarith [hdom.diam_pos]
    _ < normalRadius I M X D := diam_lt_normalRadius I M hdom

/-- Identity `log_{y_i}(consensusStep I M X D W s y i) = s • ∑_j W_{ij} • log_{y_i}(y_j)`. -/
theorem logMap_consensusStep {n : ℕ} {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {y : Fin n → M} (hy : ∀ j : Fin n, y j ∈ X) (i : Fin n) :
    logMap I M X D (y i)
        (consensusStep I M X D W
          (consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
            (Riemannian.hingedCosineLowerConst K_max D)) y i) =
      consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
        (Riemannian.hingedCosineLowerConst K_max D) •
        ∑ j : Fin n, W i j • logMap I M X D (y i) (y j) := by
  rw [logMap_def, consensusStep_def]
  exact (isNormalDomain_normalBall I M hdom (hy i)).riemannianLog_riemannianExp
    (consensusStep_vec_mem_normalBall I M hdom hW hy i)

end NormalDomainAndWellDefinedness

section VarianceAndConsensusContraction

/-- **Assumption 1 spectral gap.** Under a connected, positive-diagonal, symmetric doubly
stochastic network matrix `W`, the second largest singular value satisfies
`σ₂(W) = W.singularValue 1 < 1`. -/
theorem singularValue_one_lt_one_of_network {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hnet : IsConnectedDoublyStochasticNetwork W) :
    W.singularValue 1 < 1 := by
  have : Nonempty (Fin n) := hnet.connected.nonempty
  exact PaperLib.Matrix.singularValue_one_lt_one_of_connected_doublyStochastic
    hnet.isSymm hnet.doublyStochastic hnet.diag_pos hnet.connected

/-- The second largest singular value of a mixing matrix `W` is nonnegative. -/
theorem singularValue_one_nonneg_of_network {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ W.singularValue 1 :=
  Matrix.singularValue_nonneg W 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Lemma 4(i).** Lower bound on Fréchet variance in terms of the weighted pairwise geodesic
distances:
`(1 / (4 n (1 + C₃ D^2)^2)) ∑_{i,j} W_{ij} d^2(y_i, y_j) ≤ Var({y_i}_{i=1}^n)`. -/
theorem weighted_pairwise_dist_sq_le_four_mul_frechetVariance {n : ℕ}
    {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (hn : 0 < n)
    {y : Fin n → M} (hy : ∀ i : Fin n, y i ∈ X)
    {y_bar : M} (hy_bar : y_bar ∈ X) :
    (1 / (4 * (n : ℝ) * (1 + Riemannian.logDistortionLowerConst K_min D * D ^ 2) ^ 2)) *
        ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 ≤
      frechetVariance M y y_bar := by
  set C₃ := Riemannian.logDistortionLowerConst K_min D
  have hC₃ : 0 ≤ C₃ := Riemannian.logDistortionLowerConst_nonneg K_min D
  have hc3_pos : 0 < 1 + C₃ * D ^ 2 := by nlinarith [sq_nonneg D]
  let u : Fin n → TangentSpace I y_bar := fun i ↦ logMap I M X D y_bar (y i)
  have hsum1 :
      (1 + C₃ * D ^ 2)⁻¹ ^ 2 *
          ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, W i j * ‖u i - u j‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := dist_le_logDistortion_norm_sub_logMap I M hdom hy_bar (hy i) (hy j)
    have hsq : ((1 + C₃ * D ^ 2)⁻¹ * dist (y i) (y j)) ^ 2 ≤ ‖u i - u j‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hc3_pos.le) dist_nonneg) h1 2
    rw [mul_pow] at hsq
    have hwij := nonneg_of_mem_doublyStochastic hW (i := i) (j := j)
    nlinarith
  have hsum2 :
      ∑ i : Fin n, ∑ j : Fin n, W i j * ‖u i - u j‖ ^ 2 ≤
        4 * ∑ i : Fin n, dist (y i) y_bar ^ 2 := by
    rw [PaperLib.Matrix.sum_mul_norm_sub_sq_eq_of_doublyStochastic hW u]
    have hquad := PaperLib.Matrix.neg_sum_norm_sq_le_sum_mul_inner_of_doublyStochastic hW u
    have hnorm_eq : ∑ i : Fin n, ‖u i‖ ^ 2 = ∑ i : Fin n, dist (y i) y_bar ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [u]; rw [norm_logMap_eq_dist I M hdom hy_bar (hy i), dist_comm]
    linarith
  have hcomb := hsum1.trans hsum2
  rw [frechetVariance_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < 4 * (n : ℝ) * (1 + C₃ * D ^ 2) ^ 2 := by positivity
  rw [one_div, inv_mul_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hcomb (sq_nonneg (1 + C₃ * D ^ 2))
  have hcancel :
      (1 + C₃ * D ^ 2)⁻¹ ^ 2 *
          (∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2) *
          (1 + C₃ * D ^ 2) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by field_simp
  have hrhs :
      4 * (∑ i : Fin n, dist (y i) y_bar ^ 2) * (1 + C₃ * D ^ 2) ^ 2 =
        4 * (n : ℝ) * (1 + C₃ * D ^ 2) ^ 2 *
          (1 / (n : ℝ) * ∑ i : Fin n, dist (y i) y_bar ^ 2) := by field_simp
  linarith

/-- **Lemma 4(ii).** Upper bound on Fréchet variance in terms of the weighted pairwise geodesic
distances at a constrained Fréchet mean:
`Var({y_i}_{i=1}^n) ≤ ((1 + C₄ D^2)^2 / (2 n (1 - σ₂(W)))) ∑_{i,j} W_{ij} d^2(y_i, y_j)`. -/
theorem frechetVariance_le_weighted_pairwise_dist_sq {n : ℕ}
    {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hnet : IsConnectedDoublyStochasticNetwork W)
    {y : Fin n → M} (hy : ∀ i : Fin n, y i ∈ X)
    {y_bar : M} (hy_bar : IsConstrainedFrechetMean M X y y_bar) :
    frechetVariance M y y_bar ≤
      ((1 + Riemannian.logDistortionUpperConst K_max D * D ^ 2) ^ 2 /
          (2 * (n : ℝ) * (1 - W.singularValue 1))) *
        ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by
  set C₄ := Riemannian.logDistortionUpperConst K_max D
  have hC₄ : 0 ≤ C₄ :=
    Riemannian.logDistortionUpperConst_nonneg hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hy_bar_mem : y_bar ∈ X := ((isConstrainedFrechetMean_iff (M := M)).mp hy_bar).1
  have hstat : ∑ i : Fin n, logMap I M X D y_bar (y i) = 0 :=
    sum_logMap_eq_zero_of_isConstrainedFrechetMean I M hdom hnet.n_pos hy hy_bar
  let u : Fin n → TangentSpace I y_bar := fun i ↦ logMap I M X D y_bar (y i)
  have hspec := PaperLib.Matrix.sum_mul_inner_le_singularValue_one_of_sum_eq_zero
    hnet.isSymm hnet.doublyStochastic hnet.diag_pos hnet.connected u hstat
  have hdiff_lower :
      2 * (1 - W.singularValue 1) * ∑ i : Fin n, ‖u i‖ ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, W i j * ‖u i - u j‖ ^ 2 := by
    rw [PaperLib.Matrix.sum_mul_norm_sub_sq_eq_of_doublyStochastic hnet.doublyStochastic u]
    linarith
  have hdiff_upper :
      ∑ i : Fin n, ∑ j : Fin n, W i j * ‖u i - u j‖ ^ 2 ≤
        (1 + C₄ * D ^ 2) ^ 2 *
          ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h2 := norm_sub_logMap_le_logDistortion_dist I M hdom hy_bar_mem (hy i) (hy j)
    have hsq : ‖u i - u j‖ ^ 2 ≤ ((1 + C₄ * D ^ 2) * dist (y i) (y j)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow] at hsq
    have hwij := nonneg_of_mem_doublyStochastic hnet.doublyStochastic (i := i) (j := j)
    nlinarith
  have hnorm_eq : ∑ i : Fin n, ‖u i‖ ^ 2 = ∑ i : Fin n, dist (y i) y_bar ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp [u]; rw [norm_logMap_eq_dist I M hdom hy_bar_mem (hy i), dist_comm]
  have hcomb :
      2 * (1 - W.singularValue 1) * ∑ i : Fin n, dist (y i) y_bar ^ 2 ≤
        (1 + C₄ * D ^ 2) ^ 2 *
          ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by
    rw [← hnorm_eq]
    exact hdiff_lower.trans hdiff_upper
  rw [frechetVariance_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnet.n_pos
  have hgap_pos : 0 < 1 - W.singularValue 1 :=
    sub_pos.mpr (singularValue_one_lt_one_of_network hnet)
  have hden_pos : 0 < 2 * (n : ℝ) * (1 - W.singularValue 1) := by positivity
  calc
    1 / (n : ℝ) * ∑ i : Fin n, dist (y i) y_bar ^ 2
      = (2 * (1 - W.singularValue 1) * ∑ i : Fin n, dist (y i) y_bar ^ 2) /
          (2 * (n : ℝ) * (1 - W.singularValue 1)) := by field_simp
    _ ≤ ((1 + C₄ * D ^ 2) ^ 2 *
          ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2) /
          (2 * (n : ℝ) * (1 - W.singularValue 1)) :=
          div_le_div_of_nonneg_right hcomb hden_pos.le
    _ = ((1 + C₄ * D ^ 2) ^ 2 / (2 * (n : ℝ) * (1 - W.singularValue 1))) *
          ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by ring

/-- **Consensus Lyapunov descent.** For any reference point `z ∈ X`, one intrinsic consensus step
with step size `s = C₂ / (2 C₁)` decreases the sum of squared distances to `z` by at least
`(C₂ s - C₁ s^2) ∑_{i,j} W_{ij} d^2(y_i, y_j)`. -/
theorem sum_dist_sq_consensusStep_le {n : ℕ} {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {y : Fin n → M} (hy : ∀ i : Fin n, y i ∈ X)
    (hx_next : ∀ i : Fin n,
      consensusStep I M X D W
        (consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
          (Riemannian.hingedCosineLowerConst K_max D)) y i ∈ X)
    {z : M} (hz : z ∈ X) :
    ∑ i : Fin n,
        dist (consensusStep I M X D W
          (consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
            (Riemannian.hingedCosineLowerConst K_max D)) y i) z ^ 2 ≤
      ∑ i : Fin n, dist (y i) z ^ 2 -
        (Riemannian.hingedCosineLowerConst K_max D *
            consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
              (Riemannian.hingedCosineLowerConst K_max D) -
          Riemannian.hingedCosineUpperConst K_min D *
            consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
              (Riemannian.hingedCosineLowerConst K_max D) ^ 2) *
          ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set C₂ := Riemannian.hingedCosineLowerConst K_max D
  set s := consensusStepSize C₁ C₂
  set x := consensusStep I M X D W s y
  have hC₁ : 1 ≤ C₁ := Riemannian.one_le_hingedCosineUpperConst K_min D
  have hC₂_pos : 0 < C₂ :=
    Riemannian.hingedCosineLowerConst_pos hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hs_pos : 0 < s := consensusStepSize_pos hC₁ hC₂_pos
  have hc1_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hupper : ∀ i : Fin n,
      dist (x i) z ^ 2 ≤
        dist (y i) z ^ 2 +
          C₁ * s ^ 2 * ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 -
          2 * s * ∑ j : Fin n,
            W i j * inner ℝ (logMap I M X D (y i) z) (logMap I M X D (y i) (y j)) := by
    intro i
    have hcos_i := hinged_cosine_law_upper I M hdom hz (hy i) (hx_next i)
    rw [dist_comm (x i) z]
    have hlog_xi : logMap I M X D (y i) (x i) =
        s • ∑ j : Fin n, W i j • logMap I M X D (y i) (y j) :=
      logMap_consensusStep I M hdom hW hy i
    have hdist_xi : dist (y i) (x i) ^ 2 =
        ‖s • ∑ j : Fin n, W i j • logMap I M X D (y i) (y j)‖ ^ 2 := by
      rw [← norm_logMap_eq_dist I M hdom (hy i) (hx_next i), hlog_xi]
    have hjensen :
        ‖s • ∑ j : Fin n, W i j • logMap I M X D (y i) (y j)‖ ^ 2 ≤
          s ^ 2 * ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
      have htri : ‖∑ j : Fin n, W i j • logMap I M X D (y i) (y j)‖ ≤
          ∑ j : Fin n, W i j * dist (y i) (y j) := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (nonneg_of_mem_doublyStochastic hW),
          norm_logMap_eq_dist I M hdom (hy i) (hy j)]
      have hconv := (convexOn_pow 2).map_sum_le
        (t := Finset.univ) (w := fun j ↦ W i j) (p := fun j ↦ dist (y i) (y j))
        (fun j _ ↦ nonneg_of_mem_doublyStochastic hW) (sum_row_of_mem_doublyStochastic hW i)
        (fun j _ ↦ dist_nonneg)
      simpa [smul_eq_mul] using (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hconv
    have hinner_xi :
        inner ℝ (logMap I M X D (y i) z) (logMap I M X D (y i) (x i)) =
          s * ∑ j : Fin n,
            W i j * inner ℝ (logMap I M X D (y i) z) (logMap I M X D (y i) (y j)) := by
      rw [hlog_xi, inner_smul_right, inner_sum]
      simp_rw [inner_smul_right]
    have hcomm_dist : dist z (y i) ^ 2 = dist (y i) z ^ 2 := by rw [dist_comm]
    nlinarith
  have hlower_sum :
      (C₂ / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n,
          W i j * inner ℝ (logMap I M X D (y i) z) (logMap I M X D (y i) (y j)) := by
    have hsum :
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / 2) * (W i j * dist (y i) z ^ 2) - (1 / 2) * (W i j * dist (y j) z ^ 2) +
            (C₂ / 2) * (W i j * dist (y i) (y j) ^ 2)) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          W i j * inner ℝ (logMap I M X D (y i) z) (logMap I M X D (y i) (y j)) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hcos_ij := hinged_cosine_law_lower I M hdom hz (hy i) (hy j)
      rw [dist_comm z (y j), dist_comm z (y i)] at hcos_ij
      have hwij := nonneg_of_mem_doublyStochastic hW (i := i) (j := j)
      nlinarith
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hr1 : ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) z ^ 2 =
        ∑ i : Fin n, dist (y i) z ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]
    have hr2 : ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y j) z ^ 2 =
        ∑ j : Fin n, dist (y j) z ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]
    rw [hr1, hr2] at hsum
    linarith
  have hsum_upper := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hupper i
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_upper
  nlinarith

/-- **Proposition 5.** Under Assumptions 1–2 with consensus step size `s = C₂ / (2 C₁)`, the
Fréchet variance contracts by at least `ρ₁ = 1 - ξ`:
`Var({x_i^{t+1}}_{i=1}^n) ≤ ρ₁ Var({y_i^{t+1}}_{i=1}^n)`. -/
theorem frechetVariance_consensusStep_le {n : ℕ}
    {X : Set M} {K_min K_max D : ℝ}
    (hdom : BoundedCurvatureDomain I M X K_min K_max D)
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hnet : IsConnectedDoublyStochasticNetwork W)
    {y : Fin n → M} (hy : ∀ i : Fin n, y i ∈ X)
    (hx_next : ∀ i : Fin n,
      consensusStep I M X D W
        (consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
          (Riemannian.hingedCosineLowerConst K_max D)) y i ∈ X)
    {y_bar : M} (hy_bar : IsConstrainedFrechetMean M X y y_bar)
    {x_bar : M} (hx_bar : IsConstrainedFrechetMean M X
      (consensusStep I M X D W
        (consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
          (Riemannian.hingedCosineLowerConst K_max D)) y) x_bar) :
    frechetVariance M
        (consensusStep I M X D W
          (consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
            (Riemannian.hingedCosineLowerConst K_max D)) y) x_bar ≤
      rho1Param
        (xiParam (Riemannian.hingedCosineUpperConst K_min D)
          (Riemannian.hingedCosineLowerConst K_max D)
          (Riemannian.logDistortionUpperConst K_max D) D (W.singularValue 1)) *
        frechetVariance M y y_bar := by
  set C₁ := Riemannian.hingedCosineUpperConst K_min D
  set C₂ := Riemannian.hingedCosineLowerConst K_max D
  set C₄ := Riemannian.logDistortionUpperConst K_max D
  set σ₂ := W.singularValue 1
  set s := consensusStepSize C₁ C₂
  set x := consensusStep I M X D W s y
  have hC₁ : 1 ≤ C₁ := Riemannian.one_le_hingedCosineUpperConst K_min D
  have hC₂_pos : 0 < C₂ :=
    Riemannian.hingedCosineLowerConst_pos hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hC₂_le : C₂ ≤ 1 :=
    Riemannian.hingedCosineLowerConst_le_one hdom.diam_lt_pi_div_two_sqrt
  have hC₄ : 0 ≤ C₄ :=
    Riemannian.logDistortionUpperConst_nonneg hdom.diam_pos hdom.diam_lt_pi_div_two_sqrt
  have hc1_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hy_bar_mem : y_bar ∈ X := ((isConstrainedFrechetMean_iff (M := M)).mp hy_bar).1
  have hmin : frechetVariance M x x_bar ≤ frechetObjective M x y_bar := by
    rw [frechetVariance_def, ← frechetObjective_def]
    exact ((isConstrainedFrechetMean_iff (M := M)).mp hx_bar).2 y_bar hy_bar_mem
  have hdist_descent :=
    sum_dist_sq_consensusStep_le I M hdom hnet.doublyStochastic hy hx_next hy_bar_mem
  have hquad_pos : 0 < C₂ * s - C₁ * s ^ 2 := by
    rw [consensus_quadratic_eq hc1_pos.ne']
    exact div_pos (sq_pos_of_pos hC₂_pos) (by positivity)
  have hlem4 := frechetVariance_le_weighted_pairwise_dist_sq I M hdom hnet hy hy_bar
  rw [frechetVariance_def] at hlem4
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnet.n_pos
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr (singularValue_one_lt_one_of_network hnet)
  have hbase_pos : 0 < 1 + C₄ * D ^ 2 := by nlinarith [sq_nonneg D]
  have hscaled :
      (2 * (1 - σ₂)) / (1 + C₄ * D ^ 2) ^ 2 *
          (1 / (n : ℝ) * ∑ i : Fin n, dist (y i) y_bar ^ 2) ≤
        (1 / (n : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by
    have hfac_pos : 0 < (2 * (1 - σ₂)) / (1 + C₄ * D ^ 2) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlem4 hfac_pos.le
    have hcancel :
        (2 * (1 - σ₂)) / (1 + C₄ * D ^ 2) ^ 2 *
            (((1 + C₄ * D ^ 2) ^ 2 / (2 * (n : ℝ) * (1 - σ₂))) *
              ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2) =
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, W i j * dist (y i) (y j) ^ 2 := by
      field_simp
    rwa [hcancel] at hmul
  have hrate_le :
      xiParam C₁ C₂ C₄ D σ₂ ≤
        (C₂ * s - C₁ * s ^ 2) * ((2 * (1 - σ₂)) / (1 + C₄ * D ^ 2) ^ 2) := by
    rw [consensus_quadratic_eq hc1_pos.ne', xiParam_def]
    have hc2_le : C₂ ^ 3 ≤ C₂ ^ 2 := by
      rw [show C₂ ^ 3 = C₂ ^ 2 * C₂ by ring]
      exact mul_le_of_le_one_right (sq_nonneg C₂) hC₂_le
    calc
      C₂ ^ 3 * (1 - σ₂) / (4 * C₁ * (1 + C₄ * D ^ 2) ^ 2)
        ≤ C₂ ^ 2 * (2 * (1 - σ₂)) / (4 * C₁ * (1 + C₄ * D ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ = C₂ ^ 2 / (4 * C₁) * (2 * (1 - σ₂) / (1 + C₄ * D ^ 2) ^ 2) := by
          rw [div_mul_div_comm]
  refine hmin.trans ?_
  rw [frechetObjective_def, frechetVariance_def, rho1Param_def]
  have hmul_dist := mul_le_mul_of_nonneg_left hdist_descent (one_div_nonneg.mpr hn_pos.le)
  have hvar_nonneg : 0 ≤ 1 / (n : ℝ) * ∑ i : Fin n, dist (y i) y_bar ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  nlinarith

end VarianceAndConsensusContraction

section SeriesAndRecurrence

/-- Elementary log bound `1 / (k + 1) ≤ log (k + 1) - log k` for `k ≥ 1`. -/
theorem inv_succ_le_log_succ_sub_log {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (k + 1 : ℕ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hexp := Real.add_one_le_exp (-((k + 1 : ℕ) : ℝ)⁻¹)
  have hlin : -((k + 1 : ℕ) : ℝ)⁻¹ + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [hlin] at hexp
  have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
  rw [Real.log_exp, Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
  linarith

/-- Harmonic partial sum bound `∑_{t=1}^T t⁻¹ ≤ 1 + log T` for `T ≥ 1`. -/
theorem sum_inv_Icc_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, ((t : ℝ)⁻¹) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    linarith [inv_succ_le_log_succ_sub_log hk]

/-- Sublinear step-size sum bound `√T ≤ ∑_{t=1}^T (√t)⁻¹` for `T ≥ 1`. -/
theorem sqrt_le_sum_inv_sqrt_Icc {T : ℕ} (hT : 1 ≤ T) :
    Real.sqrt (T : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (t : ℝ))⁻¹ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 T) fun t ht ↦ by
    rw [Finset.mem_Icc] at ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht.1)
    exact inv_anti₀ (Real.sqrt_pos.mpr ht_pos) (Real.sqrt_le_sqrt (Nat.cast_le.mpr ht.2))
  rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum
  have hsq : Real.sqrt (T : ℝ) = (T : ℝ) * (Real.sqrt (T : ℝ))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (Real.sqrt_pos.mpr hT_pos).ne').mpr (Real.mul_self_sqrt hT_pos.le)
  rwa [hsq]

/-- Finite arithmetico-geometric sum bound `∑_{j=0}^{m-1} (j + 2) ρ^j ≤ ρ / (1 - ρ)^2 + 2 / (1 - ρ)`
for `0 ≤ ρ < 1`. -/
theorem finite_arith_geom_sum_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j + 2 : ℝ) * ρ ^ j) ≤
      ρ / (1 - ρ) ^ 2 + 2 / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hkey :
      (1 - ρ) ^ 2 * ∑ j ∈ Finset.range m, ((j + 2 : ℝ) * ρ ^ j) =
        2 - ρ - ((m + 2 : ℝ) * ρ ^ m - (m + 1 : ℝ) * ρ ^ (m + 1)) := by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hrem_nonneg : 0 ≤ (m + 2 : ℝ) * ρ ^ m - (m + 1 : ℝ) * ρ ^ (m + 1) := by
    have hstep : (m + 1 : ℝ) * ρ ≤ (m + 2 : ℝ) := by nlinarith
    have := mul_nonneg (sub_nonneg.mpr hstep) (pow_nonneg hρ₀ m)
    rw [pow_succ]; linarith
  have hrhs : ρ / (1 - ρ) ^ 2 + 2 / (1 - ρ) = (2 - ρ) / (1 - ρ) ^ 2 := by field_simp; ring
  rw [hrhs, le_div_iff₀ (sq_pos_of_pos h1m), mul_comm]
  linarith

/-- Unrolling the consensus recurrence `A_{k+1} ≤ ρ₂ A_k + c / k` (`A_1 = 0`, `ρ₂ = 1 - ξ^2`)
yields `A_t ≤ c * C(ξ) / t` for every `t ≥ 1`. -/
theorem unroll_consensus_recurrence {A : ℕ → ℝ} {ξ c : ℝ}
    (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (hc : 0 ≤ c)
    (hA1 : A 1 = 0)
    (hrec : ∀ k : ℕ, 1 ≤ k → A (k + 1) ≤ rho2Param ξ * A k + c / (k : ℝ)) :
    ∀ t : ℕ, 1 ≤ t → A t ≤ c * cXiParam ξ / (t : ℝ) := by
  set ρ := rho2Param ξ
  have hρ₀ : 0 ≤ ρ := (rho2Param_pos hξ₀ hξ₁).le
  have hρ₁ : ρ < 1 := rho2Param_lt_one hξ₀
  have hgeom : ∀ t : ℕ, 1 ≤ t →
      A t ≤ c * ∑ k ∈ Finset.Icc 1 (t - 1), ρ ^ (t - 1 - k) * ((k : ℝ)⁻¹) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simp [hA1]
    | succ m hm ih =>
      rw [Nat.add_sub_cancel]
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Nat.sub_self, pow_zero, one_mul, mul_add]
      have hshift :
          ∑ k ∈ Finset.Icc 1 (m - 1), ρ ^ (m - k) * ((k : ℝ)⁻¹) =
            ρ * ∑ k ∈ Finset.Icc 1 (m - 1), ρ ^ (m - 1 - k) * ((k : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ']; ring
      rw [hshift]
      have hstep1 := hrec m hm
      have hstep2 := mul_le_mul_of_nonneg_left ih hρ₀
      rw [div_eq_mul_inv] at hstep1
      linarith
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hterm : ∀ k ∈ Finset.Icc 1 (t - 1),
      (t : ℝ) * (ρ ^ (t - 1 - k) * ((k : ℝ)⁻¹)) ≤
        ((t - 1 - k : ℕ) + 2 : ℝ) * ρ ^ (t - 1 - k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk.1)
    have hdiv_le : (t : ℝ) * ((k : ℝ)⁻¹) ≤ ((t - 1 - k : ℕ) + 2 : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hk_pos]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
      have hidx_eq : ((t - 1 - k : ℕ) + 2 : ℝ) = (t : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.sub_sub, add_comm 1 k, ← Nat.sub_sub, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hidx_eq]; nlinarith
    have := mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hρ₀ (t - 1 - k))
    linarith
  have hsum_reindex :
      ∑ k ∈ Finset.Icc 1 (t - 1), (((t - 1 - k : ℕ) + 2 : ℝ) * ρ ^ (t - 1 - k)) =
        ∑ j ∈ Finset.range (t - 1), ((j + 2 : ℝ) * ρ ^ j) :=
    Finset.sum_bij (fun k _ ↦ t - 1 - k)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨t - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hcxi_eq : ρ / (1 - ρ) ^ 2 + 2 / (1 - ρ) = cXiParam ξ := by
    dsimp [ρ]; rw [rho2Param_def, cXiParam_def, show 1 - (1 - ξ ^ 2) = ξ ^ 2 by ring]
    have hξne : ξ ≠ 0 := hξ₀.ne'; field_simp; ring
  have hsum_le :
      (t : ℝ) * ∑ k ∈ Finset.Icc 1 (t - 1), ρ ^ (t - 1 - k) * ((k : ℝ)⁻¹) ≤ cXiParam ξ := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.Icc 1 (t - 1), (t : ℝ) * (ρ ^ (t - 1 - k) * ((k : ℝ)⁻¹))
        ≤ ∑ k ∈ Finset.Icc 1 (t - 1), (((t - 1 - k : ℕ) + 2 : ℝ) * ρ ^ (t - 1 - k)) :=
          Finset.sum_le_sum hterm
      _ = ∑ j ∈ Finset.range (t - 1), ((j + 2 : ℝ) * ρ ^ j) := hsum_reindex
      _ ≤ ρ / (1 - ρ) ^ 2 + 2 / (1 - ρ) := finite_arith_geom_sum_le hρ₀ hρ₁ (t - 1)
      _ = cXiParam ξ := hcxi_eq
  rw [le_div_iff₀ ht_pos]
  have h1 := mul_le_mul_of_nonneg_right (hgeom t ht) ht_pos.le
  have h2 := mul_le_mul_of_nonneg_left hsum_le hc
  linarith

end SeriesAndRecurrence

end Papers.arxiv_2603_17096

end
