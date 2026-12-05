module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zebin Chen, Fei Xing, Yang Chen, Hua Liu,
   Andy HF Chow, Yuhua Qian, Yu Zhang, "SIMS: Scale-Invariant Merit-Function-Based Scalarization
   for Multi-Task Learning", arXiv:2609.12599 (v1), https://arxiv.org/abs/2609.12599, DOI:
   https://doi.org/10.1145/3770855.3818042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_12599.LseSmoothness
public import Papers.arxiv_2609_12599.MeritAndScaleInvariance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Danskin Envelope Smoothness and Two-Time-Scale GDA Convergence Complexity

Formalization under standard Lean axioms of the condition number $\kappa$, inner minimizer
Lipschitz stability, Danskin envelope differentiability and smoothness of the outer surrogate
objective $v_{\lambda,\tau}$, the Two-Time-Scale Gradient Descent-Ascent (TTGDA) algorithm, the
one-step inner tracking contraction and outer value descent inequalities, the finite-time
iteration and gradient complexity bound to reach an $\epsilon$-stationary point, the saddle-point
stationarity residual $r_k$, and a joint intended-domain non-vacuity witness on
$\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2609_12599.condNum`, `Papers.arxiv_2609_12599.one_le_condNum`,
  `Papers.arxiv_2609_12599.one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth`,
  `Papers.arxiv_2609_12599.norm_thetaStar_sub_le`,
  `Papers.arxiv_2609_12599.continuous_thetaStar`: condition number
  $\kappa = \ell / (\lambda - \bar{\mu})$ and $\kappa$-Lipschitz continuity of the inner minimizer
  mapping $\theta \mapsto \theta^\star_{\lambda,\tau}(\theta)$.
* `Papers.arxiv_2609_12599.gradVLambdaTau`,
  `Papers.arxiv_2609_12599.hasFDerivAt_vLambdaTau`,
  `Papers.arxiv_2609_12599.hasGradientAt_vLambdaTau`,
  `Papers.arxiv_2609_12599.norm_gradVLambdaTau_sub_le`,
  `Papers.arxiv_2609_12599.isZetaSmooth_vLambdaTau`: Danskin envelope gradient
  $\nabla v_{\lambda,\tau}(\theta) = -\nabla_\theta h_{\lambda,\tau}(\theta,
  \theta^\star_{\lambda,\tau}(\theta))$ and $(1 + \kappa)\ell$-smoothness of $v_{\lambda,\tau}$.
* `Papers.arxiv_2609_12599.ttgdaStep`, `Papers.arxiv_2609_12599.ttgdaIter`,
  `Papers.arxiv_2609_12599.trackingError`, `Papers.arxiv_2609_12599.trackingErrorIter`,
  `Papers.arxiv_2609_12599.gradSqIter`, `Papers.arxiv_2609_12599.suboptimalityGap`,
  `Papers.arxiv_2609_12599.stationarityResidual`: TTGDA update step and trajectory, tracking
  error $\delta^k$, squared envelope gradient norm $g^k$, initial suboptimality gap $\Delta_v$,
  and joint stationarity residual $r_k$.
* `Papers.arxiv_2609_12599.norm_inner_step_sub_thetaStar_sq_le`,
  `Papers.arxiv_2609_12599.trackingError_ttgdaStep_le`,
  `Papers.arxiv_2609_12599.vLambdaTau_ttgdaStep_le`: inner gradient descent contraction,
  one-step tracking error recursion, and one-step outer value descent.
* `Papers.arxiv_2609_12599.rec_delta_unroll_le`,
  `Papers.arxiv_2609_12599.sum_descent_le`,
  `Papers.arxiv_2609_12599.sum_delta_le`,
  `Papers.arxiv_2609_12599.rearranged_sum_grad_le`,
  `Papers.arxiv_2609_12599.thm_gda_complexity_avg_grad_sq_le`,
  `Papers.arxiv_2609_12599.thm_gda_complexity_exists_epsStationaryPoint`: unrolled tracking
  bound, telescoped descent and tracking sums, average squared gradient bound, and
  $\mathcal{O}((\kappa^2 \ell \Delta_v + \kappa \ell^2 \delta^0) / \epsilon^2)$ iteration
  complexity to reach an $\epsilon$-stationary point of $v_{\lambda,\tau}$.
* `Papers.arxiv_2609_12599.intended_domain_nonvacuity`: concrete two-task, two-dimensional
  multi-task problem on `EuclideanSpace ℝ (Fin 2)` jointly satisfying all standing assumptions and
  hypotheses across the formalization.

## Source correspondence

Anchored to `SIMS.tex`:

* Section 5.3 & 5.4 (Lemma 5.6, Lemma 5.8, lines 1278–1279, 1408–1424):
  `condNum`, `one_le_condNum`, `one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth`,
  `norm_thetaStar_sub_le`, `gradVLambdaTau`, `hasFDerivAt_vLambdaTau`, `hasGradientAt_vLambdaTau`,
  `isZetaSmooth_vLambdaTau`, `suboptimalityGap`, `trackingError`.
* Section 5.4, Algorithm 1 (lines 1362–1380): `ttgdaStep`, `ttgdaIter`,
  `trackingErrorIter`, `gradSqIter`.
* Appendix A.5, Lemma A.4 (lines 2431–2443):
  `norm_inner_step_sub_thetaStar_sq_le`, `trackingError_ttgdaStep_le`,
  `trackingErrorIter_succ_le`, `vLambdaTau_ttgdaStep_le`, `vLambdaTau_ttgdaIter_succ_le`.
* Section 5.4 & Appendix A.5, Theorem 5.9 (lines 1414–1424, 2446–2618): `rec_delta_unroll_le`,
  `sum_descent_le`, `sum_delta_le`, `sum_delta_succ_le`, `rearranged_sum_grad_le`,
  `thm_gda_complexity_avg_grad_sq_le`, `thm_gda_complexity_avg_grad_sq_le_canonical`,
  `thm_gda_complexity_exists_epsStationaryPoint`.
* Appendix D.3 (line 3087): `stationarityResidual`, `stationarityResidual_nonneg`,
  `stationarityResidual_eq_zero_iff`.

## Formalization notes

See `README.md#formalization-notes` for the $(\delta^0)^2$ vs. $\delta^0$ exponent typo in
the display of Theorem 5.9 (`SIMS.tex:1421` vs. `SIMS.tex:2614`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2609_12599

/-! ### Condition number, inner minimizer stability, and Danskin envelope smoothness -/

section ConditionNumberAndDanskin

section ConditionNumber
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Condition number `κ = ℓ_h / (λ - max_i μ_i)` of the smoothed saddle-point problem, where
`ℓ_h = smoothnessParamH lam τ ℓ ζ = max_i ℓ_i^2 / τ + max_i ζ_i + λ`. -/
noncomputable def condNum (lam τ : ℝ) (μ ℓ ζ : ι → ℝ) : ℝ :=
  smoothnessParamH lam τ ℓ ζ / (lam - maxParam μ)

/-- Definitional equality for `condNum`. -/
theorem condNum_def (lam τ : ℝ) (μ ℓ ζ : ι → ℝ) :
    condNum lam τ μ ℓ ζ = smoothnessParamH lam τ ℓ ζ / (lam - maxParam μ) := rfl

/-- When `0 < τ` and `0 ≤ maxParam μ + maxParam ζ`, the strong convexity modulus
`lam - maxParam μ` does not exceed the joint smoothness constant `smoothnessParamH lam τ ℓ ζ`. -/
theorem sub_maxParam_le_smoothnessParamH {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    (hτ : 0 < τ) (hμζ : 0 ≤ maxParam μ + maxParam ζ) :
    lam - maxParam μ ≤ smoothnessParamH lam τ ℓ ζ := by
  have hdiv : 0 ≤ maxParam ℓ ^ 2 / τ := div_nonneg (sq_nonneg _) hτ.le
  rw [smoothnessParamH_def]
  linarith

/-- Strict positivity of `smoothnessParamH lam τ ℓ ζ` when `0 < τ`, `maxParam μ < lam`, and
`0 ≤ maxParam μ + maxParam ζ`. -/
theorem smoothnessParamH_pos {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    (hτ : 0 < τ) (hlam : maxParam μ < lam) (hμζ : 0 ≤ maxParam μ + maxParam ζ) :
    0 < smoothnessParamH lam τ ℓ ζ :=
  (sub_pos.2 hlam).trans_le (sub_maxParam_le_smoothnessParamH hτ hμζ)

/-- The condition number `condNum lam τ μ ℓ ζ` is at least `1` when `0 < τ`, `maxParam μ < lam`,
and `0 ≤ maxParam μ + maxParam ζ`. -/
theorem one_le_condNum {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    (hτ : 0 < τ) (hlam : maxParam μ < lam) (hμζ : 0 ≤ maxParam μ + maxParam ζ) :
    1 ≤ condNum lam τ μ ℓ ζ :=
  (one_le_div (sub_pos.2 hlam)).2 (sub_maxParam_le_smoothnessParamH hτ hμζ)

/-- The condition number `condNum lam τ μ ℓ ζ` is strictly positive when `0 < τ`,
`maxParam μ < lam`, and `0 ≤ maxParam μ + maxParam ζ`. -/
theorem condNum_pos {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    (hτ : 0 < τ) (hlam : maxParam μ < lam) (hμζ : 0 ≤ maxParam μ + maxParam ζ) :
    0 < condNum lam τ μ ℓ ζ :=
  zero_lt_one.trans_le (one_le_condNum hτ hlam hμζ)

/-- Nonnegative-parameter specialization of `one_le_condNum`: if `0 < τ`, `maxParam μ < lam`,
`∀ i, 0 ≤ μ i`, and `∀ i, 0 ≤ ζ i`, then `1 ≤ condNum lam τ μ ℓ ζ`. -/
theorem one_le_condNum_of_nonneg {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, 0 ≤ μ i) (hζ : ∀ i : ι, 0 ≤ ζ i) :
    1 ≤ condNum lam τ μ ℓ ζ :=
  one_le_condNum hτ hlam (add_nonneg (maxParam_nonneg hμ) (maxParam_nonneg hζ))

/-- Identity `(lam - maxParam μ) * condNum lam τ μ ℓ ζ = smoothnessParamH lam τ ℓ ζ` when
`maxParam μ < lam`. -/
theorem sub_maxParam_mul_condNum {lam τ : ℝ} {μ ℓ ζ : ι → ℝ} (hlam : maxParam μ < lam) :
    (lam - maxParam μ) * condNum lam τ μ ℓ ζ = smoothnessParamH lam τ ℓ ζ :=
  mul_div_cancel₀ _ (sub_pos.2 hlam).ne'

/-- Identity `(lam - maxParam μ) / smoothnessParamH lam τ ℓ ζ = 1 / condNum lam τ μ ℓ ζ`. -/
theorem sub_maxParam_div_smoothnessParamH (lam τ : ℝ) (μ ℓ ζ : ι → ℝ) :
    (lam - maxParam μ) / smoothnessParamH lam τ ℓ ζ = 1 / condNum lam τ μ ℓ ζ := by
  rw [condNum_def, one_div_div]

/-- On any nontrivial real inner product space, a function that is simultaneously `μ`-weakly
convex and `ζ`-smooth satisfies `0 ≤ μ + ζ` (equivalently `-μ ≤ ζ`). -/
theorem nonneg_add_of_isMuWeaklyConvex_of_isZetaSmooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {μ ζ : ℝ} {f : E → ℝ} {gf : E → E}
    (hμ : IsMuWeaklyConvex μ f) (hζ : IsZetaSmooth ζ f gf) : 0 ≤ μ + ζ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hsc : StrongConvexOn Set.univ (-μ) f := isMuWeaklyConvex_iff_strongConvexOn.1 hμ
  have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hζ.hasFDerivAt x) y
  have h2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hζ.hasFDerivAt y) x
  have hmono : (-μ) * ‖y - x‖ ^ 2 ≤ ⟪gf y - gf x, y - x⟫ := by
    rw [norm_sub_rev x y, ← neg_sub y x, inner_neg_right] at h2
    rw [inner_sub_left]
    linarith
  have hlip : ⟪gf y - gf x, y - x⟫ ≤ ζ * ‖y - x‖ ^ 2 := by
    calc
      ⟪gf y - gf x, y - x⟫ ≤ ‖gf y - gf x‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ (ζ * ‖y - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (hζ.lipschitz y x) (norm_nonneg _)
      _ = ζ * ‖y - x‖ ^ 2 := by ring
  have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm))
  have hmul : 0 ≤ (μ + ζ) * ‖y - x‖ ^ 2 := by linarith
  exact nonneg_of_mul_nonneg_left hmul hpos

/-- On any nontrivial real inner product space, Assumptions 1 and 3 together with `0 < τ` and
`maxParam μ < lam` automatically imply `1 ≤ condNum lam τ μ ℓ ζ`. -/
theorem one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    1 ≤ condNum lam τ μ ℓ ζ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
  have hadd : 0 ≤ μ i₀ + ζ i₀ := nonneg_add_of_isMuWeaklyConvex_of_isZetaSmooth (hμ i₀) (hζ i₀)
  have hζle : ζ i₀ ≤ maxParam ζ := le_maxParam ζ i₀
  have hmax : maxParam μ = μ i₀ := hi₀
  exact one_le_condNum hτ hlam (by linarith)

end ConditionNumber

section GradVDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Danskin envelope gradient `∇v_{λ,τ}(θ) = -∇_θ h_{λ,τ}(θ, θ^*_{λ,τ}(θ))` of the outer
surrogate objective `v_{λ,τ}`. -/
noncomputable def gradVLambdaTau (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ : E) : E :=
  -gradThetaH lam τ Ltilde gL θ (thetaStar lam τ Ltilde θ)

/-- Definitional equality for `gradVLambdaTau`. -/
theorem gradVLambdaTau_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ : E) :
    gradVLambdaTau lam τ Ltilde gL θ =
      -gradThetaH lam τ Ltilde gL θ (thetaStar lam τ Ltilde θ) := rfl

end GradVDef

section DanskinSmoothness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Joint Lipschitz bound for the outer partial gradient `∇_θ h_{λ,τ}(θ, θ')` in both arguments
`(θ, θ')`. -/
theorem norm_gradThetaH_sub_le {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ₁ θ₂ θ'₁ θ'₂ : E) :
    ‖gradThetaH lam τ Ltilde gL θ₁ θ'₁ - gradThetaH lam τ Ltilde gL θ₂ θ'₂‖ ≤
      smoothnessParamH lam τ ℓ ζ * ‖θ₁ - θ₂‖ + smoothnessParamH lam τ ℓ ζ * ‖θ'₁ - θ'₂‖ := by
  have htri : ‖gradThetaH lam τ Ltilde gL θ₁ θ'₁ - gradThetaH lam τ Ltilde gL θ₂ θ'₂‖ ≤
      ‖gradThetaH lam τ Ltilde gL θ₁ θ'₁ - gradThetaH lam τ Ltilde gL θ₂ θ'₁‖ +
        ‖gradThetaH lam τ Ltilde gL θ₂ θ'₁ - gradThetaH lam τ Ltilde gL θ₂ θ'₂‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h1 := (isZetaSmooth_hLambdaTau_theta hτ hlam0 hℓ hζ θ'₁).lipschitz θ₁ θ₂
  have h2 := norm_gradThetaH_sub_right_le hτ hlam0 hℓ hζ θ₂ θ'₁ θ'₂
  linarith

/-- Joint continuity of `p : E × E ↦ gradThetaH lam τ Ltilde gL p.1 p.2` under the standing
Lipschitz and smoothness assumptions. -/
theorem continuous_gradThetaH_uncurry {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    Continuous (fun p : E × E ↦ gradThetaH lam τ Ltilde gL p.1 p.2) := by
  have hℓH : 0 ≤ smoothnessParamH lam τ ℓ ζ :=
    smoothnessParamH_nonneg hτ hlam0 fun i ↦ (hζ i).nonneg
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * smoothnessParamH lam τ ℓ ζ))
    fun p q ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have hbd := norm_gradThetaH_sub_le hτ hlam0 hℓ hζ p.1 q.1 p.2 q.2
  have h1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have h2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  nlinarith

variable [CompleteSpace E]

/-- Multiplicative Lipschitz stability of the inner minimizer `thetaStar lam τ Ltilde`:
`(lam - maxParam μ) * ‖θ^*_{λ,τ}(θ₁) - θ^*_{λ,τ}(θ₂)‖ ≤ ℓ_h * ‖θ₁ - θ₂‖`. -/
theorem mul_norm_thetaStar_sub_le {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ₁ θ₂ : E) :
    (lam - maxParam μ) * ‖thetaStar lam τ Ltilde θ₁ - thetaStar lam τ Ltilde θ₂‖ ≤
      smoothnessParamH lam τ ℓ ζ * ‖θ₁ - θ₂‖ := by
  set θ'₁ : E := thetaStar lam τ Ltilde θ₁
  set θ'₂ : E := thetaStar lam τ Ltilde θ₂
  have hcont : ∀ i : ι, Continuous (Ltilde i) := fun i ↦ (hζ i).continuous
  have hsc : StrongConcaveOn Set.univ (lam - maxParam μ) (-hLambdaTau lam τ Ltilde θ₁) := by
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg, neg_neg]
    exact strongConvexOn_hLambdaTau_thetaPrime hμ hτ θ₁
  have hg₁ : gradThetaPrimeH lam τ Ltilde gL θ₁ θ'₁ = 0 :=
    gradThetaPrimeH_thetaStar_eq_zero hcont hμ hτ hlam (fun i θ' ↦ (hζ i).hasFDerivAt θ') θ₁
  have hg₂ : gradThetaPrimeH lam τ Ltilde gL θ₂ θ'₂ = 0 :=
    gradThetaPrimeH_thetaStar_eq_zero hcont hμ hτ hlam (fun i θ' ↦ (hζ i).hasFDerivAt θ') θ₂
  have hd₁ : HasFDerivAt (-hLambdaTau lam τ Ltilde θ₁)
      (innerSL ℝ (-gradThetaPrimeH lam τ Ltilde gL θ₁ θ'₁)) θ'₁ := by
    simpa only [map_neg] using
      (hasFDerivAt_hLambdaTau_thetaPrime hτ.ne' fun i ↦ (hζ i).hasFDerivAt θ'₁).neg
  have hd₂ : HasFDerivAt (-hLambdaTau lam τ Ltilde θ₁)
      (innerSL ℝ (-gradThetaPrimeH lam τ Ltilde gL θ₁ θ'₂)) θ'₂ := by
    simpa only [map_neg] using
      (hasFDerivAt_hLambdaTau_thetaPrime hτ.ne' fun i ↦ (hζ i).hasFDerivAt θ'₂).neg
  have hstab := Optimization.mul_norm_sub_le_of_variational_strongConcaveOn (g₂u₂ := 0) hsc
    (mem_univ θ'₁) (mem_univ θ'₂) hd₁ hd₂
    (fun v _ ↦ by rw [hg₁]; simp) (fun v _ ↦ by simp)
  rw [sub_zero, norm_neg, ← sub_zero (gradThetaPrimeH lam τ Ltilde gL θ₁ θ'₂), ← hg₂] at hstab
  exact hstab.trans (norm_gradThetaPrimeH_sub_left_le hτ hlam0 hℓ hζ θ₁ θ₂ θ'₂)

/-- Condition-number Lipschitz stability of the inner minimizer `thetaStar lam τ Ltilde`:
`‖θ^*_{λ,τ}(θ₁) - θ^*_{λ,τ}(θ₂)‖ ≤ condNum lam τ μ ℓ ζ * ‖θ₁ - θ₂‖`. -/
theorem norm_thetaStar_sub_le {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ₁ θ₂ : E) :
    ‖thetaStar lam τ Ltilde θ₁ - thetaStar lam τ Ltilde θ₂‖ ≤
      condNum lam τ μ ℓ ζ * ‖θ₁ - θ₂‖ := by
  rw [condNum_def, div_mul_eq_mul_div, le_div_iff₀' (sub_pos.2 hlam)]
  exact mul_norm_thetaStar_sub_le hτ hlam0 hlam hμ hℓ hζ θ₁ θ₂

/-- Global continuity of the inner minimizer mapping `θ ↦ thetaStar lam τ Ltilde θ`. -/
theorem continuous_thetaStar {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    Continuous (thetaStar lam τ Ltilde) := by
  have hκ0 : 0 ≤ condNum lam τ μ ℓ ζ :=
    div_nonneg (smoothnessParamH_nonneg hτ hlam0 fun i ↦ (hζ i).nonneg) (sub_pos.2 hlam).le
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (condNum lam τ μ ℓ ζ))
    fun θ₁ θ₂ ↦ ?_).continuous
  simpa [dist_eq_norm, Real.coe_toNNReal _ hκ0] using
    norm_thetaStar_sub_le hτ hlam0 hlam hμ hℓ hζ θ₁ θ₂

/-- Fréchet derivative of the outer surrogate objective `v_{λ,τ}` via Danskin's envelope
theorem. -/
theorem hasFDerivAt_vLambdaTau {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ : E) :
    HasFDerivAt (vLambdaTau lam τ Ltilde) (innerSL ℝ (gradVLambdaTau lam τ Ltilde gL θ)) θ := by
  have hcont : ∀ i : ι, Continuous (Ltilde i) := fun i ↦ (hζ i).continuous
  have hveq : vLambdaTau lam τ Ltilde =
      fun x : E ↦ -hLambdaTau lam τ Ltilde x (thetaStar lam τ Ltilde x) :=
    funext fun x ↦ vLambdaTau_eq_neg_hLambdaTau_thetaStar hcont hμ hτ hlam x
  rw [hveq, gradVLambdaTau_def]
  exact Optimization.hasFDerivAt_eval_innerSL_of_isMaxOn
    (C := Set.univ)
    (φ := fun x y ↦ -hLambdaTau lam τ Ltilde x y)
    (gx := fun x y ↦ -gradThetaH lam τ Ltilde gL x y)
    (u := thetaStar lam τ Ltilde)
    (Eventually.of_forall fun x ↦ ⟨mem_univ _, fun y hy ↦
      neg_le_neg (isMinOn_thetaStar hcont hμ hτ hlam x hy)⟩)
    (continuous_thetaStar hτ hlam0 hlam hμ hℓ hζ).continuousAt
    (Eventually.of_forall fun p ↦ by
      rw [map_neg]
      exact (hasFDerivAt_hLambdaTau_theta hτ.ne' fun i ↦ (hζ i).hasFDerivAt p.1).neg)
    (continuous_gradThetaH_uncurry hτ hlam0 hℓ hζ).neg.continuousAt

/-- Hilbert-space gradient `HasGradientAt` of the outer surrogate objective `v_{λ,τ}`. -/
theorem hasGradientAt_vLambdaTau {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ : E) :
    HasGradientAt (vLambdaTau lam τ Ltilde) (gradVLambdaTau lam τ Ltilde gL θ) θ :=
  Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_vLambdaTau hτ hlam0 hlam hμ hℓ hζ θ)

/-- Identification of Mathlib's `gradient (vLambdaTau lam τ Ltilde) θ` with
`gradVLambdaTau lam τ Ltilde gL θ`. -/
theorem gradient_vLambdaTau {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ : E) :
    gradient (vLambdaTau lam τ Ltilde) θ = gradVLambdaTau lam τ Ltilde gL θ :=
  (hasGradientAt_vLambdaTau hτ hlam0 hlam hμ hℓ hζ θ).gradient

/-- Lipschitz bound on the envelope gradient `gradVLambdaTau` with constant
`(1 + condNum lam τ μ ℓ ζ) * smoothnessParamH lam τ ℓ ζ`. -/
theorem norm_gradVLambdaTau_sub_le {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ₁ θ₂ : E) :
    ‖gradVLambdaTau lam τ Ltilde gL θ₁ - gradVLambdaTau lam τ Ltilde gL θ₂‖ ≤
      (1 + condNum lam τ μ ℓ ζ) * smoothnessParamH lam τ ℓ ζ * ‖θ₁ - θ₂‖ := by
  have hℓH : 0 ≤ smoothnessParamH lam τ ℓ ζ :=
    smoothnessParamH_nonneg hτ hlam0 fun i ↦ (hζ i).nonneg
  rw [gradVLambdaTau_def, gradVLambdaTau_def, neg_sub_neg, norm_sub_rev]
  have h1 := norm_gradThetaH_sub_le hτ hlam0 hℓ hζ θ₁ θ₂
    (thetaStar lam τ Ltilde θ₁) (thetaStar lam τ Ltilde θ₂)
  have h2 := norm_thetaStar_sub_le hτ hlam0 hlam hμ hℓ hζ θ₁ θ₂
  nlinarith

/-- Envelope smoothness of the outer objective `v_{λ,τ}` with smoothness modulus
`(1 + condNum lam τ μ ℓ ζ) * smoothnessParamH lam τ ℓ ζ`. -/
theorem isZetaSmooth_vLambdaTau {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    IsZetaSmooth ((1 + condNum lam τ μ ℓ ζ) * smoothnessParamH lam τ ℓ ζ)
      (vLambdaTau lam τ Ltilde) (gradVLambdaTau lam τ Ltilde gL) := by
  have hℓH : 0 ≤ smoothnessParamH lam τ ℓ ζ :=
    smoothnessParamH_nonneg hτ hlam0 fun i ↦ (hζ i).nonneg
  have hκ0 : 0 ≤ condNum lam τ μ ℓ ζ := div_nonneg hℓH (sub_pos.2 hlam).le
  exact ⟨by positivity,
    fun θ ↦ hasFDerivAt_vLambdaTau hτ hlam0 hlam hμ hℓ hζ θ,
    fun θ₁ θ₂ ↦ norm_gradVLambdaTau_sub_le hτ hlam0 hlam hμ hℓ hζ θ₁ θ₂⟩

/-- Simplified `2 * κ * ℓ_h` envelope smoothness of `v_{λ,τ}` derived directly from
Assumptions 1–3 with `0 < τ`, `0 ≤ lam`, and `maxParam μ < lam`. -/
theorem isZetaSmooth_vLambdaTau_two_mul_condNum {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    IsZetaSmooth (2 * condNum lam τ μ ℓ ζ * smoothnessParamH lam τ ℓ ζ)
      (vLambdaTau lam τ Ltilde) (gradVLambdaTau lam τ Ltilde gL) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hℓH : 0 ≤ smoothnessParamH lam τ ℓ ζ :=
      smoothnessParamH_nonneg hτ hlam0 fun i ↦ (hζ i).nonneg
    have hκ0 : 0 ≤ condNum lam τ μ ℓ ζ := div_nonneg hℓH (sub_pos.2 hlam).le
    refine ⟨by positivity, fun θ ↦ hasFDerivAt_vLambdaTau hτ hlam0 hlam hμ hℓ hζ θ,
      fun θ₁ θ₂ ↦ ?_⟩
    simp [Subsingleton.elim θ₁ θ₂]
  · have hκ : 1 ≤ condNum lam τ μ ℓ ζ :=
      one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth hτ hlam hμ hζ
    have hℓH : 0 ≤ smoothnessParamH lam τ ℓ ζ :=
      smoothnessParamH_nonneg hτ hlam0 fun i ↦ (hζ i).nonneg
    exact (isZetaSmooth_vLambdaTau hτ hlam0 hlam hμ hℓ hζ).mono (by nlinarith)

end DanskinSmoothness
end ConditionNumberAndDanskin

/-! ### Algorithm 1 (TTGDA), tracking error, suboptimality gap, and stationarity residual -/

section TtgdaAlgorithm

section NormedDefs
variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

/-- Inner minimizer tracking error `δ(θ, θ') = ‖θ^*_{λ,τ}(θ) - θ'‖^2`. -/
noncomputable def trackingError (lam τ : ℝ) (Ltilde : ι → E → ℝ) (p : E × E) : ℝ :=
  ‖thetaStar lam τ Ltilde p.1 - p.2‖ ^ 2

/-- Definitional equality for `trackingError`. -/
theorem trackingError_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (p : E × E) :
    trackingError lam τ Ltilde p = ‖thetaStar lam τ Ltilde p.1 - p.2‖ ^ 2 := rfl

/-- Nonnegativity of `trackingError`. -/
theorem trackingError_nonneg (lam τ : ℝ) (Ltilde : ι → E → ℝ) (p : E × E) :
    0 ≤ trackingError lam τ Ltilde p := sq_nonneg _

/-- Initial outer objective suboptimality gap `Δ_v = v_{λ,τ}(θ^0) - ⨅ θ, v_{λ,τ}(θ)`. -/
noncomputable def suboptimalityGap (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ0 : E) : ℝ :=
  vLambdaTau lam τ Ltilde θ0 - ⨅ θ : E, vLambdaTau lam τ Ltilde θ

/-- Definitional equality for `suboptimalityGap`. -/
theorem suboptimalityGap_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ0 : E) :
    suboptimalityGap lam τ Ltilde θ0 =
      vLambdaTau lam τ Ltilde θ0 - ⨅ θ : E, vLambdaTau lam τ Ltilde θ := rfl

/-- Universal lower bound `v_{λ,τ}(θ) ≥ -τ * log |ι|` when `h_{λ,τ}(θ, ·)` is bounded below. -/
theorem neg_mul_log_card_le_vLambdaTau {lam τ : ℝ} {Ltilde : ι → E → ℝ} {θ : E}
    (hbdd : BddBelow (Set.range (hLambdaTau lam τ Ltilde θ))) :
    -(τ * Real.log (Fintype.card ι : ℝ)) ≤ vLambdaTau lam τ Ltilde θ := by
  have : Nonempty E := ⟨θ⟩
  rw [vLambdaTau_def, neg_le_neg_iff, ← hLambdaTau_self lam τ Ltilde θ]
  exact ciInf_le hbdd θ

end NormedDefs

section InnerProductDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- One iteration step of Two-Time-Scale Gradient Descent-Ascent (TTGDA) on `(θ, θ')`:
`θ^{k+1} = θ^k + η_θ ∇_θ h_{λ,τ}(θ^k, θ'^k)` and
`θ'^{k+1} = θ'^k - η_{θ'} ∇_{θ'} h_{λ,τ}(θ^k, θ'^k)`. -/
noncomputable def ttgdaStep (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) : E × E :=
  (p.1 + ηTheta • gradThetaH lam τ Ltilde gL p.1 p.2,
    p.2 - ηThetaPrime • gradThetaPrimeH lam τ Ltilde gL p.1 p.2)

/-- Definitional equality for `ttgdaStep`. -/
theorem ttgdaStep_def (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) :
    ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL p =
      (p.1 + ηTheta • gradThetaH lam τ Ltilde gL p.1 p.2,
        p.2 - ηThetaPrime • gradThetaPrimeH lam τ Ltilde gL p.1 p.2) := rfl

/-- Outer coordinate `(ttgdaStep ... p).1` of a TTGDA step. -/
@[simp, grind =] theorem ttgdaStep_fst (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) :
    (ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL p).1 =
      p.1 + ηTheta • gradThetaH lam τ Ltilde gL p.1 p.2 := rfl

/-- Inner coordinate `(ttgdaStep ... p).2` of a TTGDA step. -/
@[simp, grind =] theorem ttgdaStep_snd (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) :
    (ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL p).2 =
      p.2 - ηThetaPrime • gradThetaPrimeH lam τ Ltilde gL p.1 p.2 := rfl

/-- The `k`-th iterate `(θ^k, θ'^k)` of TTGDA starting from `(θ0, θPrime0)`. -/
noncomputable def ttgdaIter (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) : E × E :=
  (ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL)^[k] (θ0, θPrime0)

/-- Definitional equality for `ttgdaIter`. -/
theorem ttgdaIter_def (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) :
    ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k =
      (ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL)^[k] (θ0, θPrime0) := rfl

/-- Initial iterate `ttgdaIter ... 0 = (θ0, θPrime0)`. -/
@[simp, grind =] theorem ttgdaIter_zero (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) :
    ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 0 = (θ0, θPrime0) := rfl

/-- One-step recursion `ttgdaIter ... (k + 1) = ttgdaStep ... (ttgdaIter ... k)`. -/
theorem ttgdaIter_succ (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) :
    ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 (k + 1) =
      ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL
        (ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k) :=
  Function.iterate_succ_apply' _ k (θ0, θPrime0)

/-- Tracking error `δ^k = ‖θ^*_{λ,τ}(θ^k) - θ'^k‖^2` along the TTGDA trajectory. -/
noncomputable def trackingErrorIter (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) : ℝ :=
  trackingError lam τ Ltilde (ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k)

/-- Definitional equality for `trackingErrorIter`. -/
theorem trackingErrorIter_def (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) :
    trackingErrorIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k =
      trackingError lam τ Ltilde (ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k) := rfl

/-- Initial tracking error `trackingErrorIter ... 0 = trackingError lam τ Ltilde (θ0, θPrime0)`. -/
@[simp, grind =] theorem trackingErrorIter_zero (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) :
    trackingErrorIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 0 =
      trackingError lam τ Ltilde (θ0, θPrime0) := rfl

/-- Nonnegativity of `trackingErrorIter`. -/
theorem trackingErrorIter_nonneg (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) :
    0 ≤ trackingErrorIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k :=
  trackingError_nonneg _ _ _ _

/-- Squared envelope gradient norm `g^k = ‖∇v_{λ,τ}(θ^k)‖^2` along the TTGDA trajectory. -/
noncomputable def gradSqIter (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) : ℝ :=
  ‖gradVLambdaTau lam τ Ltilde gL
    (ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k).1‖ ^ 2

/-- Definitional equality for `gradSqIter`. -/
theorem gradSqIter_def (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) :
    gradSqIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k =
      ‖gradVLambdaTau lam τ Ltilde gL
        (ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k).1‖ ^ 2 := rfl

/-- Nonnegativity of `gradSqIter`. -/
theorem gradSqIter_nonneg (lam τ ηThetaPrime ηTheta : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ0 θPrime0 : E) (k : ℕ) :
    0 ≤ gradSqIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k := sq_nonneg _

/-- Joint saddle-point stationarity residual
`r(θ, θ') = √(‖∇_θ h_{λ,τ}(θ, θ')‖^2 + ‖∇_{θ'} h_{λ,τ}(θ, θ')‖^2)`. -/
noncomputable def stationarityResidual (lam τ : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) : ℝ :=
  Real.sqrt (‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2 +
    ‖gradThetaPrimeH lam τ Ltilde gL p.1 p.2‖ ^ 2)

/-- Definitional equality for `stationarityResidual`. -/
theorem stationarityResidual_def (lam τ : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) :
    stationarityResidual lam τ Ltilde gL p =
      Real.sqrt (‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2 +
        ‖gradThetaPrimeH lam τ Ltilde gL p.1 p.2‖ ^ 2) := rfl

/-- Nonnegativity of `stationarityResidual`. -/
theorem stationarityResidual_nonneg (lam τ : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) :
    0 ≤ stationarityResidual lam τ Ltilde gL p := Real.sqrt_nonneg _

/-- The stationarity residual vanishes if and only if both partial gradients of `h_{λ,τ}` vanish. -/
@[simp, grind =] theorem stationarityResidual_eq_zero_iff (lam τ : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : E × E) :
    stationarityResidual lam τ Ltilde gL p = 0 ↔
      gradThetaH lam τ Ltilde gL p.1 p.2 = 0 ∧ gradThetaPrimeH lam τ Ltilde gL p.1 p.2 = 0 := by
  rw [stationarityResidual_def, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; simp⟩
  have h1 : ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖gradThetaH lam τ Ltilde gL p.1 p.2‖,
      sq_nonneg ‖gradThetaPrimeH lam τ Ltilde gL p.1 p.2‖]
  have h2 : ‖gradThetaPrimeH lam τ Ltilde gL p.1 p.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖gradThetaH lam τ Ltilde gL p.1 p.2‖,
      sq_nonneg ‖gradThetaPrimeH lam τ Ltilde gL p.1 p.2‖]
  exact ⟨norm_eq_zero.1 (sq_eq_zero_iff.1 h1), norm_eq_zero.1 (sq_eq_zero_iff.1 h2)⟩

variable [Nonempty ι]

/-- Under the standing inner strong convexity hypotheses, `vLambdaTau lam τ Ltilde` is globally
bounded below by `-(τ * log |ι|)`. -/
theorem bddBelow_range_vLambdaTau {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam) :
    BddBelow (Set.range (vLambdaTau lam τ Ltilde)) := by
  refine ⟨-(τ * Real.log (Fintype.card ι : ℝ)), ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact neg_mul_log_card_le_vLambdaTau (bddBelow_range_hLambdaTau hcont hμ hτ hlam θ)

/-- Any value difference `v_{λ,τ}(θ0) - v_{λ,τ}(θ)` is bounded above by
`suboptimalityGap lam τ Ltilde θ0`. -/
theorem vLambdaTau_sub_le_suboptimalityGap {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ0 θ : E) :
    vLambdaTau lam τ Ltilde θ0 - vLambdaTau lam τ Ltilde θ ≤ suboptimalityGap lam τ Ltilde θ0 := by
  have : Nonempty E := ⟨θ⟩
  rw [suboptimalityGap_def]
  exact sub_le_sub_left (ciInf_le (bddBelow_range_vLambdaTau hcont hμ hτ hlam) θ) _

/-- Nonnegativity of `suboptimalityGap lam τ Ltilde θ0`. -/
theorem suboptimalityGap_nonneg {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ0 : E) :
    0 ≤ suboptimalityGap lam τ Ltilde θ0 := by
  simpa only [sub_self] using vLambdaTau_sub_le_suboptimalityGap hcont hμ hτ hlam θ0 θ0

/-- Along the inner minimizer graph `(θ, θ^*_{λ,τ}(θ))`, the joint stationarity residual equals
the envelope gradient norm `‖∇v_{λ,τ}(θ)‖`. -/
theorem stationarityResidual_thetaStar_eq_norm_gradVLambdaTau [CompleteSpace E]
    {μ : ι → ℝ} {lam τ : ℝ} {Ltilde : ι → E → ℝ} {gL : ι → E → E}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (hd : ∀ (i : ι) (θ' : E), HasFDerivAt (Ltilde i) (innerSL ℝ (gL i θ')) θ') (θ : E) :
    stationarityResidual lam τ Ltilde gL (θ, thetaStar lam τ Ltilde θ) =
      ‖gradVLambdaTau lam τ Ltilde gL θ‖ := by
  dsimp only [stationarityResidual_def]
  rw [gradThetaPrimeH_thetaStar_eq_zero hcont hμ hτ hlam hd θ, norm_zero, sq (0 : ℝ),
    mul_zero, add_zero, Real.sqrt_sq (norm_nonneg _), gradVLambdaTau_def, norm_neg]

end InnerProductDefs
end TtgdaAlgorithm

/-! ### Lemma A.4: Inner GD contraction, one-step tracking recursion, and outer value descent -/

section Lemma6OneStepBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- One-step inner gradient descent contraction towards `thetaStar lam τ Ltilde θ` with inner step
size `η_{θ'} = 1 / smoothnessParamH lam τ ℓ ζ`:
`‖θ^*_{λ,τ}(θ) - (θ' - (1 / ℓ_h) ∇_{θ'} h_{λ,τ}(θ, θ'))‖^2 ≤ (1 - 1 / κ) ‖θ^*_{λ,τ}(θ) - θ'‖^2`. -/
theorem norm_inner_step_sub_thetaStar_sq_le {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam) (hℓH : 0 < smoothnessParamH lam τ ℓ ζ)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ θ' : E) :
    ‖thetaStar lam τ Ltilde θ -
        (θ' - (1 / smoothnessParamH lam τ ℓ ζ) • gradThetaPrimeH lam τ Ltilde gL θ θ')‖ ^ 2 ≤
      (1 - 1 / condNum lam τ μ ℓ ζ) * ‖thetaStar lam τ Ltilde θ - θ'‖ ^ 2 := by
  set ℓH : ℝ := smoothnessParamH lam τ ℓ ζ
  set θStar : E := thetaStar lam τ Ltilde θ
  set g : E := gradThetaPrimeH lam τ Ltilde gL θ θ'
  set θ'₁ : E := θ' - (1 / ℓH) • g
  have hcont : ∀ i : ι, Continuous (Ltilde i) := fun i ↦ (hζ i).continuous
  have hsmooth := isZetaSmooth_hLambdaTau_thetaPrime hτ hlam0 hℓ hζ θ
  have hsc := strongConvexOn_hLambdaTau_thetaPrime (lam := lam) hμ hτ θ
  have hmin : hLambdaTau lam τ Ltilde θ θStar ≤ hLambdaTau lam τ Ltilde θ θ'₁ :=
    hLambdaTau_thetaStar_le hcont hμ hτ hlam θ θ'₁
  have hdesc := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq hsmooth θ' θ'₁
  have hsub : θ'₁ - θ' = -((1 / ℓH) • g) := by simp [θ'₁]
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hℓH.le), mul_pow] at hdesc
  have hdesc' : hLambdaTau lam τ Ltilde θ θStar ≤
      hLambdaTau lam τ Ltilde θ θ' - (1 / (2 * ℓH)) * ‖g‖ ^ 2 := by
    have halg : -(1 / ℓH * ‖g‖ ^ 2) + ℓH / 2 * ((1 / ℓH) ^ 2 * ‖g‖ ^ 2) =
        -(1 / (2 * ℓH)) * ‖g‖ ^ 2 := by field_simp [hℓH.ne']; ring
    linarith
  have hlow := hsc.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt θ') θStar
  have hrev : ⟪g, θStar - θ'⟫ = -⟪θ' - θStar, g⟫ := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  have hinner_bd : ((lam - maxParam μ) / 2) * ‖θStar - θ'‖ ^ 2 + (1 / (2 * ℓH)) * ‖g‖ ^ 2 ≤
      ⟪θ' - θStar, g⟫ := by linarith
  have hexp : ‖θStar - θ'₁‖ ^ 2 =
      ‖θStar - θ'‖ ^ 2 - (2 / ℓH) * ⟪θ' - θStar, g⟫ + (1 / ℓH ^ 2) * ‖g‖ ^ 2 := by
    rw [norm_sub_rev θStar θ'₁, show θ'₁ - θStar = (θ' - θStar) - (1 / ℓH) • g by simp [θ'₁]; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.2 hℓH.le), norm_sub_rev θ' θStar]
    ring
  have hmul := mul_le_mul_of_nonneg_left hinner_bd (by positivity : 0 ≤ 2 / ℓH)
  have hcancel : (2 / ℓH) * (((lam - maxParam μ) / 2) * ‖θStar - θ'‖ ^ 2 +
      (1 / (2 * ℓH)) * ‖g‖ ^ 2) =
      ((lam - maxParam μ) / ℓH) * ‖θStar - θ'‖ ^ 2 + (1 / ℓH ^ 2) * ‖g‖ ^ 2 := by
    field_simp [hℓH.ne']
  rw [hcancel] at hmul
  rw [← sub_maxParam_div_smoothnessParamH lam τ μ ℓ ζ]
  change ‖θStar - θ'₁‖ ^ 2 ≤ (1 - (lam - maxParam μ) / ℓH) * ‖θStar - θ'‖ ^ 2
  linarith

private lemma add_sq_le_of_one_le_kappa {κ A δ : ℝ} (B : ℝ) (hκ : 1 ≤ κ)
    (hA : A ^ 2 ≤ (1 - 1 / κ) * δ) (hδ : 0 ≤ δ) :
    (A + B) ^ 2 ≤ (1 - 1 / (2 * κ)) * δ + 2 * κ * B ^ 2 := by
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have h2κ1 : 0 < 2 * κ - 1 := by linarith
  have hyoung : (A + B) ^ 2 ≤ (2 * κ / (2 * κ - 1)) * A ^ 2 + 2 * κ * B ^ 2 := by
    have hmul : (A + B) ^ 2 * (2 * κ - 1) ≤
        ((2 * κ / (2 * κ - 1)) * A ^ 2 + 2 * κ * B ^ 2) * (2 * κ - 1) := by
      have hid : ((2 * κ / (2 * κ - 1)) * A ^ 2 + 2 * κ * B ^ 2) * (2 * κ - 1) -
          (A + B) ^ 2 * (2 * κ - 1) = (A - (2 * κ - 1) * B) ^ 2 := by
        field_simp [h2κ1.ne']; ring
      nlinarith [sq_nonneg (A - (2 * κ - 1) * B)]
    exact le_of_mul_le_mul_right hmul h2κ1
  have hA' : (2 * κ / (2 * κ - 1)) * A ^ 2 ≤ (2 * κ / (2 * κ - 1)) * ((1 - 1 / κ) * δ) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hcoef : (2 * κ / (2 * κ - 1)) * (1 - 1 / κ) ≤ 1 - 1 / (2 * κ) := by
    have hdiff : (1 - 1 / (2 * κ)) - (2 * κ / (2 * κ - 1)) * (1 - 1 / κ) =
        1 / (2 * κ * (2 * κ - 1)) := by
      field_simp [hκpos.ne', h2κ1.ne']
      ring
    have hpos : 0 ≤ 1 / (2 * κ * (2 * κ - 1)) := by positivity
    linarith
  have hδ' : (2 * κ / (2 * κ - 1)) * ((1 - 1 / κ) * δ) ≤ (1 - 1 / (2 * κ)) * δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hδ
  linarith

/-- One-step tracking error contraction for TTGDA with inner step size
`η_{θ'} = 1 / smoothnessParamH lam τ ℓ ζ`:
`δ(p_next) ≤ (1 - 1 / (2 κ) + 4 κ^3 ℓ_h^2 η_θ^2) δ(p) + 4 κ^3 η_θ^2 ‖∇v_{λ,τ}(p.1)‖^2`. -/
theorem trackingError_ttgdaStep_le {lam τ ηTheta : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (p : E × E) :
    trackingError lam τ Ltilde
        (ttgdaStep lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL p) ≤
      (1 - 1 / (2 * condNum lam τ μ ℓ ζ) +
        4 * condNum lam τ μ ℓ ζ ^ 3 * smoothnessParamH lam τ ℓ ζ ^ 2 * ηTheta ^ 2) *
          trackingError lam τ Ltilde p +
        4 * condNum lam τ μ ℓ ζ ^ 3 * ηTheta ^ 2 *
          ‖gradVLambdaTau lam τ Ltilde gL p.1‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · simp [trackingError_def, Subsingleton.elim _ (0 : E)]
  have hκ : 1 ≤ condNum lam τ μ ℓ ζ :=
    one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth hτ hlam hμ hζ
  set ℓH : ℝ := smoothnessParamH lam τ ℓ ζ
  set κ : ℝ := condNum lam τ μ ℓ ζ
  set p1 : E × E := ttgdaStep lam τ (1 / ℓH) ηTheta Ltilde gL p
  have hℓH : 0 < ℓH := by
    have h1 : lam - maxParam μ ≤ ℓH := (one_le_div (sub_pos.2 hlam)).1 hκ
    exact (sub_pos.2 hlam).trans_le h1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  set A : ℝ := ‖thetaStar lam τ Ltilde p.1 - p1.2‖
  set B : ℝ := ‖thetaStar lam τ Ltilde p1.1 - thetaStar lam τ Ltilde p.1‖
  have htri : ‖thetaStar lam τ Ltilde p1.1 - p1.2‖ ≤ A + B := by
    rw [add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hsq_le : trackingError lam τ Ltilde p1 ≤ (A + B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hA : A ^ 2 ≤ (1 - 1 / κ) * trackingError lam τ Ltilde p :=
    norm_inner_step_sub_thetaStar_sq_le hτ hlam0 hlam hℓH hμ hℓ hζ p.1 p.2
  have hAB := add_sq_le_of_one_le_kappa B hκ hA (trackingError_nonneg lam τ Ltilde p)
  have hB_lip : B ≤ κ * (|ηTheta| * ‖gradThetaH lam τ Ltilde gL p.1 p.2‖) := by
    have h1 := norm_thetaStar_sub_le hτ hlam0 hlam hμ hℓ hζ p1.1 p.1
    have hsub : p1.1 - p.1 = ηTheta • gradThetaH lam τ Ltilde gL p.1 p.2 := by simp [p1]
    rwa [hsub, norm_smul, Real.norm_eq_abs] at h1
  have hB_sq : B ^ 2 ≤ κ ^ 2 * ηTheta ^ 2 * ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hB_lip 2
    calc
      B ^ 2 ≤ (κ * (|ηTheta| * ‖gradThetaH lam τ Ltilde gL p.1 p.2‖)) ^ 2 := h1
      _ = κ ^ 2 * |ηTheta| ^ 2 * ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2 := by ring
      _ = κ ^ 2 * ηTheta ^ 2 * ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2 := by rw [sq_abs]
  set e : E := gradThetaH lam τ Ltilde gL p.1 p.2 -
    gradThetaH lam τ Ltilde gL p.1 (thetaStar lam τ Ltilde p.1)
  have he_norm : ‖e‖ ≤ ℓH * ‖thetaStar lam τ Ltilde p.1 - p.2‖ := by
    rw [norm_sub_rev (thetaStar lam τ Ltilde p.1) p.2]
    exact norm_gradThetaH_sub_right_le hτ hlam0 hℓ hζ p.1 p.2 (thetaStar lam τ Ltilde p.1)
  have he_sq : ‖e‖ ^ 2 ≤ ℓH ^ 2 * trackingError lam τ Ltilde p := by
    simpa only [mul_pow, trackingError_def] using pow_le_pow_left₀ (norm_nonneg _) he_norm 2
  have hgrad_split : gradThetaH lam τ Ltilde gL p.1 p.2 =
      -gradVLambdaTau lam τ Ltilde gL p.1 + e := by
    simp only [gradVLambdaTau_def, e, neg_neg]; abel
  have hgrad_norm : ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ≤
      ‖gradVLambdaTau lam τ Ltilde gL p.1‖ + ‖e‖ := by
    rw [hgrad_split]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  have hgrad_sq : ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2 ≤
      2 * ‖gradVLambdaTau lam τ Ltilde gL p.1‖ ^ 2 +
        2 * ℓH ^ 2 * trackingError lam τ Ltilde p := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hgrad_norm 2
    have h2 : (‖gradVLambdaTau lam τ Ltilde gL p.1‖ + ‖e‖) ^ 2 ≤
        2 * ‖gradVLambdaTau lam τ Ltilde gL p.1‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gradVLambdaTau lam τ Ltilde gL p.1‖ - ‖e‖)]
    linarith
  have h2κB : 2 * κ * B ^ 2 ≤
      4 * κ ^ 3 * ℓH ^ 2 * ηTheta ^ 2 * trackingError lam τ Ltilde p +
        4 * κ ^ 3 * ηTheta ^ 2 * ‖gradVLambdaTau lam τ Ltilde gL p.1‖ ^ 2 := by
    have hm1 : 2 * κ * B ^ 2 ≤
        2 * κ * (κ ^ 2 * ηTheta ^ 2 * ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hB_sq (by positivity)
    have hm2 : 2 * κ * (κ ^ 2 * ηTheta ^ 2 * ‖gradThetaH lam τ Ltilde gL p.1 p.2‖ ^ 2) ≤
        2 * κ * (κ ^ 2 * ηTheta ^ 2 *
          (2 * ‖gradVLambdaTau lam τ Ltilde gL p.1‖ ^ 2 +
            2 * ℓH ^ 2 * trackingError lam τ Ltilde p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgrad_sq (by positivity)) (by positivity)
    linarith
  linarith

/-- Trajectory form of the one-step tracking error contraction. -/
theorem trackingErrorIter_succ_le {lam τ ηTheta : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ0 θPrime0 : E) (k : ℕ) :
    trackingErrorIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 (k + 1) ≤
      (1 - 1 / (2 * condNum lam τ μ ℓ ζ) +
        4 * condNum lam τ μ ℓ ζ ^ 3 * smoothnessParamH lam τ ℓ ζ ^ 2 * ηTheta ^ 2) *
          trackingErrorIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 k +
        4 * condNum lam τ μ ℓ ζ ^ 3 * ηTheta ^ 2 *
          gradSqIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 k := by
  rw [trackingErrorIter_def, ttgdaIter_succ]
  exact trackingError_ttgdaStep_le hτ hlam0 hlam hμ hℓ hζ _

/-- One-step outer value descent inequality for TTGDA when `0 ≤ ηTheta` and
`((1 + κ) * ℓ_h) * ηTheta ≤ 1 / 8`:
`v_{λ,τ}(p_next.1) ≤ v_{λ,τ}(p.1) - (7 η_θ / 16) ‖∇v_{λ,τ}(p.1)‖^2 + (9 η_θ ℓ_h^2 / 16) δ(p)`. -/
theorem vLambdaTau_ttgdaStep_le {lam τ ηThetaPrime ηTheta : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam) (hη0 : 0 ≤ ηTheta)
    (hη : ((1 + condNum lam τ μ ℓ ζ) * smoothnessParamH lam τ ℓ ζ) * ηTheta ≤ 1 / 8)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (p : E × E) :
    vLambdaTau lam τ Ltilde (ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL p).1 ≤
      vLambdaTau lam τ Ltilde p.1 -
        (7 * ηTheta / 16) * ‖gradVLambdaTau lam τ Ltilde gL p.1‖ ^ 2 +
        (9 * ηTheta * smoothnessParamH lam τ ℓ ζ ^ 2 / 16) *
          trackingError lam τ Ltilde p := by
  set ℓH : ℝ := smoothnessParamH lam τ ℓ ζ
  set κ : ℝ := condNum lam τ μ ℓ ζ
  set L_v : ℝ := (1 + κ) * ℓH
  set p1 : E × E := ttgdaStep lam τ ηThetaPrime ηTheta Ltilde gL p
  set g : E := gradVLambdaTau lam τ Ltilde gL p.1
  set d : E := -gradThetaH lam τ Ltilde gL p.1 p.2
  set e : E := d - g
  have hsmooth := isZetaSmooth_vLambdaTau hτ hlam0 hlam hμ hℓ hζ
  have hdesc := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq hsmooth p.1 p1.1
  have hstep : p1.1 - p.1 = -(ηTheta • d) := by
    simp only [p1, ttgdaStep_fst, d, smul_neg, neg_neg, add_sub_cancel_left]
  rw [hstep, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hη0, mul_pow] at hdesc
  have hquad_le : L_v / 2 * (ηTheta ^ 2 * ‖d‖ ^ 2) ≤ ηTheta * ((1 / 16) * ‖d‖ ^ 2) := by
    have h1 : (L_v * ηTheta) * (ηTheta * ‖d‖ ^ 2) ≤ (1 / 8) * (ηTheta * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hη (mul_nonneg hη0 (sq_nonneg ‖d‖))
    linarith
  have hd_eq : d = g + e := by simp [e]
  have hinner_d : ⟪g, d⟫ = ‖g‖ ^ 2 + ⟪g, e⟫ := by
    rw [hd_eq, inner_add_right, real_inner_self_eq_norm_sq]
  have hnorm_d : ‖d‖ ^ 2 = ‖g‖ ^ 2 + 2 * ⟪g, e⟫ + ‖e‖ ^ 2 := by
    rw [hd_eq, norm_add_sq_real]
  have hcs : -⟪g, e⟫ ≤ ‖g‖ * ‖e‖ := by
    rw [← inner_neg_right]
    exact (real_inner_le_norm g (-e)).trans (by rw [norm_neg])
  have hge_bd : -⟪g, d⟫ + (1 / 16) * ‖d‖ ^ 2 ≤ -(7 / 16) * ‖g‖ ^ 2 + (9 / 16) * ‖e‖ ^ 2 := by
    nlinarith [sq_nonneg (‖g‖ - ‖e‖)]
  have hmul_η := mul_le_mul_of_nonneg_left hge_bd hη0
  have he_eq : e = gradThetaH lam τ Ltilde gL p.1 (thetaStar lam τ Ltilde p.1) -
      gradThetaH lam τ Ltilde gL p.1 p.2 := by
    simp only [e, d, g, gradVLambdaTau_def]; abel
  have he_norm : ‖e‖ ≤ ℓH * ‖thetaStar lam τ Ltilde p.1 - p.2‖ := by
    rw [he_eq]
    exact norm_gradThetaH_sub_right_le hτ hlam0 hℓ hζ p.1 (thetaStar lam τ Ltilde p.1) p.2
  have he_sq : ‖e‖ ^ 2 ≤ ℓH ^ 2 * trackingError lam τ Ltilde p := by
    simpa only [mul_pow, trackingError_def] using pow_le_pow_left₀ (norm_nonneg _) he_norm 2
  have hmul_e := mul_le_mul_of_nonneg_left he_sq (by positivity : 0 ≤ 9 * ηTheta / 16)
  linarith

/-- Trajectory form of the one-step outer value descent inequality. -/
theorem vLambdaTau_ttgdaIter_succ_le {lam τ ηThetaPrime ηTheta : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam) (hη0 : 0 ≤ ηTheta)
    (hη : ((1 + condNum lam τ μ ℓ ζ) * smoothnessParamH lam τ ℓ ζ) * ηTheta ≤ 1 / 8)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ0 θPrime0 : E) (k : ℕ) :
    vLambdaTau lam τ Ltilde
        (ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 (k + 1)).1 ≤
      vLambdaTau lam τ Ltilde
        (ttgdaIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k).1 -
        (7 * ηTheta / 16) *
          gradSqIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k +
        (9 * ηTheta * smoothnessParamH lam τ ℓ ζ ^ 2 / 16) *
          trackingErrorIter lam τ ηThetaPrime ηTheta Ltilde gL θ0 θPrime0 k := by
  rw [ttgdaIter_succ, gradSqIter_def, trackingErrorIter_def]
  exact vLambdaTau_ttgdaStep_le hτ hlam0 hlam hη0 hη hμ hℓ hζ _

end Lemma6OneStepBounds

/-! ### Theorem 5.9: Recurrence telescoping, average squared gradient bound, and complexity -/

section Theorem3Complexity

section AbstractRecurrences

/-- Unrolled linear recurrence inequality: if `0 ≤ γ` and `δ (k + 1) ≤ γ * δ k + Cg * g k` for all
`k`, then `δ k ≤ γ ^ k * δ 0 + Cg * ∑ j ∈ Finset.range k, γ ^ (k - 1 - j) * g j`. -/
theorem rec_delta_unroll_le {δ g : ℕ → ℝ} {γ Cg : ℝ} (hγ0 : 0 ≤ γ)
    (hrec : ∀ k : ℕ, δ (k + 1) ≤ γ * δ k + Cg * g k) (k : ℕ) :
    δ k ≤ γ ^ k * δ 0 + Cg * ∑ j ∈ Finset.range k, γ ^ (k - 1 - j) * g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hγ0
    have hsum : (∑ j ∈ Finset.range (k + 1), γ ^ (k - j) * g j) =
        γ * (∑ j ∈ Finset.range k, γ ^ (k - 1 - j) * g j) + g k := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + g k) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hjk : j < k := Finset.mem_range.1 hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']; ring
    simp only [Nat.add_sub_cancel]
    rw [hsum, pow_succ']
    linarith [hrec k]

/-- Telescoped descent sum: if `v (k + 1) ≤ v k - a * g k + b * δ k` for all `k`, then
`a * ∑ k ∈ Finset.range K, g k ≤ (v 0 - v K) + b * ∑ k ∈ Finset.range K, δ k`. -/
theorem sum_descent_le {δ g v : ℕ → ℝ} {a b : ℝ}
    (hdesc : ∀ k : ℕ, v (k + 1) ≤ v k - a * g k + b * δ k) (K : ℕ) :
    a * (∑ k ∈ Finset.range K, g k) ≤ (v 0 - v K) + b * (∑ k ∈ Finset.range K, δ k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hdesc K]

/-- Exact telescoped tracking sum: if `δ (k + 1) ≤ γ * δ k + Cg * g k` for all `k`, then
`(1 - γ) * ∑ k ∈ Finset.range K, δ k ≤ δ 0 - δ K + Cg * ∑ k ∈ Finset.range K, g k`. -/
theorem one_sub_mul_sum_delta_le {δ g : ℕ → ℝ} {γ Cg : ℝ}
    (hrec : ∀ k : ℕ, δ (k + 1) ≤ γ * δ k + Cg * g k) (K : ℕ) :
    (1 - γ) * (∑ k ∈ Finset.range K, δ k) ≤
      δ 0 - δ K + Cg * (∑ k ∈ Finset.range K, g k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hrec K]

/-- Divided tracking sum bound: if `γ < 1`, `0 ≤ δ K`, and `δ (k + 1) ≤ γ * δ k + Cg * g k` for
all `k`, then `∑ k ∈ Finset.range K, δ k ≤ (δ 0 + Cg * ∑ k ∈ Finset.range K, g k) / (1 - γ)`. -/
theorem sum_delta_le {δ g : ℕ → ℝ} {γ Cg : ℝ} (hγ1 : γ < 1)
    (hrec : ∀ k : ℕ, δ (k + 1) ≤ γ * δ k + Cg * g k) (K : ℕ) (hδK : 0 ≤ δ K) :
    (∑ k ∈ Finset.range K, δ k) ≤
      (δ 0 + Cg * (∑ k ∈ Finset.range K, g k)) / (1 - γ) := by
  rw [le_div_iff₀' (sub_pos.2 hγ1)]
  linarith [one_sub_mul_sum_delta_le hrec K]

/-- Shifted-index tracking sum bound: if `0 ≤ γ`, `γ < 1`, `0 ≤ δ K`, and
`δ (k + 1) ≤ γ * δ k + Cg * g k` for all `k`, then
`∑ k ∈ Finset.range K, δ (k + 1) ≤ (γ / (1 - γ)) * δ 0 + (Cg / (1 - γ)) * ∑ k < K, g k`. -/
theorem sum_delta_succ_le {δ g : ℕ → ℝ} {γ Cg : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrec : ∀ k : ℕ, δ (k + 1) ≤ γ * δ k + Cg * g k) (K : ℕ) (hδK : 0 ≤ δ K) :
    (∑ k ∈ Finset.range K, δ (k + 1)) ≤
      (γ / (1 - γ)) * δ 0 + (Cg / (1 - γ)) * (∑ k ∈ Finset.range K, g k) := by
  have h1 : (∑ k ∈ Finset.range K, δ (k + 1)) ≤
      γ * (∑ k ∈ Finset.range K, δ k) + Cg * (∑ k ∈ Finset.range K, g k) := by
    calc
      (∑ k ∈ Finset.range K, δ (k + 1)) ≤ ∑ k ∈ Finset.range K, (γ * δ k + Cg * g k) :=
        Finset.sum_le_sum fun k _ ↦ hrec k
      _ = γ * (∑ k ∈ Finset.range K, δ k) + Cg * (∑ k ∈ Finset.range K, g k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (sum_delta_le hγ1 hrec K hδK) hγ0
  have hpos : 0 < 1 - γ := sub_pos.2 hγ1
  have hid : γ * ((δ 0 + Cg * (∑ k ∈ Finset.range K, g k)) / (1 - γ)) +
      Cg * (∑ k ∈ Finset.range K, g k) =
      (γ / (1 - γ)) * δ 0 + (Cg / (1 - γ)) * (∑ k ∈ Finset.range K, g k) := by
    field_simp [hpos.ne']; ring
  linarith

/-- Combined descent-and-tracking bound: under `1 ≤ κ`, `0 < ℓH`, `0 < ηTheta`, and
`ηTheta * (16 * κ ^ 2 * ℓH) ≤ 1`, any sequences `δ, g, v : ℕ → ℝ` with `0 ≤ δ K` satisfying the
tracking and descent recurrences obey
`(ηTheta / 4) * ∑ k ∈ Finset.range K, g k ≤ (v 0 - v K) + 2 * ηTheta * κ * ℓH ^ 2 * δ 0`. -/
theorem rearranged_sum_grad_le {δ g v : ℕ → ℝ} {κ ℓH ηTheta : ℝ}
    (hκ : 1 ≤ κ) (hℓH : 0 < ℓH) (hη0 : 0 < ηTheta) (hη : ηTheta * (16 * κ ^ 2 * ℓH) ≤ 1)
    (hrec : ∀ k : ℕ,
      δ (k + 1) ≤ (1 - 1 / (2 * κ) + 4 * κ ^ 3 * ℓH ^ 2 * ηTheta ^ 2) * δ k +
        (4 * κ ^ 3 * ηTheta ^ 2) * g k)
    (hdesc : ∀ k : ℕ,
      v (k + 1) ≤ v k - (7 * ηTheta / 16) * g k + (9 * ηTheta * ℓH ^ 2 / 16) * δ k)
    (K : ℕ) (hδK : 0 ≤ δ K) (hg : ∀ k : ℕ, 0 ≤ g k) (hδ0 : 0 ≤ δ 0) :
    (ηTheta / 4) * (∑ k ∈ Finset.range K, g k) ≤
      (v 0 - v K) + 2 * ηTheta * κ * ℓH ^ 2 * δ 0 := by
  set γ : ℝ := 1 - 1 / (2 * κ) + 4 * κ ^ 3 * ℓH ^ 2 * ηTheta ^ 2
  set Cg : ℝ := 4 * κ ^ 3 * ηTheta ^ 2
  set Sg : ℝ := ∑ k ∈ Finset.range K, g k
  set Sδ : ℝ := ∑ k ∈ Finset.range K, δ k
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun k _ ↦ hg k
  have hsq : (ηTheta * (16 * κ ^ 2 * ℓH)) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hη 2
  have h4κ3 : 4 * κ ^ 3 * ℓH ^ 2 * ηTheta ^ 2 ≤ 7 / (32 * κ) := by
    rw [le_div_iff₀ (by positivity : 0 < 32 * κ)]
    have h1 : 4 * κ ^ 3 * ℓH ^ 2 * ηTheta ^ 2 * (32 * κ) =
        (1 / 2) * (ηTheta * (16 * κ ^ 2 * ℓH)) ^ 2 := by ring
    linarith
  have h1γ : 9 / (32 * κ) ≤ 1 - γ := by
    have h1 : 1 - γ = 1 / (2 * κ) - 4 * κ ^ 3 * ℓH ^ 2 * ηTheta ^ 2 := by dsimp [γ]; ring
    have h2 : 1 / (2 * κ) - 7 / (32 * κ) = 9 / (32 * κ) := by
      field_simp [hκpos.ne']; ring
    linarith
  have h1γ_pos : 0 < 1 - γ := (by positivity : 0 < 9 / (32 * κ)).trans_le h1γ
  have hγ1 : γ < 1 := sub_pos.1 h1γ_pos
  have hSδ := sum_delta_le hγ1 hrec K hδK
  have hSdesc := sum_descent_le hdesc K
  have hsub_δ : (9 * ηTheta * ℓH ^ 2 / 16) * Sδ ≤
      (9 * ηTheta * ℓH ^ 2 / 16) * ((δ 0 + Cg * Sg) / (1 - γ)) :=
    mul_le_mul_of_nonneg_left hSδ (by positivity)
  have hinv_le : 1 / (1 - γ) ≤ 32 * κ / 9 := by
    rw [one_div_le h1γ_pos (by positivity)]
    simpa only [one_div_div] using h1γ
  have hcoef_δ0 : (9 * ηTheta * ℓH ^ 2 / 16) * (1 / (1 - γ)) ≤ 2 * ηTheta * κ * ℓH ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 9 * ηTheta * ℓH ^ 2 / 16)
    linarith
  have hcoef_Sg : (9 * ηTheta * ℓH ^ 2 / 16) * Cg * (1 / (1 - γ)) ≤ 3 * ηTheta / 16 := by
    have hm := mul_le_mul_of_nonneg_left hinv_le
      (by positivity : 0 ≤ (9 * ηTheta * ℓH ^ 2 / 16) * Cg)
    have h2 : (9 * ηTheta * ℓH ^ 2 / 16) * Cg * (32 * κ / 9) =
        (ηTheta / 32) * (ηTheta * (16 * κ ^ 2 * ℓH)) ^ 2 := by
      simp only [Cg]; ring
    nlinarith
  have hsplit : (9 * ηTheta * ℓH ^ 2 / 16) * ((δ 0 + Cg * Sg) / (1 - γ)) =
      ((9 * ηTheta * ℓH ^ 2 / 16) * (1 / (1 - γ))) * δ 0 +
        ((9 * ηTheta * ℓH ^ 2 / 16) * Cg * (1 / (1 - γ))) * Sg := by ring
  have hbd1 : ((9 * ηTheta * ℓH ^ 2 / 16) * (1 / (1 - γ))) * δ 0 ≤
      (2 * ηTheta * κ * ℓH ^ 2) * δ 0 :=
    mul_le_mul_of_nonneg_right hcoef_δ0 hδ0
  have hbd2 : ((9 * ηTheta * ℓH ^ 2 / 16) * Cg * (1 / (1 - γ))) * Sg ≤
      (3 * ηTheta / 16) * Sg :=
    mul_le_mul_of_nonneg_right hcoef_Sg hSg0
  linarith

private lemma step_bound_of_two_time_scale {κ ℓH ηTheta : ℝ} (hκ : 1 ≤ κ) (hℓH : 0 < ℓH)
    (hη0 : 0 ≤ ηTheta) (hη : ηTheta ≤ 1 / (16 * κ ^ 2 * ℓH)) :
    ηTheta * (16 * κ ^ 2 * ℓH) ≤ 1 ∧ ((1 + κ) * ℓH) * ηTheta ≤ 1 / 8 := by
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have hη_mul : ηTheta * (16 * κ ^ 2 * ℓH) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 16 * κ ^ 2 * ℓH)).1 hη
  refine ⟨hη_mul, ?_⟩
  have h1 : 8 * (((1 + κ) * ℓH) * ηTheta) ≤ ηTheta * (16 * κ ^ 2 * ℓH) := by
    have h2 : 1 + κ ≤ 2 * κ ^ 2 := by nlinarith [sq_nonneg (κ - 1)]
    have h3 : (1 + κ) * (8 * ℓH * ηTheta) ≤ (2 * κ ^ 2) * (8 * ℓH * ηTheta) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  linarith

private lemma mul_sum_le_of_rearranged {ηTheta Sg Δv κ ℓH δ0 : ℝ} (hη0 : 0 < ηTheta)
    (hrearr : (ηTheta / 4) * Sg ≤ Δv + 2 * ηTheta * κ * ℓH ^ 2 * δ0) :
    Sg ≤ 4 * Δv / ηTheta + 8 * κ * ℓH ^ 2 * δ0 := by
  have hle : (ηTheta / 4) * Sg ≤
      (ηTheta / 4) * (4 * Δv / ηTheta + 8 * κ * ℓH ^ 2 * δ0) := by
    have hid : (ηTheta / 4) * (4 * Δv / ηTheta + 8 * κ * ℓH ^ 2 * δ0) =
        Δv + 2 * ηTheta * κ * ℓH ^ 2 * δ0 := by
      field_simp [hη0.ne']; ring
    linarith
  exact le_of_mul_le_mul_left hle (by positivity : 0 < ηTheta / 4)

private lemma canonical_step_pos_and_rew {κ ℓH Δv : ℝ} (hκ : 1 ≤ κ) (hℓH : 0 < ℓH) :
    0 < 1 / (16 * κ ^ 2 * ℓH) ∧
      4 * Δv / (1 / (16 * κ ^ 2 * ℓH)) = 64 * κ ^ 2 * ℓH * Δv := by
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  refine ⟨by positivity, ?_⟩
  field_simp [hℓH.ne', hκpos.ne']; ring

end AbstractRecurrences

section TtgdaComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Cumulative squared envelope gradient bound for TTGDA over `K` iterations when
`η_{θ'} = 1 / ℓ_h` and `0 < η_θ ≤ 1 / (16 κ^2 ℓ_h)`:
`∑_{k=0}^{K-1} ‖∇v_{λ,τ}(θ^k)‖^2 ≤ 4 Δ_v / η_θ + 8 κ ℓ_h^2 δ^0`. -/
theorem thm_gda_complexity_sum_grad_sq_le {lam τ ηTheta : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hη0 : 0 < ηTheta)
    (hη : ηTheta ≤ 1 / (16 * condNum lam τ μ ℓ ζ ^ 2 * smoothnessParamH lam τ ℓ ζ))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ0 θPrime0 : E) (K : ℕ) :
    (∑ k ∈ Finset.range K,
        gradSqIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 k) ≤
      4 * suboptimalityGap lam τ Ltilde θ0 / ηTheta +
        8 * condNum lam τ μ ℓ ζ * smoothnessParamH lam τ ℓ ζ ^ 2 *
          trackingError lam τ Ltilde (θ0, θPrime0) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ k : ℕ, gradSqIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL
        θ0 θPrime0 k = 0 := fun k ↦ by
      simp [gradSqIter_def, Subsingleton.elim _ (0 : E)]
    have hgap0 : 0 ≤ suboptimalityGap lam τ Ltilde θ0 :=
      suboptimalityGap_nonneg (fun i ↦ (hζ i).continuous) hμ hτ hlam θ0
    have htr0 : trackingError lam τ Ltilde (θ0, θPrime0) = 0 := by
      simp [trackingError_def, Subsingleton.elim _ (0 : E)]
    simp only [hzero, Finset.sum_const_zero, htr0, mul_zero, add_zero]
    exact div_nonneg (by linarith) hη0.le
  have hκ : 1 ≤ condNum lam τ μ ℓ ζ :=
    one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth hτ hlam hμ hζ
  have hℓH : 0 < smoothnessParamH lam τ ℓ ζ :=
    (sub_pos.2 hlam).trans_le ((one_le_div (sub_pos.2 hlam)).1 hκ)
  obtain ⟨hη_mul, hη_v⟩ := step_bound_of_two_time_scale hκ hℓH hη0.le hη
  have hrearr := rearranged_sum_grad_le
    (δ := trackingErrorIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0)
    (g := gradSqIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0)
    (v := fun k ↦ vLambdaTau lam τ Ltilde
      (ttgdaIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 k).1)
    hκ hℓH hη0 hη_mul
    (trackingErrorIter_succ_le hτ hlam0 hlam hμ hℓ hζ θ0 θPrime0)
    (vLambdaTau_ttgdaIter_succ_le (ηThetaPrime := 1 / smoothnessParamH lam τ ℓ ζ)
      hτ hlam0 hlam hη0.le hη_v hμ hℓ hζ θ0 θPrime0)
    K
    (trackingErrorIter_nonneg lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 K)
    (gradSqIter_nonneg lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0)
    (trackingErrorIter_nonneg lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 0)
  rw [ttgdaIter_zero, trackingErrorIter_zero] at hrearr
  have hgap : vLambdaTau lam τ Ltilde θ0 -
      vLambdaTau lam τ Ltilde
        (ttgdaIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 K).1 ≤
      suboptimalityGap lam τ Ltilde θ0 :=
    vLambdaTau_sub_le_suboptimalityGap (fun i ↦ (hζ i).continuous) hμ hτ hlam θ0 _
  exact mul_sum_le_of_rearranged hη0 (hrearr.trans (add_le_add_left hgap _))

/-- Average squared envelope gradient bound for TTGDA over `K` iterations:
`(1 / K) ∑_{k=0}^{K-1} ‖∇v_{λ,τ}(θ^k)‖^2 ≤ (4 Δ_v / η_θ + 8 κ ℓ_h^2 δ^0) / K`. -/
theorem thm_gda_complexity_avg_grad_sq_le {lam τ ηTheta : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hη0 : 0 < ηTheta)
    (hη : ηTheta ≤ 1 / (16 * condNum lam τ μ ℓ ζ ^ 2 * smoothnessParamH lam τ ℓ ζ))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ0 θPrime0 : E) (K : ℕ) :
    (1 / (K : ℝ)) *
        (∑ k ∈ Finset.range K,
          gradSqIter lam τ (1 / smoothnessParamH lam τ ℓ ζ) ηTheta Ltilde gL θ0 θPrime0 k) ≤
      (4 * suboptimalityGap lam τ Ltilde θ0 / ηTheta +
        8 * condNum lam τ μ ℓ ζ * smoothnessParamH lam τ ℓ ζ ^ 2 *
          trackingError lam τ Ltilde (θ0, θPrime0)) / (K : ℝ) := by
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (thm_gda_complexity_sum_grad_sq_le hτ hlam0 hlam hη0 hη hμ hℓ hζ θ0 θPrime0 K)
    (Nat.cast_nonneg K)

/-- Canonical two-time-scale specialization of the average squared gradient bound with
`η_{θ'} = 1 / ℓ_h` and `η_θ = 1 / (16 κ^2 ℓ_h)`:
`(1 / K) ∑_{k=0}^{K-1} ‖∇v_{λ,τ}(θ^k)‖^2 ≤ (64 κ^2 ℓ_h Δ_v + 8 κ ℓ_h^2 δ^0) / K`. -/
theorem thm_gda_complexity_avg_grad_sq_le_canonical {lam τ : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ0 θPrime0 : E) (K : ℕ) :
    (1 / (K : ℝ)) *
        (∑ k ∈ Finset.range K,
          gradSqIter lam τ (1 / smoothnessParamH lam τ ℓ ζ)
            (1 / (16 * condNum lam τ μ ℓ ζ ^ 2 * smoothnessParamH lam τ ℓ ζ))
            Ltilde gL θ0 θPrime0 k) ≤
      (64 * condNum lam τ μ ℓ ζ ^ 2 * smoothnessParamH lam τ ℓ ζ *
          suboptimalityGap lam τ Ltilde θ0 +
        8 * condNum lam τ μ ℓ ζ * smoothnessParamH lam τ ℓ ζ ^ 2 *
          trackingError lam τ Ltilde (θ0, θPrime0)) / (K : ℝ) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ k : ℕ, gradSqIter lam τ (1 / smoothnessParamH lam τ ℓ ζ)
        (1 / (16 * condNum lam τ μ ℓ ζ ^ 2 * smoothnessParamH lam τ ℓ ζ))
        Ltilde gL θ0 θPrime0 k = 0 := fun k ↦ by
      simp [gradSqIter_def, Subsingleton.elim _ (0 : E)]
    have hℓH : 0 ≤ smoothnessParamH lam τ ℓ ζ :=
      smoothnessParamH_nonneg hτ hlam0 fun i ↦ (hζ i).nonneg
    have hκ0 : 0 ≤ condNum lam τ μ ℓ ζ := div_nonneg hℓH (sub_pos.2 hlam).le
    have hgap0 : 0 ≤ suboptimalityGap lam τ Ltilde θ0 :=
      suboptimalityGap_nonneg (fun i ↦ (hζ i).continuous) hμ hτ hlam θ0
    have htr0 : trackingError lam τ Ltilde (θ0, θPrime0) = 0 := by
      simp [trackingError_def, Subsingleton.elim _ (0 : E)]
    simp only [hzero, Finset.sum_const_zero, mul_zero, htr0, add_zero]
    positivity
  have hκ : 1 ≤ condNum lam τ μ ℓ ζ :=
    one_le_condNum_of_isMuWeaklyConvex_of_isZetaSmooth hτ hlam hμ hζ
  have hℓH : 0 < smoothnessParamH lam τ ℓ ζ :=
    (sub_pos.2 hlam).trans_le ((one_le_div (sub_pos.2 hlam)).1 hκ)
  obtain ⟨hη0, hrew⟩ := canonical_step_pos_and_rew (Δv := suboptimalityGap lam τ Ltilde θ0) hκ hℓH
  have hbd := thm_gda_complexity_avg_grad_sq_le hτ hlam0 hlam hη0 le_rfl hμ hℓ hζ θ0 θPrime0 K
  rwa [hrew] at hbd

/-- Iteration complexity of Algorithm 1 (TTGDA) to obtain an `ε`-stationary point of
`vLambdaTau lam τ Ltilde`: whenever `0 < ε`, `0 < K`, and
`(64 κ^2 ℓ_h Δ_v + 8 κ ℓ_h^2 δ^0) / ε^2 ≤ K`, there exists an iteration `k ∈ Finset.range K` such
that `θ^k` is an `ε`-stationary point of `v_{λ,τ}`. -/
theorem thm_gda_complexity_exists_epsStationaryPoint {lam τ ε : ℝ} {μ ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam0 : 0 ≤ lam)
    (hlam : maxParam μ < lam)
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i))
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i))
    (hε : 0 < ε) (θ0 θPrime0 : E) {K : ℕ} (hK0 : 0 < K)
    (hK : (64 * condNum lam τ μ ℓ ζ ^ 2 * smoothnessParamH lam τ ℓ ζ *
        suboptimalityGap lam τ Ltilde θ0 +
      8 * condNum lam τ μ ℓ ζ * smoothnessParamH lam τ ℓ ζ ^ 2 *
        trackingError lam τ Ltilde (θ0, θPrime0)) / ε ^ 2 ≤ (K : ℝ)) :
    ∃ k ∈ Finset.range K,
      IsEpsStationaryPoint ε (vLambdaTau lam τ Ltilde)
        (ttgdaIter lam τ (1 / smoothnessParamH lam τ ℓ ζ)
          (1 / (16 * condNum lam τ μ ℓ ζ ^ 2 * smoothnessParamH lam τ ℓ ζ))
          Ltilde gL θ0 θPrime0 k).1 := by
  set ℓH : ℝ := smoothnessParamH lam τ ℓ ζ
  set κ : ℝ := condNum lam τ μ ℓ ζ
  set ηTheta : ℝ := 1 / (16 * κ ^ 2 * ℓH)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK0
  have hsum_le : (∑ k ∈ Finset.range K,
      gradSqIter lam τ (1 / ℓH) ηTheta Ltilde gL θ0 θPrime0 k) ≤ (K : ℝ) * ε ^ 2 := by
    have havg := thm_gda_complexity_avg_grad_sq_le_canonical hτ hlam0 hlam hμ hℓ hζ θ0 θPrime0 K
    have h1 : (64 * κ ^ 2 * ℓH * suboptimalityGap lam τ Ltilde θ0 +
        8 * κ * ℓH ^ 2 * trackingError lam τ Ltilde (θ0, θPrime0)) ≤ (K : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).1 hK
    have hmul := mul_le_mul_of_nonneg_right havg hKpos.le
    rw [one_div_mul_eq_div, div_mul_cancel₀ _ hKpos.ne', div_mul_cancel₀ _ hKpos.ne'] at hmul
    exact hmul.trans h1
  have hex : ∃ k ∈ Finset.range K,
      gradSqIter lam τ (1 / ℓH) ηTheta Ltilde gL θ0 θPrime0 k ≤ ε ^ 2 := by
    by_contra! hgt
    have hlt : (∑ _k ∈ Finset.range K, ε ^ 2) <
        ∑ k ∈ Finset.range K, gradSqIter lam τ (1 / ℓH) ηTheta Ltilde gL θ0 θPrime0 k :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hK0.ne') hgt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨k, hk, hgk⟩ := hex
  refine ⟨k, hk, ?_⟩
  set θk : E := (ttgdaIter lam τ (1 / ℓH) ηTheta Ltilde gL θ0 θPrime0 k).1
  rw [isEpsStationaryPoint_iff_of_hasGradientAt
    (hasGradientAt_vLambdaTau hτ hlam0 hlam hμ hℓ hζ θk)]
  refine ⟨hε.le, ?_⟩
  rw [gradSqIter_def] at hgk
  nlinarith [norm_nonneg (gradVLambdaTau lam τ Ltilde gL θk)]

end TtgdaComplexity
end Theorem3Complexity

/-! ### Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- Two-dimensional parameter carrier `EuclideanSpace ℝ (Fin 2)` for the joint non-vacuity
benchmark. -/
abbrev BenchmarkSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Orthonormal task direction vectors `v_0 = e_0` and `v_1 = e_1` in `BenchmarkSpace`. -/
noncomputable def benchmarkDir (i : Fin 2) : BenchmarkSpace :=
  EuclideanSpace.single i (1 : ℝ)

/-- Transformed smooth competing task losses `Ltilde_i(θ) = sin ⟪v_i, θ⟫` on
`BenchmarkSpace`. -/
noncomputable def benchmarkLtilde (i : Fin 2) (θ : BenchmarkSpace) : ℝ :=
  Real.sin ⟪benchmarkDir i, θ⟫

/-- Analytical gradient field `gL_i(θ) = cos ⟪v_i, θ⟫ • v_i` of `benchmarkLtilde i`. -/
noncomputable def benchmarkGradLtilde (i : Fin 2) (θ : BenchmarkSpace) : BenchmarkSpace :=
  Real.cos ⟪benchmarkDir i, θ⟫ • benchmarkDir i

/-- Strictly positive original task losses `L_i(θ) = exp(sin ⟪v_i, θ⟫)` on `BenchmarkSpace`. -/
noncomputable def benchmarkLoss (i : Fin 2) (θ : BenchmarkSpace) : ℝ :=
  Real.exp (benchmarkLtilde i θ)

/-- Uniform unit regularity parameter vector `(1, 1)` for `μ`, `ℓ`, and `ζ` on `Fin 2`. -/
def benchmarkUnitParam : Fin 2 → ℝ := fun _ ↦ 1

private lemma norm_benchmarkDir (i : Fin 2) : ‖benchmarkDir i‖ = 1 := by
  simp [benchmarkDir]

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ Real.differentiableAt_sin)
    (fun t _ ↦ by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
    (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
  exact h

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ Real.differentiableAt_cos)
    (fun t _ ↦ by
      rw [Real.deriv_cos, norm_neg, Real.norm_eq_abs]
      exact Real.abs_sin_le_one t)
    (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
  exact h

/-- Applying the logarithmic transformation `Real.log` to `benchmarkLoss` recovers
`benchmarkLtilde`. -/
@[simp, grind =] theorem transformedLoss_log_benchmarkLoss :
    transformedLoss Real.log benchmarkLoss = benchmarkLtilde := by
  ext i θ; simp [benchmarkLoss]

/-- Every task loss `benchmarkLoss i θ` is bounded below by `exp (-1) > 0`. -/
theorem exp_neg_one_le_benchmarkLoss (i : Fin 2) (θ : BenchmarkSpace) :
    Real.exp (-1) ≤ benchmarkLoss i θ :=
  Real.exp_le_exp.2 (Real.neg_one_le_sin _)

/-- Every task loss `benchmarkLoss i θ` is strictly positive. -/
theorem benchmarkLoss_pos (i : Fin 2) (θ : BenchmarkSpace) :
    0 < benchmarkLoss i θ :=
  Real.exp_pos _

/-- Each `benchmarkLtilde i` is `1`-Lipschitz on `BenchmarkSpace`. -/
theorem isEllLipschitz_benchmarkLtilde (i : Fin 2) :
    IsEllLipschitz (benchmarkUnitParam i) (benchmarkLtilde i) := by
  refine ⟨zero_le_one, fun θ₁ θ₂ ↦ ?_⟩
  simp only [benchmarkUnitParam, one_mul, benchmarkLtilde]
  refine (abs_sin_sub_sin_le _ _).trans ?_
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm (benchmarkDir i) (θ₁ - θ₂)).trans ?_
  rw [norm_benchmarkDir, one_mul]

/-- Each `benchmarkLtilde i` is `1`-smooth with gradient `benchmarkGradLtilde i`. -/
theorem isZetaSmooth_benchmarkLtilde (i : Fin 2) :
    IsZetaSmooth (benchmarkUnitParam i) (benchmarkLtilde i) (benchmarkGradLtilde i) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x : BenchmarkSpace ↦ ⟪benchmarkDir i, x⟫)
        (innerSL ℝ (benchmarkDir i)) θ :=
      (innerSL ℝ (benchmarkDir i)).hasFDerivAt
    have hcomp : HasFDerivAt (benchmarkLtilde i)
        (Real.cos ⟪benchmarkDir i, θ⟫ • innerSL ℝ (benchmarkDir i)) θ :=
      HasDerivAt.comp_hasFDerivAt θ (Real.hasDerivAt_sin ⟪benchmarkDir i, θ⟫) hlin
    have hderiv : Real.cos ⟪benchmarkDir i, θ⟫ • innerSL ℝ (benchmarkDir i) =
        innerSL ℝ (benchmarkGradLtilde i θ) := by
      ext v
      simp [benchmarkGradLtilde]
    rwa [hderiv] at hcomp
  · simp only [benchmarkUnitParam, one_mul, benchmarkGradLtilde, ← sub_smul, norm_smul,
      Real.norm_eq_abs, norm_benchmarkDir, mul_one]
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm (benchmarkDir i) (θ₁ - θ₂)).trans ?_
    rw [norm_benchmarkDir, one_mul]

/-- Each `benchmarkLtilde i` is `1`-weakly convex on `BenchmarkSpace`. -/
theorem isMuWeaklyConvex_benchmarkLtilde (i : Fin 2) :
    IsMuWeaklyConvex (benchmarkUnitParam i) (benchmarkLtilde i) :=
  (isZetaSmooth_benchmarkLtilde i).isMuWeaklyConvex

@[simp] theorem maxParam_benchmarkUnitParam : maxParam benchmarkUnitParam = 1 := by
  rw [maxParam_def]
  exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)

theorem smoothnessParamH_benchmark :
    smoothnessParamH 2 1 benchmarkUnitParam benchmarkUnitParam = 4 := by
  rw [smoothnessParamH_def, maxParam_benchmarkUnitParam]; norm_num

@[simp] theorem condNum_benchmark :
    condNum 2 1 benchmarkUnitParam benchmarkUnitParam benchmarkUnitParam = 4 := by
  rw [condNum_def, smoothnessParamH_benchmark, maxParam_benchmarkUnitParam]; norm_num

/-- **Joint intended-domain non-vacuity theorem**: the two-task, two-dimensional multi-task
benchmark `(benchmarkLoss, benchmarkLtilde, Real.log)` on `EuclideanSpace ℝ (Fin 2)` with
`τ = 1`, `λ = 2`, and `μ_i = ℓ_i = ζ_i = 1` simultaneously satisfies:
1. Distinct positive lower-bounded task losses and merit function validity of `uBar Real.log`;
2. Scale-invariance of `uBar Real.log` and logarithmic characterization on `BenchmarkSpace`;
3. Weak convexity, Lipschitz continuity, smoothness, log-sum-exp weak convexity and smoothness,
   unique inner minimizer existence, and block saddle smoothness with `ℓ_h = 4` and `κ = 4 ≥ 1`;
4. Danskin envelope `(1 + κ) ℓ_h`-smoothness of `v_{2, 1}`, one-step TTGDA tracking contraction
   and outer value descent, and finite-time convergence to an `ε`-stationary point of
   `v_{2, 1}`. -/
theorem intended_domain_nonvacuity :
    benchmarkLoss 0 ≠ benchmarkLoss 1 ∧
    IsMeritFunction benchmarkLoss (uBar Real.log benchmarkLoss) ∧
    IsScaleInvariantMethod (uBar (ι := Fin 2) (E := BenchmarkSpace) Real.log) ∧
    (∀ i : Fin 2, IsMuWeaklyConvex (benchmarkUnitParam i) (benchmarkLtilde i)) ∧
    (∀ i : Fin 2, IsEllLipschitz (benchmarkUnitParam i) (benchmarkLtilde i)) ∧
    (∀ i : Fin 2,
      IsZetaSmooth (benchmarkUnitParam i) (benchmarkLtilde i) (benchmarkGradLtilde i)) ∧
    maxParam benchmarkUnitParam < (2 : ℝ) ∧
    1 ≤ condNum 2 1 benchmarkUnitParam benchmarkUnitParam benchmarkUnitParam ∧
    (∀ θ : BenchmarkSpace,
      ∃! θStar : BenchmarkSpace, IsMinOn (hLambdaTau 2 1 benchmarkLtilde θ) Set.univ θStar) ∧
    IsZetaSmooth (20 : ℝ) (vLambdaTau 2 1 benchmarkLtilde)
      (gradVLambdaTau 2 1 benchmarkLtilde benchmarkGradLtilde) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (θ0 θPrime0 : BenchmarkSpace) (K : ℕ), 0 < K →
      (4096 * suboptimalityGap 2 1 benchmarkLtilde θ0 +
        512 * trackingError 2 1 benchmarkLtilde (θ0, θPrime0)) / ε ^ 2 ≤ (K : ℝ) →
      ∃ k ∈ Finset.range K,
        IsEpsStationaryPoint ε (vLambdaTau 2 1 benchmarkLtilde)
          (ttgdaIter 2 1 (1 / 4) (1 / 1024)
            benchmarkLtilde benchmarkGradLtilde θ0 θPrime0 k).1 := by
  have hlam : maxParam benchmarkUnitParam < (2 : ℝ) := by
    rw [maxParam_benchmarkUnitParam]; norm_num
  have hκ : 1 ≤ condNum 2 1 benchmarkUnitParam benchmarkUnitParam benchmarkUnitParam := by
    rw [condNum_benchmark]; norm_num
  refine ⟨?_, ?_, ?_, isMuWeaklyConvex_benchmarkLtilde, isEllLipschitz_benchmarkLtilde,
    isZetaSmooth_benchmarkLtilde, hlam, hκ, ?_, ?_, ?_⟩
  · intro h
    have hval := congrFun h (benchmarkDir 0)
    have h0 : ⟪benchmarkDir 0, benchmarkDir 0⟫ = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, norm_benchmarkDir, one_pow]
    have h1 : ⟪benchmarkDir 1, benchmarkDir 0⟫ = (0 : ℝ) := by
      simp [benchmarkDir, EuclideanSpace.inner_single_left]
    simp only [benchmarkLoss, benchmarkLtilde, h0, h1, Real.sin_zero, Real.exp_zero] at hval
    have hsin1 : (0 : ℝ) < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith [Real.one_lt_exp_iff.2 hsin1]
  · exact isMeritFunction_uBar_of_pos Real.strictMonoOn_log benchmarkLoss_pos
      ⟨0, Real.exp (-1), Real.exp_pos (-1), exp_neg_one_le_benchmarkLoss 0⟩
  · exact isScaleInvariantMethod_uBar_of_eq_log 1 0 (fun x _ ↦ by ring)
  · intro θ
    exact existsUnique_isMinOn_hLambdaTau_of_finiteDimensional
      isMuWeaklyConvex_benchmarkLtilde zero_lt_one hlam θ
  · have hsm := isZetaSmooth_vLambdaTau (lam := 2) (τ := 1)
      zero_lt_one (by norm_num) hlam
      isMuWeaklyConvex_benchmarkLtilde isEllLipschitz_benchmarkLtilde isZetaSmooth_benchmarkLtilde
    rwa [condNum_benchmark, smoothnessParamH_benchmark,
      show ((1 : ℝ) + 4) * 4 = 20 by norm_num] at hsm
  · intro ε hε θ0 θPrime0 K hK0 hK
    have hex := thm_gda_complexity_exists_epsStationaryPoint (lam := 2) (τ := 1)
      zero_lt_one (by norm_num) hlam
      isMuWeaklyConvex_benchmarkLtilde isEllLipschitz_benchmarkLtilde isZetaSmooth_benchmarkLtilde
      hε θ0 θPrime0 hK0
    have h1 : (1 : ℝ) / smoothnessParamH 2 1 benchmarkUnitParam benchmarkUnitParam = 1 / 4 := by
      rw [smoothnessParamH_benchmark]
    have h2 : (1 : ℝ) / (16 * condNum 2 1 benchmarkUnitParam benchmarkUnitParam
        benchmarkUnitParam ^ 2 *
        smoothnessParamH 2 1 benchmarkUnitParam benchmarkUnitParam) = 1 / 1024 := by
      rw [condNum_benchmark, smoothnessParamH_benchmark]; norm_num
    have h3 : 64 * condNum 2 1 benchmarkUnitParam benchmarkUnitParam benchmarkUnitParam ^ 2 *
        smoothnessParamH 2 1 benchmarkUnitParam benchmarkUnitParam = 4096 := by
      rw [condNum_benchmark, smoothnessParamH_benchmark]; norm_num
    have h4 : 8 * condNum 2 1 benchmarkUnitParam benchmarkUnitParam benchmarkUnitParam *
        smoothnessParamH 2 1 benchmarkUnitParam benchmarkUnitParam ^ 2 = 512 := by
      rw [condNum_benchmark, smoothnessParamH_benchmark]; norm_num
    rw [h1, h2, h3, h4] at hex
    exact hex hK

end NonVacuityWitness

end Papers.arxiv_2609_12599

end
