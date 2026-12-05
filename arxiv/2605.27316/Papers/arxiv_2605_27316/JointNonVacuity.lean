module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.FinalIterateWitness

import Papers.arxiv_2605_27316.InvarianceExistence

/-!
# Joint Non-Vacuity Witness Across Sections 3–4

This module constructs a single concrete nondegenerate 1D optimization problem (`S = [-2, 2] ⊂ ℝ¹`,
`f(x) = 4 - x²`, `p = N(0, 1)`, `g(θ, y) = exp(θ y)`, `σ = 1`, `M = 3`, `δ = 1`) together with
genuine Markov optimization trajectories `promotTrajMeasure` simultaneously satisfying all repaired
standing hypotheses and conclusions of `\label{thm:existence-general}`, `\label{thm:invariance}`,
`\label{lem:lip_grad_GNs}`, `\label{lem:mc_second_moment}`, `\label{thm:onestep-promot}`,
`\label{cor:pgs-epgs-conv}`, `\label{cor:dimwise-rate}`, `\label{lem:loo-unbiased}`,
`\label{lem:loo-second-moment}`, `\label{thm:loo-simplified}`, and
`\label{cor:final-LOO-complexity}` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».joint_nonvacuity_promot_witness`: joint non-vacuity witness across
  Sections 3–4 of `arXiv:2605.27316v1`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{thm:invariance}`, `\label{thm:existence-general}`,
  `\label{lem:lip_grad_GNs}`, `\label{lem:mc_second_moment}`, `\label{thm:onestep-promot}`,
  `\label{cor:pgs-epgs-conv}`, `\label{cor:dimwise-rate}`, `\label{lem:loo-unbiased}`,
  `\label{lem:loo-second-moment}`, `\label{thm:loo-simplified}`,
  `\label{cor:final-LOO-complexity}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section JointNonVacuityWitness

/-- Joint non-vacuity witness on a genuine nondegenerate domain (`S = [-2, 2] ⊂ ℝ¹`,
`f(x) = 4 - x²`, `p = N(0, 1)`, `g(θ, y) = exp(θ y)`, `σ = 1`, `M = 3`, `δ = 1`) and genuine
Markov trajectories `promotTrajMeasure` simultaneously satisfying all standing hypotheses and
conclusions of `\label{thm:existence-general}`, `\label{thm:invariance}`,
`\label{lem:lip_grad_GNs}`, `\label{lem:mc_second_moment}`, `\label{thm:onestep-promot}`,
`\label{cor:pgs-epgs-conv}`, `\label{cor:dimwise-rate}`, `\label{lem:loo-unbiased}`,
`\label{lem:loo-second-moment}`, `\label{thm:loo-simplified}`, and
`\label{cor:final-LOO-complexity}` under standard Lean axioms. -/
theorem joint_nonvacuity_promot_witness :
    let d : ℕ := 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := lInfCube 0 2
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 4 - (x 0) ^ 2
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let g : ℝ → ℝ → ℝ := expTransform
    let σ : ℝ := 1
    let σVec : Fin 1 → ℝ := fun _ ↦ 1
    let M : ℝ := 3
    let δ : ℝ := 1
    let γ : ℝ := 1 / 4
    let ε : ℝ := 1
    ∃ (θ C : ℝ) (B T : ℕ)
      (Ω_mc : Type) (_ : MeasurableSpace Ω_mc) (P_mc : Measure Ω_mc) (_ : IsProbabilityMeasure P_mc)
      (μ_mc : ℕ → Ω_mc → EuclideanSpace ℝ (Fin 1))
      (X_mc : ℕ → Ω_mc → (Fin B → EuclideanSpace ℝ (Fin 1)))
      (Ω_loo : Type) (_ : MeasurableSpace Ω_loo) (P_loo : Measure Ω_loo)
      (_ : IsProbabilityMeasure P_loo)
      (μ_loo : ℕ → Ω_loo → EuclideanSpace ℝ (Fin 1))
      (X_loo : ℕ → Ω_loo → (Fin B → EuclideanSpace ℝ (Fin 1))),
      0 < θ ∧ 0 < C ∧ 2 ≤ B ∧ 1 ≤ T ∧
      (2 * looSimplifiedConst d p 1 σVec / C) ^ (4 : ℕ) ≤ (B : ℝ) ∧
      (polyStepConst γ * (d : ℝ) *
        (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 *
          (g θ (f xStar)) ^ 3) / (σ ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) ∧
      (polyStepConst γ * scaleSumSq d σVec *
        (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 *
          (g θ (f xStar)) ^ 3) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) ∧
      (polyStepConst γ * scaleSumSq d σVec *
        (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 *
          (g θ (f xStar)) ^ 3 * (1 - C / 2)) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) ∧
      ((∀ t : ℕ, Measurable (μ_mc t)) ∧ (∀ t : ℕ, Measurable (X_mc t)) ∧
        (∀ t : ℕ, ∀ ω : Ω_mc, μ_mc (t + 1) ω = μ_mc t ω +
          ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σVec)⁻¹) •
            mcScoreEstimator d B S f p g θ σVec (μ_mc t ω) (X_mc t ω)) ∧
        (∀ t : ℕ, P_mc.map (fun ω ↦ (μ_mc t ω, X_mc t ω)) =
          (P_mc.map (μ_mc t)) ⊗ₘ batchKernel d B p σVec)) ∧
      ((∀ t : ℕ, Measurable (μ_loo t)) ∧ (∀ t : ℕ, Measurable (X_loo t)) ∧
        (∀ t : ℕ, ∀ ω : Ω_loo, μ_loo (t + 1) ω = μ_loo t ω +
          ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σVec)⁻¹) •
            looScoreEstimator d B S f p g θ σVec (μ_loo t ω)
              (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) (X_loo t ω)) ∧
        (∀ t : ℕ, P_loo.map (fun ω ↦ (μ_loo t ω, X_loo t ω)) =
          (P_loo.map (μ_loo t)) ⊗ₘ batchKernel d B p σVec)) ∧
      (IsCompact S ∧ ContinuousOn f S ∧ IsUniqueGlobalMaxOn S f xStar ∧ 0 < f xStar ∧
        IsFisherRegularKernel p 1 gaussianK ∧ IsSymmUnimodalKernel p ∧
        IsStrictPosDecreasingKernel p ∧ IsMonotoneTransform g ∧ IsNonnegTransform g ∧
        IsAmplifyingOn g (Ioi 0) ∧ lInfCube xStar δ ⊆ S) ∧
      (∃ μStar : EuclideanSpace ℝ (Fin 1), IsMaxOn (isoSmoothedObj d S f p g θ σ) univ μStar) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 1), (∀ k : Fin 1, |μ k| < M) →
        (∀ i : Fin 1, (μ i < xStar i - δ → 0 < isoSmoothedGrad d S f p g θ σ μ i) ∧
          (xStar i + δ < μ i → isoSmoothedGrad d S f p g θ σ μ i < 0)) ∧
        (isoSmoothedGrad d S f p g θ σ μ = 0 → μ ∈ lInfCube xStar δ) ∧
        (IsLocalMax (isoSmoothedObj d S f p g θ σ) μ → μ ∈ lInfCube xStar δ)) ∧
      TauCeti.HasLipschitzGrad (g θ (f xStar) * (d : ℝ) * max gaussianK 1 / σ ^ 2)
        (isoSmoothedObj d S f p g θ σ) (isoSmoothedGrad d S f p g θ σ) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 1),
        ∫ X, ‖mcScoreEstimator d B S f p g θ σVec μ X‖ ^ 2 ∂(batchMeasure d B p μ σVec) ≤
          (d : ℝ) * 1 * (g θ (f xStar)) ^ 2 / σ ^ 2) ∧
      (∑ t ∈ Finset.range T, ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σVec)⁻¹) *
          ∫ ω, ‖isoSmoothedGrad d S f p g θ σ (μ_mc t ω)‖ ^ 2 ∂P_mc ≤
        g θ (f xStar) - ∫ ω, isoSmoothedObj d S f p g θ σ (μ_mc 0 ω) ∂P_mc +
          ((g θ (f xStar) * (d : ℝ) * max gaussianK 1 / σ ^ 2) *
            ((d : ℝ) * 1 / (2 * σ ^ 2) * (g θ (f xStar)) ^ 2)) *
            ∑ t ∈ Finset.range T,
              ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σVec)⁻¹) ^ 2) ∧
      (∃ t < T, ∫ ω, ‖isoSmoothedGrad d S f p g θ σ (μ_mc t ω)‖ ^ 2 ∂P_mc < ε) ∧
      (∃ t < T, ∫ ω, ‖smoothedGrad d S f p g θ σVec (μ_mc t ω)‖ ^ 2 ∂P_mc < ε) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 1),
        ∫ X, looScoreEstimator d B S f p g θ σVec μ (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) X
          ∂(batchMeasure d B p μ σVec) = smoothedGrad d S f p g θ σVec μ) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 1),
        ∫ X, ‖looScoreEstimator d B S f p g θ σVec μ
            (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) X‖ ^ 2 ∂(batchMeasure d B p μ σVec) ≤
          ((1 - R2Alignment d S f p g θ σVec μ) +
              looSimplifiedConst d p 1 σVec * (B : ℝ) ^ (-(1 / 4 : ℝ))) *
            (g θ (f xStar)) ^ 2 * 1 * scaleSumSq d σVec) ∧
      (∀ t < T, C ≤ ∫ ω, R2Alignment d S f p g θ σVec (μ_loo t ω) ∂P_loo) ∧
      (∀ t < T,
        ∫ ω, ∫ X, ‖looScoreEstimator d B S f p g θ σVec (μ_loo t ω)
            (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) X‖ ^ 2
            ∂(batchMeasure d B p (μ_loo t ω) σVec) ∂P_loo ≤
          (1 - C / 2) * (g θ (f xStar)) ^ 2 * 1 * scaleSumSq d σVec) ∧
      (∃ t < T, ∫ ω, ‖smoothedGrad d S f p g θ σVec (μ_loo t ω)‖ ^ 2 ∂P_loo < ε) := by
  intro d S xStar f p g σ σVec M δ γ ε
  obtain ⟨hS, hf, hmax, hf0⟩ := quad1d_standing_hyps (r := 2) (c := 4) (by norm_num) (by norm_num)
  have hamp : IsAmplifyingOn g (Ioi 0) := by
    rw [isAmplifyingOn_iff]
    exact fun a _ b _ hba ↦ (isAmplifyingOn_iff.mp isAmplifyingOn_expTransform) a
      (mem_univ a) b (mem_univ b) hba
  have hcube : lInfCube xStar δ ⊆ S := fun x hx ↦
    mem_lInfCube_iff.mpr fun i ↦ (mem_lInfCube_iff.mp hx i).trans (by norm_num [δ])
  obtain ⟨θ₁, hθ₁_pos, hinv⟩ := thm_invariance hS hf hmax hf0 isFisherRegularKernel_gaussian
    isSymmUnimodalKernel_gaussian isStrictPosDecreasingKernel_gaussian
    isMonotoneTransform_expTransform isNonnegTransform_expTransform hamp zero_lt_one
    (by norm_num : (0 : ℝ) < M) zero_lt_one hcube
  set θ : ℝ := θ₁ + 1
  have hθ_pos : 0 < θ := by linarith
  have hθ_gt1 : θ₁ < θ := by linarith
  have hb := g_bounds_of_globalMax hmax.isGlobalMaxOn isMonotoneTransform_expTransform
    isNonnegTransform_expTransform hθ_pos
  have hg_mono :=
    ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ_pos).monotone
  set gStar : ℝ := g θ (f xStar)
  have hgStar_pos : 0 < gStar := by simp [gStar, g, expTransform_apply, Real.exp_pos]
  obtain ⟨c₀, hc₀_pos, hc₀_le1, hR2_ball⟩ :=
    r2Alignment_quad1d_ge_on_ball (r := 2) (c := 4) (R₀ := 1) (by norm_num) hθ_pos zero_le_one
  set C : ℝ := c₀ / 2
  have hC_pos : 0 < C := by positivity
  set T : ℕ := Nat.ceil ((polyStepConst γ * (d : ℝ) *
    (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) /
      (σ ^ 2 * ε)) ^ (2 / (1 - 2 * γ))) + 1
  have hT1 : 1 ≤ T := Nat.succ_le_succ (Nat.zero_le _)
  have hT_gt : (polyStepConst γ * (d : ℝ) *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) /
        (σ ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) := by
    have h1 := Nat.le_ceil ((polyStepConst γ * (d : ℝ) *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) /
        (σ ^ 2 * ε)) ^ (2 / (1 - 2 * γ)))
    push_cast [T]
    linarith
  have hS2 : scaleSumSq d σVec = 1 := by
    dsimp only [d, σVec]; exact scaleSumSq_finOne_one
  have hT_dim : (polyStepConst γ * scaleSumSq d σVec *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) / ε) ^
        (2 / (1 - 2 * γ)) < (T : ℝ) := by
    simpa only [d, σ, Nat.cast_one, one_pow, one_mul, mul_one, hS2] using hT_gt
  have hT_loo : (polyStepConst γ * scaleSumSq d σVec *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 * (1 - C / 2)) /
        ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) := by
    have hmax_pos : 0 < max gaussianK 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hpoly_pos : 0 < polyStepConst γ := polyStepConst_pos (by dsimp [γ]; norm_num)
    have hC_le1 : C ≤ 1 := by dsimp [C]; linarith
    have hle_base : polyStepConst γ * scaleSumSq d σVec *
          (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 *
            (1 - C / 2)) / ε ≤
        polyStepConst γ * scaleSumSq d σVec *
          (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) / ε := by
      rw [hS2, mul_one]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hpoly_pos.le) (by norm_num)
      have hterm : (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 * (1 - C / 2) ≤
          (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (by linarith : 1 - C / 2 ≤ 1) (by dsimp [γ]; positivity)
      linarith [hterm]
    have hle_pow := Real.rpow_le_rpow
      (div_nonneg (mul_nonneg (mul_nonneg hpoly_pos.le (scaleSumSq_nonneg d σVec))
        (add_nonneg hgStar_pos.le (mul_nonneg (by dsimp [γ]; positivity)
          (by linarith : 0 ≤ 1 - C / 2)))) zero_le_one)
      hle_base (by dsimp [γ]; norm_num : 0 ≤ 2 / (1 - 2 * γ))
    exact hle_pow.trans_lt hT_dim
  have hLip_iso := lem_lip_grad_GNs hS hf hmax.isGlobalMaxOn isFisherRegularKernel_gaussian
    isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ_pos zero_lt_one
  have hLip_aniso := lem_lip_grad_aniso hS hf hmax.isGlobalMaxOn isFisherRegularKernel_gaussian
    isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ_pos
    (fun _ ↦ zero_lt_one)
  set L : ℝ := gStar * max gaussianK 1 * scaleSumSq d σVec
  let η : ℕ → ℝ := fun t ↦ (t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σVec)⁻¹
  have hη_nn : ∀ t : ℕ, 0 ≤ η t := fun t ↦ by
    dsimp [η]; rw [hS2, inv_one, mul_one]
    exact Real.rpow_nonneg (by positivity) _
  set A_T : ℝ := trajMseFactor η L T
  have hA_nn : 0 ≤ A_T := trajMseFactor_nonneg η L T
  set c_loo : ℝ := looSimplifiedConst d p 1 σVec
  have hc_loo_pos : 0 < c_loo :=
    looSimplifiedConst_pos le_rfl (fun z ↦ gaussianPDFReal_nonneg 0 1 z) zero_lt_one
      (fun _ ↦ zero_lt_one)
  set K_est : ℝ := (2 + 2 * c_loo) * (gStar ^ 2 * 1 * scaleSumSq d σVec)
  have hK_est_pos : 0 < K_est := by
    dsimp only [K_est]
    rw [hS2, mul_one]
    exact mul_pos (by linarith) (mul_pos (sq_pos_of_pos hgStar_pos) zero_lt_one)
  set B : ℕ := Nat.ceil (max 2 (max ((2 * c_loo / C) ^ (4 : ℕ))
    ((2 * A_T * K_est) ^ 4)))
  have hB2 : 2 ≤ B := by exact_mod_cast (le_max_left (2 : ℝ) _).trans (Nat.le_ceil _)
  have hB_loo : (2 * c_loo / C) ^ (4 : ℕ) ≤ (B : ℝ) :=
    (le_max_left _ _).trans ((le_max_right 2 _).trans (Nat.le_ceil _))
  have hB_mse : (2 * A_T * K_est) ^ 4 ≤ (B : ℝ) :=
    (le_max_right _ _).trans ((le_max_right 2 _).trans (Nat.le_ceil _))
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hV_half : A_T * (K_est * (B : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 1 / 2 := by
    have hpow := Real.rpow_le_rpow
      (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two hA_nn) hK_est_pos.le) 4)
      hB_mse (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 * A_T * K_est) 4,
      ← Real.rpow_mul (mul_nonneg (mul_nonneg zero_le_two hA_nn) hK_est_pos.le),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have hinv_pos : 0 < (B : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hB_pos _
    rw [Real.rpow_neg hB_pos.le, ← mul_assoc, mul_inv_le_iff₀ hinv_pos]
    linarith
  have hdet0 : ∀ t : ℕ, detTraj S f p g θ σVec 0 η t = 0 := fun t ↦ by
    induction t with
    | zero => exact detTraj_zero ..
    | succ t ih =>
      rw [detTraj_succ, ih]
      have hgrad0 : smoothedGrad d S f p g θ σVec 0 = 0 := by
        dsimp only [d, S, f, p, g, σVec]
        rw [← isoSmoothedGrad_def]
        exact isoSmoothedGrad_quad1d_zero (r := 2) (c := 4) (by norm_num) hθ_pos
      rw [hgrad0, smul_zero, add_zero]
  let est_mc := mcScoreEstimator d B S f p g θ σVec
  have hest_mc_m : Measurable (fun q : EuclideanSpace ℝ (Fin 1) ×
      (Fin B → EuclideanSpace ℝ (Fin 1)) ↦ est_mc q.1 q.2) :=
    measurable_mcScoreEstimator hS hf isFisherRegularKernel_gaussian hg_mono
  let Ω_mc := ℕ → (Fin B → EuclideanSpace ℝ (Fin 1))
  let P_mc := promotTrajMeasure p σVec 0 η est_mc hest_mc_m isFisherRegularKernel_gaussian
    (fun _ ↦ zero_lt_one)
  have hP_mc_prob : IsProbabilityMeasure P_mc :=
    isProbabilityMeasure_promotTrajMeasure isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
      0 η est_mc hest_mc_m
  let μ_mc : ℕ → Ω_mc → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ trajSeqFromBatches (0 : EuclideanSpace ℝ (Fin 1)) η est_mc ω t
  let X_mc : ℕ → Ω_mc → (Fin B → EuclideanSpace ℝ (Fin 1)) := fun t ω ↦ ω (t + 1)
  have hμ_mc_m : ∀ t, Measurable (μ_mc t) := fun t ↦
    measurable_trajSeqFromBatches 0 η est_mc hest_mc_m t
  have hX_mc_m : ∀ t, Measurable (X_mc t) := fun t ↦ measurable_pi_apply (t + 1)
  have hupd_mc : ∀ t ω, μ_mc (t + 1) ω = μ_mc t ω + η t • est_mc (μ_mc t ω) (X_mc t ω) :=
    fun t ω ↦ trajSeqFromBatches_succ 0 η est_mc ω t
  have hcond_mc : ∀ t, P_mc.map (fun ω ↦ (μ_mc t ω, X_mc t ω)) =
      (P_mc.map (μ_mc t)) ⊗ₘ batchKernel d B p σVec :=
    fun t ↦ promotTrajMeasure_cond isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
      0 η est_mc hest_mc_m t
  let lam : ℝ := ((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
  have hs0 : (0 : ℝ) < (B - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs0 _
  let est_loo := fun μ X ↦ looScoreEstimator d B S f p g θ σVec μ lam X
  have hest_loo_m : Measurable (fun q : EuclideanSpace ℝ (Fin 1) ×
      (Fin B → EuclideanSpace ℝ (Fin 1)) ↦ est_loo q.1 q.2) :=
    measurable_looScoreEstimator hS hf isFisherRegularKernel_gaussian hg_mono
  let Ω_loo := ℕ → (Fin B → EuclideanSpace ℝ (Fin 1))
  let P_loo := promotTrajMeasure p σVec 0 η est_loo hest_loo_m isFisherRegularKernel_gaussian
    (fun _ ↦ zero_lt_one)
  have hP_loo_prob : IsProbabilityMeasure P_loo :=
    isProbabilityMeasure_promotTrajMeasure isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
      0 η est_loo hest_loo_m
  let μ_loo : ℕ → Ω_loo → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ trajSeqFromBatches (0 : EuclideanSpace ℝ (Fin 1)) η est_loo ω t
  let X_loo : ℕ → Ω_loo → (Fin B → EuclideanSpace ℝ (Fin 1)) := fun t ω ↦ ω (t + 1)
  have hμ_loo_m : ∀ t, Measurable (μ_loo t) := fun t ↦
    measurable_trajSeqFromBatches 0 η est_loo hest_loo_m t
  have hX_loo_m : ∀ t, Measurable (X_loo t) := fun t ↦ measurable_pi_apply (t + 1)
  have hupd_loo : ∀ t ω, μ_loo (t + 1) ω = μ_loo t ω + η t • est_loo (μ_loo t ω) (X_loo t ω) :=
    fun t ω ↦ trajSeqFromBatches_succ 0 η est_loo ω t
  have hcond_loo : ∀ t, P_loo.map (fun ω ↦ (μ_loo t ω, X_loo t ω)) =
      (P_loo.map (μ_loo t)) ⊗ₘ batchKernel d B p σVec :=
    fun t ↦ promotTrajMeasure_cond isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
      0 η est_loo hest_loo_m t
  have hR2_loo : ∀ t < T, C ≤ ∫ ω, R2Alignment d S f p g θ σVec (μ_loo t ω) ∂P_loo :=
    fun t ht ↦ by
      have hmse := traj_mse_bound isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one) hLip_aniso
        est_loo hest_loo_m
        (fun μ ↦ (lem_loo_unbiased hB2 hS hf isFisherRegularKernel_gaussian
          isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ_pos
          (fun _ ↦ zero_lt_one) μ hlam).2)
        (fun μ ↦ loo_centered_var_rpow_le hB2 (by norm_num) (by norm_num) hθ_pos μ)
        P_loo μ_loo X_loo 0 (fun ω ↦ trajSeqFromBatches_zero 0 η est_loo ω)
        hμ_loo_m hX_loo_m η hupd_loo hcond_loo t
      have hmse_half : ∫ ω, ‖μ_loo t ω - detTraj S f p g θ σVec 0 η t‖ ^ 2 ∂P_loo ≤ 1 / 2 := by
        refine hmse.2.trans ?_
        have hmono_A := trajMseFactor_mono η hLip_aniso.nonneg ht.le
        exact (mul_le_mul_of_nonneg_right hmono_A (mul_nonneg hK_est_pos.le
          (Real.rpow_nonneg hB_pos.le _))).trans hV_half
      have hDet_bd : ‖detTraj S f p g θ σVec 0 η t‖ ≤ 1 - 1 := by
        rw [hdet0 t, norm_zero, sub_self]
      exact integral_r2Alignment_ge_of_mse le_rfl hS hf isFisherRegularKernel_gaussian
        hg_mono hb.1 hb.2 integrable_gaussian_score_pow_four (fun _ ↦ zero_lt_one) hc₀_pos.le
        hR2_ball P_loo (μ_loo t) (hμ_loo_m t) hDet_bd hmse.1 hmse_half
  have hloo_simp := thm_loo_simplified le_rfl hB2 hS hf hmax.isGlobalMaxOn
    isFisherRegularKernel_gaussian integrable_gaussian_score_pow_four
    isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ_pos (fun _ ↦ zero_lt_one)
  have hdim_rate : ∃ t < T, ∫ ω, ‖smoothedGrad d S f p g θ σVec (μ_mc t ω)‖ ^ 2 ∂P_mc < ε :=
    cor_dimwise_rate (B := B) le_rfl (by omega) hS hf hmax.isGlobalMaxOn
      isFisherRegularKernel_gaussian isMonotoneTransform_expTransform
      isNonnegTransform_expTransform hθ_pos (fun _ ↦ zero_lt_one) (by norm_num : (0 : ℝ) < γ)
      (by norm_num : γ < 1 / 2) zero_lt_one P_mc μ_mc X_mc hμ_mc_m hX_mc_m hupd_mc hcond_mc hT1
      hT_dim
  refine ⟨θ, C, B, T, Ω_mc, inferInstance, P_mc, hP_mc_prob, μ_mc, X_mc,
    Ω_loo, inferInstance, P_loo, hP_loo_prob, μ_loo, X_loo,
    hθ_pos, hC_pos, hB2, hT1, hB_loo, hT_gt, hT_dim, hT_loo,
    ⟨hμ_mc_m, hX_mc_m, hupd_mc, hcond_mc⟩, ⟨hμ_loo_m, hX_loo_m, hupd_loo, hcond_loo⟩,
    ⟨hS, hf, hmax, hf0, isFisherRegularKernel_gaussian, isSymmUnimodalKernel_gaussian,
      isStrictPosDecreasingKernel_gaussian, isMonotoneTransform_expTransform,
      isNonnegTransform_expTransform, hamp, hcube⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm_existence_general hS hf hmax isFisherRegularKernel_gaussian
      isMonotoneTransform_expTransform isNonnegTransform_expTransform zero_lt_one hθ_pos
  · intro μ hμ
    exact ⟨hinv θ hθ_gt1 μ hμ,
      fun hstat ↦ stationary_in_lInfCube_of_invariance hinv hθ_gt1 hμ hstat,
      fun hloc ↦ by
        have hfd : HasFDerivAt (isoSmoothedObj d S f p g θ σ)
            (innerSL ℝ (isoSmoothedGrad d S f p g θ σ μ)) μ := by
          simpa only [show isoSmoothedObj d S f p g θ σ = smoothedObj d S f p g θ (fun _ ↦ σ) from
              funext fun _ ↦ isoSmoothedObj_def .., isoSmoothedGrad_def] using
            hasFDerivAt_smoothedObj hS hf isFisherRegularKernel_gaussian hg_mono
              (fun _ ↦ zero_lt_one) μ
        have hgrad0 : isoSmoothedGrad d S f p g θ σ μ = 0 := inner_self_eq_zero.mp <| by
          simpa only [innerSL_apply_apply, zero_apply] using
            DFunLike.congr_fun (hloc.hasFDerivAt_eq_zero hfd) (isoSmoothedGrad d S f p g θ σ μ)
        exact stationary_in_lInfCube_of_invariance hinv hθ_gt1 hμ hgrad0⟩
  · exact hLip_iso
  · intro μ
    exact (lem_mc_second_moment (B := B) (by omega) hS hf hmax.isGlobalMaxOn
      isFisherRegularKernel_gaussian isMonotoneTransform_expTransform
      isNonnegTransform_expTransform hθ_pos zero_lt_one μ).2
  · have h1 := thm_onestep_promot (B := B) (by omega) hS hf hmax.isGlobalMaxOn
      isFisherRegularKernel_gaussian isMonotoneTransform_expTransform
      isNonnegTransform_expTransform hθ_pos zero_lt_one
      P_mc μ_mc X_mc hμ_mc_m hX_mc_m η hη_nn hupd_mc hcond_mc hT1
    simpa only [d, σ, Nat.cast_one, one_mul, one_pow, mul_one, hS2, inv_one, η] using h1
  · simpa only [d, σ, σVec, isoSmoothedGrad_def] using hdim_rate
  · exact hdim_rate
  · intro μ
    exact (lem_loo_unbiased hB2 hS hf isFisherRegularKernel_gaussian
      isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ_pos
      (fun _ ↦ zero_lt_one) μ hlam).2
  · exact hloo_simp.1
  · exact hR2_loo
  · intro t ht
    exact hloo_simp.2 P_loo μ_loo hμ_loo_m hC_pos hR2_loo hB_loo t ht
  · exact cor_final_LOO_complexity le_rfl hB2 hS hf hmax.isGlobalMaxOn
      isFisherRegularKernel_gaussian integrable_gaussian_score_pow_four
      isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ_pos
      (fun _ ↦ zero_lt_one) (by norm_num : (0 : ℝ) < γ) (by norm_num : γ < 1 / 2) zero_lt_one
      P_loo μ_loo X_loo hμ_loo_m hX_loo_m hupd_loo hcond_loo hT1 hC_pos hR2_loo hB_loo hT_loo

end JointNonVacuityWitness

end Papers.arxiv_2605_27316
