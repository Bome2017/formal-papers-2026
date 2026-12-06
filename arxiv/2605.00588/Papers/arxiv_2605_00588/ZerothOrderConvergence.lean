module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Cianchi, Reza Rahimi Baghbadorani,
   Anibal Sanjab, Sergio Grammatico, "Learning-Based Stackelberg Equilibrium Seeking with
   Application to Demand-Side Energy Management", arXiv:2605.00588,
   https://arxiv.org/abs/2605.00588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00588.ZerothOrderEstimators

import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Zeroth-Order Convergence Bound (Theorem 1) and Adaptive Warm-Start Rule (Remark 1)

This module formalizes Theorem 1 (Equation (10)) of Section III-A and Remark 1
(Equation (16)) of Section III-C of `arXiv:2605.00588` in Lean with standard
Lean axioms:

1. **Harmonic-sum, step-size, and smooth descent estimates**:
   `sum_inv_succ_le_one_add_log`, `sum_zoStepSize_ge`, `smooth_descent_le`, and the one-step
   spherical expected descent inequality `one_step_zo_expected_descent`.
2. **Repaired Theorem 1 (Equation (10))**:
   batch sphere-measure peeling lemma `integral_uniformSphereBatchMeasure_step`, explicit
   convergence upper bound `zoConvergenceUpperBound`, the finite-horizon expected gradient
   norm bound `theorem1_zo_convergence_bound` over
   `NonsmoothOptimization.uniformSphereBatchMeasure`, and concrete non-vacuity witness
   `theorem1_zo_convergence_bound_concrete_witness`.
3. **Remark 1 (Equation (16))**:
   adaptive warm-start restart predicate `satisfiesAdaptiveRestartRule` and explicit `K_2` / `β`
   acceptance guarantees (`satisfiesAdaptiveRestartRule_of_same_horizon`,
   `exists_beta_satisfiesAdaptiveRestartRule`, `exists_adaptiveRestart_threshold_of_general`,
   `exists_adaptiveRestart_threshold`, `exists_adaptiveRestart_threshold_of_eq`).

## Source correspondence

Anchored to `main.tex` (Section III-A lines 254–266 and Remark 1
lines 325–331):
- Theorem 1 & Equation (10) (lines 255–264): `sum_inv_succ_le_one_add_log`,
  `sum_zoStepSize_ge`, `smooth_descent_le`, `one_step_zo_expected_descent`,
  `integral_uniformSphereBatchMeasure_step`, `zoConvergenceUpperBound`,
  `theorem1_zo_convergence_bound`, `theorem1_zo_convergence_bound_concrete_witness`.
- Remark 1 & Equation (16) (lines 325–331): `satisfiesAdaptiveRestartRule`,
  `satisfiesAdaptiveRestartRule_of_same_horizon`, `exists_beta_satisfiesAdaptiveRestartRule`,
  `exists_adaptiveRestart_threshold_of_general`, `exists_adaptiveRestart_threshold`,
  `exists_adaptiveRestart_threshold_of_eq`.
-/

public section

open Filter Matrix MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient intervalIntegral

namespace Papers.arxiv_2605_00588

/-! ### Part 1: Harmonic Sum, Step-Size Lower Bound, and Repaired Theorem 1 -/

section Theorem1

private instance compactSpace_unitSphere_conv (T : ℕ) :
    CompactSpace (Metric.sphere (0 : TariffSpace T) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : TariffSpace T) 1)

private lemma nontrivial_tariffSpace_conv {T : ℕ} (hT : 1 ≤ T) : Nontrivial (TariffSpace T) := by
  rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
  exact Nat.succ_le_iff.mp hT

/-- Harmonic-sum logarithmic upper bound: for every `1 ≤ K`,
`\sum_{k=0}^{K-1} (k + 1)^{-1} \le 1 + \log K`. -/
theorem sum_inv_succ_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹) ≤ 1 + Real.log K := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hlog_step : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hdiv_pos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    push_cast at ih hlog_step ⊢
    linarith

/-- Step-size sum lower bound: for `1 ≤ T`, `0 < etaBar`, and `1 ≤ K`,
`etaBar * Real.sqrt K / (T : ℝ) ≤ ∑ k ∈ Finset.range K, zoStepSize T etaBar k`. -/
theorem sum_zoStepSize_ge {T : ℕ} (hT : 1 ≤ T) {etaBar : ℝ} (heta : 0 < etaBar) {K : ℕ}
    (hK : 1 ≤ K) :
    etaBar * Real.sqrt K / (T : ℝ) ≤ ∑ k ∈ Finset.range K, zoStepSize T etaBar k := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  have hterm : ∀ k ∈ Finset.range K,
      etaBar * (Real.sqrt K)⁻¹ * (T : ℝ)⁻¹ ≤ zoStepSize T etaBar k := by
    intro k hk
    rw [zoStepSize_eq_inv_sqrt]
    have hk_le : (k + 1 : ℝ) ≤ (K : ℝ) := by
      have hk_lt : k < K := Finset.mem_range.mp hk
      exact_mod_cast Nat.succ_le_of_lt hk_lt
    have hsqrt_le : Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt K := Real.sqrt_le_sqrt hk_le
    have hsqrt_pos : 0 < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hinv_le : (Real.sqrt K)⁻¹ ≤ (Real.sqrt (k + 1 : ℝ))⁻¹ := inv_anti₀ hsqrt_pos hsqrt_le
    gcongr
  calc etaBar * Real.sqrt K / (T : ℝ)
      = (K : ℝ) * (etaBar * (Real.sqrt K)⁻¹ * (T : ℝ)⁻¹) := by
          have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hKpos.le
          have hsqrt_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
          calc etaBar * Real.sqrt K / (T : ℝ)
              = etaBar * (Real.sqrt K * Real.sqrt K) * (Real.sqrt K)⁻¹ * (T : ℝ)⁻¹ := by
                  field_simp [hTpos.ne', hsqrt_ne]
            _ = (K : ℝ) * (etaBar * (Real.sqrt K)⁻¹ * (T : ℝ)⁻¹) := by rw [hsq]; ring
    _ = ∑ _ ∈ Finset.range K, etaBar * (Real.sqrt K)⁻¹ * (T : ℝ)⁻¹ := by simp
    _ ≤ ∑ k ∈ Finset.range K, zoStepSize T etaBar k := Finset.sum_le_sum hterm

/-- Quadratic upper bound (`lTilde`-smooth descent lemma) for a differentiable function
`f : TariffSpace T → ℝ` whose gradient is `lTilde`-Lipschitz. -/
theorem smooth_descent_le {T : ℕ} {f : TariffSpace T → ℝ} (hf : Differentiable ℝ f)
    {lTilde : ℝ} (hl : 0 ≤ lTilde)
    (hgrad_lip : ∀ y₁ y₂ : TariffSpace T, ‖gradient f y₁ - gradient f y₂‖ ≤ lTilde * ‖y₁ - y₂‖)
    (y d : TariffSpace T) :
    f (y + d) ≤ f y + ⟪gradient f y, d⟫ + (lTilde / 2) * ‖d‖ ^ 2 := by
  have hcont_grad : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨lTilde, hl⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hgrad_lip a b).continuous
  let φ : ℝ → ℝ := fun t ↦ f (y + t • d)
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient f (y + t • d), d⟫
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y
    have hcomp := (hf (y + t • d)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    simpa [φ, φ', Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hint_φ' : IntervalIntegrable φ' volume 0 1 :=
    (Continuous.inner (hcont_grad.comp (by fun_prop)) continuous_const).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = f (y + d) - f y := by
    simpa [φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_φ'
  have hint_diff : ∫ t in (0 : ℝ)..1, (φ' t - ⟪gradient f y, d⟫) =
      f (y + d) - f y - ⟪gradient f y, d⟫ := by
    rw [intervalIntegral.integral_sub hint_φ' intervalIntegrable_const, hftc]; simp
  have hbound : ‖∫ t in (0 : ℝ)..1, (φ' t - ⟪gradient f y, d⟫)‖ ≤
      ∫ t in (0 : ℝ)..1, (lTilde * ‖d‖ ^ 2) * t := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1.le
    rw [Real.norm_eq_abs, show φ' t - ⟪gradient f y, d⟫ =
      ⟪gradient f (y + t • d) - gradient f y, d⟫ by dsimp [φ']; rw [inner_sub_left]]
    calc |⟪gradient f (y + t • d) - gradient f y, d⟫|
        ≤ ‖gradient f (y + t • d) - gradient f y‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (lTilde * ‖(y + t • d) - y‖) * ‖d‖ := by gcongr; exact hgrad_lip (y + t • d) y
      _ = (lTilde * (t * ‖d‖)) * ‖d‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      _ = (lTilde * ‖d‖ ^ 2) * t := by ring
  have hint_rhs : ∫ t in (0 : ℝ)..1, (lTilde * ‖d‖ ^ 2) * t = (lTilde / 2) * ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
  rw [hint_diff, hint_rhs, Real.norm_eq_abs] at hbound
  linarith [le_abs_self (f (y + d) - f y - ⟪gradient f y, d⟫)]

/-- One-step spherical expected descent inequality for `zoTwoPointEst f_true δ y u` applied to a
smooth surrogate `f` with `lTilde`-Lipschitz gradient when `lTilde * η ≤ 1 / 2`. -/
theorem one_step_zo_expected_descent {T : ℕ} (hT : 1 ≤ T) {f f_true : TariffSpace T → ℝ}
    (hf : Differentiable ℝ f) {lTilde LTilde Δ η δ : ℝ} (hl : 0 < lTilde)
    (hη : 0 < η) (hη_le : lTilde * η ≤ 1 / 2) (hδ : 0 < δ)
    (hgrad_lip : ∀ y₁ y₂ : TariffSpace T, ‖gradient f y₁ - gradient f y₂‖ ≤ lTilde * ‖y₁ - y₂‖)
    (y : TariffSpace T)
    (happrox_base : |f y - f_true y| ≤ Δ)
    (happrox_pert : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      |f (y + δ • (u : TariffSpace T)) - f_true (y + δ • (u : TariffSpace T))| ≤ Δ)
    (hlip_pert : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      |f (y + δ • (u : TariffSpace T)) - f y| ≤ LTilde * δ)
    (hint_next : Integrable (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
      f (y - η • zoTwoPointEst f_true δ y (u : TariffSpace T)))
      (TauCeti.Probability.uniformSphereMeasure (TariffSpace T))) :
    η * ‖gradient f y‖ ^ 2 ≤
      2 * (f y - ∫ u : Metric.sphere (0 : TariffSpace T) 1,
          f (y - η • zoTwoPointEst f_true δ y (u : TariffSpace T))
            ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) +
        2 * lTilde ^ 2 * (η * δ ^ 2) +
        12 * (η / δ ^ 2) * (T : ℝ) ^ 2 * Δ ^ 2 +
        2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * η ^ 2 := by
  let _ : Nontrivial (TariffSpace T) := nontrivial_tariffSpace_conv hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  let gHat : Metric.sphere (0 : TariffSpace T) 1 → TariffSpace T :=
    fun u ↦ zoTwoPointEst f_true δ y (u : TariffSpace T)
  let gSmooth : Metric.sphere (0 : TariffSpace T) 1 → TariffSpace T :=
    fun u ↦ zoTwoPointEst f δ y (u : TariffSpace T)
  have hgSmooth_cont : Continuous gSmooth := by
    dsimp [gSmooth]; simp_rw [zoTwoPointEst_def]; have _ : Continuous f := hf.continuous; fun_prop
  have hgSmooth_int : Integrable gSmooth
      (TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) :=
    hgSmooth_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgSmooth_norm_le : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      ‖gSmooth u‖ ≤ (T : ℝ) * LTilde :=
    fun u ↦ norm_zoTwoPointEst_le_of_abs_sub_le hT f hδ y u (hlip_pert u)
  have hgDiff_norm_le : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      ‖gHat u - gSmooth u‖ ≤ 2 * (T : ℝ) * Δ / δ := by
    intro u
    have hu1 : ‖(u : TariffSpace T)‖ = 1 := by simp
    have h_pert' :
        |f_true (y + δ • (u : TariffSpace T)) - f (y + δ • (u : TariffSpace T))| ≤ Δ := by
      rw [abs_sub_comm]; exact happrox_pert u
    have h_base' : |f_true y - f y| ≤ Δ := by rw [abs_sub_comm]; exact happrox_base
    simpa [gHat, gSmooth, hu1] using
      norm_zoTwoPointEst_sub_le hT f_true f hδ y (u : TariffSpace T) h_pert' h_base'
  have hgHat_sq_le : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      ‖gHat u‖ ^ 2 ≤ 2 * (T : ℝ) ^ 2 * LTilde ^ 2 + 8 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 := by
    intro u
    have htri : ‖gHat u‖ ≤ ‖gSmooth u‖ + ‖gHat u - gSmooth u‖ := by
      simpa [add_sub_cancel] using norm_add_le (gSmooth u) (gHat u - gSmooth u)
    have hsq1 : ‖gHat u‖ ^ 2 ≤ 2 * ‖gSmooth u‖ ^ 2 + 2 * ‖gHat u - gSmooth u‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gSmooth u‖ - ‖gHat u - gSmooth u‖), norm_nonneg (gHat u)]
    have hsq2 : ‖gSmooth u‖ ^ 2 ≤ (T : ℝ) ^ 2 * LTilde ^ 2 := by
      calc ‖gSmooth u‖ ^ 2 ≤ ((T : ℝ) * LTilde) ^ 2 := by gcongr; exact hgSmooth_norm_le u
        _ = (T : ℝ) ^ 2 * LTilde ^ 2 := by ring
    have hsq3 : ‖gHat u - gSmooth u‖ ^ 2 ≤ 4 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 := by
      calc ‖gHat u - gSmooth u‖ ^ 2 ≤ (2 * (T : ℝ) * Δ / δ) ^ 2 := by
            gcongr; exact hgDiff_norm_le u
        _ = 4 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 := by ring
    calc ‖gHat u‖ ^ 2
        ≤ 2 * ‖gSmooth u‖ ^ 2 + 2 * ‖gHat u - gSmooth u‖ ^ 2 := hsq1
      _ ≤ 2 * ((T : ℝ) ^ 2 * LTilde ^ 2) + 2 * (4 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2) := by gcongr
      _ = 2 * (T : ℝ) ^ 2 * LTilde ^ 2 + 8 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 := by ring
  let B : ℝ := 2 * (T : ℝ) ^ 2 * LTilde ^ 2 + 8 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hpt_descent : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      f (y - η • gHat u) ≤
        f y - η * ⟪gradient f y, gSmooth u⟫ - η * ⟪gradient f y, gHat u - gSmooth u⟫ +
          (lTilde * η ^ 2 / 2) * B := by
    intro u
    have hdesc := smooth_descent_le hf hl.le hgrad_lip y (-η • gHat u)
    rw [neg_smul, ← sub_eq_add_neg] at hdesc
    have hnorm_d : ‖-(η • gHat u)‖ ^ 2 = η ^ 2 * ‖gHat u‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
    have hinner_d : ⟪gradient f y, -(η • gHat u)⟫ =
        -η * ⟪gradient f y, gSmooth u⟫ - η * ⟪gradient f y, gHat u - gSmooth u⟫ := by
      calc ⟪gradient f y, -(η • gHat u)⟫
          = -(η * ⟪gradient f y, gSmooth u + (gHat u - gSmooth u)⟫) := by
              rw [inner_neg_right, real_inner_smul_right, add_sub_cancel]
        _ = -η * ⟪gradient f y, gSmooth u⟫ - η * ⟪gradient f y, gHat u - gSmooth u⟫ := by
              rw [inner_add_right]; ring
    rw [hnorm_d, hinner_d] at hdesc
    have hquad_le : (lTilde / 2) * (η ^ 2 * ‖gHat u‖ ^ 2) ≤ (lTilde * η ^ 2 / 2) * B := by
      calc (lTilde / 2) * (η ^ 2 * ‖gHat u‖ ^ 2)
          = (lTilde * η ^ 2 / 2) * ‖gHat u‖ ^ 2 := by ring
        _ ≤ (lTilde * η ^ 2 / 2) * B := by gcongr; exact hgHat_sq_le u
    linarith
  have hdisc_pt : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      -η * ⟪gradient f y, gHat u - gSmooth u⟫ ≤
        (η / 4) * ‖gradient f y‖ ^ 2 + 4 * η * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 := by
    intro u
    have hcs : |⟪gradient f y, gHat u - gSmooth u⟫| ≤
        ‖gradient f y‖ * (2 * (T : ℝ) * Δ / δ) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hgDiff_norm_le u) (norm_nonneg _))
    have hyoung : ‖gradient f y‖ * (2 * (T : ℝ) * Δ / δ) ≤
        (1 / 4 : ℝ) * ‖gradient f y‖ ^ 2 + (2 * (T : ℝ) * Δ / δ) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖gradient f y‖ - 2 * (T : ℝ) * Δ / δ)]
    have hneg : -⟪gradient f y, gHat u - gSmooth u⟫ ≤
        (1 / 4 : ℝ) * ‖gradient f y‖ ^ 2 + 4 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 := by
      have h1 := neg_le_abs (⟪gradient f y, gHat u - gSmooth u⟫)
      linarith [show (2 * (T : ℝ) * Δ / δ) ^ 2 = 4 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 by ring]
    calc -η * ⟪gradient f y, gHat u - gSmooth u⟫
        = η * (-⟪gradient f y, gHat u - gSmooth u⟫) := by ring
      _ ≤ η * ((1 / 4 : ℝ) * ‖gradient f y‖ ^ 2 + 4 * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2) := by
          gcongr
      _ = (η / 4) * ‖gradient f y‖ ^ 2 + 4 * η * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 := by ring
  let C_const : ℝ := f y + (η / 4) * ‖gradient f y‖ ^ 2 +
    4 * η * (T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2 + (lTilde * η ^ 2 / 2) * B
  have hpt_comb : ∀ u : Metric.sphere (0 : TariffSpace T) 1,
      f (y - η • gHat u) ≤ C_const - η * ⟪gradient f y, gSmooth u⟫ := by
    intro u; have h1 := hpt_descent u; have h2 := hdisc_pt u; dsimp [C_const]; linarith
  have hint_inner : Integrable (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
      C_const - η * ⟪gradient f y, gSmooth u⟫)
      (TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) :=
    (integrable_const _).sub ((hgSmooth_int.inner_const (gradient f y)).const_mul η |>.congr
      (Filter.Eventually.of_forall fun u ↦ by simp))
  have hint_le : (∫ u : Metric.sphere (0 : TariffSpace T) 1,
      f (y - η • gHat u) ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) ≤
      C_const - η * ⟪gradient f y, gradient (NonsmoothOptimization.ballSmoothedFun δ f) y⟫ := by
    have hm := integral_mono hint_next hint_inner hpt_comb
    have hint_g : Integrable (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
        ⟪gradient f y, gSmooth u⟫)
        (TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) :=
      (hgSmooth_int.inner_const (gradient f y)).congr
        (Filter.Eventually.of_forall fun u ↦ by simp)
    rw [integral_sub (integrable_const _) (hint_g.const_mul η), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_inner hgSmooth_int,
      integral_zoTwoPointEst_eq_gradient_ballSmoothedFun hT hf.continuous hδ y] at hm
    exact hm
  have hbias_term : (3 / 4 : ℝ) * ‖gradient f y‖ ^ 2 - lTilde ^ 2 * δ ^ 2 ≤
      ⟪gradient f y, gradient (NonsmoothOptimization.ballSmoothedFun δ f) y⟫ := by
    have hsplit : ⟪gradient f y, gradient (NonsmoothOptimization.ballSmoothedFun δ f) y⟫ =
        ‖gradient f y‖ ^ 2 +
          ⟪gradient f y,
            gradient (NonsmoothOptimization.ballSmoothedFun δ f) y - gradient f y⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, add_sub_cancel]
    have hbias := norm_gradient_ballSmoothedFun_sub_le hf hl.le hgrad_lip hδ y
    have hcs : |⟪gradient f y,
        gradient (NonsmoothOptimization.ballSmoothedFun δ f) y - gradient f y⟫| ≤
        ‖gradient f y‖ * (lTilde * δ) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hbias (norm_nonneg _))
    have hyoung : ‖gradient f y‖ * (lTilde * δ) ≤
        (1 / 4 : ℝ) * ‖gradient f y‖ ^ 2 + (lTilde * δ) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖gradient f y‖ - lTilde * δ)]
    have hneg := neg_le_abs
      (⟪gradient f y, gradient (NonsmoothOptimization.ballSmoothedFun δ f) y - gradient f y⟫)
    linarith [show (lTilde * δ) ^ 2 = lTilde ^ 2 * δ ^ 2 by ring]
  have hstep1 : (∫ u : Metric.sphere (0 : TariffSpace T) 1,
      f (y - η • gHat u) ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) ≤
      C_const - η * ((3 / 4 : ℝ) * ‖gradient f y‖ ^ 2 - lTilde ^ 2 * δ ^ 2) := by
    nlinarith
  have hstep2 : 4 * η + 4 * lTilde * η ^ 2 ≤ 6 * η := by
    nlinarith [show lTilde * η ^ 2 = (lTilde * η) * η by ring]
  have hstep3 : (4 * η + 4 * lTilde * η ^ 2) * ((T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2) ≤
      (6 * η) * ((T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2) := by gcongr
  have h_alg : C_const - η * ((3 / 4 : ℝ) * ‖gradient f y‖ ^ 2 - lTilde ^ 2 * δ ^ 2) =
      f y - (η / 2) * ‖gradient f y‖ ^ 2 + lTilde ^ 2 * (η * δ ^ 2) +
        (4 * η + 4 * lTilde * η ^ 2) * ((T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2) +
        lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * η ^ 2 := by
    dsimp [C_const, B]; ring
  rw [h_alg] at hstep1
  linarith [show (6 * η) * ((T : ℝ) ^ 2 * Δ ^ 2 / δ ^ 2) =
    6 * (η / δ ^ 2) * (T : ℝ) ^ 2 * Δ ^ 2 by ring]

/-- Canonical unit basis direction `e_0` in `TariffSpace T` for `1 ≤ T`. -/
@[nolint defsWithUnderscore] noncomputable def defaultUnitTariffDir {T : ℕ} (hT : 1 ≤ T) :
    Metric.sphere (0 : TariffSpace T) 1 :=
  ⟨WithLp.toLp 2 (fun t : Fin T ↦ if t.1 = 0 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hTpos : 0 < T := Nat.succ_le_iff.mp hT
    rw [Finset.sum_eq_single ⟨0, hTpos⟩]
    · simp
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
      simp [hb0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem⟩

/-- Extension of a finite `K`-tuple of unit-sphere directions to an infinite sequence `ℕ → S`. -/
@[nolint defsWithUnderscore] noncomputable def extendBatchDirs {T K : ℕ} (hT : 1 ≤ T)
    (ω : Fin K → Metric.sphere (0 : TariffSpace T) 1) (k : ℕ) :
    Metric.sphere (0 : TariffSpace T) 1 :=
  if hk : k < K then ω ⟨k, hk⟩ else defaultUnitTariffDir hT

/-- Agreement of `zoTrajectory` up to step `m` when two direction sequences agree on all
indices `j < m`. -/
theorem zoTrajectory_congr_lt {T : ℕ} (f : TariffSpace T → ℝ) (etaBar deltaBar : ℝ)
    (y₀ : TariffSpace T) {v₁ v₂ : ℕ → Metric.sphere (0 : TariffSpace T) 1} {m : ℕ}
    (hv : ∀ j < m, v₁ j = v₂ j) :
    zoTrajectory f etaBar deltaBar y₀ v₁ m = zoTrajectory f etaBar deltaBar y₀ v₂ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [zoTrajectory_succ, zoTrajectory_succ,
      ih (fun j hj ↦ hv j (Nat.lt_succ_of_lt hj)), hv n (Nat.lt_succ_self n)]

private lemma continuous_extendBatchDirs_val {T K : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    Continuous (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      (extendBatchDirs hT ω k : TariffSpace T)) := by
  dsimp [extendBatchDirs]
  split_ifs with hk
  · exact continuous_subtype_val.comp (continuous_apply (⟨k, hk⟩ : Fin K))
  · exact continuous_const

private lemma continuous_zoTrajectory_batch {T K : ℕ} (hT : 1 ≤ T) {f_true : TariffSpace T → ℝ}
    (hf_true : Continuous f_true) (etaBar deltaBar : ℝ) (y₀ : TariffSpace T) (m : ℕ) :
    Continuous (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) m) := by
  induction m with
  | zero => simp only [zoTrajectory_zero]; exact continuous_const
  | succ n ihn =>
    have hdir := continuous_extendBatchDirs_val (K := K) hT n
    simp_rw [zoTrajectory_succ, zoStep_def, zoTwoPointEst_def]
    fun_prop

/-- Peeling off the `k`-th random direction under `uniformSphereBatchMeasure (TariffSpace T) K`
via `TauCeti.measurePreserving_update_prod_pi`. -/
theorem integral_uniformSphereBatchMeasure_step {T K : ℕ} (hT : 1 ≤ T)
    {f_true : TariffSpace T → ℝ} (hf_true : Continuous f_true) (etaBar deltaBar : ℝ)
    (y₀ : TariffSpace T) {Φ : TariffSpace T → ℝ} (hΦ : Continuous Φ) {k : ℕ} (hk : k < K) :
    (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
        Φ (zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) (k + 1))
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) =
      ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
        (∫ u : Metric.sphere (0 : TariffSpace T) 1,
            Φ (zoStep f_true etaBar deltaBar k
              (zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) k) u)
              ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T))
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K := by
  let _ : Nontrivial (TariffSpace T) := nontrivial_tariffSpace_conv hT
  let idx : Fin K := ⟨k, hk⟩
  have hmp := TauCeti.measurePreserving_update_prod_pi
    (fun _ : Fin K ↦ TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) idx
  let G : (Fin K → Metric.sphere (0 : TariffSpace T) 1) → ℝ := fun ω ↦
    Φ (zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) (k + 1))
  have hG_cont : Continuous G :=
    hΦ.comp (continuous_zoTrajectory_batch hT hf_true etaBar deltaBar y₀ (k + 1))
  have hupd_cont : Continuous (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
      Metric.sphere (0 : TariffSpace T) 1 ↦ Function.update q.1 idx q.2) :=
    continuous_pi fun j ↦ by
      by_cases hj : j = idx
      · subst hj; simpa using continuous_snd
      · simp only [Function.update_of_ne hj]; fun_prop
  have hprod_int : Integrable (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
      Metric.sphere (0 : TariffSpace T) 1 ↦ G (Function.update q.1 idx q.2))
      ((NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K).prod
        (TauCeti.Probability.uniformSphereMeasure (TariffSpace T))) :=
    (hG_cont.comp hupd_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrewrite : ∀ (ω : Fin K → Metric.sphere (0 : TariffSpace T) 1)
      (u : Metric.sphere (0 : TariffSpace T) 1),
      G (Function.update ω idx u) =
        Φ (zoStep f_true etaBar deltaBar k
          (zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) k) u) := by
    intro ω u; dsimp [G]; rw [zoTrajectory_succ]
    have hprev : zoTrajectory f_true etaBar deltaBar y₀
        (extendBatchDirs hT (Function.update ω idx u)) k =
        zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) k := by
      refine zoTrajectory_congr_lt f_true etaBar deltaBar y₀ fun j hj ↦ ?_
      have hjK : j < K := Nat.lt_trans hj hk
      have hne : (⟨j, hjK⟩ : Fin K) ≠ idx := fun hEq ↦ Nat.ne_of_lt hj (congrArg Fin.val hEq)
      simp [extendBatchDirs, hjK, Function.update_of_ne hne]
    have hcurr : extendBatchDirs hT (Function.update ω idx u) k = u := by
      simp [extendBatchDirs, hk, idx]
    rw [hprev, hcurr]
  change (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, G ω
      ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) = _
  rw [NonsmoothOptimization.uniformSphereBatchMeasure_def]
  have hmp_int : (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, G ω
      ∂Measure.pi fun _ : Fin K ↦ TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) =
    ∫ q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) × Metric.sphere (0 : TariffSpace T) 1,
      G (Function.update q.1 idx q.2)
      ∂((Measure.pi fun _ : Fin K ↦ TauCeti.Probability.uniformSphereMeasure (TariffSpace T)).prod
        (TauCeti.Probability.uniformSphereMeasure (TariffSpace T))) := by
    calc (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, G ω
          ∂Measure.pi fun _ : Fin K ↦ TauCeti.Probability.uniformSphereMeasure (TariffSpace T))
        = ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, G ω
            ∂Measure.map (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
              Metric.sphere (0 : TariffSpace T) 1 ↦ Function.update q.1 idx q.2)
              ((Measure.pi fun _ : Fin K ↦
                  TauCeti.Probability.uniformSphereMeasure (TariffSpace T)).prod
                (TauCeti.Probability.uniformSphereMeasure (TariffSpace T))) := by
            rw [hmp.map_eq]
      _ = ∫ q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) × Metric.sphere (0 : TariffSpace T) 1,
            G (Function.update q.1 idx q.2)
            ∂((Measure.pi fun _ : Fin K ↦
                TauCeti.Probability.uniformSphereMeasure (TariffSpace T)).prod
              (TauCeti.Probability.uniformSphereMeasure (TariffSpace T))) :=
            MeasureTheory.integral_map hupd_cont.measurable.aemeasurable
              hG_cont.aestronglyMeasurable
  rw [hmp_int, ← NonsmoothOptimization.uniformSphereBatchMeasure_def,
    MeasureTheory.integral_prod _ hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ hrewrite ω u)

/-- Explicit finite-horizon convergence upper bound `\mathcal{U} = \mathcal{U}_1 + \mathcal{U}_2 +
\mathcal{U}_3 + \mathcal{U}_4` in Theorem 1 (Equation (10)) and Remark 1 (Equation (16)). -/
@[nolint defsWithUnderscore]
noncomputable def zoConvergenceUpperBound (T : ℕ) (JInit JStar lTilde LTilde Cbeta β
    etaBar deltaBar : ℝ) (K : ℕ) : ℝ :=
  2 * (T : ℝ) * (JInit - JStar) / (etaBar * Real.sqrt K) +
    2 * lTilde ^ 2 * deltaBar ^ 2 * (1 + Real.log K) / ((T : ℝ) * Real.sqrt K) +
    12 * (T : ℝ) ^ 3 * Cbeta ^ 2 * Real.sqrt K * β ^ 2 / deltaBar ^ 2 +
    2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar * (1 + Real.log K) / Real.sqrt K

/-- Definitional unfolding of `zoConvergenceUpperBound`. -/
theorem zoConvergenceUpperBound_def (T : ℕ) (JInit JStar lTilde LTilde Cbeta β
    etaBar deltaBar : ℝ) (K : ℕ) :
    zoConvergenceUpperBound T JInit JStar lTilde LTilde Cbeta β etaBar deltaBar K =
      2 * (T : ℝ) * (JInit - JStar) / (etaBar * Real.sqrt K) +
        2 * lTilde ^ 2 * deltaBar ^ 2 * (1 + Real.log K) / ((T : ℝ) * Real.sqrt K) +
        12 * (T : ℝ) ^ 3 * Cbeta ^ 2 * Real.sqrt K * β ^ 2 / deltaBar ^ 2 +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar * (1 + Real.log K) / Real.sqrt K := (rfl)

private lemma step_zo_expected_descent_batch {T K : ℕ} (hT : 1 ≤ T)
    {f f_true : TariffSpace T → ℝ} (hf_diff : Differentiable ℝ f) (hf_true_cont : Continuous f_true)
    {etaBar deltaBar lTilde LTilde Δ : ℝ} (heta : 0 < etaBar) (hdelta : 0 < deltaBar)
    (hl : 0 < lTilde) (heta_le : etaBar ≤ (T : ℝ) / (2 * lTilde))
    (y₀ : TariffSpace T)
    (hgrad_lip : ∀ y₁ y₂ : TariffSpace T, ‖gradient f y₁ - gradient f y₂‖ ≤ lTilde * ‖y₁ - y₂‖)
    {k : ℕ} (hk : k < K)
    (happrox_k : ∀ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
      let yk := zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) k
      let δk := zoPerturbRadius T deltaBar k
      |f yk - f_true yk| ≤ Δ ∧
      ∀ u : Metric.sphere (0 : TariffSpace T) 1,
        |f (yk + δk • (u : TariffSpace T)) - f_true (yk + δk • (u : TariffSpace T))| ≤ Δ ∧
        |f (yk + δk • (u : TariffSpace T)) - f yk| ≤ LTilde * δk) :
    let yIter : ℕ → (Fin K → Metric.sphere (0 : TariffSpace T) 1) → TariffSpace T :=
      fun j ω ↦ zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) j
    zoStepSize T etaBar k *
        (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
          ‖gradient f (yIter k ω)‖ ^ 2
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) ≤
      2 * ((∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter k ω)
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) -
          (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter (k + 1) ω)
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K)) +
        2 * lTilde ^ 2 * (zoStepSize T etaBar k * (zoPerturbRadius T deltaBar k) ^ 2) +
        12 * (zoStepSize T etaBar k / (zoPerturbRadius T deltaBar k) ^ 2) *
          (T : ℝ) ^ 2 * Δ ^ 2 +
        2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * (zoStepSize T etaBar k) ^ 2 := by
  intro yIter
  let _ : Nontrivial (TariffSpace T) := nontrivial_tariffSpace_conv hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hf_cont : Continuous f := hf_diff.continuous
  have hcont_grad : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨lTilde, hl.le⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hgrad_lip a b).continuous
  let ηk := zoStepSize T etaBar k
  let δk := zoPerturbRadius T deltaBar k
  have hηk_pos : 0 < ηk := zoStepSize_pos hT heta k
  have hδk_pos : 0 < δk := zoPerturbRadius_pos hT hdelta k
  have hηk_le : lTilde * ηk ≤ 1 / 2 := by
    have h1 : ηk ≤ etaBar * (T : ℝ)⁻¹ := zoStepSize_le T heta.le k
    have h2 : etaBar * (T : ℝ)⁻¹ ≤ ((T : ℝ) / (2 * lTilde)) * (T : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right heta_le (inv_nonneg.mpr hTpos.le)
    have h3 : ((T : ℝ) / (2 * lTilde)) * (T : ℝ)⁻¹ = 1 / (2 * lTilde) := by
      field_simp [hTpos.ne', hl.ne']
    calc lTilde * ηk ≤ lTilde * (1 / (2 * lTilde)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) hl.le
      _ = 1 / 2 := by field_simp [hl.ne']
  have hpt_ω : ∀ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
      ηk * ‖gradient f (yIter k ω)‖ ^ 2 ≤
        2 * (f (yIter k ω) - ∫ u : Metric.sphere (0 : TariffSpace T) 1,
            f (zoStep f_true etaBar deltaBar k (yIter k ω) u)
              ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) +
          2 * lTilde ^ 2 * (ηk * δk ^ 2) +
          12 * (ηk / δk ^ 2) * (T : ℝ) ^ 2 * Δ ^ 2 +
          2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * ηk ^ 2 := by
    intro ω
    obtain ⟨hbase, hpert⟩ := happrox_k ω
    have hint_next : Integrable (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
        f (yIter k ω - ηk • zoTwoPointEst f_true δk (yIter k ω) (u : TariffSpace T)))
        (TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) := by
      have hcont_u : Continuous (fun u : Metric.sphere (0 : TariffSpace T) 1 ↦
          f (yIter k ω - ηk • zoTwoPointEst f_true δk (yIter k ω) (u : TariffSpace T))) := by
        simp_rw [zoTwoPointEst_def]; fun_prop
      exact hcont_u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [zoStep_def]
    exact one_step_zo_expected_descent hT hf_diff hl
      hηk_pos hηk_le hδk_pos hgrad_lip (yIter k ω) hbase
      (fun u ↦ (hpert u).1) (fun u ↦ (hpert u).2) hint_next
  have hint_grad_sq : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      ηk * ‖gradient f (yIter k ω)‖ ^ 2)
      (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) := by
    have hy_c := continuous_zoTrajectory_batch (K := K) hT hf_true_cont etaBar deltaBar y₀ k
    have hcont : Continuous (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
        ηk * ‖gradient f (yIter k ω)‖ ^ 2) := by
      dsimp only [yIter]; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_fy : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      f (yIter k ω))
      (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) := by
    have hy_c := continuous_zoTrajectory_batch (K := K) hT hf_true_cont etaBar deltaBar y₀ k
    exact (hf_cont.comp hy_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_fnext_inner : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      ∫ u : Metric.sphere (0 : TariffSpace T) 1,
        f (zoStep f_true etaBar deltaBar k (yIter k ω) u)
          ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T))
      (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) := by
    have hcont_prod : Continuous (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
        Metric.sphere (0 : TariffSpace T) 1 ↦
        f (zoStep f_true etaBar deltaBar k (yIter k q.1) q.2)) := by
      have hy_c := continuous_zoTrajectory_batch (K := K) hT hf_true_cont etaBar deltaBar y₀ k
      have hy_q1 : Continuous (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
          Metric.sphere (0 : TariffSpace T) 1 ↦ yIter k q.1) := hy_c.comp continuous_fst
      have hu_q2 : Continuous (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
          Metric.sphere (0 : TariffSpace T) 1 ↦ (q.2 : TariffSpace T)) :=
        continuous_subtype_val.comp continuous_snd
      have h_plus : Continuous (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
          Metric.sphere (0 : TariffSpace T) 1 ↦ yIter k q.1 + δk • (q.2 : TariffSpace T)) :=
        hy_q1.add (hu_q2.const_smul δk)
      have h_est : Continuous (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
          Metric.sphere (0 : TariffSpace T) 1 ↦
          zoTwoPointEst f_true δk (yIter k q.1) (q.2 : TariffSpace T)) := by
        simp_rw [zoTwoPointEst_def]
        exact (((hf_true_cont.comp h_plus).sub
          (hf_true_cont.comp hy_q1)).smul hu_q2).const_smul ((T : ℝ) / δk)
      have h_step : Continuous (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
          Metric.sphere (0 : TariffSpace T) 1 ↦
          zoStep f_true etaBar deltaBar k (yIter k q.1) q.2) := by
        simp_rw [zoStep_def]; exact hy_q1.sub (h_est.const_smul ηk)
      exact hf_cont.comp h_step
    have hint_prod : Integrable (fun q : (Fin K → Metric.sphere (0 : TariffSpace T) 1) ×
        Metric.sphere (0 : TariffSpace T) 1 ↦
        f (zoStep f_true etaBar deltaBar k (yIter k q.1) q.2))
        ((NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K).prod
          (TauCeti.Probability.uniformSphereMeasure (TariffSpace T))) :=
      hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hint_prod.integral_prod_left
  have h_int1 : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      2 * (f (yIter k ω) - ∫ u : Metric.sphere (0 : TariffSpace T) 1,
        f (zoStep f_true etaBar deltaBar k (yIter k ω) u)
          ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)))
      (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) :=
    (hint_fy.sub hint_fnext_inner).const_mul 2
  have h_int12 : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      2 * (f (yIter k ω) - ∫ u : Metric.sphere (0 : TariffSpace T) 1,
        f (zoStep f_true etaBar deltaBar k (yIter k ω) u)
          ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) +
      2 * lTilde ^ 2 * (ηk * δk ^ 2))
      (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) :=
    h_int1.add (integrable_const _)
  have h_int123 : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      2 * (f (yIter k ω) - ∫ u : Metric.sphere (0 : TariffSpace T) 1,
        f (zoStep f_true etaBar deltaBar k (yIter k ω) u)
          ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) +
      2 * lTilde ^ 2 * (ηk * δk ^ 2) +
      12 * (ηk / δk ^ 2) * (T : ℝ) ^ 2 * Δ ^ 2)
      (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) :=
    h_int12.add (integrable_const _)
  have hint_rhs : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
      2 * (f (yIter k ω) - ∫ u : Metric.sphere (0 : TariffSpace T) 1,
          f (zoStep f_true etaBar deltaBar k (yIter k ω) u)
            ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) +
        2 * lTilde ^ 2 * (ηk * δk ^ 2) +
        12 * (ηk / δk ^ 2) * (T : ℝ) ^ 2 * Δ ^ 2 +
        2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * ηk ^ 2)
      (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) :=
    h_int123.add (integrable_const _)
  have hmono := integral_mono hint_grad_sq hint_rhs hpt_ω
  rw [integral_const_mul] at hmono
  have hrhs_eq : (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
      (2 * (f (yIter k ω) - ∫ u : Metric.sphere (0 : TariffSpace T) 1,
          f (zoStep f_true etaBar deltaBar k (yIter k ω) u)
            ∂TauCeti.Probability.uniformSphereMeasure (TariffSpace T)) +
        2 * lTilde ^ 2 * (ηk * δk ^ 2) +
        12 * (ηk / δk ^ 2) * (T : ℝ) ^ 2 * Δ ^ 2 +
        2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * ηk ^ 2)
        ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) =
      2 * ((∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter k ω)
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) -
          (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter (k + 1) ω)
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K)) +
        2 * lTilde ^ 2 * (ηk * δk ^ 2) +
        12 * (ηk / δk ^ 2) * (T : ℝ) ^ 2 * Δ ^ 2 +
        2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * ηk ^ 2 := by
    rw [integral_add h_int123 (integrable_const _),
      integral_add h_int12 (integrable_const _),
      integral_add h_int1 (integrable_const _),
      integral_const_mul, integral_sub hint_fy hint_fnext_inner,
      ← integral_uniformSphereBatchMeasure_step hT hf_true_cont etaBar deltaBar y₀ hf_cont hk]
    simp_rw [integral_const, probReal_univ, one_smul]; rfl
  rw [hrhs_eq] at hmono; exact hmono

/-- **Repaired Theorem 1 (`main.tex`, lines 255–264, Equation (10))**:
For `1 ≤ T`, `1 ≤ K`, `0 < etaBar ≤ T / (2 * lTilde)`, `0 < deltaBar`, `lTilde`-smoothness and
lower boundedness (`JStar ≤ \tilde{J}_0(y)`) of the softplus-smoothed Stackelberg objective
`\tilde{J}_0 = smoothLeaderObj ...`, and trajectory-ball approximation and Lipschitz bounds
`Cbeta * β` and `LTilde` along the `K` iterates of Algorithm 1 driven by `reducedLeaderObj`,
the step-size-weighted expected squared gradient norm satisfies
`(1 / ∑ k < K, η_k) ∑ k < K, η_k 𝔼[‖∇ \tilde{J}_0(y_k)‖^2] ≤ zoConvergenceUpperBound ...`. -/
theorem theorem1_zo_convergence_bound {T K q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hT : 1 ≤ T) (hK : 1 ≤ K)
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (hne : (polyhedron G h).Nonempty)
    {β : ℝ} (hβ : 0 < β) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    {etaBar deltaBar lTilde LTilde Cbeta JStar : ℝ}
    (heta : 0 < etaBar) (hdelta : 0 < deltaBar) (hl : 0 < lTilde)
    (_hLT : 0 ≤ LTilde) (_hCbeta : 0 ≤ Cbeta)
    (heta_le : etaBar ≤ (T : ℝ) / (2 * lTilde))
    (y₀ : TariffSpace T)
    (hgrad_lip : ∀ y₁ y₂ : TariffSpace T,
      ‖gradient (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) y₁ -
        gradient (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar) y₂‖ ≤ lTilde * ‖y₁ - y₂‖)
    (hJStar : ∀ y : TariffSpace T,
      JStar ≤ smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar y)
    (happrox : ∀ (ω : Fin K → Metric.sphere (0 : TariffSpace T) 1) (k : ℕ), k < K →
      let yk := zoTrajectory (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar)
        etaBar deltaBar y₀ (extendBatchDirs hT ω) k
      let δk := zoPerturbRadius T deltaBar k
      |smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar yk -
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yk| ≤ Cbeta * β ∧
      ∀ u : Metric.sphere (0 : TariffSpace T) 1,
        |smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar (yk + δk • (u : TariffSpace T)) -
          reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar (yk + δk • (u : TariffSpace T))| ≤
          Cbeta * β ∧
        |smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar (yk + δk • (u : TariffSpace T)) -
          smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar yk| ≤ LTilde * δk) :
    (1 / ∑ k ∈ Finset.range K, zoStepSize T etaBar k) *
      ∑ k ∈ Finset.range K, zoStepSize T etaBar k *
        ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
          ‖gradient (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar)
            (zoTrajectory (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar)
              etaBar deltaBar y₀ (extendBatchDirs hT ω) k)‖ ^ 2
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K ≤
      zoConvergenceUpperBound T
        (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar y₀)
        JStar lTilde LTilde Cbeta β etaBar deltaBar K := by
  let _ : Nontrivial (TariffSpace T) := nontrivial_tariffSpace_conv hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  let f : TariffSpace T → ℝ := smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar
  let f_true : TariffSpace T → ℝ := reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar
  have hf_diff : Differentiable ℝ f :=
    (contDiff_smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar).differentiable (by simp)
  have hf_cont : Continuous f := hf_diff.continuous
  have hf_true_cont : Continuous f_true :=
    continuous_reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar
  let yIter : ℕ → (Fin K → Metric.sphere (0 : TariffSpace T) 1) → TariffSpace T :=
    fun k ω ↦ zoTrajectory f_true etaBar deltaBar y₀ (extendBatchDirs hT ω) k
  have hstep_k : ∀ k ∈ Finset.range K,
      zoStepSize T etaBar k *
        (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
          ‖gradient f (yIter k ω)‖ ^ 2
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) ≤
      2 * ((∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter k ω)
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) -
          (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter (k + 1) ω)
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K)) +
        2 * lTilde ^ 2 * (zoStepSize T etaBar k * (zoPerturbRadius T deltaBar k) ^ 2) +
        12 * (zoStepSize T etaBar k / (zoPerturbRadius T deltaBar k) ^ 2) *
          (T : ℝ) ^ 2 * (Cbeta * β) ^ 2 +
        2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * (zoStepSize T etaBar k) ^ 2 :=
    fun k hk_mem ↦ step_zo_expected_descent_batch hT hf_diff hf_true_cont heta hdelta hl
      heta_le y₀ hgrad_lip (Finset.mem_range.mp hk_mem) fun ω ↦ happrox ω k
      (Finset.mem_range.mp hk_mem)
  have hsum_le : (∑ k ∈ Finset.range K, zoStepSize T etaBar k *
        ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
          ‖gradient f (yIter k ω)‖ ^ 2
            ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) ≤
      2 * (f y₀ - JStar) +
        2 * lTilde ^ 2 * etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2 * (1 + Real.log K) +
        12 * (etaBar / deltaBar ^ 2) * (T : ℝ) ^ 2 * (Cbeta * β) ^ 2 * (K : ℝ) +
        2 * lTilde * LTilde ^ 2 * etaBar ^ 2 * (1 + Real.log K) := by
    have h1 := Finset.sum_le_sum hstep_k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_range_sub'
        (fun k ↦ ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter k ω)
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) K] at h1
    have hy0_eq : (∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter 0 ω)
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) = f y₀ := by
      simp [yIter, zoTrajectory_zero, probReal_univ]
    have hyK_ge : JStar ≤ ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1, f (yIter K ω)
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K := by
      have hyK_cont := continuous_zoTrajectory_batch (K := K) hT hf_true_cont etaBar deltaBar y₀ K
      have hint_K : Integrable (fun ω : Fin K → Metric.sphere (0 : TariffSpace T) 1 ↦
          f (yIter K ω))
          (NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) :=
        (hf_cont.comp hyK_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa [probReal_univ] using
        integral_mono (integrable_const JStar) hint_K (fun ω ↦ hJStar (yIter K ω))
    have hharm := sum_inv_succ_le_one_add_log hK
    have hsum_prod : (∑ k ∈ Finset.range K,
        2 * lTilde ^ 2 * (zoStepSize T etaBar k * (zoPerturbRadius T deltaBar k) ^ 2)) ≤
        2 * lTilde ^ 2 * etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2 * (1 + Real.log K) := by
      simp_rw [zoStepSize_mul_zoPerturbRadius_sq]; rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hc : 0 ≤ 2 * lTilde ^ 2 * (etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2) := by positivity
      calc (2 * lTilde ^ 2) * ((etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2) *
              ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹)
          = (2 * lTilde ^ 2 * (etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2)) *
              ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ := by ring
        _ ≤ (2 * lTilde ^ 2 * (etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2)) * (1 + Real.log K) :=
            mul_le_mul_of_nonneg_left hharm hc
        _ = 2 * lTilde ^ 2 * etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2 * (1 + Real.log K) := by ring
    have hsum_ratio : (∑ k ∈ Finset.range K,
        12 * (zoStepSize T etaBar k / (zoPerturbRadius T deltaBar k) ^ 2) *
          (T : ℝ) ^ 2 * (Cbeta * β) ^ 2) =
        12 * (etaBar / deltaBar ^ 2) * (T : ℝ) ^ 2 * (Cbeta * β) ^ 2 * (K : ℝ) := by
      simp_rw [zoStepSize_div_zoPerturbRadius_sq hT etaBar hdelta.ne']
      simp [mul_comm, mul_left_comm]
    have hsum_sq : (∑ k ∈ Finset.range K,
        2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2 * (zoStepSize T etaBar k) ^ 2) ≤
        2 * lTilde * LTilde ^ 2 * etaBar ^ 2 * (1 + Real.log K) := by
      simp_rw [zoStepSize_sq]; rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      have hTT : (T : ℝ) ^ 2 * (T : ℝ)⁻¹ ^ 2 = 1 := by field_simp [hTpos.ne']
      have hc : 0 ≤ 2 * lTilde * LTilde ^ 2 * etaBar ^ 2 := by positivity
      calc (2 * lTilde * (T : ℝ) ^ 2 * LTilde ^ 2) *
              ((etaBar ^ 2 * ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹) * (T : ℝ)⁻¹ ^ 2)
          = (2 * lTilde * LTilde ^ 2 * etaBar ^ 2) * ((T : ℝ) ^ 2 * (T : ℝ)⁻¹ ^ 2) *
              ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ := by ring
        _ = (2 * lTilde * LTilde ^ 2 * etaBar ^ 2) *
              ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ := by rw [hTT, mul_one]
        _ ≤ (2 * lTilde * LTilde ^ 2 * etaBar ^ 2) * (1 + Real.log K) :=
            mul_le_mul_of_nonneg_left hharm hc
    rw [hy0_eq] at h1; linarith
  have hS_ge : etaBar * Real.sqrt K / (T : ℝ) ≤ ∑ k ∈ Finset.range K, zoStepSize T etaBar k :=
    sum_zoStepSize_ge hT heta hK
  have hdenom_pos : 0 < etaBar * Real.sqrt K / (T : ℝ) := by positivity
  have hnum_nn : 0 ≤ ∑ k ∈ Finset.range K, zoStepSize T etaBar k *
      ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
        ‖gradient f (yIter k ω)‖ ^ 2
          ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (zoStepSize_pos hT heta k).le
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hy0_ge : 0 ≤ f y₀ - JStar := sub_nonneg.mpr (hJStar y₀)
  have hdiv_le : (1 / ∑ k ∈ Finset.range K, zoStepSize T etaBar k) *
        (∑ k ∈ Finset.range K, zoStepSize T etaBar k *
          ∫ ω : Fin K → Metric.sphere (0 : TariffSpace T) 1,
            ‖gradient f (yIter k ω)‖ ^ 2
              ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace T) K) ≤
      (2 * (f y₀ - JStar) +
        2 * lTilde ^ 2 * etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2 * (1 + Real.log K) +
        12 * (etaBar / deltaBar ^ 2) * (T : ℝ) ^ 2 * (Cbeta * β) ^ 2 * (K : ℝ) +
        2 * lTilde * LTilde ^ 2 * etaBar ^ 2 * (1 + Real.log K)) /
      (etaBar * Real.sqrt K / (T : ℝ)) := by
    rw [one_div_mul_eq_div]; exact div_le_div₀ (by positivity) hsum_le hdenom_pos hS_ge
  have hsqrt_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
  have hsqrt_sq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hKpos.le
  rw [zoConvergenceUpperBound_def]; refine hdiv_le.trans_eq ?_
  have ht1 : (2 * (f y₀ - JStar)) / (etaBar * Real.sqrt K / (T : ℝ)) =
      2 * (T : ℝ) * (f y₀ - JStar) / (etaBar * Real.sqrt K) := by
    field_simp [hTpos.ne', heta.ne', hsqrt_ne]
  have ht2 : (2 * lTilde ^ 2 * etaBar * deltaBar ^ 2 * (T : ℝ)⁻¹ ^ 2 * (1 + Real.log K)) /
      (etaBar * Real.sqrt K / (T : ℝ)) =
      2 * lTilde ^ 2 * deltaBar ^ 2 * (1 + Real.log K) / ((T : ℝ) * Real.sqrt K) := by
    field_simp [hTpos.ne', heta.ne', hsqrt_ne]
  have ht3 : (12 * (etaBar / deltaBar ^ 2) * (T : ℝ) ^ 2 * (Cbeta * β) ^ 2 * (K : ℝ)) /
      (etaBar * Real.sqrt K / (T : ℝ)) =
      12 * (T : ℝ) ^ 3 * Cbeta ^ 2 * Real.sqrt K * β ^ 2 / deltaBar ^ 2 := by
    calc (12 * (etaBar / deltaBar ^ 2) * (T : ℝ) ^ 2 * (Cbeta * β) ^ 2 * (K : ℝ)) /
            (etaBar * Real.sqrt K / (T : ℝ))
        = (12 * (etaBar / deltaBar ^ 2) * (T : ℝ) ^ 2 * (Cbeta * β) ^ 2 *
            (Real.sqrt K * Real.sqrt K)) / (etaBar * Real.sqrt K / (T : ℝ)) := by rw [hsqrt_sq]
      _ = 12 * (T : ℝ) ^ 3 * Cbeta ^ 2 * Real.sqrt K * β ^ 2 / deltaBar ^ 2 := by
            field_simp [hTpos.ne', heta.ne', hdelta.ne', hsqrt_ne]
  have ht4 : (2 * lTilde * LTilde ^ 2 * etaBar ^ 2 * (1 + Real.log K)) /
      (etaBar * Real.sqrt K / (T : ℝ)) =
      2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar * (1 + Real.log K) / Real.sqrt K := by
    field_simp [hTpos.ne', heta.ne', hsqrt_ne]
  rw [add_div, add_div, add_div, ht1, ht2, ht3, ht4]

/-- Concrete non-vacuous kernel witness instantiating `theorem1_zo_convergence_bound` on the
compact nonempty-interior polyhedron `[-10, 10]` with `T = 1`, `K = 1`, `A = 1`, `Λ = 1`,
`μ = 1`, `lam = 1`, `β = 1`, `lTilde = 4`, `etaBar = 1 / 8`, `deltaBar = 1`, and `y₀ = onesVec
1`. -/
theorem theorem1_zo_convergence_bound_concrete_witness :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ) (hne : (polyhedron G h).Nonempty)
      (Θ_A : Matrix (Fin 1) (Fin 1) ℝ) (Θ_b : EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ)
      (μ lam yBar β etaBar deltaBar lTilde LTilde Cbeta JStar : ℝ)
      (hβ : 0 < β) (y₀ : TariffSpace 1),
      0 < μ ∧ 0 < lam ∧ 0 < etaBar ∧ 0 < deltaBar ∧ 0 < lTilde ∧
      IsCompact (polyhedron G h) ∧ (interior (polyhedron G h)).Nonempty ∧
      y₀ ≠ 0 ∧
      (1 / ∑ k ∈ Finset.range 1, zoStepSize 1 etaBar k) *
        ∑ k ∈ Finset.range 1, zoStepSize 1 etaBar k *
          ∫ ω : Fin 1 → Metric.sphere (0 : TariffSpace 1) 1,
            ‖gradient (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar)
              (zoTrajectory (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar)
                etaBar deltaBar y₀ (extendBatchDirs (le_refl 1) ω) k)‖ ^ 2
              ∂NonsmoothOptimization.uniformSphereBatchMeasure (TariffSpace 1) 1 ≤
        zoConvergenceUpperBound 1
          (smoothLeaderObj G h hβ Θ_A Θ_b A Λ μ lam yBar y₀)
          JStar lTilde LTilde Cbeta β etaBar deltaBar 1 := by
  let G : Matrix (Fin 2) (Fin 1) ℝ := fun r _ ↦ if r = 0 then 1 else -1
  let h : Fin 2 → ℝ := fun _ ↦ 10
  let Θ_A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Θ_b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y₀ : TariffSpace 1 := onesVec 1
  have hmem_iff (x : EuclideanSpace ℝ (Fin 1)) :
      x ∈ polyhedron G h ↔ -10 ≤ x 0 ∧ x 0 ≤ 10 := by
    rw [mem_polyhedron_iff]
    refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ r ↦ ?_⟩
    · have h0 : x 0 ≤ 10 := by simpa [G, h, mulVec, dotProduct] using hall 0
      have h1 : -x 0 ≤ 10 := by simpa [G, h, mulVec, dotProduct] using hall 1
      exact ⟨by linarith, h0⟩
    · fin_cases r <;> simp [G, h, mulVec, dotProduct] <;> linarith
  have hne : (polyhedron G h).Nonempty := ⟨0, (hmem_iff 0).mpr (by norm_num)⟩
  have hcomp : IsCompact (polyhedron G h) := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron G h, ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨10, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' := (hmem_iff x).mp hx
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]; nlinarith
  have hint : (interior (polyhedron G h)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 5)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : |x 0| ^ 2 ≤ 5 ^ 2 := by
      have hle : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x]
    have hcoord := abs_le.mp (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    exact (hmem_iff x).mpr ⟨by linarith, by linarith⟩
  let x_β : EuclideanSpace ℝ (Fin 1) := softplusProj G h zero_lt_one (-Θ_b)
  let x_star : EuclideanSpace ℝ (Fin 1) := projPolyhedron G h hne (-Θ_b)
  have hsmooth_eq (y : TariffSpace 1) :
      smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 y = 2 * ‖y‖ ^ 2 - ⟪x_β, y⟫ := by
    rw [smoothLeaderObj_def, smoothParamResponse_def, leaderObj_def]
    have harg : eucLin Θ_A y - Θ_b = -Θ_b := by simp [Θ_A]
    have hLA : eucLin (Λ * A) x_β = x_β := by simp [Λ, A]
    have h1 : ⟪onesVec 1, y⟫ ^ 2 = ‖y‖ ^ 2 := by
      rw [inner_onesVec_left, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs]
    rw [harg, show softplusProj G h zero_lt_one (-Θ_b) = x_β from rfl, hLA,
      real_inner_comm y x_β]
    simp only [sub_zero, one_mul, h1]; ring
  have hred_eq (y : TariffSpace 1) :
      reducedLeaderObj G h hne Θ_A Θ_b A Λ 1 1 0 y = 2 * ‖y‖ ^ 2 - ⟪x_star, y⟫ := by
    rw [reducedLeaderObj_def, paramResponse_def, leaderObj_def]
    have harg : eucLin Θ_A y - Θ_b = -Θ_b := by simp [Θ_A]
    have hLA : eucLin (Λ * A) x_star = x_star := by simp [Λ, A]
    have h1 : ⟪onesVec 1, y⟫ ^ 2 = ‖y‖ ^ 2 := by
      rw [inner_onesVec_left, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs]
    rw [harg, show projPolyhedron G h hne (-Θ_b) = x_star from rfl, hLA,
      real_inner_comm y x_star]
    simp only [sub_zero, one_mul, h1]; ring
  have hgrad (y : TariffSpace 1) :
      gradient (smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0) y = (4 : ℝ) • y - x_β := by
    have hfun : smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 =
        fun z : TariffSpace 1 ↦ 2 * ‖z‖ ^ 2 - ⟪x_β, z⟫ := funext hsmooth_eq
    rw [hfun]
    have hq : HasFDerivAt (fun z : TariffSpace 1 ↦ 2 * ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ (TariffSpace 1) ((4 : ℝ) • y)) y := by
      refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (2 : ℝ)).congr_fderiv ?_
      ext d; simp; ring
    have hl : HasFDerivAt (fun z : TariffSpace 1 ↦ ⟪x_β, z⟫)
        (InnerProductSpace.toDual ℝ (TariffSpace 1) x_β) y := by
      have hlin : (fun z : TariffSpace 1 ↦ ⟪x_β, z⟫) = innerSL ℝ x_β := by
        ext z; simp
      rw [hlin]
      exact ((innerSL ℝ x_β).hasFDerivAt (x := y)).congr_fderiv (by ext d; simp)
    have htot : HasGradientAt (fun z : TariffSpace 1 ↦ 2 * ‖z‖ ^ 2 - ⟪x_β, z⟫)
        ((4 : ℝ) • y - x_β) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact hq.sub hl
    exact htot.gradient
  have hgrad_lip : ∀ y₁ y₂ : TariffSpace 1,
      ‖gradient (smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0) y₁ -
        gradient (smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0) y₂‖ ≤
        (4 : ℝ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    rw [hgrad y₁, hgrad y₂, sub_sub_sub_cancel_right, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  let JStar : ℝ := -(‖x_β‖ ^ 2 / 8)
  have hJStar : ∀ y : TariffSpace 1,
      JStar ≤ smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 y := by
    intro y
    rw [hsmooth_eq y]
    have hcs : ⟪x_β, y⟫ ≤ ‖x_β‖ * ‖y‖ := real_inner_le_norm x_β y
    have hsq : 0 ≤ (4 * ‖y‖ - ‖x_β‖) ^ 2 := sq_nonneg _
    dsimp only [JStar]; nlinarith
  have hdiff_le (y : TariffSpace 1) :
      |smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 y -
        reducedLeaderObj G h hne Θ_A Θ_b A Λ 1 1 0 y| ≤ ‖x_β - x_star‖ * ‖y‖ := by
    rw [hsmooth_eq y, hred_eq y,
      show (2 * ‖y‖ ^ 2 - ⟪x_β, y⟫) - (2 * ‖y‖ ^ 2 - ⟪x_star, y⟫) = -⟪x_β - x_star, y⟫ by
        rw [inner_sub_left]; ring, abs_neg]
    exact abs_real_inner_le_norm (x_β - x_star) y
  have hy₀_norm : ‖y₀‖ = 1 := by
    rw [show y₀ = onesVec 1 from rfl, norm_onesVec]; simp
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy₀_norm; norm_num at hy₀_norm
  let Cbeta : ℝ := 2 * ‖x_β - x_star‖
  let LTilde : ℝ := 6 + ‖x_β‖
  have happrox : ∀ (ω : Fin 1 → Metric.sphere (0 : TariffSpace 1) 1) (k : ℕ), k < 1 →
      let yk := zoTrajectory (reducedLeaderObj G h hne Θ_A Θ_b A Λ 1 1 0)
        (1 / 8) 1 y₀ (extendBatchDirs (le_refl 1) ω) k
      let δk := zoPerturbRadius 1 1 k
      |smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 yk -
        reducedLeaderObj G h hne Θ_A Θ_b A Λ 1 1 0 yk| ≤ Cbeta * 1 ∧
      ∀ u : Metric.sphere (0 : TariffSpace 1) 1,
        |smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 (yk + δk • (u : TariffSpace 1)) -
          reducedLeaderObj G h hne Θ_A Θ_b A Λ 1 1 0 (yk + δk • (u : TariffSpace 1))| ≤
          Cbeta * 1 ∧
        |smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 (yk + δk • (u : TariffSpace 1)) -
          smoothLeaderObj G h zero_lt_one Θ_A Θ_b A Λ 1 1 0 yk| ≤ LTilde * δk := by
    intro ω k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    have hδ0 : zoPerturbRadius 1 1 0 = 1 := by simp [zoPerturbRadius_def]
    simp only [zoTrajectory_zero, hδ0, one_smul, mul_one]
    refine ⟨(hdiff_le y₀).trans (by
        rw [hy₀_norm]; dsimp only [Cbeta]; linarith [norm_nonneg (x_β - x_star)]),
      fun u ↦ ?_⟩
    have hu_norm : ‖(u : TariffSpace 1)‖ = 1 := by simp
    have hyu_norm : ‖y₀ + (u : TariffSpace 1)‖ ≤ 2 := by
      calc ‖y₀ + (u : TariffSpace 1)‖ ≤ ‖y₀‖ + ‖(u : TariffSpace 1)‖ := norm_add_le _ _
        _ = 2 := by rw [hy₀_norm, hu_norm]; norm_num
    refine ⟨(hdiff_le _).trans (by dsimp only [Cbeta]; nlinarith [norm_nonneg (x_β - x_star)]), ?_⟩
    rw [hsmooth_eq (y₀ + (u : TariffSpace 1)), hsmooth_eq y₀, norm_add_sq_real, inner_add_right]
    have hrew : (2 * (‖y₀‖ ^ 2 + 2 * ⟪y₀, (u : TariffSpace 1)⟫ + ‖(u : TariffSpace 1)‖ ^ 2) -
        (⟪x_β, y₀⟫ + ⟪x_β, (u : TariffSpace 1)⟫)) - (2 * ‖y₀‖ ^ 2 - ⟪x_β, y₀⟫) =
        4 * ⟪y₀, (u : TariffSpace 1)⟫ + 2 * ‖(u : TariffSpace 1)‖ ^ 2 -
          ⟪x_β, (u : TariffSpace 1)⟫ := by
      ring
    rw [hrew, hu_norm]
    have hb1 : |⟪y₀, (u : TariffSpace 1)⟫| ≤ 1 := by
      simpa [hy₀_norm, hu_norm] using abs_real_inner_le_norm y₀ (u : TariffSpace 1)
    have hb2 : |⟪x_β, (u : TariffSpace 1)⟫| ≤ ‖x_β‖ := by
      simpa [hu_norm] using abs_real_inner_le_norm x_β (u : TariffSpace 1)
    have habs1 := abs_sub (4 * ⟪y₀, (u : TariffSpace 1)⟫ + 2 * (1 : ℝ) ^ 2)
      ⟪x_β, (u : TariffSpace 1)⟫
    have habs2 := abs_add_le (4 * ⟪y₀, (u : TariffSpace 1)⟫) (2 * (1 : ℝ) ^ 2)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (1 : ℝ) ^ 2)] at habs2
    dsimp only [LTilde]; linarith
  exact ⟨G, h, hne, Θ_A, Θ_b, A, Λ, 1, 1, 0, 1, 1 / 8, 1, 4, LTilde, Cbeta, JStar,
    zero_lt_one, y₀, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    hcomp, hint, hy₀_ne,
    theorem1_zo_convergence_bound (le_refl 1) (le_refl 1) G h hne zero_lt_one
      Θ_A Θ_b A Λ 1 1 0 (by norm_num) zero_lt_one (by norm_num)
      (by dsimp only [LTilde]; positivity) (by dsimp only [Cbeta]; positivity)
      (by norm_num) y₀ hgrad_lip hJStar happrox⟩

end Theorem1

/-! ### Part 2: Adaptive Warm-Start Acceptance Rule (Remark 1, Equation (16)) -/

section AdaptiveRestart

/-- Adaptive warm-start restart rule (Equation (16)): accepting candidate
tariff `\hat{y}` with objective value `JHat` for `K₂` restarted iterations with schedules
`(etaBar', deltaBar')` strictly improves the convergence upper bound over continuing for
`K₁ + K₂` total iterations from `J0` with `(etaBar, deltaBar)`. -/
@[nolint defsWithUnderscore]
def satisfiesAdaptiveRestartRule (T : ℕ) (JHat J0 JStar lTilde LTilde Cbeta β
    etaBar' deltaBar' etaBar deltaBar : ℝ) (K₁ K₂ : ℕ) : Prop :=
  zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta β etaBar' deltaBar' K₂ <
    zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta β etaBar deltaBar (K₁ + K₂)

/-- Definitional unfolding of `satisfiesAdaptiveRestartRule`. -/
theorem satisfiesAdaptiveRestartRule_def (T : ℕ) (JHat J0 JStar lTilde LTilde Cbeta β
    etaBar' deltaBar' etaBar deltaBar : ℝ) (K₁ K₂ : ℕ) :
    satisfiesAdaptiveRestartRule T JHat J0 JStar lTilde LTilde Cbeta β
      etaBar' deltaBar' etaBar deltaBar K₁ K₂ =
      (zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta β etaBar' deltaBar' K₂ <
        zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta β etaBar deltaBar (K₁ + K₂)) :=
  (rfl)

/-- Logical characterization of `satisfiesAdaptiveRestartRule`. -/
@[simp, grind =] theorem satisfiesAdaptiveRestartRule_iff {T : ℕ} {JHat J0 JStar lTilde LTilde
    Cbeta β etaBar' deltaBar' etaBar deltaBar : ℝ} {K₁ K₂ : ℕ} :
    satisfiesAdaptiveRestartRule T JHat J0 JStar lTilde LTilde Cbeta β
      etaBar' deltaBar' etaBar deltaBar K₁ K₂ ↔
      zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta β etaBar' deltaBar' K₂ <
        zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta β etaBar deltaBar (K₁ + K₂) :=
  Iff.rfl

/-- At equal remaining horizon (`K₁ = 0`, `1 ≤ K₂`) and identical schedules, any candidate with
strictly lower objective value `JHat < J0` satisfies `satisfiesAdaptiveRestartRule`. -/
theorem satisfiesAdaptiveRestartRule_of_same_horizon {T K₂ : ℕ} (hT : 1 ≤ T) (hK₂ : 1 ≤ K₂)
    {JHat J0 JStar lTilde LTilde Cbeta β etaBar deltaBar : ℝ}
    (heta : 0 < etaBar) (hJ : JHat < J0) :
    satisfiesAdaptiveRestartRule T JHat J0 JStar lTilde LTilde Cbeta β
      etaBar deltaBar etaBar deltaBar 0 K₂ := by
  rw [satisfiesAdaptiveRestartRule_iff, zero_add, zoConvergenceUpperBound_def,
    zoConvergenceUpperBound_def]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hK₂pos : (0 : ℝ) < K₂ := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK₂)
  have hdenom : 0 < etaBar * Real.sqrt K₂ := mul_pos heta (Real.sqrt_pos.mpr hK₂pos)
  have h1 : 2 * (T : ℝ) * (JHat - JStar) / (etaBar * Real.sqrt K₂) <
      2 * (T : ℝ) * (J0 - JStar) / (etaBar * Real.sqrt K₂) := by
    apply div_lt_div_of_pos_right _ hdenom
    have h2T : 0 < 2 * (T : ℝ) := by positivity
    nlinarith
  linarith

/-- Small-`β` stability of Remark 1: whenever the `β = 0` upper bound strictly improves upon
restarting, there exists `β₀ > 0` such that `satisfiesAdaptiveRestartRule` holds for every
`0 < β < β₀`. -/
theorem exists_beta_satisfiesAdaptiveRestartRule {T K₁ K₂ : ℕ}
    {JHat J0 JStar lTilde LTilde Cbeta etaBar' deltaBar' etaBar deltaBar : ℝ}
    (h0 : zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta 0 etaBar' deltaBar' K₂ <
      zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta 0 etaBar deltaBar (K₁ + K₂)) :
    ∃ β₀ > 0, ∀ {β : ℝ}, 0 < β → β < β₀ →
      satisfiesAdaptiveRestartRule T JHat J0 JStar lTilde LTilde Cbeta β
        etaBar' deltaBar' etaBar deltaBar K₁ K₂ := by
  let A : ℝ := 12 * (T : ℝ) ^ 3 * Cbeta ^ 2 * Real.sqrt K₂ / deltaBar' ^ 2
  have hA_nn : 0 ≤ A := by positivity
  let gap : ℝ :=
    zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta 0 etaBar deltaBar (K₁ + K₂) -
      zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta 0 etaBar' deltaBar' K₂
  have hgap : 0 < gap := sub_pos.mpr h0
  refine ⟨Real.sqrt (gap / (A + 1)), Real.sqrt_pos.mpr (by positivity), fun {β} hβ hβ_lt ↦ ?_⟩
  rw [satisfiesAdaptiveRestartRule_iff]
  have hβ_sq : β ^ 2 < gap / (A + 1) := by
    have h1 := Real.sq_sqrt (show 0 ≤ gap / (A + 1) by positivity)
    nlinarith [sq_nonneg β]
  have hA_bound : A * β ^ 2 < gap := by
    have h1 : (A + 1) * β ^ 2 < gap := (lt_div_iff₀' (by positivity)).mp hβ_sq
    nlinarith [sq_nonneg β]
  have h_lhs : zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta β etaBar' deltaBar' K₂ =
      zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta 0 etaBar' deltaBar' K₂ +
        A * β ^ 2 := by
    simp only [zoConvergenceUpperBound_def, A]; ring
  have h_rhs : zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta 0 etaBar deltaBar (K₁ + K₂) ≤
      zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta β etaBar deltaBar (K₁ + K₂) := by
    simp only [zoConvergenceUpperBound_def, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
    have hnonneg : 0 ≤ 12 * (T : ℝ) ^ 3 * Cbeta ^ 2 * Real.sqrt (K₁ + K₂ : ℕ) * β ^ 2 /
        deltaBar ^ 2 := by positivity
    linarith
  dsimp [gap] at hA_bound
  linarith

private lemma one_add_log_le_one_add_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 1 + 2 * Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← hsq, Real.log_pow]; norm_num
  have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  linarith

private lemma inv_sqrt_sub_inv_sqrt_add_le {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) :
    (Real.sqrt x)⁻¹ - (Real.sqrt (x + h))⁻¹ ≤ h / (2 * x * Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have hxh_pos : 0 < x + h := by linarith
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsxh_pos : 0 < Real.sqrt (x + h) := Real.sqrt_pos.mpr hxh_pos
  have hs_le : Real.sqrt x ≤ Real.sqrt (x + h) := Real.sqrt_le_sqrt (by linarith)
  have hsum_pos : 0 < Real.sqrt (x + h) + Real.sqrt x := by linarith
  have hdiff_id : Real.sqrt (x + h) - Real.sqrt x = h / (Real.sqrt (x + h) + Real.sqrt x) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt hx_pos.le, Real.sq_sqrt hxh_pos.le]
  have hfrac_eq : (Real.sqrt x)⁻¹ - (Real.sqrt (x + h))⁻¹ =
      h / ((Real.sqrt (x + h) + Real.sqrt x) * Real.sqrt x * Real.sqrt (x + h)) := by
    calc (Real.sqrt x)⁻¹ - (Real.sqrt (x + h))⁻¹
        = (Real.sqrt (x + h) - Real.sqrt x) / (Real.sqrt x * Real.sqrt (x + h)) := by
            field_simp [hsx_pos.ne', hsxh_pos.ne']
      _ = h / ((Real.sqrt (x + h) + Real.sqrt x) * Real.sqrt x * Real.sqrt (x + h)) := by
            rw [hdiff_id, div_div]; ring
  have hden_ge : 2 * x * Real.sqrt x ≤
      (Real.sqrt (x + h) + Real.sqrt x) * Real.sqrt x * Real.sqrt (x + h) := by
    have h1 : 2 * Real.sqrt x ≤ Real.sqrt (x + h) + Real.sqrt x := by linarith
    have h2 : (2 * Real.sqrt x) * Real.sqrt x * Real.sqrt x ≤
        (Real.sqrt (x + h) + Real.sqrt x) * Real.sqrt x * Real.sqrt (x + h) := by gcongr
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    calc 2 * x * Real.sqrt x = 2 * (Real.sqrt x * Real.sqrt x) * Real.sqrt x := by rw [hsq]
      _ ≤ (Real.sqrt (x + h) + Real.sqrt x) * Real.sqrt x * Real.sqrt (x + h) := by linarith [h2]
  rw [hfrac_eq]
  exact div_le_div_of_nonneg_left hh (by positivity) hden_ge

private lemma u24_log_diff_le {K₁ K₂ : ℕ} (hK₂ : 1 ≤ K₂) {c₂₄' c₂₄ : ℝ} (hc24_nn : 0 ≤ c₂₄)
    (hc24_le : c₂₄' ≤ c₂₄) :
    c₂₄' * (1 + Real.log (K₂ : ℝ)) * (Real.sqrt (K₂ : ℝ))⁻¹ -
      c₂₄ * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) * (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ ≤
      (3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ))) * (Real.sqrt (K₂ : ℝ))⁻¹ := by
  have hx : (1 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂
  have hx_pos : (0 : ℝ) < (K₂ : ℝ) := by linarith
  have hsx_pos : 0 < Real.sqrt (K₂ : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hsxh_pos : 0 < Real.sqrt ((K₁ + K₂ : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; linarith)
  have hinv_diff : (Real.sqrt (K₂ : ℝ))⁻¹ - (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ ≤
      (K₁ : ℝ) / (2 * (K₂ : ℝ) * Real.sqrt (K₂ : ℝ)) := by
    have hcast : ((K₁ + K₂ : ℕ) : ℝ) = (K₂ : ℝ) + (K₁ : ℝ) := by push_cast; ring
    rw [hcast]; exact inv_sqrt_sub_inv_sqrt_add_le hx (Nat.cast_nonneg K₁)
  have hlog_mono : 1 + Real.log (K₂ : ℝ) ≤ 1 + Real.log ((K₁ + K₂ : ℕ) : ℝ) := by
    have hle : (K₂ : ℝ) ≤ ((K₁ + K₂ : ℕ) : ℝ) := by push_cast; linarith
    linarith [Real.log_le_log hx_pos hle]
  have hlog_nn : 0 ≤ 1 + Real.log (K₂ : ℝ) := by linarith [Real.log_nonneg hx]
  have hc_step : c₂₄' * (1 + Real.log (K₂ : ℝ)) * (Real.sqrt (K₂ : ℝ))⁻¹ ≤
      c₂₄ * (1 + Real.log (K₂ : ℝ)) * (Real.sqrt (K₂ : ℝ))⁻¹ := by gcongr
  have hs1 : c₂₄ * (1 + Real.log (K₂ : ℝ)) * (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ ≤
      c₂₄ * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) * (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ := by gcongr
  have hs2 : c₂₄ * (1 + Real.log (K₂ : ℝ)) *
        ((Real.sqrt (K₂ : ℝ))⁻¹ - (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹) ≤
      c₂₄ * (1 + 2 * Real.sqrt (K₂ : ℝ)) * ((K₁ : ℝ) / (2 * (K₂ : ℝ) * Real.sqrt (K₂ : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (one_add_log_le_one_add_two_sqrt hx) hc24_nn)
      hinv_diff (sub_nonneg.mpr (inv_anti₀ hsx_pos (Real.sqrt_le_sqrt (by push_cast; linarith))))
      (by positivity)
  have hs3 : (1 + 2 * Real.sqrt (K₂ : ℝ)) / (K₂ : ℝ) ≤ 3 / Real.sqrt (K₂ : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (K₂ : ℝ) := Real.one_le_sqrt.mpr hx
    have hsq : Real.sqrt (K₂ : ℝ) * Real.sqrt (K₂ : ℝ) = (K₂ : ℝ) := Real.mul_self_sqrt hx_pos.le
    rw [div_le_div_iff₀ hx_pos hsx_pos]
    calc (1 + 2 * Real.sqrt (K₂ : ℝ)) * Real.sqrt (K₂ : ℝ)
        = Real.sqrt (K₂ : ℝ) + 2 * (Real.sqrt (K₂ : ℝ) * Real.sqrt (K₂ : ℝ)) := by ring
      _ = Real.sqrt (K₂ : ℝ) + 2 * (K₂ : ℝ) := by rw [hsq]
      _ ≤ 3 * (K₂ : ℝ) := by nlinarith
  have hs4 : c₂₄ * (1 + 2 * Real.sqrt (K₂ : ℝ)) *
        ((K₁ : ℝ) / (2 * (K₂ : ℝ) * Real.sqrt (K₂ : ℝ))) ≤
      (3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ))) * (Real.sqrt (K₂ : ℝ))⁻¹ := by
    have hid1 : c₂₄ * (1 + 2 * Real.sqrt (K₂ : ℝ)) *
          ((K₁ : ℝ) / (2 * (K₂ : ℝ) * Real.sqrt (K₂ : ℝ))) =
        (c₂₄ * (K₁ : ℝ) / 2) * ((1 + 2 * Real.sqrt (K₂ : ℝ)) / (K₂ : ℝ)) *
          (Real.sqrt (K₂ : ℝ))⁻¹ := by ring
    have hid2 : (3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ))) * (Real.sqrt (K₂ : ℝ))⁻¹ =
        (c₂₄ * (K₁ : ℝ) / 2) * (3 / Real.sqrt (K₂ : ℝ)) * (Real.sqrt (K₂ : ℝ))⁻¹ := by ring
    rw [hid1, hid2]; gcongr
  linarith

private lemma zero_beta_upperBound_lt_of_sqrt_gt_general {T K₁ K₂ : ℕ} (hT : 1 ≤ T)
    (hK₂ : 1 ≤ K₂) {JHat J0 JStar lTilde LTilde Cbeta etaBar' deltaBar' etaBar deltaBar : ℝ}
    (_heta' : 0 < etaBar') (heta : 0 < etaBar) (_hl : 0 ≤ lTilde)
    (_hJStar : JStar ≤ JHat) (hJ0 : JStar ≤ J0)
    (hc24_le : 2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar' ≤
      2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar)
    (hgap1 : 0 < (2 * (T : ℝ) / etaBar) * (J0 - JStar) -
      (2 * (T : ℝ) / etaBar') * (JHat - JStar))
    (hsqrt_gt : ((2 * (T : ℝ) / etaBar) * (J0 - JStar) * (K₁ : ℝ) +
        3 * (2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
          2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar) * (K₁ : ℝ) + 1) /
      ((2 * (T : ℝ) / etaBar) * (J0 - JStar) -
        (2 * (T : ℝ) / etaBar') * (JHat - JStar)) < Real.sqrt (K₂ : ℝ)) :
    zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta 0 etaBar' deltaBar' K₂ <
      zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta 0 etaBar deltaBar (K₁ + K₂) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hx : (1 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂
  have hx_pos : (0 : ℝ) < (K₂ : ℝ) := by linarith
  have hsx_pos : 0 < Real.sqrt (K₂ : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hinv_diff : (Real.sqrt (K₂ : ℝ))⁻¹ - (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ ≤
      (K₁ : ℝ) / (2 * (K₂ : ℝ) * Real.sqrt (K₂ : ℝ)) := by
    have hcast : ((K₁ + K₂ : ℕ) : ℝ) = (K₂ : ℝ) + (K₁ : ℝ) := by push_cast; ring
    rw [hcast]; exact inv_sqrt_sub_inv_sqrt_add_le hx (Nat.cast_nonneg K₁)
  set c₁' : ℝ := 2 * (T : ℝ) / etaBar'
  set c₁ : ℝ := 2 * (T : ℝ) / etaBar
  set c₂₄' : ℝ := 2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
    2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar'
  set c₂₄ : ℝ := 2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
    2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar
  have hc₁ : 0 < c₁ := by positivity
  have hc₂₄ : 0 ≤ c₂₄ := by positivity
  have hgap1' : 0 < c₁ * (J0 - JStar) - c₁' * (JHat - JStar) := hgap1
  have hM : 0 ≤ J0 - JStar := sub_nonneg.mpr hJ0
  have h_u1 : (c₁ * (J0 - JStar) - c₁' * (JHat - JStar) -
        c₁ * (J0 - JStar) * (K₁ : ℝ) / (2 * (K₂ : ℝ))) * (Real.sqrt (K₂ : ℝ))⁻¹ ≤
      2 * (T : ℝ) * (J0 - JStar) / (etaBar * Real.sqrt ((K₁ + K₂ : ℕ) : ℝ)) -
        2 * (T : ℝ) * (JHat - JStar) / (etaBar' * Real.sqrt (K₂ : ℝ)) := by
    have hrew1 : 2 * (T : ℝ) * (J0 - JStar) / (etaBar * Real.sqrt ((K₁ + K₂ : ℕ) : ℝ)) =
        c₁ * (J0 - JStar) * (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ := by dsimp [c₁]; ring
    have hrew2 : 2 * (T : ℝ) * (JHat - JStar) / (etaBar' * Real.sqrt (K₂ : ℝ)) =
        c₁' * (JHat - JStar) * (Real.sqrt (K₂ : ℝ))⁻¹ := by dsimp [c₁']; ring
    rw [hrew1, hrew2]
    have hb := mul_le_mul_of_nonneg_left hinv_diff (by positivity : 0 ≤ c₁ * (J0 - JStar))
    have hid : c₁ * (J0 - JStar) * ((K₁ : ℝ) / (2 * (K₂ : ℝ) * Real.sqrt (K₂ : ℝ))) =
        (c₁ * (J0 - JStar) * (K₁ : ℝ) / (2 * (K₂ : ℝ))) * (Real.sqrt (K₂ : ℝ))⁻¹ := by ring
    linarith
  have h_u24 := u24_log_diff_le (K₁ := K₁) hK₂ hc₂₄ hc24_le
  have hB_lt : c₁ * (J0 - JStar) * (K₁ : ℝ) + 3 * c₂₄ * (K₁ : ℝ) + 1 <
      (c₁ * (J0 - JStar) - c₁' * (JHat - JStar)) * Real.sqrt (K₂ : ℝ) :=
    ((div_lt_iff₀ hgap1').mp hsqrt_gt).trans_eq (mul_comm _ _)
  have hB_div : (c₁ * (J0 - JStar) * (K₁ : ℝ) + 3 * c₂₄ * (K₁ : ℝ) + 1) / Real.sqrt (K₂ : ℝ) <
      c₁ * (J0 - JStar) - c₁' * (JHat - JStar) := (div_lt_iff₀ hsx_pos).mpr hB_lt
  have h1 : c₁ * (J0 - JStar) * (K₁ : ℝ) / (2 * (K₂ : ℝ)) ≤
      c₁ * (J0 - JStar) * (K₁ : ℝ) / Real.sqrt (K₂ : ℝ) := by
    have hsqrt_le : Real.sqrt (K₂ : ℝ) ≤ 2 * (K₂ : ℝ) := by
      have h1 : Real.sqrt (K₂ : ℝ) ≤ (K₂ : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩
      linarith
    exact div_le_div_of_nonneg_left (by positivity) hsx_pos hsqrt_le
  have h2 : 3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ)) ≤
      3 * c₂₄ * (K₁ : ℝ) / Real.sqrt (K₂ : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsx_pos (by linarith)
  have hnet_pos : 0 < c₁ * (J0 - JStar) - c₁' * (JHat - JStar) -
      c₁ * (J0 - JStar) * (K₁ : ℝ) / (2 * (K₂ : ℝ)) -
      3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ)) := by
    rw [add_div, add_div] at hB_div
    have hpos_inv : 0 < 1 / Real.sqrt (K₂ : ℝ) := by positivity
    linarith
  have hprod_pos : 0 < (c₁ * (J0 - JStar) - c₁' * (JHat - JStar) -
      c₁ * (J0 - JStar) * (K₁ : ℝ) / (2 * (K₂ : ℝ)) -
      3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ))) * (Real.sqrt (K₂ : ℝ))⁻¹ :=
    mul_pos hnet_pos (inv_pos.mpr hsx_pos)
  have ha : 2 * lTilde ^ 2 * deltaBar' ^ 2 * (1 + Real.log (K₂ : ℝ)) /
        ((T : ℝ) * Real.sqrt (K₂ : ℝ)) +
      2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar' * (1 + Real.log (K₂ : ℝ)) /
        Real.sqrt (K₂ : ℝ) = c₂₄' * (1 + Real.log (K₂ : ℝ)) * (Real.sqrt (K₂ : ℝ))⁻¹ := by
    dsimp [c₂₄']; ring
  have hb : 2 * lTilde ^ 2 * deltaBar ^ 2 * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) /
        ((T : ℝ) * Real.sqrt ((K₁ + K₂ : ℕ) : ℝ)) +
      2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) /
        Real.sqrt ((K₁ + K₂ : ℕ) : ℝ) =
      c₂₄ * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) * (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ := by
    dsimp [c₂₄]; ring
  simp only [zoConvergenceUpperBound_def, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
  linarith

private lemma zero_beta_upperBound_lt_of_c24_lt {T K₁ K₂ : ℕ} (hT : 1 ≤ T) (hK₂ : 1 ≤ K₂)
    {JHat J0 JStar lTilde LTilde Cbeta etaBar' deltaBar' etaBar deltaBar : ℝ}
    (_heta' : 0 < etaBar') (_heta : 0 < etaBar) (hl : 0 ≤ lTilde) (hJ0 : JStar ≤ J0)
    (hc24_lt : 2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar' <
      2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar)
    (hlog_gt : (3 * (2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar) * (K₁ : ℝ) / 2 +
        max ((2 * (T : ℝ) / etaBar') * (JHat - JStar)) 0) /
      ((2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
          2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar) -
        (2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
          2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar')) < 1 + Real.log (K₂ : ℝ)) :
    zoConvergenceUpperBound T JHat JStar lTilde LTilde Cbeta 0 etaBar' deltaBar' K₂ <
      zoConvergenceUpperBound T J0 JStar lTilde LTilde Cbeta 0 etaBar deltaBar (K₁ + K₂) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hx : (1 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂
  have hx_pos : (0 : ℝ) < (K₂ : ℝ) := by linarith
  have hsx_pos : 0 < Real.sqrt (K₂ : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hsx_one : (1 : ℝ) ≤ Real.sqrt (K₂ : ℝ) := Real.one_le_sqrt.mpr hx
  have hsxh_pos : 0 < Real.sqrt ((K₁ + K₂ : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; linarith)
  set c₁' : ℝ := 2 * (T : ℝ) / etaBar'
  set c₂₄' : ℝ := 2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
    2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar'
  set c₂₄ : ℝ := 2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
    2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar
  have hgap : 0 < c₂₄ - c₂₄' := sub_pos.mpr hc24_lt
  have hu1_rhs : 0 ≤ 2 * (T : ℝ) * (J0 - JStar) / (etaBar * Real.sqrt ((K₁ + K₂ : ℕ) : ℝ)) := by
    have : 0 ≤ J0 - JStar := sub_nonneg.mpr hJ0
    positivity
  have hc₂₄_nn : 0 ≤ c₂₄ := by positivity
  have hu24_base := u24_log_diff_le (K₁ := K₁) hK₂ hc₂₄_nn le_rfl
  have hlog_nn : 0 ≤ 1 + Real.log (K₂ : ℝ) := by linarith [Real.log_nonneg hx]
  have hs5 : 3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ)) ≤ 3 * c₂₄ * (K₁ : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hs6 : (3 * c₂₄ * (K₁ : ℝ) / (2 * Real.sqrt (K₂ : ℝ))) * (Real.sqrt (K₂ : ℝ))⁻¹ ≤
      (3 * c₂₄ * (K₁ : ℝ) / 2) * (Real.sqrt (K₂ : ℝ))⁻¹ := by gcongr
  have hlog_mul : 3 * c₂₄ * (K₁ : ℝ) / 2 + max (c₁' * (JHat - JStar)) 0 <
      (c₂₄ - c₂₄') * (1 + Real.log (K₂ : ℝ)) :=
    ((div_lt_iff₀ hgap).mp hlog_gt).trans_eq (mul_comm _ _)
  have hnet_pos : 0 < (c₂₄ - c₂₄') * (1 + Real.log (K₂ : ℝ)) -
      3 * c₂₄ * (K₁ : ℝ) / 2 - c₁' * (JHat - JStar) := by
    have hmax := le_max_left (c₁' * (JHat - JStar)) 0
    linarith
  have hprod_pos : 0 < ((c₂₄ - c₂₄') * (1 + Real.log (K₂ : ℝ)) -
      3 * c₂₄ * (K₁ : ℝ) / 2 - c₁' * (JHat - JStar)) * (Real.sqrt (K₂ : ℝ))⁻¹ :=
    mul_pos hnet_pos (inv_pos.mpr hsx_pos)
  have ha : 2 * lTilde ^ 2 * deltaBar' ^ 2 * (1 + Real.log (K₂ : ℝ)) /
        ((T : ℝ) * Real.sqrt (K₂ : ℝ)) +
      2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar' * (1 + Real.log (K₂ : ℝ)) /
        Real.sqrt (K₂ : ℝ) = c₂₄' * (1 + Real.log (K₂ : ℝ)) * (Real.sqrt (K₂ : ℝ))⁻¹ := by
    dsimp [c₂₄']; ring
  have hb : 2 * lTilde ^ 2 * deltaBar ^ 2 * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) /
        ((T : ℝ) * Real.sqrt ((K₁ + K₂ : ℕ) : ℝ)) +
      2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) /
        Real.sqrt ((K₁ + K₂ : ℕ) : ℝ) =
      c₂₄ * (1 + Real.log ((K₁ + K₂ : ℕ) : ℝ)) * (Real.sqrt ((K₁ + K₂ : ℕ) : ℝ))⁻¹ := by
    dsimp [c₂₄]; ring
  have hc1 : 2 * (T : ℝ) * (JHat - JStar) / (etaBar' * Real.sqrt (K₂ : ℝ)) =
      c₁' * (JHat - JStar) * (Real.sqrt (K₂ : ℝ))⁻¹ := by
    dsimp [c₁']; ring
  simp only [zoConvergenceUpperBound_def, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
  linarith

/-- **General Adaptive Restart Threshold (Remark 1, Equation (16))**:
For general schedules `(etaBar', deltaBar')` and `(etaBar, deltaBar)` satisfying either strictly
smaller asymptotic log-coefficient `c₂₄' < c₂₄` or `c₂₄' ≤ c₂₄` with strictly smaller normalized
initial residual `(JHat - JStar) / etaBar' < (J0 - JStar) / etaBar`, there exists a threshold
`K₂₀ ≥ 1` such that for every `K₂ ≥ K₂₀` and sufficiently small `β > 0`,
`satisfiesAdaptiveRestartRule` holds. -/
theorem exists_adaptiveRestart_threshold_of_general {T : ℕ} (hT : 1 ≤ T)
    {JHat J0 JStar lTilde LTilde Cbeta etaBar' deltaBar' etaBar deltaBar : ℝ}
    (heta' : 0 < etaBar') (_hdelta' : 0 < deltaBar')
    (heta : 0 < etaBar) (_hdelta : 0 < deltaBar)
    (hl : 0 ≤ lTilde) (hJ0 : JStar ≤ J0)
    (hcond : (2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar' <
      2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar) ∨
      (2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
          2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar' ≤
        2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
          2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar ∧
        JStar ≤ JHat ∧ (JHat - JStar) / etaBar' < (J0 - JStar) / etaBar))
    (K₁ : ℕ) :
    ∃ K₂₀ : ℕ, 1 ≤ K₂₀ ∧
      ∀ {K₂ : ℕ}, K₂₀ ≤ K₂ → ∃ β₀ > 0, ∀ {β : ℝ}, 0 < β → β < β₀ →
        satisfiesAdaptiveRestartRule T JHat J0 JStar lTilde LTilde Cbeta β
          etaBar' deltaBar' etaBar deltaBar K₁ K₂ := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  rcases hcond with hc24_lt | ⟨hc24_le, hJStar, hratio_lt⟩
  · set c₁' : ℝ := 2 * (T : ℝ) / etaBar'
    set c₂₄' : ℝ := 2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) +
      2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar'
    set c₂₄ : ℝ := 2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
      2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar
    have hgap : 0 < c₂₄ - c₂₄' := sub_pos.mpr hc24_lt
    let M : ℝ := (3 * c₂₄ * (K₁ : ℝ) / 2 + max (c₁' * (JHat - JStar)) 0) / (c₂₄ - c₂₄')
    refine ⟨Nat.ceil (Real.exp M) + 1, Nat.le_add_left 1 _, fun {K₂} hK₂ ↦ ?_⟩
    have hK₂_one : 1 ≤ K₂ := le_trans (Nat.le_add_left 1 _) hK₂
    have hK₂_gt : Real.exp M < (K₂ : ℝ) := by
      have hceil : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
      have hle : ((Nat.ceil (Real.exp M) + 1 : ℕ) : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂
      push_cast at hle; linarith
    have hlog_gt : M < 1 + Real.log (K₂ : ℝ) := by
      have h1 : M < Real.log (K₂ : ℝ) := by
        rw [← Real.log_exp M]
        exact Real.log_lt_log (Real.exp_pos M) hK₂_gt
      linarith
    exact exists_beta_satisfiesAdaptiveRestartRule
      (zero_beta_upperBound_lt_of_c24_lt hT hK₂_one heta' heta hl hJ0 hc24_lt hlog_gt)
  · have hgap1 : 0 < (2 * (T : ℝ) / etaBar) * (J0 - JStar) -
        (2 * (T : ℝ) / etaBar') * (JHat - JStar) := by
      have h2T : 0 < 2 * (T : ℝ) := by positivity
      have hid : (2 * (T : ℝ) / etaBar) * (J0 - JStar) -
          (2 * (T : ℝ) / etaBar') * (JHat - JStar) =
          (2 * (T : ℝ)) * ((J0 - JStar) / etaBar - (JHat - JStar) / etaBar') := by ring
      rw [hid]
      exact mul_pos h2T (sub_pos.mpr hratio_lt)
    let R : ℝ := ((2 * (T : ℝ) / etaBar) * (J0 - JStar) * (K₁ : ℝ) +
        3 * (2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
          2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar) * (K₁ : ℝ) + 1) /
      ((2 * (T : ℝ) / etaBar) * (J0 - JStar) -
        (2 * (T : ℝ) / etaBar') * (JHat - JStar))
    have hR_nn : 0 ≤ R := by
      have hnum : 0 ≤ (2 * (T : ℝ) / etaBar) * (J0 - JStar) * (K₁ : ℝ) +
          3 * (2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) +
            2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar) * (K₁ : ℝ) + 1 := by
        have : 0 ≤ J0 - JStar := sub_nonneg.mpr hJ0
        positivity
      exact div_nonneg hnum hgap1.le
    refine ⟨Nat.ceil (R ^ 2) + 1, Nat.le_add_left 1 _, fun {K₂} hK₂ ↦ ?_⟩
    have hK₂_one : 1 ≤ K₂ := le_trans (Nat.le_add_left 1 _) hK₂
    have hK₂_gt : R ^ 2 < (K₂ : ℝ) := by
      have hceil : R ^ 2 ≤ (Nat.ceil (R ^ 2) : ℝ) := Nat.le_ceil _
      have hle : ((Nat.ceil (R ^ 2) + 1 : ℕ) : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂
      push_cast at hle; linarith
    have hsqrt_gt : R < Real.sqrt (K₂ : ℝ) := by
      rw [← Real.sqrt_sq hR_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hK₂_gt
    exact exists_beta_satisfiesAdaptiveRestartRule
      (zero_beta_upperBound_lt_of_sqrt_gt_general hT hK₂_one heta' heta hl hJStar hJ0
        hc24_le hgap1 hsqrt_gt)

/-- **Existence of Adaptive Restart Iteration Threshold `K_2` (Remark 1, Equation (16))**:
Given any candidate tariff `\hat{y}` achieving strictly lower objective value `JHat < J0`
(`JStar ≤ JHat`) and smaller restart schedules `0 < etaBar' ≤ etaBar`, `0 < deltaBar' ≤ deltaBar`,
for any prior iteration count `K₁`, there exists a minimum restart horizon `K₂₀ ≥ 1` such that for
every `K₂ ≥ K₂₀` and sufficiently small `β > 0`, `satisfiesAdaptiveRestartRule` holds. -/
theorem exists_adaptiveRestart_threshold {T : ℕ} (hT : 1 ≤ T)
    {JHat J0 JStar lTilde LTilde Cbeta etaBar' deltaBar' etaBar deltaBar : ℝ}
    (heta' : 0 < etaBar') (hdelta' : 0 < deltaBar')
    (heta : 0 < etaBar) (hdelta : 0 < deltaBar)
    (hl : 0 < lTilde) (hLT : 0 < LTilde)
    (heta_le : etaBar' ≤ etaBar) (hdelta_le : deltaBar' ≤ deltaBar)
    (hJStar : JStar ≤ JHat) (hJ : JHat < J0) (K₁ : ℕ) :
    ∃ K₂₀ : ℕ, 1 ≤ K₂₀ ∧
      ∀ {K₂ : ℕ}, K₂₀ ≤ K₂ → ∃ β₀ > 0, ∀ {β : ℝ}, 0 < β → β < β₀ →
        satisfiesAdaptiveRestartRule T JHat J0 JStar lTilde LTilde Cbeta β
          etaBar' deltaBar' etaBar deltaBar K₁ K₂ := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hJ0 : JStar ≤ J0 := hJStar.trans hJ.le
  refine exists_adaptiveRestart_threshold_of_general hT heta' hdelta' heta hdelta hl.le hJ0 ?_ K₁
  rcases eq_or_lt_of_le heta_le with rfl | heta_lt
  · rcases eq_or_lt_of_le hdelta_le with rfl | hdelta_lt
    · refine Or.inr ⟨le_rfl, hJStar, ?_⟩
      exact div_lt_div_of_pos_right (by linarith) heta
    · refine Or.inl ?_
      have hsq : deltaBar' ^ 2 < deltaBar ^ 2 := by nlinarith
      have h1 : 2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) <
          2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq (by positivity)) hTpos
      linarith
  · refine Or.inl ?_
    have hsq : deltaBar' ^ 2 ≤ deltaBar ^ 2 := by nlinarith
    have h1 : 2 * lTilde ^ 2 * deltaBar' ^ 2 / (T : ℝ) ≤
        2 * lTilde ^ 2 * deltaBar ^ 2 / (T : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hTpos.le
    have hcoef2 : 0 < 2 * (T : ℝ) * LTilde ^ 2 * lTilde := by positivity
    have h2 : 2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar' <
        2 * (T : ℝ) * LTilde ^ 2 * lTilde * etaBar :=
      mul_lt_mul_of_pos_left heta_lt hcoef2
    linarith

/-- Equal-schedule specialization of `exists_adaptiveRestart_threshold` (without requiring
`0 < LTilde`): when `etaBar' = etaBar`, `deltaBar' = deltaBar`, and `JHat < J0`, there exists a
threshold `K₂₀ ≥ 1` such that `satisfiesAdaptiveRestartRule` holds for all `K₂ ≥ K₂₀` and
sufficiently small `β > 0`. -/
theorem exists_adaptiveRestart_threshold_of_eq {T : ℕ} (hT : 1 ≤ T)
    {JHat J0 JStar lTilde LTilde Cbeta etaBar deltaBar : ℝ}
    (heta : 0 < etaBar) (hdelta : 0 < deltaBar) (hl : 0 < lTilde)
    (hJStar : JStar ≤ JHat) (hJ : JHat < J0) (K₁ : ℕ) :
    ∃ K₂₀ : ℕ, 1 ≤ K₂₀ ∧
      ∀ {K₂ : ℕ}, K₂₀ ≤ K₂ → ∃ β₀ > 0, ∀ {β : ℝ}, 0 < β → β < β₀ →
        satisfiesAdaptiveRestartRule T JHat J0 JStar lTilde LTilde Cbeta β
          etaBar deltaBar etaBar deltaBar K₁ K₂ :=
  exists_adaptiveRestart_threshold_of_general hT heta hdelta heta hdelta hl.le
    (hJStar.trans hJ.le) (Or.inr ⟨le_rfl, hJStar, div_lt_div_of_pos_right (by linarith) heta⟩) K₁

end AdaptiveRestart

end Papers.arxiv_2605_00588
