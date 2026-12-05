/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.OptimalDiffusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Entropy Dissipation and Optimal Control Energy Bound (`Theorem \ref{main_value}`)

Proves the 1D-calculus entropy-dissipation bound for the optimal Markov feedback control
`u^*(s, ω) = u_λ^*(s, X^*_s(ω))` under the tilted Wiener measure `Q^*` on `CanonWienerSpace d`,
yielding product-space `L²` integrability of `u^*` and the exact upper bound
`J^λ_{t₀, x}(u^*) ≤ V_λ(t₀, x)`.

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `integrable_optControl_norm_sq`: product-space `L²` integrability and entropy-dissipation bound
  `∫ ‖u^*‖² ≤ 4β E_{Q^*}[log D]`.
* `integrable_optControl_coord_sq`: coordinate-wise `L²` integrability required for admissibility.
* `finiteHorizonCost_optProcess_le`: attainment upper bound `J^λ_{t₀, x}(u^*) ≤ V_λ(t₀, x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace

section EntropyDissipation

variable {d : ℕ}

private lemma norm_iteratedFDeriv_two_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]

private lemma integrable_norm_iteratedFDeriv_diffHeatKernel_mul_quad {β r : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ m (fun z ↦ diffHeatKernel β r (z - x)) y‖ * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) (mul_pos hβ hr) m 2
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ m (fun z ↦ diffHeatKernel β r (z - x)) y‖ * (1 + ‖y‖ ^ 2) :=
    (((contDiff_diffHeatKernel (d := d) (k := m) β r).comp
      (contDiff_id.sub contDiff_const)).iteratedFDeriv_right (m := 0) (by simp)).continuous.norm.mul
      (continuous_const.add (continuous_norm.pow 2))
  set A : ℝ := 2 * (1 + ‖x‖ ^ 2) * C
  refine (((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
      (by positivity : 0 < 2 * (β * r))).comp_sub_right x).const_mul A).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hid : iteratedFDeriv ℝ m (fun z ↦ diffHeatKernel β r (z - x)) y =
      iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r (z - x)) =
        fun z ↦ TauCeti.heatKernel (β * r) (z - x) := funext fun z ↦ diffHeatKernel_def β r (z - x)
    rw [hfun, iteratedFDeriv_comp_sub]
  have hquad : 1 + ‖y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y - x‖) ^ 2 := by
    have htr : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    have hsq : ‖y‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
      have : ‖y‖ ^ 2 ≤ (‖y - x‖ + ‖x‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖y - x‖ - ‖x‖)]
    nlinarith [norm_nonneg (y - x), sq_nonneg ‖x‖, sq_nonneg ‖y - x‖]
  rw [Real.norm_of_nonneg (by positivity), hid]
  calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x)‖ * (1 + ‖y‖ ^ 2)
      ≤ ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x)‖ *
          (2 * (1 + ‖x‖ ^ 2) * (1 + ‖y - x‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (norm_nonneg _)
    _ = 2 * (1 + ‖x‖ ^ 2) *
          ((1 + ‖y - x‖) ^ 2 * ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x)‖) := by
        ring
    _ ≤ 2 * (1 + ‖x‖ ^ 2) * (C * TauCeti.heatKernel (2 * (β * r)) (y - x)) :=
        mul_le_mul_of_nonneg_left (hC (y - x)) (by positivity)
    _ = A * TauCeti.heatKernel (2 * (β * r)) (y - x) := by dsimp only [A]; ring

private def entropyFun (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  (1 / hLambda f T β lam t₀ x) *
    ∫ y, diffHeatKernel β r (y - x) * hLambda f T β lam (t₀ + r) y *
      Real.log (hLambda f T β lam (t₀ + r) y)

private lemma hasDerivAt_entropyFun_raw {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t₀ : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀T : t₀ + r₀ < T) :
    HasDerivAt (entropyFun f T β lam t₀ x)
      ((1 / hLambda f T β lam t₀ x) *
        ∫ y, (β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r₀)) (y - x) *
            (hLambda f T β lam (t₀ + r₀) y * Real.log (hLambda f T β lam (t₀ + r₀) y)) +
          diffHeatKernel β r₀ (y - x) * (-β * Δ (hLambda f T β lam (t₀ + r₀)) y) *
            (Real.log (hLambda f T β lam (t₀ + r₀) y) + 1))) r₀ := by
  have ht₀T : t₀ < T := by linarith
  have hh0_pos : 0 < hLambda f T β lam t₀ x := hLambda_pos hf hT hβ hlam ht₀T x
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  set M_log : ℝ := max 1 (B * max (Real.log B) 0)
  have hM_log_pos : 0 < M_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε : ℝ := min (r₀ / 2) ((T - (t₀ + r₀)) / 2)
  have hε : 0 < ε := lt_min (half_pos hr₀) (half_pos (sub_pos.2 hr₀T))
  set a : ℝ := r₀ - ε; set b : ℝ := r₀ + ε
  have ha_pos : 0 < a := by
    have : ε ≤ r₀ / 2 := min_le_left _ _; dsimp only [a]; linarith
  have hbT : t₀ + b < T := by
    have : ε ≤ (T - (t₀ + r₀)) / 2 := min_le_right _ _; dsimp only [b]; linarith
  obtain ⟨C_log, hC_log_nn, hC_log⟩ := exists_abs_log_hLambda_le_quad hf hT hβ hlam hbT (t₁ :=
    t₀ + a)
  obtain ⟨C_HK2, hC_HK2⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) 2
  set C_lapH : ℝ := (d : ℝ) * (max C_HK2 0 * (β * (T - (t₀ + b))) ^ (-1 : ℝ)) * B
  have hC_lapH_nn : 0 ≤ C_lapH := by
    dsimp only [C_lapH, B]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
      (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (mul_pos hβ (sub_pos.2 hbT)).le _)))
      (div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le)
  have hlapH_bd : ∀ r ∈ ball r₀ ε, ∀ y, |Δ (hLambda f T β lam (t₀ + r)) y| ≤ C_lapH :=
    fun r hr y ↦ by
      have hr_lo : a < r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; dsimp only [a]; linarith
      have hr_hi : r < b := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; dsimp only [b]; linarith
      have hτ_pos : 0 < β * (T - (t₀ + r)) := mul_pos hβ (by linarith)
      have hτ_ge : β * (T - (t₀ + b)) ≤ β * (T - (t₀ + r)) := by nlinarith
      have h2 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hτ_pos
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z) 2 y
      rw [norm_iteratedFDeriv_two_eq] at h2
      have hlap_le : |Δ (hLambda f T β lam (t₀ + r)) y| ≤
          (d : ℝ) * ‖fderiv ℝ (fderiv ℝ (hLambda f T β lam (t₀ + r))) y‖ := by
        simpa [Real.norm_eq_abs, finrank_euclideanSpace_fin] using
          TauCeti.norm_laplacian_le (hLambda f T β lam (t₀ + r)) y
      have hK2 : (∫ z : EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (β * (T - (t₀ + r)))) z‖) ≤
          max C_HK2 0 * (β * (T - (t₀ + b))) ^ (-1 : ℝ) := by
        have h1 := hC_HK2 (β * (T - (t₀ + r))) hτ_pos
        rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num] at h1
        have hpow : (β * (T - (t₀ + r))) ^ (-1 : ℝ) ≤ (β * (T - (t₀ + b))) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, Real.rpow_neg_one]
          exact inv_anti₀ (mul_pos hβ (sub_pos.2 hbT)) hτ_ge
        calc _ ≤ C_HK2 * (β * (T - (t₀ + r))) ^ (-1 : ℝ) := h1
          _ ≤ max C_HK2 0 * (β * (T - (t₀ + r))) ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ_pos.le _)
          _ ≤ max C_HK2 0 * (β * (T - (t₀ + b))) ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      have hfun_eq : hLambda f T β lam (t₀ + r) =
          TauCeti.heatKernel (β * (T - (t₀ + r))) ⋆ gibbsDensity f T β lam :=
        funext fun z ↦ by rw [hLambda_def, show diffHeatKernel (d := d) β (T - (t₀ + r)) =
          TauCeti.heatKernel (β * (T - (t₀ + r))) from funext (diffHeatKernel_def _ _)]
      rw [hfun_eq] at hlap_le
      calc |Δ (TauCeti.heatKernel (β * (T - (t₀ + r))) ⋆ gibbsDensity f T β lam) y|
          ≤ (d : ℝ) * ((∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (β * (T - (t₀ +
            r)))) z‖) * B) :=
            hlap_le.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d))
        _ ≤ (d : ℝ) * (max C_HK2 0 * (β * (T - (t₀ + b))) ^ (-1 : ℝ) * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2
              (div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le))
              (Nat.cast_nonneg d)
        _ = C_lapH := by dsimp only [C_lapH]; ring
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦
    diffHeatKernel β r (y - x) * hLambda f T β lam (t₀ + r) y *
      Real.log (hLambda f T β lam (t₀ + r) y)
  let Φ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦
    β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x) *
        (hLambda f T β lam (t₀ + r) y * Real.log (hLambda f T β lam (t₀ + r) y)) +
      diffHeatKernel β r (y - x) * (-β * Δ (hLambda f T β lam (t₀ + r)) y) *
        (Real.log (hLambda f T β lam (t₀ + r) y) + 1)
  have hΦ_deriv : ∀ r ∈ ball r₀ ε, ∀ y, HasDerivAt (fun s ↦ Φ s y) (Φ' r y) r := fun r hr y ↦ by
    have hr_lo : a < r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; dsimp only [a]; linarith
    have hr_hi : r < b := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; dsimp only [b]; linarith
    have hr_pos : 0 < r := ha_pos.trans hr_lo
    have hrT : t₀ + r < T := by linarith
    have hdK : HasDerivAt (fun s ↦ diffHeatKernel β s (y - x))
        (β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x)) r := by
      have h1 : HasDerivAt (fun τ ↦ TauCeti.heatKernel τ (y - x))
          (Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x)) (β * r) := by
        rw [show (fun τ ↦ TauCeti.heatKernel τ (y - x)) =
            fun τ ↦ (4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (4 * τ)) from
          funext fun τ ↦ by rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]]
        have hτ : 0 < β * r := mul_pos hβ hr_pos
        have ha1 := (Real.hasDerivAt_rpow_const (Or.inl (by positivity : 4 * π * (β * r) ≠ 0))
          (p := -(d : ℝ) / 2)).comp (β * r)
            (by simpa using (hasDerivAt_id (β * r)).const_mul (4 * π))
        have ha2_in : HasDerivAt (fun τ : ℝ ↦ -‖y - x‖ ^ 2 / (4 * τ))
            (‖y - x‖ ^ 2 / (4 * (β * r) ^ 2)) (β * r) := by
          have hinv := ((hasDerivAt_inv (by positivity : 4 * (β * r) ≠ 0)).comp (β * r)
            (by simpa using (hasDerivAt_id (β * r)).const_mul (4 : ℝ))).const_mul (-‖y - x‖ ^ 2)
          refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
            simp only [Function.comp_apply]; ring)).congr_deriv ?_
          field_simp [hτ.ne']
        have ha2 := (Real.hasDerivAt_exp (-‖y - x‖ ^ 2 / (4 * (β * r)))).comp (β * r) ha2_in
        refine (ha1.mul ha2).congr_deriv ?_
        have hrpow_id : (4 * π * (β * r)) ^ (-(d : ℝ) / 2 - 1) =
            (4 * π * (β * r)) ^ (-(d : ℝ) / 2) * (4 * π * (β * r))⁻¹ :=
          Real.rpow_sub_one (by positivity) _
        rw [TauCeti.laplacian_heatKernel, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
          hrpow_id]
        simp only [Function.comp_apply]
        field_simp [hτ.ne', pi_ne_zero]; ring
      have h2 : HasDerivAt (fun s ↦ TauCeti.heatKernel (β * s) (y - x))
          (β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x)) r := by
        simpa [Function.comp_def, mul_comm] using
          h1.comp r (by simpa using (hasDerivAt_id r).const_mul β)
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ diffHeatKernel_def β s (y - x))
    have hdH : HasDerivAt (fun s ↦ hLambda f T β lam (t₀ + s) y)
        (-β * Δ (hLambda f T β lam (t₀ + r)) y) r :=
      (hasDerivAt_hLambda_time hf hT hβ hlam hrT y).comp_const_add t₀ r
    have hH_pos : 0 < hLambda f T β lam (t₀ + r) y := hLambda_pos hf hT hβ hlam hrT y
    have hdHlog : HasDerivAt (fun s ↦ hLambda f T β lam (t₀ + s) y *
          Real.log (hLambda f T β lam (t₀ + s) y))
        ((-β * Δ (hLambda f T β lam (t₀ + r)) y) *
          (Real.log (hLambda f T β lam (t₀ + r) y) + 1)) r := by
      refine (hdH.mul (hdH.log hH_pos.ne')).congr_deriv ?_
      field_simp [hH_pos.ne']; ring
    have hprod := hdK.mul hdHlog
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [Φ, mul_assoc])).congr_deriv ?_
    dsimp only [Φ']; ring
  set C_dom : ℝ := (b / a) ^ ((d : ℝ) / 2) *
      (β * M_log * ((1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) + (d : ℝ) / (2 * (β * a))) +
        β * C_lapH * (C_log + 1))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    C_dom * (1 + ‖y‖ ^ 2) * TauCeti.heatKernel (β * b) (y - x)
  have hbound_int : Integrable bound := by
    have h0 := integrable_norm_iteratedFDeriv_diffHeatKernel_mul_quad hβ (by linarith : 0 < b) x 0
    refine (h0.const_mul C_dom).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [bound]
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (diffHeatKernel_pos hβ (by linarith) _).le,
      diffHeatKernel_def]; ring
  have hΦ'_bound : ∀ᵐ y, ∀ r ∈ ball r₀ ε, ‖Φ' r y‖ ≤ bound y := ae_of_all _ fun y r hr ↦ by
    have hr_lo : a < r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; dsimp only [a]; linarith
    have hr_hi : r < b := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; dsimp only [b]; linarith
    have hr_pos : 0 < r := ha_pos.trans hr_lo
    have hrT : t₀ + r < T := by linarith
    have hK_le : TauCeti.heatKernel (β * r) (y - x) ≤
        (b / a) ^ ((d : ℝ) / 2) * TauCeti.heatKernel (β * b) (y - x) := by
      have h1 := TauCeti.heatKernel_le_mul_heatKernel (mul_pos hβ hr_pos)
        (by nlinarith : β * r ≤ β * b) (y - x)
      rw [finrank_euclideanSpace_fin] at h1
      have hrat : β * b / (β * r) ≤ b / a := by
        rw [mul_div_mul_left _ _ hβ.ne']
        exact div_le_div_of_nonneg_left (by linarith) ha_pos hr_lo.le
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hrat (by positivity))
        (TauCeti.heatKernel_pos (mul_pos hβ (by linarith)) _).le)
    have hsq_yx : ‖y - x‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
      have : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      have : ‖y - x‖ ^ 2 ≤ (‖y‖ + ‖x‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖y‖ - ‖x‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    have hlapK : |Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x)| ≤
        ((1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) + (d : ℝ) / (2 * (β * a))) *
          (1 + ‖y‖ ^ 2) * TauCeti.heatKernel (β * r) (y - x) := by
      rw [TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, abs_mul,
        abs_of_pos (TauCeti.heatKernel_pos (mul_pos hβ hr_pos) _)]
      refine mul_le_mul_of_nonneg_right ?_ (TauCeti.heatKernel_pos (mul_pos hβ hr_pos) _).le
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h1 : ‖y - x‖ ^ 2 / (4 * (β * r) ^ 2) ≤
          (1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) * (1 + ‖y‖ ^ 2) := by
        calc ‖y - x‖ ^ 2 / (4 * (β * r) ^ 2) ≤ ‖y - x‖ ^ 2 / (4 * (β * a) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
          _ ≤ (2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) / (4 * (β * a) ^ 2) :=
              div_le_div_of_nonneg_right hsq_yx (by positivity)
          _ = _ := by ring
      have h2 : (d : ℝ) / (2 * (β * r)) ≤ (d : ℝ) / (2 * (β * a)) * (1 + ‖y‖ ^ 2) := by
        have ha2 : (d : ℝ) / (2 * (β * r)) ≤ (d : ℝ) / (2 * (β * a)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) (by nlinarith)
        nlinarith [sq_nonneg ‖y‖, div_nonneg (Nat.cast_nonneg (α :=
          ℝ) d) (by positivity : 0 ≤ 2 * (β * a))]
      linarith
    have hhlog : |hLambda f T β lam (t₀ + r) y * Real.log (hLambda f T β lam (t₀ + r) y)| ≤ M_log :=
      abs_mul_log_le (hLambda_pos hf hT hβ hlam hrT y) (hLambda_le hf hT hβ hlam hrT y)
    have hlog1 : |Real.log (hLambda f T β lam (t₀ + r) y) + 1| ≤ (C_log + 1) * (1 + ‖y‖ ^ 2) := by
      have := hC_log (t₀ + r) ⟨by linarith, by linarith⟩ y
      have h1 : |Real.log (hLambda f T β lam (t₀ + r) y) + 1| ≤
          |Real.log (hLambda f T β lam (t₀ + r) y)| + 1 := by
        simpa using abs_add_le (Real.log (hLambda f T β lam (t₀ + r) y)) 1
      nlinarith [sq_nonneg ‖y‖]
    have hterm1 : |β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x) *
          (hLambda f T β lam (t₀ + r) y * Real.log (hLambda f T β lam (t₀ + r) y))| ≤
        β * M_log * ((1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) + (d : ℝ) / (2 * (β * a))) *
          (1 + ‖y‖ ^ 2) * TauCeti.heatKernel (β * r) (y - x) := by
      rw [abs_mul, abs_mul, abs_of_pos hβ]
      have hK_nn : 0 ≤ TauCeti.heatKernel (β * r) (y - x) :=
        (TauCeti.heatKernel_pos (mul_pos hβ hr_pos) _).le
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hlapK hβ.le) hhlog (abs_nonneg _)
        (by positivity)
      calc β * |Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x)| *
              |hLambda f T β lam (t₀ + r) y * Real.log (hLambda f T β lam (t₀ + r) y)|
          ≤ β * (((1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) + (d : ℝ) / (2 * (β * a))) *
              (1 + ‖y‖ ^ 2) * TauCeti.heatKernel (β * r) (y - x)) * M_log := h1
        _ = β * M_log * ((1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) +
              (d : ℝ) / (2 * (β * a))) * (1 + ‖y‖ ^ 2) * TauCeti.heatKernel (β * r) (y - x) := by
            ring
    have hterm2 : |diffHeatKernel β r (y - x) * (-β * Δ (hLambda f T β lam (t₀ + r)) y) *
          (Real.log (hLambda f T β lam (t₀ + r) y) + 1)| ≤
        β * C_lapH * (C_log + 1) * (1 + ‖y‖ ^ 2) * TauCeti.heatKernel (β * r) (y - x) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hβ, diffHeatKernel_def,
        abs_of_pos (TauCeti.heatKernel_pos (mul_pos hβ hr_pos) _)]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hlapH_bd r hr y) hβ.le) hlog1
        (abs_nonneg _) (mul_nonneg hβ.le hC_lapH_nn)
      calc TauCeti.heatKernel (β * r) (y - x) * (β * |Δ (hLambda f T β lam (t₀ + r)) y|) *
              |Real.log (hLambda f T β lam (t₀ + r) y) + 1|
          = TauCeti.heatKernel (β * r) (y - x) *
              (β * |Δ (hLambda f T β lam (t₀ + r)) y| *
                |Real.log (hLambda f T β lam (t₀ + r) y) + 1|) := by ring
        _ ≤ TauCeti.heatKernel (β * r) (y - x) *
              (β * C_lapH * ((C_log + 1) * (1 + ‖y‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left h1 (TauCeti.heatKernel_pos (mul_pos hβ hr_pos) _).le
        _ = β * C_lapH * (C_log + 1) * (1 + ‖y‖ ^ 2) * TauCeti.heatKernel (β * r) (y - x) := by
            ring
    rw [Real.norm_eq_abs]; dsimp only [Φ']
    refine (abs_add_le _ _).trans ?_
    calc |β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r)) (y - x) *
            (hLambda f T β lam (t₀ + r) y * Real.log (hLambda f T β lam (t₀ + r) y))| +
          |diffHeatKernel β r (y - x) * (-β * Δ (hLambda f T β lam (t₀ + r)) y) *
            (Real.log (hLambda f T β lam (t₀ + r) y) + 1)|
        ≤ (β * M_log * ((1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) +
            (d : ℝ) / (2 * (β * a))) + β * C_lapH * (C_log + 1)) * (1 + ‖y‖ ^ 2) *
            TauCeti.heatKernel (β * r) (y - x) := by linarith [hterm1, hterm2]
      _ ≤ (β * M_log * ((1 / (4 * (β * a) ^ 2)) * (2 * (1 + ‖x‖ ^ 2)) +
            (d : ℝ) / (2 * (β * a))) + β * C_lapH * (C_log + 1)) * (1 + ‖y‖ ^ 2) *
            ((b / a) ^ ((d : ℝ) / 2) * TauCeti.heatKernel (β * b) (y - x)) :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = bound y := by dsimp only [bound, C_dom]; ring
  have hΦ_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (Φ r) volume := by
    filter_upwards [ball_mem_nhds r₀ hε] with r hr
    have hrT : t₀ + r < T := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; linarith [hbT]
    have hhc : Continuous (hLambda f T β lam (t₀ + r)) :=
      (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hrT))
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z)).continuous
    exact ((((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
      (continuous_id.sub continuous_const)).mul hhc).mul
      (hhc.log fun y ↦ (hLambda_pos hf hT hβ hlam hrT y).ne')).aestronglyMeasurable
  have hΦ_int : Integrable (Φ r₀) volume := by
    have hhc : Continuous (hLambda f T β lam (t₀ + r₀)) :=
      (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hr₀T))
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z)).continuous
    refine (((integrable_diffHeatKernel hβ hr₀).comp_sub_right x).const_mul M_log).mono'
      ((((contDiff_diffHeatKernel (d := d) (k := 0) β r₀).continuous.comp
        (continuous_id.sub continuous_const)).mul hhc).mul
        (hhc.log fun y ↦ (hLambda_pos hf hT hβ hlam hr₀T y).ne')).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        dsimp only [Φ]; rw [mul_assoc, Real.norm_eq_abs, abs_mul,
          abs_of_pos (diffHeatKernel_pos hβ hr₀ _), mul_comm M_log]
        exact mul_le_mul_of_nonneg_left
          (abs_mul_log_le (hLambda_pos hf hT hβ hlam hr₀T y) (hLambda_le hf hT hβ hlam hr₀T y))
          (diffHeatKernel_pos hβ hr₀ _).le)
  have hΦ'_meas : AEStronglyMeasurable (Φ' r₀) volume := by
    have hH_cd : ContDiff ℝ 2 (hLambda f T β lam (t₀ + r₀)) :=
      (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hr₀T))
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z)).of_le (by norm_num)
    have hK_cd : ContDiff ℝ 2 (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r₀)) :=
      TauCeti.contDiff_heatKernel (β * r₀)
    have h1 : Continuous fun y ↦
        β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r₀)) (y - x) *
          (hLambda f T β lam (t₀ + r₀) y * Real.log (hLambda f T β lam (t₀ + r₀) y)) :=
      (continuous_const.mul
          (hK_cd.continuous_laplacian.comp (continuous_id.sub continuous_const))).mul
        (hH_cd.continuous.mul (hH_cd.continuous.log fun y ↦
          (hLambda_pos hf hT hβ hlam hr₀T y).ne'))
    have h2 : Continuous fun y ↦ diffHeatKernel β r₀ (y - x) *
        (-β * Δ (hLambda f T β lam (t₀ + r₀)) y) *
        (Real.log (hLambda f T β lam (t₀ + r₀) y) + 1) :=
      (((contDiff_diffHeatKernel (d := d) (k := 0) β r₀).continuous.comp
        (continuous_id.sub continuous_const)).mul
        (continuous_const.mul hH_cd.continuous_laplacian)).mul
        ((hH_cd.continuous.log fun y ↦ (hLambda_pos hf hT hβ hlam hr₀T y).ne').add continuous_const)
    exact (h1.add h2).aestronglyMeasurable
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds r₀ hε)
    hΦ_meas hΦ_int hΦ'_meas hΦ'_bound hbound_int
    (ae_of_all _ fun y r hr ↦ hΦ_deriv r hr y)).2
  exact hd_int.const_mul (1 / hLambda f T β lam t₀ x)

private lemma hasDerivAt_entropyFun {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t₀ : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀T : t₀ + r₀ < T) :
    HasDerivAt (entropyFun f T β lam t₀ x)
      ((1 / (4 * β)) * ∫ y, doobKernel f T β lam t₀ x (t₀ + r₀) y *
        ‖optimalDrift f T β lam (t₀ + r₀) y‖ ^ 2) r₀ := by
  have ht₀T : t₀ < T := by linarith
  have hh0_pos : 0 < hLambda f T β lam t₀ x := hLambda_pos hf hT hβ hlam ht₀T x
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  set M_log : ℝ := max 1 (B * max (Real.log B) 0)
  have hM_log_pos : 0 < M_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C_log, hC_log_nn, hC_log⟩ :=
    exists_abs_log_hLambda_le_quad hf hT hβ hlam hr₀T (t₁ := t₀ + r₀)
  refine (hasDerivAt_entropyFun_raw hf hT hβ hlam x hr₀ hr₀T).congr_deriv ?_
  set h : EuclideanSpace ℝ (Fin d) → ℝ := hLambda f T β lam (t₀ + r₀)
  have hh_cd : ContDiff ℝ 2 h :=
    (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hr₀T))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
        exact gibbsDensity_le hf hT hβ hlam z)).of_le (by norm_num)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ h y * Real.log (h y)
  have hg_cd : ContDiff ℝ 2 g :=
    hh_cd.mul (hh_cd.log fun y ↦ (hLambda_pos hf hT hβ hlam hr₀T y).ne')
  have hh_fun_eq : h = TauCeti.heatKernel (β * (T - (t₀ + r₀))) ⋆ gibbsDensity f T β lam :=
    funext fun z ↦ by
      rw [show h z = hLambda f T β lam (t₀ + r₀) z from rfl, hLambda_def,
        show diffHeatKernel (d := d) β (T - (t₀ + r₀)) =
          TauCeti.heatKernel (β * (T - (t₀ + r₀))) from funext (diffHeatKernel_def _ _)]
  obtain ⟨C_fd1, hC_fd1_nn, hC_fd1⟩ : ∃ C ≥ 0, ∀ y, ‖fderiv ℝ h y‖ ≤ C := by
    have h1 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (mul_pos hβ (sub_pos.2 hr₀T))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
        exact gibbsDensity_le hf hT hβ hlam z) 1
    refine ⟨(∫ z : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - (t₀ + r₀)))) z‖) * B,
      mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le), fun y ↦ ?_⟩
    rw [hh_fun_eq]; simpa [norm_iteratedFDeriv_one, B] using h1 y
  obtain ⟨C_fd2, hC_fd2_nn, hC_fd2⟩ : ∃ C ≥ 0, ∀ y, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ C := by
    have h2 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (mul_pos hβ (sub_pos.2 hr₀T))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
        exact gibbsDensity_le hf hT hβ hlam z) 2
    refine ⟨(∫ z : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (β * (T - (t₀ + r₀)))) z‖) * B,
      mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le), fun y ↦ ?_⟩
    rw [hh_fun_eq]; simpa [norm_iteratedFDeriv_two_eq, B] using h2 y
  obtain ⟨C_fish, hC_fish_nn, hC_fish⟩ := exists_norm_fderiv_hLambda_sq_div_le hf hT hβ hlam hr₀T
  set C_g : ℝ := M_log + (C_log + 1) * (C_fd1 + C_fd2) + C_fish
  have hlog1_bd : ∀ y, |Real.log (h y) + 1| ≤ (C_log + 1) * (1 + ‖y‖ ^ 2) := fun y ↦ by
    have hlog := hC_log (t₀ + r₀) ⟨le_rfl, le_rfl⟩ y
    have h' : |Real.log (h y) + 1| ≤ |Real.log (h y)| + 1 := by
      simpa using abs_add_le (Real.log (h y)) 1
    nlinarith [sq_nonneg ‖y‖]
  have hfg1 : ∀ y, fderiv ℝ g y = (Real.log (h y) + 1) • fderiv ℝ h y := fun y ↦ by
    have hp := (hh_cd.differentiable (by norm_num) y).hasFDerivAt
    have hlg := hp.log (hLambda_pos hf hT hβ hlam hr₀T y).ne'
    change fderiv ℝ (h * fun z ↦ Real.log (h z)) y = _
    have hy_ne : h y ≠ 0 := (hLambda_pos hf hT hβ hlam hr₀T y).ne'
    rw [(hp.mul hlg).fderiv]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]
    field_simp [hy_ne]; ring
  have hfg2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_g * (1 + ‖y‖ ^ 2) := fun y ↦ by
    have hhp : 0 < h y := hLambda_pos hf hT hβ hlam hr₀T y
    have h1 := ((hh_cd.differentiable (by norm_num) y).hasFDerivAt.log hhp.ne').add_const 1
    have h2 := ((hh_cd.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero y).hasFDerivAt
    have hfd_eq : fderiv ℝ (fderiv ℝ g) y =
      fderiv ℝ ((fun z ↦ Real.log (h z) + 1) • fderiv ℝ h) y :=
      congrFun (congrArg (fderiv ℝ) (funext hfg1)) y
    rw [hfd_eq, (h1.smul h2).fderiv]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(Real.log (h y) + 1) • fderiv ℝ (fderiv ℝ h) y‖ ≤
        (C_log + 1) * C_fd2 * (1 + ‖y‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.log (h y) + 1| * ‖fderiv ℝ (fderiv ℝ h) y‖
          ≤ ((C_log + 1) * (1 + ‖y‖ ^ 2)) * C_fd2 :=
            mul_le_mul (hlog1_bd y) (hC_fd2 y) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht2 : ‖((h y)⁻¹ • fderiv ℝ h y).smulRight (fderiv ℝ h y)‖ ≤ C_fish := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hhp.le)]
      calc (h y)⁻¹ * ‖fderiv ℝ h y‖ * ‖fderiv ℝ h y‖ = ‖fderiv ℝ h y‖ ^ 2 / h y := by ring
        _ ≤ C_fish := hC_fish y
    have hC_sum : (C_log + 1) * C_fd2 + C_fish ≤ C_g := by
      dsimp only [C_g]; nlinarith [hC_log_nn, hC_fd1_nn, hM_log_pos]
    calc ‖(Real.log (h y) + 1) • fderiv ℝ (fderiv ℝ h) y‖ +
          ‖((h y)⁻¹ • fderiv ℝ h y).smulRight (fderiv ℝ h y)‖
        ≤ (C_log + 1) * C_fd2 * (1 + ‖y‖ ^ 2) + C_fish * (1 + ‖y‖ ^ 2) := by
          nlinarith [ht1, ht2, sq_nonneg ‖y‖, hC_fish_nn]
      _ = ((C_log + 1) * C_fd2 + C_fish) * (1 + ‖y‖ ^ 2) := by ring
      _ ≤ C_g * (1 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_right hC_sum (by positivity)
  have hibp := integral_laplacian_diffHeatKernel_mul hβ hr₀ x hg_cd (by positivity : 0 ≤ C_g)
    (fun y ↦ by
      have hg_bd : |g y| ≤ M_log :=
        abs_mul_log_le (hLambda_pos hf hT hβ hlam hr₀T y) (hLambda_le hf hT hβ hlam hr₀T y)
      have hM_le : M_log ≤ C_g := by
        dsimp only [C_g]; nlinarith [hC_log_nn, hC_fd1_nn, hC_fd2_nn, hC_fish_nn]
      calc |g y| ≤ M_log := hg_bd
        _ ≤ C_g := hM_le
        _ ≤ C_g * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg ‖y‖, hM_log_pos, hM_le])
    (fun y ↦ by
      rw [hfg1 y, norm_smul, Real.norm_eq_abs]
      have h1 := mul_le_mul (hlog1_bd y) (hC_fd1 y) (norm_nonneg _) (by positivity)
      have hle : (C_log + 1) * C_fd1 ≤ C_g := by
        dsimp only [C_g]; nlinarith [hC_log_nn, hC_fd2_nn, hC_fish_nn, hM_log_pos]
      calc |Real.log (h y) + 1| * ‖fderiv ℝ h y‖
          ≤ ((C_log + 1) * (1 + ‖y‖ ^ 2)) * C_fd1 := h1
        _ = ((C_log + 1) * C_fd1) * (1 + ‖y‖ ^ 2) := by ring
        _ ≤ C_g * (1 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_right hle (by positivity))
    hfg2
  have hlap_g : ∀ y, Δ g y = (Real.log (h y) + 1) * Δ h y + ‖gradient h y‖ ^ 2 / h y := fun y ↦ by
    have hhp : 0 < h y := hLambda_pos hf hT hβ hlam hr₀T y
    let F : ℝ → ℝ := fun u ↦ u * Real.log u
    have hF_cd : ContDiffAt ℝ 2 F (h y) :=
      (contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hu ↦ (Set.mem_Ioi.1 hu).ne')).contDiffAt
        (Ioi_mem_nhds hhp)
    have hF1 : ∀ u ∈ Ioi (0 : ℝ), deriv F u = Real.log u + 1 := fun u hu ↦ by
      have hu' : 0 < u := Set.mem_Ioi.1 hu
      exact (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu'.ne')).congr_deriv
        (by simp only [id_eq]; field_simp [hu'.ne'])).deriv
    have hF2 : deriv (deriv F) (h y) = (h y)⁻¹ := by
      rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hhp) hF1).deriv_eq]
      exact ((Real.hasDerivAt_log hhp.ne').add_const 1).deriv
    have hcomp := hF_cd.laplacian_comp hh_cd.contDiffAt
    rw [hF2, hF1 (h y) hhp] at hcomp
    change Δ (F ∘ h) y = _
    rw [hcomp]; ring
  have hlapK_shift : ∀ y, Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r₀ (z - x)) y =
      Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r₀)) (y - x) := fun y ↦ by
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r₀ (z - x)) =
        fun z ↦ TauCeti.heatKernel (β * r₀) (z + (-x)) := funext fun z ↦ by
      rw [diffHeatKernel_def, sub_eq_add_neg]
    rw [hfun, TauCeti.laplacian_comp_add_right]; dsimp only; rw [← sub_eq_add_neg]
  have hint_t1 : Integrable fun y ↦
      β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r₀)) (y - x) * g y := by
    refine ((integrable_norm_iteratedFDeriv_diffHeatKernel_mul_quad hβ hr₀ x 2).const_mul
      (β * (d : ℝ) * M_log)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact ((continuous_const.mul ((TauCeti.contDiff_heatKernel
        (E := EuclideanSpace ℝ (Fin d)) (k := 2) (β * r₀)).continuous_laplacian.comp
        (continuous_id.sub continuous_const))).mul hg_cd.continuous).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hβ, ← hlapK_shift y]
      have h1 : |Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r₀ (z - x)) y| ≤
          (d : ℝ) * ‖iteratedFDeriv ℝ 2 (fun z ↦ diffHeatKernel β r₀ (z - x)) y‖ := by
        rw [norm_iteratedFDeriv_two_eq]
        simpa [Real.norm_eq_abs, finrank_euclideanSpace_fin] using
          TauCeti.norm_laplacian_le (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r₀ (z -
            x)) y
      have h2 : |g y| ≤ M_log :=
        abs_mul_log_le (hLambda_pos hf hT hβ hlam hr₀T y) (hLambda_le hf hT hβ hlam hr₀T y)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ.le) h2 (abs_nonneg _) (by positivity)
      calc β * |Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r₀ (z - x)) y| * |g y|
          ≤ β * ((d : ℝ) * ‖iteratedFDeriv ℝ 2 (fun z ↦ diffHeatKernel β r₀ (z - x)) y‖) *
              M_log := h3
        _ = β * (d : ℝ) * M_log * ‖iteratedFDeriv ℝ 2 (fun z ↦ diffHeatKernel β r₀ (z - x)) y‖ := by
            ring
        _ ≤ β * (d : ℝ) * M_log *
              (‖iteratedFDeriv ℝ 2 (fun z ↦ diffHeatKernel β r₀ (z - x)) y‖ * (1 + ‖y‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [sq_nonneg ‖y‖,
              norm_nonneg (iteratedFDeriv ℝ 2 (fun z ↦ diffHeatKernel β r₀ (z - x)) y)]
  have hint_t2 : Integrable fun y ↦
      diffHeatKernel β r₀ (y - x) * (-β * Δ h y) * (Real.log (h y) + 1) := by
    refine ((integrable_norm_iteratedFDeriv_diffHeatKernel_mul_quad hβ hr₀ x 0).const_mul
      (β * ((d : ℝ) * C_fd2) * (C_log + 1))).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact ((((contDiff_diffHeatKernel (d := d) (k := 0) β r₀).continuous.comp
        (continuous_id.sub continuous_const)).mul
        (continuous_const.mul hh_cd.continuous_laplacian)).mul
        ((hh_cd.continuous.log fun y ↦ (hLambda_pos hf hT hβ hlam hr₀T y).ne').add
          continuous_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hβ,
        abs_of_pos (diffHeatKernel_pos hβ hr₀ _), norm_iteratedFDeriv_zero,
        Real.norm_of_nonneg (diffHeatKernel_pos hβ hr₀ _).le]
      have hlap_h : |Δ h y| ≤ (d : ℝ) * C_fd2 := by
        have h1 : |Δ h y| ≤ (d : ℝ) * ‖fderiv ℝ (fderiv ℝ h) y‖ := by
          simpa [Real.norm_eq_abs, finrank_euclideanSpace_fin] using TauCeti.norm_laplacian_le h y
        exact h1.trans (mul_le_mul_of_nonneg_left (hC_fd2 y) (Nat.cast_nonneg d))
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hlap_h hβ.le) (hlog1_bd y)
        (abs_nonneg _) (by positivity)
      calc diffHeatKernel β r₀ (y - x) * (β * |Δ h y|) * |Real.log (h y) + 1|
          = diffHeatKernel β r₀ (y - x) * (β * |Δ h y| * |Real.log (h y) + 1|) := by ring
        _ ≤ diffHeatKernel β r₀ (y - x) * (β * ((d : ℝ) * C_fd2) * ((C_log + 1) * (1 + ‖y‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left h3 (diffHeatKernel_pos hβ hr₀ (y - x)).le
        _ = β * ((d : ℝ) * C_fd2) * (C_log + 1) *
              (diffHeatKernel β r₀ (y - x) * (1 + ‖y‖ ^ 2)) := by ring
  have hint_g1 : Integrable fun y ↦ diffHeatKernel β r₀ (y - x) * ((Real.log (h y) +
    1) * Δ h y) := by
    have hEq : (fun y ↦ diffHeatKernel β r₀ (y - x) * ((Real.log (h y) + 1) * Δ h y)) =
        fun y ↦ (-β)⁻¹ * (diffHeatKernel β r₀ (y - x) * (-β * Δ h y) * (Real.log (h y) + 1)) :=
      funext fun y ↦ by field_simp [hβ.ne']
    rw [hEq]; exact hint_t2.const_mul _
  have hint_g2 : Integrable fun y ↦ diffHeatKernel β r₀ (y - x) * (‖gradient h y‖ ^ 2 / h y) :=
    (((integrable_diffHeatKernel hβ hr₀).comp_sub_right x).const_mul C_fish).mono'
      (((contDiff_diffHeatKernel (d := d) (k := 0) β r₀).continuous.comp
        (continuous_id.sub continuous_const)).mul
        (((hh_cd.gradient_right (m := 1) (by norm_num)).continuous.norm.pow 2).div
          hh_cd.continuous fun y ↦ (hLambda_pos hf hT hβ hlam hr₀T y).ne')).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ hr₀ _).le
          (div_nonneg (sq_nonneg _) (hLambda_pos hf hT hβ hlam hr₀T y).le)),
          TauCeti.norm_gradient_eq_norm_fderiv, mul_comm C_fish]
        exact mul_le_mul_of_nonneg_left (hC_fish y) (diffHeatKernel_pos hβ hr₀ _).le)
  have hΦ'_eq : ∫ y, (β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r₀)) (y - x) *
          (hLambda f T β lam (t₀ + r₀) y * Real.log (hLambda f T β lam (t₀ + r₀) y)) +
        diffHeatKernel β r₀ (y - x) * (-β * Δ (hLambda f T β lam (t₀ + r₀)) y) *
          (Real.log (hLambda f T β lam (t₀ + r₀) y) + 1)) =
      β * ∫ y, diffHeatKernel β r₀ (y - x) * (‖gradient h y‖ ^ 2 / h y) := by
    rw [integral_add hint_t1 hint_t2]
    have h1 : ∫ y, β * Δ (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (β * r₀)) (y - x) *
          g y =
        β * ∫ y, diffHeatKernel β r₀ (y - x) * Δ g y := by
      simp_rw [mul_assoc, ← hlapK_shift]
      rw [integral_const_mul, hibp]
    have h2 : ∫ y, diffHeatKernel β r₀ (y - x) * (-β * Δ h y) * (Real.log (h y) + 1) =
        -β * ∫ y, diffHeatKernel β r₀ (y - x) * ((Real.log (h y) + 1) * Δ h y) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [h1, h2]
    simp_rw [hlap_g, mul_add]
    rw [integral_add hint_g1 hint_g2]; ring
  rw [hΦ'_eq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hhp : 0 < h y := hLambda_pos hf hT hβ hlam hr₀T y
  have hdrift_norm : ‖optimalDrift f T β lam (t₀ + r₀) y‖ ^ 2 =
      (4 * β ^ 2) * (‖gradient h y‖ ^ 2 / (h y) ^ 2) := by
    have hlog : HasFDerivAt (fun z ↦ Real.log (h z)) ((h y)⁻¹ • fderiv ℝ h y) y :=
      (hh_cd.differentiable (by norm_num) y).hasFDerivAt.log hhp.ne'
    have hgl : gradient (fun z ↦ Real.log (h z)) y = (h y)⁻¹ • gradient h y := by
      simp only [gradient, hlog.fderiv, map_smul]
    rw [optimalDrift_def, show hLambda f T β lam (t₀ + r₀) = h from rfl, hgl, smul_smul,
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow]; ring
  rw [doobKernel_def, show t₀ + r₀ - t₀ = r₀ by ring, hLambdaClosed_eq_of_lt f hr₀T y,
    show hLambda f T β lam (t₀ + r₀) y = h y from rfl, hdrift_norm]
  field_simp [hβ.ne', hh0_pos.ne', hhp.ne']

private lemma tendsto_entropyFun_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t₀ : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht₀T : t₀ < T) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (entropyFun f T β lam t₀ x) (𝓝[>] 0) (𝓝 (Real.log (hLambda f T β lam t₀ x))) := by
  have hh0 : 0 < hLambda f T β lam t₀ x := hLambda_pos hf hT hβ hlam ht₀T x
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  set M_log : ℝ := max 1 (B * max (Real.log B) 0)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    hLambda f T β lam (t₀ + p.1) p.2 * Real.log (hLambda f T β lam (t₀ + p.1) p.2)
  have hg_cont : ContinuousAt g (0, x) := by
    have hopen : IsOpen (Iio T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      isOpen_Iio.prod isOpen_univ
    have hh_at : ContinuousAt (Function.uncurry (hLambda f T β lam)) (t₀, x) :=
      (hLambda_contDiffOn_Iio hf hT hβ hlam).continuousOn.continuousAt
        (hopen.mem_nhds ⟨Set.mem_Iio.2 ht₀T, Set.mem_univ x⟩)
    have hshift : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (t₀ + p.1, p.2)) (0, x) :=
      ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousAt
    have hh_at' : ContinuousAt (Function.uncurry (hLambda f T β lam))
        ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (t₀ + p.1, p.2)) (0, x)) := by
      simpa [add_zero] using hh_at
    have hcomp : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        hLambda f T β lam (t₀ + p.1) p.2) (0, x) :=
      ContinuousAt.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (t₀ + p.1, p.2))
        hh_at' hshift
    exact hcomp.mul (hcomp.log (by simpa using hh0.ne'))
  have hint_tend : Tendsto (fun r ↦ ∫ y, diffHeatKernel β r (y - x) * g (r, y))
      (𝓝[>] 0) (𝓝 (g (0, x))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.1 hg_cont (ε / 2) (half_pos hε)
    have hmul_tend : Tendsto (fun r : ℝ ↦ β * r) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun r : ℝ ↦ β * r) (𝓝 0) (𝓝 (β * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact Set.mem_Ioi.2 (mul_pos hβ hr)
    have hcompl : Tendsto (fun r ↦ ∫ z in (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ,
        TauCeti.heatKernel (β * r) z) (𝓝[>] 0) (𝓝 0) :=
      (TauCeti.tendsto_setIntegral_compl_ball_heatKernel (E := EuclideanSpace ℝ (Fin d))
        hρ_pos).comp hmul_tend
    have hev_c := (Metric.tendsto_nhds.1 hcompl) (ε / (4 * M_log)) (by
      have : 0 < M_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _); positivity)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min hρ_pos (sub_pos.2 ht₀T)), hev_c]
      with r (hr_pos : 0 < r) hr_ioo hrc
    have hr_ρ : r < ρ := hr_ioo.2.trans_le (min_le_left _ _)
    have hrT : t₀ + r < T := by linarith [hr_ioo.2.trans_le (min_le_right _ _)]
    have hhc : Continuous (hLambda f T β lam (t₀ + r)) :=
      (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hrT))
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z)).continuous
    have hg_bd : ∀ y, |g (r, y) - g (0, x)| ≤ 2 * M_log := fun y ↦ by
      refine (abs_sub _ _).trans ?_
      have h1 := abs_mul_log_le (hLambda_pos hf hT hβ hlam hrT y) (hLambda_le hf hT hβ hlam hrT y)
      have h2 := abs_mul_log_le hh0 (hLambda_le hf hT hβ hlam ht₀T x)
      dsimp only [g]; rw [add_zero]; linarith
    have hint_diff : Integrable fun y ↦ diffHeatKernel β r (y - x) * (g (r, y) - g (0, x)) :=
      (((integrable_diffHeatKernel hβ hr_pos).comp_sub_right x).const_mul (2 * M_log)).mono'
        (((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
          (continuous_id.sub continuous_const)).mul
          ((hhc.mul (hhc.log fun y ↦ (hLambda_pos hf hT hβ hlam hrT y).ne')).sub
            continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffHeatKernel_pos hβ hr_pos _),
            mul_comm (2 * M_log)]
          exact mul_le_mul_of_nonneg_left (hg_bd y) (diffHeatKernel_pos hβ hr_pos _).le)
    have hsub_eq : (∫ y, diffHeatKernel β r (y - x) * g (r, y)) - g (0, x) =
        ∫ y, diffHeatKernel β r (y - x) * (g (r, y) - g (0, x)) := by
      have hint_g : Integrable fun y ↦ diffHeatKernel β r (y - x) * g (r, y) :=
        (((integrable_diffHeatKernel hβ hr_pos).comp_sub_right x).const_mul M_log).mono'
          (((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
            (continuous_id.sub continuous_const)).mul
            (hhc.mul (hhc.log fun y ↦ (hLambda_pos hf hT hβ hlam hrT y).ne'))).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffHeatKernel_pos hβ hr_pos _),
              mul_comm M_log]
            exact mul_le_mul_of_nonneg_left
              (abs_mul_log_le (hLambda_pos hf hT hβ hlam hrT y) (hLambda_le hf hT hβ hlam hrT y))
              (diffHeatKernel_pos hβ hr_pos _).le)
      have hint_c : Integrable fun y ↦ diffHeatKernel β r (y - x) * g (0, x) :=
        ((integrable_diffHeatKernel hβ hr_pos).comp_sub_right x).mul_const _
      have hg0 : g (0, x) = ∫ y, diffHeatKernel β r (y - x) * g (0, x) := by
        rw [integral_mul_const, integral_sub_right_eq_self (diffHeatKernel β r) x,
          integral_diffHeatKernel hβ hr_pos, one_mul]
      calc (∫ y, diffHeatKernel β r (y - x) * g (r, y)) - g (0, x)
          = (∫ y, diffHeatKernel β r (y - x) * g (r, y)) -
              ∫ y, diffHeatKernel β r (y - x) * g (0, x) := by rw [← hg0]
        _ = ∫ y, (diffHeatKernel β r (y - x) * g (r, y) -
              diffHeatKernel β r (y - x) * g (0, x)) := (integral_sub hint_g hint_c).symm
        _ = ∫ y, diffHeatKernel β r (y - x) * (g (r, y) - g (0, x)) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [Real.dist_eq, hsub_eq]
    calc |∫ y, diffHeatKernel β r (y - x) * (g (r, y) - g (0, x))|
        ≤ ∫ y, diffHeatKernel β r (y - x) * |g (r, y) - g (0, x)| := by
          refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae
            (ae_of_all _ fun y ↦ by
              dsimp only
              rw [abs_mul, abs_of_pos (diffHeatKernel_pos hβ hr_pos _)])))
      _ = (∫ y in ball x ρ, diffHeatKernel β r (y - x) * |g (r, y) - g (0, x)|) +
            ∫ y in (ball x ρ)ᶜ, diffHeatKernel β r (y - x) * |g (r, y) - g (0, x)| :=
          (integral_add_compl measurableSet_ball
            (hint_diff.norm.congr (ae_of_all _ fun y ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (diffHeatKernel_pos hβ hr_pos _)]))).symm
      _ ≤ (∫ y in ball x ρ, diffHeatKernel β r (y - x) * (ε / 2)) +
            ∫ y in (ball x ρ)ᶜ, diffHeatKernel β r (y - x) * (2 * M_log) := by
          refine add_le_add (setIntegral_mono_on ?_ ?_ measurableSet_ball fun y hy ↦ ?_)
            (setIntegral_mono_on ?_ ?_ measurableSet_ball.compl fun y _ ↦
              mul_le_mul_of_nonneg_left (hg_bd y) (diffHeatKernel_pos hβ hr_pos _).le)
          · exact (hint_diff.norm.congr (ae_of_all _ fun y ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (diffHeatKernel_pos hβ hr_pos _)])).integrableOn
          · exact (((integrable_diffHeatKernel hβ hr_pos).comp_sub_right x).mul_const
              _).integrableOn
          · refine mul_le_mul_of_nonneg_left ?_ (diffHeatKernel_pos hβ hr_pos _).le
            have hdist : dist (r, y) (0, x) < ρ := by
              rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
              exact ⟨hr_ρ, Metric.mem_ball.1 hy⟩
            exact (hρ hdist).le
          · exact (hint_diff.norm.congr (ae_of_all _ fun y ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (diffHeatKernel_pos hβ hr_pos _)])).integrableOn
          · exact (((integrable_diffHeatKernel hβ hr_pos).comp_sub_right x).mul_const
              _).integrableOn
      _ ≤ (ε / 2) + (2 * M_log) * (∫ z in (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ,
            TauCeti.heatKernel (β * r) z) := by
          have h1 : ∫ y in ball x ρ, diffHeatKernel β r (y - x) * (ε / 2) ≤ ε / 2 := by
            rw [integral_mul_const]
            have hle1 : ∫ y in ball x ρ, diffHeatKernel β r (y - x) ≤ 1 := by
              calc _ ≤ ∫ y, diffHeatKernel β r (y - x) :=
                    setIntegral_le_integral ((integrable_diffHeatKernel hβ hr_pos).comp_sub_right x)
                      (ae_of_all _ fun _ ↦ (diffHeatKernel_pos hβ hr_pos _).le)
                _ = 1 := by rw [integral_sub_right_eq_self (diffHeatKernel β r) x,
                    integral_diffHeatKernel hβ hr_pos]
            nlinarith
          have h2 : ∫ y in (ball x ρ)ᶜ, diffHeatKernel β r (y - x) * (2 * M_log) =
              (2 * M_log) * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ,
                TauCeti.heatKernel (β * r) z := by
            rw [integral_mul_const, mul_comm]
            congr 1
            rw [← integral_indicator measurableSet_ball.compl,
              ← integral_indicator measurableSet_ball.compl,
              ← integral_sub_right_eq_self
                (fun z ↦ (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator
                  (fun w ↦ TauCeti.heatKernel (β * r) w) z) x]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            have hmem : y ∈ (ball x ρ)ᶜ ↔ y - x ∈ (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ := by
              simp [Metric.mem_ball, dist_eq_norm]
            by_cases hy : y ∈ (ball x ρ)ᶜ
            · simp [hy, hmem.1 hy, diffHeatKernel_def]
            · simp [hy, mt hmem.2 hy]
          linarith
      _ < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_ball.compl
            fun z _ ↦ (TauCeti.heatKernel_pos (mul_pos hβ hr_pos) z).le)] at hrc
          have hM : 0 < M_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hmul : (2 * M_log) * (∫ z in (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ,
              TauCeti.heatKernel (β * r) z) < (2 * M_log) * (ε / (4 * M_log)) :=
            mul_lt_mul_of_pos_left hrc (by positivity)
          have hEq : (2 * M_log) * (ε / (4 * M_log)) = ε / 2 := by field_simp [hM.ne']; ring
          linarith
  have hmul := hint_tend.const_mul (1 / hLambda f T β lam t₀ x)
  have hval : (1 / hLambda f T β lam t₀ x) * g (0, x) = Real.log (hLambda f T β lam t₀ x) := by
    dsimp only [g]; rw [add_zero]; field_simp [hh0.ne']
  rw [hval] at hmul
  exact hmul.congr fun r ↦ by simp only [entropyFun, g, mul_assoc]

private lemma entropyFun_le_integral_log_gibbs {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀T : (t₀ : ℝ) + r₀ < (T₀ : ℝ)) :
    entropyFun f (T₀ : ℝ) β lam (t₀ : ℝ) x r₀ ≤
      ∫ ω, Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω))
        ∂(optWienerMeasure f β lam t₀ T₀ x) := by
  have ht₀T : (t₀ : ℝ) < (T₀ : ℝ) := by linarith
  have hsub : 0 < (T₀ : ℝ) - ((t₀ : ℝ) + r₀) := sub_pos.2 hr₀T
  have hh0 : 0 < hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x := hLambda_pos hf hT hβ hlam ht₀T x
  set B : ℝ := Real.exp (-invTemp (T₀ : ℝ) β lam * minVal f) / partitionFunc f (T₀ : ℝ) β lam
  set M_log : ℝ := max 1 (B * max (Real.log B) 0)
  have hpi_cont : Continuous (gibbsDensity f (T₀ : ℝ) β lam) :=
    (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _
  have hpi_log_int : Integrable fun z ↦
      gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z) := by
    have hM : partitionFunc f (T₀ : ℝ) β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
    have hpw : ∀ z, gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z) =
        -invTemp (T₀ : ℝ) β lam * (f z * gibbsDensity f (T₀ : ℝ) β lam z) -
          Real.log (partitionFunc f (T₀ : ℝ) β lam) * gibbsDensity f (T₀ : ℝ) β lam z := fun z ↦ by
      rw [gibbsDensity_def, Real.log_div (Real.exp_pos _).ne' hM, Real.log_exp]; ring
    have hfpi : Integrable fun z ↦ f z * gibbsDensity f (T₀ : ℝ) β lam z :=
      ((hf.integrable_abs_mul_exp (invTemp_pos hT hβ hlam)).div_const _).mono'
        (hf.contDiff.continuous.mul hpi_cont).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          rw [gibbsDensity_def, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos (Real.exp_pos _), abs_of_pos (partitionFunc_pos hf hT hβ hlam),
            mul_div_assoc])
    simp_rw [hpw]
    exact (hfpi.const_mul _).sub ((integrable_gibbsDensity hf hT hβ hlam).const_mul _)
  have hjensen : ∀ y : EuclideanSpace ℝ (Fin d),
      hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + r₀) y *
          Real.log (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + r₀) y) ≤
        ∫ z, diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
          (gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)) :=
            fun y ↦ by
    set a := hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + r₀) y
    have ha : 0 < a := hLambda_pos hf hT hβ hlam hr₀T y
    have hint1 : Integrable fun z ↦
        diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) * (a * Real.log a) :=
      ((integrable_diffHeatKernel hβ hsub).comp_sub_left y).mul_const _
    have hint2 : Integrable fun z ↦
        diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
          ((gibbsDensity f (T₀ : ℝ) β lam z - a) * (Real.log a + 1)) := by
      have h1 : Integrable fun z ↦
          diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) * gibbsDensity f (T₀ : ℝ) β lam z :=
        (((integrable_diffHeatKernel hβ hsub).comp_sub_left y).const_mul B).mono'
          (((contDiff_diffHeatKernel (d := d) (k := 0) β _).continuous.comp
            (continuous_const.sub continuous_id)).mul hpi_cont).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ hsub _).le
              (gibbsDensity_pos hf hT hβ hlam z).le), mul_comm B]
            exact mul_le_mul_of_nonneg_left (gibbsDensity_le hf hT hβ hlam z)
              (diffHeatKernel_pos hβ hsub _).le)
      have h2 : Integrable fun z ↦ diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) * a :=
        ((integrable_diffHeatKernel hβ hsub).comp_sub_left y).mul_const a
      exact ((h1.sub h2).mul_const (Real.log a + 1)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint3 : Integrable fun z ↦
        diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
          (gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)) :=
      (hpi_log_int.norm.const_mul ((4 * π * (β * ((T₀ : ℝ) - ((t₀ : ℝ) +
        r₀)))) ^ (-(d : ℝ) / 2))).mono'
        ((((contDiff_diffHeatKernel (d := d) (k := 0) β _).continuous.comp
          (continuous_const.sub continuous_id)).mul
          (hpi_cont.mul (hpi_cont.log fun z ↦
            (gibbsDensity_pos hf hT hβ hlam z).ne'))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffHeatKernel_pos hβ hsub _),
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ hsub _) (abs_nonneg _))
    have hzero : ∫ z, diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
        ((gibbsDensity f (T₀ : ℝ) β lam z - a) * (Real.log a + 1)) = 0 := by
      have h1 : Integrable fun z ↦
          diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) * gibbsDensity f (T₀ : ℝ) β lam z :=
        (((integrable_diffHeatKernel hβ hsub).comp_sub_left y).const_mul B).mono'
          (((contDiff_diffHeatKernel (d := d) (k := 0) β _).continuous.comp
            (continuous_const.sub continuous_id)).mul hpi_cont).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ hsub _).le
              (gibbsDensity_pos hf hT hβ hlam z).le), mul_comm B]
            exact mul_le_mul_of_nonneg_left (gibbsDensity_le hf hT hβ hlam z)
              (diffHeatKernel_pos hβ hsub _).le)
      have h2 : Integrable fun z ↦ diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) * a :=
        ((integrable_diffHeatKernel hβ hsub).comp_sub_left y).mul_const a
      calc _ = (∫ z, (diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
              gibbsDensity f (T₀ : ℝ) β lam z -
              diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) * a)) * (Real.log a + 1) := by
            rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
        _ = (a - a) * (Real.log a + 1) := by
            rw [integral_sub h1 h2, ← hLambda_eq_integral, integral_mul_const,
              integral_sub_left_eq_self (diffHeatKernel β _) volume y,
              integral_diffHeatKernel hβ hsub, one_mul]
        _ = 0 := by ring
    have hmono := integral_mono (hint1.add hint2) hint3 fun z ↦ by
      have hle := Real.mul_log_sub_mul_log_ge ha (gibbsDensity_pos hf hT hβ hlam z).le
      have := mul_le_mul_of_nonneg_left (show a * Real.log a +
        (gibbsDensity f (T₀ : ℝ) β lam z - a) * (Real.log a + 1) ≤
        gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z) by linarith)
        (diffHeatKernel_pos hβ hsub (y - z)).le
      dsimp only [Pi.add_apply]; linarith
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hint1 hint2, hzero, add_zero, integral_mul_const,
      integral_sub_left_eq_self (diffHeatKernel β _) volume y,
      integral_diffHeatKernel hβ hsub, one_mul] at hmono
    exact hmono
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β r₀ (p.1 - x) * diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (p.1 - p.2) *
        (gibbsDensity f (T₀ : ℝ) β lam p.2 * Real.log (gibbsDensity f (T₀ : ℝ) β lam p.2)))
      (volume.prod volume) := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        diffHeatKernel β r₀ (p.1 - x) * diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (p.1 - p.2) *
          (gibbsDensity f (T₀ : ℝ) β lam p.2 * Real.log (gibbsDensity f (T₀ : ℝ) β lam p.2)) :=
      (((contDiff_diffHeatKernel (d := d) (k := 0) β r₀).continuous.comp
          (continuous_fst.sub continuous_const)).mul
        ((contDiff_diffHeatKernel (d := d) (k := 0) β _).continuous.comp
          (continuous_fst.sub continuous_snd))).mul
        ((hpi_cont.comp continuous_snd).mul
          ((hpi_cont.comp continuous_snd).log fun p ↦ (gibbsDensity_pos hf hT hβ hlam p.2).ne'))
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    have hconv_y : ∀ z : EuclideanSpace ℝ (Fin d),
        ∫ y, diffHeatKernel β r₀ (y - x) *
            diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) =
          diffHeatKernel β ((T₀ : ℝ) - (t₀ : ℝ)) (z - x) := fun z ↦ by
      have h1 : ∀ y, diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) =
          diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (z - y) := fun y ↦ by
        rw [← neg_sub z y, diffHeatKernel_neg]
      simp_rw [h1]
      rw [← integral_add_right_eq_self (fun y ↦ diffHeatKernel β r₀ (y - x) *
        diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (z - y)) x]
      have hker : ∫ y, diffHeatKernel β r₀ (y + x - x) *
            diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (z - (y + x)) =
          (TauCeti.heatKernel (β * r₀) ⋆
            TauCeti.heatKernel (β * ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)))) (z - x) := by
        rw [convolution_def]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [add_sub_cancel_right, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
          diffHeatKernel_def]; rw [show z - (y + x) = z - x - y by abel]
      rw [hker, TauCeti.heatKernel_convolution_heatKernel (mul_pos hβ hr₀) (mul_pos hβ hsub),
        diffHeatKernel_def]; congr 1; ring
    refine ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · exact ((((integrable_diffHeatKernel hβ hr₀).comp_sub_right x).const_mul
        ((4 * π * (β * ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)))) ^ (-(d : ℝ) / 2))).mul_const
        |gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)|).mono'
        (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (diffHeatKernel_pos hβ hr₀ _),
            abs_of_pos (diffHeatKernel_pos hβ hsub _)]
          have hle := mul_le_mul_of_nonneg_left (diffHeatKernel_le hβ hsub (y - z))
            (diffHeatKernel_pos hβ hr₀ (y - x)).le
          calc diffHeatKernel β r₀ (y - x) * diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
                  |gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)|
              ≤ (diffHeatKernel β r₀ (y - x) *
                  ((4 * π * (β * ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)))) ^ (-(d : ℝ) / 2))) *
                  |gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ = _ := by ring)
    · have heval : (fun z ↦ ∫ y, ‖diffHeatKernel β r₀ (y - x) *
            diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
            (gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z))‖) =
          fun z ↦ diffHeatKernel β ((T₀ : ℝ) - (t₀ : ℝ)) (z - x) *
            |gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)| :=
        funext fun z ↦ by
          have : ∀ y, ‖diffHeatKernel β r₀ (y - x) *
              diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
              (gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z))‖ =
              (diffHeatKernel β r₀ (y - x) *
                diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z)) *
              |gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)| :=
            fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (diffHeatKernel_pos hβ hr₀ _)
                (diffHeatKernel_pos hβ hsub _))]
          simp_rw [this, integral_mul_const, hconv_y z]
      rw [heval]
      refine (hpi_log_int.norm.const_mul
        ((4 * π * (β * ((T₀ : ℝ) - (t₀ : ℝ)))) ^ (-(d : ℝ) / 2))).mono'
        ((((contDiff_diffHeatKernel (d := d) (k := 0) β _).continuous.comp
          (continuous_id.sub continuous_const)).mul
          (hpi_cont.mul (hpi_cont.log fun z ↦
            (gibbsDensity_pos hf hT hβ hlam z).ne')).abs).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ (sub_pos.2 ht₀T) _).le
            (abs_nonneg _)), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ (sub_pos.2 ht₀T) _) (abs_nonneg _))
  have hlhs_int : Integrable fun y ↦ diffHeatKernel β r₀ (y - x) *
      (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + r₀) y *
        Real.log (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + r₀) y)) := by
    have hhc : Continuous (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + r₀)) :=
      (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ hsub)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z)).continuous
    refine (((integrable_diffHeatKernel hβ hr₀).comp_sub_right x).const_mul M_log).mono'
      (((contDiff_diffHeatKernel (d := d) (k := 0) β r₀).continuous.comp
        (continuous_id.sub continuous_const)).mul
        (hhc.mul (hhc.log fun y ↦ (hLambda_pos hf hT hβ hlam hr₀T y).ne'))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffHeatKernel_pos hβ hr₀ _), mul_comm M_log]
        exact mul_le_mul_of_nonneg_left
          (abs_mul_log_le (hLambda_pos hf hT hβ hlam hr₀T y) (hLambda_le hf hT hβ hlam hr₀T y))
          (diffHeatKernel_pos hβ hr₀ _).le)
  have hstep1 : entropyFun f (T₀ : ℝ) β lam (t₀ : ℝ) x r₀ ≤
      (1 / hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) *
        ∫ y, ∫ z, diffHeatKernel β r₀ (y - x) *
          diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
          (gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)) := by
    rw [entropyFun]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [mul_assoc]
    refine integral_mono hlhs_int (hprod_int.integral_prod_left.congr (ae_of_all _ fun y ↦
      integral_congr_ae (ae_of_all _ fun z ↦ by ring))) fun y ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hjensen y) (diffHeatKernel_pos hβ hr₀ _).le
  have hswap : ∫ y, ∫ z, diffHeatKernel β r₀ (y - x) *
        diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) *
        (gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)) =
      ∫ z, diffHeatKernel β ((T₀ : ℝ) - (t₀ : ℝ)) (z - x) *
        (gibbsDensity f (T₀ : ℝ) β lam z * Real.log (gibbsDensity f (T₀ : ℝ) β lam z)) := by
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [integral_mul_const]
    congr 1
    have h1 : ∀ y, diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (y - z) =
        diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (z - y) := fun y ↦ by
      rw [← neg_sub z y, diffHeatKernel_neg]
    simp_rw [h1]
    rw [← integral_add_right_eq_self (fun y ↦ diffHeatKernel β r₀ (y - x) *
      diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (z - y)) x]
    have hker : ∫ y, diffHeatKernel β r₀ (y + x - x) *
          diffHeatKernel β ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)) (z - (y + x)) =
        (TauCeti.heatKernel (β * r₀) ⋆
          TauCeti.heatKernel (β * ((T₀ : ℝ) - ((t₀ : ℝ) + r₀)))) (z - x) := by
      rw [convolution_def]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [add_sub_cancel_right, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        diffHeatKernel_def]; rw [show z - (y + x) = z - x - y by abel]
    rw [hker, TauCeti.heatKernel_convolution_heatKernel (mul_pos hβ hr₀) (mul_pos hβ hsub),
      diffHeatKernel_def]; congr 1; ring
  refine hstep1.trans_eq ?_
  rw [hswap, ← integral_const_mul]
  have hmap : ∫ ω, Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω))
        ∂(optWienerMeasure f β lam t₀ T₀ x) =
      ∫ z, Real.log (gibbsDensity f (T₀ : ℝ) β lam z)
        ∂(doobMeasure f (T₀ : ℝ) β lam (t₀ : ℝ) x (T₀ : ℝ)) := by
    rw [← map_optProcess_optWienerMeasure hf hT hβ hlam x ht₀T le_rfl,
      integral_map (measurable_optProcess β t₀ x (T₀ : ℝ)).aemeasurable
        (hpi_cont.log fun z ↦ (gibbsDensity_pos hf hT hβ hlam z).ne').aestronglyMeasurable]
  rw [hmap, doobSemigroup_eq_integral_doobMeasure hf hT hβ hlam ht₀T le_rfl, doobSemigroup_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [doobKernel_def, hLambdaClosed_T]; ring


private lemma map_coe_timeMeasure (δ : ℝ≥0) :
    (TauCeti.Probability.timeMeasure δ).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (δ : ℝ)) := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    TauCeti.Probability.timeMeasure_apply δ (NNReal.continuous_coe.measurable hs),
    Measure.restrict_apply hs]
  congr 1
  ext r
  constructor
  · rintro ⟨t, ⟨ht_s, ht0, htδ⟩, rfl⟩
    exact ⟨ht_s, NNReal.coe_pos.2 ht0, NNReal.coe_le_coe.2 htδ⟩
  · rintro ⟨hr_s, hr0, hrδ⟩
    exact ⟨⟨r, hr0.le⟩, ⟨hr_s, hr0, hrδ⟩, rfl⟩

private lemma integrable_doobKernel_mul_optimalDrift_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t₀ r : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hr : 0 < r) (hrT : t₀ + r < T) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      doobKernel f T β lam t₀ x (t₀ + r) y * ‖optimalDrift f T β lam (t₀ + r) y‖ ^ 2 := by
  have hsub : 0 < T - (t₀ + r) := sub_pos.2 hrT
  have hh0 : 0 < hLambda f T β lam t₀ x := hLambda_pos hf hT hβ hlam (by linarith) x
  let h : EuclideanSpace ℝ (Fin d) → ℝ := hLambda f T β lam (t₀ + r)
  have hh_cd : ContDiff ℝ 2 h :=
    (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ hsub) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
      exact gibbsDensity_le hf hT hβ hlam z)).of_le (by norm_num)
  obtain ⟨C_fish, _, hC_fish⟩ := exists_norm_fderiv_hLambda_sq_div_le hf hT hβ hlam hrT
  have hpw : ∀ y : EuclideanSpace ℝ (Fin d),
      doobKernel f T β lam t₀ x (t₀ + r) y * ‖optimalDrift f T β lam (t₀ + r) y‖ ^ 2 =
        (4 * β ^ 2 / hLambda f T β lam t₀ x) *
          (diffHeatKernel β r (y - x) * (‖gradient h y‖ ^ 2 / h y)) := fun y ↦ by
    have hhp : 0 < h y := hLambda_pos hf hT hβ hlam hrT y
    have hlog : HasFDerivAt (fun z ↦ Real.log (h z)) ((h y)⁻¹ • fderiv ℝ h y) y :=
      (hh_cd.differentiable (by norm_num) y).hasFDerivAt.log hhp.ne'
    have hgl : gradient (fun z ↦ Real.log (h z)) y = (h y)⁻¹ • gradient h y := by
      simp only [gradient, hlog.fderiv, map_smul]
    have hdrift : ‖optimalDrift f T β lam (t₀ + r) y‖ ^ 2 =
        (4 * β ^ 2) * (‖gradient h y‖ ^ 2 / (h y) ^ 2) := by
      rw [optimalDrift_def, show hLambda f T β lam (t₀ + r) = h from rfl, hgl, smul_smul,
        norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow]; ring
    rw [doobKernel_def, show t₀ + r - t₀ = r by ring, hLambdaClosed_eq_of_lt f hrT y,
      show hLambda f T β lam (t₀ + r) y = h y from rfl, hdrift]
    field_simp [hh0.ne', hhp.ne']
  have hint_fish : Integrable fun y ↦ diffHeatKernel β r (y - x) * (‖gradient h y‖ ^ 2 / h y) :=
    (((integrable_diffHeatKernel hβ hr).comp_sub_right x).const_mul C_fish).mono'
      (((contDiff_diffHeatKernel (d := d) (k := 0) β r).continuous.comp
        (continuous_id.sub continuous_const)).mul
        (((hh_cd.gradient_right (m := 1) (by norm_num)).continuous.norm.pow 2).div
          hh_cd.continuous fun y ↦ (hLambda_pos hf hT hβ hlam hrT y).ne')).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ hr _).le
          (div_nonneg (sq_nonneg _) (hLambda_pos hf hT hβ hlam hrT y).le)),
          TauCeti.norm_gradient_eq_norm_fderiv, mul_comm C_fish]
        exact mul_le_mul_of_nonneg_left (hC_fish y) (diffHeatKernel_pos hβ hr _).le)
  simp_rw [hpw]
  exact hint_fish.const_mul _

private lemma continuous_optimalDrift {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hs : s < T) : Continuous (optimalDrift f T β lam s) := by
  have hh_cd : ContDiff ℝ 2 (hLambda f T β lam s) :=
    (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hs))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
        exact gibbsDensity_le hf hT hβ hlam z)).of_le (by norm_num)
  have hEq : optimalDrift f T β lam s =
      fun y ↦ (2 * β) • gradient (fun z ↦ Real.log (hLambda f T β lam s z)) y :=
    funext fun y ↦ optimalDrift_def f T β lam s y
  rw [hEq]
  exact (((hh_cd.log fun y ↦ (hLambda_pos hf hT hβ hlam hs y).ne').gradient_right
    (m := 1) (by norm_num)).continuous).const_smul (2 * β)

private lemma lintegral_doobKernel_mul_optimalDrift_sq_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (hlt : t₀ < T₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω)
        ∂(optWienerMeasure f β lam t₀ T₀ x) ∧
      ∫⁻ r in Ioo (0 : ℝ) ((T₀ - t₀ : ℝ≥0) : ℝ),
          ENNReal.ofReal (∫ y, doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + r) y *
            ‖optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + r) y‖ ^ 2) ≤
        ENNReal.ofReal (4 * β * ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω)
          ∂(optWienerMeasure f β lam t₀ T₀ x)) := by
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  set δ : ℝ≥0 := T₀ - t₀
  have hδ_coe : (δ : ℝ) = (T₀ : ℝ) - (t₀ : ℝ) := NNReal.coe_sub hlt.le
  have hδ_pos : 0 < (δ : ℝ) := by rw [hδ_coe]; exact sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
  have ht' : (t₀ : ℝ) < (T₀ : ℝ) := NNReal.coe_lt_coe.2 hlt
  let Q := optWienerMeasure f β lam t₀ T₀ x
  let F : ℝ → ℝ := entropyFun f (T₀ : ℝ) β lam (t₀ : ℝ) x
  let g : ℝ → ℝ := fun r ↦
    ∫ y, doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + r) y *
      ‖optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + r) y‖ ^ 2
  let ElogD : ℝ := ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω) ∂Q
  have hlogD_eq : ElogD =
      (∫ ω, Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω)) ∂Q) -
        Real.log (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) := by
    have hh0 : hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x ≠ 0 := (hLambda_pos hf hT hβ hlam ht' x).ne'
    have hpw : ∀ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω) =
        Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω)) -
          Real.log (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) := fun ω ↦ by
      rw [optRadonNikodym_of_lt f β lam hlt,
        Real.log_div (gibbsDensity_pos hf hT hβ hlam _).ne' hh0]
    have hlogπ_int : Integrable (fun ω ↦
        Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω))) Q := by
      have hM : partitionFunc f (T₀ : ℝ) β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
      have heq : (fun ω ↦
            Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω))) =
          fun ω ↦ -invTemp (T₀ : ℝ) β lam * f (optProcess β t₀ x (T₀ : ℝ) ω) -
            Real.log (partitionFunc f (T₀ : ℝ) β lam) := funext fun ω ↦ by
        rw [gibbsDensity_def, Real.log_div (Real.exp_pos _).ne' hM, Real.log_exp]
      rw [heq]
      exact ((integrable_f_optProcess_optWienerMeasure hf hT hβ hlam hlt.le x).const_mul _).sub
        (integrable_const _)
    dsimp only [ElogD]
    simp_rw [hpw]; rw [integral_sub hlogπ_int (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) (δ : ℝ), HasDerivAt F ((1 / (4 * β)) * g r) r := fun r hr ↦
    hasDerivAt_entropyFun hf hT hβ hlam x hr.1 (by linarith [hr.2, hδ_coe])
  have hg_nn : ∀ r ∈ Ioo (0 : ℝ) (δ : ℝ), 0 ≤ g r := fun r hr ↦
    integral_nonneg fun y ↦ mul_nonneg
      (doobKernel_pos hf hT hβ hlam (by linarith [hr.1]) (by linarith [hr.2, hδ_coe]) x y).le
      (sq_nonneg _)
  have hF_mono : MonotoneOn F (Ioo (0 : ℝ) (δ : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (δ : ℝ))
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      rw [(hderiv r hr).deriv]
      exact mul_nonneg (by positivity) (hg_nn r hr)
  have hF_ge : ∀ r ∈ Ioo (0 : ℝ) (δ : ℝ),
      Real.log (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) ≤ F r := by
    intro r hr
    refine le_of_tendsto (tendsto_entropyFun_zero hf hT hβ hlam ht' x) ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε
    exact hF_mono ⟨hε.1, hε.2.trans hr.2⟩ hr hε.2.le
  have hF_le : ∀ r ∈ Ioo (0 : ℝ) (δ : ℝ),
      F r ≤ ∫ ω, Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω)) ∂Q :=
    fun r hr ↦ entropyFun_le_integral_log_gibbs hf hT hβ hlam x hr.1 (by linarith [hr.2, hδ_coe])
  have hElogD_nn : 0 ≤ ElogD := by
    have hmid : (δ : ℝ) / 2 ∈ Ioo (0 : ℝ) (δ : ℝ) := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
    rw [hlogD_eq]; linarith [hF_ge _ hmid, hF_le _ hmid]
  refine ⟨hElogD_nn, ?_⟩
  have hlint_deriv : ∫⁻ r in Ioo (0 : ℝ) (δ : ℝ), ENNReal.ofReal ((1 / (4 * β)) * g r) ≤
      ENNReal.ofReal ElogD := by
    rw [MeasureTheory.lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Ioo
      (fun r hr ↦ (hderiv r hr).hasDerivWithinAt) hF_mono]
    calc volume (F '' Ioo (0 : ℝ) (δ : ℝ))
        ≤ volume (Icc (Real.log (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x))
            (∫ ω, Real.log (gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω))
              ∂Q)) :=
          measure_mono (Set.image_subset_iff.2 fun r hr ↦ ⟨hF_ge r hr, hF_le r hr⟩)
      _ = ENNReal.ofReal ElogD := by rw [Real.volume_Icc, ← hlogD_eq]
  have hscale : (fun r ↦ ENNReal.ofReal (g r)) =
      fun r ↦ ENNReal.ofReal (4 * β) * ENNReal.ofReal ((1 / (4 * β)) * g r) := funext fun r ↦ by
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * β)]
    congr 1; field_simp [hβ.ne']
  rw [hscale, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * β)]
  gcongr

private lemma lintegral_optControl_norm_sq_slice {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ≥0} (hr0 : 0 < (r : ℝ))
    (hrT : (t₀ : ℝ) + (r : ℝ) < (T₀ : ℝ)) :
    ∫⁻ ω, ENNReal.ofReal (‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (r : ℝ)) ω‖ ^ 2)
        ∂(optWienerMeasure f β lam t₀ T₀ x) =
      ENNReal.ofReal (∫ y, doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + (r : ℝ)) y *
        ‖optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r : ℝ)) y‖ ^ 2) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ‖optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r : ℝ)) y‖ ^ 2
  have hφ_cont : Continuous φ := (continuous_optimalDrift hf hT hβ hlam hrT).norm.pow 2
  have hEq_ω : (fun ω ↦ ENNReal.ofReal (‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (r : ℝ)) ω‖ ^ 2)) =
      fun ω ↦ ENNReal.ofReal (φ (optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω)) := funext fun ω ↦ by
    dsimp only [φ]
    rw [optControl_apply, ite_eq_left_iff.mpr fun h ↦ absurd hrT h]
  have hker_cont : Continuous (doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + (r : ℝ))) := by
    have hhc : Continuous (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r : ℝ))) :=
      (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hrT))
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z)).continuous
    have hEq_y : doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + (r : ℝ)) =
        fun y ↦ diffHeatKernel β (r : ℝ) (y - x) *
          hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r : ℝ)) y /
          hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x := funext fun y ↦ by
      rw [doobKernel_def, show (t₀ : ℝ) + (r : ℝ) - (t₀ : ℝ) = (r : ℝ) by ring,
        hLambdaClosed_eq_of_lt f hrT y]
    rw [hEq_y]
    exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (r : ℝ)).continuous.comp
      (continuous_id.sub continuous_const)).mul hhc).div_const _
  calc ∫⁻ ω, ENNReal.ofReal (‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (r : ℝ)) ω‖ ^ 2)
          ∂(optWienerMeasure f β lam t₀ T₀ x)
      = ∫⁻ ω, ENNReal.ofReal (φ (optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω))
          ∂(optWienerMeasure f β lam t₀ T₀ x) := by rw [hEq_ω]
    _ = ∫⁻ y, ENNReal.ofReal (φ y)
          ∂((optWienerMeasure f β lam t₀ T₀ x).map (optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)))) :=
        (lintegral_map hφ_cont.measurable.ennreal_ofReal
          (measurable_optProcess β t₀ x _)).symm
    _ = ∫⁻ y, ENNReal.ofReal (φ y)
          ∂(doobMeasure f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + (r : ℝ))) := by
        rw [map_optProcess_optWienerMeasure hf hT hβ hlam x (by linarith) hrT.le]
    _ = ∫⁻ y, ENNReal.ofReal (doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + (r : ℝ)) y) *
          ENNReal.ofReal (φ y) := by
        rw [doobMeasure_def, lintegral_withDensity_eq_lintegral_mul volume
          hker_cont.measurable.ennreal_ofReal hφ_cont.measurable.ennreal_ofReal]
        rfl
    _ = ∫⁻ y, ENNReal.ofReal (doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + (r : ℝ)) y *
          φ y) := by
        congr 1; funext y
        rw [← ENNReal.ofReal_mul (doobKernel_pos hf hT hβ hlam (by linarith) hrT.le x y).le]
    _ = ENNReal.ofReal (∫ y, doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + (r : ℝ)) y *
          φ y) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal
          (integrable_doobKernel_mul_optimalDrift_sq hf hT hβ hlam hr0 hrT x)
          (ae_of_all _ fun y ↦ mul_nonneg
            (doobKernel_pos hf hT hβ hlam (by linarith) hrT.le x y).le (sq_nonneg _))

/-- Product-space `L²` integrability and exact energy-dissipation bound:
`∫ ‖u^*(t₀ + r, ω)‖² d(timeMeasure (T₀ - t₀) × Q^*) ≤ 4β E_{Q^*}[log D]`. -/
theorem integrable_optControl_norm_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ ≤ T₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : ℝ≥0 × CanonWienerSpace d ↦
        ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2‖ ^ 2)
      ((TauCeti.Probability.timeMeasure (T₀ - t₀)).prod (optWienerMeasure f β lam t₀ T₀ x)) ∧
      (t₀ < T₀ →
        ∫ p : ℝ≥0 × CanonWienerSpace d,
            ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2‖ ^ 2
          ∂((TauCeti.Probability.timeMeasure (T₀ - t₀)).prod
            (optWienerMeasure f β lam t₀ T₀ x)) ≤
        4 * β * ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω)
          ∂(optWienerMeasure f β lam t₀ T₀ x)) := by
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  rcases htT.eq_or_lt with rfl | hlt
  · rw [tsub_self, TauCeti.Probability.timeMeasure_zero, Measure.zero_prod]
    exact ⟨integrable_zero_measure, fun h ↦ absurd h (lt_irrefl _)⟩
  set δ : ℝ≥0 := T₀ - t₀
  have hδ_coe : (δ : ℝ) = (T₀ : ℝ) - (t₀ : ℝ) := NNReal.coe_sub hlt.le
  obtain ⟨hElogD_nn, hlint_g⟩ := lintegral_doobKernel_mul_optimalDrift_sq_le hf hT hβ hlam hlt x
  let H : ℝ≥0 × CanonWienerSpace d → ℝ := fun p ↦
    ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2‖ ^ 2
  have hH_meas : Measurable H := ((measurable_optControl_prod hf hT hβ hlam x).norm).pow_const 2
  have hae_Ioo : ∀ᵐ r : ℝ≥0 ∂(TauCeti.Probability.timeMeasure δ),
      0 < (r : ℝ) ∧ (r : ℝ) < (δ : ℝ) := by
    have hδ_null : TauCeti.Probability.timeMeasure δ ({δ} : Set ℝ≥0) = 0 := by
      rw [TauCeti.Probability.timeMeasure_apply δ (measurableSet_singleton δ)]
      refine nonpos_iff_eq_zero.1 ?_
      calc volume (((↑) : ℝ≥0 → ℝ) '' ({δ} ∩ Ioc 0 δ))
          ≤ volume ({(δ : ℝ)} : Set ℝ) := measure_mono (by
            rintro _ ⟨t, ⟨rfl, _⟩, rfl⟩; exact Set.mem_singleton _)
        _ = 0 := Real.volume_singleton
    have hne : ∀ᵐ r ∂(TauCeti.Probability.timeMeasure δ), r ≠ δ := by
      rw [ae_iff]; simpa using hδ_null
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_timeMeasure δ, hne] with r hr hrne
    exact ⟨NNReal.coe_pos.2 hr.1, NNReal.coe_lt_coe.2 (lt_of_le_of_ne hr.2 hrne)⟩
  have hprod_le : ∫⁻ p, ENNReal.ofReal (H p)
        ∂((TauCeti.Probability.timeMeasure δ).prod (optWienerMeasure f β lam t₀ T₀ x)) ≤
      ENNReal.ofReal (4 * β * ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω)
        ∂(optWienerMeasure f β lam t₀ T₀ x)) := by
    rw [MeasureTheory.lintegral_prod _ hH_meas.ennreal_ofReal.aemeasurable]
    let g : ℝ → ℝ := fun r ↦
      ∫ y, doobKernel f (T₀ : ℝ) β lam (t₀ : ℝ) x ((t₀ : ℝ) + r) y *
        ‖optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + r) y‖ ^ 2
    have hcongr : ∫⁻ r : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (H (r, ω))
            ∂(optWienerMeasure f β lam t₀ T₀ x)
          ∂(TauCeti.Probability.timeMeasure δ) =
        ∫⁻ r : ℝ≥0, ENNReal.ofReal (g (r : ℝ)) ∂(TauCeti.Probability.timeMeasure δ) :=
      lintegral_congr_ae (by
        filter_upwards [hae_Ioo] with r hr
        exact lintegral_optControl_norm_sq_slice hf hT hβ hlam x hr.1 (by linarith [hr.2, hδ_coe]))
    rw [hcongr]
    have hmap : ∫⁻ r : ℝ≥0, ENNReal.ofReal (g (r : ℝ)) ∂(TauCeti.Probability.timeMeasure δ) =
        ∫⁻ r in Ioo (0 : ℝ) (δ : ℝ), ENNReal.ofReal (g r) := by
      have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ici
      rw [← hemb.lintegral_map (fun r ↦ ENNReal.ofReal (g r)), map_coe_timeMeasure,
        Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    rw [hmap]
    exact hlint_g
  have hH_int : Integrable H
      ((TauCeti.Probability.timeMeasure δ).prod (optWienerMeasure f β lam t₀ T₀ x)) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    have henorm : ∫⁻ p, ‖H p‖ₑ
          ∂((TauCeti.Probability.timeMeasure δ).prod (optWienerMeasure f β lam t₀ T₀ x)) =
        ∫⁻ p, ENNReal.ofReal (H p)
          ∂((TauCeti.Probability.timeMeasure δ).prod (optWienerMeasure f β lam t₀ T₀ x)) := by
      congr 1; funext p; exact Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [HasFiniteIntegral, henorm]
    exact hprod_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hH_int, fun _ ↦ ?_⟩
  have hofReal : ENNReal.ofReal (∫ p, H p
        ∂((TauCeti.Probability.timeMeasure δ).prod (optWienerMeasure f β lam t₀ T₀ x))) ≤
      ENNReal.ofReal (4 * β * ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω)
        ∂(optWienerMeasure f β lam t₀ T₀ x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ fun p ↦ sq_nonneg _)]
    exact hprod_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hElogD_nn)).1 hofReal

end EntropyDissipation

end Papers.arxiv_2605_24485

end
