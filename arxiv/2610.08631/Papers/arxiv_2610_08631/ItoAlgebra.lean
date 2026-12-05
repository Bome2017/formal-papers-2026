module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization

/-!
# Calculus Rules for Continuous Brownian Itô Processes

This module provides algebraic and time-dependent calculus rules for
`ProbabilityTheory.IsItoProcess` used across the formalization of Balázs Hoffmann and
Miklós Rásonyi, *"Exponential investors with weakly mean-reverting prices"*
(`arXiv:2610.08631v1`), including scalar multiplication, subtraction, polarization product rule
(integration by parts), deterministic $C^1$ time functions, and exponentials of cumulative
time integrals.

## Main Results

* `Papers.arxiv_2610_08631.isItoProcess_const_mul`,
  `Papers.arxiv_2610_08631.isItoProcess_neg`,
  `Papers.arxiv_2610_08631.isItoProcess_sub`: linearity of `IsItoProcess`.
* `Papers.arxiv_2610_08631.isItoProcess_mul`: Itô product rule for two continuous Brownian Itô
  processes via polarization.
* `Papers.arxiv_2610_08631.isItoProcess_det_time`: deterministic $C^1$ time processes as Itô
  processes with zero diffusion.
* `Papers.arxiv_2610_08631.isItoProcess_exp_integral`: exponentials $\exp(\int_0^t a_s\,ds)$ of
  continuous adapted integrals as Itô processes with zero diffusion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Scaling a continuous Brownian Itô process by a constant `c`. -/
theorem isItoProcess_const_mul {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.stronglyPredictable_drift.const_mul c,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    hX.locallyBrownianIntegrable_diff.const_mul c, ?_⟩
  filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift,
    hW.localItoIntegral_const_mul_indist hX.ae_continuous_W c
      hX.locallyBrownianIntegrable_diff] with ω hω hi hmul t
  rw [hmul t, integral_const_mul, hω t]
  ring

/-- Negating a continuous Brownian Itô process. -/
theorem isItoProcess_neg {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (-X) (-μ) (-σ) := by
  have h := isItoProcess_const_mul hX (-1)
  have h1 : (fun t ω ↦ (-1 : ℝ) * X t ω) = -X := by ext t ω; simp [Pi.neg_apply]
  have h2 : (fun t ω ↦ (-1 : ℝ) * μ t ω) = -μ := by ext t ω; simp [Pi.neg_apply]
  have h3 : (fun t ω ↦ (-1 : ℝ) * σ t ω) = -σ := by ext t ω; simp [Pi.neg_apply]
  rwa [h1, h2, h3] at h

/-- Subtracting two continuous Brownian Itô processes. -/
theorem isItoProcess_sub {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (X₁ - X₂) (μ₁ - μ₂) (σ₁ - σ₂) := by
  simpa [sub_eq_add_neg] using h₁.add (isItoProcess_neg h₂)

/-- Product rule (integration by parts) for two continuous Brownian Itô processes via
polarization of `x ↦ x ^ 2`. -/
theorem isItoProcess_mul {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hsq_cont : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : ∀ x : ℝ, deriv (fun z : ℝ ↦ z ^ 2) x = 2 * x := fun x ↦ by
    simp [pow_one, mul_comm]
  have hd2 : ∀ x : ℝ, deriv (deriv (fun z : ℝ ↦ z ^ 2)) x = 2 := fun x ↦ by
    have hfun : deriv (fun z : ℝ ↦ z ^ 2) = fun z : ℝ ↦ 2 * z := funext hd1
    rw [hfun]; simp
  have hsum_sq := (h₁.add h₂).comp_contDiff hsq_cont
  have hx1_sq := h₁.comp_contDiff hsq_cont
  have hx2_sq := h₂.comp_contDiff hsq_cont
  have hpol := isItoProcess_const_mul (isItoProcess_sub (isItoProcess_sub hsum_sq hx1_sq) hx2_sq)
    (1 / 2)
  have hX_eq : (fun t ω ↦ (1 / 2 : ℝ) *
      (((X₁ + X₂) t ω) ^ 2 - X₁ t ω ^ 2 - X₂ t ω ^ 2)) =
      fun t ω ↦ X₁ t ω * X₂ t ω := by
    ext t ω; simp only [Pi.add_apply]; ring
  have hμ_eq : (fun t ω ↦ (1 / 2 : ℝ) *
      ((deriv (fun x : ℝ ↦ x ^ 2) ((X₁ + X₂) t ω) * (μ₁ + μ₂) t ω +
          1 / 2 * deriv (deriv (fun x : ℝ ↦ x ^ 2)) ((X₁ + X₂) t ω) * ((σ₁ + σ₂) t ω) ^ 2) -
        (deriv (fun x : ℝ ↦ x ^ 2) (X₁ t ω) * μ₁ t ω +
          1 / 2 * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (X₁ t ω) * σ₁ t ω ^ 2) -
        (deriv (fun x : ℝ ↦ x ^ 2) (X₂ t ω) * μ₂ t ω +
          1 / 2 * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (X₂ t ω) * σ₂ t ω ^ 2))) =
      fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω := by
    ext t ω
    rw [hd1, hd1, hd1, hd2, hd2, hd2]
    simp only [Pi.add_apply]
    ring
  have hσ_eq : (fun t ω ↦ (1 / 2 : ℝ) *
      (deriv (fun x : ℝ ↦ x ^ 2) ((X₁ + X₂) t ω) * (σ₁ + σ₂) t ω -
        deriv (fun x : ℝ ↦ x ^ 2) (X₁ t ω) * σ₁ t ω -
        deriv (fun x : ℝ ↦ x ^ 2) (X₂ t ω) * σ₂ t ω)) =
      fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω := by
    ext t ω
    rw [hd1, hd1, hd1]
    simp only [Pi.add_apply]
    ring
  change IsItoProcess ℱ W P
    (fun t ω ↦ (1 / 2 : ℝ) * (((X₁ + X₂) t ω) ^ 2 - X₁ t ω ^ 2 - X₂ t ω ^ 2))
    (fun t ω ↦ (1 / 2 : ℝ) *
      ((deriv (fun x : ℝ ↦ x ^ 2) ((X₁ + X₂) t ω) * (μ₁ + μ₂) t ω +
          1 / 2 * deriv (deriv (fun x : ℝ ↦ x ^ 2)) ((X₁ + X₂) t ω) * ((σ₁ + σ₂) t ω) ^ 2) -
        (deriv (fun x : ℝ ↦ x ^ 2) (X₁ t ω) * μ₁ t ω +
          1 / 2 * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (X₁ t ω) * σ₁ t ω ^ 2) -
        (deriv (fun x : ℝ ↦ x ^ 2) (X₂ t ω) * μ₂ t ω +
          1 / 2 * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (X₂ t ω) * σ₂ t ω ^ 2)))
    (fun t ω ↦ (1 / 2 : ℝ) *
      (deriv (fun x : ℝ ↦ x ^ 2) ((X₁ + X₂) t ω) * (σ₁ + σ₂) t ω -
        deriv (fun x : ℝ ↦ x ^ 2) (X₁ t ω) * σ₁ t ω -
        deriv (fun x : ℝ ↦ x ^ 2) (X₂ t ω) * σ₂ t ω)) at hpol
  rwa [hX_eq, hμ_eq, hσ_eq] at hpol

/-- Any deterministic $C^1$ function of time is a continuous Brownian Itô process with zero
diffusion. -/
theorem isItoProcess_det_time (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {g g' : ℝ → ℝ}
    (hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg'_cont : Continuous g') :
    IsItoProcess ℱ W P (fun t _ ↦ g (t : ℝ)) (fun t _ ↦ g' (t : ℝ)) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
  have hg_cont : Continuous g := hg_diff.continuous
  have hX_pred : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ fun _ : Ω ↦ g (t : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hg_cont.comp NNReal.continuous_coe)
  have hμ_pred : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ fun _ : Ω ↦ g' (t : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hg'_cont.comp NNReal.continuous_coe)
  refine ⟨hW, hc, hX_pred, .of_forall fun _ ↦ hg_cont.comp NNReal.continuous_coe, hμ_pred,
    .of_forall fun _ T ↦
      (hg'_cont.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp only [NNReal.coe_zero, Pi.zero_apply, h0 t, add_zero]
  rw [nnvolume_def, ← timeMeasure_def, TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
    ← intervalIntegral.integral_of_le t.coe_nonneg]
  have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), g' (s.toNNReal : ℝ) = ∫ s in (0 : ℝ)..(t : ℝ), g' s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      rw [Real.coe_toNNReal s hs.1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
    (hg'_cont.intervalIntegrable 0 (t : ℝ))]
  ring

/-- The exponential of the cumulative Lebesgue integral of a continuous adapted process `a` is a
continuous Brownian Itô process with drift `Y * a` and zero diffusion. -/
theorem isItoProcess_exp_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a : ℝ≥0 → Ω → ℝ}
    (ha_adap : StronglyAdapted ℱ a) (ha_cont : ∀ ω, Continuous (fun t ↦ a t ω)) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (∫ s in Ioc 0 t, a s ω ∂nnvolume)
    IsItoProcess ℱ W P Y (fun t ω ↦ Y t ω * a t ω) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Y
  have ha_pred : IsStronglyPredictable ℱ a := ha_adap.isStronglyPredictable_of_continuous ha_cont
  have hY_pred : IsStronglyPredictable ℱ Y :=
    Real.continuous_exp.comp_stronglyMeasurable (isStronglyPredictable_integral_Ioc ha_pred)
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := fun ω ↦
    Real.continuous_exp.comp (continuous_integral_Ioc_of_forall_integrable fun T ↦
      (ha_cont ω).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine ⟨hW, hc, hY_pred, .of_forall hY_cont, hY_pred.mul ha_pred,
    .of_forall fun ω T ↦
      ((hY_cont ω).mul (ha_cont ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp only [Pi.zero_apply, h0 t, add_zero]
  let F : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, a s.toNNReal ω
  have hF_cont : Continuous (fun s : ℝ ↦ a s.toNNReal ω) :=
    (ha_cont ω).comp continuous_real_toNNReal
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (a u.toNNReal ω) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 u)
      hF_cont.stronglyMeasurable.stronglyMeasurableAtFilter hF_cont.continuousAt
  have hExp_deriv : ∀ u : ℝ,
      HasDerivAt (fun r ↦ Real.exp (F r)) (Real.exp (F u) * a u.toNNReal ω) u := fun u ↦
    (hF_deriv u).exp
  have hExp_cont : Continuous (fun u ↦ Real.exp (F u) * a u.toNNReal ω) :=
    (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hF_cont.intervalIntegrable a b) 0)).mul
      hF_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hExp_deriv u)
    (hExp_cont.intervalIntegrable (0 : ℝ) (t : ℝ))
  have hFu_eq : ∀ u : ℝ, 0 ≤ u → Real.exp (F u) = Y u.toNNReal ω := fun u hu ↦ by
    dsimp only [Y, F]
    congr 1
    rw [nnvolume_def, ← timeMeasure_def, TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
      ← intervalIntegral.integral_of_le u.toNNReal.coe_nonneg]
    simp [Real.coe_toNNReal u hu]
  have hF0 : Real.exp (F 0) = 1 := by simp [F]
  have hY0 : Y 0 ω = 1 := by simp [Y]
  have hYt : Y t ω = Real.exp (F (t : ℝ)) := by
    simpa [Real.toNNReal_coe] using (hFu_eq (t : ℝ) t.coe_nonneg).symm
  have hint_eq : ∫ s in Ioc 0 t, Y s ω * a s ω ∂nnvolume =
      ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (F u) * a u.toNNReal ω := by
    rw [nnvolume_def, ← timeMeasure_def, TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hu
      rw [hFu_eq u hu.1]
  linarith [hftc, hF0, hY0, hYt, hint_eq]

end Papers.arxiv_2610_08631
