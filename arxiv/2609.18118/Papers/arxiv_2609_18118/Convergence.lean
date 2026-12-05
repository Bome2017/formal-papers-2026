module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.Dissipation
public import Papers.arxiv_2609_18118.WFRFlow
public import PaperLib.Analysis.ODE.RiccatiSplitting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence of Wasserstein--Fisher--Rao Gradient Flows in Symmetrised KL Divergence

This module formalizes Eq. `(6)` (`\label{eq:derivative_kl}`, lines 176–179) and Section 4
(`\label{sec:convlogconc}`, lines 490–585) of `arXiv:2609.18118v1`, establishing the instantaneous
dissipation inequalities and exponential decay of Jeffreys' symmetrised Kullback--Leibler divergence
and the forward Kullback--Leibler divergence along continuous-time Wasserstein--Fisher--Rao (WFR)
gradient flows for strongly log-concave targets.

## Main declarations

- **KL time derivative along WFR flows**:
  - `Papers.arxiv_2609_18118.hasDerivAt_toReal_klDiv_wfrFlow`: Eq. `(6)`, showing
    $\frac{d}{dt}\mathrm{KL}(\mu_t \| \pi) = -\mathcal{I}(\mu_t \| \pi) -
    \mathrm{Var}_{\mu_t}[\log(\rho_t / \rho_\pi)]$.
- **Instantaneous WFR Jeffreys' dissipation bound**:
  - `Papers.arxiv_2609_18118.wfr_jeffreys_deriv_le`: instantaneous WFR dissipation bound
    $\frac{d}{dt} J(\mu_t, \pi) \le -(2\min(\alpha_\pi, \alpha_t) + 1) J(\mu_t, \pi) \le
    -(\alpha_\pi + 1) J(\mu_t, \pi)$.
- **Exponential convergence rates (Proposition 1, Eq. (18), Remark 2)**:
  - `Papers.arxiv_2609_18118.jeffreysDiv_decay_wfrFlow`: Proposition 1, exponential decay
    $J(\mu_t, \pi) \le J(\mu_0, \pi) e^{-t(\alpha_\pi + 1)}$.
  - `Papers.arxiv_2609_18118.klDiv_decay_wfrFlow`: Eq. `(18)`,
    forward KL decay $\mathrm{KL}(\mu_t \| \pi) \le J(\mu_0, \pi) e^{-t(\alpha_\pi + 1)}$.
  - `Papers.arxiv_2609_18118.jeffreysDiv_decay_wfrFlow_sharp`: Remark 2, sharp time-integrated
    decay $J(\mu_t, \pi) \le J(\mu_0, \pi) \exp(-(2 \int_0^t \min(\alpha_\pi, \alpha_u)\,du + t))$.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 2 (`\label{eq:derivative_kl}`, lines 176–179): `hasDerivAt_toReal_klDiv_wfrFlow`.
  - Section 4 (`\label{sec:convlogconc}`, lines 490–585):
    - `\label{prop:decayJexactWFR}` (lines 507–554): `wfr_jeffreys_deriv_le`,
      `jeffreysDiv_decay_wfrFlow`.
    - `\label{eq:kl_decay_symmetrised}` (lines 570–575): `klDiv_decay_wfrFlow`.
    - Remark 2 (lines 577–584): `jeffreysDiv_decay_wfrFlow_sharp`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory ODE Real Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace Interval Gradient

namespace Papers.arxiv_2609_18118

section WFRFlowConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma hasDerivWithinAt_integral_of_dominated_Ici {F F' : ℝ → E → ℝ} {t₀ r : ℝ}
    (ht₀ : 0 ≤ t₀) (hr_pos : 0 < r) {bound : E → ℝ} (h_bound : Integrable bound volume)
    (hF_int : ∀ t ∈ Metric.ball t₀ r ∩ Set.Ici 0, Integrable (F t) volume)
    (hF'_dom : ∀ t ∈ Metric.ball t₀ r ∩ Set.Ici 0, ∀ x : E, ‖F' t x‖ ≤ bound x)
    (hF_deriv : ∀ t ∈ Metric.ball t₀ r ∩ Set.Ici 0, ∀ x : E,
      HasDerivAt (fun u : ℝ ↦ F u x) (F' t x) t) :
    HasDerivWithinAt (fun t : ℝ ↦ ∫ x : E, F t x ∂volume)
      (∫ x : E, F' t₀ x ∂volume) (Set.Ici 0) t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let S_nhds : Set ℝ := Metric.ball t₀ r ∩ (Set.Ici 0 \ {t₀})
  have hS_mem : S_nhds ∈ 𝓝[Set.Ici 0 \ {t₀}] t₀ := by
    simpa only [S_nhds, Set.inter_comm] using
      inter_mem_nhdsWithin (Set.Ici 0 \ {t₀}) (Metric.ball_mem_nhds t₀ hr_pos)
  have h_eq_int :
      (fun t : ℝ ↦ (t - t₀)⁻¹ • ((∫ x : E, F t x ∂volume) - ∫ x : E, F t₀ x ∂volume)) =ᶠ[
        𝓝[Set.Ici 0 \ {t₀}] t₀]
      fun t : ℝ ↦ ∫ x : E, (t - t₀)⁻¹ * (F t x - F t₀ x) ∂volume := by
    filter_upwards [hS_mem] with t ht
    have ht_in : t ∈ Metric.ball t₀ r ∩ Set.Ici 0 := ⟨ht.1, ht.2.1⟩
    have ht₀_in : t₀ ∈ Metric.ball t₀ r ∩ Set.Ici 0 := ⟨Metric.mem_ball_self hr_pos, ht₀⟩
    rw [← integral_sub (hF_int t ht_in) (hF_int t₀ ht₀_in), smul_eq_mul, ← integral_const_mul]
  refine Tendsto.congr' h_eq_int.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ h_bound ?_
  · filter_upwards [hS_mem] with t ht
    have ht_in : t ∈ Metric.ball t₀ r ∩ Set.Ici 0 := ⟨ht.1, ht.2.1⟩
    have ht₀_in : t₀ ∈ Metric.ball t₀ r ∩ Set.Ici 0 := ⟨Metric.mem_ball_self hr_pos, ht₀⟩
    exact ((hF_int t ht_in).sub (hF_int t₀ ht₀_in)).const_mul (t - t₀)⁻¹ |>.aestronglyMeasurable
  · filter_upwards [hS_mem] with t ht
    refine ae_of_all _ fun x ↦ ?_
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have h_sub_in : Set.Icc t t₀ ⊆ Metric.ball t₀ r ∩ Set.Ici 0 := by
        intro u hu
        refine ⟨?_, ht.2.1.trans hu.1⟩
        have hbt := ht.1
        rw [Metric.mem_ball, Real.dist_eq] at hbt ⊢
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
        have ht1 := (abs_lt.mp hbt).1
        linarith [hu.1]
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ F u x) (fun u ↦ F' u x) hlt
        (fun u hu ↦ (hF_deriv u (h_sub_in hu) x).continuousAt.continuousWithinAt)
        (fun u hu ↦ hF_deriv u (h_sub_in (Set.Ioo_subset_Icc_self hu)) x)
      have hc_in : c ∈ Metric.ball t₀ r ∩ Set.Ici 0 := h_sub_in (Set.Ioo_subset_Icc_self hc_mem)
      have h_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne
      have h_slope : (t - t₀)⁻¹ * (F t x - F t₀ x) = F' c x := by
        have h1 : F t₀ x - F t x = F' c x * (t₀ - t) :=
          (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc_eq.symm
        calc (t - t₀)⁻¹ * (F t x - F t₀ x) = (t - t₀)⁻¹ * (-(F t₀ x - F t x)) := by ring
          _ = (t - t₀)⁻¹ * (-(F' c x * (t₀ - t))) := by rw [h1]
          _ = F' c x := by field_simp [h_ne]; ring
      rw [h_slope]
      exact hF'_dom c hc_in x
    · exact absurd rfl ht.2.2
    · have h_sub_in : Set.Icc t₀ t ⊆ Metric.ball t₀ r ∩ Set.Ici 0 := by
        intro u hu
        refine ⟨?_, ht₀.trans hu.1⟩
        have hbt := ht.1
        rw [Metric.mem_ball, Real.dist_eq] at hbt ⊢
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have ht2 := (abs_lt.mp hbt).2
        linarith [hu.2]
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ F u x) (fun u ↦ F' u x) hgt
        (fun u hu ↦ (hF_deriv u (h_sub_in hu) x).continuousAt.continuousWithinAt)
        (fun u hu ↦ hF_deriv u (h_sub_in (Set.Ioo_subset_Icc_self hu)) x)
      have hc_in : c ∈ Metric.ball t₀ r ∩ Set.Ici 0 := h_sub_in (Set.Ioo_subset_Icc_self hc_mem)
      have h_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have h_slope : (t - t₀)⁻¹ * (F t x - F t₀ x) = F' c x := by
        have h1 : F t x - F t₀ x = F' c x * (t - t₀) := (div_eq_iff h_ne).mp hc_eq.symm
        rw [h1]; field_simp [h_ne]
      rw [h_slope]
      exact hF'_dom c hc_in x
  · refine ae_of_all _ fun x ↦ ?_
    have h_dw : HasDerivWithinAt (fun u : ℝ ↦ F u x) (F' t₀ x) (Set.Ici 0) t₀ :=
      (hF_deriv t₀ ⟨Metric.mem_ball_self hr_pos, ht₀⟩ x).hasDerivWithinAt
    have h_slope_eq :
        slope (fun u ↦ F u x) t₀ = fun u : ℝ ↦ (u - t₀)⁻¹ * (F u x - F t₀ x) := by
      ext u; simp [slope_def_field, div_eq_inv_mul]
    simpa [h_slope_eq] using hasDerivWithinAt_iff_tendsto_slope.mp h_dw

private lemma aestronglyMeasurable_wfrTimeDeriv {V_π : E → ℝ} {V : ℝ → E → ℝ} {α : ℝ → ℝ}
    {t₀ r : ℝ} (ht₀ : 0 ≤ t₀) (hr_pos : 0 < r)
    (hα_loc : ∀ t ∈ Metric.ball t₀ r ∩ Set.Ici 0,
      ∃ L_t : ℝ, StrongLogConcaveSmoothPotential (V t) (α t) L_t)
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun t ↦ logConcaveDensity (V t))) :
    AEStronglyMeasurable
      (fun x : E ↦ wassersteinFlowOp V_π (logConcaveDensity (V t₀)) x +
        fisherRaoFlowOp V_π (logConcaveDensity (V t₀)) x) volume := by
  classical
  let ρ (t : ℝ) (x : E) : ℝ := logConcaveDensity (V t) x
  let dtρ₀ (x : E) : ℝ := wassersteinFlowOp V_π (ρ t₀) x + fisherRaoFlowOp V_π (ρ t₀) x
  let slope (k : ℕ) (x : E) : ℝ :=
    if t₀ + 1 / ((k : ℝ) + 1) ∈ Metric.ball t₀ r then
      ((1 : ℝ) / ((k : ℝ) + 1))⁻¹ * (ρ (t₀ + 1 / ((k : ℝ) + 1)) x - ρ t₀ x)
    else 0
  have h_inv_tendsto : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k ↦ ?_⟩
    exact div_ne_zero one_ne_zero (by positivity)
  have h_ball_ev : ∀ᶠ k : ℕ in atTop, t₀ + 1 / ((k : ℝ) + 1) ∈ Metric.ball t₀ r := by
    have h_add : Tendsto (fun k : ℕ ↦ t₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 t₀) := by
      have h0 : Tendsto (fun _ : ℕ ↦ t₀) atTop (𝓝 t₀) := tendsto_const_nhds
      simpa [one_div] using h0.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact h_add (Metric.ball_mem_nhds t₀ hr_pos)
  refine aestronglyMeasurable_of_tendsto_ae (f := slope) atTop
    (fun k ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · by_cases hk : t₀ + 1 / ((k : ℝ) + 1) ∈ Metric.ball t₀ r
    · have hk_ge : t₀ + 1 / ((k : ℝ) + 1) ∈ Set.Ici (0 : ℝ) := by
        rw [Set.mem_Ici]; positivity
      have heq : slope k = fun x : E ↦
          ((1 : ℝ) / ((k : ℝ) + 1))⁻¹ * (ρ (t₀ + 1 / ((k : ℝ) + 1)) x - ρ t₀ x) := by
        ext x; simp only [slope, hk, ite_true]
      rw [heq]
      obtain ⟨_, hVk⟩ := hα_loc _ ⟨hk, hk_ge⟩
      obtain ⟨_, hV₀⟩ := hα_loc t₀ ⟨Metric.mem_ball_self hr_pos, ht₀⟩
      have hcont : Continuous (fun x : E ↦
          ((1 : ℝ) / ((k : ℝ) + 1))⁻¹ * (ρ (t₀ + 1 / ((k : ℝ) + 1)) x - ρ t₀ x)) :=
        continuous_const.mul (hVk.2.2.2.1.continuous_logConcaveDensity.sub
          hV₀.2.2.2.1.continuous_logConcaveDensity)
      exact hcont.aestronglyMeasurable
    · have heq : slope k = fun _ : E ↦ (0 : ℝ) := by
        ext x; simp only [slope, hk, ite_false]
      rw [heq]
      exact aestronglyMeasurable_const
  · have h_der : Tendsto (fun t : ℝ ↦ t⁻¹ * (ρ (t₀ + t) x - ρ t₀ x)) (𝓝[≠] 0) (𝓝 (dtρ₀ x)) := by
      simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (h_pde t₀ ht₀ x)
    have h_comp : Tendsto (fun k : ℕ ↦
        ((1 : ℝ) / ((k : ℝ) + 1))⁻¹ * (ρ (t₀ + 1 / ((k : ℝ) + 1)) x - ρ t₀ x))
        atTop (𝓝 (dtρ₀ x)) :=
      h_der.comp h_inv_tendsto
    refine h_comp.congr' ?_
    filter_upwards [h_ball_ev] with k hk
    simp only [slope, hk, ite_true]

/-- **Time derivative of forward KL divergence along the WFR gradient flow** (Eq. `(6)`
`\label{eq:derivative_kl}`, lines 176–179):
$$\frac{d}{dt}\mathrm{KL}(\mu_t \| \pi) = -\mathcal{I}(\mu_t \| \pi) -
\mathrm{Var}_{\mu_t}\Bigl[\log\frac{\rho_t}{\rho_\pi}\Bigr].$$ -/
theorem hasDerivAt_toReal_klDiv_wfrFlow {V_π : E → ℝ} {V : ℝ → E → ℝ} {α_π L_π : ℝ}
    {α : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hα_loc : ∀ᶠ t in 𝓝[Set.Ici 0] t₀,
      ∃ L_t : ℝ, StrongLogConcaveSmoothPotential (V t) (α t) L_t)
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun t ↦ logConcaveDensity (V t)))
    {bound : E → ℝ} (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᶠ t in 𝓝[Set.Ici 0] t₀, ∀ x : E,
      ‖wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
        fisherRaoFlowOp V_π (logConcaveDensity (V t)) x‖ ≤ bound x ∧
      ‖(1 + Real.log (logConcaveDensity (V t) x / logConcaveDensity V_π x)) *
        (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
          fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x) :
    HasDerivWithinAt
      (fun t : ℝ ↦
        (InformationTheory.klDiv (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal)
      (-relativeFisherInfo (logConcaveMeasure (V t₀)) (logConcaveDensity (V t₀))
          (logConcaveDensity V_π) -
        variance (fun x : E ↦ Real.log (logConcaveDensity (V t₀) x / logConcaveDensity V_π x))
          (logConcaveMeasure (V t₀)))
      (Set.Ici 0) t₀ := by
  have hα_π : 0 < α_π := hV_π.1
  have hV_π_c2 : ContDiff ℝ 2 V_π := hV_π.2.2.1
  have hV_π_sc : StrongConvexOn Set.univ α_π V_π := hV_π.2.2.2.1
  let ρ (t : ℝ) (x : E) : ℝ := logConcaveDensity (V t) x
  let ρ_π (x : E) : ℝ := logConcaveDensity V_π x
  let dtρ (t : ℝ) (x : E) : ℝ := wassersteinFlowOp V_π (ρ t) x + fisherRaoFlowOp V_π (ρ t) x
  let F (t : ℝ) (x : E) : ℝ := Real.log (ρ t x / ρ_π x) * ρ t x
  let F' (t : ℝ) (x : E) : ℝ := (1 + Real.log (ρ t x / ρ_π x)) * dtρ t x
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hα_loc.and h_dom))
  have ht₀_loc := hr (Metric.mem_ball_self hr_pos) ht₀
  obtain ⟨L₀, hV₀⟩ := ht₀_loc.1
  have hα₀ : 0 < α t₀ := hV₀.1
  have hV₀_c2 : ContDiff ℝ 2 (V t₀) := hV₀.2.2.1
  have hV₀_sc : StrongConvexOn Set.univ (α t₀) (V t₀) := hV₀.2.2.2.1
  have h_log_t₀ : Integrable (F t₀) volume :=
    integrable_log_density_div_mul_logConcaveDensity hV₀ hV_π
  have h_fish_t₀ := hV₀.integrable_norm_grad_log_density_div_sq hV_π
  have h_log_sq_t₀ := hV₀.integrable_log_density_div_sq_mul_density hV_π
  have h_ibp1_t₀ := hV₀.integrable_log_density_div_mul_wassersteinFlowOp hV_π
  have h_ibp2_t₀ := hV₀.integrable_log_density_div_mul_norm_wassersteinFlux hV_π
  have h_dtρ₀_meas : AEStronglyMeasurable (dtρ t₀) volume :=
    aestronglyMeasurable_wfrTimeDeriv ht₀ hr_pos (fun t ht ↦ (hr ht.1 ht.2).1) h_pde
  have h_mass_zero : ∫ x : E, dtρ t₀ x ∂volume = 0 := by
    have h_deriv_mass :
        HasDerivWithinAt (fun t : ℝ ↦ ∫ x : E, ρ t x ∂volume)
          (∫ x : E, dtρ t₀ x ∂volume) (Set.Ici 0) t₀ :=
      hasDerivWithinAt_integral_of_dominated_Ici ht₀ hr_pos h_bound_int
        (fun t ht ↦ by
          obtain ⟨_, hVt⟩ := (hr ht.1 ht.2).1
          exact hVt.2.2.2.1.integrable_logConcaveDensity hVt.1)
        (fun t ht x ↦ ((hr ht.1 ht.2).2 x).1)
        (fun t ht x ↦ h_pde t ht.2 x)
    have h_ev_one :
        (fun t : ℝ ↦ ∫ x : E, ρ t x ∂volume) =ᶠ[𝓝[Set.Ici 0] t₀] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Metric.ball_mem_nhds t₀ hr_pos)] with t ht
      obtain ⟨_, hVt⟩ := (hr ht.2 ht.1).1
      exact hVt.2.2.2.1.integral_logConcaveDensity hVt.1
    have h_const_deriv :=
      (h_deriv_mass.mono (Set.Ici_subset_Ici.mpr ht₀)).congr_of_eventuallyEq
        (h_ev_one.symm.filter_mono (nhdsWithin_mono t₀ (Set.Ici_subset_Ici.mpr ht₀)))
        (hV₀_sc.integral_logConcaveDensity hα₀).symm
    exact (uniqueDiffWithinAt_Ici t₀).eq_deriv _ h_const_deriv
      (hasDerivWithinAt_const t₀ (Set.Ici t₀) (1 : ℝ))
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have h_cont : Continuous (fun x : E ↦ 1 + Real.log (ρ t₀ x / ρ_π x)) :=
      continuous_const.add ((hV₀_sc.continuous_logConcaveDensity.div
        hV_π_sc.continuous_logConcaveDensity fun x ↦
          (hV_π_sc.logConcaveDensity_pos hα_π x).ne').log
        fun x ↦ (div_pos (hV₀_sc.logConcaveDensity_pos hα₀ x)
          (hV_π_sc.logConcaveDensity_pos hα_π x)).ne')
    exact h_cont.aestronglyMeasurable.mul h_dtρ₀_meas
  have hF_deriv (t : ℝ) (ht : t ∈ Metric.ball t₀ r ∩ Set.Ici 0) (x : E) :
      HasDerivAt (fun u : ℝ ↦ F u x) (F' t x) t := by
    obtain ⟨_, hVt⟩ := (hr ht.1 ht.2).1
    have hρt_pos : 0 < ρ t x := hVt.2.2.2.1.logConcaveDensity_pos hVt.1 x
    have hρπ_pos : 0 < ρ_π x := hV_π_sc.logConcaveDensity_pos hα_π x
    have hd1 : HasDerivAt (fun u : ℝ ↦ ρ u x) (dtρ t x) t := h_pde t ht.2 x
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (ρ u x / ρ_π x))
        ((dtρ t x / ρ_π x) / (ρ t x / ρ_π x)) t :=
      (hd1.div_const (ρ_π x)).log (div_pos hρt_pos hρπ_pos).ne'
    have hd3 := hd2.mul hd1
    convert hd3 using 1
    dsimp only [F']
    field_simp [hρt_pos.ne', hρπ_pos.ne']
  have h_kl_deriv_raw :
      HasDerivWithinAt (fun t : ℝ ↦ ∫ x : E, F t x ∂volume)
        (∫ x : E, F' t₀ x ∂volume) (Set.Ici 0) t₀ :=
    hasDerivWithinAt_integral_of_dominated_Ici ht₀ hr_pos h_bound_int
      (fun t ht ↦ integrable_log_density_div_mul_logConcaveDensity
        (hr ht.1 ht.2).1.choose_spec hV_π)
      (fun t ht x ↦ ((hr ht.1 ht.2).2 x).2) hF_deriv
  have h_ev_kl :
      (fun t : ℝ ↦
          (InformationTheory.klDiv (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal) =ᶠ[
        𝓝[Set.Ici 0] t₀]
      fun t : ℝ ↦ ∫ x : E, F t x ∂volume := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Metric.ball_mem_nhds t₀ hr_pos)] with t ht
    obtain ⟨_, hVt⟩ := (hr ht.2 ht.1).1
    exact toReal_klDiv_logConcaveMeasure hVt.1 hVt.2.2.2.1 hα_π hV_π_sc
  have h_kl_deriv := h_kl_deriv_raw.congr_of_eventuallyEq h_ev_kl
    (toReal_klDiv_logConcaveMeasure hα₀ hV₀_sc hα_π hV_π_sc)
  let μ₀ : Measure E := logConcaveMeasure (V t₀)
  let φ : E → ℝ := fun x ↦ Real.log (ρ t₀ x / ρ_π x)
  let c : ℝ := ∫ y : E, φ y * ρ t₀ y ∂volume
  let G : E → E := fun y ↦ ρ t₀ y • ∇ (fun z ↦ Real.log (ρ t₀ z) + V_π z) y
  have h_dtρ₀_int : Integrable (dtρ t₀) volume :=
    Integrable.mono' h_bound_int h_dtρ₀_meas (ae_of_all _ fun x ↦ (ht₀_loc.2 x).1)
  have h_fr_int : Integrable (fun x : E ↦ φ x * fisherRaoFlowOp V_π (ρ t₀) x) volume := by
    have hpt (x : E) : φ x * fisherRaoFlowOp V_π (ρ t₀) x =
        -(φ x ^ 2 * ρ t₀ x) + c * (φ x * ρ t₀ x) := by
      rw [fisherRaoFlowOp_def]; dsimp only [c, φ, ρ, ρ_π]; ring
    simp_rw [hpt]
    exact h_log_sq_t₀.neg.add (h_log_t₀.const_mul c)
  have h_fr_val : ∫ x : E, φ x * fisherRaoFlowOp V_π (ρ t₀) x ∂volume = -variance φ μ₀ := by
    have _ : IsProbabilityMeasure μ₀ := hV₀_sc.isProbabilityMeasure_logConcaveMeasure hα₀
    have hφ_memLp2 : MemLp φ 2 μ₀ := by
      have hφ_meas :
          AEStronglyMeasurable
            (fun x : E ↦ Real.log (logConcaveDensity (V t₀) x / logConcaveDensity V_π x))
            (logConcaveMeasure (V t₀)) :=
        ((hV₀_sc.continuous_logConcaveDensity.div
          hV_π_sc.continuous_logConcaveDensity fun x ↦
            (hV_π_sc.logConcaveDensity_pos hα_π x).ne').log
          fun x ↦ (div_pos (hV₀_sc.logConcaveDensity_pos hα₀ x)
            (hV_π_sc.logConcaveDensity_pos hα_π x)).ne').aestronglyMeasurable
      dsimp only [φ, ρ, ρ_π, μ₀]
      rw [memLp_two_iff_integrable_sq hφ_meas]
      rw [logConcaveMeasure_def (V t₀), integrable_withDensity_iff
        hV₀_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine h_log_sq_t₀.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hV₀_sc.logConcaveDensity_pos hα₀ x).le, mul_comm]
    have hvar_eq : variance φ μ₀ = ∫ x : E, (φ x - c) ^ 2 * ρ t₀ x ∂volume := by
      have hc_mu : ∫ y : E, φ y ∂μ₀ = c := by
        dsimp only [μ₀]
        rw [logConcaveMeasure_def (V t₀), integral_withDensity_eq_integral_toReal_smul
          hV₀_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [c, φ, ρ]
        rw [ENNReal.toReal_ofReal (hV₀_sc.logConcaveDensity_pos hα₀ x).le, smul_eq_mul, mul_comm]
      rw [variance_eq_integral hφ_memLp2.aemeasurable, hc_mu]
      dsimp only [μ₀]
      rw [logConcaveMeasure_def (V t₀),
        integral_withDensity_eq_integral_toReal_smul
          hV₀_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [φ, ρ]
      rw [ENNReal.toReal_ofReal (hV₀_sc.logConcaveDensity_pos hα₀ x).le, smul_eq_mul, mul_comm]
    have hpt (x : E) : φ x * fisherRaoFlowOp V_π (ρ t₀) x =
        -((φ x - c) ^ 2 * ρ t₀ x + c * (φ x * ρ t₀ x - c * ρ t₀ x)) := by
      rw [fisherRaoFlowOp_def]; dsimp only [c, φ, ρ, ρ_π]; ring
    simp_rw [hpt]
    have h_sq_sub : Integrable (fun x : E ↦ (φ x - c) ^ 2 * ρ t₀ x) volume := by
      have heq : (fun x : E ↦ (φ x - c) ^ 2 * ρ t₀ x) =
          fun x : E ↦ φ x ^ 2 * ρ t₀ x - (2 * c) * (φ x * ρ t₀ x) + c ^ 2 * ρ t₀ x := by
        ext x; ring
      rw [heq]
      exact (h_log_sq_t₀.sub (h_log_t₀.const_mul _)).add
        ((hV₀_sc.integrable_logConcaveDensity hα₀).const_mul _)
    have h_lin_sub : Integrable (fun x : E ↦ c * (φ x * ρ t₀ x - c * ρ t₀ x)) volume :=
      (h_log_t₀.sub ((hV₀_sc.integrable_logConcaveDensity hα₀).const_mul c)).const_mul c
    rw [integral_neg, integral_add h_sq_sub h_lin_sub, integral_const_mul,
      integral_sub h_log_t₀ ((hV₀_sc.integrable_logConcaveDensity hα₀).const_mul c),
      integral_const_mul, hV₀_sc.integral_logConcaveDensity hα₀, mul_one, ← hvar_eq]
    dsimp only [c]
    ring
  have h_w_val : ∫ x : E, φ x * wassersteinFlowOp V_π (ρ t₀) x ∂volume =
      -relativeFisherInfo μ₀ (ρ t₀) ρ_π := by
    have hφ_c2 : ContDiff ℝ 2 φ :=
      contDiff_log_density_div hα₀ hV₀_sc hV₀_c2 hα_π hV_π_sc hV_π_c2
    have hρ₀_c2 : ContDiff ℝ 2 (ρ t₀) := by
      have hρ₀_eq : ρ t₀ = fun x ↦ (logConcavePartition (V t₀))⁻¹ * Real.exp (-V t₀ x) :=
        funext fun x ↦ logConcaveDensity_apply (V t₀) x
      exact hρ₀_eq ▸ contDiff_const.mul (hV₀_c2.neg.exp)
    have hgrad_add : ∀ y : E, ∇ (fun z ↦ Real.log (ρ t₀ z) + V_π z) y = ∇ V_π y - ∇ (V t₀) y :=
      grad_log_density_add_eq hα₀ hV₀_sc hV₀_c2 hα_π hV_π_sc hV_π_c2
    have hgrad_φ : ∀ y : E, ∇ φ y = ∇ V_π y - ∇ (V t₀) y :=
      grad_log_density_div_eq hα₀ hV₀_sc hV₀_c2 hα_π hV_π_sc hV_π_c2
    have hG_c1 : ContDiff ℝ 1 G := by
      have hG_eq : G = fun y : E ↦
          ρ t₀ y • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y) :=
        funext fun y ↦ by
          dsimp only [G]
          rw [hgrad_add y, ← hgrad_φ y]
          rfl
      rw [hG_eq]
      exact (hρ₀_c2.of_le (by decide)).smul
        ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ_c2.fderiv_right (by decide)))
    have h_inner_eq (x : E) :
        inner ℝ (∇ φ x) (G x) = ‖∇ φ x‖ ^ 2 * ρ t₀ x := by
      dsimp only [G]
      rw [hgrad_add x, ← hgrad_φ x, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have h_int_rhs : Integrable (fun x : E ↦ ‖∇ φ x‖ ^ 2 * ρ t₀ x) volume := by
      rw [logConcaveMeasure_def (V t₀), integrable_withDensity_iff
        hV₀_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_fish_t₀
      refine h_fish_t₀.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [φ, ρ]
      rw [ENNReal.toReal_ofReal (hV₀_sc.logConcaveDensity_pos hα₀ x).le, mul_comm]
    have h_int2 : Integrable (fun x : E ↦ inner ℝ (∇ φ x) (G x)) volume :=
      h_int_rhs.congr (ae_of_all _ fun x ↦ (h_inner_eq x).symm)
    change ∫ x : E, φ x * divVectorField G x ∂volume = _
    rw [integral_mul_divVectorField_eq_neg_integral_inner
      (hφ_c2.of_le (by decide)) hG_c1 h_ibp1_t₀ h_int2 h_ibp2_t₀]
    congr 1
    simp_rw [h_inner_eq]
    dsimp only [μ₀]
    rw [relativeFisherInfo_def, logConcaveMeasure_def (V t₀),
      integral_withDensity_eq_integral_toReal_smul
        hV₀_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ, ρ, ρ_π]
    rw [ENNReal.toReal_ofReal (hV₀_sc.logConcaveDensity_pos hα₀ x).le, smul_eq_mul, mul_comm]
  have hF'_val : ∫ x : E, F' t₀ x ∂volume =
      -relativeFisherInfo μ₀ (ρ t₀) ρ_π - variance φ μ₀ := by
    have hpt (x : E) : F' t₀ x =
        dtρ t₀ x + (φ x * wassersteinFlowOp V_π (ρ t₀) x + φ x * fisherRaoFlowOp V_π (ρ t₀) x) := by
      dsimp only [F', dtρ, φ]; ring
    change Integrable (fun x : E ↦ φ x * wassersteinFlowOp V_π (ρ t₀) x) volume at h_ibp1_t₀
    have h_sum_ibp :
        Integrable
          (fun x : E ↦
            φ x * wassersteinFlowOp V_π (ρ t₀) x + φ x * fisherRaoFlowOp V_π (ρ t₀) x)
          volume :=
      h_ibp1_t₀.add h_fr_int
    simp_rw [hpt]
    rw [integral_add h_dtρ₀_int h_sum_ibp,
      integral_add h_ibp1_t₀ h_fr_int, h_mass_zero, h_w_val, h_fr_val]
    ring
  rw [hF'_val] at h_kl_deriv
  exact h_kl_deriv

/-- **Instantaneous WFR dissipation bound on Jeffreys' divergence** (Eqs. `(10)`–`(17)`,
lines 517–553): along a WFR gradient flow $\partial_t \rho_t = f_{\mathrm{W}}(\rho_t) +
f_{\mathrm{FR}}(\rho_t)$ with $\alpha_t$-strongly log-concave $\mu_t$,
$$\frac{d}{dt} J(\mu_t, \pi) \le -(2\min(\alpha_\pi, \alpha_t) + 1) J(\mu_t, \pi),$$
and when $\alpha_t > \alpha_\pi / 2$ this is bounded above by $-(\alpha_\pi + 1) J(\mu_t, \pi)$. -/
theorem wfr_jeffreys_deriv_le {V_π : E → ℝ} {V : ℝ → E → ℝ} {α_π L_π : ℝ}
    {α : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π)
    (hα_loc : ∀ᶠ t in 𝓝[Set.Ici 0] t₀,
      ∃ L_t : ℝ, StrongLogConcaveSmoothPotential (V t) (α t) L_t)
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun t ↦ logConcaveDensity (V t)))
    {bound : E → ℝ} (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᶠ t in 𝓝[Set.Ici 0] t₀, ∀ x : E,
      ‖wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
        fisherRaoFlowOp V_π (logConcaveDensity (V t)) x‖ ≤ bound x ∧
      ‖(1 + Real.log (logConcaveDensity (V t) x / logConcaveDensity V_π x)) *
        (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
          fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x ∧
      ‖-(logConcaveDensity V_π x / logConcaveDensity (V t) x) *
        (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
          fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x) :
    ∃ D_J : ℝ,
      HasDerivWithinAt
        (fun t : ℝ ↦
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal)
        D_J (Set.Ici 0) t₀ ∧
      D_J ≤ -(2 * min α_π (α t₀) + 1) *
        (InformationTheory.jeffreysDiv
          (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal ∧
      (α_π / 2 < α t₀ →
        D_J ≤ -(α_π + 1) *
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal) := by
  have hα_π : 0 < α_π := hV_π.1
  have hV_π_sc : StrongConvexOn Set.univ α_π V_π := hV_π.2.2.2.1
  let ρ (t : ℝ) (x : E) : ℝ := logConcaveDensity (V t) x
  let ρ_π (x : E) : ℝ := logConcaveDensity V_π x
  let dtρ (t : ℝ) (x : E) : ℝ := wassersteinFlowOp V_π (ρ t) x + fisherRaoFlowOp V_π (ρ t) x
  let G (t : ℝ) (x : E) : ℝ := Real.log (ρ_π x / ρ t x) * ρ_π x
  let G' (t : ℝ) (x : E) : ℝ := -(ρ_π x / ρ t x) * dtρ t x
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hα_loc.and h_dom))
  have ht₀_loc := hr (Metric.mem_ball_self hr_pos) ht₀
  obtain ⟨L₀, hV₀⟩ := ht₀_loc.1
  have hα₀ : 0 < α t₀ := hV₀.1
  have hV₀_sc : StrongConvexOn Set.univ (α t₀) (V t₀) := hV₀.2.2.2.1
  have h_log_fwd : Integrable (fun x : E ↦ Real.log (ρ t₀ x / ρ_π x) * ρ t₀ x) volume :=
    integrable_log_density_div_mul_logConcaveDensity hV₀ hV_π
  have h_log_rev : Integrable (fun x : E ↦ Real.log (ρ_π x / ρ t₀ x) * ρ_π x) volume :=
    integrable_log_density_div_mul_logConcaveDensity hV_π hV₀
  have h_log_sq_t₀ : Integrable (fun x : E ↦ Real.log (ρ t₀ x / ρ_π x) ^ 2 * ρ t₀ x) volume :=
    hV₀.integrable_log_density_div_sq_mul_density hV_π
  have h_ibp1_t₀ := hV₀.integrable_psi_mul_wassersteinFlowOp hV_π
  have h_dtρ₀_meas : AEStronglyMeasurable (dtρ t₀) volume :=
    aestronglyMeasurable_wfrTimeDeriv ht₀ hr_pos (fun t ht ↦ (hr ht.1 ht.2).1) h_pde
  have hG'_meas : AEStronglyMeasurable (G' t₀) volume := by
    have h_cont : Continuous (fun x : E ↦ -(ρ_π x / ρ t₀ x)) :=
      (hV_π_sc.continuous_logConcaveDensity.div hV₀_sc.continuous_logConcaveDensity
        fun x ↦ (hV₀_sc.logConcaveDensity_pos hα₀ x).ne').neg
    exact h_cont.aestronglyMeasurable.mul h_dtρ₀_meas
  have hG_deriv (t : ℝ) (ht : t ∈ Metric.ball t₀ r ∩ Set.Ici 0) (x : E) :
      HasDerivAt (fun u : ℝ ↦ G u x) (G' t x) t := by
    obtain ⟨_, hVt⟩ := (hr ht.1 ht.2).1
    have hρt_pos : 0 < ρ t x := hVt.2.2.2.1.logConcaveDensity_pos hVt.1 x
    have hρπ_pos : 0 < ρ_π x := hV_π_sc.logConcaveDensity_pos hα_π x
    have hd1 : HasDerivAt (fun u : ℝ ↦ ρ u x) (dtρ t x) t := h_pde t ht.2 x
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (ρ u x / ρ_π x))
        ((dtρ t x / ρ_π x) / (ρ t x / ρ_π x)) t :=
      (hd1.div_const (ρ_π x)).log (div_pos hρt_pos hρπ_pos).ne'
    have hG_eq : (fun u : ℝ ↦ G u x) = fun u : ℝ ↦ -(Real.log (ρ u x / ρ_π x) * ρ_π x) := by
      ext u
      dsimp only [G]
      rw [show ρ_π x / ρ u x = (ρ u x / ρ_π x)⁻¹ from (inv_div _ _).symm, Real.log_inv]
      ring
    rw [hG_eq]
    convert (hd2.mul_const (ρ_π x)).neg using 1
    dsimp only [G']
    field_simp [hρt_pos.ne', hρπ_pos.ne']
  have h_rev_deriv_raw :
      HasDerivWithinAt (fun t : ℝ ↦ ∫ x : E, G t x ∂volume)
        (∫ x : E, G' t₀ x ∂volume) (Set.Ici 0) t₀ :=
    hasDerivWithinAt_integral_of_dominated_Ici ht₀ hr_pos h_bound_int
      (fun t ht ↦ integrable_log_density_div_mul_logConcaveDensity
        hV_π (hr ht.1 ht.2).1.choose_spec)
      (fun t ht x ↦ ((hr ht.1 ht.2).2 x).2.2) hG_deriv
  have h_ev_rev :
      (fun t : ℝ ↦
          (InformationTheory.klDiv (logConcaveMeasure V_π) (logConcaveMeasure (V t))).toReal) =ᶠ[
        𝓝[Set.Ici 0] t₀]
      fun t : ℝ ↦ ∫ x : E, G t x ∂volume := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Metric.ball_mem_nhds t₀ hr_pos)] with t ht
    obtain ⟨_, hVt⟩ := (hr ht.2 ht.1).1
    exact toReal_klDiv_logConcaveMeasure hα_π hV_π_sc hVt.1 hVt.2.2.2.1
  have h_rev_deriv := h_rev_deriv_raw.congr_of_eventuallyEq h_ev_rev
    (toReal_klDiv_logConcaveMeasure hα_π hV_π_sc hα₀ hV₀_sc)
  let F (t : ℝ) (x : E) : ℝ := Real.log (ρ t x / ρ_π x) * ρ t x
  let F' (t : ℝ) (x : E) : ℝ := (1 + Real.log (ρ t x / ρ_π x)) * dtρ t x
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have h_cont : Continuous (fun x : E ↦ 1 + Real.log (ρ t₀ x / ρ_π x)) :=
      continuous_const.add ((hV₀_sc.continuous_logConcaveDensity.div
        hV_π_sc.continuous_logConcaveDensity fun x ↦
          (hV_π_sc.logConcaveDensity_pos hα_π x).ne').log
        fun x ↦ (div_pos (hV₀_sc.logConcaveDensity_pos hα₀ x)
          (hV_π_sc.logConcaveDensity_pos hα_π x)).ne')
    exact h_cont.aestronglyMeasurable.mul h_dtρ₀_meas
  have hF_deriv (t : ℝ) (ht : t ∈ Metric.ball t₀ r ∩ Set.Ici 0) (x : E) :
      HasDerivAt (fun u : ℝ ↦ F u x) (F' t x) t := by
    obtain ⟨_, hVt⟩ := (hr ht.1 ht.2).1
    have hρt_pos : 0 < ρ t x := hVt.2.2.2.1.logConcaveDensity_pos hVt.1 x
    have hρπ_pos : 0 < ρ_π x := hV_π_sc.logConcaveDensity_pos hα_π x
    have hd1 : HasDerivAt (fun u : ℝ ↦ ρ u x) (dtρ t x) t := h_pde t ht.2 x
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (ρ u x / ρ_π x))
        ((dtρ t x / ρ_π x) / (ρ t x / ρ_π x)) t :=
      (hd1.div_const (ρ_π x)).log (div_pos hρt_pos hρπ_pos).ne'
    convert hd2.mul hd1 using 1
    dsimp only [F']
    field_simp [hρt_pos.ne', hρπ_pos.ne']
  have h_fwd_deriv_raw :
      HasDerivWithinAt (fun t : ℝ ↦ ∫ x : E, F t x ∂volume)
        (∫ x : E, F' t₀ x ∂volume) (Set.Ici 0) t₀ :=
    hasDerivWithinAt_integral_of_dominated_Ici ht₀ hr_pos h_bound_int
      (fun t ht ↦ integrable_log_density_div_mul_logConcaveDensity
        (hr ht.1 ht.2).1.choose_spec hV_π)
      (fun t ht x ↦ ((hr ht.1 ht.2).2 x).2.1) hF_deriv
  have h_ev_fwd :
      (fun t : ℝ ↦
          (InformationTheory.klDiv (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal) =ᶠ[
        𝓝[Set.Ici 0] t₀]
      fun t : ℝ ↦ ∫ x : E, F t x ∂volume := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Metric.ball_mem_nhds t₀ hr_pos)] with t ht
    obtain ⟨_, hVt⟩ := (hr ht.2 ht.1).1
    exact toReal_klDiv_logConcaveMeasure hVt.1 hVt.2.2.2.1 hα_π hV_π_sc
  have h_fwd_deriv := h_fwd_deriv_raw.congr_of_eventuallyEq h_ev_fwd
    (toReal_klDiv_logConcaveMeasure hα₀ hV₀_sc hα_π hV_π_sc)
  have h_mass_zero : ∫ x : E, dtρ t₀ x ∂volume = 0 := by
    have h_deriv_mass :
        HasDerivWithinAt (fun t : ℝ ↦ ∫ x : E, ρ t x ∂volume)
          (∫ x : E, dtρ t₀ x ∂volume) (Set.Ici 0) t₀ :=
      hasDerivWithinAt_integral_of_dominated_Ici ht₀ hr_pos h_bound_int
        (fun t ht ↦ by
          obtain ⟨_, hVt⟩ := (hr ht.1 ht.2).1
          exact hVt.2.2.2.1.integrable_logConcaveDensity hVt.1)
        (fun t ht x ↦ ((hr ht.1 ht.2).2 x).1) (fun t ht x ↦ h_pde t ht.2 x)
    have h_ev_one :
        (fun t : ℝ ↦ ∫ x : E, ρ t x ∂volume) =ᶠ[𝓝[Set.Ici 0] t₀] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Metric.ball_mem_nhds t₀ hr_pos)] with t ht
      obtain ⟨_, hVt⟩ := (hr ht.2 ht.1).1
      exact hVt.2.2.2.1.integral_logConcaveDensity hVt.1
    have h_const_deriv :=
      (h_deriv_mass.mono (Set.Ici_subset_Ici.mpr ht₀)).congr_of_eventuallyEq
        (h_ev_one.symm.filter_mono (nhdsWithin_mono t₀ (Set.Ici_subset_Ici.mpr ht₀)))
        (hV₀_sc.integral_logConcaveDensity hα₀).symm
    exact (uniqueDiffWithinAt_Ici t₀).eq_deriv _ h_const_deriv
      (hasDerivWithinAt_const t₀ (Set.Ici t₀) (1 : ℝ))
  have h_dtρ₀_int : Integrable (dtρ t₀) volume :=
    Integrable.mono' h_bound_int h_dtρ₀_meas (ae_of_all _ fun x ↦ (ht₀_loc.2 x).1)
  have hF'₀_int : Integrable (F' t₀) volume :=
    Integrable.mono' h_bound_int hF'_meas (ae_of_all _ fun x ↦ (ht₀_loc.2 x).2.1)
  have hG'₀_int : Integrable (G' t₀) volume :=
    Integrable.mono' h_bound_int hG'_meas (ae_of_all _ fun x ↦ (ht₀_loc.2 x).2.2)
  have hJ_ev :
      (fun t : ℝ ↦
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal) =ᶠ[𝓝[Set.Ici 0] t₀]
      fun t : ℝ ↦
        (InformationTheory.klDiv (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal +
          (InformationTheory.klDiv (logConcaveMeasure V_π) (logConcaveMeasure (V t))).toReal := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Metric.ball_mem_nhds t₀ hr_pos)] with t ht
    obtain ⟨_, hVt⟩ := (hr ht.2 ht.1).1
    rw [InformationTheory.jeffreysDiv_def,
      ENNReal.toReal_add (hVt.klDiv_ne_top hV_π) (hV_π.klDiv_ne_top hVt)]
  have hJ_at0 :
      (InformationTheory.jeffreysDiv
          (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal =
        (InformationTheory.klDiv (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal +
          (InformationTheory.klDiv (logConcaveMeasure V_π) (logConcaveMeasure (V t₀))).toReal := by
    rw [InformationTheory.jeffreysDiv_def,
      ENNReal.toReal_add (hV₀.klDiv_ne_top hV_π) (hV_π.klDiv_ne_top hV₀)]
  have hJ_deriv :
      HasDerivWithinAt
        (fun t : ℝ ↦
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal)
        ((∫ x : E, F' t₀ x ∂volume) + ∫ x : E, G' t₀ x ∂volume) (Set.Ici 0) t₀ :=
    (h_fwd_deriv.add h_rev_deriv).congr_of_eventuallyEq hJ_ev hJ_at0
  let ψ : E → ℝ := fun x ↦ Real.log (ρ t₀ x / ρ_π x) - ρ_π x / ρ t₀ x
  have h_fr_ibp : Integrable (fun x : E ↦ ψ x * fisherRaoFlowOp V_π (ρ t₀) x) volume := by
    let c : ℝ := ∫ y : E, Real.log (ρ t₀ y / ρ_π y) * ρ t₀ y ∂volume
    have hpt (x : E) : ψ x * fisherRaoFlowOp V_π (ρ t₀) x =
        (-(Real.log (ρ t₀ x / ρ_π x) ^ 2 * ρ t₀ x) +
          c * (Real.log (ρ t₀ x / ρ_π x) * ρ t₀ x)) -
        (Real.log (ρ_π x / ρ t₀ x) * ρ_π x + c * ρ_π x) := by
      have hρ_pos : 0 < ρ t₀ x := hV₀_sc.logConcaveDensity_pos hα₀ x
      rw [fisherRaoFlowOp_def]
      have hlog_inv : Real.log (ρ_π x / ρ t₀ x) = -Real.log (ρ t₀ x / ρ_π x) := by
        rw [show ρ_π x / ρ t₀ x = (ρ t₀ x / ρ_π x)⁻¹ from (inv_div _ _).symm, Real.log_inv]
      dsimp only [c, ψ]; rw [hlog_inv]; field_simp [hρ_pos.ne']; ring
    simp_rw [hpt]
    exact (h_log_sq_t₀.neg.add (h_log_fwd.const_mul c)).sub
      (h_log_rev.add ((hV_π_sc.integrable_logConcaveDensity hα_π).const_mul c))
  have h_sum_eq :
      (∫ x : E, F' t₀ x ∂volume) + ∫ x : E, G' t₀ x ∂volume =
        (∫ x : E, ψ x * wassersteinFlowOp V_π (ρ t₀) x ∂volume) +
          ∫ x : E, ψ x * fisherRaoFlowOp V_π (ρ t₀) x ∂volume := by
    have hpt (x : E) : F' t₀ x + G' t₀ x =
        dtρ t₀ x + (ψ x * wassersteinFlowOp V_π (ρ t₀) x + ψ x * fisherRaoFlowOp V_π (ρ t₀) x) := by
      dsimp only [F', G', dtρ, ψ]; ring
    change Integrable (fun x : E ↦ ψ x * wassersteinFlowOp V_π (ρ t₀) x) volume at h_ibp1_t₀
    have h_sum_ibp :
        Integrable
          (fun x : E ↦
            ψ x * wassersteinFlowOp V_π (ρ t₀) x + ψ x * fisherRaoFlowOp V_π (ρ t₀) x)
          volume :=
      h_ibp1_t₀.add h_fr_ibp
    rw [← integral_add hF'₀_int hG'₀_int]
    simp_rw [hpt]
    rw [integral_add h_dtρ₀_int h_sum_ibp,
      integral_add h_ibp1_t₀ h_fr_ibp, h_mass_zero, zero_add]
  have hw := wasserstein_jeffreys_dissipation hV₀ hV_π
  have hfr := fisherRao_jeffreys_dissipation hV₀ hV_π
  refine ⟨(∫ x : E, F' t₀ x ∂volume) + ∫ x : E, G' t₀ x ∂volume, hJ_deriv, ?_, fun hhalf ↦ ?_⟩
  · rw [h_sum_eq]
    have h1 : ∫ x : E, ψ x * wassersteinFlowOp V_π (ρ t₀) x ∂volume ≤
        -2 * min α_π (α t₀) *
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal :=
      hw.1 ▸ hw.2.1
    have h2 : ∫ x : E, ψ x * fisherRaoFlowOp V_π (ρ t₀) x ∂volume ≤
        -(InformationTheory.jeffreysDiv
          (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal :=
      hfr.2.2.1
    linarith
  · rw [h_sum_eq]
    have h1 : ∫ x : E, ψ x * wassersteinFlowOp V_π (ρ t₀) x ∂volume ≤
        -α_π *
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal :=
      hw.1 ▸ hw.2.2.1 hhalf
    have h2 : ∫ x : E, ψ x * fisherRaoFlowOp V_π (ρ t₀) x ∂volume ≤
        -(InformationTheory.jeffreysDiv
          (logConcaveMeasure (V t₀)) (logConcaveMeasure V_π)).toReal :=
      hfr.2.2.1
    linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma wfrRateParam_pos_of_assump {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (h_assump : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h)
    (h_curv_reg : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4) :
    0 < wfrRateParam α_π α_h L_π := by
  obtain ⟨⟨hα_π, _⟩, _⟩ := h_assump
  rcases lt_or_ge (α_h - L_π) 0 with hlt | hge
  · exact wfrRateParam_pos_of_lt hα_π hlt (h_curv_reg hlt)
  · exact wfrRateParam_pos_of_nonneg hα_π hge

omit [MeasurableSpace E] [BorelSpace E] in
private lemma wfrCZero_pos_of_assump {V_π V_0 : E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (h_assump : WassersteinLogConcaveAssumptions V_π V_0 α_π L_π α_0 L_0 δ α_d α_h) :
    0 < wfrCZero α_d δ α_π := by
  obtain ⟨⟨hα_π, _⟩, _, hδ_pos, _, hα_d, _⟩ := h_assump
  rw [wfrCZero_def]
  positivity

private lemma wfrFlow_strongLogConcaveSmoothPotential {V_π : E → ℝ} {V : ℝ → E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (h_assump : WassersteinLogConcaveAssumptions V_π (V 0) α_π L_π α_0 L_0 δ α_d α_h)
    (h_curv_reg : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4)
    (h_smooth : ∀ t : ℝ, 0 ≤ t →
      ContDiff ℝ 2 (V t) ∧
        ∃ L_t : ℝ, ∀ x v : E, hessianPotential (V t) x v v ≤ L_t * ‖v‖ ^ 2)
    (h_int : ∀ s : ℝ, 0 ≤ s → Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∀ t : ℝ, 0 ≤ t →
      ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun s ↦ logConcaveDensity (V s)))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ L_eff : ℝ, StrongLogConcaveSmoothPotential (V t) (wfrAlpha α_π α_d δ α_h L_π t) L_eff := by
  have hc₀ : 0 < wfrCZero α_d δ α_π := wfrCZero_pos_of_assump h_assump
  have hr : 0 < wfrRateParam α_π α_h L_π := wfrRateParam_pos_of_assump h_assump h_curv_reg
  have hα_π : 0 < α_π := h_assump.1.1
  have hα_pos : 0 < wfrAlpha α_π α_d δ α_h L_π t :=
    lt_trans (by positivity) (half_mul_lt_wfrAlpha hc₀ hr ht)
  have hsc : StrongConvexOn Set.univ (wfrAlpha α_π α_d δ α_h L_π t) (V t) := by
    by_cases ht0 : t = 0
    · subst ht0
      rw [wfrAlpha_zero hα_π h_curv_reg]
      exact initialPotential_strongConvexOn h_assump
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      exact wfrFlow_preserves_logConcave_uniform h_assump h_curv_reg ht_pos rfl
        (fun s hs ↦ (h_smooth s hs.1).1) (fun s hs ↦ h_int s hs.1)
        (h_grad t ht_pos.le) h_pde
  obtain ⟨hC2, L_t, h_hess⟩ := h_smooth t ht
  refine ⟨max (wfrAlpha α_π α_d δ α_h L_π t) L_t,
    hα_pos, le_max_left _ _, hC2, hsc, fun x v ↦ ?_⟩
  exact (h_hess x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖v‖))

private lemma continuousOn_wfrAlpha_Ici {α_π α_d δ α_h L_π : ℝ}
    (hc₀ : 0 < wfrCZero α_d δ α_π) (hr : 0 < wfrRateParam α_π α_h L_π) :
    ContinuousOn (wfrAlpha α_π α_d δ α_h L_π) (Set.Ici 0) := by
  set c₀ := wfrCZero α_d δ α_π
  set m := riccatiSplitMParam (wfrRateParam α_π α_h L_π)
  have hm : 1 / 4 < m := quarter_lt_riccatiSplitMParam hr
  have hm_pos : 0 < m := by linarith
  have hA_pos : 0 < m + c₀ + 1 / 4 := by linarith
  have h_eq : wfrAlpha α_π α_d δ α_h L_π = fun u : ℝ ↦
      α_π / 2 - 1 / 4 + m * (((m + c₀ + 1 / 4) - (m - c₀ - 1 / 4) * Real.exp (-4 * m * u)) /
        ((m + c₀ + 1 / 4) + (m - c₀ - 1 / 4) * Real.exp (-4 * m * u))) := by
    ext u
    rw [wfrAlpha_def, riccatiSplitSol_def, riccatiWHypSol_def]
    ring
  rw [h_eq]
  refine ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const
    (ContinuousOn.div ?_ ?_ fun u hu ↦ ?_))
  · exact (continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  · exact (continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  · have hE_pos : 0 < Real.exp (-4 * m * u) := Real.exp_pos _
    have hE_le : Real.exp (-4 * m * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : 0 ≤ u := hu; nlinarith)
    rcases le_total (m - c₀ - 1 / 4) 0 with hB | hB
    · have hid : (m + c₀ + 1 / 4) + (m - c₀ - 1 / 4) * Real.exp (-4 * m * u) =
          (1 - Real.exp (-4 * m * u)) * (m + c₀ + 1 / 4) +
            2 * m * Real.exp (-4 * m * u) := by ring
      have h1 : 0 ≤ (1 - Real.exp (-4 * m * u)) * (m + c₀ + 1 / 4) :=
        mul_nonneg (by linarith) hA_pos.le
      have h2 : 0 < 2 * m * Real.exp (-4 * m * u) := by positivity
      linarith
    · have hEB : 0 ≤ (m - c₀ - 1 / 4) * Real.exp (-4 * m * u) := mul_nonneg hB hE_pos.le
      linarith

/-- **Proposition 1 (`\label{prop:decayJexactWFR}`, lines 507–554)**:
under the strong log-concavity assumptions (`ass:logconcave`, `ass:WLC`) and the WFR curvature
preservation modulus $\alpha_t = \mathrm{wfrAlpha}(\alpha_\pi, \alpha_d, \delta, \alpha_h, L_\pi, t)
> \alpha_\pi / 2$ obtained via Theorem 1 directly from `SolvesWFRGradientFlowPDE`, Jeffreys'
symmetrised KL divergence along the WFR gradient flow satisfies
$$J(\mu_t, \pi) \le J(\mu_0, \pi) e^{-t(\alpha_\pi + 1)}$$
for all $t \ge 0$ (in particular all $t > 0$). -/
theorem jeffreysDiv_decay_wfrFlow {V_π : E → ℝ} {V : ℝ → E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (h_assump : WassersteinLogConcaveAssumptions V_π (V 0) α_π L_π α_0 L_0 δ α_d α_h)
    (h_curv_reg : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4)
    (h_smooth : ∀ t : ℝ, 0 ≤ t →
      ContDiff ℝ 2 (V t) ∧
        ∃ L_t : ℝ, ∀ x v : E, hessianPotential (V t) x v v ≤ L_t * ‖v‖ ^ 2)
    (h_int : ∀ s : ℝ, 0 ≤ s → Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∀ t : ℝ, 0 ≤ t →
      ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun t ↦ logConcaveDensity (V t)))
    (h_dom : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ bound : E → ℝ, Integrable bound volume ∧
        ∀ᶠ t in 𝓝[Set.Ici 0] t₀, ∀ x : E,
          ‖wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
            fisherRaoFlowOp V_π (logConcaveDensity (V t)) x‖ ≤ bound x ∧
          ‖(1 + Real.log (logConcaveDensity (V t) x / logConcaveDensity V_π x)) *
            (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
              fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x ∧
          ‖-(logConcaveDensity V_π x / logConcaveDensity (V t) x) *
            (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
              fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x)
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.jeffreysDiv
        (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal ≤
      (InformationTheory.jeffreysDiv
          (logConcaveMeasure (V 0)) (logConcaveMeasure V_π)).toReal *
        Real.exp (-t * (α_π + 1)) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hc₀ : 0 < wfrCZero α_d δ α_π := wfrCZero_pos_of_assump h_assump
    have hr : 0 < wfrRateParam α_π α_h L_π := wfrRateParam_pos_of_assump h_assump h_curv_reg
    have hV_π := h_assump.1
    let α (s : ℝ) : ℝ := wfrAlpha α_π α_d δ α_h L_π s
    let J (s : ℝ) : ℝ :=
      (InformationTheory.jeffreysDiv (logConcaveMeasure (V s)) (logConcaveMeasure V_π)).toReal
    let g (s : ℝ) : ℝ := J s * Real.exp (s * (α_π + 1))
    have hV_slc (u : ℝ) (hu : 0 ≤ u) :
        ∃ L_u : ℝ, StrongLogConcaveSmoothPotential (V u) (α u) L_u :=
      wfrFlow_strongLogConcaveSmoothPotential h_assump h_curv_reg h_smooth h_int h_grad h_pde hu
    have h_step (s : ℝ) (hs : 0 ≤ s) :
        ∃ D_J : ℝ, HasDerivWithinAt J D_J (Set.Ici 0) s ∧ D_J ≤ -(α_π + 1) * J s := by
      obtain ⟨bound, h_b_int, h_dom_s⟩ := h_dom s hs
      have hα_loc : ∀ᶠ u in 𝓝[Set.Ici 0] s,
          ∃ L_u : ℝ, StrongLogConcaveSmoothPotential (V u) (α u) L_u := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hV_slc u hu
      obtain ⟨D_J, hDJ_d, _, hDJ_le⟩ :=
        wfr_jeffreys_deriv_le hs hV_π hα_loc h_pde h_b_int h_dom_s
      exact ⟨D_J, hDJ_d, hDJ_le (half_mul_lt_wfrAlpha hc₀ hr hs)⟩
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
      refine ContinuousOn.mul (fun s hs ↦ ?_)
        ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn)
      obtain ⟨D_J, hDJ_d, _⟩ := h_step s hs.1
      exact hDJ_d.continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := by
      rw [interior_Icc]
      intro s hs
      obtain ⟨D_J, hDJ_d, _⟩ := h_step s hs.1.le
      have hJ_at : HasDerivAt J D_J s := hDJ_d.hasDerivAt (Ici_mem_nhds hs.1)
      have hexp_at : HasDerivAt (fun u : ℝ ↦ Real.exp (u * (α_π + 1)))
          (Real.exp (s * (α_π + 1)) * (1 * (α_π + 1))) s :=
        (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).mul_const (α_π + 1))
      exact (hJ_at.mul hexp_at).differentiableAt.differentiableWithinAt
    have hg_deriv_nonpos : ∀ s ∈ interior (Set.Icc 0 t), deriv g s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      obtain ⟨D_J, hDJ_d, hDJ_le⟩ := h_step s hs.1.le
      have hJ_at : HasDerivAt J D_J s := hDJ_d.hasDerivAt (Ici_mem_nhds hs.1)
      have hexp_at : HasDerivAt (fun u : ℝ ↦ Real.exp (u * (α_π + 1)))
          (Real.exp (s * (α_π + 1)) * (1 * (α_π + 1))) s :=
        (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).mul_const (α_π + 1))
      have hg_at : HasDerivAt g
          (D_J * Real.exp (s * (α_π + 1)) +
            J s * (Real.exp (s * (α_π + 1)) * (1 * (α_π + 1)))) s :=
        hJ_at.mul hexp_at
      rw [hg_at.deriv]
      have hid : D_J * Real.exp (s * (α_π + 1)) +
          J s * (Real.exp (s * (α_π + 1)) * (1 * (α_π + 1))) =
          (D_J + (α_π + 1) * J s) * Real.exp (s * (α_π + 1)) := by ring
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have h_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont hg_diff hg_deriv_nonpos
    have hgt_le : g t ≤ g 0 := h_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    dsimp only [g, J] at hgt_le
    simp only [zero_mul, Real.exp_zero, mul_one] at hgt_le
    calc (InformationTheory.jeffreysDiv (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal
        = ((InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal *
            Real.exp (t * (α_π + 1))) * Real.exp (-t * (α_π + 1)) := by
          rw [mul_assoc, ← Real.exp_add, show t * (α_π + 1) + -t * (α_π + 1) = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V 0)) (logConcaveMeasure V_π)).toReal *
            Real.exp (-t * (α_π + 1)) :=
          mul_le_mul_of_nonneg_right hgt_le (Real.exp_pos _).le

/-- **Forward KL decay along the WFR gradient flow** (Eq. `(18)` `\label{eq:kl_decay_symmetrised}`,
lines 570–575): since $\mathrm{KL}(\mu_t \| \pi) \le J(\mu_t, \pi)$, Proposition 1 implies
$$\mathrm{KL}(\mu_t \| \pi) \le J(\mu_0, \pi) e^{-t(\alpha_\pi + 1)}$$
for all $t \ge 0$. -/
theorem klDiv_decay_wfrFlow {V_π : E → ℝ} {V : ℝ → E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (h_assump : WassersteinLogConcaveAssumptions V_π (V 0) α_π L_π α_0 L_0 δ α_d α_h)
    (h_curv_reg : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4)
    (h_smooth : ∀ t : ℝ, 0 ≤ t →
      ContDiff ℝ 2 (V t) ∧
        ∃ L_t : ℝ, ∀ x v : E, hessianPotential (V t) x v v ≤ L_t * ‖v‖ ^ 2)
    (h_int : ∀ s : ℝ, 0 ≤ s → Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∀ t : ℝ, 0 ≤ t →
      ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun t ↦ logConcaveDensity (V t)))
    (h_dom : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ bound : E → ℝ, Integrable bound volume ∧
        ∀ᶠ t in 𝓝[Set.Ici 0] t₀, ∀ x : E,
          ‖wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
            fisherRaoFlowOp V_π (logConcaveDensity (V t)) x‖ ≤ bound x ∧
          ‖(1 + Real.log (logConcaveDensity (V t) x / logConcaveDensity V_π x)) *
            (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
              fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x ∧
          ‖-(logConcaveDensity V_π x / logConcaveDensity (V t) x) *
            (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
              fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x)
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal ≤
      (InformationTheory.jeffreysDiv
          (logConcaveMeasure (V 0)) (logConcaveMeasure V_π)).toReal *
        Real.exp (-t * (α_π + 1)) := by
  obtain ⟨_, hVt_slc⟩ :=
    wfrFlow_strongLogConcaveSmoothPotential h_assump h_curv_reg h_smooth h_int h_grad h_pde ht
  exact (toReal_klDiv_le_toReal_jeffreysDiv (hVt_slc.jeffreysDiv_ne_top h_assump.1)).trans
    (jeffreysDiv_decay_wfrFlow h_assump h_curv_reg h_smooth h_int h_grad h_pde h_dom ht)

/-- **Remark 2 (Sharp time-integrated WFR convergence rate, lines 577–584)**:
applying Grönwall's inequality before replacing $2\min(\alpha_\pi, \alpha_u)$ by $\alpha_\pi$ yields
$$J(\mu_t, \pi) \le J(\mu_0, \pi)
\exp\Bigl(-\Bigl(2 \int_0^t \min(\alpha_\pi, \alpha_u)\,du + t\Bigr)\Bigr)$$
for all $t \ge 0$, explicitly exhibiting the additive sum of the Wasserstein and Fisher--Rao
dissipation rates. -/
theorem jeffreysDiv_decay_wfrFlow_sharp {V_π : E → ℝ} {V : ℝ → E → ℝ}
    {α_π L_π α_0 L_0 δ α_d α_h : ℝ}
    (h_assump : WassersteinLogConcaveAssumptions V_π (V 0) α_π L_π α_0 L_0 δ α_d α_h)
    (h_curv_reg : α_h - L_π < 0 → (L_π - α_h) / 2 < α_π / 4)
    (h_smooth : ∀ t : ℝ, 0 ≤ t →
      ContDiff ℝ 2 (V t) ∧
        ∃ L_t : ℝ, ∀ x v : E, hessianPotential (V t) x v v ≤ L_t * ‖v‖ ^ 2)
    (h_int : ∀ s : ℝ, 0 ≤ s → Integrable (fun x : E ↦ Real.exp (-V s x)) volume)
    (h_grad : ∀ t : ℝ, 0 ≤ t →
      ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : E, ‖∇ (V s) x‖ ≤ K * (1 + ‖x‖))
    (h_pde : SolvesWFRGradientFlowPDE V_π (fun t ↦ logConcaveDensity (V t)))
    (h_dom : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ bound : E → ℝ, Integrable bound volume ∧
        ∀ᶠ t in 𝓝[Set.Ici 0] t₀, ∀ x : E,
          ‖wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
            fisherRaoFlowOp V_π (logConcaveDensity (V t)) x‖ ≤ bound x ∧
          ‖(1 + Real.log (logConcaveDensity (V t) x / logConcaveDensity V_π x)) *
            (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
              fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x ∧
          ‖-(logConcaveDensity V_π x / logConcaveDensity (V t) x) *
            (wassersteinFlowOp V_π (logConcaveDensity (V t)) x +
              fisherRaoFlowOp V_π (logConcaveDensity (V t)) x)‖ ≤ bound x)
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.jeffreysDiv
        (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal ≤
      (InformationTheory.jeffreysDiv
          (logConcaveMeasure (V 0)) (logConcaveMeasure V_π)).toReal *
        Real.exp (-(2 * (∫ u in (0 : ℝ)..t,
          min α_π (wfrAlpha α_π α_d δ α_h L_π u)) + t)) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hc₀ : 0 < wfrCZero α_d δ α_π := wfrCZero_pos_of_assump h_assump
    have hr : 0 < wfrRateParam α_π α_h L_π := wfrRateParam_pos_of_assump h_assump h_curv_reg
    have hV_π := h_assump.1
    let α (s : ℝ) : ℝ := wfrAlpha α_π α_d δ α_h L_π s
    let f_min (u : ℝ) : ℝ := min α_π (α u)
    let Φ (s : ℝ) : ℝ := 2 * (∫ u in (0 : ℝ)..s, f_min u) + s
    let J (s : ℝ) : ℝ :=
      (InformationTheory.jeffreysDiv (logConcaveMeasure (V s)) (logConcaveMeasure V_π)).toReal
    let g (s : ℝ) : ℝ := J s * Real.exp (Φ s)
    have hV_slc (u : ℝ) (hu : 0 ≤ u) :
        ∃ L_u : ℝ, StrongLogConcaveSmoothPotential (V u) (α u) L_u :=
      wfrFlow_strongLogConcaveSmoothPotential h_assump h_curv_reg h_smooth h_int h_grad h_pde hu
    have hf_cont : ContinuousOn f_min (Set.Ici 0) :=
      continuousOn_const.inf (continuousOn_wfrAlpha_Ici hc₀ hr)
    have h_step (s : ℝ) (hs : 0 ≤ s) :
        ∃ D_J : ℝ, HasDerivWithinAt J D_J (Set.Ici 0) s ∧ D_J ≤ -(2 * f_min s + 1) * J s := by
      obtain ⟨bound, h_b_int, h_dom_s⟩ := h_dom s hs
      have hα_loc : ∀ᶠ u in 𝓝[Set.Ici 0] s,
          ∃ L_u : ℝ, StrongLogConcaveSmoothPotential (V u) (α u) L_u := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hV_slc u hu
      obtain ⟨D_J, hDJ_d, hDJ_min, _⟩ :=
        wfr_jeffreys_deriv_le hs hV_π hα_loc h_pde h_b_int h_dom_s
      exact ⟨D_J, hDJ_d, hDJ_min⟩
    have h_int_cont : ContinuousOn (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, f_min u) (Set.Icc 0 t) := by
      have hint : IntegrableOn f_min (Set.uIcc 0 t) volume := by
        rw [Set.uIcc_of_le ht_pos.le]
        exact (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
      simpa only [Set.uIcc_of_le ht_pos.le] using
        intervalIntegral.continuousOn_primitive_interval hint
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
      (continuousOn_const.mul h_int_cont).add continuousOn_id
    have hΦ_deriv (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : HasDerivAt Φ (2 * f_min s + 1) s := by
      have hint_s : IntervalIntegrable f_min volume 0 s :=
        (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le
      have hmeas_s : StronglyMeasurableAtFilter f_min (𝓝 s) volume :=
        ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
          (fun u hu ↦ (hf_cont u (le_of_lt hu)).continuousAt (Ici_mem_nhds hu)) s hs.1
      have hcont_s : ContinuousAt f_min s :=
        (hf_cont s hs.1.le).continuousAt (Ici_mem_nhds hs.1)
      have hint_d := intervalIntegral.integral_hasDerivAt_right hint_s hmeas_s hcont_s
      exact (hint_d.const_mul 2).add (hasDerivAt_id s)
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
      refine ContinuousOn.mul (fun s hs ↦ ?_)
        (Real.continuous_exp.comp_continuousOn hΦ_cont)
      obtain ⟨D_J, hDJ_d, _⟩ := h_step s hs.1
      exact hDJ_d.continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := by
      rw [interior_Icc]
      intro s hs
      obtain ⟨D_J, hDJ_d, _⟩ := h_step s hs.1.le
      have hJ_at : HasDerivAt J D_J s := hDJ_d.hasDerivAt (Ici_mem_nhds hs.1)
      have hexp_at : HasDerivAt (fun u : ℝ ↦ Real.exp (Φ u))
          (Real.exp (Φ s) * (2 * f_min s + 1)) s :=
        (Real.hasDerivAt_exp (Φ s)).comp s (hΦ_deriv s hs)
      exact (hJ_at.mul hexp_at).differentiableAt.differentiableWithinAt
    have hg_deriv_nonpos : ∀ s ∈ interior (Set.Icc 0 t), deriv g s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      obtain ⟨D_J, hDJ_d, hDJ_le⟩ := h_step s hs.1.le
      have hJ_at : HasDerivAt J D_J s := hDJ_d.hasDerivAt (Ici_mem_nhds hs.1)
      have hexp_at : HasDerivAt (fun u : ℝ ↦ Real.exp (Φ u))
          (Real.exp (Φ s) * (2 * f_min s + 1)) s :=
        (Real.hasDerivAt_exp (Φ s)).comp s (hΦ_deriv s hs)
      have hg_at : HasDerivAt g
          (D_J * Real.exp (Φ s) + J s * (Real.exp (Φ s) * (2 * f_min s + 1))) s :=
        hJ_at.mul hexp_at
      rw [hg_at.deriv]
      have hid : D_J * Real.exp (Φ s) + J s * (Real.exp (Φ s) * (2 * f_min s + 1)) =
          (D_J + (2 * f_min s + 1) * J s) * Real.exp (Φ s) := by ring
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have h_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont hg_diff hg_deriv_nonpos
    have hgt_le : g t ≤ g 0 := h_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    dsimp only [g, J, Φ] at hgt_le
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, Real.exp_zero, mul_one] at hgt_le
    calc (InformationTheory.jeffreysDiv (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal
        = ((InformationTheory.jeffreysDiv
            (logConcaveMeasure (V t)) (logConcaveMeasure V_π)).toReal *
            Real.exp (2 * (∫ u in (0 : ℝ)..t, min α_π (wfrAlpha α_π α_d δ α_h L_π u)) + t)) *
            Real.exp (-(2 * (∫ u in (0 : ℝ)..t,
              min α_π (wfrAlpha α_π α_d δ α_h L_π u)) + t)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (InformationTheory.jeffreysDiv
            (logConcaveMeasure (V 0)) (logConcaveMeasure V_π)).toReal *
            Real.exp (-(2 * (∫ u in (0 : ℝ)..t,
              min α_π (wfrAlpha α_π α_d δ α_h L_π u)) + t)) :=
          mul_le_mul_of_nonneg_right hgt_le (Real.exp_pos _).le

end WFRFlowConvergence

end Papers.arxiv_2609_18118

end

end
