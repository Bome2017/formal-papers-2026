module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, Sue Ann Campbell,
   "Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the
   Transport Equation", arXiv:2605.14319 (v1), https://arxiv.org/abs/2605.14319v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14319.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact

/-!
# Transport PDE in Phase Space and Pullback to Voltage Space

Single-neuron phase transformation under slow time-varying input, first-order transport PDE in
phase space `u ∈ [0, 1]` with its exact characteristic solution, and pullback to the voltage
density `ρ^v(v, t)`, voltage flux `J^v(v, t)`, and firing rate `ν(t)` on `[vReset, vThr]`.

## Main declarations

- `Papers.arxiv_2605_14319.hasDerivAt_phaseTransform_chain`: phase velocity chain rule
  `du/dt = Ω(Ī(t)) + (∂g/∂Ī)(dĪ/dt)`.
- `Papers.arxiv_2605_14319.slowInputRate_eq`,
  `Papers.arxiv_2605_14319.slowInputRate_bound_weakCoupling`,
  `Papers.arxiv_2605_14319.slowInputRate_bound_slowSynapse`: `O(ε)` slow-input bounds.
- `Papers.arxiv_2605_14319.cumulativePhase`,
  `Papers.arxiv_2605_14319.transportPhaseDensity`,
  `Papers.arxiv_2605_14319.transportPhaseFlux`,
  `Papers.arxiv_2605_14319.transportPhaseDensity_solves_pde`,
  `Papers.arxiv_2605_14319.integral_transportPhaseDensity`: phase-domain transport PDE and
  mass conservation.
- `Papers.arxiv_2605_14319.initPhaseDensity`,
  `Papers.arxiv_2605_14319.transportCharacteristic`,
  `Papers.arxiv_2605_14319.boundaryCharacteristic`,
  `Papers.arxiv_2605_14319.transportVoltageDensity`,
  `Papers.arxiv_2605_14319.transportVoltageFlux`,
  `Papers.arxiv_2605_14319.transportFiringRate`,
  `Papers.arxiv_2605_14319.transportVoltageDensity_solves_const_pde`,
  `Papers.arxiv_2605_14319.integral_transportVoltageDensity`: voltage-domain pullback,
  constant-input continuity PDE, and total mass conservation.

## Source correspondence

- `main.tex` (`arXiv:2605.14319v1`): Derivation of the Transport
  Mean Field Equations (`\label{tform1}`–`\label{nu1}`).

## Formalization Notes

None in this module; closed-form LIF, QIF, and inverse-flux discrepancies are documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2605_14319

open MeasureTheory Set intervalIntegral

public section

/-! ### Single-Neuron Phase Dynamics Under Time-Varying Input -/

private lemma isExcitationDriven_eventually_nhds {F : ℝ → ℝ} {vReset vThr I₀ : ℝ}
    (hF : ContinuousOn F (Icc vReset vThr)) (hex : IsExcitationDriven F vReset vThr I₀)
    (hne : (Icc vReset vThr).Nonempty) :
    ∃ δ > 0, ∀ I' ∈ Metric.ball I₀ δ, ∀ w ∈ Icc vReset vThr, δ ≤ F w + I' := by
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := isCompact_Icc.exists_isMinOn hne (hF.add continuousOn_const)
  refine ⟨(F w₀ + I₀) / 2, half_pos (hex w₀ hw₀_mem), fun I' hI' w hw ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hI'
  have h1 : F w₀ + I₀ ≤ F w + I₀ := hw₀_min hw
  have h2 : -((F w₀ + I₀) / 2) < I' - I₀ := (abs_lt.mp hI').1
  linarith

private lemma continuousAt_oscillationRate {F : ℝ → ℝ} {vReset vThr I₀ : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I₀) :
    ContinuousAt (oscillationRate F vReset vThr) I₀ := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    isExcitationDriven_eventually_nhds hF hex ⟨vReset, left_mem_Icc.mpr hv.le⟩
  have hex_ball : ∀ I' ∈ Metric.ball I₀ δ, IsExcitationDriven F vReset vThr I' :=
    fun I' hI' w hw ↦ lt_of_lt_of_le hδ_pos (hδ I' hI' w hw)
  have h_eq : ∀ᶠ I' in nhds I₀,
      oscillationRate F vReset vThr I' = (∫ w in vReset..vThr, (F w + I')⁻¹)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds I₀ hδ_pos] with I' hI'
    exact oscillationRate_of_isExcitationDriven (hex_ball I' hI')
  have h_int_tendsto : Filter.Tendsto (fun I' ↦ ∫ w in vReset..vThr, (F w + I')⁻¹)
      (nhds I₀) (nhds (∫ w in vReset..vThr, (F w + I₀)⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ δ⁻¹) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Metric.ball_mem_nhds I₀ hδ_pos] with I' hI'
      have hcont' : ContinuousOn (fun w ↦ (F w + I')⁻¹) (uIcc vReset vThr) := by
        rw [uIcc_of_le hv.le]
        exact (hF.add continuousOn_const).inv₀ (fun w hw ↦ (hex_ball I' hI' w hw).ne')
      exact (hcont'.aestronglyMeasurable measurableSet_uIcc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · filter_upwards [Metric.ball_mem_nhds I₀ hδ_pos] with I' hI'
      refine Filter.Eventually.of_forall fun w hw ↦ ?_
      rw [uIoc_of_le hv.le] at hw; have hw' := Ioc_subset_Icc_self hw
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hex_ball I' hI' w hw'))]
      exact inv_anti₀ hδ_pos (hδ I' hI' w hw')
    · refine Filter.Eventually.of_forall fun w hw ↦ ?_
      rw [uIoc_of_le hv.le] at hw
      exact (continuousAt_const.add continuousAt_id).inv₀ (hex w (Ioc_subset_Icc_self hw)).ne'
  have h_int_ne : (∫ w in vReset..vThr, (F w + I₀)⁻¹) ≠ 0 := by
    have hΩ := (oscillationRate_pos hv hF hex).ne'
    rw [oscillationRate_of_isExcitationDriven hex] at hΩ
    exact fun h ↦ hΩ (by simp [h])
  refine Filter.Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
  rw [oscillationRate_of_isExcitationDriven hex]
  exact h_int_tendsto.inv₀ h_int_ne

private lemma hasFDerivAt_phaseTransform_prod {F : ℝ → ℝ} {vReset vThr I₀ v₀ dg_dI : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I₀) (hv_int : v₀ ∈ Ioo vReset vThr)
    (hg_I : HasDerivAt (fun I' ↦ phaseTransform F vReset vThr I' v₀) dg_dI I₀) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ phaseTransform F vReset vThr p.1 p.2)
      (dg_dI • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (oscillationRate F vReset vThr I₀ / (F v₀ + I₀)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (I₀, v₀) := by
  set g := phaseTransform F vReset vThr
  set Ω := oscillationRate F vReset vThr
  set a := Ω I₀ / (F v₀ + I₀)
  set L : ℝ × ℝ →L[ℝ] ℝ :=
    dg_dI • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ε₂, hε₂_pos, hε₂_lt⟩ : ∃ ε₂ > 0, ε₂ < ε / 2 := ⟨ε / 4, by linarith, by linarith⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    isExcitationDriven_eventually_nhds hF hex ⟨v₀, Ioo_subset_Icc_self hv_int⟩
  have hcont_slope : ContinuousAt (fun p : ℝ × ℝ ↦ Ω p.1 / (F p.2 + p.1)) (I₀, v₀) :=
    ContinuousAt.div
      (ContinuousAt.comp (g := Ω) (f := Prod.fst)
        (continuousAt_oscillationRate hv hF hex) continuousAt_fst)
      ((ContinuousAt.comp (g := F) (f := Prod.snd)
        (hF.continuousAt (Icc_mem_nhds hv_int.1 hv_int.2)) continuousAt_snd).add continuousAt_fst)
      (hex v₀ (Ioo_subset_Icc_self hv_int)).ne'
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcont_slope ε₂ hε₂_pos
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hg_I) ε₂ hε₂_pos)
  set r := min (min r₁ r₂) (min δ₁ (min (v₀ - vReset) (vThr - v₀)))
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos)
    (lt_min hδ₁_pos (lt_min (sub_pos.mpr hv_int.1) (sub_pos.mpr hv_int.2)))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball (I₀, v₀) r, Metric.ball_mem_nhds (I₀, v₀) hr_pos, fun p hp ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp; dsimp at hp
  have hex' : IsExcitationDriven F vReset vThr p.1 := fun w hw ↦
    lt_of_lt_of_le hδ₁_pos (hδ₁ p.1 (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hp.1 (le_trans (min_le_right _ _) (min_le_left _ _))) w hw)
  have huIcc_dist : ∀ w ∈ uIcc v₀ p.2, |w - v₀| ≤ |p.2 - v₀| := fun w hw ↦ by
    rw [mem_uIcc] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
      rcases abs_le.mp (le_refl |p.2 - v₀|) with ⟨h3, h4⟩ <;> constructor <;> linarith
  have huIcc_sub : uIcc v₀ p.2 ⊆ Ioo vReset vThr := fun w hw ↦ by
    have hw_r : |w - v₀| < r := lt_of_le_of_lt (huIcc_dist w hw) hp.2
    have hvr : r ≤ v₀ - vReset :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hvt : r ≤ vThr - v₀ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rcases abs_lt.mp hw_r with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
  have hmv := (convex_uIcc v₀ p.2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w ↦ g p.1 w - a * w) (f' := fun w ↦ Ω p.1 / (F w + p.1) - a)
    (fun w hw ↦ by
      convert ((hasDerivAt_phaseTransform hv hF hex' (huIcc_sub hw)).sub
        ((hasDerivAt_id w).const_mul a)).hasDerivWithinAt using 1
      · ext y; simp [g]
      · simp [Ω])
    (fun w hw ↦ le_of_lt (hr₁ (x := (p.1, w)) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; dsimp
      exact ⟨lt_of_lt_of_le hp.1 (le_trans (min_le_left _ _) (min_le_left _ _)),
        (huIcc_dist w hw).trans_lt
          (lt_of_lt_of_le hp.2 (le_trans (min_le_left _ _) (min_le_left _ _)))⟩)))
    right_mem_uIcc left_mem_uIcc
  rw [norm_sub_rev, norm_sub_rev v₀] at hmv
  have hterm1 : ‖g p.1 p.2 - g p.1 v₀ - a * (p.2 - v₀)‖ ≤ ε₂ * ‖p - (I₀, v₀)‖ := by
    rw [show g p.1 p.2 - g p.1 v₀ - a * (p.2 - v₀) =
      (g p.1 p.2 - a * p.2) - (g p.1 v₀ - a * v₀) by ring]
    exact hmv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε₂_pos.le)
  have hterm2 : ‖g p.1 v₀ - g I₀ v₀ - dg_dI * (p.1 - I₀)‖ ≤ ε₂ * ‖p - (I₀, v₀)‖ := by
    by_cases hp1_eq : p.1 = I₀
    · rw [hp1_eq, sub_self, sub_self, mul_zero, sub_self, norm_zero]; positivity
    · have h2 := hr₂ (by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hp.1 (le_trans (min_le_left _ _) (min_le_right _ _)))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
        inv_mul_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hp1_eq))] at h2
      have h2' : ‖g p.1 v₀ - g I₀ v₀ - dg_dI * (p.1 - I₀)‖ ≤ ε₂ * |p.1 - I₀| := by
        simpa [g, Real.norm_eq_abs, smul_eq_mul, mul_comm] using h2.le
      exact h2'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hε₂_pos.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hp_eq : p = (I₀, v₀)
  · simp [hp_eq, hε]
  · have hnorm_pos : 0 < ‖p - (I₀, v₀)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_eq)
    rw [inv_mul_lt_iff₀ hnorm_pos]
    have hsplit : g p.1 p.2 - g I₀ v₀ - L (p - (I₀, v₀)) =
        (g p.1 p.2 - g p.1 v₀ - a * (p.2 - v₀)) +
        (g p.1 v₀ - g I₀ v₀ - dg_dI * (p.1 - I₀)) := by simp [L, smul_eq_mul]; ring
    calc ‖g p.1 p.2 - g I₀ v₀ - L (p - (I₀, v₀))‖
        ≤ _ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ε₂ * ‖p - (I₀, v₀)‖ + ε₂ * ‖p - (I₀, v₀)‖ := add_le_add hterm1 hterm2
      _ < ‖p - (I₀, v₀)‖ * ε := by nlinarith

/-- Chain rule for the transformed single-neuron phase `u(t) = g(v(t), Ī(t))` along an
integrate-and-fire trajectory `dv/dt = F(v) + Ī(t)`:
`du/dt = Ω(Ī(t₀)) + (∂g/∂Ī)(dĪ/dt)`. -/
theorem hasDerivAt_phaseTransform_chain {F v Ibar : ℝ → ℝ}
    {vReset vThr t₀ dIbar dg_dI : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t₀))
    (hv_int : v t₀ ∈ Ioo vReset vThr)
    (hv_deriv : HasDerivAt v (F (v t₀) + Ibar t₀) t₀)
    (hI_deriv : HasDerivAt Ibar dIbar t₀)
    (hg_I : HasDerivAt (fun I' ↦ phaseTransform F vReset vThr I' (v t₀)) dg_dI (Ibar t₀)) :
    HasDerivAt (fun t ↦ phaseTransform F vReset vThr (Ibar t) (v t))
      (oscillationRate F vReset vThr (Ibar t₀) + dg_dI * dIbar) t₀ := by
  have hf := hasFDerivAt_phaseTransform_prod hv hF hex hv_int hg_I
  have hp : HasDerivAt (fun t ↦ (Ibar t, v t)) (dIbar, F (v t₀) + Ibar t₀) t₀ :=
    hI_deriv.prodMk hv_deriv
  have hcomp := hf.comp_hasDerivAt t₀ hp
  have hval : (dg_dI • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (oscillationRate F vReset vThr (Ibar t₀) / (F (v t₀) + Ibar t₀)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (dIbar, F (v t₀) + Ibar t₀) =
      oscillationRate F vReset vThr (Ibar t₀) + dg_dI * dIbar := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    rw [div_mul_cancel₀ _ (hex (v t₀) (Ioo_subset_Icc_self hv_int)).ne', add_comm]
  rwa [hval] at hcomp

/-- Rate of change of the total input current `Ī(t) = I + w s(t) + c(ε t)` coupled to the
synaptic filter `τ_s ds/dt = -s(t) + J_thr`. -/
theorem slowInputRate_eq {s c : ℝ → ℝ} {I w tau_s eps t ds dc J_thr : ℝ}
    (hs : HasDerivAt s ds t) (hc : HasDerivAt c dc (eps * t))
    (htau_ne : tau_s ≠ 0) (hs_ode : tau_s * ds = -s t + J_thr) :
    HasDerivAt (fun t' ↦ I + w * s t' + c (eps * t'))
      ((w / tau_s) * (-s t + J_thr) + eps * dc) t := by
  have hc_comp : HasDerivAt (fun t' ↦ c (eps * t')) (dc * eps) t := by
    convert hc.comp t ((hasDerivAt_id t).const_mul eps) using 1
    · ext t'; rfl
    · ring
  have htot : HasDerivAt (fun t' ↦ I + w * s t' + c (eps * t')) (w * ds + dc * eps) t := by
    convert ((hasDerivAt_const t I).add (hs.const_mul w)).add hc_comp using 1
    ring
  have hds : ds = (-s t + J_thr) / tau_s := by rw [eq_div_iff htau_ne, mul_comm]; exact hs_ode
  rwa [show w * ds + dc * eps = (w / tau_s) * (-s t + J_thr) + eps * dc by rw [hds]; ring] at htot

/-- Weak-coupling `O(ε)` bound on `dĪ/dt`: if `|w| ≤ C_w * ε` and `c` varies on timescale `ε t`,
then `|dĪ/dt| ≤ (C_w * M_s / τ_s + M_c) * ε`. -/
theorem slowInputRate_bound_weakCoupling {w tau_s eps s_val J_thr dc C_w M_s M_c : ℝ}
    (htau : 0 < tau_s) (heps : 0 ≤ eps) (hw : |w| ≤ C_w * eps)
    (hs : |-s_val + J_thr| ≤ M_s) (hc : |dc| ≤ M_c) :
    |(w / tau_s) * (-s_val + J_thr) + eps * dc| ≤ (C_w * M_s / tau_s + M_c) * eps := by
  calc |(w / tau_s) * (-s_val + J_thr) + eps * dc|
      ≤ |(w / tau_s) * (-s_val + J_thr)| + |eps * dc| := abs_add_le _ _
    _ = |w| / tau_s * |-s_val + J_thr| + eps * |dc| := by
        rw [abs_mul, abs_div, abs_of_pos htau, abs_mul, abs_of_nonneg heps]
    _ ≤ (C_w * eps) / tau_s * M_s + eps * M_c :=
        add_le_add (mul_le_mul (div_le_div_of_nonneg_right hw htau.le) hs (abs_nonneg _)
          (div_nonneg (le_trans (abs_nonneg w) hw) htau.le)) (mul_le_mul_of_nonneg_left hc heps)
    _ = (C_w * M_s / tau_s + M_c) * eps := by ring

/-- Slow-synapse `O(ε)` bound on `dĪ/dt`: if `1 / τ_s ≤ C_τ * ε` and `c` varies on timescale
`ε t`, then `|dĪ/dt| ≤ (M_w * C_τ * M_s + M_c) * ε`. -/
theorem slowInputRate_bound_slowSynapse {w tau_s eps s_val J_thr dc M_w C_tau M_s M_c : ℝ}
    (htau : 0 < tau_s) (heps : 0 ≤ eps) (htau_slow : 1 / tau_s ≤ C_tau * eps)
    (hw : |w| ≤ M_w) (hs : |-s_val + J_thr| ≤ M_s) (hc : |dc| ≤ M_c) :
    |(w / tau_s) * (-s_val + J_thr) + eps * dc| ≤ (M_w * C_tau * M_s + M_c) * eps := by
  have hMw : 0 ≤ M_w := le_trans (abs_nonneg _) hw
  calc |(w / tau_s) * (-s_val + J_thr) + eps * dc|
      ≤ |(w / tau_s) * (-s_val + J_thr)| + |eps * dc| := abs_add_le _ _
    _ = |w| * (1 / tau_s) * |-s_val + J_thr| + eps * |dc| := by
        rw [abs_mul, abs_div, abs_of_pos htau, abs_mul, abs_of_nonneg heps]; ring
    _ ≤ M_w * (C_tau * eps) * M_s + eps * M_c :=
        add_le_add (mul_le_mul (mul_le_mul hw htau_slow (one_div_nonneg.mpr htau.le) hMw) hs
          (abs_nonneg _) (mul_nonneg hMw (le_trans (one_div_nonneg.mpr htau.le) htau_slow)))
          (mul_le_mul_of_nonneg_left hc heps)
    _ = (M_w * C_tau * M_s + M_c) * eps := by ring

/-! ### Phase-Domain Transport PDE and Exact Analytical Solution -/

/-- Cumulative instantaneous phase `Φ(t) = ∫_0^t Ω(t') dt'`. -/
@[expose] noncomputable def cumulativePhase (Ωfn : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ t' in (0 : ℝ)..t, Ωfn t'

theorem cumulativePhase_def (Ωfn : ℝ → ℝ) (t : ℝ) :
    cumulativePhase Ωfn t = ∫ t' in (0 : ℝ)..t, Ωfn t' := rfl

@[simp]
theorem cumulativePhase_zero (Ωfn : ℝ → ℝ) : cumulativePhase Ωfn 0 = 0 := by
  simp [cumulativePhase]

theorem hasDerivAt_cumulativePhase {Ωfn : ℝ → ℝ} (hΩ : Continuous Ωfn) (t : ℝ) :
    HasDerivAt (cumulativePhase Ωfn) (Ωfn t) t :=
  integral_hasDerivAt_right (hΩ.intervalIntegrable 0 t)
    (hΩ.stronglyMeasurableAtFilter volume (nhds t)) hΩ.continuousAt

/-- Analytical solution `ρ^u(u, t) = ρ_0^u(mod(u - Φ(t), 1))` of the phase-domain transport
PDE. -/
@[expose] noncomputable def transportPhaseDensity (ρ₀u Ωfn : ℝ → ℝ) (u t : ℝ) : ℝ :=
  ρ₀u (modOne (u - cumulativePhase Ωfn t))

theorem transportPhaseDensity_def (ρ₀u Ωfn : ℝ → ℝ) (u t : ℝ) :
    transportPhaseDensity ρ₀u Ωfn u t = ρ₀u (modOne (u - cumulativePhase Ωfn t)) := rfl

/-- Phase-domain probability flux `J^u(u, t) = Ω(t) * ρ^u(u, t)`. -/
@[expose] noncomputable def transportPhaseFlux (ρ₀u Ωfn : ℝ → ℝ) (u t : ℝ) : ℝ :=
  Ωfn t * transportPhaseDensity ρ₀u Ωfn u t

theorem transportPhaseFlux_def (ρ₀u Ωfn : ℝ → ℝ) (u t : ℝ) :
    transportPhaseFlux ρ₀u Ωfn u t = Ωfn t * transportPhaseDensity ρ₀u Ωfn u t := rfl

/-- A `1`-periodic function `f : ℝ → ℝ` is invariant under unit-interval wraparound `modOne`. -/
theorem periodic_one_apply_modOne {f : ℝ → ℝ} (hper : ∀ x, f (x + 1) = f x) (x : ℝ) :
    f (modOne x) = f x := by
  have hp : Function.Periodic f 1 := hper
  have heq : modOne x + (⌊x⌋ : ℝ) = x := by rw [modOne_def, Int.fract]; ring
  calc f (modOne x) = f (modOne x + (⌊x⌋ : ℤ) • (1 : ℝ)) := by
        simpa using (hp.int_mul ⌊x⌋ (modOne x)).symm
    _ = f x := by simpa [zsmul_eq_mul] using congrArg f heq

@[simp]
theorem transportPhaseDensity_zero {ρ₀u : ℝ → ℝ} (hper : ∀ x, ρ₀u (x + 1) = ρ₀u x)
    (Ωfn : ℝ → ℝ) (u : ℝ) : transportPhaseDensity ρ₀u Ωfn u 0 = ρ₀u u := by
  simp [transportPhaseDensity_def, periodic_one_apply_modOne hper]

@[simp]
theorem transportPhaseDensity_periodic (ρ₀u Ωfn : ℝ → ℝ) (t : ℝ) :
    transportPhaseDensity ρ₀u Ωfn 1 t = transportPhaseDensity ρ₀u Ωfn 0 t := by
  simp [transportPhaseDensity_def]

@[simp]
theorem transportPhaseFlux_periodic (ρ₀u Ωfn : ℝ → ℝ) (t : ℝ) :
    transportPhaseFlux ρ₀u Ωfn 1 t = transportPhaseFlux ρ₀u Ωfn 0 t := by
  simp [transportPhaseFlux_def]

theorem hasDerivAt_transportPhaseDensity_u {ρ₀u dρ₀u Ωfn : ℝ → ℝ}
    (hper : ∀ x, ρ₀u (x + 1) = ρ₀u x) (hρ : ∀ x, HasDerivAt ρ₀u (dρ₀u x) x) (u t : ℝ) :
    HasDerivAt (fun u' ↦ transportPhaseDensity ρ₀u Ωfn u' t)
      (dρ₀u (u - cumulativePhase Ωfn t)) u := by
  rw [show (fun u' ↦ transportPhaseDensity ρ₀u Ωfn u' t) =
      fun u' ↦ ρ₀u (u' - cumulativePhase Ωfn t) from
    funext fun u' ↦ periodic_one_apply_modOne hper _]
  convert (hρ (u - cumulativePhase Ωfn t)).comp u
    ((hasDerivAt_id u).sub_const (cumulativePhase Ωfn t)) using 1
  · ext u'; rfl
  · ring

theorem hasDerivAt_transportPhaseDensity_t {ρ₀u dρ₀u Ωfn : ℝ → ℝ}
    (hper : ∀ x, ρ₀u (x + 1) = ρ₀u x) (hρ : ∀ x, HasDerivAt ρ₀u (dρ₀u x) x)
    (hΩ : Continuous Ωfn) (u t : ℝ) :
    HasDerivAt (fun t' ↦ transportPhaseDensity ρ₀u Ωfn u t')
      (-Ωfn t * dρ₀u (u - cumulativePhase Ωfn t)) t := by
  rw [show (fun t' ↦ transportPhaseDensity ρ₀u Ωfn u t') =
      fun t' ↦ ρ₀u (u - cumulativePhase Ωfn t') from
    funext fun t' ↦ periodic_one_apply_modOne hper _]
  convert (hρ (u - cumulativePhase Ωfn t)).comp t
    (by simpa using (hasDerivAt_cumulativePhase hΩ t).const_sub u) using 1
  · ext t'; rfl
  · ring

/-- Exact advection PDE `∂_t ρ^u(u, t) = -Ω(t) * ∂_u ρ^u(u, t)` satisfied by the phase-domain
transport solution. -/
theorem transportPhaseDensity_solves_pde {ρ₀u dρ₀u Ωfn : ℝ → ℝ}
    (hper : ∀ x, ρ₀u (x + 1) = ρ₀u x) (hρ : ∀ x, HasDerivAt ρ₀u (dρ₀u x) x)
    (hΩ : Continuous Ωfn) (u t : ℝ) :
    HasDerivAt (fun t' ↦ transportPhaseDensity ρ₀u Ωfn u t')
      (-Ωfn t * deriv (fun u' ↦ transportPhaseDensity ρ₀u Ωfn u' t) u) t := by
  rw [(hasDerivAt_transportPhaseDensity_u hper hρ u t).deriv]
  exact hasDerivAt_transportPhaseDensity_t hper hρ hΩ u t

/-- Conservation of total phase probability mass `∫_0^1 ρ^u(u, t) du = ∫_0^1 ρ_0^u(u) du`. -/
theorem integral_transportPhaseDensity {ρ₀u Ωfn : ℝ → ℝ}
    (hper : ∀ x, ρ₀u (x + 1) = ρ₀u x) (t : ℝ) :
    (∫ u in (0 : ℝ)..1, transportPhaseDensity ρ₀u Ωfn u t) = ∫ u in (0 : ℝ)..1, ρ₀u u := by
  have hp : Function.Periodic ρ₀u 1 := hper
  simp_rw [transportPhaseDensity_def, periodic_one_apply_modOne hper]
  rw [intervalIntegral.integral_comp_sub_right]
  simpa [sub_eq_add_neg, add_comm] using hp.intervalIntegral_add_eq (-cumulativePhase Ωfn t) 0

/-! ### Pullback to the Voltage Domain -/

/-- Initial phase-domain density `ρ_0^u(u) = ρ_0^v(g⁻¹(u)) * (F(g⁻¹(u)) + I) / Ω(I)` induced by
the probability integral transform. -/
@[expose] noncomputable def initPhaseDensity (F : ℝ → ℝ) (vReset vThr I : ℝ)
    (ρ₀v : ℝ → ℝ) (u : ℝ) : ℝ :=
  ρ₀v (invPhaseTransform F vReset vThr I u) *
    ((F (invPhaseTransform F vReset vThr I u) + I) / oscillationRate F vReset vThr I)

theorem initPhaseDensity_def (F : ℝ → ℝ) (vReset vThr I : ℝ) (ρ₀v : ℝ → ℝ) (u : ℝ) :
    initPhaseDensity F vReset vThr I ρ₀v u =
      ρ₀v (invPhaseTransform F vReset vThr I u) *
        ((F (invPhaseTransform F vReset vThr I u) + I) / oscillationRate F vReset vThr I) := rfl

/-- Backward characteristic foot `Q(v, t) = g⁻¹(mod(g(v) - Φ(t), 1))` in the voltage domain. -/
@[expose] noncomputable def transportCharacteristic (F : ℝ → ℝ) (vReset vThr : ℝ)
    (Ibar : ℝ → ℝ) (v t : ℝ) : ℝ :=
  invPhaseTransform F vReset vThr (Ibar t)
    (modOne (phaseTransform F vReset vThr (Ibar t) v -
      cumulativePhase (fun t' ↦ oscillationRate F vReset vThr (Ibar t')) t))

theorem transportCharacteristic_def (F : ℝ → ℝ) (vReset vThr : ℝ)
    (Ibar : ℝ → ℝ) (v t : ℝ) :
    transportCharacteristic F vReset vThr Ibar v t =
      invPhaseTransform F vReset vThr (Ibar t)
        (modOne (phaseTransform F vReset vThr (Ibar t) v -
          cumulativePhase (fun t' ↦ oscillationRate F vReset vThr (Ibar t')) t)) := rfl

/-- Firing-boundary characteristic foot `ṽ(t) = g⁻¹(mod(-Φ(t), 1))`. -/
@[expose] noncomputable def boundaryCharacteristic (F : ℝ → ℝ) (vReset vThr : ℝ)
    (Ibar : ℝ → ℝ) (t : ℝ) : ℝ :=
  invPhaseTransform F vReset vThr (Ibar t)
    (modOne (-cumulativePhase (fun t' ↦ oscillationRate F vReset vThr (Ibar t')) t))

theorem boundaryCharacteristic_def (F : ℝ → ℝ) (vReset vThr : ℝ)
    (Ibar : ℝ → ℝ) (t : ℝ) :
    boundaryCharacteristic F vReset vThr Ibar t =
      invPhaseTransform F vReset vThr (Ibar t)
        (modOne (-cumulativePhase (fun t' ↦ oscillationRate F vReset vThr (Ibar t')) t)) := rfl

/-- Pullback voltage density
`ρ^v(v, t) = ρ_0^v(Q(v, t)) * (F(Q(v, t)) + Ī(t)) / (F(v) + Ī(t))`. -/
@[expose] noncomputable def transportVoltageDensity (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀v : ℝ → ℝ) (Ibar : ℝ → ℝ) (v t : ℝ) : ℝ :=
  ρ₀v (transportCharacteristic F vReset vThr Ibar v t) *
    ((F (transportCharacteristic F vReset vThr Ibar v t) + Ibar t) / (F v + Ibar t))

theorem transportVoltageDensity_def (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀v : ℝ → ℝ) (Ibar : ℝ → ℝ) (v t : ℝ) :
    transportVoltageDensity F vReset vThr ρ₀v Ibar v t =
      ρ₀v (transportCharacteristic F vReset vThr Ibar v t) *
        ((F (transportCharacteristic F vReset vThr Ibar v t) + Ibar t) / (F v + Ibar t)) := rfl

/-- Voltage-domain probability flux `J^v(v, t) = (F(v) + Ī(t)) * ρ^v(v, t)`. -/
@[expose] noncomputable def transportVoltageFlux (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀v : ℝ → ℝ) (Ibar : ℝ → ℝ) (v t : ℝ) : ℝ :=
  (F v + Ibar t) * transportVoltageDensity F vReset vThr ρ₀v Ibar v t

theorem transportVoltageFlux_def (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀v : ℝ → ℝ) (Ibar : ℝ → ℝ) (v t : ℝ) :
    transportVoltageFlux F vReset vThr ρ₀v Ibar v t =
      (F v + Ibar t) * transportVoltageDensity F vReset vThr ρ₀v Ibar v t := rfl

/-- Network-averaged firing rate `ν(t) = ρ_0^v(ṽ(t)) * (F(ṽ(t)) + Ī(t))`. -/
@[expose] noncomputable def transportFiringRate (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀v : ℝ → ℝ) (Ibar : ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ₀v (boundaryCharacteristic F vReset vThr Ibar t) *
    (F (boundaryCharacteristic F vReset vThr Ibar t) + Ibar t)

theorem transportFiringRate_def (F : ℝ → ℝ) (vReset vThr : ℝ)
    (ρ₀v : ℝ → ℝ) (Ibar : ℝ → ℝ) (t : ℝ) :
    transportFiringRate F vReset vThr ρ₀v Ibar t =
      ρ₀v (boundaryCharacteristic F vReset vThr Ibar t) *
        (F (boundaryCharacteristic F vReset vThr Ibar t) + Ibar t) := rfl

theorem transportVoltageFlux_eq {F ρ₀v Ibar : ℝ → ℝ} {vReset vThr v t : ℝ}
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) (hv_mem : v ∈ Icc vReset vThr) :
    transportVoltageFlux F vReset vThr ρ₀v Ibar v t =
      ρ₀v (transportCharacteristic F vReset vThr Ibar v t) *
        (F (transportCharacteristic F vReset vThr Ibar v t) + Ibar t) := by
  rw [transportVoltageFlux_def, transportVoltageDensity_def,
    ← mul_assoc, mul_comm (F v + Ibar t), mul_assoc,
    mul_div_cancel₀ _ (hex v hv_mem).ne']

theorem transportCharacteristic_mem_Icc {F Ibar : ℝ → ℝ} {vReset vThr v t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) :
    transportCharacteristic F vReset vThr Ibar v t ∈ Icc vReset vThr :=
  invPhaseTransform_mem_Icc hv hF hex (Ico_subset_Icc_self (modOne_mem_Ico _))

theorem boundaryCharacteristic_mem_Icc {F Ibar : ℝ → ℝ} {vReset vThr t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) :
    boundaryCharacteristic F vReset vThr Ibar t ∈ Icc vReset vThr :=
  invPhaseTransform_mem_Icc hv hF hex (Ico_subset_Icc_self (modOne_mem_Ico _))

@[simp]
theorem transportCharacteristic_left_eq_boundaryCharacteristic
    (F : ℝ → ℝ) (vReset vThr : ℝ) (Ibar : ℝ → ℝ) (t : ℝ) :
    transportCharacteristic F vReset vThr Ibar vReset t =
      boundaryCharacteristic F vReset vThr Ibar t := by
  simp [transportCharacteristic_def, boundaryCharacteristic_def]

theorem transportCharacteristic_right_eq_boundaryCharacteristic
    {F Ibar : ℝ → ℝ} {vReset vThr t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) :
    transportCharacteristic F vReset vThr Ibar vThr t =
      boundaryCharacteristic F vReset vThr Ibar t := by
  simp [transportCharacteristic_def, boundaryCharacteristic_def, phaseTransform_right hv hF hex]

/-- Periodic flux boundary condition `J^v(vThr, t) = ν(t)` and `J^v(vReset, t) = ν(t)`, hence
`J^v(vThr, t) = J^v(vReset, t)`. -/
theorem transportVoltageFlux_boundary {F ρ₀v Ibar : ℝ → ℝ} {vReset vThr t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) :
    transportVoltageFlux F vReset vThr ρ₀v Ibar vThr t =
        transportFiringRate F vReset vThr ρ₀v Ibar t ∧
      transportVoltageFlux F vReset vThr ρ₀v Ibar vReset t =
        transportFiringRate F vReset vThr ρ₀v Ibar t := by
  refine ⟨?_, ?_⟩
  · rw [transportVoltageFlux_eq hex (right_mem_Icc.mpr hv.le),
      transportCharacteristic_right_eq_boundaryCharacteristic hv hF hex, transportFiringRate_def]
  · rw [transportVoltageFlux_eq hex (left_mem_Icc.mpr hv.le),
      transportCharacteristic_left_eq_boundaryCharacteristic, transportFiringRate_def]

theorem transportVoltageDensity_zero_const_of_mem_Ico {F ρ₀v : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Ico vReset vThr) :
    transportVoltageDensity F vReset vThr ρ₀v (fun _ ↦ I) v 0 = ρ₀v v := by
  have hg_nonneg : 0 ≤ phaseTransform F vReset vThr I v :=
    (phaseTransform_mem_Icc hv hF hex (Ico_subset_Icc_self hv_mem)).1
  have hg_lt_one : phaseTransform F vReset vThr I v < 1 := by
    calc phaseTransform F vReset vThr I v < phaseTransform F vReset vThr I vThr :=
          phaseTransform_strictMonoOn hv hF hex (Ico_subset_Icc_self hv_mem)
            (right_mem_Icc.mpr hv.le) hv_mem.2
      _ = 1 := phaseTransform_right hv hF hex
  have hQ : transportCharacteristic F vReset vThr (fun _ ↦ I) v 0 = v := by
    simp only [transportCharacteristic_def, cumulativePhase_zero, sub_zero,
      modOne_eq_self hg_nonneg hg_lt_one]
    exact invPhaseTransform_phaseTransform hv hF hex (Ico_subset_Icc_self hv_mem)
  rw [transportVoltageDensity_def, hQ, div_self (hex v (Ico_subset_Icc_self hv_mem)).ne', mul_one]

/-- Initial condition `ρ^v(v, 0) = ρ_0^v(v)` for constant input on `[vReset, vThr]` under the
periodic flux boundary condition `ρ_0^v(vThr)(F(vThr) + I) = ρ_0^v(vReset)(F(vReset) + I)`. -/
theorem transportVoltageDensity_zero_const {F ρ₀v : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Icc vReset vThr)
    (hbc : ρ₀v vThr * (F vThr + I) = ρ₀v vReset * (F vReset + I)) :
    transportVoltageDensity F vReset vThr ρ₀v (fun _ ↦ I) v 0 = ρ₀v v := by
  rcases lt_or_eq_of_le hv_mem.2 with hlt | h_eq
  · exact transportVoltageDensity_zero_const_of_mem_Ico hv hF hex ⟨hv_mem.1, hlt⟩
  · rw [h_eq]
    have hQ : transportCharacteristic F vReset vThr (fun _ ↦ I) vThr 0 = vReset := by
      simp only [transportCharacteristic_def, cumulativePhase_zero, sub_zero,
        phaseTransform_right hv hF hex, modOne_one, invPhaseTransform_zero hv hF hex]
    rw [transportVoltageDensity_def, hQ, ← mul_div_assoc, ← hbc,
      mul_div_cancel_right₀ _ (hex vThr (right_mem_Icc.mpr hv.le)).ne']

/-- Starting from the asynchronous stationary density `ρ_0^v = ρ^v_{AS}(·; Ī(t))`, the transport
density equals `ρ^v_{AS}(v; Ī(t))`. -/
theorem transportVoltageDensity_of_asynchronousDensity {F Ibar : ℝ → ℝ} {vReset vThr v t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) (_hv_mem : v ∈ Icc vReset vThr) :
    transportVoltageDensity F vReset vThr
      (asynchronousDensity F vReset vThr (Ibar t)) Ibar v t =
      asynchronousDensity F vReset vThr (Ibar t) v := by
  have hQ_mem := transportCharacteristic_mem_Icc (Ibar := Ibar) (v := v) (t := t) hv hF hex
  rw [transportVoltageDensity_def, ← mul_div_assoc, mul_comm (asynchronousDensity _ _ _ _ _),
    asynchronousFlux_eq_oscillationRate hex hQ_mem, asynchronousDensity_def]

/-- Starting from the asynchronous stationary density `ρ_0^v = ρ^v_{AS}(·; Ī(t))`, the transport
firing rate equals the instantaneous oscillation rate `Ω(Ī(t))`. -/
theorem transportFiringRate_of_asynchronousDensity {F Ibar : ℝ → ℝ} {vReset vThr t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) :
    transportFiringRate F vReset vThr
      (asynchronousDensity F vReset vThr (Ibar t)) Ibar t =
      oscillationRate F vReset vThr (Ibar t) := by
  have hv_mem := boundaryCharacteristic_mem_Icc (Ibar := Ibar) (t := t) hv hF hex
  rw [transportFiringRate_def, mul_comm, asynchronousFlux_eq_oscillationRate hex hv_mem]

private lemma hasDerivWithinAt_phaseTransform_endpoints {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    HasDerivWithinAt (phaseTransform F vReset vThr I)
        (oscillationRate F vReset vThr I / (F vReset + I)) (Icc vReset vThr) vReset ∧
      HasDerivWithinAt (phaseTransform F vReset vThr I)
        (oscillationRate F vReset vThr I / (F vThr + I)) (Icc vReset vThr) vThr := by
  have hcont : ContinuousOn (fun v' ↦ (F v' + I)⁻¹) (Icc vReset vThr) :=
    (hF.add continuousOn_const).inv₀ (fun w hw ↦ (hex w hw).ne')
  refine ⟨?_, ?_⟩
  · have hmem : Icc vReset vThr ∈ nhdsWithin vReset (Ioi vReset) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT hv) Ioc_subset_Icc_self
    have hd : HasDerivWithinAt (fun v' ↦ ∫ u in vReset..v', (F u + I)⁻¹)
        (F vReset + I)⁻¹ (Ici vReset) vReset :=
      integral_hasDerivWithinAt_right
        (IntervalIntegrable.refl (f := fun v' ↦ (F v' + I)⁻¹) (a := vReset) (μ := volume))
        ⟨Icc vReset vThr, hmem, hcont.aestronglyMeasurable measurableSet_Icc⟩
        ((hcont.continuousWithinAt (left_mem_Icc.mpr hv.le)).mono_of_mem_nhdsWithin hmem)
    convert (hd.mono Icc_subset_Ici_self).const_mul (oscillationRate F vReset vThr I) using 1
    · ext v'; simp [phaseTransform_def]
    · ring
  · have hmem : Icc vReset vThr ∈ nhdsWithin vThr (Iic vThr) :=
      Filter.mem_of_superset (Ioc_mem_nhdsLE hv) Ioc_subset_Icc_self
    have hd : HasDerivWithinAt (fun v' ↦ ∫ u in vReset..v', (F u + I)⁻¹)
        (F vThr + I)⁻¹ (Iic vThr) vThr :=
      integral_hasDerivWithinAt_right (hcont.intervalIntegrable_of_Icc hv.le)
        ⟨Icc vReset vThr, hmem, hcont.aestronglyMeasurable measurableSet_Icc⟩
        ((hcont.continuousWithinAt (right_mem_Icc.mpr hv.le)).mono_of_mem_nhdsWithin hmem)
    convert (hd.mono Icc_subset_Iic_self).const_mul (oscillationRate F vReset vThr I) using 1
    · ext v'; simp [phaseTransform_def]
    · ring

private lemma hasDerivWithinAt_invPhaseTransform_of_endpoint {F : ℝ → ℝ} {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hu : u ∈ Icc (0 : ℝ) 1)
    (hg_deriv : HasDerivWithinAt (phaseTransform F vReset vThr I)
      (oscillationRate F vReset vThr I / (F (invPhaseTransform F vReset vThr I u) + I))
      (Icc vReset vThr) (invPhaseTransform F vReset vThr I u)) :
    HasDerivWithinAt (invPhaseTransform F vReset vThr I)
      ((F (invPhaseTransform F vReset vThr I u) + I) / oscillationRate F vReset vThr I)
      (Icc (0 : ℝ) 1) u := by
  set Ω := oscillationRate F vReset vThr I
  set gInv := invPhaseTransform F vReset vThr I
  set f' := Ω / (F (gInv u) + I)
  have hf'_pos : 0 < f' :=
    div_pos (oscillationRate_pos hv hF hex) (hex _ (invPhaseTransform_mem_Icc hv hF hex hu))
  have hpos_v : ∀ y ∈ Icc (0 : ℝ) 1, y ≠ u → 0 < |gInv y - gInv u| := fun y hy hyu ↦
    abs_pos.mpr (sub_ne_zero.mpr fun h ↦
      hyu ((invPhaseTransform_strictMonoOn hv hF hex).injOn hy hu h))
  have ht : Filter.Tendsto gInv (nhdsWithin u (Icc (0 : ℝ) 1))
      (nhdsWithin (gInv u) (Icc vReset vThr)) := tendsto_nhdsWithin_iff.mpr
    ⟨(invPhaseTransform_continuousOn hv hF hex).continuousWithinAt hu,
      Filter.eventually_of_mem self_mem_nhdsWithin
        (fun y hy ↦ invPhaseTransform_mem_Icc hv hF hex hy)⟩
  have hf_lim : Filter.Tendsto
      (fun y ↦ |gInv y - gInv u|⁻¹ * |y - u - (gInv y - gInv u) * f'|)
      (nhdsWithin u (Icc (0 : ℝ) 1)) (nhds 0) := by
    refine ((hasDerivWithinAt_iff_tendsto.mp hg_deriv).comp ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
      phaseTransform_invPhaseTransform hv hF hex hy,
      phaseTransform_invPhaseTransform hv hF hex hu]
  have hlip : ∀ᶠ y in nhdsWithin u (Icc (0 : ℝ) 1), |gInv y - gInv u| ≤ 2 * f'⁻¹ * |y - u| := by
    filter_upwards [Metric.tendsto_nhds.mp hf_lim (f' / 2) (half_pos hf'_pos),
      self_mem_nhdsWithin] with y hy_lim hy
    by_cases hyu : y = u
    · simp [hyu]
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
        inv_mul_lt_iff₀ (hpos_v y hy hyu)] at hy_lim
      have h1 : |(gInv y - gInv u) * f'| - |y - u| ≤ |(gInv y - gInv u) * f' - (y - u)| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, abs_of_pos hf'_pos, mul_comm _ f',
        abs_sub_comm ((gInv y - gInv u) * f')] at h1
      have h2 : f' * |gInv y - gInv u| ≤ 2 * |y - u| := by linarith
      calc |gInv y - gInv u| = f'⁻¹ * (f' * |gInv y - gInv u|) := by
            rw [← mul_assoc, inv_mul_cancel₀ hf'_pos.ne', one_mul]
        _ ≤ f'⁻¹ * (2 * |y - u|) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hf'_pos.le)
        _ = 2 * f'⁻¹ * |y - u| := by ring
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf_lim (ε * f' ^ 2 / 2) (by positivity), hlip,
    self_mem_nhdsWithin] with y hy_lim hy_lip hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hy_lim ⊢
  by_cases hyu : y = u
  · simp [hyu, hε]
  · have hpos_u : 0 < |y - u| := abs_pos.mpr (sub_ne_zero.mpr hyu)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
      show (F (gInv u) + I) / Ω = f'⁻¹ by simp [f', inv_div]]
    have hid : |y - u|⁻¹ * |gInv y - gInv u - (y - u) * f'⁻¹| =
        f'⁻¹ * (|y - u|⁻¹ * |gInv y - gInv u|) *
          (|gInv y - gInv u|⁻¹ * |y - u - (gInv y - gInv u) * f'|) := by
      have heq : gInv y - gInv u - (y - u) * f'⁻¹ =
          -(f'⁻¹ * (y - u - (gInv y - gInv u) * f')) := by field_simp [hf'_pos.ne']; ring
      rw [heq, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hf'_pos)]
      field_simp [hpos_u.ne', (hpos_v y hy hyu).ne']
    rw [hid]
    have h1 : |y - u|⁻¹ * |gInv y - gInv u| ≤ 2 * f'⁻¹ := by rw [inv_mul_le_iff₀ hpos_u]; linarith
    calc f'⁻¹ * (|y - u|⁻¹ * |gInv y - gInv u|) *
          (|gInv y - gInv u|⁻¹ * |y - u - (gInv y - gInv u) * f'|)
        ≤ f'⁻¹ * (2 * f'⁻¹) *
            (|gInv y - gInv u|⁻¹ * |y - u - (gInv y - gInv u) * f'|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ < f'⁻¹ * (2 * f'⁻¹) * (ε * f' ^ 2 / 2) := mul_lt_mul_of_pos_left hy_lim (by positivity)
      _ = ε := by field_simp [hf'_pos.ne']

private lemma hasDerivAt_periodic_initPhaseDensity {F dF ρ₀v dρ₀v : ℝ → ℝ}
    {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (hF_deriv : ∀ w ∈ Icc vReset vThr, HasDerivAt F (dF w) w)
    (hρ_deriv : ∀ w ∈ Icc vReset vThr, HasDerivAt ρ₀v (dρ₀v w) w)
    (hbc : ρ₀v vThr * (F vThr + I) = ρ₀v vReset * (F vReset + I))
    (hbc_deriv :
      (dρ₀v vThr * (F vThr + I) + ρ₀v vThr * dF vThr) * (F vThr + I) =
        (dρ₀v vReset * (F vReset + I) + ρ₀v vReset * dF vReset) * (F vReset + I)) :
    ∀ x : ℝ, HasDerivAt (fun y ↦ initPhaseDensity F vReset vThr I ρ₀v (modOne y))
      (((dρ₀v (invPhaseTransform F vReset vThr I (modOne x)) *
          (F (invPhaseTransform F vReset vThr I (modOne x)) + I) +
        ρ₀v (invPhaseTransform F vReset vThr I (modOne x)) *
          dF (invPhaseTransform F vReset vThr I (modOne x))) *
        (F (invPhaseTransform F vReset vThr I (modOne x)) + I)) /
        oscillationRate F vReset vThr I ^ 2) x := by
  set Ω := oscillationRate F vReset vThr I
  set gInv := invPhaseTransform F vReset vThr I
  set J₀ : ℝ → ℝ := fun w ↦ ρ₀v w * (F w + I)
  set dJ₀ : ℝ → ℝ := fun w ↦ dρ₀v w * (F w + I) + ρ₀v w * dF w
  have hJ₀_deriv : ∀ w ∈ Icc vReset vThr, HasDerivAt J₀ (dJ₀ w) w := fun w hw ↦
    HasDerivAt.mul (hρ_deriv w hw) ((hF_deriv w hw).add_const I)
  obtain ⟨hg_left, hg_right⟩ := hasDerivWithinAt_phaseTransform_endpoints hv hF hex
  set ψ : ℝ → ℝ := fun y ↦ initPhaseDensity F vReset vThr I ρ₀v (modOne y)
  have hψ_eq : ∀ y, ψ y = J₀ (gInv (modOne y)) / Ω := fun y ↦ by
    simp [ψ, initPhaseDensity_def, J₀, gInv, Ω, mul_div_assoc]
  have hψ_zero : HasDerivAt ψ (dJ₀ (gInv 0) * (F (gInv 0) + I) / Ω ^ 2) 0 := by
    rw [hasDerivAt_iff_tendsto]
    nth_rw 1 [← nhdsWithin_univ, ← Ici_union_Iic (a := (0 : ℝ)), nhdsWithin_union]
    rw [Filter.tendsto_sup, ← hasDerivWithinAt_iff_tendsto, ← hasDerivWithinAt_iff_tendsto]
    refine ⟨?_, ?_⟩
    · have hev : ψ =ᶠ[nhdsWithin 0 (Ici 0)] fun u ↦ J₀ (gInv u) / Ω := by
        filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with u hu
        rw [hψ_eq, modOne_eq_self hu.1 hu.2]
      refine HasDerivWithinAt.congr_of_eventuallyEq ?_ hev (by simp [hψ_eq])
      have hg0 := ((hasDerivWithinAt_invPhaseTransform_of_endpoint hv hF hex
        (left_mem_Icc.mpr zero_le_one)
        (by simpa [gInv, invPhaseTransform_zero hv hF hex] using hg_left)).mono
        Ico_subset_Icc_self).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE zero_lt_one)
      convert ((hJ₀_deriv (gInv 0) (invPhaseTransform_mem_Icc hv hF hex
        (left_mem_Icc.mpr zero_le_one))).comp_hasDerivWithinAt 0 hg0).div_const Ω using 1
      · ext u; simp [div_eq_mul_inv]
      · simp [gInv, Ω]; ring
    · have h0_eq : ψ 0 = J₀ (gInv (0 + 1)) / Ω := by
        simp only [hψ_eq, modOne_zero, zero_add, gInv, invPhaseTransform_zero hv hF hex,
          invPhaseTransform_one hv hF hex, J₀, hbc]
      have hev : ψ =ᶠ[nhdsWithin 0 (Iic 0)] fun y ↦ J₀ (gInv (y + 1)) / Ω := by
        filter_upwards [Ioc_mem_nhdsLE (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1))] with y hy
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · exact h0_eq
        · have hmod : modOne y = y + 1 := by
            calc modOne y = modOne ((y + 1) - (1 : ℤ)) := by congr 1; norm_num
              _ = modOne (y + 1) := modOne_sub_int (y + 1) 1
              _ = y + 1 := modOne_eq_self (by linarith [hy.1]) (by linarith)
          rw [hψ_eq, hmod]
      refine HasDerivWithinAt.congr_of_eventuallyEq ?_ hev h0_eq
      have hg1 : HasDerivWithinAt gInv ((F (gInv 1) + I) / Ω) (Iic 1) (0 + 1) := by
        simpa only [zero_add] using
          ((hasDerivWithinAt_invPhaseTransform_of_endpoint hv hF hex
            (right_mem_Icc.mpr zero_le_one)
            (by simpa [gInv, invPhaseTransform_one hv hF hex] using hg_right)).mono
            Ioc_subset_Icc_self).mono_of_mem_nhdsWithin
            (Ioc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1))
      have hJ1 : HasDerivAt J₀ (dJ₀ (gInv 1)) ((gInv ∘ fun y : ℝ ↦ y + 1) 0) := by
        simpa only [Function.comp_apply, zero_add] using
          hJ₀_deriv (gInv 1) (invPhaseTransform_mem_Icc hv hF hex (right_mem_Icc.mpr zero_le_one))
      have hc := hJ1.comp_hasDerivWithinAt 0
        (hg1.comp 0 (((hasDerivAt_id (0 : ℝ)).add_const 1).hasDerivWithinAt (s := Iic (0 : ℝ)))
          (fun y hy ↦ by simp only [mem_Iic] at hy ⊢; linarith))
      convert hc.div_const Ω using 1
      · ext y; simp [div_eq_mul_inv]
      · simp only [gInv, Ω, invPhaseTransform_one hv hF hex, invPhaseTransform_zero hv hF hex]
        calc dJ₀ vReset * (F vReset + I) / Ω ^ 2 = (dJ₀ vThr * (F vThr + I)) / Ω ^ 2 := by
              rw [← hbc_deriv]
          _ = dJ₀ vThr * ((F vThr + I) / Ω * 1) / Ω := by ring
  intro x
  have hshift : HasDerivAt (fun y : ℝ ↦ y - (⌊x⌋ : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)
  by_cases hx0 : modOne x = 0
  · have hx_floor : (⌊x⌋ : ℝ) = x := by have h1 : modOne x = x - ⌊x⌋ := rfl; linarith
    have hψ_at : HasDerivAt ψ (dJ₀ (gInv 0) * (F (gInv 0) + I) / Ω ^ 2) (x - (⌊x⌋ : ℝ)) := by
      rwa [sub_eq_zero.mpr hx_floor.symm]
    have hcomp := hψ_at.comp (h := fun y : ℝ ↦ y - (⌊x⌋ : ℝ)) x hshift
    have hp : Function.Periodic ψ 1 := fun y ↦ by
      simp [ψ, show y + 1 = y + (1 : ℤ) by norm_num]
    rw [show (ψ ∘ fun y ↦ y - (⌊x⌋ : ℝ)) = ψ from funext fun y ↦ by
      calc ψ (y - (⌊x⌋ : ℝ)) = ψ ((y - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℝ) * 1) :=
            (hp.int_mul ⌊x⌋ (y - (⌊x⌋ : ℝ))).symm
        _ = ψ y := by congr 1; ring] at hcomp
    convert hcomp using 1
    simp only [hx0, dJ₀, gInv, Ω]; ring
  · have hx_sub : x - (⌊x⌋ : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (modOne_nonneg x) (Ne.symm hx0), modOne_lt_one x⟩
    have hev : ψ =ᶠ[nhds x] fun y ↦ J₀ (gInv (y - (⌊x⌋ : ℝ))) / Ω := by
      filter_upwards [(continuous_id.sub continuous_const).isOpen_preimage (Ioo 0 1) isOpen_Ioo
        |>.mem_nhds hx_sub] with y hy
      rw [mem_preimage, Pi.sub_apply, id_eq] at hy
      rw [hψ_eq]
      conv_lhs => rw [show y = (y - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℤ) by ring, modOne_add_int]
      rw [modOne_eq_self hy.1.le hy.2]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd := ((hJ₀_deriv (gInv (x - (⌊x⌋ : ℝ)))
      (invPhaseTransform_mem_Icc hv hF hex (Ioo_subset_Icc_self hx_sub))).comp x
      ((hasDerivAt_invPhaseTransform hv hF hex hx_sub).comp x hshift)).div_const Ω
    rw [show x - (⌊x⌋ : ℝ) = modOne x from rfl] at hd
    convert hd using 1
    · ext y; simp only [gInv, Function.comp_apply, div_eq_mul_inv]; rfl
    · simp only [dJ₀, Ω]; ring

/-- For constant input `Ī(t) ≡ I`, the pullback density `ρ^v(v, t)` solves the voltage-domain
continuity PDE `∂_t ρ^v(v, t) = -∂_v J^v(v, t)` on `(vReset, vThr) × ℝ`. -/
theorem transportVoltageDensity_solves_const_pde {F dF ρ₀v dρ₀v : ℝ → ℝ}
    {vReset vThr I v t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (hF_deriv : ∀ w ∈ Icc vReset vThr, HasDerivAt F (dF w) w)
    (hρ_deriv : ∀ w ∈ Icc vReset vThr, HasDerivAt ρ₀v (dρ₀v w) w)
    (hbc : ρ₀v vThr * (F vThr + I) = ρ₀v vReset * (F vReset + I))
    (hbc_deriv :
      (dρ₀v vThr * (F vThr + I) + ρ₀v vThr * dF vThr) * (F vThr + I) =
        (dρ₀v vReset * (F vReset + I) + ρ₀v vReset * dF vReset) * (F vReset + I))
    (hv_int : v ∈ Ioo vReset vThr) :
    HasDerivAt (fun t' ↦ transportVoltageDensity F vReset vThr ρ₀v (fun _ ↦ I) v t')
      (-deriv (fun v' ↦ transportVoltageFlux F vReset vThr ρ₀v (fun _ ↦ I) v' t) v) t := by
  set Ω := oscillationRate F vReset vThr I
  set g := phaseTransform F vReset vThr I
  set ψ : ℝ → ℝ := fun y ↦ initPhaseDensity F vReset vThr I ρ₀v (modOne y)
  set ρv := transportVoltageDensity F vReset vThr ρ₀v (fun _ ↦ I)
  set Jv := transportVoltageFlux F vReset vThr ρ₀v (fun _ ↦ I)
  have hΩ_ne : Ω ≠ 0 := (oscillationRate_pos hv hF hex).ne'
  have hcum : ∀ s, cumulativePhase (fun _ ↦ Ω) s = Ω * s := fun s ↦ by
    simp [cumulativePhase_def, mul_comm]
  have hρ_eq : ∀ v' s, ρv v' s = ψ (g v' - Ω * s) * (Ω / (F v' + I)) := fun v' s ↦ by
    simp only [ρv, transportVoltageDensity_def, transportCharacteristic_def, ψ,
      initPhaseDensity_def, g, Ω, hcum]
    rw [mul_assoc, div_mul_div_cancel₀ hΩ_ne]
  have hJ_eq : ∀ v' ∈ Ioo vReset vThr, Jv v' t = Ω * ψ (g v' - Ω * t) := fun v' hv' ↦ by
    rw [show Jv v' t = (F v' + I) * ρv v' t from rfl, hρ_eq, ← mul_assoc, mul_comm (F v' + I),
      mul_assoc, mul_div_cancel₀ _ (hex v' (Ioo_subset_Icc_self hv')).ne', mul_comm]
  have hψ_at := hasDerivAt_periodic_initPhaseDensity hv hF hex hF_deriv hρ_deriv hbc hbc_deriv
    (g v - Ω * t)
  set Dψ := (((dρ₀v (invPhaseTransform F vReset vThr I (modOne (g v - Ω * t))) *
      (F (invPhaseTransform F vReset vThr I (modOne (g v - Ω * t))) + I) +
    ρ₀v (invPhaseTransform F vReset vThr I (modOne (g v - Ω * t))) *
      dF (invPhaseTransform F vReset vThr I (modOne (g v - Ω * t)))) *
    (F (invPhaseTransform F vReset vThr I (modOne (g v - Ω * t))) + I)) / Ω ^ 2)
  have h_dt : HasDerivAt (fun t' ↦ ρv v t') ((Dψ * (-Ω)) * (Ω / (F v + I))) t := by
    rw [show (fun t' ↦ ρv v t') = fun t' ↦ ψ (g v - Ω * t') * (Ω / (F v + I)) from
      funext (hρ_eq v)]
    exact (hψ_at.comp t (by simpa using ((hasDerivAt_id t).const_mul Ω).const_sub (g v))).mul_const
      (Ω / (F v + I))
  have h_dv : HasDerivAt (fun v' ↦ Jv v' t) (Ω * (Dψ * (Ω / (F v + I)))) v := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv_int) hJ_eq)
    exact (hψ_at.comp v ((hasDerivAt_phaseTransform hv hF hex hv_int).sub_const
      (Ω * t))).const_mul Ω
  rw [h_dv.deriv]
  rwa [show -((Ω * (Dψ * (Ω / (F v + I))))) = (Dψ * (-Ω)) * (Ω / (F v + I)) by ring]

private lemma integral_comp_phaseTransform {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (h : ℝ → ℝ) :
    (∫ v in vReset..vThr, h (phaseTransform F vReset vThr I v) *
        (oscillationRate F vReset vThr I / (F v + I))) =
      ∫ u in (0 : ℝ)..1, h u := by
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := vReset) (b := vThr) (f := phaseTransform F vReset vThr I)
    (f' := fun v ↦ oscillationRate F vReset vThr I / (F v + I)) (g := h)
    (by rw [uIcc_of_le hv.le]; exact phaseTransform_continuousOn hv.le hF hex)
    (by rw [min_eq_left hv.le, max_eq_right hv.le]
        exact fun _ hv_int ↦ hasDerivAt_phaseTransform hv hF hex hv_int)
    (by rw [min_eq_left hv.le, max_eq_right hv.le]
        exact fun v hv_int ↦
          div_nonneg (oscillationRate_pos hv hF hex).le (hex v (Ioo_subset_Icc_self hv_int)).le)
  simpa [phaseTransform_left, phaseTransform_right hv hF hex] using hcov

/-- Total probability mass of the initial phase density on `[0, 1]` equals the total voltage
density mass on `[vReset, vThr]`. -/
theorem integral_initPhaseDensity {F ρ₀v : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    (∫ u in (0 : ℝ)..1, initPhaseDensity F vReset vThr I ρ₀v u) =
      ∫ v in vReset..vThr, ρ₀v v := by
  rw [← integral_comp_phaseTransform hv hF hex]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ v ∂volume, v ≠ vThr by rw [ae_iff]; simp] with v _ hv_ioc
  rw [uIoc_of_le hv.le] at hv_ioc
  have hv_mem : v ∈ Icc vReset vThr := Ioc_subset_Icc_self hv_ioc
  simp only [initPhaseDensity_def, invPhaseTransform_phaseTransform hv hF hex hv_mem]
  rw [mul_assoc, div_mul_div_cancel₀ (oscillationRate_pos hv hF hex).ne',
    div_self (hex v hv_mem).ne', mul_one]

/-- Conservation of total probability mass
`∫_{vReset}^{vThr} ρ^v(v, t) dv = ∫_{vReset}^{vThr} ρ_0^v(v) dv` for time-varying `Ī(t)` in the
excitation-driven regime. -/
theorem integral_transportVoltageDensity {F ρ₀v Ibar : ℝ → ℝ} {vReset vThr t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr (Ibar t)) :
    (∫ v in vReset..vThr, transportVoltageDensity F vReset vThr ρ₀v Ibar v t) =
      ∫ v in vReset..vThr, ρ₀v v := by
  set I_t := Ibar t
  set Φ := cumulativePhase (fun t' ↦ oscillationRate F vReset vThr (Ibar t')) t
  set ρ₀u := initPhaseDensity F vReset vThr I_t ρ₀v
  have h1 : (∫ v in vReset..vThr, transportVoltageDensity F vReset vThr ρ₀v Ibar v t) =
      ∫ u in (0 : ℝ)..1, ρ₀u (modOne (u - Φ)) := by
    rw [← integral_comp_phaseTransform hv hF hex (fun u ↦ ρ₀u (modOne (u - Φ)))]
    refine intervalIntegral.integral_congr (fun v _ ↦ ?_)
    simp only [transportVoltageDensity_def, transportCharacteristic_def, ρ₀u,
      initPhaseDensity_def, I_t, Φ]
    rw [mul_assoc, div_mul_div_cancel₀ (oscillationRate_pos hv hF hex).ne']
  have h2 : (∫ u in (0 : ℝ)..1, ρ₀u (modOne (u - Φ))) = ∫ u in (0 : ℝ)..1, ρ₀u u := by
    have hshift := integral_transportPhaseDensity (ρ₀u := fun x ↦ ρ₀u (modOne x))
      (Ωfn := fun _ ↦ Φ) (fun x ↦ by simp [show x + 1 = x + (1 : ℤ) by norm_num]) 1
    simp only [transportPhaseDensity_def, cumulativePhase_def, intervalIntegral.integral_const,
      sub_zero, one_smul, modOne_eq_self (modOne_nonneg _) (modOne_lt_one _)] at hshift
    rw [hshift]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ u ∂volume, u ≠ (1 : ℝ) by rw [ae_iff]; simp] with u hu_ne hu_ioc
    rw [uIoc_of_le zero_le_one] at hu_ioc
    rw [modOne_eq_self hu_ioc.1.le (lt_of_le_of_ne hu_ioc.2 hu_ne)]
  rw [h1, h2]
  exact integral_initPhaseDensity hv hF hex

end

end Papers.arxiv_2605_14319
