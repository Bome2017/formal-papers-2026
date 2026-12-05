module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramírez-González J. H., Prates Machado
   Fabio, "The Frog Model on $\mathbb Z$ with Random Discrete Weibull Lifetimes and Biased
   Nearest-Neighbour Random Walks", arXiv:2606.11068, https://arxiv.org/abs/2606.11068. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased
Nearest-Neighbour Random Walks.
Authors: J. H. Ramírez-González and Fabio Prates Machado.
Copyright © 2026 J. H. Ramírez-González and Fabio Prates Machado (arXiv:2606.11068,
2026-06-09, https://arxiv.org/abs/2606.11068).
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: The source material is provided "as is" without warranties (see
Section 5 of the CC BY 4.0 license).
Modifications / adaptation notice: These Lean 4 modules and accompanying documentation are an
AI-generated formalization adapted from the source preprint.
Non-endorsement: Neither the authors nor the licensors endorse this formalization.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Papers.arxiv_2606_11068.FrogCriterion
public import Papers.arxiv_2606_11068.TransferDisplacement

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Off-Critical Phase Transition and Critical Regime for the Biased Weibull Frog Model

This module proves the main off-critical phase transition (`thm:drift-weibull-frog`) at
$\beta_c = 1 / \gamma$ and the critical-regime $\beta = 1 / \gamma$ criterion
(`cor:critical-drift-weibull`), together with non-vacuity checks on Beta right-edge densities and
deterministic initial particle configurations.

## Main declarations

- `Papers.«arxiv-2606.11068».frogDiesOut_ae_of_beta_gt`: off-critical extinction when
  $\beta > 1 / \gamma$ and $\mathbb{E}[\eta] < \infty$.
- `Papers.«arxiv-2606.11068».frogSurvivesRight_pos_of_beta_lt`,
  `Papers.«arxiv-2606.11068».frogSurvivesLeft_pos_of_beta_lt`,
  `Papers.«arxiv-2606.11068».frogSurvives_pos_of_beta_lt`: off-critical survival with positive
  probability in the direction of the drift when $\beta < 1 / \gamma$ and
  $\mathbb{P}(\eta = 0) < 1$.
- `Papers.«arxiv-2606.11068».frogDiesOut_ae_of_critical_limsup_lt`,
  `Papers.«arxiv-2606.11068».frogSurvivesRight_pos_of_critical_liminf_gt`,
  `Papers.«arxiv-2606.11068».frogSurvivesLeft_pos_of_critical_liminf_gt`,
  `Papers.«arxiv-2606.11068».frogSurvives_pos_of_critical_liminf_gt`: critical-regime
  $\beta = 1 / \gamma$ extinction and directional survival in $\mathbb{R}_{\ge 0}^\infty$
  (handling potentially unbounded $L$ and $\mathbb{E}[\eta] = \infty$).
- `Papers.«arxiv-2606.11068».frogDiesOut_ae_of_critical_limsup_lt_real`,
  `Papers.«arxiv-2606.11068».frogSurvivesRight_pos_of_critical_liminf_gt_real`,
  `Papers.«arxiv-2606.11068».frogSurvivesLeft_pos_of_critical_liminf_gt_real`,
  `Papers.«arxiv-2606.11068».frogSurvives_pos_of_critical_liminf_gt_real`: $\mathbb{R}$-valued
  critical-regime corollaries.
- `Papers.«arxiv-2606.11068».betaEdgeDensity`,
  `Papers.«arxiv-2606.11068».betaEdgeDensity_integral_eq_one`,
  `Papers.«arxiv-2606.11068».frogDiesOut_ae_betaEdge_example`,
  `Papers.«arxiv-2606.11068».frogSurvivesRight_pos_betaEdge_example`,
  `Papers.«arxiv-2606.11068».frogDiesOut_ae_critical_betaEdge_example`,
  `Papers.«arxiv-2606.11068».frogSurvivesRight_pos_critical_betaEdge_example`: concrete
  non-vacuity examples across subcritical, supercritical, and critical regimes.

## Source correspondence

Corresponds to Theorem `\ref{thm:drift-weibull-frog}` and Corollary
`\ref{cor:critical-drift-weibull}` in Section `\ref{sec:drift}` of `drift_frog.tex`
(`arXiv:2606.11068`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11068

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

/-! ### 1. Asymptotic Transfer Helpers -/

private lemma isEquivalent_tendsto_zero {u v : ℕ → ℝ} (huv : u ~[atTop] v)
    (hv : Tendsto v atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := huv.exists_eq_mul
  simpa only [one_mul] using (hφ_lim.mul hv).congr' hφ_eq.symm

private lemma isEquivalent_tendsto_atTop {u v : ℕ → ℝ} (huv : u ~[atTop] v)
    (hv_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ v n) (hv : Tendsto v atTop atTop) :
    Tendsto u atTop atTop := by
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := huv.exists_eq_mul
  have hφ_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ φ n :=
    hφ_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have h_half : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * v n) atTop atTop :=
    hv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_atTop_mono' atTop ?_ h_half
  filter_upwards [hφ_eq, hφ_ge, hv_nonneg] with n hn hφn hvn
  rw [hn]
  exact mul_le_mul_of_nonneg_right hφn hvn

private lemma mul_probDisp_isEquivalent_mul_rpow {p : ℕ → ℝ} {L : ℝ → ℝ} {C β γ : ℝ}
    (h_eq : p ~[atTop] fun n : ℕ ↦ C * (n : ℝ) ^ (-γ * β) * L ((n : ℝ) ^ γ)) :
    (fun n : ℕ ↦ (n : ℝ) * p n) ~[atTop]
      fun n : ℕ ↦ C * ((n : ℝ) ^ (1 - γ * β) * L ((n : ℝ) ^ γ)) := by
  have h_mul := (Asymptotics.IsEquivalent.refl (l := atTop) (u := fun n : ℕ ↦ (n : ℝ))).mul h_eq
  refine h_mul.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [Pi.mul_apply]
  calc (n : ℝ) * (C * (n : ℝ) ^ (-γ * β) * L ((n : ℝ) ^ γ))
      = C * (((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-γ * β)) * L ((n : ℝ) ^ γ)) := by
        rw [Real.rpow_one]
        ring
    _ = C * ((n : ℝ) ^ (1 - γ * β) * L ((n : ℝ) ^ γ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        rw [sub_eq_add_neg, neg_mul]

private lemma mul_probDisp_isEquivalent_critical {p : ℕ → ℝ} {L : ℝ → ℝ} {C β γ : ℝ}
    (hγ : 0 < γ) (hβ : β = 1 / γ)
    (h_eq : p ~[atTop] fun n : ℕ ↦ C * (n : ℝ) ^ (-γ * β) * L ((n : ℝ) ^ γ)) :
    (fun n : ℕ ↦ (n : ℝ) * p n) ~[atTop] fun n : ℕ ↦ C * L ((n : ℝ) ^ γ) := by
  have h_step := mul_probDisp_isEquivalent_mul_rpow h_eq
  have hγβ : γ * β = 1 := by
    rw [hβ]
    exact mul_one_div_cancel hγ.ne'
  refine h_step.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hγβ, sub_self, Real.rpow_zero, one_mul]

private lemma tendsto_natCast_rpow_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop

/-! ### 2. Off-Critical Phase Transition (`thm:drift-weibull-frog`) -/

/-- Off-critical extinction: under the right-edge density assumption with $\beta > 1/\gamma$,
biased nearest-neighbour walks ($0 \le r \le 1$, $r \ne 1/2$), and $\mathbb{E}[\eta] < \infty$, the
frog model dies out almost surely. -/
theorem frogDiesOut_ae_of_beta_gt {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_fin : expectedEta μ_η < ⊤)
    (hβ_gt : 1 / γ < β) :
    frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogDiesOut γ ω} = 1 := by
  have hβ : 0 < β := (one_div_pos.mpr hγ).trans hβ_gt
  have h_disp := probDispStar_isEquivalent hβ hγ hr0 hr1 hr_ne hf_nn hf_int hL hf_edge
  have h_mul := mul_probDisp_isEquivalent_mul_rpow h_disp
  have h1γβ : 1 < γ * β := (div_lt_iff₀' hγ).mp hβ_gt
  let ρ : ℝ := (γ * β - 1) / γ
  have hρ_pos : 0 < ρ := div_pos (by linarith) hγ
  have h_tail_zero :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - γ * β) * L ((n : ℝ) ^ γ)) atTop (𝓝 0) := by
    have h_edge_lim := (tendsto_rpow_neg_mul_nhds_zero_of_edge hρ_pos hf_int hL hf_edge).comp
      (tendsto_natCast_rpow_atTop hγ)
    refine h_edge_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 2
    dsimp only [ρ]
    field_simp [hγ.ne']
    ring
  have h_real_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * (probDispStar f_π γ r n).toReal)
      atTop (𝓝 0) := by
    refine isEquivalent_tendsto_zero h_mul ?_
    simpa only [mul_zero] using h_tail_zero.const_mul (Real.Gamma β * |2 * r - 1| ^ (γ * β))
  have h_enn_zero :
      Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispStar f_π γ r n) atTop (𝓝 0) := by
    have h_ofReal := ENNReal.tendsto_ofReal h_real_zero
    rw [ENNReal.ofReal_zero] at h_ofReal
    refine h_ofReal.congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (probDispStar_ne_top hf_nn hf_int hr0 hr1 n)]
  have h_limsup :
      Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispStar f_π γ r n) Filter.atTop = 0 :=
    h_enn_zero.limsup_eq
  have h_inv_pos : 0 < (2 * expectedEta μ_η)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by norm_num) hη_fin.ne)
  exact frogDiesOut_ae_of_limsup_dispStar_lt hf_nn hf_int hγ hr0 hr1 hη_fin (h_limsup ▸ h_inv_pos)

private lemma liminf_top_of_beta_lt {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {C β γ : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hC : 0 < C) (hβ_lt : β < 1 / γ)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1)
    {p : ℕ → ℝ≥0∞} (hp_ne_top : ∀ n : ℕ, p n ≠ ⊤)
    (hp_eq : (fun n : ℕ ↦ (p n).toReal) ~[atTop]
      fun n : ℕ ↦ C * (n : ℝ) ^ (-γ * β) * L ((n : ℝ) ^ γ)) :
    (expectedEta μ_η)⁻¹ < Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * p n) Filter.atTop := by
  have hγβ_lt : γ * β < 1 := (lt_div_iff₀' hγ).mp hβ_lt
  let ρ : ℝ := (1 - γ * β) / γ
  have hρ_pos : 0 < ρ := div_pos (by linarith) hγ
  have h_tail_top :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - γ * β) * L ((n : ℝ) ^ γ)) atTop atTop := by
    have h_edge_top := (tendsto_rpow_mul_atTop_of_edge hρ_pos hf_int hL hf_edge).comp
      (tendsto_natCast_rpow_atTop hγ)
    refine h_edge_top.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 2
    dsimp only [ρ]
    field_simp [hγ.ne']
  have h_nn : ∀ᶠ n : ℕ in atTop,
      0 ≤ C * ((n : ℝ) ^ (1 - γ * β) * L ((n : ℝ) ^ γ)) := by
    have hL_pos := (tendsto_natCast_rpow_atTop hγ).eventually hL.eventually_pos
    filter_upwards [hL_pos] with n hLn
    exact mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hLn.le)
  have h_real_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n).toReal) atTop atTop :=
    isEquivalent_tendsto_atTop (mul_probDisp_isEquivalent_mul_rpow hp_eq) h_nn
      (h_tail_top.const_mul_atTop hC)
  have h_enn_top : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * p n) atTop (𝓝 ⊤) := by
    refine (ENNReal.tendsto_ofReal_atTop.comp h_real_top).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (hp_ne_top n)]
  rw [h_enn_top.liminf_eq]
  exact ENNReal.inv_lt_top.mpr (expectedEta_pos_of_singleton_zero_lt_one hη_pos)

/-- Off-critical survival to the right: under the right-edge survival density assumption with
$0 < \beta < 1/\gamma$, rightward drift ($1/2 < r \le 1$), and $\mathbb{P}(\eta = 0) < 1$,
the frog model survives rightward with positive probability. -/
theorem frogSurvivesRight_pos_of_beta_lt {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hβ : 0 < β) (hγ : 0 < γ) (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1)
    (hβ_lt : β < 1 / γ) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesRight γ ω} := by
  have hr0 : 0 ≤ r := by linarith
  have hC : 0 < Real.Gamma β * (2 * r - 1) ^ (γ * β) :=
    mul_pos (Real.Gamma_pos_of_pos hβ) (Real.rpow_pos_of_pos (by linarith) _)
  have h_disp := probDispRight_isEquivalent hβ hγ hr_gt hr1 hf_nn hf_int hL hf_edge
  have h_lim := liminf_top_of_beta_lt hγ hC hβ_lt hf_int hL hf_edge hη_pos
    (probDispRight_ne_top hf_nn hf_int hr0 hr1) h_disp
  exact frogSurvivesRight_pos_of_liminf_dispRight_gt hf_nn hf_int hγ hr0 hr1 hη_pos h_lim

/-- Off-critical survival to the left: under the right-edge survival density assumption with
$0 < \beta < 1/\gamma$, leftward drift ($0 \le r < 1/2$), and $\mathbb{P}(\eta = 0) < 1$,
the frog model survives leftward with positive probability. -/
theorem frogSurvivesLeft_pos_of_beta_lt {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hβ : 0 < β) (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr_lt : r < 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1)
    (hβ_lt : β < 1 / γ) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesLeft γ ω} := by
  have hr1 : r ≤ 1 := by linarith
  have hC : 0 < Real.Gamma β * (1 - 2 * r) ^ (γ * β) :=
    mul_pos (Real.Gamma_pos_of_pos hβ) (Real.rpow_pos_of_pos (by linarith) _)
  have h_disp := probDispLeft_isEquivalent hβ hγ hr0 hr_lt hf_nn hf_int hL hf_edge
  have h_lim := liminf_top_of_beta_lt hγ hC hβ_lt hf_int hL hf_edge hη_pos
    (probDispLeft_ne_top hf_nn hf_int hr0 hr1) h_disp
  exact frogSurvivesLeft_pos_of_liminf_dispLeft_gt hf_nn hf_int hγ hr0 hr1 hη_pos h_lim

/-- Off-critical overall survival: under the right-edge survival density assumption with
$0 < \beta < 1/\gamma$, biased walks ($0 \le r \le 1$, $r \ne 1/2$), and
$\mathbb{P}(\eta = 0) < 1$, the frog model survives with positive probability. -/
theorem frogSurvives_pos_of_beta_lt {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hβ : 0 < β) (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1)
    (hβ_lt : β < 1 / γ) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvives γ ω} := by
  rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
  · refine (frogSurvivesLeft_pos_of_beta_lt hβ hγ hr0 hr_lt hf_nn hf_int hL hf_edge hη_pos
      hβ_lt).trans_le (measure_mono_ae ?_)
    filter_upwards [ae_step_frogMeasure (μ_η := μ_η) hf_nn hf_int hr0 hr1] with ω hstep hL_surv
    exact hL_surv.frogSurvives hstep
  · refine (frogSurvivesRight_pos_of_beta_lt hβ hγ hr_gt hr1 hf_nn hf_int hL hf_edge hη_pos
      hβ_lt).trans_le (measure_mono_ae ?_)
    filter_upwards [ae_step_frogMeasure (μ_η := μ_η) hf_nn hf_int hr0 hr1] with ω hstep hR_surv
    exact hR_surv.frogSurvives hstep

/-! ### 3. Critical Regime $\beta = 1 / \gamma$ (`cor:critical-drift-weibull`) -/

private lemma limsup_mul_disp_lt_of_critical {c : ℝ} (hc : 0 < c) {L_γ : ℕ → ℝ}
    (hL_pos : ∀ᶠ n : ℕ in atTop, 0 < L_γ n) {u : ℕ → ℝ≥0∞} (hu_ne_top : ∀ n : ℕ, u n ≠ ⊤)
    (hu_eq : (fun n : ℕ ↦ (u n).toReal) ~[atTop] fun n : ℕ ↦ c * L_γ n) {A : ℝ≥0∞}
    (hlim : ENNReal.ofReal c * Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (L_γ n)) Filter.atTop <
      A) :
    Filter.limsup u Filter.atTop < A := by
  let S : ℝ≥0∞ :=
    ENNReal.ofReal c * Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (L_γ n)) Filter.atTop
  have hS_ne_top : S ≠ ⊤ := (hlim.trans_le le_top).ne
  have h_tend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) * S) (𝓝 (0 : ℝ)) (𝓝 S) := by
    have hadd : Continuous fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) :=
      ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
      simpa only [add_zero, ENNReal.ofReal_one] using (hadd.continuousAt (x := (0 : ℝ))).tendsto
    simpa only [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hS_ne_top)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (h_tend.eventually (Iio_mem_nhds hlim))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
    dsimp only [ε]
    linarith
  have hS_eps_lt : ENNReal.ofReal (1 + ε) * S < A := hδ hε_ball
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := hu_eq.exists_eq_mul
  have h_ev_le : ∀ᶠ n : ℕ in atTop,
      u n ≤ (ENNReal.ofReal (1 + ε) * ENNReal.ofReal c) * ENNReal.ofReal (L_γ n) := by
    filter_upwards [hφ_eq, hφ_lim.eventually (gt_mem_nhds (by linarith : 1 < 1 + ε)),
      hL_pos] with n hn hφn hLn
    rw [← ENNReal.ofReal_toReal (hu_ne_top n), hn]
    have hmul_le : φ n * (c * L_γ n) ≤ (1 + ε) * c * L_γ n := by
      have h1 : φ n * (c * L_γ n) ≤ (1 + ε) * (c * L_γ n) :=
        mul_le_mul_of_nonneg_right hφn.le (mul_nonneg hc.le hLn.le)
      linarith
    calc ENNReal.ofReal (φ n * (c * L_γ n))
        ≤ ENNReal.ofReal ((1 + ε) * c * L_γ n) := ENNReal.ofReal_le_ofReal hmul_le
      _ = (ENNReal.ofReal (1 + ε) * ENNReal.ofReal c) * ENNReal.ofReal (L_γ n) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) hc.le),
          ENNReal.ofReal_mul (by positivity)]
  have h_limsup_le :
      Filter.limsup u Filter.atTop ≤
        Filter.limsup
          (fun n : ℕ ↦ (ENNReal.ofReal (1 + ε) * ENNReal.ofReal c) * ENNReal.ofReal (L_γ n))
          Filter.atTop :=
    Filter.limsup_le_limsup h_ev_le
  rw [ENNReal.limsup_const_mul_of_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_assoc] at h_limsup_le
  exact h_limsup_le.trans_lt hS_eps_lt

private lemma lt_liminf_mul_disp_of_critical {c : ℝ} (hc : 0 < c) {L_γ : ℕ → ℝ}
    (hL_pos : ∀ᶠ n : ℕ in atTop, 0 < L_γ n) {u : ℕ → ℝ≥0∞} (hu_ne_top : ∀ n : ℕ, u n ≠ ⊤)
    (hu_eq : (fun n : ℕ ↦ (u n).toReal) ~[atTop] fun n : ℕ ↦ c * L_γ n) {A : ℝ≥0∞}
    (hlim : A <
      ENNReal.ofReal c * Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (L_γ n)) Filter.atTop) :
    A < Filter.liminf u Filter.atTop := by
  let I : ℝ≥0∞ :=
    ENNReal.ofReal c * Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (L_γ n)) Filter.atTop
  have h_exists_eps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ A < ENNReal.ofReal (1 - ε) * I := by
    by_cases hI : I = ⊤
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      have h_top : ENNReal.ofReal (1 - 1 / 2) * I = ⊤ := by
        rw [hI, ENNReal.mul_top]
        exact ENNReal.ofReal_pos.mpr (by norm_num) |>.ne'
      rw [h_top]
      exact hlim.trans_eq hI
    · have h_tend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 - ε) * I) (𝓝 (0 : ℝ)) (𝓝 I) := by
        have hsub : Continuous fun ε : ℝ ↦ ENNReal.ofReal (1 - ε) :=
          ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
        have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 - ε)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
          simpa only [sub_zero, ENNReal.ofReal_one] using
            (hsub.continuousAt (x := (0 : ℝ))).tendsto
        simpa only [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hI)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (h_tend.eventually (Ioi_mem_nhds hlim))
      let ε : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
      have hε_lt1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      exact ⟨ε, hε_pos, hε_lt1, hδ hε_ball⟩
  obtain ⟨ε, hε_pos, hε_lt1, hI_eps_gt⟩ := h_exists_eps
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := hu_eq.exists_eq_mul
  have h_ev_ge : ∀ᶠ n : ℕ in atTop,
      (ENNReal.ofReal (1 - ε) * ENNReal.ofReal c) * ENNReal.ofReal (L_γ n) ≤ u n := by
    filter_upwards [hφ_eq, hφ_lim.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)),
      hL_pos] with n hn hφn hLn
    rw [← ENNReal.ofReal_toReal (hu_ne_top n), hn]
    have hmul_le : (1 - ε) * c * L_γ n ≤ φ n * (c * L_γ n) := by
      have h1 : (1 - ε) * (c * L_γ n) ≤ φ n * (c * L_γ n) :=
        mul_le_mul_of_nonneg_right hφn.le (mul_nonneg hc.le hLn.le)
      linarith
    calc (ENNReal.ofReal (1 - ε) * ENNReal.ofReal c) * ENNReal.ofReal (L_γ n)
        = ENNReal.ofReal ((1 - ε) * c * L_γ n) := by
          rw [← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_mul (mul_nonneg (by linarith) hc.le)]
      _ ≤ ENNReal.ofReal (φ n * (c * L_γ n)) := ENNReal.ofReal_le_ofReal hmul_le
  have h_le_liminf := Filter.liminf_le_liminf h_ev_ge
  rw [ENNReal.liminf_const_mul_of_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_assoc] at h_le_liminf
  exact hI_eps_gt.trans_le h_le_liminf

private lemma mul_probDisp_toReal_isEquivalent_critical {p : ℕ → ℝ≥0∞} {L : ℝ → ℝ}
    {v β γ : ℝ} (hγ : 0 < γ) (hβ_eq : β = 1 / γ)
    (h_eq : (fun n : ℕ ↦ (p n).toReal) ~[atTop]
      fun n : ℕ ↦ Real.Gamma β * v ^ (γ * β) * (n : ℝ) ^ (-γ * β) * L ((n : ℝ) ^ γ)) :
    (fun n : ℕ ↦ ((n : ℝ≥0∞) * p n).toReal) ~[atTop]
      fun n : ℕ ↦ (Real.Gamma (1 / γ) * v) * L ((n : ℝ) ^ γ) := by
  have h_mul := mul_probDisp_isEquivalent_critical hγ hβ_eq h_eq
  have hγβ : γ * β = 1 := hβ_eq ▸ mul_one_div_cancel hγ.ne'
  refine (h_mul.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  · rw [← hβ_eq, hγβ, Real.rpow_one]

/-- Critical-regime extinction ($\mathbb{R}_{\ge 0}^\infty$ form): when $\beta = 1 / \gamma$,
$\mathbb{E}[\eta] < \infty$, and
$\Gamma(1/\gamma) |2r - 1| \limsup_{n \to \infty} L(n^\gamma) < (2 \mathbb{E}[\eta])^{-1}$
in $\mathbb{R}_{\ge 0}^\infty$, the frog model dies out almost surely. -/
theorem frogDiesOut_ae_of_critical_limsup_lt {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_fin : expectedEta μ_η < ⊤)
    (hlim :
      ENNReal.ofReal (Real.Gamma (1 / γ) * |2 * r - 1|) *
          Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (L ((n : ℝ) ^ γ))) Filter.atTop <
        (2 * expectedEta μ_η)⁻¹) :
    frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogDiesOut γ ω} = 1 := by
  have hβ : 0 < β := hβ_eq ▸ one_div_pos.mpr hγ
  have h_disp := probDispStar_isEquivalent hβ hγ hr0 hr1 hr_ne hf_nn hf_int hL hf_edge
  have h_mul' := mul_probDisp_toReal_isEquivalent_critical hγ hβ_eq h_disp
  have hc : 0 < Real.Gamma (1 / γ) * |2 * r - 1| :=
    mul_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hγ))
      (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hr_ne (by linarith)))
  have hL_pos := (tendsto_natCast_rpow_atTop hγ).eventually hL.eventually_pos
  have hu_ne_top : ∀ n : ℕ, (n : ℝ≥0∞) * probDispStar f_π γ r n ≠ ⊤ := fun n ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (probDispStar_ne_top hf_nn hf_int hr0 hr1 n)
  exact frogDiesOut_ae_of_limsup_dispStar_lt hf_nn hf_int hγ hr0 hr1 hη_fin
    (limsup_mul_disp_lt_of_critical hc hL_pos hu_ne_top h_mul' hlim)

/-- Critical-regime survival to the right ($\mathbb{R}_{\ge 0}^\infty$ form): when
$\beta = 1 / \gamma$, $1/2 < r \le 1$, $\mathbb{P}(\eta = 0) < 1$, and
$(\mathbb{E}[\eta])^{-1} < \Gamma(1/\gamma) (2r - 1) \liminf_{n \to \infty} L(n^\gamma)$
in $\mathbb{R}_{\ge 0}^\infty$ (with $\infty^{-1} = 0$), the frog model survives rightward with
positive probability. -/
theorem frogSurvivesRight_pos_of_critical_liminf_gt
    {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1)
    (hlim :
      (expectedEta μ_η)⁻¹ <
        ENNReal.ofReal (Real.Gamma (1 / γ) * |2 * r - 1|) *
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (L ((n : ℝ) ^ γ))) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesRight γ ω} := by
  have hr0 : 0 ≤ r := by linarith
  have hβ : 0 < β := hβ_eq ▸ one_div_pos.mpr hγ
  have h_disp := probDispRight_isEquivalent hβ hγ hr_gt hr1 hf_nn hf_int hL hf_edge
  have habs : 2 * r - 1 = |2 * r - 1| := (abs_of_pos (by linarith)).symm
  have h_mul' := (mul_probDisp_toReal_isEquivalent_critical hγ hβ_eq h_disp).congr_right
    (Eventually.of_forall fun n ↦ by rw [habs])
  have hc : 0 < Real.Gamma (1 / γ) * |2 * r - 1| :=
    mul_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hγ)) (abs_pos.mpr (by linarith))
  have hL_pos := (tendsto_natCast_rpow_atTop hγ).eventually hL.eventually_pos
  have hu_ne_top : ∀ n : ℕ, (n : ℝ≥0∞) * probDispRight f_π γ r n ≠ ⊤ := fun n ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (probDispRight_ne_top hf_nn hf_int hr0 hr1 n)
  exact frogSurvivesRight_pos_of_liminf_dispRight_gt hf_nn hf_int hγ hr0 hr1 hη_pos
    (lt_liminf_mul_disp_of_critical hc hL_pos hu_ne_top h_mul' hlim)

/-- Critical-regime survival to the left ($\mathbb{R}_{\ge 0}^\infty$ form): when
$\beta = 1 / \gamma$, $0 \le r < 1/2$, $\mathbb{P}(\eta = 0) < 1$, and
$(\mathbb{E}[\eta])^{-1} < \Gamma(1/\gamma) (1 - 2r) \liminf_{n \to \infty} L(n^\gamma)$
in $\mathbb{R}_{\ge 0}^\infty$ (with $\infty^{-1} = 0$), the frog model survives leftward with
positive probability. -/
theorem frogSurvivesLeft_pos_of_critical_liminf_gt
    {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr0 : 0 ≤ r) (hr_lt : r < 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1)
    (hlim :
      (expectedEta μ_η)⁻¹ <
        ENNReal.ofReal (Real.Gamma (1 / γ) * |2 * r - 1|) *
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (L ((n : ℝ) ^ γ))) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesLeft γ ω} := by
  have hr1 : r ≤ 1 := by linarith
  have hβ : 0 < β := hβ_eq ▸ one_div_pos.mpr hγ
  have h_disp := probDispLeft_isEquivalent hβ hγ hr0 hr_lt hf_nn hf_int hL hf_edge
  have habs : 1 - 2 * r = |2 * r - 1| := by
    rw [abs_of_neg (by linarith)]
    ring
  have h_mul' := (mul_probDisp_toReal_isEquivalent_critical hγ hβ_eq h_disp).congr_right
    (Eventually.of_forall fun n ↦ by rw [habs])
  have hc : 0 < Real.Gamma (1 / γ) * |2 * r - 1| :=
    mul_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hγ)) (abs_pos.mpr (by linarith))
  have hL_pos := (tendsto_natCast_rpow_atTop hγ).eventually hL.eventually_pos
  have hu_ne_top : ∀ n : ℕ, (n : ℝ≥0∞) * probDispLeft f_π γ r n ≠ ⊤ := fun n ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (probDispLeft_ne_top hf_nn hf_int hr0 hr1 n)
  exact frogSurvivesLeft_pos_of_liminf_dispLeft_gt hf_nn hf_int hγ hr0 hr1 hη_pos
    (lt_liminf_mul_disp_of_critical hc hL_pos hu_ne_top h_mul' hlim)

/-- Critical-regime overall survival ($\mathbb{R}_{\ge 0}^\infty$ form): when $\beta = 1 / \gamma$,
$0 \le r \le 1$ ($r \ne 1/2$), $\mathbb{P}(\eta = 0) < 1$, and
$(\mathbb{E}[\eta])^{-1} < \Gamma(1/\gamma) |2r - 1| \liminf_{n \to \infty} L(n^\gamma)$
in $\mathbb{R}_{\ge 0}^\infty$, the frog model survives with positive probability. -/
theorem frogSurvives_pos_of_critical_liminf_gt
    {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1)
    (hlim :
      (expectedEta μ_η)⁻¹ <
        ENNReal.ofReal (Real.Gamma (1 / γ) * |2 * r - 1|) *
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (L ((n : ℝ) ^ γ))) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvives γ ω} := by
  rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
  · refine (frogSurvivesLeft_pos_of_critical_liminf_gt hγ hβ_eq hr0 hr_lt hf_nn hf_int hL hf_edge
      hη_pos hlim).trans_le (measure_mono_ae ?_)
    filter_upwards [ae_step_frogMeasure (μ_η := μ_η) hf_nn hf_int hr0 hr1] with ω hstep hL_surv
    exact hL_surv.frogSurvives hstep
  · refine (frogSurvivesRight_pos_of_critical_liminf_gt hγ hβ_eq hr_gt hr1 hf_nn hf_int hL hf_edge
      hη_pos hlim).trans_le (measure_mono_ae ?_)
    filter_upwards [ae_step_frogMeasure (μ_η := μ_η) hf_nn hf_int hr0 hr1] with ω hstep hR_surv
    exact hR_surv.frogSurvives hstep

/-- Critical-regime extinction ($\mathbb{R}$-valued bounded form): guarded by
$0 < \mathbb{E}[\eta] < \infty$ and upper boundedness of $n \mapsto L(n^\gamma)$ so real-valued
`Filter.limsup` and reciprocal are non-degenerate. -/
theorem frogDiesOut_ae_of_critical_limsup_lt_real {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : 0 < expectedEta μ_η) (hη_fin : expectedEta μ_η < ⊤)
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ L ((n : ℝ) ^ γ))
    (hlim :
      Real.Gamma (1 / γ) * |2 * r - 1| *
          Filter.limsup (fun n : ℕ ↦ L ((n : ℝ) ^ γ)) Filter.atTop <
        1 / (2 * (expectedEta μ_η).toReal)) :
    frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogDiesOut γ ω} = 1 := by
  have hL_pos := (tendsto_natCast_rpow_atTop hγ).eventually hL.eventually_pos
  have hL_cob : IsCoboundedUnder (· ≤ ·) atTop fun n : ℕ ↦ L ((n : ℝ) ^ γ) :=
    IsCoboundedUnder.of_frequently_ge (hL_pos.frequently.mono fun _ h ↦ h.le)
  have h_inv_eq :
      (2 * expectedEta μ_η)⁻¹ = ENNReal.ofReal (1 / (2 * (expectedEta μ_η).toReal)) := by
    have hE_pos : 0 < (expectedEta μ_η).toReal := ENNReal.toReal_pos hη_pos.ne' hη_fin.ne
    conv_lhs => rw [← ENNReal.ofReal_toReal hη_fin.ne, ← ENNReal.ofReal_ofNat 2]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity), one_div]
  have hc_nn : 0 ≤ Real.Gamma (1 / γ) * |2 * r - 1| :=
    mul_nonneg (Real.Gamma_pos_of_pos (one_div_pos.mpr hγ)).le (abs_nonneg _)
  have hlim_enn :
      ENNReal.ofReal (Real.Gamma (1 / γ) * |2 * r - 1|) *
          Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (L ((n : ℝ) ^ γ))) Filter.atTop <
        (2 * expectedEta μ_η)⁻¹ := by
    rw [← ENNReal.ofReal_limsup hL_cob hL_bdd, ← ENNReal.ofReal_mul hc_nn, h_inv_eq]
    have h_rhs_pos : 0 < 1 / (2 * (expectedEta μ_η).toReal) :=
      one_div_pos.mpr (mul_pos two_pos (ENNReal.toReal_pos hη_pos.ne' hη_fin.ne))
    exact (ENNReal.ofReal_lt_ofReal_iff h_rhs_pos).mpr hlim
  exact frogDiesOut_ae_of_critical_limsup_lt hγ hβ_eq hr0 hr1 hr_ne hf_nn hf_int hL hf_edge
    hη_fin hlim_enn

private lemma critical_liminf_enn_of_real {L : ℝ → ℝ} {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hL : Asymptotics.IsSlowlyVarying L) {μ_η : Measure ℕ}
    (hη_nz : expectedEta μ_η ≠ 0) (hη_fin : expectedEta μ_η < ⊤)
    (hL_cob : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ ↦ L ((n : ℝ) ^ γ))
    (hlim :
      1 / (expectedEta μ_η).toReal <
        c * Filter.liminf (fun n : ℕ ↦ L ((n : ℝ) ^ γ)) Filter.atTop) :
    (expectedEta μ_η)⁻¹ <
      ENNReal.ofReal c *
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (L ((n : ℝ) ^ γ))) Filter.atTop := by
  have hL_pos := (tendsto_natCast_rpow_atTop hγ).eventually hL.eventually_pos
  have hL_bdd_ge : IsBoundedUnder (· ≥ ·) atTop fun n : ℕ ↦ L ((n : ℝ) ^ γ) :=
    isBoundedUnder_of_eventually_ge (a := 0) (hL_pos.mono fun _ h ↦ h.le)
  have h_ofReal_liminf :
      ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦ L ((n : ℝ) ^ γ)) Filter.atTop) =
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (L ((n : ℝ) ^ γ))) Filter.atTop :=
    Monotone.map_liminf_of_continuousAt (F := Filter.atTop)
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) (fun n : ℕ ↦ L ((n : ℝ) ^ γ))
      ENNReal.continuous_ofReal.continuousAt hL_cob hL_bdd_ge
  have hE_pos : 0 < (expectedEta μ_η).toReal := ENNReal.toReal_pos hη_nz hη_fin.ne
  have hE_inv_eq : (expectedEta μ_η)⁻¹ = ENNReal.ofReal (1 / (expectedEta μ_η).toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hη_fin.ne]
    rw [← ENNReal.ofReal_inv_of_pos hE_pos, one_div]
  rw [← h_ofReal_liminf, ← ENNReal.ofReal_mul hc.le, hE_inv_eq]
  have h_rhs_pos : 0 < c * Filter.liminf (fun n : ℕ ↦ L ((n : ℝ) ^ γ)) Filter.atTop :=
    (one_div_pos.mpr hE_pos).trans hlim
  exact (ENNReal.ofReal_lt_ofReal_iff h_rhs_pos).mpr hlim

/-- Critical-regime survival to the right ($\mathbb{R}$-valued bounded form): guarded by
$\mathbb{P}(\eta = 0) < 1$ (so $0 < \mathbb{E}[\eta]$), $\mathbb{E}[\eta] < \infty$, and
coboundedness (`IsCoboundedUnder (· ≥ ·)`) of $n \mapsto L(n^\gamma)$ so real-valued
`Filter.liminf` and reciprocal are non-degenerate. -/
theorem frogSurvivesRight_pos_of_critical_liminf_gt_real
    {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1) (hη_fin : expectedEta μ_η < ⊤)
    (hL_cob : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ ↦ L ((n : ℝ) ^ γ))
    (hlim :
      1 / (expectedEta μ_η).toReal <
        Real.Gamma (1 / γ) * |2 * r - 1| *
          Filter.liminf (fun n : ℕ ↦ L ((n : ℝ) ^ γ)) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesRight γ ω} := by
  have hc : 0 < Real.Gamma (1 / γ) * |2 * r - 1| :=
    mul_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hγ)) (abs_pos.mpr (by linarith))
  exact frogSurvivesRight_pos_of_critical_liminf_gt hγ hβ_eq hr_gt hr1 hf_nn hf_int hL hf_edge
    hη_pos (critical_liminf_enn_of_real hγ hc hL
      (expectedEta_pos_of_singleton_zero_lt_one hη_pos).ne' hη_fin hL_cob hlim)

/-- Critical-regime survival to the left ($\mathbb{R}$-valued bounded form): guarded by
$\mathbb{P}(\eta = 0) < 1$ (so $0 < \mathbb{E}[\eta]$), $\mathbb{E}[\eta] < \infty$, and
coboundedness (`IsCoboundedUnder (· ≥ ·)`) of $n \mapsto L(n^\gamma)$ so real-valued
`Filter.liminf` and reciprocal are non-degenerate. -/
theorem frogSurvivesLeft_pos_of_critical_liminf_gt_real
    {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr0 : 0 ≤ r) (hr_lt : r < 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1) (hη_fin : expectedEta μ_η < ⊤)
    (hL_cob : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ ↦ L ((n : ℝ) ^ γ))
    (hlim :
      1 / (expectedEta μ_η).toReal <
        Real.Gamma (1 / γ) * |2 * r - 1| *
          Filter.liminf (fun n : ℕ ↦ L ((n : ℝ) ^ γ)) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesLeft γ ω} := by
  have hc : 0 < Real.Gamma (1 / γ) * |2 * r - 1| :=
    mul_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hγ)) (abs_pos.mpr (by linarith))
  exact frogSurvivesLeft_pos_of_critical_liminf_gt hγ hβ_eq hr0 hr_lt hf_nn hf_int hL hf_edge
    hη_pos (critical_liminf_enn_of_real hγ hc hL
      (expectedEta_pos_of_singleton_zero_lt_one hη_pos).ne' hη_fin hL_cob hlim)

/-- Critical-regime overall survival ($\mathbb{R}$-valued bounded form): guarded by
$\mathbb{P}(\eta = 0) < 1$ (so $0 < \mathbb{E}[\eta]$), $\mathbb{E}[\eta] < \infty$, and
coboundedness (`IsCoboundedUnder (· ≥ ·)`) of $n \mapsto L(n^\gamma)$ so real-valued
`Filter.liminf` and reciprocal are non-degenerate. -/
theorem frogSurvives_pos_of_critical_liminf_gt_real
    {μ_η : Measure ℕ} {f_π L : ℝ → ℝ} {β γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hγ : 0 < γ) (hβ_eq : β = 1 / γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_ne : r ≠ 1 / 2)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hη_pos : μ_η {0} < 1) (hη_fin : expectedEta μ_η < ⊤)
    (hL_cob : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ ↦ L ((n : ℝ) ^ γ))
    (hlim :
      1 / (expectedEta μ_η).toReal <
        Real.Gamma (1 / γ) * |2 * r - 1| *
          Filter.liminf (fun n : ℕ ↦ L ((n : ℝ) ^ γ)) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvives γ ω} := by
  have hc : 0 < Real.Gamma (1 / γ) * |2 * r - 1| :=
    mul_pos (Real.Gamma_pos_of_pos (one_div_pos.mpr hγ))
      (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hr_ne (by linarith)))
  exact frogSurvives_pos_of_critical_liminf_gt hγ hβ_eq hr0 hr1 hr_ne hf_nn hf_int hL hf_edge
    hη_pos (critical_liminf_enn_of_real hγ hc hL
      (expectedEta_pos_of_singleton_zero_lt_one hη_pos).ne' hη_fin hL_cob hlim)

/-! ### 4. Concrete Non-Vacuity Examples -/

/-- Beta-type survival-parameter density $f_\pi(u) = \beta (1 - u)^{\beta - 1}$ on $(0, 1)$. -/
noncomputable def betaEdgeDensity (β u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then β * (1 - u) ^ (β - 1) else 0

/-- Definitional unfolding of `betaEdgeDensity`. -/
lemma betaEdgeDensity_def (β u : ℝ) :
    betaEdgeDensity β u = if u ∈ Ioo (0 : ℝ) 1 then β * (1 - u) ^ (β - 1) else 0 := rfl

/-- Nonnegativity of `betaEdgeDensity β` on $(0, 1)$ for $\beta > 0$. -/
lemma betaEdgeDensity_nonneg {β : ℝ} (hβ : 0 < β) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ betaEdgeDensity β u := by
  simp only [betaEdgeDensity_def, hu, ↓reduceIte]
  exact mul_nonneg hβ.le (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)

/-- Normalization $\int_0^1 \beta (1 - u)^{\beta - 1}\,du = 1$ for $\beta > 0$. -/
lemma betaEdgeDensity_integral_eq_one {β : ℝ} (hβ : 0 < β) :
    ∫ u in Ioo (0 : ℝ) 1, betaEdgeDensity β u = 1 := by
  have h_eq : EqOn (betaEdgeDensity β) (fun u ↦ β * (1 - u) ^ (β - 1)) (Ioo (0 : ℝ) 1) :=
    fun u hu ↦ by simp only [betaEdgeDensity_def, hu, ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioo h_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t ↦ β * t ^ (β - 1)) 1]
  simp only [sub_self, sub_zero, intervalIntegral.integral_const_mul]
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1)), sub_add_cancel, Real.one_rpow,
    Real.zero_rpow hβ.ne', sub_zero, mul_div_cancel₀ _ hβ.ne']

/-- Right-edge equivalence of `betaEdgeDensity β` with constant $L(x) = \beta$. -/
lemma betaEdgeDensity_isEquivalent {β : ℝ} :
    betaEdgeDensity β ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * (fun _ : ℝ ↦ β) (1 - u)⁻¹ := by
  refine (Asymptotics.IsEquivalent.refl (l := 𝓝[<] (1 : ℝ))).congr_left ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one) : Ioi (0 : ℝ) ∈ 𝓝[<] (1 : ℝ))] with
    u hu1 hu0
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
  simp only [betaEdgeDensity_def, hu, ↓reduceIte, mul_comm]

private lemma expectedEta_dirac (k : ℕ) : expectedEta (Measure.dirac k) = (k : ℝ≥0∞) := by
  rw [expectedEta_def, lintegral_dirac']
  exact measurable_from_top

/-- Subcritical non-vacuity check: for $\beta = 2$, $\gamma = 1$, $r = 3/4$, constant initial
count $1$ per site (`Measure.dirac 1`), and `betaEdgeDensity 2`, the frog model dies out a.s. -/
theorem frogDiesOut_ae_betaEdge_example :
    frogMeasure (Measure.dirac 1) (betaEdgeDensity 2) (3 / 4)
      {ω : ℤ → SiteEnv | frogDiesOut 1 ω} = 1 := by
  refine frogDiesOut_ae_of_beta_gt (L := fun _ ↦ 2) (β := 2) zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) (fun _ hu ↦ betaEdgeDensity_nonneg (by norm_num) hu)
    (betaEdgeDensity_integral_eq_one (by norm_num))
    (Asymptotics.isSlowlyVarying_const (by norm_num))
    betaEdgeDensity_isEquivalent ?_ (by norm_num)
  rw [expectedEta_dirac]
  simp

/-- Supercritical non-vacuity check: for $\beta = 1/2$, $\gamma = 1$, $r = 3/4$, constant initial
count $1$ per site (`Measure.dirac 1`), and `betaEdgeDensity (1/2)`, the frog model survives
rightward with positive probability. -/
theorem frogSurvivesRight_pos_betaEdge_example :
    0 < frogMeasure (Measure.dirac 1) (betaEdgeDensity (1 / 2)) (3 / 4)
      {ω : ℤ → SiteEnv | frogSurvivesRight 1 ω} := by
  refine frogSurvivesRight_pos_of_beta_lt (L := fun _ ↦ 1 / 2) (β := 1 / 2) (by norm_num)
    zero_lt_one (by norm_num) (by norm_num) (fun _ hu ↦ betaEdgeDensity_nonneg (by norm_num) hu)
    (betaEdgeDensity_integral_eq_one (by norm_num))
    (Asymptotics.isSlowlyVarying_const (by norm_num))
    betaEdgeDensity_isEquivalent ?_ (by norm_num)
  simp [Measure.dirac_apply']

/-- Critical extinction non-vacuity check: at $\beta = 1$, $\gamma = 1$, $r = 5/8$ (so
$v = 1/4$), $\eta \equiv 1$, and `betaEdgeDensity 1` ($L \equiv 1$),
$\Gamma(1) \cdot v \cdot 1 = 1/4 < 1/2 = (2\mathbb{E}[\eta])^{-1}$ gives a.s. extinction. -/
theorem frogDiesOut_ae_critical_betaEdge_example :
    frogMeasure (Measure.dirac 1) (betaEdgeDensity 1) (5 / 8)
      {ω : ℤ → SiteEnv | frogDiesOut 1 ω} = 1 := by
  refine frogDiesOut_ae_of_critical_limsup_lt (L := fun _ ↦ 1) (β := 1) zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hu ↦ betaEdgeDensity_nonneg zero_lt_one hu)
    (betaEdgeDensity_integral_eq_one zero_lt_one)
    (Asymptotics.isSlowlyVarying_const zero_lt_one)
    betaEdgeDensity_isEquivalent ?_ ?_
  · rw [expectedEta_dirac]; simp
  · rw [expectedEta_dirac]
    simp only [div_one, Real.Gamma_one, one_mul, ENNReal.ofReal_one, limsup_const, mul_one,
      Nat.cast_one]
    have habs : |(2 : ℝ) * (5 / 8) - 1| = 1 / 4 := by norm_num
    rw [habs, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    norm_num

/-- Critical survival non-vacuity check: at $\beta = 1$, $\gamma = 1$, $r = 7/8$ (so
$v = 3/4$), $\eta \equiv 2$ (`Measure.dirac 2`), and `betaEdgeDensity 1` ($L \equiv 1$),
$(\mathbb{E}[\eta])^{-1} = 1/2 < 3/4 = \Gamma(1) \cdot v \cdot 1$ gives positive-probability
rightward survival. -/
theorem frogSurvivesRight_pos_critical_betaEdge_example :
    0 < frogMeasure (Measure.dirac 2) (betaEdgeDensity 1) (7 / 8)
      {ω : ℤ → SiteEnv | frogSurvivesRight 1 ω} := by
  refine frogSurvivesRight_pos_of_critical_liminf_gt (L := fun _ ↦ 1) (β := 1) zero_lt_one
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hu ↦ betaEdgeDensity_nonneg zero_lt_one hu)
    (betaEdgeDensity_integral_eq_one zero_lt_one)
    (Asymptotics.isSlowlyVarying_const zero_lt_one)
    betaEdgeDensity_isEquivalent ?_ ?_
  · simp [Measure.dirac_apply']
  · rw [expectedEta_dirac]
    simp only [div_one, Real.Gamma_one, one_mul, ENNReal.ofReal_one, liminf_const, mul_one,
      Nat.cast_ofNat]
    have habs : |(2 : ℝ) * (7 / 8) - 1| = 3 / 4 := by norm_num
    rw [habs]
    have hlt : (2 : ℝ≥0∞)⁻¹ < ENNReal.ofReal (3 / 4) := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) from by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact hlt

end Papers.arxiv_2606_11068
