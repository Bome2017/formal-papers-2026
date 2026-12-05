module

/- Source paper attribution (adapted work):
   Adapted from: George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford,
   "Regional factors determine the feasibility of an elimination strategy",
   arXiv:2608.08956v1, https://arxiv.org/abs/2608.08956v1. Copyright (c) 2026
   George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_08956.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pontryagin Non-Degeneracy and Switching-Function Calculus for Epidemic Importation Control

Pontryagin adjoint analysis and switching-function differential calculus in Lean with standard
axioms for George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, *"Regional factors
determine the feasibility of an elimination strategy"* (`arXiv:2608.08956v1`,
`BMB-draft.tex`, Section 3.1).

This module establishes:
- the affine control decomposition of the Pontryagin Hamiltonian in terms of the reduced switching
  functions $\varphi_1 = \lambda_{U_1}^* - \lambda_{I_1}$ and
  $\varphi_2 = \lambda_{U_2}^* - p \lambda_{I_2}$, together with almost-everywhere bang-bang
  control selection;
- strict positivity of the objective multiplier ($\lambda_0 \neq 0$, hence $\lambda_0 > 0$) by
  backward $L^1$ Grönwall bootstrapping and complementary-slackness contradiction, along with
  normalization to $\lambda_0 = 1$;
- the differential cancellation identity $\frac{d}{dt}(\beta S \Psi) = -\beta S \dot{\lambda}_{I_1}$
  both almost everywhere on $[0, T]$ and in $C^1$ sense on subintervals where $(u_1, u_2)$ are
  continuous;
- $C^1([0, T])$ regularity, Stampacchia linear ODE exponential representation of $\dot{\varphi}_1$,
  strict negativity of $\dot{\varphi}_1$, strict antitonicity of $\varphi_1$, and the single-switch
  bang-bang characterization of $u_1$ with positive switching time $\tau_1$ and resource saturation
  when $\tau_1 < T$;
- $C^2([0, T])$ regularity of $\varphi_2$, strict monotonicity of $t \mapsto e^{-\gamma t}
  \dot{\varphi}_2(t)$, strict negativity of $\dot{\varphi}_2$, strict antitonicity of $\varphi_2$,
  and the explicit single-switch bang-bang formula for $u_2$ with
  $\tau_2 = \min(T, U_{2\mathrm{max}} / (\theta u_{2\mathrm{max}}))$.

## Main declarations

- **Hamiltonian affine decomposition & bang-bang selection**:
  `Papers.arxiv_2608_08956.epidemicHamiltonian_eq_affine_switching`,
  `Papers.arxiv_2608_08956.ae_control_bang_of_isPontryaginExtremal`.
- **Non-degeneracy & objective-multiplier normalization**:
  `Papers.arxiv_2608_08956.lam0_ne_zero_of_isPontryaginExtremal`,
  `Papers.arxiv_2608_08956.lam0_pos_of_isPontryaginExtremal`,
  `Papers.arxiv_2608_08956.isPontryaginExtremal_normalize_lam0`.
- **Differential identity for $\beta S \Psi$**:
  `Papers.arxiv_2608_08956.ae_hasDerivAt_beta_mul_susceptible_mul_costatePsi`,
  `Papers.arxiv_2608_08956.contDiffOn_and_deriv_beta_susceptible_psi_of_continuousOn`.
- **Community control $u_1$ switching calculus**:
  `Papers.arxiv_2608_08956.ae_switchingFunction1_mul_control1`,
  `Papers.arxiv_2608_08956.contDiffOn_switchingFunction1`,
  `Papers.arxiv_2608_08956.deriv_switchingFunction1_eq_exp_integral`,
  `Papers.arxiv_2608_08956.derivWithin_switchingFunction1_neg`,
  `Papers.arxiv_2608_08956.strictAntiOn_switchingFunction1`,
  `Papers.arxiv_2608_08956.communityResource_terminal_eq_max_of_switch_lt`,
  `Papers.arxiv_2608_08956.switch_time_control1_pos`,
  `Papers.arxiv_2608_08956.exists_switch_time_control1`.
- **Traveller control $u_2$ switching calculus**:
  `Papers.arxiv_2608_08956.contDiffOn_switchingFunction2`,
  `Papers.arxiv_2608_08956.strictMonoOn_exp_neg_gamma_mul_deriv_switchingFunction2`,
  `Papers.arxiv_2608_08956.derivWithin_switchingFunction2_lt_exp_mul`,
  `Papers.arxiv_2608_08956.derivWithin_switchingFunction2_neg`,
  `Papers.arxiv_2608_08956.strictAntiOn_switchingFunction2`,
  `Papers.arxiv_2608_08956.exists_switch_time_control2`.

## Source correspondence

Anchored to `BMB-draft.tex`, Section 3.1:
- Lines 311–322: `Papers.arxiv_2608_08956.epidemicHamiltonian_eq_affine_switching`,
  `Papers.arxiv_2608_08956.ae_control_bang_of_isPontryaginExtremal`.
- `\label{lem:nondegen}` (lines 340–349) and normalization (line 367):
  `Papers.arxiv_2608_08956.lam0_ne_zero_of_isPontryaginExtremal`,
  `Papers.arxiv_2608_08956.lam0_pos_of_isPontryaginExtremal`,
  `Papers.arxiv_2608_08956.isPontryaginExtremal_normalize_lam0`.
- `\label{lem:identity}` (lines 351–363):
  `Papers.arxiv_2608_08956.ae_hasDerivAt_beta_mul_susceptible_mul_costatePsi`,
  `Papers.arxiv_2608_08956.contDiffOn_and_deriv_beta_susceptible_psi_of_continuousOn`.
- `\label{prop:u1-one-switch}` (lines 369–449, Equations `\label{eq:phi1-u1-product}`,
  `\label{eq:phi1-first-order}`, `\label{eq:w1-linear}`, `\label{eq:w1-representation}`):
  `Papers.arxiv_2608_08956.ae_switchingFunction1_mul_control1`,
  `Papers.arxiv_2608_08956.contDiffOn_switchingFunction1`,
  `Papers.arxiv_2608_08956.deriv_switchingFunction1_eq_exp_integral`,
  `Papers.arxiv_2608_08956.derivWithin_switchingFunction1_neg`,
  `Papers.arxiv_2608_08956.strictAntiOn_switchingFunction1`,
  `Papers.arxiv_2608_08956.communityResource_terminal_eq_max_of_switch_lt`,
  `Papers.arxiv_2608_08956.switch_time_control1_pos`,
  `Papers.arxiv_2608_08956.exists_switch_time_control1`.
- `\label{prop:u2-one-switch}` (lines 451–502):
  `Papers.arxiv_2608_08956.contDiffOn_switchingFunction2`,
  `Papers.arxiv_2608_08956.strictMonoOn_exp_neg_gamma_mul_deriv_switchingFunction2`,
  `Papers.arxiv_2608_08956.derivWithin_switchingFunction2_lt_exp_mul`,
  `Papers.arxiv_2608_08956.derivWithin_switchingFunction2_neg`,
  `Papers.arxiv_2608_08956.strictAntiOn_switchingFunction2`,
  `Papers.arxiv_2608_08956.exists_switch_time_control2`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2608_08956

/-! ### Private analytic and state-positivity helpers -/

section PrivateHelpers

private lemma ac_const (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ ↦ c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma continuousOn_Icc_of_ac {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval f a b) : ContinuousOn f (Icc a b) :=
  uIcc_of_le hab ▸ hac.continuousOn

private lemma integrableOn_of_aestronglyMeasurable_mem_Icc {u : ℝ → ℝ} {a b uMax : ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_bnd : ∀ᵐ t ∂volume.restrict (Icc a b), u t ∈ Icc 0 uMax) :
    IntegrableOn u (Icc a b) := by
  refine (integrableOn_const (C := |uMax|) (hs := measure_Icc_lt_top.ne)).mono' hu_meas ?_
  filter_upwards [hu_bnd] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2.trans (le_abs_self uMax)

private lemma integrableOn_mul_continuousOn {u g : ℝ → ℝ} {a b : ℝ}
    (hu : IntegrableOn u (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ u s * g s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hu.norm.mul_const (max M 0)).mono'
    (hu.aestronglyMeasurable.mul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma contDiffOn_one_and_deriv_of_ac {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_ac : AbsolutelyContinuousOnInterval f a b) (hg_cont : ContinuousOn g (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt f (g t) t) :
    ContDiffOn ℝ 1 f (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, derivWithin f (Icc a b) t = g t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt f (g t) t) := by
  have hfeq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab.le hg_cont.integrableOn_Icc).mp ⟨hf_ac, hd⟩
  let gMap : C(Icc a b, ℝ) :=
    ⟨fun x ↦ g x, hg_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  let G : ℝ → ℝ := IccExtend hab.le gMap
  have hG_eq : ∀ s ∈ Icc a b, G s = g s := fun s hs ↦ IccExtend_of_mem hab.le gMap hs
  let F : ℝ → ℝ := fun u ↦ f a + ∫ s in a..u, G s
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (G u) u := fun u ↦ by
    simpa only [zero_add] using
      (gMap.continuous.Icc_extend'.integral_hasStrictDerivAt a u).hasDerivAt.const_add (f a)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hF_deriv u).differentiableAt, by
      simpa only [funext fun u ↦ (hF_deriv u).deriv] using gMap.continuous.Icc_extend'⟩
  have hFf : EqOn F f (Icc a b) := fun t ht ↦ by
    rw [hfeq t ht]; dsimp only [F]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact hG_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hdw : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := fun t ht ↦ by
    rw [← hG_eq t ht]
    exact (hF_deriv t).hasDerivWithinAt.congr (fun s hs ↦ (hFf hs).symm) (hFf ht).symm
  refine ⟨hF_c1.contDiffOn.congr fun t ht ↦ (hFf ht).symm, hdw,
    fun t ht ↦ (hdw t ht).derivWithin (uniqueDiffOn_Icc hab t ht),
    fun t ht ↦ (hdw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private lemma nonneg_of_ae_nonneg_exp_integrating_factor {f E : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf0 : 0 < f 0) (hfE_ac : AbsolutelyContinuousOnInterval (fun t ↦ f t * E t) 0 T)
    (hE0 : E 0 = 1) (hE_nn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hd : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ deriv (fun t ↦ f t * E t) s) :
    ∀ t ∈ Icc 0 T, 0 < f t := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hsub_ac := hfE_ac.mono hsub
  have hint : 0 ≤ f t * E t - f 0 * E 0 := by
    rw [← hsub_ac.integral_deriv_eq_sub]
    calc (0 : ℝ) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_zero.symm
      _ ≤ ∫ s in (0 : ℝ)..t, deriv (fun r ↦ f r * E r) s :=
          intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const
            hsub_ac.intervalIntegrable_deriv
            (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hd)
  have hpos : 0 < f t * E t := by rw [hE0, mul_one] at hint; linarith
  exact pos_of_mul_pos_left hpos (hE_nn t ht)

private lemma susceptible_pos_of_trajectory
    {β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hS₀ : 0 < S₀) (hT : 0 ≤ T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂) :
    ∀ t ∈ Icc 0 T, 0 < S t := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨hS0, _, _, _, _, hS_ac, hI₁_ac, hI₂_ac, _, _, hderiv⟩
  have hrate_c : ContinuousOn (fun s ↦ β * (I₁ s + I₂ s)) (Icc 0 T) :=
    continuousOn_const.mul
      ((continuousOn_Icc_of_ac hT hI₁_ac).add (continuousOn_Icc_of_ac hT hI₂_ac))
  have hrate_ii : IntervalIntegrable (fun s ↦ β * (I₁ s + I₂ s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hrate_c.integrableOn_Icc
  let K : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, β * (I₁ s + I₂ s)
  have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ S t * Real.exp (K t)) 0 T :=
    hS_ac.mul ((hrate_ii.absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc).comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hprod_zero : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun s ↦ S s * Real.exp (K s)) 0 t := by
    rw [uIcc_of_le hT]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv,
      IntervalIntegrable.ae_hasDerivAt_integral hrate_ii] with t hd htK ht
    have hdS := (hd ht).1; rw [susceptibleRate_apply] at hdS
    exact (hdS.mul (htK (uIcc_of_le hT ▸ ht) 0 left_mem_uIcc).exp).congr_deriv (by ring)
  obtain ⟨C, hC⟩ := hprod_ac.const_of_ae_hasDerivAt_zero hprod_zero
  have hC0 : C = S₀ := by
    simpa only [K, intervalIntegral.integral_same, Real.exp_zero, mul_one, hS0] using
      (hC 0 left_mem_uIcc).symm
  intro t ht
  have hpos : 0 < S t * Real.exp (K t) := by rw [hC t (uIcc_of_le hT ▸ ht), hC0]; exact hS₀
  exact pos_of_mul_pos_left hpos (Real.exp_nonneg _)

private lemma travellerInfected_pos_of_trajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hθ : 0 < θ) (hp : p ∈ Ioo 0 1) (hu₂max : u₂max ∈ Ioo 0 1) (hI₂₀ : 0 < I₂₀) (hT : 0 ≤ T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∀ t ∈ Icc 0 T, 0 < I₂ t := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rw [isMeasurableAdmissibleControl_iff] at hadm
  rcases htraj with ⟨_, _, hI₂0, _, _, _, _, hI₂_ac, _, _, hderiv⟩
  rcases hadm with ⟨_, _, _, hu₂_bnd⟩
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (γ * t)) 0 T :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
      (s := uIcc 0 T)).absolutelyContinuousOnInterval
  refine nonneg_of_ae_nonneg_exp_integrating_factor hT (hI₂0 ▸ hI₂₀) (hI₂_ac.mul hexp_ac)
    (by simp) (fun _ _ ↦ Real.exp_nonneg _) ?_
  filter_upwards [hderiv, hu₂_bnd] with s hd hu₂
  have hdI₂ := hd.2.2.1; rw [travellerInfectedRate_apply] at hdI₂
  have hdexp : HasDerivAt (fun r ↦ Real.exp (γ * r)) (γ * Real.exp (γ * s)) s :=
    (((hasDerivAt_id s).const_mul γ).exp).congr_deriv (by simp only [id_eq]; ring)
  have hprod : HasDerivAt (fun t ↦ I₂ t * Real.exp (γ * t))
      (p * θ * (1 - u₂ s) * Real.exp (γ * s)) s :=
    (hdI₂.mul hdexp).congr_deriv (by ring)
  rw [hprod.deriv]
  exact mul_nonneg (mul_nonneg (mul_nonneg hp.1.le hθ.le)
    (sub_nonneg.mpr (hu₂.2.trans hu₂max.2.le))) (Real.exp_nonneg _)

private lemma communityInfected_pos_of_trajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1) (hu₂max : u₂max ∈ Ioo 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 ≤ T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∀ t ∈ Icc 0 T, 0 < I₁ t := by
  have hS_pos := susceptible_pos_of_trajectory hS₀ hT htraj
  have hI₂_pos := travellerInfected_pos_of_trajectory hθ hp hu₂max hI₂₀ hT htraj hadm
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rw [isMeasurableAdmissibleControl_iff] at hadm
  rcases htraj with ⟨_, hI₁0, _, _, _, hS_ac, hI₁_ac, _, _, _, hderiv⟩
  rcases hadm with ⟨hu₁_meas, _, hu₁_bnd, _⟩
  let B : ℝ → ℝ := fun s ↦ μ + u₁ s - β * S s
  have hB_int : IntegrableOn B (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (integrableOn_of_aestronglyMeasurable_mem_Icc hu₁_meas hu₁_bnd)).sub
      (continuousOn_const.mul (continuousOn_Icc_of_ac hT hS_ac)).integrableOn_Icc
  have hB_ii : IntervalIntegrable B volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hB_int
  let K : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, B s
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (K t)) 0 T :=
    (hB_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  refine nonneg_of_ae_nonneg_exp_integrating_factor hT (hI₁0 ▸ hI₁₀) (hI₁_ac.mul hexp_ac)
    (by simp [K]) (fun _ _ ↦ Real.exp_nonneg _) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv,
    IntervalIntegrable.ae_hasDerivAt_integral hB_ii] with s hd hsK hs
  have hdI₁ := (hd hs).2.1; rw [communityInfectedRate_apply] at hdI₁
  have hdK := hsK (uIcc_of_le hT ▸ hs) 0 left_mem_uIcc
  have hd_prod : HasDerivAt (fun t ↦ I₁ t * Real.exp (K t)) (β * S s * I₂ s * Real.exp (K s)) s :=
    (hdI₁.mul hdK.exp).congr_deriv (by simp only [B]; ring)
  rw [hd_prod.deriv]
  exact mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hS_pos s hs).le) (hI₂_pos s hs).le)
    (Real.exp_nonneg _)

private lemma communityResource_eq_integral
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 ≤ T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∀ t ∈ Icc 0 T, U₁ t = ∫ s in (0 : ℝ)..t, u₁ s * I₁ s := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rw [isMeasurableAdmissibleControl_iff] at hadm
  rcases htraj with ⟨_, _, _, hU₁0, _, _, hI₁_ac, _, hU₁_ac, _, hderiv⟩
  rcases hadm with ⟨hu₁_meas, _, hu₁_bnd, _⟩
  have hprod_int := integrableOn_mul_continuousOn
    (integrableOn_of_aestronglyMeasurable_mem_Icc hu₁_meas hu₁_bnd)
    (continuousOn_Icc_of_ac hT hI₁_ac)
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hprod_int).mp ⟨hU₁_ac, hderiv.mono fun _ hd ↦ by
      simpa only [communityResourceRate_apply] using hd.2.2.2.1⟩
  intro t ht; simpa only [hU₁0, zero_add] using heq t ht

private lemma travellerResource_eq_integral
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 ≤ T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∀ t ∈ Icc 0 T, U₂ t = ∫ s in (0 : ℝ)..t, θ * u₂ s := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rw [isMeasurableAdmissibleControl_iff] at hadm
  rcases htraj with ⟨_, _, _, _, hU₂0, _, _, _, _, hU₂_ac, hderiv⟩
  rcases hadm with ⟨_, hu₂_meas, _, hu₂_bnd⟩
  have hu₂_int := (integrableOn_of_aestronglyMeasurable_mem_Icc hu₂_meas hu₂_bnd).const_mul θ
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hu₂_int).mp ⟨hU₂_ac, hderiv.mono fun _ hd ↦ by
      simpa only [travellerResourceRate_apply] using hd.2.2.2.2⟩
  intro t ht; simpa only [hU₂0, zero_add] using heq t ht

end PrivateHelpers

/-! ### 1. Hamiltonian affine decomposition and bang-bang control selection -/

/-- Algebraic decomposition of `Papers.arxiv_2608_08956.epidemicHamiltonian` into its
control-independent drift term plus terms linear in `u₁` and `u₂` weighted by `lamU₁ - lamI₁` and
`lamU₂ - p * lamI₂`. -/
theorem epidemicHamiltonian_eq_affine_switching
    (β μ θ p γ S I₁ I₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ : ℝ) :
    epidemicHamiltonian β μ θ p γ S I₁ I₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁ lamU₂ =
      (-β * S * (I₁ + I₂) * costatePsi lam₀ lamS lamI₁ - μ * I₁ * lamI₁ +
        (p * θ - γ * I₂) * lamI₂) +
        u₁ * I₁ * (lamU₁ - lamI₁) + θ * u₂ * (lamU₂ - p * lamI₂) := by
  rw [epidemicHamiltonian_apply]; ring

/-- Along any Carathéodory epidemic trajectory and measurable admissible control satisfying
`Papers.arxiv_2608_08956.IsPontryaginExtremal`, pointwise maximization of the Hamiltonian selects
`uᵢ = uᵢmax` almost everywhere where the switching function `φᵢ` is strictly positive and `uᵢ = 0`
almost everywhere where `φᵢ` is strictly negative. -/
theorem ae_control_bang_of_isPontryaginExtremal
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {lam₀ : ℝ} {lamS lamI₁ lamI₂ : ℝ → ℝ}
    {lamU₁Star lamU₂Star : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 ≤ T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ((0 < switchingFunction1 lamU₁Star lamI₁ t → u₁ t = u₁max) ∧
        (switchingFunction1 lamU₁Star lamI₁ t < 0 → u₁ t = 0)) ∧
      ((0 < switchingFunction2 p lamU₂Star lamI₂ t → u₂ t = u₂max) ∧
        (switchingFunction2 p lamU₂Star lamI₂ t < 0 → u₂ t = 0)) := by
  have hI₁_pos := communityInfected_pos_of_trajectory hβ hθ hp hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm
  rw [isMeasurableAdmissibleControl_iff] at hadm
  rw [isPontryaginExtremal_iff] at hext
  rcases hadm with ⟨_, _, hu₁_bnd, hu₂_bnd⟩
  have hmax := hext.2.2.2.2.2.2.2.2.2.2.2.2.2
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu₁_bnd, hu₂_bnd, hmax] with t ht hu₁ hu₂ hm
  have h1 : ∀ v₁ ∈ Icc 0 u₁max,
      0 ≤ (u₁ t - v₁) * (I₁ t * switchingFunction1 lamU₁Star lamI₁ t) := fun v₁ hv₁ ↦ by
    have hle := hm v₁ hv₁ (u₂ t) hu₂
    simp only [epidemicHamiltonian_eq_affine_switching, switchingFunction1_apply] at hle ⊢
    linarith
  have h2 : ∀ v₂ ∈ Icc 0 u₂max,
      0 ≤ (u₂ t - v₂) * (θ * switchingFunction2 p lamU₂Star lamI₂ t) := fun v₂ hv₂ ↦ by
    have hle := hm (u₁ t) hu₁ v₂ hv₂
    simp only [epidemicHamiltonian_eq_affine_switching, switchingFunction2_apply] at hle ⊢
    linarith
  refine ⟨⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩, ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩⟩
  · have := nonneg_of_mul_nonneg_left (h1 u₁max ⟨hu₁max.le, le_rfl⟩)
      (mul_pos (hI₁_pos t ht) hpos); linarith [hu₁.2]
  · have := nonpos_of_mul_nonneg_left (h1 0 ⟨le_rfl, hu₁max.le⟩)
      (mul_neg_of_pos_of_neg (hI₁_pos t ht) hneg); linarith [hu₁.1]
  · have := nonneg_of_mul_nonneg_left (h2 u₂max ⟨hu₂max.1.le, le_rfl⟩) (mul_pos hθ hpos)
    linarith [hu₂.2]
  · have := nonpos_of_mul_nonneg_left (h2 0 ⟨le_rfl, hu₂max.1.le⟩)
      (mul_neg_of_pos_of_neg hθ hneg); linarith [hu₂.1]

/-! ### 2. Non-degeneracy of the objective multiplier and normalization -/

private lemma costate_eq_zero_on_Icc_of_lam0_eq_zero
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ a : ℝ}
    {S I₁ I₂ U₁ U₂ u₁ u₂ lamS lamI₁ lamI₂ : ℝ → ℝ} {lamU₁Star lamU₂Star : ℝ}
    (ha : a ∈ Icc 0 T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ 0 lamS lamI₁ lamI₂ lamU₁Star lamU₂Star)
    (hinhom : ∀ᵐ s ∂volume.restrict (Icc a T), u₁ s * lamU₁Star = 0) :
    ∀ t ∈ Icc a T, lamS t = 0 ∧ lamI₁ t = 0 ∧ lamI₂ t = 0 := by
  have hT : 0 ≤ T := ha.1.trans ha.2
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have husub : uIcc a T ⊆ uIcc 0 T := by rwa [uIcc_of_le ha.2, uIcc_of_le hT]
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rw [isMeasurableAdmissibleControl_iff] at hadm
  rw [isPontryaginExtremal_iff] at hext
  rcases htraj with ⟨_, _, _, _, _, hS_ac, hI₁_ac, hI₂_ac, _, _, _⟩
  rcases hadm with ⟨hu₁_meas, _, hu₁_bnd, _⟩
  rcases hext with ⟨_, _, hlamS_ac, hlamI₁_ac, hlamI₂_ac, hadj, hlamST, hlamI₁T, hlamI₂T, _⟩
  have hS_c := continuousOn_Icc_of_ac hT hS_ac
  have hlamS_c := continuousOn_Icc_of_ac hT hlamS_ac
  have hlamI₁_c := continuousOn_Icc_of_ac hT hlamI₁_ac
  have hlamI₂_c := continuousOn_Icc_of_ac hT hlamI₂_ac
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_const.mul
    ((continuousOn_Icc_of_ac hT hI₁_ac).add (continuousOn_Icc_of_ac hT hI₂_ac)))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_const.mul hS_c)
  let K : ℝ := max M₁ 0 + 2 * max M₂ 0 + |μ| + |u₁max| + |γ|
  let gS : ℝ → ℝ := fun s ↦ β * (I₁ s + I₂ s) * (lamS s - lamI₁ s)
  let gI₁ : ℝ → ℝ := fun s ↦ β * S s * (lamS s - lamI₁ s) + (μ + u₁ s) * lamI₁ s
  let gI₂ : ℝ → ℝ := fun s ↦ β * S s * (lamS s - lamI₁ s) + γ * lamI₂ s
  have hgS_int : IntegrableOn gS (Icc a T) := (continuousOn_const.mul
    ((continuousOn_Icc_of_ac hT hI₁_ac).add (continuousOn_Icc_of_ac hT hI₂_ac))).mul
    (hlamS_c.sub hlamI₁_c) |>.integrableOn_Icc.mono_set hsub
  have hgI₂_int : IntegrableOn gI₂ (Icc a T) := (((continuousOn_const.mul hS_c).mul
    (hlamS_c.sub hlamI₁_c)).add (continuousOn_const.mul hlamI₂_c)).integrableOn_Icc.mono_set hsub
  have hgI₁_int : IntegrableOn gI₁ (Icc a T) := by
    have heq : gI₁ = fun s ↦ β * S s * (lamS s - lamI₁ s) + μ * lamI₁ s + u₁ s * lamI₁ s := by
      ext s; simp only [gI₁]; ring
    have h0 : IntegrableOn (fun s ↦ β * S s * (lamS s - lamI₁ s) + μ * lamI₁ s +
        u₁ s * lamI₁ s) (Icc 0 T) :=
      (((continuousOn_const.mul hS_c).mul (hlamS_c.sub hlamI₁_c)).integrableOn_Icc.add
        (continuousOn_const.mul hlamI₁_c).integrableOn_Icc).add (integrableOn_mul_continuousOn
          (integrableOn_of_aestronglyMeasurable_mem_Icc hu₁_meas hu₁_bnd) hlamI₁_c)
    exact (heq ▸ h0).mono_set hsub
  have hadj_a : ∀ᵐ s ∂volume.restrict (Icc a T),
      HasDerivAt lamS (gS s) s ∧ HasDerivAt lamI₁ (gI₁ s) s ∧ HasDerivAt lamI₂ (gI₂ s) s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hadj, hinhom] with s hd h0
    exact ⟨hd.1.congr_deriv (by simp [gS, costatePsi_apply]),
      hd.2.1.congr_deriv (by simp only [gI₁, costatePsi_apply, zero_add]; linarith),
      hd.2.2.congr_deriv (by simp [gI₂, costatePsi_apply])⟩
  have hS_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      ha.2 hgS_int).mp ⟨hlamS_ac.mono husub, hadj_a.mono fun _ h ↦ h.1⟩
  have hI₁_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      ha.2 hgI₁_int).mp ⟨hlamI₁_ac.mono husub, hadj_a.mono fun _ h ↦ h.2.1⟩
  have hI₂_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      ha.2 hgI₂_int).mp ⟨hlamI₂_ac.mono husub, hadj_a.mono fun _ h ↦ h.2.2⟩
  let w : ℝ → ℝ := fun s ↦ |lamS s| + |lamI₁ s| + |lamI₂ s|
  have hw_cont : ContinuousOn w (Icc a T) :=
    ((hlamS_c.abs.add hlamI₁_c.abs).add hlamI₂_c.abs).mono hsub
  have hpt : ∀ᵐ s ∂volume.restrict (Icc a T), ‖gS s‖ + ‖gI₁ s‖ + ‖gI₂ s‖ ≤ K * w s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub hu₁_bnd] with s hs hu₁s
    have hb1 : ‖β * (I₁ s + I₂ s)‖ ≤ max M₁ 0 := (hM₁ s (hsub hs)).trans (le_max_left M₁ 0)
    have hb2 : ‖β * S s‖ ≤ max M₂ 0 := (hM₂ s (hsub hs)).trans (le_max_left M₂ 0)
    have hdiff : ‖lamS s - lamI₁ s‖ ≤ w s := by
      have := norm_sub_le (lamS s) (lamI₁ s)
      simp only [Real.norm_eq_abs, w] at this ⊢; linarith [abs_nonneg (lamI₂ s)]
    have hl1 : ‖lamI₁ s‖ ≤ w s := by
      simp only [Real.norm_eq_abs, w]; linarith [abs_nonneg (lamS s), abs_nonneg (lamI₂ s)]
    have hl2 : ‖lamI₂ s‖ ≤ w s := by
      simp only [Real.norm_eq_abs, w]; linarith [abs_nonneg (lamS s), abs_nonneg (lamI₁ s)]
    have hw_nn : 0 ≤ w s := by simp only [w]; positivity
    have hmu_u1 : ‖μ + u₁ s‖ ≤ |μ| + |u₁max| := by
      have hu1_abs : ‖u₁ s‖ ≤ |u₁max| := by
        rw [Real.norm_eq_abs, abs_of_nonneg hu₁s.1]; exact hu₁s.2.trans (le_abs_self u₁max)
      calc ‖μ + u₁ s‖ ≤ ‖μ‖ + ‖u₁ s‖ := norm_add_le _ _
        _ ≤ |μ| + |u₁max| := by rw [Real.norm_eq_abs]; linarith
    have hgS_b : ‖gS s‖ ≤ max M₁ 0 * w s := by
      simpa only [gS, norm_mul] using mul_le_mul hb1 hdiff (norm_nonneg _) (le_max_right M₁ 0)
    have hgI₁_b : ‖gI₁ s‖ ≤ (max M₂ 0 + |μ| + |u₁max|) * w s := by
      calc ‖gI₁ s‖ ≤ ‖β * S s * (lamS s - lamI₁ s)‖ + ‖(μ + u₁ s) * lamI₁ s‖ := norm_add_le _ _
        _ = ‖β * S s‖ * ‖lamS s - lamI₁ s‖ + ‖μ + u₁ s‖ * ‖lamI₁ s‖ := by simp [norm_mul]
        _ ≤ max M₂ 0 * w s + (|μ| + |u₁max|) * w s := by gcongr
        _ = (max M₂ 0 + |μ| + |u₁max|) * w s := by ring
    have hgI₂_b : ‖gI₂ s‖ ≤ (max M₂ 0 + |γ|) * w s := by
      calc ‖gI₂ s‖ ≤ ‖β * S s * (lamS s - lamI₁ s)‖ + ‖γ * lamI₂ s‖ := norm_add_le _ _
        _ = ‖β * S s‖ * ‖lamS s - lamI₁ s‖ + |γ| * ‖lamI₂ s‖ := by
            simp [norm_mul, Real.norm_eq_abs]
        _ ≤ max M₂ 0 * w s + |γ| * w s := by gcongr
        _ = (max M₂ 0 + |γ|) * w s := by ring
    calc ‖gS s‖ + ‖gI₁ s‖ + ‖gI₂ s‖
      _ ≤ max M₁ 0 * w s + (max M₂ 0 + |μ| + |u₁max|) * w s + (max M₂ 0 + |γ|) * w s := by linarith
      _ = K * w s := by simp only [K]; ring
  have hle_int : ∀ t ∈ Icc a T, w t ≤ 0 + ∫ s in t..T, K * w s := by
    intro t ht; have hsub_t : Icc t T ⊆ Icc a T := Icc_subset_Icc_left ht.1
    have hKw_ii : IntervalIntegrable (fun s ↦ K * w s) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        ((continuousOn_const.mul hw_cont).integrableOn_Icc.mono_set hsub_t)
    have hgS_ii : IntervalIntegrable (fun s ↦ ‖gS s‖) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hgS_int.mono_set hsub_t).norm
    have hgI₁_ii : IntervalIntegrable (fun s ↦ ‖gI₁ s‖) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hgI₁_int.mono_set hsub_t).norm
    have hgI₂_ii : IntervalIntegrable (fun s ↦ ‖gI₂ s‖) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hgI₂_int.mono_set hsub_t).norm
    have hnb {f g : ℝ → ℝ} (hf : f t = 0 - ∫ s in t..T, g s) :
        |f t| ≤ ∫ s in t..T, ‖g s‖ := by
      rw [hf, zero_sub, abs_neg, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm ht.2
    have hbS := hnb (hlamST ▸ hS_eq t ht); have hbI₁ := hnb (hlamI₁T ▸ hI₁_eq t ht)
    have hbI₂ := hnb (hlamI₂T ▸ hI₂_eq t ht)
    calc w t ≤ (∫ s in t..T, ‖gS s‖) + (∫ s in t..T, ‖gI₁ s‖) + ∫ s in t..T, ‖gI₂ s‖ := by
          dsimp only [w]; linarith
      _ = ∫ s in t..T, (‖gS s‖ + ‖gI₁ s‖ + ‖gI₂ s‖) := by
          rw [← intervalIntegral.integral_add hgS_ii hgI₁_ii,
            ← intervalIntegral.integral_add (hgS_ii.add hgI₁_ii) hgI₂_ii]
      _ ≤ 0 + ∫ s in t..T, K * w s := by
          rw [zero_add]
          exact intervalIntegral.integral_mono_ae_restrict ht.2 ((hgS_ii.add hgI₁_ii).add hgI₂_ii)
            hKw_ii (ae_restrict_of_ae_restrict_of_subset hsub_t hpt)
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hw_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ by positivity)
    hle_int
  intro t ht; have hwt := hgron t ht; simp only [zero_mul] at hwt
  refine ⟨abs_nonpos_iff.mp ?_, abs_nonpos_iff.mp ?_, abs_nonpos_iff.mp ?_⟩
  · dsimp only [w] at hwt; linarith [abs_nonneg (lamI₁ t), abs_nonneg (lamI₂ t)]
  · dsimp only [w] at hwt; linarith [abs_nonneg (lamS t), abs_nonneg (lamI₂ t)]
  · dsimp only [w] at hwt; linarith [abs_nonneg (lamS t), abs_nonneg (lamI₁ t)]

/-- Non-degeneracy of Pontryagin extremals: along any Carathéodory epidemic trajectory and
measurable admissible control on `[0, T]` (`0 < T`) with positive epidemiological parameters,
initial states, control bounds, and resource budgets, the objective multiplier `lam₀` cannot
vanish. -/
theorem lam0_ne_zero_of_isPontryaginExtremal
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {lam₀ : ℝ} {lamS lamI₁ lamI₂ : ℝ → ℝ}
    {lamU₁Star lamU₂Star : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1) (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    lam₀ ≠ 0 := by
  intro hlam0
  have hbang := ae_control_bang_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hT.le htraj hadm hext
  have hU₁_int := communityResource_eq_integral hT.le htraj hadm
  have hU₂_int := travellerResource_eq_integral hT.le htraj hadm
  have hext0 : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ 0 lamS lamI₁ lamI₂ lamU₁Star lamU₂Star := hlam0 ▸ hext
  have hext_iff := hext0; rw [isPontryaginExtremal_iff] at hext_iff
  rcases hext_iff with ⟨_, hntriv, hlamS_ac, hlamI₁_ac, hlamI₂_ac, _,
    hlamST, hlamI₁T, hlamI₂T, hlamU₁_le, hU₁_cs, hlamU₂_le, hU₂_cs, _⟩
  rcases hlamU₁_le.lt_or_eq with hlamU₁_neg | hlamU₁_zero
  · let Z : Set ℝ :=
      {t ∈ Icc 0 T | ∀ s ∈ Icc t T, lamS s = 0 ∧ lamI₁ s = 0 ∧ lamI₂ s = 0}
    have hT_mem : T ∈ Z := ⟨⟨hT.le, le_rfl⟩, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1]; exact ⟨hlamST, hlamI₁T, hlamI₂T⟩⟩
    have hZ_ne : Z.Nonempty := ⟨T, hT_mem⟩; have hZ_bdd : BddBelow Z := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₀ : ℝ := sInf Z
    have ht₀_mem : t₀ ∈ Icc 0 T := ⟨le_csInf hZ_ne fun t ht ↦ ht.1.1, csInf_le hZ_bdd hT_mem⟩
    have ht₀_gt : ∀ s ∈ Ioc t₀ T, lamS s = 0 ∧ lamI₁ s = 0 ∧ lamI₂ s = 0 := fun s hs ↦
      let ⟨_, ht'Z, ht's⟩ := (csInf_lt_iff hZ_bdd hZ_ne).mp hs.1; ht'Z.2 s ⟨ht's.le, hs.2⟩
    have ht₀_Z : t₀ ∈ Z := by
      refine ⟨ht₀_mem, fun s hs ↦ ?_⟩
      rcases hs.1.eq_or_lt with rfl | hlt
      · rcases ht₀_mem.2.eq_or_lt with hEqT | hltT
        · rw [hEqT]; exact ⟨hlamST, hlamI₁T, hlamI₂T⟩
        · have hnhds := Ioc_mem_nhdsGT hltT
          have hlim (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T))
              (hz : ∀ r ∈ Ioc t₀ T, f r = 0) : f t₀ = 0 :=
            tendsto_nhds_unique ((hf t₀ ht₀_mem).mono_of_mem_nhdsWithin (mem_of_superset hnhds
              fun r hr ↦ ⟨ht₀_mem.1.trans hr.1.le, hr.2⟩)) (tendsto_const_nhds.congr'
              (Eventually.mp hnhds (Eventually.of_forall fun r hr ↦ (hz r hr).symm)))
          exact ⟨hlim lamS (continuousOn_Icc_of_ac hT.le hlamS_ac) fun r hr ↦ (ht₀_gt r hr).1,
            hlim lamI₁ (continuousOn_Icc_of_ac hT.le hlamI₁_ac) fun r hr ↦ (ht₀_gt r hr).2.1,
            hlim lamI₂ (continuousOn_Icc_of_ac hT.le hlamI₂_ac) fun r hr ↦ (ht₀_gt r hr).2.2⟩
      · exact ht₀_gt s ⟨hlt, hs.2⟩
    have ht₀_eq_zero : t₀ = 0 := by
      by_contra ht₀_ne
      have hφ_cont : ContinuousOn (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) := by
        rw [switchingFunction1_def]
        exact continuousOn_const.sub (continuousOn_Icc_of_ac hT.le hlamI₁_ac)
      have hφ_t₀ : switchingFunction1 lamU₁Star lamI₁ t₀ < 0 := by
        rw [switchingFunction1_apply, (ht₀_Z.2 t₀ ⟨le_rfl, ht₀_mem.2⟩).2.1, sub_zero]
        exact hlamU₁_neg
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hφ_cont t₀ ht₀_mem) (Iio_mem_nhds hφ_t₀))
      let t₁ : ℝ := max 0 (t₀ - δ / 2)
      have ht₁_lt : t₁ < t₀ := max_lt (ht₀_mem.1.lt_of_ne' ht₀_ne) (by linarith)
      have ht₁_Icc : t₁ ∈ Icc 0 T := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.2⟩
      have hφ_neg_t₁ : ∀ s ∈ Icc t₁ T, switchingFunction1 lamU₁Star lamI₁ s < 0 := fun s hs ↦ by
        rcases lt_or_ge s t₀ with hlt | hge
        · refine hδ ⟨?_, ⟨ht₁_Icc.1.trans hs.1, hs.2⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
          linarith [(le_max_right 0 (t₀ - δ / 2)).trans hs.1]
        · rw [switchingFunction1_apply, (ht₀_Z.2 s ⟨hge, hs.2⟩).2.1, sub_zero]; exact hlamU₁_neg
      have hu₁_zero : ∀ᵐ s ∂volume.restrict (Icc t₁ T), u₁ s * lamU₁Star = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₁_Icc.1) hbang]
          with s hs hb; rw [hb.1.2 (hφ_neg_t₁ s hs), zero_mul]
      exact not_le_of_gt ht₁_lt (csInf_le hZ_bdd
        ⟨ht₁_Icc, costate_eq_zero_on_Icc_of_lam0_eq_zero ht₁_Icc htraj hadm hext0 hu₁_zero⟩)
    have h0_Z : (0 : ℝ) ∈ Z := ht₀_eq_zero ▸ ht₀_Z
    have hU₁T_zero : U₁ T = 0 := by
      rw [hU₁_int T ⟨hT.le, le_rfl⟩]
      have hcongr : ∀ᵐ s, s ∈ uIoc 0 T → u₁ s * I₁ s = 0 := by
        rw [uIoc_of_le hT.le]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbang] with s hb hs
        have hφs : switchingFunction1 lamU₁Star lamI₁ s < 0 := by
          rw [switchingFunction1_apply, (h0_Z.2 s (Ioc_subset_Icc_self hs)).2.1, sub_zero]
          exact hlamU₁_neg
        rw [(hb (Ioc_subset_Icc_self hs)).1.2 hφs, zero_mul]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    rw [hU₁T_zero, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hU₁_cs
    exact hU₁_cs.elim hlamU₁_neg.ne hU₁max.ne'
  · have hz_all := costate_eq_zero_on_Icc_of_lam0_eq_zero ⟨le_rfl, hT.le⟩ htraj hadm hext0
      (Eventually.of_forall fun s ↦ by rw [hlamU₁_zero, mul_zero])
    have hlamU₂_ne : lamU₂Star ≠ 0 := by
      rcases hntriv with h0 | h1 | h2 | ⟨t, ht, ht_ne⟩
      · exact absurd rfl h0
      · exact absurd hlamU₁_zero h1
      · exact h2
      · rcases hz_all t ht with ⟨hS0, hI10, hI20⟩
        rcases ht_ne with h | h | h <;> exact absurd (by assumption) h
    have hlamU₂_neg : lamU₂Star < 0 := hlamU₂_le.lt_of_ne hlamU₂_ne
    have hU₂T_zero : U₂ T = 0 := by
      rw [hU₂_int T ⟨hT.le, le_rfl⟩]
      have hcongr : ∀ᵐ s, s ∈ uIoc 0 T → θ * u₂ s = 0 := by
        rw [uIoc_of_le hT.le]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbang] with s hb hs
        have hφ2s : switchingFunction2 p lamU₂Star lamI₂ s < 0 := by
          rw [switchingFunction2_apply, (hz_all s (Ioc_subset_Icc_self hs)).2.2, mul_zero, sub_zero]
          exact hlamU₂_neg
        rw [(hb (Ioc_subset_Icc_self hs)).2.2 hφ2s, mul_zero]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    rw [hU₂T_zero, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hU₂_cs
    exact hU₂_cs.elim hlamU₂_neg.ne hU₂max.ne'

/-- Strict positivity `0 < lam₀` of the objective multiplier along any Pontryagin extremal under
standing positivity of the model parameters, initial conditions, bounds, and horizon `T`. -/
theorem lam0_pos_of_isPontryaginExtremal
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {lam₀ : ℝ} {lamS lamI₁ lamI₂ : ℝ → ℝ}
    {lamU₁Star lamU₂Star : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    0 < lam₀ := by
  have hne := lam0_ne_zero_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  rw [isPontryaginExtremal_iff] at hext; exact hext.1.lt_of_ne' hne

/-- Rescaling all multipliers `(lam₀, lamS, lamI₁, lamI₂, lamU₁Star, lamU₂Star)` by `lam₀⁻¹` for
any non-degenerate `Papers.arxiv_2608_08956.IsPontryaginExtremal` (`lam₀ ≠ 0`) produces a
normalized `Papers.arxiv_2608_08956.IsPontryaginExtremal` with objective multiplier `1`. -/
theorem isPontryaginExtremal_normalize_lam0
    {β μ θ p γ u₁max u₂max U₁max U₂max T : ℝ}
    {S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {lam₀ : ℝ} {lamS lamI₁ lamI₂ : ℝ → ℝ}
    {lamU₁Star lamU₂Star : ℝ}
    (hlam₀ : lam₀ ≠ 0)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ 1
      (fun t ↦ lam₀⁻¹ * lamS t) (fun t ↦ lam₀⁻¹ * lamI₁ t) (fun t ↦ lam₀⁻¹ * lamI₂ t)
      (lam₀⁻¹ * lamU₁Star) (lam₀⁻¹ * lamU₂Star) := by
  rw [isPontryaginExtremal_iff] at hext ⊢
  rcases hext with ⟨hlam0_nn, _, hS_ac, hI₁_ac, hI₂_ac, hadj,
    hST, hI₁T, hI₂T, hU₁_le, hU₁_cs, hU₂_le, hU₂_cs, hmax⟩
  have hinv_nn : 0 ≤ lam₀⁻¹ := inv_nonneg.mpr hlam0_nn
  have hpsi : ∀ s, costatePsi 1 (lam₀⁻¹ * lamS s) (lam₀⁻¹ * lamI₁ s) =
      lam₀⁻¹ * costatePsi lam₀ (lamS s) (lamI₁ s) := fun s ↦ by
    simp only [costatePsi_apply]; linear_combination -(inv_mul_cancel₀ hlam₀)
  refine ⟨zero_le_one, Or.inl one_ne_zero,
    hS_ac.const_mul lam₀⁻¹, hI₁_ac.const_mul lam₀⁻¹, hI₂_ac.const_mul lam₀⁻¹,
    ?_, by simp [hST], by simp [hI₁T], by simp [hI₂T],
    mul_nonpos_of_nonneg_of_nonpos hinv_nn hU₁_le, by rw [mul_assoc, hU₁_cs, mul_zero],
    mul_nonpos_of_nonneg_of_nonpos hinv_nn hU₂_le, by rw [mul_assoc, hU₂_cs, mul_zero], ?_⟩
  · filter_upwards [hadj] with t hd
    exact ⟨(hd.1.const_mul lam₀⁻¹).congr_deriv (by rw [hpsi]; ring),
      (hd.2.1.const_mul lam₀⁻¹).congr_deriv (by rw [hpsi]; ring),
      (hd.2.2.const_mul lam₀⁻¹).congr_deriv (by rw [hpsi]; ring)⟩
  · filter_upwards [hmax] with t hm v₁ hv₁ v₂ hv₂
    have hscale (w₁ w₂ : ℝ) :
        epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) w₁ w₂
          1 (lam₀⁻¹ * lamS t) (lam₀⁻¹ * lamI₁ t) (lam₀⁻¹ * lamI₂ t)
          (lam₀⁻¹ * lamU₁Star) (lam₀⁻¹ * lamU₂Star) =
        lam₀⁻¹ * epidemicHamiltonian β μ θ p γ (S t) (I₁ t) (I₂ t) w₁ w₂
          lam₀ (lamS t) (lamI₁ t) (lamI₂ t) lamU₁Star lamU₂Star := by
      simp only [epidemicHamiltonian_apply, hpsi]; ring
    rw [hscale, hscale]; exact mul_le_mul_of_nonneg_left (hm v₁ hv₁ v₂ hv₂) hinv_nn

/-! ### 3. Differential cancellation identity for `β * S * costatePsi` -/

/-- Almost-everywhere derivative identity along any Carathéodory epidemic trajectory and Pontryagin
extremal: the `β² S (I₁ + I₂) Ψ` terms in `d/dt (β S Ψ)` cancel identically, leaving
`-β * S(t) * d/dt lamI₁(t)`. -/
theorem ae_hasDerivAt_beta_mul_susceptible_mul_costatePsi
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {lam₀ : ℝ} {lamS lamI₁ lamI₂ : ℝ → ℝ}
    {lamU₁Star lamU₂Star : ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ β * S s * costatePsi lam₀ (lamS s) (lamI₁ s))
        (-β * S t * (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + μ * lamI₁ t +
          u₁ t * (lamI₁ t - lamU₁Star))) t := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rw [isPontryaginExtremal_iff] at hext
  filter_upwards [htraj.2.2.2.2.2.2.2.2.2.2, hext.2.2.2.2.2.1] with t hd_st hd_adj
  have hdS := hd_st.1; rw [susceptibleRate_apply] at hdS
  have hdPsi : HasDerivAt (fun s ↦ costatePsi lam₀ (lamS s) (lamI₁ s))
      (β * (I₁ t + I₂ t) * costatePsi lam₀ (lamS t) (lamI₁ t) -
        (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + μ * lamI₁ t +
          u₁ t * (lamI₁ t - lamU₁Star))) t := by
    simpa only [costatePsi_apply, zero_add] using
      ((hasDerivAt_const t lam₀).fun_add hd_adj.1).fun_sub hd_adj.2.1
  exact ((hdS.const_mul β).mul hdPsi).congr_deriv (by ring)

/-- On any nontrivial subinterval `[a, b] ⊆ [0, T]` (`a < b`) on which `u₁` and `u₂` are
continuous, the state curves `S, I₁, I₂`, the costates `lamS, lamI₁, lamI₂`, and the product
`s ↦ β * S s * costatePsi lam₀ (lamS s) (lamI₁ s)` are `C¹` on `[a, b]`, with derivative
`-β * S(t) * lamI₁'(t)`. -/
theorem contDiffOn_and_deriv_beta_susceptible_psi_of_continuousOn
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ a b : ℝ}
    {S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {lam₀ : ℝ} {lamS lamI₁ lamI₂ : ℝ → ℝ}
    {lamU₁Star lamU₂Star : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 T)
    (hu₁ : ContinuousOn u₁ (Icc a b)) (hu₂ : ContinuousOn u₂ (Icc a b))
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ContDiffOn ℝ 1 S (Icc a b) ∧
      ContDiffOn ℝ 1 I₁ (Icc a b) ∧
      ContDiffOn ℝ 1 I₂ (Icc a b) ∧
      ContDiffOn ℝ 1 lamS (Icc a b) ∧
      ContDiffOn ℝ 1 lamI₁ (Icc a b) ∧
      ContDiffOn ℝ 1 lamI₂ (Icc a b) ∧
      ContDiffOn ℝ 1 (fun s ↦ β * S s * costatePsi lam₀ (lamS s) (lamI₁ s)) (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ β * S s * costatePsi lam₀ (lamS s) (lamI₁ s))
          (-β * S t * derivWithin lamI₁ (Icc a b) t) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b,
        HasDerivAt (fun s ↦ β * S s * costatePsi lam₀ (lamS s) (lamI₁ s))
          (-β * S t * deriv lamI₁ t) t) := by
  have had_prod := ae_hasDerivAt_beta_mul_susceptible_mul_costatePsi htraj hext
  have hT : 0 ≤ T := (hsub ⟨le_rfl, hab.le⟩).1.trans (hab.le.trans (hsub ⟨hab.le, le_rfl⟩).2)
  have husub : uIcc a b ⊆ uIcc 0 T := by rwa [uIcc_of_le hab.le, uIcc_of_le hT]
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rw [isPontryaginExtremal_iff] at hext
  rcases htraj with ⟨_, _, _, _, _, hS_ac, hI₁_ac, hI₂_ac, _, _, hd_st⟩
  rcases hext with ⟨_, _, hlamS_ac, hlamI₁_ac, hlamI₂_ac, hd_adj, _⟩
  have hS_c := (continuousOn_Icc_of_ac hT hS_ac).mono hsub
  have hI₁_c := (continuousOn_Icc_of_ac hT hI₁_ac).mono hsub
  have hI₂_c := (continuousOn_Icc_of_ac hT hI₂_ac).mono hsub
  have hlamI₁_c := (continuousOn_Icc_of_ac hT hlamI₁_ac).mono hsub
  have hpsi_c : ContinuousOn (fun s ↦ costatePsi lam₀ (lamS s) (lamI₁ s)) (Icc a b) := by
    simp only [costatePsi_apply]
    exact (continuousOn_const.add ((continuousOn_Icc_of_ac hT hlamS_ac).mono hsub)).sub hlamI₁_c
  have hcS := contDiffOn_one_and_deriv_of_ac hab (hS_ac.mono husub)
    ((continuousOn_const.mul hS_c).mul (hI₁_c.add hI₂_c))
    ((ae_restrict_of_ae_restrict_of_subset hsub hd_st).mono fun _ h ↦ by
      simpa only [susceptibleRate_apply, Pi.mul_apply, Pi.add_apply] using h.1)
  have hcI₁ := contDiffOn_one_and_deriv_of_ac hab (hI₁_ac.mono husub)
    (((continuousOn_const.mul hS_c).mul (hI₁_c.add hI₂_c)).sub
      ((continuousOn_const.add hu₁).mul hI₁_c))
    ((ae_restrict_of_ae_restrict_of_subset hsub hd_st).mono fun _ h ↦ by
      simpa only [communityInfectedRate_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply] using
        h.2.1)
  have hcI₂ := contDiffOn_one_and_deriv_of_ac hab (hI₂_ac.mono husub)
    ((continuousOn_const.mul (continuousOn_const.sub hu₂)).sub (continuousOn_const.mul hI₂_c))
    ((ae_restrict_of_ae_restrict_of_subset hsub hd_st).mono fun _ h ↦ by
      simpa only [travellerInfectedRate_apply, Pi.sub_apply, Pi.mul_apply] using h.2.2.1)
  have hclamS := contDiffOn_one_and_deriv_of_ac hab (hlamS_ac.mono husub)
    ((continuousOn_const.mul (hI₁_c.add hI₂_c)).mul hpsi_c)
    ((ae_restrict_of_ae_restrict_of_subset hsub hd_adj).mono fun _ h ↦ h.1)
  let g_lamI₁ : ℝ → ℝ := fun s ↦
    β * S s * costatePsi lam₀ (lamS s) (lamI₁ s) + μ * lamI₁ s + u₁ s * (lamI₁ s - lamU₁Star)
  have hg_lamI₁_c : ContinuousOn g_lamI₁ (Icc a b) :=
    (((continuousOn_const.mul hS_c).mul hpsi_c).add (continuousOn_const.mul hlamI₁_c)).add
      (hu₁.mul (hlamI₁_c.sub continuousOn_const))
  have hclamI₁ := contDiffOn_one_and_deriv_of_ac hab (hlamI₁_ac.mono husub) hg_lamI₁_c
    ((ae_restrict_of_ae_restrict_of_subset hsub hd_adj).mono fun _ h ↦ h.2.1)
  have hclamI₂ := contDiffOn_one_and_deriv_of_ac hab (hlamI₂_ac.mono husub)
    (((continuousOn_const.mul hS_c).mul hpsi_c).add
      (continuousOn_const.mul ((continuousOn_Icc_of_ac hT hlamI₂_ac).mono hsub)))
    ((ae_restrict_of_ae_restrict_of_subset hsub hd_adj).mono fun _ h ↦ h.2.2)
  have hpsi_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ costatePsi lam₀ (lamS s) (lamI₁ s)) 0 T := by
    simpa only [costatePsi_apply] using ((ac_const lam₀ 0 T).fun_add hlamS_ac).fun_sub hlamI₁_ac
  have hcprod := contDiffOn_one_and_deriv_of_ac hab (((hS_ac.const_mul β).mul hpsi_ac).mono husub)
    ((continuousOn_const.mul hS_c).mul hg_lamI₁_c)
    (ae_restrict_of_ae_restrict_of_subset hsub had_prod)
  refine ⟨hcS.1, hcI₁.1, hcI₂.1, hclamS.1, hclamI₁.1, hclamI₂.1, hcprod.1,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hclamI₁.2.2.1 t ht]; exact hcprod.2.1 t ht
  · rw [(hclamI₁.2.2.2 t ht).deriv]; exact hcprod.2.2.2 t ht

/-! ### 4. Community control `u₁` single-switch bang-bang structure -/

private lemma ae_hasDerivAt_posPart_zero {f : ℝ → ℝ} {t d : ℝ}
    (hft : f t = 0) (hd : HasDerivAt (fun s ↦ max (f s) 0) d t) : d = 0 := by
  have hmin : IsLocalMin (fun s ↦ max (f s) 0) t :=
    Eventually.of_forall fun s ↦ by
      change max (f t) 0 ≤ max (f s) 0
      rw [hft, max_self]
      exact le_max_right _ _
  exact hmin.hasDerivAt_eq_zero hd

private lemma exists_switch_time_of_strictAntiOn_and_ae_bang
    {uMax lamUStar U_T UMax T : ℝ} {φf uf : ℝ → ℝ} (hT : 0 < T) (hUMax : 0 < UMax)
    (hφ_c : ContinuousOn φf (Icc 0 T)) (hanti : StrictAntiOn φf (Icc 0 T))
    (hφT_eq : φf T = lamUStar) (hlamU_le : lamUStar ≤ 0) (hcs : lamUStar * (U_T - UMax) = 0)
    (hbang : ∀ᵐ t ∂volume.restrict (Icc 0 T), (0 < φf t → uf t = uMax) ∧ (φf t < 0 → uf t = 0))
    (hU_zero_of_neg : (∀ t ∈ Ioc 0 T, φf t < 0) → U_T = 0) :
    ∃ τ ∈ Icc 0 T,
      0 < τ ∧ (uf =ᵐ[volume.restrict (Icc 0 T)] bangBangControl uMax τ) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (t < τ → uf t = uMax) ∧ (τ < t → uf t = 0)) ∧
      (τ < T → U_T = UMax) := by
  have hφT_le : φf T ≤ 0 := hφT_eq ▸ hlamU_le
  have h_tau : ∃ τ ∈ Icc 0 T,
      (∀ t ∈ Icc 0 T, t < τ → 0 < φf t) ∧ (∀ t ∈ Icc 0 T, τ < t → φf t < 0) ∧
      (τ < T → φf τ = 0) := by
    by_cases hφ0 : φf 0 ≤ 0
    · exfalso
      rcases hlamU_le.lt_or_eq with hlam_neg | hlam_zero
      · have hU0 := hU_zero_of_neg fun t ht ↦
          (hanti ⟨le_rfl, hT.le⟩ (Ioc_subset_Icc_self ht) ht.1).trans_le hφ0
        rw [hU0, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hcs
        exact hcs.elim hlam_neg.ne hUMax.ne'
      · have h0lt : φf T < φf 0 := hanti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
        linarith [hφT_eq, hlam_zero]
    · obtain ⟨τ, hτ_mem, hτ_eq⟩ :=
        intermediate_value_Icc' hT.le hφ_c ⟨hφT_le, (lt_of_not_ge hφ0).le⟩
      exact ⟨τ, hτ_mem, fun t ht hlt ↦ hτ_eq ▸ hanti ht hτ_mem hlt,
        fun t ht hgt ↦ hτ_eq ▸ hanti hτ_mem ht hgt, fun _ ↦ hτ_eq⟩
  obtain ⟨τ, hτ_mem, hlt_pos, hgt_neg, hτ_zero⟩ := h_tau
  have hτ_pos : 0 < τ := by
    by_contra hnot
    have hτ0 : τ = 0 := le_antisymm (le_of_not_gt hnot) hτ_mem.1
    subst hτ0
    have hφ_neg : ∀ t ∈ Ioc 0 T, φf t < 0 := fun t ht ↦ hgt_neg t (Ioc_subset_Icc_self ht) ht.1
    rcases hlamU_le.lt_or_eq with hlam_neg | hlam_zero
    · rw [hU_zero_of_neg hφ_neg, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hcs
      exact hcs.elim hlam_neg.ne hUMax.ne'
    · have hTneg := hφ_neg T ⟨hT, le_rfl⟩; linarith [hφT_eq, hlam_zero]
  have h_ae_imp : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (t < τ → uf t = uMax) ∧ (τ < t → uf t = 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hbang] with t ht hb
    exact ⟨fun hlt ↦ hb.1 (hlt_pos t ht hlt), fun hgt ↦ hb.2 (hgt_neg t ht hgt)⟩
  have h_ae_eq : uf =ᵐ[volume.restrict (Icc 0 T)] bangBangControl uMax τ := by
    have hne : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ≠ τ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ τ by simp [ae_iff, measure_singleton]] with t ht _
      exact ht
    filter_upwards [h_ae_imp, hne] with t htimp htne
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · rw [bangBangControl_of_lt hlt]; exact htimp.1 hlt
    · rw [bangBangControl_of_ge hgt.le]; exact htimp.2 hgt
  refine ⟨τ, hτ_mem, hτ_pos, h_ae_eq, h_ae_imp, fun hτ_lt ↦ ?_⟩
  have hlamU_neg : lamUStar < 0 := hφT_eq ▸ (hτ_zero hτ_lt ▸ hanti hτ_mem ⟨hT.le, le_rfl⟩ hτ_lt)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_left hlamU_neg.ne)

private lemma switch_time_unique_of_ae_bangBang {uMax T τ τ' : ℝ}
    (huMax : 0 < uMax) (hτ : τ ∈ Icc 0 T) (hτ' : τ' ∈ Icc 0 T)
    (heq : bangBangControl uMax τ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl uMax τ') :
    τ = τ' := by
  by_contra hne
  have hsub : Ioo (min τ τ') (max τ τ') ⊆ Icc 0 T := fun t ht ↦
    ⟨(le_min hτ.1 hτ'.1).trans ht.1.le, ht.2.le.trans (max_le hτ.2 hτ'.2)⟩
  have hvol_pos : 0 < volume (Ioo (min τ τ') (max τ τ')) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (min_lt_max.mpr hne))
  have h_empty : ∀ᵐ t ∂volume.restrict (Ioo (min τ τ') (max τ τ')), False := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub heq] with t ht heq_t
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
      rw [bangBangControl_of_ge ht.1.le, bangBangControl_of_lt ht.2] at heq_t
      exact huMax.ne heq_t
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at ht
      rw [bangBangControl_of_lt ht.2, bangBangControl_of_ge ht.1.le] at heq_t
      exact huMax.ne' heq_t
  have h0 : volume (Ioo (min τ τ') (max τ τ')) = 0 := by
    rw [← Measure.restrict_apply_self, measure_mono_null (fun _ _ ↦ id) h_empty]
  exact hvol_pos.ne' h0

private lemma integral_bangBangControl_eq {uMax τ T : ℝ} (hτ : τ ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..T, bangBangControl uMax τ s = uMax * τ := by
  have hii (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable (bangBangControl uMax τ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_const (C := |uMax|) (hs := measure_Icc_lt_top.ne)).mono'
        ((isPiecewiseContinuousOn_bangBangControl uMax τ a b).aestronglyMeasurable hab) <| by
        filter_upwards with s
        by_cases hs : s < τ
        · simp [hs]
        · simp [le_of_not_gt hs])
  have h1 : ∫ s in (0 : ℝ)..τ, bangBangControl uMax τ s = uMax * τ := by
    have hc : ∀ᵐ s, s ∈ uIoc 0 τ → bangBangControl uMax τ s = uMax := by
      rw [uIoc_of_le hτ.1]
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ τ by simp [ae_iff, measure_singleton]] with s hne hs
      exact bangBangControl_of_lt (hs.2.lt_of_ne hne)
    rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm]
  have h2 : ∫ s in τ..T, bangBangControl uMax τ s = 0 := by
    have hc : ∀ᵐ s, s ∈ uIoc τ T → bangBangControl uMax τ s = 0 := by
      rw [uIoc_of_le hτ.2]; filter_upwards with s hs; exact bangBangControl_of_ge hs.1.le
    rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 τ hτ.1) (hii τ T hτ.2),
    h1, h2, add_zero]


section SwitchingTheorems

variable {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
  {S I₁ I₂ U₁ U₂ u₁ u₂ : ℝ → ℝ} {lam₀ : ℝ} {lamS lamI₁ lamI₂ : ℝ → ℝ}
  {lamU₁Star lamU₂Star : ℝ}

/-- Along any Pontryagin extremal, the product `φ₁(t) * u₁(t)` equals `u₁max * max (φ₁(t)) 0`
almost everywhere on `[0, T]`. -/
theorem ae_switchingFunction1_mul_control1 (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀)
    (hI₂₀ : 0 < I₂₀) (hT : 0 ≤ T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), switchingFunction1 lamU₁Star lamI₁ t * u₁ t =
      u₁max * max (switchingFunction1 lamU₁Star lamI₁ t) 0 := by
  filter_upwards [ae_control_bang_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext] with t ht
  rcases lt_trichotomy (switchingFunction1 lamU₁Star lamI₁ t) 0 with hlt | heq | hgt
  · rw [ht.1.2 hlt, mul_zero, max_eq_right hlt.le, mul_zero]
  · rw [heq, zero_mul, max_self, mul_zero]
  · rw [ht.1.1 hgt, max_eq_left hgt.le, mul_comm]

/-- `C¹([0, T])` regularity and first-order derivative formula for the community switching
function `φ₁(t) = lamU₁Star - lamI₁(t)`. -/
theorem contDiffOn_switchingFunction1 (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀)
    (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    let φ₁ := switchingFunction1 lamU₁Star lamI₁
    let w₁ : ℝ → ℝ := fun t ↦ -β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) -
      μ * lamU₁Star + μ * φ₁ t + u₁max * max (φ₁ t) 0
    ContDiffOn ℝ 1 φ₁ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt φ₁ (w₁ t) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, derivWithin φ₁ (Icc 0 T) t = w₁ t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt φ₁ (w₁ t) t) := by
  intro φ₁ w₁
  have hprod := ae_switchingFunction1_mul_control1 hβ hθ hp hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hT.le htraj hadm hext
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj; rw [isPontryaginExtremal_iff] at hext
  rcases htraj with ⟨_, _, _, _, _, hS_ac, _, _, _, _, _⟩
  rcases hext with ⟨_, _, hlamS_ac, hlamI₁_ac, _, hadj, _⟩
  have hφ₁_ac : AbsolutelyContinuousOnInterval φ₁ 0 T := by
    change AbsolutelyContinuousOnInterval (fun t ↦ lamU₁Star - lamI₁ t) 0 T
    exact (ac_const lamU₁Star 0 T).fun_sub hlamI₁_ac
  have hφ₁_c := continuousOn_Icc_of_ac hT.le hφ₁_ac
  have hpsi_c : ContinuousOn (fun t ↦ costatePsi lam₀ (lamS t) (lamI₁ t)) (Icc 0 T) := by
    simp only [costatePsi_apply]
    exact (continuousOn_const.add (continuousOn_Icc_of_ac hT.le hlamS_ac)).sub
      (continuousOn_Icc_of_ac hT.le hlamI₁_ac)
  have hw₁_c : ContinuousOn w₁ (Icc 0 T) :=
    ((((continuousOn_const.mul (continuousOn_Icc_of_ac hT.le hS_ac)).mul hpsi_c).sub
      continuousOn_const).add (continuousOn_const.mul hφ₁_c)).add
      (continuousOn_const.mul (hφ₁_c.sup continuousOn_const))
  have hd_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt φ₁ (w₁ t) t := by
    filter_upwards [hadj, hprod] with t hd h16
    have hdφ : HasDerivAt φ₁ (-(β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) +
        μ * lamI₁ t + u₁ t * (lamI₁ t - lamU₁Star))) t := by
      change HasDerivAt (fun s ↦ lamU₁Star - lamI₁ s) _ t
      simpa only [zero_sub] using (hasDerivAt_const t lamU₁Star).fun_sub hd.2.1
    refine hdφ.congr_deriv ?_
    have hrew : u₁ t * (lamI₁ t - lamU₁Star) = -(φ₁ t * u₁ t) := by
      simp only [φ₁, switchingFunction1_apply]; ring
    have hsub : μ * lamI₁ t = μ * lamU₁Star - μ * φ₁ t := by
      simp only [φ₁, switchingFunction1_apply]; ring
    rw [hrew, h16, hsub]; simp only [w₁]; ring
  exact contDiffOn_one_and_deriv_of_ac hT hφ₁_ac hw₁_c hd_ae

/-- Exponential integral representation for the derivative `w₁ = φ₁'` on `[0, T]`:
`w₁(t) = w₁(T) * exp (-∫ s in t..T, (μ + (if 0 < φ₁ s then u₁max else 0) - β * S s))`. -/
theorem deriv_switchingFunction1_eq_exp_integral (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀)
    (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    let φ₁ := switchingFunction1 lamU₁Star lamI₁
    let A : ℝ → ℝ := fun s ↦ μ + (if 0 < φ₁ s then u₁max else 0) - β * S s
    ∀ t ∈ Icc 0 T, derivWithin φ₁ (Icc 0 T) t =
      derivWithin φ₁ (Icc 0 T) T * Real.exp (-∫ s in t..T, A s) := by
  intro φ₁ A
  have hc1 := contDiffOn_switchingFunction1 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  dsimp only at hc1
  let w₁ : ℝ → ℝ := fun t ↦ -β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) -
    μ * lamU₁Star + μ * φ₁ t + u₁max * max (φ₁ t) 0
  have had_prod := ae_hasDerivAt_beta_mul_susceptible_mul_costatePsi htraj hext
  have hbang := ae_control_bang_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hT.le htraj hadm hext
  have htraj_cp := htraj; rw [isCaratheodoryEpidemicTrajectory_iff] at htraj_cp
  have hext_cp := hext; rw [isPontryaginExtremal_iff] at hext_cp
  rcases htraj_cp with ⟨_, _, _, _, _, hS_ac, _, _, _, _, _⟩
  rcases hext_cp with ⟨_, _, hlamS_ac, hlamI₁_ac, _, _, _⟩
  have hS_c := continuousOn_Icc_of_ac hT.le hS_ac
  have hφ₁_ac : AbsolutelyContinuousOnInterval φ₁ 0 T := by
    change AbsolutelyContinuousOnInterval (fun t ↦ lamU₁Star - lamI₁ t) 0 T
    exact (ac_const lamU₁Star 0 T).fun_sub hlamI₁_ac
  have hpsi_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ costatePsi lam₀ (lamS t) (lamI₁ t)) 0 T := by
    simpa only [costatePsi_apply] using ((ac_const lam₀ 0 T).fun_add hlamS_ac).fun_sub hlamI₁_ac
  have hmax_lip : LipschitzWith 1 (fun z : ℝ ↦ max z 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
      · simp [hx, hy]
      · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
          abs_of_nonneg (by linarith)]; linarith
      · simp [hx, hy]
  have hmax_ac := hmax_lip.comp_absolutelyContinuousOnInterval hφ₁_ac
  have hw₁_ac : AbsolutelyContinuousOnInterval w₁ 0 T :=
    (((hS_ac.const_mul (-β)).mul hpsi_ac).fun_sub (ac_const (μ * lamU₁Star) 0 T)).fun_add
      (hφ₁_ac.const_mul μ) |>.fun_add (hmax_ac.const_mul u₁max)
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)) := by
    let φ₁Map : C(Icc 0 T, ℝ) := ⟨fun x ↦ φ₁ x,
      (continuousOn_Icc_of_ac hT.le hφ₁_ac).comp_continuous continuous_subtype_val Subtype.prop⟩
    let φ₁Ext : ℝ → ℝ := IccExtend hT.le φ₁Map
    have hExt_cont : Continuous φ₁Ext := φ₁Map.continuous.Icc_extend'
    have hind_meas : AEStronglyMeasurable (fun s ↦ (φ₁Ext ⁻¹' Ioi (0 : ℝ)).indicator
        (fun _ ↦ u₁max) s) (volume.restrict (Icc 0 T)) :=
      (aestronglyMeasurable_const (b := u₁max)).indicator
        (isOpen_Ioi.preimage hExt_cont).measurableSet
    have h_ind : AEStronglyMeasurable (fun s ↦ if 0 < φ₁ s then u₁max else 0)
        (volume.restrict (Icc 0 T)) := hind_meas.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hEq : φ₁Ext s = φ₁ s := IccExtend_of_mem hT.le φ₁Map hs
      by_cases hpos : 0 < φ₁ s <;> simp [Set.indicator, hEq, hpos])
    exact (aestronglyMeasurable_const.add h_ind).sub
      ((continuousOn_const.mul hS_c).aestronglyMeasurable measurableSet_Icc)
  obtain ⟨MS, hMS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_c
  have hA_ii : IntervalIntegrable A volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr <| (integrableOn_const
      (C := |μ| + |u₁max| + |β| * max MS 0) (hs := measure_Icc_lt_top.ne)).mono' hA_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hif : |if 0 < φ₁ s then u₁max else 0| ≤ |u₁max| := by split_ifs <;> simp [abs_nonneg]
    have hS_b : |β * S s| ≤ |β| * max MS 0 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hMS s hs).trans (le_max_left MS 0)) (abs_nonneg _)
    rw [Real.norm_eq_abs]; dsimp only [A]
    calc |μ + (if 0 < φ₁ s then u₁max else 0) - β * S s|
      _ ≤ |μ| + |if 0 < φ₁ s then u₁max else 0| + |β * S s| := by grw [abs_sub, abs_add_le]
      _ ≤ |μ| + |u₁max| + |β| * max MS 0 := by linarith
  let K : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, A s
  let z : ℝ → ℝ := fun t ↦ w₁ t * Real.exp (-K t)
  have hz_ac : AbsolutelyContinuousOnInterval z 0 T :=
    hw₁_ac.mul ((hA_ii.absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc).neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hmax_ae_diff : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      DifferentiableAt ℝ (fun s ↦ max (φ₁ s) 0) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hmax_ac.ae_differentiableAt] with t ht hm; exact ht (uIcc_of_le hT.le ▸ hm)
  have hz_zero : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt z 0 t := by
    rw [uIcc_of_le hT.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp had_prod,
      (ae_restrict_iff' measurableSet_Icc).mp hmax_ae_diff,
      (ae_restrict_iff' measurableSet_Icc).mp hbang,
      IntervalIntegrable.ae_hasDerivAt_integral hA_ii,
      show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton],
      show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with
      t hdp hdmax hbt htK ht0 htT ht_mem
    have ht_Ioo : t ∈ Ioo 0 T := ⟨ht_mem.1.lt_of_ne' ht0, ht_mem.2.lt_of_ne htT⟩
    have hdφ : HasDerivAt φ₁ (w₁ t) t := hc1.2.2.2 t ht_Ioo
    have hmax_deriv : HasDerivAt (fun s ↦ max (φ₁ s) 0)
        ((if 0 < φ₁ t then (1 : ℝ) else 0) * w₁ t) t := by
      rcases lt_trichotomy (φ₁ t) 0 with hlt | heq | hgt
      · have hev : (fun s ↦ max (φ₁ s) 0) =ᶠ[𝓝 t] fun _ ↦ 0 := by
          filter_upwards [(hdφ.continuousAt.tendsto) (Iio_mem_nhds hlt)] with s hs
          exact max_eq_right (le_of_lt hs)
        simpa [not_lt.mpr hlt.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have hd0 : HasDerivAt (fun s ↦ max (φ₁ s) 0) 0 t := by
          have h1 := (hdmax ht_mem).hasDerivAt; rwa [ae_hasDerivAt_posPart_zero heq h1] at h1
        simpa [heq, lt_irrefl] using hd0
      · have hev : (fun s ↦ max (φ₁ s) 0) =ᶠ[𝓝 t] φ₁ := by
          filter_upwards [(hdφ.continuousAt.tendsto) (Ioi_mem_nhds hgt)] with s hs
          exact max_eq_left (le_of_lt hs)
        simpa [hgt] using hdφ.congr_of_eventuallyEq hev
    have hcoeff : β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + μ * lamI₁ t +
        u₁ t * (lamI₁ t - lamU₁Star) = -w₁ t := by
      have h16 : φ₁ t * u₁ t = u₁max * max (φ₁ t) 0 := by
        rcases lt_trichotomy (φ₁ t) 0 with hlt | heq | hgt
        · rw [(hbt ht_mem).1.2 hlt, mul_zero, max_eq_right hlt.le, mul_zero]
        · rw [heq, zero_mul, max_self, mul_zero]
        · rw [(hbt ht_mem).1.1 hgt, max_eq_left hgt.le, mul_comm]
      have hrew : u₁ t * (lamI₁ t - lamU₁Star) = -(φ₁ t * u₁ t) := by
        simp only [φ₁, switchingFunction1_apply]; ring
      have hsub : μ * lamI₁ t = μ * lamU₁Star - μ * φ₁ t := by
        simp only [φ₁, switchingFunction1_apply]; ring
      rw [hrew, h16, hsub]; dsimp only [w₁]; ring
    have hdw₁ : HasDerivAt w₁ (A t * w₁ t) t := by
      have h1 := ((((hdp ht_mem).const_mul (-1)).fun_sub
        (hasDerivAt_const t (μ * lamU₁Star))).fun_add (hdφ.const_mul μ)).fun_add
        (hmax_deriv.const_mul u₁max)
      have heq_w : (fun i ↦ -1 * (β * S i * costatePsi lam₀ (lamS i) (lamI₁ i)) -
          μ * lamU₁Star + μ * φ₁ i + u₁max * max (φ₁ i) 0) = w₁ := by
        ext i; dsimp only [w₁]; ring
      rw [heq_w] at h1; refine h1.congr_deriv ?_; rw [hcoeff]; dsimp only [A]; split_ifs <;> ring
    exact (hdw₁.mul (htK (uIcc_of_le hT.le ▸ ht_mem) 0 left_mem_uIcc).neg.exp).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  obtain ⟨C, hC⟩ := hz_ac.const_of_ae_hasDerivAt_zero hz_zero
  intro t ht
  have hzt : z t = z T := (hC t (uIcc_of_le hT.le ▸ ht)).trans (hC T right_mem_uIcc).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hA_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2))
    (hA_ii.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hT.le]; exact Icc_subset_Icc_left ht.1))
  have hKdiff : K T - K t = ∫ s in t..T, A s := by dsimp only [K]; linarith
  rw [hc1.2.2.1 t ht, hc1.2.2.1 T ⟨hT.le, le_rfl⟩]
  calc w₁ t = (w₁ t * Real.exp (-K t)) * Real.exp (K t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = (w₁ T * Real.exp (-K T)) * Real.exp (K t) := by
        simpa only [z] using congrArg (fun x ↦ x * Real.exp (K t)) hzt
    _ = w₁ T * Real.exp (-(K T - K t)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = w₁ T * Real.exp (-∫ s in t..T, A s) := by rw [hKdiff]

/-- Strict negativity of the derivative `φ₁'(t) < 0` on `[0, T]` along any Pontryagin extremal
under standing positivity assumptions. -/
theorem derivWithin_switchingFunction1_neg (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∀ t ∈ Icc 0 T, derivWithin (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) t < 0 := by
  have hlam₀_pos := lam0_pos_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hS_pos := susceptible_pos_of_trajectory hS₀ hT.le htraj
  have hc1 := contDiffOn_switchingFunction1 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  dsimp only at hc1
  have hrep := deriv_switchingFunction1_eq_exp_integral hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT
    htraj hadm hext
  have hext_cp := hext; rw [isPontryaginExtremal_iff] at hext_cp
  rcases hext_cp with ⟨_, _, _, _, _, _, hlamST, hlamI₁T, _, hlamU₁_le, _⟩
  have hwT_neg : derivWithin (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) T < 0 := by
    rw [hc1.2.2.1 T ⟨hT.le, le_rfl⟩]
    have hφT : switchingFunction1 lamU₁Star lamI₁ T = lamU₁Star := by
      simp [switchingFunction1_apply, hlamI₁T]
    have hpsiT : costatePsi lam₀ (lamS T) (lamI₁ T) = lam₀ := by
      simp [costatePsi_apply, hlamST, hlamI₁T]
    rw [hφT, hpsiT, max_eq_right hlamU₁_le]
    nlinarith [mul_pos (mul_pos hβ (hS_pos T ⟨hT.le, le_rfl⟩)) hlam₀_pos]
  intro t ht; rw [hrep t ht]; exact mul_neg_of_neg_of_pos hwT_neg (Real.exp_pos _)

/-- Strict antitonicity of the community switching function `φ₁` on `[0, T]` along any
Pontryagin extremal. -/
theorem strictAntiOn_switchingFunction1 (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    StrictAntiOn (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) := by
  have hc1 := contDiffOn_switchingFunction1 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hneg := derivWithin_switchingFunction1_neg hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 T) hc1.1.continuousOn
    (f' := fun t ↦ derivWithin (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) t) ?_ ?_
  · intro t ht; rw [interior_Icc] at ht
    rw [hc1.2.2.1 t (Ioo_subset_Icc_self ht)]; exact (hc1.2.2.2 t ht).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht; exact hneg t (Ioo_subset_Icc_self ht)

/-- Along any Pontryagin extremal on `[0, T]` with positive parameters, initial conditions, bounds,
and resource limits, there exists a switching time `τ₁ ∈ [0, T]` with `0 < τ₁` such that
`u₁ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₁max τ₁`, and whenever `τ₁ < T`, the community
isolation resource budget is exhausted (`U₁ T = U₁max`). -/
theorem exists_switch_time_control1 (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∃ τ₁ ∈ Icc 0 T, 0 < τ₁ ∧ (u₁ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₁max τ₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (t < τ₁ → u₁ t = u₁max) ∧ (τ₁ < t → u₁ t = 0)) ∧
      (τ₁ < T → U₁ T = U₁max) := by
  have hU₁_int := communityResource_eq_integral hT.le htraj hadm
  have hanti := strictAntiOn_switchingFunction1 hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hc1 := contDiffOn_switchingFunction1 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hbang := ae_control_bang_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hT.le htraj hadm hext
  have hext_cp := hext; rw [isPontryaginExtremal_iff] at hext_cp
  rcases hext_cp with ⟨_, _, _, _, _, _, _, hlamI₁T, _, hlamU₁_le, hU₁_cs, _⟩
  refine exists_switch_time_of_strictAntiOn_and_ae_bang hT hU₁max hc1.1.continuousOn hanti
    (by simp [switchingFunction1_apply, hlamI₁T]) hlamU₁_le hU₁_cs
    (hbang.mono fun _ h ↦ h.1) fun hneg ↦ ?_
  rw [hU₁_int T ⟨hT.le, le_rfl⟩]
  have hcongr : ∀ᵐ s, s ∈ uIoc 0 T → u₁ s * I₁ s = 0 := by
    rw [uIoc_of_le hT.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbang] with s hb hs
    rw [(hb (Ioc_subset_Icc_self hs)).1.2 (hneg s hs), zero_mul]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]

/-- Community isolation resource exhaustion when the optimal community control switches off
strictly before the horizon `T`. -/
theorem communityResource_terminal_eq_max_of_switch_lt {τ₁ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1) (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star)
    (hτ₁_mem : τ₁ ∈ Icc 0 T) (hτ₁_lt : τ₁ < T)
    (hbang_eq : u₁ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₁max τ₁) : U₁ T = U₁max := by
  obtain ⟨τ₁', hτ₁'_mem, _, h_ae', _, h_sat⟩ :=
    exists_switch_time_control1 hβ hθ hp hu₁max hu₂max hU₁max hU₂max hS₀ hI₁₀ hI₂₀ hT
      htraj hadm hext
  exact h_sat (switch_time_unique_of_ae_bangBang hu₁max hτ₁_mem hτ₁'_mem
    (hbang_eq.symm.trans h_ae') ▸ hτ₁_lt)

/-- Positivity of the community switching time `0 < τ₁` for any switch time representing `u₁` on
`[0, T]`. -/
theorem switch_time_control1_pos {τ₁ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1) (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star)
    (hτ₁_mem : τ₁ ∈ Icc 0 T)
    (hbang_eq : u₁ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₁max τ₁) : 0 < τ₁ := by
  obtain ⟨τ₁', hτ₁'_mem, hτ₁'_pos, h_ae', _, _⟩ :=
    exists_switch_time_control1 hβ hθ hp hu₁max hu₂max hU₁max hU₂max hS₀ hI₁₀ hI₂₀ hT
      htraj hadm hext
  exact switch_time_unique_of_ae_bangBang hu₁max hτ₁_mem hτ₁'_mem
    (hbang_eq.symm.trans h_ae') ▸ hτ₁'_pos

/-! ### 5. Traveller control `u₂` single-switch bang-bang structure -/

/-- `C¹([0, T])` regularity and derivative formula for the traveller switching function
`φ₂(t) = lamU₂Star - p * lamI₂(t)`, together with `C¹([0, T])` regularity of `w₂ = φ₂'`. -/
theorem contDiffOn_switchingFunction2 (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀)
    (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    let φ₂ := switchingFunction2 p lamU₂Star lamI₂
    let w₂ : ℝ → ℝ := fun t ↦ -p * (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + γ * lamI₂ t)
    ContDiffOn ℝ 1 φ₂ (Icc 0 T) ∧ ContDiffOn ℝ 1 w₂ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ₂ (w₂ t) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, derivWithin φ₂ (Icc 0 T) t = w₂ t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt φ₂ (w₂ t) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt w₂ (-p * β * S t *
        derivWithin (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) t + γ * w₂ t) t) := by
  intro φ₂ w₂
  have hc1_φ₁ := contDiffOn_switchingFunction1 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT
    htraj hadm hext
  have had_prod := ae_hasDerivAt_beta_mul_susceptible_mul_costatePsi htraj hext
  have h16 := ae_switchingFunction1_mul_control1 hβ hθ hp hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hT.le htraj hadm hext
  have htraj_cp := htraj; rw [isCaratheodoryEpidemicTrajectory_iff] at htraj_cp
  have hext_cp := hext; rw [isPontryaginExtremal_iff] at hext_cp
  rcases htraj_cp with ⟨_, _, _, _, _, hS_ac, _, _, _, _, _⟩
  rcases hext_cp with ⟨_, _, hlamS_ac, hlamI₁_ac, hlamI₂_ac, hadj, _⟩
  have hS_c := continuousOn_Icc_of_ac hT.le hS_ac
  have hpsi_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ costatePsi lam₀ (lamS t) (lamI₁ t)) 0 T := by
    simpa only [costatePsi_apply] using ((ac_const lam₀ 0 T).fun_add hlamS_ac).fun_sub hlamI₁_ac
  have hφ₂_ac : AbsolutelyContinuousOnInterval φ₂ 0 T := by
    change AbsolutelyContinuousOnInterval (fun t ↦ lamU₂Star - p * lamI₂ t) 0 T
    exact (ac_const lamU₂Star 0 T).fun_sub (hlamI₂_ac.const_mul p)
  have hw₂_c : ContinuousOn w₂ (Icc 0 T) := continuousOn_const.mul
    (((continuousOn_const.mul hS_c).mul (continuousOn_Icc_of_ac hT.le hpsi_ac)).add
      (continuousOn_const.mul (continuousOn_Icc_of_ac hT.le hlamI₂_ac)))
  have hdφ₂_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt φ₂ (w₂ t) t := by
    filter_upwards [hadj] with t hd
    change HasDerivAt (fun s ↦ lamU₂Star - p * lamI₂ s) _ t
    simpa only [zero_sub] using
      ((hasDerivAt_const t lamU₂Star).fun_sub (hd.2.2.const_mul p)).congr_deriv
        (by dsimp only [w₂]; ring)
  have hφ₂_c1 := contDiffOn_one_and_deriv_of_ac hT hφ₂_ac hw₂_c hdφ₂_ae
  let g₂ : ℝ → ℝ := fun t ↦
    -p * β * S t * derivWithin (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) t + γ * w₂ t
  have hg₂_c : ContinuousOn g₂ (Icc 0 T) := ((continuousOn_const.mul hS_c).mul
    (hc1_φ₁.1.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)).add
    (continuousOn_const.mul hw₂_c)
  have hw₂_ac : AbsolutelyContinuousOnInterval w₂ 0 T :=
    (((hS_ac.const_mul β).mul hpsi_ac).fun_add (hlamI₂_ac.const_mul γ)).const_mul (-p)
  have hdw₂_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt w₂ (g₂ t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, had_prod, hadj, h16] with t ht hdp hd h16t
    have hdw₁_eq : derivWithin (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) t =
        -(β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + μ * lamI₁ t +
          u₁ t * (lamI₁ t - lamU₁Star)) := by
      rw [hc1_φ₁.2.2.1 t ht]
      have hrew : u₁ t * (lamI₁ t - lamU₁Star) =
          -(switchingFunction1 lamU₁Star lamI₁ t * u₁ t) := by
        simp only [switchingFunction1_apply]; ring
      have hsub : μ * lamI₁ t = μ * lamU₁Star - μ * switchingFunction1 lamU₁Star lamI₁ t := by
        simp only [switchingFunction1_apply]; ring
      rw [hrew, h16t, hsub]; ring
    refine ((hdp.add (hd.2.2.const_mul γ)).const_mul (-p)).congr_deriv ?_
    dsimp only [g₂, w₂]; rw [hdw₁_eq]; ring
  have hw₂_c1 := contDiffOn_one_and_deriv_of_ac hT hw₂_ac hg₂_c hdw₂_ae
  exact ⟨hφ₂_c1.1, hw₂_c1.1, hφ₂_c1.2.1, hφ₂_c1.2.2.1, hφ₂_c1.2.2.2, hw₂_c1.2.2.2⟩

/-- Strict monotonicity of `t ↦ exp (-γ * t) * derivWithin φ₂ (Icc 0 T) t` on `[0, T]`. -/
theorem strictMonoOn_exp_neg_gamma_mul_deriv_switchingFunction2
    (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1) (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    StrictMonoOn (fun t ↦ Real.exp (-γ * t) *
      derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) t) (Icc 0 T) := by
  have hS_pos := susceptible_pos_of_trajectory hS₀ hT.le htraj
  have hdw₁_neg := derivWithin_switchingFunction1_neg hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hc2 := contDiffOn_switchingFunction2 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  dsimp only at hc2
  let w₂ : ℝ → ℝ := fun t ↦ -p * (β * S t * costatePsi lam₀ (lamS t) (lamI₁ t) + γ * lamI₂ t)
  let h : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * w₂ t
  have heq : EqOn h (fun t ↦ Real.exp (-γ * t) *
      derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) t) (Icc 0 T) :=
    fun t ht ↦ by dsimp only [h]; rw [hc2.2.2.2.1 t ht]
  suffices StrictMonoOn h (Icc 0 T) by exact this.congr heq
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hc2.2.1.continuousOn) (f' := fun t ↦ -p * β * S t *
      derivWithin (switchingFunction1 lamU₁Star lamI₁) (Icc 0 T) t * Real.exp (-γ * t)) ?_ ?_
  · intro t ht; rw [interior_Icc] at ht
    have hdexp : HasDerivAt (fun s ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t :=
      (((hasDerivAt_id t).const_mul (-γ)).exp).congr_deriv (by simp only [id_eq]; ring)
    exact ((hdexp.mul (hc2.2.2.2.2.2 t ht)).congr_deriv (by ring)).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have hneg1 : -p * β * S t < 0 := by
      have hpos : 0 < p * β * S t := mul_pos (mul_pos hp.1 hβ) (hS_pos t (Ioo_subset_Icc_self ht))
      linarith
    simpa only [mul_assoc] using mul_pos
      (mul_pos_of_neg_of_neg hneg1 (hdw₁_neg t (Ioo_subset_Icc_self ht))) (Real.exp_pos (-γ * t))

/-- Exponential differential inequality on `[0, T)`: for all `t ∈ [0, T)`,
`φ₂'(t) < exp (-γ * (T - t)) * φ₂'(T)`. -/
theorem derivWithin_switchingFunction2_lt_exp_mul (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∀ t ∈ Ico 0 T, derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) t <
      Real.exp (-γ * (T - t)) * derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) T := by
  intro t ht
  have hlt := (strictMonoOn_exp_neg_gamma_mul_deriv_switchingFunction2 hβ hθ hp hu₁max hu₂max
    hU₁max hU₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext) ⟨ht.1, ht.2.le⟩ ⟨hT.le, le_rfl⟩ ht.2
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (γ * t))
  have hlhs : Real.exp (γ * t) * (Real.exp (-γ * t) *
      derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) t) =
      derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) t := by
    rw [← mul_assoc, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, one_mul]
  have hrhs : Real.exp (γ * t) * (Real.exp (-γ * T) *
      derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) T) =
      Real.exp (-γ * (T - t)) *
        derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) T := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  dsimp only at hmul; rwa [hlhs, hrhs] at hmul

/-- Strict negativity `φ₂'(t) < 0` on `[0, T]` along any Pontryagin extremal under standing
positivity assumptions. -/
theorem derivWithin_switchingFunction2_neg (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∀ t ∈ Icc 0 T, derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) t < 0 := by
  have hlam₀_pos := lam0_pos_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hS_pos := susceptible_pos_of_trajectory hS₀ hT.le htraj
  have hc2 := contDiffOn_switchingFunction2 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  dsimp only at hc2
  have hlt := derivWithin_switchingFunction2_lt_exp_mul hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hext_cp := hext; rw [isPontryaginExtremal_iff] at hext_cp
  rcases hext_cp with ⟨_, _, _, _, _, _, hlamST, hlamI₁T, hlamI₂T, _⟩
  have hdwT_neg : derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) T < 0 := by
    rw [hc2.2.2.2.1 T ⟨hT.le, le_rfl⟩]
    have hpsiT : costatePsi lam₀ (lamS T) (lamI₁ T) = lam₀ := by
      simp [costatePsi_apply, hlamST, hlamI₁T]
    rw [hpsiT, hlamI₂T, mul_zero, add_zero]
    nlinarith [mul_pos (mul_pos hp.1 hβ) (mul_pos (hS_pos T ⟨hT.le, le_rfl⟩) hlam₀_pos)]
  intro t ht; rcases ht.2.eq_or_lt with rfl | ht_lt
  · exact hdwT_neg
  · exact (hlt t ⟨ht.1, ht_lt⟩).trans (mul_neg_of_pos_of_neg (Real.exp_pos _) hdwT_neg)

/-- Strict antitonicity of the traveller switching function `φ₂` on `[0, T]` along any
Pontryagin extremal. -/
theorem strictAntiOn_switchingFunction2 (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    StrictAntiOn (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) := by
  have hc2 := contDiffOn_switchingFunction2 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hneg := derivWithin_switchingFunction2_neg hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 T) hc2.1.continuousOn
    (f' := fun t ↦ derivWithin (switchingFunction2 p lamU₂Star lamI₂) (Icc 0 T) t) ?_ ?_
  · intro t ht; rw [interior_Icc] at ht
    rw [hc2.2.2.2.1 t (Ioo_subset_Icc_self ht)]; exact (hc2.2.2.2.2.1 t ht).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht; exact hneg t (Ioo_subset_Icc_self ht)

/-- Along any Pontryagin extremal on `[0, T]` with resource feasibility `U₂(T) ≤ U₂max`, the
traveller control `u₂` agrees almost everywhere with `bangBangControl u₂max τ₂` for the explicit
switching time `τ₂ = min T (U₂max / (θ * u₂max))`, which satisfies `0 < τ₂` and
`τ₂ < T → U₂(T) = U₂max`. -/
theorem exists_switch_time_control2 (hβ : 0 < β) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) (hT : 0 < T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hfeas : IsResourceFeasible U₁max U₂max T U₁ U₂)
    (hext : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      S I₁ I₂ U₁ U₂ u₁ u₂ lam₀ lamS lamI₁ lamI₂ lamU₁Star lamU₂Star) :
    ∃ τ₂ ∈ Icc 0 T, 0 < τ₂ ∧ (u₂ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₂max τ₂) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (t < τ₂ → u₂ t = u₂max) ∧ (τ₂ < t → u₂ t = 0)) ∧
      (τ₂ < T → U₂ T = U₂max) ∧ τ₂ = min T (U₂max / (θ * u₂max)) := by
  have hU₂_int := travellerResource_eq_integral hT.le htraj hadm
  have hanti := strictAntiOn_switchingFunction2 hβ hθ hp hu₁max hu₂max hU₁max hU₂max
    hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hc2 := contDiffOn_switchingFunction2 hβ hθ hp hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext
  have hbang := ae_control_bang_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hT.le htraj hadm hext
  have hext_cp := hext; rw [isPontryaginExtremal_iff] at hext_cp
  rcases hext_cp with ⟨_, _, _, _, _, _, _, _, hlamI₂T, _, _, hlamU₂_le, hU₂_cs, _⟩
  obtain ⟨τ₂, hτ₂_mem, hτ₂_pos, h_ae_eq, h_ae_imp, h_sat⟩ :=
    exists_switch_time_of_strictAntiOn_and_ae_bang hT hU₂max hc2.1.continuousOn hanti
      (by simp [switchingFunction2_apply, hlamI₂T]) hlamU₂_le hU₂_cs
      (hbang.mono fun _ h ↦ h.2) fun hneg ↦ by
        rw [hU₂_int T ⟨hT.le, le_rfl⟩]
        have hcongr : ∀ᵐ s, s ∈ uIoc 0 T → θ * u₂ s = 0 := by
          rw [uIoc_of_le hT.le]
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbang] with s hb hs
          rw [(hb (Ioc_subset_Icc_self hs)).2.2 (hneg s hs), mul_zero]
        rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
  have hU₂T_eq : U₂ T = θ * u₂max * τ₂ := by
    rw [hU₂_int T ⟨hT.le, le_rfl⟩]
    have hcongr : ∀ᵐ s, s ∈ uIoc 0 T → θ * u₂ s = θ * bangBangControl u₂max τ₂ s := by
      rw [uIoc_of_le hT.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h_ae_eq] with s hs_ae hs_mem
      rw [hs_ae (Ioc_subset_Icc_self hs_mem)]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
      integral_bangBangControl_eq hτ₂_mem, mul_assoc]
  have h_min : τ₂ = min T (U₂max / (θ * u₂max)) := by
    have hθu : 0 < θ * u₂max := mul_pos hθ hu₂max.1; rw [isResourceFeasible_iff] at hfeas
    have hle_div : τ₂ ≤ U₂max / (θ * u₂max) := by rw [le_div_iff₀ hθu]; linarith [hfeas.2, hU₂T_eq]
    rcases hτ₂_mem.2.eq_or_lt with hEq | hlt
    · rw [hEq, min_eq_left (hEq ▸ hle_div)]
    · have hU₂_max : U₂ T = U₂max := h_sat hlt
      have hτ_eq_div : τ₂ = U₂max / (θ * u₂max) := by rw [eq_div_iff hθu.ne']; linarith
      rw [hτ_eq_div, min_eq_right (hτ_eq_div ▸ hlt.le)]
  exact ⟨τ₂, hτ₂_mem, hτ₂_pos, h_ae_eq, h_ae_imp, h_sat, h_min⟩

end SwitchingTheorems

end Papers.arxiv_2608_08956

end
