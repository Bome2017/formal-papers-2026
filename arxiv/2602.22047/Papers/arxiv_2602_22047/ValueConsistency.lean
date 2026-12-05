module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.PosteriorAndValueConsistency

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Posterior Predictive $L^1$ Convergence and Uniform Value-Function Consistency

Formalization of Section 3.2
of Johannes Milz, Alexander Shapiro, and Enlu Zhou,
*Stochastic Optimal Control with Side Information and Bayesian Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.ae_tendsto_postMean_l1_density_diff`: posterior predictive $L^1$
  density convergence $\mathbb{E}_{\theta \sim \mathsf{p}_N}[\int_\Xi |f(\xi \mid \eta, \theta) -
  f(\xi \mid \eta, \theta^*)|\,\mathrm{d}\xi] \to 0$ $\mathbb{P}^*$-almost surely.
* `Papers.arxiv_2602_22047.ae_tendsto_bayesOptValue_sub_optValue`: uniform convergence of the
  Bayesian value function $\|V_N^* - V^*\|_\infty \to 0$ $\mathbb{P}^*$-almost surely.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`,
lines 922--1048):
* `\label{lem:predictive-L1}` (line 939, proof lines 956--991):
  `ae_tendsto_postMean_l1_density_diff`.
* `\label{prop:consistency-value-functions}` (line 923, proof lines 994--1048):
  `ae_tendsto_bayesOptValue_sub_optValue`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators BoundedContinuousFunction ENNReal Matrix NNReal

namespace Papers.arxiv_2602_22047

/-! ### Predictive $L^1$ Convergence and Uniform Value Convergence -/

section ValueConsistency

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
private lemma integrableOn_paramDensity
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) (h : H) :
    IntegrableOn (f h θ) Xi volume := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [hf.2.2 h θ hθ] at h0
  norm_num at h0

omit [Fintype H] [DecidableEq H] in
private lemma l1_density_diff_eq_two_mul_sub_min
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar θ : EuclideanSpace ℝ (Fin dTheta)}
    (hthetaStar : thetaStar ∈ Theta) (hθ : θ ∈ Theta) (h : H) :
    (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) =
      2 * ∫ ξ in Xi, (f h thetaStar ξ - min (f h θ ξ) (f h thetaStar ξ)) := by
  have hint_f : IntegrableOn (f h θ) Xi volume := integrableOn_paramDensity hf hθ h
  have hint_fs : IntegrableOn (f h thetaStar) Xi volume := integrableOn_paramDensity hf hthetaStar h
  have hint_min : IntegrableOn (fun ξ ↦ min (f h θ ξ) (f h thetaStar ξ)) Xi volume :=
    hint_fs.mono' ((hf.1 h θ).min (hf.1 h thetaStar)).aestronglyMeasurable.restrict
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf.2.1 h θ ξ) (hf.2.1 h thetaStar ξ))]
        exact min_le_right _ _)
  have h_id : (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) =
      ∫ ξ in Xi, (f h θ ξ + f h thetaStar ξ - 2 * min (f h θ ξ) (f h thetaStar ξ)) := by
    refine setIntegral_congr_fun hXi fun ξ _ ↦ ?_
    rcases le_total (f h θ ξ) (f h thetaStar ξ) with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hge), min_eq_right hge]; ring
  have hsub1 : (∫ ξ in Xi, (f h θ ξ + f h thetaStar ξ - 2 * min (f h θ ξ) (f h thetaStar ξ))) =
      (∫ ξ in Xi, (f h θ ξ + f h thetaStar ξ)) -
      ∫ ξ in Xi, 2 * min (f h θ ξ) (f h thetaStar ξ) :=
    integral_sub (hint_f.add hint_fs) (hint_min.const_mul 2)
  have hadd1 : (∫ ξ in Xi, (f h θ ξ + f h thetaStar ξ)) =
      (∫ ξ in Xi, f h θ ξ) + ∫ ξ in Xi, f h thetaStar ξ :=
    integral_add hint_f hint_fs
  have hsub2 : (∫ ξ in Xi, (f h thetaStar ξ - min (f h θ ξ) (f h thetaStar ξ))) =
      (∫ ξ in Xi, f h thetaStar ξ) - ∫ ξ in Xi, min (f h θ ξ) (f h thetaStar ξ) :=
    integral_sub hint_fs hint_min
  rw [h_id, hsub1, hadd1, integral_const_mul, hsub2,
    hf.2.2 h θ hθ, hf.2.2 h thetaStar hthetaStar]
  ring

omit [Fintype H] [DecidableEq H] in
private lemma l1_density_diff_bounds
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar θ : EuclideanSpace ℝ (Fin dTheta)}
    (hthetaStar : thetaStar ∈ Theta) (hθ : θ ∈ Theta) (h : H) :
    0 ≤ (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) ∧
      (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) ≤ 2 := by
  refine ⟨setIntegral_nonneg hXi fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [l1_density_diff_eq_two_mul_sub_min hXi hf hthetaStar hθ h]
  have hint_fs : IntegrableOn (f h thetaStar) Xi volume := integrableOn_paramDensity hf hthetaStar h
  have hint_min : IntegrableOn (fun ξ ↦ min (f h θ ξ) (f h thetaStar ξ)) Xi volume :=
    hint_fs.mono' ((hf.1 h θ).min (hf.1 h thetaStar)).aestronglyMeasurable.restrict
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf.2.1 h θ ξ) (hf.2.1 h thetaStar ξ))]
        exact min_le_right _ _)
  have hle1 : (∫ ξ in Xi, (f h thetaStar ξ - min (f h θ ξ) (f h thetaStar ξ))) ≤ 1 := by
    calc
      (∫ ξ in Xi, (f h thetaStar ξ - min (f h θ ξ) (f h thetaStar ξ)))
        ≤ ∫ ξ in Xi, f h thetaStar ξ := by
          refine setIntegral_mono_on (hint_fs.sub hint_min) hint_fs hXi fun ξ _ ↦ ?_
          linarith [le_min (hf.2.1 h θ ξ) (hf.2.1 h thetaStar ξ)]
      _ = 1 := hf.2.2 h thetaStar hthetaStar
  linarith

omit [Fintype H] [DecidableEq H] in
private lemma continuousWithinAt_l1_density_diff
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_cont : ∀ h, ∀ ξ ∈ Xi, ContinuousOn (fun θ ↦ f h θ ξ) Theta)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} (hthetaStar : thetaStar ∈ Theta) (h : H) :
    ContinuousWithinAt (fun θ ↦ ∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) Theta thetaStar := by
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hthetaStar,
    ContinuousAt, tendsto_iff_seq_tendsto]
  intro u hu_lim
  have h0 : (∫ ξ in Xi, |f h thetaStar ξ - f h thetaStar ξ|) = 0 := by simp
  simp only [Function.comp_def, Set.domRestrict_apply, h0]
  simp_rw [fun n ↦ l1_density_diff_eq_two_mul_sub_min hXi hf hthetaStar (u n).2 h]
  have hint_fs : IntegrableOn (f h thetaStar) Xi volume := integrableOn_paramDensity hf hthetaStar h
  have hlim_int : Tendsto (fun n : ℕ ↦
      ∫ ξ in Xi, (f h thetaStar ξ - min (f h (u n).1 ξ) (f h thetaStar ξ))) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (f h thetaStar)
      (fun n ↦ ((hf.1 h thetaStar).sub ((hf.1 h (u n).1).min
        (hf.1 h thetaStar))).aestronglyMeasurable.restrict)
      hint_fs
      (fun n ↦ by
        filter_upwards [ae_restrict_mem hXi] with ξ _
        dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
        linarith [le_min (hf.2.1 h (u n).1 ξ) (hf.2.1 h thetaStar ξ)])
      (by
        filter_upwards [ae_restrict_mem hXi] with ξ hξ
        have hcont_min : ContinuousAt
            (Theta.domRestrict fun θ ↦ f h thetaStar ξ - min (f h θ ξ) (f h thetaStar ξ))
            ⟨thetaStar, hthetaStar⟩ :=
          continuousAt_const.sub
            (((continuousWithinAt_iff_continuousAt_domRestrict _ hthetaStar).mp
              ((hf_cont h ξ hξ).continuousWithinAt hthetaStar)).min continuousAt_const)
        simpa only [Function.comp_def, Set.domRestrict_apply, Pi.sub_apply] using
          hcont_min.tendsto.comp hu_lim)
    have hrhs0 : (∫ ξ in Xi, f h thetaStar ξ - min (f h thetaStar ξ) (f h thetaStar ξ)) = 0 := by
      simp
    rw [hrhs0] at hdom
    exact hdom
  simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hlim_int

/-- **Posterior predictive $L^1$ density convergence**: under
`ConsistencyAssumptions` and `SpecAndIdentAssumptions` at $\theta^*$, for every context
$h \in \mathcal{H}$, $\mathbb{P}^*$-almost surely,
$$\int_\Theta \left(\int_\Xi |f(\xi \mid h, \theta) - f(\xi \mid h, \theta^*)|\,\mathrm{d}\xi
\right) \mathsf{p}_N(\theta)\,\mathrm{d}\theta \to 0 \quad \text{as } N \to \infty.$$ -/
theorem ae_tendsto_postMean_l1_density_diff [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (eta_init : H)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hspec : SpecAndIdentAssumptions Xi Theta q f thetaStar)
    (h : H) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      Tendsto (fun N : ℕ ↦
        ∫ θ in Theta, (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
        atTop (𝓝 0) := by
  have hTheta_meas : MeasurableSet Theta := hass.isCompact_theta.measurableSet
  have hthetaStar_Theta : thetaStar ∈ Theta := interior_subset hspec.thetaStar_mem_interior
  have h_sing := thetaStarSet_eq_singleton_of_identifiable hXi hq hf hw hass hspec
  have hcons :=
    ae_tendsto_postMeasureN_ball_compl_of_singleton hXi hq hf hw hp hass eta_init h_sing
  let L1Diff : EuclideanSpace ℝ (Fin dTheta) → ℝ := fun θ ↦
    ∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|
  have hL1_cont : ContinuousWithinAt L1Diff Theta thetaStar :=
    continuousWithinAt_l1_density_diff hXi hf hass.density_cont hthetaStar_Theta h
  have hL1_meas : Measurable L1Diff :=
    (((hf_joint h).sub ((hf.1 h thetaStar).comp
      measurable_snd)).norm.stronglyMeasurable).integral_prod_right'.measurable
  have hf_meas_theta : ∀ h' ξ, Measurable (fun θ ↦ f h' θ ξ) := fun h' ξ ↦
    (hf_joint h').comp (measurable_id.prodMk measurable_const)
  filter_upwards [hcons] with ω hω_cons
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hL1_cont (eps / 2) (half_pos heps)
  have h0_eq : L1Diff thetaStar = 0 := by simp [L1Diff]
  have h_tail_lim : Tendsto (fun N : ℕ ↦
      (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
        (Theta \ Metric.ball thetaStar δ)) atTop (𝓝 0) :=
    hω_cons δ hδ_pos
  have h_tail_ev : ∀ᶠ N : ℕ in atTop,
      2 * (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
        (Theta \ Metric.ball thetaStar δ) < eps / 2 := by
    have h2 : Tendsto (fun N : ℕ ↦
        2 * (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
          (Theta \ Metric.ball thetaStar δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h_tail_lim
    exact h2.eventually (Iio_mem_nhds (half_pos heps))
  filter_upwards [h_tail_ev] with N hN_tail
  have hpost_meas := measurable_postDensityN Theta hf_meas_theta varpi hp.1
    (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
  have hpost_nn := fun θ ↦ postDensityN_nonneg Theta f varpi p
    (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ hf.2.1 hw.1 hp.2.1
  have hpost_int_Theta : IntegrableOn
      (postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N) Theta volume := by
    by_cases hion : IntegrableOn
        (fun θ ↦ likN f varpi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ * p θ) Theta volume
    · exact hion.div_const (postNormN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
    · have hzero : postNormN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N = 0 :=
        integral_undef hion
      have hfun : postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N =
          fun _ ↦ 0 := by
        ext θ; simp [postDensityN_def, hzero]
      rw [hfun]
      exact integrableOn_zero
  have hprod_int_Theta : IntegrableOn (fun θ ↦ L1Diff θ *
      postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) Theta volume := by
    refine (hpost_int_Theta.const_mul 2).mono'
      (hL1_meas.mul hpost_meas).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hTheta_meas] with θ hθ
    obtain ⟨h0_le, h2_ge⟩ := l1_density_diff_bounds hXi hf hthetaStar_Theta hθ h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0_le, abs_of_nonneg (hpost_nn θ)]
    exact mul_le_mul_of_nonneg_right h2_ge (hpost_nn θ)
  let B_δ : Set (EuclideanSpace ℝ (Fin dTheta)) := Metric.ball thetaStar δ
  have hB_meas : MeasurableSet B_δ := Metric.isOpen_ball.measurableSet
  have hsplit :
      (∫ θ in Theta, L1Diff θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) =
      (∫ θ in Theta ∩ B_δ, L1Diff θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) +
      (∫ θ in Theta \ B_δ, L1Diff θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) := by
    rw [← setIntegral_union (disjoint_inf_sdiff) (hTheta_meas.diff hB_meas)
      (hprod_int_Theta.mono_set Set.inter_subset_left)
      (hprod_int_Theta.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
  have h_ball_le :
      (∫ θ in Theta ∩ B_δ, L1Diff θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) ≤ eps / 2 := by
    calc
      (∫ θ in Theta ∩ B_δ, L1Diff θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
        ≤ ∫ θ in Theta ∩ B_δ, (eps / 2) *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
          refine setIntegral_mono_on (hprod_int_Theta.mono_set Set.inter_subset_left)
            ((hpost_int_Theta.mono_set Set.inter_subset_left).const_mul _)
            (hTheta_meas.inter hB_meas) fun θ hθ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (hpost_nn θ)
          have hlt := hδ hθ.1 (Metric.mem_ball.mp hθ.2)
          rw [h0_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg (l1_density_diff_bounds hXi hf hthetaStar_Theta hθ.1 h).1] at hlt
          exact hlt.le
      _ = (eps / 2) * ∫ θ in Theta ∩ B_δ,
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
          integral_const_mul _ _
      _ ≤ (eps / 2) * ∫ θ in Theta,
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hpost_int_Theta (ae_of_all _ hpost_nn)
            (Eventually.of_forall Set.inter_subset_left)
      _ ≤ (eps / 2) * 1 := mul_le_mul_of_nonneg_left
          (integral_postDensityN_le_one Theta f varpi p _ _ N) (by positivity)
      _ = eps / 2 := mul_one _
  have h_compl_le :
      (∫ θ in Theta \ B_δ, L1Diff θ *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) ≤
      2 * (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
        (Theta \ B_δ) := by
    calc
      (∫ θ in Theta \ B_δ, L1Diff θ *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
        ≤ ∫ θ in Theta \ B_δ, 2 *
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
          refine setIntegral_mono_on (hprod_int_Theta.mono_set Set.sdiff_subset)
            ((hpost_int_Theta.mono_set Set.sdiff_subset).const_mul _)
            (hTheta_meas.diff hB_meas) fun θ hθ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (l1_density_diff_bounds hXi hf hthetaStar_Theta hθ.1 h).2 (hpost_nn θ)
      _ = 2 * ∫ θ in Theta \ B_δ,
            postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ :=
          integral_const_mul _ _
      _ = 2 * (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
            (Theta \ B_δ) := by
          congr 1
          rw [Measure.real_def, postMeasureN_def,
            withDensity_apply _ (hTheta_meas.diff hB_meas),
            Measure.restrict_restrict (hTheta_meas.diff hB_meas),
            Set.inter_eq_left.mpr Set.sdiff_subset,
            integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpost_nn)
              hpost_meas.aestronglyMeasurable.restrict]
  have htot_nn : 0 ≤ ∫ θ in Theta, L1Diff θ *
      postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
    refine setIntegral_nonneg hTheta_meas fun θ hθ ↦ ?_
    exact mul_nonneg (l1_density_diff_bounds hXi hf hthetaStar_Theta hθ h).1 (hpost_nn θ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htot_nn]
  have hN_lt : 2 * (postMeasureN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N).real
      (Theta \ B_δ) < eps / 2 := hN_tail
  linarith

omit [DecidableEq H] in
private lemma dist_bayesOptValue_optValue_le
    {X : Set (EuclideanSpace ℝ (Fin dX))}
    {U : Set (EuclideanSpace ℝ (Fin dU))}
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hthetaStar_Theta : thetaStar ∈ Theta)
    (hcs : ∀ h, ∀ ξ ∈ Xi, q h ξ = f h thetaStar ξ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (hnorm_pos : postNormN Theta f varpi p xi eta N ≠ 0)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (hTN_meas : IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi)
      c F hF Theta f varpi p xi eta N γ)
    (VN VStar : BoundedContextFun X H)
    (hfp_N : bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
      hTN_meas VN = VN)
    (hfp_star : bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar = VStar) :
    boundedContextDist VN VStar ≤
      (1 - γ)⁻¹ * ((C + γ * ‖VStar.1‖) * ∑ h : H, ∫ θ in Theta,
        (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) * postDensityN Theta f varpi p xi eta N θ) := by
  set M : ℝ := C + γ * ‖VStar.1‖
  have hM_nn : 0 ≤ M := add_nonneg hC₀ (mul_nonneg hγ₀ (norm_nonneg _))
  have hf_meas_theta : ∀ h' ξ, Measurable (fun θ ↦ f h' θ ξ) := fun h' ξ ↦
    (hf_joint h').comp (measurable_id.prodMk measurable_const)
  have hcontr_N := contractingWith_bayesBellmanOp
    c F hF hXi hTheta f hf varpi hw p hp xi eta N
    γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU hTN_meas
  have htri : dist VN VStar ≤
      γ * dist VN VStar +
        dist (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
            hTN_meas VStar)
          (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar) := by
    calc
      dist VN VStar =
          dist (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
              hTN_meas VN)
            (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar) := by
        rw [hfp_N, hfp_star]
      _ ≤ dist (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
              hTN_meas VN)
            (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
              hTN_meas VStar) +
          dist (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
              hTN_meas VStar)
            (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar) :=
        dist_triangle _ _ _
      _ ≤ γ * dist VN VStar +
          dist (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
              hTN_meas VStar)
            (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar) :=
        add_le_add_left (hcontr_N.2.dist_le_mul VN VStar) _
  have h1g_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hdist_le : dist VN VStar ≤
      (1 - γ)⁻¹ *
        dist (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
            hTN_meas VStar)
          (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar) := by
    rw [inv_mul_eq_div, le_div_iff₀ h1g_pos]
    linarith
  change dist VN VStar ≤ _
  refine hdist_le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1g_pos.le))
  change dist
    (bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU hTN_meas
      VStar).1
    (bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar).1 ≤ _
  rw [dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hM_nn (Finset.sum_nonneg fun h _ ↦ ?_))).mpr
    fun d ↦ ?_
  · refine setIntegral_nonneg hTheta fun θ _ ↦ ?_
    exact mul_nonneg (setIntegral_nonneg hXi fun _ _ ↦ abs_nonneg _)
      (postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1)
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs,
    bayesBellmanOp_apply, bellmanOp_apply]
  have hbdd_N : BddBelow (Set.range fun u : U ↦
      bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
        d.as.1 d.as.2 u) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨u, rfl⟩
    have habs := abs_bayesBellmanActionVal_le hF hf hw hp xi eta N hγ₀ hC₀ hC VStar d.as.1 d.as.2 u
    exact (abs_le.mp habs).1
  have hbdd_star : BddBelow (Set.range fun u : U ↦
      bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨u, rfl⟩
    have habs := abs_bellmanActionVal_le hF hw hq hγ₀ hC VStar d.as.1 d.as.2 u
    exact (abs_le.mp habs).1
  have h_pt (u : U) :
      |bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar d.as.1 d.as.2 u -
        bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u| ≤
      M * ∫ θ in Theta, (∫ ξ in Xi, |f d.as.2 θ ξ - f d.as.2 thetaStar ξ|) *
        postDensityN Theta f varpi p xi eta N θ := by
    have h_int_one := integral_postDensityN_eq_one Theta f varpi p xi eta N hnorm_pos
    let sc : EuclideanSpace ℝ (Fin dXi) → ℝ :=
      stageContinuation (Xi := Xi) c F hF varpi γ VStar d.as.1 d.as.2 u
    have hsc_meas : Measurable sc :=
      measurable_stageContinuation hF hXi hc_meas hF_meas varpi γ VStar d.as.1 d.as.2 u
    have hsc_bdd : ∀ ξ ∈ Xi, |sc ξ| ≤ M := fun ξ hξ ↦
      abs_stageContinuation_le hF hw hγ₀ hC VStar d.as.1 d.as.2 u hξ
    have hbell_eq : bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u =
        ∫ θ in Theta, (∫ ξ in Xi, sc ξ * f d.as.2 thetaStar ξ) *
          postDensityN Theta f varpi p xi eta N θ := by
      have h1 : (∫ ξ in Xi, sc ξ * q d.as.2 ξ) =
          ∫ ξ in Xi, sc ξ * f d.as.2 thetaStar ξ :=
        setIntegral_congr_fun hXi fun ξ hξ ↦ by rw [hcs d.as.2 ξ hξ]
      rw [bellmanActionVal_def, h1, integral_const_mul, h_int_one, mul_one]
    have hpost_meas := measurable_postDensityN Theta hf_meas_theta varpi hp.1 xi eta N
    have hpost_nn := fun θ ↦ postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1
    have hpost_int_Theta : IntegrableOn
        (postDensityN Theta f varpi p xi eta N) Theta volume := by
      by_cases hion : IntegrableOn
          (fun θ ↦ likN f varpi xi eta N θ * p θ) Theta volume
      · exact hion.div_const (postNormN Theta f varpi p xi eta N)
      · have hzero : postNormN Theta f varpi p xi eta N = 0 :=
          integral_undef hion
        have hfun : postDensityN Theta f varpi p xi eta N = fun _ ↦ 0 := by
          ext θ; simp [postDensityN_def, hzero]
        rw [hfun]
        exact integrableOn_zero
    have h_inner_bdd : ∀ θ ∈ Theta, |∫ ξ in Xi, sc ξ * f d.as.2 θ ξ| ≤ M := by
      intro θ hθ
      have hint_sc := integrableOn_stageContinuation_mul_density hF hXi hc_meas hF_meas hw hγ₀ hC
        (hf.1 d.as.2 θ) (hf.2.1 d.as.2 θ) (hf.2.2 d.as.2 θ hθ) VStar d.as.1 d.as.2 u
      calc
        |∫ ξ in Xi, sc ξ * f d.as.2 θ ξ|
          ≤ ∫ ξ in Xi, |sc ξ * f d.as.2 θ ξ| := abs_integral_le_integral_abs
        _ ≤ ∫ ξ in Xi, M * f d.as.2 θ ξ := by
            refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun ξ hξ ↦ ?_)
              ((integrable_of_integral_eq_one (hf.2.2 d.as.2 θ hθ)).const_mul M)
            rw [abs_mul, abs_of_nonneg (hf.2.1 d.as.2 θ ξ)]
            exact mul_le_mul_of_nonneg_right (hsc_bdd ξ hξ) (hf.2.1 d.as.2 θ ξ)
        _ = M * ∫ ξ in Xi, f d.as.2 θ ξ := integral_const_mul _ _
        _ = M := by rw [hf.2.2 d.as.2 θ hθ, mul_one]
    have h_inner_meas : Measurable (fun θ ↦ ∫ ξ in Xi, sc ξ * f d.as.2 θ ξ) :=
      (((hsc_meas.comp measurable_snd).mul
        (hf_joint d.as.2)).stronglyMeasurable).integral_prod_right'.measurable
    have hL1_meas_d : Measurable (fun θ ↦ ∫ ξ in Xi, |f d.as.2 θ ξ - f d.as.2 thetaStar ξ|) :=
      ((((hf_joint d.as.2).sub
        ((hf.1 d.as.2 thetaStar).comp
          measurable_snd)).norm).stronglyMeasurable).integral_prod_right'.measurable
    have hint_t1 : IntegrableOn (fun θ ↦
        (∫ ξ in Xi, sc ξ * f d.as.2 θ ξ) *
          postDensityN Theta f varpi p xi eta N θ) Theta volume := by
      refine (hpost_int_Theta.const_mul M).mono'
        (h_inner_meas.mul hpost_meas).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hTheta] with θ hθ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpost_nn θ)]
      exact mul_le_mul_of_nonneg_right (h_inner_bdd θ hθ) (hpost_nn θ)
    have hint_t2 : IntegrableOn (fun θ ↦
        (∫ ξ in Xi, sc ξ * f d.as.2 thetaStar ξ) *
          postDensityN Theta f varpi p xi eta N θ) Theta volume :=
      hpost_int_Theta.const_mul _
    rw [bayesBellmanActionVal_def, postPredExp_def, hbell_eq, ← integral_sub hint_t1 hint_t2,
      ← integral_const_mul]
    have hint_rhs_theta : IntegrableOn (fun θ ↦
        M * ((∫ ξ in Xi, |f d.as.2 θ ξ - f d.as.2 thetaStar ξ|) *
          postDensityN Theta f varpi p xi eta N θ)) Theta volume := by
      refine ((hpost_int_Theta.const_mul 2).mono'
        (hL1_meas_d.mul hpost_meas).aestronglyMeasurable.restrict ?_).const_mul M
      filter_upwards [ae_restrict_mem hTheta] with θ hθ
      obtain ⟨h0_le, h2_ge⟩ := l1_density_diff_bounds hXi hf hthetaStar_Theta hθ d.as.2
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0_le, abs_of_nonneg (hpost_nn θ)]
      exact mul_le_mul_of_nonneg_right h2_ge (hpost_nn θ)
    refine abs_integral_le_integral_abs.trans
      (setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun θ hθ ↦ ?_) hint_rhs_theta)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hpost_nn θ), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hpost_nn θ)
    rw [← integral_sub
      (integrableOn_stageContinuation_mul_density hF hXi hc_meas hF_meas hw hγ₀ hC
        (hf.1 d.as.2 θ) (hf.2.1 d.as.2 θ) (hf.2.2 d.as.2 θ hθ) VStar d.as.1 d.as.2 u)
      (integrableOn_stageContinuation_mul_density hF hXi hc_meas hF_meas hw hγ₀ hC
        (hf.1 d.as.2 thetaStar) (hf.2.1 d.as.2 thetaStar)
        (hf.2.2 d.as.2 thetaStar hthetaStar_Theta) VStar d.as.1 d.as.2 u)]
    have hint_diff_xi : IntegrableOn
        (fun ξ ↦ |f d.as.2 θ ξ - f d.as.2 thetaStar ξ|) Xi volume := by
      have hf1 := integrable_of_integral_eq_one (hf.2.2 d.as.2 θ hθ)
      have hf2 := integrable_of_integral_eq_one (hf.2.2 d.as.2 thetaStar hthetaStar_Theta)
      exact (hf1.sub hf2).norm
    calc
      |∫ ξ in Xi, (sc ξ * f d.as.2 θ ξ - sc ξ * f d.as.2 thetaStar ξ)|
        ≤ ∫ ξ in Xi, |sc ξ * f d.as.2 θ ξ - sc ξ * f d.as.2 thetaStar ξ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ξ in Xi, M * |f d.as.2 θ ξ - f d.as.2 thetaStar ξ| := by
          refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun ξ hξ ↦ ?_)
            (hint_diff_xi.const_mul M)
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (hsc_bdd ξ hξ) (abs_nonneg _)
      _ = M * ∫ ξ in Xi, |f d.as.2 θ ξ - f d.as.2 thetaStar ξ| := integral_const_mul _ _
  have : Nonempty U := hU.to_subtype
  set B : ℝ := M * ∫ θ in Theta, (∫ ξ in Xi, |f d.as.2 θ ξ - f d.as.2 thetaStar ξ|) *
    postDensityN Theta f varpi p xi eta N θ
  have h1 :
      (⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
        d.as.1 d.as.2 u) -
      (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u) ≤ B := by
    have hle :
        (⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
          d.as.1 d.as.2 u) - B ≤
        ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u := by
      refine le_ciInf fun u ↦ ?_
      have hci : (⨅ v : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
          d.as.1 d.as.2 v) ≤
          bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
            d.as.1 d.as.2 u :=
        ciInf_le hbdd_N u
      linarith [(abs_le.mp (h_pt u)).2]
    linarith
  have h2 :
      (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u) -
      (⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
        d.as.1 d.as.2 u) ≤ B := by
    have hle :
        (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u) - B ≤
        ⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
          d.as.1 d.as.2 u := by
      refine le_ciInf fun u ↦ ?_
      have hci : (⨅ v : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 v) ≤
          bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u :=
        ciInf_le hbdd_star u
      linarith [(abs_le.mp (h_pt u)).1]
    linarith
  have h_inf_le :
      |(⨅ u : U, bayesBellmanActionVal (Xi := Xi) c F hF Theta f varpi p xi eta N γ VStar
          d.as.1 d.as.2 u) -
        (⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar d.as.1 d.as.2 u)| ≤ B :=
    abs_le.mpr ⟨by linarith, h1⟩
  refine h_inf_le.trans (mul_le_mul_of_nonneg_left ?_ hM_nn)
  exact Finset.single_le_sum
    (f := fun h : H ↦ ∫ θ in Theta, (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) *
      postDensityN Theta f varpi p xi eta N θ)
    (fun h _ ↦ setIntegral_nonneg hTheta fun θ _ ↦
      mul_nonneg (setIntegral_nonneg hXi fun _ _ ↦ abs_nonneg _)
        (postDensityN_nonneg Theta f varpi p xi eta N θ hf.2.1 hw.1 hp.2.1))
    (Finset.mem_univ d.as.2)

private lemma ae_tendsto_bayesOptValue_sub_fixedPoint [Nonempty H]
    {X : Set (EuclideanSpace ℝ (Fin dX))}
    {U : Set (EuclideanSpace ℝ (Fin dU))}
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (eta_init : H)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hspec : SpecAndIdentAssumptions Xi Theta q f thetaStar)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (hTN_meas : ∀ (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ),
      IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi) c F hF Theta f varpi p xi eta N γ)
    (VN : (ℕ → EuclideanSpace ℝ (Fin dXi)) → (ℕ → H) → ℕ → BoundedContextFun X H)
    (hfp_N : ∀ xi eta N,
      bayesBellmanOp (Xi := Xi) c F hF f hf varpi hw p hp xi eta N γ C hγ₀ hC₀ hC hU
        (hTN_meas xi eta N) (VN xi eta N) = VN xi eta N)
    (VStar : BoundedContextFun X H)
    (hfp_star : bellmanOp (Xi := Xi) c F hF varpi hw q hq γ C hγ₀ hC hU hT_meas VStar = VStar) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      Tendsto (fun N : ℕ ↦
        boundedContextDist
          (VN (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
          VStar)
        atTop (𝓝 0) := by
  have hthetaStar_Theta : thetaStar ∈ Theta := interior_subset hspec.thetaStar_mem_interior
  have hf_meas_theta : ∀ h' ξ, Measurable (fun θ ↦ f h' θ ξ) := fun h' ξ ↦
    (hf_joint h').comp (measurable_id.prodMk measurable_const)
  let M : ℝ := C + γ * ‖VStar.1‖
  have hae_l1 : ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init), ∀ h : H,
      Tendsto (fun N : ℕ ↦
        ∫ θ in Theta, (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    exact fun h ↦ ae_tendsto_postMean_l1_density_diff hXi hq hf hf_joint hw hp hass eta_init hspec h
  have hae_reg := ae_trueProcessLaw_obs_regular hXi hq hw eta_init
  filter_upwards [hae_l1, hae_reg] with ω hω_l1 ⟨h_xi, h_w⟩
  have hnorm_pos (N : ℕ) :
      postNormN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N ≠ 0 := by
    refine ne_of_gt ?_
    obtain ⟨c₁, c₂, hc₂_pos, hc₂_le_c₁, hp_bds⟩ := hass.prior_bounds
    rw [postNormN_def]
    have hlik_nn : ∀ θ' : EuclideanSpace ℝ (Fin dTheta),
        0 ≤ likN f varpi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' * p θ' := fun θ' ↦
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hf.2.1 _ _ _)
        (Finset.prod_nonneg fun _ _ ↦ hw.1 _ _)) (hp.2.1 θ')
    have hlik_meas : Measurable (fun θ' ↦
        likN f varpi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' * p θ') :=
      ((Finset.measurable_prod _ fun i _ ↦ hf_meas_theta (ω i).2 (ω i).1).mul
        measurable_const).mul hp.1
    have hMi : ∀ i : ℕ, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ θ' ∈ Theta, f (ω i).2 θ' (ω i).1 ≤ M_i := by
      intro i
      obtain ⟨M₀, hM₀⟩ := hass.isCompact_theta.bddAbove_image
        (hass.density_cont (ω i).2 (ω i).1 (h_xi i))
      exact ⟨max 0 M₀, le_max_left _ _, fun θ' hθ' ↦
        le_trans (hM₀ ⟨θ', hθ', rfl⟩) (le_max_right _ _)⟩
    choose M_i hM_nn hM_le using hMi
    have hlik_int : IntegrableOn (fun θ' ↦
        likN f varpi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' * p θ') Theta volume := by
      have hc₁_pos : 0 < c₁ := lt_of_lt_of_le hc₂_pos hc₂_le_c₁
      have hw_nn : 0 ≤ ∏ i ∈ Finset.range (N - 1), varpi (ω i).2 (ω (i + 1)).2 :=
        Finset.prod_nonneg fun _ _ ↦ hw.1 _ _
      have hbdd : ∀ᵐ θ' ∂volume.restrict Theta,
          ‖likN f varpi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ' * p θ'‖ ≤
            ((∏ i ∈ Finset.range N, M_i i) *
              (∏ i ∈ Finset.range (N - 1), varpi (ω i).2 (ω (i + 1)).2)) * c₁ := by
        refine ae_restrict_of_forall_mem hTheta fun θ' hθ' ↦ ?_
        have hprod_le : ∏ i ∈ Finset.range N, f (ω i).2 θ' (ω i).1 ≤
            ∏ i ∈ Finset.range N, M_i i := by
          have h_ind : ∀ s : Finset ℕ,
              (∏ i ∈ s, f (ω i).2 θ' (ω i).1) ≤ ∏ i ∈ s, M_i i := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s' ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hM_le a θ' hθ') ih
                (Finset.prod_nonneg fun _ _ ↦ hf.2.1 _ _ _) (hM_nn a)
          exact h_ind (Finset.range N)
        rw [Real.norm_eq_abs, abs_of_nonneg (hlik_nn θ'), likN_def]
        refine mul_le_mul ?_ (hp_bds θ' hθ').2 (hp.2.1 θ')
          (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hM_nn i) hw_nn)
        exact mul_le_mul_of_nonneg_right hprod_le hw_nn
      exact Measure.integrableOn_of_bounded hass.isCompact_theta.measure_lt_top.ne
        hlik_meas.aestronglyMeasurable hbdd
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hlik_nn) hlik_int]
    refine lt_of_lt_of_le (isOpen_interior.measure_pos volume hass.nonempty_interior_theta)
      (measure_mono fun θ' hθ' ↦ ?_)
    have hθ'_Theta : θ' ∈ Theta := interior_subset hθ'
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq]
    refine ⟨?_, hθ'_Theta⟩
    rw [likN_def]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (lt_of_lt_of_le hc₂_pos (hp_bds θ' hθ'_Theta).1).ne'
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (hass.density_pos (ω i).2 (ω i).1 (h_xi i) θ' hθ'_Theta).ne'
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h_w i
  have h_sum_lim : Tendsto (fun N : ℕ ↦
      ∑ h : H, ∫ θ in Theta, (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
      atTop (𝓝 0) := by
    have h_ind : ∀ s : Finset H, Tendsto (fun N : ℕ ↦
        ∑ h ∈ s, ∫ θ in Theta, (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)
        atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa only [add_zero] using (hω_l1 a).add ih
    exact h_ind Finset.univ
  have h_lim_sum : Tendsto (fun N : ℕ ↦
      (1 - γ)⁻¹ * (M * ∑ h : H, ∫ θ in Theta, (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (1 - γ)⁻¹)).mul
        ((tendsto_const_nhds (x := M)).mul h_sum_lim)
  refine squeeze_zero
    (g := fun N : ℕ ↦ (1 - γ)⁻¹ * (M * ∑ h : H, ∫ θ in Theta,
      (∫ ξ in Xi, |f h θ ξ - f h thetaStar ξ|) *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ))
    (fun _ ↦ dist_nonneg)
    (fun N ↦ dist_bayesOptValue_optValue_le hXi hTheta c F hF hq hf hf_joint hw hp
      hthetaStar_Theta (fun h ξ hξ ↦ (hspec.correctly_specified h ξ hξ).symm)
      (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
      (hnorm_pos N) γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU hT_meas
      (hTN_meas (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
      _ VStar
      (hfp_N (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
      hfp_star)
    h_lim_sum

/-- **Uniform convergence of the Bayesian value function**: under `ConsistencyAssumptions` and
`SpecAndIdentAssumptions` at $\theta^*$, $\mathbb{P}^*$-almost surely,
$\|V_N^* - V^*\|_\infty \to 0$ as $N \to \infty$. -/
theorem ae_tendsto_bayesOptValue_sub_optValue [Nonempty H]
    {X : Set (EuclideanSpace ℝ (Fin dX))}
    {U : Set (EuclideanSpace ℝ (Fin dU))}
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (eta_init : H)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hspec : SpecAndIdentAssumptions Xi Theta q f thetaStar)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (hTN_meas : ∀ (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ),
      IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi) c F hF Theta f varpi p xi eta N γ) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      Tendsto (fun N : ℕ ↦
        boundedContextDist
          (bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
            c F hF hXi hTheta f hf varpi hw p hp
            (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
            γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hTN_meas _ _ N))
          (optValue (X := X) (U := U) (Xi := Xi)
            c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas))
        atTop (𝓝 0) := by
  have h := ae_tendsto_bayesOptValue_sub_fixedPoint hXi hTheta c F hF hq hf hf_joint hw hp hass
    eta_init hspec γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hU hT_meas hTN_meas
    (fun xi eta N ↦ bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
      c F hF hXi hTheta f hf varpi hw p hp
      xi eta N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hTN_meas xi eta N))
    (fun xi eta N ↦ bayesBellmanOp_bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
      c F hF hXi hTheta f hf varpi hw p hp
      xi eta N γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hTN_meas xi eta N))
    (optValue (X := X) (U := U) (Xi := Xi)
      c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
    (bellmanOp_optValue (X := X) (U := U) (Xi := Xi)
      c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
  dsimp only at h
  exact h

end ValueConsistency

end Papers.arxiv_2602_22047
