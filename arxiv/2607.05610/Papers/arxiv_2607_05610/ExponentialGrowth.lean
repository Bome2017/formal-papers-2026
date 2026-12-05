/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.Invasion
public import Papers.arxiv_2607_05610.VolumeIdentity
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential Tumor Expansion in the Large-Diffusion-Ratio Regime

Complete proof of unbounded exponential expansion of the outer tumor radius `s(t)` when the
reciprocal diffusion coefficient `\kappa` meets or exceeds the explicit threshold `\kappa_\star`.
Combining the `\kappa`-independent shell-thickness lower bound `\eta > 0`, the uniform upper
estimate on the inner radial gradient `\partial_r u(\varepsilon, t)`, the nonnegativity of the
outer radial gradient `\partial_r u(s(t), t) \ge 0`, and the integral-differential identity for
the normalized active shell volume `h(t) = (s(t)^3 - \varepsilon^3) / 3`, a quadratic bootstrap
argument yields a strict positive lower bound on `(\kappa / \mu)\dot h(t)` proportional to `h(t)`
and hence exponential growth of `s(t)^3 - \varepsilon^3`.

## Main declarations

* `Papers.arxiv_2607_05610.hasInitialBounds_of_invasion_hyp`: automatic verification of the
  two-sided invariant-region bounds `\Gamma u_B / \lambda \le u_0(r) \le \overline u` on
  `[\varepsilon, s(0)]` from the open-shell lower bound `u_0 > \Gamma u_B / \lambda` on
  `(\varepsilon, s(0))` and the concave exponential upper profile.
* `Papers.arxiv_2607_05610.outer_radial_deriv_nonneg`: boundary gradient sign
  `\partial_r u(s(t), t) \ge 0` at every positive time `t > 0`.
* `Papers.arxiv_2607_05610.invasionRateCoeff`,
  `Papers.arxiv_2607_05610.scaledTumorVolume_deriv_ge`: positive integrated-volume dissipation
  coefficient and differential-integral lower bound for `(\kappa / \mu)\dot h(t)`.
* `Papers.arxiv_2607_05610.scaledTumorVolume_bootstrap_gt`,
  `Papers.arxiv_2607_05610.cubic_radius_exp_lower_bound`: global bootstrap inequality
  dominating the integrated volume history and the resulting cubic-exponential radius bound
  `s(t)^3 \ge \varepsilon^3 + (s(0)^3 - \varepsilon^3) \exp((\mu / (2\kappa))(\kappa(\overline u
  - \widetilde u) - \lambda / \mu) t)`.
* `Papers.arxiv_2607_05610.theorem_1_5_explicit`,
  `Papers.arxiv_2607_05610.theorem_1_5_remark`,
  `Papers.arxiv_2607_05610.theorem_1_5`: explicit arbitrary-`\eta`, explicit
  `kappaIndepRadiusBound`, and existential threshold theorems establishing exponential tumor
  expansion and `\limsup_{t \to +\infty} s(t) = +\infty` under standard Lean axioms.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Theorem `\label{main2}` (Theorem 1.5),
  `\eqref{ctfyivgoubhjklmò,2}`, `\eqref{lpko,mijnhugyftcdrxctfvl,ò}`, and Remark 1.6
  (`\eqref{kopfweoiojiwavnjbhin}`).
* **Section 6 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Proof of Theorem `\label{main2}`,
  including `\eqref{deriveps}`, `\eqref{OjslqwdmedfX3qwoeirf30eprvf}`,
  `\eqref{vycgiuobhIJNPCKL}`, `\eqref{claim2uvlghbiks}`, `\eqref{ucgbodjkwòlm}`,
  `\eqref{cfyivgygobhiuajnvòk}`, and `\eqref{bdwipKMEJFà-}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Initial invariant-region bounds and outer boundary gradient sign -/

/-- Under the survival parameter ordering, any classical radial solution whose initial profile
exceeds `\Gamma u_B / \lambda` on the open shell `(\varepsilon, s(0))` and lies below the concave
exponential interpolant between `\underline u` and `\overline u` automatically satisfies the
two-sided invariant-region bounds `\Gamma u_B / \lambda \le u_0(r) \le \overline u` across
`[\varepsilon, s(0)]`. -/
theorem hasInitialBounds_of_invasion_hyp {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_gt : ∀ r ∈ Ioo P.ε (s 0), P.equilDensity < u₀ r)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) :
    P.HasInitialBounds (s 0) u₀ := by
  have hlo := equilDensity_lt_u₀_of_Ioo hsurv hsol hu₀_gt
  have hw_pos : 0 < Real.sqrt P.lam := Real.sqrt_pos.mpr P.lam_pos
  have hden_pos : 0 < 1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hsol.ε_lt_s_zero]))
  intro r hr
  refine ⟨(hlo r hr).le, (hu₀_le r hr).trans ?_⟩
  have hnum_le : 1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)) ≤
      1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hr.2])) 1
  have hfac_nonneg : 0 ≤ (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε))) :=
    div_nonneg hsurv.uOver_sub_uUnder_pos.le hden_pos.le
  have hmul := mul_le_mul_of_nonneg_left hnum_le hfac_nonneg
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
  linarith

/-- At every positive time `t > 0`, the spatial radial derivative of the cell density at the
moving outer tumor boundary `r = s(t)` is nonnegative. -/
theorem outer_radial_deriv_nonneg {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) (s t) := by
  have hst : P.ε < s t := eps_lt_radius hsurv hinit hsol t ht.le
  have hdiff_u : DifferentiableWithinAt ℝ (fun r ↦ u r t) (Icc P.ε (s t)) (s t) :=
    hsol.differentiableOn_r t ht.le hst (s t) ⟨hst.le, le_rfl⟩
  have hsl_u : Tendsto (slope (fun r ↦ u r t) (s t)) (𝓝[Icc P.ε (s t) \ {s t}] (s t))
      (𝓝 (derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) (s t))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdiff_u.hasDerivWithinAt
  have hnhds_ne : (𝓝[Icc P.ε (s t) \ {s t}] (s t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact closure_mono (s := Ioo P.ε (s t))
      (fun r hr ↦ And.intro (Ioo_subset_Icc_self hr) hr.2.ne)
      (by rw [closure_Ioo hst.ne]; exact ⟨hst.le, le_rfl⟩)
  refine ge_of_tendsto hsl_u ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_field, hsol.bc_outer t ht.le hst]
  have hlt : r < s t := lt_of_le_of_ne hr.1.2 hr.2
  have hle : u r t ≤ P.uOver := (radial_solution_bounds hsurv hinit hsol t ht.le r hr.1).2
  exact div_nonneg_of_nonpos (by linarith) (by linarith)

/-! ### Integrated-volume dissipation coefficient and differential inequality -/

/-- Effective dissipation coefficient multiplying the integrated active shell volume
`\int_0^t h(\tau)\,d\tau` in the lower differential inequality for `(\kappa / \mu)\dot h(t)`. -/
def invasionRateCoeff (P : AngiogenesisParams) (η : ℝ) : ℝ :=
  P.lam * P.uTilde - P.Γ * P.uB + largeKappaInnerGradBound P η / η +
    (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)

/-- Explicit formula for `invasionRateCoeff`. -/
theorem invasionRateCoeff_def (P : AngiogenesisParams) (η : ℝ) :
    invasionRateCoeff P η =
      P.lam * P.uTilde - P.Γ * P.uB + largeKappaInnerGradBound P η / η +
        (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) := by
  unfold invasionRateCoeff
  rfl

/-- Evaluation of `invasionRateCoeff` at `(P, \eta)`. -/
@[simp]
theorem invasionRateCoeff_apply (P : AngiogenesisParams) (η : ℝ) :
    invasionRateCoeff P η =
      P.lam * P.uTilde - P.Γ * P.uB + largeKappaInnerGradBound P η / η +
        (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) := by
  unfold invasionRateCoeff
  rfl

/-- Strict positivity of `invasionRateCoeff P η` for `\eta > 0` in the survival parameter regime. -/
theorem invasionRateCoeff_pos (P : AngiogenesisParams) (hsurv : P.HasSurvivalRegime)
    {η : ℝ} (hη : 0 < η) :
    0 < invasionRateCoeff P η := by
  rw [invasionRateCoeff_def]
  have hbulk : 0 < P.lam * P.uTilde - P.Γ * P.uB := by
    have h1 : P.Γ * P.uB / P.lam < P.uTilde := P.equilDensity_def ▸ hsurv.1
    have h2 := (div_lt_iff₀ P.lam_pos).mp h1
    linarith
  have hgrad : 0 < largeKappaInnerGradBound P η / η :=
    div_pos (largeKappaInnerGradBound_pos P hsurv hη) hη
  have hgeom : 0 < (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) :=
    mul_pos (one_div_pos.mpr (sq_pos_of_pos P.ε_pos))
      (add_pos (mul_pos zero_lt_two P.uOver_pos)
        (div_pos (mul_pos (mul_pos zero_lt_two P.ε_pos) hsurv.uOver_sub_uUnder_pos) hη))
  linarith

/-- Continuity of the radial density integral `\tau \mapsto \int_\varepsilon^{s(\tau)} u(r, \tau)`
on `[0, t]` when `s(\tau) > \varepsilon` across `[0, t]`. -/
private theorem continuousOn_shell_density_integral {P : AngiogenesisParams} {κ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {t : ℝ} (ht : 0 ≤ t) (hs_gt : ∀ τ ≥ 0, P.ε < s τ) :
    ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), u r τ) (Icc 0 t) := by
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  let τClamp : ℝ → ℝ := fun τ ↦ max 0 (min t τ)
  have hτ_cont : Continuous τClamp := continuous_const.max (continuous_const.min continuous_id)
  have hτ_mem : ∀ τ, τClamp τ ∈ Icc 0 t := fun τ ↦
    ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  let sExt : ℝ → ℝ := fun τ ↦ s (τClamp τ)
  have hsExt_cont : Continuous sExt := hs_cont.comp_continuous hτ_cont hτ_mem
  let uExt : ℝ → ℝ → ℝ := fun τ r ↦ u (max P.ε (min (sExt τ) r)) (τClamp τ)
  have huExt_cont : Continuous uExt.uncurry := by
    refine hsol.continuousOn_u.comp_continuous
      ((continuous_const.max ((hsExt_cont.comp continuous_fst).min continuous_snd)).prodMk
        (hτ_cont.comp continuous_fst)) fun p ↦ ?_
    have hm := hτ_mem p.1
    have hst := hs_gt (τClamp p.1) hm.1
    exact ⟨hm.1, hst, le_max_left _ _, max_le hst.le (min_le_left _ _)⟩
  have hint_cont : Continuous (fun τ ↦ ∫ r in P.ε..(sExt τ), uExt τ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous huExt_cont hsExt_cont
  refine hint_cont.continuousOn.congr fun τ hτ ↦ ?_
  have hτ_eq : τClamp τ = τ := by
    simp [τClamp, min_eq_right hτ.2, max_eq_right hτ.1]
  have hs_eq : sExt τ = s τ := by simp [sExt, hτ_eq]
  dsimp only
  rw [hs_eq]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le (hs_gt τ hτ.1).le] at hr
  simp [uExt, hs_eq, hτ_eq, min_eq_right hr.2, max_eq_right hr.1]

/-- Differential-integral lower bound for the normalized tumor volume
`h(t) = (s(t)^3 - \varepsilon^3) / 3` when `s(t) - \varepsilon \ge \eta > 0` for all `t \ge 0` and
`u_0` lies below the concave exponential upper barrier. -/
theorem scaledTumorVolume_deriv_ge {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hη : 0 < η) (hs_ge : ∀ t ≥ 0, η ≤ s t - P.ε)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    {t : ℝ} (ht : 0 < t) :
    (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s t -
        invasionRateCoeff P η * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) -
        initialVolumeConstant P κ (s 0) u₀ ≤
      (κ / P.μ) * deriv (scaledTumorVolume P s) t := by
  have hs_gt : ∀ τ ≥ 0, P.ε < s τ := eps_lt_radius hsurv hinit hsol
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hh_cont : ContinuousOn (scaledTumorVolume P s) (Icc 0 t) :=
    continuousOn_scaledTumorVolume P hs_cont
  let flux : ℝ → ℝ := fun τ ↦
    s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
      P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
      2 * P.uOver * s τ + 2 * P.ε * P.uUnder + 2 * ∫ r in P.ε..(s τ), u r τ
  let C_flux : ℝ :=
    largeKappaInnerGradBound P η / η +
      (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)
  have hdr_outer_cont : ContinuousOn
      (fun τ ↦ derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ)) (Icc 0 t) :=
    hsol.continuousOn_deriv_r.comp (hs_cont.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ.1, hs_gt τ hτ.1, (hs_gt τ hτ.1).le, le_rfl⟩
  have hdr_inner_cont : ContinuousOn
      (fun τ ↦ derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε) (Icc 0 t) :=
    hsol.continuousOn_deriv_r.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ.1, hs_gt τ hτ.1, le_rfl, (hs_gt τ hτ.1).le⟩
  have hu_avg_cont : ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), u r τ) (Icc 0 t) :=
    continuousOn_shell_density_integral hsol ht.le hs_gt
  have hflux_cont : ContinuousOn flux (Icc 0 t) :=
    (((((hs_cont.pow 2).mul hdr_outer_cont).sub
      (continuousOn_const.mul hdr_inner_cont)).sub
      (continuousOn_const.mul hs_cont)).add continuousOn_const).add
      (continuousOn_const.mul hu_avg_cont)
  have hi_h : IntervalIntegrable (scaledTumorVolume P s) volume 0 t :=
    (uIcc_of_le ht.le ▸ hh_cont).intervalIntegrable
  have hi_flux : IntervalIntegrable flux volume 0 t :=
    (uIcc_of_le ht.le ▸ hflux_cont).intervalIntegrable
  have hpointwise : ∀ τ ∈ Ioo 0 t, -C_flux * scaledTumorVolume P s τ ≤ flux τ := by
    intro τ hτ
    have hst : P.ε < s τ := hs_gt τ hτ.1.le
    have houter_nn : 0 ≤ s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) :=
      mul_nonneg (sq_nonneg _) (outer_radial_deriv_nonneg hsurv hinit hsol hτ.1)
    have hone_le : 1 ≤ (s τ - P.ε) / η := (one_le_div hη).mpr (hs_ge τ hτ.1.le)
    have hC0_pos : 0 < largeKappaInnerGradBound P η :=
      largeKappaInnerGradBound_pos P hsurv hη
    have hinner_le : P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε ≤
        (P.ε ^ 2 * largeKappaInnerGradBound P η / η) * (s τ - P.ε) := by
      have h1 : P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε ≤
          P.ε ^ 2 * largeKappaInnerGradBound P η :=
        mul_le_mul_of_nonneg_left (proposition_6_1 hsurv hsol hη hs_ge hu₀_le τ hτ.1)
          (sq_nonneg P.ε)
      have h2 : P.ε ^ 2 * largeKappaInnerGradBound P η ≤
          P.ε ^ 2 * largeKappaInnerGradBound P η * ((s τ - P.ε) / η) :=
        le_mul_of_one_le_right (mul_nonneg (sq_nonneg P.ε) hC0_pos.le) hone_le
      calc
        P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε
          ≤ P.ε ^ 2 * largeKappaInnerGradBound P η * ((s τ - P.ε) / η) := h1.trans h2
        _ = (P.ε ^ 2 * largeKappaInnerGradBound P η / η) * (s τ - P.ε) := by ring
    have hu_int_nn : 0 ≤ ∫ r in P.ε..(s τ), u r τ :=
      intervalIntegral.integral_nonneg hst.le fun r hr ↦
        P.equilDensity_pos.le.trans (radial_solution_bounds hsurv hinit hsol τ hτ.1.le r hr).1
    have hbnd_lin : 2 * P.uOver * s τ - 2 * P.ε * P.uUnder ≤
        (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) * (s τ - P.ε) := by
      have hpos_diff : 0 ≤ 2 * P.ε * (P.uOver - P.uUnder) :=
        mul_nonneg (mul_nonneg zero_le_two P.ε_pos.le) hsurv.uOver_sub_uUnder_pos.le
      have hmul := le_mul_of_one_le_right hpos_diff hone_le
      linarith [show 2 * P.ε * (P.uOver - P.uUnder) * ((s τ - P.ε) / η) =
          (2 * P.ε * (P.uOver - P.uUnder) / η) * (s τ - P.ε) by ring,
        show 2 * P.uOver * s τ - 2 * P.ε * P.uUnder =
          2 * P.uOver * (s τ - P.ε) + 2 * P.ε * (P.uOver - P.uUnder) by ring]
    have hflux_step1 :
        -(P.ε ^ 2 * largeKappaInnerGradBound P η / η +
            2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) * (s τ - P.ε) ≤ flux τ := by
      dsimp only [flux]
      linarith
    have hsub_le_vol : s τ - P.ε ≤ (1 / P.ε ^ 2) * scaledTumorVolume P s τ := by
      rw [scaledTumorVolume_def]
      have hquad : 3 * P.ε ^ 2 ≤ s τ ^ 2 + s τ * P.ε + P.ε ^ 2 := by
        nlinarith [P.ε_pos, hst]
      have hprod : 3 * P.ε ^ 2 * (s τ - P.ε) ≤ s τ ^ 3 - P.ε ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hquad (sub_nonneg.mpr hst.le)
        linarith [show (s τ ^ 2 + s τ * P.ε + P.ε ^ 2) * (s τ - P.ε) =
          s τ ^ 3 - P.ε ^ 3 by ring]
      rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos P.ε_pos)]
      linarith
    have hcoeff_nn : 0 ≤ P.ε ^ 2 * largeKappaInnerGradBound P η / η +
        2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η := by
      have h1 : 0 ≤ P.ε ^ 2 * largeKappaInnerGradBound P η / η :=
        div_nonneg (mul_nonneg (sq_nonneg P.ε) hC0_pos.le) hη.le
      have h2 : 0 ≤ 2 * P.ε * (P.uOver - P.uUnder) / η :=
        div_nonneg (mul_nonneg (mul_nonneg zero_le_two P.ε_pos.le)
          hsurv.uOver_sub_uUnder_pos.le) hη.le
      linarith [P.uOver_pos]
    have hvol_bound := mul_le_mul_of_nonneg_left hsub_le_vol hcoeff_nn
    have hcoeff_eq :
        (P.ε ^ 2 * largeKappaInnerGradBound P η / η +
            2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) *
          ((1 / P.ε ^ 2) * scaledTumorVolume P s τ) =
          C_flux * scaledTumorVolume P s τ := by
      dsimp only [C_flux]
      field_simp [P.ε_pos.ne']
      ring
    rw [hcoeff_eq] at hvol_bound
    linarith
  have hint_ge : -C_flux * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) ≤
      ∫ τ in (0 : ℝ)..t, flux τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht.le (hi_h.const_mul (-C_flux)) hi_flux ?_
    have hae0 : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
    have haet : ∀ᵐ τ : ℝ ∂volume, τ ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae0,
      ae_restrict_of_ae haet] with τ hτ hne0 hnet
    exact hpointwise τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), lt_of_le_of_ne hτ.2 hnet⟩
  have h51 := lemma_5_1 hsurv hinit hsol ht
  dsimp only [flux] at hint_ge
  rw [h51, invasionRateCoeff_def]
  dsimp only [C_flux] at hint_ge
  linarith

/-! ### Quadratic bootstrap inequality and cubic-exponential radius growth -/

/-- Positivity of `\kappa(\overline u - \widetilde u) - \lambda / \mu` whenever
`\kappa \ge \kappa_\star(\eta)`. -/
private theorem kappa_mul_sub_lam_div_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {η κ : ℝ} (hκ : kappaStar P η ≤ κ) :
    0 < κ * (P.uOver - P.uTilde) - P.lam / P.μ := by
  rw [kappaStar_def] at hκ
  have h1 : 2 * P.lam / (P.μ * (P.uOver - P.uTilde)) ≤ κ := (le_max_left _ _).trans hκ
  have h2 := (div_le_iff₀ (mul_pos P.μ_pos hsurv.uOver_sub_uTilde_pos)).mp h1
  have h3 : 2 * (P.lam / P.μ) ≤ κ * (P.uOver - P.uTilde) := by
    rw [show 2 * (P.lam / P.μ) = 2 * P.lam / P.μ by ring, div_le_iff₀ P.μ_pos]
    linarith [show κ * (P.μ * (P.uOver - P.uTilde)) = (κ * (P.uOver - P.uTilde)) * P.μ by ring]
  linarith [div_pos P.lam_pos P.μ_pos]

/-- Initial positivity at `t = 0` of the bootstrap functional when the second-moment initial
excess `\int_\varepsilon^{s(0)} (2 u_0(r) - \overline u - \widetilde u) r^2\,dr` is strictly
positive. -/
private theorem bootstrap_zero_gt {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hmom_pos : 0 < ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2) :
    2 * initialVolumeConstant P κ (s 0) u₀ <
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s 0 := by
  have hs0 : P.ε < s 0 := hsol.ε_lt_s_zero
  have hu₀_cont : ContinuousOn u₀ (Icc P.ε (s 0)) := hsol.contDiffOn_u₀.continuousOn
  have hi_u2 : IntervalIntegrable (fun r ↦ r ^ 2 * u₀ r) volume P.ε (s 0) :=
    (uIcc_of_le hs0.le ▸ (((continuous_pow 2).continuousOn).mul hu₀_cont)).intervalIntegrable
  have hi_r2 : IntervalIntegrable (fun r : ℝ ↦ r ^ 2) volume P.ε (s 0) :=
    (continuous_pow 2).intervalIntegrable P.ε (s 0)
  have hmom_eq : (∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2) =
      2 * (∫ r in P.ε..(s 0), r ^ 2 * u₀ r) -
        (P.uOver + P.uTilde) * scaledTumorVolume P s 0 := by
    have hcongr : (∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2) =
        ∫ r in P.ε..(s 0), (2 * (r ^ 2 * u₀ r) - (P.uOver + P.uTilde) * r ^ 2) :=
      intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub (hi_u2.const_mul 2)
        (hi_r2.const_mul (P.uOver + P.uTilde)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, scaledTumorVolume_def]
    ring
  have hdiff_eq :
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s 0 -
          2 * initialVolumeConstant P κ (s 0) u₀ =
        κ * (∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2) +
          (P.lam / P.μ) * scaledTumorVolume P s 0 := by
    rw [hmom_eq, initialVolumeConstant_def, scaledTumorVolume_def]
    ring
  have hpos1 : 0 < κ * ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2 :=
    mul_pos hsol.κ_pos hmom_pos
  have hpos2 : 0 < (P.lam / P.μ) * scaledTumorVolume P s 0 :=
    mul_pos (div_pos P.lam_pos P.μ_pos) (scaledTumorVolume_pos P hs0)
  linarith

/-- Global strict bootstrap inequality ensuring that the instantaneous active volume term
`(\kappa(\overline u - \widetilde u) - \lambda / \mu) h(t)` strictly exceeds twice the cumulative
dissipation and initial constant for all `t \ge 0` whenever `\kappa \ge \kappa_\star(\eta)`. -/
theorem scaledTumorVolume_bootstrap_gt {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hη : 0 < η) (hs_ge : ∀ t ≥ 0, η ≤ s t - P.ε)
    (hmom_pos : 0 < ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    (hκ : kappaStar P η ≤ κ) :
    ∀ t ≥ 0,
      2 * invasionRateCoeff P η * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) +
          2 * initialVolumeConstant P κ (s 0) u₀ <
        (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s t := by
  set A := κ * (P.uOver - P.uTilde) - P.lam / P.μ
  set B := invasionRateCoeff P η
  set γBar := initialVolumeConstant P κ (s 0) u₀
  have hA_pos : 0 < A := kappa_mul_sub_lam_div_pos hsurv hκ
  have hh_cont_Ici : ContinuousOn (scaledTumorVolume P s) (Ici 0) :=
    continuousOn_scaledTumorVolume P hsol.continuousOn_s
  let hExt : ℝ → ℝ := fun τ ↦ scaledTumorVolume P s (max 0 τ)
  have hhExt_cont : Continuous hExt :=
    hh_cont_Ici.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hprim_deriv : ∀ t : ℝ, HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, hExt τ) (hExt t) t :=
    fun t ↦ (intervalIntegral.integral_hasStrictDerivAt_right
      (hhExt_cont.intervalIntegrable 0 t)
      (hhExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hhExt_cont.continuousAt).hasDerivAt
  have hprim_eq : ∀ t ≥ 0, (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) =
      ∫ τ in (0 : ℝ)..t, hExt τ := fun t ht ↦ by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht] at hτ
    simp [hExt, max_eq_right hτ.1]
  let Φ : ℝ → ℝ := fun t ↦
    A * scaledTumorVolume P s t -
      2 * B * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) - 2 * γBar
  have hΦ_cont : ContinuousOn Φ (Ici 0) := by
    have hprim_cont : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) (Ici 0) :=
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t ↦
        (hprim_deriv t).continuousAt)).congr fun t ht ↦ hprim_eq t ht
    exact ((continuousOn_const.mul hh_cont_Ici).sub (continuousOn_const.mul hprim_cont)).sub
      continuousOn_const
  have hΦ0 : 0 < Φ 0 := by
    dsimp only [Φ, A, γBar]
    rw [intervalIntegral.integral_same, mul_zero, sub_zero]
    linarith [bootstrap_zero_gt hsol hmom_pos]
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad, hΦ_bad⟩ := hnot
  let Z : Set ℝ := {t | 0 ≤ t ∧ Φ t ≤ 0}
  have hZ_closed : IsClosed Z := isClosed_Ici.isClosed_le hΦ_cont continuousOn_const
  have hZ_ne : Z.Nonempty := ⟨t_bad, ht_bad, by dsimp only [Φ]; linarith⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
  set t₀ := sInf Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1
    (by rintro h0; have hm := ht₀_mem.2; rw [← h0] at hm; linarith)
  have hbefore : ∀ τ ∈ Ico 0 t₀, 0 < Φ τ := fun τ hτ ↦ by
    by_contra hle
    push Not at hle
    linarith [csInf_le hZ_bdd ⟨hτ.1, hle⟩, hτ.2]
  have hΦ_t₀ : Φ t₀ = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    have hlim : Tendsto Φ (𝓝[<] t₀) (𝓝 (Φ t₀)) :=
      (hΦ_cont t₀ ht₀_mem.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using hτ.1.le))
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using (hbefore τ ⟨hτ.1.le, hτ.2⟩).le
  have hprim_d_t₀ : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, scaledTumorVolume P s τ)
      (scaledTumorVolume P s t₀) t₀ := by
    have hev : (fun x ↦ ∫ τ in (0 : ℝ)..x, hExt τ) =ᶠ[𝓝 t₀]
        fun x ↦ ∫ τ in (0 : ℝ)..x, scaledTumorVolume P s τ := by
      filter_upwards [Ici_mem_nhds ht₀_pos] with x hx using (hprim_eq x hx).symm
    have hd := (hprim_deriv t₀).congr_of_eventuallyEq hev.symm
    simpa only [hExt, max_eq_right ht₀_pos.le] using hd
  have hh_d_t₀ : HasDerivAt (scaledTumorVolume P s)
      (deriv (scaledTumorVolume P s) t₀) t₀ :=
    (hasDerivAt_scaledTumorVolume P (hsol.differentiableAt_s ht₀_pos)).congr_deriv
      (deriv_scaledTumorVolume P (hsol.differentiableAt_s ht₀_pos)).symm
  have hΦ_d_t₀ : HasDerivAt Φ
      (A * deriv (scaledTumorVolume P s) t₀ - 2 * B * scaledTumorVolume P s t₀) t₀ :=
    ((hh_d_t₀.const_mul A).sub (hprim_d_t₀.const_mul (2 * B))).sub_const (2 * γBar)
  have hΦ_deriv_nonpos :
      A * deriv (scaledTumorVolume P s) t₀ - 2 * B * scaledTumorVolume P s t₀ ≤ 0 := by
    have hsl : Tendsto (slope Φ t₀) (𝓝[<] t₀)
        (𝓝 (A * deriv (scaledTumorVolume P s) t₀ - 2 * B * scaledTumorVolume P s t₀)) :=
      hΦ_d_t₀.tendsto_slope.mono_left (nhdsWithin_mono t₀ fun τ hτ ↦ ne_of_lt hτ)
    refine le_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ
    rw [slope_def_field, hΦ_t₀, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hbefore τ ⟨hτ.1.le, hτ.2⟩).le (sub_nonpos.mpr hτ.2.le)
  have hode_ge := scaledTumorVolume_deriv_ge hsurv hinit hsol hη hs_ge hu₀_le ht₀_pos
  have hhalf_eq :
      B * (∫ τ in (0 : ℝ)..t₀, scaledTumorVolume P s τ) + γBar =
        (1 / 2) * A * scaledTumorVolume P s t₀ := by
    dsimp only [Φ] at hΦ_t₀
    linarith
  have hderiv_lo :
      (1 / 2) * A * scaledTumorVolume P s t₀ ≤ (κ / P.μ) * deriv (scaledTumorVolume P s) t₀ := by
    dsimp only [A, B, γBar] at hhalf_eq ⊢
    linarith
  have hA_mul_lo :
      (1 / 2) * A ^ 2 * scaledTumorVolume P s t₀ ≤
        (κ / P.μ) * (A * deriv (scaledTumorVolume P s) t₀) := by
    have hmul := mul_le_mul_of_nonneg_left hderiv_lo hA_pos.le
    linarith [show A * ((1 / 2) * A * scaledTumorVolume P s t₀) =
        (1 / 2) * A ^ 2 * scaledTumorVolume P s t₀ by ring,
      show A * ((κ / P.μ) * deriv (scaledTumorVolume P s) t₀) =
        (κ / P.μ) * (A * deriv (scaledTumorVolume P s) t₀) by ring]
  have hdisc := lemma_6_2_strict_of_ge hsurv hκ
  rw [← invasionRateCoeff_def] at hdisc
  have hh_t₀_pos : 0 < scaledTumorVolume P s t₀ :=
    scaledTumorVolume_pos P (eps_lt_radius hsurv hinit hsol t₀ ht₀_pos.le)
  have hstrict_disc :
      (2 * κ / P.μ) * B * scaledTumorVolume P s t₀ <
        (1 / 2) * A ^ 2 * scaledTumorVolume P s t₀ := by
    have h1 : (2 * κ / P.μ) * B < (1 / 2) * A ^ 2 := by
      dsimp only [A, B]
      linarith [show (2 * κ / P.μ) * invasionRateCoeff P η =
        (1 / 2) * ((4 * κ / P.μ) * invasionRateCoeff P η) by ring]
    have hmul := mul_lt_mul_of_pos_right h1 hh_t₀_pos
    linarith
  have hA_mul_hi :
      (κ / P.μ) * (A * deriv (scaledTumorVolume P s) t₀) ≤
        (2 * κ / P.μ) * B * scaledTumorVolume P s t₀ := by
    have h1 : A * deriv (scaledTumorVolume P s) t₀ ≤ 2 * B * scaledTumorVolume P s t₀ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hsol.κ_pos P.μ_pos).le
    linarith [show (κ / P.μ) * (2 * B * scaledTumorVolume P s t₀) =
      (2 * κ / P.μ) * B * scaledTumorVolume P s t₀ by ring]
  linarith

/-- Cubic-exponential lower bound on the outer tumor radius `s(t)` for all `t \ge 0` whenever
`\kappa \ge \kappa_\star(\eta)` and the initial data satisfy the survival bounds, positive
second-moment excess, and concave exponential upper bound. -/
theorem cubic_radius_exp_lower_bound {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hη : 0 < η) (hs_ge : ∀ t ≥ 0, η ≤ s t - P.ε)
    (hmom_pos : 0 < ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    (hκ : kappaStar P η ≤ κ) :
    ∀ t ≥ 0,
      P.ε ^ 3 +
          (s 0 ^ 3 - P.ε ^ 3) *
            Real.exp ((P.μ / (2 * κ)) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * t) ≤
        s t ^ 3 := by
  have hboot := scaledTumorVolume_bootstrap_gt hsurv hinit hsol hη hs_ge hmom_pos hu₀_le hκ
  set rate := (P.μ / (2 * κ)) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ)
  have hderiv_ge : ∀ τ > 0,
      rate * scaledTumorVolume P s τ ≤ deriv (scaledTumorVolume P s) τ := by
    intro τ hτ
    have hode := scaledTumorVolume_deriv_ge hsurv hinit hsol hη hs_ge hu₀_le hτ
    have hb := hboot τ hτ.le
    have hhalf :
        (1 / 2) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s τ ≤
          (κ / P.μ) * deriv (scaledTumorVolume P s) τ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (div_pos P.μ_pos hsol.κ_pos).le
    have hκ_ne := hsol.κ_pos.ne'
    have hμ_ne := P.μ_pos.ne'
    have hlhs :
        (P.μ / κ) *
            ((1 / 2) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s τ) =
          rate * scaledTumorVolume P s τ := by
      dsimp only [rate]
      field_simp [hκ_ne]
    have hrhs : (P.μ / κ) * ((κ / P.μ) * deriv (scaledTumorVolume P s) τ) =
        deriv (scaledTumorVolume P s) τ := by
      field_simp [hκ_ne, hμ_ne]
    linarith
  intro T hT
  have hmono : MonotoneOn
      (fun τ ↦ scaledTumorVolume P s τ * Real.exp (-rate * τ)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      ((continuousOn_scaledTumorVolume P (hsol.continuousOn_s.mono Icc_subset_Ici_self)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
      (f' := fun τ ↦
        (deriv (scaledTumorVolume P s) τ - rate * scaledTumorVolume P s τ) *
          Real.exp (-rate * τ))
    · rw [interior_Icc]
      intro τ hτ
      have hdh : HasDerivAt (scaledTumorVolume P s) (deriv (scaledTumorVolume P s) τ) τ :=
        (hasDerivAt_scaledTumorVolume P (hsol.differentiableAt_s hτ.1)).congr_deriv
          (deriv_scaledTumorVolume P (hsol.differentiableAt_s hτ.1)).symm
      have hdexp : HasDerivAt (fun x ↦ Real.exp (-rate * x))
          (Real.exp (-rate * τ) * (-rate)) τ :=
        (((hasDerivAt_id' τ).const_mul (-rate)).exp).congr_deriv (by ring)
      exact ((hdh.mul hdexp).congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Icc]
      intro τ hτ
      exact mul_nonneg (by linarith [hderiv_ge τ hτ.1]) (Real.exp_pos _).le
  have h0 := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (rate * T)).le
  have hcancel :
      scaledTumorVolume P s T * Real.exp (-rate * T) * Real.exp (rate * T) =
        scaledTumorVolume P s T := by
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel, scaledTumorVolume_def, scaledTumorVolume_def] at hmul
  linarith

/-! ### Main exponential growth theorems -/

/-- Divergence `s(t) \to +\infty` and `\limsup_{t \to +\infty} s(t) = +\infty` from a
cubic-exponential lower bound with positive initial shell volume and positive growth rate. -/
private theorem tendsto_and_limsup_of_cubic_exp_lower {ε : ℝ} (hε : 0 < ε) {s : ℝ → ℝ}
    (hs0 : ε < s 0) {rate : ℝ} (hrate : 0 < rate)
    (hcubic : ∀ t ≥ 0, ε ^ 3 + (s 0 ^ 3 - ε ^ 3) * Real.exp (rate * t) ≤ s t ^ 3) :
    Tendsto s atTop atTop ∧ Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ := by
  have hvol_pos : 0 < s 0 ^ 3 - ε ^ 3 :=
    sub_pos.mpr (pow_lt_pow_left₀ hs0 hε.le (by norm_num : 3 ≠ 0))
  have hexp_top : Tendsto (fun t ↦ ε ^ 3 + (s 0 ^ 3 - ε ^ 3) * Real.exp (rate * t))
      atTop atTop :=
    tendsto_atTop_add_const_left atTop (ε ^ 3)
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop' hrate)).const_mul_atTop'
        hvol_pos)
  have hs_top : Tendsto s atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    set R := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hexp_top.eventually (eventually_ge_atTop (R ^ 3))] with t ht0 ht_cube
    have hcube_ge : R ^ 3 ≤ s t ^ 3 := ht_cube.trans (hcubic t ht0)
    have hR_le : R ≤ s t := by
      by_contra hlt
      push Not at hlt
      rcases le_or_gt (s t) 0 with hnonpos | hpos
      · have hst3 : s t ^ 3 ≤ 0 := by nlinarith [sq_nonneg (s t)]
        linarith [pow_pos hR_pos 3]
      · exact (pow_lt_pow_left₀ hlt hpos.le (by norm_num : 3 ≠ 0)).not_ge hcube_ge
    exact (le_max_left M 1).trans hR_le
  refine ⟨hs_top, (EReal.eq_top_iff_forall_lt _).mpr fun y ↦ ?_⟩
  have hev : ∀ᶠ t in atTop, ((y + 1 : ℝ) : EReal) ≤ (s t : EReal) := by
    filter_upwards [hs_top.eventually (eventually_ge_atTop (y + 1))] with t ht
    exact EReal.coe_le_coe_iff.mpr ht
  exact (EReal.coe_lt_coe_iff.mpr (by linarith : y < y + 1)).trans_le
    (Filter.le_limsup_of_frequently_le hev.frequently)

/-- Explicit exponential tumor expansion for any uniform shell-thickness lower bound
`\eta \in (0, s(0) - \varepsilon]` whenever `\kappa \ge \kappa_\star(\eta)`. -/
theorem theorem_1_5_explicit {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_gt : ∀ r ∈ Ioo P.ε (s 0), P.equilDensity < u₀ r)
    (hη : η ∈ Ioc 0 (s 0 - P.ε)) (hs_ge : ∀ t ≥ 0, η ≤ s t - P.ε)
    (hmom_pos : 0 < ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    (hκ : kappaStar P η ≤ κ) :
    (∀ t ≥ 0,
      P.ε ^ 3 +
          (s 0 ^ 3 - P.ε ^ 3) *
            Real.exp ((P.μ / (2 * κ)) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * t) ≤
        s t ^ 3) ∧
      Tendsto s atTop atTop ∧
      Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ := by
  have hinit := hasInitialBounds_of_invasion_hyp hsurv hsol hu₀_gt hu₀_le
  have hcubic := cubic_radius_exp_lower_bound hsurv hinit hsol hη.1 hs_ge hmom_pos hu₀_le hκ
  have hrate : 0 < (P.μ / (2 * κ)) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) :=
    mul_pos (div_pos P.μ_pos (mul_pos zero_lt_two hsol.κ_pos))
      (kappa_mul_sub_lam_div_pos hsurv hκ)
  obtain ⟨htend, hlimsup⟩ :=
    tendsto_and_limsup_of_cubic_exp_lower P.ε_pos hsol.ε_lt_s_zero hrate hcubic
  exact ⟨hcubic, htend, hlimsup⟩

/-- Explicit threshold theorem for exponential tumor expansion at the deterministic shell-thickness
bound `\eta = \mathrm{kappaIndepRadiusBound}(P, s(0), u_0)` whenever
`\kappa \ge \kappa_\star(\eta)`. -/
theorem theorem_1_5_remark {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hu₀_gt : ∀ r ∈ Ioo P.ε (s 0), P.equilDensity < u₀ r)
    (hmom_pos : 0 < ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hκ : kappaStar P (kappaIndepRadiusBound P (s 0) u₀) ≤ κ) :
    (∀ t ≥ 0,
      P.ε ^ 3 +
          (s 0 ^ 3 - P.ε ^ 3) *
            Real.exp ((P.μ / (2 * κ)) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * t) ≤
        s t ^ 3) ∧
      Tendsto s atTop atTop ∧
      Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ :=
  theorem_1_5_explicit hsurv hsol hu₀_gt
    ⟨kappaIndepRadiusBound_pos P hsurv hsol.ε_lt_s_zero u₀,
      kappaIndepRadiusBound_le_sub P hsurv hsol.ε_lt_s_zero u₀⟩
    (proposition_1_4_explicit hsurv hsol (equilDensity_lt_u₀_of_Ioo hsurv hsol hu₀_gt))
    hmom_pos hu₀_le hκ

/-- Existence of a positive reciprocal-diffusion threshold `\kappa_\star > 0` depending only on the
model parameters `(P, s_0, u_0)` such that every classical radial solution with initial outer
radius `s(0) = s_0` and `\kappa \ge \kappa_\star` undergoes unbounded expansion
`\limsup_{t \to +\infty} s(t) = +\infty` and `\lim_{t \to +\infty} s(t) = +\infty`. -/
theorem theorem_1_5 {P : AngiogenesisParams} {s₀ : ℝ} {u₀ : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀)
    (hu₀_gt : ∀ r ∈ Ioo P.ε s₀, P.equilDensity < u₀ r)
    (hmom_pos : 0 < ∫ r in P.ε..s₀, (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2)
    (hu₀_le : ∀ r ∈ Icc P.ε s₀, u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) :
    ∃ κStar > 0, ∀ {κ : ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
      s 0 = s₀ → κStar ≤ κ → IsClassicalRadialSolution P κ u₀ u s →
        Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ ∧ Tendsto s atTop atTop := by
  set η := kappaIndepRadiusBound P s₀ u₀
  have hη_pos : 0 < η := kappaIndepRadiusBound_pos P hsurv hs₀ u₀
  have hκStar_pos : 0 < kappaStar P η := by
    rw [kappaStar_def]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    refine mul_pos
      (div_pos (by norm_num) (mul_pos P.μ_pos (sq_pos_of_pos hsurv.uOver_sub_uTilde_pos))) ?_
    have hc := invasionRateCoeff_pos P hsurv hη_pos
    rw [invasionRateCoeff_def] at hc
    linarith [mul_pos P.Γ_pos P.uB_pos]
  refine ⟨kappaStar P η, hκStar_pos, ?_⟩
  intro κ u s hs_zero hκ hsol
  subst hs_zero
  obtain ⟨_, htend, hlimsup⟩ := theorem_1_5_remark hsurv hu₀_gt hmom_pos hu₀_le hsol hκ
  exact ⟨hlimsup, htend⟩

end Papers.arxiv_2607_05610
