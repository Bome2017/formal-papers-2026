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

public import Papers.arxiv_2607_05610.Dichotomy
public import Papers.arxiv_2607_05610.Survival
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Solution-Level Counterexample to Unguarded Lemma 5.2

This module constructs an explicit, genuine-carrier solution-level disproof of the unguarded
standalone statement of Lemma 5.2 (`\label{barrieradasopra}`, `JULY_31.tex`, `arXiv:2607.05610v2`,
lines 2000–2018), which omits the inner-layer lower bound `u_0 \ge \underline u` on
`[\varepsilon, s(0) - C_K]` (`\eqref{kolmjopjnhbgyugfcdrtesxzwea}`) from its stated hypotheses while
invoking it in its proof at line 2043 (`\eqref{qòwlwakpmofjnibhcduxjzkmox}`).

## Main declarations

* `Papers.arxiv_2607_05610.lemma_5_2_unguarded_solution_disproof`: exhibits survival-regime
  parameters `P`, a singleton compact subcritical diffusivity set `K = {\kappa}` with
  `C_K = compactSurvivalBound P K s_0` from Proposition 1.2, a `C^\infty` initial datum `u_0`
  satisfying `P.HasInitialBounds s_0 u_0`, endpoint Dirichlet compatibility, and the outer-layer
  `L^\infty` derivative bound, together with `S > 0`, such that **every** classical radial solution
  `(u, s)` starting from `(u_0, s_0)` with `\dot s(t) \ge -S` violates
  `\partial_r u(s(t), t) \le \beta (\overline u - \Gamma u_B / \lambda)` at a positive time
  `t_* > 0` via a short-time two-sine-mode parabolic supersolution on `[s(t) - L_0, s(t)]`.

## Formalization Notes

* **Section 5 Lemma 5.2 (`\label{barrieradasopra}`, `JULY_31.tex` lines 2000–2089,
  `arXiv:2607.05610v2`)**: `lemma_5_2_unguarded_solution_disproof` falsifies the stated conclusion
  `\eqref{PKA:SNFVBAol2dPjmsd}` whenever `\eqref{kolmjopjnhbgyugfcdrtesxzwea}` is dropped,
  complementing the initial-barrier counterexample `lemma_5_2_subbarrier_init_counterexample` and
  validating the added inner-layer hypothesis in `lemma_5_2`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_05610

/-! ### Moving-strip parabolic comparison principle on `[s(t) - L₀, s(t)]` -/

private theorem strip_second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax f x₀) (hd1 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x)
    (hd2 : DifferentiableAt ℝ (deriv f) x₀) : deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hf'0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hsl : Tendsto (slope (deriv f) x₀) (𝓝[>] x₀) (𝓝 (deriv (deriv f) x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2.hasDerivAt).mono_left
      (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)
  have hev_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ Ioi x₀ → 0 < slope (deriv f) x₀ x :=
    eventually_nhdsWithin_iff.mp (hsl.eventually (Ioi_mem_nhds hpos))
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hmax.and (hd1.and hev_nhds))
  set δ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hsub : Icc x₀ (x₀ + δ) ⊆ Metric.ball x₀ δ₀ := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2, show δ = δ₀ / 2 from rfl]
  have hcont : ContinuousOn f (Icc x₀ (x₀ + δ)) := fun x hx ↦
    (hball (hsub hx)).2.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo x₀ (x₀ + δ)) := fun x hx ↦
    (hball (hsub (Ioo_subset_Icc_self hx))).2.1.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f (lt_add_of_pos_right x₀ hδ_pos) hcont hdiff
  have hle : f (x₀ + δ) ≤ f x₀ :=
    (hball (hsub ⟨le_add_of_nonneg_right hδ_pos.le, le_rfl⟩)).1
  have hderiv_nonpos : deriv f c ≤ 0 := by
    rw [hc_eq, add_sub_cancel_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hδ_pos.le
  have hsl_pos : 0 < slope (deriv f) x₀ c :=
    (hball (hsub (Ioo_subset_Icc_self hc_mem))).2.2 hc_mem.1
  rw [slope_def_field, hf'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hc_mem.1)] at hsl_pos
  linarith

private theorem strip_deriv_nonneg_of_left_max {g : ℝ → ℝ} {t₀ : ℝ}
    (hd : DifferentiableAt ℝ g t₀) (hmax : ∀ᶠ τ in 𝓝[<] t₀, g τ ≤ g t₀) :
    0 ≤ deriv g t₀ := by
  have hsl : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 (deriv g t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono t₀ fun _ hτ ↦ ne_of_lt hτ)
  have hev : ∀ᶠ τ in 𝓝[<] t₀, 0 ≤ slope g t₀ τ := by
    filter_upwards [hmax, self_mem_nhdsWithin] with τ hle hlt
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (le_of_lt hlt))
  exact ge_of_tendsto hsl hev

private theorem isCompact_movingStrip {T₁ L₀ : ℝ} {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc 0 T₁)) :
    IsCompact {p : ℝ × ℝ | p.2 ∈ Icc 0 T₁ ∧ p.1 ∈ Icc (s p.2 - L₀) (s p.2)} := by
  have himg := isCompact_Icc.image_of_continuousOn hs_cont
  obtain ⟨S_max, hS_max⟩ := himg.bddAbove
  obtain ⟨S_min, hS_min⟩ := himg.bddBelow
  have hsub : {p : ℝ × ℝ | p.2 ∈ Icc 0 T₁ ∧ p.1 ∈ Icc (s p.2 - L₀) (s p.2)} ⊆
      Icc (S_min - L₀) S_max ×ˢ Icc 0 T₁ := by
    intro p hp
    have hs_mem : s p.2 ∈ s '' Icc 0 T₁ := ⟨p.2, hp.1, rfl⟩
    exact ⟨⟨by linarith [hS_min hs_mem, hp.2.1], hp.2.2.trans (hS_max hs_mem)⟩, hp.1⟩
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc 0 T₁} := isClosed_Icc.preimage continuous_snd
  have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) {p : ℝ × ℝ | p.2 ∈ Icc 0 T₁} :=
    hs_cont.comp continuousOn_snd fun _ hp ↦ hp
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc 0 T₁ ∧ s p.2 - L₀ ≤ p.1} :=
    h1.isClosed_le (hs_snd.sub continuousOn_const) continuousOn_fst
  have h3 : IsClosed {p : ℝ × ℝ | (p.2 ∈ Icc 0 T₁ ∧ s p.2 - L₀ ≤ p.1) ∧ p.1 ≤ s p.2} :=
    h2.isClosed_le continuousOn_fst (hs_snd.mono fun _ hp ↦ hp.1)
  convert h3 using 1
  ext p
  simp [and_assoc]

private theorem parabolic_comparison_moving_strip {T₁ L₀ κ c₀ : ℝ} {s : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} (hT : 0 < T₁) (hκ : 0 < κ) (hc₀ : 0 ≤ c₀)
    (hs_cont : ContinuousOn s (Icc 0 T₁))
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
      {p | p.2 ∈ Icc 0 T₁ ∧ p.1 ∈ Icc (s p.2 - L₀) (s p.2)})
    (hw_init : ∀ r ∈ Icc (s 0 - L₀) (s 0), w r 0 ≤ 0)
    (hw_bc : ∀ t ∈ Ioc 0 T₁, w (s t - L₀) t ≤ 0 ∧ w (s t) t ≤ 0)
    (hw_r1 : ∀ t ∈ Ioc 0 T₁, ∀ r ∈ Ioo (s t - L₀) (s t), DifferentiableAt ℝ (fun ρ ↦ w ρ t) r)
    (hw_r2 : ∀ t ∈ Ioc 0 T₁, ∀ r ∈ Ioo (s t - L₀) (s t),
      DifferentiableAt ℝ (deriv (fun ρ ↦ w ρ t)) r)
    (hw_t : ∀ t ∈ Ioc 0 T₁, ∀ r ∈ Ioo (s t - L₀) (s t), DifferentiableAt ℝ (fun τ ↦ w r τ) t)
    (hw_pde : ∀ t ∈ Ioc 0 T₁, ∀ r ∈ Ioo (s t - L₀) (s t), 0 < w r t →
      κ * deriv (fun τ ↦ w r τ) t ≤ deriv (deriv (fun ρ ↦ w ρ t)) r - c₀ * w r t) :
    ∀ t ∈ Icc 0 T₁, ∀ r ∈ Icc (s t - L₀) (s t), w r t ≤ 0 := by
  intro t₀ ht₀ r₀ hr₀
  by_contra hpos
  push Not at hpos
  set Q : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 T₁ ∧ p.1 ∈ Icc (s p.2 - L₀) (s p.2)}
  have hQ_comp : IsCompact Q := isCompact_movingStrip hs_cont
  have hQ_ne : Q.Nonempty := ⟨(r₀, t₀), ht₀, hr₀⟩
  set η : ℝ := w r₀ t₀ / (2 * T₁)
  have hη_pos : 0 < η := div_pos hpos (mul_pos zero_lt_two hT)
  set W : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 - η * p.2
  have hW_cont : ContinuousOn W Q :=
    hw_cont.sub (continuousOn_const.mul continuous_snd.continuousOn)
  obtain ⟨p, hpQ, hpmax⟩ := hQ_comp.exists_isMaxOn hQ_ne hW_cont
  have hWp_pos : 0 < W p := by
    have hle : W (r₀, t₀) ≤ W p := hpmax ⟨ht₀, hr₀⟩
    have hWr₀ : 0 < W (r₀, t₀) := by
      simp only [W, η]
      have hsub : w r₀ t₀ / (2 * T₁) * t₀ ≤ w r₀ t₀ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos zero_lt_two hT) zero_lt_two]
        nlinarith [ht₀.2]
      linarith
    exact hWr₀.trans_le hle
  have hwp_pos : 0 < w p.1 p.2 := by
    have hnonneg : 0 ≤ η * p.2 := mul_nonneg hη_pos.le hpQ.1.1
    linarith [show W p = w p.1 p.2 - η * p.2 from rfl]
  have hp_t_gt : 0 < p.2 := by
    rcases eq_or_lt_of_le hpQ.1.1 with heq | hlt
    · exfalso
      have h0 := hw_init p.1 (heq ▸ hpQ.2)
      rw [← heq] at hwp_pos
      linarith
    · exact hlt
  have hp_Ioc : p.2 ∈ Ioc 0 T₁ := ⟨hp_t_gt, hpQ.1.2⟩
  have hp_r_lo : s p.2 - L₀ < p.1 := by
    rcases eq_or_lt_of_le hpQ.2.1 with heq | hlt
    · exfalso
      have h0 := (hw_bc p.2 hp_Ioc).1
      rw [heq] at h0
      linarith
    · exact hlt
  have hp_r_hi : p.1 < s p.2 := by
    rcases eq_or_lt_of_le hpQ.2.2 with heq | hlt
    · exfalso
      have h0 := (hw_bc p.2 hp_Ioc).2
      rw [← heq] at h0
      linarith
    · exact hlt
  have hp_r_Ioo : p.1 ∈ Ioo (s p.2 - L₀) (s p.2) := ⟨hp_r_lo, hp_r_hi⟩
  have hloc_r : IsLocalMax (fun ρ ↦ w ρ p.2) p.1 := by
    filter_upwards [Ioo_mem_nhds hp_r_lo hp_r_hi] with ρ hρ
    have hmem : (ρ, p.2) ∈ Q := ⟨hpQ.1, hρ.1.le, hρ.2.le⟩
    have hle : W (ρ, p.2) ≤ W p := hpmax hmem
    simp only [W] at hle
    linarith
  have hd1_nhds : ∀ᶠ ρ in 𝓝 p.1, DifferentiableAt ℝ (fun x ↦ w x p.2) ρ := by
    filter_upwards [Ioo_mem_nhds hp_r_lo hp_r_hi] with ρ hρ
    exact hw_r1 p.2 hp_Ioc ρ hρ
  have hd2_nonpos : deriv (deriv (fun ρ ↦ w ρ p.2)) p.1 ≤ 0 :=
    strip_second_deriv_nonpos_of_isLocalMax hloc_r hd1_nhds (hw_r2 p.2 hp_Ioc p.1 hp_r_Ioo)
  have hleft_max : ∀ᶠ τ in 𝓝[<] p.2, W (p.1, τ) ≤ W p := by
    have hs_at : ContinuousWithinAt s (Icc 0 T₁) p.2 := hs_cont p.2 hpQ.1
    have hev_hi : ∀ᶠ τ in 𝓝 p.2, τ ∈ Icc 0 T₁ → p.1 < s τ :=
      eventually_nhdsWithin_iff.mp (hs_at.eventually (Ioi_mem_nhds hp_r_hi))
    have hev_lo : ∀ᶠ τ in 𝓝 p.2, τ ∈ Icc 0 T₁ → s τ - L₀ < p.1 :=
      eventually_nhdsWithin_iff.mp
        ((hs_at.sub continuousWithinAt_const).eventually (Iio_mem_nhds hp_r_lo))
    filter_upwards [nhdsWithin_le_nhds hev_hi, nhdsWithin_le_nhds hev_lo,
      Ioo_mem_nhdsLT hp_t_gt] with τ hhi hlo hτIoo
    have hτIcc : τ ∈ Icc 0 T₁ := ⟨hτIoo.1.le, hτIoo.2.le.trans hpQ.1.2⟩
    exact hpmax ⟨hτIcc, (hlo hτIcc).le, (hhi hτIcc).le⟩
  have hd_W_t : HasDerivAt (fun τ ↦ W (p.1, τ)) (deriv (fun τ ↦ w p.1 τ) p.2 - η) p.2 := by
    change HasDerivAt (fun τ ↦ w p.1 τ - η * τ) _ p.2
    refine (hw_t p.2 hp_Ioc p.1 hp_r_Ioo).hasDerivAt.sub ?_
    simpa using (hasDerivAt_id' p.2).const_mul η
  have hdt_ge : η ≤ deriv (fun τ ↦ w p.1 τ) p.2 := by
    have h0 := strip_deriv_nonneg_of_left_max hd_W_t.differentiableAt hleft_max
    rw [hd_W_t.deriv] at h0
    linarith
  have hpde := hw_pde p.2 hp_Ioc p.1 hp_r_Ioo hwp_pos
  have hc_nonneg : 0 ≤ c₀ * w p.1 p.2 := mul_nonneg hc₀ hwp_pos.le
  have hκ_pos : 0 < κ * deriv (fun τ ↦ w p.1 τ) p.2 :=
    mul_pos hκ (hη_pos.trans_le hdt_ge)
  linarith

/-! ### Explicit survival parameters and sharp bounds on `compactSurvivalBound` -/

private def disproofParams : AngiogenesisParams where
  μ := 1
  ε := 1
  Γ := 1
  uB := 1
  lam := 1
  uTilde := 2
  uUnder := 10
  uOver := 10 + 1 / 10000
  μ_pos := zero_lt_one
  ε_pos := zero_lt_one
  Γ_pos := zero_lt_one
  uB_pos := zero_lt_one
  lam_pos := zero_lt_one
  uTilde_pos := by norm_num
  uUnder_pos := by norm_num
  uOver_pos := by norm_num

private theorem disproofParams_equilDensity : disproofParams.equilDensity = 1 := by
  rw [AngiogenesisParams.equilDensity_def]; dsimp only [disproofParams]; norm_num

private theorem disproofParams_hasSurvivalRegime : disproofParams.HasSurvivalRegime := by
  rw [AngiogenesisParams.hasSurvivalRegime_iff, disproofParams_equilDensity]
  dsimp only [disproofParams]; norm_num

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_eq : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp_eq]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private theorem disproofParams_stationaryRadius_gt_two :
    2 < stationaryRadius disproofParams := by
  by_contra hle
  push Not at hle
  set P := disproofParams
  set R₀ := stationaryRadius P
  have hsurv := disproofParams_hasSurvivalRegime
  have hR₀_gt : 1 < R₀ := eps_lt_stationaryRadius hsurv
  have hR₀_eq : ∫ r in (1 : ℝ)..R₀, (stationaryDensity P R₀ r - 2) * r ^ 2 = 0 :=
    stationaryRadius_integral_eq_zero hsurv
  have hcosh_half : Real.cosh (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [exp_half_le_two]
  have hpos_on : ∀ r ∈ Icc (1 : ℝ) R₀, 5 ≤ (stationaryDensity P R₀ r - 2) * r ^ 2 := by
    intro r hr
    have hsh_sum : Real.sinh (r - 1) + Real.sinh (R₀ - r) =
        2 * Real.sinh ((R₀ - 1) / 2) * Real.cosh ((2 * r - 1 - R₀) / 2) := by
      have := sinh_add_sinh (r - 1) (R₀ - r)
      rwa [show (r - 1 + (R₀ - r)) / 2 = (R₀ - 1) / 2 by ring,
        show (r - 1 - (R₀ - r)) / 2 = (2 * r - 1 - R₀) / 2 by ring] at this
    have hsh_tot : Real.sinh (R₀ - 1) =
        2 * Real.sinh ((R₀ - 1) / 2) * Real.cosh ((R₀ - 1) / 2) := by
      have := sinh_add_sinh (R₀ - 1) 0
      simpa [show (R₀ - 1 + 0) / 2 = (R₀ - 1) / 2 by ring] using this
    have hsh_half_pos : 0 < Real.sinh ((R₀ - 1) / 2) :=
      Real.sinh_pos_iff.mpr (by linarith)
    have hsh_tot_pos : 0 < Real.sinh (R₀ - 1) := Real.sinh_pos_iff.mpr (by linarith)
    have hcosh_mid : Real.cosh ((R₀ - 1) / 2) ≤ 3 / 2 := by
      have h1 : |(R₀ - 1) / 2| ≤ |(1 / 2 : ℝ)| := by
        rw [abs_of_nonneg (by linarith), abs_of_pos (by norm_num)]
        linarith
      exact (Real.cosh_le_cosh.mpr h1).trans hcosh_half
    have hratio : 2 / 3 ≤ (Real.sinh (r - 1) + Real.sinh (R₀ - r)) / Real.sinh (R₀ - 1) := by
      rw [hsh_sum, hsh_tot]
      have hch_ge : (1 : ℝ) ≤ Real.cosh ((2 * r - 1 - R₀) / 2) := Real.one_le_cosh _
      have hch_pos : 0 < Real.cosh ((R₀ - 1) / 2) := Real.cosh_pos _
      rw [mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hsh_half_pos.ne')]
      rw [le_div_iff₀ hch_pos]
      nlinarith
    have hsh_r_nonneg : 0 ≤ Real.sinh (r - 1) := Real.sinh_nonneg_iff.mpr (by linarith [hr.1])
    have hsh_Rr_nonneg : 0 ≤ Real.sinh (R₀ - r) := Real.sinh_nonneg_iff.mpr (by linarith [hr.2])
    have hst_ge : 7 ≤ stationaryDensity P R₀ r := by
      rw [stationaryDensity_def, disproofParams_equilDensity]
      have hlam_sq : Real.sqrt P.lam = 1 := by simp [P, disproofParams]
      have huU : P.uUnder - 1 = 9 := by dsimp [P, disproofParams]; norm_num
      have huO : (9 : ℝ) ≤ P.uOver - 1 := by dsimp [P, disproofParams]; norm_num
      have hε : P.ε = 1 := rfl
      rw [hlam_sq, hε, huU, one_mul, one_mul, one_mul]
      have hnum : 9 * (Real.sinh (r - 1) + Real.sinh (R₀ - r)) ≤
          (P.uOver - 1) * Real.sinh (r - 1) + 9 * Real.sinh (R₀ - r) := by nlinarith
      have hdiv : 9 * ((Real.sinh (r - 1) + Real.sinh (R₀ - r)) / Real.sinh (R₀ - 1)) ≤
          ((P.uOver - 1) * Real.sinh (r - 1) + 9 * Real.sinh (R₀ - r)) / Real.sinh (R₀ - 1) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hnum hsh_tot_pos.le
      linarith
    have hr2_ge : 1 ≤ r ^ 2 := by nlinarith [hr.1]
    nlinarith
  have hcont : ContinuousOn (fun r : ℝ ↦ (stationaryDensity P R₀ r - 2) * r ^ 2) (Icc 1 R₀) :=
    (((contDiff_stationaryDensity P R₀ (n := 1)).continuous.sub continuous_const).mul
      (continuous_pow 2)).continuousOn
  have hint_pos : 0 < ∫ r in (1 : ℝ)..R₀, (stationaryDensity P R₀ r - 2) * r ^ 2 := by
    refine intervalIntegral.integral_pos hR₀_gt hcont (fun r hr ↦ ?_)
      ⟨1, ⟨le_rfl, hR₀_gt.le⟩, by linarith [hpos_on 1 ⟨le_rfl, hR₀_gt.le⟩]⟩
    linarith [hpos_on r (Ioc_subset_Icc_self hr)]
  linarith

private theorem disproof_deltaZero_bounds :
    (3 : ℝ) / (20 * 10 ^ 9) ≤ deltaZero disproofParams 1 (1 / 10 ^ 14) ∧
      deltaZero disproofParams 1 (1 / 10 ^ 14) ≤ 1 / (4 * 10 ^ 9) := by
  set P := disproofParams
  set κ : ℝ := 1 / 10 ^ 14
  set M := barrierFreqM P κ
  have hsurv := disproofParams_hasSurvivalRegime
  have heq : P.equilDensity = 1 := disproofParams_equilDensity
  have hM2_eq : M ^ 2 = (10 + 2 / 10 ^ 18) / 9 := by
    have hrad_nn : 0 ≤ (P.lam * P.uUnder +
        2 * κ * P.μ * (P.uOver - P.uUnder) * (P.uTilde - P.equilDensity)) /
        (P.uUnder - P.equilDensity) := by
      rw [heq]; dsimp only [P, disproofParams, κ]; norm_num
    dsimp only [M]; rw [barrierFreqM_def, Real.sq_sqrt hrad_nn, heq]
    dsimp only [P, disproofParams, κ]; norm_num
  have hM_ge1 : 1 ≤ M := by
    rw [← Real.sqrt_one]
    dsimp only [M]; rw [barrierFreqM_def, heq]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [P, disproofParams, κ]; norm_num
  have hM_le : M ≤ 10 / 9 := by
    have hM_nn : 0 ≤ M := (barrierFreqM_pos hsurv (by dsimp [κ]; norm_num)).le
    rw [← Real.sqrt_sq hM_nn, hM2_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hM_sub : M ^ 2 - P.lam = (1 + 2 / 10 ^ 18) / 9 := by
    rw [hM2_eq]; dsimp only [P, disproofParams]; norm_num
  have hnum_eq : κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder) = 1 / 10 ^ 18 := by
    rw [heq]; dsimp only [P, disproofParams, κ]; norm_num
  have hinvM_lo : (9 : ℝ) / 20 ≤ 1 / (2 * M) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hM_le]
  have hinvM_hi : 1 / (2 * M) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hM_ge1]
  have ht1_ge : (1 : ℝ) / 2 ≤ (stationaryRadius P - P.ε) / 2 := by
    have hR := disproofParams_stationaryRadius_gt_two
    have hε : P.ε = 1 := rfl
    linarith only [hR, hε]
  have ht2_ge : (9 : ℝ) / 10 ≤ 1 / M := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hM_le]
  have ht3_ge : (3 : ℝ) / 20 ≤ (1 / (2 * M)) * Real.sqrt ((P.uUnder - P.uTilde) *
      (1 - Real.exp (-1)) / (1 * (P.uOver + P.uUnder - P.equilDensity))) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [hexp1])
    have hrad : (1 / 9 : ℝ) ≤ (P.uUnder - P.uTilde) * (1 - Real.exp (-1)) /
        (1 * (P.uOver + P.uUnder - P.equilDensity)) := by
      rw [heq]; dsimp only [P, disproofParams]
      have h4 : (4 : ℝ) ≤ 8 * (1 - Real.exp (-1)) := by linarith only [hexp_neg1]
      rw [le_div_iff₀ (by norm_num)]
      linarith only [h4]
    have hsq : (1 / 3 : ℝ) ≤ Real.sqrt ((P.uUnder - P.uTilde) * (1 - Real.exp (-1)) /
        (1 * (P.uOver + P.uUnder - P.equilDensity))) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      exact Real.sqrt_le_sqrt hrad
    nlinarith only [hinvM_lo, hsq]
  set d4 := 1 * (κ * P.μ * (P.uOver - P.uTilde) *
      (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
    (1 / 10 ^ 18 : ℝ) +
    κ * 1 * P.μ * (P.uOver - P.uTilde) *
      (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
    2 * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity))
  set d5 := κ * 1 * P.μ * (P.uTilde - P.equilDensity) *
      ((3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) +
        1 * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) +
        1 ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity)) +
    2 * 1 * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity)
  have hd4_bnds : (4 : ℝ) ≤ d4 ∧ d4 ≤ 9 := by
    dsimp only [d4]
    rw [heq, hM_sub]
    dsimp only [P, disproofParams, κ]
    norm_num
  have hd5_bnds : (4 : ℝ) ≤ d5 ∧ d5 ≤ 9 := by
    dsimp only [d5]
    rw [heq, hM_sub]
    dsimp only [P, disproofParams, κ]
    norm_num
  have ht4_bnds : (3 : ℝ) / (20 * 10 ^ 9) ≤ (1 / (2 * M)) * Real.sqrt ((1 / 10 ^ 18) / d4) ∧
      (1 / (2 * M)) * Real.sqrt ((1 / 10 ^ 18) / d4) ≤ 1 / (4 * 10 ^ 9) := by
    have hrad_lo : (1 : ℝ) / (9 * 10 ^ 18) ≤ (1 / 10 ^ 18) / d4 := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [hd4_bnds.1])]
      nlinarith only [hd4_bnds.2]
    have hrad_hi : (1 / 10 ^ 18) / d4 ≤ 1 / (4 * 10 ^ 18) := by
      rw [div_le_div_iff₀ (by linarith only [hd4_bnds.1]) (by positivity)]
      nlinarith only [hd4_bnds.1]
    have hsq_lo : (1 : ℝ) / (3 * 10 ^ 9) ≤ Real.sqrt ((1 / 10 ^ 18) / d4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / (3 * 10 ^ 9)),
        show (1 / (3 * 10 ^ 9) : ℝ) ^ 2 = 1 / (9 * 10 ^ 18) by norm_num]
      exact Real.sqrt_le_sqrt hrad_lo
    have hsq_hi : Real.sqrt ((1 / 10 ^ 18) / d4) ≤ 1 / (2 * 10 ^ 9) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / (2 * 10 ^ 9)),
        show (1 / (2 * 10 ^ 9) : ℝ) ^ 2 = 1 / (4 * 10 ^ 18) by norm_num]
      exact Real.sqrt_le_sqrt hrad_hi
    exact ⟨by nlinarith only [hinvM_lo, hsq_lo],
      by nlinarith only [hinvM_hi, hsq_hi, Real.sqrt_nonneg ((1 / 10 ^ 18) / d4)]⟩
  have ht5_bnds : (3 : ℝ) / (20 * 10 ^ 9) ≤ (1 / (2 * M)) * Real.sqrt ((1 / 10 ^ 18) / d5) ∧
      (1 / (2 * M)) * Real.sqrt ((1 / 10 ^ 18) / d5) ≤ 1 / (4 * 10 ^ 9) := by
    have hrad_lo : (1 : ℝ) / (9 * 10 ^ 18) ≤ (1 / 10 ^ 18) / d5 := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [hd5_bnds.1])]
      nlinarith only [hd5_bnds.2]
    have hrad_hi : (1 / 10 ^ 18) / d5 ≤ 1 / (4 * 10 ^ 18) := by
      rw [div_le_div_iff₀ (by linarith only [hd5_bnds.1]) (by positivity)]
      nlinarith only [hd5_bnds.1]
    have hsq_lo : (1 : ℝ) / (3 * 10 ^ 9) ≤ Real.sqrt ((1 / 10 ^ 18) / d5) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / (3 * 10 ^ 9)),
        show (1 / (3 * 10 ^ 9) : ℝ) ^ 2 = 1 / (9 * 10 ^ 18) by norm_num]
      exact Real.sqrt_le_sqrt hrad_lo
    have hsq_hi : Real.sqrt ((1 / 10 ^ 18) / d5) ≤ 1 / (2 * 10 ^ 9) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / (2 * 10 ^ 9)),
        show (1 / (2 * 10 ^ 9) : ℝ) ^ 2 = 1 / (4 * 10 ^ 18) by norm_num]
      exact Real.sqrt_le_sqrt hrad_hi
    exact ⟨by nlinarith only [hinvM_lo, hsq_lo],
      by nlinarith only [hinvM_hi, hsq_hi, Real.sqrt_nonneg ((1 / 10 ^ 18) / d5)]⟩
  rw [deltaZero_def]
  change (3 : ℝ) / (20 * 10 ^ 9) ≤ min (min (min _ _) (min _ _)) _ ∧
    min (min (min _ _) (min _ _)) _ ≤ 1 / (4 * 10 ^ 9)
  rw [hnum_eq]
  refine ⟨le_min (le_min (le_min ((show (3 : ℝ) / (20 * 10 ^ 9) ≤ 1 / 2 by norm_num).trans ht1_ge)
      ((show (3 : ℝ) / (20 * 10 ^ 9) ≤ 9 / 10 by norm_num).trans ht2_ge))
      (le_min ((show (3 : ℝ) / (20 * 10 ^ 9) ≤ 3 / 20 by norm_num).trans ht3_ge) ht4_bnds.1))
      ht5_bnds.1,
    (min_le_right _ _).trans ht5_bnds.2⟩

private theorem disproof_compactSurvivalBound_bounds :
    (3 : ℝ) / 10 ^ 11 ≤ compactSurvivalBound disproofParams {(1 / 10 ^ 14 : ℝ)} 2 ∧
      compactSurvivalBound disproofParams {(1 / 10 ^ 14 : ℝ)} 2 ≤ 7 / 10 ^ 11 := by
  set P := disproofParams
  set κ : ℝ := 1 / 10 ^ 14
  set K : Set ℝ := {κ}
  have hsurv := disproofParams_hasSurvivalRegime
  have heq : P.equilDensity = 1 := disproofParams_equilDensity
  have hK_ne : K.Nonempty := ⟨κ, rfl⟩
  have hK_comp : IsCompact K := isCompact_singleton
  have hK_pos : K ⊆ Ioi 0 := fun x hx ↦ by
    rw [mem_singleton_iff] at hx; subst hx; dsimp [κ]; norm_num
  have hc_eq : compactSurvivalBound P K 2 = deltaOne P 1 κ 2 := by
    rw [compactSurvivalBound_eq_sInf P 2 hK_ne hK_comp hK_pos, Set.image_singleton, csInf_singleton,
      deltaStar_def]
  rw [hc_eq]
  have hδ₀ := disproof_deltaZero_bounds
  set Mt := barrierFreqMtilde P κ
  have hMt_pos : 0 < Mt := barrierFreqMtilde_pos hsurv (by dsimp [κ]; norm_num)
  have hlog_hi : Real.log (P.uOver * P.lam / (P.Γ * P.uB)) ≤ 4 := by
    have hval : P.uOver * P.lam / (P.Γ * P.uB) = 100001 / 10000 := by
      dsimp [P, disproofParams]; norm_num
    rw [hval]
    have hexp4 : (100001 / 10000 : ℝ) ≤ Real.exp 4 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith only [hpow]
    exact Real.log_le_iff_le_exp (by norm_num) |>.mpr hexp4
  have hlog_nn : 0 ≤ Real.log (P.uOver * P.lam / (P.Γ * P.uB)) := by
    refine Real.log_nonneg ?_
    dsimp [P, disproofParams]; norm_num
  have hMt2_eq : Mt ^ 2 = 2 * κ * (P.uTilde - 1) *
      (P.uOver - P.uUnder + Real.log (P.uOver * P.lam / (P.Γ * P.uB))) := by
    dsimp only [Mt]
    rw [barrierFreqMtilde_sq hsurv (by dsimp [κ]; norm_num), heq]
    dsimp only [P, disproofParams]; ring
  have hMt2_le : Mt ^ 2 ≤ 9 / 10 ^ 14 := by
    rw [hMt2_eq]
    have h2κ : 2 * κ * (P.uTilde - 1) = 2 / 10 ^ 14 := by dsimp [P, disproofParams, κ]; norm_num
    have hu : P.uOver - P.uUnder = 1 / 10000 := by dsimp [P, disproofParams]; norm_num
    rw [h2κ, hu]
    nlinarith only [hlog_hi]
  have hMt_le : Mt ≤ 3 / 10 ^ 7 := by
    rw [← Real.sqrt_sq hMt_pos.le]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 10 ^ 7),
      show (3 / 10 ^ 7 : ℝ) ^ 2 = 9 / 10 ^ 14 by norm_num]
    exact Real.sqrt_le_sqrt hMt2_le
  have hδ₀_div4_hi : deltaZero P 1 κ / 4 ≤ 1 / (16 * 10 ^ 9) := by linarith only [hδ₀.2]
  have hδ₀_div4_lo : (3 : ℝ) / 10 ^ 11 ≤ deltaZero P 1 κ / 4 := by linarith only [hδ₀.1]
  have hinvMt_ge : (1 : ℝ) ≤ 1 / Mt := by
    rw [le_div_iff₀ hMt_pos]; linarith only [hMt_le]
  have hinv2Mt_ge : (10 ^ 7 : ℝ) / 6 ≤ 1 / (2 * Mt) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hMt_le]
  have ht4_ge : (1 : ℝ) ≤ (1 / (2 * Mt)) * Real.sqrt ((P.uUnder - P.uTilde) / (4 * P.uUnder)) := by
    have hrad : (1 / 9 : ℝ) ≤ (P.uUnder - P.uTilde) / (4 * P.uUnder) := by
      dsimp [P, disproofParams]; norm_num
    have hsq : (1 / 3 : ℝ) ≤ Real.sqrt ((P.uUnder - P.uTilde) / (4 * P.uUnder)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      exact Real.sqrt_le_sqrt hrad
    nlinarith only [hinv2Mt_ge, hsq]
  have hnum_eq : κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder) = 1 / 10 ^ 18 := by
    rw [heq]; dsimp [P, disproofParams, κ]; norm_num
  set d5 := 1 * (1 / 10 ^ 18 + κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
    κ * 1 * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
    4 * P.Γ * P.uB * Mt ^ 2 / P.lam)
  set d6 := 1 * (κ * P.μ * (P.uTilde - P.equilDensity) * (3 * P.uOver + 2 * P.uUnder +
    1 * (3 * P.uOver + 4 * P.uUnder) + 1 ^ 2 * (P.uOver + P.uUnder)) +
    4 * P.Γ * P.uB * Mt ^ 2 / P.lam)
  have hd5_pos : 0 < d5 := by
    dsimp only [d5]; dsimp only [P, disproofParams, κ]
    have hMt2_nn : 0 ≤ Mt ^ 2 := sq_nonneg Mt
    linarith only [hMt2_nn]
  have hd5_le : d5 ≤ 1 / 10 ^ 11 := by
    dsimp only [d5]; dsimp only [P, disproofParams, κ]
    nlinarith only [hMt2_le]
  have hd6_pos : 0 < d6 := by
    dsimp only [d6]; rw [heq]; dsimp only [P, disproofParams, κ]
    have hMt2_pos : 0 < Mt ^ 2 := sq_pos_of_pos hMt_pos
    linarith only [hMt2_pos]
  have hd6_le : d6 ≤ 1 / 10 ^ 11 := by
    dsimp only [d6]; rw [heq]; dsimp only [P, disproofParams, κ]
    nlinarith only [hMt2_le]
  have ht5_ge : (1 : ℝ) ≤ (1 / (2 * Mt)) * Real.sqrt ((1 / 10 ^ 18) / d5) := by
    have hrad : (1 / 10 ^ 8 : ℝ) ≤ (1 / 10 ^ 18) / d5 := by
      rw [le_div_iff₀ hd5_pos]; nlinarith only [hd5_le]
    have hsq : (1 / 10 ^ 4 : ℝ) ≤ Real.sqrt ((1 / 10 ^ 18) / d5) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 4),
        show (1 / 10 ^ 4 : ℝ) ^ 2 = 1 / 10 ^ 8 by norm_num]
      exact Real.sqrt_le_sqrt hrad
    nlinarith only [hinv2Mt_ge, hsq]
  have ht6_ge : (1 : ℝ) ≤ (1 / (2 * Mt)) * Real.sqrt ((1 / 10 ^ 18) / d6) := by
    have hrad : (1 / 10 ^ 8 : ℝ) ≤ (1 / 10 ^ 18) / d6 := by
      rw [le_div_iff₀ hd6_pos]; nlinarith only [hd6_le]
    have hsq : (1 / 10 ^ 4 : ℝ) ≤ Real.sqrt ((1 / 10 ^ 18) / d6) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 4),
        show (1 / 10 ^ 4 : ℝ) ^ 2 = 1 / 10 ^ 8 by norm_num]
      exact Real.sqrt_le_sqrt hrad
    nlinarith only [hinv2Mt_ge, hsq]
  have hhalf_ge : (1 : ℝ) / 2 ≤ ((2 : ℝ) - P.ε) / 2 := by
    have hε : P.ε = 1 := rfl; linarith only [hε]
  rw [deltaOne_def]
  change (3 : ℝ) / 10 ^ 11 ≤ min (min (min _ _) (min _ _)) (min _ _) ∧
    min (min (min _ _) (min _ _)) (min _ _) ≤ 7 / 10 ^ 11
  rw [hnum_eq]
  change (3 : ℝ) / 10 ^ 11 ≤ min (min (min _ _) (min (1 / Mt) _)) (min _ _) ∧ _
  refine ⟨le_min (le_min (le_min hδ₀_div4_lo
      ((show (3 : ℝ) / 10 ^ 11 ≤ 1 / 2 by norm_num).trans hhalf_ge))
      (le_min ((show (3 : ℝ) / 10 ^ 11 ≤ 1 by norm_num).trans hinvMt_ge)
        ((show (3 : ℝ) / 10 ^ 11 ≤ 1 by norm_num).trans ht4_ge)))
      (le_min ((show (3 : ℝ) / 10 ^ 11 ≤ 1 by norm_num).trans ht5_ge)
        ((show (3 : ℝ) / 10 ^ 11 ≤ 1 by norm_num).trans ht6_ge)),
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (hδ₀_div4_hi.trans (by norm_num))))⟩

/-! ### Smooth initial profile `disproofU₀` and `outerGradientBoundBeta` estimate -/

private def disproofU₀ (r : ℝ) : ℝ :=
  1 + 9 * Real.smoothTransition (2 * (3 / 2 - r)) +
    (9 + 1 / 10000) *
      Real.smoothTransition ((r - (2 - 4 * (7 / 10 ^ 11) / 3)) / ((7 / 10 ^ 11) / 3))

private theorem disproofU₀_contDiff : ContDiff ℝ (⊤ : ℕ∞) disproofU₀ := by
  unfold disproofU₀
  exact (contDiff_const.add (contDiff_const.mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))))).add
    (contDiff_const.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).div_const _)))

private theorem disproofU₀_eq_one_on_mid {r : ℝ}
    (hr_lo : (3 : ℝ) / 2 ≤ r) (hr_hi : r ≤ 2 - 4 * (7 / 10 ^ 11) / 3) :
    disproofU₀ r = 1 := by
  unfold disproofU₀
  have h1 : Real.smoothTransition (2 * (3 / 2 - r)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition ((r - (2 - 4 * (7 / 10 ^ 11) / 3)) / ((7 / 10 ^ 11) / 3)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  rw [h1, h2]; ring

private theorem disproofU₀_eq_uOver_on_outer {r : ℝ} (hr : 2 - 7 / 10 ^ 11 ≤ r) :
    disproofU₀ r = disproofParams.uOver := by
  unfold disproofU₀
  have h1 : Real.smoothTransition (2 * (3 / 2 - r)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition ((r - (2 - 4 * (7 / 10 ^ 11) / 3)) / ((7 / 10 ^ 11) / 3)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))
  rw [h1, h2]; dsimp [disproofParams]; ring

private theorem disproofU₀_eps : disproofU₀ disproofParams.ε = disproofParams.uUnder := by
  unfold disproofU₀
  have hε : disproofParams.ε = 1 := rfl
  rw [hε]
  have h1 : Real.smoothTransition (2 * (3 / 2 - (1 : ℝ))) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : Real.smoothTransition (((1 : ℝ) - (2 - 4 * (7 / 10 ^ 11) / 3)) /
      ((7 / 10 ^ 11) / 3)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by norm_num))
  rw [h1, h2]; dsimp [disproofParams]; ring

private theorem disproofU₀_s₀ : disproofU₀ 2 = disproofParams.uOver :=
  disproofU₀_eq_uOver_on_outer (by norm_num)

private theorem disproofU₀_hasInitialBounds : disproofParams.HasInitialBounds 2 disproofU₀ := by
  rw [AngiogenesisParams.hasInitialBounds_iff, disproofParams_equilDensity]
  intro r hr
  have hε : disproofParams.ε = 1 := rfl
  have huO : disproofParams.uOver = 10 + 1 / 10000 := rfl
  rw [hε] at hr
  rw [huO]
  unfold disproofU₀
  set y1 := 2 * (3 / 2 - r)
  set y2 := (r - (2 - 4 * (7 / 10 ^ 11) / 3)) / ((7 / 10 ^ 11) / 3)
  have h1_nn := Real.smoothTransition.nonneg y1
  have h1_le1 := Real.smoothTransition.le_one y1
  have h2_nn := Real.smoothTransition.nonneg y2
  have h2_le1 := Real.smoothTransition.le_one y2
  constructor
  · nlinarith only [h1_nn, h2_nn]
  · rcases le_or_gt r (3 / 2) with hr32 | hr32
    · have hy2 : Real.smoothTransition y2 = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by change r - _ ≤ 0; linarith only [hr32])
            (by norm_num))
      rw [hy2]; nlinarith only [h1_le1]
    · have hy1 : Real.smoothTransition y1 = 0 :=
        Real.smoothTransition.zero_of_nonpos (by change 2 * (3 / 2 - r) ≤ 0; linarith only [hr32])
      rw [hy1]; nlinarith only [h2_le1]

/-! ### Solution-level disproof of unguarded Lemma 5.2 -/

/-- Explicit solution-level counterexample to the unguarded statement of Lemma 5.2
(`\label{barrieradasopra}`, `JULY_31.tex` lines 2000–2018) when the inner-layer lower bound
`u_0 \ge \underline u` on `[\varepsilon, s(0) - C_K]` (`\eqref{kolmjopjnhbgyugfcdrtesxzwea}`) is
omitted. All standing hypotheses (`P.HasSurvivalRegime`, `P.HasInitialBounds s₀ u₀`, `u_0`
`C^\infty`, `u_0(\varepsilon) = \underline u`, `u_0(s_0) = \overline u`), compact subcritical
diffusivity regime `K \subset (0, \lambda / (\mu(\overline u - \widetilde u)))`, Proposition 1.2
constant `C_K = compactSurvivalBound P K s₀`, outer-layer `L^\infty` gradient condition, and `S > 0`
hold, yet every classical radial solution `(u, s)` with `\dot s \ge -S` exceeds
`\beta(\overline u - \Gamma u_B / \lambda)` at `r = s(t_*)` at an explicit short positive time
`t_* > 0`. -/
theorem lemma_5_2_unguarded_solution_disproof :
    ∃ (P : AngiogenesisParams) (K : Set ℝ) (κ S s₀ : ℝ) (u₀ : ℝ → ℝ),
      P.HasSurvivalRegime ∧ IsCompact K ∧ K ⊆ Ioi 0 ∧
      K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))) ∧ κ ∈ K ∧ 0 < S ∧ P.ε < s₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) u₀ ∧ P.HasInitialBounds s₀ u₀ ∧
      u₀ P.ε = P.uUnder ∧ u₀ s₀ = P.uOver ∧
      0 < compactSurvivalBound P K s₀ ∧
      compactSurvivalBound P K s₀ < s₀ - P.ε ∧
      eLpNorm (derivWithin u₀ (Icc (s₀ - compactSurvivalBound P K s₀) s₀)) ∞
        (volume.restrict (Icc (s₀ - compactSurvivalBound P K s₀) s₀)) <
          ENNReal.ofReal
            ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * compactSurvivalBound P K s₀)) ∧
      ∀ (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
        s 0 = s₀ → IsClassicalRadialSolution P κ u₀ u s →
        (∀ t > 0, -S ≤ deriv s t) →
        ∃ t > 0,
          outerGradientBoundBeta P κ (compactSurvivalBound P K s₀) S s₀ u₀ *
              (P.uOver - P.equilDensity) <
            derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) (s t) := by
  set P := disproofParams
  set κ : ℝ := 1 / 10 ^ 14
  set K : Set ℝ := {κ}
  set S : ℝ := 100
  set s₀ : ℝ := 2
  set u₀ := disproofU₀
  set C_K := compactSurvivalBound P K s₀
  have hsurv := disproofParams_hasSurvivalRegime
  have heq : P.equilDensity = 1 := disproofParams_equilDensity
  have hK_comp : IsCompact K := isCompact_singleton
  have hK_sub_crit : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))) := by
    intro x hx
    rw [mem_singleton_iff] at hx; subst hx
    dsimp [P, disproofParams, κ]; norm_num
  have hK_pos : K ⊆ Ioi 0 := fun x hx ↦ (hK_sub_crit hx).1
  have hCK_bnds : (3 : ℝ) / 10 ^ 11 ≤ C_K ∧ C_K ≤ 7 / 10 ^ 11 :=
    disproof_compactSurvivalBound_bounds
  have hCK_pos : 0 < C_K := by linarith [hCK_bnds.1]
  have hCK_lt : C_K < s₀ - P.ε := by
    have hε : P.ε = 1 := rfl
    dsimp [s₀]; linarith [hCK_bnds.2]
  have heq_outer : EqOn u₀ (fun _ ↦ P.uOver) (Icc (s₀ - C_K) s₀) := fun r hr ↦ by
    have hle : 2 - 7 / 10 ^ 11 ≤ r := by linarith [hr.1, hCK_bnds.2]
    exact disproofU₀_eq_uOver_on_outer hle
  have hdw_zero : ∀ r ∈ Icc (s₀ - C_K) s₀, derivWithin u₀ (Icc (s₀ - C_K) s₀) r = 0 := by
    intro r hr
    have hc : HasDerivWithinAt (fun _ : ℝ ↦ P.uOver) 0 (Icc (s₀ - C_K) s₀) r :=
      hasDerivWithinAt_const r _ P.uOver
    have hd : HasDerivWithinAt u₀ 0 (Icc (s₀ - C_K) s₀) r :=
      hc.congr (fun x hx ↦ heq_outer hx) (heq_outer hr)
    exact hd.derivWithin (uniqueDiffOn_Icc (sub_lt_self s₀ hCK_pos) r hr)
  have heLp_zero : eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) = 0 := by
    have hae : derivWithin u₀ (Icc (s₀ - C_K) s₀) =ᵐ[volume.restrict (Icc (s₀ - C_K) s₀)]
        (0 : ℝ → ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hdw_zero r hr
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  have hrhs_pos : 0 < (P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K) := by
    have hnum : 0 < P.lam * P.uOver - P.Γ * P.uB := by
      dsimp [P, disproofParams]; norm_num
    exact div_pos hnum (mul_pos P.lam_pos hCK_pos)
  have heLp_lt : eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)) := by
    rw [heLp_zero]
    exact ENNReal.ofReal_pos.mpr hrhs_pos
  have hL_zero : outerLayerDerivSupNorm s₀ C_K u₀ = 0 := by
    rw [outerLayerDerivSupNorm_def, heLp_zero, ENNReal.toReal_zero]
  have hβ_le : outerGradientBoundBeta P κ C_K S s₀ u₀ ≤ 5 * 10 ^ 5 := by
    rw [outerGradientBoundBeta_def]
    change max (max _ _) (outerLayerDerivSupNorm s₀ C_K u₀ / _) ≤ _
    rw [hL_zero, zero_div]
    refine max_le (max_le ?_ ?_) (by norm_num)
    · have hκS : κ * S = 1 / 10 ^ 12 := by dsimp [κ, S]; norm_num
      have hsq : Real.sqrt ((κ * S) ^ 2 + 4 * P.lam) ≤ 5 / 2 := by
        rw [hκS]; dsimp [P, disproofParams]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · have hlog : Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity)) ≤
          1 / 90000 := by
        rw [heq]; dsimp [P, disproofParams]
        have hpos : (0 : ℝ) < (10 + 1 / 10000 - 1) / (10 - 1) := by norm_num
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hinvC : 1 / C_K ≤ 10 ^ 11 / 3 := by
        rw [div_le_iff₀ hCK_pos]; linarith [hCK_bnds.1]
      have hlog_nn : 0 ≤ Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity)) := by
        refine Real.log_nonneg ?_
        rw [heq]; dsimp [P, disproofParams]; norm_num
      nlinarith only [hlog, hinvC, hlog_nn]
  refine ⟨P, K, κ, S, s₀, u₀, hsurv, hK_comp, hK_pos, hK_sub_crit, rfl, by dsimp [S]; norm_num,
    by dsimp [P, disproofParams, s₀]; norm_num, disproofU₀_contDiff, disproofU₀_hasInitialBounds,
    disproofU₀_eps, disproofU₀_s₀, hCK_pos, hCK_lt, heLp_lt, ?_⟩
  intro u s hs₀ hsol _hs_deriv
  set c_hi : ℝ := 7 / 10 ^ 11
  set L₀ : ℝ := 4 * c_hi
  have hL₀_pos : 0 < L₀ := by dsimp [L₀, c_hi]; norm_num
  set Δ : ℝ := P.uOver - P.equilDensity
  have hΔ_eq : Δ = 9 + 1 / 10000 := by
    dsimp only [Δ]; rw [heq]; dsimp [P, disproofParams]; norm_num
  have hΔ_pos : 0 < Δ := hsurv.uOver_sub_equilDensity_pos
  set a : ℝ := Real.pi / L₀
  have ha_pos : 0 < a := div_pos Real.pi_pos hL₀_pos
  have ha_lo : (10 ^ 10 : ℝ) < a := by
    dsimp [a, L₀, c_hi]
    rw [lt_div_iff₀ (by norm_num)]
    linarith [Real.pi_gt_three]
  have ha_hi : a < 10 ^ 11 / 7 := by
    dsimp [a, L₀, c_hi]
    rw [div_lt_iff₀ (by norm_num)]
    linarith [Real.pi_lt_four]
  set γ₁ : ℝ := a ^ 2 / κ
  set γ₂ : ℝ := 4 * a ^ 2 / κ
  set tStar : ℝ := κ * Real.log 2 / a ^ 2
  have ht_pos : 0 < tStar := div_pos (mul_pos (by dsimp [κ]; norm_num) (Real.log_pos one_lt_two))
    (sq_pos_of_pos ha_pos)
  have ht_small : tStar ≤ 1 / 1000 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [tStar]
    rw [div_le_iff₀ (sq_pos_of_pos ha_pos)]
    have ha2 : (10 ^ 20 : ℝ) ≤ a ^ 2 := by nlinarith only [ha_lo]
    dsimp [κ]; nlinarith only [hlog2, ha2]
  have hinit_s : P.HasInitialBounds (s 0) u₀ := hs₀.symm ▸ disproofU₀_hasInitialBounds
  have hsol_bnds := radial_solution_bounds hsurv hinit_s hsol
  have hsol_exp := radius_exp_bounds hsurv hinit_s hsol
  have hsol_deriv := radius_deriv_bounds hsurv hinit_s hsol
  have hs_range : ∀ t ∈ Icc 0 tStar, (3 / 2 : ℝ) ≤ s t ∧ s t ≤ 3 := by
    intro t ht
    have hb := hsol_exp t ht.1
    rw [hs₀] at hb
    have hε : P.ε = 1 := rfl
    have hlo_e : 1 / 2 ≤ Real.exp (-P.μ * (P.uTilde - P.equilDensity) * t) := by
      have hexp_arg : -P.μ * (P.uTilde - P.equilDensity) * t = -t := by
        rw [heq]; dsimp [P, disproofParams]; ring
      rw [hexp_arg]
      linarith only [Real.add_one_le_exp (-t), ht.2, ht_small]
    have hhi_e : Real.exp (P.μ * (P.uOver - P.uTilde) * t) ≤ 2 := by
      have harg : P.μ * (P.uOver - P.uTilde) * t ≤ 1 / 2 := by
        have hmu : P.μ * (P.uOver - P.uTilde) = 8 + 1 / 10000 := by
          dsimp [P, disproofParams]; norm_num
        rw [hmu]
        linarith only [ht.2, ht_small]
      exact (Real.exp_le_exp.mpr harg).trans exp_half_le_two
    rw [hε] at hb
    dsimp only [s₀] at hb
    exact ⟨by linarith only [hb.1, hlo_e], by linarith only [hb.2, hhi_e]⟩
  have hs_strip_eps : ∀ t ∈ Icc 0 tStar, P.ε < s t - L₀ := fun t ht ↦ by
    have h1 := (hs_range t ht).1
    have hε : P.ε = 1 := rfl
    dsimp [L₀, c_hi]; linarith only [h1, hε]
  have hs_deriv_abs : ∀ t ∈ Ioc 0 tStar, |deriv s t| ≤ 20 := fun t ht ↦ by
    have hdr := hsol_deriv t ht.1
    have hrng := hs_range t ⟨ht.1.le, ht.2⟩
    have hε : disproofParams.ε = 1 := rfl
    have hc1 : disproofParams.μ * (disproofParams.uTilde - disproofParams.equilDensity) = 1 := by
      change P.μ * (P.uTilde - P.equilDensity) = 1
      rw [heq]; dsimp [P, disproofParams]; norm_num
    have hc2 : disproofParams.μ * (disproofParams.uOver - disproofParams.uTilde) =
        8 + 1 / 10000 := by
      dsimp [disproofParams]; norm_num
    rw [hε, neg_mul, hc1, hc2] at hdr
    rw [abs_le]
    exact ⟨by linarith only [hdr.1, hrng.2], by linarith only [hdr.2, hrng.2]⟩
  let F : ℝ → ℝ → ℝ := fun x t ↦
    Δ * (1 - (2 / 5) * Real.exp (-γ₁ * t) * Real.sin (a * x) +
      (2 / 5) * Real.exp (-γ₂ * t) * Real.sin (2 * a * x))
  let G : ℝ → ℝ → ℝ := fun r t ↦ F (s t - r) t
  let Fx : ℝ → ℝ → ℝ := fun x t ↦
    Δ * (-(2 / 5) * a * Real.exp (-γ₁ * t) * Real.cos (a * x) +
      (4 / 5) * a * Real.exp (-γ₂ * t) * Real.cos (2 * a * x))
  let Fxx : ℝ → ℝ → ℝ := fun x t ↦
    Δ * ((2 / 5) * a ^ 2 * Real.exp (-γ₁ * t) * Real.sin (a * x) -
      (8 / 5) * a ^ 2 * Real.exp (-γ₂ * t) * Real.sin (2 * a * x))
  let Ft : ℝ → ℝ → ℝ := fun x t ↦
    Δ * ((2 / 5) * γ₁ * Real.exp (-γ₁ * t) * Real.sin (a * x) -
      (2 / 5) * γ₂ * Real.exp (-γ₂ * t) * Real.sin (2 * a * x))
  have hG_r1 : ∀ t r : ℝ, HasDerivAt (fun ρ ↦ G ρ t) (-Fx (s t - r) t) r := by
    intro t r
    have hlin : HasDerivAt (fun ρ ↦ s t - ρ) (-1) r := by
      simpa using (hasDerivAt_id' r).const_sub (s t)
    have hsin1 : HasDerivAt (fun ρ ↦ Real.sin (a * (s t - ρ)))
        (Real.cos (a * (s t - r)) * (-a)) r := by
      refine ((Real.hasDerivAt_sin (a * (s t - r))).comp r (hlin.const_mul a)).congr_deriv ?_
      ring
    have hsin2 : HasDerivAt (fun ρ ↦ Real.sin (2 * a * (s t - ρ)))
        (Real.cos (2 * a * (s t - r)) * (-(2 * a))) r := by
      refine ((Real.hasDerivAt_sin (2 * a * (s t - r))).comp r
        (hlin.const_mul (2 * a))).congr_deriv ?_
      ring
    change HasDerivAt (fun ρ ↦
      Δ * (1 - (2 / 5) * Real.exp (-γ₁ * t) * Real.sin (a * (s t - ρ)) +
        (2 / 5) * Real.exp (-γ₂ * t) * Real.sin (2 * a * (s t - ρ)))) _ r
    refine (((hasDerivAt_const r (1 : ℝ)).sub
      (hsin1.const_mul ((2 / 5) * Real.exp (-γ₁ * t)))).add
      (hsin2.const_mul ((2 / 5) * Real.exp (-γ₂ * t)))).const_mul Δ |>.congr_deriv ?_
    dsimp only [Fx]; ring
  have hG_r2 : ∀ t r : ℝ, HasDerivAt (deriv (fun ρ ↦ G ρ t)) (Fxx (s t - r) t) r := by
    intro t r
    have hd1 : deriv (fun ρ ↦ G ρ t) = fun ρ ↦ -Fx (s t - ρ) t := by
      funext ρ; exact (hG_r1 t ρ).deriv
    rw [hd1]
    have hlin : HasDerivAt (fun ρ ↦ s t - ρ) (-1) r := by
      simpa using (hasDerivAt_id' r).const_sub (s t)
    have hcos1 : HasDerivAt (fun ρ ↦ Real.cos (a * (s t - ρ)))
        (-Real.sin (a * (s t - r)) * (-a)) r := by
      refine ((Real.hasDerivAt_cos (a * (s t - r))).comp r (hlin.const_mul a)).congr_deriv ?_
      ring
    have hcos2 : HasDerivAt (fun ρ ↦ Real.cos (2 * a * (s t - ρ)))
        (-Real.sin (2 * a * (s t - r)) * (-(2 * a))) r := by
      refine ((Real.hasDerivAt_cos (2 * a * (s t - r))).comp r
        (hlin.const_mul (2 * a))).congr_deriv ?_
      ring
    change HasDerivAt (fun ρ ↦ -(Δ * (-(2 / 5) * a * Real.exp (-γ₁ * t) * Real.cos (a * (s t - ρ)) +
      (4 / 5) * a * Real.exp (-γ₂ * t) * Real.cos (2 * a * (s t - ρ))))) _ r
    refine (((hcos1.const_mul (-(2 / 5) * a * Real.exp (-γ₁ * t))).add
      (hcos2.const_mul ((4 / 5) * a * Real.exp (-γ₂ * t)))).const_mul Δ).neg.congr_deriv ?_
    dsimp only [Fxx]; ring
  have hG_t : ∀ t > 0, ∀ r : ℝ,
      HasDerivAt (fun τ ↦ G r τ) (Fx (s t - r) t * deriv s t + Ft (s t - r) t) t := by
    intro t ht r
    have hs_d : HasDerivAt s (deriv s t) t := (hsol.differentiableAt_s ht).hasDerivAt
    have hexp1 : HasDerivAt (fun τ ↦ Real.exp (-γ₁ * τ)) (-γ₁ * Real.exp (-γ₁ * t)) t := by
      refine (((hasDerivAt_id' t).const_mul (-γ₁)).exp).congr_deriv ?_; ring
    have hexp2 : HasDerivAt (fun τ ↦ Real.exp (-γ₂ * τ)) (-γ₂ * Real.exp (-γ₂ * t)) t := by
      refine (((hasDerivAt_id' t).const_mul (-γ₂)).exp).congr_deriv ?_; ring
    have hsin1 : HasDerivAt (fun τ ↦ Real.sin (a * (s τ - r)))
        (Real.cos (a * (s t - r)) * (a * deriv s t)) t := by
      refine ((Real.hasDerivAt_sin (a * (s t - r))).comp t
        ((hs_d.sub_const r).const_mul a)).congr_deriv ?_
      ring
    have hsin2 : HasDerivAt (fun τ ↦ Real.sin (2 * a * (s τ - r)))
        (Real.cos (2 * a * (s t - r)) * (2 * a * deriv s t)) t := by
      refine ((Real.hasDerivAt_sin (2 * a * (s t - r))).comp t
        ((hs_d.sub_const r).const_mul (2 * a))).congr_deriv ?_
      ring
    have hm1 := (hexp1.const_mul (2 / 5 : ℝ)).mul hsin1
    have hm2 := (hexp2.const_mul (2 / 5 : ℝ)).mul hsin2
    change HasDerivAt (fun τ ↦ Δ * (1 - (2 / 5) * Real.exp (-γ₁ * τ) * Real.sin (a * (s τ - r)) +
      (2 / 5) * Real.exp (-γ₂ * τ) * Real.sin (2 * a * (s τ - r)))) _ t
    have hcomb := ((hasDerivAt_const t (1 : ℝ)).sub hm1).add hm2 |>.const_mul Δ
    refine hcomb.congr_deriv ?_
    dsimp only [Fx, Ft]; ring
  have hF_init : ∀ r ∈ Icc (s 0 - L₀) (s 0), u₀ r - 1 ≤ F (s 0 - r) 0 := by
    intro r hr
    rw [hs₀] at hr ⊢
    set x := 2 - r
    have hx_bnds : x ∈ Icc 0 L₀ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hF_zero : F x 0 = Δ * (1 + (2 / 5) * (Real.sin (2 * a * x) - Real.sin (a * x))) := by
      dsimp only [F]; simp only [mul_zero, Real.exp_zero, mul_one]; ring
    rw [hF_zero]
    rcases le_or_gt x (L₀ / 3) with hx_out | hx_in
    · have hθ0 : 0 ≤ a * x := mul_nonneg ha_pos.le hx_bnds.1
      have hθ_pi3 : a * x ≤ Real.pi / 3 := by
        dsimp [a]
        calc (Real.pi / L₀) * x ≤ (Real.pi / L₀) * (L₀ / 3) :=
              mul_le_mul_of_nonneg_left hx_out (div_nonneg Real.pi_pos.le hL₀_pos.le)
          _ = Real.pi / 3 := by field_simp [hL₀_pos.ne']
      have hsin_nn : 0 ≤ Real.sin (a * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (hθ_pi3.trans (by linarith [Real.pi_pos]))
      have hcos_ge : 1 / 2 ≤ Real.cos (a * x) := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ_pi3
      have hsin_diff : 0 ≤ Real.sin (2 * a * x) - Real.sin (a * x) := by
        rw [show 2 * a * x = 2 * (a * x) by ring, Real.sin_two_mul]
        have : 2 * Real.sin (a * x) * Real.cos (a * x) - Real.sin (a * x) =
            Real.sin (a * x) * (2 * Real.cos (a * x) - 1) := by ring
        rw [this]
        exact mul_nonneg hsin_nn (by linarith)
      have hu_le : u₀ r - 1 ≤ Δ := by
        have hmem : r ∈ Icc disproofParams.ε 2 := by
          dsimp [L₀, c_hi, s₀] at hr
          exact ⟨by change (1 : ℝ) ≤ r; linarith only [hr.1], by change r ≤ 2; linarith only [hr.2]⟩
        have hb := disproofU₀_hasInitialBounds r hmem
        dsimp only [u₀, P, Δ]
        linarith only [hb.2, heq]
      have hprod := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ 1 + (2 / 5) * (Real.sin (2 * a * x) - Real.sin (a * x)) by
          linarith only [hsin_diff]) hΔ_pos.le
      linarith only [hu_le, hprod]
    · have hr_mid : (3 : ℝ) / 2 ≤ r ∧ r ≤ 2 - 4 * c_hi / 3 := by
        dsimp [L₀, c_hi, s₀] at hx_in hr ⊢
        exact ⟨by linarith only [hr.1], by linarith only [hx_in]⟩
      have hu_one : u₀ r = 1 := disproofU₀_eq_one_on_mid hr_mid.1 hr_mid.2
      have hsin1 := abs_le.mp (Real.abs_sin_le_one (a * x))
      have hsin2 := abs_le.mp (Real.abs_sin_le_one (2 * a * x))
      have hlow : (1 / 5 : ℝ) ≤ 1 + (2 / 5) * (Real.sin (2 * a * x) - Real.sin (a * x)) := by
        linarith only [hsin1.2, hsin2.1]
      have hprod : 0 ≤ Δ * (1 + (2 / 5) * (Real.sin (2 * a * x) - Real.sin (a * x))) :=
        mul_nonneg hΔ_pos.le (by linarith only [hlow])
      rw [hu_one, sub_self]
      exact hprod
  have hcomp : ∀ r ∈ Icc (s tStar - L₀) (s tStar), u r tStar - 1 ≤ G r tStar := by
    have hs_cont : ContinuousOn s (Icc 0 tStar) := hsol.continuousOn_s.mono Icc_subset_Ici_self
    set dom : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 tStar ∧ p.1 ∈ Icc (s p.2 - L₀) (s p.2)}
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (u p.1 p.2 - 1) - G p.1 p.2) dom := by
      have hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 - 1) dom :=
        (hsol.continuousOn_u.sub continuousOn_const).mono fun p hp ↦
          ⟨hp.1.1, (hs_strip_eps p.2 hp.1).trans (sub_lt_self (s p.2) hL₀_pos),
            (hs_strip_eps p.2 hp.1).le.trans hp.2.1, hp.2.2⟩
      have harg_x : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2 - p.1) dom :=
        (hs_cont.comp continuous_snd.continuousOn (fun p (hp : p ∈ dom) ↦ hp.1)).sub
          continuous_fst.continuousOn
      have he1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-γ₁ * p.2)) dom :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
      have he2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-γ₂ * p.2)) dom :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
      have hs1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin (a * (s p.2 - p.1))) dom :=
        Real.continuous_sin.comp_continuousOn (continuousOn_const.mul harg_x)
      have hs2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin (2 * a * (s p.2 - p.1))) dom :=
        Real.continuous_sin.comp_continuousOn (continuousOn_const.mul harg_x)
      have hG_c : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) dom :=
        continuousOn_const.mul ((continuousOn_const.sub
          ((continuousOn_const.mul he1).mul hs1)).add ((continuousOn_const.mul he2).mul hs2))
      exact hu_c.sub hG_c
    have hcomp_all := parabolic_comparison_moving_strip (T₁ := tStar) (L₀ := L₀) (κ := κ) (c₀ := 1)
      (s := s) (w := fun r t ↦ (u r t - 1) - G r t) ht_pos (by dsimp [κ]; norm_num) zero_le_one
      hs_cont hw_cont
      (fun r hr ↦ by
        rw [hs₀] at hr
        have hr_ic : r ∈ Icc P.ε (s 0) := by
          rw [hs₀]; dsimp [L₀, c_hi] at hr
          exact ⟨by dsimp [P, disproofParams]; linarith only [hr.1], hr.2⟩
        rw [hsol.ic_eq r hr_ic]
        have hinit_r := hF_init r (by rw [hs₀]; exact hr)
        have hG0 : G r 0 = F (s 0 - r) 0 := rfl
        rw [hG0]
        exact sub_nonpos.mpr hinit_r)
      (fun t ht ↦ by
        have ht_icc : t ∈ Icc 0 tStar := ⟨ht.1.le, ht.2⟩
        have hε_lt_st : P.ε < s t := (hs_strip_eps t ht_icc).trans (sub_lt_self (s t) hL₀_pos)
        have hG_hi : G (s t) t = Δ := by
          dsimp only [G, F]; simp only [sub_self, mul_zero, Real.sin_zero]; ring
        have hG_lo : G (s t - L₀) t = Δ := by
          dsimp only [G, F]
          have hsub : s t - (s t - L₀) = L₀ := by ring
          have haL : a * L₀ = Real.pi := by dsimp [a]; field_simp [hL₀_pos.ne']
          have h2aL : 2 * a * L₀ = 2 * Real.pi := by rw [mul_assoc, haL]
          rw [hsub, haL, h2aL, Real.sin_pi, Real.sin_two_pi]
          ring
        have hu_hi : u (s t) t - 1 = Δ := by
          dsimp only [Δ]; rw [hsol.bc_outer t ht.1.le hε_lt_st, heq]
        have hu_lo : u (s t - L₀) t - 1 ≤ Δ := by
          have hb := (hsol_bnds t ht.1.le (s t - L₀)
            ⟨(hs_strip_eps t ht_icc).le, (sub_lt_self (s t) hL₀_pos).le⟩).2
          dsimp only [Δ]; rw [heq]; linarith only [hb]
        exact ⟨by linarith only [hu_lo, hG_lo], by linarith only [hu_hi, hG_hi]⟩)
      (fun t ht r hr ↦ by
        have hr_in : r ∈ Ioo P.ε (s t) := ⟨(hs_strip_eps t ⟨ht.1.le, ht.2⟩).trans hr.1, hr.2⟩
        exact ((hsol.contDiffAt_r_two t ht.1 r hr_in).differentiableAt (by norm_num)).sub_const 1
          |>.sub (hG_r1 t r).differentiableAt)
      (fun t ht r hr ↦ by
        have hr_in : r ∈ Ioo P.ε (s t) := ⟨(hs_strip_eps t ⟨ht.1.le, ht.2⟩).trans hr.1, hr.2⟩
        have hev : deriv (fun ρ ↦ (u ρ t - 1) - G ρ t) =ᶠ[𝓝 r]
            fun ρ ↦ deriv (fun x ↦ u x t) ρ - deriv (fun x ↦ G x t) ρ := by
          filter_upwards [Ioo_mem_nhds hr_in.1 hr_in.2] with ρ hρ
          have hdu := (hsol.contDiffAt_r_two t ht.1 ρ hρ).differentiableAt (by norm_num)
          have hdu1 : HasDerivAt (fun x ↦ u x t - 1) (deriv (fun x ↦ u x t) ρ) ρ := by
            simpa using hdu.hasDerivAt.sub_const 1
          have hsub_d := (hdu1.sub (hG_r1 t ρ)).deriv
          change deriv (fun ρ ↦ (u ρ t - 1) - G ρ t) ρ = _ at hsub_d
          rw [hsub_d, (hG_r1 t ρ).deriv]
        have hd2_u := ((hsol.contDiffAt_r_two t ht.1 r hr_in).derivWithin
          (m := 1) (by norm_num)).differentiableAt (by norm_num)
        exact (hd2_u.sub (hG_r2 t r).differentiableAt).congr_of_eventuallyEq hev)
      (fun t ht r hr ↦ by
        have hr_in : r ∈ Ioo P.ε (s t) := ⟨(hs_strip_eps t ⟨ht.1.le, ht.2⟩).trans hr.1, hr.2⟩
        exact ((hsol.differentiableAt_t t ht.1 r hr_in).sub_const 1).sub
          (hG_t t ht.1 r).differentiableAt)
      (fun t ht r hr _ ↦ by
        have hr_in : r ∈ Ioo P.ε (s t) := ⟨(hs_strip_eps t ⟨ht.1.le, ht.2⟩).trans hr.1, hr.2⟩
        have hdu_t : deriv (fun τ ↦ (u r τ - 1) - G r τ) t =
            deriv (fun τ ↦ u r τ) t - (Fx (s t - r) t * deriv s t + Ft (s t - r) t) := by
          have hdt1 : HasDerivAt (fun τ ↦ u r τ - 1) (deriv (fun τ ↦ u r τ) t) t := by
            simpa using (hsol.differentiableAt_t t ht.1 r hr_in).hasDerivAt.sub_const 1
          exact (hdt1.sub (hG_t t ht.1 r)).deriv
        have hev : deriv (fun ρ ↦ (u ρ t - 1) - G ρ t) =ᶠ[𝓝 r]
            fun ρ ↦ deriv (fun x ↦ u x t) ρ - deriv (fun x ↦ G x t) ρ := by
          filter_upwards [Ioo_mem_nhds hr_in.1 hr_in.2] with ρ hρ
          have hdu := (hsol.contDiffAt_r_two t ht.1 ρ hρ).differentiableAt (by norm_num)
          have hdu1 : HasDerivAt (fun x ↦ u x t - 1) (deriv (fun x ↦ u x t) ρ) ρ := by
            simpa using hdu.hasDerivAt.sub_const 1
          have hsub_d := (hdu1.sub (hG_r1 t ρ)).deriv
          change deriv (fun ρ ↦ (u ρ t - 1) - G ρ t) ρ = _ at hsub_d
          rw [hsub_d, (hG_r1 t ρ).deriv]
        have hdu_r2 : deriv (deriv (fun ρ ↦ (u ρ t - 1) - G ρ t)) r =
            deriv (deriv (fun ρ ↦ u ρ t)) r - Fxx (s t - r) t := by
          rw [hev.deriv_eq]
          have hd2_u := ((hsol.contDiffAt_r_two t ht.1 r hr_in).derivWithin
            (m := 1) (by norm_num)).differentiableAt (by norm_num)
          exact (hd2_u.hasDerivAt.sub (hG_r2 t r)).deriv
        have hpde := hsol.pde_eq t ht.1 r hr_in
        have hlam1 : P.lam = 1 := rfl
        have hGu1 : P.Γ * P.uB = 1 := by dsimp [P, disproofParams]; norm_num
        rw [hlam1, hGu1, one_mul] at hpde
        have hcancel : κ * Ft (s t - r) t = Fxx (s t - r) t := by
          dsimp only [Ft, Fxx, γ₁, γ₂]
          have hκ_ne : κ ≠ 0 := by dsimp [κ]; norm_num
          field_simp [hκ_ne]
          ring
        have he1_b : 0 ≤ Real.exp (-γ₁ * t) ∧ Real.exp (-γ₁ * t) ≤ 1 := by
          refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_nonneg (sq_nonneg a) (by dsimp [κ]; norm_num))) ht.1.le
        have he2_b : 0 ≤ Real.exp (-γ₂ * t) ∧ Real.exp (-γ₂ * t) ≤ 1 := by
          refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_nonneg (by positivity) (by dsimp [κ]; norm_num))) ht.1.le
        have hs1 := abs_le.mp (Real.abs_sin_le_one (a * (s t - r)))
        have hs2 := abs_le.mp (Real.abs_sin_le_one (2 * a * (s t - r)))
        have hA_sin : Real.exp (-γ₁ * t) * Real.sin (a * (s t - r)) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left hs1.2 he1_b.1
          linarith only [h1, he1_b.2]
        have hB_sin : -(1 : ℝ) ≤ Real.exp (-γ₂ * t) * Real.sin (2 * a * (s t - r)) := by
          have h1 := mul_le_mul_of_nonneg_left hs2.1 he2_b.1
          linarith only [h1, he2_b.2]
        have hG_ge : Δ / 5 ≤ G r t := by
          dsimp only [G, F]
          have hprod : (1 / 5 : ℝ) ≤
              1 - (2 / 5) * (Real.exp (-γ₁ * t) * Real.sin (a * (s t - r))) +
                (2 / 5) * (Real.exp (-γ₂ * t) * Real.sin (2 * a * (s t - r))) := by
            linarith only [hA_sin, hB_sin]
          have hm := mul_le_mul_of_nonneg_left hprod hΔ_pos.le
          linarith only [hm]
        have hA_cos : |Real.exp (-γ₁ * t) * Real.cos (a * (s t - r))| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg he1_b.1]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) he1_b.1).trans
            (by linarith only [he1_b.2])
        have hB_cos : |Real.exp (-γ₂ * t) * Real.cos (2 * a * (s t - r))| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg he2_b.1]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) he2_b.1).trans
            (by linarith only [he2_b.2])
        have hFx_abs : |Fx (s t - r) t| ≤ (6 / 5) * Δ * a := by
          dsimp only [Fx]
          have hca := abs_le.mp hA_cos
          have hcb := abs_le.mp hB_cos
          have hlo : -(6 / 5 : ℝ) ≤ -(2 / 5) * (Real.exp (-γ₁ * t) * Real.cos (a * (s t - r))) +
              (4 / 5) * (Real.exp (-γ₂ * t) * Real.cos (2 * a * (s t - r))) := by
            linarith only [hca.2, hcb.1]
          have hhi : -(2 / 5) * (Real.exp (-γ₁ * t) * Real.cos (a * (s t - r))) +
              (4 / 5) * (Real.exp (-γ₂ * t) * Real.cos (2 * a * (s t - r))) ≤ 6 / 5 := by
            linarith only [hca.1, hcb.2]
          have hΔa : 0 ≤ Δ * a := mul_nonneg hΔ_pos.le ha_pos.le
          have hm1 := mul_le_mul_of_nonneg_right hlo hΔa
          have hm2 := mul_le_mul_of_nonneg_right hhi hΔa
          rw [abs_le]
          constructor <;> linarith only [hm1, hm2]
        have hdrift_le : |κ * deriv s t * Fx (s t - r) t| ≤ Δ / 5 := by
          have hds := hs_deriv_abs t ht
          have hprod : |κ * deriv s t * Fx (s t - r) t| =
              κ * |deriv s t| * |Fx (s t - r) t| := by
            rw [abs_mul, abs_mul, abs_of_pos (by dsimp [κ]; norm_num)]
          rw [hprod]
          have h24 : 24 * κ * a ≤ 1 / 5 := by dsimp [κ]; linarith only [ha_hi]
          calc κ * |deriv s t| * |Fx (s t - r) t|
              ≤ κ * 20 * ((6 / 5) * Δ * a) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hds (by dsimp [κ]; norm_num))
                  hFx_abs (abs_nonneg _) (by dsimp [κ]; norm_num)
            _ = (24 * κ * a) * Δ := by ring
            _ ≤ (1 / 5) * Δ := mul_le_mul_of_nonneg_right h24 hΔ_pos.le
            _ = Δ / 5 := by ring
        have hdrift_ge : -(Δ / 5) ≤ κ * deriv s t * Fx (s t - r) t := (abs_le.mp hdrift_le).1
        have h_lhs_exp : κ * (deriv (fun τ ↦ u r τ) t -
            (Fx (s t - r) t * deriv s t + Ft (s t - r) t)) =
            κ * deriv (fun τ ↦ u r τ) t - κ * deriv s t * Fx (s t - r) t - κ * Ft (s t - r) t := by
          ring
        have h_rhs_exp : deriv (deriv (fun ρ ↦ u ρ t)) r - Fxx (s t - r) t -
            1 * (u r t - 1 - G r t) =
            deriv (deriv (fun ρ ↦ u ρ t)) r - Fxx (s t - r) t - u r t + 1 + G r t := by
          ring
        have h_sum : 0 ≤ G r t + κ * deriv s t * Fx (s t - r) t :=
          (add_neg_cancel (Δ / 5)).symm.trans_le (add_le_add hG_ge hdrift_ge)
        have h_diff :
            κ * deriv (fun τ ↦ (u r τ - 1) - G r τ) t =
              deriv (deriv (fun ρ ↦ (u ρ t - 1) - G ρ t)) r - 1 * ((u r t - 1) - G r t) -
                (G r t + κ * deriv s t * Fx (s t - r) t) := by
          rw [hdu_t, hdu_r2, h_lhs_exp, h_rhs_exp, hpde, hcancel]
          ring
        linarith only [h_sum, h_diff])
    exact fun r hr ↦ sub_nonpos.mp (hcomp_all tStar ⟨ht_pos.le, le_rfl⟩ r hr)
  have hst_eps : P.ε < s tStar := (hs_strip_eps tStar ⟨ht_pos.le, le_rfl⟩).trans
    (sub_lt_self (s tStar) hL₀_pos)
  have hdiff_u : DifferentiableWithinAt ℝ (fun r ↦ u r tStar) (Icc P.ε (s tStar)) (s tStar) :=
    hsol.differentiableOn_r tStar ht_pos.le hst_eps (s tStar) ⟨hst_eps.le, le_rfl⟩
  have hsl_u : Tendsto (slope (fun r ↦ u r tStar) (s tStar))
      (𝓝[Icc (s tStar - L₀) (s tStar) \ {s tStar}] (s tStar))
      (𝓝 (derivWithin (fun r ↦ u r tStar) (Icc P.ε (s tStar)) (s tStar))) := by
    have hsub : Icc (s tStar - L₀) (s tStar) ⊆ Icc P.ε (s tStar) :=
      Icc_subset_Icc_left (hs_strip_eps tStar ⟨ht_pos.le, le_rfl⟩).le
    have hdiff_sub : HasDerivWithinAt (fun r ↦ u r tStar)
        (derivWithin (fun r ↦ u r tStar) (Icc P.ε (s tStar)) (s tStar))
        (Icc (s tStar - L₀) (s tStar)) (s tStar) :=
      hdiff_u.hasDerivWithinAt.mono hsub
    exact hasDerivWithinAt_iff_tendsto_slope.mp hdiff_sub
  have hexp_eval : Real.exp (-γ₁ * tStar) = 1 / 2 ∧ Real.exp (-γ₂ * tStar) = 1 / 16 := by
    have hκ_ne : κ ≠ 0 := by dsimp [κ]; norm_num
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have h1 : -γ₁ * tStar = -Real.log 2 := by dsimp [γ₁, tStar]; field_simp [hκ_ne, ha_ne]
    have h2 : -γ₂ * tStar = (4 : ℕ) * (-Real.log 2) := by
      dsimp [γ₂, tStar]; field_simp [hκ_ne, ha_ne]
    rw [h1, h2, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hG_deriv_val : -Fx 0 tStar = Δ * (3 / 20) * a := by
    dsimp only [Fx]
    rw [mul_zero, mul_zero, Real.cos_zero, hexp_eval.1, hexp_eval.2]
    ring
  have hsl_G : Tendsto (slope (fun r ↦ 1 + G r tStar) (s tStar))
      (𝓝[Icc (s tStar - L₀) (s tStar) \ {s tStar}] (s tStar))
      (𝓝 (Δ * (3 / 20) * a)) := by
    have hd : HasDerivAt (fun r ↦ 1 + G r tStar) (Δ * (3 / 20) * a) (s tStar) := by
      simpa [sub_self, hG_deriv_val] using (hG_r1 tStar (s tStar)).const_add 1
    exact hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  have hnhds_ne : (𝓝[Icc (s tStar - L₀) (s tStar) \ {s tStar}] (s tStar)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hlt_sub : s tStar - L₀ < s tStar := sub_lt_self (s tStar) hL₀_pos
    exact closure_mono (s := Ioo (s tStar - L₀) (s tStar))
      (fun r hr ↦ And.intro (Ioo_subset_Icc_self hr) hr.2.ne)
      (by rw [closure_Ioo hlt_sub.ne]; exact ⟨hlt_sub.le, le_rfl⟩)
  have hslope_le : Δ * (3 / 20) * a ≤
      derivWithin (fun r ↦ u r tStar) (Icc P.ε (s tStar)) (s tStar) := by
    refine tendsto_le_of_eventuallyLE hsl_G hsl_u ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_lt : r < s tStar := lt_of_le_of_ne hr.1.2 hr.2
    have hneg_denom : r - s tStar < 0 := sub_neg.mpr hr_lt
    have hG_st : 1 + G (s tStar) tStar = P.uOver := by
      dsimp only [G, F, Δ]; simp only [sub_self, mul_zero, Real.sin_zero]; rw [heq]; ring
    rw [slope_def_field, slope_def_field, hsol.bc_outer tStar ht_pos.le hst_eps, hG_st]
    exact div_le_div_of_nonpos_of_le hneg_denom.le (by linarith only [hcomp r hr.1])
  refine ⟨tStar, ht_pos, ?_⟩
  have hβ_Δ : outerGradientBoundBeta P κ C_K S s₀ u₀ * Δ ≤ (5 * 10 ^ 5) * Δ :=
    mul_le_mul_of_nonneg_right hβ_le hΔ_pos.le
  have hgap : (5 * 10 ^ 5 : ℝ) * Δ < Δ * (3 / 20) * a := by
    have hcmp : (5 * 10 ^ 5 : ℝ) < (3 / 20) * a := by linarith only [ha_lo]
    have hmul := mul_lt_mul_of_pos_left hcmp hΔ_pos
    linarith only [hmul]
  exact (hβ_Δ.trans_lt hgap).trans_le hslope_le

end Papers.arxiv_2607_05610
