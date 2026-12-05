/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.ProfileIdentification
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Blow-Up Profile Identification and Translating Soliton Limit

Identification of the Type-II blow-up rescaled curvature profile `u_∞(ξ, τ) = cos ξ` on
`[-π/2, π/2] × [0, ∞)` (`Section 4.5`), proof of `Theorem 1.2` (`\label{thm:profile}`), and
characterization of the translating limit curve `X_∞(ξ, τ)` (`Section 1.2`,
`\eqref{eq:translator-param}`–`\eqref{eq:local-anis-trans}`).

## Main declarations

* `Papers.«arxiv-2610.35064».rescaledLimit_eq_cos`: identification `u_∞(ξ, τ) = cos ξ` on
  `[-π/2, π/2] × [0, ∞)`, maximality of the positive component `(-π/2, π/2)`, and uniform
  convergence `v(θ_j + ξ, t_j) / v(θ_j, t_j) → cos ξ` (`\eqref{eq:moving-profile-proof}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.blowup_profile`: `Theorem 1.2`
  (`\label{thm:profile}`, `\eqref{eq:profile-moving}`, `\eqref{eq:profile-fixed}`).
* `Papers.«arxiv-2610.35064».translatorProfile`, `Papers.«arxiv-2610.35064».translatorCurve`,
  `Papers.«arxiv-2610.35064».rescaledCurve`: the translating limit solution `X_∞(ξ, τ)` and the
  rescaled curves `\widetilde{X}_j(ξ, τ)` (`\eqref{eq:translator-param}`–
  `\eqref{eq:translator-motion}`).
* `Papers.«arxiv-2610.35064».rescaledCurve_tendsto_translatorProfile`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.exists_rescaledCurve_tendsto_translatorProfile`:
  local `C¹` convergence `\widetilde{X}_j(·, 0) → X_∞(·, 0)` on compact subintervals of
  `(-π/2, π/2)`.
* `Papers.«arxiv-2610.35064».translatorCurve_normal_velocity`,
  `Papers.«arxiv-2610.35064».translatorProfile_arcLength_tendsto_top_right`,
  `Papers.«arxiv-2610.35064».translatorProfile_arcLength_tendsto_top_left`,
  `Papers.«arxiv-2610.35064».translatorCurve_isotropic_grimReaper`: normal-velocity law
  `\eqref{eq:local-anis-trans}`, arc-length divergence at `±π/2`, and Grim Reaper check.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 1.2 (`Theorem 1.2`, `\label{thm:profile}`, lines 266–324) and
  Section 4.5 (lines 869–908).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

/-! ### 1. Profile identification `u_∞(ξ, τ) = cos ξ` (`Section 4.5`) -/

private lemma rescaledLimit_eq_cos_on_pos_interval
    {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {θStar : ℝ} (hθ_lim : Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar))
    {uInf : ℝ → ℝ → ℝ} (hu_cont : Continuous (uncurry uInf))
    (hu_unif : ∀ R > 0, TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
      (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R))
    (hu_bounds : ∀ ξ τ : ℝ, 0 ≤ uInf ξ τ ∧ uInf ξ τ ≤ 1)
    (hu_mono : ∀ ξ τ₁ τ₂ : ℝ, τ₁ < τ₂ → uInf ξ τ₁ ≤ uInf ξ τ₂)
    (hu_origin : ∀ τ : ℝ, 0 ≤ τ → uInf 0 τ = 1)
    {c d : ℝ} (hc0 : c < 0) (h0d : 0 < d) (hpos0 : ∀ ξ ∈ Ioo c d, 0 < uInf ξ 0) :
    ∀ ξ ∈ Ioo c d, ∀ τ : ℝ, 0 ≤ τ → uInf ξ τ = Real.cos ξ := by
  have hbox : ∀ {c₁ d₁ δ R₀ : ℝ}, c < c₁ → c₁ < 0 → 0 < d₁ → d₁ < d →
      0 < δ → δ < R₀ → ∀ ξ ∈ Ioo c₁ d₁, ∀ τ ∈ Ioo δ R₀, uInf ξ τ = Real.cos ξ := by
    intro c₁ d₁ δ R₀ hcc₁ hc₁0 h0d₁ hd₁d hδ hδR₀
    let η₁ : ℝ := min (c₁ - c) (d - d₁) / 14
    let η₂ : ℝ := Real.sqrt (min (δ / 2) (1 / 2)) / 7
    let r_in : ℝ := min η₁ η₂
    have hη₁ : 0 < η₁ := by dsimp only [η₁]; positivity
    have hη₂ : 0 < η₂ := by dsimp only [η₂]; positivity
    have hr_in : 0 < r_in := lt_min hη₁ hη₂
    have hr_space : 7 * r_in < min (c₁ - c) (d - d₁) := by
      have h1 : 7 * r_in ≤ 7 * η₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      have h2 : 7 * η₁ = min (c₁ - c) (d - d₁) / 2 := by dsimp only [η₁]; ring
      have hmin : 0 < min (c₁ - c) (d - d₁) := lt_min (sub_pos.mpr hcc₁) (sub_pos.mpr hd₁d)
      linarith
    have hr_sq : (7 * r_in) ^ 2 ≤ min (δ / 2) (1 / 2) := by
      have h1 : 7 * r_in ≤ 7 * η₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have h2 : (7 * η₂) ^ 2 = min (δ / 2) (1 / 2) := by
        dsimp only [η₂]
        rw [show (7 : ℝ) * (Real.sqrt (min (δ / 2) (1 / 2)) / 7) =
          Real.sqrt (min (δ / 2) (1 / 2)) by ring]
        exact Real.sq_sqrt (by positivity)
      nlinarith
    have hsub_cd : Icc (c₁ - 7 * r_in) (d₁ + 7 * r_in) ⊆ Ioo c d := fun x hx ↦
      ⟨by linarith [hr_space, min_le_left (c₁ - c) (d - d₁), hx.1],
       by linarith [hr_space, min_le_right (c₁ - c) (d - d₁), hx.2]⟩
    have hne : (Icc (c₁ - 7 * r_in) (d₁ + 7 * r_in)).Nonempty :=
      nonempty_Icc.mpr (by linarith)
    have hcont0 : Continuous (fun x ↦ uInf x 0) :=
      hu_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨ξ_m, hξm_mem, hξm_min⟩ := isCompact_Icc.exists_isMinOn hne hcont0.continuousOn
    let c_min : ℝ := uInf ξ_m 0
    have hc_min_pos : 0 < c_min := hpos0 ξ_m (hsub_cd hξm_mem)
    have hc_min_le : c_min ≤ 1 := (hu_bounds ξ_m 0).2
    have hu_lower : ∀ x ∈ Icc (c₁ - 7 * r_in) (d₁ + 7 * r_in),
        ∀ s ∈ Icc (δ / 2) ((R₀ + 1) + 1), c_min ≤ uInf x s := fun x hx s hs ↦
      (hξm_min hx).trans (hu_mono x 0 s (by linarith [hs.1]))
    obtain ⟨_, g₁, g₂, hode⟩ := rescaledLimit_deriv_time_eq_zero_and_ode_on_box
      flow seq hl₀ hφ_mono hθ_lim hu_cont hu_unif hu_bounds hu_mono hu_origin
      hc₁0 h0d₁ hδ hδR₀ (lt_add_one R₀) hr_in hr_sq hc_min_pos hc_min_le hu_lower
    intro ξ hξ τ hτ
    let E : ℝ → ℝ := fun r ↦ (uInf r τ - Real.cos r) ^ 2 + (g₁ (r, τ) + Real.sin r) ^ 2
    have hE_deriv : ∀ r ∈ Ioo c₁ d₁, HasDerivAt E 0 r := fun r hr ↦ by
      obtain ⟨hd1, hd2, hpde⟩ := hode r hr τ hτ
      have hpre_pos : 0 < (α / a.φ (θStar + r)) * (uInf r τ) ^ flow.p := by
        have hu_pos : 0 < uInf r τ :=
          hc_min_pos.trans_le (hu_lower r ⟨by linarith [hr.1], by linarith [hr.2]⟩
            τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        exact mul_pos (div_pos flow.hα_pos (a.φ_pos _)) (Real.rpow_pos_of_pos hu_pos _)
      have hg2_eq : g₂ (r, τ) = -uInf r τ := by
        have hz := (mul_eq_zero.mp hpde).resolve_left hpre_pos.ne'
        linarith
      have hterm1 : HasDerivAt (fun x ↦ (uInf x τ - Real.cos x) ^ 2)
          (2 * (uInf r τ - Real.cos r) * (g₁ (r, τ) + Real.sin r)) r :=
        ((hd1.fun_sub (Real.hasDerivAt_cos r)).fun_pow 2).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_neg_eq_add])
      have hterm2 : HasDerivAt (fun x ↦ (g₁ (x, τ) + Real.sin x) ^ 2)
          (2 * (g₁ (r, τ) + Real.sin r) * (g₂ (r, τ) + Real.cos r)) r :=
        ((hd2.fun_add (Real.hasDerivAt_sin r)).fun_pow 2).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
      refine (hterm1.add hterm2).congr_deriv ?_
      rw [hg2_eq]; ring
    have h0_mem : (0 : ℝ) ∈ Ioo c₁ d₁ := ⟨hc₁0, h0d₁⟩
    have hg1_0 : g₁ (0, τ) = 0 := by
      have hloc_max : IsLocalMax (fun x ↦ uInf x τ) 0 :=
        Filter.Eventually.of_forall fun x ↦
          (hu_bounds x τ).2.trans_eq (hu_origin τ (hδ.trans hτ.1).le).symm
      exact (hode 0 h0_mem τ hτ).1.deriv.symm.trans hloc_max.deriv_eq_zero
    have hE0 : E 0 = 0 := by
      simp [E, hu_origin τ (hδ.trans hτ.1).le, hg1_0]
    have hE_eq : E ξ = 0 := by
      rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
      · obtain ⟨η, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hlt
          (fun x hx ↦
            (hE_deriv x (Icc_subset_Ioo hξ.1 h0d₁ hx)).continuousAt.continuousWithinAt)
          fun x hx ↦ hE_deriv x (Ioo_subset_Ioo hξ.1.le h0d₁.le hx)
        have hdiff0 : (E 0 - E ξ) / (0 - ξ) = 0 := hslope.symm
        have hsub0 : E 0 - E ξ = 0 := by
          have hmul := congrArg (· * (0 - ξ)) hdiff0
          rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', zero_mul] at hmul
        linarith
      · exact hE0
      · obtain ⟨η, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hgt
          (fun x hx ↦
            (hE_deriv x (Icc_subset_Ioo hc₁0 hξ.2 hx)).continuousAt.continuousWithinAt)
          fun x hx ↦ hE_deriv x (Ioo_subset_Ioo hc₁0.le hξ.2.le hx)
        have hdiff0 : (E ξ - E 0) / (ξ - 0) = 0 := hslope.symm
        have hsub0 : E ξ - E 0 = 0 := by
          have hmul := congrArg (· * (ξ - 0)) hdiff0
          rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne', zero_mul] at hmul
        linarith
    have hsq0 : (uInf ξ τ - Real.cos ξ) ^ 2 = 0 := by
      dsimp only [E] at hE_eq
      nlinarith [sq_nonneg (uInf ξ τ - Real.cos ξ), sq_nonneg (g₁ (ξ, τ) + Real.sin ξ)]
    linarith [sq_eq_zero_iff.mp hsq0]
  intro ξ hξ τ hτ
  let c₁ : ℝ := (c + min 0 ξ) / 2
  let d₁ : ℝ := (d + max 0 ξ) / 2
  have hcc₁ : c < c₁ := by dsimp only [c₁]; linarith [lt_min hc0 hξ.1]
  have hc₁0 : c₁ < 0 := by dsimp only [c₁]; linarith [min_le_left 0 ξ]
  have hc₁ξ : c₁ < ξ := by dsimp only [c₁]; linarith [lt_min hc0 hξ.1, min_le_right 0 ξ]
  have h0d₁ : 0 < d₁ := by dsimp only [d₁]; linarith [le_max_left 0 ξ]
  have hξd₁ : ξ < d₁ := by dsimp only [d₁]; linarith [max_lt h0d hξ.2, le_max_right 0 ξ]
  have hd₁d : d₁ < d := by dsimp only [d₁]; linarith [max_lt h0d hξ.2]
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hlim_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont_t : Continuous (uInf ξ) :=
      hu_cont.comp (continuous_const.prodMk continuous_id)
    have hval : ∀ n : ℕ, uInf ξ (1 / ((n : ℝ) + 1)) = Real.cos ξ := fun n ↦ by
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hn_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      exact hbox (R₀ := 2) hcc₁ hc₁0 h0d₁ hd₁d (half_pos hn_pos) (by linarith)
        ξ ⟨hc₁ξ, hξd₁⟩ (1 / ((n : ℝ) + 1)) ⟨by linarith, by linarith⟩
    have hlim_val := (hcont_t.tendsto 0).comp hlim_seq
    simp_rw [Function.comp_def, hval] at hlim_val
    exact tendsto_nhds_unique hlim_val tendsto_const_nhds
  · exact hbox (R₀ := τ + 1) hcc₁ hc₁0 h0d₁ hd₁d (half_pos hτ_pos) (by linarith)
      ξ ⟨hc₁ξ, hξd₁⟩ τ ⟨by linarith, by linarith⟩

/-- Identification of the limiting blow-up profile `u_∞(ξ, τ) = cos ξ` on `[-π/2, π/2] × [0, ∞)`. -/
theorem rescaledLimit_eq_cos
    {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {θStar : ℝ} (hθ_lim : Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar))
    {uInf : ℝ → ℝ → ℝ} (hu_cont : Continuous (uncurry uInf))
    (hu_unif : ∀ R > 0, TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
      (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R))
    (hu_bounds : ∀ ξ τ : ℝ, 0 ≤ uInf ξ τ ∧ uInf ξ τ ≤ 1)
    (hu_mono : ∀ ξ τ₁ τ₂ : ℝ, τ₁ < τ₂ → uInf ξ τ₁ ≤ uInf ξ τ₂)
    (hu_origin : ∀ τ : ℝ, 0 ≤ τ → uInf 0 τ = 1) :
    (∀ ξ ∈ Icc (-Real.pi / 2) (Real.pi / 2), ∀ τ : ℝ, 0 ≤ τ → uInf ξ τ = Real.cos ξ) ∧
    connectedComponentIn {ξ : ℝ | 0 < uInf ξ 0} 0 = Ioo (-Real.pi / 2) (Real.pi / 2) ∧
    TendstoUniformlyOn
      (fun j ξ ↦
        flow.v (seq.θ_j (φ j) + ξ) (seq.t_j (φ j)) / flow.v (seq.θ_j (φ j)) (seq.t_j (φ j)))
      Real.cos atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
  have hcont0 : Continuous (fun ξ ↦ uInf ξ 0) :=
    hu_cont.comp (continuous_id.prodMk continuous_const)
  have hpos_near0 : ∃ r₀ > 0, ∀ ξ ∈ Ioo (-r₀) r₀, 0 < uInf ξ 0 := by
    have h0_open : IsOpen ((fun ξ ↦ uInf ξ 0) ⁻¹' Ioi 0) := isOpen_Ioi.preimage hcont0
    have h0_mem : (0 : ℝ) ∈ (fun ξ ↦ uInf ξ 0) ⁻¹' Ioi 0 := by simp [hu_origin 0 le_rfl]
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp h0_open 0 h0_mem
    refine ⟨r₀, hr₀, fun ξ hξ ↦ hr₀_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hξ
  obtain ⟨r₀, hr₀_pos, hr₀_pos_val⟩ := hpos_near0
  have hpos_ioo : ∀ ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2), 0 < uInf ξ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_le⟩ := hno
    have hξ₀_eq : uInf ξ₀ 0 = 0 := le_antisymm hξ₀_le (hu_bounds ξ₀ 0).1
    have hξ₀_ne : ξ₀ ≠ 0 := by
      intro h0; rw [h0, hu_origin 0 le_rfl] at hξ₀_eq; norm_num at hξ₀_eq
    rcases lt_or_gt_of_ne hξ₀_ne with hξ₀_neg | hξ₀_pos
    · let S : Set ℝ := Icc (-Real.pi / 2) 0 ∩ (fun x ↦ uInf x 0) ⁻¹' {0}
      have hS_ne : S.Nonempty := ⟨ξ₀, ⟨hξ₀_mem.1.le, hξ₀_neg.le⟩, hξ₀_eq⟩
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hcont0)
      have hS_bdd : BddAbove S := ⟨0, fun _ hx ↦ hx.1.2⟩
      let c₀ : ℝ := sSup S
      have hc₀_mem : c₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hξ₀_le_c₀ : ξ₀ ≤ c₀ := le_csSup hS_bdd ⟨⟨hξ₀_mem.1.le, hξ₀_neg.le⟩, hξ₀_eq⟩
      have hc₀_neg : c₀ < 0 := by
        by_contra hge; push Not at hge
        have hc₀_zero : c₀ = 0 := le_antisymm hc₀_mem.1.2 hge
        have h0_eq : uInf 0 0 = 0 := hc₀_zero ▸ hc₀_mem.2
        rw [hu_origin 0 le_rfl] at h0_eq; norm_num at h0_eq
      have hc₀_gt_pi : -Real.pi / 2 < c₀ := lt_of_lt_of_le hξ₀_mem.1 hξ₀_le_c₀
      let d_lim : ℝ := min r₀ (Real.pi / 2)
      have hd_lim_pos : 0 < d_lim := lt_min hr₀_pos (by positivity)
      have hpos_c₀ : ∀ x ∈ Ioo c₀ d_lim, 0 < uInf x 0 := fun x hx ↦ by
        rcases le_or_gt x 0 with hx0 | hx0
        · by_contra hle; push Not at hle
          have hzero : uInf x 0 = 0 := le_antisymm hle (hu_bounds x 0).1
          have hx_in : x ∈ S := ⟨⟨by linarith [hc₀_gt_pi, hx.1], hx0⟩, hzero⟩
          linarith [le_csSup hS_bdd hx_in, hx.1]
        · exact hr₀_pos_val x ⟨by linarith, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
      have heq_on := rescaledLimit_eq_cos_on_pos_interval flow seq hl₀ hφ_mono hθ_lim hu_cont
        hu_unif hu_bounds hu_mono hu_origin hc₀_neg hd_lim_pos hpos_c₀
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (hc₀_neg.trans hd_lim_pos))
      let seq_x : ℕ → ℝ := fun n ↦ c₀ + 1 / (((n + k : ℕ) : ℝ) + 1)
      have hseq_mem : ∀ n : ℕ, seq_x n ∈ Ioo c₀ d_lim := fun n ↦ by
        have h1 : (1 : ℝ) / (((n + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have h2 : (0 : ℝ) < 1 / (((n + k : ℕ) : ℝ) + 1) := by positivity
        exact ⟨by dsimp only [seq_x]; linarith, by dsimp only [seq_x]; linarith⟩
      have hseq_lim : Tendsto seq_x atTop (𝓝 c₀) := by
        have hadd : Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) + 1) atTop atTop := by
          refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
          push_cast; linarith
        simpa [seq_x, one_div] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hadd)
      have hlhs := (hcont0.tendsto c₀).comp hseq_lim
      have hrhs := (Real.continuous_cos.tendsto c₀).comp hseq_lim
      have hlhs_eq : (fun n ↦ uInf (seq_x n) 0) = fun n ↦ Real.cos (seq_x n) :=
        funext fun n ↦ heq_on (seq_x n) (hseq_mem n) 0 le_rfl
      have hcos_eq : uInf c₀ 0 = Real.cos c₀ := by
        have h1 : Tendsto (fun n ↦ uInf (seq_x n) 0) atTop (𝓝 (uInf c₀ 0)) := hlhs
        rw [hlhs_eq] at h1
        exact tendsto_nhds_unique h1 hrhs
      have hcos_pos : 0 < Real.cos c₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hc₀_zero : uInf c₀ 0 = 0 := hc₀_mem.2
      linarith
    · let S : Set ℝ := Icc 0 (Real.pi / 2) ∩ (fun x ↦ uInf x 0) ⁻¹' {0}
      have hS_ne : S.Nonempty := ⟨ξ₀, ⟨hξ₀_pos.le, hξ₀_mem.2.le⟩, hξ₀_eq⟩
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hcont0)
      have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
      let d₀ : ℝ := sInf S
      have hd₀_mem : d₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hd₀_le_ξ₀ : d₀ ≤ ξ₀ := csInf_le hS_bdd ⟨⟨hξ₀_pos.le, hξ₀_mem.2.le⟩, hξ₀_eq⟩
      have hd₀_pos : 0 < d₀ := by
        by_contra hle; push Not at hle
        have hd₀_zero : d₀ = 0 := le_antisymm hle hd₀_mem.1.1
        have h0_eq : uInf 0 0 = 0 := hd₀_zero ▸ hd₀_mem.2
        rw [hu_origin 0 le_rfl] at h0_eq; norm_num at h0_eq
      have hd₀_lt_pi : d₀ < Real.pi / 2 := lt_of_le_of_lt hd₀_le_ξ₀ hξ₀_mem.2
      let c_lim : ℝ := max (-r₀) (-Real.pi / 2)
      have hc_lim_neg : c_lim < 0 := max_lt (neg_lt_zero.mpr hr₀_pos) (by linarith [Real.pi_pos])
      have hpos_d₀ : ∀ x ∈ Ioo c_lim d₀, 0 < uInf x 0 := fun x hx ↦ by
        rcases le_or_gt 0 x with hx0 | hx0
        · by_contra hle; push Not at hle
          have hzero : uInf x 0 = 0 := le_antisymm hle (hu_bounds x 0).1
          have hx_in : x ∈ S := ⟨⟨hx0, by linarith [hd₀_lt_pi, hx.2]⟩, hzero⟩
          linarith [csInf_le hS_bdd hx_in, hx.2]
        · exact hr₀_pos_val x ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, by linarith⟩
      have heq_on := rescaledLimit_eq_cos_on_pos_interval flow seq hl₀ hφ_mono hθ_lim hu_cont
        hu_unif hu_bounds hu_mono hu_origin hc_lim_neg hd₀_pos hpos_d₀
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (hc_lim_neg.trans hd₀_pos))
      let seq_x : ℕ → ℝ := fun n ↦ d₀ - 1 / (((n + k : ℕ) : ℝ) + 1)
      have hseq_mem : ∀ n : ℕ, seq_x n ∈ Ioo c_lim d₀ := fun n ↦ by
        have h1 : (1 : ℝ) / (((n + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have h2 : (0 : ℝ) < 1 / (((n + k : ℕ) : ℝ) + 1) := by positivity
        exact ⟨by dsimp only [seq_x]; linarith, by dsimp only [seq_x]; linarith⟩
      have hseq_lim : Tendsto seq_x atTop (𝓝 d₀) := by
        have hadd : Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) + 1) atTop atTop := by
          refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
          push_cast; linarith
        simpa [seq_x, one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hadd)
      have hlhs : Tendsto (fun n ↦ uInf (seq_x n) 0) atTop (𝓝 (uInf d₀ 0)) :=
        (hcont0.tendsto d₀).comp hseq_lim
      have hrhs : Tendsto (fun n ↦ Real.cos (seq_x n)) atTop (𝓝 (Real.cos d₀)) :=
        (Real.continuous_cos.tendsto d₀).comp hseq_lim
      have hlhs_eq : (fun n ↦ uInf (seq_x n) 0) = fun n ↦ Real.cos (seq_x n) :=
        funext fun n ↦ heq_on (seq_x n) (hseq_mem n) 0 le_rfl
      rw [hlhs_eq] at hlhs
      have hcos_eq : uInf d₀ 0 = Real.cos d₀ := tendsto_nhds_unique hlhs hrhs
      have hcos_pos : 0 < Real.cos d₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hd₀_lt_pi⟩
      have hd₀_zero : uInf d₀ 0 = 0 := hd₀_mem.2
      linarith
  have heq_ioo : ∀ ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2), ∀ τ : ℝ, 0 ≤ τ →
      uInf ξ τ = Real.cos ξ :=
    rescaledLimit_eq_cos_on_pos_interval flow seq hl₀ hφ_mono hθ_lim hu_cont hu_unif hu_bounds
      hu_mono hu_origin (by linarith [Real.pi_pos]) (by positivity) hpos_ioo
  have heq_icc : ∀ ξ ∈ Icc (-Real.pi / 2) (Real.pi / 2), ∀ τ : ℝ, 0 ≤ τ →
      uInf ξ τ = Real.cos ξ := by
    intro ξ hξ τ hτ
    have hcont_t : Continuous (fun x ↦ uInf x τ) :=
      hu_cont.comp (continuous_id.prodMk continuous_const)
    rcases eq_or_lt_of_le hξ.1 with hleft | hleft
    · subst hleft
      let seq_x : ℕ → ℝ := fun n ↦ -Real.pi / 2 + 1 / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq_x n ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hpi := Real.two_le_pi
        exact ⟨by dsimp only [seq_x]; linarith, by dsimp only [seq_x]; linarith⟩
      have hseq_lim : Tendsto seq_x atTop (𝓝 (-Real.pi / 2)) := by
        have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [seq_x, one_div] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hadd)
      have hlhs : Tendsto (fun n ↦ uInf (seq_x n) τ) atTop (𝓝 (uInf (-Real.pi / 2) τ)) :=
        (hcont_t.tendsto _).comp hseq_lim
      have hrhs : Tendsto (fun n ↦ Real.cos (seq_x n)) atTop (𝓝 (Real.cos (-Real.pi / 2))) :=
        (Real.continuous_cos.tendsto _).comp hseq_lim
      have hlhs_eq : (fun n ↦ uInf (seq_x n) τ) = fun n ↦ Real.cos (seq_x n) :=
        funext fun n ↦ heq_ioo (seq_x n) (hseq_mem n) τ hτ
      rw [hlhs_eq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    · rcases eq_or_lt_of_le hξ.2 with hright | hright
      · subst hright
        let seq_x : ℕ → ℝ := fun n ↦ Real.pi / 2 - 1 / ((n : ℝ) + 2)
        have hseq_mem : ∀ n : ℕ, seq_x n ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := fun n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hpi := Real.two_le_pi
          exact ⟨by dsimp only [seq_x]; linarith, by dsimp only [seq_x]; linarith⟩
        have hseq_lim : Tendsto seq_x atTop (𝓝 (Real.pi / 2)) := by
          have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa [seq_x, one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hadd)
        have hlhs : Tendsto (fun n ↦ uInf (seq_x n) τ) atTop (𝓝 (uInf (Real.pi / 2) τ)) :=
          (hcont_t.tendsto _).comp hseq_lim
        have hrhs : Tendsto (fun n ↦ Real.cos (seq_x n)) atTop (𝓝 (Real.cos (Real.pi / 2))) :=
          (Real.continuous_cos.tendsto _).comp hseq_lim
        have hlhs_eq : (fun n ↦ uInf (seq_x n) τ) = fun n ↦ Real.cos (seq_x n) :=
          funext fun n ↦ heq_ioo (seq_x n) (hseq_mem n) τ hτ
        rw [hlhs_eq] at hlhs
        exact tendsto_nhds_unique hlhs hrhs
      · exact heq_ioo ξ ⟨hleft, hright⟩ τ hτ
  have hcomp :
      connectedComponentIn {ξ : ℝ | 0 < uInf ξ 0} 0 = Ioo (-Real.pi / 2) (Real.pi / 2) := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      have hord : OrdConnected (connectedComponentIn {ξ : ℝ | 0 < uInf ξ 0} 0) :=
        isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
      have h0_mem : (0 : ℝ) ∈ connectedComponentIn {ξ : ℝ | 0 < uInf ξ 0} 0 :=
        mem_connectedComponentIn (by simp [hu_origin 0 le_rfl])
      have hsub := connectedComponentIn_subset {ξ : ℝ | 0 < uInf ξ 0} 0
      have h_lo : -Real.pi / 2 < x := by
        by_contra hle; push Not at hle
        have hpi_mem : -Real.pi / 2 ∈ connectedComponentIn {ξ : ℝ | 0 < uInf ξ 0} 0 :=
          hord.out hx h0_mem ⟨hle, by linarith [Real.pi_pos]⟩
        have hpos_pi : 0 < uInf (-Real.pi / 2) 0 := hsub hpi_mem
        have heq0 : uInf (-Real.pi / 2) 0 = Real.cos (-Real.pi / 2) :=
          heq_icc (-Real.pi / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩ 0 le_rfl
        rw [heq0, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg,
          Real.cos_pi_div_two] at hpos_pi
        linarith
      have h_hi : x < Real.pi / 2 := by
        by_contra hle; push Not at hle
        have hpi_mem : Real.pi / 2 ∈ connectedComponentIn {ξ : ℝ | 0 < uInf ξ 0} 0 :=
          hord.out h0_mem hx ⟨by linarith [Real.pi_pos], hle⟩
        have hpos_pi : 0 < uInf (Real.pi / 2) 0 := hsub hpi_mem
        have heq0 : uInf (Real.pi / 2) 0 = Real.cos (Real.pi / 2) :=
          heq_icc (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩ 0 le_rfl
        rw [heq0, Real.cos_pi_div_two] at hpos_pi
        linarith
      exact ⟨h_lo, h_hi⟩
    · exact isPreconnected_Ioo.subset_connectedComponentIn
        ⟨by linarith [Real.pi_pos], by positivity⟩ fun ξ hξ ↦ hpos_ioo ξ hξ
  have hunif_moving : TendstoUniformlyOn
      (fun j ξ ↦
        flow.v (seq.θ_j (φ j) + ξ) (seq.t_j (φ j)) / flow.v (seq.θ_j (φ j)) (seq.t_j (φ j)))
      Real.cos atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set R : ℝ := Real.pi / 2 + 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hu_unif R (by positivity)) ε hε)
    refine eventually_atTop.mpr ⟨N, fun j hj ξ hξ ↦ ?_⟩
    have hξ_R : ξ ∈ Icc (-R) R :=
      ⟨by dsimp only [R]; linarith [hξ.1], by dsimp only [R]; linarith [hξ.2]⟩
    have h0_R : (0 : ℝ) ∈ Icc (-R) R := ⟨by dsimp only [R]; linarith [Real.pi_pos], by positivity⟩
    have hdist := hN j hj (ξ, 0) (Set.mk_mem_prod hξ_R h0_R)
    dsimp only [uncurry] at hdist
    rw [heq_icc ξ hξ 0 le_rfl, shiftedRescaledSpeed_def, rescaledSpeed_def, zero_div, add_zero]
      at hdist
    rwa [← seq.q_def (φ j)]
  exact ⟨heq_icc, hcomp, hunif_moving⟩

/-! ### 2. Uniform convergence composition helpers and `Theorem 1.2` (`\label{thm:profile}`) -/

private lemma tendstoUniformlyOn_rpow_const {s : Set ℝ} {u_j : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {p M : ℝ}
    (hp : 0 ≤ p)
    (hunif : TendstoUniformlyOn u_j u atTop s)
    (hb_j : ∀ᶠ j in atTop, ∀ x ∈ s, 0 ≤ u_j j x ∧ u_j j x ≤ M)
    (hb_u : ∀ x ∈ s, 0 ≤ u x ∧ u x ≤ M) :
    TendstoUniformlyOn (fun j x ↦ (u_j j x) ^ p) (fun x ↦ (u x) ^ p) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc : UniformContinuousOn (fun y : ℝ ↦ y ^ p) (Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuous_rpow_const hp).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hb_j
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ_pos)
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun j hj x hx ↦ ?_⟩
  have hj1 : N₁ ≤ j := le_of_max_le_left hj
  have hj2 : N₂ ≤ j := le_of_max_le_right hj
  exact hδ (u x) (hb_u x hx) (u_j j x) (hN₁ j hj1 x hx) (hN₂ j hj2 x hx)

private lemma tendstoUniformlyOn_rpow_neg_pos {s : Set ℝ} {u_j : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    {p c M : ℝ} (hc : 0 < c)
    (hunif : TendstoUniformlyOn u_j u atTop s)
    (hb_j : ∀ᶠ j in atTop, ∀ x ∈ s, c ≤ u_j j x ∧ u_j j x ≤ M)
    (hb_u : ∀ x ∈ s, c ≤ u x ∧ u x ≤ M) :
    TendstoUniformlyOn (fun j x ↦ (u_j j x) ^ p) (fun x ↦ (u x) ^ p) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ p) (Icc c M) := fun y hy ↦
    (Real.continuousAt_rpow_const y p (Or.inl (hc.trans_le hy.1).ne')).continuousWithinAt
  have huc : UniformContinuousOn (fun y : ℝ ↦ y ^ p) (Icc c M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hb_j
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ_pos)
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun j hj x hx ↦ ?_⟩
  exact hδ (u x) (hb_u x hx) (u_j j x) (hN₁ j (le_of_max_le_left hj) x hx)
    (hN₂ j (le_of_max_le_right hj) x hx)

private lemma tendstoUniformlyOn_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {f_j : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {g_j : ℕ → ℝ → E} {g : ℝ → E} {Mf Mg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_u : TendstoUniformlyOn f_j f atTop s) (hg_u : TendstoUniformlyOn g_j g atTop s)
    (hf_bd : ∀ x ∈ s, |f x| ≤ Mf) (hg_bd : ∀ᶠ j in atTop, ∀ x ∈ s, ‖g_j j x‖ ≤ Mg) :
    TendstoUniformlyOn (fun j x ↦ f_j j x • g_j j x) (fun x ↦ f x • g x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hg_bd
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hf_u (ε / (2 * (Mg + 1))) (by positivity))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hg_u (ε / (2 * (Mf + 1))) (by positivity))
  refine eventually_atTop.mpr ⟨max N₁ (max N₂ N₃), fun j hj x hx ↦ ?_⟩
  have h1 := hN₂ j (le_of_max_le_left (le_of_max_le_right hj)) x hx
  have h2 := hN₃ j (le_of_max_le_right (le_of_max_le_right hj)) x hx
  have hgj := hN₁ j (le_of_max_le_left hj) x hx
  have hfx := hf_bd x hx
  rw [dist_eq_norm] at h2 ⊢
  rw [Real.dist_eq] at h1
  have hsplit : f x • g x - f_j j x • g_j j x =
      (f x - f_j j x) • g_j j x + f x • (g x - g_j j x) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  have hn1 : ‖(f x - f_j j x) • g_j j x‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |f x - f_j j x| * ‖g_j j x‖
        ≤ |f x - f_j j x| * Mg := mul_le_mul_of_nonneg_left hgj (abs_nonneg _)
      _ < (ε / (2 * (Mg + 1))) * (Mg + 1) := by
          rcases eq_or_lt_of_le (abs_nonneg (f x - f_j j x)) with heq | hpos
          · rw [← heq, zero_mul]; positivity
          · exact mul_lt_mul' h1.le (by linarith) hMg (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : Mg + 1 ≠ 0)]
  have hn2 : ‖f x • (g x - g_j j x)‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |f x| * ‖g x - g_j j x‖
        ≤ Mf * ‖g x - g_j j x‖ := mul_le_mul_of_nonneg_right hfx (norm_nonneg _)
      _ < (Mf + 1) * (ε / (2 * (Mf + 1))) := by
          exact mul_lt_mul' (by linarith) h2 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : Mf + 1 ≠ 0)]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Asymptotic blow-up curvature profile: along a Type-II singularity with `inf_{0 ≤ t < T} L(t) >
0`, there exist `t_j ↑ T` and `θ_j ∈ [0, 2mπ]` maximizing `κ_σ(·, t_j)` with `θ_j → θ_* ∈ [0, 2mπ]`
such that the normalized moving and fixed-center curvature profiles converge uniformly on `[-π/2,
π/2]` to `(cos ξ)^{1/α}` and `(φ(θ_*) / φ(θ_* + ξ)) (cos ξ)^{1/α}`. -/
theorem AnisotropicGageFlow.blowup_profile {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T)
    (hTypeII : flow.IsTypeIISingularity)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t) :
    ∃ (t_j : ℕ → ℝ) (θ_j : ℕ → ℝ) (θStar : ℝ),
      (∀ j, t_j j ∈ Ico 0 T) ∧
      StrictMono t_j ∧
      Tendsto t_j atTop (𝓝 T) ∧
      (∀ j, θ_j j ∈ Icc 0 (period m)) ∧
      (∀ j, IsMaxOn (fun θ ↦ flow.κσ θ (t_j j)) univ (θ_j j)) ∧
      θStar ∈ Icc 0 (period m) ∧
      Tendsto θ_j atTop (𝓝 θStar) ∧
      TendstoUniformlyOn
        (fun j ξ ↦ flow.κσ (θ_j j + ξ) (t_j j) / flow.κσ (θ_j j) (t_j j))
        (fun ξ ↦ (Real.cos ξ) ^ (1 / α)) atTop (Icc (-Real.pi / 2) (Real.pi / 2)) ∧
      TendstoUniformlyOn
        (fun j ξ ↦ flow.κ (θStar + ξ) (t_j j) / flow.κ θStar (t_j j))
        (fun ξ ↦ (a.φ θStar / a.φ (θStar + ξ)) * (Real.cos ξ) ^ (1 / α))
        atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
  obtain ⟨seq⟩ := exists_hamiltonRescalingSeq flow (flow.isTypeIISingularity_iff_v.mp hTypeII).2
  obtain ⟨φ, θStar, uInf, hφ_mono, hθ_mem, hθ_lim, hu_cont, hu_unif, hu_bounds, _, _, hu_mono,
    hu_origin⟩ := exists_rescaledSpeed_subseq flow seq hl₀
  obtain ⟨hu_cos, _, hv_moving⟩ := rescaledLimit_eq_cos flow seq hl₀ hφ_mono hθ_lim hu_cont
    hu_unif hu_bounds hu_mono hu_origin
  let t_j : ℕ → ℝ := seq.t_j ∘ φ
  let θ_j : ℕ → ℝ := seq.θ_j ∘ φ
  have ht_mem : ∀ j, t_j j ∈ Ico 0 T := fun j ↦
    ⟨seq.t_nonneg (φ j), lt_trans (seq.t_lt_T_j (φ j)) (seq.T_j_lt_T (φ j))⟩
  have hcos_bounds : ∀ ξ ∈ Icc (-Real.pi / 2) (Real.pi / 2), 0 ≤ Real.cos ξ ∧ Real.cos ξ ≤ 2 :=
    fun ξ hξ ↦ ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hξ.1], hξ.2⟩,
      (Real.cos_le_one ξ).trans (by norm_num)⟩
  have h1a_nn : 0 ≤ 1 / α := (one_div_pos.mpr flow.hα_pos).le
  have hκσ_moving : TendstoUniformlyOn
      (fun j ξ ↦ flow.κσ (θ_j j + ξ) (t_j j) / flow.κσ (θ_j j) (t_j j))
      (fun ξ ↦ (Real.cos ξ) ^ (1 / α)) atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    have hpow := tendstoUniformlyOn_rpow_const h1a_nn hv_moving
      (Eventually.of_forall fun j ξ _ ↦ by
        have hpos := shiftedRescaledSpeed_zero_pos flow seq (φ j) ξ
        have hle := shiftedRescaledSpeed_zero_le_one flow seq (φ j) ξ
        rw [shiftedRescaledSpeed_def, rescaledSpeed_def, zero_div, add_zero, seq.q_def]
          at hpos hle
        exact ⟨hpos.le, hle.trans (by norm_num)⟩)
      hcos_bounds
    refine hpow.congr (Eventually.of_forall fun j ξ _ ↦ ?_)
    dsimp only [t_j, θ_j]
    rw [flow.κσ_def, flow.κσ_def]
    exact Real.div_rpow (flow.v_pos _ _ (ht_mem j)).le (flow.v_pos _ _ (ht_mem j)).le _
  have hκ_fixed : TendstoUniformlyOn
      (fun j ξ ↦ flow.κ (θStar + ξ) (t_j j) / flow.κ θStar (t_j j))
      (fun ξ ↦ (a.φ θStar / a.φ (θStar + ξ)) * (Real.cos ξ) ^ (1 / α))
      atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    set R : ℝ := Real.pi / 2 + 1
    have hu_star := rescaledSpeed_at_thetaStar_tendsto flow seq hθ_lim hu_cont hu_unif
      (by positivity : 0 < R)
    let w : ℕ → ℝ → ℝ := fun j ξ ↦ flow.v (θStar + ξ) (t_j j) / seq.q_j (φ j)
    have hw_unif : TendstoUniformlyOn w Real.cos atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu_star ε hε)
      refine eventually_atTop.mpr ⟨N, fun j hj ξ hξ ↦ ?_⟩
      have hξ_R : ξ ∈ Icc (-R) R :=
        ⟨by dsimp only [R]; linarith [hξ.1], by dsimp only [R]; linarith [hξ.2]⟩
      have h0_R : (0 : ℝ) ∈ Icc (-R) R :=
        ⟨by dsimp only [R]; linarith [Real.pi_pos], by positivity⟩
      have hdist := hN j hj (ξ, 0) (Set.mk_mem_prod hξ_R h0_R)
      dsimp only [uncurry] at hdist
      rw [hu_cos ξ hξ 0 le_rfl, rescaledSpeed_def, zero_div, add_zero] at hdist
      exact hdist
    have hw0_lim : Tendsto (fun j ↦ w j 0) atTop (𝓝 1) := by
      have h0_mem : (0 : ℝ) ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by positivity⟩
      simpa [Real.cos_zero] using hw_unif.tendsto_at h0_mem
    have hw0_half : ∀ᶠ j in atTop, 1 / 2 ≤ w j 0 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw0_lim (1 / 2) (by norm_num)
      refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
      have hdist := hN j hj
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hw_ratio_unif : TendstoUniformlyOn
        (fun j ξ ↦ flow.v (θStar + ξ) (t_j j) / flow.v θStar (t_j j))
        Real.cos atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hw0_half
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hw_unif (ε / 4) (by positivity))
      obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hw0_lim (ε / 4) (by positivity)
      refine eventually_atTop.mpr ⟨max N₁ (max N₂ N₃), fun j hj ξ hξ ↦ ?_⟩
      have hw0_ge : 1 / 2 ≤ w j 0 := hN₁ j (le_of_max_le_left hj)
      have hw0_pos : 0 < w j 0 := by linarith
      have hratio_eq : flow.v (θStar + ξ) (t_j j) / flow.v θStar (t_j j) = w j ξ / w j 0 := by
        dsimp only [w]
        have hq_ne := (seq.q_pos (φ j)).ne'
        rw [show θStar = θStar + 0 by ring, div_div_div_cancel_right₀ hq_ne]
        simp [t_j]
      rw [hratio_eq, Real.dist_eq, abs_sub_comm]
      have hsplit : w j ξ / w j 0 - Real.cos ξ =
          (w j ξ - Real.cos ξ) / w j 0 + Real.cos ξ * ((1 - w j 0) / w j 0) := by
        field_simp [hw0_pos.ne']; ring
      rw [hsplit]
      have h_wξ := hN₂ j (le_of_max_le_left (le_of_max_le_right hj)) ξ hξ
      have h_w0 := hN₃ j (le_of_max_le_right (le_of_max_le_right hj))
      rw [Real.dist_eq] at h_wξ h_w0
      have hterm1 : |(w j ξ - Real.cos ξ) / w j 0| < ε / 2 := by
        rw [abs_div, abs_of_pos hw0_pos, abs_sub_comm]
        exact (div_lt_div_of_pos_right h_wξ hw0_pos).trans_le
          ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hw0_ge).trans_eq
            (show (ε / 4) / (1 / 2) = ε / 2 by ring))
      have hterm2 : |Real.cos ξ * ((1 - w j 0) / w j 0)| < ε / 2 := by
        rw [abs_mul, abs_div, abs_of_pos hw0_pos, abs_sub_comm]
        have hdiv : |w j 0 - 1| / w j 0 < ε / 2 :=
          (div_lt_div_of_pos_right h_w0 hw0_pos).trans_le
            ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hw0_ge).trans_eq
              (show (ε / 4) / (1 / 2) = ε / 2 by ring))
        exact (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one ξ)).trans_lt hdiv
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hκσ_fixed : TendstoUniformlyOn
        (fun j ξ ↦ flow.κσ (θStar + ξ) (t_j j) / flow.κσ θStar (t_j j))
        (fun ξ ↦ (Real.cos ξ) ^ (1 / α)) atTop (Icc (-Real.pi / 2) (Real.pi / 2)) := by
      have hpow := tendstoUniformlyOn_rpow_const h1a_nn hw_ratio_unif
        (by
          filter_upwards [hw0_half] with j hj ξ _
          have hw_pos : 0 < w j ξ := by
            dsimp only [w, t_j]
            exact div_pos (flow.v_pos _ _ (ht_mem j)) (seq.q_pos (φ j))
          have hw_le : w j ξ ≤ 1 := by
            have hle := rescaledSpeed_zero_le_one flow seq (φ j) (θStar + ξ)
            rwa [rescaledSpeed_def, zero_div, add_zero] at hle
          have hratio_eq : flow.v (θStar + ξ) (t_j j) / flow.v θStar (t_j j) = w j ξ / w j 0 := by
            dsimp only [w]
            rw [show θStar = θStar + 0 by ring, div_div_div_cancel_right₀ (seq.q_pos (φ j)).ne']
            simp [t_j]
          rw [hratio_eq]
          refine ⟨div_nonneg hw_pos.le (by linarith), ?_⟩
          exact (div_le_div_of_nonneg_left hw_pos.le (by norm_num) hj).trans
            (by linarith [hw_le]))
        hcos_bounds
      refine hpow.congr (Eventually.of_forall fun j ξ _ ↦ ?_)
      dsimp only
      rw [flow.κσ_def, flow.κσ_def]
      exact Real.div_rpow (flow.v_pos _ _ (ht_mem j)).le (flow.v_pos _ _ (ht_mem j)).le _
    obtain ⟨φ_min, φ_max, hφ_min, hφ_bd⟩ := a.exists_φ_bounds flow.hm
    have hφ_max_pos : 0 < φ_max := hφ_min.trans_le (hφ_bd 0).1 |>.trans_le (hφ_bd 0).2
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let Cφ : ℝ := φ_max / φ_min
    have hCφ_pos : 0 < Cφ := div_pos hφ_max_pos hφ_min
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hκσ_fixed (ε / Cφ) (div_pos hε hCφ_pos))
    refine eventually_atTop.mpr ⟨N, fun j hj ξ hξ ↦ ?_⟩
    have hφ₁ : 0 < a.φ θStar := by rw [a.φ_def]; exact a.φ_pos _
    have hφ₂ : 0 < a.φ (θStar + ξ) := by rw [a.φ_def]; exact a.φ_pos _
    have hrew : flow.κ (θStar + ξ) (t_j j) / flow.κ θStar (t_j j) =
        (a.φ θStar / a.φ (θStar + ξ)) *
          (flow.κσ (θStar + ξ) (t_j j) / flow.κσ θStar (t_j j)) := by
      rw [flow.κ_def, flow.κ_def]
      field_simp [hφ₁.ne', hφ₂.ne', (flow.κσ_pos (ht_mem j) (θ := θStar)).ne']
    rw [hrew, Real.dist_eq, ← mul_sub, abs_mul]
    have hcoeff_bd : |a.φ θStar / a.φ (θStar + ξ)| ≤ Cφ := by
      rw [abs_of_pos (div_pos hφ₁ hφ₂)]
      exact div_le_div₀ hφ_max_pos.le (hφ_bd θStar).2 hφ_min (hφ_bd (θStar + ξ)).1
    have hdist := hN j hj ξ hξ
    rw [Real.dist_eq] at hdist
    calc |a.φ θStar / a.φ (θStar + ξ)| *
          |(Real.cos ξ) ^ (1 / α) - flow.κσ (θStar + ξ) (t_j j) / flow.κσ θStar (t_j j)|
        ≤ Cφ * |(Real.cos ξ) ^ (1 / α) - flow.κσ (θStar + ξ) (t_j j) / flow.κσ θStar (t_j j)| :=
          mul_le_mul_of_nonneg_right hcoeff_bd (abs_nonneg _)
      _ < Cφ * (ε / Cφ) := mul_lt_mul_of_pos_left hdist hCφ_pos
      _ = ε := mul_div_cancel₀ ε hCφ_pos.ne'
  exact ⟨t_j, θ_j, θStar, ht_mem, seq.t_strictMono.comp hφ_mono,
    seq.t_tendsto.comp hφ_mono.tendsto_atTop, fun j ↦ seq.θ_mem (φ j),
    fun j ↦ seq.κσ_isMax (φ j), hθ_mem, hθ_lim, hκσ_moving, hκ_fixed⟩

/-! ### 3. Translating limit curve `X_∞(ξ, τ)` and `C^1_loc` convergence (`Section 1.2`) -/

/-- Translating profile curve `X_∞(ξ, 0) = ∫_0^ξ (φ(θ_* + r) / (cos r)^{1/α}) T(θ_* + r) dr` for
`|ξ| < π/2`. -/
def translatorProfile {m : ℕ} (a : Anisotropy m) (α θStar ξ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∫ r in (0 : ℝ)..ξ, (a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r)

theorem translatorProfile_def {m : ℕ} (a : Anisotropy m) (α θStar ξ : ℝ) :
    translatorProfile a α θStar ξ =
      ∫ r in (0 : ℝ)..ξ, (a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r) := by
  rw [translatorProfile]

@[simp] theorem translatorProfile_zero {m : ℕ} (a : Anisotropy m) (α θStar : ℝ) :
    translatorProfile a α θStar 0 = 0 := by
  simp [translatorProfile_def]

/-- Translating curve family `X_∞(ξ, τ) = X_∞(ξ, 0) + τ N(θ_*)`. -/
def translatorCurve {m : ℕ} (a : Anisotropy m) (α θStar ξ τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  translatorProfile a α θStar ξ + τ • innerNormal θStar

theorem translatorCurve_def {m : ℕ} (a : Anisotropy m) (α θStar ξ τ : ℝ) :
    translatorCurve a α θStar ξ τ = translatorProfile a α θStar ξ + τ • innerNormal θStar := by
  rw [translatorCurve]

@[simp] theorem translatorCurve_zero_time {m : ℕ} (a : Anisotropy m) (α θStar ξ : ℝ) :
    translatorCurve a α θStar ξ 0 = translatorProfile a α θStar ξ := by
  simp [translatorCurve_def]

private lemma translatorIntegrand_continuousOn {m : ℕ} (a : Anisotropy m) (α θStar : ℝ) :
    ContinuousOn
      (fun r ↦ (a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) := fun r hr ↦ by
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩
  have hrpow_ca : ContinuousAt (fun y : ℝ ↦ (Real.cos y) ^ (1 / α)) r :=
    (Real.continuousAt_rpow_const (Real.cos r) (1 / α) (Or.inl hcos_pos.ne')).comp
      Real.continuous_cos.continuousAt
  have hscalar : ContinuousAt (fun y : ℝ ↦ a.φ (θStar + y) / (Real.cos y) ^ (1 / α)) r :=
    ((a.φ_smooth.continuous.comp (continuous_const.add continuous_id)).continuousAt).div
      hrpow_ca (Real.rpow_pos_of_pos hcos_pos _).ne'
  have htan : ContinuousAt (fun y : ℝ ↦ unitTangent (θStar + y)) r :=
    (contDiff_unitTangent.continuous.comp (continuous_const.add continuous_id)).continuousAt
  exact (hscalar.smul htan).continuousWithinAt

/-- Spatial derivative `∂_ξ X_∞(ξ, 0) = (φ(θ_* + ξ) / (cos ξ)^{1/α}) T(θ_* + ξ)` on `(-π/2, π/2)`.
-/
lemma hasDerivAt_translatorProfile {m : ℕ} (a : Anisotropy m) (α θStar : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (translatorProfile a α θStar)
      ((a.φ (θStar + ξ) / (Real.cos ξ) ^ (1 / α)) • unitTangent (θStar + ξ)) ξ := by
  have hcont := translatorIntegrand_continuousOn a α θStar
  have h0 : (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  have hint : IntervalIntegrable
      (fun r ↦ (a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r))
      volume 0 ξ :=
    (hcont.mono (ordConnected_Ioo.uIcc_subset h0 hξ)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter
      (fun r ↦ (a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r))
      (𝓝 ξ) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont ξ hξ
  have hca : ContinuousAt
      (fun r ↦ (a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r)) ξ :=
    hcont.continuousAt (isOpen_Ioo.mem_nhds hξ)
  have hfun : (fun r ↦ ∫ s in (0 : ℝ)..r,
      (a.φ (θStar + s) / (Real.cos s) ^ (1 / α)) • unitTangent (θStar + s)) =
      translatorProfile a α θStar :=
    funext fun r ↦ (translatorProfile_def a α θStar r).symm
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  rwa [hfun] at hd

/-- Arc-length speed `‖∂_ξ X_∞(ξ, 0)‖ = φ(θ_* + ξ) / (cos ξ)^{1/α}`. -/
lemma norm_deriv_translatorProfile {m : ℕ} (a : Anisotropy m) (α θStar : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ‖deriv (translatorProfile a α θStar) ξ‖ = a.φ (θStar + ξ) / (Real.cos ξ) ^ (1 / α) := by
  have hcos_pos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hξ.1], hξ.2⟩
  have hsc_pos : 0 < a.φ (θStar + ξ) / (Real.cos ξ) ^ (1 / α) :=
    div_pos (a.φ_pos _) (Real.rpow_pos_of_pos hcos_pos _)
  rw [(hasDerivAt_translatorProfile a α θStar hξ).deriv, norm_smul,
    Real.norm_of_nonneg hsc_pos.le, norm_unitTangent, mul_one]

/-- Euclidean curvature `κ_∞(ξ) = (cos ξ)^{1/α} / φ(θ_* + ξ)` and anisotropic curvature `κ_{σ,∞}(ξ)
= (cos ξ)^{1/α}` of `X_∞` on `(-π/2, π/2)`. -/
lemma translatorProfile_curvature {m : ℕ} (a : Anisotropy m) (α θStar : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ‖deriv (translatorProfile a α θStar) ξ‖⁻¹ = (Real.cos ξ) ^ (1 / α) / a.φ (θStar + ξ) ∧
    a.φ (θStar + ξ) * ‖deriv (translatorProfile a α θStar) ξ‖⁻¹ = (Real.cos ξ) ^ (1 / α) := by
  rw [norm_deriv_translatorProfile a α θStar hξ, inv_div]
  exact ⟨rfl, mul_div_cancel₀ _ (a.φ_pos _).ne'⟩

/-- Angle-shift identity `N(θ_*) = cos ξ N(θ_* + ξ) + sin ξ T(θ_* + ξ)`. -/
lemma innerNormal_eq_cos_smul_add_sin_smul (θStar ξ : ℝ) :
    innerNormal θStar =
      Real.cos ξ • innerNormal (θStar + ξ) + Real.sin ξ • unitTangent (θStar + ξ) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, innerNormal_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mul_neg, unitTangent_zero, Real.sin_add, Real.cos_add]
    conv_lhs => rw [← mul_one (-Real.sin θStar), ← Real.cos_sq_add_sin_sq ξ]
    ring
  · simp only [Fin.mk_one, Fin.isValue, innerNormal_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, unitTangent_one, Real.sin_add, Real.cos_add]
    conv_lhs => rw [← mul_one (Real.cos θStar), ← Real.cos_sq_add_sin_sq ξ]
    ring

/-- Full velocity `∂_τ X_∞(ξ, τ) = N(θ_*)`. -/
lemma hasDerivAt_translatorCurve_time {m : ℕ} (a : Anisotropy m) (α θStar ξ τ : ℝ) :
    HasDerivAt (translatorCurve a α θStar ξ) (innerNormal θStar) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s • innerNormal θStar) ((1 : ℝ) • innerNormal θStar) τ :=
    (hasDerivAt_id τ).smul_const (innerNormal θStar)
  have hsum : HasDerivAt (fun x ↦ translatorProfile a α θStar ξ + x • innerNormal θStar)
      (innerNormal θStar) τ :=
    ((hasDerivAt_const τ (translatorProfile a α θStar ξ)).fun_add hlin).congr_deriv (by simp)
  have hfun : (fun x ↦ translatorProfile a α θStar ξ + x • innerNormal θStar) =
      translatorCurve a α θStar ξ := funext fun s ↦ (translatorCurve_def a α θStar ξ s).symm
  rwa [hfun] at hsum

/-- Normal-velocity law `⟨∂_τ X_∞, N(θ_* + ξ)⟩ = κ_{σ,∞}^α = cos ξ`. -/
lemma translatorCurve_normal_velocity {m : ℕ} (a : Anisotropy m) {α : ℝ} (hα_pos : 0 < α)
    (θStar : ℝ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (τ : ℝ) :
    inner ℝ (deriv (translatorCurve a α θStar ξ) τ) (innerNormal (θStar + ξ)) =
      ((Real.cos ξ) ^ (1 / α)) ^ α ∧
    ((Real.cos ξ) ^ (1 / α)) ^ α = Real.cos ξ := by
  have hcos_pos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hξ.1], hξ.2⟩
  have hrpow : ((Real.cos ξ) ^ (1 / α)) ^ α = Real.cos ξ := by
    rw [← Real.rpow_mul hcos_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  refine ⟨?_, hrpow⟩
  rw [(hasDerivAt_translatorCurve_time a α θStar ξ τ).deriv,
    innerNormal_eq_cos_smul_add_sin_smul θStar ξ, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, inner_innerNormal_self, inner_unitTangent_innerNormal]
  rw [hrpow]; ring

/-- Divergence of arc length of `X_∞` as `ξ ↑ π/2`. -/
lemma translatorProfile_arcLength_tendsto_top_right {m : ℕ} (hm : 0 < m) (a : Anisotropy m)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (θStar : ℝ) :
    Tendsto (fun ξ ↦ ∫ r in (0 : ℝ)..ξ, a.φ (θStar + r) / (Real.cos r) ^ (1 / α))
      (𝓝[<] (Real.pi / 2)) atTop := by
  obtain ⟨φ_min, _, hφ_min, hφ_bd⟩ := a.exists_φ_bounds hm
  have h1a_ge : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  have hlog_top : Tendsto (fun ξ ↦ φ_min * (Real.log (Real.pi / 2) - Real.log (Real.pi / 2 - ξ)))
      (𝓝[<] (Real.pi / 2)) atTop := by
    have hsub_ten : Tendsto (fun ξ : ℝ ↦ Real.pi / 2 - ξ) (𝓝[<] (Real.pi / 2))
        (𝓝 (Real.pi / 2 - Real.pi / 2)) :=
      (continuous_const.sub continuous_id).continuousAt.continuousWithinAt
    rw [sub_self] at hsub_ten
    have hsub_ne : Tendsto (fun ξ ↦ Real.pi / 2 - ξ) (𝓝[<] (Real.pi / 2)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hsub_ten,
         eventually_nhdsWithin_of_forall fun ξ (hξ : ξ < Real.pi / 2) ↦ sub_ne_zero.mpr hξ.ne'⟩
    have hlog_bot : Tendsto (fun ξ ↦ Real.log (Real.pi / 2 - ξ)) (𝓝[<] (Real.pi / 2)) atBot :=
      Real.tendsto_log_nhdsNE_zero.comp hsub_ne
    have hneg_log : Tendsto (fun ξ ↦ Real.log (Real.pi / 2) + -Real.log (Real.pi / 2 - ξ))
        (𝓝[<] (Real.pi / 2)) atTop :=
      tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog_bot)
    have hsub_log : Tendsto (fun ξ ↦ Real.log (Real.pi / 2) - Real.log (Real.pi / 2 - ξ))
        (𝓝[<] (Real.pi / 2)) atTop := by
      simpa [sub_eq_add_neg] using hneg_log
    exact Filter.Tendsto.const_mul_atTop hφ_min hsub_log
  refine tendsto_atTop_mono' (𝓝[<] (Real.pi / 2)) ?_ hlog_top
  filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with ξ hξ
  have hcomp_log :
      ∫ r in (0 : ℝ)..ξ, φ_min / (Real.pi / 2 - r) =
        φ_min * (Real.log (Real.pi / 2) - Real.log (Real.pi / 2 - ξ)) := by
    have hftc : ∫ r in (0 : ℝ)..ξ, (Real.pi / 2 - r)⁻¹ =
        (-Real.log (Real.pi / 2 - ξ)) - (-Real.log (Real.pi / 2 - 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ -Real.log (Real.pi / 2 - r)) (f' := fun r ↦ (Real.pi / 2 - r)⁻¹)
        (fun r hr ↦ ?_) ?_
      · rw [uIcc_of_le hξ.1.le] at hr
        have hpos_r : 0 < Real.pi / 2 - r := by linarith [hr.2, hξ.2]
        have hd_sub : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 - x) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub (Real.pi / 2)
        exact ((hd_sub.log hpos_r.ne').fun_neg).congr_deriv (by ring)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hξ.1.le]
        exact ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ by linarith [hr.2, hξ.2]
    have heq_mul : (fun r ↦ φ_min / (Real.pi / 2 - r)) = fun r ↦ φ_min * (Real.pi / 2 - r)⁻¹ :=
      funext fun r ↦ div_eq_mul_inv _ _
    rw [heq_mul, intervalIntegral.integral_const_mul, hftc, sub_zero]
    ring
  rw [← hcomp_log]
  refine intervalIntegral.integral_mono_on hξ.1.le ?_ ?_ fun r hr ↦ ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hξ.1.le]
    exact ContinuousOn.div continuousOn_const (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ by linarith [hr.2, hξ.2]
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hξ.1.le]
    intro r hr
    have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos],
      by linarith [hr.2, hξ.2]⟩
    exact (((a.φ_smooth.continuous.comp (continuous_const.add continuous_id)).continuousAt).div
      ((Real.continuousAt_rpow_const (Real.cos r) (1 / α) (Or.inl hcos_pos.ne')).comp
        Real.continuous_cos.continuousAt)
      (Real.rpow_pos_of_pos hcos_pos _).ne').continuousWithinAt
  · have hcos_pos : 0 < Real.cos r :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, hξ.2]⟩
    have hcos_rpow : (Real.cos r) ^ (1 / α) ≤ Real.cos r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hcos_pos (Real.cos_le_one r) h1a_ge
    have hcos_le_lin : Real.cos r ≤ Real.pi / 2 - r := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le (by linarith [hr.2, hξ.2])
    exact div_le_div₀ (a.φ_pos _).le (hφ_bd _).1
      (Real.rpow_pos_of_pos hcos_pos _) (hcos_rpow.trans hcos_le_lin)

/-- Divergence of arc length of `X_∞` as `ξ ↓ -π/2`. -/
lemma translatorProfile_arcLength_tendsto_top_left {m : ℕ} (hm : 0 < m) (a : Anisotropy m)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (θStar : ℝ) :
    Tendsto (fun ξ ↦ ∫ r in ξ..(0 : ℝ), a.φ (θStar + r) / (Real.cos r) ^ (1 / α))
      (𝓝[>] (-Real.pi / 2)) atTop := by
  obtain ⟨φ_min, _, hφ_min, hφ_bd⟩ := a.exists_φ_bounds hm
  have h1a_ge : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  have hlog_top : Tendsto (fun ξ ↦ φ_min * (Real.log (Real.pi / 2) - Real.log (Real.pi / 2 + ξ)))
      (𝓝[>] (-Real.pi / 2)) atTop := by
    have hadd_ten : Tendsto (fun ξ : ℝ ↦ Real.pi / 2 + ξ) (𝓝[>] (-Real.pi / 2))
        (𝓝 (Real.pi / 2 + (-Real.pi / 2))) :=
      (continuous_const.add continuous_id).continuousAt.continuousWithinAt
    rw [show Real.pi / 2 + (-Real.pi / 2) = 0 by ring] at hadd_ten
    have hadd_ne : Tendsto (fun ξ ↦ Real.pi / 2 + ξ) (𝓝[>] (-Real.pi / 2)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hadd_ten,
         eventually_nhdsWithin_of_forall fun ξ (hξ : -Real.pi / 2 < ξ) ↦
           ne_of_gt (by linarith)⟩
    have hlog_bot : Tendsto (fun ξ ↦ Real.log (Real.pi / 2 + ξ)) (𝓝[>] (-Real.pi / 2)) atBot :=
      Real.tendsto_log_nhdsNE_zero.comp hadd_ne
    have hneg_log : Tendsto (fun ξ ↦ Real.log (Real.pi / 2) + -Real.log (Real.pi / 2 + ξ))
        (𝓝[>] (-Real.pi / 2)) atTop :=
      tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog_bot)
    have hsub_log : Tendsto (fun ξ ↦ Real.log (Real.pi / 2) - Real.log (Real.pi / 2 + ξ))
        (𝓝[>] (-Real.pi / 2)) atTop := by
      simpa [sub_eq_add_neg] using hneg_log
    exact Filter.Tendsto.const_mul_atTop hφ_min hsub_log
  refine tendsto_atTop_mono' (𝓝[>] (-Real.pi / 2)) ?_ hlog_top
  filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : -Real.pi / 2 < 0)] with ξ hξ
  have hcomp_log :
      ∫ r in ξ..(0 : ℝ), φ_min / (Real.pi / 2 + r) =
        φ_min * (Real.log (Real.pi / 2) - Real.log (Real.pi / 2 + ξ)) := by
    have hftc : ∫ r in ξ..(0 : ℝ), (Real.pi / 2 + r)⁻¹ =
        Real.log (Real.pi / 2 + 0) - Real.log (Real.pi / 2 + ξ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ Real.log (Real.pi / 2 + r)) (f' := fun r ↦ (Real.pi / 2 + r)⁻¹)
        (fun r hr ↦ ?_) ?_
      · rw [uIcc_of_le hξ.2.le] at hr
        have hpos_r : 0 < Real.pi / 2 + r := by linarith [hr.1, hξ.1]
        have hd_add : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 + x) 1 r := by
          simpa using (hasDerivAt_id r).const_add (Real.pi / 2)
        exact (hd_add.log hpos_r.ne').congr_deriv (by ring)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hξ.2.le]
        exact ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
          fun r hr ↦ by linarith [hr.1, hξ.1]
    have heq_mul : (fun r ↦ φ_min / (Real.pi / 2 + r)) = fun r ↦ φ_min * (Real.pi / 2 + r)⁻¹ :=
      funext fun r ↦ div_eq_mul_inv _ _
    rw [heq_mul, intervalIntegral.integral_const_mul, hftc, add_zero]
  rw [← hcomp_log]
  refine intervalIntegral.integral_mono_on hξ.2.le ?_ ?_ fun r hr ↦ ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hξ.2.le]
    exact ContinuousOn.div continuousOn_const (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ by linarith [hr.1, hξ.1]
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hξ.2.le]
    intro r hr
    have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, hξ.1],
      by linarith [hr.2, Real.pi_pos]⟩
    exact (((a.φ_smooth.continuous.comp (continuous_const.add continuous_id)).continuousAt).div
      ((Real.continuousAt_rpow_const (Real.cos r) (1 / α) (Or.inl hcos_pos.ne')).comp
        Real.continuous_cos.continuousAt)
      (Real.rpow_pos_of_pos hcos_pos _).ne').continuousWithinAt
  · have hcos_pos : 0 < Real.cos r :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, hξ.1], by linarith [hr.2, Real.pi_pos]⟩
    have hcos_rpow : (Real.cos r) ^ (1 / α) ≤ Real.cos r := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hcos_pos (Real.cos_le_one r) h1a_ge
    have hcos_le_lin : Real.cos r ≤ Real.pi / 2 + r := by
      rw [← Real.cos_neg r, ← Real.sin_pi_div_two_sub (-r)]
      exact (Real.sin_le (by linarith [hr.1, hξ.1])).trans_eq (by ring)
    exact div_le_div₀ (a.φ_pos _).le (hφ_bd _).1
      (Real.rpow_pos_of_pos hcos_pos _) (hcos_rpow.trans hcos_le_lin)

/-- Isotropic Grim Reaper specialization: for `α = 1`, `σ ≡ 1`, and `θ_* = 0`, `X_∞(ξ, τ) = (ξ,
-log(cos ξ) + τ)` on `(-π/2, π/2)`. -/
lemma translatorCurve_isotropic_grimReaper (m : ℕ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (τ : ℝ) :
    translatorCurve (Anisotropy.isotropic m) 1 0 ξ τ =
      WithLp.toLp 2 ![ξ, -Real.log (Real.cos ξ) + τ] := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, -Real.log (Real.cos x)]
  have hdiff_coord : ∀ x ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt g (WithLp.toLp 2 ![1, Real.sin x / Real.cos x]) x := fun x hx ↦ by
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
    have hd_log : HasDerivAt (fun y ↦ -Real.log (Real.cos y)) (Real.sin x / Real.cos x) x :=
      (((Real.hasDerivAt_cos x).log hcos_pos.ne').fun_neg).congr_deriv (by ring)
    have hsum : HasDerivAt (fun y ↦ y • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (-Real.log (Real.cos y)) • WithLp.toLp 2 ![0, 1])
        ((1 : ℝ) • WithLp.toLp 2 ![1, 0] + (Real.sin x / Real.cos x) • WithLp.toLp 2 ![0, 1])
        x :=
      ((hasDerivAt_id x).smul_const _).add (hd_log.smul_const _)
    have hg_eq : (fun y ↦ y • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (-Real.log (Real.cos y)) • WithLp.toLp 2 ![0, 1]) = g := by
      ext y i; fin_cases i <;> simp [g]
    have hrhs_eq : (1 : ℝ) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (Real.sin x / Real.cos x) • WithLp.toLp 2 ![0, 1] =
        WithLp.toLp 2 ![1, Real.sin x / Real.cos x] := by
      ext i; fin_cases i <;> simp
    rwa [hg_eq, hrhs_eq] at hsum
  have hprof_deriv : ∀ x ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt (fun y ↦ translatorProfile (Anisotropy.isotropic m) 1 0 y - g y) 0 x :=
    fun x hx ↦ by
      have h1 := hasDerivAt_translatorProfile (Anisotropy.isotropic m) 1 0 hx
      have h2 := hdiff_coord x hx
      have hcos_ne : Real.cos x ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩).ne'
      have heq_vec : ((Anisotropy.isotropic m).φ (0 + x) / (Real.cos x) ^ (1 / (1 : ℝ))) •
          unitTangent (0 + x) = WithLp.toLp 2 ![1, Real.sin x / Real.cos x] := by
        ext i
        fin_cases i
        · simp only [zero_add, Anisotropy.isotropic_φ, ne_eq, one_ne_zero, not_false_eq_true,
            div_self, Real.rpow_one, one_div, Fin.zero_eta, Fin.isValue, PiLp.smul_apply,
            unitTangent_zero, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
            Matrix.cons_val_zero]
          exact inv_mul_cancel₀ hcos_ne
        · simp [div_eq_mul_inv, mul_comm]
      rw [heq_vec] at h1
      exact (h1.fun_sub h2).congr_deriv (sub_self _)
  let h : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ translatorProfile (Anisotropy.isotropic m) 1 0 y - g y
  have hh0 : h 0 = 0 := by
    dsimp only [h, g]
    ext i; fin_cases i <;> simp
  have hprof_eq : translatorProfile (Anisotropy.isotropic m) 1 0 ξ = g ξ := by
    have h0_eq : h ξ = 0 := by
      have h0_ioo : (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by positivity⟩
      have hnorm : h 0 = h ξ := Convex.is_const_of_fderivWithin_eq_zero
        (convex_Ioo (-Real.pi / 2) (Real.pi / 2))
        (fun x hx ↦ (hprof_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioo hx,
            (hprof_deriv x hx).hasFDerivAt.fderiv]
          simp)
        h0_ioo hξ
      exact hnorm.symm.trans hh0
    exact sub_eq_zero.mp h0_eq
  rw [translatorCurve_def, hprof_eq]
  ext i
  fin_cases i <;> simp [g]

/-- Rescaled curve `\widetilde{X}_j(ξ, τ) = Q_j (X(θ_j + ξ, t_j + τ / q_j^p) - X(θ_j, t_j))`. -/
def rescaledCurve {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (ξ τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  seq.Q_j j • (flow.X (seq.θ_j j + ξ) (rescaledTime flow seq j τ) - flow.X (seq.θ_j j) (seq.t_j j))

theorem rescaledCurve_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (ξ τ : ℝ) :
    rescaledCurve flow seq j ξ τ =
      seq.Q_j j •
        (flow.X (seq.θ_j j + ξ) (rescaledTime flow seq j τ) - flow.X (seq.θ_j j) (seq.t_j j)) := by
  rw [rescaledCurve]

@[simp] theorem rescaledCurve_zero_zero {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    rescaledCurve flow seq j 0 0 = 0 := by
  simp [rescaledCurve_def, rescaledTime_def]

/-- Spatial derivative `∂_ξ rescaledCurve(ξ, 0) = (φ(θ_j + ξ) / u_j(ξ, 0)^{1/α}) T(θ_j + ξ)` of the
rescaled curve at `τ = 0`. -/
lemma hasDerivAt_rescaledCurve_zero {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (ξ : ℝ) :
    HasDerivAt (fun r ↦ rescaledCurve flow seq j r 0)
      ((a.φ (seq.θ_j j + ξ) / (shiftedRescaledSpeed flow seq j ξ 0) ^ (1 / α)) •
        unitTangent (seq.θ_j j + ξ)) ξ := by
  have ht_ico : seq.t_j j ∈ Ico 0 T :=
    ⟨seq.t_nonneg j, lt_trans (seq.t_lt_T_j j) (seq.T_j_lt_T j)⟩
  have hX_d : HasDerivAt (fun r ↦ flow.X (seq.θ_j j + r) (seq.t_j j))
      ((a.φ (seq.θ_j j + ξ) / (flow.v (seq.θ_j j + ξ) (seq.t_j j)) ^ (1 / α)) •
        unitTangent (seq.θ_j j + ξ)) ξ := by
    have hsm := ((flow.X_slice_smooth ht_ico).differentiable (by simp) (seq.θ_j j + ξ)).hasDerivAt
    have hadd : HasDerivAt (fun r : ℝ ↦ seq.θ_j j + r) 1 ξ := by
      simpa using (hasDerivAt_id ξ).const_add (seq.θ_j j)
    have hcomp := hsm.scomp ξ hadd
    simpa [Function.comp_def, flow.X_tangent (seq.θ_j j + ξ) (seq.t_j j) ht_ico] using hcomp
  have hsub := hX_d.sub_const (flow.X (seq.θ_j j) (seq.t_j j))
  have hsmul := hsub.const_smul (seq.Q_j j)
  have hfun : (seq.Q_j j • fun r ↦ flow.X (seq.θ_j j + r) (seq.t_j j) -
      flow.X (seq.θ_j j) (seq.t_j j)) = fun r ↦ rescaledCurve flow seq j r 0 := by
    ext r; simp [rescaledCurve_def, rescaledTime_def]
  rw [hfun] at hsmul
  refine hsmul.congr_deriv ?_
  rw [smul_smul, seq.Q_def j, shiftedRescaledSpeed_def, rescaledSpeed_def, zero_div, add_zero]
  congr 1
  have hv_pos := flow.v_pos (seq.θ_j j + ξ) (seq.t_j j) ht_ico
  have hq_pos := seq.q_pos j
  rw [Real.div_rpow hv_pos.le hq_pos.le]
  field_simp [(Real.rpow_pos_of_pos hv_pos _).ne', (Real.rpow_pos_of_pos hq_pos _).ne']

/-- Local `C¹` convergence `\widetilde{X}_{φ(j)}(·, 0) → X_∞(·, 0)` on compact subintervals `[a₀,
b₀] ⊆ (-π/2, π/2)`. -/
theorem rescaledCurve_tendsto_translatorProfile
    {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {φ : ℕ → ℕ} {θStar : ℝ}
    (hθ_lim : Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar))
    (hv_moving : TendstoUniformlyOn
      (fun j ξ ↦
        flow.v (seq.θ_j (φ j) + ξ) (seq.t_j (φ j)) / flow.v (seq.θ_j (φ j)) (seq.t_j (φ j)))
      Real.cos atTop (Icc (-Real.pi / 2) (Real.pi / 2)))
    {a₀ b₀ : ℝ} (ha₀ : -Real.pi / 2 < a₀) (hab : a₀ ≤ b₀) (hb₀ : b₀ < Real.pi / 2) :
    TendstoUniformlyOn (fun j ξ ↦ rescaledCurve flow seq (φ j) ξ 0)
      (translatorProfile a α θStar) atTop (Icc a₀ b₀) ∧
    TendstoUniformlyOn (fun j ξ ↦ deriv (fun r ↦ rescaledCurve flow seq (φ j) r 0) ξ)
      (fun ξ ↦ (a.φ (θStar + ξ) / (Real.cos ξ) ^ (1 / α)) • unitTangent (θStar + ξ))
      atTop (Icc a₀ b₀) := by
  let c₀ : ℝ := min a₀ 0
  let d₀ : ℝ := max b₀ 0
  let K : Set ℝ := Icc c₀ d₀
  have hc₀_gt : -Real.pi / 2 < c₀ := lt_min ha₀ (by linarith [Real.pi_pos])
  have hd₀_lt : d₀ < Real.pi / 2 := max_lt hb₀ (by positivity)
  have hK_sub_ioo : K ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun x hx ↦
    ⟨hc₀_gt.trans_le hx.1, hx.2.trans_lt hd₀_lt⟩
  have hK_sub_icc : K ⊆ Icc (-Real.pi / 2) (Real.pi / 2) :=
    hK_sub_ioo.trans Ioo_subset_Icc_self
  have hIcc_sub_K : Icc a₀ b₀ ⊆ K := fun x hx ↦
    ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
  have hK_ne : K.Nonempty := nonempty_Icc.mpr ((min_le_right _ _).trans (le_max_right _ _))
  obtain ⟨ξ_c, hξc_mem, hξc_min⟩ :=
    isCompact_Icc.exists_isMinOn hK_ne Real.continuous_cos.continuousOn
  set c_cos : ℝ := Real.cos ξ_c
  have hc_cos_pos : 0 < c_cos :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hK_sub_ioo hξc_mem).1], (hK_sub_ioo hξc_mem).2⟩
  let u_j : ℕ → ℝ → ℝ := fun j ξ ↦ shiftedRescaledSpeed flow seq (φ j) ξ 0
  have hu_j_unif : TendstoUniformlyOn u_j Real.cos atTop K := by
    refine (hv_moving.mono hK_sub_icc).congr (Eventually.of_forall fun j ξ _ ↦ ?_)
    dsimp only [u_j]
    rw [shiftedRescaledSpeed_def, rescaledSpeed_def, zero_div, add_zero, ← seq.q_def]
  have hu_j_bounds : ∀ᶠ j in atTop, ∀ x ∈ K, c_cos / 2 ≤ u_j j x ∧ u_j j x ≤ 2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hu_j_unif (c_cos / 2) (half_pos hc_cos_pos))
    refine eventually_atTop.mpr ⟨N, fun j hj x hx ↦ ?_⟩
    have hdist := hN j hj x hx
    rw [Real.dist_eq, abs_lt] at hdist
    have hcos_ge : c_cos ≤ Real.cos x := hξc_min hx
    have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
    exact ⟨by linarith, by linarith⟩
  have hcos_bd_K : ∀ x ∈ K, c_cos / 2 ≤ Real.cos x ∧ Real.cos x ≤ 2 := fun x hx ↦ by
    have hmin : c_cos ≤ Real.cos x := hξc_min hx
    exact ⟨by linarith [hc_cos_pos], (Real.cos_le_one x).trans (by norm_num)⟩
  have hinv_rpow : TendstoUniformlyOn (fun j ξ ↦ (u_j j ξ) ^ (-(1 / α)))
      (fun ξ ↦ (Real.cos ξ) ^ (-(1 / α))) atTop K :=
    tendstoUniformlyOn_rpow_neg_pos (half_pos hc_cos_pos) hu_j_unif hu_j_bounds hcos_bd_K
  let Θ : Set ℝ := Icc (θStar - Real.pi - 1) (θStar + Real.pi + 1)
  have hθ_in_Θ : ∀ᶠ j in atTop, ∀ x ∈ K, seq.θ_j (φ j) + x ∈ Θ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hθ_lim 1 zero_lt_one
    refine eventually_atTop.mpr ⟨N, fun j hj x hx ↦ ?_⟩
    have h1 : |seq.θ_j (φ j) - θStar| < 1 := by
      rw [← Real.dist_eq]
      exact hN j hj
    rw [abs_lt] at h1
    have h2 := hK_sub_icc hx
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hθ_star_in_Θ : ∀ x ∈ K, θStar + x ∈ Θ := fun x hx ↦ by
    have h2 := hK_sub_icc hx
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hθ_shift_unif : TendstoUniformlyOn (fun j x ↦ seq.θ_j (φ j) + x)
      (fun x ↦ θStar + x) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hθ_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun j hj x _ ↦ ?_⟩
    simpa [Real.dist_eq, add_sub_add_right_eq_sub, dist_comm] using hN j hj
  have hφ_unif : TendstoUniformlyOn (fun j x ↦ a.φ (seq.θ_j (φ j) + x))
      (fun x ↦ a.φ (θStar + x)) atTop K := by
    have huc : UniformContinuousOn a.φ Θ :=
      isCompact_Icc.uniformContinuousOn_of_continuous a.φ_smooth.continuous.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hθ_in_Θ
    obtain ⟨N₂, hN₂⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hθ_shift_unif δ hδ_pos)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun j hj x hx ↦ ?_⟩
    exact hδ _ (hθ_star_in_Θ x hx) _ (hN₁ j (le_of_max_le_left hj) x hx)
      (hN₂ j (le_of_max_le_right hj) x hx)
  have hT_unif : TendstoUniformlyOn (fun j x ↦ unitTangent (seq.θ_j (φ j) + x))
      (fun x ↦ unitTangent (θStar + x)) atTop K := by
    have huc : UniformContinuousOn unitTangent Θ :=
      isCompact_Icc.uniformContinuousOn_of_continuous contDiff_unitTangent.continuous.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hθ_in_Θ
    obtain ⟨N₂, hN₂⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hθ_shift_unif δ hδ_pos)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun j hj x hx ↦ ?_⟩
    exact hδ _ (hθ_star_in_Θ x hx) _ (hN₁ j (le_of_max_le_left hj) x hx)
      (hN₂ j (le_of_max_le_right hj) x hx)
  have hφ_pos : ∀ θ, 0 < a.φ θ := fun θ ↦ by rw [a.φ_def]; exact a.φ_pos θ
  obtain ⟨_, φ_max, _, hφ_bd⟩ := a.exists_φ_bounds flow.hm
  have hφ_max_pos : 0 < φ_max := (hφ_pos 0).trans_le (hφ_bd 0).2
  have hinv_bd : ∀ x ∈ K, |(Real.cos x) ^ (-(1 / α))| ≤ (c_cos / 2) ^ (-(1 / α)) := fun x hx ↦ by
    have hx_pos : 0 < Real.cos x := (half_pos hc_cos_pos).trans_le (hcos_bd_K x hx).1
    rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
      Real.rpow_neg hx_pos.le, Real.rpow_neg (half_pos hc_cos_pos).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hc_cos_pos) _)
      (Real.rpow_le_rpow (half_pos hc_cos_pos).le (hcos_bd_K x hx).1
        (one_div_pos.mpr flow.hα_pos).le)
  have hφ_bd_K : ∀ᶠ j in atTop, ∀ x ∈ K, ‖a.φ (seq.θ_j (φ j) + x)‖ ≤ φ_max :=
    Eventually.of_forall fun j x _ ↦ by
      rw [Real.norm_of_nonneg (hφ_pos _).le]; exact (hφ_bd _).2
  have hsc_unif : TendstoUniformlyOn
      (fun j x ↦ a.φ (seq.θ_j (φ j) + x) * (u_j j x) ^ (-(1 / α)))
      (fun x ↦ a.φ (θStar + x) * (Real.cos x) ^ (-(1 / α))) atTop K := by
    have hsm := tendstoUniformlyOn_smul (by positivity) hφ_max_pos.le hinv_rpow hφ_unif
      hinv_bd hφ_bd_K
    refine (hsm.congr (Eventually.of_forall fun j x _ ↦ ?_)).congr_right fun x _ ↦ ?_
    · simp [smul_eq_mul, mul_comm]
    · simp [smul_eq_mul, mul_comm]
  have hsc_bd : ∀ x ∈ K, |a.φ (θStar + x) * (Real.cos x) ^ (-(1 / α))| ≤
      φ_max * (c_cos / 2) ^ (-(1 / α)) := fun x hx ↦ by
    rw [abs_mul, abs_of_pos (hφ_pos _)]
    exact mul_le_mul (hφ_bd _).2 (hinv_bd x hx) (abs_nonneg _) hφ_max_pos.le
  have hT_bd : ∀ᶠ j in atTop, ∀ x ∈ K, ‖unitTangent (seq.θ_j (φ j) + x)‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun j x _ ↦ by rw [norm_unitTangent]
  have hderiv_unif_K : TendstoUniformlyOn
      (fun j ξ ↦ deriv (fun r ↦ rescaledCurve flow seq (φ j) r 0) ξ)
      (fun ξ ↦ (a.φ (θStar + ξ) / (Real.cos ξ) ^ (1 / α)) • unitTangent (θStar + ξ))
      atTop K := by
    have hsm := tendstoUniformlyOn_smul (by positivity) zero_le_one hsc_unif hT_unif hsc_bd hT_bd
    refine (hsm.congr (Eventually.of_forall fun j ξ _ ↦ ?_)).congr_right fun ξ hx ↦ ?_
    · rw [(hasDerivAt_rescaledCurve_zero flow seq (φ j) ξ).deriv]
      have hu_pos : 0 < u_j j ξ := by
        dsimp only [u_j]
        exact shiftedRescaledSpeed_zero_pos flow seq (φ j) ξ
      dsimp only [u_j] at hu_pos ⊢
      rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv]
    · have hcos_pos : 0 < Real.cos ξ := (half_pos hc_cos_pos).trans_le (hcos_bd_K ξ hx).1
      dsimp only
      rw [Real.rpow_neg hcos_pos.le, ← div_eq_mul_inv]
  have hcont_d : ∀ j : ℕ,
      Continuous (fun r ↦ deriv (fun r' ↦ rescaledCurve flow seq (φ j) r' 0) r) := fun j ↦ by
    have heq : (fun r ↦ deriv (fun r' ↦ rescaledCurve flow seq (φ j) r' 0) r) =
        fun r ↦ (a.φ (seq.θ_j (φ j) + r) / (shiftedRescaledSpeed flow seq (φ j) r 0) ^ (1 / α)) •
          unitTangent (seq.θ_j (φ j) + r) :=
      funext fun r ↦ (hasDerivAt_rescaledCurve_zero flow seq (φ j) r).deriv
    rw [heq]
    have ht_ico : seq.t_j (φ j) ∈ Ico 0 T :=
      ⟨seq.t_nonneg (φ j), lt_trans (seq.t_lt_T_j (φ j)) (seq.T_j_lt_T (φ j))⟩
    have hu_cont_j : Continuous (fun r ↦ shiftedRescaledSpeed flow seq (φ j) r 0) :=
      (shiftedRescaledSpeed_slice_smooth flow seq
        (by simpa [rescaledTime_def] using ht_ico)).continuous
    exact ((a.φ_smooth.continuous.comp (continuous_const.add continuous_id)).div
      (hu_cont_j.rpow_const fun r ↦
        Or.inl (shiftedRescaledSpeed_zero_pos flow seq (φ j) r).ne')
      fun r ↦ (Real.rpow_pos_of_pos
        (shiftedRescaledSpeed_zero_pos flow seq (φ j) r) _).ne').smul
      (contDiff_unitTangent.continuous.comp (continuous_const.add continuous_id))
  have hcurve_unif_K : TendstoUniformlyOn (fun j ξ ↦ rescaledCurve flow seq (φ j) ξ 0)
      (translatorProfile a α θStar) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hderiv_unif_K (ε / (Real.pi + 1)) (by positivity))
    refine eventually_atTop.mpr ⟨N, fun j hj ξ hξ ↦ ?_⟩
    have h0_K : (0 : ℝ) ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
    have huicc_K : [[(0 : ℝ), ξ]] ⊆ K := Set.uIcc_subset_Icc h0_K hξ
    have hftc_j : rescaledCurve flow seq (φ j) ξ 0 =
        ∫ r in (0 : ℝ)..ξ, deriv (fun r' ↦ rescaledCurve flow seq (φ j) r' 0) r := by
      have hderiv_all : ∀ r ∈ [[(0 : ℝ), ξ]],
          HasDerivAt (fun r' ↦ rescaledCurve flow seq (φ j) r' 0)
            (deriv (fun r' ↦ rescaledCurve flow seq (φ j) r' 0) r) r := fun r _ ↦
        (hasDerivAt_rescaledCurve_zero flow seq (φ j) r).deriv ▸
          hasDerivAt_rescaledCurve_zero flow seq (φ j) r
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all
        ((hcont_d j).intervalIntegrable _ _)
      simpa using hint_eq.symm
    have hdiff_int :
        translatorProfile a α θStar ξ - rescaledCurve flow seq (φ j) ξ 0 =
          ∫ r in (0 : ℝ)..ξ,
            ((a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r) -
              deriv (fun r' ↦ rescaledCurve flow seq (φ j) r' 0) r) := by
      rw [translatorProfile_def, hftc_j]
      refine (intervalIntegral.integral_sub ?_ ((hcont_d j).intervalIntegrable _ _)).symm
      exact ((translatorIntegrand_continuousOn a α θStar).mono
        (huicc_K.trans hK_sub_ioo)).intervalIntegrable
    rw [dist_eq_norm, hdiff_int]
    have hnorm_le : ‖∫ r in (0 : ℝ)..ξ,
        ((a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r) -
          deriv (fun r' ↦ rescaledCurve flow seq (φ j) r' 0) r)‖ ≤
        (ε / (Real.pi + 1)) * |ξ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      have hdist_r := hN j hj r (huicc_K (Set.uIoc_subset_uIcc hr))
      rw [dist_eq_norm] at hdist_r
      exact hdist_r.le
    have hξ_abs : |ξ - 0| ≤ Real.pi / 2 := by
      have hξ_ioo := hK_sub_ioo hξ
      rw [sub_zero, abs_le]
      exact ⟨by linarith [hξ_ioo.1], hξ_ioo.2.le⟩
    calc ‖∫ r in (0 : ℝ)..ξ,
          ((a.φ (θStar + r) / (Real.cos r) ^ (1 / α)) • unitTangent (θStar + r) -
            deriv (fun r' ↦ rescaledCurve flow seq (φ j) r' 0) r)‖
        ≤ (ε / (Real.pi + 1)) * |ξ - 0| := hnorm_le
      _ ≤ (ε / (Real.pi + 1)) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hξ_abs (by positivity)
      _ < (ε / (Real.pi + 1)) * (Real.pi + 1) :=
          mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  exact ⟨hcurve_unif_K.mono hIcc_sub_K, hderiv_unif_K.mono hIcc_sub_K⟩

/-- Combined blow-up existence of a rescaling sequence `seq`, subsequence `φ`, and limiting
direction `θ_*` giving `C^1_loc` convergence of `\widetilde{X}_{φ(j)}(·, 0)` to the translating
profile `X_∞(·, 0)` on every compact subinterval of `(-π/2, π/2)`. -/
theorem AnisotropicGageFlow.exists_rescaledCurve_tendsto_translatorProfile
    {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T)
    (hTypeII : flow.IsTypeIISingularity)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t) :
    ∃ (seq : HamiltonRescalingSeq flow) (φ : ℕ → ℕ) (θStar : ℝ),
      StrictMono φ ∧ θStar ∈ Icc 0 (period m) ∧ Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar) ∧
      ∀ {a₀ b₀ : ℝ}, -Real.pi / 2 < a₀ → a₀ ≤ b₀ → b₀ < Real.pi / 2 →
        TendstoUniformlyOn (fun j ξ ↦ rescaledCurve flow seq (φ j) ξ 0)
          (translatorProfile a α θStar) atTop (Icc a₀ b₀) ∧
        TendstoUniformlyOn (fun j ξ ↦ deriv (fun r ↦ rescaledCurve flow seq (φ j) r 0) ξ)
          (fun ξ ↦ (a.φ (θStar + ξ) / (Real.cos ξ) ^ (1 / α)) • unitTangent (θStar + ξ))
          atTop (Icc a₀ b₀) := by
  obtain ⟨seq⟩ := exists_hamiltonRescalingSeq flow (flow.isTypeIISingularity_iff_v.mp hTypeII).2
  obtain ⟨φ, θStar, uInf, hφ_mono, hθ_mem, hθ_lim, hu_cont, hu_unif, hu_bounds, _, _, hu_mono,
    hu_origin⟩ := exists_rescaledSpeed_subseq flow seq hl₀
  obtain ⟨_, _, hv_moving⟩ := rescaledLimit_eq_cos flow seq hl₀ hφ_mono hθ_lim hu_cont
    hu_unif hu_bounds hu_mono hu_origin
  exact ⟨seq, φ, θStar, hφ_mono, hθ_mem, hθ_lim, fun ha₀ hab hb₀ ↦
    rescaledCurve_tendsto_translatorProfile flow seq hθ_lim hv_moving ha₀ hab hb₀⟩

end Papers.arxiv_2610_35064

end
