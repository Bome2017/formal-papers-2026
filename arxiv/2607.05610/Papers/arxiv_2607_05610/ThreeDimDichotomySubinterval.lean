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

public import Papers.arxiv_2607_05610.ThreeDimDichotomyBounds

/-!
# Three-Dimensional Subcritical Subinterval Volume Estimate

Establishes the telescoping subinterval integral inequality for the radial moment
`G(τ) = ∫ r in ε..s(τ), r^2 u(r, τ)` of a classical three-dimensional solution
`IsClassical3DSolution` on `EuclideanSpace ℝ (Fin 3)` via `C^{1,1}` boundary-cutoff spatial test
profiles `cutProfile` and `subinterval_step_upper_3D`.

## Main declarations

* `Papers.arxiv_2607_05610.scaledTumorVolume_subinterval_le_3D`: telescoping subinterval integral
  upper estimate on `[t₁, t₂] ⊂ (0, ∞)` used in the proof of the three-dimensional subcritical
  dichotomy `theorem_1_3_of_lower_bound_3D`.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`, lines 538–561)** & **Section 5 (`lines
  1860–2254`)**: telescoping weak volume inequality entering Theorem `\label{main3}` (Theorem 1.3)
  for classical three-dimensional solutions `\label{mainfinal1}`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_05610

private theorem scaledTumorVolume_subinterval_err_bounds
    {κ lam uOver S_max L_s t₁ t₂ δ ρ C_strip ε_b η₁ η₂ sum_c gap0 gapN : ℝ}
    (hκ_pos : 0 < κ) (hlam_pos : 0 < lam) (huOver_pos : 0 < uOver)
    (hS_pos_max : 0 < S_max) (hL_s_pos : 0 < L_s) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hδ : 0 < δ)
    (hρ_pos : 0 < ρ) (hC_strip_nn : 0 ≤ C_strip) (hεb_pos : 0 < ε_b)
    (hη₁_pos : 0 < η₁) (hη₂_pos : 0 < η₂)
    (hη₁_eq : η₁ = δ / (48 * (κ * L_s * t₂ * S_max ^ 2 + 1)))
    (hη₂_eq : η₂ = δ / (32 * (t₂ * S_max + 1)))
    (hρ_le1 : ρ ≤ δ / (16 * (κ * S_max ^ 2 * uOver + 1)))
    (hρ_le2 : ρ ≤ δ / (16 * (t₂ * (S_max ^ 2 * lam * uOver) + 1)))
    (hεb_le : ε_b ≤ δ / (16 * (κ * S_max ^ 2 * uOver + t₂ * C_strip + 1)))
    (hc_diff_sum : sum_c ≤ 2 * L_s * (t₂ - t₁))
    (hc0_gap : gap0 ≤ ε_b) (hcN_gap : gapN ≤ ε_b) :
    6 * κ * S_max ^ 2 * η₁ * sum_c ≤ δ / 4 ∧
      (2 * S_max ^ 2 * lam * uOver * ρ + C_strip * ε_b + 2 * S_max * η₂) * (t₂ - t₁) ≤ δ / 4 ∧
      κ * (2 * S_max ^ 2 * uOver * (ρ + gap0)) + κ * (2 * S_max ^ 2 * uOver * (ρ + gapN)) ≤
        δ / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hc_diff_sum
      (by positivity : 0 ≤ 6 * κ * S_max ^ 2 * η₁)
    have h2 : κ * L_s * (t₂ - t₁) * S_max ^ 2 ≤ κ * L_s * t₂ * S_max ^ 2 + 1 := by
      have hnn : 0 ≤ κ * L_s * S_max ^ 2 := by positivity
      linarith [(mul_le_mul_of_nonneg_left (sub_le_self t₂ ht₁.le) hnn).trans
        (le_add_of_nonneg_right zero_le_one)]
    have h3 : 12 * (κ * L_s * t₂ * S_max ^ 2 + 1) * η₁ = δ / 4 := by
      have hp : 0 < κ * L_s * t₂ * S_max ^ 2 + 1 := by positivity
      rw [hη₁_eq]; field_simp [hp.ne']; ring
    nlinarith only [h1, h2, h3, hη₁_pos]
  · have hc_r : 0 ≤ S_max ^ 2 * lam * uOver := by positivity
    have h_r1 : (2 * S_max ^ 2 * lam * uOver * ρ) * (t₂ - t₁) ≤ δ / 8 := by
      have hden : 0 < t₂ * (S_max ^ 2 * lam * uOver) + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (sub_le_self t₂ ht₁.le) hc_r
      have hm1 : (S_max ^ 2 * lam * uOver * ρ) * (t₂ - t₁) ≤
          (t₂ * (S_max ^ 2 * lam * uOver) + 1) * ρ := by
        nlinarith only [h1, hρ_pos]
      have heq : (t₂ * (S_max ^ 2 * lam * uOver) + 1) *
          (δ / (16 * (t₂ * (S_max ^ 2 * lam * uOver) + 1))) = δ / 16 := by
        rw [← div_div, mul_div_cancel₀ _ hden.ne']
      linarith only [hm1, heq, mul_le_mul_of_nonneg_left hρ_le2 hden.le, hδ]
    have h_e1 : C_strip * ε_b * (t₂ - t₁) ≤ δ / 16 := by
      have hk_nn : 0 ≤ κ * S_max ^ 2 * uOver := by positivity
      have hden : 0 < κ * S_max ^ 2 * uOver + t₂ * C_strip + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (sub_le_self t₂ ht₁.le) hC_strip_nn
      have hm1 : C_strip * ε_b * (t₂ - t₁) ≤ (κ * S_max ^ 2 * uOver + t₂ * C_strip + 1) * ε_b :=
        by nlinarith only [h1, hεb_pos, hk_nn]
      have heq : (κ * S_max ^ 2 * uOver + t₂ * C_strip + 1) *
          (δ / (16 * (κ * S_max ^ 2 * uOver + t₂ * C_strip + 1))) = δ / 16 := by
        field_simp [hden.ne']
      linarith only [hm1, heq, mul_le_mul_of_nonneg_left hεb_le hden.le]
    have h_η2 : (2 * S_max * η₂) * (t₂ - t₁) ≤ δ / 16 := by
      have hden : 0 < t₂ * S_max + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (sub_le_self t₂ ht₁.le) hS_pos_max.le
      have hm1 : (S_max * η₂) * (t₂ - t₁) ≤ (t₂ * S_max + 1) * η₂ := by
        nlinarith only [h1, hη₂_pos]
      have heq : (t₂ * S_max + 1) * η₂ = δ / 32 := by rw [hη₂_eq]; field_simp [hden.ne']
      linarith only [hm1, heq, hδ]
    have hsp_mul : (2 * S_max ^ 2 * lam * uOver * ρ + C_strip * ε_b + 2 * S_max * η₂) *
        (t₂ - t₁) = (2 * S_max ^ 2 * lam * uOver * ρ) * (t₂ - t₁) +
          C_strip * ε_b * (t₂ - t₁) + (2 * S_max * η₂) * (t₂ - t₁) := by ring
    linarith only [hsp_mul, h_r1, h_e1, h_η2]
  · have hk_nn : 0 ≤ κ * S_max ^ 2 * uOver := by positivity
    have hden1 : 0 < κ * S_max ^ 2 * uOver + 1 := by linarith only [hk_nn]
    have hk1 : κ * (2 * S_max ^ 2 * uOver * ρ) ≤ δ / 8 := by
      have heq : (κ * S_max ^ 2 * uOver + 1) * (δ / (16 * (κ * S_max ^ 2 * uOver + 1))) =
          δ / 16 := by field_simp [hden1.ne']
      have hmul := mul_le_mul_of_nonneg_left hρ_le1 hden1.le
      have h1 : κ * S_max ^ 2 * uOver * ρ ≤ (κ * S_max ^ 2 * uOver + 1) * ρ := by
        linarith only [hρ_pos]
      have h2 : κ * (2 * S_max ^ 2 * uOver * ρ) = 2 * (κ * S_max ^ 2 * uOver * ρ) := by ring
      linarith only [h1, h2, hmul, heq]
    have hden3 : 0 < κ * S_max ^ 2 * uOver + t₂ * C_strip + 1 := by positivity
    have hk2 : κ * (2 * S_max ^ 2 * uOver * ε_b) ≤ δ / 8 := by
      have heq : (κ * S_max ^ 2 * uOver + t₂ * C_strip + 1) *
          (δ / (16 * (κ * S_max ^ 2 * uOver + t₂ * C_strip + 1))) = δ / 16 := by
        field_simp [hden3.ne']
      have hmul := mul_le_mul_of_nonneg_left hεb_le hden3.le
      have h1 : κ * S_max ^ 2 * uOver * ε_b ≤
          (κ * S_max ^ 2 * uOver + t₂ * C_strip + 1) * ε_b := by
        nlinarith only [hεb_pos, mul_nonneg ht₂.le hC_strip_nn]
      have h2 : κ * (2 * S_max ^ 2 * uOver * ε_b) = 2 * (κ * S_max ^ 2 * uOver * ε_b) := by ring
      linarith only [h1, h2, hmul, heq]
    have hc0_le := mul_le_mul_of_nonneg_left hc0_gap
      (by positivity : 0 ≤ 2 * κ * S_max ^ 2 * uOver)
    have hcN_le := mul_le_mul_of_nonneg_left hcN_gap
      (by positivity : 0 ≤ 2 * κ * S_max ^ 2 * uOver)
    have hexpand : κ * (2 * S_max ^ 2 * uOver * (ρ + gap0)) +
        κ * (2 * S_max ^ 2 * uOver * (ρ + gapN)) =
        κ * (2 * S_max ^ 2 * uOver * ρ) + 2 * κ * S_max ^ 2 * uOver * gap0 +
          κ * (2 * S_max ^ 2 * uOver * ρ) + 2 * κ * S_max ^ 2 * uOver * gapN := by ring
    have hk2_eq : 2 * κ * S_max ^ 2 * uOver * ε_b = κ * (2 * S_max ^ 2 * uOver * ε_b) := by ring
    linarith only [hexpand, hk1, hk2, hk2_eq, hc0_le, hcN_le]

/-- Telescoping subinterval integral upper estimate for the radial moment
`G(τ) = ∫ r in ε..s(τ), r^2 u(r, τ)` of a classical 3D solution on `[t₁, t₂] ⊂ (0, ∞)`. -/
theorem scaledTumorVolume_subinterval_le_3D {P : AngiogenesisParams} {κ C_K S : ℝ}
    {u₀ : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hsol : IsClassical3DSolution P κ u₀ U s) (hCK_pos : 0 < C_K)
    (hs_ge : ∀ t ≥ 0, C_K ≤ s t - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)))
    (hs_deriv : ∀ t > 0, -S ≤ deriv s t)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ < t₂) :
    let u := extractedRadialProfile U
    let G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
    let β := outerGradientBoundBeta P κ C_K S (s 0) u₀
    let ω := Real.sqrt (P.lam + kappaIndepBarrierAlpha P (s 0) u₀)
    let Δ := P.uOver - P.equilDensity
    κ * (G t₂ - G t₁) - κ * P.uOver * (scaledTumorVolume P s t₂ - scaledTumorVolume P s t₁) ≤
      ∫ τ in t₁..t₂,
        (-P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ + s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ)
      := by
  intro u G β ω Δ
  have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
  have hs_gt : ∀ τ ≥ 0, P.ε < s τ := fun τ hτ ↦ by linarith [hs_ge τ hτ]
  obtain ⟨hbnds_all, _⟩ := radial_bounds_and_deriv_3D hsurv hinit hsol hCK_pos hs_ge
  have houter_all := outer_subbarrier_le_3D hsurv hsol hCK_pos hs_ge hu₀_inner hu₀_lip hs_deriv
  have hinner_all := inner_subbarrier_le_3D hsurv hsol hs_gt hu₀_gt
  have hu_right : ∀ τ ∈ Icc 0 t₂, ∀ r ∈ Icc P.ε (s τ),
      P.uOver - u r τ ≤ β * Δ * (s τ - r) := fun τ hτ r hr ↦ by
    have h1 := houter_all τ hτ.1 r hr
    have hexp : 1 - Real.exp (-β * (s τ - r)) ≤ β * (s τ - r) := by
      linarith [Real.add_one_le_exp (-β * (s τ - r))]
    have hmul := mul_le_mul_of_nonneg_left hexp hsurv.uOver_sub_equilDensity_pos.le
    dsimp only [Δ]; linarith
  have hu_left : ∀ τ ∈ Icc 0 t₂, ∀ r ∈ Icc P.ε (s τ),
      P.uUnder - u r τ ≤ ω * Δ * (r - P.ε) := fun τ hτ r hr ↦ by
    have h1 := hinner_all τ hτ.1 r hr
    rw [kappaIndepSubBarrier_def] at h1
    have hexp : 1 - Real.exp (-ω * (r - P.ε)) ≤ ω * (r - P.ε) := by
      linarith [Real.add_one_le_exp (-ω * (r - P.ε))]
    have hmul := mul_le_mul_of_nonneg_left hexp hsurv.uUnder_sub_equilDensity_pos.le
    have hle_ω : ω * (P.uUnder - P.equilDensity) * (r - P.ε) ≤ ω * Δ * (r - P.ε) := by
      have hω_nn : 0 ≤ ω := Real.sqrt_nonneg _
      have hΔ : P.uUnder - P.equilDensity ≤ Δ := by dsimp only [Δ]; linarith [hsurv.2.2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hω_nn) (sub_nonneg.mpr hr.1)
    dsimp only [ω, u] at hmul hle_ω ⊢; linarith
  obtain ⟨_, hu_cont, _, hu_bc, _, _, _, hu_fb⟩ :=
    extractedRadialProfile_properties hsol ht₂.le fun τ hτ ↦ hs_gt τ hτ.1
  have hs_cont : ContinuousOn s (Icc 0 t₂) :=
    hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
  have hds_cont : ContinuousOn (derivWithin s (Ici 0)) (Icc 0 t₂) :=
    (hsol.contDiffOn_s.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
      Icc_subset_Ici_self
  have hh_cont : ContinuousOn (scaledTumorVolume P s) (Icc 0 t₂) :=
    continuousOn_scaledTumorVolume P hs_cont
  have hG_fb : ∀ τ ∈ Icc 0 t₂,
      G τ = (1 / P.μ) * (s τ ^ 2 * derivWithin s (Ici 0) τ) +
        P.uTilde * scaledTumorVolume P s τ := fun τ hτ ↦ by
    have hst := hs_gt τ hτ.1
    have hcr : ContinuousOn (fun r ↦ r ^ 2 * u r τ) (Icc P.ε (s τ)) :=
      (continuous_pow 2).continuousOn.mul
        (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hτ, hr⟩)
    rw [← uIcc_of_le hst.le] at hcr
    have hint_rw : (∫ r in P.ε..(s τ), (u r τ - P.uTilde) * r ^ 2) =
        G τ - P.uTilde * scaledTumorVolume P s τ := by
      have hcongr : (∫ r in P.ε..(s τ), (u r τ - P.uTilde) * r ^ 2) =
          ∫ r in P.ε..(s τ), (r ^ 2 * u r τ - P.uTilde * r ^ 2) :=
        intervalIntegral.integral_congr fun r _ ↦ by ring
      have hc2 : IntervalIntegrable (fun r : ℝ ↦ P.uTilde * r ^ 2) volume P.ε (s τ) :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s τ)
      rw [hcongr, intervalIntegral.integral_sub hcr.intervalIntegrable hc2,
        intervalIntegral.integral_const_mul, integral_pow, scaledTumorVolume_def]
      dsimp only [G]; ring
    have hfb := hu_fb τ hτ; rw [hint_rw] at hfb
    field_simp [P.μ_pos.ne'] at hfb ⊢; linarith
  have hG_cont : ContinuousOn G (Icc 0 t₂) :=
    ((continuousOn_const.mul ((hs_cont.pow 2).mul hds_cont)).add
      (continuousOn_const.mul hh_cont)).congr fun τ hτ ↦ hG_fb τ hτ
  obtain ⟨B_s, hB_s⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  set S_max := max B_s (P.ε + C_K) + 1
  have hS_ge : ∀ τ ∈ Icc 0 t₂, s τ ≤ S_max := fun τ hτ ↦ by
    have h0 := (le_abs_self (s τ)).trans (Real.norm_eq_abs _ ▸ hB_s τ hτ)
    dsimp only [S_max]; linarith [le_max_left B_s (P.ε + C_K)]
  have hS_pos_max : 0 < S_max := by linarith [P.ε_pos, hCK_pos, le_max_right B_s (P.ε + C_K)]
  obtain ⟨B_ds, hB_ds⟩ := isCompact_Icc.exists_bound_of_continuousOn hds_cont
  set L_s := max B_ds 0 + 1
  have hL_s_pos : 0 < L_s := by linarith [le_max_right B_ds 0]
  have hs_lip : ∀ {τ₁ τ₂ : ℝ}, τ₁ ∈ Icc 0 t₂ → τ₂ ∈ Icc 0 t₂ →
      |s τ₂ - s τ₁| ≤ L_s * |τ₂ - τ₁| := by
    intro τ₁ τ₂ hτ₁ hτ₂
    wlog hle : τ₁ ≤ τ₂ generalizing τ₁ τ₂
    · have h := this hτ₂ hτ₁ (le_of_not_ge hle)
      rwa [abs_sub_comm (s τ₁) (s τ₂), abs_sub_comm τ₁ τ₂] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    have hdiff : DifferentiableOn ℝ s (Ioo τ₁ τ₂) :=
      (hsol.contDiffOn_s.differentiableOn one_ne_zero).mono fun _ hx ↦ hτ₁.1.trans hx.1.le
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope s hlt
      (hs_cont.mono (Icc_subset_Icc hτ₁.1 hτ₂.2)) hdiff
    have hds_eq : deriv s ξ = derivWithin s (Ici 0) ξ :=
      ((hsol.contDiffOn_s.differentiableOn one_ne_zero ξ
        (hτ₁.1.trans hξ.1.le)).differentiableAt
          (Ici_mem_nhds (hτ₁.1.trans_lt hξ.1))).hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Ici 0 ξ (hτ₁.1.trans hξ.1.le)) |>.symm
    have hbnd : |deriv s ξ| ≤ L_s := by
      rw [hds_eq]
      exact (Real.norm_eq_abs _ ▸ hB_ds ξ ⟨hτ₁.1.trans hξ.1.le, hξ.2.le.trans hτ₂.2⟩).trans
        (by linarith [le_max_left B_ds 0])
    have hslope := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
    rw [abs_of_nonneg (sub_nonneg.mpr hle), hslope, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact mul_le_mul_of_nonneg_right hbnd (sub_nonneg.mpr hle)
  have hD_compact : IsCompact {p : ℝ × ℝ | p.2 ∈ Icc 0 t₂ ∧ p.1 ∈ Icc P.ε (s p.2)} := by
    have hsub : {p : ℝ × ℝ | p.2 ∈ Icc 0 t₂ ∧ p.1 ∈ Icc P.ε (s p.2)} ⊆
        Icc P.ε S_max ×ˢ Icc 0 t₂ := fun p hp ↦ ⟨⟨hp.2.1, hp.2.2.trans (hS_ge p.2 hp.1)⟩, hp.1⟩
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
    have h3 : IsClosed {p : ℝ × ℝ | (p.2 ∈ Icc 0 t₂ ∧ P.ε ≤ p.1) ∧ p.1 ≤ s p.2} :=
      ((isClosed_Icc.preimage continuous_snd).isClosed_le continuousOn_const
        continuousOn_fst).isClosed_le continuousOn_fst
        (hs_cont.comp continuousOn_snd fun _ hp ↦ hp.1)
    convert h3 using 1; ext p; simp [and_assoc]
  have hβ_pos : 0 < β := outerGradientBoundBeta_pos P κ C_K S (s 0) u₀
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hD_compact.uniformContinuousOn_of_continuous hu_cont)
    (δ / (48 * (κ * L_s * t₂ * S_max ^ 2 + 1)))
    (by positivity [hsol.κ_pos, hL_s_pos, ht₂, hS_pos_max])
  set ρ := min (C_K / 8) (min (δ₁ / 4)
    (min (δ / (16 * (κ * S_max ^ 2 * P.uOver + 1)))
      (δ / (16 * (t₂ * (S_max ^ 2 * P.lam * P.uOver) + 1)))))
  have hρ_pos : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (lt_min
    (by positivity [hδ, hsol.κ_pos, hS_pos_max, P.uOver_pos])
    (by positivity [hδ, ht₂, hS_pos_max, P.lam_pos, P.uOver_pos])))
  have hρ_le_CK : 4 * ρ ≤ C_K := by have : ρ ≤ C_K / 8 := min_le_left _ _; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hD_compact.uniformContinuousOn_of_continuous hu_cont)
    (δ / (32 * (t₂ * S_max + 1))) (by positivity [ht₂, hS_pos_max])
  set C_strip := (3 * S_max ^ 2 / ρ) * β * Δ + S_max ^ 2 * P.lam * P.uOver
  have hC_strip_nn : 0 ≤ C_strip := by
    positivity [hS_pos_max, hρ_pos, hβ_pos, hsurv.uOver_sub_equilDensity_pos, P.lam_pos,
      P.uOver_pos]
  set ε_b := min (min (C_K / 16) (δ₁ / 4))
    (min (δ₂ / 4) (δ / (16 * (κ * S_max ^ 2 * P.uOver + t₂ * C_strip + 1))))
  have hεb_pos : 0 < ε_b := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith)
      (by positivity [hδ, hsol.κ_pos, hS_pos_max, P.uOver_pos, ht₂, hC_strip_nn]))
  obtain ⟨N, hN⟩ := exists_nat_gt (L_s * (t₂ - t₁) / ε_b)
  set M := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hΔθ_pos : 0 < (t₂ - t₁) / (M : ℝ) := div_pos (sub_pos.mpr ht₁₂) hM_pos
  have hosc : L_s * ((t₂ - t₁) / (M : ℝ)) ≤ ε_b := by
    have h1 : L_s * (t₂ - t₁) / ε_b < (M : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    rw [div_lt_iff₀ hεb_pos] at h1; rw [← mul_div_assoc, div_le_iff₀ hM_pos]; linarith
  let θ : ℕ → ℝ := fun i ↦ t₁ + (i : ℝ) * ((t₂ - t₁) / (M : ℝ))
  have hθ_0 : θ 0 = t₁ := by simp [θ]
  have hθ_M : θ M = t₂ := by dsimp only [θ]; field_simp [hM_pos.ne']; ring
  have hθ_lt : ∀ i : ℕ, θ i < θ (i + 1) := fun i ↦ by dsimp only [θ]; push_cast; linarith
  have hθ_mem : ∀ i ≤ M, θ i ∈ Icc t₁ t₂ := fun i hi ↦ by
    dsimp only [θ]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hΔθ_pos.le), ?_⟩
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i : ℝ) ≤ M) hΔθ_pos.le
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul; linarith
  have hb_exists : ∀ i : ℕ, i < M → ∃ τ ∈ Icc (θ i) (θ (i + 1)),
      IsMinOn s (Icc (θ i) (θ (i + 1))) τ := fun i hi ↦
    isCompact_Icc.exists_isMinOn ⟨θ i, left_mem_Icc.mpr (hθ_lt i).le⟩
      (hs_cont.mono (Icc_subset_Icc (ht₁.le.trans (hθ_mem i hi.le).1) (hθ_mem (i + 1) hi).2))
  let c : ℕ → ℝ := fun i ↦ if hi : i < M then s (hb_exists i hi).choose else s t₂
  have hc_le : ∀ i < M, ∀ τ ∈ Icc (θ i) (θ (i + 1)), c i ≤ s τ := fun i hi τ hτ ↦ by
    dsimp only [c]; split_ifs; exact (hb_exists i hi).choose_spec.2 hτ
  have hc_ge : ∀ i < M, P.ε + C_K ≤ c i := fun i hi ↦ by
    dsimp only [c]; split_ifs; have hm := (hb_exists i hi).choose_spec.1
    linarith [hs_ge _ (ht₁.le.trans ((hθ_mem i hi.le).1.trans hm.1))]
  have hc_le_S : ∀ i < M, c i ≤ S_max := fun i hi ↦
    (hc_le i hi (θ i) (left_mem_Icc.mpr (hθ_lt i).le)).trans
      (hS_ge (θ i) ⟨ht₁.le.trans (hθ_mem i hi.le).1, (hθ_mem i hi.le).2⟩)
  have hc_sub : ∀ i < M, ∀ τ ∈ Icc (θ i) (θ (i + 1)),
      s τ - c i ≤ L_s * ((t₂ - t₁) / (M : ℝ)) := fun i hi τ hτ ↦ by
    dsimp only [c]; split_ifs; set τm := (hb_exists i hi).choose
    have hm := (hb_exists i hi).choose_spec.1
    have hdiff := (le_abs_self (s τ - s τm)).trans (hs_lip
      ⟨ht₁.le.trans ((hθ_mem i hi.le).1.trans hm.1), hm.2.trans (hθ_mem (i + 1) hi).2⟩
      ⟨ht₁.le.trans ((hθ_mem i hi.le).1.trans hτ.1), hτ.2.trans (hθ_mem (i + 1) hi).2⟩)
    have habs : |τ - τm| ≤ (t₂ - t₁) / (M : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, hm.1, hm.2,
        show θ (i + 1) - θ i = (t₂ - t₁) / (M : ℝ) by dsimp only [θ]; push_cast; ring]
    exact hdiff.trans (mul_le_mul_of_nonneg_left habs hL_s_pos.le)
  have hc_diff_sum : ∑ i ∈ Finset.range N, |c (i + 1) - c i| ≤ 2 * L_s * (t₂ - t₁) := by
    have hstep : ∀ i < N, |c (i + 1) - c i| ≤ 2 * L_s * ((t₂ - t₁) / (M : ℝ)) := fun i hi ↦ by
      have h1 := hc_sub i (by omega) (θ (i + 1)) (right_mem_Icc.mpr (hθ_lt i).le)
      have h2 := hc_sub (i + 1) (by omega) (θ (i + 1)) (left_mem_Icc.mpr (hθ_lt (i + 1)).le)
      have h1_nn : 0 ≤ s (θ (i + 1)) - c i :=
        sub_nonneg.mpr (hc_le i (by omega) (θ (i + 1)) (right_mem_Icc.mpr (hθ_lt i).le))
      have h2_nn : 0 ≤ s (θ (i + 1)) - c (i + 1) :=
        sub_nonneg.mpr (hc_le (i + 1) (by omega) (θ (i + 1)) (left_mem_Icc.mpr (hθ_lt (i + 1)).le))
      rw [abs_le]; constructor <;> linarith
    have hsum := Finset.sum_le_sum fun i hi ↦ hstep i (Finset.mem_range.mp hi)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hle_M : (N : ℝ) * (2 * L_s * ((t₂ - t₁) / (M : ℝ))) ≤
        (M : ℝ) * (2 * L_s * ((t₂ - t₁) / (M : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (by positivity)
    have heq : (M : ℝ) * (2 * L_s * ((t₂ - t₁) / (M : ℝ))) = 2 * L_s * (t₂ - t₁) := by
      field_simp [hM_pos.ne']
    linarith
  set η₁ := δ / (48 * (κ * L_s * t₂ * S_max ^ 2 + 1))
  set η₂ := δ / (32 * (t₂ * S_max + 1))
  have hη₁_pos : 0 < η₁ := by positivity [hδ, hsol.κ_pos, hL_s_pos, ht₂, hS_pos_max]
  have hη₂_pos : 0 < η₂ := by positivity [hδ, ht₂, hS_pos_max]
  let slice : ℝ → ℝ → ℝ := fun c₀ τ ↦
    ∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τ - P.uOver)
  let odeInt : ℝ → ℝ := fun τ ↦
    -P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ + s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ
  set err_sp : ℝ :=
    2 * S_max ^ 2 * P.lam * P.uOver * ρ + C_strip * ε_b + 2 * S_max * η₂
  have hstep_i : ∀ i < M, κ * (slice (c i) (θ (i + 1)) - slice (c i) (θ i)) ≤
      (∫ τ in (θ i)..(θ (i + 1)), odeInt τ) + err_sp * (θ (i + 1) - θ i) := fun i hi ↦ by
    have hsub := subinterval_step_upper_3D hsurv hsol ht₂ hs_gt hh_cont hG_cont hS_ge
      hρ_pos hβ_pos hεb_pos ((min_le_right _ _).trans (min_le_left _ _))
      (fun τ hτ r hr ↦ (hbnds_all τ hτ.1 r hr).1) (fun τ hτ r hr ↦ (hbnds_all τ hτ.1 r hr).2)
      hu_right hu_left hδ₂ (ht₁.trans_le (hθ_mem i hi.le).1) (hθ_lt i) (hθ_mem (i + 1) hi).2
      (by linarith [hc_ge i hi, hρ_le_CK]) (hc_le i hi)
      (fun τ hτ ↦ (hc_sub i hi τ hτ).trans hosc)
    exact hsub
  have hjump_i : ∀ i < N, κ * (slice (c (i + 1)) (θ (i + 1)) - slice (c i) (θ (i + 1))) ≤
      6 * κ * S_max ^ 2 * η₁ * |c (i + 1) - c i| := fun i hi ↦ by
    set τ := θ (i + 1)
    have hτ_mem : τ ∈ Icc 0 t₂ :=
      ⟨ht₁.le.trans (hθ_mem (i + 1) (by omega)).1, (hθ_mem (i + 1) (by omega)).2⟩
    have hs1 : c i ≤ s τ := hc_le i (by omega) τ (right_mem_Icc.mpr (hθ_lt i).le)
    have hs2 : c (i + 1) ≤ s τ := hc_le (i + 1) (by omega) τ (left_mem_Icc.mpr (hθ_lt (i + 1)).le)
    have h_r : ContinuousOn (fun r ↦ u r τ - P.uOver) (Icc P.ε (max (c i) (c (i + 1)))) :=
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ (hr : _ ∈ Icc P.ε (max (c i) (c (i + 1)))) ↦
          ⟨hτ_mem, hr.1, hr.2.trans (max_le hs1 hs2)⟩)).sub continuousOn_const
    have h_osc : ∀ r ∈ Icc (min (c i) (c (i + 1)) - ρ) (max (c i) (c (i + 1))),
        |u r τ - P.uOver| ≤ η₁ := fun r hr ↦ by
      have hm_ge : P.ε + C_K ≤ min (c i) (c (i + 1)) :=
        le_min (hc_ge i (by omega)) (hc_ge _ (by omega))
      have hrm : r ∈ Icc P.ε (s τ) :=
        ⟨by linarith [hr.1, hm_ge, hρ_le_CK], hr.2.trans (max_le hs1 hs2)⟩
      have hs_r1 : s τ - c i ≤ ε_b :=
        (hc_sub i (by omega) τ (right_mem_Icc.mpr (hθ_lt i).le)).trans hosc
      have hs_r2 : s τ - c (i + 1) ≤ ε_b :=
        (hc_sub (i + 1) (by omega) τ (left_mem_Icc.mpr (hθ_lt (i + 1)).le)).trans hosc
      have hdist : dist (r, τ) (s τ, τ) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hrm.2), neg_sub]
        have h1 : ρ ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : ε_b ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
        rcases min_cases (c i) (c (i + 1)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith [hr.1, hm, hδ₁_pos]
      have hd := hδ₁ (r, τ) ⟨hτ_mem, hrm⟩ (s τ, τ) ⟨hτ_mem, (hs_gt τ hτ_mem.1).le, le_rfl⟩ hdist
      rw [Real.dist_eq, (hu_bc τ hτ_mem).2] at hd; exact hd.le
    have hsb := cutProfile_slice_sub_le P.ε_pos.le hρ_pos
      (by linarith [hc_ge i (by omega), hρ_le_CK])
      (by linarith [hc_ge (i + 1) (by omega), hρ_le_CK]) (hc_le_S i (by omega))
      (hc_le_S (i + 1) (by omega)) hη₁_pos.le h_r h_osc
    have hmul := mul_le_mul_of_nonneg_left (le_of_abs_le hsb) hsol.κ_pos.le
    dsimp only [slice]; linarith
  have hi_ode_all : IntervalIntegrable odeInt volume t₁ t₂ := by
    have hc : ContinuousOn odeInt (Icc t₁ t₂) :=
      ((((continuousOn_const.mul hG_cont).add (continuousOn_const.mul hh_cont)).add
        (((hs_cont.pow 2).mul continuousOn_const).mul continuousOn_const)).add
          continuousOn_const).mono fun _ hτ ↦ ⟨ht₁.le.trans hτ.1, hτ.2⟩
    rw [← uIcc_of_le ht₁₂.le] at hc; exact hc.intervalIntegrable
  have htele : ∀ K ≤ N, κ * (slice (c K) (θ (K + 1)) - slice (c 0) t₁) ≤
      (∫ τ in t₁..(θ (K + 1)), odeInt τ) +
        (6 * κ * S_max ^ 2 * η₁) * (∑ i ∈ Finset.range K, |c (i + 1) - c i|) +
        err_sp * (θ (K + 1) - t₁) := by
    intro K hK; induction K with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, ← hθ_0]
              exact hstep_i 0 (Nat.zero_lt_succ N)
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hK)
      have hst := hstep_i (k + 1) (by omega)
      have hj := hjump_i k (by omega)
      have hi_a : IntervalIntegrable odeInt volume t₁ (θ (k + 1)) :=
        hi_ode_all.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht₁₂.le ▸
          ⟨(hθ_mem (k + 1) (by omega)).1, (hθ_mem (k + 1) (by omega)).2⟩))
      have hi_b : IntervalIntegrable odeInt volume (θ (k + 1)) (θ (k + 2)) :=
        (hi_ode_all.mono_set (uIcc_subset_uIcc_right (uIcc_of_le ht₁₂.le ▸
          ⟨(hθ_mem (k + 1) (by omega)).1, (hθ_mem (k + 1) (by omega)).2⟩))).mono_set
          (uIcc_subset_uIcc_left (uIcc_of_le (hθ_mem (k + 1) (by omega)).2 ▸
            ⟨(hθ_lt (k + 1)).le, (hθ_mem (k + 2) (by omega)).2⟩))
      have hsp := intervalIntegral.integral_add_adjacent_intervals hi_a hi_b
      rw [Finset.sum_range_succ, mul_add]; linarith
  have hteleN := htele N le_rfl
  rw [show N + 1 = M from rfl, hθ_M] at hteleN
  have h_end_est : ∀ {τ c₀ : ℝ}, τ ∈ Icc 0 t₂ → P.ε + 2 * ρ ≤ c₀ → c₀ ≤ s τ →
      |slice c₀ τ - (∫ r in P.ε..(s τ), r ^ 2 * (u r τ - P.uOver))| ≤
        2 * S_max ^ 2 * P.uOver * (ρ + (s τ - c₀)) := fun {τ c₀} hτ hac₀ hc₀s ↦
    cutProfile_endpoint_tail_est hρ_pos hac₀ hc₀s (hS_ge τ hτ)
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hτ, hr⟩)
      (fun r hr ↦ hbnds_all τ hτ.1 r hr |>.1) (fun r hr ↦ hbnds_all τ hτ.1 r hr |>.2)
  have h_end_0 := h_end_est ⟨ht₁.le, ht₁₂.le⟩ (by linarith [hc_ge 0 (Nat.zero_lt_succ N)])
    (hc_le 0 (Nat.zero_lt_succ N) t₁ (by rw [← hθ_0]; exact left_mem_Icc.mpr (hθ_lt 0).le))
  have h_end_t := h_end_est ⟨ht₂.le, le_rfl⟩ (by linarith [hc_ge N (Nat.lt_succ_self N)])
    (hc_le N (Nat.lt_succ_self N) t₂
      (by rw [← hθ_M, show M = N + 1 from rfl]; exact right_mem_Icc.mpr (hθ_lt N).le))
  have hc0_gap : s t₁ - c 0 ≤ ε_b :=
    (hc_sub 0 (Nat.zero_lt_succ N) t₁ (by rw [← hθ_0]; exact left_mem_Icc.mpr (hθ_lt 0).le)).trans
      hosc
  have hcN_gap : s t₂ - c N ≤ ε_b :=
    (hc_sub N (Nat.lt_succ_self N) t₂
      (by rw [← hθ_M, show M = N + 1 from rfl]; exact right_mem_Icc.mpr (hθ_lt N).le)).trans hosc
  have h_G_id : ∀ τ ∈ Icc 0 t₂, (∫ r in P.ε..(s τ), r ^ 2 * (u r τ - P.uOver)) =
      G τ - P.uOver * scaledTumorVolume P s τ := fun τ hτ ↦ by
    have hst := hs_gt τ hτ.1
    have hc : ContinuousOn (fun r ↦ r ^ 2 * u r τ) (uIcc P.ε (s τ)) :=
      uIcc_of_le hst.le ▸ (continuous_pow 2).continuousOn.mul
        (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hτ, hr⟩)
    have hc2 : IntervalIntegrable (fun r : ℝ ↦ P.uOver * r ^ 2) volume P.ε (s τ) :=
      ((continuous_pow 2).const_mul P.uOver).intervalIntegrable P.ε (s τ)
    rw [show (∫ r in P.ε..(s τ), r ^ 2 * (u r τ - P.uOver)) =
        ∫ r in P.ε..(s τ), (r ^ 2 * u r τ - P.uOver * r ^ 2) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
      intervalIntegral.integral_sub hc.intervalIntegrable hc2,
      intervalIntegral.integral_const_mul, integral_pow, scaledTumorVolume_def]
    dsimp only [G]; ring
  obtain ⟨h_err1, h_err2, h_err3⟩ := scaledTumorVolume_subinterval_err_bounds
    hsol.κ_pos P.lam_pos P.uOver_pos hS_pos_max hL_s_pos ht₁ ht₂ hδ hρ_pos hC_strip_nn hεb_pos
    hη₁_pos hη₂_pos rfl rfl
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans (min_le_right _ _)) hc_diff_sum hc0_gap hcN_gap
  rw [h_G_id t₁ ⟨ht₁.le, ht₁₂.le⟩] at h_end_0
  rw [h_G_id t₂ ⟨ht₂.le, le_rfl⟩] at h_end_t
  dsimp only [slice] at hteleN
  rw [abs_le] at h_end_0 h_end_t
  have hk_t := mul_le_mul_of_nonneg_left h_end_t.1 hsol.κ_pos.le
  have hk_0 := mul_le_mul_of_nonneg_left h_end_0.2 hsol.κ_pos.le
  have hcomb : κ * (G t₂ - G t₁) -
      κ * P.uOver * (scaledTumorVolume P s t₂ - scaledTumorVolume P s t₁) ≤
      κ * ((∫ r in P.ε..(c N), cutProfile P.ε ρ (c N) r * (u r t₂ - P.uOver)) -
          ∫ r in P.ε..(c 0), cutProfile P.ε ρ (c 0) r * (u r t₁ - P.uOver)) +
        κ * (2 * S_max ^ 2 * P.uOver * (ρ + (s t₁ - c 0))) +
        κ * (2 * S_max ^ 2 * P.uOver * (ρ + (s t₂ - c N))) := by
    have hrew : κ * (G t₂ - G t₁) -
        κ * P.uOver * (scaledTumorVolume P s t₂ - scaledTumorVolume P s t₁) -
        κ * ((∫ r in P.ε..(c N), cutProfile P.ε ρ (c N) r * (u r t₂ - P.uOver)) -
          ∫ r in P.ε..(c 0), cutProfile P.ε ρ (c 0) r * (u r t₁ - P.uOver)) =
        κ * ((∫ r in P.ε..(c 0), cutProfile P.ε ρ (c 0) r * (u r t₁ - P.uOver)) -
            (G t₁ - P.uOver * scaledTumorVolume P s t₁)) -
          κ * ((∫ r in P.ε..(c N), cutProfile P.ε ρ (c N) r * (u r t₂ - P.uOver)) -
            (G t₂ - P.uOver * scaledTumorVolume P s t₂)) := by
      ring
    linarith only [hrew, hk_t, hk_0]
  dsimp only [odeInt, err_sp] at hteleN
  linarith only [hcomb, hteleN, h_err1, h_err2, h_err3]

end Papers.arxiv_2607_05610
