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
public import Mathlib.Data.EReal.Basic
import Papers.arxiv_2607_05610.ThreeDimDichotomySubinterval

/-!
# Three-Dimensional Subcritical Boundary Velocity and Radius Dichotomy

Lifts the subcritical dichotomy between unbounded negative boundary velocities
`\inf_{t > 0} \dot s(t) = -\infty` and uniform outer-radius boundedness `\sup_{t > 0} s(t) \le C`
to classical three-dimensional solutions `IsClassical3DSolution` on `EuclideanSpace ℝ (Fin 3)` via
the `C^{1,1}` boundary-cutoff spatial test profile `cutProfile` and weak parabolic integration by
parts.

## Main declarations

* `Papers.arxiv_2607_05610.theorem_1_3_of_lower_bound_3D`: three-dimensional lift of the
  subcritical dichotomy under an explicit uniform shell-thickness lower bound
  `s(t) - \varepsilon \ge C_K > 0`.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`, lines 538–561)** & **Section 5 (`lines
  1860–2254`)**: Theorem `\label{main3}` (Theorem 1.3) combined with rotational symmetry reduction
  `line 334` of classical three-dimensional solutions `\label{mainfinal1}`.

## Formalization Notes

None (inherits the unconditional subcritical dichotomy proof on `[\varepsilon, s(t)]` using the
steepened sub-barrier exponent `\sqrt{\lambda + \alpha_0}`; see
`Papers/arxiv_2607_05610/README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_05610

private theorem iInf_deriv_eq_bot_iff_3D (s : ℝ → ℝ) :
    (⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥ ↔ ∀ S > 0, ∃ t > 0, deriv s t < -S := by
  constructor
  · intro hbot S hS; by_contra hall; push Not at hall
    have hle : ((-S : ℝ) : EReal) ≤ ⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal) :=
      le_iInf₂ fun t ht ↦ EReal.coe_le_coe_iff.mpr (hall t ht)
    rw [hbot, le_bot_iff] at hle; exact EReal.coe_ne_bot (-S) hle
  · intro hunb; generalize hz : (⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = z
    induction z using EReal.rec with
    | bot => rfl
    | coe x =>
      exfalso; set S := max (-x) 1
      obtain ⟨t, ht_pos, ht_lt⟩ := hunb S (zero_lt_one.trans_le (le_max_right _ _))
      have hx_le : x ≤ deriv s t := EReal.coe_le_coe_iff.mp (hz ▸ iInf₂_le
        (f := fun τ (_ : τ ∈ Ioi (0 : ℝ)) ↦ ((deriv s τ : ℝ) : EReal)) t ht_pos)
      linarith [le_max_left (-x) 1]
    | top =>
      exfalso
      exact EReal.coe_ne_top (deriv s 1) (top_le_iff.mp (hz ▸ iInf₂_le
        (f := fun τ (_ : τ ∈ Ioi (0 : ℝ)) ↦ ((deriv s τ : ℝ) : EReal)) 1 zero_lt_one))

private theorem exists_crossing_interval_3D {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Ici 0))
    (hh_diff : ∀ t > 0, DifferentiableAt ℝ h t) {M T_big : ℝ}
    (h0_lt_M : h 0 < M) (hM_lt_M2 : M < M ^ 2) (hT_pos : 0 < T_big) (hT_gt : M ^ 2 < h T_big) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ h t₁ = M ∧ h t₂ = M ^ 2 ∧
      (∀ τ ∈ Icc t₁ t₂, M ≤ h τ) ∧ 0 ≤ deriv h t₂ := by
  let Z₂ : Set ℝ := {t | 0 ≤ t ∧ M ^ 2 ≤ h t}
  have hZ₂_closed : IsClosed Z₂ := isClosed_Ici.isClosed_le continuousOn_const hh_cont
  have hZ₂_bdd : BddBelow Z₂ := ⟨0, fun _ ht ↦ ht.1⟩
  set t₂ := sInf Z₂
  have ht₂_mem : t₂ ∈ Z₂ := hZ₂_closed.csInf_mem ⟨T_big, hT_pos.le, hT_gt.le⟩ hZ₂_bdd
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_mem.1 fun h0 ↦ by
    have hm := ht₂_mem.2; rw [← h0] at hm; linarith
  have hbefore_t₂ : ∀ τ ∈ Ico 0 t₂, h τ < M ^ 2 := fun τ hτ ↦ by
    by_contra hge; push Not at hge; linarith [csInf_le hZ₂_bdd ⟨hτ.1, hge⟩, hτ.2]
  have hlim_t₂ : Tendsto h (𝓝[<] t₂) (𝓝 (h t₂)) :=
    (hh_cont t₂ ht₂_mem.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ using hτ.1.le))
  have ht₂_eq : h t₂ = M ^ 2 := le_antisymm (le_of_tendsto hlim_t₂ (by
    filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ using (hbefore_t₂ τ ⟨hτ.1.le, hτ.2⟩).le))
    ht₂_mem.2
  have hderiv_t₂ : 0 ≤ deriv h t₂ := by
    have hsl : Tendsto (slope h t₂) (𝓝[<] t₂) (𝓝 (deriv h t₂)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hh_diff t₂ ht₂_pos).hasDerivAt).mono_left
        (nhdsWithin_mono t₂ fun τ hτ ↦ ne_of_lt hτ)
    refine ge_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ
    rw [slope_def_field, ht₂_eq]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hbefore_t₂ τ ⟨hτ.1.le, hτ.2⟩).le)
      (sub_nonpos.mpr hτ.2.le)
  let Z₁ : Set ℝ := {t | t ∈ Icc 0 t₂ ∧ h t ≤ M}
  have hZ₁_closed : IsClosed Z₁ :=
    isClosed_Icc.isClosed_le (hh_cont.mono Icc_subset_Ici_self) continuousOn_const
  have hZ₁_bdd : BddAbove Z₁ := ⟨t₂, fun _ ht ↦ ht.1.2⟩
  set t₁ := sSup Z₁
  have ht₁_mem : t₁ ∈ Z₁ := hZ₁_closed.csSup_mem ⟨0, ⟨le_rfl, ht₂_pos.le⟩, h0_lt_M.le⟩ hZ₁_bdd
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
    have hm := ht₁_mem.2; rw [heq, ht₂_eq] at hm; linarith
  have hafter_t₁ : ∀ τ ∈ Ioc t₁ t₂, M < h τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle
    linarith [le_csSup hZ₁_bdd ⟨⟨ht₁_mem.1.1.trans hτ.1.le, hτ.2⟩, hle⟩, hτ.1]
  have hlim_t₁ : Tendsto h (𝓝[>] t₁) (𝓝 (h t₁)) :=
    (hh_cont t₁ ht₁_mem.1.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT ht₁_lt_t₂] with τ hτ using ht₁_mem.1.1.trans hτ.1.le))
  have ht₁_eq : h t₁ = M := le_antisymm ht₁_mem.2 (ge_of_tendsto hlim_t₁ (by
    filter_upwards [Ioo_mem_nhdsGT ht₁_lt_t₂] with τ hτ using (hafter_t₁ τ ⟨hτ.1, hτ.2.le⟩).le))
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by rw [← h0] at ht₁_eq; linarith
  exact ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, ht₁_eq, ht₂_eq,
    fun τ hτ ↦ (eq_or_lt_of_le hτ.1).elim (fun h ↦ h ▸ ht₁_eq.ge)
      (fun h ↦ (hafter_t₁ τ ⟨h, hτ.2⟩).le),
    hderiv_t₂⟩

private theorem sq_mul_sub_lt_cube_sub_3D {ε r : ℝ} (hε : 0 < ε) (hr : ε < r) :
    r ^ 2 * (r - ε) < r ^ 3 - ε ^ 3 ∧ ε ^ 2 * (r - ε) < r ^ 3 - ε ^ 3 := by
  have hr_pos : 0 < r := hε.trans hr
  have hsub : 0 < r - ε := sub_pos.mpr hr
  have h1 : r ^ 3 - ε ^ 3 - r ^ 2 * (r - ε) = ε * (r - ε) * (r + ε) := by ring
  have h2 : r ^ 3 - ε ^ 3 - ε ^ 2 * (r - ε) = r * (r - ε) * (r + ε) := by ring
  have hpos1 : 0 < ε * (r - ε) * (r + ε) := mul_pos (mul_pos hε hsub) (add_pos hr_pos hε)
  have hpos2 : 0 < r * (r - ε) * (r + ε) := mul_pos (mul_pos hr_pos hsub) (add_pos hr_pos hε)
  exact ⟨by linarith only [h1, hpos1], by linarith only [h2, hpos2]⟩

/-- Three-dimensional lift of the subcritical dichotomy between unbounded negative radial
boundary velocity `\inf_{t > 0} \dot s(t) = -\infty` and uniform outer-radius boundedness
`\sup_{t > 0} s(t) \le C` assuming an explicit uniform shell-thickness lower bound
`s(t) - \varepsilon \ge C_K > 0`. -/
theorem theorem_1_3_of_lower_bound_3D {P : AngiogenesisParams} {K : Set ℝ} {κ C_K : ℝ}
    {u₀ : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))))
    (hκ_mem : κ ∈ K) (hCK_pos : 0 < C_K) (hs_ge : ∀ t ≥ 0, C_K ≤ s t - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)))
    (hsol : IsClassical3DSolution P κ u₀ U s) :
    Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C) := by
  obtain ⟨κMax, hκMax_mem, hκMax_max⟩ := hK_compact.exists_isMaxOn ⟨κ, hκ_mem⟩ continuousOn_id
  have hκ_lt_crit : κ < P.lam / (P.μ * (P.uOver - P.uTilde)) :=
    (hκMax_max hκ_mem).trans_lt (hK_sub hκMax_mem).2
  have hκ_subcrit : κ * (P.uOver - P.uTilde) - P.lam / P.μ < 0 := by
    have h1 := (lt_div_iff₀ (mul_pos P.μ_pos hsurv.uOver_sub_uTilde_pos)).mp hκ_lt_crit
    have h2 := (lt_div_iff₀ P.μ_pos).mpr (by linarith : κ * (P.uOver - P.uTilde) * P.μ < P.lam)
    linarith
  obtain ⟨_, hrad_deriv⟩ := radial_bounds_and_deriv_3D hsurv hinit hsol hCK_pos hs_ge
  have hs_gt_all : ∀ τ ≥ 0, P.ε < s τ := fun τ hτ ↦ by linarith [hs_ge τ hτ]
  have hnot_both : ¬ (((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥) ∧
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C)) := by
    rintro ⟨hbot, C, _, hC_le, _, _⟩
    set S := max (P.μ * (P.uTilde - P.equilDensity) * |C - P.ε|) 1
    obtain ⟨t, ht_pos, ht_lt⟩ :=
      (iInf_deriv_eq_bot_iff_3D s).mp hbot S (zero_lt_one.trans_le (le_max_right _ _))
    have hlo := (hrad_deriv t ht_pos).1
    have hst_le : s t - P.ε ≤ |C - P.ε| :=
      (sub_le_sub_right (hC_le t ht_pos) P.ε).trans (le_abs_self _)
    have hprod_le : P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ S :=
      (mul_le_mul_of_nonneg_left hst_le
        (mul_pos P.μ_pos hsurv.uTilde_sub_equilDensity_pos).le).trans (le_max_left _ _)
    linarith
  have hbounded_of_not_bot :
      ¬ ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥) →
        ∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C := by
    intro hnot_bot
    rw [iInf_deriv_eq_bot_iff_3D] at hnot_bot; push Not at hnot_bot
    obtain ⟨S, _, hs_deriv⟩ := hnot_bot
    have hu₀_gt := equilDensity_lt_u₀_of_outerLayer_lip_3D hsurv hsol hCK_pos (hs_ge 0 le_rfl)
      hu₀_inner hu₀_lip
    let β := outerGradientBoundBeta P κ C_K S (s 0) u₀
    let ω := Real.sqrt (P.lam + kappaIndepBarrierAlpha P (s 0) u₀)
    let M_bar := dichotomyThresholdM P κ β ω
    let h := scaledTumorVolume P s
    by_contra hunb
    have hall_unb : ∀ C > 0, ∃ T > 0, C < s T := by
      intro C hC_pos; by_contra hle; push Not at hle
      refine hunb ⟨C, hC_pos, hle, ⟨C, ?_⟩, csSup_le ⟨s 1, 1, zero_lt_one, rfl⟩ ?_⟩ <;>
        (rintro _ ⟨t, ht, rfl⟩; exact hle t ht)
    let M : ℝ := max (max M_bar (h 0)) 1 + 1
    have hM_gt_bar : M_bar < M :=
      lt_add_of_le_of_pos (le_max_of_le_left (le_max_left _ _)) zero_lt_one
    have hh0_lt_M : h 0 < M :=
      lt_add_of_le_of_pos (le_max_of_le_left (le_max_right _ _)) zero_lt_one
    have h1_lt_M : 1 < M := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
    have hM_pos : 0 < M := zero_lt_one.trans h1_lt_M
    have hM_lt_M2 : M < M ^ 2 := by nlinarith only [h1_lt_M]
    obtain ⟨T_big, hT_pos, hT_gt_R⟩ :=
      hall_unb (max (3 * M ^ 2 + P.ε ^ 3) 1) (zero_lt_one.trans_le (le_max_right _ _))
    have hT_gt_M2 : M ^ 2 < h T_big := by
      have hsT_gt_1 : 1 < s T_big := (le_max_right _ _).trans_lt hT_gt_R
      have hsT_gt_lin : 3 * M ^ 2 + P.ε ^ 3 < s T_big := (le_max_left _ _).trans_lt hT_gt_R
      have hsT_cube : s T_big < s T_big ^ 3 := by nlinarith only [hsT_gt_1, sq_nonneg (s T_big - 1)]
      change M ^ 2 < scaledTumorVolume P s T_big
      rw [scaledTumorVolume_def]; linarith only [hsT_gt_lin, hsT_cube]
    have hh_cont : ContinuousOn h (Ici 0) :=
      continuousOn_scaledTumorVolume P hsol.contDiffOn_s.continuousOn
    have hh_diff : ∀ t > 0, DifferentiableAt ℝ h t := fun t ht ↦
      (hasDerivAt_scaledTumorVolume P ((hsol.contDiffOn_s.differentiableOn one_ne_zero t
        ht.le).differentiableAt (Ici_mem_nhds ht))).differentiableAt
    obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, ht₁_eq, ht₂_eq, hM_le_on, hderiv_t₂⟩ :=
      exists_crossing_interval_3D hh_cont hh_diff hh0_lt_M hM_lt_M2 hT_pos hT_gt_M2
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁_lt_t₂
    have hsub := scaledTumorVolume_subinterval_le_3D hsurv hinit hsol hCK_pos hs_ge hu₀_inner
      hu₀_lip hs_deriv hu₀_gt ht₁_pos ht₁_lt_t₂
    set u := extractedRadialProfile U
    set G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
    set Δ := P.uOver - P.equilDensity
    obtain ⟨_, hu_cont, _, _, _, _, _, hu_fb⟩ :=
      extractedRadialProfile_properties hsol ht₂_pos.le fun τ hτ ↦ hs_gt_all τ hτ.1
    have hs_cont : ContinuousOn s (Icc 0 t₂) :=
      hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
    have hds_cont : ContinuousOn (derivWithin s (Ici 0)) (Icc 0 t₂) :=
      (hsol.contDiffOn_s.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
        Icc_subset_Ici_self
    have hh_cont_02 : ContinuousOn h (Icc 0 t₂) := hh_cont.mono Icc_subset_Ici_self
    have hG_fb : ∀ τ ∈ Icc 0 t₂,
        G τ = (1 / P.μ) * (s τ ^ 2 * derivWithin s (Ici 0) τ) + P.uTilde * h τ := fun τ hτ ↦ by
      have hst := hs_gt_all τ hτ.1
      have hcr : ContinuousOn (fun r ↦ r ^ 2 * u r τ) (Icc P.ε (s τ)) :=
        (continuous_pow 2).continuousOn.mul
          (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hτ, hr⟩)
      rw [← uIcc_of_le hst.le] at hcr
      have hint_rw : (∫ r in P.ε..(s τ), (u r τ - P.uTilde) * r ^ 2) = G τ - P.uTilde * h τ := by
        have hcongr : (∫ r in P.ε..(s τ), (u r τ - P.uTilde) * r ^ 2) =
            ∫ r in P.ε..(s τ), (r ^ 2 * u r τ - P.uTilde * r ^ 2) :=
          intervalIntegral.integral_congr fun r _ ↦ by ring
        have hc2 : IntervalIntegrable (fun r : ℝ ↦ P.uTilde * r ^ 2) volume P.ε (s τ) :=
          (continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s τ)
        rw [hcongr, intervalIntegral.integral_sub hcr.intervalIntegrable hc2,
          intervalIntegral.integral_const_mul, integral_pow]
        dsimp only [G, h]
        rw [scaledTumorVolume_def]
        simp only [Nat.reduceAdd, Nat.cast_ofNat]
        ring
      have hfb := hu_fb τ hτ; rw [hint_rw] at hfb
      field_simp [P.μ_pos.ne'] at hfb ⊢; linarith
    have hG_cont : ContinuousOn G (Icc 0 t₂) :=
      ((continuousOn_const.mul ((hs_cont.pow 2).mul hds_cont)).add
        (continuousOn_const.mul hh_cont_02)).congr fun τ hτ ↦ hG_fb τ hτ
    have hs2ds_cont : ContinuousOn (fun τ ↦ s τ ^ 2 * derivWithin s (Ici 0) τ) (Icc t₁ t₂) :=
      ((hs_cont.pow 2).mul hds_cont).mono (Icc_subset_Icc_left ht₁_pos.le)
    rw [← uIcc_of_le ht₁_lt_t₂.le] at hs2ds_cont
    have hi_s2ds := hs2ds_cont.intervalIntegrable (μ := volume)
    have hint_s2ds : (∫ τ in t₁..t₂, s τ ^ 2 * derivWithin s (Ici 0) τ) = h t₂ - h t₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁_lt_t₂.le
        (hh_cont_02.mono (Icc_subset_Icc_left ht₁_pos.le))
        (fun τ hτ ↦ by
          have hτ0 : 0 < τ := ht₁_pos.trans hτ.1
          have hsd := (hsol.contDiffOn_s.differentiableOn one_ne_zero τ hτ0.le).differentiableAt
            (Ici_mem_nhds hτ0)
          rw [hsd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 τ hτ0.le)]
          exact hasDerivAt_scaledTumorVolume P hsd) hi_s2ds
    have hi_h12 : IntervalIntegrable h volume t₁ t₂ :=
      (uIcc_of_le ht₁_lt_t₂.le ▸
        hh_cont_02.mono (Icc_subset_Icc_left ht₁_pos.le)).intervalIntegrable
    have hi_G12 : IntervalIntegrable G volume t₁ t₂ :=
      (uIcc_of_le ht₁_lt_t₂.le ▸
        hG_cont.mono (Icc_subset_Icc_left ht₁_pos.le)).intervalIntegrable
    have hi_s212 : IntervalIntegrable (fun τ ↦ s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) volume t₁ t₂ :=
      (uIcc_of_le ht₁_lt_t₂.le ▸
        ((((hs_cont.pow 2).mul continuousOn_const).mul continuousOn_const).add
          continuousOn_const).mono (Icc_subset_Icc_left ht₁_pos.le)).intervalIntegrable
    have hint_G :
        (∫ τ in t₁..t₂, G τ) = (1 / P.μ) * (h t₂ - h t₁) + P.uTilde * ∫ τ in t₁..t₂, h τ := by
      have hcongr : (∫ τ in t₁..t₂, G τ) = ∫ τ in t₁..t₂,
          ((1 / P.μ) * (s τ ^ 2 * derivWithin s (Ici 0) τ) + P.uTilde * h τ) :=
        intervalIntegral.integral_congr fun τ hτ ↦
          hG_fb τ (Icc_subset_Icc_left ht₁_pos.le (uIcc_of_le ht₁_lt_t₂.le ▸ hτ))
      rw [hcongr, intervalIntegral.integral_add (hi_s2ds.const_mul (1 / P.μ))
          (hi_h12.const_mul P.uTilde), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hint_s2ds]
    have hsplit_rhs : (∫ τ in t₁..t₂,
        (-P.lam * G τ + P.Γ * P.uB * h τ + s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ)) =
        -P.lam * (∫ τ in t₁..t₂, G τ) + P.Γ * P.uB * (∫ τ in t₁..t₂, h τ) +
          ∫ τ in t₁..t₂, (s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) := by
      have hcongr : (∫ τ in t₁..t₂,
          (-P.lam * G τ + P.Γ * P.uB * h τ + s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ)) =
          ∫ τ in t₁..t₂, ((-P.lam * G τ + P.Γ * P.uB * h τ) +
            (s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_add ((hi_G12.const_mul (-P.lam)).add
          (hi_h12.const_mul (P.Γ * P.uB))) hi_s212,
        intervalIntegral.integral_add (hi_G12.const_mul (-P.lam)) (hi_h12.const_mul (P.Γ * P.uB)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hsd1 := (hsol.contDiffOn_s.differentiableOn one_ne_zero t₁ ht₁_pos.le).differentiableAt
      (Ici_mem_nhds ht₁_pos)
    have hsd2 := (hsol.contDiffOn_s.differentiableOn one_ne_zero t₂ ht₂_pos.le).differentiableAt
      (Ici_mem_nhds ht₂_pos)
    have hGt1 : G t₁ = (1 / P.μ) * deriv h t₁ + P.uTilde * h t₁ := by
      rw [hG_fb t₁ ⟨ht₁_pos.le, ht₁_lt_t₂.le⟩,
        hsd1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t₁ ht₁_pos.le),
        deriv_scaledTumorVolume P hsd1]
    have hGt2 : G t₂ = (1 / P.μ) * deriv h t₂ + P.uTilde * h t₂ := by
      rw [hG_fb t₂ ⟨ht₂_pos.le, le_rfl⟩,
        hsd2.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t₂ ht₂_pos.le),
        deriv_scaledTumorVolume P hsd2]
    have hlam_gap : 0 < P.lam * P.uTilde - P.Γ * P.uB := by
      have hlam_eq : P.lam * P.equilDensity = P.Γ * P.uB := by
        rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
      nlinarith [P.lam_pos, hsurv.uTilde_sub_equilDensity_pos]
    have hβ_pos : 0 < β := outerGradientBoundBeta_pos P κ C_K S (s 0) u₀
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr
      (by linarith [P.lam_pos, one_le_kappaIndepBarrierAlpha P (s 0) u₀])
    let gap : ℝ → ℝ := fun τ ↦
      (P.lam * P.uTilde - P.Γ * P.uB) * h τ - (s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ)
    have hpointwise_pos : ∀ τ ∈ Icc t₁ t₂, 0 < gap τ := fun τ hτ ↦ by
      have hsτ : P.ε < s τ := hs_gt_all τ (ht₁_pos.le.trans hτ.1)
      have hsτ_pos : 0 < s τ := P.ε_pos.trans hsτ
      let D : ℝ := 3 * (β + ω) * Δ / (P.lam * P.uTilde - P.Γ * P.uB)
      have hD_pos : 0 < D := div_pos
        (mul_pos (mul_pos (by norm_num) (add_pos hβ_pos hω_pos)) hsurv.uOver_sub_equilDensity_pos)
        hlam_gap
      have hbar_first : ((D + P.ε) ^ 3 - P.ε ^ 3) / 3 ≤ M_bar := by
        change _ ≤ dichotomyThresholdM P κ β ω; rw [dichotomyThresholdM_def]; exact le_max_left _ _
      have hhτ_gt : ((D + P.ε) ^ 3 - P.ε ^ 3) / 3 < h τ :=
        (hbar_first.trans_lt hM_gt_bar).trans_le (hM_le_on τ hτ)
      have hcube_lt : (D + P.ε) ^ 3 < s τ ^ 3 := by
        change _ < scaledTumorVolume P s τ at hhτ_gt; rw [scaledTumorVolume_def] at hhτ_gt
        linarith only [hhτ_gt]
      have hD_lt_sub : D < s τ - P.ε := by
        have hlt_s : D + P.ε < s τ := by
          by_contra hge; push Not at hge
          exact absurd (pow_le_pow_left₀ hsτ_pos.le hge 3) (not_le_of_gt hcube_lt)
        linarith only [hlt_s]
      obtain ⟨hcub1, hcub2⟩ := sq_mul_sub_lt_cube_sub_3D P.ε_pos hsτ
      have h3h_eq : s τ ^ 3 - P.ε ^ 3 = 3 * h τ := by
        change _ = 3 * scaledTumorVolume P s τ; rw [scaledTumorVolume_def]; ring
      have hs2_lt : s τ ^ 2 * D < 3 * h τ :=
        (mul_lt_mul_of_pos_left hD_lt_sub (sq_pos_of_pos hsτ_pos)).trans (h3h_eq ▸ hcub1)
      have hε2_lt : P.ε ^ 2 * D < 3 * h τ :=
        (mul_lt_mul_of_pos_left hD_lt_sub (sq_pos_of_pos P.ε_pos)).trans (h3h_eq ▸ hcub2)
      have hcomb1 : (s τ ^ 2 * (β * Δ)) * D < 3 * β * Δ * h τ := by
        have hΔ := hsurv.uOver_sub_equilDensity_pos
        linarith only [mul_lt_mul_of_pos_left hs2_lt (mul_pos hβ_pos hΔ)]
      have hcomb2 : (P.ε ^ 2 * (ω * Δ)) * D < 3 * ω * Δ * h τ := by
        have hΔ := hsurv.uOver_sub_equilDensity_pos
        linarith only [mul_lt_mul_of_pos_left hε2_lt (mul_pos hω_pos hΔ)]
      have hD_def : 3 * (β + ω) * Δ = (P.lam * P.uTilde - P.Γ * P.uB) * D := by
        dsimp only [D]; field_simp [hlam_gap.ne']
      have hcomb_D : (s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) * D <
          (P.lam * P.uTilde - P.Γ * P.uB) * h τ * D := by
        calc (s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) * D
            = (s τ ^ 2 * (β * Δ)) * D + (P.ε ^ 2 * (ω * Δ)) * D := by ring
          _ < 3 * (β + ω) * Δ * h τ := by linarith only [hcomb1, hcomb2]
          _ = (P.lam * P.uTilde - P.Γ * P.uB) * h τ * D := by rw [hD_def]; ring
      have hlt := lt_of_mul_lt_mul_right hcomb_D hD_pos.le
      dsimp only [gap]; linarith
    have hgap_cont : ContinuousOn gap (Icc t₁ t₂) :=
      ((continuousOn_const.mul (hh_cont_02.mono (Icc_subset_Icc_left ht₁_pos.le))).sub
        ((((hs_cont.pow 2).mul continuousOn_const).mul continuousOn_const).add
          continuousOn_const |>.mono (Icc_subset_Icc_left ht₁_pos.le)))
    obtain ⟨τMin, hτMin_mem, hτMin_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨t₁, le_rfl, ht₁_lt_t₂.le⟩ hgap_cont
    have hint_gap_pos : 0 < ∫ τ in t₁..t₂, gap τ := by
      refine (mul_pos (hpointwise_pos τMin hτMin_mem) (sub_pos.mpr ht₁_lt_t₂)).trans_le ?_
      calc gap τMin * (t₂ - t₁) = ∫ _ in t₁..t₂, gap τMin := by simp [mul_comm]
        _ ≤ ∫ τ in t₁..t₂, gap τ :=
            intervalIntegral.integral_mono_on ht₁_lt_t₂.le
              (continuous_const.intervalIntegrable t₁ t₂)
              (uIcc_of_le ht₁_lt_t₂.le ▸ hgap_cont).intervalIntegrable fun τ hτ ↦ hτMin_min hτ
    have hint_gap_eq : (∫ τ in t₁..t₂, gap τ) =
        (P.lam * P.uTilde - P.Γ * P.uB) * (∫ τ in t₁..t₂, h τ) -
          ∫ τ in t₁..t₂, (s τ ^ 2 * β * Δ + P.ε ^ 2 * ω * Δ) := by
      dsimp only [gap]
      rw [intervalIntegral.integral_sub (hi_h12.const_mul _) hi_s212,
        intervalIntegral.integral_const_mul]
    dsimp only [u, G, h, β, ω, Δ] at hsub hGt1 hGt2 hint_G hsplit_rhs hint_gap_eq ⊢
    rw [hsplit_rhs, hint_G, hGt1, hGt2] at hsub
    have hdiff_strict : (κ / P.μ) * (deriv h t₂ - deriv h t₁) <
        (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * (M ^ 2 - M) := by
      rw [← ht₂_eq, ← ht₁_eq]
      have h_id : (κ / P.μ) * (deriv h t₂ - deriv h t₁) -
          (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * (h t₂ - h t₁) =
          (κ * ((1 / P.μ * deriv h t₂ + P.uTilde * h t₂) -
            (1 / P.μ * deriv h t₁ + P.uTilde * h t₁)) - κ * P.uOver * (h t₂ - h t₁)) -
          (-P.lam * (1 / P.μ * (h t₂ - h t₁) + P.uTilde * ∫ τ in t₁..t₂, h τ) +
            P.Γ * P.uB * ∫ τ in t₁..t₂, h τ) -
          ((P.lam * P.uTilde - P.Γ * P.uB) * ∫ τ in t₁..t₂, h τ) := by
        field_simp [P.μ_pos.ne']; ring
      dsimp only [h] at h_id ⊢
      linarith only [hsub, hint_gap_pos, hint_gap_eq, h_id]
    have hdh_t₁_le : (κ / P.μ) * deriv h t₁ ≤ 3 * κ * (P.uOver - P.uTilde) * M := by
      have hd_eq : deriv h t₁ = s t₁ ^ 2 * deriv s t₁ := deriv_scaledTumorVolume P hsd1
      have hds_hi := (hrad_deriv t₁ ht₁_pos).2
      have hs_t₁ : P.ε < s t₁ := hs_gt_all t₁ ht₁_pos.le
      have hs2_sub : s t₁ ^ 2 * (s t₁ - P.ε) ≤ 3 * M := by
        have h3M : s t₁ ^ 3 - P.ε ^ 3 = 3 * M := by
          have h0 : scaledTumorVolume P s t₁ = M := ht₁_eq
          rw [scaledTumorVolume_def] at h0; linarith only [h0]
        linarith only [(sq_mul_sub_lt_cube_sub_3D P.ε_pos hs_t₁).1.le, h3M]
      have hdh_le : deriv h t₁ ≤ 3 * P.μ * (P.uOver - P.uTilde) * M := by
        rw [hd_eq]
        have h0 := mul_le_mul_of_nonneg_left hds_hi (sq_nonneg (s t₁))
        have h2 := mul_le_mul_of_nonneg_left hs2_sub (mul_pos P.μ_pos hsurv.uOver_sub_uTilde_pos).le
        linarith only [h0, h2]
      have hmul := mul_le_mul_of_nonneg_left hdh_le (div_pos hsol.κ_pos P.μ_pos).le
      have hsimp : (κ / P.μ) * (3 * P.μ * (P.uOver - P.uTilde) * M) =
          3 * κ * (P.uOver - P.uTilde) * M := by field_simp [P.μ_pos.ne']
      rwa [hsimp] at hmul
    have hlhs_ge : -3 * κ * (P.uOver - P.uTilde) * M ≤
        (κ / P.μ) * (deriv h t₂ - deriv h t₁) := by
      have h0 : 0 ≤ (κ / P.μ) * deriv h t₂ :=
        mul_nonneg (div_pos hsol.κ_pos P.μ_pos).le hderiv_t₂
      rw [mul_sub]; linarith only [h0, hdh_t₁_le]
    have habs_eq : |κ * (P.uOver - P.uTilde) - P.lam / P.μ| =
        -(κ * (P.uOver - P.uTilde) - P.lam / P.μ) := abs_of_neg hκ_subcrit
    have habs_pos : 0 < |κ * (P.uOver - P.uTilde) - P.lam / P.μ| := abs_pos.mpr hκ_subcrit.ne
    have hineq_M : |κ * (P.uOver - P.uTilde) - P.lam / P.μ| * (M - 1) * M <
        3 * κ * (P.uOver - P.uTilde) * M := by
      have hrew : (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * (M ^ 2 - M) =
          -|κ * (P.uOver - P.uTilde) - P.lam / P.μ| * (M - 1) * M := by rw [habs_eq]; ring
      linarith only [hlhs_ge, hdiff_strict, hrew]
    have hcancel := lt_of_mul_lt_mul_right hineq_M hM_pos.le
    have hdiv : M - 1 <
        3 * κ * (P.uOver - P.uTilde) / |κ * (P.uOver - P.uTilde) - P.lam / P.μ| :=
      (lt_div_iff₀ habs_pos).mpr (by linarith only [hcancel])
    have hbar_second :
        1 + 3 * κ * (P.uOver - P.uTilde) / |κ * (P.uOver - P.uTilde) - P.lam / P.μ| ≤ M_bar := by
      change _ ≤ dichotomyThresholdM P κ β ω; rw [dichotomyThresholdM_def]; exact le_max_right _ _
    linarith only [hM_gt_bar, hdiv, hbar_second]
  by_cases hbot : (⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥
  · exact Or.inl ⟨hbot, fun hbdd ↦ hnot_both ⟨hbot, hbdd⟩⟩
  · exact Or.inr ⟨hbounded_of_not_bot hbot, hbot⟩

end Papers.arxiv_2607_05610
