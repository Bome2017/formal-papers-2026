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

public import Papers.arxiv_2610_35064.GlobalSchauder

import Papers.arxiv_2610_35064.ParabolicCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Global Compactness and Smooth Convergence to the Wulff Curve

Dissipation decay, `C^k` convergence of `v(·, t)` and translated curves `X(·, t) - X(0, t)` to
the homothetic Wulff curve `C_*⁻¹ ∂W_σ`, and the limiting area identity for global solutions of
the generalized anisotropic Gage area-preserving flow on `ℝ × [0, ∞)` (`Proposition 5.1`,
`\label{prop:global}` of Ye–Wang, `arXiv:2610.35064`).

## Main declarations

* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.dissipation_tendsto_zero`: decay of
  anisotropic length dissipation `𝒟(t) → 0` (`\eqref{eq:diss-to-zero}`).
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.L2_v_sub_lam_tendsto_zero`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.Ck_v_sub_lam_tendsto_zero`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.lam_tendsto_const`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.Ck_v_tendsto_const`: convergence of
  `v(·, t) - λ(t) → 0`, `λ(t) → C_*^α`, and `v(·, t) → C_*^α` in `C^k`
  (`\eqref{eq:v-minus-lambda}`).
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.Ck_translated_curve_tendsto_wulff`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.area_eq_wulffArea_div_sq`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.global_compactness_and_convergence`:
  full formalization of `Proposition 5.1` (`\label{prop:global}`), including smooth convergence of
  translated curves to `C_*⁻¹ ∂W_σ` and the area identity `A(0) = |W_σ| / C_*^2 > 0`
  (`\eqref{eq:C-area}`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 5.1 (`Proposition 5.1`, `\label{prop:global}`, lines 920–1054).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

namespace GlobalAnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α : ℝ} (gflow : GlobalAnisotropicGageFlow m a α)

/-! ### 2. Dissipation decay and `C^k` convergence `v(·, t) - λ(t) → 0` -/

private lemma contDiffOn_dissipation_Ioi : ContDiffOn ℝ ∞ gflow.dissipation (Ioi 0) := by
  have hvs : ContDiffOn ℝ ∞ (uncurry fun s θ ↦ gflow.v θ s)
      (Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), period m]]) :=
    (gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p hp ↦ Set.mk_mem_prod (mem_univ p.2) hp.1
  have hF : ContDiffOn ℝ ∞ (fun s ↦ ∫ θ in (0 : ℝ)..period m, a.φ θ * gflow.v θ s) (Ioi 0) :=
    (((a.φ_smooth.comp contDiff_snd).contDiffOn).mul hvs).parametric_intervalIntegral isOpen_Ioi
  exact (hF.sub (gflow.contDiffOn_lam_Ioi.mul
    (contDiffOn_const (c := a.totalAnisotropicCurvature)))).congr
    fun s hs ↦ gflow.dissipation_eq_integral_sub hs.le

/-- Decay of anisotropic length dissipation `𝒟(t) → 0`. -/
lemma dissipation_tendsto_zero (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    Tendsto gflow.dissipation atTop (𝓝 0) := by
  obtain ⟨C_D, hCD_nn, hCD⟩ := gflow.exists_deriv_dissipation_bound hLs_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (C_D + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨T₁, hT₁⟩ :=
    Metric.tendsto_atTop.mp gflow.tendsto_Ls_anisotropicLengthLimit ((ε / 2) * δ) (by positivity)
  refine ⟨max T₁ 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith [(le_max_right _ _).trans ht]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gflow.dissipation_nonneg ht_pos.le)]
  by_contra hge; push Not at hge
  have hlow : ∀ s ∈ Icc t (t + δ), ε / 2 ≤ gflow.dissipation s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · linarith
    · have hsub_Ioi : Icc t s ⊆ Ioi 0 := fun u hu ↦ by change 0 < u; linarith [hu.1]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gflow.dissipation
        (deriv gflow.dissipation) hlt
        (gflow.continuousOn_dissipation.mono fun u hu ↦ (hsub_Ioi hu).le) fun u hu ↦
        ((gflow.contDiffOn_dissipation_Ioi.contDiffAt
          (Ioi_mem_nhds (hsub_Ioi (Ioo_subset_Icc_self hu)))).differentiableAt (by simp)).hasDerivAt
      have heq : gflow.dissipation t - gflow.dissipation s =
          -deriv gflow.dissipation ξ * (s - t) := by
        rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hdiff : gflow.dissipation t - gflow.dissipation s ≤ C_D * δ := calc
        gflow.dissipation t - gflow.dissipation s = -deriv gflow.dissipation ξ * (s - t) := heq
        _ ≤ |deriv gflow.dissipation ξ| * (s - t) :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) (sub_nonneg.mpr hs.1)
        _ ≤ C_D * δ := mul_le_mul (hCD ξ (hsub_Ioi (Ioo_subset_Icc_self hξ)))
            (by linarith [hs.2]) (sub_nonneg.mpr hs.1) hCD_nn
      have hCD_δ : C_D * δ ≤ ε / 2 := by
        dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
  have hi_0t : IntervalIntegrable gflow.dissipation volume 0 t :=
    (gflow.continuousOn_dissipation.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le
  have hi_td : IntervalIntegrable gflow.dissipation volume t (t + δ) :=
    (gflow.continuousOn_dissipation.mono fun s hs ↦ by
      change 0 ≤ s; linarith [hs.1]).intervalIntegrable_of_Icc (by linarith)
  have hint_low : (ε / 2) * δ ≤ ∫ s in t..(t + δ), gflow.dissipation s := by
    rw [show (ε / 2) * δ = ∫ _ in t..(t + δ), (ε / 2 : ℝ) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    exact intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      hi_td hlow
  have hint_eq := intervalIntegral.integral_add_adjacent_intervals hi_0t hi_td
  rw [gflow.integral_dissipation_eq ht_pos, gflow.integral_dissipation_eq (by linarith)] at hint_eq
  have hLs_t := hT₁ t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (gflow.anisotropicLengthLimit_le ht_pos.le))]
    at hLs_t
  linarith [gflow.anisotropicLengthLimit_le (show 0 ≤ t + δ by linarith)]

private lemma rpow_mvt {a_lo q u v : ℝ} (ha : 0 < a_lo) (hu : a_lo ≤ u) (huv : u < v) :
    ∃ ξ ∈ Ioo u v, v ^ q - u ^ q = q * ξ ^ (q - 1) * (v - u) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ q)
    (fun z : ℝ ↦ q * z ^ (q - 1)) huv
    (continuousOn_id.rpow_const fun z hz ↦ Or.inl (lt_of_lt_of_le ha (hu.trans hz.1)).ne')
    fun z hz ↦ by
      simpa using Real.hasDerivAt_rpow_const (p := q)
        (Or.inl (lt_of_lt_of_le ha (hu.trans hz.1.le)).ne')
  exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']⟩

private lemma rpow_sub_mul_sub_ge {α a_lo b_hi : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (ha : 0 < a_lo) {x y : ℝ} (hx : x ∈ Icc a_lo b_hi) (hy : y ∈ Icc a_lo b_hi) :
    (1 / α) * a_lo ^ (1 / α - 1) * (x - y) ^ 2 ≤ (x ^ (1 / α) - y ^ (1 / α)) * (x - y) := by
  set q : ℝ := 1 / α; set c : ℝ := q * a_lo ^ (q - 1)
  suffices hlt : ∀ u v : ℝ, a_lo ≤ u → u < v → c * (v - u) ^ 2 ≤ (v ^ q - u ^ q) * (v - u) by
    rcases lt_trichotomy x y with h | rfl | h
    · calc c * (x - y) ^ 2 = c * (y - x) ^ 2 := by ring
        _ ≤ (y ^ q - x ^ q) * (y - x) := hlt x y hx.1 h
        _ = (x ^ q - y ^ q) * (x - y) := by ring
    · simp
    · exact hlt y x hy.1 h
  intro u v hu huv
  obtain ⟨ξ, hξ, heq⟩ := rpow_mvt (q := q) ha hu huv
  have hξ_ge : c ≤ q * ξ ^ (q - 1) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ha.le (hu.trans hξ.1.le) (sub_nonneg.mpr ((one_le_div hα_pos).mpr hα_le)))
    (by positivity)
  rw [heq]; calc c * (v - u) ^ 2 ≤ q * ξ ^ (q - 1) * (v - u) ^ 2 :=
      mul_le_mul_of_nonneg_right hξ_ge (sq_nonneg _)
    _ = q * ξ ^ (q - 1) * (v - u) * (v - u) := by ring

/-- `L^2` decay of `v(·, t) - λ(t)`. -/
lemma L2_v_sub_lam_tendsto_zero (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t) ^ 2) atTop (𝓝 0) := by
  obtain ⟨c_v, C_v, _, hcv_pos, _, _, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  obtain ⟨lam_min, Λ, hlam_min_pos, _, hlam_bd⟩ := gflow.exists_lam_bounds hLs_lim
  obtain ⟨φ_min, _, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  set a_lo : ℝ := min c_v lam_min; set b_hi : ℝ := max C_v Λ
  have ha_lo_pos : 0 < a_lo := lt_min hcv_pos hlam_min_pos
  set c_mvt : ℝ := (1 / α) * a_lo ^ (1 / α - 1)
  have hcmvt_pos : 0 < c_mvt :=
    mul_pos (one_div_pos.mpr gflow.hα_pos) (Real.rpow_pos_of_pos ha_lo_pos _)
  have hCv_pos : 0 < C_v := hcv_pos.trans_le ((hv_bd 0 0 le_rfl).1.trans (hv_bd 0 0 le_rfl).2.1)
  set c₀ : ℝ := c_mvt * (φ_min / C_v ^ (1 / α))
  have hc₀_pos : 0 < c₀ := mul_pos hcmvt_pos (div_pos hφ_min_pos (Real.rpow_pos_of_pos hCv_pos _))
  have hle_diss : ∀ t ∈ Ici 0,
      c₀ * ∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t) ^ 2 ≤ gflow.dissipation t := by
    intro t ht
    have hv_s := gflow.v_slice_smooth ht
    have hvr : Continuous (fun θ ↦ (gflow.v θ t) ^ (1 / α)) :=
      hv_s.continuous.rpow_const fun θ ↦ Or.inl (gflow.v_pos θ t ht).ne'
    rw [gflow.dissipation_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (period_nonneg m)
      ((((hv_s.continuous.sub continuous_const).pow 2).intervalIntegrable _ _).const_mul c₀)
      ((((hvr.sub continuous_const).mul (hv_s.continuous.sub continuous_const)).mul
        (a.φ_smooth.continuous.div hvr fun θ ↦
          (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne')).intervalIntegrable _ _)
      fun θ _ ↦ ?_
    have hmvt := rpow_sub_mul_sub_ge gflow.hα_pos gflow.hα_le ha_lo_pos
      ⟨(min_le_left _ _).trans (hv_bd θ t ht).1, (hv_bd θ t ht).2.1.trans (le_max_left _ _)⟩
      ⟨(min_le_right _ _).trans (hlam_bd t ht).1, (hlam_bd t ht).2.trans (le_max_right _ _)⟩
    have hφθ : 0 < a.φ θ := a.φ_pos θ
    have hwt : φ_min / C_v ^ (1 / α) ≤ a.φ θ / (gflow.v θ t) ^ (1 / α) :=
      (div_le_div_of_nonneg_right (hφ_bounds θ).1 (Real.rpow_nonneg hCv_pos.le _)).trans
        (div_le_div_of_nonneg_left hφθ.le (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _)
          (Real.rpow_le_rpow (gflow.v_pos θ t ht).le (hv_bd θ t ht).2.1
            (one_div_nonneg.mpr gflow.hα_pos.le)))
    calc c₀ * (gflow.v θ t - gflow.lam t) ^ 2
        = (c_mvt * (gflow.v θ t - gflow.lam t) ^ 2) * (φ_min / C_v ^ (1 / α)) := by
          dsimp only [c₀]; ring
      _ ≤ ((gflow.v θ t) ^ (1 / α) - (gflow.lam t) ^ (1 / α)) * (gflow.v θ t - gflow.lam t) *
            (a.φ θ / (gflow.v θ t) ^ (1 / α)) :=
          mul_le_mul hmvt hwt (by positivity)
            (le_trans (mul_nonneg hcmvt_pos.le (sq_nonneg _)) hmvt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [zero_div] using (gflow.dissipation_tendsto_zero hLs_lim).div_const c₀)
    (eventually_ge_atTop 0 |>.mono fun t _ ↦
      intervalIntegral.integral_nonneg (period_nonneg m) fun _ _ ↦ sq_nonneg _)
    (eventually_ge_atTop 0 |>.mono fun t ht ↦ (le_div_iff₀ hc₀_pos).mpr
      (by rw [mul_comm]; exact hle_diss t ht))

private lemma iteratedDeriv_sub_const_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun x ↦ f x - c) = iteratedDeriv n f := by
  ext x; change iteratedDeriv n (f - fun _ ↦ c) x = iteratedDeriv n f x
  rw [iteratedDeriv_sub (hf.contDiffAt.of_le (by simp : (↑n : WithTop ℕ∞) ≤ ∞)) contDiffAt_const]
  cases n with
  | zero => omega
  | succ k => simp [iteratedDeriv_succ']

private lemma uniform_deriv_tendsto_zero_of_unif_and_d2_bound {f : ℝ → ℝ → ℝ}
    (hf_sm : ∀ t ∈ Ici 0, ContDiff ℝ ∞ (f t))
    (h₀ : ∀ ε > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∀ θ : ℝ, |f t θ| ≤ ε)
    (h₂ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ θ : ℝ, ∀ t ∈ Ici 0, |deriv (deriv (f t)) θ| ≤ M₂) :
    ∀ ε > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∀ θ : ℝ, |deriv (f t) θ| ≤ ε := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := h₂; intro ε hε
  obtain ⟨T₀, hT₀_nn, hT₀⟩ := h₀ (ε ^ 2 / (4 * (M₂ + 1))) (by positivity)
  refine ⟨T₀, hT₀_nn, fun t ht θ ↦ ?_⟩
  have h1 : ε ^ 2 / (4 * (M₂ + 1)) * M₂ ≤ ε ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg ε]
  have hsq : (2 * Real.sqrt (ε ^ 2 / (4 * (M₂ + 1)) * M₂)) ^ 2 ≤ ε ^ 2 := by
    calc (2 * Real.sqrt (ε ^ 2 / (4 * (M₂ + 1)) * M₂)) ^ 2
        = 4 * (ε ^ 2 / (4 * (M₂ + 1)) * M₂) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      _ ≤ ε ^ 2 := by linarith
  exact (landau_kolmogorov_1d (hf_sm t (hT₀_nn.trans ht)) (by positivity) hM₂_nn
    (hT₀ t ht) (fun x ↦ hM₂ x t (hT₀_nn.trans ht)) θ).trans
    (by nlinarith [Real.sqrt_nonneg (ε ^ 2 / (4 * (M₂ + 1)) * M₂)])

private lemma uniform_v_sub_lam_tendsto_zero (hLs_lim : 0 < gflow.anisotropicLengthLimit)
    (k : ℕ) :
    ∀ ε > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∀ θ : ℝ,
      |iteratedDeriv k (fun θ' ↦ gflow.v θ' t - gflow.lam t) θ| ≤ ε := by
  have hP_pos : 0 < period m := period_pos gflow.hm
  obtain ⟨_, _, C_dv, _, _, hCdv_nn, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  induction k with
  | zero =>
    intro ε hε
    set δ : ℝ := min (period m) (ε / (2 * (C_dv + 1)))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (gflow.L2_v_sub_lam_tendsto_zero hLs_lim)
      (δ * (ε / 2) ^ 2) (by positivity)
    refine ⟨max T₁ 0, le_max_right _ _, fun t ht θ₀ ↦ ?_⟩
    have ht_nn : t ∈ Ici 0 := (le_max_right _ _).trans ht
    have hv_s := gflow.v_slice_smooth ht_nn
    by_contra hgt; push Not at hgt; simp only [iteratedDeriv_zero] at hgt
    have hnear : ∀ r ∈ Icc (0 : ℝ) δ, (ε / 2) ^ 2 ≤ (gflow.v (θ₀ + r) t - gflow.lam t) ^ 2 :=
      fun r hr ↦ by
        have hstep : |gflow.v (θ₀ + r) t - gflow.v θ₀ t| ≤ ε / 2 := by
          rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
          · simp only [add_zero, sub_self, abs_zero]; positivity
          · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun z ↦ gflow.v z t)
              (deriv (fun z ↦ gflow.v z t)) (by linarith : θ₀ < θ₀ + r)
              hv_s.continuous.continuousOn fun z _ ↦ (hv_s.differentiable (by simp) z).hasDerivAt
            have heq : gflow.v (θ₀ + r) t - gflow.v θ₀ t = deriv (fun z ↦ gflow.v z t) ξ * r := by
              rw [hslope]; field_simp [hr_pos.ne']; ring
            calc |gflow.v (θ₀ + r) t - gflow.v θ₀ t| = |deriv (fun z ↦ gflow.v z t) ξ| * r := by
                  rw [heq, abs_mul, abs_of_pos hr_pos]
              _ ≤ C_dv * δ := mul_le_mul (hv_bd ξ t ht_nn).2.2 hr.2 hr_pos.le hCdv_nn
              _ ≤ C_dv * (ε / (2 * (C_dv + 1))) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) hCdv_nn
              _ ≤ ε / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        have htri := abs_sub_abs_le_abs_sub (gflow.v θ₀ t - gflow.lam t)
          (gflow.v θ₀ t - gflow.v (θ₀ + r) t)
        rw [show (gflow.v θ₀ t - gflow.lam t) - (gflow.v θ₀ t - gflow.v (θ₀ + r) t) =
          gflow.v (θ₀ + r) t - gflow.lam t by ring,
          abs_sub_comm (gflow.v θ₀ t) (gflow.v (θ₀ + r) t)] at htri
        rw [← sq_abs (gflow.v (θ₀ + r) t - gflow.lam t)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hi_sub : IntervalIntegrable (fun r ↦ (gflow.v (θ₀ + r) t - gflow.lam t) ^ 2) volume 0
        (period m) :=
      (((hv_s.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).pow 2).intervalIntegrable _ _
    have hint_lo : δ * (ε / 2) ^ 2 ≤
        ∫ r in (0 : ℝ)..δ, (gflow.v (θ₀ + r) t - gflow.lam t) ^ 2 := by
      rw [show δ * (ε / 2) ^ 2 = ∫ _ in (0 : ℝ)..δ, (ε / 2) ^ 2 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on hδ_pos.le (continuous_const.intervalIntegrable _ _)
        (((hv_s.continuous.comp (continuous_const.add continuous_id)).sub
          continuous_const).pow 2 |>.intervalIntegrable _ _) hnear
    have hper : Periodic (fun x ↦ (gflow.v x t - gflow.lam t) ^ 2) (period m) := fun x ↦ by
      dsimp only; rw [show gflow.v (x + period m) t = gflow.v x t from gflow.v_periodic t ht_nn x]
    have hint_hi : (∫ r in (0 : ℝ)..δ, (gflow.v (θ₀ + r) t - gflow.lam t) ^ 2) ≤
        ∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t) ^ 2 := by
      calc (∫ r in (0 : ℝ)..δ, (gflow.v (θ₀ + r) t - gflow.lam t) ^ 2)
          ≤ ∫ r in (0 : ℝ)..period m, (gflow.v (θ₀ + r) t - gflow.lam t) ^ 2 :=
            intervalIntegral.integral_mono_interval le_rfl hδ_pos.le (min_le_left _ _)
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hi_sub
        _ = ∫ x in θ₀..(θ₀ + period m), (gflow.v x t - gflow.lam t) ^ 2 := by
            simpa using intervalIntegral.integral_comp_add_left
              (fun x ↦ (gflow.v x t - gflow.lam t) ^ 2) θ₀ (a := 0) (b := period m)
        _ = ∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t) ^ 2 := by
            simpa using hper.intervalIntegral_add_eq θ₀ 0
    have hL2 := hT₁ t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg hP_pos.le fun _ _ ↦ sq_nonneg _)] at hL2
    linarith
  | succ k ih =>
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := gflow.exists_iteratedDeriv_v_bound hLs_lim (k + 2)
    simp_rw [iteratedDeriv_succ]
    refine uniform_deriv_tendsto_zero_of_unif_and_d2_bound
      (f := fun t θ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' t - gflow.lam t) θ)
      (fun t ht ↦ by
        simp_rw [iteratedDeriv_eq_iterate]
        exact ((gflow.v_slice_smooth ht).sub contDiff_const).iterate_deriv k)
      ih ⟨M₂, hM₂_nn, fun θ t ht ↦ ?_⟩
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ,
      iteratedDeriv_sub_const_eq (gflow.v_slice_smooth ht) (gflow.lam t) (by omega)]
    exact hM₂ θ t ht

private lemma tendsto_sSup_zero_of_uniform_bound {E : Type*} [SeminormedAddCommGroup E]
    {F : ℝ → ℝ → E}
    (hF : ∀ ε > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∀ θ : ℝ, ‖F t θ‖ ≤ ε) :
    Tendsto (fun t ↦ sSup {‖F t θ‖ | θ : ℝ}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, _, hT₀⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨T₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _))]
  have hne : {‖F t θ‖ | θ : ℝ}.Nonempty := ⟨‖F t 0‖, ⟨0, rfl⟩⟩
  exact (csSup_le hne (by rintro _ ⟨θ, rfl⟩; exact hT₀ t ht θ)).trans_lt (half_lt_self hε)

/-- Smooth `C^k` convergence `v(·, t) - λ(t) → 0`. -/
lemma Ck_v_sub_lam_tendsto_zero (hLs_lim : 0 < gflow.anisotropicLengthLimit) (k : ℕ) :
    Tendsto (fun t ↦ sSup {‖iteratedDeriv k (fun θ' ↦ gflow.v θ' t - gflow.lam t) θ‖ | θ : ℝ})
      atTop (𝓝 0) :=
  tendsto_sSup_zero_of_uniform_bound (gflow.uniform_v_sub_lam_tendsto_zero hLs_lim k)

/-! ### 3. Limit curvature `C_*` and convergence of `λ(t)` and `v(·, t)` to `C_*^α` -/

/-- Limiting anisotropic curvature `C_*:= 2 |W_σ| / L_σ(∞)`. -/
@[expose] def limitCurvature : ℝ := 2 * a.wulffArea / gflow.anisotropicLengthLimit

theorem limitCurvature_def :
    gflow.limitCurvature = 2 * a.wulffArea / gflow.anisotropicLengthLimit := rfl

lemma limitCurvature_pos (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    0 < gflow.limitCurvature :=
  div_pos (mul_pos two_pos (a.wulffArea_pos gflow.hm)) hLs_lim

private lemma rpow_abs_sub_le {a_lo b_hi : ℝ} (ha : 0 < a_lo) (q : ℝ) :
    ∀ x ∈ Icc a_lo b_hi, ∀ y ∈ Icc a_lo b_hi,
      |x ^ q - y ^ q| ≤ |q| * max (a_lo ^ (q - 1)) (b_hi ^ (q - 1)) * |x - y| := by
  set L : ℝ := |q| * max (a_lo ^ (q - 1)) (b_hi ^ (q - 1))
  suffices hlt : ∀ u v : ℝ, a_lo ≤ u → u < v → v ≤ b_hi → |v ^ q - u ^ q| ≤ L * |v - u| by
    intro x hx y hy
    rcases lt_trichotomy x y with h | rfl | h
    · rw [abs_sub_comm (x ^ q), abs_sub_comm x]; exact hlt x y hx.1 h hy.2
    · simp
    · exact hlt y x hy.1 h hx.2
  intro u v hu huv hv
  obtain ⟨ξ, hξ, heq⟩ := rpow_mvt (q := q) ha hu huv
  have hξ_bd : |q * ξ ^ (q - 1)| ≤ L := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le ha (hu.trans hξ.1.le)) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
    rcases le_or_gt 0 (q - 1) with hq1 | hq1
    · exact (Real.rpow_le_rpow (lt_of_lt_of_le ha (hu.trans hξ.1.le)).le
        (hξ.2.le.trans hv) hq1).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha (hu.trans hξ.1.le) hq1.le).trans (le_max_left _ _)
  rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_right hξ_bd (abs_nonneg _)

/-- Convergence of the nonlocal speed `λ(t) → C_*^α`. -/
lemma lam_tendsto_const (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    Tendsto gflow.lam atTop (𝓝 (gflow.limitCurvature ^ α)) := by
  obtain ⟨c_v, C_v, _, hcv_pos, _, _, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  obtain ⟨lam_min, Λ, hlam_min_pos, _, hlam_bd⟩ := gflow.exists_lam_bounds hLs_lim
  set a_lo : ℝ := min c_v lam_min; set b_hi : ℝ := max C_v Λ
  have ha_lo_pos : 0 < a_lo := lt_min hcv_pos hlam_min_pos
  set L₁ : ℝ := |1 / α| * max (a_lo ^ (1 / α - 1)) (b_hi ^ (1 / α - 1))
  have hL₁_nn : 0 ≤ L₁ := by positivity
  have hLs0_pos : 0 < gflow.Ls 0 := gflow.Ls_pos (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  let wt : ℝ → ℝ → ℝ := fun t θ ↦ a.σ θ * a.φ θ / (gflow.v θ t) ^ (1 / α)
  let err : ℝ → ℝ → ℝ := fun t θ ↦ (gflow.lam t) ^ (1 / α) - (gflow.v θ t) ^ (1 / α)
  have hden_c : ∀ t ∈ Ici 0, Continuous (wt t) := fun t ht ↦
    (a.smooth.continuous.mul a.φ_smooth.continuous).div
      ((gflow.v_slice_smooth ht).continuous.rpow_const fun θ ↦ Or.inl (gflow.v_pos θ t ht).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne'
  have hid_eq : ∀ t ∈ Ici 0,
      (gflow.lam t) ^ (1 / α) * gflow.Ls t - 2 * a.wulffArea =
        ∫ θ in (0 : ℝ)..period m, wt t θ * err t θ := fun t ht ↦ by
    have hcongr : (fun θ ↦ wt t θ * err t θ) =
        fun θ ↦ (gflow.lam t) ^ (1 / α) * wt t θ - a.σ θ * a.φ θ := funext fun θ ↦ by
      have hne : (gflow.v θ t) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne'
      dsimp only [wt, err]; field_simp [hne]
    rw [hcongr, intervalIntegral.integral_sub
        (f := fun θ ↦ (gflow.lam t) ^ (1 / α) * wt t θ) (g := fun θ ↦ a.σ θ * a.φ θ)
        ((continuous_const.mul (hden_c t ht)).intervalIntegrable _ _)
        ((a.smooth.continuous.mul a.φ_smooth.continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, gflow.Ls_def, angleAnisotropicLength_def,
      a.wulffArea_def]
    ring
  have hprod_lim :
      Tendsto (fun t ↦ (gflow.lam t) ^ (1 / α) * gflow.Ls t) atTop (𝓝 (2 * a.wulffArea)) := by
    rw [← sub_zero (2 * a.wulffArea), Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T₀, hT₀_nn, hT₀⟩ := gflow.uniform_v_sub_lam_tendsto_zero hLs_lim 0
      (ε / (2 * (L₁ * gflow.Ls 0 + 1))) (by positivity)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have ht_nn : t ∈ Ici 0 := hT₀_nn.trans ht
    rw [Real.dist_eq, sub_zero, hid_eq t ht_nn]
    have hpt : ∀ θ : ℝ, |wt t θ * err t θ| ≤
        (L₁ * (ε / (2 * (L₁ * gflow.Ls 0 + 1)))) * wt t θ := fun θ ↦ by
      have hwt_nn : 0 ≤ wt t θ := div_nonneg (mul_nonneg (a.pos θ).le (a.φ_pos θ).le)
        (Real.rpow_nonneg (gflow.v_pos θ t ht_nn).le _)
      have hlip := rpow_abs_sub_le ha_lo_pos (1 / α) (gflow.lam t)
        ⟨(min_le_right _ _).trans (hlam_bd t ht_nn).1, (hlam_bd t ht_nn).2.trans (le_max_right _ _)⟩
        (gflow.v θ t)
        ⟨(min_le_left _ _).trans (hv_bd θ t ht_nn).1, (hv_bd θ t ht_nn).2.1.trans (le_max_left _ _)⟩
      have h0 := hT₀ t ht θ; simp only [iteratedDeriv_zero, abs_sub_comm (gflow.v θ t)] at h0
      rw [abs_mul, abs_of_nonneg hwt_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlip.trans (mul_le_mul_of_nonneg_left h0 hL₁_nn)) hwt_nn
    have herr_c : Continuous (err t) := continuous_const.sub
      ((gflow.v_slice_smooth ht_nn).continuous.rpow_const fun θ ↦
        Or.inl (gflow.v_pos θ t ht_nn).ne')
    calc |∫ θ in (0 : ℝ)..period m, wt t θ * err t θ|
        ≤ ∫ θ in (0 : ℝ)..period m, |wt t θ * err t θ| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm (period_nonneg m)
      _ ≤ ∫ θ in (0 : ℝ)..period m, (L₁ * (ε / (2 * (L₁ * gflow.Ls 0 + 1)))) * wt t θ :=
          intervalIntegral.integral_mono_on (period_nonneg m)
            (((hden_c t ht_nn).mul herr_c).abs.intervalIntegrable _ _)
            ((continuous_const.mul (hden_c t ht_nn)).intervalIntegrable _ _) fun θ _ ↦ hpt θ
      _ = (L₁ * (ε / (2 * (L₁ * gflow.Ls 0 + 1)))) * gflow.Ls t := by
          rw [intervalIntegral.integral_const_mul, ← angleAnisotropicLength_def, ← gflow.Ls_def]
      _ ≤ (L₁ * (ε / (2 * (L₁ * gflow.Ls 0 + 1)))) * gflow.Ls 0 :=
          mul_le_mul_of_nonneg_left (gflow.antitoneOn_Ls le_rfl ht_nn ht_nn) (by positivity)
      _ < ε := by
          have hprod : 0 ≤ L₁ * gflow.Ls 0 := mul_nonneg hL₁_nn hLs0_pos.le
          rw [mul_assoc, mul_comm _ (gflow.Ls 0), ← mul_assoc, mul_div_assoc',
            div_lt_iff₀ (by positivity)]
          nlinarith
  have hlam_rpow : Tendsto (fun t ↦ (gflow.lam t) ^ (1 / α)) atTop (𝓝 gflow.limitCurvature) := by
    refine (hprod_lim.div gflow.tendsto_Ls_anisotropicLengthLimit hLs_lim.ne').congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    change (gflow.lam t ^ (1 / α) * gflow.Ls t) / gflow.Ls t = _
    rw [mul_div_cancel_right₀ _ (gflow.Ls_pos ht).ne']
  refine (((continuousAt_id.rpow_const
    (Or.inl (gflow.limitCurvature_pos hLs_lim).ne')).tendsto).comp
    hlam_rpow).congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  dsimp only [Function.comp_def, id_eq]
  rw [← Real.rpow_mul (gflow.lam_pos ht).le, one_div_mul_cancel gflow.hα_pos.ne', Real.rpow_one]

private lemma uniform_v_sub_const_tendsto_zero (hLs_lim : 0 < gflow.anisotropicLengthLimit)
    (k : ℕ) :
    ∀ ε > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∀ θ : ℝ,
      |iteratedDeriv k (fun θ' ↦ gflow.v θ' t - gflow.limitCurvature ^ α) θ| ≤ ε := by
  cases k with
  | zero =>
    intro ε hε
    obtain ⟨T₁, hT₁_nn, hT₁⟩ :=
      gflow.uniform_v_sub_lam_tendsto_zero hLs_lim 0 (ε / 2) (half_pos hε)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (gflow.lam_tendsto_const hLs_lim) (ε / 2)
      (half_pos hε)
    refine ⟨max T₁ T₂, le_max_of_le_left hT₁_nn, fun t ht θ ↦ ?_⟩
    simp only [iteratedDeriv_zero]
    have h1 := hT₁ t ((le_max_left _ _).trans ht) θ; simp only [iteratedDeriv_zero] at h1
    have h2 := hT₂ t ((le_max_right _ _).trans ht); rw [Real.dist_eq] at h2
    calc |gflow.v θ t - gflow.limitCurvature ^ α|
        = |(gflow.v θ t - gflow.lam t) + (gflow.lam t - gflow.limitCurvature ^ α)| := by ring_nf
      _ ≤ |gflow.v θ t - gflow.lam t| + |gflow.lam t - gflow.limitCurvature ^ α| := abs_add_le _ _
      _ ≤ ε := by linarith
  | succ k =>
    intro ε hε
    obtain ⟨T₀, hT₀_nn, hT₀⟩ := gflow.uniform_v_sub_lam_tendsto_zero hLs_lim (k + 1) ε hε
    refine ⟨T₀, hT₀_nn, fun t ht θ ↦ ?_⟩
    have ht_nn : t ∈ Ici 0 := hT₀_nn.trans ht
    rw [iteratedDeriv_sub_const_eq (gflow.v_slice_smooth ht_nn) _ (by omega),
      ← iteratedDeriv_sub_const_eq (gflow.v_slice_smooth ht_nn) (gflow.lam t) (by omega)]
    exact hT₀ t ht θ

/-- Smooth `C^k` convergence `v(·, t) → C_*^α`. -/
lemma Ck_v_tendsto_const (hLs_lim : 0 < gflow.anisotropicLengthLimit) (k : ℕ) :
    Tendsto (fun t ↦ sSup {‖iteratedDeriv k
      (fun θ' ↦ gflow.v θ' t - gflow.limitCurvature ^ α) θ‖ | θ : ℝ}) atTop (𝓝 0) :=
  tendsto_sSup_zero_of_uniform_bound (gflow.uniform_v_sub_const_tendsto_zero hLs_lim k)

/-! ### 4. Smooth convergence of translated curves and area identity (`Proposition 5.1`) -/

private lemma exists_iteratedDeriv_v_rpow_bound (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∀ k : ℕ, ∀ q : ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ : ℝ, ∀ t ∈ Ici 0, |iteratedDeriv k (fun θ' ↦ (gflow.v θ' t) ^ q) θ| ≤ M := by
  obtain ⟨c_v, C_v, _, hcv_pos, _, _, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q; cases k with
    | zero =>
      refine ⟨max (c_v ^ q) (C_v ^ q),
        (Real.rpow_pos_of_pos hcv_pos q).le.trans (le_max_left _ _), fun θ t ht ↦ ?_⟩
      simp only [iteratedDeriv_zero]
      rw [abs_of_pos (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) q)]
      rcases le_or_gt 0 q with hq | hq
      · exact (Real.rpow_le_rpow (gflow.v_pos θ t ht).le (hv_bd θ t ht).2.1 hq).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hcv_pos (hv_bd θ t ht).1 hq.le).trans (le_max_left _ _)
    | succ n =>
      choose M_arr hM_nn hM_bd using fun i : Fin (n + 1) ↦ ih i.1 i.2 (q - 1)
      choose N_arr hN_nn hN_bd using fun i : Fin (n + 1) ↦
        gflow.exists_iteratedDeriv_v_bound hLs_lim (n - i.1 + 1)
      refine ⟨|q| * ∑ i : Fin (n + 1), (n.choose i.1 : ℝ) * M_arr i * N_arr i,
        mul_nonneg (abs_nonneg q) (Finset.sum_nonneg fun i _ ↦ by
          have := hM_nn i; have := hN_nn i; positivity), fun θ t ht ↦ ?_⟩
      have hvs := gflow.v_slice_smooth ht
      let f₁ : ℝ → ℝ := fun y ↦ (gflow.v y t) ^ (q - 1)
      let f₂ : ℝ → ℝ := deriv (fun y ↦ gflow.v y t)
      have hf₁_at : ContDiffAt ℝ (↑n) f₁ θ :=
        (contDiffAt_rpow_of_ne hvs.contDiffAt (gflow.v_pos _ _ ht).ne').of_le
          (by simp : (↑n : WithTop ℕ∞) ≤ ∞)
      have hf₂_sm : ContDiff ℝ ∞ f₂ := by
        simpa only [f₂, Function.iterate_one] using hvs.iterate_deriv 1
      have hd_eq : deriv (fun y ↦ (gflow.v y t) ^ q) = fun y ↦ q * (f₁ y * f₂ y) :=
        funext fun y ↦ by
        rw [(((hvs.differentiable (by simp) y).hasDerivAt).rpow_const (p := q)
          (Or.inl (gflow.v_pos y t ht).ne')).deriv]; dsimp only [f₁, f₂]; ring
      rw [iteratedDeriv_succ', hd_eq, iteratedDeriv_const_mul q (hf₁_at.mul
        (hf₂_sm.contDiffAt.of_le (by simp : (↑n : WithTop ℕ∞) ≤ ∞))),
        iteratedDeriv_fun_mul hf₁_at (hf₂_sm.contDiffAt.of_le (by simp : (↑n : WithTop ℕ∞) ≤ ∞)),
        ← Fin.sum_univ_eq_sum_range, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (abs_nonneg q)
      have hid : iteratedDeriv (n - (i : ℕ)) f₂ θ =
          iteratedDeriv (n - (i : ℕ) + 1) (fun y ↦ gflow.v y t) θ :=
        (congr_fun (iteratedDeriv_succ' (n := n - (i : ℕ)) (f := fun y ↦ gflow.v y t)) θ).symm
      rw [hid, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd i θ t ht) (Nat.cast_nonneg _))
        (hN_bd i θ t ht) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hM_nn i))

private lemma uniform_v_neg_rpow_sub_const_tendsto_zero
    (hLs_lim : 0 < gflow.anisotropicLengthLimit) (k : ℕ) :
    ∀ ε > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∀ θ : ℝ,
      |iteratedDeriv k (fun θ' ↦ (gflow.v θ' t) ^ (-1 / α) - gflow.limitCurvature⁻¹) θ| ≤
        ε := by
  have hC_pos : 0 < gflow.limitCurvature := gflow.limitCurvature_pos hLs_lim
  obtain ⟨c_v, C_v, _, hcv_pos, _, _, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  induction k with
  | zero =>
    set Cα : ℝ := gflow.limitCurvature ^ α
    have hCα_inv : Cα ^ (-1 / α) = gflow.limitCurvature⁻¹ := by
      dsimp only [Cα]
      rw [← Real.rpow_mul hC_pos.le, show α * (-1 / α) = (-1 : ℝ) by field_simp [gflow.hα_pos.ne'],
        Real.rpow_neg_one]
    set a_lo : ℝ := min c_v Cα; set b_hi : ℝ := max C_v Cα
    set L_r : ℝ := |-1 / α| * max (a_lo ^ (-1 / α - 1)) (b_hi ^ (-1 / α - 1))
    intro ε hε
    obtain ⟨T₀, hT₀_nn, hT₀⟩ :=
      gflow.uniform_v_sub_const_tendsto_zero hLs_lim 0 (ε / (L_r + 1)) (by positivity)
    refine ⟨T₀, hT₀_nn, fun t ht θ ↦ ?_⟩
    have ht_nn : t ∈ Ici 0 := hT₀_nn.trans ht
    simp only [iteratedDeriv_zero]; rw [← hCα_inv]
    have hlip := rpow_abs_sub_le (lt_min hcv_pos (Real.rpow_pos_of_pos hC_pos _)) (-1 / α)
      (gflow.v θ t) ⟨(min_le_left _ _).trans (hv_bd θ t ht_nn).1,
        (hv_bd θ t ht_nn).2.1.trans (le_max_left _ _)⟩
      Cα ⟨min_le_right _ _, le_max_right _ _⟩
    have h0 := hT₀ t ht θ; simp only [iteratedDeriv_zero] at h0
    calc |(gflow.v θ t) ^ (-1 / α) - Cα ^ (-1 / α)| ≤ L_r * |gflow.v θ t - Cα| := hlip
      _ ≤ L_r * (ε / (L_r + 1)) := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  | succ n ih =>
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := gflow.exists_iteratedDeriv_v_rpow_bound hLs_lim (n + 2) (-1 / α)
    simp_rw [iteratedDeriv_succ]
    refine uniform_deriv_tendsto_zero_of_unif_and_d2_bound
      (f := fun t θ ↦ iteratedDeriv n
        (fun θ' ↦ (gflow.v θ' t) ^ (-1 / α) - gflow.limitCurvature⁻¹) θ)
      (fun t ht ↦ by
        simp_rw [iteratedDeriv_eq_iterate]
        exact ((contDiff_rpow_of_pos (gflow.v_slice_smooth ht)
          (fun θ ↦ gflow.v_pos θ t ht) (-1 / α)).sub contDiff_const).iterate_deriv n)
      ih ⟨M₂, hM₂_nn, fun θ t ht ↦ ?_⟩
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, iteratedDeriv_sub_const_eq
      (contDiff_rpow_of_pos (gflow.v_slice_smooth ht) (fun θ ↦ gflow.v_pos θ t ht) (-1 / α))
      _ (by omega)]
    exact hM₂ θ t ht

private lemma exists_iteratedDeriv_periodic_bound {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ}
    (hg_sm : ContDiff ℝ ∞ g) (hg_per : Periodic g (period m)) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, |iteratedDeriv k g θ| ≤ M := by
  have hP_pos : 0 < period m := period_pos hm
  have hk_sm : ContDiff ℝ ∞ (iteratedDeriv k g) := by
    simp_rw [iteratedDeriv_eq_iterate]; exact hg_sm.iterate_deriv k
  obtain ⟨θ₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP_pos.le) hk_sm.continuous.abs.continuousOn
  refine ⟨|iteratedDeriv k g θ₀|, abs_nonneg _, fun θ ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := (periodic_iteratedDeriv_global hg_per k).exists_mem_Ico hP_pos θ 0
  rw [zero_add] at hy; rw [hy_eq]; exact hmax (Ico_subset_Icc_self hy)

private lemma iteratedDeriv_fin2_apply {Z : ℝ → EuclideanSpace ℝ (Fin 2)} (hZ : ContDiff ℝ ∞ Z)
    (k : ℕ) (θ : ℝ) (i : Fin 2) :
    iteratedDeriv k Z θ i = iteratedDeriv k (fun r ↦ Z r i) θ := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hZ' : ContDiff ℝ ∞ (iteratedDeriv k Z) := by
      simpa [iteratedDeriv_eq_iterate] using hZ.iterate_deriv k
    have hd : HasDerivAt (fun r ↦ iteratedDeriv k Z r i) (deriv (iteratedDeriv k Z) θ i) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ
        ((hZ'.differentiable (by simp) θ).hasDerivAt)
    have heq : (fun r ↦ iteratedDeriv k Z r i) = iteratedDeriv k (fun r ↦ Z r i) := funext ih
    rw [← heq, hd.deriv]

private lemma norm_fin2_le (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ≤ |z 0| + |z 1| := by
  have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 + |z 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  nlinarith [norm_nonneg z, abs_nonneg (z 0), abs_nonneg (z 1)]

private lemma uniform_translated_curve_tendsto_wulff
    (hLs_lim : 0 < gflow.anisotropicLengthLimit) (k : ℕ) :
    ∀ ε > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ∀ θ : ℝ,
      ‖iteratedDeriv k (fun θ' ↦ (gflow.X θ' t - gflow.X 0 t) -
        gflow.limitCurvature⁻¹ • (a.wulffCurve θ' - a.wulffCurve 0)) θ‖ ≤ ε := by
  have hP_pos : 0 < period m := period_pos gflow.hm
  let Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t θ' ↦
    (gflow.X θ' t - gflow.X 0 t) - gflow.limitCurvature⁻¹ • (a.wulffCurve θ' - a.wulffCurve 0)
  have hY_sm : ∀ t ∈ Ici 0, ContDiff ℝ ∞ (Y t) := fun t ht ↦
    ((gflow.X_slice_smooth ht).sub contDiff_const).sub
      ((a.wulffCurve_smooth.sub contDiff_const).const_smul _)
  have hY_per : ∀ t ∈ Ici 0, Periodic (Y t) (period m) := fun t ht θ ↦ by
    dsimp only [Y]
    rw [show gflow.X (θ + period m) t = gflow.X θ t from gflow.X_periodic t ht θ,
      show a.wulffCurve (θ + period m) = a.wulffCurve θ from a.wulffCurve_periodic θ]
  have hY_deriv : ∀ t ∈ Ici 0, ∀ θ, deriv (Y t) θ =
      (a.φ θ * ((gflow.v θ t) ^ (-1 / α) - gflow.limitCurvature⁻¹)) • unitTangent θ :=
    fun t ht θ ↦ by
      have hdX : HasDerivAt (fun θ' ↦ gflow.X θ' t - gflow.X 0 t)
          ((a.φ θ / (gflow.v θ t) ^ (1 / α)) • unitTangent θ) θ := by
        have h1 := ((gflow.X_slice_smooth ht).differentiable (by simp) θ).hasDerivAt
        rw [gflow.X_tangent θ t ht] at h1; exact h1.sub_const (gflow.X 0 t)
      have hdW : HasDerivAt (fun θ' ↦ gflow.limitCurvature⁻¹ • (a.wulffCurve θ' - a.wulffCurve 0))
          ((gflow.limitCurvature⁻¹ * a.φ θ) • unitTangent θ) θ := by
        convert ((a.hasDerivAt_wulffCurve θ).sub_const (a.wulffCurve 0)).const_smul
          gflow.limitCurvature⁻¹ using 1; rw [smul_smul]
      have hsub : deriv (Y t) θ = _ := (hdX.sub hdW).deriv
      rw [hsub, show (gflow.v θ t) ^ (-1 / α) = ((gflow.v θ t) ^ (1 / α))⁻¹ by
          rw [neg_div, Real.rpow_neg (gflow.v_pos θ t ht).le],
        div_eq_mul_inv, ← sub_smul]
      congr 1; ring
  cases k with
  | zero =>
    obtain ⟨_, φ_max, _, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
    have hφ_max_pos : 0 < φ_max := (a.φ_pos 0).trans_le (hφ_bounds 0).2
    intro ε hε
    obtain ⟨T₀, hT₀_nn, hT₀⟩ := gflow.uniform_v_neg_rpow_sub_const_tendsto_zero hLs_lim 0
      (ε / (period m * φ_max + 1)) (by positivity)
    refine ⟨T₀, hT₀_nn, fun t ht θ ↦ ?_⟩
    have ht_nn : t ∈ Ici 0 := hT₀_nn.trans ht
    obtain ⟨y, hy, hy_eq⟩ := (hY_per t ht_nn).exists_mem_Ico hP_pos θ 0; rw [zero_add] at hy
    simp only [iteratedDeriv_zero]; change ‖Y t θ‖ ≤ ε; rw [hy_eq]
    have hftc : (∫ r in (0 : ℝ)..y, deriv (Y t) r) = Y t y - Y t 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ ((hY_sm t ht_nn).differentiable (by simp) r).hasDerivAt)
        (((hY_sm t ht_nn).iterate_deriv 1).continuous.intervalIntegrable _ _)
    rw [show Y t 0 = 0 by simp [Y], sub_zero] at hftc
    have hpt : ∀ r : ℝ, ‖deriv (Y t) r‖ ≤ φ_max * (ε / (period m * φ_max + 1)) := fun r ↦ by
      have hφr : 0 < a.φ r := a.φ_pos r
      have h0 := hT₀ t ht r; simp only [iteratedDeriv_zero] at h0
      rw [hY_deriv t ht_nn r, norm_smul, Real.norm_eq_abs, norm_unitTangent, mul_one, abs_mul,
        abs_of_pos hφr]
      exact mul_le_mul (hφ_bounds r).2 h0 (abs_nonneg _) hφ_max_pos.le
    calc ‖Y t y‖ ≤ ∫ r in (0 : ℝ)..y, ‖deriv (Y t) r‖ := by
          rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hy.1
      _ ≤ ∫ _ in (0 : ℝ)..y, φ_max * (ε / (period m * φ_max + 1)) :=
          intervalIntegral.integral_mono_on hy.1
            (((hY_sm t ht_nn).iterate_deriv 1).continuous.norm.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun r _ ↦ hpt r
      _ = y * (φ_max * (ε / (period m * φ_max + 1))) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ period m * (φ_max * (ε / (period m * φ_max + 1))) :=
          mul_le_mul_of_nonneg_right hy.2.le (by positivity)
      _ ≤ ε := by rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  | succ n =>
    have hφT_sm : ∀ i : Fin 2, ContDiff ℝ ∞ (fun r ↦ a.φ r * unitTangent r i) := fun i ↦
      a.φ_smooth.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_unitTangent)
    have hφT_per : ∀ i : Fin 2, Periodic (fun r ↦ a.φ r * unitTangent r i) (period m) :=
      fun i r ↦ by dsimp only; rw [a.φ_periodic r, unitTangent_periodic m r]
    choose M_arr hM_nn hM_bd using fun i : Fin 2 ↦ fun j : Fin (n + 1) ↦
      exists_iteratedDeriv_periodic_bound gflow.hm (hφT_sm i) (hφT_per i) j.1
    intro ε hε
    let δ_fn : Fin 2 → Fin (n + 1) → ℝ := fun i j ↦
      ε / (2 * ((n : ℝ) + 1) * ((n.choose j.1 : ℝ) * M_arr i j + 1))
    choose T_arr hT_nn hT_bd using fun i : Fin 2 ↦ fun j : Fin (n + 1) ↦
      gflow.uniform_v_neg_rpow_sub_const_tendsto_zero hLs_lim (n - j.1) (δ_fn i j)
        (by have := hM_nn i j; positivity)
    set T₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin 2 × Fin (n + 1) ↦ T_arr p.1 p.2
    have hT₀_nn : 0 ≤ T₀ := (hT_nn 0 ⟨0, Nat.succ_pos n⟩).trans (Finset.le_sup'
      (f := fun p : Fin 2 × Fin (n + 1) ↦ T_arr p.1 p.2)
      (Finset.mem_univ ((0 : Fin 2), ⟨0, Nat.succ_pos n⟩)))
    refine ⟨T₀, hT₀_nn, fun t ht θ ↦ ?_⟩
    have ht_nn : t ∈ Ici 0 := hT₀_nn.trans ht
    change ‖iteratedDeriv (n + 1) (Y t) θ‖ ≤ ε; rw [iteratedDeriv_succ']
    have hdY_sm : ContDiff ℝ ∞ (deriv (Y t)) := by
      simpa only [Function.iterate_one] using (hY_sm t ht_nn).iterate_deriv 1
    have hcomp_bound : ∀ i : Fin 2, |iteratedDeriv n (deriv (Y t)) θ i| ≤ ε / 2 := fun i ↦ by
      rw [iteratedDeriv_fin2_apply hdY_sm]
      have hfun : (fun r ↦ deriv (Y t) r i) = fun r ↦ (a.φ r * unitTangent r i) *
          ((gflow.v r t) ^ (-1 / α) - gflow.limitCurvature⁻¹) := funext fun r ↦ by
        rw [hY_deriv t ht_nn r]; simp [smul_eq_mul]; ring
      have hcd2 : ContDiff ℝ ∞ (fun r ↦ (gflow.v r t) ^ (-1 / α) - gflow.limitCurvature⁻¹) :=
        (contDiff_rpow_of_pos (gflow.v_slice_smooth ht_nn) (fun r ↦ gflow.v_pos r t ht_nn)
          (-1 / α)).sub contDiff_const
      rw [hfun, iteratedDeriv_fun_mul
          ((hφT_sm i).contDiffAt.of_le (by simp : (↑n : WithTop ℕ∞) ≤ ∞))
          (hcd2.contDiffAt.of_le (by simp : (↑n : WithTop ℕ∞) ≤ ∞)),
        ← Fin.sum_univ_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin (n + 1),
          |(n.choose j.1 : ℝ) * iteratedDeriv j.1 (fun r ↦ a.φ r * unitTangent r i) θ *
            iteratedDeriv (n - j.1)
              (fun r ↦ (gflow.v r t) ^ (-1 / α) - gflow.limitCurvature⁻¹) θ| ≤
          ε / (2 * ((n : ℝ) + 1)) := fun j ↦ by
        have ht_ge : T_arr i j ≤ t := (Finset.le_sup'
          (f := fun p : Fin 2 × Fin (n + 1) ↦ T_arr p.1 p.2) (Finset.mem_univ (i, j))).trans ht
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (n.choose j.1 : ℝ) * |iteratedDeriv j.1 (fun r ↦ a.φ r * unitTangent r i) θ| *
              |iteratedDeriv (n - j.1)
                (fun r ↦ (gflow.v r t) ^ (-1 / α) - gflow.limitCurvature⁻¹) θ|
            ≤ ((n.choose j.1 : ℝ) * M_arr i j) * δ_fn i j :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd i j θ) (Nat.cast_nonneg _))
                (hT_bd i j t ht_ge θ) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hM_nn i j))
          _ ≤ ε / (2 * ((n : ℝ) + 1)) := by
              dsimp only [δ_fn]
              have hden : 0 < 2 * ((n : ℝ) + 1) * ((n.choose j.1 : ℝ) * M_arr i j + 1) := by
                have := hM_nn i j; positivity
              rw [mul_div_assoc', div_le_div_iff₀ hden (by positivity)]
              have := hM_nn i j
              nlinarith [show 0 ≤ (n.choose j.1 : ℝ) * M_arr i j by positivity,
                show 0 ≤ 2 * ((n : ℝ) + 1) * ε by positivity]
      calc (∑ j : Fin (n + 1), |(n.choose j.1 : ℝ) *
            iteratedDeriv j.1 (fun r ↦ a.φ r * unitTangent r i) θ *
            iteratedDeriv (n - j.1)
              (fun r ↦ (gflow.v r t) ^ (-1 / α) - gflow.limitCurvature⁻¹) θ|)
          ≤ ∑ _ : Fin (n + 1), ε / (2 * ((n : ℝ) + 1)) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    exact (norm_fin2_le _).trans (by linarith [hcomp_bound 0, hcomp_bound 1])

/-- Smooth `C^k` convergence of translated curves `X(·, t) - X(0, t)` to `C_*⁻¹ (∂W_σ - ∂W_σ(0))`.
-/
lemma Ck_translated_curve_tendsto_wulff (hLs_lim : 0 < gflow.anisotropicLengthLimit) (k : ℕ) :
    Tendsto (fun t ↦ sSup {‖iteratedDeriv k
      (fun θ' ↦ (gflow.X θ' t - gflow.X 0 t) -
        gflow.limitCurvature⁻¹ • (a.wulffCurve θ' - a.wulffCurve 0)) θ‖ | θ : ℝ})
      atTop (𝓝 0) :=
  tendsto_sSup_zero_of_uniform_bound (gflow.uniform_translated_curve_tendsto_wulff hLs_lim k)

private lemma signedArea_sub_const_of_tangential {m : ℕ} (p₀ : EuclideanSpace ℝ (Fin 2))
    {Z : ℝ → EuclideanSpace ℝ (Fin 2)} (hZ : ContDiff ℝ 1 Z) (hper : Periodic Z (period m))
    {ρ : ℝ → ℝ} (hρ_nn : ∀ θ, 0 ≤ ρ θ) (hZ_tan : ∀ θ, deriv Z θ = ρ θ • unitTangent θ) :
    signedArea m (fun θ ↦ Z θ - p₀) = signedArea m Z := by
  have hderiv : ∀ θ, deriv (fun θ' ↦ Z θ' - p₀) θ = deriv Z θ := fun θ ↦
    (((hZ.differentiable one_ne_zero θ).hasDerivAt).sub_const p₀).deriv
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p₀ 1, -p₀ 0]
  have hq₀_id : ∀ θ, inner ℝ p₀ (innerNormal θ) * ρ θ = inner ℝ q₀ (deriv Z θ) := fun θ ↦ by
    rw [hZ_tan θ, real_inner_smul_right, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, show q₀ 0 = p₀ 1 from rfl, show q₀ 1 = -p₀ 0 from rfl]
    simp only [innerNormal_zero, innerNormal_one, unitTangent_zero, unitTangent_one,
      RCLike.inner_apply, conj_trivial]; ring
  have hftc : (∫ θ in (0 : ℝ)..period m, inner ℝ q₀ (deriv Z θ)) = 0 := by
    have hd : ∀ θ, HasDerivAt (fun x ↦ inner ℝ q₀ (Z x)) (inner ℝ q₀ (deriv Z θ)) θ := fun θ ↦
      ((hasDerivAt_const θ q₀).inner ℝ ((hZ.differentiable one_ne_zero θ).hasDerivAt)).congr_deriv
        (by simp)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      ((continuous_const.inner (hZ.continuous_deriv le_rfl)).intervalIntegrable 0 (period m))
    rw [hint, show Z (period m) = Z 0 by simpa using hper 0, sub_self]
  rw [signedArea_def, signedArea_def]; congr 1
  have hsub_int : (∫ θ in (0 : ℝ)..period m,
        inner ℝ (Z θ - p₀) (innerNormal θ) * ‖deriv (fun θ' ↦ Z θ' - p₀) θ‖) =
      (∫ θ in (0 : ℝ)..period m, inner ℝ (Z θ) (innerNormal θ) * ‖deriv Z θ‖) -
        (∫ θ in (0 : ℝ)..period m, inner ℝ q₀ (deriv Z θ)) := by
    rw [← intervalIntegral.integral_sub
        (f := fun θ ↦ inner ℝ (Z θ) (innerNormal θ) * ‖deriv Z θ‖)
        (g := fun θ ↦ inner ℝ q₀ (deriv Z θ))
        (((hZ.continuous.inner contDiff_innerNormal.continuous).mul
          (hZ.continuous_deriv le_rfl).norm).intervalIntegrable _ _)
        ((continuous_const.inner (hZ.continuous_deriv le_rfl)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hderiv θ, hZ_tan θ, norm_smul, Real.norm_of_nonneg (hρ_nn θ), norm_unitTangent, mul_one,
      ← hZ_tan θ, inner_sub_left, ← hq₀_id θ]; ring
  rw [hsub_int, hftc, sub_zero]

private lemma signedArea_smul_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {Z : ℝ → EuclideanSpace ℝ (Fin 2)} (hZ : ContDiff ℝ 1 Z) :
    signedArea m (fun θ ↦ c • Z θ) = c ^ 2 * signedArea m Z := by
  rw [signedArea_def, signedArea_def]
  have hcongr : (fun θ ↦ inner ℝ (c • Z θ) (innerNormal θ) * ‖deriv (fun θ' ↦ c • Z θ') θ‖) =
      fun θ ↦ c ^ 2 * (inner ℝ (Z θ) (innerNormal θ) * ‖deriv Z θ‖) := funext fun θ ↦ by
    have hd : deriv (fun θ' ↦ c • Z θ') θ = c • deriv Z θ :=
      (((hZ.differentiable one_ne_zero θ).hasDerivAt).const_smul c).deriv
    rw [hd, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

/-- Limiting area identity `A(0) = |W_σ| / C_*^2 > 0`. -/
lemma area_eq_wulffArea_div_sq (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    gflow.A 0 = a.wulffArea / gflow.limitCurvature ^ 2 ∧
      0 < gflow.A 0 ∧
      gflow.limitCurvature = Real.sqrt (a.wulffArea / gflow.A 0) := by
  have hP_pos : 0 < period m := period_pos gflow.hm
  have hC_pos : 0 < gflow.limitCurvature := gflow.limitCurvature_pos hLs_lim
  let W₀ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ gflow.limitCurvature⁻¹ • (a.wulffCurve θ - a.wulffCurve 0)
  have hW₀_sm : ContDiff ℝ ∞ W₀ := (a.wulffCurve_smooth.sub contDiff_const).const_smul _
  obtain ⟨θ_w, _, hmax_w⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hP_pos.le) hW₀_sm.continuous.norm.continuousOn
  set M_W : ℝ := ‖W₀ θ_w‖
  have hMW_nn : 0 ≤ M_W := norm_nonneg _
  have hW₀_bd : ∀ θ : ℝ, ‖W₀ θ‖ ≤ M_W := fun θ ↦ by
    obtain ⟨y, hy, hy_eq⟩ := (show Periodic W₀ (period m) from fun r ↦ by
      dsimp only [W₀]; rw [a.wulffCurve_periodic r]).exists_mem_Ico hP_pos θ 0
    rw [zero_add] at hy; rw [hy_eq]; exact hmax_w (Ico_subset_Icc_self hy)
  obtain ⟨_, φ_max, _, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  set M_dW : ℝ := gflow.limitCurvature⁻¹ * φ_max
  have hMdW_nn : 0 ≤ M_dW := mul_nonneg (inv_nonneg.mpr hC_pos.le)
    ((a.φ_pos 0).le.trans (hφ_bounds 0).2)
  have hdW₀_bd : ∀ θ : ℝ, ‖deriv W₀ θ‖ ≤ M_dW := fun θ ↦ by
    have hφθ : 0 < a.φ θ := a.φ_pos θ
    have hd : deriv W₀ θ = (gflow.limitCurvature⁻¹ * a.φ θ) • unitTangent θ := by
      have h1 := ((a.hasDerivAt_wulffCurve θ).sub_const (a.wulffCurve 0)).const_smul
        gflow.limitCurvature⁻¹
      convert h1.deriv using 1; rw [smul_smul]
    rw [hd, norm_smul, Real.norm_eq_abs, norm_unitTangent, mul_one,
      abs_of_pos (mul_pos (inv_pos.mpr hC_pos) hφθ)]
    exact mul_le_mul_of_nonneg_left (hφ_bounds θ).2 (inv_nonneg.mpr hC_pos.le)
  have hAW₀ : signedArea m W₀ = a.wulffArea / gflow.limitCurvature ^ 2 := by
    have hW1 := signedArea_smul_nonneg (m := m) (Z := fun θ ↦ a.wulffCurve θ - a.wulffCurve 0)
      (inv_nonneg.mpr hC_pos.le) ((a.wulffCurve_smooth.of_le (by simp)).sub contDiff_const)
    have hW2 := signedArea_sub_const_of_tangential (a.wulffCurve 0)
      (a.wulffCurve_smooth.of_le (by simp)) a.wulffCurve_periodic
      (fun θ ↦ (a.φ_pos θ).le) (fun θ ↦ (a.hasDerivAt_wulffCurve θ).deriv)
    change signedArea m (fun θ ↦ gflow.limitCurvature⁻¹ • (a.wulffCurve θ - a.wulffCurve 0)) = _
    rw [hW1, hW2, signedArea_wulffCurve]; ring
  have hA0_eq : gflow.A 0 = a.wulffArea / gflow.limitCurvature ^ 2 := by
    by_contra hne
    set η : ℝ := |gflow.A 0 - a.wulffArea / gflow.limitCurvature ^ 2|
    have hη_pos : 0 < η := abs_pos.mpr (sub_ne_zero.mpr hne)
    set δ : ℝ := min 1 (η / ((1 / 2 : ℝ) * period m * (M_dW + 1 + M_W) + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨T₀, hT₀_nn, hT₀⟩ := gflow.uniform_translated_curve_tendsto_wulff hLs_lim 0 δ hδ_pos
    obtain ⟨T₁, hT₁_nn, hT₁⟩ := gflow.uniform_translated_curve_tendsto_wulff hLs_lim 1 δ hδ_pos
    set t : ℝ := max T₀ T₁; have ht_nn : t ∈ Ici 0 := hT₀_nn.trans (le_max_left _ _)
    let X₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ gflow.X θ t - gflow.X 0 t
    have hX₁_sm : ContDiff ℝ 1 X₁ :=
      ((gflow.X_slice_smooth ht_nn).of_le (by simp)).sub contDiff_const
    have hAX₁ : signedArea m X₁ = gflow.A 0 := by
      have h1 := signedArea_sub_const_of_tangential (gflow.X 0 t)
        ((gflow.X_slice_smooth ht_nn).of_le (by simp)) (gflow.X_periodic t ht_nn)
        (fun θ ↦ div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (gflow.v_pos θ t ht_nn).le _))
        (fun θ ↦ gflow.X_tangent θ t ht_nn)
      rw [← gflow.area_preserved ht_nn, gflow.A_def, ← h1]
    have hpt_bd : ∀ θ : ℝ, |inner ℝ (X₁ θ) (innerNormal θ) * ‖deriv X₁ θ‖ -
          inner ℝ (W₀ θ) (innerNormal θ) * ‖deriv W₀ θ‖| ≤ (M_dW + 1 + M_W) * δ := fun θ ↦ by
      have h0 : ‖X₁ θ - W₀ θ‖ ≤ δ := by
        simpa [iteratedDeriv_zero, X₁, W₀] using hT₀ t (le_max_left _ _) θ
      have h1 : ‖deriv X₁ θ - deriv W₀ θ‖ ≤ δ := by
        have hdiff_sub : deriv (fun θ' ↦ X₁ θ' - W₀ θ') θ = deriv X₁ θ - deriv W₀ θ :=
          deriv_sub (hX₁_sm.differentiable one_ne_zero θ) (hW₀_sm.differentiable (by simp) θ)
        simpa [iteratedDeriv_one, hdiff_sub, X₁, W₀] using hT₁ t (le_max_right _ _) θ
      have hdX₁_le : ‖deriv X₁ θ‖ ≤ M_dW + 1 := calc
        ‖deriv X₁ θ‖ = ‖deriv W₀ θ + (deriv X₁ θ - deriv W₀ θ)‖ := by congr 1; abel
        _ ≤ ‖deriv W₀ θ‖ + ‖deriv X₁ θ - deriv W₀ θ‖ := norm_add_le _ _
        _ ≤ M_dW + δ := add_le_add (hdW₀_bd θ) h1
        _ ≤ M_dW + 1 := by
            linarith [min_le_left (1 : ℝ) (η / ((1 / 2 : ℝ) * period m * (M_dW + 1 + M_W) + 1))]
      have hsplit : inner ℝ (X₁ θ) (innerNormal θ) * ‖deriv X₁ θ‖ -
            inner ℝ (W₀ θ) (innerNormal θ) * ‖deriv W₀ θ‖ =
          inner ℝ (X₁ θ - W₀ θ) (innerNormal θ) * ‖deriv X₁ θ‖ +
            inner ℝ (W₀ θ) (innerNormal θ) * (‖deriv X₁ θ‖ - ‖deriv W₀ θ‖) := by
        rw [inner_sub_left (x := X₁ θ) (y := W₀ θ)]; ring
      have ha1 : |inner ℝ (X₁ θ - W₀ θ) (innerNormal θ)| ≤ ‖X₁ θ - W₀ θ‖ := by
        simpa [norm_innerNormal, mul_one] using abs_real_inner_le_norm (X₁ θ - W₀ θ) (innerNormal θ)
      have ha2 : |inner ℝ (W₀ θ) (innerNormal θ)| ≤ ‖W₀ θ‖ := by
        simpa [norm_innerNormal, mul_one] using abs_real_inner_le_norm (W₀ θ) (innerNormal θ)
      rw [hsplit]; calc
        |inner ℝ (X₁ θ - W₀ θ) (innerNormal θ) * ‖deriv X₁ θ‖ +
            inner ℝ (W₀ θ) (innerNormal θ) * (‖deriv X₁ θ‖ - ‖deriv W₀ θ‖)|
          ≤ |inner ℝ (X₁ θ - W₀ θ) (innerNormal θ)| * ‖deriv X₁ θ‖ +
              |inner ℝ (W₀ θ) (innerNormal θ)| * |‖deriv X₁ θ‖ - ‖deriv W₀ θ‖| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)])
        _ ≤ ‖X₁ θ - W₀ θ‖ * (M_dW + 1) + ‖W₀ θ‖ * ‖deriv X₁ θ - deriv W₀ θ‖ :=
            add_le_add (mul_le_mul ha1 hdX₁_le (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul ha2 (abs_norm_sub_norm_le _ _) (abs_nonneg _) (norm_nonneg _))
        _ ≤ δ * (M_dW + 1) + M_W * δ :=
            add_le_add (mul_le_mul_of_nonneg_right h0 (by positivity))
              (mul_le_mul (hW₀_bd θ) h1 (norm_nonneg _) hMW_nn)
        _ = (M_dW + 1 + M_W) * δ := by ring
    have hiX₁ : IntervalIntegrable (fun θ ↦ inner ℝ (X₁ θ) (innerNormal θ) * ‖deriv X₁ θ‖)
        volume 0 (period m) := ((hX₁_sm.continuous.inner contDiff_innerNormal.continuous).mul
          (hX₁_sm.continuous_deriv le_rfl).norm).intervalIntegrable _ _
    have hiW₀ : IntervalIntegrable (fun θ ↦ inner ℝ (W₀ θ) (innerNormal θ) * ‖deriv W₀ θ‖)
        volume 0 (period m) := ((hW₀_sm.continuous.inner contDiff_innerNormal.continuous).mul
          (hW₀_sm.continuous_deriv (by simp)).norm).intervalIntegrable _ _
    have hint_diff : |gflow.A 0 - a.wulffArea / gflow.limitCurvature ^ 2| ≤
        (1 / 2 : ℝ) * (period m * ((M_dW + 1 + M_W) * δ)) := by
      rw [← hAX₁, ← hAW₀, signedArea_def, signedArea_def,
        show -(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..period m,
              inner ℝ (X₁ θ) (innerNormal θ) * ‖deriv X₁ θ‖) -
            -(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..period m,
              inner ℝ (W₀ θ) (innerNormal θ) * ‖deriv W₀ θ‖) =
          -(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m,
            (inner ℝ (X₁ θ) (innerNormal θ) * ‖deriv X₁ θ‖ -
              inner ℝ (W₀ θ) (innerNormal θ) * ‖deriv W₀ θ‖) by
          rw [intervalIntegral.integral_sub hiX₁ hiW₀]; ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |∫ θ in (0 : ℝ)..period m, (inner ℝ (X₁ θ) (innerNormal θ) * ‖deriv X₁ θ‖ -
              inner ℝ (W₀ θ) (innerNormal θ) * ‖deriv W₀ θ‖)|
          ≤ ∫ θ in (0 : ℝ)..period m, |inner ℝ (X₁ θ) (innerNormal θ) * ‖deriv X₁ θ‖ -
              inner ℝ (W₀ θ) (innerNormal θ) * ‖deriv W₀ θ‖| := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hP_pos.le
        _ ≤ ∫ _ in (0 : ℝ)..period m, (M_dW + 1 + M_W) * δ :=
            intervalIntegral.integral_mono_on hP_pos.le
              ((((hX₁_sm.continuous.inner contDiff_innerNormal.continuous).mul
                (hX₁_sm.continuous_deriv le_rfl).norm).sub
                ((hW₀_sm.continuous.inner contDiff_innerNormal.continuous).mul
                  (hW₀_sm.continuous_deriv (by simp)).norm)).abs.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun θ _ ↦ hpt_bd θ
        _ = period m * ((M_dW + 1 + M_W) * δ) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hlt_η : (1 / 2 : ℝ) * (period m * ((M_dW + 1 + M_W) * δ)) < η := by
      have hm1 : 0 ≤ (1 / 2 : ℝ) * period m * (M_dW + 1 + M_W) := by positivity
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right 1 (η / ((1 / 2 : ℝ) * period m * (M_dW + 1 + M_W) + 1))) hm1
      have h2 : (1 / 2 : ℝ) * period m * (M_dW + 1 + M_W) *
          (η / ((1 / 2 : ℝ) * period m * (M_dW + 1 + M_W) + 1)) < η := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    dsimp only [η] at hlt_η; linarith
  have hA0_pos : 0 < gflow.A 0 := by
    rw [hA0_eq]; exact div_pos (a.wulffArea_pos gflow.hm) (sq_pos_of_pos hC_pos)
  have hC_sq : a.wulffArea / gflow.A 0 = gflow.limitCurvature ^ 2 := by
    rw [hA0_eq]; field_simp [(a.wulffArea_pos gflow.hm).ne', hC_pos.ne']
  exact ⟨hA0_eq, hA0_pos, ((Real.sqrt_eq_iff_eq_sq
    (div_nonneg (a.wulffArea_pos gflow.hm).le hA0_pos.le) hC_pos.le).mpr hC_sq).symm⟩

/-- Global compactness and smooth convergence to a homothetic Wulff curve: if a smooth locally
convex solution exists on `ℝ × [0, ∞)` and satisfies `L_σ(∞) > 0`, then `v` has uniform two-sided
positive bounds and uniform global bounds on all spatial derivatives `∂_θ^k v`, the dissipation
decays `𝒟(t) → 0`, `λ(t) → C_*^α` and `v(·, t) → C_*^α` in `C^k` for every `k: ℕ`, the translated
curves `X(·, t) - X(0, t)` converge in `C^k` to `C_*⁻¹ (∂W_σ - ∂W_σ(0))`, and `A(0) = |W_σ| / C_*^2
> 0`. -/
theorem global_compactness_and_convergence (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    (∃ c_v C_v : ℝ, 0 < c_v ∧ ∀ θ : ℝ, ∀ t ∈ Ici 0, c_v ≤ gflow.v θ t ∧ gflow.v θ t ≤ C_v) ∧
      (∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
        ∀ θ : ℝ, ∀ t ∈ Ici 0, |iteratedDeriv k (fun θ' ↦ gflow.v θ' t) θ| ≤ M_k) ∧
      Tendsto gflow.dissipation atTop (𝓝 0) ∧
      0 < gflow.limitCurvature ∧
      Tendsto gflow.lam atTop (𝓝 (gflow.limitCurvature ^ α)) ∧
      (∀ k : ℕ, Tendsto (fun t ↦ sSup {‖iteratedDeriv k
        (fun θ' ↦ gflow.v θ' t - gflow.limitCurvature ^ α) θ‖ | θ : ℝ}) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun t ↦ sSup {‖iteratedDeriv k
        (fun θ' ↦ (gflow.X θ' t - gflow.X 0 t) -
          gflow.limitCurvature⁻¹ • (a.wulffCurve θ' - a.wulffCurve 0)) θ‖ | θ : ℝ})
        atTop (𝓝 0)) ∧
      (gflow.A 0 = a.wulffArea / gflow.limitCurvature ^ 2 ∧ 0 < gflow.A 0 ∧
        gflow.limitCurvature = Real.sqrt (a.wulffArea / gflow.A 0)) := by
  obtain ⟨c_v, C_v, _, hcv_pos, _, _, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  exact ⟨⟨c_v, C_v, hcv_pos, fun θ t ht ↦ ⟨(hv_bd θ t ht).1, (hv_bd θ t ht).2.1⟩⟩,
    fun k ↦ gflow.exists_iteratedDeriv_v_bound hLs_lim k,
    gflow.dissipation_tendsto_zero hLs_lim, gflow.limitCurvature_pos hLs_lim,
    gflow.lam_tendsto_const hLs_lim, fun k ↦ gflow.Ck_v_tendsto_const hLs_lim k,
    fun k ↦ gflow.Ck_translated_curve_tendsto_wulff hLs_lim k,
    gflow.area_eq_wulffArea_div_sq hLs_lim⟩

end GlobalAnisotropicGageFlow

end Papers.arxiv_2610_35064

end
