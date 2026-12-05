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

public import Papers.arxiv_2607_05610.ThreeDimCutProfile
public import Papers.arxiv_2607_05610.ExponentialGrowth
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Three-Dimensional Exponential Tumor Expansion

Lifts the large-`\kappa` exponential tumor expansion theorem (`theorem_1_5_3D`, together with its
explicit threshold variants `theorem_1_5_explicit_3D` and `theorem_1_5_remark_3D`) to classical
three-dimensional solutions `IsClassical3DSolution` on `EuclideanSpace ℝ (Fin 3)` via the
`C^{1,1}` boundary-cutoff test profile `cutProfile` and weak parabolic integration by parts.

## Main declarations

* `Papers.arxiv_2607_05610.theorem_1_5_explicit_3D`: cubic volume exponential lower bound,
  divergence `s(t) -> +∞`, and `limsup s(t) = +∞` for any uniform shell-thickness bound
  `\eta \in (0, s(0) - \varepsilon]` and `\kappa \ge \kappa_\star(\eta)`.
* `Papers.arxiv_2607_05610.theorem_1_5_remark_3D`: specialization at
  `\eta = kappaIndepRadiusBound P (s 0) u₀`.
* `Papers.arxiv_2607_05610.theorem_1_5_3D`: existence of a positive threshold `\kappa_\star`
  ensuring `\limsup_{t \to +∞} s(t) = +∞` and `\lim_{t \to +∞} s(t) = +∞` for classical 3D
  solutions.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Theorem `\label{main2}` (Theorem 1.5),
  Remark `\eqref{kopfweoiojiwavnjbhin}` (Remark 1.6), and rotational reduction `line 334` of
  three-dimensional classical solutions `\label{mainfinal1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace Papers.arxiv_2607_05610

private theorem hasInitialBounds_of_invasion_hyp_3D {P : AngiogenesisParams} {κ : ℝ}
    {u₀ : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hsol : IsClassical3DSolution P κ u₀ U s)
    (hu₀_gt : ∀ r ∈ Ioo P.ε (s 0), P.equilDensity < u₀ r)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) : P.HasInitialBounds (s 0) u₀ := by
  have hden_pos : 0 < 1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (by nlinarith [Real.sqrt_pos.mpr P.lam_pos, hsol.ε_lt_s_zero]))
  intro r hr; refine ⟨?_, (hu₀_le r hr).trans ?_⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · rw [(u₀_endpoints_3D hsol).1]; exact (hsurv.1.trans hsurv.2.1).le
    · rcases eq_or_lt_of_le hr.2 with rfl | hgt
      · rw [(u₀_endpoints_3D hsol).2]; exact ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le
      · exact (hu₀_gt r ⟨hlt, hgt⟩).le
  · have hnum_le : 1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)) ≤
        1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_pos.mpr P.lam_pos, hr.2])) 1
    have hmul := mul_le_mul_of_nonneg_left hnum_le
      (div_nonneg hsurv.uOver_sub_uUnder_pos.le hden_pos.le)
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul; linarith

private theorem kappa_mul_sub_lam_div_pos_3D {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {η κ : ℝ} (hκ : kappaStar P η ≤ κ) : 0 < κ * (P.uOver - P.uTilde) - P.lam / P.μ := by
  rw [kappaStar_def] at hκ
  have h2 :=
    (div_le_iff₀ (mul_pos P.μ_pos hsurv.uOver_sub_uTilde_pos)).mp ((le_max_left _ _).trans hκ)
  have h3 : 2 * (P.lam / P.μ) ≤ κ * (P.uOver - P.uTilde) := by
    rw [show 2 * (P.lam / P.μ) = 2 * P.lam / P.μ by ring, div_le_iff₀ P.μ_pos]; linarith
  linarith [div_pos P.lam_pos P.μ_pos]


private theorem err_bound_div_3D {a b k m δ x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hk : 0 < k) (hδ : 0 ≤ δ) (hx : x ≤ δ / (k * m * b)) (hm : 0 < m) :
    a * x ≤ δ / (k * m) := by
  have hm1 := mul_le_mul_of_nonneg_left hx ha
  have h1 : a * (δ / (k * m * b)) = (a / b) * (δ / (k * m)) := by
    field_simp [hb.ne', hk.ne', hm.ne']
  have h2 := mul_le_of_le_one_left (div_nonneg hδ (mul_pos hk hm).le) ((div_le_one hb).mpr hab)
  linarith

private theorem subinterval_step_lower_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} {η t τa τb c₀ ρ S_max C_flux C_strip
      ε_b B_grad δ₂ η₂ : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassical3DSolution P κ u₀ U s)
    (hη : 0 < η) (ht : 0 < t) (hs_gt : ∀ τ ≥ 0, P.ε < s τ) (hs_ge : ∀ τ ≥ 0, η ≤ s τ - P.ε)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    (hh_cont : ContinuousOn (scaledTumorVolume P s) (Icc 0 t))
    (hG_cont : ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * extractedRadialProfile U r τ)
      (Icc 0 t))
    (hS_ge : ∀ τ ∈ Icc 0 t, s τ ≤ S_max) (hρ : 0 < ρ) (hρ_le_eta : 4 * ρ ≤ η)
    (hB_grad : 0 < B_grad)
    (hφ_lip : ∀ r ∈ Icc P.ε (P.ε + η / 2),
      (P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) - P.uUnder ≤ B_grad * (r - P.ε))
    (hC_flux : C_flux = B_grad / η +
      (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η))
    (hC_strip : C_strip = 2 * P.uOver + P.lam * S_max ^ 2 * P.uOver + P.Γ * P.uB * S_max ^ 2)
    (hC_strip_nn : 0 ≤ C_strip) (hεb_pos : 0 < ε_b) (hεb_d2 : ε_b ≤ δ₂ / 4) (hη₂_nn : 0 ≤ η₂)
    (hδ₂ : ∀ x ∈ {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)},
      ∀ y ∈ {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)},
        dist x y < δ₂ →
          dist (extractedRadialProfile U x.1 x.2) (extractedRadialProfile U y.1 y.2) < η₂)
    (hτa : 0 < τa) (hτab : τa < τb) (hτb : τb ≤ t) (hc₀_ge : P.ε + η ≤ c₀)
    (hc₀s : ∀ τ ∈ Icc τa τb, c₀ ≤ s τ) (hc₀_sub : ∀ τ ∈ Icc τa τb, s τ - c₀ ≤ ε_b) :
    let u := extractedRadialProfile U
    let G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
    κ * ((∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τb - P.uOver)) -
        ∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τa - P.uOver)) ≥
      (∫ τ in τa..τb,
        (-C_flux * scaledTumorVolume P s τ - P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ)) -
      (C_strip * ε_b + (3 * S_max ^ 2 / ρ) * η₂) * (τb - τa) := by
  intro u G
  obtain ⟨_, hu_cont, _, hu_bc, _, _, _, _⟩ :=
    extractedRadialProfile_properties hsol ht.le fun τ hτ ↦ hs_gt τ hτ.1
  have hbnds := radial_3D_bounds_and_superBarrier hsurv hinit hsol hη hs_ge hu₀_le
  have hτ_0t : ∀ τ ∈ Icc τa τb, τ ∈ Icc 0 t := fun τ hτ ↦ ⟨hτa.le.trans hτ.1, hτ.2.trans hτb⟩
  have hac0 : P.ε + 2 * ρ ≤ c₀ := by linarith
  have hac0_lt : P.ε < c₀ := by linarith [P.ε_pos]
  have hLHS_id := weak_ibp_cutProfile_3D hsol ht.le (fun τ hτ ↦ hs_gt τ hτ.1) hρ
    hac0 hτa hτab hτb hc₀s
  have hRsp_bnd : ∀ τ ∈ Icc τa τb,
      -C_flux * scaledTumorVolume P s τ - P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ -
        (C_strip * ε_b + (3 * S_max ^ 2 / ρ) * η₂) ≤
      -(cutProfileDeriv P.ε ρ c₀ c₀ * u c₀ τ - cutProfileDeriv P.ε ρ c₀ P.ε * u P.ε τ) +
        ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
          P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r) :=
    fun τ hτ ↦ by
    have hτm := hτ_0t τ hτ
    have hu_r : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
      hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ (hr : _ ∈ Icc P.ε (s τ)) ↦ ⟨hτm, hr⟩
    have h_lip : ∀ r ∈ Icc P.ε (P.ε + ρ), u r τ - P.uUnder ≤ B_grad * (r - P.ε) := fun r hr ↦ by
      have h1 := (hbnds τ hτm.1 r ⟨hr.1, hr.2.trans (by linarith [hs_ge τ hτm.1, hρ_le_eta])⟩).2.2
      have h2 := hφ_lip r ⟨hr.1, by linarith [hr.2, hρ_le_eta]⟩
      linarith
    have h_top : P.uOver - u c₀ τ ≤ η₂ := by
      have hdist : dist (s τ, τ) (c₀, τ) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hc₀s τ hτ))]
        linarith [hc₀_sub τ hτ]
      have hd := hδ₂ (s τ, τ) ⟨hτm, (hs_gt τ hτm.1).le, le_rfl⟩
        (c₀, τ) ⟨hτm, by linarith [P.ε_pos], hc₀s τ hτ⟩ hdist
      rw [Real.dist_eq, (hu_bc τ hτm).2] at hd; exact (le_abs_self _).trans hd.le
    have hsp_lo := cutProfile_spatial_lower_3D hsurv hη hρ hρ_le_eta hac0 (hc₀s τ hτ)
      (hS_ge τ hτm) (hs_ge τ hτm.1) hB_grad.le hη₂_nn hu_r
      (fun r hr ↦ (hbnds τ hτm.1 r hr).1) (fun r hr ↦ (hbnds τ hτm.1 r hr).2.1)
      (hu_bc τ hτm).1 h_lip h_top
    dsimp only at hsp_lo
    have hcs := mul_le_mul_of_nonneg_left (hc₀_sub τ hτ) hC_strip_nn
    rw [scaledTumorVolume_def, hC_flux, hC_strip]; rw [hC_strip] at hcs
    dsimp only [G]; linarith
  have hi_main : IntervalIntegrable
      (fun τ ↦ -C_flux * scaledTumorVolume P s τ - P.lam * G τ +
        P.Γ * P.uB * scaledTumorVolume P s τ) volume τa τb := by
    have hc : ContinuousOn (fun τ ↦ -C_flux * scaledTumorVolume P s τ - P.lam * G τ +
        P.Γ * P.uB * scaledTumorVolume P s τ) (Icc τa τb) :=
      (((continuousOn_const.mul hh_cont).sub (continuousOn_const.mul hG_cont)).add
        (continuousOn_const.mul hh_cont)).mono fun _ hτ ↦ hτ_0t _ hτ
    rw [← uIcc_of_le hτab.le] at hc; exact hc.intervalIntegrable
  have hi_rsp : IntervalIntegrable (fun τ ↦
      -(cutProfileDeriv P.ε ρ c₀ c₀ * u c₀ τ - cutProfileDeriv P.ε ρ c₀ P.ε * u P.ε τ) +
        ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
          P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r))
      volume τa τb := by
    have hu_rect : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc P.ε c₀ ×ˢ Icc τa τb) :=
      hu_cont.mono fun p hp ↦ ⟨hτ_0t _ hp.2, hp.1.1, hp.1.2.trans (hc₀s _ hp.2)⟩
    have hv_pt : ∀ cₚ ∈ Icc P.ε c₀, ContinuousOn (fun τ ↦ u cₚ τ) (Icc τa τb) := fun cₚ hcₚ ↦
      hu_rect.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hcₚ, hτ⟩
    have hζ1 : ContinuousOn (fun p : ℝ × ℝ ↦ cutProfile P.ε ρ c₀ p.1) (Icc P.ε c₀ ×ˢ Icc τa τb) :=
      (continuous_cutProfile P.ε ρ c₀).continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
    have hζ''1 : ContinuousOn (fun p : ℝ × ℝ ↦ cutProfileDeriv2 P.ε ρ c₀ p.1)
        (Icc P.ε c₀ ×ˢ Icc τa τb) :=
      (continuous_cutProfileDeriv2 P.ε ρ c₀).continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
    have hint2 := rect_int_continuousOn hac0_lt.le hτab.le
      (F := fun r τ ↦ cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
        P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)
      (((hζ''1.mul hu_rect).sub ((continuousOn_const.mul hζ1).mul hu_rect)).add
        (continuousOn_const.mul hζ1))
    have hc : ContinuousOn (fun τ ↦
        -(cutProfileDeriv P.ε ρ c₀ c₀ * u c₀ τ - cutProfileDeriv P.ε ρ c₀ P.ε * u P.ε τ) +
          ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
            P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r))
        (Icc τa τb) :=
      (((continuousOn_const.mul (hv_pt c₀ (right_mem_Icc.mpr hac0_lt.le))).sub
        (continuousOn_const.mul (hv_pt P.ε (left_mem_Icc.mpr hac0_lt.le)))).neg).add hint2
    rw [← uIcc_of_le hτab.le] at hc; exact hc.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hτab.le
    (hi_main.sub (continuous_const.intervalIntegrable τa τb)) hi_rsp hRsp_bnd
  rw [intervalIntegral.integral_sub hi_main (continuous_const.intervalIntegrable τa τb),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (τb - τa)] at hmono
  dsimp only [u] at hLHS_id ⊢
  dsimp only [u, G] at hmono
  linarith [hLHS_id, hmono]

private theorem scaledTumorVolume_subinterval_ge_3D {P : AngiogenesisParams} {κ : ℝ}
    {u₀ : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} {η t τ₁ S_max L_s : ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hsol : IsClassical3DSolution P κ u₀ U s) (hη : 0 < η) (ht : 0 < t)
    (hs_gt : ∀ τ ≥ 0, P.ε < s τ) (hs_ge : ∀ τ ≥ 0, η ≤ s τ - P.ε)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    (hs_cont : ContinuousOn s (Icc 0 t))
    (hh_cont : ContinuousOn (scaledTumorVolume P s) (Icc 0 t))
    (hG_cont : ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * extractedRadialProfile U r τ)
      (Icc 0 t))
    (hS_ge : ∀ τ ∈ Icc 0 t, s τ ≤ S_max) (hS_pos : 0 < S_max) (hL_s_pos : 0 < L_s)
    (hs_lip : ∀ {τ₁ τ₂ : ℝ}, τ₁ ∈ Icc 0 t → τ₂ ∈ Icc 0 t → |s τ₂ - s τ₁| ≤ L_s * |τ₂ - τ₁|)
    (hD_compact : IsCompact {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)})
    (hτ₁ : 0 < τ₁) (hτ₁_lt : τ₁ < t) :
    let u := extractedRadialProfile U
    let G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
    let C_flux : ℝ := largeKappaInnerGradBound P η / η +
      (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)
    κ * (G t - G τ₁) - κ * P.uOver * (scaledTumorVolume P s t - scaledTumorVolume P s τ₁) ≥
      -C_flux * (∫ τ in τ₁..t, scaledTumorVolume P s τ) -
        P.lam * (∫ τ in τ₁..t, G τ) +
        P.Γ * P.uB * (∫ τ in τ₁..t, scaledTumorVolume P s τ) := by
  intro u G C_flux
  obtain ⟨_, hu_cont, _, hu_bc, _, _, _, _⟩ :=
    extractedRadialProfile_properties hsol ht.le fun τ hτ ↦ hs_gt τ hτ.1
  have hbnds := radial_3D_bounds_and_superBarrier hsurv hinit hsol hη hs_ge hu₀_le
  set φ : ℝ → ℝ := fun r ↦ P.uUnder +
    ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) *
      (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))
  have hi_G : IntervalIntegrable G volume 0 t := (uIcc_of_le ht.le ▸ hG_cont).intervalIntegrable
  have hi_h : IntervalIntegrable (scaledTumorVolume P s) volume 0 t :=
    (uIcc_of_le ht.le ▸ hh_cont).intervalIntegrable
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set B_grad := largeKappaInnerGradBound P η
  have hB_grad_pos : 0 < B_grad := largeKappaInnerGradBound_pos P hsurv hη
  have hφ_lip : ∀ r ∈ Icc P.ε (P.ε + η / 2), φ r - P.uUnder ≤ B_grad * (r - P.ε) :=
    fun r _ ↦ by
    dsimp only [φ, B_grad]; rw [largeKappaInnerGradBound_def]
    have hexp : 1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)) ≤ Real.sqrt P.lam * (r - P.ε) := by
      linarith [Real.add_one_le_exp (-Real.sqrt P.lam * (r - P.ε))]
    have hfac : 0 ≤ (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)) :=
      div_nonneg hsurv.uOver_sub_uUnder_pos.le (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by nlinarith [Real.sqrt_pos.mpr P.lam_pos]))).le
    have hmul := mul_le_mul_of_nonneg_left hexp hfac
    linarith [show (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)) *
        (Real.sqrt P.lam * (r - P.ε)) =
      Real.sqrt P.lam * (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)) *
        (r - P.ε) by ring]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hD_compact.uniformContinuousOn_of_continuous hu_cont)
    (δ / (48 * (κ * L_s * t * S_max ^ 2 + 1))) (by positivity [hsol.κ_pos, hL_s_pos, ht, hS_pos])
  set ρ := min (η / 8) (min (δ₁ / 4) (δ / (16 * (κ * S_max ^ 2 * P.uOver + 1))))
  have hρ_pos : 0 < ρ := lt_min (by linarith) (lt_min (by linarith)
    (by positivity [hδ, hsol.κ_pos, hS_pos, P.uOver_pos]))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hD_compact.uniformContinuousOn_of_continuous hu_cont)
    (δ / (16 * (t * (3 * S_max ^ 2 / ρ) + 1))) (by positivity [ht, hS_pos, hρ_pos])
  set C_strip := 2 * P.uOver + P.lam * S_max ^ 2 * P.uOver + P.Γ * P.uB * S_max ^ 2
  have hC_strip_nn : 0 ≤ C_strip :=
    by positivity [P.uOver_pos, P.lam_pos, hS_pos, P.Γ_pos, P.uB_pos]
  set ε_b := min (min (η / 16) (δ₁ / 4))
    (min (δ₂ / 4) (δ / (16 * (κ * S_max ^ 2 * P.uOver + t * C_strip + 1))))
  have hεb_pos : 0 < ε_b := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by positivity [hδ, hsol.κ_pos, hS_pos, P.uOver_pos, ht, hC_strip_nn]))
  obtain ⟨N, hN⟩ := exists_nat_gt (L_s * (t - τ₁) / ε_b)
  set M := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hΔθ_pos : 0 < (t - τ₁) / (M : ℝ) := div_pos (sub_pos.mpr hτ₁_lt) hM_pos
  have hosc : L_s * ((t - τ₁) / (M : ℝ)) ≤ ε_b := by
    have h1 : L_s * (t - τ₁) / ε_b < (M : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    rw [div_lt_iff₀ hεb_pos] at h1; rw [← mul_div_assoc, div_le_iff₀ hM_pos]; linarith
  let θ : ℕ → ℝ := fun i ↦ τ₁ + (i : ℝ) * ((t - τ₁) / (M : ℝ))
  have hθ_0 : θ 0 = τ₁ := by simp [θ]
  have hθ_M : θ M = t := by dsimp only [θ]; field_simp [hM_pos.ne']; ring
  have hθ_lt : ∀ i : ℕ, θ i < θ (i + 1) := fun i ↦ by dsimp only [θ]; push_cast; linarith
  have hθ_mem : ∀ i ≤ M, θ i ∈ Icc τ₁ t := fun i hi ↦ by
    dsimp only [θ]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hΔθ_pos.le), ?_⟩
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i : ℝ) ≤ M) hΔθ_pos.le
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul; linarith
  have hb_exists : ∀ i : ℕ, i < M → ∃ τ ∈ Icc (θ i) (θ (i + 1)),
      IsMinOn s (Icc (θ i) (θ (i + 1))) τ := fun i hi ↦
    isCompact_Icc.exists_isMinOn ⟨θ i, left_mem_Icc.mpr (hθ_lt i).le⟩
      (hs_cont.mono (Icc_subset_Icc (hτ₁.le.trans (hθ_mem i hi.le).1) (hθ_mem (i + 1) hi).2))
  let c : ℕ → ℝ := fun i ↦ if hi : i < M then s (hb_exists i hi).choose else s t
  have hc_le : ∀ i < M, ∀ τ ∈ Icc (θ i) (θ (i + 1)), c i ≤ s τ := fun i hi τ hτ ↦ by
    dsimp only [c]; split_ifs; exact (hb_exists i hi).choose_spec.2 hτ
  have hc_ge : ∀ i < M, P.ε + η ≤ c i := fun i hi ↦ by
    dsimp only [c]; split_ifs; have hm := (hb_exists i hi).choose_spec.1
    linarith [hs_ge _ (hτ₁.le.trans ((hθ_mem i hi.le).1.trans hm.1))]
  have hc_le_S : ∀ i < M, c i ≤ S_max := fun i hi ↦
    (hc_le i hi (θ i) (left_mem_Icc.mpr (hθ_lt i).le)).trans
      (hS_ge (θ i) ⟨hτ₁.le.trans (hθ_mem i hi.le).1, (hθ_mem i hi.le).2⟩)
  have hc_sub : ∀ i < M, ∀ τ ∈ Icc (θ i) (θ (i + 1)),
      s τ - c i ≤ L_s * ((t - τ₁) / (M : ℝ)) := fun i hi τ hτ ↦ by
    dsimp only [c]; split_ifs; set τm := (hb_exists i hi).choose
    have hm := (hb_exists i hi).choose_spec.1
    have hdiff := (le_abs_self (s τ - s τm)).trans (hs_lip
      ⟨hτ₁.le.trans ((hθ_mem i hi.le).1.trans hm.1), hm.2.trans (hθ_mem (i + 1) hi).2⟩
      ⟨hτ₁.le.trans ((hθ_mem i hi.le).1.trans hτ.1), hτ.2.trans (hθ_mem (i + 1) hi).2⟩)
    have habs : |τ - τm| ≤ (t - τ₁) / (M : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, hm.1, hm.2,
        show θ (i + 1) - θ i = (t - τ₁) / (M : ℝ) by dsimp only [θ]; push_cast; ring]
    exact hdiff.trans (mul_le_mul_of_nonneg_left habs hL_s_pos.le)
  have hc_diff_sum : ∑ i ∈ Finset.range N, |c (i + 1) - c i| ≤ 2 * L_s * (t - τ₁) := by
    have hstep : ∀ i < N, |c (i + 1) - c i| ≤ 2 * L_s * ((t - τ₁) / (M : ℝ)) := fun i hi ↦ by
      have h1 := hc_sub i (by omega) (θ (i + 1)) (right_mem_Icc.mpr (hθ_lt i).le)
      have h2 := hc_sub (i + 1) (by omega) (θ (i + 1)) (left_mem_Icc.mpr (hθ_lt (i + 1)).le)
      have h1_nn : 0 ≤ s (θ (i + 1)) - c i :=
        sub_nonneg.mpr (hc_le i (by omega) (θ (i + 1)) (right_mem_Icc.mpr (hθ_lt i).le))
      have h2_nn : 0 ≤ s (θ (i + 1)) - c (i + 1) :=
        sub_nonneg.mpr (hc_le (i + 1) (by omega) (θ (i + 1)) (left_mem_Icc.mpr (hθ_lt (i + 1)).le))
      rw [abs_le]; constructor <;> linarith
    have hsum : ∑ i ∈ Finset.range N, |c (i + 1) - c i| ≤
        ∑ _i ∈ Finset.range N, (2 * L_s * ((t - τ₁) / (M : ℝ))) :=
      Finset.sum_le_sum fun i hi ↦ hstep i (Finset.mem_range.mp hi)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hle_M : (N : ℝ) * (2 * L_s * ((t - τ₁) / (M : ℝ))) ≤
        (M : ℝ) * (2 * L_s * ((t - τ₁) / (M : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (by positivity)
    have heq : (M : ℝ) * (2 * L_s * ((t - τ₁) / (M : ℝ))) = 2 * L_s * (t - τ₁) := by
      field_simp [hM_pos.ne']
    linarith
  have hρ_le_eta : 4 * ρ ≤ η := by have : ρ ≤ η / 8 := min_le_left _ _; linarith
  set η₁ := δ / (48 * (κ * L_s * t * S_max ^ 2 + 1))
  set η₂ := δ / (16 * (t * (3 * S_max ^ 2 / ρ) + 1))
  have hη₁_pos : 0 < η₁ := by positivity [hδ, hsol.κ_pos, hL_s_pos, ht, hS_pos]
  have hη₂_pos : 0 < η₂ := by positivity [hδ, ht, hS_pos, hρ_pos]
  let slice : ℝ → ℝ → ℝ := fun c₀ τ ↦
    ∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τ - P.uOver)
  let odeInt : ℝ → ℝ := fun τ ↦
    -C_flux * scaledTumorVolume P s τ - P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ
  have hstep_i : ∀ i < M, κ * (slice (c i) (θ (i + 1)) - slice (c i) (θ i)) ≥
      (∫ τ in (θ i)..(θ (i + 1)), odeInt τ) -
        (C_strip * ε_b + (3 * S_max ^ 2 / ρ) * η₂) * (θ (i + 1) - θ i) := fun i hi ↦
    subinterval_step_lower_3D hsurv hinit hsol hη ht hs_gt hs_ge hu₀_le hh_cont hG_cont hS_ge
      hρ_pos hρ_le_eta hB_grad_pos hφ_lip rfl rfl hC_strip_nn hεb_pos
      ((min_le_right _ _).trans (min_le_left _ _)) hη₂_pos.le hδ₂
      (hτ₁.trans_le (hθ_mem i hi.le).1) (hθ_lt i) (hθ_mem (i + 1) hi).2 (hc_ge i hi)
      (hc_le i hi) (fun τ hτ ↦ (hc_sub i hi τ hτ).trans hosc)
  have hjump_i : ∀ i < N, κ * (slice (c (i + 1)) (θ (i + 1)) - slice (c i) (θ (i + 1))) ≥
      -(6 * κ * S_max ^ 2 * η₁ * |c (i + 1) - c i|) := fun i hi ↦ by
    set τ := θ (i + 1)
    have hτ_mem : τ ∈ Icc 0 t :=
      ⟨hτ₁.le.trans (hθ_mem (i + 1) (by omega)).1, (hθ_mem (i + 1) (by omega)).2⟩
    have hs1 : c i ≤ s τ := hc_le i (by omega) τ (right_mem_Icc.mpr (hθ_lt i).le)
    have hs2 : c (i + 1) ≤ s τ := hc_le (i + 1) (by omega) τ (left_mem_Icc.mpr (hθ_lt (i + 1)).le)
    have h_r : ContinuousOn (fun r ↦ u r τ - P.uOver) (Icc P.ε (max (c i) (c (i + 1)))) :=
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ (hr : _ ∈ Icc P.ε (max (c i) (c (i + 1)))) ↦
          ⟨hτ_mem, hr.1, hr.2.trans (max_le hs1 hs2)⟩)).sub continuousOn_const
    have h_osc : ∀ r ∈ Icc (min (c i) (c (i + 1)) - ρ) (max (c i) (c (i + 1))),
        |u r τ - P.uOver| ≤ η₁ := fun r hr ↦ by
      have hm_ge : P.ε + η ≤ min (c i) (c (i + 1)) :=
        le_min (hc_ge i (by omega)) (hc_ge _ (by omega))
      have hrm : r ∈ Icc P.ε (s τ) :=
        ⟨by linarith [hr.1, hm_ge, hρ_le_eta], hr.2.trans (max_le hs1 hs2)⟩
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
      (by linarith [hc_ge i (by omega), hρ_le_eta])
      (by linarith [hc_ge (i + 1) (by omega), hρ_le_eta]) (hc_le_S i (by omega))
      (hc_le_S (i + 1) (by omega)) hη₁_pos.le h_r h_osc
    have hmul := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hsb) hsol.κ_pos.le
    dsimp only [slice]; linarith
  have hi_ode_all : IntervalIntegrable odeInt volume τ₁ t := by
    have hc : ContinuousOn odeInt (Icc τ₁ t) :=
      (((continuousOn_const.mul hh_cont).sub (continuousOn_const.mul hG_cont)).add
        (continuousOn_const.mul hh_cont)).mono fun _ hτ ↦ ⟨hτ₁.le.trans hτ.1, hτ.2⟩
    rw [← uIcc_of_le hτ₁_lt.le] at hc; exact hc.intervalIntegrable
  have htele : ∀ K ≤ N, κ * (slice (c K) (θ (K + 1)) - slice (c 0) τ₁) ≥
      (∫ τ in τ₁..(θ (K + 1)), odeInt τ) -
        (6 * κ * S_max ^ 2 * η₁) * (∑ i ∈ Finset.range K, |c (i + 1) - c i|) -
        (C_strip * ε_b + (3 * S_max ^ 2 / ρ) * η₂) * (θ (K + 1) - τ₁) := by
    intro K hK; induction K with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, ← hθ_0]
              exact hstep_i 0 (Nat.zero_lt_succ N)
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hK)
      have hst := hstep_i (k + 1) (by omega)
      have hj := hjump_i k (by omega)
      have hi_a : IntervalIntegrable odeInt volume τ₁ (θ (k + 1)) :=
        hi_ode_all.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hτ₁_lt.le ▸
          ⟨(hθ_mem (k + 1) (by omega)).1, (hθ_mem (k + 1) (by omega)).2⟩))
      have hi_b : IntervalIntegrable odeInt volume (θ (k + 1)) (θ (k + 2)) :=
        (hi_ode_all.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hτ₁_lt.le ▸
          ⟨(hθ_mem (k + 1) (by omega)).1, (hθ_mem (k + 1) (by omega)).2⟩))).mono_set
          (uIcc_subset_uIcc_left (uIcc_of_le (hθ_mem (k + 1) (by omega)).2 ▸
            ⟨(hθ_lt (k + 1)).le, (hθ_mem (k + 2) (by omega)).2⟩))
      have hsp := intervalIntegral.integral_add_adjacent_intervals hi_a hi_b
      rw [Finset.sum_range_succ, mul_add]; linarith
  have hteleN := htele N le_rfl
  rw [show N + 1 = M from rfl, hθ_M] at hteleN
  have h_end_est : ∀ {τ c₀ : ℝ}, τ ∈ Icc 0 t → P.ε + 2 * ρ ≤ c₀ → c₀ ≤ s τ →
      |slice c₀ τ - (∫ r in P.ε..(s τ), r ^ 2 * (u r τ - P.uOver))| ≤
        2 * S_max ^ 2 * P.uOver * (ρ + (s τ - c₀)) := fun {τ c₀} hτ hac₀ hc₀s ↦
    cutProfile_endpoint_tail_est hρ_pos hac₀ hc₀s (hS_ge τ hτ)
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hτ, hr⟩)
      (fun r hr ↦ (hbnds τ hτ.1 r hr).1) (fun r hr ↦ (hbnds τ hτ.1 r hr).2.1)
  have h_end_0 := h_end_est ⟨hτ₁.le, hτ₁_lt.le⟩ (by linarith [hc_ge 0 (Nat.zero_lt_succ N)])
    (hc_le 0 (Nat.zero_lt_succ N) τ₁ (by rw [← hθ_0]; exact left_mem_Icc.mpr (hθ_lt 0).le))
  have h_end_t := h_end_est ⟨ht.le, le_rfl⟩ (by linarith [hc_ge N (Nat.lt_succ_self N)])
    (hc_le N (Nat.lt_succ_self N) t
      (by rw [← hθ_M, show M = N + 1 from rfl]; exact right_mem_Icc.mpr (hθ_lt N).le))
  have hc0_gap : s τ₁ - c 0 ≤ ε_b :=
    (hc_sub 0 (Nat.zero_lt_succ N) τ₁ (by rw [← hθ_0]; exact left_mem_Icc.mpr (hθ_lt 0).le)).trans
      hosc
  have hcN_gap : s t - c N ≤ ε_b :=
    (hc_sub N (Nat.lt_succ_self N) t
      (by rw [← hθ_M, show M = N + 1 from rfl]; exact right_mem_Icc.mpr (hθ_lt N).le)).trans hosc
  have h_G_id : ∀ τ ∈ Icc 0 t, (∫ r in P.ε..(s τ), r ^ 2 * (u r τ - P.uOver)) =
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
  have h_err1 : 6 * κ * S_max ^ 2 * η₁ * (∑ i ∈ Finset.range N, |c (i + 1) - c i|) ≤ δ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hc_diff_sum
      (by positivity [hsol.κ_pos, hS_pos, hη₁_pos] : 0 ≤ 6 * κ * S_max ^ 2 * η₁)
    have h2 : κ * L_s * (t - τ₁) * S_max ^ 2 ≤ κ * L_s * t * S_max ^ 2 + 1 := by
      have hnn : 0 ≤ κ * L_s * S_max ^ 2 := by positivity [hsol.κ_pos, hL_s_pos, hS_pos]
      linarith [(mul_le_mul_of_nonneg_left (sub_le_self t hτ₁.le) hnn).trans
        (le_add_of_nonneg_right zero_le_one)]
    have h3 : 12 * (κ * L_s * t * S_max ^ 2 + 1) * η₁ = δ / 4 := by
      have hp : 0 < κ * L_s * t * S_max ^ 2 + 1 := by positivity [hsol.κ_pos, hL_s_pos, ht, hS_pos]
      dsimp only [η₁]; field_simp [hp.ne']; ring
    nlinarith only [h1, h2, h3, hη₁_pos]
  have h_err2 : (C_strip * ε_b + (3 * S_max ^ 2 / ρ) * η₂) * (t - τ₁) ≤ δ / 4 := by
    have hk_nn : 0 ≤ κ * S_max ^ 2 * P.uOver :=
      mul_nonneg (mul_nonneg hsol.κ_pos.le (sq_nonneg S_max)) P.uOver_pos.le
    have h_e : ε_b ≤ δ / (16 * (κ * S_max ^ 2 * P.uOver + t * C_strip + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden1 : 0 < κ * S_max ^ 2 * P.uOver + t * C_strip + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg hk_nn (mul_nonneg ht.le hC_strip_nn)) zero_lt_one
    have h_c1 : C_strip * ε_b * (t - τ₁) ≤ δ / 8 := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_self t hτ₁.le) hC_strip_nn
      have hm1 : C_strip * ε_b * (t - τ₁) ≤ (t * C_strip + 1) * ε_b := by
        nlinarith only [h1, hεb_pos]
      have hb := err_bound_div_3D (add_nonneg (mul_nonneg ht.le hC_strip_nn) zero_le_one)
        (le_add_of_nonneg_left hk_nn |>.trans_eq (by ring)) hden1 (by norm_num : (0 : ℝ) < 8)
        hδ.le (h_e.trans_eq (by ring)) two_pos
      linarith only [hm1, hb, hδ]
    have hcoef : 0 ≤ 3 * S_max ^ 2 / ρ := by positivity [hS_pos, hρ_pos]
    have hden2 : 0 < t * (3 * S_max ^ 2 / ρ) + 1 := by positivity [ht, hcoef]
    have h_c2 : (3 * S_max ^ 2 / ρ) * η₂ * (t - τ₁) ≤ δ / 8 := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_self t hτ₁.le) hcoef
      have hm1 : (3 * S_max ^ 2 / ρ) * η₂ * (t - τ₁) ≤ (t * (3 * S_max ^ 2 / ρ) + 1) * η₂ := by
        nlinarith only [h1, hη₂_pos]
      have heq : (t * (3 * S_max ^ 2 / ρ) + 1) * η₂ = δ / 16 := by
        dsimp only [η₂]; field_simp [hden2.ne']
      linarith only [hm1, heq, hδ]
    linarith only [h_c1, h_c2]
  have h_err3 : κ * (2 * S_max ^ 2 * P.uOver * (ρ + (s τ₁ - c 0))) +
      κ * (2 * S_max ^ 2 * P.uOver * (ρ + (s t - c N))) ≤ δ / 2 := by
    have h_r : ρ ≤ δ / (16 * (κ * S_max ^ 2 * P.uOver + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h_e : ε_b ≤ δ / (16 * (κ * S_max ^ 2 * P.uOver + t * C_strip + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hk_nn : 0 ≤ κ * S_max ^ 2 * P.uOver :=
      mul_nonneg (mul_nonneg hsol.κ_pos.le (sq_nonneg S_max)) P.uOver_pos.le
    have hk1 : κ * (2 * S_max ^ 2 * P.uOver * ρ) ≤ δ / 8 := by
      have hb := err_bound_div_3D hk_nn (le_add_of_nonneg_right zero_le_one)
        (by linarith only [hk_nn]) (by norm_num : (0 : ℝ) < 8) hδ.le (h_r.trans_eq (by ring))
        two_pos
      norm_num at hb; linarith only [hb]
    have hden3 : 0 < κ * S_max ^ 2 * P.uOver + t * C_strip + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg hk_nn (mul_nonneg ht.le hC_strip_nn)) zero_lt_one
    have hk2 : κ * (2 * S_max ^ 2 * P.uOver * ε_b) ≤ δ / 8 := by
      have hb := err_bound_div_3D hk_nn (by linarith only [mul_nonneg ht.le hC_strip_nn])
        hden3 (by norm_num : (0 : ℝ) < 8) hδ.le (h_e.trans_eq (by ring)) two_pos
      norm_num at hb; linarith only [hb]
    have hc0_le := mul_le_mul_of_nonneg_left hc0_gap
      (by positivity [hsol.κ_pos, hS_pos, P.uOver_pos] : 0 ≤ 2 * κ * S_max ^ 2 * P.uOver)
    have hcN_le := mul_le_mul_of_nonneg_left hcN_gap
      (by positivity [hsol.κ_pos, hS_pos, P.uOver_pos] : 0 ≤ 2 * κ * S_max ^ 2 * P.uOver)
    linarith only [hk1, hk2, hc0_le, hcN_le]
  have h_ode_split : (∫ τ in τ₁..t, odeInt τ) =
      -C_flux * (∫ τ in τ₁..t, scaledTumorVolume P s τ) - P.lam * (∫ τ in τ₁..t, G τ) +
        P.Γ * P.uB * (∫ τ in τ₁..t, scaledTumorVolume P s τ) := by
    have hsub_icc : uIcc τ₁ t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hτ₁_lt.le, uIcc_of_le ht.le]; exact Icc_subset_Icc_left hτ₁.le
    have hh_sub := hi_h.mono_set hsub_icc
    have hG_sub := hi_G.mono_set hsub_icc
    dsimp only [odeInt]
    rw [intervalIntegral.integral_add ((hh_sub.const_mul (-C_flux)).sub (hG_sub.const_mul P.lam))
        (hh_sub.const_mul (P.Γ * P.uB)),
      intervalIntegral.integral_sub (hh_sub.const_mul (-C_flux)) (hG_sub.const_mul P.lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [h_G_id τ₁ ⟨hτ₁.le, hτ₁_lt.le⟩] at h_end_0
  rw [h_G_id t ⟨ht.le, le_rfl⟩] at h_end_t
  dsimp only [slice] at hteleN
  rw [abs_le] at h_end_0 h_end_t
  have hk_t := mul_le_mul_of_nonneg_left h_end_t.2 hsol.κ_pos.le
  have hk_0 := mul_le_mul_of_nonneg_left h_end_0.1 hsol.κ_pos.le
  linarith [hteleN, h_err1, h_err2, h_err3, h_ode_split, hk_t, hk_0]

private theorem scaledTumorVolume_deriv_ge_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassical3DSolution P κ u₀ U s)
    (hη : 0 < η) (hs_ge : ∀ t ≥ 0, η ≤ s t - P.ε)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    {t : ℝ} (ht : 0 < t) :
    (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s t -
        invasionRateCoeff P η * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) -
        initialVolumeConstant P κ (s 0) u₀ ≤
      (κ / P.μ) * deriv (scaledTumorVolume P s) t := by
  have hs_gt : ∀ τ ≥ 0, P.ε < s τ := fun τ hτ ↦ by linarith [hs_ge τ hτ]
  set u := extractedRadialProfile U
  obtain ⟨_, hu_cont, hu_ic, _, _, _, _, hu_fb⟩ :=
    extractedRadialProfile_properties hsol ht.le fun τ hτ ↦ hs_gt τ hτ.1
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
  have hds_cont : ContinuousOn (derivWithin s (Ici 0)) (Icc 0 t) :=
    (hsol.contDiffOn_s.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
      Icc_subset_Ici_self
  have hh_cont : ContinuousOn (scaledTumorVolume P s) (Icc 0 t) :=
    continuousOn_scaledTumorVolume P hs_cont
  let G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
  have hG_fb : ∀ τ ∈ Icc 0 t,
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
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    ((continuousOn_const.mul ((hs_cont.pow 2).mul hds_cont)).add
      (continuousOn_const.mul hh_cont)).congr fun τ hτ ↦ hG_fb τ hτ
  have hG0 : G 0 = ∫ r in P.ε..(s 0), r ^ 2 * u₀ r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hsol.ε_lt_s_zero.le] at hr; dsimp only [u]; rw [hu_ic r hr]
  have hs2ds_cont : ContinuousOn (fun τ ↦ s τ ^ 2 * derivWithin s (Ici 0) τ) (Icc 0 t) :=
    (hs_cont.pow 2).mul hds_cont
  rw [← uIcc_of_le ht.le] at hs2ds_cont
  have hi_s2ds := hs2ds_cont.intervalIntegrable (μ := volume)
  have hint_s2ds : (∫ τ in (0 : ℝ)..t, s τ ^ 2 * derivWithin s (Ici 0) τ) =
      scaledTumorVolume P s t - scaledTumorVolume P s 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hh_cont (fun τ hτ ↦ by
      have hsd := (hsol.contDiffOn_s.differentiableOn one_ne_zero τ hτ.1.le).differentiableAt
        (Ici_mem_nhds hτ.1)
      rw [hsd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 τ hτ.1.le)]
      exact hasDerivAt_scaledTumorVolume P hsd) hi_s2ds
  have hh_uicc : ContinuousOn (scaledTumorVolume P s) (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]; exact hh_cont
  have hG_uicc : ContinuousOn G (uIcc 0 t) := by rw [uIcc_of_le ht.le]; exact hG_cont
  have hi_h := hh_uicc.intervalIntegrable (μ := volume)
  have hint_G : (∫ τ in (0 : ℝ)..t, G τ) =
      (1 / P.μ) * (scaledTumorVolume P s t - scaledTumorVolume P s 0) +
        P.uTilde * ∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ := by
    have hcongr : (∫ τ in (0 : ℝ)..t, G τ) = ∫ τ in (0 : ℝ)..t,
        ((1 / P.μ) * (s τ ^ 2 * derivWithin s (Ici 0) τ) + P.uTilde * scaledTumorVolume P s τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ hG_fb τ (uIcc_of_le ht.le ▸ hτ)
    rw [hcongr, intervalIntegral.integral_add (hi_s2ds.const_mul (1 / P.μ))
        (hi_h.const_mul P.uTilde), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_s2ds]
  let C_flux : ℝ := largeKappaInnerGradBound P η / η +
    (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)
  obtain ⟨B_s, hB_s⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  set S_max := max B_s (P.ε + η) + 1
  have hS_ge : ∀ τ ∈ Icc 0 t, s τ ≤ S_max := fun τ hτ ↦ by
    have h0 := (le_abs_self (s τ)).trans (Real.norm_eq_abs _ ▸ hB_s τ hτ)
    dsimp only [S_max]; linarith [le_max_left B_s (P.ε + η)]
  have hS_pos : 0 < S_max := by linarith [P.ε_pos, hη, le_max_right B_s (P.ε + η)]
  obtain ⟨B_ds, hB_ds⟩ := isCompact_Icc.exists_bound_of_continuousOn hds_cont
  set L_s := max B_ds 0 + 1
  have hL_s_pos : 0 < L_s := by linarith [le_max_right B_ds 0]
  have hs_lip : ∀ {τ₁ τ₂ : ℝ}, τ₁ ∈ Icc 0 t → τ₂ ∈ Icc 0 t →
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
  have hD_compact : IsCompact {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)} := by
    have hsub : {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)} ⊆
        Icc P.ε S_max ×ˢ Icc 0 t := fun p hp ↦ ⟨⟨hp.2.1, hp.2.2.trans (hS_ge p.2 hp.1)⟩, hp.1⟩
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
    have h3 : IsClosed {p : ℝ × ℝ | (p.2 ∈ Icc 0 t ∧ P.ε ≤ p.1) ∧ p.1 ≤ s p.2} :=
      ((isClosed_Icc.preimage continuous_snd).isClosed_le continuousOn_const
        continuousOn_fst).isClosed_le continuousOn_fst
        (hs_cont.comp continuousOn_snd fun _ hp ↦ hp.1)
    convert h3 using 1; ext p; simp [and_assoc]
  have h0_on :
      κ * (G t - G 0) - κ * P.uOver * (scaledTumorVolume P s t - scaledTumorVolume P s 0) ≥
        -C_flux * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) -
          P.lam * (∫ τ in (0 : ℝ)..t, G τ) +
          P.Γ * P.uB * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) := by
    let F_lhs : ℝ → ℝ := fun τ₁ ↦
      κ * (G t - G τ₁) - κ * P.uOver * (scaledTumorVolume P s t - scaledTumorVolume P s τ₁)
    let F_rhs : ℝ → ℝ := fun τ₁ ↦
      -C_flux * (∫ τ in τ₁..t, scaledTumorVolume P s τ) - P.lam * (∫ τ in τ₁..t, G τ) +
        P.Γ * P.uB * (∫ τ in τ₁..t, scaledTumorVolume P s τ)
    have hF_lhs_cont : ContinuousOn F_lhs (Icc 0 t) :=
      (continuousOn_const.mul (continuousOn_const.sub hG_cont)).sub
        (continuousOn_const.mul (continuousOn_const.sub hh_cont))
    have hprim_cont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 t) →
        ContinuousOn (fun τ₁ ↦ ∫ τ in τ₁..t, f τ) (Icc 0 t) := fun {f} hf ↦ by
      have hf_i : IntervalIntegrable f volume 0 t := (uIcc_of_le ht.le ▸ hf).intervalIntegrable
      have h_eq : ∀ τ₁ ∈ Icc 0 t,
          (∫ τ in τ₁..t, f τ) = (∫ τ in (0 : ℝ)..t, f τ) - ∫ τ in (0 : ℝ)..τ₁, f τ :=
        fun τ₁ hτ₁ ↦ eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          (hf_i.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht.le ▸ hτ₁)))
          (hf_i.mono_set (uIcc_subset_uIcc_right (uIcc_of_le ht.le ▸ hτ₁))))
      let fExt : ℝ → ℝ := fun τ ↦ f (max 0 (min t τ))
      have hfExt : Continuous fExt := hf.comp_continuous (continuous_const.max (continuous_const.min
        continuous_id)) fun _ ↦ ⟨le_max_left _ _, max_le ht.le (min_le_left _ _)⟩
      have hc_int : Continuous (fun τ₁ ↦ ∫ τ in (0 : ℝ)..τ₁, fExt τ) :=
        intervalIntegral.continuous_primitive (fun _ _ ↦ hfExt.intervalIntegrable _ _) 0
      refine ((continuousOn_const (c := ∫ τ in (0 : ℝ)..t, f τ)).sub hc_int.continuousOn).congr
        fun τ₁ hτ₁ ↦ ?_
      rw [h_eq τ₁ hτ₁]; congr 1
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hτ₁.1] at hτ
        simp [fExt, min_eq_right (hτ.2.trans hτ₁.2), max_eq_right hτ.1]
    have hF_rhs_cont : ContinuousOn F_rhs (Icc 0 t) :=
      ((continuousOn_const.mul (hprim_cont hh_cont)).sub (continuousOn_const.mul
        (hprim_cont hG_cont))).add (continuousOn_const.mul (hprim_cont hh_cont))
    have h_nhds : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 t) →
        Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := fun hg ↦
      (hg 0 ⟨le_rfl, ht.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsGT ht] with τ₁ hτ₁ using ⟨hτ₁.1.le, hτ₁.2.le⟩))
    have hev : F_rhs ≤ᶠ[𝓝[>] 0] F_lhs := by
      filter_upwards [Ioo_mem_nhdsGT ht] with τ₁ hτ₁
      exact scaledTumorVolume_subinterval_ge_3D hsurv hinit hsol hη ht hs_gt hs_ge hu₀_le
        hs_cont hh_cont hG_cont hS_ge hS_pos hL_s_pos hs_lip hD_compact hτ₁.1 hτ₁.2
    exact tendsto_le_of_eventuallyLE (h_nhds hF_rhs_cont) (h_nhds hF_lhs_cont) hev
  have hsd_t : DifferentiableAt ℝ s t :=
    (hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.le).differentiableAt (Ici_mem_nhds ht)
  have hderiv_h : deriv (scaledTumorVolume P s) t = s t ^ 2 * derivWithin s (Ici 0) t := by
    rw [deriv_scaledTumorVolume P hsd_t,
      hsd_t.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)]
  have hmul_Gt : κ * G t = (κ / P.μ) * deriv (scaledTumorVolume P s) t +
      κ * P.uTilde * scaledTumorVolume P s t := by
    rw [hG_fb t ⟨ht.le, le_rfl⟩, hderiv_h]; field_simp [P.μ_pos.ne']
  have hsub_Gt : κ * (G t - G 0) = κ * G t - κ * G 0 := by ring
  rw [hsub_Gt, hmul_Gt, hint_G, hG0] at h0_on
  rw [initialVolumeConstant_def, invasionRateCoeff_def]
  have hlam_div : P.lam * ((1 / P.μ) * (scaledTumorVolume P s t - scaledTumorVolume P s 0)) =
      (P.lam / P.μ) * (scaledTumorVolume P s t - scaledTumorVolume P s 0) := by ring
  simp only [scaledTumorVolume_def] at h0_on hlam_div ⊢
  dsimp only [C_flux] at h0_on ⊢
  linarith [h0_on, hlam_div]

private theorem bootstrap_zero_gt_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassical3DSolution P κ u₀ U s)
    (hmom_pos : 0 < ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2) :
    2 * initialVolumeConstant P κ (s 0) u₀ <
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s 0 := by
  have hs0 : P.ε < s 0 := hsol.ε_lt_s_zero
  have hu₀_cont : ContinuousOn u₀ (Icc P.ε (s 0)) := hsol.contDiffOn_u₀.continuousOn
  have hcr : ContinuousOn (fun r ↦ r ^ 2 * u₀ r) (Icc P.ε (s 0)) :=
    (continuous_pow 2).continuousOn.mul hu₀_cont
  rw [← uIcc_of_le hs0.le] at hcr
  have hi_u2 : IntervalIntegrable (fun r ↦ r ^ 2 * u₀ r) volume P.ε (s 0) := hcr.intervalIntegrable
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
  linarith [mul_pos hsol.κ_pos hmom_pos,
    mul_pos (div_pos P.lam_pos P.μ_pos) (scaledTumorVolume_pos P hs0)]

private theorem scaledTumorVolume_bootstrap_gt_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassical3DSolution P κ u₀ U s)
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
  have hA_pos : 0 < A := kappa_mul_sub_lam_div_pos_3D hsurv hκ
  have hh_cont_Ici : ContinuousOn (scaledTumorVolume P s) (Ici 0) :=
    continuousOn_scaledTumorVolume P hsol.contDiffOn_s.continuousOn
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
    rw [uIcc_of_le ht] at hτ; simp [hExt, max_eq_right hτ.1]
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
    dsimp only [Φ, A, γBar]; rw [intervalIntegral.integral_same, mul_zero, sub_zero]
    linarith [bootstrap_zero_gt_3D hsol hmom_pos]
  by_contra hnot; push Not at hnot; obtain ⟨t_bad, ht_bad, hΦ_bad⟩ := hnot
  let Z : Set ℝ := {t | 0 ≤ t ∧ Φ t ≤ 0}
  have hZ_closed : IsClosed Z := isClosed_Ici.isClosed_le hΦ_cont continuousOn_const
  have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
  set t₀ := sInf Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem ⟨t_bad, ht_bad, by dsimp only [Φ]; linarith⟩ hZ_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1
    (by rintro h0; have hm := ht₀_mem.2; rw [← h0] at hm; linarith)
  have hbefore : ∀ τ ∈ Ico 0 t₀, 0 < Φ τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle; linarith [csInf_le hZ_bdd ⟨hτ.1, hle⟩, hτ.2]
  have hΦ_t₀ : Φ t₀ = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    have hlim : Tendsto Φ (𝓝[<] t₀) (𝓝 (Φ t₀)) :=
      (hΦ_cont t₀ ht₀_mem.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using hτ.1.le))
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using (hbefore τ ⟨hτ.1.le, hτ.2⟩).le
  have hprim_d_t₀ : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, scaledTumorVolume P s τ)
      (scaledTumorVolume P s t₀) t₀ := by
    have hev : (fun x ↦ ∫ τ in (0 : ℝ)..x, scaledTumorVolume P s τ) =ᶠ[𝓝 t₀]
        fun x ↦ ∫ τ in (0 : ℝ)..x, hExt τ := by
      filter_upwards [Ici_mem_nhds ht₀_pos] with x hx using hprim_eq x hx
    simpa only [hExt, max_eq_right ht₀_pos.le] using (hprim_deriv t₀).congr_of_eventuallyEq hev
  have hsd_t₀ : DifferentiableAt ℝ s t₀ :=
    (hsol.contDiffOn_s.differentiableOn one_ne_zero t₀ ht₀_pos.le).differentiableAt
      (Ici_mem_nhds ht₀_pos)
  have hh_d_t₀ : HasDerivAt (scaledTumorVolume P s) (deriv (scaledTumorVolume P s) t₀) t₀ :=
    (hasDerivAt_scaledTumorVolume P hsd_t₀).congr_deriv (deriv_scaledTumorVolume P hsd_t₀).symm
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
  have hode_ge := scaledTumorVolume_deriv_ge_3D hsurv hinit hsol hη hs_ge hu₀_le ht₀_pos
  have hhalf_eq : B * (∫ τ in (0 : ℝ)..t₀, scaledTumorVolume P s τ) + γBar =
      (1 / 2) * A * scaledTumorVolume P s t₀ := by dsimp only [Φ] at hΦ_t₀; linarith
  have hderiv_lo :
      (1 / 2) * A * scaledTumorVolume P s t₀ ≤ (κ / P.μ) * deriv (scaledTumorVolume P s) t₀ := by
    dsimp only [A, B, γBar] at hhalf_eq ⊢; linarith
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
    scaledTumorVolume_pos P (by linarith [hs_ge t₀ ht₀_pos.le])
  have hstrict_disc :
      (2 * κ / P.μ) * B * scaledTumorVolume P s t₀ <
        (1 / 2) * A ^ 2 * scaledTumorVolume P s t₀ := by
    have h1 : (2 * κ / P.μ) * B < (1 / 2) * A ^ 2 := by
      dsimp only [A, B]
      linarith [show (2 * κ / P.μ) * invasionRateCoeff P η =
        (1 / 2) * ((4 * κ / P.μ) * invasionRateCoeff P η) by ring]
    exact mul_lt_mul_of_pos_right h1 hh_t₀_pos
  have hA_mul_hi :
      (κ / P.μ) * (A * deriv (scaledTumorVolume P s) t₀) ≤
        (2 * κ / P.μ) * B * scaledTumorVolume P s t₀ := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : A * deriv (scaledTumorVolume P s) t₀ ≤ 2 * B * scaledTumorVolume P s t₀)
      (div_pos hsol.κ_pos P.μ_pos).le
    linarith [show (κ / P.μ) * (2 * B * scaledTumorVolume P s t₀) =
      (2 * κ / P.μ) * B * scaledTumorVolume P s t₀ by ring]
  linarith

private theorem tendsto_and_limsup_of_cubic_exp_lower_3D {ε : ℝ} (hε : 0 < ε) {s : ℝ → ℝ}
    (hs0 : ε < s 0) {rate : ℝ} (hrate : 0 < rate)
    (hcubic : ∀ t ≥ 0, ε ^ 3 + (s 0 ^ 3 - ε ^ 3) * Real.exp (rate * t) ≤ s t ^ 3) :
    Tendsto s atTop atTop ∧ Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ := by
  have hvol_pos : 0 < s 0 ^ 3 - ε ^ 3 :=
    sub_pos.mpr (pow_lt_pow_left₀ hs0 hε.le (by norm_num : 3 ≠ 0))
  have hexp_top : Tendsto (fun t ↦ ε ^ 3 + (s 0 ^ 3 - ε ^ 3) * Real.exp (rate * t)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (ε ^ 3)
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop' hrate)).const_mul_atTop' hvol_pos)
  have hs_top : Tendsto s atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M; set R := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hexp_top.eventually (eventually_ge_atTop (R ^ 3))] with t ht0 ht_cube
    have hcube_ge : R ^ 3 ≤ s t ^ 3 := ht_cube.trans (hcubic t ht0)
    have hR_le : R ≤ s t := by
      by_contra hlt; push Not at hlt
      rcases le_or_gt (s t) 0 with hnonpos | hpos
      · linarith [pow_pos hR_pos 3, show s t ^ 3 ≤ 0 by nlinarith [sq_nonneg (s t)]]
      · exact (pow_lt_pow_left₀ hlt hpos.le (by norm_num : 3 ≠ 0)).not_ge hcube_ge
    exact (le_max_left M 1).trans hR_le
  refine ⟨hs_top, (EReal.eq_top_iff_forall_lt _).mpr fun y ↦ ?_⟩
  have hev : ∀ᶠ t in atTop, ((y + 1 : ℝ) : EReal) ≤ (s t : EReal) := by
    filter_upwards [hs_top.eventually (eventually_ge_atTop (y + 1))] with t ht
    exact EReal.coe_le_coe_iff.mpr ht
  exact (EReal.coe_lt_coe_iff.mpr (by linarith : y < y + 1)).trans_le
    (Filter.le_limsup_of_frequently_le hev.frequently)

/-- Explicit exponential tumor expansion for classical three-dimensional solutions with uniform
shell-thickness lower bound `\eta \in (0, s(0) - \varepsilon]` whenever
`\kappa \ge \kappa_\star(\eta)`. -/
theorem theorem_1_5_explicit_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s)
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
  have hinit := hasInitialBounds_of_invasion_hyp_3D hsurv hsol hu₀_gt hu₀_le
  have hboot := scaledTumorVolume_bootstrap_gt_3D hsurv hinit hsol hη.1 hs_ge hmom_pos hu₀_le hκ
  set rate := (P.μ / (2 * κ)) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ)
  have hrate : 0 < rate :=
    mul_pos (div_pos P.μ_pos (mul_pos zero_lt_two hsol.κ_pos))
      (kappa_mul_sub_lam_div_pos_3D hsurv hκ)
  have hderiv_ge : ∀ τ > 0, rate * scaledTumorVolume P s τ ≤ deriv (scaledTumorVolume P s) τ := by
    intro τ hτ
    have hode := scaledTumorVolume_deriv_ge_3D hsurv hinit hsol hη.1 hs_ge hu₀_le hτ
    have hb := hboot τ hτ.le
    have hhalf : (1 / 2) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s τ ≤
        (κ / P.μ) * deriv (scaledTumorVolume P s) τ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (div_pos P.μ_pos hsol.κ_pos).le
    have hlhs : (P.μ / κ) *
        ((1 / 2) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s τ) =
        rate * scaledTumorVolume P s τ := by
      dsimp only [rate]; field_simp [hsol.κ_pos.ne']
    have hrhs : (P.μ / κ) * ((κ / P.μ) * deriv (scaledTumorVolume P s) τ) =
        deriv (scaledTumorVolume P s) τ := by field_simp [hsol.κ_pos.ne', P.μ_pos.ne']
    linarith
  have hcubic : ∀ t ≥ 0, P.ε ^ 3 + (s 0 ^ 3 - P.ε ^ 3) * Real.exp (rate * t) ≤ s t ^ 3 := by
    intro T hT
    have hmono : MonotoneOn
        (fun τ ↦ scaledTumorVolume P s τ * Real.exp (-rate * τ)) (Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        ((continuousOn_scaledTumorVolume P (hsol.contDiffOn_s.continuousOn.mono
          Icc_subset_Ici_self)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
        (f' := fun τ ↦
          (deriv (scaledTumorVolume P s) τ - rate * scaledTumorVolume P s τ) *
            Real.exp (-rate * τ))
      · rw [interior_Icc]; intro τ hτ
        have hsd := (hsol.contDiffOn_s.differentiableOn one_ne_zero τ hτ.1.le).differentiableAt
          (Ici_mem_nhds hτ.1)
        have hdh : HasDerivAt (scaledTumorVolume P s) (deriv (scaledTumorVolume P s) τ) τ :=
          (hasDerivAt_scaledTumorVolume P hsd).congr_deriv (deriv_scaledTumorVolume P hsd).symm
        have hdexp : HasDerivAt (fun x ↦ Real.exp (-rate * x)) (Real.exp (-rate * τ) * (-rate)) τ :=
          (((hasDerivAt_id' τ).const_mul (-rate)).exp).congr_deriv (by ring)
        exact ((hdh.mul hdexp).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Icc]; intro τ hτ
        exact mul_nonneg (by linarith [hderiv_ge τ hτ.1]) (Real.exp_pos _).le
    have h0 := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (rate * T)).le
    have hcancel : scaledTumorVolume P s T * Real.exp (-rate * T) * Real.exp (rate * T) =
        scaledTumorVolume P s T := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hcancel, scaledTumorVolume_def, scaledTumorVolume_def] at hmul; linarith
  obtain ⟨htend, hlimsup⟩ :=
    tendsto_and_limsup_of_cubic_exp_lower_3D P.ε_pos hsol.ε_lt_s_zero hrate hcubic
  exact ⟨hcubic, htend, hlimsup⟩

/-- Explicit threshold theorem for exponential tumor expansion of classical three-dimensional
solutions at `\eta = \mathrm{kappaIndepRadiusBound}(P, s(0), u_0)` whenever
`\kappa \ge \kappa_\star(\eta)`. -/
theorem theorem_1_5_remark_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hu₀_gt : ∀ r ∈ Ioo P.ε (s 0), P.equilDensity < u₀ r)
    (hmom_pos : 0 < ∫ r in P.ε..(s 0), (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))))
    (hsol : IsClassical3DSolution P κ u₀ U s)
    (hκ : kappaStar P (kappaIndepRadiusBound P (s 0) u₀) ≤ κ) :
    (∀ t ≥ 0,
      P.ε ^ 3 +
          (s 0 ^ 3 - P.ε ^ 3) *
            Real.exp ((P.μ / (2 * κ)) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * t) ≤
        s t ^ 3) ∧
      Tendsto s atTop atTop ∧
      Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ :=
  theorem_1_5_explicit_3D hsurv hsol hu₀_gt
    ⟨kappaIndepRadiusBound_pos P hsurv hsol.ε_lt_s_zero u₀,
      kappaIndepRadiusBound_le_sub P hsurv hsol.ε_lt_s_zero u₀⟩
    (proposition_1_4_explicit_3D hsurv hsol fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · rw [u₀_endpoints_3D hsol |>.1]; exact hsurv.1.trans hsurv.2.1
      · rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · rw [u₀_endpoints_3D hsol |>.2]; exact (hsurv.1.trans hsurv.2.1).trans hsurv.2.2
        · exact hu₀_gt r ⟨hgt, hlt⟩)
    hmom_pos hu₀_le hκ

/-- Three-dimensional lift of exponential tumor expansion: there exists a positive threshold
`\kappa_\star > 0` depending only on `(P, s_0, u_0)` such that every classical three-dimensional
solution on `EuclideanSpace ℝ (Fin 3)` with initial outer radius `s(0) = s_0` and
`\kappa \ge \kappa_\star` satisfies `\limsup_{t \to +\infty} s(t) = +\infty` and
`\lim_{t \to +\infty} s(t) = +\infty`. -/
theorem theorem_1_5_3D {P : AngiogenesisParams} {s₀ : ℝ} {u₀ : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀)
    (hu₀_gt : ∀ r ∈ Ioo P.ε s₀, P.equilDensity < u₀ r)
    (hmom_pos : 0 < ∫ r in P.ε..s₀, (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2)
    (hu₀_le : ∀ r ∈ Icc P.ε s₀, u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) :
    ∃ κStar > 0, ∀ {κ : ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ},
      s 0 = s₀ → κStar ≤ κ → IsClassical3DSolution P κ u₀ U s →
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
  refine ⟨kappaStar P η, hκStar_pos, fun {κ U s} hs_zero hκ hsol ↦ ?_⟩
  subst hs_zero
  obtain ⟨_, htend, hlimsup⟩ := theorem_1_5_remark_3D hsurv hu₀_gt hmom_pos hu₀_le hsol hκ
  exact ⟨hlimsup, htend⟩


end Papers.arxiv_2607_05610
