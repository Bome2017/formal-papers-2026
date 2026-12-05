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

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2607_05610.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Moving-Domain Parabolic Comparison Principles and Rotational Symmetry

Moving-interval radial and moving-annulus three-dimensional parabolic maximum and comparison
principles, together with rotational invariance and spherical symmetry of classical 3D solutions
of the chemotactic tumor growth system.

## Main declarations

* `Papers.arxiv_2607_05610.parabolic_comparison_radial`,
  `Papers.arxiv_2607_05610.parabolic_sub_super_comparison_radial`: moving-interval 1D parabolic
  maximum and sub-supersolution comparison principles on
  `{(r, t) : T_0 \le t \le T_1, r_1 \le r \le s(t)}`.
* `Papers.arxiv_2607_05610.parabolic_comparison_3D`: moving-annulus 3D parabolic maximum
  principle for drift-diffusion-reaction inequalities on concentric spherical shells in `ℝ³`.
* `Papers.arxiv_2607_05610.IsClassical3DSolution.rotational_symmetry`,
  `Papers.arxiv_2607_05610.IsClassical3DSolution.eq_of_norm_eq`: orthogonal invariance
  `U(\mathcal{R} x, t) = U(x, t)` and radial dependence on `‖x‖`.

## Source correspondence

* **Section 1.1 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: rotational symmetry of solutions of
  `\label{mainfinal1}` via orthogonal transformations and parabolic uniqueness (`line 334`).
* **Sections 3–6 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: moving-domain parabolic comparison
  principle used in `\label{lemma0<u<utilde}`, and
  `\label{lemmabarriera1}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Metric Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Local extremum derivative signs and moving-domain compactness -/

/-- At an interior local maximum of a function `f : ℝ → ℝ` that is differentiable near `x₀` and
whose derivative is differentiable at `x₀`, the second derivative `deriv (deriv f) x₀` is
nonpositive. -/
private theorem second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax f x₀) (hd1 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x)
    (hd2 : DifferentiableAt ℝ (deriv f) x₀) : deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hf'0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hsl : Tendsto (slope (deriv f) x₀) (𝓝[>] x₀) (𝓝 (deriv (deriv f) x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2.hasDerivAt).mono_left
      (nhdsWithin_mono x₀ fun x hx ↦ ne_of_gt hx)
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

/-- If `g : ℝ → ℝ` is differentiable at `t₀` and satisfies `g τ ≤ g t₀` for `τ < t₀` close to `t₀`,
then `0 ≤ deriv g t₀`. -/
private theorem deriv_nonneg_of_left_max {g : ℝ → ℝ} {t₀ : ℝ}
    (hd : DifferentiableAt ℝ g t₀) (hmax : ∀ᶠ τ in 𝓝[<] t₀, g τ ≤ g t₀) :
    0 ≤ deriv g t₀ := by
  have hsl : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 (deriv g t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono t₀ fun τ hτ ↦ ne_of_lt hτ)
  have hev : ∀ᶠ τ in 𝓝[<] t₀, 0 ≤ slope g t₀ τ := by
    filter_upwards [hmax, self_mem_nhdsWithin] with τ hle hlt
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (le_of_lt hlt))
  exact ge_of_tendsto hsl hev

/-- Compactness of a moving closed radial domain `{(r, t) : T₀ ≤ t ≤ T₁, r₁ ≤ r ≤ s(t)}`. -/
private theorem isCompact_movingInterval {T₀ T₁ r₁ : ℝ} {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc T₀ T₁)) :
    IsCompact {p : ℝ × ℝ | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ Icc r₁ (s p.2)} := by
  obtain ⟨S, hS⟩ := (isCompact_Icc.image_of_continuousOn hs_cont).bddAbove
  have hsub : {p : ℝ × ℝ | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ Icc r₁ (s p.2)} ⊆
      Icc r₁ S ×ˢ Icc T₀ T₁ := by
    intro p hp
    exact ⟨⟨hp.2.1, hp.2.2.trans (hS ⟨p.2, hp.1, rfl⟩)⟩, hp.1⟩
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc T₀ T₁} := isClosed_Icc.preimage continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc T₀ T₁ ∧ r₁ ≤ p.1} :=
    h1.isClosed_le continuousOn_const continuousOn_fst
  have h3 : IsClosed {p : ℝ × ℝ | (p.2 ∈ Icc T₀ T₁ ∧ r₁ ≤ p.1) ∧ p.1 ≤ s p.2} :=
    h2.isClosed_le continuousOn_fst (hs_cont.comp continuousOn_snd fun _ hp ↦ hp.1)
  convert h3 using 1
  ext p
  simp [and_assoc]

/-- Compactness of a moving closed spherical-shell domain in `ℝ³ × ℝ`. -/
private theorem isCompact_movingShell {T₀ T₁ r₁ : ℝ} {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc T₀ T₁)) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) × ℝ |
      p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ closedSphericalShell r₁ (s p.2)} := by
  obtain ⟨S, hS⟩ := (isCompact_Icc.image_of_continuousOn hs_cont).bddAbove
  have hsub : {p : EuclideanSpace ℝ (Fin 3) × ℝ |
      p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ closedSphericalShell r₁ (s p.2)} ⊆
        closedBall 0 S ×ˢ Icc T₀ T₁ := by
    intro p hp
    exact ⟨mem_closedBall_zero_iff.mpr (hp.2.2.trans (hS ⟨p.2, hp.1, rfl⟩)), hp.1⟩
  refine ((isCompact_closedBall 0 S).prod isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.2 ∈ Icc T₀ T₁} :=
    isClosed_Icc.preimage continuous_snd
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.2 ∈ Icc T₀ T₁ ∧ r₁ ≤ ‖p.1‖} :=
    h1.isClosed_le continuousOn_const (continuous_norm.comp continuous_fst).continuousOn
  have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 3) × ℝ |
      (p.2 ∈ Icc T₀ T₁ ∧ r₁ ≤ ‖p.1‖) ∧ ‖p.1‖ ≤ s p.2} :=
    h2.isClosed_le (continuous_norm.comp continuous_fst).continuousOn
      (hs_cont.comp continuousOn_snd fun _ hp ↦ hp.1)
  convert h3 using 1
  ext p
  simp [and_assoc]

/-! ### Moving-interval radial parabolic comparison principles -/

/-- One-dimensional moving-interval parabolic maximum principle: if `w(r, t)` satisfies
`κ ∂_t w ≤ ∂²_r w - c(r, t) w` wherever `w > 0` on `{(r, t) : T₀ < t ≤ T₁, r₁ < r < s(t)}` with
`κ > 0`, `c ≥ 0`, and `w ≤ 0` on the parabolic boundary (`t = T₀`, `r = r₁`, `r = s(t)`), then
`w ≤ 0` throughout `{(r, t) : T₀ ≤ t ≤ T₁, r₁ ≤ r ≤ s(t)}`. -/
theorem parabolic_comparison_radial {T₀ T₁ r₁ κ : ℝ} {s : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}
    (hT : T₀ ≤ T₁) (hκ : 0 < κ) (hs_cont : ContinuousOn s (Icc T₀ T₁))
    (hc : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), 0 ≤ c r t)
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
      {p | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ Icc r₁ (s p.2)})
    (hw_init : ∀ r ∈ Icc r₁ (s T₀), w r T₀ ≤ 0)
    (hw_bc : ∀ t ∈ Ioc T₀ T₁, w r₁ t ≤ 0 ∧ w (s t) t ≤ 0)
    (hw_r1 : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), DifferentiableAt ℝ (fun ρ ↦ w ρ t) r)
    (hw_r2 : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t),
      DifferentiableAt ℝ (deriv (fun ρ ↦ w ρ t)) r)
    (hw_t : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), DifferentiableAt ℝ (fun τ ↦ w r τ) t)
    (hw_pde : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), 0 < w r t →
      κ * deriv (fun τ ↦ w r τ) t ≤ deriv (deriv (fun ρ ↦ w ρ t)) r - c r t * w r t) :
    ∀ t ∈ Icc T₀ T₁, ∀ r ∈ Icc r₁ (s t), w r t ≤ 0 := by
  intro t₀ ht₀ r₀ hr₀
  rcases eq_or_lt_of_le hT with rfl | hT_lt
  · simp only [Icc_self, mem_singleton_iff] at ht₀
    subst ht₀
    exact hw_init r₀ hr₀
  by_contra hpos
  push Not at hpos
  set Q : Set (ℝ × ℝ) := {p | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ Icc r₁ (s p.2)}
  have hQ_comp : IsCompact Q := isCompact_movingInterval hs_cont
  have hQ_ne : Q.Nonempty := ⟨(r₀, t₀), ht₀, hr₀⟩
  set η : ℝ := w r₀ t₀ / (2 * (T₁ - T₀))
  have hη_pos : 0 < η := div_pos hpos (mul_pos zero_lt_two (sub_pos.mpr hT_lt))
  set W : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 - η * (p.2 - T₀)
  have hW_cont : ContinuousOn W Q :=
    hw_cont.sub (continuousOn_const.mul (continuous_snd.continuousOn.sub continuousOn_const))
  obtain ⟨p, hpQ, hpmax⟩ := hQ_comp.exists_isMaxOn hQ_ne hW_cont
  have hWp_pos : 0 < W p := by
    have hle : W (r₀, t₀) ≤ W p := hpmax ⟨ht₀, hr₀⟩
    have hWr₀ : 0 < W (r₀, t₀) := by
      simp only [W, η]
      have hdt : t₀ - T₀ ≤ T₁ - T₀ := sub_le_sub_right ht₀.2 T₀
      have hsub : w r₀ t₀ / (2 * (T₁ - T₀)) * (t₀ - T₀) ≤ w r₀ t₀ / 2 := by
        have hpos_d : 0 < T₁ - T₀ := sub_pos.mpr hT_lt
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos zero_lt_two hpos_d) zero_lt_two]
        nlinarith
      linarith
    exact hWr₀.trans_le hle
  have hwp_pos : 0 < w p.1 p.2 := by
    have hnonneg : 0 ≤ η * (p.2 - T₀) := mul_nonneg hη_pos.le (sub_nonneg.mpr hpQ.1.1)
    linarith [show W p = w p.1 p.2 - η * (p.2 - T₀) from rfl]
  have hp_t_gt : T₀ < p.2 := by
    rcases eq_or_lt_of_le hpQ.1.1 with heq | hlt
    · exfalso
      have h0 := hw_init p.1 (heq ▸ hpQ.2)
      rw [heq] at h0
      linarith
    · exact hlt
  have hp_Ioc : p.2 ∈ Ioc T₀ T₁ := ⟨hp_t_gt, hpQ.1.2⟩
  have hp_r_lo : r₁ < p.1 := by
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
  have hp_r_Ioo : p.1 ∈ Ioo r₁ (s p.2) := ⟨hp_r_lo, hp_r_hi⟩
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
    second_deriv_nonpos_of_isLocalMax hloc_r hd1_nhds (hw_r2 p.2 hp_Ioc p.1 hp_r_Ioo)
  have hleft_max : ∀ᶠ τ in 𝓝[<] p.2, W (p.1, τ) ≤ W p := by
    have hs_at : ContinuousWithinAt s (Icc T₀ T₁) p.2 := hs_cont p.2 hpQ.1
    have hev_nhds : ∀ᶠ τ in 𝓝 p.2, τ ∈ Icc T₀ T₁ → p.1 < s τ :=
      eventually_nhdsWithin_iff.mp (hs_at.eventually (Ioi_mem_nhds hp_r_hi))
    filter_upwards [nhdsWithin_le_nhds hev_nhds, Ioo_mem_nhdsLT hp_t_gt] with τ hU hτIoo
    have hτIcc : τ ∈ Icc T₀ T₁ := ⟨hτIoo.1.le, hτIoo.2.le.trans hpQ.1.2⟩
    exact hpmax ⟨hτIcc, hp_r_lo.le, (hU hτIcc).le⟩
  have hd_W_t : HasDerivAt (fun τ ↦ W (p.1, τ))
      (deriv (fun τ ↦ w p.1 τ) p.2 - η) p.2 := by
    change HasDerivAt (fun τ ↦ w p.1 τ - η * (τ - T₀)) _ p.2
    refine (hw_t p.2 hp_Ioc p.1 hp_r_Ioo).hasDerivAt.sub ?_
    simpa using ((hasDerivAt_id' p.2).sub_const T₀).const_mul η
  have hdt_ge : η ≤ deriv (fun τ ↦ w p.1 τ) p.2 := by
    have h0 := deriv_nonneg_of_left_max hd_W_t.differentiableAt hleft_max
    rw [hd_W_t.deriv] at h0
    linarith
  have hpde := hw_pde p.2 hp_Ioc p.1 hp_r_Ioo hwp_pos
  have hc_nonneg : 0 ≤ c p.1 p.2 * w p.1 p.2 :=
    mul_nonneg (hc p.2 hp_Ioc p.1 hp_r_Ioo) hwp_pos.le
  have hκ_pos : 0 < κ * deriv (fun τ ↦ w p.1 τ) p.2 :=
    mul_pos hκ (hη_pos.trans_le hdt_ge)
  linarith

/-- Two-function moving-interval radial parabolic comparison principle: if `v` is a subsolution
and `u` is a supersolution of `κ ∂_t φ - ∂²_r φ + c(r, t) φ` on
`{(r, t) : T₀ < t ≤ T₁, r₁ < r < s(t)}` with `c ≥ 0` and `v ≤ u` on the parabolic boundary, then
`v ≤ u` throughout `{(r, t) : T₀ ≤ t ≤ T₁, r₁ ≤ r ≤ s(t)}`. -/
theorem parabolic_sub_super_comparison_radial {T₀ T₁ r₁ κ : ℝ} {s : ℝ → ℝ}
    {c v u : ℝ → ℝ → ℝ} (hT : T₀ ≤ T₁) (hκ : 0 < κ) (hs_cont : ContinuousOn s (Icc T₀ T₁))
    (hc : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), 0 ≤ c r t)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2)
      {p | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ Icc r₁ (s p.2)})
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ Icc r₁ (s p.2)})
    (h_init : ∀ r ∈ Icc r₁ (s T₀), v r T₀ ≤ u r T₀)
    (h_bc : ∀ t ∈ Ioc T₀ T₁, v r₁ t ≤ u r₁ t ∧ v (s t) t ≤ u (s t) t)
    (hv_r1 : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), DifferentiableAt ℝ (fun ρ ↦ v ρ t) r)
    (hu_r1 : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), DifferentiableAt ℝ (fun ρ ↦ u ρ t) r)
    (hv_r2 : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t),
      DifferentiableAt ℝ (deriv (fun ρ ↦ v ρ t)) r)
    (hu_r2 : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t),
      DifferentiableAt ℝ (deriv (fun ρ ↦ u ρ t)) r)
    (hv_dt : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), DifferentiableAt ℝ (fun τ ↦ v r τ) t)
    (hu_dt : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t), DifferentiableAt ℝ (fun τ ↦ u r τ) t)
    (h_pde : ∀ t ∈ Ioc T₀ T₁, ∀ r ∈ Ioo r₁ (s t),
      κ * deriv (fun τ ↦ v r τ) t - deriv (deriv (fun ρ ↦ v ρ t)) r + c r t * v r t ≤
        κ * deriv (fun τ ↦ u r τ) t - deriv (deriv (fun ρ ↦ u ρ t)) r + c r t * u r t) :
    ∀ t ∈ Icc T₀ T₁, ∀ r ∈ Icc r₁ (s t), v r t ≤ u r t := by
  have hmain := parabolic_comparison_radial (w := fun r t ↦ v r t - u r t)
    hT hκ hs_cont hc (hv_cont.sub hu_cont)
    (fun r hr ↦ sub_nonpos.mpr (h_init r hr))
    (fun t ht ↦ ⟨sub_nonpos.mpr (h_bc t ht).1, sub_nonpos.mpr (h_bc t ht).2⟩)
    (fun t ht r hr ↦ (hv_r1 t ht r hr).sub (hu_r1 t ht r hr))
    (fun t ht r hr ↦ by
      have hev : deriv (fun ρ ↦ v ρ t - u ρ t) =ᶠ[𝓝 r]
          fun ρ ↦ deriv (fun x ↦ v x t) ρ - deriv (fun x ↦ u x t) ρ := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with ρ hρ
        exact deriv_sub (hv_r1 t ht ρ hρ) (hu_r1 t ht ρ hρ)
      exact ((hv_r2 t ht r hr).sub (hu_r2 t ht r hr)).congr_of_eventuallyEq hev)
    (fun t ht r hr ↦ (hv_dt t ht r hr).sub (hu_dt t ht r hr))
    (fun t ht r hr _ ↦ by
      have hdt : deriv (fun τ ↦ v r τ - u r τ) t =
          deriv (fun τ ↦ v r τ) t - deriv (fun τ ↦ u r τ) t :=
        ((hv_dt t ht r hr).hasDerivAt.sub (hu_dt t ht r hr).hasDerivAt).deriv
      have hev : deriv (fun ρ ↦ v ρ t - u ρ t) =ᶠ[𝓝 r]
          fun ρ ↦ deriv (fun x ↦ v x t) ρ - deriv (fun x ↦ u x t) ρ := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with ρ hρ
        exact ((hv_r1 t ht ρ hρ).hasDerivAt.sub (hu_r1 t ht ρ hρ).hasDerivAt).deriv
      have hd2 : deriv (deriv (fun ρ ↦ v ρ t - u ρ t)) r =
          deriv (deriv (fun ρ ↦ v ρ t)) r - deriv (deriv (fun ρ ↦ u ρ t)) r := by
        rw [hev.deriv_eq]
        exact ((hv_r2 t ht r hr).hasDerivAt.sub (hu_r2 t ht r hr).hasDerivAt).deriv
      have hp := h_pde t ht r hr
      rw [hdt, hd2]
      linarith)
  intro t ht r hr
  exact sub_nonpos.mp (hmain t ht r hr)

/-! ### Three-dimensional moving-annulus comparison and rotational invariance -/

/-- Three-dimensional moving-annulus parabolic maximum principle: if `W(x, t)` satisfies
`κ ∂_t W ≤ Δ W + b(x, t) · ∇W - c(x, t) W` wherever `W > 0` on
`{(x, t) : T₀ < t ≤ T₁, r₁ < ‖x‖ < s(t)}` with `κ > 0`, `c ≥ 0`, and `W ≤ 0` on the
parabolic boundary (`t = T₀`, `∂B_{r₁}`, `∂B_{s(t)}`), then `W ≤ 0` throughout the closed moving
shell. -/
theorem parabolic_comparison_3D {T₀ T₁ r₁ κ : ℝ} {s : ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c W : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hT : T₀ ≤ T₁) (hκ : 0 < κ) (hs_cont : ContinuousOn s (Icc T₀ T₁))
    (hc : ∀ t ∈ Ioc T₀ T₁, ∀ x ∈ sphericalShell r₁ (s t), 0 ≤ c x t)
    (hW_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ W p.1 p.2)
      {p | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ closedSphericalShell r₁ (s p.2)})
    (hW_init : ∀ x ∈ closedSphericalShell r₁ (s T₀), W x T₀ ≤ 0)
    (hW_bc : ∀ t ∈ Ioc T₀ T₁,
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) r₁, W x t ≤ 0) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (s t), W x t ≤ 0))
    (hW_x : ∀ t ∈ Ioc T₀ T₁, ∀ x ∈ sphericalShell r₁ (s t), ContDiffAt ℝ 2 (fun y ↦ W y t) x)
    (hW_t : ∀ t ∈ Ioc T₀ T₁, ∀ x ∈ sphericalShell r₁ (s t), DifferentiableAt ℝ (fun τ ↦ W x τ) t)
    (hW_pde : ∀ t ∈ Ioc T₀ T₁, ∀ x ∈ sphericalShell r₁ (s t), 0 < W x t →
      κ * deriv (fun τ ↦ W x τ) t ≤
        Δ (fun y ↦ W y t) x + fderiv ℝ (fun y ↦ W y t) x (b x t) - c x t * W x t) :
    ∀ t ∈ Icc T₀ T₁, ∀ x ∈ closedSphericalShell r₁ (s t), W x t ≤ 0 := by
  intro t₀ ht₀ x₀ hx₀
  rcases eq_or_lt_of_le hT with rfl | hT_lt
  · simp only [Icc_self, mem_singleton_iff] at ht₀
    subst ht₀
    exact hW_init x₀ hx₀
  by_contra hpos
  push Not at hpos
  set Q : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {p | p.2 ∈ Icc T₀ T₁ ∧ p.1 ∈ closedSphericalShell r₁ (s p.2)}
  have hQ_comp : IsCompact Q := isCompact_movingShell hs_cont
  have hQ_ne : Q.Nonempty := ⟨(x₀, t₀), ht₀, hx₀⟩
  set η : ℝ := W x₀ t₀ / (2 * (T₁ - T₀))
  have hη_pos : 0 < η := div_pos hpos (mul_pos zero_lt_two (sub_pos.mpr hT_lt))
  set Φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ W p.1 p.2 - η * (p.2 - T₀)
  have hΦ_cont : ContinuousOn Φ Q :=
    hW_cont.sub (continuousOn_const.mul (continuous_snd.continuousOn.sub continuousOn_const))
  obtain ⟨p, hpQ, hpmax⟩ := hQ_comp.exists_isMaxOn hQ_ne hΦ_cont
  have hΦp_pos : 0 < Φ p := by
    have hle : Φ (x₀, t₀) ≤ Φ p := hpmax ⟨ht₀, hx₀⟩
    have hΦx₀ : 0 < Φ (x₀, t₀) := by
      simp only [Φ, η]
      have hdt : t₀ - T₀ ≤ T₁ - T₀ := sub_le_sub_right ht₀.2 T₀
      have hsub : W x₀ t₀ / (2 * (T₁ - T₀)) * (t₀ - T₀) ≤ W x₀ t₀ / 2 := by
        have hpos_d : 0 < T₁ - T₀ := sub_pos.mpr hT_lt
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos zero_lt_two hpos_d) zero_lt_two]
        nlinarith
      linarith
    exact hΦx₀.trans_le hle
  have hWp_pos : 0 < W p.1 p.2 := by
    have hnonneg : 0 ≤ η * (p.2 - T₀) := mul_nonneg hη_pos.le (sub_nonneg.mpr hpQ.1.1)
    linarith [show Φ p = W p.1 p.2 - η * (p.2 - T₀) from rfl]
  have hp_t_gt : T₀ < p.2 := by
    rcases eq_or_lt_of_le hpQ.1.1 with heq | hlt
    · exfalso
      have h0 := hW_init p.1 (heq ▸ hpQ.2)
      rw [heq] at h0
      linarith
    · exact hlt
  have hp_Ioc : p.2 ∈ Ioc T₀ T₁ := ⟨hp_t_gt, hpQ.1.2⟩
  have hp_r_lo : r₁ < ‖p.1‖ := by
    rcases eq_or_lt_of_le hpQ.2.1 with heq | hlt
    · exfalso
      have hmem : p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) r₁ := by
        rw [mem_sphere_zero_iff_norm]
        exact heq.symm
      have := (hW_bc p.2 hp_Ioc).1 p.1 hmem
      linarith
    · exact hlt
  have hp_r_hi : ‖p.1‖ < s p.2 := by
    rcases eq_or_lt_of_le hpQ.2.2 with heq | hlt
    · exfalso
      have hmem : p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (s p.2) := by
        rw [mem_sphere_zero_iff_norm]
        exact heq
      have := (hW_bc p.2 hp_Ioc).2 p.1 hmem
      linarith
    · exact hlt
  have hp_shell : p.1 ∈ sphericalShell r₁ (s p.2) := ⟨hp_r_lo, hp_r_hi⟩
  have hloc_x : IsLocalMax (fun y ↦ W y p.2) p.1 := by
    filter_upwards [(isOpen_sphericalShell r₁ (s p.2)).mem_nhds hp_shell] with y hy
    have hmem : (y, p.2) ∈ Q := ⟨hpQ.1, hy.1.le, hy.2.le⟩
    have hle : Φ (y, p.2) ≤ Φ p := hpmax hmem
    simp only [Φ] at hle
    linarith
  have hcd_x : ContDiffAt ℝ 2 (fun y ↦ W y p.2) p.1 := hW_x p.2 hp_Ioc p.1 hp_shell
  have hlap_nonpos : Δ (fun y ↦ W y p.2) p.1 ≤ 0 :=
    TauCeti.laplacian_nonpos_of_isLocalMax hcd_x hloc_x
  have hfderiv_zero : fderiv ℝ (fun y ↦ W y p.2) p.1 (b p.1 p.2) = 0 := by
    rw [hloc_x.fderiv_eq_zero]
    simp
  have hleft_max : ∀ᶠ τ in 𝓝[<] p.2, Φ (p.1, τ) ≤ Φ p := by
    have hs_at : ContinuousWithinAt s (Icc T₀ T₁) p.2 := hs_cont p.2 hpQ.1
    have hev_nhds : ∀ᶠ τ in 𝓝 p.2, τ ∈ Icc T₀ T₁ → ‖p.1‖ < s τ :=
      eventually_nhdsWithin_iff.mp (hs_at.eventually (Ioi_mem_nhds hp_r_hi))
    filter_upwards [nhdsWithin_le_nhds hev_nhds, Ioo_mem_nhdsLT hp_t_gt] with τ hU hτIoo
    have hτIcc : τ ∈ Icc T₀ T₁ := ⟨hτIoo.1.le, hτIoo.2.le.trans hpQ.1.2⟩
    exact hpmax ⟨hτIcc, hp_r_lo.le, (hU hτIcc).le⟩
  have hd_Φ_t : HasDerivAt (fun τ ↦ Φ (p.1, τ))
      (deriv (fun τ ↦ W p.1 τ) p.2 - η) p.2 := by
    change HasDerivAt (fun τ ↦ W p.1 τ - η * (τ - T₀)) _ p.2
    refine (hW_t p.2 hp_Ioc p.1 hp_shell).hasDerivAt.sub ?_
    simpa using ((hasDerivAt_id' p.2).sub_const T₀).const_mul η
  have hdt_ge : η ≤ deriv (fun τ ↦ W p.1 τ) p.2 := by
    have h0 := deriv_nonneg_of_left_max hd_Φ_t.differentiableAt hleft_max
    rw [hd_Φ_t.deriv] at h0
    linarith
  have hpde := hW_pde p.2 hp_Ioc p.1 hp_shell hWp_pos
  have hc_nonneg : 0 ≤ c p.1 p.2 * W p.1 p.2 :=
    mul_nonneg (hc p.2 hp_Ioc p.1 hp_shell) hWp_pos.le
  have hκ_pos : 0 < κ * deriv (fun τ ↦ W p.1 τ) p.2 :=
    mul_pos hκ (hη_pos.trans_le hdt_ge)
  linarith

namespace IsClassical3DSolution

variable {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
  {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}

/-- Precomposing a classical 3D solution with an orthogonal transformation
`R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)` yields another classical 3D solution
with the same boundary curve `s` and initial density `u₀`. -/
theorem comp_linearIsometryEquiv (hsol : IsClassical3DSolution P κ u₀ U s)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsClassical3DSolution P κ u₀ (fun x t ↦ U (R x) t) s where
  κ_pos := hsol.κ_pos
  ε_lt_s_zero := hsol.ε_lt_s_zero
  contDiffOn_u₀ := hsol.contDiffOn_u₀
  contDiffOn_s := hsol.contDiffOn_s
  continuousOn_U := by
    refine hsol.continuousOn_U.comp
      ((R.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
    intro p hp
    simpa only [mem_active3DClosedDomain, mem_closedSphericalShell, Function.comp_apply,
      R.norm_map] using hp
  contDiffAt_x_two := by
    intro t ht x hx
    have hRx : R x ∈ sphericalShell P.ε (s t) := by simpa using hx
    exact (hsol.contDiffAt_x_two t ht (R x) hRx).comp x
      R.toContinuousLinearEquiv.contDiff.contDiffAt
  differentiableAt_t := by
    intro t ht x hx
    exact hsol.differentiableAt_t t ht (R x) (by simpa using hx)
  pde_eq := by
    intro t ht x hx
    have hRx : R x ∈ sphericalShell P.ε (s t) := by simpa using hx
    have hlap : Δ (fun y ↦ U (R y) t) x = Δ (fun y ↦ U y t) (R x) :=
      congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right R (fun y ↦ U y t)) x
    have hfd : fderiv ℝ (fun y ↦ U (R y) t) x x = fderiv ℝ (fun y ↦ U y t) (R x) (R x) := by
      have hdU : DifferentiableAt ℝ (fun y ↦ U y t) (R x) :=
        (hsol.contDiffAt_x_two t ht (R x) hRx).differentiableAt (by norm_num)
      have hcomp := hdU.hasFDerivAt.comp x R.toContinuousLinearEquiv.hasFDerivAt
      change HasFDerivAt (fun y ↦ U (R y) t) _ x at hcomp
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      rfl
    rw [hlap, hfd, ← R.norm_map x]
    exact hsol.pde_eq t ht (R x) hRx
  bc_inner := by
    intro t ht hs x hx
    exact hsol.bc_inner t ht hs (R x) (by simpa [mem_sphere_zero_iff_norm] using hx)
  bc_outer := by
    intro t ht hs x hx
    exact hsol.bc_outer t ht hs (R x) (by simpa [mem_sphere_zero_iff_norm] using hx)
  ic_eq := by
    intro x hx
    rw [hsol.ic_eq (R x) (by simpa using hx), R.norm_map]
  free_boundary_3D := by
    intro t ht
    have hmp := R.measurePreserving
    have hpre : R ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 3)) (max (s t) P.ε) \ ball 0 P.ε) =
        ball (0 : EuclideanSpace ℝ (Fin 3)) (max (s t) P.ε) \ ball 0 P.ε := by
      ext x
      simp
    have hint_eq :
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (max (s t) P.ε) \ ball 0 P.ε,
          (U (R x) t - P.uTilde)) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (max (s t) P.ε) \ ball 0 P.ε,
          (U y t - P.uTilde) := by
      simpa [hpre] using hmp.setIntegral_preimage_emb
        R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun y ↦ U y t - P.uTilde)
        (ball (0 : EuclideanSpace ℝ (Fin 3)) (max (s t) P.ε) \ ball 0 P.ε)
    rw [hint_eq]
    exact hsol.free_boundary_3D t ht

/-- Rotational invariance of classical 3D solutions: on any active time interval `[0, T]` where
`s(t) > ε`, every orthogonal transformation `R` of `ℝ³` leaves `U` invariant,
`U(R x, t) = U(x, t)`. -/
theorem rotational_symmetry (hsol : IsClassical3DSolution P κ u₀ U s) {T : ℝ} (hT : 0 ≤ T)
    (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closedSphericalShell P.ε (s t), U (R x) t = U x t := by
  have hcomp_le : ∀ {U₁ U₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ},
      IsClassical3DSolution P κ u₀ U₁ s → IsClassical3DSolution P κ u₀ U₂ s →
      ∀ t ∈ Icc 0 T, ∀ x ∈ closedSphericalShell P.ε (s t), U₁ x t ≤ U₂ x t := by
    intro U₁ U₂ h₁ h₂ t ht x hx
    have hdiff := parabolic_comparison_3D (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
      (b := fun y _ ↦ -(2 / ‖y‖ ^ 2) • y) (c := fun _ _ ↦ P.lam)
      (W := fun y τ ↦ U₁ y τ - U₂ y τ)
      hT h₁.κ_pos (h₁.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self)
      (fun _ _ _ _ ↦ P.lam_pos.le)
      (by
        refine (h₁.continuousOn_U.sub h₂.continuousOn_U).mono ?_
        intro p hp
        exact ⟨hp.1.1, hs_gt p.2 hp.1, hp.2⟩)
      (fun y hy ↦ by rw [h₁.ic_eq y hy, h₂.ic_eq y hy, sub_self])
      (fun τ hτ ↦ ⟨fun y hy ↦ by
          rw [h₁.bc_inner τ hτ.1.le (hs_gt τ ⟨hτ.1.le, hτ.2⟩) y hy,
            h₂.bc_inner τ hτ.1.le (hs_gt τ ⟨hτ.1.le, hτ.2⟩) y hy, sub_self],
        fun y hy ↦ by
          rw [h₁.bc_outer τ hτ.1.le (hs_gt τ ⟨hτ.1.le, hτ.2⟩) y hy,
            h₂.bc_outer τ hτ.1.le (hs_gt τ ⟨hτ.1.le, hτ.2⟩) y hy, sub_self]⟩)
      (fun τ hτ y hy ↦ (h₁.contDiffAt_x_two τ hτ.1 y hy).sub (h₂.contDiffAt_x_two τ hτ.1 y hy))
      (fun τ hτ y hy ↦ (h₁.differentiableAt_t τ hτ.1 y hy).sub (h₂.differentiableAt_t τ hτ.1 y hy))
      (fun τ hτ y hy _ ↦ by
        have hcd₁ := h₁.contDiffAt_x_two τ hτ.1 y hy
        have hcd₂ := h₂.contDiffAt_x_two τ hτ.1 y hy
        have hdt : deriv (fun θ ↦ U₁ y θ - U₂ y θ) τ =
            deriv (fun θ ↦ U₁ y θ) τ - deriv (fun θ ↦ U₂ y θ) τ :=
          ((h₁.differentiableAt_t τ hτ.1 y hy).hasDerivAt.sub
            (h₂.differentiableAt_t τ hτ.1 y hy).hasDerivAt).deriv
        have hlap : Δ (fun z ↦ U₁ z τ - U₂ z τ) y =
            Δ (fun z ↦ U₁ z τ) y - Δ (fun z ↦ U₂ z τ) y :=
          hcd₁.laplacian_sub hcd₂
        have hfd : fderiv ℝ (fun z ↦ U₁ z τ - U₂ z τ) y (-(2 / ‖y‖ ^ 2) • y) =
            -(2 / ‖y‖ ^ 2) * (fderiv ℝ (fun z ↦ U₁ z τ) y y - fderiv ℝ (fun z ↦ U₂ z τ) y y) := by
          have hfsub := ((hcd₁.differentiableAt (by norm_num)).hasFDerivAt.sub
            (hcd₂.differentiableAt (by norm_num)).hasFDerivAt).fderiv
          change fderiv ℝ (fun z ↦ U₁ z τ - U₂ z τ) y = _ at hfsub
          rw [hfsub]
          simp only [sub_apply, map_smul, smul_eq_mul]
        have hp₁ := h₁.pde_eq τ hτ.1 y hy
        have hp₂ := h₂.pde_eq τ hτ.1 y hy
        rw [hdt, hlap, hfd]
        linarith)
    exact sub_nonpos.mp (hdiff t ht x hx)
  intro t ht x hx
  exact le_antisymm
    (hcomp_le (hsol.comp_linearIsometryEquiv R) hsol t ht x hx)
    (hcomp_le hsol (hsol.comp_linearIsometryEquiv R) t ht x hx)

/-- Spherical symmetry of classical 3D solutions: on any active time interval `[0, T]` where
`s(t) > ε`, `U(x, t) = U(y, t)` whenever `‖x‖ = ‖y‖` in the closed spherical shell. -/
theorem eq_of_norm_eq (hsol : IsClassical3DSolution P κ u₀ U s) {T : ℝ} (hT : 0 ≤ T)
    (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closedSphericalShell P.ε (s t))
    (hnorm : ‖x‖ = ‖y‖) : U x t = U y t := by
  by_cases hxy : x = y
  · subst hxy; rfl
  -- Reflect across the orthogonal hyperplane `(ℝ ∙ (x - y))ᗮ`, which swaps `x` and `y`.
  set v : EuclideanSpace ℝ (Fin 3) := x - y
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ v)ᗮ
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := Submodule.reflection K
  have hm_mem : ((1 / 2 : ℝ) • (x + y)) ∈ K := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    dsimp only [v]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm x y, hnorm]
    ring
  have hv_mem : ((1 / 2 : ℝ) • v) ∈ Kᗮ := by
    have hle : (ℝ ∙ v) ≤ Kᗮ := Submodule.le_orthogonal_orthogonal (ℝ ∙ v)
    exact hle (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have hRx : R x = y := by
    have hdecomp : x = (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • v := by
      simp only [v, smul_add, smul_sub]
      module
    rw [hdecomp, map_add, Submodule.reflection_mem_subspace_eq_self hm_mem,
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hv_mem]
    simp only [v, smul_add, smul_sub]
    module
  rw [← hRx, hsol.rotational_symmetry hT hs_gt R t ht x hx]

end IsClassical3DSolution

end Papers.arxiv_2607_05610
