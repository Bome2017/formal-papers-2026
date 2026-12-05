module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2611_12688.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.HyperterminantKernels

/-!
# Sectorial Derivative Bounds and Holomorphicity of $\theta$-Laplace Transforms

This module provides sectorial superpolynomial decay for $\mathrm{deriv}\,\kappa_\theta$ via
Cauchy's estimate (`kappaTheta_deriv_superpoly_bound`) and deduces holomorphicity on
$\mathbb{C} \setminus (-\infty, 0]$ for $\theta$-Laplace transforms of bounded measurable
Borel functions (`differentiableOn_qLaplaceTheta_of_bdd`, `analyticOnNhd_qLaplaceTheta_of_bdd`).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology

section KappaThetaDerivative

private lemma closedBall_subset_openSector {θ θ' : ℝ} (hθ0 : 0 < θ) (hθ : θ < θ')
    (hθ'_pi : θ' < Real.pi) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ∀ {w : ℂ}, w ∈ Complex.openSector θ →
        Metric.closedBall w (r * ‖w‖) ⊆ Complex.openSector θ' := by
  set α : ℝ := min (θ' - θ) (Real.pi / 4)
  have hα0 : 0 < α := lt_min (sub_pos.mpr hθ) (by positivity)
  have hα_lt_pi2 : α < Real.pi / 2 :=
    (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (hα_lt_pi2.trans (by linarith [Real.pi_pos]))
  set r : ℝ := min (1 / 2) (Real.sin α / 3)
  refine ⟨r, lt_min (by positivity) (by positivity), min_le_left _ _, fun {w} hw ζ hζ ↦ ?_⟩
  obtain ⟨hw0, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hdist : ‖ζ - w‖ ≤ r * ‖w‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
  set u : ℂ := (ζ - w) / w
  have hu_norm : ‖u‖ ≤ r := by rw [norm_div, div_le_iff₀ hwnorm]; exact hdist
  have hu_re : |u.re| ≤ r := (Complex.abs_re_le_norm u).trans hu_norm
  have hu_im : |u.im| ≤ r := (Complex.abs_im_le_norm u).trans hu_norm
  have h1u_re : 1 / 2 ≤ (1 + u).re := by
    have := (abs_le.mp hu_re).1; simp only [Complex.add_re, Complex.one_re]; linarith
  have h1u_pos : 0 < (1 + u).re := by linarith
  have h1u_ne : 1 + u ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at h1u_pos; exact lt_irrefl 0 h1u_pos
  have h1u_norm : 1 / 2 ≤ ‖1 + u‖ := h1u_re.trans (Complex.re_le_norm (1 + u))
  have hsin_1u : Real.sin |(1 + u).arg| < Real.sin α := by
    have hsin_eq : Real.sin |(1 + u).arg| = |(1 + u).im| / ‖1 + u‖ := by
      have h := Complex.norm_mul_sin_arg (1 + u)
      have habs : |(1 + u).im| = ‖1 + u‖ * Real.sin |(1 + u).arg| := by
        rw [← h, abs_mul, abs_of_nonneg (norm_nonneg _)]
        congr 1
        rcases le_total 0 (1 + u).arg with ha | ha
        · rw [abs_of_nonneg ha, abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi ha (Complex.arg_le_pi _))]
        · rw [abs_of_nonpos ha, Real.sin_neg, abs_of_nonpos (by
            have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr ha)
              (by linarith [Complex.neg_pi_lt_arg (1 + u)])
            rw [Real.sin_neg] at h1; linarith)]
      have hpos : 0 < ‖1 + u‖ := norm_pos_iff.mpr h1u_ne
      field_simp [hpos.ne'] at habs ⊢; exact habs.symm
    rw [hsin_eq]
    have him_eq : |(1 + u).im| = |u.im| := by simp [Complex.add_im]
    calc |(1 + u).im| / ‖1 + u‖ ≤ r / (1 / 2) :=
          div_le_div₀ (by positivity) (him_eq ▸ hu_im) (by positivity) h1u_norm
      _ = 2 * r := by ring
      _ ≤ 2 * (Real.sin α / 3) := by gcongr; exact min_le_right _ _
      _ < Real.sin α := by linarith
  have harg_1u_lt_pi2 : |(1 + u).arg| < Real.pi / 2 := by
    have hcos_pos : 0 < Real.cos (1 + u).arg := by
      have h := Complex.norm_mul_cos_arg (1 + u)
      rw [← h] at h1u_pos
      exact (mul_pos_iff.mp h1u_pos).elim (fun x ↦ x.2)
        (fun x ↦ absurd x.1 (not_lt.mpr (norm_nonneg _)))
    rw [← Real.cos_abs (1 + u).arg] at hcos_pos
    by_contra hle; push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi _) hle
    rw [Real.cos_pi_div_two] at this; linarith
  have harg_1u_lt : |(1 + u).arg| < α := by
    by_contra hle; push Not at hle
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      harg_1u_lt_pi2.le hle
    linarith
  have hζ_eq : ζ = w * (1 + u) := by dsimp [u]; field_simp [hw0]; ring
  have hexp_eq : Complex.exp (Complex.log w + Complex.log (1 + u)) = ζ := by
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log h1u_ne, ← hζ_eq]
  have him_sum : |w.arg + (1 + u).arg| < θ' := by
    calc |w.arg + (1 + u).arg| ≤ |w.arg| + |(1 + u).arg| := abs_add_le _ _
      _ < θ + α := add_lt_add hw_arg harg_1u_lt
      _ ≤ θ + (θ' - θ) := by gcongr; exact min_le_left _ _
      _ = θ' := by ring
  have him_mem : (Complex.log w + Complex.log (1 + u)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp only [Complex.add_im, Complex.log_im]
    have h := abs_lt.mp (him_sum.trans hθ'_pi)
    exact ⟨h.1, h.2.le⟩
  have hζ_arg : ζ.arg = w.arg + (1 + u).arg := by
    have hlog := congrArg Complex.im (by rw [← hexp_eq, Complex.log_exp him_mem.1 him_mem.2] :
      Complex.log ζ = Complex.log w + Complex.log (1 + u))
    simpa [Complex.log_im, Complex.add_im] using hlog
  have hζ_ne : ζ ≠ 0 := by rw [hζ_eq]; exact mul_ne_zero hw0 h1u_ne
  exact Complex.mem_openSector_iff.mpr ⟨hζ_ne, hζ_arg ▸ him_sum⟩

/-- Sectorial superpolynomial decay of $\mathrm{deriv}\, \kappa_\theta$ on open sectors, proved via
Cauchy's estimate from `kappaTheta_superpoly_bound`. -/
lemma kappaTheta_deriv_superpoly_bound {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ,
      ‖w ^ k * deriv (kappaTheta q) w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
  set θ' : ℝ := (θ + Real.pi) / 2
  have hθ'_gt : θ < θ' := by dsimp [θ']; linarith
  have hθ'_pi : θ' < Real.pi := by dsimp [θ']; linarith
  obtain ⟨r, hr0, hr_half, hr_sub⟩ := closedBall_subset_openSector hθ0 hθ'_gt hθ'_pi
  set m : ℕ := (k - 1).natAbs
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    kappaTheta_superpoly_bound hq0 hq1 (hθ0.trans hθ'_gt) hθ'_pi (k - 1)
  have hsec_sub : Complex.openSector θ' ⊆ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane hθ'_pi.le
  have hκ_diff := differentiableOn_kappaTheta_slitPlane hq0 hq1
  refine ⟨C₀ * 2 ^ (m + 2) / r, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨hw0, _⟩ := Complex.mem_openSector_iff.mp hw
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hball_sub : Metric.closedBall w (r * ‖w‖) ⊆ Complex.openSector θ' := hr_sub hw
  have hd_diff : DifferentiableOn ℂ (kappaTheta q) (Metric.closedBall w (r * ‖w‖)) :=
    hκ_diff.mono (hball_sub.trans hsec_sub)
  have hR_pos : 0 < r * ‖w‖ := mul_pos hr0 hwnorm
  have hhd : DiffContOnCl ℂ (kappaTheta q) (Metric.ball w (r * ‖w‖)) := by
    refine ⟨hd_diff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball w hR_pos.ne']
    exact hd_diff.continuousOn
  have hsphere : ∀ ζ ∈ Metric.sphere w (r * ‖w‖),
      ‖kappaTheta q ζ‖ ≤ (C₀ * 2 ^ (m + 2)) / (‖w‖ ^ (k - 1) * (1 + ‖w‖) ^ 2) := by
    intro ζ hζ
    have hζ_cl : ζ ∈ Metric.closedBall w (r * ‖w‖) := Metric.sphere_subset_closedBall hζ
    have hζ_sec : ζ ∈ Complex.openSector θ' := hball_sub hζ_cl
    have hζ_dist : ‖ζ - w‖ = r * ‖w‖ := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    have hζ_lo : (1 / 2 : ℝ) * ‖w‖ ≤ ‖ζ‖ := by
      have h1 := norm_sub_norm_le w ζ
      rw [norm_sub_rev, hζ_dist] at h1
      linarith [mul_le_mul_of_nonneg_right hr_half hwnorm.le]
    have hζ_hi : ‖ζ‖ ≤ 2 * ‖w‖ := by
      have h1 : ‖ζ‖ ≤ ‖w‖ + ‖ζ - w‖ := norm_le_insert' ζ w
      rw [hζ_dist] at h1
      linarith [mul_le_mul_of_nonneg_right hr_half hwnorm.le]
    have hζ_pos : 0 < ‖ζ‖ := by linarith
    have hbd_k := hC₀ ζ hζ_sec
    rw [norm_mul, norm_zpow] at hbd_k
    have h1w_sq : (1 / 4 : ℝ) * (1 + ‖w‖) ^ 2 ≤ (1 + ‖ζ‖) ^ 2 := by
      have h1 : (1 / 2 : ℝ) * (1 + ‖w‖) ≤ 1 + ‖ζ‖ := by linarith
      nlinarith
    have hpow_lo : ‖w‖ ^ (k - 1) ≤ 2 ^ m * ‖ζ‖ ^ (k - 1) := by
      by_cases hk0 : 0 ≤ k - 1
      · have hm : k - 1 = (m : ℤ) := by dsimp [m]; omega
        rw [hm, zpow_natCast, zpow_natCast, ← mul_pow]
        exact pow_le_pow_left₀ hwnorm.le (by linarith) m
      · have hm : k - 1 = -((m : ℤ)) := by dsimp [m]; omega
        rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        have hle : ‖ζ‖ ^ m ≤ (2 * ‖w‖) ^ m := pow_le_pow_left₀ hζ_pos.le hζ_hi m
        rw [mul_pow] at hle
        rw [inv_le_iff_one_le_mul₀ (pow_pos hwnorm m)]
        calc (1 : ℝ) = (‖ζ‖ ^ m)⁻¹ * ‖ζ‖ ^ m := (inv_mul_cancel₀ (pow_pos hζ_pos m).ne').symm
          _ ≤ (‖ζ‖ ^ m)⁻¹ * (2 ^ m * ‖w‖ ^ m) := by gcongr
          _ = 2 ^ m * (‖ζ‖ ^ m)⁻¹ * ‖w‖ ^ m := by ring
    have hden_pos : 0 < ‖ζ‖ ^ (k - 1) * (1 + ‖ζ‖) ^ 2 := by positivity
    have hbd_inv : ‖kappaTheta q ζ‖ ≤ C₀ / (‖ζ‖ ^ (k - 1) * (1 + ‖ζ‖) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      calc ‖kappaTheta q ζ‖ * (‖ζ‖ ^ (k - 1) * (1 + ‖ζ‖) ^ 2)
          = (‖ζ‖ ^ (k - 1) * ‖kappaTheta q ζ‖) * (1 + ‖ζ‖) ^ 2 := by ring
        _ ≤ (C₀ / (1 + ‖ζ‖) ^ 2) * (1 + ‖ζ‖) ^ 2 := by gcongr
        _ = C₀ := div_mul_cancel₀ _ (by positivity)
    have hden_cmp : ‖w‖ ^ (k - 1) * (1 + ‖w‖) ^ 2 ≤
        2 ^ (m + 2) * (‖ζ‖ ^ (k - 1) * (1 + ‖ζ‖) ^ 2) := by
      calc ‖w‖ ^ (k - 1) * (1 + ‖w‖) ^ 2
          = (‖w‖ ^ (k - 1)) * (4 * ((1 / 4 : ℝ) * (1 + ‖w‖) ^ 2)) := by ring
        _ ≤ (2 ^ m * ‖ζ‖ ^ (k - 1)) * (4 * (1 + ‖ζ‖) ^ 2) := by gcongr
        _ = 2 ^ (m + 2) * (‖ζ‖ ^ (k - 1) * (1 + ‖ζ‖) ^ 2) := by
            rw [pow_add]; ring
    calc ‖kappaTheta q ζ‖ ≤ C₀ / (‖ζ‖ ^ (k - 1) * (1 + ‖ζ‖) ^ 2) := hbd_inv
      _ = (C₀ * 2 ^ (m + 2)) / (2 ^ (m + 2) * (‖ζ‖ ^ (k - 1) * (1 + ‖ζ‖) ^ 2)) := by
          field_simp
      _ ≤ (C₀ * 2 ^ (m + 2)) / (‖w‖ ^ (k - 1) * (1 + ‖w‖) ^ 2) := by gcongr
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hhd hsphere
  have hwk : ‖w‖ ^ k = ‖w‖ ^ (k - 1) * ‖w‖ := by
    rw [← zpow_add_one₀ hwnorm.ne']; congr 1; ring
  rw [norm_mul, norm_zpow, hwk]
  calc ‖w‖ ^ (k - 1) * ‖w‖ * ‖deriv (kappaTheta q) w‖
      ≤ ‖w‖ ^ (k - 1) * ‖w‖ *
          ((C₀ * 2 ^ (m + 2) / (‖w‖ ^ (k - 1) * (1 + ‖w‖) ^ 2)) / (r * ‖w‖)) := by
        gcongr
    _ = (C₀ * 2 ^ (m + 2) / r) / (1 + ‖w‖) ^ 2 := by
        field_simp [hwnorm.ne', zpow_ne_zero (k - 1) hwnorm.ne', hr0.ne']

/-- Holomorphicity on `Complex.slitPlane` of `z ↦ qLaplaceTheta q B (q * z)` whenever `B` is
measurable and bounded on `(0, ∞)`. -/
theorem differentiableOn_qLaplaceTheta_of_bdd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} (hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B (t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))))
    {C_B : ℝ} (hCB : 0 ≤ C_B) (hB_bd : ∀ t : ℝ, 0 < t → ‖B (t : ℂ)‖ ≤ C_B) :
    DifferentiableOn ℂ (fun z : ℂ ↦ qLaplaceTheta q B ((q : ℂ) * z)) Complex.slitPlane := by
  intro z₀ hz₀
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hz₀_arg : |z₀.arg| < Real.pi := by
    rw [Complex.mem_slitPlane_iff_arg] at hz₀
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z₀, lt_of_le_of_ne (Complex.arg_le_pi z₀) hz₀.1⟩
  set θ : ℝ := (|z₀.arg| + Real.pi) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith [abs_nonneg z₀.arg, Real.pi_pos]
  have hθ_pi : θ < Real.pi := by dsimp [θ]; linarith
  have hz₀_sec : z₀ ∈ Complex.openSector θ :=
    Complex.mem_openSector_iff.mpr ⟨Complex.slitPlane_ne_zero hz₀, by dsimp [θ]; linarith⟩
  obtain ⟨r, hr0, hr_sub⟩ :=
    Metric.isOpen_iff.mp (Complex.isOpen_openSector θ) z₀ hz₀_sec
  have hz₀_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz₀)
  set r₁ : ℝ := min r (‖z₀‖ / 2)
  have hr₁0 : 0 < r₁ := lt_min hr0 (half_pos hz₀_norm)
  have hball_sec : Metric.ball z₀ r₁ ⊆ Complex.openSector θ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr_sub
  have hball_norm : ∀ z ∈ Metric.ball z₀ r₁,
      (1 / 2 : ℝ) * ‖z₀‖ ≤ ‖z‖ ∧ ‖z‖ ≤ (3 / 2 : ℝ) * ‖z₀‖ := fun z hz ↦ by
    have hd : ‖z - z₀‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hr₁_le : r₁ ≤ ‖z₀‖ / 2 := min_le_right _ _
    have h1 : (1 / 2 : ℝ) * ‖z₀‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le z₀ z; rw [norm_sub_rev] at this; linarith
    have h2 : ‖z‖ ≤ (3 / 2 : ℝ) * ‖z₀‖ := by
      have := norm_le_insert' z z₀; linarith
    exact ⟨h1, h2⟩
  set r_min : ℝ := (1 / 2 : ℝ) * ‖z₀‖
  set r_max : ℝ := (3 / 2 : ℝ) * ‖z₀‖
  have hr_min0 : 0 < r_min := by dsimp [r_min]; positivity
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ_pi (-1)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ_pi 2
  obtain ⟨D₀, hD₀_nn, hD₀⟩ := kappaTheta_deriv_superpoly_bound hq0 hq1 hθ0 hθ_pi (-1)
  obtain ⟨D₂, hD₂_nn, hD₂⟩ := kappaTheta_deriv_superpoly_bound hq0 hq1 hθ0 hθ_pi 2
  have hκ_diff := differentiableOn_kappaTheta_slitPlane hq0 hq1
  have hsec_sub : Complex.openSector θ ⊆ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane hθ_pi.le
  let F : ℂ → ℝ → ℂ := fun z t ↦ B (t : ℂ) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    B (t : ℂ) * (deriv (kappaTheta q) ((t : ℂ) / ((q : ℂ) * z)) *
      (-((t : ℂ) / ((q : ℂ) * z ^ 2)))) / (t : ℂ)
  have harg_sec : ∀ z ∈ Metric.ball z₀ r₁, ∀ t : ℝ, 0 < t →
      (t : ℂ) / ((q : ℂ) * z) ∈ Complex.openSector θ := fun z hz t ht ↦ by
    have hz_sec := hball_sec hz
    rw [div_eq_mul_inv, show ((q : ℂ) * z)⁻¹ = (q⁻¹ : ℝ) * z⁻¹ by
      rw [mul_inv, Complex.ofReal_inv], ← mul_assoc, ← Complex.ofReal_mul,
      Complex.ofReal_mul_mem_openSector_iff (mul_pos ht (inv_pos.mpr hq0))]
    exact Complex.inv_mem_openSector_iff.mpr hz_sec
  have hF_meas : ∀ z ∈ Metric.ball z₀ r₁,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (0 : ℝ))) := fun z hz ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ))
        (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hmem := hsec_sub (harg_sec z hz t ht_pos)
      have hd_at := (hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hmem)).continuousAt
      have hc1 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) / ((q : ℂ) * z)) t :=
        Complex.continuous_ofReal.continuousAt.div_const _
      exact ((ContinuousAt.comp_of_eq hd_at hc1 rfl).div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht_pos.ne')).continuousWithinAt
    have heq : F z =
        fun t : ℝ ↦ B (t : ℂ) * (kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ)) :=
      funext fun t ↦ by dsimp [F]; ring
    rw [heq]
    exact hB_meas.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hz₀_ball : z₀ ∈ Metric.ball z₀ r₁ := Metric.mem_ball_self hr₁0
    set M_F : ℝ := C_B * (C₀ / (q * ‖z₀‖) + C₂ * (q * ‖z₀‖) ^ 2)
    have hint_M : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then M_F else M_F * t ^ (-2 : ℝ))
        (Set.Ioi (0 : ℝ)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact IntegrableOn.union
        ((integrableOn_const (C := M_F) (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul M_F)
          (fun t ht ↦ by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
    refine hint_M.mono' (hF_meas z₀ hz₀_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hw_sec := harg_sec z₀ hz₀_ball t ht_pos
    set w : ℂ := (t : ℂ) / ((q : ℂ) * z₀)
    have hwnorm : ‖w‖ = t / (q * ‖z₀‖) := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hq0.le]
    have hκ_bd : ‖kappaTheta q w‖ ≤ C₀ / (q * ‖z₀‖) * t ∧
        ‖kappaTheta q w‖ ≤ C₂ * (q * ‖z₀‖) ^ 2 / t ^ 2 := by
      have h1 := hC₀ w hw_sec
      have h2 := hC₂ w hw_sec
      rw [norm_mul, norm_zpow, zpow_neg_one, hwnorm] at h1
      rw [norm_mul, norm_zpow, zpow_two, hwnorm, ← sq] at h2
      have h1_den : (1 : ℝ) ≤ (1 + t / (q * ‖z₀‖)) ^ 2 := by
        have : 0 ≤ t / (q * ‖z₀‖) := by positivity
        nlinarith
      have h1' : (t / (q * ‖z₀‖))⁻¹ * ‖kappaTheta q w‖ ≤ C₀ := h1.trans (div_le_self hC₀_nn h1_den)
      have h2' : (t / (q * ‖z₀‖)) ^ 2 * ‖kappaTheta q w‖ ≤ C₂ :=
        h2.trans (div_le_self hC₂_nn h1_den)
      refine ⟨?_, ?_⟩
      · rw [inv_mul_le_iff₀ (div_pos ht_pos (mul_pos hq0 hz₀_norm))] at h1'
        exact h1'.trans_eq (by ring)
      · rw [le_div_iff₀ (pow_pos ht_pos 2)]
        have htq : (t / (q * ‖z₀‖)) ^ 2 = t ^ 2 / (q * ‖z₀‖) ^ 2 := div_pow _ _ 2
        rw [htq, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (mul_pos hq0 hz₀_norm) 2)] at h2'
        linarith
    dsimp [F]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    split_ifs with hle
    · calc ‖B (t : ℂ)‖ * ‖kappaTheta q w‖ / t
          ≤ C_B * (C₀ / (q * ‖z₀‖) * t) / t := by
            gcongr
            · exact hB_bd t ht_pos
            · exact hκ_bd.1
        _ = C_B * (C₀ / (q * ‖z₀‖)) := by field_simp [ht_pos.ne']
        _ ≤ M_F := by dsimp [M_F]; gcongr; linarith [show 0 ≤ C₂ * (q * ‖z₀‖) ^ 2 by positivity]
    · have h1t : 1 < t := lt_of_not_ge hle
      have hinv3 : t ^ (-3 : ℝ) ≤ t ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1t.le (by norm_num)
      calc ‖B (t : ℂ)‖ * ‖kappaTheta q w‖ / t
          ≤ C_B * (C₂ * (q * ‖z₀‖) ^ 2 / t ^ 2) / t := by
            gcongr
            · exact hB_bd t ht_pos
            · exact hκ_bd.2
        _ = (C_B * (C₂ * (q * ‖z₀‖) ^ 2)) * t ^ (-3 : ℝ) := by
            rw [Real.rpow_neg ht_pos.le,
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
        _ ≤ (C_B * (C₂ * (q * ‖z₀‖) ^ 2)) * t ^ (-2 : ℝ) := by gcongr
        _ ≤ M_F * t ^ (-2 : ℝ) := by
            dsimp [M_F]; gcongr; linarith [show 0 ≤ C₀ / (q * ‖z₀‖) by positivity]
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hz₀_ball : z₀ ∈ Metric.ball z₀ r₁ := Metric.mem_ball_self hr₁0
    have hcont : ContinuousOn (fun t : ℝ ↦
        (deriv (kappaTheta q) ((t : ℂ) / ((q : ℂ) * z₀)) *
          (-((t : ℂ) / ((q : ℂ) * z₀ ^ 2)))) / (t : ℂ)) (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hmem := hsec_sub (harg_sec z₀ hz₀_ball t ht_pos)
      have han : AnalyticOnNhd ℂ (kappaTheta q) Complex.slitPlane :=
        hκ_diff.analyticOnNhd Complex.isOpen_slitPlane
      have hd_cont : ContinuousAt (deriv (kappaTheta q)) ((t : ℂ) / ((q : ℂ) * z₀)) :=
        (han _ hmem).deriv.continuousAt
      have hc1 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) / ((q : ℂ) * z₀)) t :=
        Complex.continuous_ofReal.continuousAt.div_const _
      have hc2 : ContinuousAt (fun s : ℝ ↦ -((s : ℂ) / ((q : ℂ) * z₀ ^ 2))) t :=
        (Complex.continuous_ofReal.continuousAt.div_const _).neg
      exact (((ContinuousAt.comp_of_eq hd_cont hc1 rfl).mul hc2).div
        Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht_pos.ne')).continuousWithinAt
    have heq : F' z₀ = fun t : ℝ ↦ B (t : ℂ) * ((deriv (kappaTheta q)
        ((t : ℂ) / ((q : ℂ) * z₀)) * (-((t : ℂ) / ((q : ℂ) * z₀ ^ 2)))) / (t : ℂ)) :=
      funext fun t ↦ by dsimp [F']; ring
    rw [heq]
    exact hB_meas.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
  set M_g : ℝ := (C_B / r_min) * (D₀ / (q * r_min) ^ 2 + q * r_max * D₂)
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then M_g else M_g * t ^ (-2 : ℝ)
  have hg_int : Integrable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    change IntegrableOn g (Set.Ioi (0 : ℝ))
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact IntegrableOn.union
      ((integrableOn_const (C := M_g) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ by simp [g, ht.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul M_g)
        (fun t ht ↦ by simp [g, not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r₁,
      ‖F' z t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    obtain ⟨hz_lo, hz_hi⟩ := hball_norm z hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hw_sec := harg_sec z hz t ht_pos
    set w : ℂ := (t : ℂ) / ((q : ℂ) * z)
    have hwnorm : ‖w‖ = t / (q * ‖z‖) := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hq0.le]
    have hwnorm_pos : 0 < ‖w‖ := by rw [hwnorm]; positivity
    have h1_den : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    have hd_lo : ‖w‖⁻¹ * ‖deriv (kappaTheta q) w‖ ≤ D₀ := by
      have hb := hD₀ w hw_sec
      rw [norm_mul, norm_zpow, zpow_neg_one] at hb
      exact hb.trans (div_le_self hD₀_nn h1_den)
    have hd_hi : ‖w‖ ^ 2 * ‖deriv (kappaTheta q) w‖ ≤ D₂ := by
      have hb := hD₂ w hw_sec
      rw [norm_mul, norm_zpow, zpow_two, ← sq] at hb
      exact hb.trans (div_le_self hD₂_nn h1_den)
    have hF'_eq : ‖F' z t‖ = (‖B (t : ℂ)‖ / ‖z‖) * (‖w‖ * ‖deriv (kappaTheta q) w‖ / t) := by
      dsimp [F', w]
      rw [norm_div, norm_mul, norm_mul, norm_neg, norm_div, norm_div, norm_mul, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
      field_simp [ht_pos.ne', hq0.ne', hz_pos.ne']
    rw [hF'_eq]
    have hpre_le : ‖B (t : ℂ)‖ / ‖z‖ ≤ C_B / r_min :=
      div_le_div₀ hCB (hB_bd t ht_pos) hr_min0 hz_lo
    dsimp [g]
    split_ifs with hle
    · have hwd : ‖w‖ * ‖deriv (kappaTheta q) w‖ / t ≤ D₀ / (q * r_min) ^ 2 := by
        have h1 : ‖w‖ * ‖deriv (kappaTheta q) w‖ / t =
            (‖w‖ ^ 2 / t) * (‖w‖⁻¹ * ‖deriv (kappaTheta q) w‖) := by
          field_simp [hwnorm_pos.ne', ht_pos.ne']
        have hw2 : ‖w‖ ^ 2 / t ≤ t / (q * r_min) ^ 2 := by
          rw [hwnorm, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (q * r_min) ^ 2 ≤ (q * ‖z‖) ^ 2 := by gcongr
          calc t ^ 2 * (q * r_min) ^ 2 ≤ t ^ 2 * (q * ‖z‖) ^ 2 := by gcongr
            _ = t * ((q * ‖z‖) ^ 2 * t) := by ring
        calc ‖w‖ * ‖deriv (kappaTheta q) w‖ / t
            = (‖w‖ ^ 2 / t) * (‖w‖⁻¹ * ‖deriv (kappaTheta q) w‖) := h1
          _ ≤ (t / (q * r_min) ^ 2) * D₀ := by gcongr
          _ ≤ (1 / (q * r_min) ^ 2) * D₀ := by gcongr
          _ = D₀ / (q * r_min) ^ 2 := by ring
      calc (‖B (t : ℂ)‖ / ‖z‖) * (‖w‖ * ‖deriv (kappaTheta q) w‖ / t)
          ≤ (C_B / r_min) * (D₀ / (q * r_min) ^ 2) := by gcongr
        _ ≤ M_g := by dsimp [M_g]; gcongr; linarith [show 0 ≤ q * r_max * D₂ by positivity]
    · have hwd : ‖w‖ * ‖deriv (kappaTheta q) w‖ / t ≤ (q * r_max * D₂) * t ^ (-2 : ℝ) := by
        have h1 : ‖w‖ * ‖deriv (kappaTheta q) w‖ / t =
            (‖w‖⁻¹ / t) * (‖w‖ ^ 2 * ‖deriv (kappaTheta q) w‖) := by
          field_simp [hwnorm_pos.ne', ht_pos.ne']
        have hw1 : ‖w‖⁻¹ / t = (q * ‖z‖) * t ^ (-2 : ℝ) := by
          rw [hwnorm, inv_div, div_div, Real.rpow_neg ht_pos.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        calc ‖w‖ * ‖deriv (kappaTheta q) w‖ / t
            = ((q * ‖z‖) * t ^ (-2 : ℝ)) * (‖w‖ ^ 2 * ‖deriv (kappaTheta q) w‖) := by
              rw [h1, hw1]
          _ ≤ ((q * r_max) * t ^ (-2 : ℝ)) * D₂ := by gcongr
          _ = (q * r_max * D₂) * t ^ (-2 : ℝ) := by ring
      calc (‖B (t : ℂ)‖ / ‖z‖) * (‖w‖ * ‖deriv (kappaTheta q) w‖ / t)
          ≤ (C_B / r_min) * ((q * r_max * D₂) * t ^ (-2 : ℝ)) := by gcongr
        _ ≤ M_g * t ^ (-2 : ℝ) := by
            dsimp [M_g]; rw [← mul_assoc]; gcongr
            linarith [show 0 ≤ D₀ / (q * r_min) ^ 2 by positivity]
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r₁,
      HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hmem := hsec_sub (harg_sec z hz t ht_pos)
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero (hsec_sub (hball_sec hz))
    have harg_deriv : HasDerivAt (fun w : ℂ ↦ (t : ℂ) / ((q : ℂ) * w))
        (-((t : ℂ) / ((q : ℂ) * z ^ 2))) z := by
      have hmul : HasDerivAt (fun w : ℂ ↦ (q : ℂ) * w) (q : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (q : ℂ)
      have hinv := (hmul.inv (mul_ne_zero hq_ne hz_ne)).const_mul (t : ℂ)
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      field_simp [hq_ne, hz_ne]
    have hk_deriv : HasDerivAt (kappaTheta q) (deriv (kappaTheta q) ((t : ℂ) / ((q : ℂ) * z)))
        ((t : ℂ) / ((q : ℂ) * z)) :=
      (hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hmem)).hasDerivAt
    exact (((hk_deriv.comp z harg_deriv).const_mul (B (t : ℂ))).div_const (t : ℂ)).congr_deriv
      (by dsimp [F'])
  have hint_deriv :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr₁0)
      (Eventually.mono (Metric.ball_mem_nhds z₀ hr₁0) hF_meas) hF_int hF'_meas h_bound hg_int
      h_diff).2
  refine hint_deriv.differentiableAt.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ ?_) |>.differentiableWithinAt
  rw [qLaplaceTheta_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp [F]; rw [kappaTheta_def]; ring

/-- Analyticity on `Complex.slitPlane` of `z ↦ qLaplaceTheta q B (q * z)` whenever `B` is
measurable and bounded on `(0, ∞)`. -/
theorem analyticOnNhd_qLaplaceTheta_of_bdd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} (hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B (t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))))
    {C_B : ℝ} (hCB : 0 ≤ C_B) (hB_bd : ∀ t : ℝ, 0 < t → ‖B (t : ℂ)‖ ≤ C_B) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ qLaplaceTheta q B ((q : ℂ) * z)) Complex.slitPlane :=
  (differentiableOn_qLaplaceTheta_of_bdd hq0 hq1 hB_meas hCB hB_bd).analyticOnNhd
    Complex.isOpen_slitPlane

end KappaThetaDerivative

end Papers.arxiv_2611_12688
