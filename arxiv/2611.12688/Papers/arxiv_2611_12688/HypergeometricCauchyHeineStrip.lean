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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.HypergeometricCauchyHeineContours
import Papers.arxiv_2611_12688.HypergeometricCauchyHeineHalfPlane

/-!
# Strip-Limit Cauchy–Heine Theorem

This module proves the general strip-limit theorem `cauchy_heine_strip_limit` relating the
logarithmic-strip boundary jump of two holomorphic branches to an improper $(0, \infty)$
Cauchy–Heine integral.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open QCalculus (phi11)
open scoped BigOperators Real Topology

section StripLimit

private lemma tendsto_sub_one_sub_exp_div_sq_hch :
    Tendsto (fun u : ℂ ↦ (1 - Complex.exp u + u) / u ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (ε / 3), lt_min zero_lt_one (by positivity), fun u hnu hu ↦ ?_⟩
  rw [dist_zero_right] at hu
  have hu1 : ‖u‖ / (Nat.succ 3 : ℝ) ≤ 1 / 2 := by
    have : ‖u‖ ≤ 1 := (hu.trans_le (min_le_left _ _)).le; linarith
  have hu_lt : ‖u‖ < ε / 3 := hu.trans_le (min_le_right _ _)
  have hbd := Complex.exp_bound' hu1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hbd
  have hbd' : ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 := by
    refine hbd.trans ?_
    have : (0 : ℝ) ≤ ‖u‖ ^ 3 := pow_nonneg (norm_nonneg u) 3
    norm_num [Nat.factorial]; linarith
  have hu_ne : u ≠ 0 := mem_compl_singleton_iff.mp hnu
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  rw [dist_eq_norm]
  have heq : (1 - Complex.exp u + u) / u ^ 2 - (-1 / 2 : ℂ) =
      -(Complex.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2 := by
    field_simp [hu_ne]; ring
  rw [heq, norm_div, norm_neg, norm_pow]
  calc ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ / ‖u‖ ^ 2
      ≤ ‖u‖ ^ 3 / ‖u‖ ^ 2 := div_le_div_of_nonneg_right hbd' (sq_nonneg _)
    _ = ‖u‖ := by field_simp [hnu_pos.ne']
    _ < ε / 3 := hu_lt
    _ < ε := by linarith

private lemma tendsto_exp_pole_removable_hch {g : ℂ → ℂ} {w_z yz : ℂ}
    (hg : DifferentiableAt ℂ g w_z) (hgz : g w_z = yz * Complex.exp w_z) :
    Tendsto (fun w : ℂ ↦ g w / (Complex.exp w - Complex.exp w_z) - yz / (w - w_z))
      (𝓝[≠] w_z) (𝓝 (deriv g w_z / Complex.exp w_z - yz / 2)) := by
  have ht_sub : Tendsto (fun w : ℂ ↦ w - w_z) (𝓝[≠] w_z) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have ht0 : Tendsto (fun w : ℂ ↦ w - w_z) (𝓝 w_z) (𝓝 (w_z - w_z)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      rw [sub_self] at ht0; exact ht0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw ↦ sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw)⟩
  have hslope : Tendsto (fun u : ℂ ↦ (Complex.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
    simpa [slope, Complex.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd
  have hinv_exp : Tendsto (fun u : ℂ ↦ u / (Complex.exp u - 1)) (𝓝[≠] 0) (𝓝 1) := by
    have heq : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ((Complex.exp u - 1) / u)⁻¹ = u / (Complex.exp u - 1) :=
      eventually_nhdsWithin_of_forall fun _ _ ↦ inv_div _ _
    refine Tendsto.congr' heq ?_
    simpa using hslope.inv₀ one_ne_zero
  have h1 : Tendsto (fun w : ℂ ↦
        (g w - g w_z) / (w - w_z) * ((w - w_z) / (Complex.exp (w - w_z) - 1)) /
          Complex.exp w_z)
      (𝓝[≠] w_z) (𝓝 (deriv g w_z * 1 / Complex.exp w_z)) :=
    ((hg.hasDerivAt.tendsto_slope_zero.comp ht_sub |>.congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ by
        simp [smul_eq_mul, div_eq_mul_inv, mul_comm])).mul
      (hinv_exp.comp ht_sub)).div_const _
  have h2 : Tendsto (fun w : ℂ ↦ yz *
        (((1 - Complex.exp (w - w_z) + (w - w_z)) / (w - w_z) ^ 2) *
          ((w - w_z) / (Complex.exp (w - w_z) - 1))))
      (𝓝[≠] w_z) (𝓝 (yz * ((-1 / 2) * 1))) :=
    tendsto_const_nhds.mul ((tendsto_sub_one_sub_exp_div_sq_hch.comp ht_sub).mul
      (hinv_exp.comp ht_sub))
  have heq : ∀ᶠ w in 𝓝[≠] w_z,
      (g w - g w_z) / (w - w_z) * ((w - w_z) / (Complex.exp (w - w_z) - 1)) / Complex.exp w_z +
        yz * (((1 - Complex.exp (w - w_z) + (w - w_z)) / (w - w_z) ^ 2) *
          ((w - w_z) / (Complex.exp (w - w_z) - 1))) =
      g w / (Complex.exp w - Complex.exp w_z) - yz / (w - w_z) := by
    filter_upwards [eventually_nhdsWithin_of_forall fun w hw ↦
      sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw),
      ht_sub.eventually_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos))] with w hw0 hw1
    have hexp_ne : Complex.exp (w - w_z) - 1 ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0)
      have hnorm : ‖w - w_z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw1
      have hk0 : k = 0 := by
        by_contra hkn
        have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
        have h2pi : 2 * Real.pi ≤ ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          nlinarith [Real.two_le_pi]
        rw [← hk] at h2pi; linarith [Real.two_le_pi]
      rw [hk0, Int.cast_zero, zero_mul] at hk; exact hw0 hk
    have hsplit : Complex.exp w - Complex.exp w_z =
        Complex.exp w_z * (Complex.exp (w - w_z) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hzw0 : Complex.exp w_z ≠ 0 := Complex.exp_ne_zero _
    rw [hsplit, hgz]
    field_simp [hw0, hexp_ne, hzw0]; ring
  convert (h1.add h2).congr' heq using 2; ring

/-- Auxiliary lemma `cauchy_heine_strip_limit` for the Cauchy–Heine proof. -/
lemma cauchy_heine_strip_limit (fPlus fMinus : ℂ → ℂ) (jump : ℝ → ℂ)
    (hfP_diff : DifferentiableOn ℂ fPlus {w : ℂ | -Real.pi / 4 < w.im ∧ w.im < 5 * Real.pi / 4})
    (hfM_diff : DifferentiableOn ℂ fMinus {w : ℂ | -5 * Real.pi / 4 < w.im ∧ w.im < Real.pi / 4})
    (hagree : ∀ x : ℝ, fPlus (x : ℂ) = fMinus (x : ℂ))
    (hjump : ∀ t : ℝ, 0 < t →
      fMinus ((Real.log t : ℂ) - Real.pi * Complex.I) -
          fPlus ((Real.log t : ℂ) + Real.pi * Complex.I) =
        2 * Real.pi * Complex.I * jump t)
    (hbd_small : ∃ C₀ ≥ (0 : ℝ), ∀ r : ℝ, 0 < r →
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖fPlus ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ C₀) ∧
      (∀ θ ∈ Set.Icc (-Real.pi) 0, ‖fMinus ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ C₀))
    (hdecay : ∀ δ > (0 : ℝ), ∃ R₁ ≥ (1 : ℝ), ∀ R ≥ R₁,
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖fPlus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ δ) ∧
      (∀ θ ∈ Set.Icc (-Real.pi) 0, ‖fMinus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ δ))
    (hjump_cont : ContinuousOn jump (Set.Ioi 0))
    (hjump_bd : ∃ C_j ≥ (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t →
      ‖jump t‖ ≤ C_j * (1 + t) ^ (-ε))
    {w₀ : ℂ} (hw₀_lo : 0 < w₀.im) (hw₀_hi : w₀.im < Real.pi) :
    fPlus w₀ = ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + Complex.exp w₀) := by
  let z₀ : ℂ := Complex.exp w₀
  have hz₀_ne : z₀ ≠ 0 := Complex.exp_ne_zero _
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  obtain ⟨C₀, hC₀, hsmall⟩ := hbd_small
  obtain ⟨C_j, hCj, ε, hε, hjb⟩ := hjump_bd
  have hrect_eq : ∀ (ρ R : ℝ), 0 < ρ → ρ < ‖z₀‖ → ‖z₀‖ < R →
      2 * Real.pi * Complex.I * ∫ t in ρ..R, jump t / ((t : ℂ) + z₀) =
        2 * Real.pi * Complex.I * fPlus w₀ -
          (Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
            fPlus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) -
          (Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
            fMinus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) +
          (Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
            fPlus ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) - z₀)) +
          (Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
            fMinus ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) - z₀)) := by
    intro ρ R hρ hρz hzR
    let a_x : ℝ := Real.log ρ
    let x_R : ℝ := Real.log R
    have ha_lt : a_x < w₀.re := by
      simpa [a_x, z₀, Complex.norm_exp, Real.log_exp] using Real.log_lt_log hρ hρz
    have hw_lt_R : w₀.re < x_R := by
      simpa [x_R, z₀, Complex.norm_exp, Real.log_exp] using Real.log_lt_log hz₀_pos hzR
    have ha_le_R : a_x ≤ x_R := ha_lt.le.trans hw_lt_R.le
    have hlow_rect :
        ((∫ x in a_x..x_R, fMinus ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) *
            Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) - z₀)) -
          (∫ x in a_x..x_R, fMinus ((x : ℂ) + (0 : ℝ) * Complex.I) *
            Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) - z₀))) +
          Complex.I * (∫ θ in (-Real.pi)..(0 : ℝ), fMinus ((x_R : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((x_R : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((x_R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) -
          Complex.I * (∫ θ in (-Real.pi)..(0 : ℝ), fMinus ((a_x : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((a_x : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((a_x : ℂ) + (θ : ℂ) * Complex.I) - z₀)) = 0 := by
      let GM : ℂ → ℂ := fun w ↦ fMinus w * Complex.exp w / (Complex.exp w - z₀)
      have hGM_pt : ∀ w : ℂ, w.im ∈ Set.Icc (-Real.pi) 0 → DifferentiableAt ℂ GM w :=
        fun w hw_im ↦ by
          have hmem_M : w ∈ {ζ : ℂ | -5 * Real.pi / 4 < ζ.im ∧ ζ.im < Real.pi / 4} :=
            ⟨by linarith [hw_im.1, Real.pi_pos], by linarith [hw_im.2, Real.pi_pos]⟩
          have hden : Complex.exp w - z₀ ≠ 0 := fun h0 ↦ by
            dsimp [z₀] at h0
            rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int] at h0
            obtain ⟨k, hk⟩ := h0
            have him := congrArg Complex.im hk
            simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero,
              sub_zero] at him
            have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hw_im.1, hw₀_hi, Real.pi_pos]
            have h2 : (k : ℝ) < 0 := by nlinarith [hw_im.2, hw₀_lo, Real.pi_pos]
            have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
            have h2' : k < 0 := by exact_mod_cast h2
            omega
          exact ((hfM_diff.differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const) |>.mem_nhds hmem_M)).mul
            Complex.differentiableAt_exp).div
            (Complex.differentiableAt_exp.sub_const z₀) hden
      have hGM_cont : ContinuousOn GM (Set.uIcc a_x x_R ×ℂ Set.uIcc (-Real.pi) 0) :=
        fun w hw ↦ (hGM_pt w (by
          simpa [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ 0)] using hw.2))
          |>.continuousAt.continuousWithinAt
      have hc := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable GM
        ⟨a_x, -Real.pi⟩ ⟨x_R, 0⟩ ∅ Set.countable_empty hGM_cont fun w hw ↦ by
          rw [min_eq_left (by linarith [Real.pi_pos] : -Real.pi ≤ 0),
            max_eq_right (by linarith [Real.pi_pos] : -Real.pi ≤ 0)] at hw
          exact hGM_pt w (Set.Ioo_subset_Icc_self hw.1.2)
      simpa [GM, smul_eq_mul] using hc
    have hhigh_rect :
        ((∫ x in a_x..x_R, fPlus ((x : ℂ) + (0 : ℝ) * Complex.I) *
            Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) - z₀)) -
          (∫ x in a_x..x_R, fPlus ((x : ℂ) + Real.pi * Complex.I) *
            Complex.exp ((x : ℂ) + Real.pi * Complex.I) /
            (Complex.exp ((x : ℂ) + Real.pi * Complex.I) - z₀))) +
          Complex.I * (∫ θ in (0 : ℝ)..Real.pi, fPlus ((x_R : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((x_R : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((x_R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) -
          Complex.I * (∫ θ in (0 : ℝ)..Real.pi, fPlus ((a_x : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((a_x : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((a_x : ℂ) + (θ : ℂ) * Complex.I) - z₀)) =
          2 * Real.pi * Complex.I * fPlus w₀ := by
      let g : ℂ → ℂ := fun w ↦ fPlus w * Complex.exp w
      have hg_diff_pt : ∀ w : ℂ, w.im ∈ Set.Icc 0 Real.pi → DifferentiableAt ℂ g w :=
        fun w hw ↦ by
          have hmem : w ∈ {ζ : ℂ | -Real.pi / 4 < ζ.im ∧ ζ.im < 5 * Real.pi / 4} :=
            ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩
          exact (hfP_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const) |>.mem_nhds hmem)).mul
            Complex.differentiableAt_exp
      have hw₀_mem : w₀ ∈ Set.Icc a_x x_R ×ℂ Set.Icc 0 Real.pi :=
        ⟨⟨ha_lt.le, hw_lt_R.le⟩, ⟨hw₀_lo.le, hw₀_hi.le⟩⟩
      let L : ℂ := deriv g w₀ / Complex.exp w₀ - fPlus w₀ / 2
      let H : ℂ → ℂ := fun w ↦
        if w = w₀ then L else g w / (Complex.exp w - z₀) - fPlus w₀ / (w - w₀)
      have hden_ne : ∀ w : ℂ, w.im ∈ Set.Icc 0 Real.pi → w ≠ w₀ → Complex.exp w - z₀ ≠ 0 :=
        fun w hw hne h0 ↦ by
          dsimp [z₀] at h0
          rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int] at h0
          obtain ⟨k, hk⟩ := h0
          have him := congrArg Complex.im hk
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero,
            sub_zero] at him
          have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hw.1, hw₀_hi, Real.pi_pos]
          have h2 : (k : ℝ) < 1 := by nlinarith [hw.2, hw₀_lo, Real.pi_pos]
          have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
          have h2' : k < 1 := by exact_mod_cast h2
          have hk0 : k = 0 := by omega
          rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
          exact hne hk
      have hH_diff : ∀ w : ℂ, w.im ∈ Set.Icc 0 Real.pi → w ≠ w₀ → DifferentiableAt ℂ H w :=
        fun w hw hne ↦ by
          have hd1 : DifferentiableAt ℂ (fun u ↦ g u / (Complex.exp u - z₀) - fPlus w₀ / (u - w₀))
              w :=
            ((hg_diff_pt w hw).div (Complex.differentiableAt_exp.sub_const z₀)
              (hden_ne w hw hne)).sub ((differentiableAt_const _).div
              (differentiableAt_fun_id.sub_const w₀) (sub_ne_zero.mpr hne))
          exact hd1.congr_of_eventuallyEq (Eventually.mono (isOpen_compl_singleton.mem_nhds hne)
            fun u hu ↦ by simp [H, mem_compl_singleton_iff.mp hu])
      have hH_cont : ContinuousOn H (Set.uIcc a_x x_R ×ℂ Set.uIcc 0 Real.pi) := by
        rw [Set.uIcc_of_le ha_le_R, Set.uIcc_of_le Real.pi_pos.le]
        intro w hw
        by_cases hne : w = w₀
        · rw [hne]
          have ht : Tendsto H (𝓝[≠] w₀) (𝓝 (H w₀)) := by
            have ht0 := tendsto_exp_pole_removable_hch (hg_diff_pt w₀ hw₀_mem.2) (by dsimp [g])
            rw [show H w₀ = L by simp [H]]
            refine ht0.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
            simp [H, mem_compl_singleton_iff.mp hu, z₀]
          have hca : ContinuousAt H w₀ := by
            rw [Metric.continuousAt_iff]; intro η hη
            obtain ⟨δ', hδ'0, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht η hη
            refine ⟨δ', hδ'0, fun {u} hu ↦ ?_⟩
            rcases eq_or_ne u w₀ with rfl | hne'
            · simpa using hη
            · exact hδ' hne' hu
          exact hca.continuousWithinAt
        · exact (hH_diff w hw.2 hne).continuousAt.continuousWithinAt
      have hc := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable H
        ⟨a_x, 0⟩ ⟨x_R, Real.pi⟩ {w₀} (countable_singleton w₀) hH_cont fun w hw ↦ by
          rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hw
          exact hH_diff w (Set.Ioo_subset_Icc_self hw.1.2) fun h0 ↦
            hw.2 (Set.mem_singleton_iff.mpr h0)
      have hinv := Complex.integral_boundary_rect_inv_sub ha_lt hw_lt_R hw₀_lo hw₀_hi
      have hside_split : ∀ (γ : ℝ → ℂ) (u v : ℝ), ContinuousOn γ (Set.uIcc u v) →
          (∀ t ∈ Set.uIcc u v, γ t ≠ w₀) →
          (∀ t ∈ Set.uIcc u v, (γ t).im ∈ Set.Icc 0 Real.pi) →
          (∫ t in u..v, H (γ t)) =
            (∫ t in u..v, g (γ t) / (Complex.exp (γ t) - z₀)) -
              fPlus w₀ * ∫ t in u..v, (γ t - w₀)⁻¹ := by
        intro γ u v hγ hne hmem
        have hcg : ContinuousOn (fun t ↦ g (γ t) / (Complex.exp (γ t) - z₀)) (Set.uIcc u v) :=
          fun t ht ↦ (((hg_diff_pt (γ t) (hmem t ht)).div
            (Complex.differentiableAt_exp.sub_const z₀)
            (hden_ne (γ t) (hmem t ht) (hne t ht))).continuousAt).comp_continuousWithinAt
            (hγ t ht)
        have hcp : ContinuousOn (fun t ↦ fPlus w₀ / (γ t - w₀)) (Set.uIcc u v) :=
          continuousOn_const.div (hγ.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hne t ht)
        have hcongr : ∫ t in u..v, H (γ t) =
            ∫ t in u..v, g (γ t) / (Complex.exp (γ t) - z₀) - fPlus w₀ / (γ t - w₀) :=
          intervalIntegral.integral_congr fun t _ ↦ by simp [H, hne t ‹_›]
        rw [hcongr, intervalIntegral.integral_sub hcg.intervalIntegrable hcp.intervalIntegrable]
        congr 1; simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      have huy : Set.uIcc 0 Real.pi = Set.Icc 0 Real.pi := Set.uIcc_of_le Real.pi_pos.le
      have hs1 := hside_split (fun x : ℝ ↦ (x : ℂ) + (0 : ℝ) * Complex.I) a_x x_R
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun x _ h0 ↦ hw₀_lo.ne' (by simpa using (congrArg Complex.im h0).symm))
        (fun x _ ↦ by simp [Real.pi_pos.le])
      have hs2 := hside_split (fun x : ℝ ↦ (x : ℂ) + Real.pi * Complex.I) a_x x_R
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun x _ h0 ↦ hw₀_hi.ne (by simpa using (congrArg Complex.im h0).symm))
        (fun x _ ↦ by simp [Real.pi_pos.le])
      have hs3 := hside_split (fun y : ℝ ↦ (x_R : ℂ) + (y : ℂ) * Complex.I) 0 Real.pi
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (fun y _ h0 ↦ hw_lt_R.ne' (by simpa using congrArg Complex.re h0))
        (fun y hy ↦ by simpa [← huy] using hy)
      have hs4 := hside_split (fun y : ℝ ↦ (a_x : ℂ) + (y : ℂ) * Complex.I) 0 Real.pi
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (fun y _ h0 ↦ ha_lt.ne (by simpa using congrArg Complex.re h0))
        (fun y hy ↦ by simpa [← huy] using hy)
      simp only at hc
      rw [hs1, hs2, hs3, hs4] at hc
      have hdiff_zero :
          (((∫ x in a_x..x_R, g ((x : ℂ) + (0 : ℝ) * Complex.I) /
              (Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) - z₀)) -
            (∫ x in a_x..x_R, g ((x : ℂ) + Real.pi * Complex.I) /
              (Complex.exp ((x : ℂ) + Real.pi * Complex.I) - z₀))) +
            (Complex.I • (∫ y in (0 : ℝ)..Real.pi, g ((x_R : ℂ) + (y : ℂ) * Complex.I) /
              (Complex.exp ((x_R : ℂ) + (y : ℂ) * Complex.I) - z₀)) -
            Complex.I • (∫ y in (0 : ℝ)..Real.pi, g ((a_x : ℂ) + (y : ℂ) * Complex.I) /
              (Complex.exp ((a_x : ℂ) + (y : ℂ) * Complex.I) - z₀)))) -
          fPlus w₀ * (((∫ x in a_x..x_R, ((x : ℂ) + (0 : ℝ) * Complex.I - w₀)⁻¹) -
            (∫ x in a_x..x_R, ((x : ℂ) + Real.pi * Complex.I - w₀)⁻¹)) +
            Complex.I * (∫ y in (0 : ℝ)..Real.pi, ((x_R : ℂ) + (y : ℂ) * Complex.I - w₀)⁻¹) -
            Complex.I *
              (∫ y in (0 : ℝ)..Real.pi, ((a_x : ℂ) + (y : ℂ) * Complex.I - w₀)⁻¹)) = 0 := by
        have := hc; simp only [smul_eq_mul] at this ⊢; linear_combination this
      rw [hinv, sub_eq_zero] at hdiff_zero
      dsimp only [g, smul_eq_mul] at hdiff_zero
      rw [← add_sub_assoc] at hdiff_zero
      exact hdiff_zero.trans (by ring)
    have hmid_eq :
        (∫ x in a_x..x_R, fMinus ((x : ℂ) + (0 : ℝ) * Complex.I) *
            Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) - z₀)) =
          ∫ x in a_x..x_R, fPlus ((x : ℂ) + (0 : ℝ) * Complex.I) *
            Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) - z₀) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [hagree x]
    have hbranch_eq :
        (∫ x in a_x..x_R, fMinus ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) *
            Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) - z₀)) -
          (∫ x in a_x..x_R, fPlus ((x : ℂ) + Real.pi * Complex.I) *
            Complex.exp ((x : ℂ) + Real.pi * Complex.I) /
            (Complex.exp ((x : ℂ) + Real.pi * Complex.I) - z₀)) =
          2 * Real.pi * Complex.I * ∫ t in ρ..R, jump t / ((t : ℂ) + z₀) := by
      let j_fn : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * jump t * ((t : ℂ) / ((t : ℂ) + z₀))
      have htz_ne : ∀ t : ℝ, 0 < t → (t : ℂ) + z₀ ≠ 0 := fun t ht h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at him
        have hz_im : 0 < z₀.im := by
          dsimp [z₀]; rw [Complex.exp_im]
          exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw₀_lo hw₀_hi)
        linarith
      have hj_cont : ContinuousOn j_fn (Set.Icc ρ R) :=
        (continuousOn_const.mul (hjump_cont.mono fun t (ht : t ∈ Set.Icc ρ R) ↦
          hρ.trans_le ht.1)).mul
          (Complex.continuous_ofReal.continuousOn.div
            (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
            fun t (ht : t ∈ Set.Icc ρ R) ↦ htz_ne t (hρ.trans_le ht.1))
      have h_rhs : 2 * Real.pi * Complex.I * ∫ t in ρ..R, jump t / ((t : ℂ) + z₀) =
          ∫ x in a_x..x_R, j_fn (Real.exp x) := by
        have hcon : 2 * Real.pi * Complex.I * ∫ t in ρ..R, jump t / ((t : ℂ) + z₀) =
            ∫ t in ρ..R, j_fn t / (t : ℂ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le (hρz.le.trans hzR.le)] at ht
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ.trans_le ht.1).ne'
          dsimp [j_fn]; field_simp [ht_ne, htz_ne t (hρ.trans_le ht.1)]
        rw [hcon, ← intervalIntegral_exp_eq_div_hch hρ (hρz.le.trans hzR.le) j_fn hj_cont]
      have hsub_int :
          (∫ x in a_x..x_R, fMinus ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) *
              Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) /
              (Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) - z₀)) -
            (∫ x in a_x..x_R, fPlus ((x : ℂ) + Real.pi * Complex.I) *
              Complex.exp ((x : ℂ) + Real.pi * Complex.I) /
              (Complex.exp ((x : ℂ) + Real.pi * Complex.I) - z₀)) =
          ∫ x in a_x..x_R,
            (fMinus ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) *
                Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) /
                (Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) - z₀) -
              fPlus ((x : ℂ) + Real.pi * Complex.I) *
                Complex.exp ((x : ℂ) + Real.pi * Complex.I) /
                (Complex.exp ((x : ℂ) + Real.pi * Complex.I) - z₀)) := by
        have hc_m : ContinuousOn (fun x : ℝ ↦
            fMinus ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) *
              Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) /
              (Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) - z₀)) (Set.uIcc a_x x_R) := by
          intro x _
          have hexp_ne : Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) - z₀ ≠ 0 := by
            rw [Complex.exp_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
              Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one, ← Complex.ofReal_exp]
            have := htz_ne (Real.exp x) (Real.exp_pos x)
            intro h0; apply this; linear_combination -h0
          have hm : ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) ∈
              {ζ : ℂ | -5 * Real.pi / 4 < ζ.im ∧ ζ.im < Real.pi / 4} := by
            simp; constructor <;> linarith [Real.pi_pos]
          have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦
              fMinus (ζ + (-Real.pi : ℝ) * Complex.I) *
                Complex.exp (ζ + (-Real.pi : ℝ) * Complex.I) /
                (Complex.exp (ζ + (-Real.pi : ℝ) * Complex.I) - z₀)) (x : ℂ) :=
            (((hfM_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const) |>.mem_nhds hm)).comp (x : ℂ)
              (differentiableAt_id.add_const _)).mul
              (differentiableAt_id.add_const _).cexp).div
              (((differentiableAt_id.add_const _).cexp).sub_const z₀) hexp_ne
          exact hd.continuousAt.comp_continuousWithinAt Complex.continuous_ofReal.continuousWithinAt
        have hc_p : ContinuousOn (fun x : ℝ ↦
            fPlus ((x : ℂ) + Real.pi * Complex.I) *
              Complex.exp ((x : ℂ) + Real.pi * Complex.I) /
              (Complex.exp ((x : ℂ) + Real.pi * Complex.I) - z₀)) (Set.uIcc a_x x_R) := by
          intro x _
          have hexp_ne : Complex.exp ((x : ℂ) + Real.pi * Complex.I) - z₀ ≠ 0 := by
            rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, ← Complex.ofReal_exp]
            have := htz_ne (Real.exp x) (Real.exp_pos x)
            intro h0; apply this; linear_combination -h0
          have hm : ((x : ℂ) + Real.pi * Complex.I) ∈
              {ζ : ℂ | -Real.pi / 4 < ζ.im ∧ ζ.im < 5 * Real.pi / 4} := by
            simp; constructor <;> linarith [Real.pi_pos]
          have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦
              fPlus (ζ + Real.pi * Complex.I) * Complex.exp (ζ + Real.pi * Complex.I) /
                (Complex.exp (ζ + Real.pi * Complex.I) - z₀)) (x : ℂ) :=
            (((hfP_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const) |>.mem_nhds hm)).comp (x : ℂ)
              (differentiableAt_id.add_const _)).mul
              (differentiableAt_id.add_const _).cexp).div
              (((differentiableAt_id.add_const _).cexp).sub_const z₀) hexp_ne
          exact hd.continuousAt.comp_continuousWithinAt Complex.continuous_ofReal.continuousWithinAt
        exact (intervalIntegral.integral_sub hc_m.intervalIntegrable hc_p.intervalIntegrable).symm
      rw [h_rhs, hsub_int]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hexpm : Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
        rw [Complex.exp_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
          inv_neg, inv_one, mul_neg_one, Complex.ofReal_exp]
      have hexpp : Complex.exp ((x : ℂ) + Real.pi * Complex.I) = -(Real.exp x : ℂ) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.ofReal_exp]
      rw [hexpm, hexpp]
      have hj := hjump (Real.exp x) (Real.exp_pos x)
      rw [Real.log_exp] at hj
      dsimp [j_fn]
      have hsub_eq : (x : ℂ) + (-Real.pi : ℝ) * Complex.I = (x : ℂ) - Real.pi * Complex.I := by
        push_cast; ring
      rw [hsub_eq, ← sub_div, ← sub_mul, hj]
      rw [show -(Real.exp x : ℂ) - z₀ = -((Real.exp x : ℂ) + z₀) by ring]
      field_simp [htz_ne (Real.exp x) (Real.exp_pos x)]
    rw [← hbranch_eq, ← add_zero (2 * Real.pi * Complex.I * fPlus w₀)]
    linear_combination hlow_rect + hhigh_rect + hmid_eq
  have hz_im : 0 < z₀.im := by
    dsimp [z₀]; rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw₀_lo hw₀_hi)
  have hfn_int : IntegrableOn (fun t : ℝ ↦ jump t / ((t : ℂ) + z₀)) (Set.Ioi 0) := by
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ jump t / ((t : ℂ) + z₀))
        (volume.restrict (Set.Ioi 0)) := by
      have hc : ContinuousOn (fun t : ℝ ↦ jump t / ((t : ℂ) + z₀)) (Set.Ioi 0) :=
        hjump_cont.div (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
          fun t ht h0 ↦ by
            have him := congrArg Complex.im h0
            simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at him
            linarith
      exact hc.aestronglyMeasurable measurableSet_Ioi
    obtain ⟨r_low, hr_low, c_low, hc_low, _, hlow⟩ :=
      slitPlane_add_ofReal_linear_lower (Complex.mem_slitPlane_iff.mpr (Or.inr hz_im.ne'))
    have hdom : IntegrableOn (fun t : ℝ ↦ (C_j / c_low) * (1 + t) ^ (-1 - ε)) (Set.Ioi 0) :=
      (integrableOn_Ioi_one_add_rpow_hch (by linarith : 1 < 1 + ε)).congr_fun
        (fun t _ ↦ by ring_nf) measurableSet_Ioi |>.const_mul (C_j / c_low)
    refine hdom.mono' hm (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    have hden := hlow z₀ (Metric.mem_ball_self hr_low) t ht.le
    rw [norm_div]
    calc ‖jump t‖ / ‖(t : ℂ) + z₀‖
        ≤ (C_j * (1 + t) ^ (-ε)) / (c_low * (1 + t)) :=
          div_le_div₀ (by positivity) (hjb t ht) (by positivity) hden
      _ = (C_j / c_low) * ((1 + t) ^ (-ε) * (1 + t) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; field_simp [hc_low.ne', (by positivity : (1 + t) ≠ 0)]
      _ = (C_j / c_low) * (1 + t) ^ (-1 - ε) := by
          rw [← Real.rpow_add (by positivity : 0 < 1 + t)]; congr 2; ring
  have hint_lim : Tendsto (fun R : ℝ ↦ ∫ t in (1 / R)..R, jump t / ((t : ℂ) + z₀))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀))) := by
    let fn : ℝ → ℂ := fun t ↦ jump t / ((t : ℂ) + z₀)
    have hdc : Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (1 / R) R).indicator fn t)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), fn t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖fn t‖)
        (Eventually.of_forall fun R ↦ hfn_int.1.indicator measurableSet_Ioc)
        (Eventually.of_forall fun R ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self fn t)
        hfn_int.norm ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hev : ∀ᶠ R : ℝ in atTop, (Set.Ioc (1 / R) R).indicator fn t = fn t := by
        filter_upwards [eventually_gt_atTop (max t (1 / t))] with R hR
        have htR : t ≤ R := (le_trans (le_max_left _ _) hR.le)
        have h1R : 1 / R < t := by
          have : 1 / t < R := lt_of_le_of_lt (le_max_right _ _) hR
          exact (div_lt_iff₀ (lt_trans (by positivity) this)).mpr
            (by rw [mul_comm]; exact (div_lt_iff₀ ht).mp this)
        exact Set.indicator_of_mem (show t ∈ Set.Ioc (1 / R) R from ⟨h1R, htR⟩) fn
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
    refine hdc.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hle : 1 / R ≤ R := by have := div_le_self zero_le_one hR1; linarith
    rw [intervalIntegral.integral_of_le hle]
    conv_lhs =>
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (fun t (ht : t ∈ Set.Ioc (1 / R) R) ↦
          lt_of_le_of_lt (one_div_nonneg.mpr (by linarith)) ht.1)]
  have hsmall_lim1 : Tendsto (fun R : ℝ ↦ Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
      fPlus ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) *
        Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) /
        (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun R : ℝ ↦ Real.pi * (C₀ * (1 / R) / (‖z₀‖ / 2))) atTop (𝓝 0) := by
      simpa only [one_div, zero_div, mul_zero] using
        (tendsto_const_nhds (x := Real.pi)).mul
          (((tendsto_const_nhds (x := C₀)).mul tendsto_inv_atTop_zero).div_const (‖z₀‖ / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (max 1 (2 / ‖z₀‖))] with R hR
    have hR0 : 0 < R := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hR
    have h1R_pos : 0 < 1 / R := one_div_pos.mpr hR0
    have h1R_le : 1 / R ≤ ‖z₀‖ / 2 := by
      have : 2 / ‖z₀‖ < R := lt_of_le_of_lt (le_max_right _ _) hR
      rw [div_le_div_iff₀ hR0 two_pos]
      linarith [(div_lt_iff₀ hz₀_pos).mp this]
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₀ * (1 / R) / (‖z₀‖ / 2)) fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hθ_cc : θ ∈ Set.Icc (0 : ℝ) Real.pi := Set.Ioc_subset_Icc_self hθ
      have hexp_norm : ‖Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I)‖ = 1 / R := by
        rw [Complex.norm_exp]; simp [Real.exp_neg, Real.exp_log hR0]
      have hden :
          ‖z₀‖ / 2 ≤ ‖Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀‖ := by
        have htri :=
          norm_sub_norm_le z₀ (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I))
        rw [norm_sub_rev, hexp_norm] at htri; linarith
      rw [norm_div, norm_mul, hexp_norm]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right ((hsmall (1 / R) h1R_pos).1 θ hθ_cc) h1R_pos.le)
        (by positivity) hden
    · rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm]
  have hsmall_lim2 : Tendsto (fun R : ℝ ↦ Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
      fMinus ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) *
        Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) /
        (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun R : ℝ ↦ Real.pi * (C₀ * (1 / R) / (‖z₀‖ / 2))) atTop (𝓝 0) := by
      simpa only [one_div, zero_div, mul_zero] using
        (tendsto_const_nhds (x := Real.pi)).mul
          (((tendsto_const_nhds (x := C₀)).mul tendsto_inv_atTop_zero).div_const (‖z₀‖ / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (max 1 (2 / ‖z₀‖))] with R hR
    have hR0 : 0 < R := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hR
    have h1R_pos : 0 < 1 / R := one_div_pos.mpr hR0
    have h1R_le : 1 / R ≤ ‖z₀‖ / 2 := by
      have : 2 / ‖z₀‖ < R := lt_of_le_of_lt (le_max_right _ _) hR
      rw [div_le_div_iff₀ hR0 two_pos]
      linarith [(div_lt_iff₀ hz₀_pos).mp this]
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₀ * (1 / R) / (‖z₀‖ / 2)) fun θ hθ ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ 0)] at hθ
      have hθ_cc : θ ∈ Set.Icc (-Real.pi) 0 := Set.Ioc_subset_Icc_self hθ
      have hexp_norm : ‖Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I)‖ = 1 / R := by
        rw [Complex.norm_exp]; simp [Real.exp_neg, Real.exp_log hR0]
      have hden :
          ‖z₀‖ / 2 ≤ ‖Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀‖ := by
        have htri :=
          norm_sub_norm_le z₀ (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I))
        rw [norm_sub_rev, hexp_norm] at htri; linarith
      rw [norm_div, norm_mul, hexp_norm]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right ((hsmall (1 / R) h1R_pos).2 θ hθ_cc) h1R_pos.le)
        (by positivity) hden
    · rw [zero_sub, abs_neg, abs_neg, abs_of_pos Real.pi_pos, mul_comm]
  have hbig_lim1 : Tendsto (fun R : ℝ ↦ Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
      fPlus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
        Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
        (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨R₁, _, hR₁⟩ := hdecay (η / (4 * Real.pi)) (by positivity)
    refine ⟨max R₁ (2 * ‖z₀‖ + 1), fun R hR ↦ ?_⟩
    have hR_R₁ : R₁ ≤ R := (le_max_left _ _).trans hR
    have hR_z : 2 * ‖z₀‖ + 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := by linarith [norm_nonneg z₀]
    rw [dist_zero_right, norm_mul, Complex.norm_I, one_mul]
    have hle : ‖∫ θ in (0 : ℝ)..Real.pi,
        fPlus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
          Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
          (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)‖ ≤
        (η / (4 * Real.pi)) * 2 * |Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hθ_cc : θ ∈ Set.Icc (0 : ℝ) Real.pi := Set.Ioc_subset_Icc_self hθ
      have hexp_norm : ‖Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ = R := by
        rw [Complex.norm_exp]; simp [Real.exp_log hR0]
      have hden : R / 2 ≤ ‖Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀‖ := by
        have htri := norm_sub_norm_le (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) z₀
        rw [hexp_norm] at htri; linarith
      rw [norm_div, norm_mul, hexp_norm]
      calc ‖fPlus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ * R /
            ‖Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀‖
          ≤ ((η / (4 * Real.pi)) * R) / (R / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right ((hR₁ R hR_R₁).1 θ hθ_cc) hR0.le) (by positivity) hden
        _ = (η / (4 * Real.pi)) * 2 := by field_simp [hR0.ne']
    refine hle.trans_lt ?_
    rw [sub_zero, abs_of_pos Real.pi_pos]
    calc (η / (4 * Real.pi)) * 2 * Real.pi = η / 2 := by field_simp [Real.pi_pos.ne']; norm_num
      _ < η := by linarith
  have hbig_lim2 : Tendsto (fun R : ℝ ↦ Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
      fMinus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
        Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
        (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨R₁, _, hR₁⟩ := hdecay (η / (4 * Real.pi)) (by positivity)
    refine ⟨max R₁ (2 * ‖z₀‖ + 1), fun R hR ↦ ?_⟩
    have hR_R₁ : R₁ ≤ R := (le_max_left _ _).trans hR
    have hR_z : 2 * ‖z₀‖ + 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := by linarith [norm_nonneg z₀]
    rw [dist_zero_right, norm_mul, Complex.norm_I, one_mul]
    have hle : ‖∫ θ in (-Real.pi)..(0 : ℝ),
        fMinus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
          Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
          (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)‖ ≤
        (η / (4 * Real.pi)) * 2 * |0 - -Real.pi| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ 0)] at hθ
      have hθ_cc : θ ∈ Set.Icc (-Real.pi) 0 := Set.Ioc_subset_Icc_self hθ
      have hexp_norm : ‖Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ = R := by
        rw [Complex.norm_exp]; simp [Real.exp_log hR0]
      have hden : R / 2 ≤ ‖Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀‖ := by
        have htri := norm_sub_norm_le (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) z₀
        rw [hexp_norm] at htri; linarith
      rw [norm_div, norm_mul, hexp_norm]
      calc ‖fMinus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ * R /
            ‖Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀‖
          ≤ ((η / (4 * Real.pi)) * R) / (R / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right ((hR₁ R hR_R₁).2 θ hθ_cc) hR0.le) (by positivity) hden
        _ = (η / (4 * Real.pi)) * 2 := by field_simp [hR0.ne']
    refine hle.trans_lt ?_
    rw [zero_sub, abs_neg, abs_neg, abs_of_pos Real.pi_pos]
    calc (η / (4 * Real.pi)) * 2 * Real.pi = η / 2 := by field_simp [Real.pi_pos.ne']; norm_num
      _ < η := by linarith
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      2 * Real.pi * Complex.I * fPlus w₀ -
        (Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
          fPlus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) -
        (Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
          fMinus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) +
        (Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
          fPlus ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀)) +
        (Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
          fMinus ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) *
            Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀)))
      atTop (𝓝 (2 * Real.pi * Complex.I * fPlus w₀)) := by
    simpa only [sub_zero, add_zero] using
      ((((tendsto_const_nhds (x := 2 * Real.pi * Complex.I * fPlus w₀)).sub hbig_lim1).sub
        hbig_lim2).add hsmall_lim1).add hsmall_lim2
  have hlim_lhs := (tendsto_const_nhds (x := 2 * Real.pi * Complex.I)).mul hint_lim
  have heq_ev :
      (fun R : ℝ ↦ 2 * Real.pi * Complex.I * ∫ t in (1 / R)..R, jump t / ((t : ℂ) + z₀)) =ᶠ[atTop]
      fun R : ℝ ↦
        2 * Real.pi * Complex.I * fPlus w₀ -
          (Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
            fPlus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) -
          (Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
            fMinus ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) - z₀)) +
          (Complex.I * ∫ θ in (0 : ℝ)..Real.pi,
            fPlus ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀)) +
          (Complex.I * ∫ θ in (-Real.pi)..(0 : ℝ),
            fMinus ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) *
              Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) /
              (Complex.exp ((Real.log (1 / R) : ℂ) + (θ : ℂ) * Complex.I) - z₀)) := by
    filter_upwards [eventually_gt_atTop (max (2 / ‖z₀‖) (2 * ‖z₀‖ + 1))] with R hR
    have hR_z : 2 * ‖z₀‖ + 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hR0 : 0 < R := by linarith [norm_nonneg z₀]
    have h1R_pos : 0 < 1 / R := one_div_pos.mpr hR0
    have h1R_lt : 1 / R < ‖z₀‖ := by
      have : 2 / ‖z₀‖ < R := lt_of_le_of_lt (le_max_left _ _) hR
      exact (div_lt_iff₀ hR0).mpr (by nlinarith [(div_lt_iff₀ hz₀_pos).mp this])
    exact hrect_eq (1 / R) R h1R_pos h1R_lt (by linarith [norm_nonneg z₀])
  have h2pi_eq := tendsto_nhds_unique (hlim_lhs.congr' heq_ev) hlim_rhs
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_pos.ne', Complex.I_ne_zero]
  exact (mul_left_cancel₀ h2pi_ne h2pi_eq).symm


end StripLimit

end Papers.arxiv_2611_12688
