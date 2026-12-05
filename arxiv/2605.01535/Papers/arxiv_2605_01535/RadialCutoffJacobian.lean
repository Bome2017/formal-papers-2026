module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.SphericalAsymptotics

import PaperLib.Analysis.Quasiregular.SphericalMorrey
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Spherical Cofactor Convergence and Radial-Cutoff Distributional Jacobian

This module proves spherical cofactor convergence for mappings in
$W^{1,p}_{\mathrm{loc}}(\Omega; E) \cap L^\infty_{\mathrm{loc}}(\Omega; E)$ ($p > n - 1$) and
identifies the distributional Jacobian pairing $\langle \mathcal{J}_f, \eta \rangle$ on
concentric half-radius radial cutoffs as a radial average of boundary cofactor integrals,
supporting Proposition 1.4 (`\label{positive part}`, lines 295–338) of Stanislav Hencl and
Yi Ru-Ya Zhang, *Bounded Continuous weak quasiregular mappings that fail to be quasiregular*
(`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`).

## Main declarations

* `Papers.«arxiv-2605.01535».ae_sphere_tendsto_adjugate_apply`,
  `Papers.«arxiv-2605.01535».exists_smooth_seq_radialCutoff_half`,
  `Papers.«arxiv-2605.01535».distributionalJacobian_radialCutoff_half_eq`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 286–338 (`\label{positive part}`, Proposition 1.4): distributional Jacobian on radial
    cutoff test functions.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace MeasureTheory NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section DistributionalRegularityAndQuasiregularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_integral_adjugate_apply_sub_zero (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) (μ : Measure E) [IsFiniteMeasure μ]
    {C_bnd : ℝ} (_hC : 0 ≤ C_bnd) {f : E → E} {Df : E → E →L[ℝ] E} {u : ℕ → E → E}
    (hu : ∀ j, ContDiff ℝ 2 (u j)) (huC : ∀ j y, ‖u j y‖ ≤ C_bnd)
    (hfC : ∀ᵐ y ∂μ, ‖f y‖ ≤ C_bnd) (hf_meas : AEStronglyMeasurable f μ)
    (hDf_int : Integrable (fun y ↦ ‖Df y‖ ^ p) μ) (hDf_meas : AEStronglyMeasurable Df μ)
    (hu_int : ∀ j, Integrable (fun y ↦ ‖u j y - f y‖ ^ p) μ)
    (hDu_int : ∀ j, Integrable (fun y ↦ ‖fderiv ℝ (u j) y - Df y‖ ^ p) μ)
    (hu_lim : Tendsto (fun j ↦ ∫ y, ‖u j y - f y‖ ^ p ∂μ) atTop (𝓝 0))
    (hDu_lim : Tendsto (fun j ↦ ∫ y, ‖fderiv ℝ (u j) y - Df y‖ ^ p ∂μ) atTop (𝓝 0)) :
    Integrable (fun y ↦ (Df y).adjugate (f y)) μ ∧
    Tendsto (fun j ↦ ∫ y, ‖(fderiv ℝ (u j) y).adjugate (u j y) - (Df y).adjugate (f y)‖ ∂μ)
      atTop (𝓝 0) := by
  let n := finrank ℝ E
  have h1 : 1 ≤ n := by omega
  have hq_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hq_lt_p : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
  have hp_pos : 0 < p := hq_pos.trans hq_lt_p
  have hp1 : 1 < p := by
    linarith [show (1 : ℝ) ≤ (n - 1 : ℕ) by exact_mod_cast (by omega : 1 ≤ n - 1)]
  let r : ℝ := p / (n - 1 : ℕ)
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div hq_pos]; exact hq_lt_p
  let r' : ℝ := r / (r - 1)
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div (by linarith)]; linarith
  have hconj_r : Real.HolderConjugate r r' := by
    rw [Real.holderConjugate_iff]; refine ⟨hr1, ?_⟩
    dsimp [r']; field_simp [show r - 1 ≠ 0 by linarith]; ring
  have hadj_c : Continuous fun A : E →L[ℝ] E ↦ A.adjugate :=
    (ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous
  have hadj_r_int : Integrable (fun y ↦ ‖(Df y).adjugate‖ ^ r) μ := by
    refine (hDf_int.const_mul ((n : ℝ) ^ r)).mono'
      ((hadj_c.comp_aestronglyMeasurable hDf_meas).norm.aemeasurable.pow_const
        r).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖(Df y).adjugate‖ ^ r
        ≤ ((n : ℝ) * ‖Df y‖ ^ (n - 1)) ^ r :=
          Real.rpow_le_rpow (norm_nonneg _) (ContinuousLinearMap.opNorm_adjugate_le (Df y))
            (zero_lt_one.trans hr1).le
      _ = (n : ℝ) ^ r * ‖Df y‖ ^ p := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _),
            ← Real.rpow_natCast ‖Df y‖, ← Real.rpow_mul (norm_nonneg _),
            show ((n - 1 : ℕ) : ℝ) * r = p by dsimp [r]; exact mul_div_cancel₀ p hq_pos.ne']
  have hadj_1_int : Integrable (fun y ↦ ‖(Df y).adjugate‖) μ := by
    simpa [Real.rpow_one] using (integral_rpow_le_of_lt μ zero_lt_one hr1
      (hadj_c.comp_aestronglyMeasurable hDf_meas).norm hadj_r_int (fun _ ↦ norm_nonneg _)).1
  have hint_f : Integrable (fun y ↦ (Df y).adjugate (f y)) μ := by
    refine (hadj_1_int.const_mul C_bnd).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hadj_c.comp_aestronglyMeasurable hDf_meas).prodMk hf_meas)) ?_
    filter_upwards [hfC] with y hfy
    rw [mul_comm C_bnd]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hfy (norm_nonneg _))
  refine ⟨hint_f, ?_⟩
  have hpow_lim : ∀ {α : ℝ}, 0 < α → α < p →
      ∀ {g : ℕ → E → ℝ}, (∀ j y, 0 ≤ g j y) → (∀ j, AEStronglyMeasurable (g j) μ) →
      (∀ j, Integrable (fun y ↦ g j y ^ p) μ) →
      Tendsto (fun j ↦ ∫ y, g j y ^ p ∂μ) atTop (𝓝 0) →
      Tendsto (fun j ↦ ∫ y, g j y ^ α ∂μ) atTop (𝓝 0) := by
    intro α hα_pos hα_lt g hg_nn hg_m hg_ip hg_lim
    have hc := (((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt
      (x := 0) |>.tendsto.comp hg_lim).rpow_const (Or.inr hα_pos.le)).const_mul
      ((μ univ).toReal ^ (1 - α / p))
    rw [Real.zero_rpow (by positivity), Real.zero_rpow hα_pos.ne', mul_zero] at hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (hg_nn _ _) α) fun j ↦
      (integral_rpow_le_of_lt μ hα_pos hα_lt (hg_m j) (hg_ip j) (hg_nn j)).2
  have hu_1 : Tendsto (fun j ↦ ∫ y, ‖u j y - f y‖ ∂μ) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using hpow_lim zero_lt_one hp1 (fun _ _ ↦ norm_nonneg _)
      (fun j ↦ ((hu j).continuous.aestronglyMeasurable.sub hf_meas).norm) hu_int hu_lim
  have hadj_diff_int : ∀ j, Integrable (fun y ↦ ‖(Df y).adjugate‖ * ‖u j y - f y‖) μ := fun j ↦
    (hadj_1_int.const_mul (2 * C_bnd)).mono'
      ((hadj_c.comp_aestronglyMeasurable hDf_meas).norm.mul
        ((hu j).continuous.aestronglyMeasurable.sub hf_meas).norm)
      (hfC.mono fun y hy ↦ by
        have hsub : ‖u j y - f y‖ ≤ 2 * C_bnd := by linarith [norm_sub_le (u j y) (f y), huC j y]
        rw [Real.norm_of_nonneg (by positivity), mul_comm (2 * C_bnd)]
        exact mul_le_mul_of_nonneg_left hsub (norm_nonneg _))
  have hterm1 : Tendsto (fun j ↦ ∫ y, ‖(Df y).adjugate‖ * ‖u j y - f y‖ ∂μ) atTop (𝓝 0) := by
    let M_a := (∫ y, ‖(Df y).adjugate‖ ^ r ∂μ) ^ (1 / r)
    have hu_1s : Tendsto (fun j ↦ (2 * C_bnd) ^ (r' - 1) * ∫ y, ‖u j y - f y‖ ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu_1.const_mul ((2 * C_bnd) ^ (r' - 1))
    have hc := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / r')).continuousAt
      (x := 0) |>.tendsto.comp hu_1s).const_mul M_a
    rw [Real.zero_rpow (by positivity), mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ ↦ integral_nonneg fun _ ↦ by positivity) fun j ↦ ?_
    have h1_int : Integrable (fun y ↦ ‖u j y - f y‖) μ := by
      simpa [Real.rpow_one] using (integral_rpow_le_of_lt μ zero_lt_one hp1
        ((hu j).continuous.aestronglyMeasurable.sub hf_meas).norm (hu_int j)
        (fun _ ↦ norm_nonneg _)).1
    have hr'_pt : ∀ᵐ y ∂μ, ‖u j y - f y‖ ^ r' ≤ (2 * C_bnd) ^ (r' - 1) * ‖u j y - f y‖ :=
      hfC.mono fun y hy ↦ by
        have hsub : ‖u j y - f y‖ ≤ 2 * C_bnd := by linarith [norm_sub_le (u j y) (f y), huC j y]
        rw [show ‖u j y - f y‖ ^ r' = ‖u j y - f y‖ ^ (r' - 1) * ‖u j y - f y‖ by
          rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith)]; ring_nf]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hsub (by linarith)) (norm_nonneg _)
    have hr'_int : Integrable (fun y ↦ ‖u j y - f y‖ ^ r') μ :=
      (h1_int.const_mul ((2 * C_bnd) ^ (r' - 1))).mono'
        (((hu j).continuous.aestronglyMeasurable.sub hf_meas).norm.aemeasurable.pow_const
          r').aestronglyMeasurable
        (hr'_pt.mono fun y hy ↦ by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    exact (integral_mul_le_of_holder μ hconj_r (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (hadj_c.comp_aestronglyMeasurable hDf_meas).norm
      ((hu j).continuous.aestronglyMeasurable.sub hf_meas).norm hadj_r_int hr'_int
      (hadj_diff_int j)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (by
          change ∫ y, ‖u j y - f y‖ ^ r' ∂μ ≤ (2 * C_bnd) ^ (r' - 1) * ∫ y, ‖u j y - f y‖ ∂μ
          rw [← integral_const_mul]; exact integral_mono_ae hr'_int (h1_int.const_mul _) hr'_pt)
        (by positivity)) (by positivity))
  have hDu_m : ∀ j, AEStronglyMeasurable (fun y ↦ ‖fderiv ℝ (u j) y - Df y‖) μ := fun j ↦
    (((hu j).continuous_fderiv (by norm_num)).aestronglyMeasurable.sub hDf_meas).norm
  have h_adj_lim : Tendsto (fun j ↦ ∫ y,
      ‖(fderiv ℝ (u j) y).adjugate - (Df y).adjugate‖ ∂μ) atTop (𝓝 0) := by
    by_cases hn2 : n = 2
    · have hDu_1 : Tendsto (fun j ↦ ∫ y, ‖fderiv ℝ (u j) y - Df y‖ ∂μ) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using hpow_lim zero_lt_one hp1 (fun _ _ ↦ norm_nonneg _)
          hDu_m hDu_int hDu_lim
      have h1_int : ∀ j, Integrable (fun y ↦ ‖fderiv ℝ (u j) y - Df y‖) μ := fun j ↦ by
        simpa [Real.rpow_one] using (integral_rpow_le_of_lt μ zero_lt_one hp1
          (hDu_m j) (hDu_int j) (fun _ ↦ norm_nonneg _)).1
      have hpt2 : ∀ j y, ‖(fderiv ℝ (u j) y).adjugate - (Df y).adjugate‖ ≤
          2 * ‖fderiv ℝ (u j) y - Df y‖ := fun j y ↦ by
        have hb := ContinuousLinearMap.opNorm_adjugate_sub_le (fderiv ℝ (u j) y) (Df y)
        have hfin2 : finrank ℝ E = 2 := hn2
        rw [hfin2] at hb; norm_num at hb; exact hb
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hDu_1.const_mul 2)
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
      rw [← integral_const_mul]
      refine integral_mono (((h1_int j).const_mul 2).mono'
        (((hadj_c.comp ((hu j).continuous_fderiv (by norm_num))).aestronglyMeasurable.sub
          (hadj_c.comp_aestronglyMeasurable hDf_meas)).norm)
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt2 j y))
        ((h1_int j).const_mul 2) (hpt2 j)
    · have hn3 : 3 ≤ n := by omega
      let q₂ : ℝ := (n - 2 : ℕ)
      have hq₂_pos : 0 < q₂ := by dsimp [q₂]; exact_mod_cast (by omega : 0 < n - 2)
      have hq₂_lt_p : q₂ < p := by
        dsimp [q₂]; rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        linarith [show (2 : ℝ) ≤ n by exact_mod_cast hdim]
      let s : ℝ := p / q₂
      have hs1 : 1 < s := by dsimp [s]; rw [one_lt_div hq₂_pos]; exact hq₂_lt_p
      let s' : ℝ := s / (s - 1)
      have hs'1 : 1 < s' := by dsimp [s']; rw [one_lt_div (by linarith)]; linarith
      have hs'_lt_p : s' < p := by
        have hinv : 1 / p < 1 / s' := by
          have : 1 / s' = 1 - q₂ / p := by
            dsimp [s', s]; field_simp [hq₂_pos.ne', hp_pos.ne', show p - q₂ ≠ 0 by linarith]
          rw [this, lt_sub_iff_add_lt, ← add_div, div_lt_one hp_pos]
          dsimp [q₂]; rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
          have : (n - 1 : ℕ) = (n - 2) + 1 := by omega
          linarith [hq_lt_p]
        exact (one_div_lt_one_div hp_pos (zero_lt_one.trans hs'1)).1 hinv
      have hconj_s : Real.HolderConjugate s s' := by
        rw [Real.holderConjugate_iff]; refine ⟨hs1, ?_⟩
        dsimp [s']; field_simp [show s - 1 ≠ 0 by linarith]; ring
      let B_p : ℝ := (2 : ℝ) ^ p * (1 + (2 : ℝ) ^ p * ∫ y, ‖Df y‖ ^ p ∂μ)
      have hBp_nn : 0 ≤ B_p := by
        have := integral_nonneg (f := fun y ↦ ‖Df y‖ ^ p) (μ := μ) fun y ↦
          Real.rpow_nonneg (norm_nonneg (Df y)) p
        positivity
      let C_s : ℝ := (n : ℝ) * ((n - 1 : ℕ) : ℝ) * B_p ^ (1 / s)
      have hs'_lim := hpow_lim (zero_lt_one.trans hs'1) hs'_lt_p (fun _ _ ↦ norm_nonneg _)
        hDu_m hDu_int hDu_lim
      have hc := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / s')).continuousAt
        (x := 0) |>.tendsto.comp hs'_lim).const_mul C_s
      rw [Real.zero_rpow (by positivity), mul_zero] at hc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hDu_lim.eventually (gt_mem_nhds zero_lt_one)] with j hj1
      let G_j : E → ℝ := fun y ↦ (‖fderiv ℝ (u j) y‖ + ‖Df y‖) ^ (n - 2)
      have hGj_m : AEStronglyMeasurable G_j μ :=
        ((((hu j).continuous_fderiv (by norm_num)).aestronglyMeasurable.norm.add
          hDf_meas.norm).aemeasurable.pow_const (n - 2)).aestronglyMeasurable
      have hGj_pt : ∀ y, G_j y ^ s ≤
          (2 : ℝ) ^ p * (‖fderiv ℝ (u j) y - Df y‖ ^ p + (2 : ℝ) ^ p * ‖Df y‖ ^ p) := fun y ↦ by
        dsimp [G_j]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((n - 2 : ℕ) : ℝ) * s = p by dsimp [s, q₂]; exact mul_div_cancel₀ p hq₂_pos.ne']
        have htri : ‖fderiv ℝ (u j) y‖ ≤ ‖fderiv ℝ (u j) y - Df y‖ + ‖Df y‖ := by
          simpa [sub_add_cancel] using norm_add_le (fderiv ℝ (u j) y - Df y) (Df y)
        calc (‖fderiv ℝ (u j) y‖ + ‖Df y‖) ^ p
            ≤ (‖fderiv ℝ (u j) y - Df y‖ + 2 * ‖Df y‖) ^ p :=
              Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le
          _ ≤ (2 : ℝ) ^ p * (‖fderiv ℝ (u j) y - Df y‖ ^ p + (2 * ‖Df y‖) ^ p) :=
              rpow_add_le_two_rpow_mul (norm_nonneg _) (by positivity) hp_pos.le
          _ = (2 : ℝ) ^ p * (‖fderiv ℝ (u j) y - Df y‖ ^ p + (2 : ℝ) ^ p * ‖Df y‖ ^ p) := by
              rw [Real.mul_rpow zero_le_two (norm_nonneg _)]
      have hGj_s_int : Integrable (fun y ↦ G_j y ^ s) μ :=
        ((hDu_int j).add (hDf_int.const_mul ((2 : ℝ) ^ p))).const_mul ((2 : ℝ) ^ p) |>.mono'
          (hGj_m.aemeasurable.pow_const s).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]; exact hGj_pt y)
      have hs'_int := (integral_rpow_le_of_lt μ (zero_lt_one.trans hs'1) hs'_lt_p
        (hDu_m j) (hDu_int j) (fun _ ↦ norm_nonneg _)).1
      have h_hold_int : Integrable (fun y ↦ G_j y * ‖fderiv ℝ (u j) y - Df y‖) μ := by
        refine (hGj_s_int.add hs'_int).mono' (hGj_m.mul (hDu_m j)) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.2 (zero_lt_one.trans hs1).le)
          (inv_nonneg.2 (zero_lt_one.trans hs'1).le)
          (Real.rpow_nonneg (by positivity : 0 ≤ G_j y) s)
          (Real.rpow_nonneg (norm_nonneg (fderiv ℝ (u j) y - Df y)) s')
          hconj_s.inv_add_inv_eq_one
        rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (zero_lt_one.trans hs1).ne',
          Real.rpow_one, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ (zero_lt_one.trans hs'1).ne', Real.rpow_one] at hgm
        exact hgm.trans (add_le_add
          (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) s)
            (inv_le_one_of_one_le₀ hs1.le))
          (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) s')
            (inv_le_one_of_one_le₀ hs'1.le)))
      have hadj_3 := (h_hold_int.const_mul ((n : ℝ) * ((n - 1 : ℕ) : ℝ))).mono'
        (((hadj_c.comp ((hu j).continuous_fderiv (by norm_num))).aestronglyMeasurable.sub
          (hadj_c.comp_aestronglyMeasurable hDf_meas)).norm)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), mul_comm]
          simpa [G_j, mul_assoc, mul_left_comm, mul_comm] using
            ContinuousLinearMap.opNorm_adjugate_sub_le (fderiv ℝ (u j) y) (Df y))
      have hGj_s_le : ∫ y, G_j y ^ s ∂μ ≤ B_p := by
        have h1' := integral_mono hGj_s_int (((hDu_int j).add (hDf_int.const_mul _)).const_mul _)
          hGj_pt
        rw [integral_const_mul] at h1'
        simp only [Pi.add_apply] at h1'
        rw [integral_add (hDu_int j) (hDf_int.const_mul _), integral_const_mul] at h1'
        dsimp [B_p]
        nlinarith [Real.rpow_pos_of_pos zero_lt_two p]
      calc ∫ y, ‖(fderiv ℝ (u j) y).adjugate - (Df y).adjugate‖ ∂μ
          ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
              ∫ y, G_j y * ‖fderiv ℝ (u j) y - Df y‖ ∂μ := by
            rw [← integral_const_mul]
            exact integral_mono hadj_3 (h_hold_int.const_mul _) fun y ↦ by
              simpa [G_j, mul_assoc] using
                ContinuousLinearMap.opNorm_adjugate_sub_le (fderiv ℝ (u j) y) (Df y)
        _ ≤ C_s * (∫ y, ‖fderiv ℝ (u j) y - Df y‖ ^ s' ∂μ) ^ (1 / s') := by
            dsimp [C_s]; simp only [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((integral_mul_le_of_holder μ hconj_s (fun _ ↦ by positivity)
                (fun _ ↦ norm_nonneg _) hGj_m (hDu_m j) hGj_s_int hs'_int h_hold_int).trans
                (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
                  (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) s) hGj_s_le
                  (by positivity)) (by positivity)))
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hterm2 : Tendsto (fun j ↦ ∫ y,
      ‖(fderiv ℝ (u j) y).adjugate - (Df y).adjugate‖ * C_bnd ∂μ) atTop (𝓝 0) := by
    simp_rw [integral_mul_const]; simpa using h_adj_lim.mul_const C_bnd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hterm2.add hterm1) (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have h1' : Integrable (fun y ↦ ‖(fderiv ℝ (u j) y).adjugate - (Df y).adjugate‖ * C_bnd) μ := by
    have hsub_i : Integrable (fun y ↦ ‖(fderiv ℝ (u j) y).adjugate‖ ^ r) μ := by
      refine ((hDu_int j).add (hDf_int)).const_mul ((2 : ℝ) ^ p * (n : ℝ) ^ r) |>.mono'
        (((hadj_c.comp ((hu j).continuous_fderiv (by norm_num))).norm.aemeasurable.pow_const
          r).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have htri : ‖fderiv ℝ (u j) y‖ ≤ ‖fderiv ℝ (u j) y - Df y‖ + ‖Df y‖ := by
        simpa [sub_add_cancel] using norm_add_le (fderiv ℝ (u j) y - Df y) (Df y)
      calc ‖(fderiv ℝ (u j) y).adjugate‖ ^ r
          ≤ ((n : ℝ) * ‖fderiv ℝ (u j) y‖ ^ (n - 1)) ^ r :=
            Real.rpow_le_rpow (norm_nonneg _) (ContinuousLinearMap.opNorm_adjugate_le _)
              (zero_lt_one.trans hr1).le
        _ = (n : ℝ) ^ r * ‖fderiv ℝ (u j) y‖ ^ p := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _),
              ← Real.rpow_natCast ‖fderiv ℝ (u j) y‖, ← Real.rpow_mul (norm_nonneg _),
              show ((n - 1 : ℕ) : ℝ) * r = p by dsimp [r]; exact mul_div_cancel₀ p hq_pos.ne']
        _ ≤ (n : ℝ) ^ r * ((2 : ℝ) ^ p * (‖fderiv ℝ (u j) y - Df y‖ ^ p + ‖Df y‖ ^ p)) :=
            mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
              (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (2 : ℝ) ^ p * (n : ℝ) ^ r * (‖fderiv ℝ (u j) y - Df y‖ ^ p + ‖Df y‖ ^ p) := by ring
    have hadj_uj1 : Integrable (fun y ↦ ‖(fderiv ℝ (u j) y).adjugate‖) μ := by
      simpa [Real.rpow_one] using (integral_rpow_le_of_lt μ zero_lt_one hr1
        (hadj_c.comp ((hu j).continuous_fderiv (by norm_num))).norm.aestronglyMeasurable
        hsub_i (fun _ ↦ norm_nonneg _)).1
    exact ((hadj_uj1.add hadj_1_int).mono'
      (((hadj_c.comp ((hu j).continuous_fderiv (by norm_num))).aestronglyMeasurable.sub
        (hadj_c.comp_aestronglyMeasurable hDf_meas)).norm)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)).mul_const C_bnd
  simp only [sub_zero]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    ← integral_add h1' (hadj_diff_int j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (h1'.add (hadj_diff_int j)) (ae_of_all _ fun y ↦ ?_)
  change ‖(fderiv ℝ (u j) y).adjugate (u j y) - (Df y).adjugate (f y)‖ ≤ _
  rw [show (fderiv ℝ (u j) y).adjugate (u j y) - (Df y).adjugate (f y) =
      ((fderiv ℝ (u j) y).adjugate - (Df y).adjugate) (u j y) +
        (Df y).adjugate (u j y - f y) by simp [map_sub]]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (huC j y) (norm_nonneg _)))
    (ContinuousLinearMap.le_opNorm _ _))

private lemma tendsto_setIntegral_sphere_adjugate_apply (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) (x₀ : E) {ρ C_bnd : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C_bnd)
    {f : E → E} {Df : E → E →L[ℝ] E} {u : ℕ → E → E}
    (hu : ∀ j, ContDiff ℝ 2 (u j)) (huC : ∀ j y, ‖u j y‖ ≤ C_bnd)
    (hfC : ∀ᵐ y ∂μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ), ‖f y‖ ≤ C_bnd)
    (hf_meas : AEStronglyMeasurable f (μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ)))
    (hDf_int : IntegrableOn (fun y ↦ ‖Df y‖ ^ p) (sphere x₀ ρ) μHE[finrank ℝ E - 1])
    (hDf_meas : AEStronglyMeasurable Df (μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ)))
    (hu_int : ∀ j, IntegrableOn (fun y ↦ ‖u j y - f y‖ ^ p) (sphere x₀ ρ) μHE[finrank ℝ E - 1])
    (hDu_int : ∀ j, IntegrableOn (fun y ↦ ‖fderiv ℝ (u j) y - Df y‖ ^ p)
      (sphere x₀ ρ) μHE[finrank ℝ E - 1])
    (hu_lim : Tendsto (fun j ↦ ∫ y in sphere x₀ ρ, ‖u j y - f y‖ ^ p ∂μHE[finrank ℝ E - 1])
      atTop (𝓝 0))
    (hDu_lim : Tendsto (fun j ↦ ∫ y in sphere x₀ ρ, ‖fderiv ℝ (u j) y - Df y‖ ^ p
      ∂μHE[finrank ℝ E - 1]) atTop (𝓝 0)) :
    IntegrableOn (fun y ↦ ⟪(Df y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ)
      (sphere x₀ ρ) μHE[finrank ℝ E - 1] ∧
    Tendsto (fun j ↦ ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (u j) y).adjugate (u j y), ρ⁻¹ • (y - x₀)⟫_ℝ
      ∂μHE[finrank ℝ E - 1]) atTop
      (𝓝 (∫ y in sphere x₀ ρ, ⟪(Df y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[finrank ℝ E - 1])) := by
  have := isFiniteMeasure_sphere x₀ hρ
  obtain ⟨hint_vec, hlim_vec⟩ := tendsto_integral_adjugate_apply_sub_zero hdim hp
    (μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ)) hC hu huC hfC hf_meas hDf_int hDf_meas
    hu_int hDu_int hu_lim hDu_lim
  have hrad_c : Continuous fun y : E ↦ ρ⁻¹ • (y - x₀) :=
    continuous_const.smul (continuous_id.sub continuous_const)
  have hun : ∀ y ∈ sphere x₀ ρ, ‖ρ⁻¹ • (y - x₀)‖ = 1 := fun y hy ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), mem_sphere_iff_norm.1 hy,
      inv_mul_cancel₀ hρ.ne']
  have hint_f : IntegrableOn (fun y ↦ ⟪(Df y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ)
      (sphere x₀ ρ) μHE[finrank ℝ E - 1] :=
    hint_vec.norm.mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hint_vec.aestronglyMeasurable.prodMk hrad_c.aestronglyMeasurable))
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦
        (abs_real_inner_le_norm _ _).trans (by rw [hun y hy, mul_one]))
  refine ⟨hint_f, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_vec
    (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hadj_uj_cont : Continuous fun y : E ↦ (fderiv ℝ (u j) y).adjugate (u j y) :=
    ((ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
      ((hu j).continuous_fderiv (by norm_num))).clm_apply (hu j).continuous
  have hint_uj := continuous_integrableOn_sphere x₀ hρ (hadj_uj_cont.inner hrad_c)
  obtain ⟨M, hM⟩ := (isCompact_sphere x₀ ρ).exists_bound_of_continuousOn
    hadj_uj_cont.norm.continuousOn
  have hadj_uj_int : Integrable (fun y ↦ (fderiv ℝ (u j) y).adjugate (u j y))
      (μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ)) :=
    (memLp_top_of_bound hadj_uj_cont.aestronglyMeasurable (max M 0)
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦
        (by simpa only [norm_norm] using hM y hy : ‖(fderiv ℝ (u j) y).adjugate (u j y)‖ ≤ M).trans
          (le_max_left M 0))).integrable le_top
  rw [← integral_sub hint_uj hint_f]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hadj_uj_int.sub hint_vec).norm ?_)
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
  simp only [Real.norm_eq_abs, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hun y hy, mul_one])

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma pow_le_one_add_rpow {a p : ℝ} (ha : 0 ≤ a) {m : ℕ} (hmp : (m : ℝ) ≤ p) :
    a ^ m ≤ 1 + a ^ p := by
  by_cases ha1 : a ≤ 1
  · linarith [pow_le_one₀ ha ha1 (n := m), Real.rpow_nonneg ha p]
  · push Not at ha1
    rw [← Real.rpow_natCast]
    linarith [Real.rpow_le_rpow_of_exponent_le ha1.le hmp]

private lemma memLp_of_continuous_on_ball {H : Type*} [NormedAddCommGroup H]
    {x₀ : E} {R : ℝ} {w : E → H} (hw : Continuous w) (p : ℝ≥0∞) :
    MemLp w p (volume.restrict (ball x₀ R)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hw.norm.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  refine (memLp_top_of_bound hw.aestronglyMeasurable (max M 0)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_)).mono_exponent le_top
  exact (by simpa only [norm_norm] using hM x (ball_subset_closedBall hx) : ‖w x‖ ≤ M).trans
    (le_max_left M 0)

theorem integrableOn_diff_rpow_ball {p : ℝ} (hp_pos : 0 < p) {x₀ : E} {R : ℝ}
    {H : Type*} [NormedAddCommGroup H] {g : E → H}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (ball x₀ R)))
    {w : E → H} (hw : Continuous w) :
    IntegrableOn (fun x ↦ ‖w x - g x‖ ^ p) (ball x₀ R) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have h0 := ((memLp_of_continuous_on_ball hw (ENNReal.ofReal p)).sub hg).integrable_norm_rpow
    hp0 ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp_pos.le] at h0

private lemma tendsto_setIntegral_ball_rpow_of_eLpNorm {H : Type*} [NormedAddCommGroup H]
    {x₀ : E} {R q : ℝ} (hq : 0 < q)
    {w : ℕ → E → H} (hw : ∀ k, MemLp (w k) (ENNReal.ofReal q) (volume.restrict (ball x₀ R)))
    (hlim : Tendsto (fun k ↦ eLpNorm (w k) (ENNReal.ofReal q) (volume.restrict (ball x₀ R)))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in ball x₀ R, ‖w k x‖ ^ q) atTop (𝓝 0) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hc := ((ENNReal.continuous_rpow_const (y := q)).continuousAt (x := 0)).tendsto
  rw [ENNReal.zero_rpow_of_pos hq] at hc
  have hreal : Tendsto (fun k ↦ (ENNReal.ofReal (∫ x in ball x₀ R, ‖w k x‖ ^ q)).toReal)
      atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ((hc.comp hlim).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      have hint : IntegrableOn (fun x ↦ ‖w k x‖ ^ q) (ball x₀ R) := by
        have h0 := (hw k).integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hq.le] at h0
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        (hw k).aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq.ne', ENNReal.rpow_one,
        ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm])
  exact hreal.congr fun k ↦ ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)

theorem integrableOn_Ioo_setIntegral_sphere_of_ball (x₀ : E) {R : ℝ}
    {g : E → ℝ} (hg : IntegrableOn g (ball x₀ R)) :
    IntegrableOn (fun ρ ↦ ∫ y in sphere x₀ ρ, g y ∂μHE[finrank ℝ E - 1]) (Ioo 0 R) :=
  ((TauCeti.integrableOn_Ioi_setIntegral_sphere x₀
    ((integrableOn_iff_integrable_of_support_subset support_indicator_subset).1
      (hg.congr_fun (fun _x hx ↦ (indicator_of_mem hx _).symm) measurableSet_ball))).mono_set
    Ioo_subset_Ioi_self).congr_fun
    (fun _ρ hρ ↦ setIntegral_congr_fun isClosed_sphere.measurableSet fun _y hy ↦
      indicator_of_mem (mem_ball.2 ((mem_sphere.1 hy).trans_lt hρ.2)) _) measurableSet_Ioo

theorem ae_sphere_nonpos_of_ae_ball_nonpos (hdim : 2 ≤ finrank ℝ E) (x₀ : E) {R : ℝ}
    {g : E → ℝ} (hg_int : IntegrableOn g (ball x₀ R))
    (hg_ae : ∀ᵐ x ∂volume.restrict (ball x₀ R), g x ≤ 0) :
    ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R),
      ∀ᵐ y ∂μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ), g y ≤ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  let gpos : E → ℝ := fun x ↦ max (g x) 0
  have hgpos_int : IntegrableOn gpos (ball x₀ R) :=
    hg_int.sup (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hgpos_0 : ∫ x in ball x₀ R, gpos x = 0 :=
    integral_eq_zero_of_ae (hg_ae.mono fun _ hx ↦ max_eq_right hx)
  rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R hgpos_int] at hgpos_0
  have hnonneg : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R),
      0 ≤ ∫ y in sphere x₀ ρ, gpos y ∂μHE[finrank ℝ E - 1] :=
    ae_of_all _ fun _ ↦ setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ le_max_right _ _
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (integrableOn_Ioo_setIntegral_sphere_of_ball x₀ hgpos_int)).1 hgpos_0
  refine (ae_restrict_mem measurableSet_Ioo).mp
    ((hzero.and (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
      (TauCeti.ae_integrableOn_sphere x₀
        ((integrableOn_iff_integrable_of_support_subset support_indicator_subset).1
          (hgpos_int.congr_fun (fun _x hx ↦ (indicator_of_mem hx _).symm)
            measurableSet_ball))))).mono fun ρ ⟨hρ, hint_sp⟩ hρ_mem ↦ ?_)
  have hint_sp' : IntegrableOn gpos (sphere x₀ ρ) μHE[finrank ℝ E - 1] :=
    hint_sp.congr_fun (fun _y hy ↦
      indicator_of_mem (mem_ball.2 ((mem_sphere.1 hy).trans_lt hρ_mem.2)) _)
      isClosed_sphere.measurableSet
  exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _) hint_sp').1
    hρ).mono fun _ hy ↦ (max_le_iff.1 (le_of_eq hy)).1

private lemma setIntegral_radialCutoff_half_grad_eq_sphere (hdim : 2 ≤ finrank ℝ E)
    (x₀ : E) {R : ℝ} (hR : 0 < R) {v : E → E} (hv : ContDiff ℝ 2 v) :
    -(1 / (finrank ℝ E : ℝ)) * ∫ x in ball x₀ R,
      ⟪(fderiv ℝ v x).adjugate (v x), gradient (radialCutoff x₀ (R / 2) R) x⟫_ℝ =
    (1 / (finrank ℝ E : ℝ)) * ∫ ρ in Ioo (R / 2) R, (-deriv (radialProfile (R / 2) R) ρ) *
      ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ v y).adjugate (v y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[finrank ℝ E - 1] := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let η : E → ℝ := radialCutoff x₀ (R / 2) R
  have hη_cd : ContDiff ℝ ∞ η := radialCutoff_contDiff x₀ (half_pos hR) (half_lt_self hR)
  have hadj_v : ContDiff ℝ 1 (fun x ↦ (fderiv ℝ v x).adjugate (v x)) :=
    ((ContinuousLinearMap.contDiff_adjugate (k := 1)).comp
      (hv.fderiv_right (by norm_num))).clm_apply (hv.of_le (by simp))
  have hgg := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere h1 x₀ hR
    ((hη_cd.of_le (by simp)).smul hadj_v)
  have hsph0 : ∫ y in sphere x₀ R,
      ⟪η y • (fderiv ℝ v y).adjugate (v y), R⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      have hnot : y ∉ ball x₀ R := by rw [mem_ball, mem_sphere.1 hy]; exact lt_irrefl R
      simp [η, radialCutoff_eq_zero_of_notMem_ball (half_lt_self hR) hnot]
  change ∫ x in ball x₀ R, LinearMap.trace ℝ E
      (fderiv ℝ (fun z ↦ η z • ((fderiv ℝ v z).adjugate (v z))) x : E →ₗ[ℝ] E) =
    ∫ y in sphere x₀ R, ⟪η y • (fderiv ℝ v y).adjugate (v y), R⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1]
    at hgg
  rw [hsph0] at hgg
  have htr : ∀ x : E, LinearMap.trace ℝ E
      (fderiv ℝ (fun z ↦ η z • ((fderiv ℝ v z).adjugate (v z))) x : E →ₗ[ℝ] E) =
      ⟪(fderiv ℝ v x).adjugate (v x), gradient η x⟫_ℝ +
        (n : ℝ) * (η x * (fderiv ℝ v x).det) := fun x ↦ by
    have hfd := (((hη_cd.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt).smul
      ((hadj_v.differentiable one_ne_zero x).hasFDerivAt)
    rw [add_comm] at hfd
    change HasFDerivAt (fun z ↦ η z • ((fderiv ℝ v z).adjugate (v z))) _ x at hfd
    have hpiola : LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ (fderiv ℝ v y).adjugate (v y)) x : E →ₗ[ℝ] E) =
        (n : ℝ) * (fderiv ℝ v x).det := by
      simpa using Sobolev.trace_fderiv_adjugate_comp (g := id) isOpen_univ hv.contDiffOn
        contDiff_id (mem_univ x)
    rw [hfd.fderiv]
    change LinearMap.trace ℝ E
      (((fderiv ℝ η x).smulRight ((fderiv ℝ v x).adjugate (v x)) : E →L[ℝ] E) +
        (η x • fderiv ℝ (fun y ↦ (fderiv ℝ v y).adjugate (v y)) x : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    have hsm : ((η x • fderiv ℝ (fun y ↦ (fderiv ℝ v y).adjugate (v y)) x : E →L[ℝ] E) :
        E →ₗ[ℝ] E) = η x • (fderiv ℝ (fun y ↦ (fderiv ℝ v y).adjugate (v y)) x : E →ₗ[ℝ] E) := rfl
    rw [map_add, hsm, map_smul, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
    have htr_sr : ∑ i, ⟪stdOrthonormalBasis ℝ E i,
        ((fderiv ℝ η x).smulRight ((fderiv ℝ v x).adjugate (v x)) : E →ₗ[ℝ] E)
          (stdOrthonormalBasis ℝ E i)⟫_ℝ =
        ⟪(fderiv ℝ v x).adjugate (v x), gradient η x⟫_ℝ := by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        real_inner_smul_right]
      have hsum : ∑ i, fderiv ℝ η x (stdOrthonormalBasis ℝ E i) *
          ⟪stdOrthonormalBasis ℝ E i, (fderiv ℝ v x).adjugate (v x)⟫_ℝ =
          fderiv ℝ η x (∑ i, ⟪stdOrthonormalBasis ℝ E i, (fderiv ℝ v x).adjugate (v x)⟫_ℝ •
            stdOrthonormalBasis ℝ E i) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hsum, (stdOrthonormalBasis ℝ E).sum_repr', _root_.gradient, real_inner_comm,
        InnerProductSpace.toDual_symm_apply]
    rw [htr_sr, hpiola]; ring
  have hint1 : IntegrableOn (fun x ↦ ⟪(fderiv ℝ v x).adjugate (v x), gradient η x⟫_ℝ) (ball x₀ R) :=
    ((continuous_inner.comp
      (hadj_v.continuous.prodMk
        (hη_cd.continuous_gradient (by simp)))).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  have hdet_c : Continuous fun x : E ↦ (fderiv ℝ v x).det :=
    (ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp
      (hv.continuous_fderiv (by norm_num))
  have hint2 : IntegrableOn (fun x ↦ (n : ℝ) * (η x * (fderiv ℝ v x).det)) (ball x₀ R) :=
    (((continuousOn_const (c := (n : ℝ))).mul
      (hη_cd.continuous.mul hdet_c).continuousOn).integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦ htr x,
    integral_add hint1 hint2, integral_const_mul] at hgg
  have hvol_eq : -(1 / (n : ℝ)) * ∫ x in ball x₀ R,
      ⟪(fderiv ℝ v x).adjugate (v x), gradient η x⟫_ℝ =
      ∫ x in ball x₀ R, (η * fun z ↦ (fderiv ℝ v z).det) x := by
    change -(1 / (n : ℝ)) * ∫ x in ball x₀ R,
      ⟪(fderiv ℝ v x).adjugate (v x), gradient η x⟫_ℝ =
      ∫ x in ball x₀ R, η x * (fderiv ℝ v x).det
    field_simp [hn0]; linarith
  rw [hvol_eq, TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R
    (((hη_cd.continuous.mul hdet_c).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall)]
  let S_v : ℝ → ℝ := fun ρ ↦ (max ρ 0) ^ (n - 1) *
    ∫ z in sphere (0 : E) 1, (fderiv ℝ v (x₀ + ρ • z)).det ∂μHE[n - 1]
  have hSv_eq : ∀ {ρ : ℝ}, 0 < ρ →
      S_v ρ = ∫ y in sphere x₀ ρ, (fderiv ℝ v y).det ∂μHE[n - 1] := fun hρ ↦ by
    dsimp only [S_v]
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one _ x₀ hρ,
      smul_eq_mul, max_eq_left hρ.le]
  have hSv_cont : Continuous S_v := by
    refine ((continuous_id.max continuous_const).pow _).mul ?_
    have hemb : MeasurableEmbedding (Subtype.val : sphere (0 : E) 1 → E) :=
      MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
    have hsub_eq : ∀ ρ : ℝ,
        (∫ z in sphere (0 : E) 1, (fderiv ℝ v (x₀ + ρ • z)).det ∂μHE[n - 1]) =
          ∫ z : sphere (0 : E) 1, (fderiv ℝ v (x₀ + ρ • (z : E))).det
            ∂(volume : Measure E).toSphere := fun ρ ↦ by
      rw [TauCeti.euclideanHausdorffMeasure_restrict_sphere, hemb.integral_map]
    simp_rw [hsub_eq]
    have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    have hprod : Continuous fun q : ℝ × sphere (0 : E) 1 ↦
        (fderiv ℝ v (x₀ + q.1 • (q.2 : E))).det :=
      hdet_c.comp (continuous_const.add
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
    refine continuous_iff_continuousAt.2 fun ρ₀ ↦ ?_
    obtain ⟨M₀, hM₀⟩ :=
      ((isCompact_closedBall ρ₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
      hprod.norm.continuousOn
    refine continuousAt_of_dominated
      (Eventually.of_forall fun ρ ↦
        (hprod.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const (max M₀ 0))
      (ae_of_all _ fun z ↦ (hprod.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ρ hρ
    filter_upwards with z
    exact (by simpa only [norm_norm] using hM₀ (ρ, z) ⟨ball_subset_closedBall hρ, mem_univ z⟩ :
      ‖(fderiv ℝ v (x₀ + ρ • (z : E))).det‖ ≤ M₀).trans (le_max_left M₀ 0)
  have hsp_eq : EqOn
      (fun ρ ↦ ∫ y in sphere x₀ ρ, (η * fun x ↦ (fderiv ℝ v x).det) y ∂μHE[n - 1])
      (fun ρ ↦ radialProfile (R / 2) R ρ * S_v ρ) (Ioo 0 R) := fun ρ hρ ↦ by
    dsimp only
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet
        (g := fun y ↦ radialProfile (R / 2) R ρ * (fderiv ℝ v y).det) (fun y hy ↦ by
          change radialCutoff x₀ (R / 2) R y * (fderiv ℝ v y).det =
            radialProfile (R / 2) R ρ * (fderiv ℝ v y).det
          rw [radialCutoff_def, mem_sphere_iff_norm.1 hy, radialProfile_apply]),
      integral_const_mul, hSv_eq hρ.1]
  dsimp only [n] at hsp_eq ⊢
  rw [setIntegral_congr_fun measurableSet_Ioo hsp_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  let G : ℝ → ℝ := fun ρ ↦ ∫ t in (0 : ℝ)..ρ, S_v t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (v := G)
    (fun ρ _ ↦ ((radialProfile_contDiff (R / 2) R).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) ρ).hasDerivAt)
    (fun ρ _ ↦ intervalIntegral.integral_hasDerivAt_right (hSv_cont.intervalIntegrable 0 ρ)
      (hSv_cont.stronglyMeasurableAtFilter _ _) hSv_cont.continuousAt)
    (((radialProfile_contDiff (R / 2) R).continuous_deriv (by simp)).intervalIntegrable 0 R)
    (hSv_cont.intervalIntegrable 0 R)
  have hpR : radialProfile (R / 2) R R = 0 := by
    rw [radialProfile_apply]; exact Real.smoothTransition.zero_of_nonpos (by simp)
  rw [hibp, hpR, zero_mul]
  dsimp only [G]
  rw [intervalIntegral.integral_same, mul_zero, sub_self, zero_sub,
    ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo]
  have hd_cont : Continuous (deriv (radialProfile (R / 2) R)) :=
    (radialProfile_contDiff (R / 2) R).continuous_deriv (by simp)
  have hG_cont : Continuous G := intervalIntegral.continuous_primitive (fun _ _ ↦
    hSv_cont.intervalIntegrable _ _) 0
  have hint_ibp : IntegrableOn (fun ρ ↦ -deriv (radialProfile (R / 2) R) ρ * G ρ) (Ioo 0 R) :=
    ((hd_cont.neg.mul hG_cont).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [(Ioo_union_Ico_eq_Ioo (half_pos hR) (half_lt_self hR).le).symm]
  simp_rw [← neg_mul]
  change ∫ ρ in Ioo 0 (R / 2) ∪ Ico (R / 2) R, -deriv (radialProfile (R / 2) R) ρ * G ρ = _
  rw [setIntegral_union
      (Set.disjoint_left.2 fun _ (hx1 : _ ∈ Ioo 0 (R / 2)) (hx2 : _ ∈ Ico (R / 2) R) ↦
        not_lt_of_ge hx2.1 hx1.2)
      measurableSet_Ico
      (hint_ibp.mono_set (Ioo_subset_Ioo_right (half_lt_self hR).le))
      (hint_ibp.mono_set (Ico_subset_Ioo_left (half_pos hR))),
    setIntegral_eq_zero_of_forall_eq_zero (fun ρ (hρ : ρ ∈ Ioo 0 (R / 2)) ↦ by
      have hev : radialProfile (R / 2) R =ᶠ[𝓝 ρ] 1 :=
        Filter.mem_of_superset (Iio_mem_nhds hρ.2) fun t (ht : t < R / 2) ↦ by
          change radialProfile (R / 2) R t = 1
          rw [radialProfile_apply]
          exact Real.smoothTransition.one_of_one_le (by
            rw [show R - R / 2 = R / 2 by ring, one_le_div (half_pos hR)]; linarith)
      simp [hev.deriv_eq]),
    zero_add, integral_Ico_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have hG_ball : G ρ = ∫ x in ball x₀ ρ, (fderiv ℝ v x).det := by
    dsimp only [G]
    rw [intervalIntegral.integral_of_le (half_pos hR |>.trans hρ.1).le,
      integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hSv_eq ht.1),
      TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ ρ
        ((hdet_c.continuousOn.integrableOn_compact (isCompact_closedBall x₀ ρ)).mono_set
          ball_subset_closedBall)]
  have hpiola_sph := Sobolev.setIntegral_sphere_adjugate_eq_ball_det (g := id) h1 x₀
    (half_pos hR |>.trans hρ.1) isOpen_univ (subset_univ _)
    (hv.of_le (by simp)).contDiffOn contDiff_id
  simp only [id_eq, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    integral_const_mul] at hpiola_sph
  have hball_eq : ∫ x in ball x₀ ρ, (fderiv ℝ v x).det = (1 / (finrank ℝ E : ℝ)) *
      ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ v y).adjugate (v y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[finrank ℝ E - 1] := by
    rw [hpiola_sph]; field_simp [hn0]
  rw [hG_ball, hball_eq]; ring

private lemma memLp_ball_and_integrableOn_weakFDeriv_rpow {p : ℝ} (hp_pos : 0 < p)
    {Ω : Opens E} {f : E → E} (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    {x₀ : E} {R : ℝ} (hballΩ : closedBall x₀ R ⊆ (Ω : Set E)) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
      MemLp (weakFDeriv Ω f) (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) ∧
      IntegrableOn (fun x ↦ ‖weakFDeriv Ω f x‖ ^ p) (ball x₀ R) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  have hf_Lp := (memW1pLoc_memLp_on_compact hf hballΩ (isCompact_closedBall x₀ R)).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hDf_Lp := (memW1pLoc_memLp_weakFDeriv_on_compact hf hballΩ
    (isCompact_closedBall x₀ R)).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hDf_int : IntegrableOn (fun x ↦ ‖weakFDeriv Ω f x‖ ^ p) (ball x₀ R) := by
    have h0 := hDf_Lp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp_pos.le] at h0
  exact ⟨hf_Lp, hDf_Lp, hDf_int⟩

theorem ae_sphere_tendsto_adjugate_apply (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hballΩ : closedBall x₀ R ⊆ (Ω : Set E))
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ᵐ x ∂volume.restrict (ball x₀ R), ‖f x‖ ≤ C)
    {v : ℕ → E → E} (hv_cd : ∀ k, ContDiff ℝ 2 (v k)) (hvC : ∀ k x, ‖v k x‖ ≤ C)
    (hv_s_ae : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R),
      Tendsto (fun k ↦ ∫ y in sphere x₀ ρ, ‖v k y - f y‖ ^ p ∂μHE[finrank ℝ E - 1])
        atTop (𝓝 0))
    (hDv_s_ae : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R),
      Tendsto (fun k ↦ ∫ y in sphere x₀ ρ, ‖fderiv ℝ (v k) y - weakFDeriv Ω f y‖ ^ p
        ∂μHE[finrank ℝ E - 1]) atTop (𝓝 0)) :
    ∀ᵐ ρ ∂volume.restrict (Ioo (R / 2) R),
      Tendsto (fun j ↦ ∫ y in sphere x₀ ρ,
        ⟪(fderiv ℝ (v j) y).adjugate (v j y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[finrank ℝ E - 1])
        atTop (𝓝 (∫ y in sphere x₀ ρ,
          ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[finrank ℝ E - 1])) := by
  let n := finrank ℝ E
  have h1 : 1 ≤ n := by omega
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
    linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  obtain ⟨hf_Lp, hDf_Lp, hDf_int⟩ :=
    memLp_ball_and_integrableOn_weakFDeriv_rpow hp_pos hf hballΩ
  have hDf_sph_ae := TauCeti.ae_integrableOn_sphere x₀
    (hDf_int.integrable_indicator measurableSet_ball)
  have hp1 : 1 ≤ p := by linarith [show (2 : ℝ) ≤ finrank ℝ E by exact_mod_cast hdim]
  have hf_int_ball : IntegrableOn f (ball x₀ R) :=
    hf_Lp.integrable (ENNReal.one_le_ofReal.2 hp1)
  have hf_sph_ae := TauCeti.ae_integrableOn_sphere x₀
    (hf_int_ball.integrable_indicator measurableSet_ball)
  have hfC_sph_ae := ae_sphere_nonpos_of_ae_ball_nonpos hdim x₀
    (hf_int_ball.norm.sub (integrableOn_const (hs := measure_ball_lt_top.ne)))
    (hfC.mono fun _ hy ↦ sub_nonpos.2 hy)
  let Df_m := hDf_Lp.aestronglyMeasurable.mk (weakFDeriv Ω f)
  have hf_err_zero : (fun x ↦ ‖weakFDeriv Ω f x - Df_m x‖) =ᵐ[volume.restrict (ball x₀ R)] 0 :=
    hDf_Lp.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
      dsimp only [Df_m]; rw [Pi.zero_apply, hx, sub_self, norm_zero]
  have hDf_m_sph_ae := ae_sphere_nonpos_of_ae_ball_nonpos hdim x₀
    ((integrableOn_zero (μ := volume) (s := ball x₀ R) (ε' := ℝ)).congr_fun_ae hf_err_zero.symm)
    (hf_err_zero.mono fun _ hx ↦ le_of_eq hx)
  have hres_sub : volume.restrict (Ioo (R / 2) R) ≤ volume.restrict (Ioo (0 : ℝ) R) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left (half_pos hR).le) le_rfl
  have hres_ioi : volume.restrict (Ioo (R / 2) R) ≤ volume.restrict (Ioi (0 : ℝ)) :=
    Measure.restrict_mono (fun _ (hx : _ ∈ Ioo (R / 2) R) ↦ (half_pos hR).trans hx.1) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hres_sub hDv_s_ae,
    ae_mono hres_sub hv_s_ae, ae_mono hres_ioi hDf_sph_ae, ae_mono hres_ioi hf_sph_ae,
    ae_mono hres_sub hfC_sph_ae, ae_mono hres_sub hDf_m_sph_ae]
    with ρ hρ hDu_s hu_s hDf_s_ind hf_s_ind hfC_s' hDf_m_s'
  have hρ_pos : 0 < ρ := (half_pos hR).trans hρ.1
  have := isFiniteMeasure_sphere x₀ hρ_pos
  have hDf_s : IntegrableOn (fun y ↦ ‖weakFDeriv Ω f y‖ ^ p) (sphere x₀ ρ) μHE[n - 1] :=
    hDf_s_ind.congr_fun (fun y hy ↦ indicator_of_mem (sphere_subset_ball hρ.2 hy) _)
      isClosed_sphere.measurableSet
  have hf_s : IntegrableOn f (sphere x₀ ρ) μHE[n - 1] :=
    hf_s_ind.congr_fun (fun y hy ↦ indicator_of_mem (sphere_subset_ball hρ.2 hy) _)
      isClosed_sphere.measurableSet
  have hfC_s : ∀ᵐ y ∂μHE[n - 1].restrict (sphere x₀ ρ), ‖f y‖ ≤ C :=
    hfC_s'.mono fun _ hy ↦ sub_nonpos.1 hy
  have hDf_s_aem : AEStronglyMeasurable (weakFDeriv Ω f) (μHE[n - 1].restrict (sphere x₀ ρ)) :=
    hDf_Lp.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr
      (hDf_m_s'.mono fun y hy ↦
        (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hy (norm_nonneg _)))).symm)
  have hDf_s_Lp : MemLp (weakFDeriv Ω f) (ENNReal.ofReal p)
      (μHE[n - 1].restrict (sphere x₀ ρ)) :=
    (integrable_norm_rpow_iff hDf_s_aem hp0 ENNReal.ofReal_ne_top).1
      (by rwa [ENNReal.toReal_ofReal hp_pos.le])
  have hf_s_Lp : MemLp f (ENNReal.ofReal p) (μHE[n - 1].restrict (sphere x₀ ρ)) :=
    (memLp_top_of_bound hf_s.aestronglyMeasurable C hfC_s).mono_exponent le_top
  have hv_s_int : ∀ k, IntegrableOn (fun y ↦ ‖v k y - f y‖ ^ p) (sphere x₀ ρ) μHE[n - 1] :=
    fun k ↦ by
      have h0 := ((memLp_top_of_bound (hv_cd k).continuous.aestronglyMeasurable C
        (ae_of_all _ fun y ↦ hvC k y)).mono_exponent le_top |>.sub hf_s_Lp)
        |>.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp_pos.le] at h0
  have hDv_s_int : ∀ k, IntegrableOn (fun y ↦ ‖fderiv ℝ (v k) y - weakFDeriv Ω f y‖ ^ p)
      (sphere x₀ ρ) μHE[n - 1] := fun k ↦ by
    obtain ⟨M_du, hM_du⟩ := (isCompact_sphere x₀ ρ).exists_bound_of_continuousOn
      ((hv_cd k).continuous_fderiv (by norm_num)).norm.continuousOn
    have h0 := ((memLp_top_of_bound ((hv_cd k).continuous_fderiv
      (by norm_num)).aestronglyMeasurable (max M_du 0)
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦
        (by simpa only [norm_norm] using hM_du y hy :
          ‖fderiv ℝ (v k) y‖ ≤ M_du).trans (le_max_left M_du 0))).mono_exponent le_top
      |>.sub hDf_s_Lp) |>.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp_pos.le] at h0
  exact (tendsto_setIntegral_sphere_adjugate_apply hdim hp x₀ hρ_pos hC hv_cd hvC hfC_s
    hf_s_Lp.aestronglyMeasurable hDf_s hDf_s_aem hv_s_int hDv_s_int hu_s hDu_s).2

private lemma exists_joint_subseq_ae_tendsto_zero {R : ℝ}
    {a b : ℕ → ℝ → ℝ} (ha_nn : ∀ k ρ, 0 ≤ a k ρ) (hb_nn : ∀ k ρ, 0 ≤ b k ρ)
    (ha_int : ∀ k, IntegrableOn (a k) (Ioo 0 R)) (hb_int : ∀ k, IntegrableOn (b k) (Ioo 0 R))
    (ha_lim : Tendsto (fun k ↦ ∫ ρ in Ioo 0 R, a k ρ) atTop (𝓝 0))
    (hb_lim : Tendsto (fun k ↦ ∫ ρ in Ioo 0 R, b k ρ) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ j, ∫ ρ in Ioo 0 R, a (ψ j) ρ ≤ (1 / 2 : ℝ) ^ j) ∧
      (∀ᵐ ρ ∂volume.restrict (Ioo 0 R), Tendsto (fun j ↦ a (ψ j) ρ) atTop (𝓝 0)) ∧
      ∀ᵐ ρ ∂volume.restrict (Ioo 0 R), Tendsto (fun j ↦ b (ψ j) ρ) atTop (𝓝 0) := by
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ :=
    exists_subseq_ae_tendsto_zero measurableSet_Ioo ha_nn ha_int ha_lim
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    exists_subseq_ae_tendsto_zero measurableSet_Ioo (fun j ρ ↦ hb_nn (φ₁ j) ρ)
      (fun j ↦ hb_int (φ₁ j)) (hb_lim.comp hφ₁_mono.tendsto_atTop)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hex_half : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∫ ρ in Ioo 0 R, a (φ k) ρ < (1 / 2 : ℝ) ^ j :=
    fun j ↦ eventually_atTop.1 ((ha_lim.comp hφ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (by positivity)))
  refine ⟨φ ∘ monotoneSubseqFrom hex_half,
    hφ_mono.comp (monotoneSubseqFrom_strictMono hex_half),
    monotoneSubseqFrom_bound hex_half,
    hφ₁_ae.mono fun _ hρ ↦
      hρ.comp (hφ₂_mono.comp (monotoneSubseqFrom_strictMono hex_half)).tendsto_atTop,
    hφ₂_ae.mono fun _ hρ ↦ hρ.comp (monotoneSubseqFrom_strictMono hex_half).tendsto_atTop⟩

theorem exists_smooth_seq_radialCutoff_half (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hballΩ : closedBall x₀ R ⊆ (Ω : Set E)) :
    ∃ (C : ℝ) (v : ℕ → E → E),
      0 ≤ C ∧
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖f x‖ ≤ C) ∧
      (∀ j, ContDiff ℝ 2 (v j)) ∧
      (∀ j x, ‖v j x‖ ≤ C) ∧
      (∀ j, ∫ x in ball x₀ R, ‖fderiv ℝ (v j) x - weakFDeriv Ω f x‖ ^ p ≤ (1 / 2 : ℝ) ^ j) ∧
      Tendsto (fun j ↦ eLpNorm (v j - f) (ENNReal.ofReal p)
        (volume.restrict (ball x₀ R))) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm (fderiv ℝ (v j) - weakFDeriv Ω f) (ENNReal.ofReal p)
        (volume.restrict (ball x₀ R))) atTop (𝓝 0) ∧
      (∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R),
        Tendsto (fun k ↦ ∫ y in sphere x₀ ρ, ‖v k y - f y‖ ^ p ∂μHE[finrank ℝ E - 1])
          atTop (𝓝 0)) ∧
      ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R),
        Tendsto (fun k ↦ ∫ y in sphere x₀ ρ, ‖fderiv ℝ (v k) y - weakFDeriv Ω f y‖ ^ p
          ∂μHE[finrank ℝ E - 1]) atTop (𝓝 0) := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
    linarith
  obtain ⟨C, u, hC, hfC, hu_cd, huC, hu_eLp, hDu_eLp⟩ :=
    exists_smooth_approx_on_ball hdim hp hf hf_bdd hR hballΩ
  obtain ⟨hf_Lp, hDf_Lp, _⟩ :=
    memLp_ball_and_integrableOn_weakFDeriv_rpow hp_pos hf hballΩ
  have hDu_int := fun k ↦ integrableOn_diff_rpow_ball hp_pos hDf_Lp
    ((hu_cd k).continuous_fderiv (by norm_num))
  have hu_int := fun k ↦ integrableOn_diff_rpow_ball hp_pos hf_Lp (hu_cd k).continuous
  obtain ⟨ψ, hψ_mono, hψ_half, hDu_ae, hu_ae⟩ := exists_joint_subseq_ae_tendsto_zero
    (a := fun k ρ ↦ ∫ y in sphere x₀ ρ, ‖fderiv ℝ (u k) y - weakFDeriv Ω f y‖ ^ p ∂μHE[n - 1])
    (b := fun k ρ ↦ ∫ y in sphere x₀ ρ, ‖u k y - f y‖ ^ p ∂μHE[n - 1])
    (fun _ _ ↦ setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p)
    (fun _ _ ↦ setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p)
    (fun k ↦ integrableOn_Ioo_setIntegral_sphere_of_ball x₀ (hDu_int k))
    (fun k ↦ integrableOn_Ioo_setIntegral_sphere_of_ball x₀ (hu_int k))
    ((tendsto_setIntegral_ball_rpow_of_eLpNorm hp_pos
      (fun k ↦ (memLp_of_continuous_on_ball ((hu_cd k).continuous_fderiv (by norm_num)) _).sub
        hDf_Lp) hDu_eLp).congr fun k ↦
      TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R (hDu_int k))
    ((tendsto_setIntegral_ball_rpow_of_eLpNorm hp_pos
      (fun k ↦ (memLp_of_continuous_on_ball (hu_cd k).continuous _).sub hf_Lp) hu_eLp).congr
      fun k ↦ TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R (hu_int k))
  dsimp only [n] at hψ_half
  exact ⟨C, fun j ↦ u (ψ j), hC, hfC, fun j ↦ hu_cd (ψ j), fun j x ↦ huC (ψ j) x,
    fun j ↦ (TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x₀ R
      (hDu_int (ψ j))).trans_le (hψ_half j),
    hu_eLp.comp hψ_mono.tendsto_atTop, hDu_eLp.comp hψ_mono.tendsto_atTop, hu_ae, hDu_ae⟩

theorem distributionalJacobian_radialCutoff_half_eq (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f ⊤ (volume.restrict K))
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hballΩ : closedBall x₀ R ⊆ (Ω : Set E)) :
    IntegrableOn (fun ρ ↦ (-deriv (radialProfile (R / 2) R) ρ) *
      ((1 / (finrank ℝ E : ℝ)) * ∫ y in sphere x₀ ρ,
        ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[finrank ℝ E - 1]))
      (Ioo (R / 2) R) ∧
    distributionalJacobian Ω f (radialCutoff x₀ (R / 2) R) =
      (1 / (finrank ℝ E : ℝ)) *
        ∫ ρ in Ioo (R / 2) R, (-deriv (radialProfile (R / 2) R) ρ) *
          ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
            ∂μHE[finrank ℝ E - 1] := by
  let n := finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have h1 : 1 ≤ n := by omega
  have hq_lt_p : ((n - 1 : ℕ) : ℝ) < p := by rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  obtain ⟨C, v, hC, hfC, hv_cd, hvC, hv_half, hv_eLp, hDv_eLp, hv_s_ae, hDv_s_ae⟩ :=
    exists_smooth_seq_radialCutoff_half hdim hp hf hf_bdd hR hballΩ
  have hae_good := ae_sphere_tendsto_adjugate_apply hdim hp hf hR hballΩ hC hfC
    hv_cd hvC hv_s_ae hDv_s_ae
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) := ⟨by simpa using measure_ball_lt_top⟩
  obtain ⟨hf_Lp, hDf_Lp, hDf_int⟩ :=
    memLp_ball_and_integrableOn_weakFDeriv_rpow hp_pos hf hballΩ
  have hDu_int := fun k ↦ integrableOn_diff_rpow_ball hp_pos hDf_Lp
    ((hv_cd k).continuous_fderiv (by norm_num))
  let η : E → ℝ := radialCutoff x₀ (R / 2) R
  have hη_cd : ContDiff ℝ ∞ η := radialCutoff_contDiff x₀ (half_pos hR) (half_lt_self hR)
  have hdj_ball : distributionalJacobian Ω f η = -(1 / (n : ℝ)) *
      ∫ x in ball x₀ R, ⟪(weakFDeriv Ω f x).adjugate (f x), gradient η x⟫_ℝ := by
    rw [distributionalJacobian_def, ← volume_restrict_closedBall_eq_ball x₀ hR]; congr 1
    rw [← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator isClosed_closedBall.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ closedBall x₀ R
    · simp [indicator_of_mem hx, indicator_of_mem (hballΩ hx)]
    · have hev : η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun ht ↦
        hx (tsupport_radialCutoff_subset x₀ (half_lt_self hR) ht)
      simp [indicator_of_notMem hx, hev.fderiv_eq, gradient]
  obtain ⟨hint_vec, hlim_vec⟩ := tendsto_integral_adjugate_apply_sub_zero hdim hp
    (volume.restrict (ball x₀ R)) hC hv_cd hvC hfC hf_Lp.aestronglyMeasurable hDf_int
    hDf_Lp.aestronglyMeasurable
    (fun k ↦ integrableOn_diff_rpow_ball hp_pos hf_Lp (hv_cd k).continuous) hDu_int
    (tendsto_setIntegral_ball_rpow_of_eLpNorm hp_pos
      (fun k ↦ (memLp_of_continuous_on_ball (hv_cd k).continuous _).sub hf_Lp) hv_eLp)
    (tendsto_setIntegral_ball_rpow_of_eLpNorm hp_pos
      (fun k ↦ (memLp_of_continuous_on_ball ((hv_cd k).continuous_fderiv (by norm_num)) _).sub
        hDf_Lp) hDv_eLp)
  obtain ⟨Mφg, hMφg⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hη_cd.continuous_gradient (by simp)).norm.continuousOn
  have h_lhs : Tendsto (fun j ↦ -(1 / (n : ℝ)) * ∫ x in ball x₀ R,
      ⟪(fderiv ℝ (v j) x).adjugate (v j x), gradient η x⟫_ℝ)
      atTop (𝓝 (distributionalJacobian Ω f η)) := by
    rw [hdj_ball]
    refine tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim_vec.const_mul (max Mφg 0)) (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    have hadj_vj_c : Continuous fun x : E ↦ (fderiv ℝ (v j) x).adjugate (v j x) :=
      ((ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
        ((hv_cd j).continuous_fderiv (by norm_num))).clm_apply (hv_cd j).continuous
    have hint_vj : IntegrableOn (fun x ↦ ⟪(fderiv ℝ (v j) x).adjugate (v j x), gradient η x⟫_ℝ)
        (ball x₀ R) :=
      ((continuous_inner.comp
        (hadj_vj_c.prodMk (hη_cd.continuous_gradient (by simp)))).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
    have hint_f : IntegrableOn (fun x ↦ ⟪(weakFDeriv Ω f x).adjugate (f x), gradient η x⟫_ℝ)
        (ball x₀ R) :=
      (hint_vec.norm.const_mul (max Mφg 0)).mono'
        (continuous_inner.comp_aestronglyMeasurable (hint_vec.aestronglyMeasurable.prodMk
          ((hη_cd.continuous_gradient (by simp)).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self)))
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, mul_comm (max Mφg 0)]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((by simpa only [norm_norm] using hMφg x (ball_subset_closedBall hx) :
              ‖gradient η x‖ ≤ Mφg).trans (le_max_left Mφg 0)) (norm_nonneg _)))
    rw [← integral_sub hint_vj hint_f, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((((hadj_vj_c.continuousOn.integrableOn_compact
          (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall).sub
          hint_vec).norm.const_mul (max Mφg 0)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, ← inner_sub_left, mul_comm (max Mφg 0)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((by simpa only [norm_norm] using hMφg x (ball_subset_closedBall hx) :
        ‖gradient η x‖ ≤ Mφg).trans (le_max_left Mφg 0)) (norm_nonneg _))
  obtain ⟨M_st, _, hM_st⟩ := exists_bound_deriv_smoothTransition
  let H_enn : E → ℝ≥0∞ := fun y ↦
    ∑' k : ℕ, ENNReal.ofReal (‖fderiv ℝ (v k) y - weakFDeriv Ω f y‖ ^ p)
  have hH_aem : AEMeasurable H_enn (volume.restrict (ball x₀ R)) :=
    AEMeasurable.tsum fun k ↦ (hDu_int k).aemeasurable.ennreal_ofReal
  have hH_lt : ∫⁻ y in ball x₀ R, H_enn y < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hDu_int k).aemeasurable.ennreal_ofReal]
    refine (tsum_le_tsum fun k ↦ ?_).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))]
      exact ENNReal.ofReal_lt_top)
    rw [← ofReal_integral_eq_lintegral_ofReal (hDu_int k)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact ENNReal.ofReal_le_ofReal (hv_half k :
      ∫ x in ball x₀ R, ‖fderiv ℝ (v k) x - weakFDeriv Ω f x‖ ^ p ≤ (1 / 2 : ℝ) ^ k)
  let H : E → ℝ := fun y ↦ (hH_aem.mk H_enn y).toReal
  have hH_int : IntegrableOn H (ball x₀ R) :=
    ⟨hH_aem.measurable_mk.ennreal_toReal.aestronglyMeasurable,
      (lintegral_mono fun y ↦ by
        dsimp only [H]
        rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le).trans_lt
        ((lintegral_congr_ae hH_aem.ae_eq_mk).symm.trans_lt hH_lt)⟩
  let Φ : E → ℝ := fun y ↦ (n : ℝ) * C * (2 : ℝ) ^ (n - 1) *
    (1 + H y + ‖weakFDeriv Ω f y‖ ^ (n - 1))
  have hΦ_int : IntegrableOn Φ (ball x₀ R) := by
    have hq_int : IntegrableOn (fun y ↦ ‖weakFDeriv Ω f y‖ ^ (n - 1)) (ball x₀ R) :=
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).add hDf_int).mono'
        (hDf_Lp.aestronglyMeasurable.norm.aemeasurable.pow_const (n - 1)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_one_add_rpow (m := n - 1) (norm_nonneg _) hq_lt_p.le)
    exact (((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).add
      hH_int).add hq_int).const_mul _
  let B_dom : ℝ → ℝ := fun ρ ↦ (2 * M_st * R⁻¹) * ∫ y in sphere x₀ ρ, Φ y ∂μHE[n - 1]
  have hB_dom_int : IntegrableOn B_dom (Ioo (R / 2) R) :=
    ((integrableOn_Ioo_setIntegral_sphere_of_ball x₀ hΦ_int).mono_set
      (Ioo_subset_Ioo_left (half_pos hR).le)).const_mul _
  have hDf_sph_ae := TauCeti.ae_integrableOn_sphere x₀
    (hDf_int.integrable_indicator measurableSet_ball)
  have hH_sph_ae := TauCeti.ae_integrableOn_sphere x₀
    (hH_int.integrable_indicator (f := H) measurableSet_ball)
  have hH_k_sph_ae : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) R), ∀ k : ℕ,
      ∀ᵐ y ∂μHE[n - 1].restrict (sphere x₀ ρ), ‖fderiv ℝ (v k) y - weakFDeriv Ω f y‖ ^ p ≤ H y := by
    rw [ae_all_iff (ι := ℕ)]
    intro k
    refine (ae_sphere_nonpos_of_ae_ball_nonpos hdim x₀ ((hDu_int k).sub hH_int) ?_).mono
      fun _ hρ ↦ hρ.mono fun _ hy ↦ sub_nonpos.1 hy
    filter_upwards [ae_lt_top' hH_aem hH_lt.ne, hH_aem.ae_eq_mk] with y htop hmk
    refine sub_nonpos.2 ?_
    have hle := ENNReal.toReal_mono htop.ne
      (le_tsum (fun m : ℕ ↦ ENNReal.ofReal (‖fderiv ℝ (v m) y - weakFDeriv Ω f y‖ ^ p)) k)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) p)] at hle
    exact hle.trans_eq (by dsimp only [H]; rw [hmk])
  have hres_sub : volume.restrict (Ioo (R / 2) R) ≤ volume.restrict (Ioo (0 : ℝ) R) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left (half_pos hR).le) le_rfl
  have hres_ioi : volume.restrict (Ioo (R / 2) R) ≤ volume.restrict (Ioi (0 : ℝ)) :=
    Measure.restrict_mono (fun _ (hx : _ ∈ Ioo (R / 2) R) ↦ (half_pos hR).trans hx.1) le_rfl
  have hmeas_j : ∀ j : ℕ, AEStronglyMeasurable
      (fun ρ ↦ (-deriv (radialProfile (R / 2) R) ρ) *
        ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (v j) y).adjugate (v j y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1])
      (volume.restrict (Ioo (R / 2) R)) := fun j ↦ by
    have hadj_j_c : Continuous fun y : E ↦ (fderiv ℝ (v j) y).adjugate (v j y) :=
      ((ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
        ((hv_cd j).continuous_fderiv (by norm_num))).clm_apply (hv_cd j).continuous
    have hint_sph : IntegrableOn (fun ρ ↦ ∫ y in sphere x₀ ρ,
        ⟪(fderiv ℝ (v j) y).adjugate (v j y), (y - x₀)⟫_ℝ ∂μHE[n - 1]) (Ioo (R / 2) R) :=
      (integrableOn_Ioo_setIntegral_sphere_of_ball x₀
        (((hadj_j_c.inner (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
          (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall)).mono_set
        (Ioo_subset_Ioo_left (half_pos hR).le)
    have h_coeff : ContinuousOn
        (fun ρ : ℝ ↦ (-deriv (radialProfile (R / 2) R) ρ) * ρ⁻¹) (Ioo (R / 2) R) :=
      ((radialProfile_contDiff (R / 2) R).continuous_deriv
        (by simp)).neg.continuousOn.mul
        (continuousOn_inv₀.mono fun ρ (hρ : ρ ∈ Ioo (R / 2) R) ↦
          ((half_pos hR).trans hρ.1).ne')
    exact ((h_coeff.aestronglyMeasurable measurableSet_Ioo).mul
      hint_sph.aestronglyMeasurable).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun ρ _ ↦ by
        dsimp only [Pi.mul_apply]
        rw [setIntegral_congr_fun isClosed_sphere.measurableSet fun y _ ↦
          real_inner_smul_right _ _ _, integral_const_mul]; ring)
  have hdom_j : ∀ j : ℕ, ∀ᵐ ρ ∂volume.restrict (Ioo (R / 2) R),
      ‖(-deriv (radialProfile (R / 2) R) ρ) *
        ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (v j) y).adjugate (v j y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1]‖ ≤
        B_dom ρ := fun j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hres_ioi hDf_sph_ae,
      ae_mono hres_ioi hH_sph_ae, ae_mono hres_sub hH_k_sph_ae]
      with ρ hρ hDf_s_ind hH_s_ind hHk_s
    have hρ_pos : 0 < ρ := (half_pos hR).trans hρ.1
    have := isFiniteMeasure_sphere x₀ hρ_pos
    have hDf_s : IntegrableOn (fun y ↦ ‖weakFDeriv Ω f y‖ ^ p) (sphere x₀ ρ) μHE[n - 1] :=
      hDf_s_ind.congr_fun (fun y hy ↦ indicator_of_mem (sphere_subset_ball hρ.2 hy) _)
        isClosed_sphere.measurableSet
    have hH_s : IntegrableOn H (sphere x₀ ρ) μHE[n - 1] :=
      hH_s_ind.congr_fun (fun y hy ↦ indicator_of_mem (sphere_subset_ball hρ.2 hy) _)
        isClosed_sphere.measurableSet
    obtain ⟨hd_nn, hd_le⟩ := neg_deriv_radialProfile_half_bounds hM_st hR ρ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn]
    refine mul_le_mul hd_le ?_ (abs_nonneg _) (by positivity)
    have hΦ_s : IntegrableOn Φ (sphere x₀ ρ) μHE[n - 1] := by
      have hq_aem : AEStronglyMeasurable (fun y ↦ ‖weakFDeriv Ω f y‖ ^ (n - 1))
          (μHE[n - 1].restrict (sphere x₀ ρ)) :=
        (hDf_s.aestronglyMeasurable.aemeasurable.pow_const
          (((n - 1 : ℕ) : ℝ) / p)).aestronglyMeasurable.congr
          (ae_of_all _ fun y ↦ by
            dsimp only
            rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne',
              Real.rpow_natCast])
      have hq_s : IntegrableOn (fun y ↦ ‖weakFDeriv Ω f y‖ ^ (n - 1)) (sphere x₀ ρ) μHE[n - 1] :=
        ((continuous_integrableOn_sphere x₀ hρ_pos continuous_const).add hDf_s).mono'
          hq_aem (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
            exact pow_le_one_add_rpow (m := n - 1) (norm_nonneg _) hq_lt_p.le)
      exact (((continuous_integrableOn_sphere x₀ hρ_pos continuous_const).add hH_s).add
        hq_s).const_mul _
    have hadj_j_s : IntegrableOn
        (fun y ↦ ⟪(fderiv ℝ (v j) y).adjugate (v j y), ρ⁻¹ • (y - x₀)⟫_ℝ)
        (sphere x₀ ρ) μHE[n - 1] :=
      continuous_integrableOn_sphere x₀ hρ_pos
        ((((ContinuousLinearMap.contDiff_adjugate (E := E) (k := 0)).continuous.comp
          ((hv_cd j).continuous_fderiv (by norm_num))).clm_apply
            (hv_cd j).continuous).inner (continuous_const.smul
              (continuous_id.sub continuous_const)))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hadj_j_s.norm hΦ_s ?_)
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet, hHk_s j] with y hy hyH
    have hun : ‖ρ⁻¹ • (y - x₀)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), mem_sphere_iff_norm.1 hy,
        inv_mul_cancel₀ hρ_pos.ne']
    dsimp only [Φ, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hun, mul_one]
    have htri : ‖fderiv ℝ (v j) y‖ ≤
        ‖fderiv ℝ (v j) y - weakFDeriv Ω f y‖ + ‖weakFDeriv Ω f y‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (fderiv ℝ (v j) y - weakFDeriv Ω f y) (weakFDeriv Ω f y)
    have hpow_d : ‖fderiv ℝ (v j) y‖ ^ (n - 1) ≤
        (2 : ℝ) ^ (n - 1) * (‖fderiv ℝ (v j) y - weakFDeriv Ω f y‖ ^ (n - 1) +
          ‖weakFDeriv Ω f y‖ ^ (n - 1)) := by
      simpa [Real.rpow_natCast] using
        ((Real.rpow_le_rpow (norm_nonneg _) htri (Nat.cast_nonneg (n - 1))).trans
          (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) (Nat.cast_nonneg (n - 1))))
    have hHj_le : ‖fderiv ℝ (v j) y - weakFDeriv Ω f y‖ ^ (n - 1) ≤ 1 + H y :=
      (pow_le_one_add_rpow (m := n - 1) (norm_nonneg _) hq_lt_p.le).trans (by linarith)
    calc ‖(fderiv ℝ (v j) y).adjugate (v j y)‖
        ≤ ‖(fderiv ℝ (v j) y).adjugate‖ * ‖v j y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((n : ℝ) * ‖fderiv ℝ (v j) y‖ ^ (n - 1)) * C :=
          mul_le_mul (ContinuousLinearMap.opNorm_adjugate_le (fderiv ℝ (v j) y)) (hvC j y)
            (norm_nonneg _) (by positivity)
      _ ≤ (n : ℝ) * ((2 : ℝ) ^ (n - 1) * (1 + H y + ‖weakFDeriv Ω f y‖ ^ (n - 1))) * C :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (hpow_d.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
              (by positivity)) hC
      _ = (n : ℝ) * C * (2 : ℝ) ^ (n - 1) * (1 + H y + ‖weakFDeriv Ω f y‖ ^ (n - 1)) := by ring
  have hlim_ae : ∀ᵐ ρ ∂volume.restrict (Ioo (R / 2) R),
      Tendsto (fun j ↦ (-deriv (radialProfile (R / 2) R) ρ) *
        ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ (v j) y).adjugate (v j y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1])
      atTop (𝓝 ((-deriv (radialProfile (R / 2) R) ρ) *
        ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
          ∂μHE[n - 1])) := hae_good.mono fun _ hρ ↦ tendsto_const_nhds.mul hρ
  have h_rhs := tendsto_integral_of_dominated_convergence B_dom hmeas_j hB_dom_int hdom_j hlim_ae
  have hint_lim : IntegrableOn (fun ρ ↦ (-deriv (radialProfile (R / 2) R) ρ) *
      ((1 / (n : ℝ)) * ∫ y in sphere x₀ ρ,
        ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ ∂μHE[n - 1]))
      (Ioo (R / 2) R) := by
    have hint0 : IntegrableOn (fun ρ ↦ (-deriv (radialProfile (R / 2) R) ρ) *
        ∫ y in sphere x₀ ρ, ⟪(weakFDeriv Ω f y).adjugate (f y), ρ⁻¹ • (y - x₀)⟫_ℝ
          ∂μHE[n - 1]) (Ioo (R / 2) R) :=
      hB_dom_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas_j hlim_ae)
        (by
          filter_upwards [ae_all_iff.2 hdom_j, hlim_ae] with ρ hdom_ρ hρ
          exact le_of_tendsto' hρ.norm fun j ↦ hdom_ρ j)
    exact IntegrableOn.congr_fun (hint0.const_mul (1 / (n : ℝ)))
      (fun ρ _ ↦ by ring) measurableSet_Ioo
  refine ⟨hint_lim, tendsto_nhds_unique
    (h_lhs.congr fun j ↦ setIntegral_radialCutoff_half_grad_eq_sphere hdim x₀ hR (hv_cd j))
    (h_rhs.const_mul (1 / (n : ℝ)))⟩

end DistributionalRegularityAndQuasiregularity

end Papers.arxiv_2605_01535
