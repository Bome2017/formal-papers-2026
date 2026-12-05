module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê,
"Power-law asymptotics of fractional L^p polar projection bodies",
arXiv:2601.05153 (v1), https://arxiv.org/abs/2601.05153.
Original paper copyright (c) 2026 Trí Minh Lê, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2601_05153/README.md.
-/

public import Papers.arxiv_2601_05153.PolarBodies

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Fractional $L^p$ Polar Body Regularity, Minkowski Gauge Limits, and Uniform Bounds

This module establishes continuity, strict spherical positivity, star-body regularity, and uniform
ball containment for the symmetric $s$-fractional $L^p$ polar projection body $\Pi^{*,s}_p f$,
proves the directional convergence of Minkowski gauges as $p \to \infty$ and $s \to 1^-$ for
nonzero functions in $W^{1,1}(E) \cap W^{1,\infty}(E)$, and establishes uniform upper bounds on
the polar projection gauges across exponents under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_05153.continuous_fracLpPolarGauge`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_fracLpPolarBody`,
  `Papers.arxiv_2601_05153.exists_uniform_lower_bound_fracLpPolarGauge`,
  `Papers.arxiv_2601_05153.exists_fracLpPolarBody_subset_closedBall`:
  continuity, star-body regularity, and uniform ball containment for $\Pi^{*,s}_p f$.
* `Papers.arxiv_2601_05153.tendsto_fracLpPolarGauge_atTop`,
  `Papers.arxiv_2601_05153.tendsto_fracLpPolarGauge_sphere_atTop`,
  `Papers.arxiv_2601_05153.ae_tendsto_fracLpPolarGauge_atTop`,
  `Papers.arxiv_2601_05153.tendsto_lpPolarGauge_atTop`,
  `Papers.arxiv_2601_05153.tendsto_lpPolarGauge_sphere_atTop`,
  `Papers.arxiv_2601_05153.tendsto_fracLinftyPolarGauge_nhdsLT_one`,
  `Papers.arxiv_2601_05153.tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one`,
  `Papers.arxiv_2601_05153.tendsto_fracLpPolarGauge_nhdsLT_one`:
  convergence of polar projection gauges as $p \to \infty$ and $s \to 1^-$.
* `Papers.arxiv_2601_05153.exists_uniform_upper_bound_fracLpPolarGauge`,
  `Papers.arxiv_2601_05153.ae_fracLpPolarGauge_le_uniform`,
  `Papers.arxiv_2601_05153.exists_holder_and_fracLinftyPolarGauge_bound`,
  `Papers.arxiv_2601_05153.lpPolarGauge_le_add`:
  uniform upper bounds on polar projection gauges across exponents.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:linfty-bodies}`:
  * `\label{prop.exist.infi.polar}` (part (i)): `isBoundedStarBody_fracLpPolarBody`,
    `exists_uniform_lower_bound_fracLpPolarGauge`, `exists_fracLpPolarBody_subset_closedBall`.
  * `\label{prop.lim.gauge}`: `tendsto_fracLpPolarGauge_atTop`,
    `tendsto_fracLpPolarGauge_sphere_atTop`, `ae_tendsto_fracLpPolarGauge_atTop`,
    `tendsto_lpPolarGauge_sphere_atTop`, `tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one`,
    `tendsto_fracLpPolarGauge_nhdsLT_one`.
  * `\label{rem.bounded-gauge}`: `exists_uniform_upper_bound_fracLpPolarGauge`,
    `ae_fracLpPolarGauge_le_uniform`, `exists_holder_and_fracLinftyPolarGauge_bound`,
    `lpPolarGauge_le_add`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_05153

open AnisotropicSobolev

/-! ### 1. Continuity, star-body regularity, and uniform ball containment of $\Pi^{*,s}_p f$ -/

section PolarBodyRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuity of `fracLpPolarGauge s p (continuousRep u)` on $E$ for $s \in (0, 1)$ and
$1 \le p$. -/
theorem continuous_fracLpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Continuous (fracLpPolarGauge s p (continuousRep u)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f := continuousRep u
  have hf_p : MemLp f (ENNReal.ofReal p) volume :=
    memLp_continuousRep_of_one u hv1
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  set F_lp : Lp ℝ (ENNReal.ofReal p) volume := hf_p.toLp f
  have hI_eq : ∀ (ξ : E) (t : ℝ),
      ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) =
        ‖(volume : Measure E).translateLp (ENNReal.ofReal p) (t • ξ) F_lp - F_lp‖ ^ p := by
    intro ξ t
    set D := (volume : Measure E).translateLp (ENNReal.ofReal p) (t • ξ) F_lp - F_lp
    have hnorm := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top D
    rw [ENNReal.toReal_ofReal hp0.le] at hnorm; rw [← hnorm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        ((volume : Measure E).translateLp (ENNReal.ofReal p) (t • ξ) F_lp) F_lp,
      Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := ENNReal.ofReal p) (t • ξ) F_lp,
      (measurePreserving_add_right volume (t • ξ)).quasiMeasurePreserving.ae_eq_comp
        hf_p.coeFn_toLp, hf_p.coeFn_toLp] with x hsub htr htrf hfx
    dsimp only [Function.comp_apply] at htr htrf
    simp only [D, hsub, Pi.sub_apply, htr, F_lp, htrf, hfx, Real.norm_eq_abs]
  have hF_norm : ‖F_lp‖ ^ p = ∫ x : E, |f x| ^ p ∂(volume : Measure E) := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top F_lp
    rw [ENNReal.toReal_ofReal hp0.le] at h; rw [← h]
    exact integral_congr_ae (hf_p.coeFn_toLp.mono fun _ hx ↦ by simp [F_lp, hx, Real.norm_eq_abs])
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)) Fact.out
  have hint_g : Integrable (fun x : E ↦ ‖TauCeti.W1p.gradient u x‖ ^ p) volume := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hg_p.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  set G_norm : ℝ := ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ p ∂(volume : Measure E)
  set F_norm : ℝ := 2 ^ p * ∫ x : E, |f x| ^ p ∂(volume : Measure E)
  set H : E → ℝ → ℝ := fun ξ t ↦
    t ^ (-(p * s) - 1) * ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E)
  have hcont_int : Continuous (fun ξ : E ↦ ∫ t in Set.Ioi (0 : ℝ), H ξ t) := by
    refine continuous_iff_continuousAt.2 fun ξ₀ ↦ ?_
    set R : ℝ := ‖ξ₀‖ + 1
    have hR : 0 ≤ R := by positivity
    set bound : ℝ → ℝ := fun t ↦
      (Set.Ioc (0 : ℝ) 1).indicator (fun t ↦ R ^ p * G_norm * t ^ (p * (1 - s) - 1)) t +
        (Set.Ioi (1 : ℝ)).indicator (fun t ↦ F_norm * t ^ (-(p * s) - 1)) t
    have hmeas : ∀ᶠ ξ in 𝓝 ξ₀,
        AEStronglyMeasurable (H ξ) ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
      .of_forall fun ξ ↦ (integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1
        ξ hp hs).aestronglyMeasurable
    have hdom_int : Integrable bound ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
      have hexp1 : -1 < p * (1 - s) - 1 := by
        linarith [mul_pos hp0 (sub_pos.2 hs.2)]
      have hrpow1 : IntegrableOn (fun t : ℝ ↦ (R ^ p * G_norm) * t ^ (p * (1 - s) - 1))
          (Set.Ioc 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' hexp1)).const_mul _
      have hexp2 : -(p * s) - 1 < -1 := by linarith [mul_pos hp0 hs.1]
      have hrpow2 : IntegrableOn (fun t : ℝ ↦ F_norm * t ^ (-(p * s) - 1)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt hexp2 zero_lt_one).const_mul _
      exact (((integrable_indicator_iff measurableSet_Ioc).2 hrpow1).mono_measure
        Measure.restrict_le_self).add
        (((integrable_indicator_iff measurableSet_Ioi).2 hrpow2).mono_measure
          Measure.restrict_le_self)
    have hbound : ∀ᶠ ξ in 𝓝 ξ₀, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
        ‖H ξ t‖ ≤ bound t := by
      filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
      have hξR : ‖ξ‖ ≤ R := by
        rw [mem_ball, dist_eq_norm] at hξ
        linarith [norm_sub_norm_le ξ ξ₀]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))]
      rcases le_or_gt t 1 with ht1 | ht1
      · dsimp [bound]
        have hmem1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht_pos, ht1⟩
        have hnot2 : t ∉ Set.Ioi (1 : ℝ) := not_lt.2 ht1
        rw [indicator_of_mem hmem1, indicator_of_notMem hnot2, add_zero]
        have hinner_int :
            Integrable (fun x : E ↦ |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p) volume := by
          have h1 :
              MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) (ENNReal.ofReal p) volume := by
            simpa only [real_inner_comm] using hg_p.const_inner ξ
          simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
            h1.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
        have hgrad_le : ∫ x : E, |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p ∂(volume : Measure E) ≤
            R ^ p * G_norm := by
          rw [← integral_const_mul]
          refine integral_mono hinner_int (hint_g.const_mul _) fun x ↦ ?_
          rw [← Real.mul_rpow hR (norm_nonneg _), mul_comm R]
          exact Real.rpow_le_rpow (abs_nonneg _)
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hξR (norm_nonneg _))) hp0.le
        calc H ξ t
            ≤ t ^ (-(p * s) - 1) * (t ^ p * (R ^ p * G_norm)) :=
              mul_le_mul_of_nonneg_left ((integral_abs_sub_rpow_le u hg1 ξ hp
                ht_pos.le).trans (mul_le_mul_of_nonneg_left hgrad_le (by positivity)))
                (by positivity)
          _ = R ^ p * G_norm * t ^ (p * (1 - s) - 1) := by
              rw [show t ^ (-(p * s) - 1) * (t ^ p * (R ^ p * G_norm)) =
                R ^ p * G_norm * (t ^ (-(p * s) - 1) * t ^ p) by ring, ← Real.rpow_add ht_pos]
              congr 2; ring
      · dsimp [bound]
        have hnot1 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht1.not_ge h.2
        have hmem2 : t ∈ Set.Ioi (1 : ℝ) := ht1
        rw [indicator_of_notMem hnot1, indicator_of_mem hmem2, zero_add]
        have hbdd_t : ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) ≤ F_norm := by
          rw [hI_eq ξ t]
          have hD : ‖(volume : Measure E).translateLp (ENNReal.ofReal p) (t • ξ) F_lp - F_lp‖ ≤
              2 * ‖F_lp‖ :=
            (norm_sub_le _ _).trans_eq (by
              rw [((volume : Measure E).translateLp (ENNReal.ofReal p) (t • ξ)).norm_map]; ring)
          exact (Real.rpow_le_rpow (norm_nonneg _) hD hp0.le).trans_eq
            (by rw [Real.mul_rpow zero_le_two (norm_nonneg _), hF_norm])
        exact (mul_le_mul_of_nonneg_left hbdd_t (Real.rpow_nonneg ht_pos.le _)).trans_eq
          (mul_comm _ _)
    have hcont_t : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
        ContinuousAt (fun ξ : E ↦ H ξ t) ξ₀ := .of_forall fun t ↦ by
      have hfun : (fun ξ : E ↦ H ξ t) = fun ξ : E ↦ t ^ (-(p * s) - 1) *
          ‖(volume : Measure E).translateLp (ENNReal.ofReal p) (t • ξ) F_lp - F_lp‖ ^ p :=
        funext fun ξ ↦ by dsimp [H]; rw [hI_eq ξ t]
      rw [hfun]
      exact (continuous_const.mul (((((Measure.continuous_translateLp (mu := (volume : Measure E))
        ENNReal.ofReal_ne_top F_lp).comp (continuous_const.smul continuous_id)).sub
        continuous_const).norm).rpow_const fun _ ↦ Or.inr hp0.le)).continuousAt
    exact MeasureTheory.continuousAt_of_dominated hmeas hbound hdom_int hcont_t
  have hps_nn : 0 ≤ 1 / (p * s) := one_div_nonneg.2 (mul_nonneg hp0.le hs.1.le)
  exact (continuous_const.mul hcont_int).rpow_const fun _ ↦ Or.inr hps_nn

/-- Explicit directional lower bound on `fracLpPolarGauge s p (continuousRep u)` for all $1 \le p$,
$s \in (0, 1)$, and $\xi \in \mathbb{S}_E$. -/
theorem exists_lower_bound_fracLpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0) :
    ∃ r₀ > 0, ∃ A > 0, ∃ V > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ℝ, 1 ≤ p →
      ∀ ξ : sphere (0 : E) 1,
        ((A / (2 * r₀) ^ s) * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p)) ^ (1 / s) ≤
          fracLpPolarGauge s p (continuousRep u) ξ.1 := by
  set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
  have hM : 0 < M := toReal_eLpNorm_value_pos_of_ne_zero hu
  obtain ⟨r, hr_pos, hr⟩ :=
    (isBounded_superlevelAbsSet (α := 1 / 4) hv1 hu ⟨by norm_num, by norm_num⟩).exists_pos_norm_le
  set r₀ : ℝ := r + 1
  have hr₀ : 0 < r₀ := by positivity
  set S3 := superlevelAbsSet (3 / 4) u
  have hS3_meas : MeasurableSet S3 := measurableSet_superlevelAbsSet (3 / 4) u
  have hS3_lt : (volume : Measure E) S3 < ⊤ := volume_superlevelAbsSet_lt_top hv1 hu (by norm_num)
  set V : ℝ := (volume : Measure E).real S3
  have hV : 0 < V :=
    ENNReal.toReal_pos (volume_superlevelAbsSet_pos hu (by norm_num)).ne' hS3_lt.ne
  refine ⟨r₀, hr₀, M / 2, half_pos hM, V, hV, fun s hs p hp ξ ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f := continuousRep u
  have hf_p : MemLp f (ENNReal.ofReal p) volume :=
    memLp_continuousRep_of_one u hv1
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hpt : ∀ t > 2 * r₀,
      (M / 2) ^ p * V ≤ ∫ x : E, |f (x + t • ξ.1) - f x| ^ p ∂(volume : Measure E) := by
    intro t ht
    have ht_pos : 0 < t := (mul_pos two_pos hr₀).trans ht
    have hdiff_p : MemLp (fun x : E ↦ f (x + t • ξ.1) - f x) (ENNReal.ofReal p) volume :=
      (hf_p.comp_measurePreserving (measurePreserving_add_right volume (t • ξ.1))).sub hf_p
    have hint_diff : Integrable (fun x : E ↦ |f (x + t • ξ.1) - f x| ^ p) volume := by
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
        hdiff_p.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    rw [← integral_add_right_eq_self (fun x : E ↦ |f (x + t • ξ.1) - f x| ^ p) (-t • ξ.1)]
    refine le_trans ?_ (setIntegral_le_integral (s := S3) (hint_diff.comp_add_right (-t • ξ.1))
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
    have hconst_int : ∫ _ in S3, (M / 2) ^ p ∂(volume : Measure E) = (M / 2) ^ p * V := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst_int]
    refine setIntegral_mono_on (integrableOn_const hS3_lt.ne)
      ((hint_diff.comp_add_right (-t • ξ.1)).integrableOn) hS3_meas fun y hy ↦ ?_
    have hy3 : (3 / 4 : ℝ) * M ≤ |f y| := hy
    have hy_norm : ‖y‖ ≤ r := hr y (by rw [mem_superlevelAbsSet_iff]; linarith)
    have hshift_not : y + -t • ξ.1 ∉ superlevelAbsSet (1 / 4) u := fun hmem ↦ by
      have hnorm := hr _ hmem
      have htri : ‖t • ξ.1‖ ≤ ‖y‖ + ‖y + -t • ξ.1‖ := by
        have h : t • ξ.1 = y - (y + -t • ξ.1) := by simp [neg_smul]
        rw [h]; exact norm_sub_le _ _
      rw [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg ht_pos.le] at htri
      dsimp [r₀] at ht; linarith
    rw [mem_superlevelAbsSet_iff, not_le] at hshift_not
    rw [show (y + -t • ξ.1) + t • ξ.1 = y by simp [neg_smul]]
    refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
    linarith [abs_sub_abs_le_abs_sub (f y) (f (y + -t • ξ.1))]
  have hint_full := integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 ξ.1 hp hs
  have hsub : Set.Ioi (2 * r₀) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ (mul_pos two_pos hr₀).trans ht
  have hexp : -(p * s) - 1 < -1 := by linarith [mul_pos hp0 hs.1]
  have hint_low :
      ((M / 2) ^ p * V) * ∫ t in Set.Ioi (2 * r₀), t ^ (-(p * s) - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
          ∫ x : E, |f (x + t • ξ.1) - f x| ^ p ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_mono_set hint_full
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg ht.out.le _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) hsub.eventuallySubset)
    refine setIntegral_mono_ae_restrict
      ((integrableOn_Ioi_rpow_of_lt hexp (mul_pos two_pos hr₀)).const_mul _)
      (hint_full.mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mul_comm ((M / 2) ^ p * V)]
    exact mul_le_mul_of_nonneg_left (hpt t ht)
      (Real.rpow_nonneg ((mul_pos two_pos hr₀).trans ht).le _)
  have htail_eval : ∫ t in Set.Ioi (2 * r₀), t ^ (-(p * s) - 1) =
      (2 * r₀) ^ (-(p * s)) / (p * s) := by
    rw [integral_Ioi_rpow_of_lt hexp (mul_pos two_pos hr₀),
      show -(p * s) - 1 + 1 = -(p * s) by ring, neg_div_neg_eq]
  have hps_pos : 0 < p * s := mul_pos hp0 hs.1
  have hp1s_pos : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.2 hs.2)
  have henergy_low :
      ((1 - s) / s) * (2 * r₀) ^ (-(p * s)) * ((M / 2) ^ p * V) ≤
        fracLpPolarGauge s p f ξ.1 ^ (p * s) := by
    rw [fracLpPolarGauge_rpow hs hp0]
    have hmul := mul_le_mul_of_nonneg_left hint_low hp1s_pos.le
    rw [htail_eval] at hmul
    refine le_trans (le_of_eq ?_) hmul
    have hp_ne : p ≠ 0 := hp0.ne'; have hs_ne : s ≠ 0 := hs.1.ne'
    field_simp [hp_ne, hs_ne]
  have h1s_nn : 0 ≤ (1 - s) / s := div_nonneg (sub_nonneg.2 hs.2.le) hs.1.le
  have hr2_pos : 0 < 2 * r₀ := mul_pos two_pos hr₀
  have hroot := Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg h1s_nn (Real.rpow_nonneg hr2_pos.le _)) (by positivity))
    henergy_low (one_div_nonneg.2 hps_pos.le)
  rw [← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ.1),
    mul_one_div_cancel hps_pos.ne', Real.rpow_one] at hroot
  refine le_trans (le_of_eq ?_) hroot
  rw [show (1 : ℝ) / (p * s) = (1 / p) * (1 / s) by ring,
    Real.rpow_mul (mul_nonneg (mul_nonneg h1s_nn (Real.rpow_nonneg hr2_pos.le _)) (by positivity))]
  congr 1
  rw [Real.mul_rpow (mul_nonneg h1s_nn (Real.rpow_nonneg hr2_pos.le _)) (by positivity),
    Real.mul_rpow h1s_nn (Real.rpow_nonneg hr2_pos.le _),
    Real.mul_rpow (Real.rpow_nonneg (half_pos hM).le p) hV.le,
    ← Real.rpow_mul (half_pos hM).le, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hr2_pos.le, show -(p * s) * (1 / p) = -s by field_simp [hp0.ne'],
    Real.rpow_neg hr2_pos.le, div_eq_mul_inv]
  ring

/-- Strict positivity of `fracLpPolarGauge s p (continuousRep u)` on the unit sphere for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, $s \in (0, 1)$, and $1 \le p$. -/
theorem fracLpPolarGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) (ξ : sphere (0 : E) 1) :
    0 < fracLpPolarGauge s p (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, A, hA, V, hV, hlow⟩ := exists_lower_bound_fracLpPolarGauge hv1 hg1 hu
  have h1s : 0 < (1 - s) / s := div_pos (sub_pos.2 hs.2) hs.1
  have hbase : 0 < (A / (2 * r₀) ^ s) * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p) := by positivity
  exact (Real.rpow_pos_of_pos hbase (1 / s)).trans_le (hlow s hs p hp ξ)

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, $s \in (0, 1)$, and $1 \le p$,
`fracLpPolarBody s p (continuousRep u)` is a bounded star body. -/
theorem isBoundedStarBody_fracLpPolarBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 1 ≤ p) :
    Convex.IsBoundedStarBody (fracLpPolarBody s p (continuousRep u)) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_fracLpPolarGauge hv1 hg1 hs hp)
    (fracLpPolarGauge_nonneg hs.2.le (zero_le_one.trans hp) _)
    (fun _ hc y ↦ fracLpPolarGauge_smul_pos hs (zero_lt_one.trans_le hp) _ hc y)
    (fracLpPolarGauge_pos_of_mem_sphere hv1 hg1 hu hs hp)

/-- Uniform spherical lower bound on `fracLpPolarGauge s p (continuousRep u)` for large $p$. -/
theorem exists_uniform_lower_bound_fracLpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₀ > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLpPolarGauge s p (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, A, hA, V, hV, hlow⟩ := exists_lower_bound_fracLpPolarGauge hv1 hg1 hu
  have h1s : 0 < (1 - s) / s := div_pos (sub_pos.2 hs.2) hs.1
  set B : ℝ := A / (2 * r₀) ^ s
  have hB : 0 < B := div_pos hA (Real.rpow_pos_of_pos (mul_pos two_pos hr₀) s)
  have hexp0 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hV_lim : Tendsto (fun p : ℝ ↦ V ^ (1 / p)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := V)).rpow hexp0 (Or.inl hV.ne')
  have hS_lim : Tendsto (fun p : ℝ ↦ ((1 - s) / s) ^ (1 / p)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := (1 - s) / s)).rpow hexp0 (Or.inl h1s.ne')
  have htend : Tendsto (fun p : ℝ ↦ (B * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p)) ^ (1 / s))
      atTop (𝓝 (B ^ (1 / s))) := by
    have hprod : Tendsto (fun p : ℝ ↦ B * V ^ (1 / p) * ((1 - s) / s) ^ (1 / p)) atTop (𝓝 B) := by
      simpa only [mul_one] using (tendsto_const_nhds.mul hV_lim).mul hS_lim
    exact hprod.rpow tendsto_const_nhds (Or.inl hB.ne')
  have hlt : (B / 2) ^ (1 / s) < B ^ (1 / s) :=
    Real.rpow_lt_rpow (half_pos hB).le (half_lt_self hB) (one_div_pos.2 hs.1)
  obtain ⟨P, hP⟩ := ((tendsto_order.1 htend).1 _ hlt).exists_forall_of_atTop
  refine ⟨(B / 2) ^ (1 / s), Real.rpow_pos_of_pos (half_pos hB) _, max P 2,
    lt_of_lt_of_le one_lt_two (le_max_right _ _), fun p hp ξ ↦
      (hP p ((le_max_left _ _).trans hp)).le.trans
        (hlow s hs p (one_le_two.trans ((le_max_right _ _).trans hp)) ξ)⟩

/-- Uniform centered-ball containment of `fracLpPolarBody s p (continuousRep u)` for all
$p \ge p₀$. -/
theorem exists_fracLpPolarBody_subset_closedBall {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ p₀ > 1, ∀ p ≥ p₀,
      fracLpPolarBody s p (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c₀, hc₀, p₀, hp₀, hlow⟩ :=
    exists_uniform_lower_bound_fracLpPolarGauge hv1 hg1 hu hs
  refine ⟨c₀⁻¹, inv_pos.2 hc₀, p₀, hp₀, fun p hp x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases hx0 : x = 0
  · subst hx0; simpa using inv_nonneg.2 hc₀.le
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hp_pos : 0 < p := zero_lt_one.trans (hp₀.trans_le hp)
    have hu_sph : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
    have hhom := fracLpPolarGauge_smul_pos hs hp_pos (continuousRep u) hnorm
      (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul] at hhom
    have hle : ‖x‖ * c₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hlow p hp ⟨‖x‖⁻¹ • x, hu_sph⟩) hnorm.le).trans
        (hhom.symm.trans_le hx)
    exact (le_div_iff₀ hc₀).2 hle |>.trans_eq (one_div c₀)

end PolarBodyRegularity

/-! ### 4. Convergence of Minkowski gauges as $p \to \infty$ and $s \to 1^-$ -/

section GaugeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem directional_ws1_upper {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ξ : E} (hξ : ‖ξ‖ ≤ 1) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-(s + 1)) *
        (∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x|
          ∂(volume : Measure E)) ≤
      (∫ x : E, ‖TauCeti.W1p.gradient u x‖ ∂(volume : Measure E)) / (1 - s) +
        (2 * ∫ x : E, |continuousRep u x| ∂(volume : Measure E)) / s := by
  set f := continuousRep u
  have hf1 : Integrable f volume :=
    memLp_one_iff_integrable.1 (memLp_one_continuousRep u hv1)
  have hg1_int : Integrable (fun x : E ↦ ‖TauCeti.W1p.gradient u x‖) volume :=
    (memLp_one_iff_integrable.1 hg1).norm
  have hint := integrableOn_Ioi_rpow_mul_integral_abs_sub u hv1 hg1 ξ hs
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(s + 1)) *
        (∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)) =
      (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(s + 1)) *
        ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)) +
        ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s + 1)) *
          ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  set G1 := ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ∂(volume : Measure E)
  set F1 := 2 * ∫ x : E, |f x| ∂(volume : Measure E)
  have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(s + 1)) *
      (∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)) ≤ G1 / (1 - s) := by
    have hexp : -1 < -s := neg_lt_neg hs.2
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-s)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hexp)
    have hgrad_le : ∫ x : E, |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ∂(volume : Measure E) ≤ G1 := by
      have hinner1 : Integrable (fun x : E ↦ |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ|) volume :=
        (memLp_one_iff_integrable.1 (by simpa only [real_inner_comm] using hg1.const_inner ξ)).abs
      exact integral_mono hinner1 hg1_int fun x ↦
        (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hξ)
    calc ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(s + 1)) *
            (∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E))
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, G1 * t ^ (-s) := by
          refine setIntegral_mono_ae_restrict (hint.mono_set Ioc_subset_Ioi_self)
            (hrpow.const_mul G1) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hinc := (integral_abs_sub_le u hg1 ξ ht.1.le).trans
            (mul_le_mul_of_nonneg_left hgrad_le ht.1.le)
          calc t ^ (-(s + 1)) * ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)
              ≤ t ^ (-(s + 1)) * (t * G1) :=
                mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg ht.1.le _)
            _ = G1 * (t ^ (-(s + 1)) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = G1 * t ^ (-s) := by rw [← Real.rpow_add ht.1]; congr 2; ring
      _ = G1 * ∫ t in (0 : ℝ)..1, t ^ (-s) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
      _ = G1 / (1 - s) := by
          rw [integral_rpow (Or.inl hexp), Real.zero_rpow (by linarith), Real.one_rpow, sub_zero,
            show -s + 1 = 1 - s by ring]
          ring
  have h2 : ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s + 1)) *
      (∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)) ≤ F1 / s := by
    have hexp : -(s + 1) < -1 := by linarith [hs.1]
    have hrpow := integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
    calc ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s + 1)) *
            (∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E))
        ≤ ∫ t in Set.Ioi (1 : ℝ), F1 * t ^ (-(s + 1)) := by
          refine setIntegral_mono_ae_restrict (hint.mono_set (Ioi_subset_Ioi zero_le_one))
            (hrpow.const_mul F1) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
          have htr : Integrable (fun x : E ↦ |f (x + t • ξ)|) volume :=
            hf1.abs.comp_add_right (t • ξ)
          have hdiff_int : Integrable (fun x : E ↦ |f (x + t • ξ) - f x|) volume :=
            (hf1.comp_add_right (t • ξ) |>.sub hf1).abs
          have hbdd_t : ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E) ≤ F1 := by
            calc ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)
                ≤ ∫ x : E, (|f (x + t • ξ)| + |f x|) ∂(volume : Measure E) :=
                  integral_mono hdiff_int (htr.add hf1.abs) fun _ ↦ abs_sub _ _
              _ = F1 := by
                  rw [integral_add htr hf1.abs,
                    integral_add_right_eq_self (fun x : E ↦ |f x|) (t • ξ)]; ring
          rw [mul_comm F1]
          exact mul_le_mul_of_nonneg_left hbdd_t (Real.rpow_nonneg ht0 _)
      _ = F1 / s := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow,
            show -(s + 1) + 1 = -s by ring, neg_div_neg_eq]
          ring
  rw [hsplit]
  exact add_le_add h1 h2

/-- Pointwise convergence $\|\xi\|_{\Pi^{*,s}_p f} \to \|\xi\|_{\Pi^{*,s}_\infty f}$ as
$p \to \infty$ for every direction $\xi \in E$. -/
theorem tendsto_fracLpPolarGauge_atTop {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : E) :
    Tendsto (fun p : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ) atTop
      (𝓝 (fracLinftyPolarGauge s (continuousRep u) ξ)) := by
  set f := continuousRep u
  set G := fracLinftyPolarGauge s f ξ
  rcases (fracLinftyPolarGauge_nonneg s f ξ).eq_or_lt with hG0 | hG_pos
  · change Tendsto (fun p : ℝ ↦ fracLpPolarGauge s p f ξ) atTop (𝓝 (fracLinftyPolarGauge s f ξ))
    rw [← hG0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hzero : ∀ (t : ℝ), 0 < t → ∀ (x : E), |f (x + t • ξ) - f x| ^ p = 0 := fun t ht x ↦ by
      have hq := div_rpow_le_fracLinftyPolarGauge_rpow u hs x ξ ht
      rw [show fracLinftyPolarGauge s f ξ = 0 from hG0.symm, Real.zero_rpow hs.1.ne',
        div_le_iff₀ (Real.rpow_pos_of_pos ht s), zero_mul] at hq
      rw [abs_nonpos_iff.1 hq, abs_zero, Real.zero_rpow hp0.ne']
    symm
    rw [fracLpPolarGauge_def]
    have hint0 : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        (∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      simp [hzero t ht_pos]
    rw [hint0, mul_zero, Real.zero_rpow (one_div_ne_zero (mul_ne_zero hp0.ne' hs.1.ne'))]
  · have hGs_pos : 0 < G ^ s := Real.rpow_pos_of_pos hG_pos s
    set J := ∫ t in Set.Ioi (0 : ℝ), t ^ (-(s + 1)) *
      ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)
    have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
      mul_nonneg (Real.rpow_nonneg ht.out.le _) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hub_p : ∀ p : ℝ, 1 < p →
        fracLpPolarGauge s p f ξ ^ s ≤
          (p ^ (1 / p)) * ((1 - s) * (J + 1)) ^ (1 / p) * G ^ (s * (1 - 1 / p)) := by
      intro p hp
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hf1 : Integrable f volume :=
        memLp_one_iff_integrable.1 (memLp_one_continuousRep u hv1)
      have hf_p : MemLp f (ENNReal.ofReal p) volume :=
        memLp_continuousRep_of_one u hv1
          (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
      have hint_p := integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 ξ hp.le
        hs
      have hint_1 := integrableOn_Ioi_rpow_mul_integral_abs_sub u hv1 hg1 ξ hs
      have h_int_le : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
            (∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E)) ≤
          G ^ (s * (p - 1)) * (J + 1) := by
        refine le_trans ?_
          (mul_le_mul_of_nonneg_left (by linarith : J ≤ J + 1)
            (Real.rpow_nonneg hG_pos.le _))
        rw [← integral_const_mul]
        refine setIntegral_mono_ae_restrict hint_p (hint_1.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := ht
        have hdiff_p : Integrable (fun x : E ↦ |f (x + t • ξ) - f x| ^ p) volume := by
          have hd := (hf_p.comp_measurePreserving (measurePreserving_add_right volume
            (t • ξ))).sub hf_p
          have hd_int := hd.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
          simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] at hd_int
          exact hd_int.congr (.of_forall fun _ ↦ rfl)
        have hdiff_1 : Integrable (fun x : E ↦ |f (x + t • ξ) - f x|) volume :=
          ((hf1.comp_add_right (t • ξ)).sub hf1).abs
        have hx_le : ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) ≤
            (G ^ s * t ^ s) ^ (p - 1) * ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E) := by
          rw [← integral_const_mul]
          refine integral_mono hdiff_p (hdiff_1.const_mul _) fun x ↦ ?_
          have hq : |f (x + t • ξ) - f x| ≤ G ^ s * t ^ s :=
            (div_le_iff₀ (Real.rpow_pos_of_pos ht_pos s)).1
              (div_rpow_le_fracLinftyPolarGauge_rpow u hs x ξ ht_pos)
          calc |f (x + t • ξ) - f x| ^ p
              = |f (x + t • ξ) - f x| ^ ((p - 1) + 1) := by congr 1; ring
            _ = |f (x + t • ξ) - f x| ^ (p - 1) * |f (x + t • ξ) - f x| :=
                Real.rpow_add_one' (abs_nonneg _) (by linarith)
            _ ≤ (G ^ s * t ^ s) ^ (p - 1) * |f (x + t • ξ) - f x| :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (abs_nonneg _) hq (sub_nonneg.2 hp.le)) (abs_nonneg _)
        calc t ^ (-(p * s) - 1) * ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E)
            ≤ t ^ (-(p * s) - 1) * ((G ^ s * t ^ s) ^ (p - 1) *
                ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)) :=
              mul_le_mul_of_nonneg_left hx_le (Real.rpow_nonneg ht_pos.le _)
          _ = G ^ (s * (p - 1)) * (t ^ (-(s + 1)) *
                ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)) := by
              rw [Real.mul_rpow hGs_pos.le (Real.rpow_nonneg ht_pos.le s),
                ← Real.rpow_mul hG_pos.le, ← Real.rpow_mul ht_pos.le]
              have h_t : t ^ (-(p * s) - 1) * t ^ (s * (p - 1)) = t ^ (-(s + 1)) := by
                rw [← Real.rpow_add ht_pos]; congr 1; ring
              calc t ^ (-(p * s) - 1) * (G ^ (s * (p - 1)) * t ^ (s * (p - 1)) *
                    ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E))
                  = G ^ (s * (p - 1)) * ((t ^ (-(p * s) - 1) * t ^ (s * (p - 1))) *
                      ∫ x : E, |f (x + t • ξ) - f x| ∂(volume : Measure E)) := by ring
                _ = _ := by rw [h_t]
      have henergy := (fracLpPolarGauge_rpow hs hp0 f ξ).trans_le
        (mul_le_mul_of_nonneg_left h_int_le (mul_nonneg hp0.le (sub_nonneg.2 hs.2.le)))
      have hroot := Real.rpow_le_rpow
        (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ) _) henergy
        (one_div_nonneg.2 hp0.le)
      rw [← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ),
        show p * s * (1 / p) = s by field_simp [hp0.ne']] at hroot
      refine hroot.trans_eq ?_
      have h1s_nn : 0 ≤ (1 - s) * (J + 1) := mul_nonneg (sub_nonneg.2 hs.2.le) (by linarith)
      rw [show p * (1 - s) * (G ^ (s * (p - 1)) * (J + 1)) =
          p * ((1 - s) * (J + 1)) * G ^ (s * (p - 1)) by ring,
        Real.mul_rpow (mul_nonneg hp0.le h1s_nn) (Real.rpow_nonneg hG_pos.le _),
        Real.mul_rpow hp0.le h1s_nn, ← Real.rpow_mul hG_pos.le,
        show s * (p - 1) * (1 / p) = s * (1 - 1 / p) by field_simp [hp0.ne']]
    have htend_s : Tendsto (fun p : ℝ ↦ fracLpPolarGauge s p f ξ ^ s) atTop (𝓝 (G ^ s)) := by
      refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
      have hexp0 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hup_lim : Tendsto (fun p : ℝ ↦
          (p ^ (1 / p)) * ((1 - s) * (J + 1)) ^ (1 / p) * G ^ (s * (1 - 1 / p)))
          atTop (𝓝 (G ^ s)) := by
        have h1 : Tendsto (fun p : ℝ ↦ ((1 - s) * (J + 1)) ^ (1 / p)) atTop (𝓝 1) := by
          have hpos : (1 - s) * (J + 1) ≠ 0 :=
            (mul_pos (sub_pos.2 hs.2) (by linarith)).ne'
          simpa only [Real.rpow_zero] using (tendsto_const_nhds.rpow hexp0 (Or.inl hpos))
        have h2 : Tendsto (fun p : ℝ ↦ G ^ (s * (1 - 1 / p))) atTop (𝓝 (G ^ s)) := by
          have hexp : Tendsto (fun p : ℝ ↦ s * (1 - 1 / p)) atTop (𝓝 (s * (1 - 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp0)
          simpa only [sub_zero, mul_one] using
            (tendsto_const_nhds (x := G)).rpow hexp (Or.inl hG_pos.ne')
        simpa only [one_mul] using (tendsto_rpow_div.mul h1).mul h2
      set ε : ℝ := min (η / 2) (G ^ s / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hη) (half_pos hGs_pos)
      have hGs_sub : 0 < G ^ s - ε := by
        have : ε ≤ G ^ s / 2 := min_le_right _ _; linarith
      have hlt_sup : G ^ s - ε / 2 <
          sSup ((fun q : E × {t : ℝ // 0 < t} ↦ |f (q.1 + q.2.1 • ξ) - f q.1| / q.2.1 ^ s) ''
            Set.univ) := by
        rw [← fracLinftyPolarGauge_rpow hs.1.ne']; linarith
      obtain ⟨_, ⟨⟨x₀, t₀⟩, -, rfl⟩, hqt⟩ :=
        (lt_csSup_iff (bddAbove_fracLinftyQuotient u hs ξ) (Set.univ_nonempty.image _)).1 hlt_sup
      have hcont_q : ContinuousAt (fun q : E × ℝ ↦ |f (q.1 + q.2 • ξ) - f q.1| / q.2 ^ s)
          (x₀, t₀.1) := by
        refine ContinuousAt.div ?_ ?_ (Real.rpow_pos_of_pos t₀.2 s).ne'
        · exact (((continuous_continuousRep u).comp
            (continuous_fst.add (continuous_snd.smul continuous_const))).sub
            ((continuous_continuousRep u).comp continuous_fst)).abs.continuousAt
        · exact continuousAt_snd.rpow continuousAt_const (Or.inl t₀.2.ne')
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.1 hcont_q (ε / 2) (half_pos hε_pos)
      set δ : ℝ := min (δ₀ / 2) (t₀.1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos t₀.2)
      set Vδ : ℝ := (volume : Measure E).real (Metric.ball x₀ δ)
      have hVδ_pos : 0 < Vδ :=
        ENNReal.toReal_pos
          (Metric.isOpen_ball.measure_pos (volume : Measure E) (Metric.nonempty_ball.2 hδ_pos)).ne'
          measure_ball_lt_top.ne
      set C_low : ℝ := (1 - s) * Vδ * (2 * δ / (t₀.1 + δ))
      have hC_low_pos : 0 < C_low := by
        have : 0 < t₀.1 + δ := add_pos t₀.2 hδ_pos
        have : 0 < 1 - s := sub_pos.2 hs.2
        positivity
      have hlow_p : ∀ p : ℝ, 1 ≤ p →
          (p ^ (1 / p)) * C_low ^ (1 / p) * (G ^ s - ε) ≤ fracLpPolarGauge s p f ξ ^ s := by
        intro p hp
        have hp0 : 0 < p := zero_lt_one.trans_le hp
        have hf_p : MemLp f (ENNReal.ofReal p) volume :=
          memLp_continuousRep_of_one u hv1
            (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
        have hint_p := integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 ξ hp hs
        have hsub_t : Set.Ioo (t₀.1 - δ) (t₀.1 + δ) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ by
          rw [Set.mem_Ioi]
          have hδt : δ ≤ t₀.1 / 2 := min_le_right _ _
          have ht₀_pos : 0 < t₀.1 := t₀.2
          have ht_gt : t₀.1 - δ < t := ht.1
          linarith
        have hpt_low : ∀ t ∈ Set.Ioo (t₀.1 - δ) (t₀.1 + δ),
            (G ^ s - ε) ^ p * Vδ * (t₀.1 + δ)⁻¹ ≤
              t ^ (-(p * s) - 1) * ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) := by
          intro t ht
          have ht_pos : 0 < t := hsub_t ht
          have hdiff_p : Integrable (fun x : E ↦ |f (x + t • ξ) - f x| ^ p) volume := by
            have hd := (hf_p.comp_measurePreserving (measurePreserving_add_right volume
              (t • ξ))).sub hf_p
            have hd_int := hd.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
            simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] at hd_int
            exact hd_int.congr (.of_forall fun _ ↦ rfl)
          have hball_int : (G ^ s - ε) ^ p * t ^ (p * s) * Vδ ≤
              ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) := by
            refine le_trans ?_ (setIntegral_le_integral (s := Metric.ball x₀ δ) hdiff_p
              (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
            have hc_eq : ∫ _ in Metric.ball x₀ δ, (G ^ s - ε) ^ p * t ^ (p * s)
                ∂(volume : Measure E) = (G ^ s - ε) ^ p * t ^ (p * s) * Vδ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
            rw [← hc_eq]
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hdiff_p.integrableOn measurableSet_ball fun x hx ↦ ?_
            have hdist : dist (x, t) (x₀, t₀.1) < δ₀ := by
              rw [Prod.dist_eq, max_lt_iff]
              have hδ1 : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
              refine ⟨(mem_ball.1 hx).trans hδ1, ?_⟩
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hclose := hδ₀ hdist
            rw [Real.dist_eq, abs_lt] at hclose
            have hge : G ^ s - ε ≤ |f (x + t • ξ) - f x| / t ^ s := by linarith [hclose.1]
            have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos ht_pos s)).1 hge
            calc (G ^ s - ε) ^ p * t ^ (p * s)
                = ((G ^ s - ε) * t ^ s) ^ p := by
                  rw [Real.mul_rpow hGs_sub.le (Real.rpow_nonneg ht_pos.le s),
                    ← Real.rpow_mul ht_pos.le, mul_comm s p]
              _ ≤ |f (x + t • ξ) - f x| ^ p :=
                  Real.rpow_le_rpow (mul_nonneg hGs_sub.le (Real.rpow_nonneg ht_pos.le s)) hmul
                    hp0.le
          have ht_inv : (t₀.1 + δ)⁻¹ ≤ t ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            exact inv_anti₀ ht_pos ht.2.le
          calc (G ^ s - ε) ^ p * Vδ * (t₀.1 + δ)⁻¹
              ≤ (G ^ s - ε) ^ p * Vδ * t ^ (-1 : ℝ) :=
                mul_le_mul_of_nonneg_left ht_inv (by positivity)
            _ = t ^ (-(p * s) - 1) * ((G ^ s - ε) ^ p * t ^ (p * s) * Vδ) := by
                have ht_c : t ^ (-(p * s) - 1) * t ^ (p * s) = t ^ (-1 : ℝ) := by
                  rw [← Real.rpow_add ht_pos]; congr 1; ring
                calc (G ^ s - ε) ^ p * Vδ * t ^ (-1 : ℝ)
                    = (G ^ s - ε) ^ p * Vδ * (t ^ (-(p * s) - 1) * t ^ (p * s)) := by rw [ht_c]
                  _ = _ := by ring
            _ ≤ t ^ (-(p * s) - 1) * ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) :=
                mul_le_mul_of_nonneg_left hball_int (Real.rpow_nonneg ht_pos.le _)
        have hIoo_lt : (volume : Measure ℝ) (Set.Ioo (t₀.1 - δ) (t₀.1 + δ)) < ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
        have hIoo_real : (volume : Measure ℝ).real (Set.Ioo (t₀.1 - δ) (t₀.1 + δ)) = 2 * δ := by
          rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
          ring
        have hint_sub : (G ^ s - ε) ^ p * Vδ * (2 * δ / (t₀.1 + δ)) ≤
            ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
              ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) := by
          refine le_trans ?_ (setIntegral_mono_set hint_p
            ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
              mul_nonneg (Real.rpow_nonneg ht.out.le _)
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
            hsub_t.eventuallySubset)
          have hc_eq : ∫ _ in Set.Ioo (t₀.1 - δ) (t₀.1 + δ),
              (G ^ s - ε) ^ p * Vδ * (t₀.1 + δ)⁻¹ =
                (G ^ s - ε) ^ p * Vδ * (2 * δ / (t₀.1 + δ)) := by
            rw [setIntegral_const, hIoo_real, smul_eq_mul, div_eq_mul_inv]; ring
          rw [← hc_eq]
          exact setIntegral_mono_on (integrableOn_const hIoo_lt.ne) (hint_p.mono_set hsub_t)
            measurableSet_Ioo hpt_low
        have henergy : p * C_low * (G ^ s - ε) ^ p ≤ fracLpPolarGauge s p f ξ ^ (p * s) := by
          rw [fracLpPolarGauge_rpow hs hp0]
          have hmul := mul_le_mul_of_nonneg_left hint_sub
            (mul_nonneg hp0.le (sub_nonneg.2 hs.2.le))
          exact (le_of_eq (by dsimp [C_low]; ring)).trans hmul
        have hroot := Real.rpow_le_rpow (by positivity) henergy (one_div_nonneg.2 hp0.le)
        rw [← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ),
          show p * s * (1 / p) = s by field_simp [hp0.ne']] at hroot
        refine (le_of_eq ?_).trans hroot
        rw [Real.mul_rpow (mul_nonneg hp0.le hC_low_pos.le) (Real.rpow_nonneg hGs_sub.le p),
          Real.mul_rpow hp0.le hC_low_pos.le, ← Real.rpow_mul hGs_sub.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hlow_lim : Tendsto (fun p : ℝ ↦ (p ^ (1 / p)) * C_low ^ (1 / p) * (G ^ s - ε))
          atTop (𝓝 (G ^ s - ε)) := by
        have hC : Tendsto (fun p : ℝ ↦ C_low ^ (1 / p)) atTop (𝓝 1) := by
          simpa only [Real.rpow_zero] using
            (tendsto_const_nhds (x := C_low)).rpow hexp0 (Or.inl hC_low_pos.ne')
        simpa only [one_mul] using (tendsto_rpow_div.mul hC).mul tendsto_const_nhds
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        hup_lim.eventually (Iio_mem_nhds (by linarith : G ^ s < G ^ s + η)),
        hlow_lim.eventually (Ioi_mem_nhds (by
          have : ε ≤ η / 2 := min_le_left _ _; linarith : G ^ s - η < G ^ s - ε))]
        with p hp1 hup hlo
      rw [Real.dist_eq, abs_lt]
      have hlo_p := hlo.trans_le (hlow_p p hp1.le)
      have hup_p := (hub_p p hp1).trans_lt hup
      exact ⟨by linarith, by linarith⟩
    have heq : (fun p : ℝ ↦ fracLpPolarGauge s p f ξ) =ᶠ[atTop]
        fun p : ℝ ↦ (fracLpPolarGauge s p f ξ ^ s) ^ (1 / s) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
      rw [← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le (zero_le_one.trans hp) f ξ),
        mul_one_div_cancel hs.1.ne', Real.rpow_one]
    have hlim := htend_s.rpow (tendsto_const_nhds (x := 1 / s)) (Or.inl hGs_pos.ne')
    rw [← Real.rpow_mul hG_pos.le, mul_one_div_cancel hs.1.ne', Real.rpow_one] at hlim
    exact hlim.congr' heq.symm

/-- Spherical convergence $\|\xi\|_{\Pi^{*,s}_p f} \to \|\xi\|_{\Pi^{*,s}_\infty f}$ as
$p \to \infty$ for every $\xi \in \mathbb{S}_E$. -/
theorem tendsto_fracLpPolarGauge_sphere_atTop {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : sphere (0 : E) 1) :
    Tendsto (fun p : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ.1) atTop
      (𝓝 (fracLinftyPolarGauge s (continuousRep u) ξ.1)) :=
  tendsto_fracLpPolarGauge_atTop hv1 hg1 hs ξ.1

/-- Almost-everywhere spherical convergence
$\|\xi\|_{\Pi^{*,s}_p f} \to \|\xi\|_{\Pi^{*,s}_\infty f}$ as $p \to \infty$ with respect to
`(volume : Measure E).toSphere`. -/
theorem ae_tendsto_fracLpPolarGauge_atTop {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ξ ∂(volume : Measure E).toSphere,
      Tendsto (fun p : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ.1) atTop
        (𝓝 (fracLinftyPolarGauge s (continuousRep u) ξ.1)) :=
  .of_forall (tendsto_fracLpPolarGauge_sphere_atTop hv1 hg1 hs)

/-- Convergence $\|\xi\|_{\Pi^*_p u} \to \|\xi\|_{\Pi^*_\infty u}$ as $p \to \infty$ for every
direction $\xi \in E$. -/
theorem tendsto_lpPolarGauge_atTop {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (ξ : E) :
    Tendsto (fun p : ℝ ↦ lpPolarGauge p u ξ) atTop (𝓝 (linftyPolarGauge u ξ)) := by
  have h1 : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 1 volume := by
    simpa only [real_inner_comm] using hg1.const_inner ξ
  have hlim := MeasureTheory.tendsto_toReal_eLpNorm_atTop_of_one_top h1.eLpNorm_ne_top
    (memLp_top_inner_gradient u ξ).eLpNorm_ne_top
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  exact (lpPolarGauge_eq_toReal_eLpNorm hg1 hp ξ).symm

/-- Spherical convergence $\|\xi\|_{\Pi^*_p u} \to \|\xi\|_{\Pi^*_\infty u}$ as $p \to \infty$ for
every $\xi \in \mathbb{S}_E$. -/
theorem tendsto_lpPolarGauge_sphere_atTop {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (ξ : sphere (0 : E) 1) :
    Tendsto (fun p : ℝ ↦ lpPolarGauge p u ξ.1) atTop (𝓝 (linftyPolarGauge u ξ.1)) :=
  tendsto_lpPolarGauge_atTop hg1 ξ.1

/-- Endpoint fractional-to-local convergence
$\|\xi\|_{\Pi^{*,s}_\infty f} \to \|\xi\|_{\Pi^*_\infty u}$ as $s \to 1^-$ for every $\xi \in E$. -/
theorem tendsto_fracLinftyPolarGauge_nhdsLT_one (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (ξ : E) :
    Tendsto (fun s : ℝ ↦ fracLinftyPolarGauge s (continuousRep u) ξ) (𝓝[<] 1)
      (𝓝 (linftyPolarGauge u ξ)) := by
  set f := continuousRep u
  set L := linftyPolarGauge u ξ
  set B : ℝ := 2 * ‖TauCeti.W1p.value u‖ + 1
  have hB : 0 < B := by positivity
  have hub_s : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      fracLinftyPolarGauge s f ξ ≤ L * B ^ ((1 - s) / s) := by
    intro s hs
    have hq_le : fracLinftyPolarGauge s f ξ ^ s ≤ L ^ s * B ^ (1 - s) := by
      rw [fracLinftyPolarGauge_rpow hs.1.ne']
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, t⟩, -, rfl⟩
      set Δ := |f (x + t.1 • ξ) - f x|
      have hΔ_lip : Δ ≤ t.1 * L := abs_continuousRep_sub_le_essSup u x ξ t.2.le
      have hΔ_bdd : Δ ≤ B := by
        have h1 := (abs_sub _ _).trans (add_le_add (abs_continuousRep_le u
          (x + t.1 • ξ)) (abs_continuousRep_le u x))
        dsimp [Δ, B]; linarith
      have hinterp : Δ ≤ t.1 ^ s * (L ^ s * B ^ (1 - s)) := by
        rcases (abs_nonneg (f (x + t.1 • ξ) - f x)).eq_or_lt with h0 | hpos
        · rw [show Δ = 0 from h0.symm]
          exact mul_nonneg (Real.rpow_nonneg t.2.le s)
            (mul_nonneg (Real.rpow_nonneg (linftyPolarGauge_nonneg u ξ) s)
              (Real.rpow_nonneg hB.le _))
        · calc Δ = Δ ^ s * Δ ^ (1 - s) := by
                rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
            _ ≤ (t.1 * L) ^ s * B ^ (1 - s) :=
                mul_le_mul (Real.rpow_le_rpow hpos.le hΔ_lip hs.1.le)
                  (Real.rpow_le_rpow hpos.le hΔ_bdd (sub_nonneg.2 hs.2.le))
                  (Real.rpow_nonneg hpos.le _)
                  (Real.rpow_nonneg (mul_nonneg t.2.le (linftyPolarGauge_nonneg u ξ)) s)
            _ = t.1 ^ s * (L ^ s * B ^ (1 - s)) := by
                rw [Real.mul_rpow t.2.le (linftyPolarGauge_nonneg u ξ), mul_assoc]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)).2 (by linarith)
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (fracLinftyPolarGauge_nonneg s f ξ) s)
      hq_le (one_div_nonneg.2 hs.1.le)
    rw [← Real.rpow_mul (fracLinftyPolarGauge_nonneg s f ξ),
      mul_one_div_cancel hs.1.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (linftyPolarGauge_nonneg u ξ) s) (Real.rpow_nonneg hB.le _),
      ← Real.rpow_mul (linftyPolarGauge_nonneg u ξ), mul_one_div_cancel hs.1.ne', Real.rpow_one,
      ← Real.rpow_mul hB.le, show (1 - s) * (1 / s) = (1 - s) / s by ring] at hroot
    exact hroot
  have hup_lim : Tendsto (fun s : ℝ ↦ L * B ^ ((1 - s) / s)) (𝓝[<] 1) (𝓝 L) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ L * B ^ ((1 - s) / s)) 1 :=
      continuousAt_const.mul (continuousAt_const.rpow
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero)
        (Or.inl hB.ne'))
    simpa only [sub_self, zero_div, Real.rpow_zero, mul_one] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hlow_ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), L - ε < fracLinftyPolarGauge s f ξ := by
    rcases lt_or_ge (L - ε) 0 with hneg | hnn
    · exact .of_forall fun s ↦ hneg.trans_le (fracLinftyPolarGauge_nonneg s f ξ)
    · set c : ℝ := L - ε / 2
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hc_lt : c < L := by dsimp [c]; linarith
      set g : E → ℝ := fun x ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ
      have hg_mem := memLp_top_inner_gradient u ξ
      have hmeas_pos : (volume : Measure E) {x : E | c < |g x|} ≠ 0 := by
        intro h0
        have hae : ∀ᵐ x ∂(volume : Measure E), |g x| ≤ c := by
          rw [ae_iff]; simpa only [not_le] using h0
        have hle : eLpNorm g ⊤ volume ≤ ENNReal.ofReal c := by
          rw [eLpNorm_exponent_top hg_mem.aestronglyMeasurable]
          exact eLpNormEssSup_le_of_ae_bound (hae.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
        have hL_le : L ≤ c :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
            (ENNReal.toReal_ofReal hc_pos.le)
        linarith
      have hfull : ∀ᵐ x ∂(volume : Measure E),
          DifferentiableAt ℝ f x ∧ fderiv ℝ f x = innerSL ℝ (TauCeti.W1p.gradient u x) :=
        (ae_differentiableAt_continuousRep u).and
          (fderiv_continuousRep_ae_eq u)
      have hex : ({x : E | c < |g x|} ∩
          {x : E | DifferentiableAt ℝ f x ∧
            fderiv ℝ f x = innerSL ℝ (TauCeti.W1p.gradient u x)}).Nonempty := by
        refine nonempty_of_measure_ne_zero (μ := (volume : Measure E)) fun h0 ↦ hmeas_pos ?_
        have hsub : {x : E | c < |g x|} ⊆
            ({x : E | c < |g x|} ∩
              {x : E | DifferentiableAt ℝ f x ∧
                fderiv ℝ f x = innerSL ℝ (TauCeti.W1p.gradient u x)}) ∪
              {x : E | ¬(DifferentiableAt ℝ f x ∧
                fderiv ℝ f x = innerSL ℝ (TauCeti.W1p.gradient u x))} := by
          intro x hx
          by_cases hp : DifferentiableAt ℝ f x ∧
              fderiv ℝ f x = innerSL ℝ (TauCeti.W1p.gradient u x)
          · exact Or.inl ⟨hx, hp⟩
          · exact Or.inr hp
        exact measure_mono_null hsub (measure_union_null h0 (ae_iff.1 hfull))
      obtain ⟨x₀, hx₀_gt, hdiff, hfd⟩ := hex
      have hderiv : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • ξ)) (g x₀) 0 := by
        have harg : HasDerivAt (fun t : ℝ ↦ x₀ + t • ξ) ξ 0 := by
          simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x₀
        have hdiff0 : DifferentiableAt ℝ f (x₀ + (0 : ℝ) • ξ) := by simpa using hdiff
        have hfd0 : fderiv ℝ f x₀ ξ = g x₀ := by
          dsimp [g]; rw [← innerSL_apply_apply ℝ (TauCeti.W1p.gradient u x₀) ξ, ← hfd]
        have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • ξ))
            (fderiv ℝ f (x₀ + (0 : ℝ) • ξ) ξ) 0 :=
          hdiff0.hasFDerivAt.comp_hasDerivAt 0 harg
        simpa only [zero_smul, add_zero, hfd0] using hcomp
      have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have hslope : Tendsto (fun t : ℝ ↦ |f (x₀ + t • ξ) - f x₀| / t) (𝓝[>] 0) (𝓝 |g x₀|) := by
        have hs1 : Tendsto (fun t : ℝ ↦ (f (x₀ + t • ξ) - f x₀) / t) (𝓝[>] 0) (𝓝 (g x₀)) := by
          refine hderiv.tendsto_slope_zero_right.congr fun t ↦ ?_
          simp [smul_eq_mul, div_eq_inv_mul]
        exact hs1.abs.congr' (hpos_ev.mono fun t ht ↦ by dsimp; rw [abs_div, abs_of_pos ht])
      set a : ℝ := L - 3 * ε / 4
      have ha_pos : 0 < a := by dsimp [a]; linarith
      have ha_lt : a < |g x₀| := by dsimp [a, c] at hx₀_gt ⊢; linarith
      obtain ⟨t₀, ht₀_pos, ht₀_gt⟩ :=
        (hpos_ev.and (hslope.eventually (Ioi_mem_nhds ha_lt))).exists
      have hlow_s : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          a ^ (1 / s) * t₀ ^ (1 / s - 1) ≤ fracLinftyPolarGauge s f ξ := by
        intro s hs
        have hq : a * t₀ ^ (1 - s) ≤ fracLinftyPolarGauge s f ξ ^ s := by
          refine le_trans ?_ (div_rpow_le_fracLinftyPolarGauge_rpow u hs x₀ ξ ht₀_pos)
          have h1 : a * t₀ ≤ |f (x₀ + t₀ • ξ) - f x₀| := (lt_div_iff₀ ht₀_pos).1 ht₀_gt |>.le
          calc a * t₀ ^ (1 - s) = (a * t₀) / t₀ ^ s := by
                rw [div_eq_mul_inv, ← Real.rpow_neg ht₀_pos.le, mul_assoc,
                  ← Real.rpow_one_add' ht₀_pos.le (by linarith [hs.2]), sub_eq_add_neg]
            _ ≤ |f (x₀ + t₀ • ξ) - f x₀| / t₀ ^ s :=
                div_le_div_of_nonneg_right h1 (Real.rpow_nonneg ht₀_pos.le s)
        have hroot := Real.rpow_le_rpow (mul_nonneg ha_pos.le (Real.rpow_nonneg ht₀_pos.le _))
          hq (one_div_nonneg.2 hs.1.le)
        rwa [← Real.rpow_mul (fracLinftyPolarGauge_nonneg s f ξ),
          mul_one_div_cancel hs.1.ne', Real.rpow_one,
          Real.mul_rpow ha_pos.le (Real.rpow_nonneg ht₀_pos.le _),
          ← Real.rpow_mul ht₀_pos.le,
          show (1 - s) * (1 / s) = 1 / s - 1 by field_simp [hs.1.ne']] at hroot
      have ha_lim : Tendsto (fun s : ℝ ↦ a ^ (1 / s) * t₀ ^ (1 / s - 1)) (𝓝[<] 1) (𝓝 a) := by
        have hcont : ContinuousAt (fun s : ℝ ↦ a ^ (1 / s) * t₀ ^ (1 / s - 1)) 1 :=
          (continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
            (Or.inl ha_pos.ne')).mul
            (continuousAt_const.rpow
              ((continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_const)
              (Or.inl ht₀_pos.ne'))
        simpa only [div_one, sub_self, Real.rpow_one, Real.rpow_zero, mul_one] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
        ha_lim.eventually (Ioi_mem_nhds (by dsimp [a]; linarith : L - ε < a))] with s hs hsa
      exact hsa.trans_le (hlow_s s hs)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hlow_ev,
    hup_lim.eventually (Iio_mem_nhds (by linarith : L < L + ε))] with s hs hlo hup
  rw [Real.dist_eq, abs_lt]
  have hup_s : fracLinftyPolarGauge s f ξ < L + ε := (hub_s s hs).trans_lt hup
  exact ⟨by linarith, by linarith⟩

/-- Spherical convergence $\|\xi\|_{\Pi^{*,s}_\infty f} \to \|\xi\|_{\Pi^*_\infty u}$ as
$s \to 1^-$ for every $\xi \in \mathbb{S}_E$. -/
theorem tendsto_fracLinftyPolarGauge_sphere_nhdsLT_one
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : sphere (0 : E) 1) :
    Tendsto (fun s : ℝ ↦ fracLinftyPolarGauge s (continuousRep u) ξ.1) (𝓝[<] 1)
      (𝓝 (linftyPolarGauge u ξ.1)) :=
  tendsto_fracLinftyPolarGauge_nhdsLT_one u ξ.1

/-- Directional Bourgain–Brezis–Mironescu convergence
$\|\xi\|_{\Pi^{*,s}_p f} \to \|\xi\|_{\Pi^*_p u}$ as $s \to 1^-$ for fixed $1 \le p < \infty$. -/
theorem tendsto_fracLpPolarGauge_nhdsLT_one {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    Tendsto (fun s : ℝ ↦ fracLpPolarGauge s p (continuousRep u) ξ) (𝓝[<] 1)
      (𝓝 (lpPolarGauge p u ξ)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hbbm := tendsto_integral_Ioi_abs_sub_rpow u hv1 hg1 ξ hp
  have hexp : Tendsto (fun s : ℝ ↦ 1 / (p * s)) (𝓝[<] 1) (𝓝 (1 / p)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ 1 / (p * s)) 1 :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simp [hp0.ne'])
    simpa only [mul_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hbbm.rpow hexp (Or.inr (one_div_pos.2 hp0))

end GaugeConvergence

/-! ### 5. Uniform upper bounds across parameters -/

section UniformUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform spherical upper bound on `fracLpPolarGauge s p (continuousRep u)` for large $p$. -/
theorem exists_uniform_upper_bound_fracLpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ M > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ ξ : sphere (0 : E) 1,
      fracLpPolarGauge s p (continuousRep u) ξ.1 ≤ M := by
  set f := continuousRep u
  obtain ⟨M_H, hMH1, hMH⟩ := exists_holder_bound_continuousRep u
  have hMH_pos : 0 < M_H := zero_lt_one.trans_le hMH1
  set J_unif : ℝ :=
    (∫ x : E, ‖TauCeti.W1p.gradient u x‖ ∂(volume : Measure E)) / (1 - s) +
      (2 * ∫ x : E, |f x| ∂(volume : Measure E)) / s + 1
  have hJ_pos : 0 < J_unif := by
    have : 0 ≤ (∫ x : E, ‖TauCeti.W1p.gradient u x‖ ∂(volume : Measure E)) / (1 - s) :=
      div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (sub_nonneg.2 hs.2.le)
    have : 0 ≤ (2 * ∫ x : E, |f x| ∂(volume : Measure E)) / s :=
      div_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ abs_nonneg _)) hs.1.le
    dsimp [J_unif]; linarith
  have hexp0 : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have htend : Tendsto (fun p : ℝ ↦ (p ^ (1 / p)) * J_unif ^ (1 / p)) atTop (𝓝 1) := by
    have hJ : Tendsto (fun p : ℝ ↦ J_unif ^ (1 / p)) atTop (𝓝 1) := by
      simpa only [Real.rpow_zero] using
        (tendsto_const_nhds (x := J_unif)).rpow hexp0 (Or.inl hJ_pos.ne')
    simpa only [mul_one] using tendsto_rpow_div.mul hJ
  obtain ⟨P, hP⟩ := ((tendsto_order.1 htend).2 2 one_lt_two).exists_forall_of_atTop
  refine ⟨(2 * M_H) ^ (1 / s), Real.rpow_pos_of_pos (mul_pos two_pos hMH_pos) _, max P 2,
    lt_of_lt_of_le one_lt_two (le_max_right _ _), fun p hp ξ ↦ ?_⟩
  have hp1 : 1 ≤ p := one_le_two.trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hf1 : Integrable f volume :=
    memLp_one_iff_integrable.1 (memLp_one_continuousRep u hv1)
  have hf_p : MemLp f (ENNReal.ofReal p) volume :=
    memLp_continuousRep_of_one u hv1
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1)
  have hint_p := integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 ξ.1 hp1 hs
  have hint_1 := integrableOn_Ioi_rpow_mul_integral_abs_sub u hv1 hg1 ξ.1 hs
  have h_int_le : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        (∫ x : E, |f (x + t • ξ.1) - f x| ^ p ∂(volume : Measure E)) ≤
      M_H ^ p * J_unif := by
    have hJ_le : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(s + 1)) *
        (∫ x : E, |f (x + t • ξ.1) - f x| ∂(volume : Measure E)) ≤ J_unif := by
      have hd := directional_ws1_upper hv1 hg1 hs (mem_sphere_zero_iff_norm.1 ξ.2).le
      dsimp [J_unif]; linarith
    have hMH_pow : M_H ^ (p - 1) ≤ M_H ^ p :=
      Real.rpow_le_rpow_of_exponent_le hMH1 (by linarith)
    refine le_trans ?_ (mul_le_mul hMH_pow hJ_le
      (setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg ht.out.le _) (integral_nonneg fun _ ↦ abs_nonneg _))
      (Real.rpow_nonneg hMH_pos.le p))
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hint_p (hint_1.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hdiff_p : Integrable (fun x : E ↦ |f (x + t • ξ.1) - f x| ^ p) volume := by
      have hd := (hf_p.comp_measurePreserving (measurePreserving_add_right volume
        (t • ξ.1))).sub hf_p
      have hd_int := hd.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] at hd_int
      exact hd_int.congr (.of_forall fun _ ↦ rfl)
    have hdiff_1 : Integrable (fun x : E ↦ |f (x + t • ξ.1) - f x|) volume :=
      ((hf1.comp_add_right (t • ξ.1)).sub hf1).abs
    have hx_le : ∫ x : E, |f (x + t • ξ.1) - f x| ^ p ∂(volume : Measure E) ≤
        (M_H * t ^ s) ^ (p - 1) * ∫ x : E, |f (x + t • ξ.1) - f x| ∂(volume : Measure E) := by
      rw [← integral_const_mul]
      refine integral_mono hdiff_p (hdiff_1.const_mul _) fun x ↦ ?_
      have hq : |f (x + t • ξ.1) - f x| ≤ M_H * t ^ s := by
        have h1 := hMH (x + t • ξ.1) x s hs
        rwa [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one,
          Real.norm_of_nonneg ht_pos.le] at h1
      calc |f (x + t • ξ.1) - f x| ^ p
          = |f (x + t • ξ.1) - f x| ^ ((p - 1) + 1) := by congr 1; ring
        _ = |f (x + t • ξ.1) - f x| ^ (p - 1) * |f (x + t • ξ.1) - f x| :=
            Real.rpow_add_one' (abs_nonneg _) (by linarith)
        _ ≤ (M_H * t ^ s) ^ (p - 1) * |f (x + t • ξ.1) - f x| :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) hq (sub_nonneg.2 hp1)) (abs_nonneg _)
    calc t ^ (-(p * s) - 1) * ∫ x : E, |f (x + t • ξ.1) - f x| ^ p ∂(volume : Measure E)
        ≤ t ^ (-(p * s) - 1) * ((M_H * t ^ s) ^ (p - 1) *
            ∫ x : E, |f (x + t • ξ.1) - f x| ∂(volume : Measure E)) :=
          mul_le_mul_of_nonneg_left hx_le (Real.rpow_nonneg ht_pos.le _)
      _ = M_H ^ (p - 1) * (t ^ (-(s + 1)) *
            ∫ x : E, |f (x + t • ξ.1) - f x| ∂(volume : Measure E)) := by
          rw [Real.mul_rpow hMH_pos.le (Real.rpow_nonneg ht_pos.le s),
            ← Real.rpow_mul ht_pos.le]
          have h_t : t ^ (-(p * s) - 1) * t ^ (s * (p - 1)) = t ^ (-(s + 1)) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          calc t ^ (-(p * s) - 1) * (M_H ^ (p - 1) * t ^ (s * (p - 1)) *
                ∫ x : E, |f (x + t • ξ.1) - f x| ∂(volume : Measure E))
              = M_H ^ (p - 1) * ((t ^ (-(p * s) - 1) * t ^ (s * (p - 1))) *
                  ∫ x : E, |f (x + t • ξ.1) - f x| ∂(volume : Measure E)) := by ring
            _ = _ := by rw [h_t]
  have henergy : fracLpPolarGauge s p f ξ.1 ^ (p * s) ≤ p * J_unif * M_H ^ p := by
    rw [fracLpPolarGauge_rpow hs hp0]
    calc p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
            ∫ x : E, |f (x + t • ξ.1) - f x| ^ p ∂(volume : Measure E)
        ≤ p * (M_H ^ p * J_unif) :=
          mul_le_mul (mul_le_of_le_one_right hp0.le (by linarith [hs.1])) h_int_le
            (setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
              mul_nonneg (Real.rpow_nonneg ht.out.le _)
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) hp0.le
      _ = p * J_unif * M_H ^ p := by ring
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ.1) _) henergy
    (one_div_nonneg.2 hp0.le)
  rw [← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ.1),
    show p * s * (1 / p) = s by field_simp [hp0.ne'],
    Real.mul_rpow (mul_nonneg hp0.le hJ_pos.le) (Real.rpow_nonneg hMH_pos.le p),
    Real.mul_rpow hp0.le hJ_pos.le, ← Real.rpow_mul hMH_pos.le,
    mul_one_div_cancel hp0.ne', Real.rpow_one] at hroot
  have hs_le : fracLpPolarGauge s p f ξ.1 ^ s ≤ 2 * M_H :=
    hroot.trans (mul_le_mul_of_nonneg_right (hP p ((le_max_left _ _).trans hp)).le hMH_pos.le)
  have hfinal := Real.rpow_le_rpow
    (Real.rpow_nonneg (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ.1) s) hs_le
    (one_div_nonneg.2 hs.1.le)
  rwa [← Real.rpow_mul (fracLpPolarGauge_nonneg hs.2.le hp0.le f ξ.1),
    mul_one_div_cancel hs.1.ne', Real.rpow_one] at hfinal

/-- Almost-everywhere spherical uniform upper bound on `fracLpPolarGauge s p (continuousRep u)` for
large $p$. -/
theorem ae_fracLpPolarGauge_le_uniform {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ M > 0, ∃ p₀ > 1, ∀ p ≥ p₀, ∀ᵐ ξ ∂(volume : Measure E).toSphere,
      fracLpPolarGauge s p (continuousRep u) ξ.1 ≤ M := by
  obtain ⟨M, hM, p₀, hp₀, hub⟩ := exists_uniform_upper_bound_fracLpPolarGauge hv1 hg1 hs
  exact ⟨M, hM, p₀, hp₀, fun p hp ↦ .of_forall (hub p hp)⟩

/-- Uniform Hölder bound on `continuousRep u` for $s \in (0, 1)$ and uniform upper bound
$\|\xi\|_{\Pi^{*,s}_\infty f} \le 1 + M^2$ on $\mathbb{S}_E$ for $s \in (1/2, 1)$. -/
theorem exists_holder_and_fracLinftyPolarGauge_bound
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    ∃ M > 0,
      (∀ x y : E, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        |continuousRep u x - continuousRep u y| ≤ M * ‖x - y‖ ^ s) ∧
      (∀ ξ : sphere (0 : E) 1, ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1,
        fracLinftyPolarGauge s (continuousRep u) ξ.1 ≤ 1 + M ^ 2) := by
  obtain ⟨M, hM1, hM⟩ := exists_holder_bound_continuousRep u
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨M, hM_pos, hM, fun ξ s hs ↦ ?_⟩
  have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  set f := continuousRep u
  have hq : fracLinftyPolarGauge s f ξ.1 ^ s ≤ M := by
    rw [fracLinftyPolarGauge_rpow hs01.1.ne']
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨⟨x, t⟩, -, rfl⟩
    have h1 := hM (x + t.1 • ξ.1) x s hs01
    rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one,
      Real.norm_of_nonneg t.2.le] at h1
    exact (div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)).2 h1
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (fracLinftyPolarGauge_nonneg s f ξ.1) s) hq (one_div_nonneg.2 hs01.1.le)
  rw [← Real.rpow_mul (fracLinftyPolarGauge_nonneg s f ξ.1),
    mul_one_div_cancel hs01.1.ne', Real.rpow_one] at hroot
  have hexp : 1 / s ≤ 2 := (div_le_iff₀ hs01.1).2 (by linarith [hs.1])
  calc fracLinftyPolarGauge s f ξ.1 ≤ M ^ (1 / s) := hroot
    _ ≤ M ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hexp
    _ = M ^ 2 := Real.rpow_two M
    _ ≤ 1 + M ^ 2 := by linarith

/-- Uniform $L^\infty + L^1$ gradient bound on `lpPolarGauge p u` on the unit sphere for $1 < p$. -/
theorem lpPolarGauge_le_add {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    {p : ℝ} (hp : 1 < p) (ξ : sphere (0 : E) 1) :
    lpPolarGauge p u ξ.1 ≤
      (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal +
        (eLpNorm (TauCeti.W1p.gradient u : E → E) 1 volume).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg_top : MemLp (TauCeti.W1p.gradient u : E → E) ∞ volume :=
    (Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top hg_top
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
  have hinner_p : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ.1⟫_ℝ) (ENNReal.ofReal p)
      volume := by simpa only [real_inner_comm] using hg_p.const_inner ξ.1
  have hmono : eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ.1⟫_ℝ) (ENNReal.ofReal p) volume ≤
      eLpNorm (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume := by
    refine eLpNorm_mono_ae hinner_p.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [mem_sphere_zero_iff_norm.1 ξ.2, mul_one])
  have hinterp := ENNReal.rpow_le_rpow
    (MeasureTheory.eLpNorm_rpow_le_top_mul_one (μ := (volume : Measure E))
      (f := (TauCeti.W1p.gradient u : E → E)) hp.le) (one_div_nonneg.2 hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hp0.ne']] at hinterp
  have hw1 : 0 ≤ 1 - 1 / p := sub_nonneg.2 (div_le_one_of_le₀ hp.le hp0.le)
  have hw2 : 0 ≤ 1 / p := one_div_nonneg.2 hp0.le
  have htop_ne : eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume ^ (1 - 1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hw1 hg_top.eLpNorm_ne_top
  have hone_ne : eLpNorm (TauCeti.W1p.gradient u : E → E) 1 volume ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hw2 hg1.eLpNorm_ne_top
  set A := (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal
  set B := (eLpNorm (TauCeti.W1p.gradient u : E → E) 1 volume).toReal
  have hprod_le : lpPolarGauge p u ξ.1 ≤ A ^ (1 - 1 / p) * B ^ (1 / p) := by
    rw [lpPolarGauge_eq_toReal_eLpNorm hg1 hp.le ξ.1]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top htop_ne hone_ne) (hmono.trans hinterp)
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have hamgm : A ^ (1 - 1 / p) * B ^ (1 / p) ≤ (1 - 1 / p) * A + (1 / p) * B :=
    Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hA_nn hB_nn (sub_add_cancel 1 (1 / p))
  have h1_le : (1 - 1 / p) * A ≤ A := mul_le_of_le_one_left hA_nn (by linarith)
  have h2_le : (1 / p) * B ≤ B := mul_le_of_le_one_left hB_nn (div_le_one_of_le₀ hp.le hp0.le)
  exact hprod_le.trans (hamgm.trans (add_le_add h1_le h2_le))

end UniformUpperBounds

end Papers.arxiv_2601_05153
