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

public import Papers.arxiv_2605_01535.DistributionalDegree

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
# Radial Cutoff Profiles, Mollification, and Spherical Asymptotics

This module establishes radial smooth-transition cutoff estimates, interior ball mollification in
$W^{1,p}_{\mathrm{loc}} \cap L^\infty_{\mathrm{loc}}$, Lebesgue differentiation on concentric
spheres, and the $C^1$ spherical cofactor step estimate supporting Proposition 1.4
(`\label{positive part}`, lines 295–338) of Stanislav Hencl and Yi Ru-Ya Zhang,
*Bounded Continuous weak quasiregular mappings that fail to be quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`).

## Main declarations

* `Papers.«arxiv-2605.01535».radialProfile`,
  `Papers.«arxiv-2605.01535».exists_smooth_approx_on_ball`,
  `Papers.«arxiv-2605.01535».ae_tendsto_setAverage_rpow_sub`,
  `Papers.«arxiv-2605.01535».sphere_step_bound_of_contDiff`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 295–338 (`\label{positive part}`, Proposition 1.4): smooth approximation and spherical
    cofactor estimates.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace MeasureTheory NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section RadialProfileAndMollifiers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Smooth radial cutoff profile decreasing from `1` for `ρ ≤ r` to `0` for `ρ ≥ R`. -/
def radialProfile (r R ρ : ℝ) : ℝ :=
  Real.smoothTransition ((R - ρ) / (R - r))

@[simp]
theorem radialProfile_apply (r R ρ : ℝ) :
    radialProfile r R ρ = Real.smoothTransition ((R - ρ) / (R - r)) := by
  unfold radialProfile
  rfl

theorem radialProfile_contDiff (r R : ℝ) : ContDiff ℝ ∞ (radialProfile r R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem deriv_radialProfile_eq (r R ρ : ℝ) :
    deriv (radialProfile r R) ρ =
      -(R - r)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (R - t) / (R - r)) (-(R - r)⁻¹) ρ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id ρ).const_sub R).div_const (R - r)
  have h2 := (Real.smoothTransition.contDiff.differentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) ((R - ρ) / (R - r))).hasDerivAt
  rw [show radialProfile r R = Real.smoothTransition ∘ fun t : ℝ ↦ (R - t) / (R - r) from rfl,
    (h2.comp ρ h1).deriv]
  ring

theorem deriv_radialProfile_nonpos {r R : ℝ} (hRr : r < R) (ρ : ℝ) :
    deriv (radialProfile r R) ρ ≤ 0 := by
  rw [deriv_radialProfile_eq]
  nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := (R - ρ) / (R - r)),
    inv_nonneg.2 (sub_pos.2 hRr).le]

theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).norm.continuousOn
  refine ⟨max M₀ 1, le_max_right M₀ 1, fun t ↦ ?_⟩
  by_cases ht0 : t < 0
  · rw [Filter.EventuallyEq.deriv_eq
      (Filter.mem_of_superset (Iio_mem_nhds ht0) fun s (hs : s < 0) ↦
        Real.smoothTransition.zero_of_nonpos hs.le)]; simp
  · by_cases ht1 : 1 < t
    · rw [Filter.EventuallyEq.deriv_eq
        (Filter.mem_of_superset (Ioi_mem_nhds ht1) fun s (hs : 1 < s) ↦
          Real.smoothTransition.one_of_one_le hs.le)]; simp
    · push Not at ht0 ht1
      exact (by simpa only [Real.norm_eq_abs, norm_norm, abs_abs] using hM₀ t ⟨ht0, ht1⟩ :
        |deriv Real.smoothTransition t| ≤ M₀).trans (le_max_left M₀ 1)

theorem neg_deriv_radialProfile_half_bounds {M R : ℝ}
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (hR : 0 < R) (ρ : ℝ) :
    0 ≤ -deriv (radialProfile (R / 2) R) ρ ∧
      -deriv (radialProfile (R / 2) R) ρ ≤ 2 * M * R⁻¹ := by
  refine ⟨neg_nonneg.2 (deriv_radialProfile_nonpos (half_lt_self hR) ρ), ?_⟩
  rw [deriv_radialProfile_eq, show R - R / 2 = R / 2 by ring,
    show (R / 2)⁻¹ = 2 * R⁻¹ by field_simp [hR.ne'], neg_mul, neg_neg]
  nlinarith [(le_abs_self _).trans (hM ((R - ρ) / (R / 2))), inv_nonneg.2 hR.le]

theorem setIntegral_neg_deriv_radialProfile_half {R : ℝ} (hR : 0 < R) :
    ∫ ρ in Ioo (R / 2) R, (-deriv (radialProfile (R / 2) R) ρ) = 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ρ _ ↦ ((radialProfile_contDiff (R / 2) R).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) ρ).hasDerivAt)
    (((radialProfile_contDiff (R / 2) R).continuous_deriv (by simp)).intervalIntegrable (R / 2) R)
  have hp0 : radialProfile (R / 2) R (R / 2) = 1 := Real.smoothTransition.one_of_one_le
    (by rw [show R - R / 2 = R / 2 by ring, div_self (half_pos hR).ne'])
  have hp1 : radialProfile (R / 2) R R = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  rw [hp0, hp1, zero_sub] at hftc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_neg, hftc, neg_neg]

private lemma norm_indicator_convolution_normed_le {s : Set E} (hs : MeasurableSet s)
    {f : E → E} {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ᵐ z ∂volume.restrict s, ‖f z‖ ≤ C)
    (φ : ContDiffBump (0 : E)) (x : E) :
    ‖(((s.indicator f) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip, volume]
      φ.normed volume) x)‖ ≤ C := by
  rw [convolution_flip, convolution_def]
  have hf_ae : ∀ᵐ z : E, ‖s.indicator f z‖ ≤ C := by
    rw [ae_iff] at hfC ⊢
    refine measure_mono_null (fun z hz ↦ ?_) (by simpa [Measure.restrict_apply' hs] using hfC)
    simp only [mem_ofPred_eq] at hz ⊢
    by_cases hzs : z ∈ s
    · exact ⟨by simpa [indicator_of_mem hzs] using hz, hzs⟩
    · exact False.elim (hz (by simp [indicator_of_notMem hzs, hC]))
  calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (s.indicator f (x - t))‖
      ≤ ∫ t, φ.normed volume t * C := norm_integral_le_of_norm_le
        (φ.integrable_normed.mul_const C)
        (((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf_ae).mono fun t ht ↦ by
          simp only [ContinuousLinearMap.lsmul_apply, norm_smul,
            Real.norm_of_nonneg (φ.nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left ht (φ.nonneg_normed t))
    _ = C := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem exists_smooth_approx_on_ball (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) {Ω : Opens E} {f : E → E}
    (hf : MemW1pLoc volume Ω (ENNReal.ofReal p) f)
    (hf_bdd : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp f (⊤ : ℝ≥0∞) (volume.restrict K))
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hballΩ : closedBall x₀ R ⊆ (Ω : Set E)) :
    ∃ (C : ℝ) (u : ℕ → E → E),
      0 ≤ C ∧
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖f x‖ ≤ C) ∧
      (∀ k, ContDiff ℝ 2 (u k)) ∧
      (∀ k x, ‖u k x‖ ≤ C) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - f x) (ENNReal.ofReal p)
        (volume.restrict (ball x₀ R))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ fderiv ℝ (u k) x - weakFDeriv Ω f x)
        (ENNReal.ofReal p) (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
  have hn_real : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hdim
  have hp1 : 1 < p := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall x₀ R).exists_cthickening_subset_open Ω.isOpen hballΩ
  set R₁ : ℝ := R + δ
  have hR₁_gt : R < R₁ := by dsimp [R₁]; linarith
  have hball₁Ω : closedBall x₀ R₁ ⊆ (Ω : Set E) := fun z hz ↦ hthick (by
    rw [cthickening, mem_ofPred_eq]
    by_cases hzr : dist z x₀ ≤ R
    · rw [infEDist_zero_of_mem hzr]; exact bot_le
    · have hdz : 0 < dist z x₀ := hR.trans (not_le.1 hzr)
      refine (infEDist_le_edist_of_mem (y := x₀ + (R / dist z x₀) • (z - x₀)) (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le hdz.le), ← dist_eq_norm,
          div_mul_cancel₀ _ hdz.ne'])).trans ?_
      rw [edist_dist, dist_eq_norm,
        show z - (x₀ + (R / dist z x₀) • (z - x₀)) = (1 - R / dist z x₀) • (z - x₀) by
          rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hdz).2 (not_le.1 hzr).le)),
        ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hdz.ne']
      exact ENNReal.ofReal_le_ofReal (by linarith [mem_closedBall.1 hz, show R₁ = R + δ from rfl]))
  let B₁ : Opens E := ⟨ball x₀ R₁, isOpen_ball⟩
  have hB₁_sub : (B₁ : Set E) ⊆ (Ω : Set E) := ball_subset_closedBall.trans hball₁Ω
  have : IsFiniteMeasure (volume.restrict (B₁ : Set E)) := ⟨by simpa [B₁] using measure_ball_lt_top⟩
  have hres_B₁ := Measure.restrict_mono (μ := volume)
    (ball_subset_closedBall (x := x₀) (ε := R₁)) le_rfl
  have hf_B₁ := (memW1pLoc_memLp_on_compact hf hball₁Ω (isCompact_closedBall x₀ R₁)).mono_measure
    hres_B₁
  have hDf_B₁ := (memW1pLoc_memLp_weakFDeriv_on_compact hf hball₁Ω
    (isCompact_closedBall x₀ R₁)).mono_measure hres_B₁
  let C : ℝ := (eLpNormEssSup f (volume.restrict (closedBall x₀ R₁))).toReal
  have hfC₁ : ∀ᵐ z ∂volume.restrict (closedBall x₀ R₁), ‖f z‖ ≤ C := by
    have hne := ne_top_of_le_ne_top
      (hf_bdd (closedBall x₀ R₁) hball₁Ω (isCompact_closedBall x₀ R₁)).eLpNorm_ne_top
      eLpNormEssSup_le_eLpNorm_top
    filter_upwards [ae_le_eLpNormEssSup (f := f)] with z hz
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal hne]; exact hz
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    { rIn := δ / (4 * (k + 2 : ℝ)), rOut := δ / (2 * (k + 2 : ℝ))
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left hδ (by positivity) (by linarith) }
  have hφ_lim : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
    simpa [φ] using tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)
  let u : ℕ → E → E := fun k ↦ (((B₁ : Set E).indicator f) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] E →L[ℝ] E).flip, volume] (φ k).normed volume)
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_ge1⟩
  have hconv_lim : ∀ {H : Type _} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      {g : E → H} {g_k : ℕ → E → H},
      MemLp g (ENNReal.ofReal p) (volume.restrict (B₁ : Set E)) →
      (∀ k, ∀ᵐ x ∂volume.restrict (ball x₀ R), g_k k x =
        (((B₁ : Set E).indicator g) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] H →L[ℝ] H).flip, volume] (φ k).normed volume) x) →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ g_k k x - g x) (ENNReal.ofReal p)
        (volume.restrict (ball x₀ R))) atTop (𝓝 0) := by
    intro H _ _ _ g g_k hg_B₁ hgk_eq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hφ_lim
        ((memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 hg_B₁))
      (fun _ ↦ bot_le) fun k ↦ ?_
    have hcongr : eLpNorm (fun x ↦ g_k k x - g x) (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) =
        eLpNorm (fun x ↦ (((B₁ : Set E).indicator g) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] H →L[ℝ] H).flip, volume] (φ k).normed volume) x -
          (B₁ : Set E).indicator g x) (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) :=
      eLpNorm_congr_ae ((hgk_eq k).mp ((ae_restrict_mem measurableSet_ball).mono fun x hx hgx ↦ by
        dsimp only; rw [hgx,
          indicator_of_mem (show x ∈ (B₁ : Set E) from ball_subset_ball hR₁_gt.le hx)]))
    exact hcongr.trans_le ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
      (eLpNorm_congr_ae (ae_of_all _ fun x ↦ by simp [B₁, convolution_flip])))
  refine ⟨C, u, ENNReal.toReal_nonneg,
    ae_mono (Measure.restrict_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hR₁_gt.le)) le_rfl) hfC₁,
    fun k ↦ (φ k).hasCompactSupport_normed.contDiff_convolution_right _
      (memLp_one_iff_integrable.1 ((memLp_indicator_iff_restrict
        isOpen_ball.measurableSet.nullMeasurableSet).2
          (hf_B₁.mono_exponent hp_ge1))).locallyIntegrable ((φ k).contDiff_normed (n := 2)),
    fun k x ↦ norm_indicator_convolution_normed_le isOpen_ball.measurableSet ENNReal.toReal_nonneg
      (ae_mono hres_B₁ hfC₁) (φ k) x,
    hconv_lim hf_B₁ (fun _ ↦ ae_of_all _ fun _ ↦ rfl),
    hconv_lim hDf_B₁ fun k ↦ (ae_restrict_mem measurableSet_ball).mono fun x hx ↦
      ((memW1pLoc_hasWeakFDerivOn_weakFDeriv hf).mono hB₁_sub).fderiv_indicator_convolution_normed
        hf_B₁ hDf_B₁ hp_ge1 hp_ge1 (φ k) x fun y hy ↦ by
          change y ∈ ball x₀ R₁
          rw [mem_ball, dist_eq_norm] at hx
          rw [mem_ball, dist_eq_norm]
          rw [mem_closedBall, dist_eq_norm] at hy
          have hφ_lt : (φ k).rOut < δ := by dsimp [φ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
          calc ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub y x x₀
            _ ≤ (φ k).rOut + R := add_le_add hy hx.le
            _ < R₁ := by dsimp [R₁]; linarith⟩

end RadialProfileAndMollifiers

section LebesgueDifferentiationAndAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity)
        (by linarith [le_max_left a b, le_max_right a b]) hp
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

theorem volume_restrict_closedBall_eq_ball (x₀ : E) {R : ℝ} (hR : 0 < R) :
    volume.restrict (closedBall x₀ R) = volume.restrict (ball x₀ R) := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hdiff : closedBall x₀ R \ ball x₀ R = sphere x₀ R := by
      ext x
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, mem_sphere]
      exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [hdiff]
    exact Measure.addHaar_sphere_of_ne_zero volume x₀ hR.ne'
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

theorem isFiniteMeasure_sphere (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict (sphere x₀ ρ)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, TauCeti.euclideanHausdorffMeasure_sphere x₀ hρ]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
    (by simp)

theorem continuous_integrableOn_sphere (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {g : E → ℝ}
    (hg : Continuous g) : IntegrableOn g (sphere x₀ ρ) μHE[finrank ℝ E - 1] := by
  have := isFiniteMeasure_sphere x₀ hρ
  obtain ⟨M, hM⟩ := (isCompact_sphere x₀ ρ).exists_bound_of_continuousOn hg.norm.continuousOn
  exact (memLp_top_of_bound hg.aestronglyMeasurable (max M 0)
    ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy ↦
      (by simpa only [norm_norm] using hM y hy : ‖g y‖ ≤ M).trans
        (le_max_left M 0))).integrable le_top

theorem ae_tendsto_setAverage_rpow_sub {p : ℝ} (hp : 1 ≤ p) {Ω : Opens E}
    {D : E → E →L[ℝ] E}
    (hD : ∀ K ⊆ (Ω : Set E), IsCompact K → MemLp D (ENNReal.ofReal p) (volume.restrict K)) :
    ∀ᵐ x₀ ∂volume.restrict (Ω : Set E),
      Tendsto (fun R : ℝ ↦ ⨍ x in ball x₀ R, ‖D x - D x₀‖ ^ p)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  obtain ⟨L_set, hL_cnt, hL_dense⟩ := TopologicalSpace.exists_countable_dense (E →L[ℝ] E)
  obtain ⟨E_set, hE_cnt, hE_dense⟩ := TopologicalSpace.exists_countable_dense E
  let ℬ : Set (E × ℚ) :=
    {p_eq ∈ E_set ×ˢ univ | 0 < p_eq.2 ∧ closedBall p_eq.1 (p_eq.2 : ℝ) ⊆ (Ω : Set E)}
  have hℬ_cnt : ℬ.Countable := (hE_cnt.prod Set.countable_univ).mono fun _ h ↦ h.1
  have hΩ_cov : (Ω : Set E) ⊆ ⋃ p_eq ∈ ℬ, ball p_eq.1 (p_eq.2 : ℝ) := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (show ((0 : ℚ) : ℝ) < r / 2 by simp [half_pos hr])
    obtain ⟨c, hcE, hcx⟩ := hE_dense.exists_mem_open (isOpen_ball (x := x) (ε := (q : ℝ)))
      ⟨x, mem_ball_self (by exact_mod_cast hq0)⟩
    have hc_dist : dist x c < (q : ℝ) := by simpa [dist_comm] using hcx
    have hcb : closedBall c (q : ℝ) ⊆ (Ω : Set E) := fun y hy ↦ hball (by
      rw [mem_ball]
      have hyc : dist y c ≤ (q : ℝ) := mem_closedBall.1 hy
      have hq_real : (q : ℝ) < r / 2 := hqr
      calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
        _ = dist y c + dist x c := by rw [dist_comm c x]
        _ < r := by linarith)
    exact mem_biUnion (x := (c, q)) ⟨⟨hcE, mem_univ q⟩, ⟨by exact_mod_cast hq0, hcb⟩⟩
      (mem_ball.2 hc_dist)
  refine ae_mono (Measure.restrict_mono hΩ_cov le_rfl) ?_
  have hcov_meas : MeasurableSet (⋃ p_eq ∈ ℬ, ball p_eq.1 (p_eq.2 : ℝ)) :=
    MeasurableSet.biUnion hℬ_cnt fun _ _ ↦ isOpen_ball.measurableSet
  refine (ae_restrict_iff' hcov_meas).2 ?_
  have h_ball : ∀ p_eq ∈ ℬ, ∀ᵐ x₀ ∂volume, x₀ ∈ ball p_eq.1 (p_eq.2 : ℝ) →
      Tendsto (fun R : ℝ ↦ ⨍ x in ball x₀ R, ‖D x - D x₀‖ ^ p)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    intro p_eq hp_eq
    let B : Set E := ball p_eq.1 (p_eq.2 : ℝ)
    have hD_B : MemLp D (ENNReal.ofReal p) (volume.restrict B) :=
      (hD _ hp_eq.2.2 (isCompact_closedBall _ _)).mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl)
    have h_lebesgue : ∀ L ∈ L_set, ∀ᵐ x₀ ∂volume,
        Tendsto (fun R : ℝ ↦ ⨍ x in closedBall x₀ R,
          B.indicator (fun z ↦ ‖D z - L‖ ^ p) x) (nhdsWithin 0 (Ioi 0))
          (𝓝 (B.indicator (fun z ↦ ‖D z - L‖ ^ p) x₀)) := by
      intro L _
      have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [B] using measure_ball_lt_top⟩
      have hint_B : IntegrableOn (fun z ↦ ‖D z - L‖ ^ p) B := by
        have h0 := (hD_B.sub (memLp_const L)).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hp_pos.le] at h0
      have hint_full : Integrable (B.indicator (fun z ↦ ‖D z - L‖ ^ p)) volume :=
        (integrableOn_iff_integrable_of_support_subset support_indicator_subset).1
          (hint_B.congr_fun (fun z hz ↦ (indicator_of_mem hz (fun w ↦ ‖D w - L‖ ^ p)).symm)
            measurableSet_ball)
      filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average
        (μ := volume) hint_full.locallyIntegrable 0] with x₀ hx₀
      exact hx₀ (fun _ : ℝ ↦ x₀) id tendsto_id (Eventually.of_forall fun _ ↦ by simp)
    rw [← ae_ball_iff hL_cnt] at h_lebesgue
    filter_upwards [h_lebesgue] with x₀ hx₀ hx₀B
    obtain ⟨r₀, hr₀, hball_B⟩ := Metric.isOpen_iff.1 isOpen_ball x₀ hx₀B
    have hL_lim : ∀ L ∈ L_set,
        Tendsto (fun R : ℝ ↦ ⨍ x in ball x₀ R, ‖D x - L‖ ^ p)
          (nhdsWithin 0 (Ioi 0)) (𝓝 (‖D x₀ - L‖ ^ p)) := fun L hL ↦ by
      have h1 := hx₀ L hL; rw [indicator_of_mem hx₀B] at h1
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with R hR
      have hcb_B : closedBall x₀ R ⊆ B := (closedBall_subset_closedBall hR.2.le).trans
        ((closedBall_subset_ball (half_lt_self hr₀)).trans hball_B)
      have hvol_eq : volume.real (closedBall x₀ R) = volume.real (ball x₀ R) := by
        simpa [measureReal_def] using
          congrArg (fun μ : Measure E ↦ (μ univ).toReal)
            (volume_restrict_closedBall_eq_ball x₀ hR.1)
      rw [setAverage_eq, setAverage_eq, hvol_eq, volume_restrict_closedBall_eq_ball x₀ hR.1]
      congr 1
      exact setIntegral_congr_fun measurableSet_ball fun x hx ↦
        indicator_of_mem (hcb_B (ball_subset_closedBall hx)) _
    rw [Metric.tendsto_nhds]
    intro η hη
    let δ : ℝ := (η / (4 * (2 : ℝ) ^ p)) ^ (1 / p)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨L, hL_mem, hL_dist⟩ := hL_dense.exists_mem_open
      (isOpen_ball (x := D x₀) (ε := δ)) ⟨D x₀, mem_ball_self hδ⟩
    have hLx₀ : ‖D x₀ - L‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hL_dist
    have hLx₀_pow : ‖D x₀ - L‖ ^ p < η / (4 * (2 : ℝ) ^ p) :=
      (Real.rpow_lt_rpow (norm_nonneg _) hLx₀ hp_pos).trans_eq (by
        dsimp [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne',
          Real.rpow_one])
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀),
      (hL_lim L hL_mem).eventually (gt_mem_nhds hLx₀_pow)] with R hR hR_avg
    have hcb_B : closedBall x₀ R ⊆ B := (closedBall_subset_closedBall hR.2.le).trans
      ((closedBall_subset_ball (half_lt_self hr₀)).trans hball_B)
    have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [B] using measure_ball_lt_top⟩
    have h_int1 : IntegrableOn (fun x ↦ ‖D x - L‖ ^ p) (ball x₀ R) := by
      have h0 : IntegrableOn (fun x ↦ ‖D x - L‖ ^ p) B := by
        have h' := (hD_B.sub (memLp_const L)).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hp_pos.le] at h'
      exact h0.mono_set (ball_subset_closedBall.trans hcb_B)
    have h_int2 : IntegrableOn (fun _ : E ↦ ‖D x₀ - L‖ ^ p) (ball x₀ R) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h_int0 : IntegrableOn (fun x ↦ ‖D x - D x₀‖ ^ p) (ball x₀ R) := by
      have h0 : IntegrableOn (fun x ↦ ‖D x - D x₀‖ ^ p) B := by
        have h' := (hD_B.sub (memLp_const (D x₀))).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hp_pos.le] at h'
      exact h0.mono_set (ball_subset_closedBall.trans hcb_B)
    have h_avg_nonneg : 0 ≤ ⨍ x in ball x₀ R, ‖D x - D x₀‖ ^ p := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    have h_avg_le : ⨍ x in ball x₀ R, ‖D x - D x₀‖ ^ p ≤
        (2 : ℝ) ^ p * ((⨍ x in ball x₀ R, ‖D x - L‖ ^ p) + ‖D x₀ - L‖ ^ p) := by
      have hvol_pos : 0 < volume.real (ball x₀ R) :=
        ENNReal.toReal_pos (measure_ball_pos volume x₀ hR.1).ne' measure_ball_lt_top.ne
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      have hint_le : ∫ x in ball x₀ R, ‖D x - D x₀‖ ^ p ≤
          (2 : ℝ) ^ p * ((∫ x in ball x₀ R, ‖D x - L‖ ^ p) +
            volume.real (ball x₀ R) * ‖D x₀ - L‖ ^ p) := by
        have hreq : (2 : ℝ) ^ p * ((∫ x in ball x₀ R, ‖D x - L‖ ^ p) +
            volume.real (ball x₀ R) * ‖D x₀ - L‖ ^ p) =
            ∫ x in ball x₀ R, (2 : ℝ) ^ p * (‖D x - L‖ ^ p + ‖D x₀ - L‖ ^ p) := by
          rw [integral_const_mul, integral_add h_int1 h_int2, setIntegral_const, smul_eq_mul]
        rw [hreq]
        refine setIntegral_mono_on h_int0 ((h_int1.add h_int2).const_mul _) measurableSet_ball
          fun x _ ↦ ?_
        have htri : ‖D x - D x₀‖ ≤ ‖D x - L‖ + ‖D x₀ - L‖ := by
          calc ‖D x - D x₀‖ = ‖(D x - L) + (L - D x₀)‖ := by abel_nf
            _ ≤ ‖D x - L‖ + ‖L - D x₀‖ := norm_add_le _ _
            _ = ‖D x - L‖ + ‖D x₀ - L‖ := by rw [norm_sub_rev L (D x₀)]
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
          (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
      calc (volume.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, ‖D x - D x₀‖ ^ p
          ≤ (volume.real (ball x₀ R))⁻¹ * ((2 : ℝ) ^ p * ((∫ x in ball x₀ R, ‖D x - L‖ ^ p) +
              volume.real (ball x₀ R) * ‖D x₀ - L‖ ^ p)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hvol_pos.le)
        _ = (2 : ℝ) ^ p * (((volume.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, ‖D x - L‖ ^ p) +
              ‖D x₀ - L‖ ^ p) := by
            field_simp [hvol_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_avg_nonneg]
    calc ⨍ x in ball x₀ R, ‖D x - D x₀‖ ^ p
        ≤ (2 : ℝ) ^ p * ((⨍ x in ball x₀ R, ‖D x - L‖ ^ p) + ‖D x₀ - L‖ ^ p) := h_avg_le
      _ < (2 : ℝ) ^ p * (η / (4 * (2 : ℝ) ^ p) + η / (4 * (2 : ℝ) ^ p)) :=
          mul_lt_mul_of_pos_left (add_lt_add hR_avg hLx₀_pow) (Real.rpow_pos_of_pos zero_lt_two p)
      _ = η / 2 := by field_simp [(Real.rpow_pos_of_pos zero_lt_two p).ne']; ring
      _ < η := half_lt_self hη
  filter_upwards [ae_ball_iff hℬ_cnt |>.2 h_ball] with x₀ hx₀ hx₀_mem
  obtain ⟨p_eq, hp_eq, hx₀B⟩ := mem_iUnion₂.1 hx₀_mem
  exact hx₀ p_eq hp_eq hx₀B

private lemma setIntegral_sphere_const_adjugate_eq_zero (h1 : 1 ≤ finrank ℝ E) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) {u : E → E} (hu : ContDiff ℝ 1 u) (v : E) :
    ∫ y in sphere x₀ ρ, ⟪(fderiv ℝ u y).adjugate v, ρ⁻¹ • (y - x₀)⟫_ℝ
      ∂μHE[finrank ℝ E - 1] = 0 := by
  simpa using Sobolev.setIntegral_sphere_adjugate_eq_ball_det h1 x₀ hρ isOpen_univ (subset_univ _)
    hu.contDiffOn (contDiff_const (c := v))

private lemma mul_toReal_euclideanHausdorffMeasure_sphere (h1 : 1 ≤ finrank ℝ E) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * (μHE[finrank ℝ E - 1] (sphere x₀ ρ)).toReal =
      (finrank ℝ E : ℝ) * volume.real (ball x₀ ρ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hball : volume (ball x₀ ρ) = volume (ball (0 : E) 1) * ENNReal.ofReal ρ ^ finrank ℝ E := by
    rw [Measure.addHaar_ball volume x₀ hρ.le, ENNReal.ofReal_pow hρ.le, mul_comm]
  have henn : ENNReal.ofReal ρ * μHE[finrank ℝ E - 1] (sphere x₀ ρ) =
      (finrank ℝ E : ℝ≥0∞) * volume (ball x₀ ρ) := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere x₀ hρ, hball]
    have hpow : ENNReal.ofReal ρ * ENNReal.ofReal ρ ^ (finrank ℝ E - 1) =
        ENNReal.ofReal ρ ^ finrank ℝ E := by
      conv_rhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    calc ENNReal.ofReal ρ * ((finrank ℝ E : ℝ≥0∞) * volume (ball (0 : E) 1) *
            ENNReal.ofReal ρ ^ (finrank ℝ E - 1))
        = (finrank ℝ E : ℝ≥0∞) * (volume (ball (0 : E) 1) *
            (ENNReal.ofReal ρ * ENNReal.ofReal ρ ^ (finrank ℝ E - 1))) := by ring
      _ = (finrank ℝ E : ℝ≥0∞) * (volume (ball (0 : E) 1) * ENNReal.ofReal ρ ^ finrank ℝ E) := by
            rw [hpow]
  have hreal := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hreal
  simpa [measureReal_def] using hreal

/-- Strictly increasing subsequence selector achieving geometric upper bounds `< 2⁻¹ ^ j`. -/
def monotoneSubseqFrom {g : ℕ → ℝ}
    (hex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, g k < (1 / 2 : ℝ) ^ j) : ℕ → ℕ
  | 0 => (hex 0).choose
  | j + 1 => max (monotoneSubseqFrom hex j + 1) (hex (j + 1)).choose

theorem monotoneSubseqFrom_strictMono {g : ℕ → ℝ}
    (hex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, g k < (1 / 2 : ℝ) ^ j) :
    StrictMono (monotoneSubseqFrom hex) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

theorem monotoneSubseqFrom_bound {g : ℕ → ℝ}
    (hex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, g k < (1 / 2 : ℝ) ^ j) (j : ℕ) :
    g (monotoneSubseqFrom hex j) ≤ (1 / 2 : ℝ) ^ j := by
  cases j with
  | zero => exact (hex 0).choose_spec _ le_rfl |>.le
  | succ j => exact ((hex (j + 1)).choose_spec _ (le_max_right _ _)).le

theorem exists_subseq_ae_tendsto_zero {s : Set ℝ} (_hs : MeasurableSet s)
    {g : ℕ → ℝ → ℝ} (hg_nn : ∀ k ρ, 0 ≤ g k ρ) (hg_int : ∀ k, IntegrableOn (g k) s)
    (hlim : Tendsto (fun k ↦ ∫ ρ in s, g k ρ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ρ ∂volume.restrict s, Tendsto (fun j ↦ g (φ j) ρ) atTop (𝓝 0) := by
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∫ ρ in s, g k ρ < ((1 / 2 : ℝ) ^ j) := fun j ↦
    eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by positivity)))
  refine ⟨monotoneSubseqFrom hex, monotoneSubseqFrom_strictMono hex, ?_⟩
  have htsum_lt : (∑' j : ℕ, ∫⁻ ρ in s, ENNReal.ofReal (g (monotoneSubseqFrom hex j) ρ)) < ⊤ := by
    have hterm : ∀ j, ∫⁻ ρ in s, ENNReal.ofReal (g (monotoneSubseqFrom hex j) ρ) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := fun j ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int (monotoneSubseqFrom hex j))
        (ae_of_all _ fun ρ ↦ hg_nn _ ρ)]
      exact ENNReal.ofReal_le_ofReal (monotoneSubseqFrom_bound hex j)
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  rw [← lintegral_tsum (fun j ↦ ((hg_int (monotoneSubseqFrom hex j)).aemeasurable.ennreal_ofReal))]
    at htsum_lt
  refine (ae_lt_top' (AEMeasurable.tsum fun j ↦
    (hg_int (monotoneSubseqFrom hex j)).aemeasurable.ennreal_ofReal) htsum_lt.ne).mono fun ρ hρ ↦ ?_
  simpa [ENNReal.toReal_ofReal (hg_nn _ ρ)] using (ENNReal.summable_toReal hρ.ne).tendsto_atTop_zero

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_mul_le_of_holder (μ : Measure E) {r r' : ℝ}
    (hconj : Real.HolderConjugate r r') {f g : E → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hfr : Integrable (fun y ↦ f y ^ r) μ) (hgr : Integrable (fun y ↦ g y ^ r') μ)
    (hfg : Integrable (fun y ↦ f y * g y) μ) :
    ∫ y, f y * g y ∂μ ≤ (∫ y, f y ^ r ∂μ) ^ (1 / r) * (∫ y, g y ^ r' ∂μ) ^ (1 / r') := by
  have hr_pos : 0 < r := hconj.pos
  have hr'_pos : 0 < r' := hconj.symm.pos
  have hint_r_nn : 0 ≤ ∫ y, f y ^ r ∂μ := integral_nonneg fun y ↦ Real.rpow_nonneg (hf_nn y) r
  have hint_r'_nn : 0 ≤ ∫ y, g y ^ r' ∂μ := integral_nonneg fun y ↦ Real.rpow_nonneg (hg_nn y) r'
  have hfg_eq : ENNReal.ofReal (∫ y, f y * g y ∂μ) = ∫⁻ y, ENNReal.ofReal (f y * g y) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfg (ae_of_all _ fun y ↦ mul_nonneg (hf_nn y) (hg_nn y))
  rw [← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hint_r_nn _) (Real.rpow_nonneg hint_r'_nn _)),
    hfg_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hint_r_nn _)]
  have hhe := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    hf_m.aemeasurable.ennreal_ofReal hg_m.aemeasurable.ennreal_ofReal
  refine (lintegral_congr fun y ↦ ENNReal.ofReal_mul (hf_nn y)).le.trans
    (hhe.trans (mul_le_mul' ?_ ?_))
  · have h1 : ∫⁻ y, ENNReal.ofReal (f y) ^ r ∂μ = ENNReal.ofReal (∫ y, f y ^ r ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfr
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (hf_nn y) r)]
      exact lintegral_congr fun y ↦ ENNReal.ofReal_rpow_of_nonneg (hf_nn y) hr_pos.le
    rw [h1, ENNReal.ofReal_rpow_of_nonneg hint_r_nn (by positivity)]
  · have h2 : ∫⁻ y, ENNReal.ofReal (g y) ^ r' ∂μ = ENNReal.ofReal (∫ y, g y ^ r' ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgr
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (hg_nn y) r')]
      exact lintegral_congr fun y ↦ ENNReal.ofReal_rpow_of_nonneg (hg_nn y) hr'_pos.le
    rw [h2, ENNReal.ofReal_rpow_of_nonneg hint_r'_nn (by positivity)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_rpow_le_of_lt (μ : Measure E) [IsFiniteMeasure μ] {p α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < p) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_int_p : Integrable (fun y ↦ g y ^ p) μ)
    (hg_nn : ∀ y, 0 ≤ g y) :
    Integrable (fun y ↦ g y ^ α) μ ∧
    ∫ y, g y ^ α ∂μ ≤ (μ univ).toReal ^ (1 - α / p) * ((∫ y, g y ^ p ∂μ) ^ (1 / p)) ^ α := by
  have hp_pos : 0 < p := hα_pos.trans hα_lt
  let r : ℝ := p / α
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div hα_pos]; exact hα_lt
  let r' : ℝ := r / (r - 1)
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div (by linarith)]; linarith
  have hconj : Real.HolderConjugate r r' := by
    rw [Real.holderConjugate_iff]; refine ⟨hr1, ?_⟩
    dsimp [r']; field_simp [show r - 1 ≠ 0 by linarith]; ring
  have hpow_eq : ∀ y, (g y ^ α) ^ r = g y ^ p := fun y ↦ by
    rw [← Real.rpow_mul (hg_nn y), show α * r = p by dsimp [r]; exact mul_div_cancel₀ p hα_pos.ne']
  have hint_α : Integrable (fun y ↦ g y ^ α) μ := by
    refine (hg_int_p.add (integrable_const (1 : ℝ))).mono'
      (hg_meas.aemeasurable.pow_const α).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn y) α)]
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
      (Real.rpow_nonneg (hg_nn y) p) zero_le_one hconj.inv_add_inv_eq_one
    rw [← hpow_eq y, ← Real.rpow_mul (Real.rpow_nonneg (hg_nn y) α),
      mul_inv_cancel₀ (zero_lt_one.trans hr1).ne', Real.rpow_one, Real.one_rpow, mul_one] at hgm
    have hgm' : g y ^ α ≤ r⁻¹ * g y ^ p + r'⁻¹ * 1 := by rwa [hpow_eq y] at hgm
    exact hgm'.trans (add_le_add
      (mul_le_of_le_one_left (Real.rpow_nonneg (hg_nn y) p) (inv_le_one_of_one_le₀ hr1.le))
      (mul_le_of_le_one_left zero_le_one (inv_le_one_of_one_le₀ hr'1.le)))
  refine ⟨hint_α, ?_⟩
  have hh := integral_mul_le_of_holder μ hconj
    (fun y ↦ Real.rpow_nonneg (hg_nn y) α) (fun _ ↦ zero_le_one)
    (hg_meas.aemeasurable.pow_const α).aestronglyMeasurable aestronglyMeasurable_const
    (by simpa [hpow_eq] using hg_int_p) (by simp)
    (by simpa using hint_α)
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hpow_eq, measureReal_def] at hh
  refine hh.trans_eq ?_
  have hint_nn : 0 ≤ ∫ y, g y ^ p ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (hg_nn _) p
  rw [← Real.rpow_mul hint_nn, mul_comm,
    show 1 / r' = 1 - α / p by
      dsimp [r', r]; field_simp [hα_pos.ne', hp_pos.ne', show p - α ≠ 0 by linarith],
    show 1 / r = (1 / p) * α by dsimp [r]; field_simp [hα_pos.ne', hp_pos.ne']]

theorem sphere_step_bound_of_contDiff (hdim : 2 ≤ finrank ℝ E) {p : ℝ}
    (hp : (finrank ℝ E : ℝ) - 1 < p) (x₀ : E) {ρ R C_M C_0 ε : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < R) (hC0_pos : 0 < C_0) (hε_nn : 0 ≤ ε) (hε_le1 : ε ≤ 1)
    (hmorrey : ∀ (x₀' : E) (r : ℝ), 0 < r → ∀ (w : E → E), ContDiff ℝ 1 w →
      ∀ x ∈ sphere x₀' r, ∀ y ∈ sphere x₀' r,
        ‖w x - w y‖ ≤ C_M * r ^ (1 - ((finrank ℝ E : ℝ) - 1) / p) *
          (∫ z in sphere x₀' r, ‖fderiv ℝ w z‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p))
    (hCM_pos : 0 < C_M) (L₀ : E →L[ℝ] E) {u : E → E} (hu : ContDiff ℝ 2 u)
    (hSu_le : (∫ z in sphere x₀ ρ, ‖fderiv ℝ u z - L₀‖ ^ p ∂μHE[finrank ℝ E - 1]) ^ (1 / p) ≤
      C_0 ^ (1 / p) * R ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / p) * ε) :
    let n := finrank ℝ E
    let volUnit := volume.real (ball (0 : E) 1)
    let K_osc := C_M * C_0 ^ (1 / p) + ‖L₀‖
    let K_adj := (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) *
      (((n : ℝ) * volUnit) ^ (1 - ((n - 1 : ℕ) : ℝ) / p) * C_0 ^ (((n - 1 : ℕ) : ℝ) / p) +
        (2 * ‖L₀‖) ^ (n - 2) * ((n : ℝ) * volUnit) ^ (1 - (1 : ℝ) / p) * C_0 ^ ((1 : ℝ) / p))
    let C_err := ‖L₀.adjugate‖ * C_M * C_0 ^ (1 / p) * ((n : ℝ) * volUnit) + K_adj * K_osc
    |(∫ y in sphere x₀ ρ, ⟪(fderiv ℝ u y).adjugate (u y), ρ⁻¹ • (y - x₀)⟫_ℝ
        ∂μHE[n - 1]) - L₀.det * ((n : ℝ) * volume.real (ball x₀ ρ))| ≤
      C_err * R ^ n * (ε + ε ^ (n - 1)) := by
  intro n volUnit K_osc K_adj C_err
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have h1 : 1 ≤ n := by omega
  have hR : 0 < R := hρ_pos.trans hρ_lt
  have hpow_n : R ^ n = R * R ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  have hn2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hdim
  have hp_pos : 0 < p := by linarith
  have hω_pos : 0 < volUnit :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hsph_meas_le : (μHE[n - 1] (sphere x₀ ρ)).toReal ≤ (n : ℝ) * volUnit * R ^ (n - 1) := by
    have h0 := mul_toReal_euclideanHausdorffMeasure_sphere h1 x₀ hρ_pos
    have hvol_ρ : volume.real (ball x₀ ρ) = volUnit * ρ ^ n := by
      have h1' := congrArg ENNReal.toReal (Measure.addHaar_ball volume x₀ hρ_pos.le)
      rwa [← measureReal_def, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le _), mul_comm] at h1'
    rw [hvol_ρ, show ρ ^ n = ρ * ρ ^ (n - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']] at h0
    rw [mul_left_cancel₀ hρ_pos.ne' (by linarith :
      ρ * (μHE[n - 1] (sphere x₀ ρ)).toReal = ρ * ((n : ℝ) * volUnit * ρ ^ (n - 1)))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_lt.le _) (by positivity)
  have := isFiniteMeasure_sphere x₀ hρ_pos
  let z_ρ : E := (NormedSpace.sphere_nonempty (x := x₀).2 hρ_pos.le).some
  have hz_ρ : z_ρ ∈ sphere x₀ ρ := (NormedSpace.sphere_nonempty (x := x₀).2 hρ_pos.le).some_mem
  let c_u : E := u z_ρ - L₀ (z_ρ - x₀)
  let T1 : E → ℝ := fun y ↦ ⟪L₀.adjugate (L₀ (y - x₀)), ρ⁻¹ • (y - x₀)⟫_ℝ
  let T2 : E → ℝ := fun y ↦
    ⟪L₀.adjugate ((u y - L₀ y) - (u z_ρ - L₀ z_ρ)), ρ⁻¹ • (y - x₀)⟫_ℝ
  let T3 : E → ℝ := fun y ↦
    ⟪((fderiv ℝ u y).adjugate - L₀.adjugate) (u y - c_u), ρ⁻¹ • (y - x₀)⟫_ℝ
  have hT1_val : ∫ y in sphere x₀ ρ, T1 y ∂μHE[n - 1] =
      L₀.det * ((n : ℝ) * volume.real (ball x₀ ρ)) := by
    have hpt : EqOn T1 (fun _ : E ↦ L₀.det * ρ) (sphere x₀ ρ) := fun y hy ↦ by
      dsimp only [T1]
      have hadj := congrArg (fun T : E →L[ℝ] E ↦ T (y - x₀))
        (ContinuousLinearMap.adjugate_comp_self L₀)
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hadj
      rw [hadj, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_iff_norm.1 hy]
      field_simp [hρ_pos.ne']
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt, setIntegral_const, smul_eq_mul,
      measureReal_def, mul_comm, mul_assoc L₀.det ρ,
      mul_toReal_euclideanHausdorffMeasure_sphere h1 x₀ hρ_pos]
  have hadj_u_cont : Continuous fun y : E ↦ (fderiv ℝ u y).adjugate :=
    (ContinuousLinearMap.contDiff_adjugate (k := 0)).continuous.comp
      (hu.continuous_fderiv (by norm_num))
  have hrad_cont : Continuous fun y : E ↦ ρ⁻¹ • (y - x₀) :=
    continuous_const.smul (continuous_id.sub continuous_const)
  have hT1_int : IntegrableOn T1 (sphere x₀ ρ) μHE[n - 1] :=
    continuous_integrableOn_sphere x₀ hρ_pos
      ((L₀.adjugate.continuous.comp
        (L₀.continuous.comp (continuous_id.sub continuous_const))).inner hrad_cont)
  have hT2_int : IntegrableOn T2 (sphere x₀ ρ) μHE[n - 1] :=
    continuous_integrableOn_sphere x₀ hρ_pos ((L₀.adjugate.continuous.comp
      ((hu.continuous.sub L₀.continuous).sub (continuous_const (y := u z_ρ - L₀ z_ρ)))).inner
      hrad_cont)
  have hT3_int : IntegrableOn T3 (sphere x₀ ρ) μHE[n - 1] :=
    continuous_integrableOn_sphere x₀ hρ_pos
      (((hadj_u_cont.sub (continuous_const (y := L₀.adjugate))).clm_apply
        (hu.continuous.sub (continuous_const (y := c_u)))).inner hrad_cont)
  have hc1_int : IntegrableOn (fun y : E ↦ ⟪(fderiv ℝ u y).adjugate c_u, ρ⁻¹ • (y - x₀)⟫_ℝ)
      (sphere x₀ ρ) μHE[n - 1] :=
    continuous_integrableOn_sphere x₀ hρ_pos
      ((hadj_u_cont.clm_apply (continuous_const (y := c_u))).inner hrad_cont)
  have hint_eq : (∫ y in sphere x₀ ρ, ⟪(fderiv ℝ u y).adjugate (u y), ρ⁻¹ • (y - x₀)⟫_ℝ
      ∂μHE[n - 1]) - L₀.det * ((n : ℝ) * volume.real (ball x₀ ρ)) =
      (∫ y in sphere x₀ ρ, T2 y ∂μHE[n - 1]) + ∫ y in sphere x₀ ρ, T3 y ∂μHE[n - 1] := by
    have hdecomp : EqOn (fun y ↦ ⟪(fderiv ℝ u y).adjugate (u y), ρ⁻¹ • (y - x₀)⟫_ℝ)
        (fun y ↦ ((T1 y + T2 y) + T3 y) +
          ⟪(fderiv ℝ u y).adjugate c_u, ρ⁻¹ • (y - x₀)⟫_ℝ) (sphere x₀ ρ) := fun y _ ↦ by
      dsimp only [T1, T2, T3, c_u]
      have hvec : (fderiv ℝ u y).adjugate (u y) =
          L₀.adjugate (L₀ (y - x₀)) + L₀.adjugate ((u y - L₀ y) - (u z_ρ - L₀ z_ρ)) +
          ((fderiv ℝ u y).adjugate - L₀.adjugate) (u y - (u z_ρ - L₀ (z_ρ - x₀))) +
          (fderiv ℝ u y).adjugate (u z_ρ - L₀ (z_ρ - x₀)) := by
        simp only [ContinuousLinearMap.map_sub, FunLike.coe_sub, Pi.sub_apply]; module
      rw [hvec, inner_add_left, inner_add_left, inner_add_left]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hdecomp]
    have hadd1 : ∫ x in sphere x₀ ρ, (T1 x + T2 x + T3 x) +
        ⟪(fderiv ℝ u x).adjugate c_u, ρ⁻¹ • (x - x₀)⟫_ℝ ∂μHE[n - 1] =
        (∫ x in sphere x₀ ρ, (T1 x + T2 x + T3 x) ∂μHE[n - 1]) +
          ∫ x in sphere x₀ ρ, ⟪(fderiv ℝ u x).adjugate c_u, ρ⁻¹ • (x - x₀)⟫_ℝ ∂μHE[n - 1] :=
      integral_add ((hT1_int.add hT2_int).add hT3_int) hc1_int
    have hadd2 : ∫ x in sphere x₀ ρ, (T1 x + T2 x + T3 x) ∂μHE[n - 1] =
        (∫ x in sphere x₀ ρ, (T1 x + T2 x) ∂μHE[n - 1]) + ∫ x in sphere x₀ ρ, T3 x ∂μHE[n - 1] :=
      integral_add (hT1_int.add hT2_int) hT3_int
    have hadd3 : ∫ x in sphere x₀ ρ, (T1 x + T2 x) ∂μHE[n - 1] =
        (∫ x in sphere x₀ ρ, T1 x ∂μHE[n - 1]) + ∫ x in sphere x₀ ρ, T2 x ∂μHE[n - 1] :=
      integral_add hT1_int hT2_int
    rw [hadd1, hadd2, hadd3, hT1_val,
      setIntegral_sphere_const_adjugate_eq_zero h1 x₀ hρ_pos (hu.of_le (by simp)) c_u]
    ring
  rw [hint_eq]
  let S_u : ℝ := (∫ z in sphere x₀ ρ, ‖fderiv ℝ u z - L₀‖ ^ p ∂μHE[n - 1]) ^ (1 / p)
  have hSu_nn : 0 ≤ S_u := Real.rpow_nonneg
    (setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    _
  have hosc_pt : ∀ y ∈ sphere x₀ ρ,
      ‖(u y - L₀ y) - (u z_ρ - L₀ z_ρ)‖ ≤ C_M * R * C_0 ^ (1 / p) * ε := fun y hy ↦ by
    have hfd_w : ∀ z : E, fderiv ℝ (fun w : E ↦ u w - L₀ w) z = fderiv ℝ u z - L₀ := fun z ↦
      (((hu.differentiable (by norm_num) z).hasFDerivAt).sub L₀.hasFDerivAt).fderiv
    have hm := hmorrey x₀ ρ hρ_pos (fun z ↦ u z - L₀ z)
      ((hu.of_le (by simp)).sub L₀.contDiff) y hy z_ρ hz_ρ
    simp_rw [hfd_w] at hm
    have hpow_le : ρ ^ (1 - ((n : ℝ) - 1) / p) ≤ R ^ (1 - ((n : ℝ) - 1) / p) :=
      Real.rpow_le_rpow hρ_pos.le hρ_lt.le (sub_nonneg.2 ((div_le_one hp_pos).2 hp.le))
    have hexp_eq : 1 - ((n : ℝ) - 1) / p + ((n - 1 : ℕ) : ℝ) / p = 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]; ring
    calc ‖(u y - L₀ y) - (u z_ρ - L₀ z_ρ)‖ ≤ C_M * ρ ^ (1 - ((n : ℝ) - 1) / p) * S_u := hm
      _ ≤ C_M * R ^ (1 - ((n : ℝ) - 1) / p) *
            (C_0 ^ (1 / p) * R ^ (((n - 1 : ℕ) : ℝ) / p) * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hCM_pos.le) hSu_le hSu_nn (by positivity)
      _ = C_M * C_0 ^ (1 / p) *
            (R ^ (1 - ((n : ℝ) - 1) / p) * R ^ (((n - 1 : ℕ) : ℝ) / p)) * ε := by ring
      _ = C_M * R * C_0 ^ (1 / p) * ε := by rw [← Real.rpow_add hR, hexp_eq, Real.rpow_one]; ring
  have hunit_norm : ∀ y ∈ sphere x₀ ρ, ‖ρ⁻¹ • (y - x₀)‖ = 1 := fun y hy ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), mem_sphere_iff_norm.1 hy,
      inv_mul_cancel₀ hρ_pos.ne']
  have hT2_bd : |∫ y in sphere x₀ ρ, T2 y ∂μHE[n - 1]| ≤
      ‖L₀.adjugate‖ * C_M * C_0 ^ (1 / p) * ((n : ℝ) * volUnit) * R ^ n * ε := by
    calc |∫ y in sphere x₀ ρ, T2 y ∂μHE[n - 1]|
        ≤ ∫ y in sphere x₀ ρ, ‖L₀.adjugate‖ * (C_M * R * C_0 ^ (1 / p) * ε) ∂μHE[n - 1] :=
          (norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on hT2_int.norm
              (continuous_integrableOn_sphere x₀ hρ_pos continuous_const)
              isClosed_sphere.measurableSet fun y hy ↦ by
                dsimp only [T2, Real.norm_eq_abs]
                refine (abs_real_inner_le_norm _ _).trans ?_
                rw [hunit_norm y hy, mul_one]
                exact (L₀.adjugate.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (hosc_pt y hy) (norm_nonneg _)))
      _ ≤ ‖L₀.adjugate‖ * (C_M * R * C_0 ^ (1 / p) * ε) * ((n : ℝ) * volUnit * R ^ (n - 1)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
          exact mul_le_mul_of_nonneg_left hsph_meas_le (by positivity)
      _ = ‖L₀.adjugate‖ * C_M * C_0 ^ (1 / p) * ((n : ℝ) * volUnit) * R ^ n * ε := by
          rw [hpow_n]; ring
  have huc_bd : ∀ y ∈ sphere x₀ ρ, ‖u y - c_u‖ ≤ K_osc * R := fun y hy ↦ by
    have hsplit : u y - c_u = ((u y - L₀ y) - (u z_ρ - L₀ z_ρ)) + L₀ (y - x₀) := by
      dsimp only [c_u]; simp only [map_sub]; abel
    calc ‖u y - c_u‖ ≤ ‖(u y - L₀ y) - (u z_ρ - L₀ z_ρ)‖ + ‖L₀ (y - x₀)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ C_M * R * C_0 ^ (1 / p) * 1 + ‖L₀‖ * R :=
          add_le_add ((hosc_pt y hy).trans (mul_le_mul_of_nonneg_left hε_le1 (by positivity)))
            ((L₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((mem_sphere_iff_norm.1 hy).trans_le hρ_lt.le) (norm_nonneg _)))
      _ = K_osc * R := by dsimp [K_osc]; ring
  let q : ℝ := (n - 1 : ℕ)
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < n - 1)
  have hq_lt_p : q < p := by dsimp [q]; rw [Nat.cast_sub h1, Nat.cast_one]; exact hp
  have hp1 : 1 < p := by
    have h1q : (1 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (by omega : 1 ≤ n - 1)
    linarith
  have hcont_diff_norm : Continuous fun y : E ↦ ‖fderiv ℝ u y - L₀‖ :=
    ((hu.continuous_fderiv (by norm_num)).sub continuous_const).norm
  have hint_p_diff := continuous_integrableOn_sphere x₀ hρ_pos
    (hcont_diff_norm.rpow_const fun _ ↦ Or.inr hp_pos.le)
  have h_sph_pow : ∀ {α : ℝ}, 0 < α → α < p →
      ∫ y in sphere x₀ ρ, ‖fderiv ℝ u y - L₀‖ ^ α ∂μHE[n - 1] ≤
        ((n : ℝ) * volUnit) ^ (1 - α / p) * C_0 ^ (α / p) * R ^ (n - 1) * ε ^ α := by
    intro α hα_pos hα_lt
    have h1' := (integral_rpow_le_of_lt (μHE[n - 1].restrict (sphere x₀ ρ)) hα_pos hα_lt
      hcont_diff_norm.aestronglyMeasurable hint_p_diff (fun _ ↦ norm_nonneg _)).2
    rw [Measure.restrict_apply_univ] at h1'
    have hSu_α : S_u ^ α ≤ C_0 ^ (α / p) * R ^ (q * (α / p)) * ε ^ α :=
      (Real.rpow_le_rpow hSu_nn hSu_le hα_pos.le).trans_eq (by
        rw [Real.mul_rpow (by positivity) hε_nn, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hC0_pos.le, ← Real.rpow_mul hR.le]; dsimp [q, n]; ring_nf)
    have hμ_α : (μHE[n - 1] (sphere x₀ ρ)).toReal ^ (1 - α / p) ≤
        ((n : ℝ) * volUnit) ^ (1 - α / p) * R ^ (q * (1 - α / p)) :=
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hsph_meas_le
        (sub_nonneg.2 ((div_le_one hp_pos).2 hα_lt.le))).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast R,
            ← Real.rpow_mul hR.le])
    calc ∫ y in sphere x₀ ρ, ‖fderiv ℝ u y - L₀‖ ^ α ∂μHE[n - 1]
        ≤ (μHE[n - 1] (sphere x₀ ρ)).toReal ^ (1 - α / p) * S_u ^ α := h1'
      _ ≤ (((n : ℝ) * volUnit) ^ (1 - α / p) * R ^ (q * (1 - α / p))) *
            (C_0 ^ (α / p) * R ^ (q * (α / p)) * ε ^ α) :=
          mul_le_mul hμ_α hSu_α (Real.rpow_nonneg hSu_nn _) (by positivity)
      _ = ((n : ℝ) * volUnit) ^ (1 - α / p) * C_0 ^ (α / p) * R ^ (n - 1) * ε ^ α := by
          rw [show ((n : ℝ) * volUnit) ^ (1 - α / p) * R ^ (q * (1 - α / p)) *
              (C_0 ^ (α / p) * R ^ (q * (α / p)) * ε ^ α) = ((n : ℝ) * volUnit) ^ (1 - α / p) *
              C_0 ^ (α / p) * (R ^ (q * (1 - α / p)) * R ^ (q * (α / p))) * ε ^ α by ring,
            ← Real.rpow_add hR, show q * (1 - α / p) + q * (α / p) = q by ring,
            Real.rpow_natCast]
  have h_adj_sph : ∫ y in sphere x₀ ρ, ‖(fderiv ℝ u y).adjugate - L₀.adjugate‖ ∂μHE[n - 1] ≤
      K_adj * R ^ (n - 1) * (ε + ε ^ (n - 1)) := by
    let M_d : ℝ := (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)
    have hpt_adj : ∀ y : E, ‖(fderiv ℝ u y).adjugate - L₀.adjugate‖ ≤
        M_d * (‖fderiv ℝ u y - L₀‖ ^ (n - 1) + (2 * ‖L₀‖) ^ (n - 2) * ‖fderiv ℝ u y - L₀‖) :=
      fun y ↦ by
        have hpow_le : (‖fderiv ℝ u y‖ + ‖L₀‖) ^ (n - 2) ≤
            (2 : ℝ) ^ (n - 2) * (‖fderiv ℝ u y - L₀‖ ^ (n - 2) + (2 * ‖L₀‖) ^ (n - 2)) :=
          (pow_le_pow_left₀ (b := ‖fderiv ℝ u y - L₀‖ + 2 * ‖L₀‖) (by positivity)
            (by linarith [norm_sub_norm_le (fderiv ℝ u y) L₀]) _).trans (by
              simpa [Real.rpow_natCast] using rpow_add_le_two_rpow_mul
                (norm_nonneg (fderiv ℝ u y - L₀)) (by positivity : 0 ≤ 2 * ‖L₀‖)
                (Nat.cast_nonneg (n - 2)))
        calc ‖(fderiv ℝ u y).adjugate - L₀.adjugate‖
            ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (‖fderiv ℝ u y‖ + ‖L₀‖) ^ (n - 2) *
                ‖fderiv ℝ u y - L₀‖ := ContinuousLinearMap.opNorm_adjugate_sub_le _ _
          _ ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
                ((2 : ℝ) ^ (n - 2) * (‖fderiv ℝ u y - L₀‖ ^ (n - 2) + (2 * ‖L₀‖) ^ (n - 2))) *
                ‖fderiv ℝ u y - L₀‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _)
          _ = M_d * (‖fderiv ℝ u y - L₀‖ ^ (n - 1) +
                (2 * ‖L₀‖) ^ (n - 2) * ‖fderiv ℝ u y - L₀‖) := by
              dsimp [M_d]
              rw [show ‖fderiv ℝ u y - L₀‖ ^ (n - 1) =
                ‖fderiv ℝ u y - L₀‖ ^ (n - 2) * ‖fderiv ℝ u y - L₀‖ by
                rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]]; ring
    have hint_q := continuous_integrableOn_sphere x₀ hρ_pos (hcont_diff_norm.pow (n - 1))
    have hint_1 := continuous_integrableOn_sphere x₀ hρ_pos hcont_diff_norm
    have h1_int := setIntegral_mono_on
      (continuous_integrableOn_sphere x₀ hρ_pos (hadj_u_cont.sub continuous_const).norm)
      ((hint_q.add (hint_1.const_mul _)).const_mul M_d) isClosed_sphere.measurableSet
      fun y _ ↦ hpt_adj y
    dsimp only [Pi.add_apply] at h1_int
    rw [integral_const_mul, integral_add hint_q (hint_1.const_mul _), integral_const_mul] at h1_int
    have hq_b := h_sph_pow hq_pos hq_lt_p
    have h1_b := h_sph_pow zero_lt_one hp1
    dsimp only [q] at hq_b; simp only [Real.rpow_natCast] at hq_b; simp only [Real.rpow_one] at h1_b
    have he1 : ε ^ (n - 1) ≤ ε + ε ^ (n - 1) := by linarith
    have he2 : ε ≤ ε + ε ^ (n - 1) := by linarith [pow_nonneg hε_nn (n - 1)]
    refine h1_int.trans ?_
    calc M_d * ((∫ y in sphere x₀ ρ, ‖fderiv ℝ u y - L₀‖ ^ (n - 1) ∂μHE[n - 1]) +
          (2 * ‖L₀‖) ^ (n - 2) * ∫ y in sphere x₀ ρ, ‖fderiv ℝ u y - L₀‖ ∂μHE[n - 1])
        ≤ M_d * (((n : ℝ) * volUnit) ^ (1 - q / p) * C_0 ^ (q / p) * R ^ (n - 1) *
              (ε + ε ^ (n - 1)) +
            (2 * ‖L₀‖) ^ (n - 2) *
              (((n : ℝ) * volUnit) ^ (1 - 1 / p) * C_0 ^ (1 / p) * R ^ (n - 1) *
                (ε + ε ^ (n - 1)))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (hq_b.trans (mul_le_mul_of_nonneg_left he1 (by positivity)))
            (mul_le_mul_of_nonneg_left
              (h1_b.trans (mul_le_mul_of_nonneg_left he2 (by positivity))) (by positivity)))
            (by positivity)
      _ = K_adj * R ^ (n - 1) * (ε + ε ^ (n - 1)) := by dsimp [K_adj, M_d, q]; ring
  have hT3_bd : |∫ y in sphere x₀ ρ, T3 y ∂μHE[n - 1]| ≤
      K_adj * K_osc * R ^ n * (ε + ε ^ (n - 1)) := by
    calc |∫ y in sphere x₀ ρ, T3 y ∂μHE[n - 1]|
        ≤ ∫ y in sphere x₀ ρ, ‖(fderiv ℝ u y).adjugate - L₀.adjugate‖ * (K_osc * R)
            ∂μHE[n - 1] :=
          (norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on hT3_int.norm
              (continuous_integrableOn_sphere x₀ hρ_pos
                ((hadj_u_cont.sub continuous_const).norm.mul continuous_const))
              isClosed_sphere.measurableSet fun y hy ↦ by
                dsimp only [T3, Real.norm_eq_abs]
                refine (abs_real_inner_le_norm _ _).trans ?_
                rw [hunit_norm y hy, mul_one]
                exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_left (huc_bd y hy) (norm_nonneg _)))
      _ ≤ (K_adj * R ^ (n - 1) * (ε + ε ^ (n - 1))) * (K_osc * R) := by
          rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right h_adj_sph (by positivity)
      _ = K_adj * K_osc * R ^ n * (ε + ε ^ (n - 1)) := by rw [hpow_n]; ring
  calc |(∫ y in sphere x₀ ρ, T2 y ∂μHE[n - 1]) + ∫ y in sphere x₀ ρ, T3 y ∂μHE[n - 1]|
      ≤ |∫ y in sphere x₀ ρ, T2 y ∂μHE[n - 1]| + |∫ y in sphere x₀ ρ, T3 y ∂μHE[n - 1]| :=
        abs_add_le _ _
    _ ≤ ‖L₀.adjugate‖ * C_M * C_0 ^ (1 / p) * ((n : ℝ) * volUnit) * R ^ n * ε +
          K_adj * K_osc * R ^ n * (ε + ε ^ (n - 1)) := add_le_add hT2_bd hT3_bd
    _ ≤ C_err * R ^ n * (ε + ε ^ (n - 1)) := by
        have : ε ≤ ε + ε ^ (n - 1) := le_add_of_nonneg_right (pow_nonneg hε_nn _)
        dsimp [C_err]
        nlinarith [show 0 ≤ ‖L₀.adjugate‖ * C_M * C_0 ^ (1 / p) * ((n : ℝ) * volUnit) * R ^ n by
          positivity]

end LebesgueDifferentiationAndAsymptotic

end Papers.arxiv_2605_01535
