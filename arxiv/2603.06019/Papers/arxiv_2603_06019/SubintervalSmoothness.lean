module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Papers.arxiv_2603_06019.WeakStarLimit

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothness of the Limiting Measure and Eigenfunctions on `I_0` and `interior I_1`

Formalization of `Lemma cst` (`\label{cst}`, lines 818–835) and `Lemma smty` (`\label{smty}`,
lines 840–879) of `arXiv:2603.06019v1`: on open subintervals where `y^2 + z^2 < 1`, the limiting
measure `\mu` vanishes and `y, z` are `C^\infty` linear Sturm–Liouville solutions; on open
subintervals where `y^2 + z^2 = 1`, `\mu` has `C^\infty` nonpositive density
`q(t) = a^2 + b^2 - 2\eta + 2(\eta - \xi) y(t)^2` and `y` solves the cubic nonlinear
Schrödinger equation `y'' + (\xi + a^2 + b^2 - 2\eta) y + 2(\eta - \xi) y^3 = 0`.

## Main declarations

* `Papers.arxiv_2603_06019.limitingEigenpair_measure_Ioo_eq_zero_of_lt_one`
* `Papers.arxiv_2603_06019.limitingEigenpair_smooth_ode_on_Ioo_lt_one`
* `Papers.arxiv_2603_06019.limitingEigenpair_smooth_nls_on_Ioo_eq_one`

## Source correspondence

* `sum-max-v1.tex`: `Lemma cst` (`\label{cst}`, lines 818–835) and
  `Lemma smty` (`\label{smty}`, lines 840–879).

## Formalization notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2603_06019

public section

noncomputable section

/-! ### 1. Regularity Bootstrap, Jordan Decomposition & Bump Helpers -/

/-- The positive part of a nonpositive Radon signed measure on `[0, 1]` vanishes. -/
theorem posPart_eq_zero_of_nonpos {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)} (hμ : μ ≤ 0) :
    μ.toSignedMeasure.toJordanDecomposition.posPart = 0 := by
  have hneg := RadonSignedMeasure.negPart_eq_zero_of_nonneg (neg_nonneg.mpr hμ)
  rwa [RadonSignedMeasure.toSignedMeasure_neg, SignedMeasure.toJordanDecomposition_neg] at hneg

/-- Evaluating a nonpositive Radon signed measure on a measurable set equals the negated real
measure of its Jordan negative part. -/
theorem radonMeasure_nonpos_eq_neg_negPart {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)}
    (hμ : μ ≤ 0) {E : Set (Icc (0 : ℝ) 1)} (hE : MeasurableSet E) :
    μ E = -μ.toSignedMeasure.toJordanDecomposition.negPart.real E := by
  rw [← RadonSignedMeasure.coe_toSignedMeasure,
    μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hE, posPart_eq_zero_of_nonpos hμ]
  simp [measureReal_def]

/-- For a nonpositive Radon signed measure `μ`, the measure differential equation integral of `f`
over `S` equals the negated Lebesgue integral of `f` against the Jordan negative part of `μ`. -/
theorem mdeIntegral_eq_neg_integral_negPart {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)}
    (hμ : μ ≤ 0) (f : ℝ → ℝ) (S : Set ℝ) :
    ODE.mdeIntegral μ f S =
      -∫ x in {x : Icc (0 : ℝ) 1 | x.1 ∈ S}, f x.1
        ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by
  rw [ODE.mdeIntegral_def, posPart_eq_zero_of_nonpos hμ]; simp

private lemma contDiffOn_infty_of_hasDerivAt_second {s : Set ℝ} (hs : IsOpen s)
    {f dy F : ℝ → ℝ} (hdy : ∀ t ∈ s, HasDerivAt f (dy t) t)
    (hF : ∀ t ∈ s, HasDerivAt dy (F t) t)
    (hstep : ∀ n : ℕ, ContDiffOn ℝ n f s → ContDiffOn ℝ n F s) :
    ContDiffOn ℝ ∞ f s := by
  have hall : ∀ n : ℕ, ∀ t ∈ s, ContDiffAt ℝ n f t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      exact contDiffAt_zero.mpr
        ⟨s, hs.mem_nhds ht, fun r hr ↦ (hdy r hr).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      have hf_on : ContDiffOn ℝ n f s := fun t ht ↦ (ih t ht).contDiffWithinAt
      have hF_on : ContDiffOn ℝ n F s := hstep n hf_on
      have hdy_on : ContDiffOn ℝ (n + 1) dy s := by
        rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
        refine ⟨fun t ht ↦ (hF t ht).differentiableAt.differentiableWithinAt,
          fun h ↦ by simp at h, hF_on.congr fun t ht ↦ (hF t ht).deriv⟩
      have hf_succ : ContDiffOn ℝ (n + 2) f s := by
        rw [show (n + 2 : WithTop ℕ∞) = (n + 1 : WithTop ℕ∞) + 1 by rfl,
          contDiffOn_succ_iff_deriv_of_isOpen hs]
        refine ⟨fun t ht ↦ (hdy t ht).differentiableAt.differentiableWithinAt,
          fun h ↦ by simp at h, hdy_on.congr fun t ht ↦ (hdy t ht).deriv⟩
      intro t ht
      exact (hf_succ.of_le (by norm_cast; omega) t ht).contDiffAt (hs.mem_nhds ht)
  exact contDiffOn_infty.mpr fun n t ht ↦ (hall n t ht).contDiffWithinAt

/-- Trapezoidal bump function supported on `(a, d)` and equal to `1` on `[b, c]`. -/
def trapBump (a b c d t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / (b - a)) ((d - t) / (d - c))))

/-- Unfolding identity for the trapezoidal bump function `trapBump`. -/
theorem trapBump_def (a b c d t : ℝ) :
    trapBump a b c d t = max 0 (min 1 (min ((t - a) / (b - a)) ((d - t) / (d - c)))) := by
  unfold trapBump; rfl

/-- The trapezoidal bump function `trapBump a b c d` is continuous on `ℝ`. -/
theorem continuous_trapBump (a b c d : ℝ) : Continuous (trapBump a b c d) := by
  unfold trapBump; fun_prop

/-- The trapezoidal bump function `trapBump` is everywhere nonnegative. -/
theorem trapBump_nonneg (a b c d t : ℝ) : 0 ≤ trapBump a b c d t := le_max_left 0 _

/-- The trapezoidal bump function `trapBump` is everywhere bounded above by `1`. -/
theorem trapBump_le_one (a b c d t : ℝ) : trapBump a b c d t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

/-- The trapezoidal bump function `trapBump a b c d` equals `1` on `[b, c]` when `a < b` and
`c < d`. -/
theorem trapBump_eq_one_of_mem {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (htb : b ≤ t) (htc : t ≤ c) : trapBump a b c d t = 1 := by
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right htb a)
  have h2 : 1 ≤ (d - t) / (d - c) := (one_le_div (sub_pos.mpr hcd)).mpr (sub_le_sub_left htc d)
  unfold trapBump; rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

/-- The trapezoidal bump function `trapBump a b c d` vanishes outside `(a, d)` when `a < b` and
`c < d`. -/
theorem trapBump_eq_zero_of_notMem {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∉ Ioo a d) : trapBump a b c d t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  have hmin_le : min ((t - a) / (b - a)) ((d - t) / (d - c)) ≤ 0 := by
    rcases ht with hle | hge
    · exact (min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hab).le)
    · exact (min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) (sub_pos.mpr hcd).le)
  unfold trapBump; exact max_eq_left ((min_le_right 1 _).trans hmin_le)

/-- A right-hand derivative of `u` at an interior or left-endpoint maximum `t ∈ [0, 1)` on
`[0, 1]` is nonpositive. -/
theorem hasDerivWithinAt_Ici_nonpos_of_max {u : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivWithinAt u d (Ici t) t) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hmax : ∀ s ∈ Icc (0 : ℝ) 1, u s ≤ u t) : d ≤ 0 := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono t fun s (hs : s ∈ Ioi t) ↦ ⟨le_of_lt hs, ne_of_gt hs⟩)
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT ht1] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax s ⟨ht0.trans hs.1.le, hs.2.le⟩))
    (sub_nonneg.mpr hs.1.le)

/-- A left-hand derivative of `u` at an interior or right-endpoint maximum `t ∈ (0, 1]` on
`[0, 1]` is nonnegative. -/
theorem hasDerivWithinAt_Iic_nonneg_of_max {u : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivWithinAt u d (Iic t) t) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hmax : ∀ s ∈ Icc (0 : ℝ) 1, u s ≤ u t) : 0 ≤ d := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono t fun s (hs : s ∈ Iio t) ↦ ⟨le_of_lt hs, ne_of_lt hs⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le.trans ht1⟩))
    (sub_nonpos.mpr hs.2.le)

private lemma negPart_map_val_eq_withDensity_of_Ioc_eq
    {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)} (hμ : μ ≤ 0) {q₁ : ℝ → ℝ} {c e : ℝ}
    (_hce : c < e) (hq₁ : ContinuousOn q₁ (Icc c e))
    (hIoc : ∀ a b, c ≤ a → a ≤ b → b ≤ e →
      μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc a b} = ∫ s in a..b, q₁ s) :
    (∀ s ∈ Ioo c e, q₁ s ≤ 0) ∧
    (μ.toSignedMeasure.toJordanDecomposition.negPart.restrict
      {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc c e}).map Subtype.val =
      (volume.restrict (Ioc c e)).withDensity (fun s ↦ ENNReal.ofReal (-q₁ s)) := by
  let ρ := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hq₁_nonpos : ∀ s ∈ Ioo c e, q₁ s ≤ 0 := fun s hs ↦ by
    by_contra! hpos
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hq₁ s (Ioo_subset_Icc_self hs)) (q₁ s / 2) (half_pos hpos)
    let s₁ : ℝ := min ((s + e) / 2) (s + δ / 2)
    have hss₁ : s < s₁ := lt_min (by linarith [hs.2]) (by linarith)
    have hs₁e : s₁ < e := lt_of_le_of_lt (min_le_left _ _) (by linarith [hs.2])
    have hμ_le0 : μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc s s₁} ≤ 0 :=
      (RadonSignedMeasure.le_iff.mp hμ) _ (measurable_subtype_coe measurableSet_Ioc)
    rw [hIoc s s₁ hs.1.le hss₁.le hs₁e.le] at hμ_le0
    have hlow : ∀ r ∈ Icc s s₁, q₁ s / 2 ≤ q₁ r := fun r hr ↦ by
      have hb := hδ_ball ⟨hs.1.le.trans hr.1, hr.2.trans hs₁e.le⟩ (by
        rw [Real.dist_eq, abs_lt]; have : s₁ ≤ s + δ / 2 := min_le_right _ _
        constructor <;> linarith [hr.1, hr.2])
      rw [Real.dist_eq, abs_lt] at hb; linarith
    have hint_pos : 0 < ∫ r in s..s₁, q₁ r := by
      calc 0 < (s₁ - s) * (q₁ s / 2) := mul_pos (sub_pos.mpr hss₁) (half_pos hpos)
        _ = ∫ _ in s..s₁, (q₁ s / 2) := by simp [smul_eq_mul]; ring
        _ ≤ ∫ r in s..s₁, q₁ r := intervalIntegral.integral_mono_on hss₁.le
            intervalIntegrable_const
            ((hq₁.mono (Icc_subset_Icc hs.1.le hs₁e.le)).intervalIntegrable_of_Icc hss₁.le) hlow
    linarith
  refine ⟨hq₁_nonpos, ?_⟩
  let ν₁ : Measure ℝ := (ρ.restrict {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc c e}).map Subtype.val
  let ν₂ : Measure ℝ := (volume.restrict (Ioc c e)).withDensity (fun s ↦ ENNReal.ofReal (-q₁ s))
  have hq₁_int : IntegrableOn (fun s ↦ -q₁ s) (Ioc c e) volume :=
    (hq₁.neg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have : IsFiniteMeasure ((ρ.restrict {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc c e}).map Subtype.val) :=
    Measure.isFiniteMeasure_map (ρ.restrict {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc c e}) Subtype.val
  have : IsFiniteMeasure
      ((volume.restrict (Ioc c e)).withDensity (fun s ↦ ENNReal.ofReal (-q₁ s))) :=
    isFiniteMeasure_withDensity_ofReal hq₁_int.hasFiniteIntegral
  refine Measure.ext_of_Ioc ν₁ ν₂ fun a b _ ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioc,
    Measure.restrict_apply (measurable_subtype_coe measurableSet_Ioc),
    withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hset_eq : Subtype.val ⁻¹' Ioc a b ∩ {w : Icc (0 : ℝ) 1 | w.1 ∈ Ioc c e} =
      {w : Icc (0 : ℝ) 1 | w.1 ∈ Ioc (max a c) (min b e)} := by
    ext w; simp [max_lt_iff, le_min_iff]; tauto
  have hinter_eq : Ioc a b ∩ Ioc c e = Ioc (max a c) (min b e) := by
    ext s; simp [max_lt_iff, le_min_iff]; tauto
  have hnn_ae : ∀ᵐ s ∂volume.restrict (Ioc (max a c) (min b e)), 0 ≤ -q₁ s := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({e} : Set ℝ) = 0)] with s hse hs
    exact neg_nonneg.mpr (hq₁_nonpos s ⟨(le_max_right a c).trans_lt hs.1,
      lt_of_le_of_ne (hs.2.trans (min_le_right b e)) (mem_singleton_iff.not.mp hse)⟩)
  rw [hset_eq, hinter_eq,
    ← ofReal_integral_eq_lintegral_ofReal (hq₁_int.mono_set (hinter_eq ▸ inter_subset_right))
      hnn_ae]
  rcases le_or_gt (min b e) (max a c) with hle | hlt
  · simp [Ioc_eq_empty (not_lt.mpr hle)]
  · have hIoc_ab := hIoc (max a c) (min b e) (le_max_right a c) hlt.le (min_le_right b e)
    change μ (Subtype.val ⁻¹' Ioc (max a c) (min b e)) = _ at hIoc_ab
    rw [radonMeasure_nonpos_eq_neg_negPart hμ (measurable_subtype_coe measurableSet_Ioc),
      neg_eq_iff_eq_neg, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hlt.le] at hIoc_ab
    rw [← hIoc_ab]
    dsimp only [ρ, measureReal_def]
    exact (ENNReal.ofReal_toReal (measure_ne_top ρ _)).symm

private lemma mdeIntegral_Ioc_eq_intervalIntegral_of_Ioc_eq
    {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)} (hμ : μ ≤ 0) {q₁ f : ℝ → ℝ} {t₀ t : ℝ}
    (ht₀t : t₀ < t) (hq₁ : ContinuousOn q₁ (Icc t₀ t)) (hf : ContinuousOn f (Icc t₀ t))
    (hIoc : ∀ a b, t₀ ≤ a → a ≤ b → b ≤ t →
      μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc a b} = ∫ s in a..b, q₁ s) :
    ODE.mdeIntegral μ f (Ioc t₀ t) = ∫ s in t₀..t, q₁ s * f s := by
  obtain ⟨hq₁_nonpos, hext⟩ := negPart_map_val_eq_withDensity_of_Ioc_eq hμ ht₀t hq₁ hIoc
  have hq₁_int : IntegrableOn (fun s ↦ -q₁ s) (Ioc t₀ t) volume :=
    (hq₁.neg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hf_meas : AEStronglyMeasurable f
      ((μ.toSignedMeasure.toJordanDecomposition.negPart.restrict
        {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t₀ t}).map Subtype.val) :=
    ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mono_ac
      (hext ▸ withDensity_absolutelyContinuous _ _)
  have h1 : ODE.mdeIntegral μ f (Ioc t₀ t) =
      -∫ s, f s ∂((μ.toSignedMeasure.toJordanDecomposition.negPart.restrict
        {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t₀ t}).map Subtype.val) := by
    rw [mdeIntegral_eq_neg_integral_negPart hμ,
      ← integral_map measurable_subtype_coe.aemeasurable hf_meas]
  have hnn_ae : ∀ᵐ s ∂volume.restrict (Ioc t₀ t), 0 ≤ -q₁ s := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({t} : Set ℝ) = 0)] with s hst hs
    exact neg_nonneg.mpr (hq₁_nonpos s
      ⟨hs.1, lt_of_le_of_ne hs.2 (mem_singleton_iff.not.mp hst)⟩)
  rw [h1, hext, integral_withDensity_eq_integral_toReal_smul₀ (hq₁_int.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_neg, intervalIntegral.integral_of_le ht₀t.le]
  refine integral_congr_ae ?_
  filter_upwards [hnn_ae] with s hs
  rw [ENNReal.toReal_ofReal hs, smul_eq_mul]; ring


/-! ### 2. Regularity on `I_0` and `interior I_1` (`Lemma cst`, `Lemma smty`) -/

/-- If `d.y ^ 2 + d.z ^ 2 < 1` on `[max 0 c, min 1 e]` and `g : C([0, 1], ℝ)` is nonnegative,
bounded by `1`, supported in `(c, e)`, and equals `1` on a measurable set `S`, then `d.μ` vanishes
on `{x ∈ [0, 1] | x.1 ∈ S}`. -/
theorem limitingEigenpair_measure_Ioo_supp_eq_zero_of_lt_one {r : ℝ} (d : LimitingEigenpair r)
    {c e : ℝ} (hce : max 0 c ≤ min 1 e)
    (hlt : ∀ t ∈ Icc (max 0 c) (min 1 e), d.y t ^ 2 + d.z t ^ 2 < 1)
    (g : C(Icc (0 : ℝ) 1, ℝ)) (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ 1)
    (hg_supp : ∀ x : Icc (0 : ℝ) 1, x.1 ∉ Ioo c e → g x = 0)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hS_one : ∀ t ∈ S, ∃ ht : t ∈ Icc (0 : ℝ) 1, g ⟨t, ht⟩ = 1) :
    d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = 0 := by
  let p : ℕ → ℝ := fun k ↦ seqExp (d.φ k)
  let c_k : ∀ k, LpCriticalMaximizer (p k) r := d.cSeq
  let μ_k : ℕ → RadonSignedMeasure (Icc (0 : ℝ) 1) := fun k ↦
    have _ : Fact (1 ≤ ENNReal.ofReal (p k)) :=
      ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (d.φ k)).le⟩
    radonMeasureOfLp (c_k k).q
  let u : ℝ → ℝ := fun t ↦ d.y t ^ 2 + d.z t ^ 2
  have hu_c : ContinuousOn u (Icc (max 0 c) (min 1 e)) :=
    ((d.hy_mde.continuousOn_y.pow 2).add (d.hz_mde.continuousOn_y.pow 2)).mono
      (Icc_subset_Icc (le_max_left 0 c) (min_le_left 1 e))
  obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hce) hu_c
  let m₀ : ℝ := u t₀
  have hm₀_lt : m₀ < 1 := hlt t₀ ht₀
  let θ : ℝ := (m₀ + 1) / 2
  have hθ_pos : 0 < θ := by
    have : 0 ≤ m₀ := add_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hpair_lim : Tendsto (fun k ↦ ODE.toWeakDualIcc (μ_k k) g) atTop
      (𝓝 (ODE.toWeakDualIcc d.μ g)) :=
    (ODE.tendsto_toWeakDualIcc_iff.mp d.hweak_μ) g
  have hpair_zero : Tendsto (fun k ↦ ODE.toWeakDualIcc (μ_k k) g) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hγ_top : Tendsto (fun k ↦ conjExp (p k) - 1) atTop atTop :=
      (tendsto_conjExp_seqExp.comp d.hφ.tendsto_atTop).atTop_add tendsto_const_nhds
    have hunif_u : TendstoUniformlyOn (fun k t ↦ (c_k k).y t ^ 2 + (c_k k).z t ^ 2)
        u atTop (Icc (0 : ℝ) 1) := by
      simpa [u] using tendstoUniformlyOn_add_mul_sq
        (fun k ↦ (c_k k).hy_contDiff.continuous.continuousOn)
        (fun k ↦ (c_k k).hz_contDiff.continuous.continuousOn)
        d.hy_mde.continuousOn_y d.hz_mde.continuousOn_y
        d.hy_unif d.hz_unif (tendsto_const_nhds (x := (1 : ℝ)))
    have hθ_pow : Tendsto (fun k ↦ θ ^ (conjExp (p k) - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one θ (by linarith) hθ_lt).comp hγ_top
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_u ((1 - m₀) / 2) (by linarith),
      hγ_top.eventually_gt_atTop 0,
      Metric.tendsto_nhds.mp hθ_pow ε hε] with k hk_u hγk hk_θ
    have heq_int : ODE.toWeakDualIcc (μ_k k) g =
        ∫ t in Icc (0 : ℝ) 1, (c_k k).qCont t * g (Set.projIcc 0 1 zero_le_one t) := by
      have _ : Fact (1 ≤ ENNReal.ofReal (p k)) :=
        ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (d.φ k)).le⟩
      change ODE.toWeakDualIcc (radonMeasureOfLp (c_k k).q) g = _
      rw [ODE.toWeakDualIcc_apply, MeasureTheory.signedRieszMarkovEquiv_symm_apply,
        radonMeasureOfLp_eq_qCont (c_k k),
        ODE.toContinuousMapDual_radonSignedMeasureOfIntegrable_proj zero_le_one]
    rw [Real.dist_eq, sub_zero, heq_int]
    calc |∫ t in Icc (0 : ℝ) 1, (c_k k).qCont t * g (Set.projIcc 0 1 zero_le_one t)|
        ≤ ∫ t in Icc (0 : ℝ) 1, |(c_k k).qCont t * g (Set.projIcc 0 1 zero_le_one t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Icc (0 : ℝ) 1, θ ^ (conjExp (p k) - 1) := by
          refine setIntegral_mono_on
            (((crit_qCont_integrableOn (c_k k)).mul_continuousOn
              (g.continuous.comp continuous_projIcc).continuousOn isCompact_Icc).norm)
            (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
            fun t ht ↦ ?_
          by_cases htce : t ∈ Ioo c e
          · have ht_sub : t ∈ Icc (max 0 c) (min 1 e) :=
              ⟨max_le ht.1 htce.1.le, le_min ht.2 htce.2.le⟩
            have htu : u t ≤ m₀ := ht₀_max ht_sub
            have hdu : |(c_k k).y t ^ 2 + (c_k k).z t ^ 2 - u t| < (1 - m₀) / 2 := by
              simpa [Real.dist_eq, abs_sub_comm] using hk_u t ht
            have huk_le : (c_k k).y t ^ 2 + (c_k k).z t ^ 2 ≤ θ := by
              have := (abs_lt.mp hdu).2; dsimp [θ]; linarith
            rw [abs_mul, (c_k k).hq_formula t ht, abs_neg,
              abs_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _),
              abs_of_nonneg (hg_nn _)]
            calc ((c_k k).y t ^ 2 + (c_k k).z t ^ 2) ^ (conjExp (p k) - 1) *
                  g (Set.projIcc 0 1 zero_le_one t)
                ≤ ((c_k k).y t ^ 2 + (c_k k).z t ^ 2) ^ (conjExp (p k) - 1) * 1 :=
                  mul_le_mul_of_nonneg_left (hg_le _)
                    (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
              _ = ((c_k k).y t ^ 2 + (c_k k).z t ^ 2) ^ (conjExp (p k) - 1) := mul_one _
              _ ≤ θ ^ (conjExp (p k) - 1) :=
                  Real.rpow_le_rpow (add_nonneg (sq_nonneg _) (sq_nonneg _)) huk_le hγk.le
          · have hg0 : g (Set.projIcc 0 1 zero_le_one t) = 0 := by
              rw [Set.projIcc_of_mem zero_le_one ht]; exact hg_supp ⟨t, ht⟩ htce
            rw [hg0, mul_zero, abs_zero]
            exact Real.rpow_nonneg hθ_pos.le _
      _ = θ ^ (conjExp (p k) - 1) := by simp
      _ < ε := by
          simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg hθ_pos.le _)] using hk_θ
  have hμg_zero : ODE.toWeakDualIcc d.μ g = 0 := tendsto_nhds_unique hpair_lim hpair_zero
  rw [ODE.toWeakDualIcc_apply, MeasureTheory.signedRieszMarkovEquiv_symm_apply,
    ← ODE.mdeIntegral_toContinuousMapDual d.μ g
      (f := fun t ↦ g (Set.projIcc 0 1 zero_le_one t))
      (fun x ↦ by simp [Set.projIcc_of_mem zero_le_one x.2]),
    mdeIntegral_eq_neg_integral_negPart d.hμ_nonpos] at hμg_zero
  let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
  have hρ_int_zero : ∫ x : Icc (0 : ℝ) 1, g x ∂ρ = 0 := by
    have heq_univ : ({x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (0 : ℝ) 1} : Set (Icc (0 : ℝ) 1)) = univ := by
      ext x; simp
    have h1 : -∫ x in univ, g (Set.projIcc 0 1 zero_le_one x.1) ∂ρ = 0 := by
      rwa [heq_univ] at hμg_zero
    rw [setIntegral_univ, neg_eq_zero] at h1
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h1
    simp [Set.projIcc_of_mem zero_le_one x.2]
  have hg_ae_zero : g =ᵐ[ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ hg_nn x)
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      hρ_int_zero
  have hρ_S_zero : ρ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hg_ae_zero
    simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply]
    obtain ⟨_, hg1⟩ := hS_one x.1 hx
    intro h0; rw [hg1] at h0; exact one_ne_zero h0
  change d.μ (Subtype.val ⁻¹' S) = 0
  rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe hS),
    measureReal_def, show ρ (Subtype.val ⁻¹' S) = 0 from hρ_S_zero]
  simp

/-- An open interval `(α, β)` contained in a subset of `[0, 1]` is contained in `(0, 1)`. -/
theorem Ioo_subset_Ioo_zero_one_of_subset_Icc {α β : ℝ} {P : ℝ → Prop}
    (hsub : Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | P t}) : Ioo α β ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ by
  have hm1 : (α + t) / 2 ∈ Icc (0 : ℝ) 1 := (hsub ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩).1
  have hm2 : (t + β) / 2 ∈ Icc (0 : ℝ) 1 := (hsub ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩).1
  exact ⟨by linarith [hm1.1, ht.1], by linarith [hm2.2, ht.2]⟩

/-- On any open subinterval `(α, β) ⊆ {t ∈ [0, 1] | d.y t ^ 2 + d.z t ^ 2 < 1}`, the limiting
measure `d.μ` assigns zero measure to `{x ∈ [0, 1] | x.1 ∈ (α, β)}`. -/
theorem limitingEigenpair_measure_Ioo_eq_zero_of_lt_one {r : ℝ} (d : LimitingEigenpair r)
    {α β : ℝ} (hαβ : α < β) (hsub : Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | d.y t ^ 2 + d.z t ^ 2 < 1}) :
    d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioo α β} = 0 := by
  let c : ℕ → ℝ := fun n ↦ α + (β - α) / ((n : ℝ) + 4)
  let e : ℕ → ℝ := fun n ↦ β - (β - α) / ((n : ℝ) + 4)
  let c' : ℕ → ℝ := fun n ↦ α + (β - α) / (2 * ((n : ℝ) + 4))
  let e' : ℕ → ℝ := fun n ↦ β - (β - α) / (2 * ((n : ℝ) + 4))
  have hce : ∀ n, α < c' n ∧ c' n < c n ∧ c n < e n ∧ e n < e' n ∧ e' n < β := by
    intro n
    have hlen : 0 < β - α := sub_pos.mpr hαβ
    have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (β - α) / (2 * ((n : ℝ) + 4)) < (β - α) / ((n : ℝ) + 4) :=
      div_lt_div_of_pos_left hlen (by positivity) (by linarith)
    have h2 : (β - α) / ((n : ℝ) + 4) < (β - α) / 2 :=
      div_lt_div_of_pos_left hlen zero_lt_two (by linarith)
    refine ⟨by dsimp [c']; linarith [div_pos hlen (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 4))],
      by dsimp [c', c]; linarith, by dsimp [c, e]; linarith,
      by dsimp [e, e']; linarith,
      by dsimp [e']; linarith [div_pos hlen (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 4))]⟩
  have hsub_01 : Ioo α β ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_zero_one_of_subset_Icc hsub
  have hIcc_zero : ∀ n, d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (c n) (e n)} = 0 := by
    intro n
    obtain ⟨hαc', hc'c, hce_n, hee', he'β⟩ := hce n
    have hc'0 : 0 ≤ c' n := (hsub_01 ⟨hαc', hc'c.trans (hce_n.trans (hee'.trans he'β))⟩).1.le
    have he'1 : e' n ≤ 1 := (hsub_01 ⟨hαc'.trans (hc'c.trans (hce_n.trans hee')), he'β⟩).2.le
    let g : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun w ↦ trapBump (c' n) (c n) (e n) (e' n) w.1,
      (continuous_trapBump _ _ _ _).comp continuous_subtype_val⟩
    exact limitingEigenpair_measure_Ioo_supp_eq_zero_of_lt_one d
      (by rw [max_eq_right hc'0, min_eq_right he'1]; exact (hc'c.trans (hce_n.trans hee')).le)
      (fun t ht ↦ by
        rw [max_eq_right hc'0, min_eq_right he'1] at ht
        exact (hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩).2) g
      (fun w ↦ trapBump_nonneg _ _ _ _ w.1) (fun w ↦ trapBump_le_one _ _ _ _ w.1)
      (fun w hw ↦ trapBump_eq_zero_of_notMem hc'c hee' hw)
      measurableSet_Icc (fun t ht ↦
        ⟨Ioo_subset_Icc_self (hsub_01 ⟨by linarith [ht.1], by linarith [ht.2]⟩),
          trapBump_eq_one_of_mem hc'c hee' ht.1 ht.2⟩)
  let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
  have hunion : (⋃ n, {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (c n) (e n)}) =
      {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioo α β} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨((hce n).1.trans (hce n).2.1).trans_le h1,
        h2.trans_lt ((hce n).2.2.2.1.trans (hce n).2.2.2.2)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr h1) (sub_pos.mpr hαβ))
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr h2) (sub_pos.mpr hαβ))
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · have hle1 : (n₁ : ℝ) + 1 ≤ ((max n₁ n₂ : ℕ) : ℝ) + 4 := by
        have hle_nat : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left n₁ n₂)
        linarith
      have hlt1 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 4) < (x.1 - α) / (β - α) :=
        (one_div_le_one_div_of_le (by positivity) hle1).trans_lt hn₁
      have hmul := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((max n₁ n₂ : ℕ) : ℝ) + 4)
        (sub_pos.mpr hαβ)).mp hlt1
      have hdiv : (β - α) / (((max n₁ n₂ : ℕ) : ℝ) + 4) ≤ x.1 - α :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      dsimp [c]; linarith
    · have hle2 : (n₂ : ℝ) + 1 ≤ ((max n₁ n₂ : ℕ) : ℝ) + 4 := by
        have hle_nat : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right n₁ n₂)
        linarith
      have hlt2 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 4) < (β - x.1) / (β - α) :=
        (one_div_le_one_div_of_le (by positivity) hle2).trans_lt hn₂
      have hmul := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((max n₁ n₂ : ℕ) : ℝ) + 4)
        (sub_pos.mpr hαβ)).mp hlt2
      have hdiv : (β - α) / (((max n₁ n₂ : ℕ) : ℝ) + 4) ≤ β - x.1 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      dsimp [e]; linarith
  have hρ_zero : ρ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioo α β} = 0 := by
    rw [← hunion]
    refine measure_iUnion_null fun n ↦ ?_
    have h1 := hIcc_zero n
    change d.μ (Subtype.val ⁻¹' Icc (c n) (e n)) = 0 at h1
    rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe measurableSet_Icc),
      neg_eq_zero, measureReal_eq_zero_iff] at h1
    exact h1
  change d.μ (Subtype.val ⁻¹' Ioo α β) = 0
  rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe measurableSet_Ioo),
    measureReal_def, show ρ (Subtype.val ⁻¹' Ioo α β) = 0 from hρ_zero]
  simp

private lemma limitingEigenpair_smooth_on_Ioo_of_density {r : ℝ} (d : LimitingEigenpair r)
    {α β : ℝ} (hαβ : α < β) (hsub_01 : Ioo α β ⊆ Ioo (0 : ℝ) 1)
    {q₁ : ℝ → ℝ} (hq₁_c : ContinuousOn q₁ (Icc (0 : ℝ) 1))
    (hq₁_step : ∀ n : ℕ, ContDiffOn ℝ n d.y (Ioo α β) → ContDiffOn ℝ n q₁ (Ioo α β))
    (hμ_Ioc : ∀ t₀ t : ℝ, t₀ ∈ Ioo α β → t ∈ Ioo α β → t₀ ≤ t →
      d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t₀ t} = ∫ s in t₀..t, q₁ s) :
    (∀ S, MeasurableSet S → S ⊆ Ioo α β → d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = ∫ s in S, q₁ s) ∧
      ContDiffOn ℝ ∞ d.y (Ioo α β) ∧ ContDiffOn ℝ ∞ d.z (Ioo α β) ∧
      (∀ t ∈ Ioo α β, deriv (deriv d.y) t + (q₁ t + d.ξ) * d.y t = 0) ∧
      (∀ t ∈ Ioo α β, deriv (deriv d.z) t + (q₁ t + d.η) * d.z t = 0) ∧
      (∀ t ∈ Ioo α β, q₁ t ≤ 0) := by
  let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
  have hq₁_nonpos : ∀ t ∈ Ioo α β, q₁ t ≤ 0 := fun t ht ↦ by
    let c' : ℝ := (α + t) / 2
    let e' : ℝ := (t + β) / 2
    have hαc' : α < c' := by dsimp [c']; linarith [ht.1]
    have hc't : c' < t := by dsimp [c']; linarith [ht.1]
    have hte' : t < e' := by dsimp [e']; linarith [ht.2]
    have he'β : e' < β := by dsimp [e']; linarith [ht.2]
    obtain ⟨hnp, _⟩ := negPart_map_val_eq_withDensity_of_Ioc_eq d.hμ_nonpos (hc't.trans hte')
      (hq₁_c.mono (Icc_subset_Icc (hsub_01 ⟨hαc', hc't.trans (hte'.trans he'β)⟩).1.le
        (hsub_01 ⟨hαc'.trans (hc't.trans hte'), he'β⟩).2.le))
      fun a b ha hab hb ↦ hμ_Ioc a b ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hab
    exact hnp t ⟨hc't, hte'⟩
  have hmde_Ioc_eq : ∀ {t₀ t : ℝ} {f : ℝ → ℝ}, t₀ ∈ Ioo α β → t ∈ Ioo α β → t₀ ≤ t →
      ContinuousOn f (Icc (0 : ℝ) 1) →
      ODE.mdeIntegral d.μ f (Ioc t₀ t) = ∫ s in t₀..t, q₁ s * f s := by
    intro t₀ t f ht₀ ht hle hf
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    · exact mdeIntegral_Ioc_eq_intervalIntegral_of_Ioc_eq d.hμ_nonpos hlt
        (hq₁_c.mono (Icc_subset_Icc (hsub_01 ht₀).1.le (hsub_01 ht).2.le))
        (hf.mono (Icc_subset_Icc (hsub_01 ht₀).1.le (hsub_01 ht).2.le))
        fun a b ha hab hb ↦
          hμ_Ioc a b ⟨by linarith [ht₀.1], by linarith [ht.2]⟩
            ⟨by linarith [ht₀.1], by linarith [ht.2]⟩ hab
  have hμ_sing : ∀ t ∈ Ioo α β, d.μ {x : Icc (0 : ℝ) 1 | x.1 = t} = 0 := fun t ht ↦ by
    let t_n : ℕ → ℝ := fun n ↦ t - (t - α) / ((n : ℝ) + 2)
    have htn_mem : ∀ n, t_n n ∈ Ioo α β ∧ t_n n < t := fun n ↦ by
      have h1 : 0 < (t - α) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht.1) (by positivity)
      have h2 : (t - α) / ((n : ℝ) + 2) < t - α :=
        div_lt_self (sub_pos.mpr ht.1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨⟨by dsimp [t_n]; linarith, by dsimp [t_n]; linarith [ht.2]⟩,
        by dsimp [t_n]; linarith⟩
    have htn_lim : Tendsto t_n atTop (𝓝 t) := by
      simpa [t_n] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have hint_lim : Tendsto (fun n ↦ ∫ s in t_n n..t, q₁ s) atTop (𝓝 0) := by
      obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq₁_c
      let B : ℝ := max Mq 0 + 1
      have hB : 0 < B := by positivity
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp htn_lim (ε / B) (div_pos hε hB)] with n hn
      have hle := (htn_mem n).2.le
      rw [Real.dist_eq, sub_zero]
      calc |∫ s in t_n n..t, q₁ s|
          ≤ ∫ s in t_n n..t, |q₁ s| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in t_n n..t, B := intervalIntegral.integral_mono_on hle
            ((hq₁_c.mono (Icc_subset_Icc (hsub_01 (htn_mem n).1).1.le
              (hsub_01 ht).2.le)).norm.intervalIntegrable_of_Icc hle)
            intervalIntegrable_const fun s hs ↦
              ((Real.norm_eq_abs (q₁ s) ▸ hMq s ⟨(hsub_01 (htn_mem n).1).1.le.trans hs.1,
                hs.2.trans (hsub_01 ht).2.le⟩).trans (le_max_left _ _)).trans
                (by dsimp [B]; linarith)
        _ = (t - t_n n) * B := by simp [smul_eq_mul]
        _ < (ε / B) * B := by
            rw [Real.dist_eq, abs_sub_comm] at hn
            exact mul_lt_mul_of_pos_right (lt_of_abs_lt hn) hB
        _ = ε := div_mul_cancel₀ ε hB.ne'
    have hle_zero : d.μ {x : Icc (0 : ℝ) 1 | x.1 = t} ≤ 0 :=
      (RadonSignedMeasure.le_iff.mp d.hμ_nonpos) _
        (measurable_subtype_coe (measurableSet_singleton t))
    have hge_lim : ∀ n, ∫ s in t_n n..t, q₁ s ≤ d.μ {x : Icc (0 : ℝ) 1 | x.1 = t} := fun n ↦ by
      rw [← hμ_Ioc (t_n n) t (htn_mem n).1 ht (htn_mem n).2.le]
      change d.μ (Subtype.val ⁻¹' Ioc (t_n n) t) ≤ d.μ (Subtype.val ⁻¹' {t})
      rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe measurableSet_Ioc),
        radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos
          (measurable_subtype_coe (measurableSet_singleton t))]
      have hsub_s : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' {t} ⊆
          Subtype.val ⁻¹' Ioc (t_n n) t := fun w hw ↦ by
        rw [mem_preimage, mem_singleton_iff] at hw
        exact ⟨hw ▸ (htn_mem n).2, le_of_eq hw⟩
      have hmono := measureReal_mono (μ := ρ) hsub_s
      dsimp only [ρ] at hmono
      linarith
    exact le_antisymm hle_zero (le_of_tendsto' hint_lim hge_lim)
  have hmeas_all : ∀ S, MeasurableSet S → S ⊆ Ioo α β →
      d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = ∫ s in S, q₁ s := by
    intro S hS hSI
    let c : ℕ → ℝ := fun n ↦ α + (β - α) / ((n : ℝ) + 3)
    let e : ℕ → ℝ := fun n ↦ β - (β - α) / ((n : ℝ) + 3)
    have hce_lt : ∀ n, α < c n ∧ c n < e n ∧ e n < β := fun n ↦ by
      have hlen : 0 < β - α := sub_pos.mpr hαβ
      have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hstep : (β - α) / ((n : ℝ) + 3) < (β - α) / 2 :=
        div_lt_div_of_pos_left hlen zero_lt_two (by linarith)
      exact ⟨by linarith [div_pos hlen (by positivity : (0 : ℝ) < (n : ℝ) + 3)],
        by dsimp [c, e]; linarith,
        by linarith [div_pos hlen (by positivity : (0 : ℝ) < (n : ℝ) + 3)]⟩
    have hIoc_meas : ∀ n (T : Set ℝ), MeasurableSet T → T ⊆ Ioc (c n) (e n) →
        d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ T} = ∫ s in T, q₁ s := by
      intro n T hT hTI
      obtain ⟨hαc, hce, heβ⟩ := hce_lt n
      have hsub_ce : Icc (c n) (e n) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (hsub_01 ⟨hαc, hce.trans heβ⟩).1.le (hsub_01 ⟨hαc.trans hce, heβ⟩).2.le
      obtain ⟨_, hext⟩ := negPart_map_val_eq_withDensity_of_Ioc_eq d.hμ_nonpos hce
        (hq₁_c.mono hsub_ce) fun a b ha hab hb ↦
          hμ_Ioc a b ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hab
      have hq₁_int : IntegrableOn (fun s ↦ -q₁ s) (Ioc (c n) (e n)) volume :=
        (hq₁_c.neg.integrableOn_Icc (μ := volume)).mono_set (Ioc_subset_Icc_self.trans hsub_ce)
      have hν_T := congrArg (fun m : Measure ℝ ↦ m T) hext
      rw [Measure.map_apply measurable_subtype_coe hT,
        Measure.restrict_apply (measurable_subtype_coe hT),
        withDensity_apply _ hT, Measure.restrict_restrict hT, inter_eq_left.mpr hTI,
        ← ofReal_integral_eq_lintegral_ofReal (hq₁_int.mono_set hTI)
          (ae_restrict_of_forall_mem hT fun s hs ↦ neg_nonneg.mpr
            (hq₁_nonpos s ⟨hαc.trans (hTI hs).1, (hTI hs).2.trans_lt heβ⟩))] at hν_T
      have hset_T : Subtype.val ⁻¹' T ∩ {w : Icc (0 : ℝ) 1 | w.1 ∈ Ioc (c n) (e n)} =
          {w : Icc (0 : ℝ) 1 | w.1 ∈ T} := by ext w; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hTI h⟩⟩
      rw [hset_T] at hν_T
      have hnn_int : 0 ≤ ∫ s in T, -q₁ s := setIntegral_nonneg hT fun s hs ↦
        neg_nonneg.mpr (hq₁_nonpos s ⟨hαc.trans (hTI hs).1, (hTI hs).2.trans_lt heβ⟩)
      change d.μ (Subtype.val ⁻¹' T) = _
      rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe hT),
        neg_eq_iff_eq_neg, ← integral_neg]
      have htoReal := congrArg ENNReal.toReal hν_T
      rwa [← measureReal_def, ENNReal.toReal_ofReal hnn_int] at htoReal
    let S_n : ℕ → Set ℝ := fun n ↦ S ∩ Ioc (c n) (e n)
    have hS_mono : Monotone S_n := fun m n hmn ↦ by
      refine inter_subset_inter_right S (Ioc_subset_Ioc ?_ ?_)
      · dsimp [c]; gcongr
      · dsimp [e]; gcongr
    have hS_union : (⋃ n, S_n n) = S := by
      ext s; refine ⟨fun hs ↦ (mem_iUnion.mp hs).choose_spec.1, fun hs ↦ ?_⟩
      have hsI := hSI hs
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hsI.1) (sub_pos.mpr hαβ))
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hsI.2) (sub_pos.mpr hαβ))
      refine mem_iUnion.mpr ⟨max n₁ n₂, hs, ?_, ?_⟩
      · have hle1 : (n₁ : ℝ) + 1 ≤ ((max n₁ n₂ : ℕ) : ℝ) + 3 := by
          have hle_nat : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left n₁ n₂)
          linarith
        have h1 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 3) < (s - α) / (β - α) :=
          (one_div_le_one_div_of_le (by positivity) hle1).trans_lt hn₁
        have h2 := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((max n₁ n₂ : ℕ) : ℝ) + 3)
          (sub_pos.mpr hαβ)).mp h1
        have hdiv : (β - α) / (((max n₁ n₂ : ℕ) : ℝ) + 3) < s - α :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        dsimp [c]; linarith
      · have hle2 : (n₂ : ℝ) + 1 ≤ ((max n₁ n₂ : ℕ) : ℝ) + 3 := by
          have hle_nat : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right n₁ n₂)
          linarith
        have h1 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 3) < (β - s) / (β - α) :=
          (one_div_le_one_div_of_le (by positivity) hle2).trans_lt hn₂
        have h2 := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((max n₁ n₂ : ℕ) : ℝ) + 3)
          (sub_pos.mpr hαβ)).mp h1
        have hdiv : (β - α) / (((max n₁ n₂ : ℕ) : ℝ) + 3) ≤ β - s :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        dsimp [e]; linarith
    have hρ_lim : Tendsto (fun n ↦ -ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ S_n n}) atTop
        (𝓝 (-ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ S})) := by
      have hunion_sub : (⋃ n, {x : Icc (0 : ℝ) 1 | x.1 ∈ S_n n}) =
          {x : Icc (0 : ℝ) 1 | x.1 ∈ S} := by ext x; simp [← hS_union]
      rw [← hunion_sub]
      have h1 := tendsto_measure_iUnion_atTop (μ := ρ)
        (s := fun n ↦ {x : Icc (0 : ℝ) 1 | x.1 ∈ S_n n}) (fun m n hmn x hx ↦ hS_mono hmn hx)
      simpa [measureReal_def, Function.comp_def] using
        ((ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp h1).neg
    have hq₁_int : IntegrableOn q₁ S volume :=
      (hq₁_c.integrableOn_Icc (μ := volume)).mono_set
        fun s hs ↦ Ioo_subset_Icc_self (hsub_01 (hSI hs))
    have hint_lim : Tendsto (fun n ↦ ∫ s in S_n n, q₁ s) atTop (𝓝 (∫ s in S, q₁ s)) := by
      rw [← hS_union]
      exact tendsto_setIntegral_of_monotone (fun _ ↦ hS.inter measurableSet_Ioc) hS_mono
        (hS_union ▸ hq₁_int)
    refine tendsto_nhds_unique
      ((radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe hS)).symm ▸
        hρ_lim.congr fun n ↦ ?_) hint_lim
    change -ρ.real (Subtype.val ⁻¹' S_n n) = _
    rw [← radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos
      (measurable_subtype_coe (hS.inter measurableSet_Ioc))]
    exact hIoc_meas n (S_n n) (hS.inter measurableSet_Ioc) inter_subset_right
  have hsing_step : ∀ (w dw : ℝ → ℝ) (lam w0 : ℝ)
      (hw : ODE.IsMeasureDiffEqSol 0 1 (d.μ + lam • ODE.lebesgueIcc 0 1) 0 w dw 0 w0),
      (∀ t ∈ Ioo α β, HasDerivAt w (dw t) t) ∧
        (∀ t ∈ Ioo α β, HasDerivAt dw (-(q₁ t + lam) * w t) t) := by
    intro w dw lam w0 hw
    have hd1 : ∀ t ∈ Ioo α β, HasDerivAt w (dw t) t := fun t ht ↦ by
      refine ODE.hasDerivAt_of_isMeasureDiffEqSol_of_measure_singleton_zero hw (hsub_01 ht) ?_
      rw [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply, hμ_sing t ht]
      change 0 + lam * (ODE.lebesgueIcc 0 1) (Subtype.val ⁻¹' {t}) = 0
      rw [ODE.lebesgueIcc_def, ODE.radonSignedMeasureOfIntegrable_apply _
        (measurable_subtype_coe (measurableSet_singleton t))]
      have hnull : volume ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ''
          ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' {t})) = 0 :=
        measure_mono_null (image_preimage_subset (Subtype.val : Icc (0 : ℝ) 1 → ℝ) {t})
          Real.volume_singleton
      rw [setIntegral_measure_zero (fun _ : ℝ ↦ (1 : ℝ)) hnull, mul_zero, add_zero]
    refine ⟨hd1, fun t ht ↦ ?_⟩
    have ht01 := hsub_01 ht
    have hqw_c : ContinuousOn (fun r ↦ (q₁ r + lam) * w r) (Icc (0 : ℝ) 1) :=
      (hq₁_c.add continuousOn_const).mul hw.continuousOn_y
    have hqw_ii : IntervalIntegrable (fun r ↦ (q₁ r + lam) * w r) volume 0 1 :=
      hqw_c.intervalIntegrable_of_Icc zero_le_one
    have hderiv := intervalIntegral.integral_hasDerivAt_right
      (hqw_ii.mono_set (by
        rw [uIcc_of_le ht01.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht01.2.le))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hqw_ii).aestronglyMeasurable
        (isOpen_Ioo.mem_nhds ht01))
      (hqw_c.continuousAt (Icc_mem_nhds ht01.1 ht01.2))
    let C₀ : ℝ := w0 - ODE.mdeIntegral d.μ w (Icc 0 t) + ∫ r in (0 : ℝ)..t, q₁ r * w r
    have hcomb : HasDerivAt (fun s ↦ C₀ - ∫ r in (0 : ℝ)..s, (q₁ r + lam) * w r)
        (-(q₁ t + lam) * w t) t := (hderiv.const_sub C₀).congr_deriv (by ring)
    refine hcomb.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs01 := hsub_01 hs
    rw [hw.dy_eq ⟨hs01.1, hs01.2.le⟩,
      ODE.mdeIntegral_add_smul_lebesgueIcc d.μ lam hw.continuousOn_y measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_right hs01.2.le),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs01.1.le]
    have hq_ii :=
      (hq₁_c.fun_mul hw.continuousOn_y).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hw_ii := hw.continuousOn_y.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hsplit_int : ∫ r in (0 : ℝ)..s, (q₁ r + lam) * w r =
        (∫ r in (0 : ℝ)..s, q₁ r * w r) + lam * ∫ r in (0 : ℝ)..s, w r := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          (hq_ii.mono_set (by
            rw [uIcc_of_le hs01.1.le, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_right hs01.2.le))
          ((hw_ii.const_mul lam).mono_set (by
            rw [uIcc_of_le hs01.1.le, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_right hs01.2.le))]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    have hm_eq : ODE.mdeIntegral d.μ w (Icc 0 s) - ∫ r in (0 : ℝ)..s, q₁ r * w r =
        ODE.mdeIntegral d.μ w (Icc 0 t) - ∫ r in (0 : ℝ)..t, q₁ r * w r := by
      rcases le_total t s with hts | hst
      · rw [ODE.mdeIntegral_Icc_eq_mdeIntegral_Icc_add_Ioc d.μ hw.continuousOn_y ht01.1.le hts,
          hmde_Ioc_eq ht hs hts hw.continuousOn_y]
        have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := s)
          (hq_ii.mono_set (by
            rw [uIcc_of_le ht01.1.le, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_right ht01.2.le))
          (hq_ii.mono_set (by
            rw [uIcc_of_le hts, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc ht01.1.le hs01.2.le))
        linarith
      · rw [ODE.mdeIntegral_Icc_eq_mdeIntegral_Icc_add_Ioc d.μ hw.continuousOn_y hs01.1.le hst,
          hmde_Ioc_eq hs ht hst hw.continuousOn_y]
        have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s) (c := t)
          (hq_ii.mono_set (by
            rw [uIcc_of_le hs01.1.le, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc_right hs01.2.le))
          (hq_ii.mono_set (by
            rw [uIcc_of_le hst, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc hs01.1.le ht01.2.le))
        linarith
    have hz_int0 : ∫ r in (0 : ℝ)..s, (0 : ℝ) = 0 := intervalIntegral.integral_zero
    dsimp [C₀]; linarith
  obtain ⟨hdy_at, hdy2_at⟩ := hsing_step d.y d.dy d.ξ d.a d.hy_mde
  obtain ⟨hdz_at, hdz2_at⟩ := hsing_step d.z d.dz d.η d.b d.hz_mde
  have hy_inf := contDiffOn_infty_of_hasDerivAt_second isOpen_Ioo hdy_at hdy2_at fun n hf ↦
    ((hq₁_step n hf).add contDiffOn_const).neg.mul hf
  have hz_inf := contDiffOn_infty_of_hasDerivAt_second isOpen_Ioo hdz_at hdz2_at fun n hf ↦
    ((hq₁_step n (contDiffOn_infty.mp hy_inf n)).add contDiffOn_const).neg.mul hf
  refine ⟨hmeas_all, hy_inf, hz_inf, fun t ht ↦ ?_, fun t ht ↦ ?_, hq₁_nonpos⟩
  · have heq : deriv d.y =ᶠ[𝓝 t] d.dy := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hdy_at s hs).deriv
    rw [heq.deriv_eq, (hdy2_at t ht).deriv]; ring
  · have heq : deriv d.z =ᶠ[𝓝 t] d.dz := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hdz_at s hs).deriv
    rw [heq.deriv_eq, (hdz2_at t ht).deriv]; ring

/-- **`Lemma cst`** (`\label{cst}`, `\label{q-0}`–`\label{z-0}`, lines 818–835): on any open
subinterval `(\alpha, \beta) \subseteq \{t \in [0, 1] : y(t)^2 + z(t)^2 < 1\}`, `\mu` vanishes on
all measurable subsets, the cumulative function `ODE.stieltjesCumul 0 1 d.μ` is constant and
`C^\infty`, `y` and `z` are `C^\infty`, and `y'' + \xi y = 0`, `z'' + \eta z = 0`. -/
theorem limitingEigenpair_smooth_ode_on_Ioo_lt_one {r : ℝ} (d : LimitingEigenpair r)
    {α β : ℝ} (hαβ : α < β) (hsub : Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | d.y t ^ 2 + d.z t ^ 2 < 1}) :
    (∀ S, MeasurableSet S → S ⊆ Ioo α β → d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = 0) ∧
      (∀ s ∈ Ioo α β, ∀ t ∈ Ioo α β,
        ODE.stieltjesCumul 0 1 d.μ t = ODE.stieltjesCumul 0 1 d.μ s) ∧
      ContDiffOn ℝ ∞ (ODE.stieltjesCumul 0 1 d.μ) (Ioo α β) ∧
      ContDiffOn ℝ ∞ d.y (Ioo α β) ∧ ContDiffOn ℝ ∞ d.z (Ioo α β) ∧
      (∀ t ∈ Ioo α β, deriv (deriv d.y) t + d.ξ * d.y t = 0) ∧
      (∀ t ∈ Ioo α β, deriv (deriv d.z) t + d.η * d.z t = 0) := by
  let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
  have hρ_Ioo : ρ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioo α β} = 0 := by
    have h1 := limitingEigenpair_measure_Ioo_eq_zero_of_lt_one d hαβ hsub
    change d.μ (Subtype.val ⁻¹' Ioo α β) = 0 at h1
    rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe measurableSet_Ioo),
      neg_eq_zero, measureReal_eq_zero_iff] at h1
    exact h1
  have hsub_01 : Ioo α β ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_zero_one_of_subset_Icc hsub
  obtain ⟨hmeas, hy_inf, hz_inf, hy_ode, hz_ode, _⟩ :=
    limitingEigenpair_smooth_on_Ioo_of_density d hαβ hsub_01 (q₁ := 0) continuousOn_const
      (fun _ _ ↦ contDiffOn_const)
      (fun t₀ t ht₀ ht _ ↦ by
        have hsub_s : Subtype.val ⁻¹' Ioc t₀ t ⊆
            {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioo α β} :=
          fun _ hx ↦ ⟨by linarith [ht₀.1, hx.1], by linarith [hx.2, ht.2]⟩
        have hρ0 : ρ (Subtype.val ⁻¹' Ioc t₀ t) = 0 := measure_mono_null hsub_s hρ_Ioo
        change d.μ (Subtype.val ⁻¹' Ioc t₀ t) = _
        rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos
            (measurable_subtype_coe measurableSet_Ioc),
          measureReal_def, hρ0]
        simp)
  have hmeas0 : ∀ S, MeasurableSet S → S ⊆ Ioo α β → d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = 0 :=
    fun S hS hSI ↦ by simpa using hmeas S hS hSI
  have hconst : ∀ s ∈ Ioo α β, ∀ t ∈ Ioo α β,
      ODE.stieltjesCumul 0 1 d.μ t = ODE.stieltjesCumul 0 1 d.μ s := fun s hs t ht ↦ by
    rcases le_total s t with hst | hts
    · have hsub_st := ODE.stieltjesCumul_sub d.μ (hsub_01 hs).1 hst
      rw [hmeas0 (Ioc s t) measurableSet_Ioc
        (fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.trans_lt ht.2⟩)] at hsub_st
      linarith
    · have hsub_ts := ODE.stieltjesCumul_sub d.μ (hsub_01 ht).1 hts
      rw [hmeas0 (Ioc t s) measurableSet_Ioc
        (fun x hx ↦ ⟨ht.1.trans hx.1, hx.2.trans_lt hs.2⟩)] at hsub_ts
      linarith
  have hcum_inf : ContDiffOn ℝ (⊤ : ℕ∞) (ODE.stieltjesCumul 0 1 d.μ) (Ioo α β) := by
    let m := (α + β) / 2
    have hm : m ∈ Ioo α β := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    exact (contDiffOn_const (c := ODE.stieltjesCumul 0 1 d.μ m)).congr fun t ht ↦ hconst m hm t ht
  exact ⟨hmeas0, hconst, hcum_inf, hy_inf, hz_inf,
    fun t ht ↦ by simpa using hy_ode t ht, fun t ht ↦ by simpa using hz_ode t ht⟩

/-- **`Lemma smty`** (`\label{smty}`, lines 840–879): on any open
subinterval `(\alpha, \beta) \subseteq \{t \in [0, 1] : y(t)^2 + z(t)^2 = 1\}`, `\mu` has
continuous nonpositive density `q(t) = a^2 + b^2 - 2\eta + 2(\eta - \xi)y(t)^2`, the cumulative
function `ODE.stieltjesCumul 0 1 d.μ` and `y, z` are `C^\infty`, and `y` solves
`y'' + (\xi + a^2 + b^2 - 2\eta) y + 2(\eta - \xi) y^3 = 0`. -/
theorem limitingEigenpair_smooth_nls_on_Ioo_eq_one {r : ℝ} (d : LimitingEigenpair r)
    {α β : ℝ} (hαβ : α < β) (hsub : Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | d.y t ^ 2 + d.z t ^ 2 = 1}) :
    let q₁ : ℝ → ℝ := fun t ↦ d.a ^ 2 + d.b ^ 2 - 2 * d.η + 2 * (d.η - d.ξ) * d.y t ^ 2
    (∀ S, MeasurableSet S → S ⊆ Ioo α β →
      d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = ∫ s in S, q₁ s) ∧
      ContDiffOn ℝ ∞ (ODE.stieltjesCumul 0 1 d.μ) (Ioo α β) ∧
      (∀ t ∈ Ioo α β, deriv (ODE.stieltjesCumul 0 1 d.μ) t = q₁ t) ∧
      ContDiffOn ℝ ∞ d.y (Ioo α β) ∧ ContDiffOn ℝ ∞ d.z (Ioo α β) ∧
      (∀ t ∈ Ioo α β,
        deriv (deriv d.y) t + (d.ξ + d.a ^ 2 + d.b ^ 2 - 2 * d.η) * d.y t +
          2 * (d.η - d.ξ) * d.y t ^ 3 = 0) ∧
      (∀ t ∈ Ioo α β, q₁ t ≤ 0) := by
  intro q₁
  let u : ℝ → ℝ := fun t ↦ d.y t ^ 2 + d.z t ^ 2
  let h : ℝ → ℝ := fun t ↦ 2 * d.a ^ 2 + 2 * d.b ^ 2 - 4 * d.ξ * d.y t ^ 2 - 4 * d.η * d.z t ^ 2
  have hsub_01 : Ioo α β ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_zero_one_of_subset_Icc hsub
  have hq₁_c : ContinuousOn q₁ (Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul (d.hy_mde.continuousOn_y.pow 2))
  have hq₁_eq_h : ∀ t ∈ Ioo α β, q₁ t = (1 / 2 : ℝ) * h t := fun t ht ↦ by
    have hu1 : d.y t ^ 2 + d.z t ^ 2 = 1 := (hsub ht).2
    dsimp [q₁, h]; linear_combination 2 * d.η * hu1
  have hdu_zero : ∀ t ∈ Ioo α β, d.du t = 0 := fun t ht ↦ by
    have hd := ODE.hasDerivWithinAt_right_of_isMeasureDiffEqSol d.hu_mde (hsub_01 ht)
    have hd0 : HasDerivWithinAt u 0 (Ici t) t := by
      refine (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr_of_eventuallyEq ?_ (hsub ht).2
      filter_upwards [Ico_mem_nhdsGE ht.2] with s hs
      exact (hsub ⟨ht.1.trans_le hs.1, hs.2⟩).2
    linarith [hd.derivWithin (uniqueDiffWithinAt_Ici t), hd0.derivWithin (uniqueDiffWithinAt_Ici t)]
  have hμ_Ioc : ∀ t₀ t : ℝ, t₀ ∈ Ioo α β → t ∈ Ioo α β → t₀ ≤ t →
      d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t₀ t} = ∫ s in t₀..t, q₁ s := by
    intro t₀ t ht₀ ht hle
    have hd_sub := d.hu_mde.dy_sub_eq (hsub_01 ht₀).1 (hsub_01 ht).2.le hle
    change d.du t = d.du t₀ - ODE.mdeIntegral ((2 : ℝ) • d.μ) u (Ioc t₀ t) + ∫ s in t₀..t, h s
      at hd_sub
    rw [hdu_zero t ht, hdu_zero t₀ ht₀, ODE.mdeIntegral_smul] at hd_sub
    have hm_u : ODE.mdeIntegral d.μ u (Ioc t₀ t) = d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t₀ t} := by
      rw [ODE.mdeIntegral_congr_fun d.μ measurableSet_Ioc fun s hs ↦
          (hsub ⟨ht₀.1.trans_le hs.2.1.le, hs.2.2.trans_lt ht.2⟩).2,
        mdeIntegral_eq_neg_integral_negPart d.hμ_nonpos]
      change -∫ x in {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t₀ t}, (1 : ℝ)
          ∂d.μ.toSignedMeasure.toJordanDecomposition.negPart =
        d.μ (Subtype.val ⁻¹' Ioc t₀ t)
      rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurable_subtype_coe measurableSet_Ioc),
        setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [hm_u] at hd_sub
    have hint_eq : ∫ s in t₀..t, q₁ s = (1 / 2 : ℝ) * ∫ s in t₀..t, h s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hle] at hs
        exact hq₁_eq_h s ⟨ht₀.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    linarith
  obtain ⟨hmeas, hy_inf, hz_inf, hy_ode, _, hq₁_np⟩ :=
    limitingEigenpair_smooth_on_Ioo_of_density d hαβ hsub_01 hq₁_c
      (fun _ hf ↦ contDiffOn_const.add (contDiffOn_const.mul (hf.pow 2))) hμ_Ioc
  have hcum_deriv : ∀ t ∈ Ioo α β, HasDerivAt (ODE.stieltjesCumul 0 1 d.μ) (q₁ t) t := by
    intro t ht
    let t₀ : ℝ := (α + t) / 2
    have ht₀ : t₀ ∈ Ioo α β := ⟨by dsimp [t₀]; linarith [ht.1], by dsimp [t₀]; linarith [ht.2]⟩
    have ht₀_lt : t₀ < t := by dsimp [t₀]; linarith [ht.1]
    have hq_ii : IntervalIntegrable q₁ volume 0 1 := hq₁_c.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hq_ii.mono_set (by
        rw [uIcc_of_le ht₀_lt.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (hsub_01 ht₀).1.le (hsub_01 ht).2.le))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hq_ii).aestronglyMeasurable
        (isOpen_Ioo.mem_nhds (hsub_01 ht)))
      (hq₁_c.continuousAt (Icc_mem_nhds (hsub_01 ht).1 (hsub_01 ht).2))
    refine (hftc.const_add (ODE.stieltjesCumul 0 1 d.μ t₀)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht₀_lt, ht.2⟩] with s hs
    have hsI : s ∈ Ioo α β := ⟨ht₀.1.trans hs.1, hs.2⟩
    have hsub_cum := ODE.stieltjesCumul_sub d.μ (hsub_01 ht₀).1 hs.1.le
    rw [hμ_Ioc t₀ s ht₀ hsI hs.1.le] at hsub_cum
    linarith
  have hq₁_inf : ContDiffOn ℝ (⊤ : ℕ∞) q₁ (Ioo α β) :=
    contDiffOn_const.add (contDiffOn_const.mul (hy_inf.pow 2))
  have hcum_inf : ContDiffOn ℝ (⊤ : ℕ∞) (ODE.stieltjesCumul 0 1 d.μ) (Ioo α β) := by
    rw [contDiffOn_infty]
    intro n
    have hsucc : ContDiffOn ℝ (n + 1) (ODE.stieltjesCumul 0 1 d.μ) (Ioo α β) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦ (hcum_deriv t ht).differentiableAt.differentiableWithinAt,
        fun hc ↦ by simp at hc,
        (contDiffOn_infty.mp hq₁_inf n).congr
          fun t ht ↦ (hcum_deriv t ht).deriv⟩
    exact hsucc.of_le (by norm_cast; omega)
  refine ⟨hmeas, hcum_inf, fun t ht ↦ (hcum_deriv t ht).deriv, hy_inf, hz_inf,
    fun t ht ↦ ?_, hq₁_np⟩
  have h1 := hy_ode t ht
  dsimp [q₁] at h1
  linear_combination h1

end

end

end Papers.arxiv_2603_06019
