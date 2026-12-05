module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.NumberTheory.Real.Irrational

/-!
# Uniqueness for Vanishing Box Integrals on the Upper Half-Plane

This module formalizes Lemma 4.1 (`\label{lem:boxunique}`) of Guangfu Cao, Li He, and
Shuqing Zhang, *Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):
if $F \in L^\infty(\mathbb{H})$ has vanishing integral over every Carleson-type rectangle
$(x - h, x + h) \times (0, h)$ ($x \in \mathbb{R}$, $h > 0$), then $F = 0$ almost everywhere
on $\mathbb{H} = \mathbb{R} \times (0, \infty)$.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 4 (`\label{lem:boxunique}`, `\label{eq:zerobox}`, `\label{eq:heightlip}`,
    `\label{eq:longmean}`): `boxHeightIntegral`, `ae_integrableOn_boxHeightIntegral`,
    `ae_norm_boxHeightIntegral_le`, `ae_norm_boxHeightIntegral_sub_le`,
    `boxHeightIntegral_ae_add_two_mul`, `setIntegral_boxHeightIntegral_Ioc_eq_zero`,
    `boxFourierCoeff`, `boxFourierCoeff_eq_zero_of_box_integral_eq_zero`,
    `ae_boxHeightIntegral_eq_zero_of_box_integral_eq_zero`, `ae_eq_zero_of_box_integral_eq_zero`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_24614

/-! ### 1. Vertical Height Integrals and Lipschitz Bounds -/

/-- Vertical height integral $G_h(x) = \int_0^h F(x, t)\,\mathrm{d}t$. -/
@[expose] def boxHeightIntegral (F : Lp ℂ ∞ upperHalfPlaneMeasure) (h : ℝ) (x : ℝ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (x, t)
theorem boxHeightIntegral_def (F : Lp ℂ ∞ upperHalfPlaneMeasure) (h x : ℝ) :
    boxHeightIntegral F h x = ∫ t in Ioc (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (x, t) := rfl
@[simp] theorem boxHeightIntegral_apply (F : Lp ℂ ∞ upperHalfPlaneMeasure) (h x : ℝ) :
    boxHeightIntegral F h x = ∫ t in Ioc (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (x, t) := rfl

private lemma upperHalfPlaneMeasure_eq_prod :
    upperHalfPlaneMeasure = (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [upperHalfPlaneMeasure_def, upperHalfPlaneSet_def, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ]
private lemma volume_restrict_Ioc_real {a b : ℝ} (hab : a ≤ b) :
    (volume.restrict (Ioc a b)).real univ = b - a := by
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma norm_setIntegral_Ioc_le_of_ae_le {f : ℝ → ℂ} {a b : ℝ} (C : ℝ) (hab : a ≤ b)
    (hint : IntegrableOn f (Ioc a b)) (hbdd : ∀ᵐ x : ℝ ∂volume.restrict (Ioc a b), ‖f x‖ ≤ C) :
    ‖∫ x in Ioc a b, f x‖ ≤ C * (b - a) := by
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint.norm (integrable_const C) hbdd).trans_eq ?_)
  simp [volume_restrict_Ioc_real hab, smul_eq_mul, mul_comm]

private lemma setIntegral_Ioc_split {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hint1 : IntegrableOn f (Ioc a b) volume) (hint2 : IntegrableOn f (Ioc b c) volume) :
    (∫ x in Ioc a c, f x) = (∫ x in Ioc a b, f x) + ∫ x in Ioc b c, f x := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    setIntegral_union (μ := volume) (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2]

private lemma isFiniteMeasure_restrict_of_lt_top {s : Set ℝ} (hs : volume s < ⊤) :
    IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩

/-- For a.e. `x : ℝ`, the vertical slice `t ↦ F (x, t)` is bounded by `‖F‖` a.e. on `(0, ∞)`. -/
theorem ae_horiz_norm_le_upperHalfPlane (F : Lp ℂ ∞ upperHalfPlaneMeasure) :
    ∀ᵐ x : ℝ, ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖(F : ℝ × ℝ → ℂ) (x, t)‖ ≤ ‖F‖ := by
  have h : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))),
      ‖(F : ℝ × ℝ → ℂ) p‖ ≤ ‖F‖ := by
    rw [← upperHalfPlaneMeasure_eq_prod]; exact Lp.ae_norm_le_norm_top F
  exact Measure.ae_ae_of_ae_prod h

private lemma integrableOn_slice_Ioc_of_ae_norm_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) {x : ℝ}
    (hx : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖(F : ℝ × ℝ → ℂ) (x, t)‖ ≤ ‖F‖) (h : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (F : ℝ × ℝ → ℂ) (x, t)) (Ioc (0 : ℝ) h) := by
  have := isFiniteMeasure_restrict_of_lt_top (measure_Ioc_lt_top (a := (0 : ℝ)) (b := h))
  have hsm : StronglyMeasurable (fun t : ℝ ↦ (F : ℝ × ℝ → ℂ) (x, t)) :=
    (Lp.stronglyMeasurable F).comp_measurable (measurable_const.prodMk measurable_id)
  exact (integrable_const ‖F‖).mono' hsm.aestronglyMeasurable
    (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hx)

private lemma norm_boxHeightIntegral_le_of_ae_norm_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) {x : ℝ}
    (hx : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖(F : ℝ × ℝ → ℂ) (x, t)‖ ≤ ‖F‖)
    {h : ℝ} (hh : 0 ≤ h) : ‖boxHeightIntegral F h x‖ ≤ ‖F‖ * h := by
  simpa [boxHeightIntegral_apply] using norm_setIntegral_Ioc_le_of_ae_le ‖F‖ hh
    (integrableOn_slice_Ioc_of_ae_norm_le F hx h)
    (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hx)

private lemma boxHeightIntegral_sub_of_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) {x : ℝ}
    (hx : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖(F : ℝ × ℝ → ℂ) (x, t)‖ ≤ ‖F‖)
    {h k : ℝ} (hh : 0 ≤ h) (hhk : h ≤ k) :
    boxHeightIntegral F k x - boxHeightIntegral F h x =
      ∫ t in Ioc h k, (F : ℝ × ℝ → ℂ) (x, t) := by
  have hint_k := integrableOn_slice_Ioc_of_ae_norm_le F hx k
  simp only [boxHeightIntegral_apply]
  rw [setIntegral_Ioc_split hh hhk (hint_k.mono_set (Ioc_subset_Ioc_right hhk))
    (hint_k.mono_set (Ioc_subset_Ioc_left hh)), add_sub_cancel_left]

private lemma norm_boxHeightIntegral_sub_le_of_ae_norm_le
    (F : Lp ℂ ∞ upperHalfPlaneMeasure) {x : ℝ}
    (hx : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖(F : ℝ × ℝ → ℂ) (x, t)‖ ≤ ‖F‖)
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    ‖boxHeightIntegral F h x - boxHeightIntegral F k x‖ ≤ ‖F‖ * |h - k| := by
  have hle : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      ‖boxHeightIntegral F b x - boxHeightIntegral F a x‖ ≤ ‖F‖ * (b - a) := fun ha hab ↦ by
    rw [boxHeightIntegral_sub_of_le F hx ha hab]
    exact norm_setIntegral_Ioc_le_of_ae_le ‖F‖ hab
      ((integrableOn_slice_Ioc_of_ae_norm_le F hx _).mono_set (Ioc_subset_Ioc_left ha))
      (ae_mono (Measure.restrict_mono (fun _ (ht : _ ∈ Ioc _ _) ↦ lt_of_le_of_lt ha ht.1)
        le_rfl) hx)
  rcases le_total h k with hhk | hkh
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hhk)]; exact hle hh hhk
  · rw [abs_of_nonneg (sub_nonneg.mpr hkh)]; exact hle hk hkh

/-- For a.e. `x : ℝ`, `t ↦ F (x, t)` is integrable on `Ioc 0 h` for every `h > 0`. -/
theorem ae_integrableOn_boxHeightIntegral (F : Lp ℂ ∞ upperHalfPlaneMeasure) :
    ∀ᵐ x : ℝ, ∀ h : ℝ, 0 < h →
      IntegrableOn (fun t : ℝ ↦ (F : ℝ × ℝ → ℂ) (x, t)) (Ioc (0 : ℝ) h) :=
  (ae_horiz_norm_le_upperHalfPlane F).mono fun _ hx h _ ↦
    integrableOn_slice_Ioc_of_ae_norm_le F hx h

/-- Uniform slice bound `‖boxHeightIntegral F h x‖ ≤ ‖F‖ * h` for a.e. `x : ℝ` and all `h > 0`. -/
theorem ae_norm_boxHeightIntegral_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) :
    ∀ᵐ x : ℝ, ∀ h : ℝ, 0 < h → ‖boxHeightIntegral F h x‖ ≤ ‖F‖ * h :=
  (ae_horiz_norm_le_upperHalfPlane F).mono fun _ hx _ hh ↦
    norm_boxHeightIntegral_le_of_ae_norm_le F hx hh.le

/-- Height-Lipschitz bound (`\label{eq:heightlip}`)
`‖boxHeightIntegral F h x - boxHeightIntegral F k x‖ ≤ ‖F‖ * |h - k|` for a.e. `x : ℝ` and all
`h, k > 0`. -/
theorem ae_norm_boxHeightIntegral_sub_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) :
    ∀ᵐ x : ℝ, ∀ h k : ℝ, 0 < h → 0 < k →
      ‖boxHeightIntegral F h x - boxHeightIntegral F k x‖ ≤ ‖F‖ * |h - k| :=
  (ae_horiz_norm_le_upperHalfPlane F).mono fun _ hx _ _ hh hk ↦
    norm_boxHeightIntegral_sub_le_of_ae_norm_le F hx hh.le hk.le

private lemma locallyIntegrable_of_stronglyMeasurable_ae_bound {f : ℝ → ℂ}
    (hsm : StronglyMeasurable f) {C : ℝ} (hbdd : ∀ᵐ x : ℝ, ‖f x‖ ≤ C) :
    LocallyIntegrable f volume := fun z ↦ by
  have := isFiniteMeasure_restrict_of_lt_top (measure_Ioo_lt_top (a := z - 1) (b := z + 1))
  exact ⟨Ioo (z - 1) (z + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (integrable_const C).mono' hsm.aestronglyMeasurable (ae_restrict_of_ae hbdd)⟩

private lemma locallyIntegrable_boxHeightIntegral (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    {h : ℝ} (hh : 0 < h) : LocallyIntegrable (boxHeightIntegral F h) volume :=
  locallyIntegrable_of_stronglyMeasurable_ae_bound
    ((Lp.stronglyMeasurable F).integral_prod_right')
    ((ae_norm_boxHeightIntegral_le F).mono fun _ hx ↦ hx h hh)

private lemma ae_tendsto_half_ball_average {f : ℝ → ℂ} (hloc : LocallyIntegrable f volume) :
    ∀ᵐ y : ℝ, Tendsto (fun δ : ℝ ↦ ⨍ u in closedBall (y + δ / 2) (δ / 2), f u)
      (𝓝[>] 0) (𝓝 (f y)) := by
  have h0 : Tendsto (fun δ : ℝ ↦ δ / 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) / 2)) :=
    (by fun_prop : Continuous fun δ : ℝ ↦ δ / 2).continuousAt.tendsto
  rw [zero_div] at h0
  have hδ : Tendsto (fun δ : ℝ ↦ δ / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact half_pos (mem_Ioi.mp hδ))
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hloc 1] with y hy
  refine hy (fun δ ↦ y + δ / 2) (fun δ ↦ δ / 2) hδ ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [one_mul, mem_closedBall, Real.dist_eq, show y - (y + δ / 2) = -(δ / 2) by ring,
    abs_neg, abs_of_pos (half_pos (mem_Ioi.mp hδ))]

/-! ### 2. Periodicity, Zero Mean, and Vanishing Fourier Coefficients -/

private lemma intervalIntegral_boxHeightIntegral_eq_zero
    {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : ∀ x : ℝ, ∀ h > 0, ∫ u in Ioo (x - h) (x + h),
      ∫ t in Ioo (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (u, t) ∂volume ∂volume = 0)
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ u in (x - h)..(x + h), boxHeightIntegral F h u = 0 := by
  rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hinner : ∀ u : ℝ, boxHeightIntegral F h u =
      ∫ t in Ioo (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (u, t) := fun u ↦ by
    rw [boxHeightIntegral_apply, setIntegral_congr_set Ioo_ae_eq_Ioc]
  simp_rw [hinner]; exact hF x h hh

/-- For fixed `h > 0`, vanishing box integrals imply `boxHeightIntegral F h` is a.e.
`2 * h`-periodic. -/
theorem boxHeightIntegral_ae_add_two_mul
    {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : ∀ x : ℝ, ∀ h > 0, ∫ u in Ioo (x - h) (x + h),
      ∫ t in Ioo (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (u, t) ∂volume ∂volume = 0)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ x : ℝ, boxHeightIntegral F h (x + 2 * h) = boxHeightIntegral F h x := by
  let g := boxHeightIntegral F h
  have hloc : LocallyIntegrable g volume := locallyIntegrable_boxHeightIntegral F hh
  have hint_ab : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hleb := ae_tendsto_half_ball_average hloc
  have hshift : ∀ᵐ x : ℝ, g (x + h) = g (x - h) := by
    filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hleb,
      (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae hleb] with x hxp hxm
    refine tendsto_nhds_unique (hxp.congr' ?_) hxm
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := mem_Ioi.mp hδ
    have hcb : ∀ y : ℝ, closedBall (y + δ / 2) (δ / 2) = Icc y (y + δ) := fun y ↦ by
      rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
    simp only [setAverage_eq, hcb]; congr 1
    · simp [Measure.real, Real.volume_Icc]
    · rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (by linarith)]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_ab (x - h) (x + h)) (hint_ab (x + h) (x + h + δ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_ab (x - h) (x - h + δ)) (hint_ab (x - h + δ) (x + h + δ))
      have hz2 : ∫ u in (x - h + δ)..(x + h + δ), g u = 0 := by
        have := intervalIntegral_boxHeightIntegral_eq_zero hF (x + δ) hh
        rwa [show x + δ - h = x - h + δ by ring, show x + δ + h = x + h + δ by ring] at this
      rw [intervalIntegral_boxHeightIntegral_eq_zero hF x hh, zero_add] at h1
      rw [hz2, add_zero] at h2; rw [h1, h2]
  filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hshift] with x hx
  rwa [show x + h + h = x + 2 * h by ring, show x + h - h = x by ring] at hx

/-- For fixed `h > 0`, vanishing box integrals imply `boxHeightIntegral F h` has zero mean on
`Ioc 0 (2 * h)`. -/
theorem setIntegral_boxHeightIntegral_Ioc_eq_zero
    {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : ∀ x : ℝ, ∀ h > 0, ∫ u in Ioo (x - h) (x + h),
      ∫ t in Ioo (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (u, t) ∂volume ∂volume = 0)
    {h : ℝ} (hh : 0 < h) :
    ∫ x in Ioc (0 : ℝ) (2 * h), boxHeightIntegral F h x = 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  simpa [show h - h = 0 by ring, show h + h = 2 * h by ring] using
    intervalIntegral_boxHeightIntegral_eq_zero hF h hh

private lemma ae_periodic_zsmul {g : ℝ → ℂ} {p : ℝ}
    (hp : ∀ᵐ x : ℝ, g (x + p) = g x) (n : ℤ) :
    ∀ᵐ x : ℝ, g (x + (n : ℝ) * p) = g x := by
  have hnat : ∀ k : ℕ, ∀ᵐ x : ℝ, g (x + (k : ℝ) * p) = g x := fun k ↦ by
    induction k with | zero => exact Eventually.of_forall fun _ ↦ by simp | succ k ih =>
      filter_upwards [hp, (measurePreserving_add_right volume p).quasiMeasurePreserving.ae ih]
        with x hx1 hx2
      push_cast; rw [show x + ((k : ℝ) + 1) * p = x + p + (k : ℝ) * p by ring, hx2, hx1]
  cases n with | ofNat k => exact hnat k | negSucc k =>
    let q : ℝ := (-(k + 1 : ℕ) : ℝ) * p
    filter_upwards [(measurePreserving_add_right volume q).quasiMeasurePreserving.ae (hnat (k + 1))]
      with x hx
    rw [show x + q + ((k + 1 : ℕ) : ℝ) * p = x by dsimp [q]; ring] at hx
    rw [show x + (Int.negSucc k : ℝ) * p = x + q by dsimp [q]; push_cast; ring]; exact hx.symm

/-- The `m`-th Fourier coefficient
$c_m(h) = \frac{1}{2h} \int_0^{2h} G_h(x) e^{-im\pi x/h}\,\mathrm{d}x$
of `boxHeightIntegral F h`. -/
@[expose] def boxFourierCoeff (F : Lp ℂ ∞ upperHalfPlaneMeasure) (h : ℝ) (m : ℤ) : ℂ :=
  ((2 * h)⁻¹ : ℂ) * ∫ x in Ioc (0 : ℝ) (2 * h),
    boxHeightIntegral F h x * Complex.exp (-(m : ℂ) * Real.pi * (x : ℂ) / (h : ℂ) * Complex.I)

theorem boxFourierCoeff_def (F : Lp ℂ ∞ upperHalfPlaneMeasure) (h : ℝ) (m : ℤ) :
    boxFourierCoeff F h m = ((2 * h)⁻¹ : ℂ) * ∫ x in Ioc (0 : ℝ) (2 * h), boxHeightIntegral F h x *
      Complex.exp (-(m : ℂ) * Real.pi * (x : ℂ) / (h : ℂ) * Complex.I) := rfl

@[simp] theorem boxFourierCoeff_apply (F : Lp ℂ ∞ upperHalfPlaneMeasure) (h : ℝ) (m : ℤ) :
    boxFourierCoeff F h m = ((2 * h)⁻¹ : ℂ) * ∫ x in Ioc (0 : ℝ) (2 * h), boxHeightIntegral F h x *
      Complex.exp (-(m : ℂ) * Real.pi * (x : ℂ) / (h : ℂ) * Complex.I) := rfl

/-- Identification of `boxFourierCoeff F h m` with Mathlib's `fourierCoeffOn` on `Ioc 0 (2 * h)`. -/
theorem boxFourierCoeff_eq_fourierCoeffOn (F : Lp ℂ ∞ upperHalfPlaneMeasure) {h : ℝ} (hh : 0 < h)
    (m : ℤ) :
    boxFourierCoeff F h m =
      fourierCoeffOn (by linarith : (0 : ℝ) < 2 * h) (boxHeightIntegral F h) m := by
  have h2h : (0 : ℝ) < 2 * h := by linarith
  rw [boxFourierCoeff_apply, fourierCoeffOn_eq_integral (boxHeightIntegral F h) m h2h,
    sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, intervalIntegral.integral_of_le h2h.le]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm, fourier_coe_apply]; congr 2; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']

private lemma block_integral_exp_shift {g : ℝ → ℂ} {p : ℝ}
    (hg_per : ∀ᵐ x : ℝ, g (x + p) = g x) (lam : ℝ) (n : ℤ) :
    (∫ x in Ioc ((n : ℝ) * p) (((n : ℝ) + 1) * p),
      g x * Complex.exp (-((lam * x : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((lam * ((n : ℝ) * p) : ℝ) : ℂ) * Complex.I) *
        ∫ y in Ioc (0 : ℝ) p, g y * Complex.exp (-((lam * y : ℝ) : ℂ) * Complex.I) := by
  have hpre : (fun y : ℝ ↦ y + (n : ℝ) * p) ⁻¹' Ioc ((n : ℝ) * p) (((n : ℝ) + 1) * p) =
      Ioc (0 : ℝ) p := by
    ext y; simp only [mem_preimage, mem_Ioc]; constructor <;> intro hy <;> constructor <;> linarith
  nth_rw 1 [← hpre]
  rw [← (measurePreserving_add_right volume ((n : ℝ) * p)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) _ _, ← integral_const_mul]
  refine setIntegral_congr_ae (measurableSet_Ioc.preimage (measurable_id.add_const _)) ?_
  filter_upwards [ae_periodic_zsmul hg_per n] with y hy _
  rw [hy, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma symm_block_integral_eq_sum {f : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : ∀ a b : ℝ, IntegrableOn f (Ioc a b)) (N : ℕ) :
    (∫ x in Ioc (-((N : ℝ) * p)) ((N : ℝ) * p), f x) =
      (∑ ν ∈ Finset.range N, ∫ x in Ioc ((↑(-((ν + 1 : ℕ) : ℤ)) : ℝ) * p)
        (((↑(-((ν + 1 : ℕ) : ℤ)) : ℝ) + 1) * p), f x) +
      ∑ ν ∈ Finset.range N, ∫ x in Ioc (((ν : ℤ) : ℝ) * p) ((((ν : ℤ) : ℝ) + 1) * p), f x := by
  have hpos : ∀ M : ℕ, (∫ x in Ioc (0 : ℝ) ((M : ℝ) * p), f x) = ∑ ν ∈ Finset.range M,
      ∫ x in Ioc (((ν : ℤ) : ℝ) * p) ((((ν : ℤ) : ℝ) + 1) * p), f x := fun M ↦ by
    induction M with | zero => simp | succ M ih =>
      rw [setIntegral_Ioc_split (mul_nonneg (Nat.cast_nonneg M) hp.le) (by push_cast; nlinarith)
        (hf _ _) (hf _ _), ih, Finset.sum_range_succ]; congr 2; push_cast; ring
  have hneg : ∀ M : ℕ, (∫ x in Ioc (-((M : ℝ) * p)) (0 : ℝ), f x) = ∑ ν ∈ Finset.range M,
      ∫ x in Ioc ((↑(-((ν + 1 : ℕ) : ℤ)) : ℝ) * p)
        (((↑(-((ν + 1 : ℕ) : ℤ)) : ℝ) + 1) * p), f x := fun M ↦ by
    induction M with | zero => simp | succ M ih =>
      rw [setIntegral_Ioc_split (by push_cast; nlinarith)
        (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg M) hp.le)) (hf _ _) (hf _ _),
        ih, Finset.sum_range_succ, add_comm]; congr 2; push_cast; ring
  have h0 : (0 : ℝ) ≤ (N : ℝ) * p := mul_nonneg (Nat.cast_nonneg N) hp.le
  rw [setIntegral_Ioc_split (neg_nonpos.mpr h0) h0 (hf _ _) (hf _ _), hneg N, hpos N]

private lemma integrableOn_boxHeightIntegral_mul_exp (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    {p : ℝ} (hp : 0 < p) (lam : ℝ) (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦
      boxHeightIntegral F p x * Complex.exp (-((lam * x : ℝ) : ℂ) * Complex.I)) (Ioc a b) :=
  (((locallyIntegrable_boxHeightIntegral F hp).integrableOn_isCompact
    isCompact_Icc).mul_continuousOn (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-((lam * x : ℝ) : ℂ) * Complex.I)).continuousOn isCompact_Icc).mono_set
    Ioc_subset_Icc_self

private lemma norm_exp_neg_mul_I (θ : ℝ) : ‖Complex.exp (-((θ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  rw [show -((θ : ℝ) : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_geom_sum_le_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) (N : ℕ) :
    ‖∑ ν ∈ Finset.range N, ω ^ ν‖ ≤ 2 / ‖ω - 1‖ := by
  have hpos : 0 < ‖ω - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω1)
  exact (eq_div_of_mul_eq hpos.ne' (by rw [← norm_mul, geom_sum_mul])).trans_le <|
    (div_le_div_iff_of_pos_right hpos).mpr <|
      (norm_sub_le _ _).trans (by rw [norm_pow, hω, one_pow, norm_one]; norm_num)

private lemma tendsto_longMean_of_symm_block_bound {g : ℝ → ℂ} {p C B₀ : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀)
    (hint : ∀ a b : ℝ, IntegrableOn g (Ioc a b)) (hbdd : ∀ᵐ x : ℝ, ‖g x‖ ≤ C)
    (hsymm : ∀ N : ℕ, ‖∫ x in Ioc (-((N : ℝ) * p)) ((N : ℝ) * p), g x‖ ≤ B₀) :
    Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) * ∫ x in Ioc (-T) T, g x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let B : ℝ := B₀ + 2 * C * p; have hB : 0 ≤ B := by positivity
  refine ⟨max p (B / ε + 1), fun T hT ↦ ?_⟩
  have hTpos : 0 < T := hp.trans_le ((le_max_left _ _).trans hT)
  let N : ℕ := ⌊T / p⌋₊
  have hNp_le : (N : ℝ) * p ≤ T := (mul_le_mul_of_nonneg_right
    (Nat.floor_le (div_nonneg hTpos.le hp.le)) hp.le).trans_eq (div_mul_cancel₀ T hp.ne')
  have hT_lt : T < ((N : ℝ) + 1) * p := (div_mul_cancel₀ T hp.ne').symm.trans_lt
    (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (T / p)) hp)
  have h0 : (0 : ℝ) ≤ (N : ℝ) * p := mul_nonneg (Nat.cast_nonneg N) hp.le
  rw [dist_zero_right, norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    setIntegral_Ioc_split (by linarith) ((neg_nonpos.mpr h0).trans (h0.trans hNp_le))
      (hint _ _) (hint _ _),
    setIntegral_Ioc_split ((neg_nonpos.mpr h0).trans h0) hNp_le (hint _ _) (hint _ _)]
  have htot : ‖(∫ x in Ioc (-T) (-((N : ℝ) * p)), g x) +
      ((∫ x in Ioc (-((N : ℝ) * p)) ((N : ℝ) * p), g x) +
        (∫ x in Ioc ((N : ℝ) * p) T, g x))‖ ≤ B :=
    ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans <|
      (add_le_add (norm_setIntegral_Ioc_le_of_ae_le C (by linarith) (hint _ _)
          (ae_restrict_of_ae hbdd))
        (add_le_add (hsymm N) (norm_setIntegral_Ioc_le_of_ae_le C hNp_le (hint _ _)
          (ae_restrict_of_ae hbdd)))).trans (by dsimp [B]; nlinarith)
  calc (2 * T)⁻¹ * _ ≤ (2 * T)⁻¹ * B := mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ B / T := (div_eq_inv_mul B T).symm ▸
        mul_le_mul_of_nonneg_right (inv_anti₀ hTpos (by linarith)) hB
    _ < ε := by
        have hT3 : B / ε < T := by linarith [(le_max_right p (B / ε + 1)).trans hT]
        rw [div_lt_iff₀ hTpos]; rw [div_lt_iff₀ hε] at hT3; nlinarith

private lemma tendsto_longMean_same_period (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    {h : ℝ} (hh : 0 < h)
    (hper : ∀ᵐ x : ℝ, boxHeightIntegral F h (x + 2 * h) = boxHeightIntegral F h x) (m : ℤ) :
    Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) * ∫ x in Ioc (-T) T, boxHeightIntegral F h x *
      Complex.exp (-(((m : ℝ) * Real.pi / h * x : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (boxFourierCoeff F h m)) := by
  let p : ℝ := 2 * h; have hp : 0 < p := by positivity
  let lam : ℝ := (m : ℝ) * Real.pi / h
  let f : ℝ → ℂ := fun x ↦ boxHeightIntegral F h x * Complex.exp (-((lam * x : ℝ) : ℂ) * Complex.I)
  have hI0 : (∫ y in Ioc (0 : ℝ) p, f y) = (p : ℂ) * boxFourierCoeff F h m := by
    rw [boxFourierCoeff_apply]
    have hp_eq : (p : ℂ) = 2 * (h : ℂ) := by dsimp [p]; push_cast; ring
    rw [← hp_eq, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), one_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    dsimp only [f, lam]; congr 2; push_cast; ring
  have hblock : ∀ j : ℤ, (∫ x in Ioc ((j : ℝ) * p) (((j : ℝ) + 1) * p), f x) =
      (p : ℂ) * boxFourierCoeff F h m := fun j ↦ by
    dsimp only [p, f]; rw [block_integral_exp_shift hper lam j, ← hI0]
    have harg : -((lam * ((j : ℝ) * (2 * h)) : ℝ) : ℂ) * Complex.I =
        (-(m * j) : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [lam]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hint_all := integrableOn_boxHeightIntegral_mul_exp F hh lam
  let g : ℝ → ℂ := fun x ↦ f x - boxFourierCoeff F h m
  have hint_g : ∀ a b : ℝ, IntegrableOn g (Ioc a b) := fun a b ↦
    (hint_all a b).sub (integrableOn_const (by simp))
  have hzero : Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) * ∫ x in Ioc (-T) T, g x) atTop (𝓝 0) := by
    refine tendsto_longMean_of_symm_block_bound hp (C := ‖F‖ * h + ‖boxFourierCoeff F h m‖)
      (by positivity) le_rfl hint_g ?_ fun N ↦ ?_
    · filter_upwards [ae_norm_boxHeightIntegral_le F] with x hx
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_mul, norm_exp_neg_mul_I, mul_one]; exact hx h hh
    · have hblock_g : ∀ j : ℤ, (∫ x in Ioc ((j : ℝ) * p) (((j : ℝ) + 1) * p), g x) = 0 := fun j ↦ by
        dsimp only [g]; rw [integral_sub (hint_all _ _) (integrableOn_const (by simp)), hblock j,
          integral_const, volume_restrict_Ioc_real (by linarith), add_mul, one_mul,
          add_sub_cancel_left, Complex.real_smul, sub_self]
      rw [symm_block_integral_eq_sum hp hint_g N]
      simp_rw [hblock_g, Finset.sum_const_zero, add_zero, norm_zero, le_rfl]
  refine (zero_add (boxFourierCoeff F h m) ▸ hzero.add_const (boxFourierCoeff F h m)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  dsimp only [g, f]
  rw [integral_sub (hint_all (-T) T) (integrableOn_const (by simp)), mul_sub, integral_const,
    volume_restrict_Ioc_real (by linarith), sub_neg_eq_add, ← two_mul, Complex.real_smul]
  push_cast; rw [← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne')),
    one_mul, sub_add_cancel]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  dsimp only [lam]; congr 3; push_cast; ring

private lemma tendsto_longMean_irrational_period (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    {h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hper : ∀ᵐ x : ℝ, boxHeightIntegral F k (x + 2 * k) = boxHeightIntegral F k x)
    {m : ℤ} (hm : m ≠ 0) (hirr : Irrational (k / h)) :
    Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) * ∫ x in Ioc (-T) T, boxHeightIntegral F k x *
      Complex.exp (-(((m : ℝ) * Real.pi / h * x : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let p : ℝ := 2 * k; have hp : 0 < p := by positivity
  let lam : ℝ := (m : ℝ) * Real.pi / h
  let f : ℝ → ℂ := fun x ↦ boxHeightIntegral F k x * Complex.exp (-((lam * x : ℝ) : ℂ) * Complex.I)
  let ω : ℂ := Complex.exp (-((lam * p : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := norm_exp_neg_mul_I (lam * p)
  have hω_ne : ω ≠ 1 := by
    intro hω1; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hω1
    have hre : lam * p = -((n : ℝ) * (2 * Real.pi)) := by
      have hmulI := congr_arg (fun z : ℂ ↦ z * Complex.I) hn
      simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg] at hmulI
      exact_mod_cast hmulI
    have hrat : k / h = (((-n : ℤ) : ℚ) : ℝ) / ((m : ℚ) : ℝ) := by
      dsimp [lam, p] at hre; push_cast
      field_simp [hh.ne', Int.cast_ne_zero.mpr hm, Real.pi_ne_zero] at hre ⊢; linarith
    exact hirr ⟨(-n : ℤ) / (m : ℚ), by rw [Rat.cast_div]; exact hrat.symm⟩
  have hωinv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
  have hωinv_sub : ‖ω⁻¹ - 1‖ = ‖ω - 1‖ := by
    have hω0 : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω_norm; norm_num at hω_norm
    rw [show ω⁻¹ - 1 = -(ω⁻¹ * (ω - 1)) by field_simp [hω0]; ring,
      norm_neg, norm_mul, hωinv_norm, one_mul]
  let I₀ : ℂ := ∫ y in Ioc (0 : ℝ) p, f y
  have hint_all := integrableOn_boxHeightIntegral_mul_exp F hk lam
  have hI₀_norm : ‖I₀‖ ≤ ‖F‖ * k * p := by
    refine (norm_setIntegral_Ioc_le_of_ae_le (‖F‖ * k) hp.le (hint_all 0 p) ?_).trans_eq (by ring)
    filter_upwards [ae_restrict_of_ae (ae_norm_boxHeightIntegral_le F)] with x hx
    dsimp [f]; rw [norm_mul, norm_exp_neg_mul_I, mul_one]; exact hx k hk
  refine tendsto_longMean_of_symm_block_bound hp (C := ‖F‖ * k)
    (B₀ := (4 / ‖ω - 1‖) * (‖F‖ * k * p)) (by positivity) (by positivity) hint_all ?_ fun N ↦ ?_
  · filter_upwards [ae_norm_boxHeightIntegral_le F] with x hx
    rw [norm_mul, norm_exp_neg_mul_I, mul_one]; exact hx k hk
  · have hpos_blk : ∀ ν : ℕ,
        (∫ x in Ioc (((ν : ℤ) : ℝ) * p) ((((ν : ℤ) : ℝ) + 1) * p), f x) = ω ^ ν * I₀ := fun ν ↦ by
      dsimp only [f, I₀]; rw [block_integral_exp_shift hper lam (ν : ℤ)]
      congr 1; dsimp [ω, p]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hneg_blk : ∀ ν : ℕ,
        (∫ x in Ioc ((↑(-((ν + 1 : ℕ) : ℤ)) : ℝ) * p)
          (((↑(-((ν + 1 : ℕ) : ℤ)) : ℝ) + 1) * p), f x) = (ω⁻¹) ^ (ν + 1) * I₀ := fun ν ↦ by
      dsimp only [f, I₀]; rw [block_integral_exp_shift hper lam (-((ν + 1 : ℕ) : ℤ))]
      congr 1; dsimp [ω, p]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hgn : ‖∑ ν ∈ Finset.range N, (ω⁻¹) ^ (ν + 1)‖ ≤ 2 / ‖ω - 1‖ := by
      rw [show (∑ ν ∈ Finset.range N, (ω⁻¹) ^ (ν + 1)) = ω⁻¹ * ∑ ν ∈ Finset.range N, (ω⁻¹) ^ ν by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ pow_succ' _ _,
        norm_mul, hωinv_norm, one_mul, ← hωinv_sub]
      exact norm_geom_sum_le_of_norm_eq_one hωinv_norm (fun h1 ↦ hω_ne (inv_eq_one.mp h1)) N
    rw [symm_block_integral_eq_sum hp hint_all N]
    dsimp only [f] at hneg_blk hpos_blk
    simp_rw [hneg_blk, hpos_blk]; rw [← Finset.sum_mul, ← Finset.sum_mul]
    calc _ ≤ ‖(∑ ν ∈ Finset.range N, (ω⁻¹) ^ (ν + 1)) * I₀‖ +
            ‖(∑ ν ∈ Finset.range N, ω ^ ν) * I₀‖ := norm_add_le _ _
      _ ≤ (2 / ‖ω - 1‖) * (‖F‖ * k * p) + (2 / ‖ω - 1‖) * (‖F‖ * k * p) := by
          rw [norm_mul, norm_mul]; gcongr; exact norm_geom_sum_le_of_norm_eq_one hω_norm hω_ne N
      _ = (4 / ‖ω - 1‖) * (‖F‖ * k * p) := by ring

/-- Every Fourier coefficient `boxFourierCoeff F h m` (`m : ℤ`, `h > 0`) vanishes under the
zero box integral hypothesis (`\label{eq:zerobox}`). -/
theorem boxFourierCoeff_eq_zero_of_box_integral_eq_zero
    {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : ∀ x : ℝ, ∀ h > 0, ∫ u in Ioo (x - h) (x + h),
      ∫ t in Ioo (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (u, t) ∂volume ∂volume = 0)
    {h : ℝ} (hh : 0 < h) (m : ℤ) :
    boxFourierCoeff F h m = 0 := by
  by_cases hm : m = 0
  · subst hm; rw [boxFourierCoeff_apply]
    simp only [Int.cast_zero, neg_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
    rw [setIntegral_boxHeightIntegral_Ioc_eq_zero hF hh, mul_zero]
  · have hbound_irr : ∀ k : ℝ, 0 < k → Irrational (k / h) →
        ‖boxFourierCoeff F h m‖ ≤ ‖F‖ * |h - k| := by
      intro k hk hirr
      let lam : ℝ := (m : ℝ) * Real.pi / h
      let phi : ℝ → ℝ → ℂ := fun r x ↦
        boxHeightIntegral F r x * Complex.exp (-((lam * x : ℝ) : ℂ) * Complex.I)
      have hAh := tendsto_longMean_same_period F hh (boxHeightIntegral_ae_add_two_mul hF hh) m
      have hAk := tendsto_longMean_irrational_period F hh hk
        (boxHeightIntegral_ae_add_two_mul hF hk) hm hirr
      have hdiff_le : ∀ᶠ T : ℝ in atTop,
          dist (((2 * T)⁻¹ : ℂ) * ∫ x in Ioc (-T) T, phi h x)
            (((2 * T)⁻¹ : ℂ) * ∫ x in Ioc (-T) T, phi k x) ≤ ‖F‖ * |h - k| := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [dist_eq_norm, ← mul_sub, ← integral_sub
          (integrableOn_boxHeightIntegral_mul_exp F hh lam (-T) T)
          (integrableOn_boxHeightIntegral_mul_exp F hk lam (-T) T),
          norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hnorm_le : ‖∫ x in Ioc (-T) T, (phi h x - phi k x)‖ ≤ ‖F‖ * |h - k| * (2 * T) := by
          refine (norm_setIntegral_Ioc_le_of_ae_le (‖F‖ * |h - k|) (by linarith)
            ((integrableOn_boxHeightIntegral_mul_exp F hh lam (-T) T).sub
              (integrableOn_boxHeightIntegral_mul_exp F hk lam (-T) T)) ?_).trans_eq (by ring)
          filter_upwards [ae_restrict_of_ae (ae_norm_boxHeightIntegral_sub_le F)] with x hx
          dsimp [phi]; rw [← sub_mul, norm_mul, norm_exp_neg_mul_I, mul_one]; exact hx h k hh hk
        exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq
          (by field_simp [hT.ne'])
      simpa [phi, dist_zero_right] using
        le_of_tendsto_of_tendsto (hAh.dist hAk) tendsto_const_nhds hdiff_le
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
    let q : ℕ → ℝ := fun n ↦ 1 + Real.sqrt 2 / ((n + 1 : ℕ) : ℝ)
    have hq_irr : ∀ n : ℕ, Irrational (q n) := fun n ↦ by
      have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simpa [q, add_comm] using (irrational_sqrt_two.div_ratCast hn0).ratCast_add 1
    have htend : Tendsto (fun n : ℕ ↦ ‖F‖ * |h - q n * h|) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ‖F‖ * |h - q n * h|) =
          fun n : ℕ ↦ ‖F‖ * (h * Real.sqrt 2) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
        ext n; dsimp [q]
        rw [show h - (1 + Real.sqrt 2 / ((n + 1 : ℕ) : ℝ)) * h =
          -(h * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)⁻¹) by ring, abs_neg, abs_of_nonneg (by positivity)]
        ring
      rw [heq]; simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul
        (‖F‖ * (h * Real.sqrt 2))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    have hN0 := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN0
    exact (hbound_irr (q N * h) (mul_pos (by dsimp [q]; positivity) hh)
      (by rw [mul_div_cancel_right₀ _ hh.ne']; exact hq_irr N)).trans hN0.le

/-! ### 3. Completeness and Uniqueness for Zero Box Integrals -/

/-- For every fixed `h > 0`, vanishing box integrals imply `boxHeightIntegral F h x = 0` for
a.e. `x : ℝ`. -/
theorem ae_boxHeightIntegral_eq_zero_of_box_integral_eq_zero
    {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : ∀ x : ℝ, ∀ h > 0, ∫ u in Ioo (x - h) (x + h),
      ∫ t in Ioo (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (u, t) ∂volume ∂volume = 0)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ x : ℝ, boxHeightIntegral F h x = 0 := by
  let p : ℝ := 2 * h; have hp : 0 < p := by positivity
  have hmemLp : MemLp (boxHeightIntegral F h) 2 (volume.restrict (Ioc (0 : ℝ) p)) := by
    have := isFiniteMeasure_restrict_of_lt_top (measure_Ioc_lt_top (a := (0 : ℝ)) (b := p))
    exact MemLp.of_bound ((Lp.stronglyMeasurable F).integral_prod_right').aestronglyMeasurable
      (‖F‖ * h) ((ae_restrict_of_ae (ae_norm_boxHeightIntegral_le F)).mono fun _ hx ↦ hx h hh)
  have hpars := tsum_sq_fourierCoeffOn hp hmemLp
  have hzero_coeff : ∀ i : ℤ, fourierCoeffOn hp (boxHeightIntegral F h) i = 0 := fun i ↦ by
    rw [← boxFourierCoeff_eq_fourierCoeffOn F hh i]
    exact boxFourierCoeff_eq_zero_of_box_integral_eq_zero hF hh i
  simp_rw [hzero_coeff, norm_zero, sq, mul_zero, tsum_zero] at hpars
  rw [sub_zero, intervalIntegral.integral_of_le hp.le, smul_eq_mul, zero_eq_mul] at hpars
  have hae_Ioc : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) p), boxHeightIntegral F h x = 0 := by
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by simpa using hmemLp.integrable_norm_rpow (by norm_num) (by norm_num))).mp
      (by simpa [sq] using hpars.resolve_left (inv_ne_zero hp.ne'))
    exact hae_sq.mono fun _ hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hcov : (univ : Set ℝ) = ⋃ n : ℤ, Ioc ((n : ℝ) * p) (((n : ℝ) + 1) * p) := by
    ext x; simp only [mem_univ, mem_iUnion, mem_Ioc, true_iff]; refine ⟨⌈x / p⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one (x / p); push_cast; nlinarith [(div_mul_cancel₀ x hp.ne')]
    · have := Int.le_ceil (x / p); push_cast; nlinarith [(div_mul_cancel₀ x hp.ne')]
  rw [← Measure.restrict_univ (μ := volume), hcov, ae_restrict_iUnion_iff]; intro n
  rw [ae_restrict_iff' measurableSet_Ioc] at hae_Ioc ⊢
  filter_upwards [(measurePreserving_sub_right volume ((n : ℝ) * p)).quasiMeasurePreserving.ae
    (hae_Ioc.and (ae_periodic_zsmul (boxHeightIntegral_ae_add_two_mul hF hh) n))]
    with x ⟨hx1, hx2⟩ hx_mem
  rw [sub_add_cancel] at hx2
  exact hx2.trans (hx1 ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩)

/-- **Lemma 4.1 (`\label{lem:boxunique}`)**: if $F \in L^\infty(\mathbb{H})$ satisfies
$\int_{x-h}^{x+h}\int_0^h F(u,t)\,\mathrm{d}t\,\mathrm{d}u = 0$ for all $x \in \mathbb{R}$ and
$h > 0$, then $F = 0$. -/
theorem ae_eq_zero_of_box_integral_eq_zero
    {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : ∀ x : ℝ, ∀ h > 0, ∫ u in Ioo (x - h) (x + h),
      ∫ t in Ioo (0 : ℝ) h, (F : ℝ × ℝ → ℂ) (u, t) ∂volume ∂volume = 0) :
    F = 0 := by
  have hrat_all : ∀ᵐ x : ℝ, ∀ q : ℚ, 0 < q → boxHeightIntegral F (q : ℝ) x = 0 := by
    rw [ae_all_iff]; intro q; by_cases hq : 0 < q
    · exact (ae_boxHeightIntegral_eq_zero_of_box_integral_eq_zero hF (Rat.cast_pos.mpr hq)).mono
        fun _ hx _ ↦ hx
    · exact Eventually.of_forall fun _ hq' ↦ False.elim (hq hq')
  have hae_slices : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      (F : ℝ × ℝ → ℂ) (x, t) = 0 := by
    filter_upwards [hrat_all, ae_horiz_norm_le_upperHalfPlane F] with x hxq hx_norm
    have hreal_all : ∀ h : ℝ, 0 < h → boxHeightIntegral F h x = 0 := fun h hh ↦ by
      refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
      let δ : ℝ := min (h / 2) (ε / (‖F‖ + 1))
      have hδ : 0 < δ := lt_min (half_pos hh) (div_pos hε (by positivity))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self h hδ)
      have hq_pos : 0 < q := Rat.cast_pos.mp
        (by linarith [min_le_left (h / 2) (ε / (‖F‖ + 1))] : (0 : ℝ) < (q : ℝ))
      rw [← sub_zero (boxHeightIntegral F h x), ← hxq q hq_pos]
      refine (norm_boxHeightIntegral_sub_le_of_ae_norm_le F hx_norm hh.le
        (Rat.cast_nonneg.mpr hq_pos.le)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hq2.le)]
      exact (mul_le_mul (by linarith : ‖F‖ ≤ ‖F‖ + 1)
        (by linarith [min_le_right (h / 2) (ε / (‖F‖ + 1))])
        (sub_nonneg.mpr hq2.le) (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))
    let fx : ℝ → ℂ := fun t ↦ if 0 < t then (F : ℝ × ℝ → ℂ) (x, t) else 0
    have hfx_loc : LocallyIntegrable fx volume := by
      refine locallyIntegrable_of_stronglyMeasurable_ae_bound
        (StronglyMeasurable.ite measurableSet_Ioi
          ((Lp.stronglyMeasurable F).comp_measurable (measurable_const.prodMk measurable_id))
          stronglyMeasurable_const) (C := ‖F‖) ?_
      rw [ae_restrict_iff' measurableSet_Ioi] at hx_norm
      exact hx_norm.mono fun t ht ↦ by dsimp only [fx]; split_ifs with ht0; exacts [ht ht0, by simp]
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_tendsto_half_ball_average hfx_loc] with t ht ht_pos
    have ht0 : 0 < t := mem_Ioi.mp ht_pos
    have havg0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, (⨍ s in closedBall (t + δ / 2) (δ / 2), fx s) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ; have hδ0 : 0 < δ := mem_Ioi.mp hδ
      rw [setAverage_eq, show closedBall (t + δ / 2) (δ / 2) = Icc t (t + δ) by
          rw [Real.closedBall_eq_Icc]; congr 1 <;> ring,
        ← setIntegral_congr_set Ioc_ae_eq_Icc,
        setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (lt_trans ht0 hs.1))),
        ← boxHeightIntegral_sub_of_le F hx_norm ht0.le (by linarith),
        hreal_all (t + δ) (by linarith), hreal_all t ht0, sub_self, smul_zero]
    exact ite_eq_right_iff.mp (tendsto_nhds_unique ht
      (tendsto_const_nhds.congr' (havg0.mono fun _ h ↦ h.symm))) ht0
  have hprod : (F : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))]
      (0 : ℝ × ℝ → ℂ) := by
    simp only [Filter.EventuallyEq, Pi.zero_apply]
    rwa [Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable measurable_const)]
  rw [← upperHalfPlaneMeasure_eq_prod] at hprod
  exact Lp.ext_iff.mpr (hprod.trans (Lp.coeFn_zero ℂ ∞ upperHalfPlaneMeasure).symm)

end Papers.arxiv_2609_24614
