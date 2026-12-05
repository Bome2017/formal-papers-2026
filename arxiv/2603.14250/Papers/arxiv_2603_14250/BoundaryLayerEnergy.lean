module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250 (v2), https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.CutoffEstimates

import PaperLib.Analysis.FractionalSobolev.FractionalLogLaplacian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Boundary-Layer $L^2$-Difference and Kernel Integral Estimates

This module establishes the $L^2$-integrability of translated differences
`x ↦ (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2` and the three-regime polar-coordinate
kernel integral estimate from Step 4 of Lemma 3.1 in `arXiv:2603.14250v2` (lines 1155–1266).

## Main declarations

- `Papers.arxiv_2603_14250.integrable_domainCutoff_sub_shift_sq`: integrability of
  `x ↦ (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2` on `E`.
- `Papers.arxiv_2603_14250.boundaryLayer_kernel_integral_bound`: three-regime bound on
  `∫ h, (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-(n + 2s)) * ∫ x, (w_σ(x + h) - w_σ(x)) ^ 2`.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`), Proof Step 4
of Lemma 3.1 (`lines 1155–1266`).
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section BoundaryLayerL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma domainCutoff_sq_le_indicator (Ω : Set E) (σ : ℝ) (x : E) :
    (domainCutoff Ω σ x) ^ 2 ≤ Ω.indicator (fun _ : E ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]; nlinarith [domainCutoff_nonneg Ω σ x, domainCutoff_le_one Ω σ x]
  · rw [indicator_of_notMem hx, domainCutoff_eq_zero_of_notMem σ hx]; norm_num

private lemma integrable_domainCutoff_sq {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : E ↦ (domainCutoff Ω σ x) ^ 2) volume := by
  have hw := (lipschitzWith_domainCutoff Ω hσ).continuous
  refine ((integrableOn_const (C := (1 : ℝ)) hΩ_bdd.measure_lt_top.ne).integrable_indicator
    hΩ_open.measurableSet).mono' (hw.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact domainCutoff_sq_le_indicator Ω σ x

/-- Integrability of the squared finite difference `x ↦ (domainCutoff Ω σ (x + h) -
domainCutoff Ω σ x) ^ 2` for a bounded open set `Ω` and `σ > 0`. -/
theorem integrable_domainCutoff_sub_shift_sq {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ) (h : E) :
    Integrable (fun x : E ↦ (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2) volume := by
  have hw := (lipschitzWith_domainCutoff Ω hσ).continuous
  have hw2 := integrable_domainCutoff_sq hΩ_open hΩ_bdd hσ
  refine (((hw2.comp_add_right h).const_mul 2).add (hw2.const_mul 2)).mono'
    (((hw.comp (continuous_id.add continuous_const)).sub hw).pow 2).aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤
    2 * domainCutoff Ω σ (x + h) ^ 2 + 2 * domainCutoff Ω σ x ^ 2
  nlinarith [sq_nonneg (domainCutoff Ω σ (x + h) + domainCutoff Ω σ x)]

private lemma integral_domainCutoff_sub_shift_sq_le {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ) (h : E) :
    ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤ 4 * volume.real Ω := by
  have hw2 := integrable_domainCutoff_sq hΩ_open hΩ_bdd hσ
  have hmono := integral_mono (integrable_domainCutoff_sub_shift_sq hΩ_open hΩ_bdd hσ h)
    (((hw2.comp_add_right h).const_mul 2).add (hw2.const_mul 2))
    fun x ↦ by
      change (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤
        2 * domainCutoff Ω σ (x + h) ^ 2 + 2 * domainCutoff Ω σ x ^ 2
      nlinarith [sq_nonneg (domainCutoff Ω σ (x + h) + domainCutoff Ω σ x)]
  change ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤
    ∫ x : E, 2 * domainCutoff Ω σ (x + h) ^ 2 + 2 * domainCutoff Ω σ x ^ 2 at hmono
  rw [integral_add ((hw2.comp_add_right h).const_mul 2) (hw2.const_mul 2), integral_const_mul,
    integral_const_mul, integral_add_right_eq_self (fun x : E ↦ (domainCutoff Ω σ x) ^ 2) h]
    at hmono
  have hsq := (integral_mono hw2 ((integrableOn_const (C := (1 : ℝ))
    hΩ_bdd.measure_lt_top.ne).integrable_indicator hΩ_open.measurableSet)
    (domainCutoff_sq_le_indicator Ω σ)).trans_eq
    (by rw [integral_indicator hΩ_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one])
  linarith

private lemma continuous_integral_domainCutoff_sub_shift_sq {Ω : Set E}
    (_hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun h : E ↦ ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2) := by
  have hw := (lipschitzWith_domainCutoff Ω hσ).continuous
  obtain ⟨R, hR_sub⟩ := hΩ_bdd.subset_ball (0 : E)
  have hR : ∀ y ∈ Ω, ‖y‖ < R := fun y hy ↦ by
    have := hR_sub hy; rwa [mem_ball, dist_zero_right] at this
  refine continuous_iff_continuousAt.mpr fun z ↦ by
    let B : Set E := ball (0 : E) (max R 0 + ‖z‖ + 1)
    refine continuousAt_of_dominated (Eventually.of_forall fun h ↦ (((hw.comp
        (continuous_id.add continuous_const)).sub hw).pow 2).aestronglyMeasurable)
      ?_ ((integrableOn_const (C := (1 : ℝ)) (s := B)
        measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
      (Eventually.of_forall fun x ↦ (((hw.comp (continuous_const.add continuous_id)).sub
        continuous_const).pow 2).continuousAt)
    filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with h hh
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]; rw [mem_ball, dist_eq_norm] at hh
    have hh_norm : ‖h‖ < ‖z‖ + 1 := by
      have := norm_add_le (h - z) z; rw [sub_add_cancel] at this; linarith
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]; nlinarith [domainCutoff_nonneg Ω σ (x + h),
        domainCutoff_le_one Ω σ (x + h), domainCutoff_nonneg Ω σ x, domainCutoff_le_one Ω σ x]
    · rw [indicator_of_notMem hx]; rw [mem_ball, dist_zero_right, not_lt] at hx
      have hx_not : x ∉ Ω := fun hxΩ ↦ by linarith [hR x hxΩ, le_max_left R 0, norm_nonneg z]
      have hxh_not : x + h ∉ Ω := fun hxhΩ ↦ by
        have := norm_add_le (x + h) (-h); rw [add_neg_cancel_right, norm_neg] at this
        linarith [hR _ hxhΩ, le_max_left R 0]
      rw [domainCutoff_eq_zero_of_notMem σ hx_not, domainCutoff_eq_zero_of_notMem σ hxh_not]
      norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma diff_support_subset_boundaryLayer {Ω : Set E} (hΩ_open : IsOpen Ω) {σ : ℝ}
    (hσ : 0 < σ) (h : E) :
    {x : E | domainCutoff Ω σ (x + h) ≠ domainCutoff Ω σ x} ⊆ boundaryLayer Ω (σ + ‖h‖) ∪
      ((fun x : E ↦ x + h) ⁻¹' boundaryLayer Ω (σ + ‖h‖)) := by
  intro x hx; simp only [mem_ofPred_eq] at hx
  by_cases hxbl : x ∈ boundaryLayer Ω (σ + ‖h‖)
  · exact Or.inl hxbl
  · refine Or.inr ?_; simp only [mem_preimage]; by_contra hybl
    by_cases hxΩ : x ∈ Ω <;> by_cases hyΩ : x + h ∈ Ω
    · exact hx ((domainCutoff_eq_one_of_mem_diff hΩ_open hσ ⟨hyΩ, fun hm ↦
        let h' := mem_boundaryLayer_iff.mp hm; hybl (mem_boundaryLayer_iff.mpr
          ⟨h'.1, h'.2.trans_le (le_add_of_nonneg_right (norm_nonneg h))⟩)⟩).trans
        (domainCutoff_eq_one_of_mem_diff hΩ_open hσ ⟨hxΩ, fun hm ↦
        let h' := mem_boundaryLayer_iff.mp hm; hxbl (mem_boundaryLayer_iff.mpr
          ⟨h'.1, h'.2.trans_le (le_add_of_nonneg_right (norm_nonneg h))⟩)⟩).symm)
    · have hd := (Metric.infDist_le_dist_of_mem (x := x) (show x + h ∈ Ωᶜ from hyΩ)).trans_eq
        (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg])
      rw [infDist_compl_eq_frontier hΩ_open hxΩ] at hd
      exact hxbl (mem_boundaryLayer_iff.mpr ⟨hxΩ, hd.trans_lt (by linarith)⟩)
    · have hd := (Metric.infDist_le_dist_of_mem (x := x + h) (show x ∈ Ωᶜ from hxΩ)).trans_eq
        (by rw [dist_eq_norm, add_sub_cancel_left])
      rw [infDist_compl_eq_frontier hΩ_open hyΩ] at hd
      exact hybl (mem_boundaryLayer_iff.mpr ⟨hyΩ, hd.trans_lt (by linarith)⟩)
    · exact hx ((domainCutoff_eq_zero_of_notMem σ hyΩ).trans
        (domainCutoff_eq_zero_of_notMem σ hxΩ).symm)

private lemma integral_domainCutoff_sub_shift_sq_le_of_bound {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ) (h : E) {M : ℝ} (hM : 0 ≤ M)
    (hpt : ∀ x, domainCutoff Ω σ (x + h) ≠ domainCutoff Ω σ x →
      (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤ M) :
    ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤
      2 * volume.real (boundaryLayer Ω (σ + ‖h‖)) * M := by
  let S : Set E := {x : E | domainCutoff Ω σ (x + h) ≠ domainCutoff Ω σ x}
  let B : Set E := boundaryLayer Ω (σ + ‖h‖)
  have hw := (lipschitzWith_domainCutoff Ω hσ).continuous
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (hw.comp (continuous_id.add continuous_const)) hw).isOpen_compl.measurableSet
  have hpre : volume ((fun x : E ↦ x + h) ⁻¹' B) = volume B :=
    (measurePreserving_add_right volume h).measure_preimage
      (measurableSet_boundaryLayer hΩ_open.measurableSet _).nullMeasurableSet
  have hS_le : volume S ≤ 2 * volume B := (measure_mono (diff_support_subset_boundaryLayer
    hΩ_open hσ h)).trans ((measure_union_le _ _).trans_eq (by rw [hpre, two_mul]))
  have h2B : 2 * volume B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ((measure_mono
    (fun _ hx ↦ (mem_boundaryLayer_iff.mp hx).1)).trans_lt hΩ_bdd.measure_lt_top).ne
  have hle : ∀ x, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤
      S.indicator (fun _ : E ↦ M) x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hpt x hx
    · rw [indicator_of_notMem hx, not_not.mp hx, sub_self, sq, zero_mul]
  have hvol : volume.real S ≤ 2 * volume.real B := (ENNReal.toReal_mono h2B hS_le).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]; rfl)
  refine ((integral_mono (integrable_domainCutoff_sub_shift_sq hΩ_open hΩ_bdd hσ h)
    ((integrableOn_const (C := M)
      (hS_le.trans_lt (lt_top_iff_ne_top.mpr h2B)).ne).integrable_indicator hS_meas) hle).trans_eq
    (by rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right hvol hM)

private lemma integral_domainCutoff_sub_shift_sq_le_of_le_sigma {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {t₀ CΩ : ℝ} (hCΩ : 0 < CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t)
    {σ : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ t₀ / 2) {h : E} (hh_le : ‖h‖ ≤ σ) :
    ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤
      4 * CΩ * (15 / 8 : ℝ) ^ 2 * (‖h‖ ^ 2 / σ) := by
  let M : ℝ := (15 / 8 : ℝ) ^ 2 * (‖h‖ ^ 2 / σ ^ 2); have hM : 0 ≤ M := by dsimp [M]; positivity
  have h1 := integral_domainCutoff_sub_shift_sq_le_of_bound hΩ_open hΩ_bdd hσ h hM fun x _ ↦ by
    have h0 := (lipschitzWith_domainCutoff Ω hσ).dist_le_mul (x + h) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h0
    have h0' : |domainCutoff Ω σ (x + h) - domainCutoff Ω σ x| ≤ (15 / 8 : ℝ) / σ * ‖h‖ := h0
    exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h0' 2)).trans_eq
      (by dsimp [M]; ring)
  have hbl' : volume.real (boundaryLayer Ω (σ + ‖h‖)) ≤ 2 * CΩ * σ :=
    (hbl (σ + ‖h‖) ⟨by linarith [norm_nonneg h], by linarith⟩).trans
      ((mul_le_mul_of_nonneg_left (show σ + ‖h‖ ≤ 2 * σ by linarith) hCΩ.le).trans_eq
        (by ring))
  have h2 : 2 * volume.real (boundaryLayer Ω (σ + ‖h‖)) ≤ 4 * CΩ * σ := by linarith
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 hM).trans_eq (by dsimp [M]; field_simp [hσ.ne']))

private lemma integral_domainCutoff_sub_shift_sq_le_of_ge_sigma {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {t₀ CΩ : ℝ} (hCΩ : 0 < CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t)
    {σ : ℝ} (hσ : 0 < σ) {h : E} (hh_ge : σ ≤ ‖h‖) (hh_le : ‖h‖ ≤ t₀ / 2) :
    ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤ 4 * CΩ * ‖h‖ := by
  have h1 := integral_domainCutoff_sub_shift_sq_le_of_bound hΩ_open hΩ_bdd hσ h zero_le_one
    fun x _ ↦ by nlinarith [domainCutoff_nonneg Ω σ (x + h), domainCutoff_le_one Ω σ (x + h),
      domainCutoff_nonneg Ω σ x, domainCutoff_le_one Ω σ x]
  have hbl' : volume.real (boundaryLayer Ω (σ + ‖h‖)) ≤ 2 * CΩ * ‖h‖ :=
    (hbl (σ + ‖h‖) ⟨by linarith [norm_nonneg h], by linarith⟩).trans
      ((mul_le_mul_of_nonneg_left (show σ + ‖h‖ ≤ 2 * ‖h‖ by linarith) hCΩ.le).trans_eq
        (by ring))
  linarith

end BoundaryLayerL2

section OneDimRadialEstimates

private lemma rpow_finrank_sub_one_mul {d : ℕ} (hd : 1 ≤ d) {r a : ℝ} (hr : 0 < r) :
    r ^ (d - 1) * r ^ a = r ^ ((d : ℝ) - 1 + a) := by
  rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]

private lemma rpow_mul_neg_log_le {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    t ^ q * (-Real.log t) ≤ 1 / (q * Real.exp 1) := by
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have hy := Real.log_le_sub_one_of_pos (show 0 < 1 / (t ^ q * Real.exp 1) by positivity)
  rw [one_div, Real.log_inv, Real.log_mul htq.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow ht] at hy
  have hmul : -(Real.exp 1)⁻¹ ≤ (t ^ q * Real.log t) * q := by
    rw [show -(Real.exp 1)⁻¹ = t ^ q * -((t ^ q * Real.exp 1)⁻¹) by
      field_simp [htq.ne', (Real.exp_pos 1).ne'],
      show (t ^ q * Real.log t) * q = t ^ q * (q * Real.log t) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) htq.le
  have hdiv := (div_le_iff₀ hq).mpr hmul
  rw [show -(Real.exp 1)⁻¹ / q = -(1 / (q * Real.exp 1)) by
    field_simp [hq.ne', (Real.exp_pos 1).ne']] at hdiv
  rw [mul_neg]; linarith

private lemma integrableOn_rpow_mul_one_sub_log_Ioo {p R : ℝ} (hp : 0 < p) (_hR0 : 0 < R)
    (hR1 : R ≤ 1) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * (1 - Real.log r)) (Ioo 0 R) volume := by
  let q : ℝ := p / 2; have hq : 0 < q := half_pos hp
  have hdom1 : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1)) (Ioo 0 R) volume :=
    IntegrableOn.mono_set
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := p - 1) (by linarith)).1
      Ioo_subset_Ioc_self
  have hdom2 : IntegrableOn (fun r : ℝ ↦ (1 / (q * Real.exp 1)) * r ^ (q - 1))
      (Ioo 0 R) volume :=
    (IntegrableOn.mono_set
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := q - 1) (by linarith)).1
      Ioo_subset_Ioc_self).const_mul (1 / (q * Real.exp 1))
  refine (hdom1.add hdom2).mono' ((measurable_id.pow_const _).mul
    (measurable_const.sub Real.measurable_log)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 < r := hr.1; have := Real.log_nonpos hr0.le (hr.2.le.trans hR1)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (by linarith))]
  have h3 := (mul_le_mul_of_nonneg_left (rpow_mul_neg_log_le hq hr0)
    (Real.rpow_nonneg hr0.le (q - 1))).trans_eq (mul_comm _ _)
  have hpow : r ^ (p - 1) * (1 - Real.log r) =
      r ^ (p - 1) + r ^ (q - 1) * (r ^ q * (-Real.log r)) := by
    rw [← mul_assoc, ← Real.rpow_add hr0, show q - 1 + q = p - 1 by dsimp [q]; ring]; ring
  have h4 : r ^ (p - 1) * (1 - Real.log r) ≤
      r ^ (p - 1) + 1 / (q * Real.exp 1) * r ^ (q - 1) := by linarith
  exact h4

private lemma integral_rpow_mul_one_sub_log_Ioo {p R : ℝ} (hp : 0 < p) (hR0 : 0 < R)
    (hR1 : R ≤ 1) :
    ∫ r in Ioo (0 : ℝ) R, r ^ (p - 1) * (1 - Real.log r) =
      R ^ p * (1 / p + 1 / p ^ 2 + (-Real.log R) / p) := by
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := p - 1) (by linarith)
  have hint_main := (intervalIntegrable_iff_integrableOn_Ioo_of_le hR0.le).mpr
    (integrableOn_rpow_mul_one_sub_log_Ioo hp hR0 hR1)
  have heq : (fun r : ℝ ↦ r ^ (p - 1) * (1 - Real.log r)) =
      fun r : ℝ ↦ r ^ (p - 1) - (1 / 2 : ℝ) * (r ^ (p - 1) * Real.log (r ^ 2)) :=
    funext fun r ↦ by rw [Real.log_pow]; push_cast; ring
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ (1 / 2 : ℝ) * (r ^ (p - 1) * Real.log (r ^ 2)))
      volume 0 R :=
    (hint1.sub hint_main).congr fun r _ ↦ by
      change r ^ (p - 1) - r ^ (p - 1) * (1 - Real.log r) = _
      rw [Real.log_pow]; push_cast; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0.le, heq,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    FractionalLogLaplacian.integral_rpow_mul_log_sq hp hR0, show p - 1 + 1 = p by ring,
    Real.zero_rpow hp.ne', sub_zero, Real.log_pow]
  push_cast; field_simp [hp.ne']; ring

private lemma continuousOn_rpow_mul_one_sub_log {a b p : ℝ} (ha : 0 < a) :
    ContinuousOn (fun r : ℝ ↦ r ^ p * (1 - Real.log r)) (Icc a b) := fun r hr ↦
  ((Real.continuousAt_rpow_const r p (Or.inl (ha.trans_le hr.1).ne')).mul
    (continuousAt_const.sub (Real.continuousAt_log (ha.trans_le hr.1).ne'))).continuousWithinAt

private lemma integral_Ioo_inv_mul_one_sub_log {σ ρ₀ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ₀)
    (hρ1 : ρ₀ < 1) :
    ∫ r in Ioo σ ρ₀, r ^ (-(1 : ℝ)) * (1 - Real.log r) ≤ (1 + |Real.log σ|) ^ 2 := by
  let F : ℝ → ℝ := fun r ↦ Real.log r - (1 / 2 : ℝ) * (Real.log r) ^ 2
  have hderiv : ∀ r ∈ uIcc σ ρ₀, HasDerivAt F (r ^ (-(1 : ℝ)) * (1 - Real.log r)) r :=
    fun r hr ↦ by
      rw [uIcc_of_le hσρ] at hr; have hlog := Real.hasDerivAt_log (hσ.trans_le hr.1).ne'
      convert hlog.sub ((hlog.mul hlog).const_mul (1 / 2 : ℝ)) using 1
      · ext y; dsimp [F]; ring
      · rw [Real.rpow_neg_one]; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσρ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_rpow_mul_one_sub_log (b := ρ₀) (p := -(1 : ℝ)) hσ).intervalIntegrable_of_Icc
        hσρ), abs_of_neg (Real.log_neg hσ (hσρ.trans_lt hρ1))]
  have := Real.log_nonpos (hσ.trans_le hσρ).le hρ1.le
  have := Real.log_nonpos hσ.le (hσρ.trans_lt hρ1).le
  dsimp [F]
  nlinarith [sq_nonneg (Real.log ρ₀), sq_nonneg (Real.log σ)]

private lemma integral_Ioo_rpow_mul_one_sub_log_gt {s σ ρ₀ : ℝ} (hs : 1 / 2 < s) (hσ : 0 < σ)
    (hσρ : σ ≤ ρ₀) (hρ1 : ρ₀ < 1) :
    ∫ r in Ioo σ ρ₀, r ^ (-2 * s) * (1 - Real.log r) ≤
      (1 / (2 * s - 1)) * σ ^ (1 - 2 * s) * (1 + |Real.log σ|) := by
  have hmono : ∫ r in Ioo σ ρ₀, r ^ (-2 * s) * (1 - Real.log r) ≤
      (1 + |Real.log σ|) * ∫ r in Ioo σ ρ₀, r ^ (-2 * s) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioo_of_le hσρ).mp
        ((continuousOn_rpow_mul_one_sub_log hσ).intervalIntegrable_of_Icc hσρ))
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hσρ).mp
        (ContinuousOn.intervalIntegrable_of_Icc hσρ fun r hr ↦ (Real.continuousAt_rpow_const r
          (-2 * s) (Or.inl (hσ.trans_le hr.1).ne')).continuousWithinAt)).const_mul _)
      measurableSet_Ioo fun r hr ↦ ?_
    rw [abs_of_neg (Real.log_neg hσ (hσρ.trans_lt hρ1)), ← sub_eq_add_neg,
      mul_comm (1 - Real.log σ) (r ^ (-2 * s))]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log hσ hr.1.le])
      (Real.rpow_nonneg (hσ.trans hr.1).le _)
  have hbound : ∫ r in Ioo σ ρ₀, r ^ (-2 * s) ≤ (1 / (2 * s - 1)) * σ ^ (1 - 2 * s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσρ,
      integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hσρ]; intro h0; linarith [h0.1]⟩),
      show -2 * s + 1 = -(2 * s - 1) by ring, div_neg, ← neg_div, neg_sub,
      show -(2 * s - 1) = 1 - 2 * s by ring]
    exact (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (hσ.trans_le hσρ).le _)) (by linarith)).trans_eq (by ring)
  exact hmono.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring))

private lemma one_add_abs_log_le_tail {ρ₀ s r : ℝ} (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ < 1) (hs : 0 < s)
    (hr : ρ₀ ≤ r) :
    1 + |Real.log r| ≤ (1 + |Real.log ρ₀| + 1 / s) * ρ₀ ^ (-s) * r ^ s := by
  have hr0 : 0 < r := hρ₀0.trans_le hr
  have hρ_neg_ge1 : 1 ≤ ρ₀ ^ (-s) := by
    rw [Real.rpow_neg hρ₀0.le]; exact one_le_inv_iff₀.mpr
      ⟨Real.rpow_pos_of_pos hρ₀0 s, Real.rpow_le_one hρ₀0.le hρ₀1.le hs.le⟩
  by_cases hr1 : r ≤ 1
  · have hpow_ge1 : 1 ≤ ρ₀ ^ (-s) * r ^ s :=
      (by rw [← Real.rpow_add hρ₀0, neg_add_cancel, Real.rpow_zero] :
        ρ₀ ^ (-s) * ρ₀ ^ s = 1).symm.le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hρ₀0.le hr hs.le) (Real.rpow_nonneg hρ₀0.le _))
    have hlog_le : 1 + |Real.log r| ≤ 1 + |Real.log ρ₀| + 1 / s := by
      rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1),
        abs_of_nonpos (Real.log_nonpos hρ₀0.le hρ₀1.le)]
      linarith [Real.log_le_log hρ₀0 hr, show 0 ≤ 1 / s by positivity]
    exact hlog_le.trans ((le_mul_of_one_le_right (by positivity) hpow_ge1).trans_eq
      (mul_assoc _ _ _).symm)
  · push Not at hr1
    have hlog_le : Real.log r ≤ (1 / s) * r ^ s := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr0 s)
      rw [Real.log_rpow hr0] at h1; rw [one_div_mul_eq_div, le_div_iff₀' hs]; linarith
    have h1 : 1 + |Real.log r| ≤ (1 + 1 / s) * r ^ s := by
      rw [abs_of_pos (Real.log_pos hr1)]
      linarith [Real.one_le_rpow hr1.le hs.le,
        show (1 + 1 / s) * r ^ s = r ^ s + 1 / s * r ^ s by ring]
    have hc_le : 1 + 1 / s ≤ 1 + |Real.log ρ₀| + 1 / s := by
      have := abs_nonneg (Real.log ρ₀); linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (hc_le.trans
      (le_mul_of_one_le_right (by positivity) hρ_neg_ge1)) (Real.rpow_nonneg hr0.le _))

end OneDimRadialEstimates

section RadialLiftingAndMainBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def diffKernelIntegrand (Ω : Set E) (s σ : ℝ) (h : E) : ℝ :=
  (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
    ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2

private def kernelPiecewise (s σ : ℝ) : ℝ :=
  if s < 1 / 2 then 1 else if s = 1 / 2 then (1 + |Real.log σ|) ^ 2
    else σ ^ (1 - 2 * s) * (1 + |Real.log σ|)

private lemma diffKernelIntegrand_le_of_lt_one {Ω : Set E} {s σ a K : ℝ} {h : E}
    (hpos : 0 < ‖h‖) (hlt : ‖h‖ < 1)
    (hA : ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤ K * ‖h‖ ^ a) :
    diffKernelIntegrand Ω s σ h ≤ K * ((1 - Real.log ‖h‖) *
      ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s) + a)) := by
  have hln := Real.log_neg hpos hlt; dsimp [diffKernelIntegrand]; rw [abs_of_neg hln]
  exact (mul_le_mul_of_nonneg_left hA (mul_nonneg (by linarith)
    (Real.rpow_nonneg hpos.le _))).trans_eq (by rw [Real.rpow_add hpos]; ring)

private lemma radial_kernel_region_bound (hd : 1 ≤
    Module.finrank ℝ E) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {s σ K : ℝ} (hσ : 0 < σ)
    {S_E : Set E} (hS_E : MeasurableSet S_E) {S_r : Set ℝ} (hS_r : MeasurableSet S_r)
    (hsub : S_r ⊆ Ioi 0) (hae : ∀ᵐ h ∂volume, h ∈ S_E ↔ ‖h‖ ∈ S_r) (u : ℝ → ℝ)
    (hu_int : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * u r) S_r volume)
    (hpt : ∀ᵐ h ∂volume.restrict S_E, diffKernelIntegrand Ω s σ h ≤ K * u ‖h‖) :
    IntegrableOn (diffKernelIntegrand Ω s σ) S_E volume ∧
      ∫ h in S_E, diffKernelIntegrand Ω s σ h ≤
        K * ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          ∫ r in S_r, r ^ (Module.finrank ℝ E - 1) * u r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  have hind_ae : S_E.indicator (fun h : E ↦ u ‖h‖) =ᵐ[volume] fun h : E ↦ (S_r.indicator u) ‖h‖ :=
    hae.mono fun h hh ↦ by
      by_cases hm : h ∈ S_E
      · simp only [indicator, hm, ↓reduceIte, hh.mp hm]
      · simp only [indicator, hm, ↓reduceIte, mt hh.mpr hm]
  have heq_on : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • S_r.indicator u r)
      (S_r.indicator fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * u r) (Ioi 0) := fun r _ ↦ by
    by_cases hr : r ∈ S_r
    · simp only [indicator, hr, ↓reduceIte, smul_eq_mul]
    · simp only [indicator, hr, ↓reduceIte, smul_zero]
  have hu_E : IntegrableOn (fun h : E ↦ u ‖h‖) S_E volume := by
    rw [← integrable_indicator_iff hS_E, integrable_congr hind_ae,
      integrable_fun_norm_addHaar volume (f := S_r.indicator u), integrableOn_congr_fun heq_on
      measurableSet_Ioi, integrableOn_iff_integrable_of_support_subset
      (support_indicator_subset.trans hsub), integrable_indicator_iff hS_r]; exact hu_int
  have hg_meas : Measurable (diffKernelIntegrand Ω s σ) := ((measurable_const.add
    (continuous_abs.measurable.comp (Real.measurable_log.comp measurable_norm))).mul
    (measurable_norm.pow_const _)).mul
    (continuous_integral_domainCutoff_sub_shift_sq hΩ_open hΩ_bdd hσ).measurable
  have hint : IntegrableOn (diffKernelIntegrand Ω s σ) S_E volume := by
    refine (hu_E.const_mul K).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hpt] with h hh
    dsimp [diffKernelIntegrand]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (norm_nonneg h) _)) (integral_nonneg fun x ↦ sq_nonneg _))]
    exact hh
  refine ⟨hint, (integral_mono_ae hint (hu_E.const_mul K) hpt).trans_eq
    ((integral_const_mul K _).trans (congrArg (K * ·) ?_))⟩
  rw [← integral_indicator hS_E, integral_congr_ae hind_ae,
    integral_fun_norm_addHaar volume (S_r.indicator u), setIntegral_congr_fun measurableSet_Ioi
    heq_on, setIntegral_indicator hS_r, inter_eq_right.mpr hsub]
  simp only [nsmul_eq_mul, smul_eq_mul]; ring

private lemma finrank_mul_unitBallVolume_pos (hd : 1 ≤ Module.finrank ℝ E) :
    0 < (Module.finrank ℝ E : ℝ) ∧ 0 < volume.real (ball (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  exact ⟨Nat.cast_pos.mpr (by omega),
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne⟩

private lemma region_inner_bound (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {s : ℝ} (hs1 : s < 1) {t₀ CΩ : ℝ} (hCΩ : 0 < CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t) :
    ∃ C₁ > 0, ∀ {σ : ℝ}, 0 < σ → σ ≤ min (t₀ / 2) (1 / 2) →
      IntegrableOn (diffKernelIntegrand Ω s σ) (ball (0 : E) σ) volume ∧
      ∫ h in ball (0 : E) σ, diffKernelIntegrand Ω s σ h ≤ C₁ * kernelPiecewise s σ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  obtain ⟨hd_pos, hω_pos⟩ := finrank_mul_unitBallVolume_pos (E := E) hd
  let d : ℝ := (Module.finrank ℝ E : ℝ); let ω : ℝ := volume.real (ball (0 : E) 1)
  let p : ℝ := 2 - 2 * s; have hp_pos : 0 < p := by dsimp [p]; linarith
  let C_pre : ℝ := 4 * CΩ * (15 / 8 : ℝ) ^ 2 * d * ω * max (1 / p + 1 / p ^ 2) (1 / p)
  have hC_pre_pos : 0 < C_pre := by
    have hmax : 0 < max (1 / p + 1 / p ^ 2) (1 / p) := lt_max_iff.mpr (Or.inr (by positivity))
    dsimp [C_pre, d, ω]; positivity
  let C_fac : ℝ := if s < 1 / 2 then 1 + 1 / ((1 - 2 * s) * Real.exp 1) else 1
  have hC_fac_pos : 0 < C_fac := by
    dsimp [C_fac]; split_ifs with hlt
    · exact add_pos zero_lt_one (div_pos zero_lt_one (mul_pos (by linarith) (Real.exp_pos 1)))
    · exact zero_lt_one
  refine ⟨C_pre * C_fac, mul_pos hC_pre_pos hC_fac_pos, fun {σ} hσ hσ_le ↦ ?_⟩
  have hσ_lt1 : σ < 1 := hσ_le.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  let u₁ : ℝ → ℝ := fun r ↦ (1 - Real.log r) * r ^ (-(d + 2 * s) + 2)
  have hae₁ : ∀ᵐ h ∂volume, h ∈ ball (0 : E) σ ↔ ‖h‖ ∈ Ioo 0 σ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with h hh
    simp only [mem_ball, dist_zero_right, mem_Ioo, norm_pos_iff.mpr hh, true_and]
  have heq₁ : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * u₁ r)
      (fun r : ℝ ↦ r ^ (p - 1) * (1 - Real.log r)) (Ioo 0 σ) := fun r hr ↦ by
    dsimp [u₁, p, d]
    rw [mul_left_comm, mul_comm (1 - Real.log r), rpow_finrank_sub_one_mul hd hr.1]
    congr 2; ring
  let K₁ : ℝ := 4 * CΩ * (15 / 8 : ℝ) ^ 2 / σ
  have hpt₁ : ∀ᵐ h ∂volume.restrict (ball (0 : E) σ),
      diffKernelIntegrand Ω s σ h ≤ K₁ * u₁ ‖h‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with h hh h0
    rw [mem_ball, dist_zero_right] at hh
    exact diffKernelIntegrand_le_of_lt_one (norm_pos_iff.mpr h0) (hh.trans hσ_lt1)
      ((integral_domainCutoff_sub_shift_sq_le_of_le_sigma hΩ_open hΩ_bdd hCΩ hbl hσ
        (hσ_le.trans (min_le_left _ _)) hh.le).trans_eq (by dsimp [K₁]; rw [Real.rpow_two]; ring))
  obtain ⟨hint, hbd⟩ := radial_kernel_region_bound hd hΩ_open hΩ_bdd hσ
    (measurableSet_ball (x := (0 : E)) (ε := σ)) measurableSet_Ioo Ioo_subset_Ioi_self hae₁ u₁
    ((integrableOn_rpow_mul_one_sub_log_Ioo hp_pos hσ hσ_lt1.le).congr_fun
      heq₁.symm measurableSet_Ioo) hpt₁
  rw [setIntegral_congr_fun measurableSet_Ioo heq₁,
    integral_rpow_mul_one_sub_log_Ioo hp_pos hσ hσ_lt1.le] at hbd
  have h1d_le : σ ^ p * (1 / p + 1 / p ^ 2 + (-Real.log σ) / p) ≤
      max (1 / p + 1 / p ^ 2) (1 / p) * σ ^ p * (1 + |Real.log σ|) := by
    rw [abs_of_neg (Real.log_neg hσ hσ_lt1)]
    have hm1 : 1 / p + 1 / p ^ 2 ≤ max (1 / p + 1 / p ^ 2) (1 / p) := le_max_left _ _
    have hm2 : 1 / p ≤ max (1 / p + 1 / p ^ 2) (1 / p) := le_max_right _ _
    have hln_nn : 0 ≤ -Real.log σ := neg_nonneg.mpr (Real.log_neg hσ hσ_lt1).le
    calc σ ^ p * (1 / p + 1 / p ^ 2 + (-Real.log σ) / p)
        = σ ^ p * ((1 / p + 1 / p ^ 2) + (1 / p) * (-Real.log σ)) := by ring
      _ ≤ σ ^ p * (max (1 / p + 1 / p ^ 2) (1 / p) +
            max (1 / p + 1 / p ^ 2) (1 / p) * (-Real.log σ)) := by gcongr
      _ = max (1 / p + 1 / p ^ 2) (1 / p) * σ ^ p * (1 + -Real.log σ) := by ring
  have hσ_sub : σ ^ p / σ = σ ^ (1 - 2 * s) := by
    calc σ ^ p / σ = σ ^ p * σ ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = σ ^ (p + -1) := (Real.rpow_add hσ p (-1)).symm
      _ = σ ^ (1 - 2 * s) := by congr 1; dsimp [p]; ring
  have hcase : σ ^ (1 - 2 * s) * (1 + |Real.log σ|) ≤ C_fac * kernelPiecewise s σ := by
    dsimp [C_fac, kernelPiecewise]; by_cases h1 : s < 1 / 2
    · have hq : 0 < 1 - 2 * s := by linarith
      have := Real.rpow_le_one hσ.le hσ_lt1.le hq.le; have := rpow_mul_neg_log_le hq hσ
      simp only [h1, ↓reduceIte, mul_one, abs_of_neg (Real.log_neg hσ hσ_lt1)]
      linarith [show σ ^ (1 - 2 * s) * (1 + -Real.log σ) =
        σ ^ (1 - 2 * s) + σ ^ (1 - 2 * s) * (-Real.log σ) by ring]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s = 1 / 2
      · simp only [h2, ↓reduceIte, one_mul,
          show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero]
        nlinarith [abs_nonneg (Real.log σ)]
      · simp only [h2, ↓reduceIte, one_mul]
        exact le_rfl
  have hrew : K₁ * (d * ω * (max (1 / p + 1 / p ^ 2) (1 / p) * σ ^ p * (1 + |Real.log σ|))) =
      C_pre * (σ ^ (1 - 2 * s) * (1 + |Real.log σ|)) := by
    dsimp [C_pre, K₁, d, ω]
    calc 4 * CΩ * (15 / 8 : ℝ) ^ 2 / σ *
          ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
            (max (1 / p + 1 / p ^ 2) (1 / p) * σ ^ p * (1 + |Real.log σ|)))
        = 4 * CΩ * (15 / 8 : ℝ) ^ 2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
            max (1 / p + 1 / p ^ 2) (1 / p) * ((σ ^ p / σ) * (1 + |Real.log σ|)) := by ring
      _ = _ := by rw [hσ_sub]
  exact ⟨hint, ((hbd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1d_le
    (by positivity)) (by positivity))).trans_eq hrew).trans
    ((mul_le_mul_of_nonneg_left hcase hC_pre_pos.le).trans_eq (mul_assoc _ _ _).symm)⟩

private lemma region_mid_bound (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {s t₀ CΩ : ℝ} (ht₀ : 0 < t₀) (hCΩ : 0 < CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t) :
    let ρ₀ : ℝ := min (t₀ / 2) (1 / 2)
    ∃ C₂ > 0, ∀ {σ : ℝ}, 0 < σ → σ ≤ ρ₀ →
      IntegrableOn (diffKernelIntegrand Ω s σ) (ball (0 : E) ρ₀ \ ball (0 : E) σ) volume ∧
      ∫ h in ball (0 : E) ρ₀ \ ball (0 : E) σ, diffKernelIntegrand Ω s σ h ≤
        C₂ * kernelPiecewise s σ := by
  intro ρ₀; obtain ⟨hd_pos, hω_pos⟩ := finrank_mul_unitBallVolume_pos (E := E) hd
  let d : ℝ := (Module.finrank ℝ E : ℝ); let ω : ℝ := volume.real (ball (0 : E) 1)
  have hρ₀_pos : 0 < ρ₀ := lt_min (half_pos ht₀) (by norm_num)
  have hρ₀_lt1 : ρ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let C_fac : ℝ := if s < 1 / 2 then ρ₀ ^ (1 - 2 * s) *
    (1 / (1 - 2 * s) + 1 / (1 - 2 * s) ^ 2 + (-Real.log ρ₀) / (1 - 2 * s))
    else if s = 1 / 2 then 1 else 1 / (2 * s - 1)
  have hC_fac_pos : 0 < C_fac := by
    dsimp [C_fac]; split_ifs with h1 h2
    · have : 0 < 1 - 2 * s := by linarith
      have := neg_pos.mpr (Real.log_neg hρ₀_pos hρ₀_lt1); positivity
    · exact zero_lt_one
    · exact one_div_pos.mpr (by linarith [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)])
  refine ⟨4 * CΩ * d * ω * C_fac, by dsimp [d, ω]; positivity, fun {σ} hσ hσ_le ↦ ?_⟩
  let S₂ : Set E := ball (0 : E) ρ₀ \ ball (0 : E) σ
  have hS₂_meas : MeasurableSet S₂ := measurableSet_ball.diff measurableSet_ball
  let u₂ : ℝ → ℝ := fun r ↦ (1 - Real.log r) * r ^ (-(d + 2 * s) + 1)
  have hae₂ : ∀ᵐ h ∂volume, h ∈ S₂ ↔ ‖h‖ ∈ Ico σ ρ₀ := Eventually.of_forall fun h ↦ by
    simp only [S₂, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt, mem_Ico]
    exact and_comm
  have heq₂ : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * u₂ r)
      (fun r : ℝ ↦ r ^ (-2 * s) * (1 - Real.log r)) (Ico σ ρ₀) := fun r hr ↦ by
    dsimp [u₂, d]
    rw [mul_left_comm, mul_comm (1 - Real.log r), rpow_finrank_sub_one_mul hd (hσ.trans_le hr.1)]
    congr 2; ring
  have hpt₂ : ∀ᵐ h ∂volume.restrict S₂, diffKernelIntegrand Ω s σ h ≤ (4 * CΩ) * u₂ ‖h‖ := by
    filter_upwards [ae_restrict_mem hS₂_meas] with h hh
    simp only [S₂, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] at hh
    exact diffKernelIntegrand_le_of_lt_one (hσ.trans_le hh.2) (hh.1.trans hρ₀_lt1)
      ((integral_domainCutoff_sub_shift_sq_le_of_ge_sigma hΩ_open hΩ_bdd hCΩ hbl
        hσ hh.2 (hh.1.le.trans (min_le_left _ _))).trans_eq (by rw [Real.rpow_one]))
  obtain ⟨hint, hbd⟩ := radial_kernel_region_bound hd hΩ_open hΩ_bdd hσ hS₂_meas
    measurableSet_Ico (fun _ hr ↦ hσ.trans_le hr.1) hae₂ u₂
    (((intervalIntegrable_iff_integrableOn_Ico_of_le hσ_le).mp
      ((continuousOn_rpow_mul_one_sub_log hσ).intervalIntegrable_of_Icc hσ_le)).congr_fun
      heq₂.symm measurableSet_Ico) hpt₂
  rw [setIntegral_congr_fun measurableSet_Ico heq₂, integral_Ico_eq_integral_Ioo] at hbd
  have h1d_bound : ∫ r in Ioo σ ρ₀, r ^ (-2 * s) * (1 - Real.log r) ≤
      C_fac * kernelPiecewise s σ := by
    dsimp [kernelPiecewise]; by_cases h1 : s < 1 / 2
    · have hq : 0 < 1 - 2 * s := by linarith
      rw [show (fun r : ℝ ↦ r ^ (-2 * s) * (1 - Real.log r)) =
        fun r ↦ r ^ ((1 - 2 * s) - 1) * (1 - Real.log r) from funext fun r ↦ by congr 2; ring]
      have hmono := (setIntegral_mono_set
        (integrableOn_rpow_mul_one_sub_log_Ioo hq hρ₀_pos hρ₀_lt1.le)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ mul_nonneg
          (Real.rpow_nonneg hr.1.le _)
          (by linarith [Real.log_nonpos hr.1.le (hr.2.le.trans hρ₀_lt1.le)]))
        (Ioo_subset_Ioo_left hσ.le).eventuallySubset).trans_eq
        (integral_rpow_mul_one_sub_log_Ioo hq hρ₀_pos hρ₀_lt1.le)
      dsimp [C_fac]; simp only [h1, ↓reduceIte, mul_one]; exact hmono
    · dsimp [C_fac]; simp only [h1, ↓reduceIte]
      by_cases h2 : s = 1 / 2
      · simp only [h2, ↓reduceIte, one_mul, show (-2 * (1 / 2 : ℝ)) = -(1 : ℝ) by norm_num]
        exact integral_Ioo_inv_mul_one_sub_log hσ hσ_le hρ₀_lt1
      · simp only [h2, ↓reduceIte]
        exact (integral_Ioo_rpow_mul_one_sub_log_gt
          (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)) hσ hσ_le hρ₀_lt1).trans_eq
          (mul_assoc _ _ _)
  exact ⟨hint, (hbd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    h1d_bound (by positivity)) (by positivity))).trans_eq (by dsimp [d, ω]; ring)⟩

private lemma region_tail_bound (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) {s t₀ : ℝ} (hs0 : 0 < s)
    (ht₀ : 0 < t₀) :
    let ρ₀ : ℝ := min (t₀ / 2) (1 / 2)
    ∃ C₃ > 0, ∀ {σ : ℝ}, 0 < σ → σ ≤ ρ₀ →
      IntegrableOn (diffKernelIntegrand Ω s σ) (ball (0 : E) ρ₀)ᶜ volume ∧
      ∫ h in (ball (0 : E) ρ₀)ᶜ, diffKernelIntegrand Ω s σ h ≤ C₃ * kernelPiecewise s σ := by
  intro ρ₀; obtain ⟨hd_pos, hω_pos⟩ := finrank_mul_unitBallVolume_pos (E := E) hd
  let d : ℝ := (Module.finrank ℝ E : ℝ); let ω : ℝ := volume.real (ball (0 : E) 1)
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hρ₀_pos : 0 < ρ₀ := lt_min (half_pos ht₀) (by norm_num)
  have hρ₀_lt1 : ρ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let K₃ : ℝ := (1 + |Real.log ρ₀| + 1 / s) * ρ₀ ^ (-s) * (4 * volume.real Ω)
  let C₃ : ℝ := K₃ * (d * ω * (ρ₀ ^ (-s) / s))
  have hC₃_pos : 0 < C₃ := by dsimp [C₃, K₃, d, ω]; positivity
  refine ⟨C₃, hC₃_pos, fun {σ} hσ hσ_le ↦ ?_⟩
  let S₃ : Set E := (ball (0 : E) ρ₀)ᶜ
  have heq₃ : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * r ^ (-(d + s)))
      (fun r : ℝ ↦ r ^ (-1 - s)) (Ici ρ₀) := fun r hr ↦ by
    dsimp [d]; rw [rpow_finrank_sub_one_mul hd (hρ₀_pos.trans_le hr)]; congr 1; ring
  have hu₃_1d : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * r ^ (-(d + s)))
      (Ici ρ₀) volume := by
    rw [integrableOn_congr_fun heq₃ measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) hρ₀_pos
  have hae₃ : ∀ᵐ h ∂volume, h ∈ S₃ ↔ ‖h‖ ∈ Ici ρ₀ := Eventually.of_forall fun h ↦ by
    simp only [S₃, mem_compl_iff, mem_ball, dist_zero_right, not_lt, mem_Ici]
  have hpt₃ : ∀ᵐ h ∂volume.restrict S₃, diffKernelIntegrand Ω s σ h ≤ K₃ * ‖h‖ ^ (-(d + s)) := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : E)) (ε := ρ₀)).compl] with h hh
    simp only [S₃, mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hh
    have hh_pos : 0 < ‖h‖ := hρ₀_pos.trans_le hh
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (one_add_abs_log_le_tail hρ₀_pos hρ₀_lt1 hs0 hh)
      (Real.rpow_nonneg hh_pos.le _)) (integral_domainCutoff_sub_shift_sq_le hΩ_open hΩ_bdd hσ h)
      (integral_nonneg fun x ↦ sq_nonneg _) (by positivity)).trans_eq
      (by rw [show -(d + s) = s + -(d + 2 * s) by ring, Real.rpow_add hh_pos]
          dsimp [K₃, d]; ring)
  obtain ⟨hint, hbd⟩ := radial_kernel_region_bound hd hΩ_open hΩ_bdd hσ
    (measurableSet_ball (x := (0 : E)) (ε := ρ₀)).compl measurableSet_Ici
    (Ici_subset_Ioi.mpr hρ₀_pos) hae₃ (fun r ↦ r ^ (-(d + s))) hu₃_1d hpt₃
  have h1d_eq : ∫ r in Ici ρ₀, r ^ (Module.finrank ℝ E - 1) * r ^ (-(d + s)) = ρ₀ ^ (-s) / s := by
    rw [setIntegral_congr_fun measurableSet_Ici heq₃, integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) hρ₀_pos, show (-1 - s + 1 : ℝ) = -s by ring,
      neg_div_neg_eq]
  have hge1 : 1 ≤ kernelPiecewise s σ := by
    have hσ1 : σ < 1 := hσ_le.trans_lt hρ₀_lt1; dsimp [kernelPiecewise]; split_ifs with h1 h2
    · exact le_rfl
    · nlinarith [abs_nonneg (Real.log σ)]
    · have : 1 ≤ σ ^ (1 - 2 * s) := by
        rw [show (1 - 2 * s : ℝ) = -(2 * s - 1) by ring, Real.rpow_neg hσ.le]
        exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hσ _, Real.rpow_le_one hσ.le hσ1.le
          (by linarith [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)])⟩
      nlinarith [abs_nonneg (Real.log σ)]
  exact ⟨hint, ((hbd.trans_eq (by rw [h1d_eq])).trans (le_mul_of_one_le_right hC₃_pos.le hge1))⟩

/-- Step 4 of Lemma 3.1 (`arXiv:2603.14250v2`): integrability and three-regime bound for the
boundary-layer kernel integral `∫ h, (1 + |log ‖h‖|) * ‖h‖^{-(n+2s)} * ∫ x, (w_σ(x+h) - w_σ x)^2`
for `0 < s < 1` and `0 < σ ≤ min (t₀ / 2) (1 / 2)`. -/
theorem boundaryLayer_kernel_integral_bound (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {t₀ CΩ : ℝ} (ht₀ : 0 < t₀) (hCΩ : 0 < CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t) :
    ∃ C > 0, ∀ {σ : ℝ}, 0 < σ → σ ≤ min (t₀ / 2) (1 / 2) →
      Integrable (fun h : E ↦ (1 + |Real.log ‖h‖|) *
        ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2) volume ∧
      ∫ h : E, (1 + |Real.log ‖h‖|) *
        ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2 ≤
        C * (if s < 1 / 2 then 1 else if s = 1 / 2 then (1 + |Real.log σ|) ^ 2 else
          σ ^ (1 - 2 * s) * (1 + |Real.log σ|)) := by
  obtain ⟨C₁, hC₁, hreg₁⟩ := region_inner_bound hd hΩ_open hΩ_bdd hs1 hCΩ hbl
  obtain ⟨C₂, hC₂, hreg₂⟩ := region_mid_bound (s := s) hd hΩ_open hΩ_bdd ht₀ hCΩ hbl
  obtain ⟨C₃, hC₃, hreg₃⟩ := region_tail_bound hd hΩ_open hΩ_ne hΩ_bdd hs0 ht₀
  refine ⟨C₁ + C₂ + C₃, by positivity, fun {σ} hσ hσ_le ↦ ?_⟩
  obtain ⟨hint₁, hbd₁⟩ := hreg₁ hσ hσ_le; obtain ⟨hint₂, hbd₂⟩ := hreg₂ hσ hσ_le
  obtain ⟨hint₃, hbd₃⟩ := hreg₃ hσ hσ_le
  have h_ball_eq : ball (0 : E) (min (t₀ / 2) (1 / 2)) =
      ball (0 : E) σ ∪ (ball (0 : E) (min (t₀ / 2) (1 / 2)) \ ball (0 : E) σ) :=
    (union_sdiff_cancel (ball_subset_ball hσ_le)).symm
  have hint_ball : IntegrableOn (diffKernelIntegrand Ω s σ)
      (ball (0 : E) (min (t₀ / 2) (1 / 2))) volume := by
    rw [h_ball_eq]; exact hint₁.union hint₂
  have hint_all : Integrable (diffKernelIntegrand Ω s σ) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) (min (t₀ / 2) (1 / 2)))]
    exact hint_ball.union hint₃
  refine ⟨hint_all, ?_⟩
  change ∫ h : E, diffKernelIntegrand Ω s σ h ≤ _ * kernelPiecewise s σ
  rw [← integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := min (t₀ / 2) (1 / 2)))
      hint_all, h_ball_eq, setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_ball) hint₁ hint₂, ← h_ball_eq, add_mul, add_mul]
  exact add_le_add (add_le_add hbd₁ hbd₂) hbd₃

end RadialLiftingAndMainBound

end Papers.arxiv_2603_14250
