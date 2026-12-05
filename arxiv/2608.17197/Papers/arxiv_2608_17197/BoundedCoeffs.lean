module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17197.Defs
public import Papers.arxiv_2608_17197.CircleMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rotation Invariance, Regularity Implications, and Coefficient Boundedness

Formalizes the preliminary results in Section 2 and the coefficient bounds
in Section 3 of `arXiv:2608.17197`:

* Rotation invariance of unit-circle arcs, weak regular points, and classical regular points.
* Proposition 2.1: every regular point is a weak regular point
  (`isWeakRegularPoint_of_isRegularPoint`), whence every strong natural boundary is a classical
  natural boundary (`hasClassicalNaturalBoundary_of_hasStrongNaturalBoundary`).
* Integral and Fourier–Stieltjes identities for the localized Radon functional `iotaMeasure`.
* Proposition 3.1: representation of `a k` via
  `fourierStieltjes (iotaMeasure ...)`.
* Corollary 3.2 (repaired): fixed-`r` bound with `r ^ n k`,
  `sup_{0 < r < 1}` bound without `r ^ n k`, and fixed-`r` counterexample.
* Lemma 3.3: global weak regularity implies bounded coefficients.

## Source correspondence

* `main.tex` (`arXiv:2608.17197`):
  * Section 2: `circleArc_eq_mul_circleArc_one`,
    `isWeakRegularPoint_iff_rotatedCoeff`, `isRegularPoint_iff_rotatedCoeff`, Proposition 2.1
    (`isWeakRegularPoint_of_isRegularPoint`,
    `hasClassicalNaturalBoundary_of_hasStrongNaturalBoundary`).
  * Section 3: `norm_iotaMeasure_eq_intervalIntegral`,
    `norm_iotaMeasure_eq_shifted_intervalIntegral`, `fourierStieltjes_iotaMeasure`,
    `fourierStieltjes_iotaMeasure_eq_intervalIntegral`, Proposition 3.1
    (`coeff_eq_integral_fourierStieltjes_iotaMeasure`,
    `coeff_eq_intervalIntegral_fourierStieltjes_iotaMeasure`, `coeffProp_of_isWeakRegularPoint`),
    Corollary 3.2 (`coeff_norm_le_sup_iotaMeasure`, `coeff_norm_le_sup_arc`,
    `coeffCor_fixed_r_counterexample`), and Lemma 3.3
    (`bddAbove_norm_coeff_of_forall_isWeakRegularPoint`).

## Formalization notes

* Corollary 3.2 (`main.tex:133-138`) is repaired: for fixed
  `r ∈ (0, 1)`, the printed inequality `|a_k| ≤ (2π / (b - a)) sup_x ‖ι_x‖` omits the factor
  `r ^ n k` in the denominator (refuted by `coeffCor_fixed_r_counterexample`). The repaired
  fixed-`r` inequality is `coeff_norm_le_sup_iotaMeasure`, and taking `r → 1⁻` / `sup_{0 < r < 1}`
  yields `coeff_norm_le_sup_arc`.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Filter Set
open scoped Topology Real

noncomputable section

/-! ### Helper lemmas for rotation and unit-disc series -/

private theorem setIntegral_haarProb_circle_image_mul_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w₀ : Circle) (s : Set Circle) (F : Circle → E) :
    ∫ w in (w₀ * ·) '' s, F w ∂(TauCeti.haarProb Circle) =
      ∫ w in s, F (w₀ * w) ∂(TauCeti.haarProb Circle) := by
  let e : Circle ≃ᵐ Circle := (Homeomorph.mulLeft w₀).toMeasurableEquiv
  have hmap : (TauCeti.haarProb Circle).map e = TauCeti.haarProb Circle :=
    MeasureTheory.map_mul_left_eq_self (TauCeti.haarProb Circle) w₀
  have hpre : e ⁻¹' ((w₀ * ·) '' s) = s := by ext u; simp [e, Homeomorph.mulLeft]
  conv_lhs => rw [← hmap]
  rw [e.measurableEmbedding.setIntegral_map F ((w₀ * ·) '' s), hpre]; rfl

private theorem continuous_seriesEval_mul_circle {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (x : Circle) :
    Continuous fun w : Circle ↦ seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ)) := by
  refine (continuousOn_seriesEval hn hconv).comp_continuous (by fun_prop) fun w ↦ ?_
  simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0] using hr1

private theorem continuous_seriesEval_prod_circle {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Continuous fun p : Circle × Circle ↦ seriesEval a n ((r : ℂ) * (p.1 : ℂ) * (p.2 : ℂ)) := by
  refine (continuousOn_seriesEval hn hconv).comp_continuous (by fun_prop) fun p ↦ ?_
  simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0] using hr1

private theorem integrable_norm_seriesEval_circle {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Integrable (fun w : Circle ↦ ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖)
      (TauCeti.haarProb Circle) := by
  have hcont : Continuous fun w : Circle ↦ ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖ := by
    simpa only [Circle.coe_one, mul_one] using
      (continuous_seriesEval_mul_circle hn hconv hr0 hr1 1).norm
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem tsum_enorm_coeff_mul_pow_ne_top {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    (∑' m : ℕ, ENNReal.ofReal (‖a m‖ * r ^ n m)) ≠ ⊤ := by
  have hon : (lacunaryPowerSeries a n).OnOpenDisc 1 :=
    (hasUnitDiscConvergence_iff_onOpenDisc hn).mp hconv
  have hsum : Summable fun m : ℕ ↦ ‖a m‖ * r ^ n m :=
    ((hon.summable_norm_coeff_mul_pow (t := r) (by rwa [abs_of_nonneg hr0])).comp_injective
      hn.injective).congr fun m ↦ by simp [coeff_lacunaryPowerSeries_apply hn]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
    hsum]
  exact ENNReal.ofReal_ne_top

private theorem norm_sq_mul_sub_one_of_circle {r : ℝ} (w : Circle) :
    ‖(r : ℂ) * (w : ℂ) - 1‖ ^ 2 = (1 - r) ^ 2 + r * ‖(w : ℂ) - 1‖ ^ 2 := by
  have hsq : Complex.normSq (w : ℂ) = 1 := by rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    zero_mul, sub_zero, add_zero] at hsq ⊢
  linear_combination (r ^ 2 - r) * hsq

private theorem setIntegral_biUnion_finset_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (U : ι → Set α) (hU : ∀ i, MeasurableSet (U i))
    {f : α → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ s, U i, f x ∂μ ≤ ∑ i ∈ s, ∫ x in U i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (U a) ((⋃ i ∈ s, U i) \ U a) := disjoint_sdiff_self_right
    have hm2 : MeasurableSet ((⋃ i ∈ s, U i) \ U a) :=
      (Finset.measurableSet_biUnion s fun i _ ↦ hU i).diff (hU a)
    rw [← Set.union_sdiff_self,
      MeasureTheory.setIntegral_union hdisj hm2 hf_int.integrableOn hf_int.integrableOn]
    have hsub : ∫ x in (⋃ i ∈ s, U i) \ U a, f x ∂μ ≤ ∫ x in ⋃ i ∈ s, U i, f x ∂μ :=
      MeasureTheory.setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
        (Filter.Eventually.of_forall fun _ h ↦ h.1)
    linarith

private theorem norm_iotaMeasure_eq_setIntegral {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) :
    ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ =
      ∫ w in Circle.exp '' Set.Ioo a₀ b₀,
        ‖seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))‖ ∂(TauCeti.haarProb Circle) := by
  rw [norm_iotaMeasure_eq]
  have hnorm : (fun w : Circle ↦ ‖iotaDensity a n r a₀ b₀ x w‖) =
      (Circle.exp '' Set.Ioo a₀ b₀).indicator
        (fun w ↦ ‖seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))‖) := by
    ext w; rw [iotaDensity_def, norm_indicator_eq_indicator_norm]
  rw [hnorm, MeasureTheory.integral_indicator (measurableSet_exp_image_Ioo a₀ b₀)]

/-! ### Rotation invariance and regular-to-weak-regular implication -/

/-- Rotating `circleArc 1 ε` by `w₀ : Circle` produces `circleArc w₀ ε`. -/
theorem circleArc_eq_mul_circleArc_one (w₀ : Circle) (ε : ℝ) :
    circleArc w₀ ε = (w₀ * ·) '' circleArc 1 ε := by
  ext w
  simp only [Set.mem_image, mem_circleArc_iff, Circle.coe_one]
  constructor
  · intro hw
    refine ⟨w₀⁻¹ * w, ?_, mul_inv_cancel_left w₀ w⟩
    have h1 : ((w₀⁻¹ * w : Circle) : ℂ) - 1 = (w₀ : ℂ)⁻¹ * ((w : ℂ) - (w₀ : ℂ)) := by
      rw [Circle.coe_mul, Circle.coe_inv, mul_sub, inv_mul_cancel₀ (Circle.coe_ne_zero w₀)]
    rwa [h1, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
  · rintro ⟨u, hu, rfl⟩
    have h1 : ((w₀ * u : Circle) : ℂ) - (w₀ : ℂ) = (w₀ : ℂ) * ((u : ℂ) - 1) := by
      rw [Circle.coe_mul]; ring
    rwa [h1, norm_mul, Circle.norm_coe, one_mul]

/-- `w₀ : Circle` is a weak regular point of `seriesEval a n` if and only if `1 : Circle` is a
weak regular point of the rotated series `seriesEval (rotatedCoeff a n w₀) n`. -/
theorem isWeakRegularPoint_iff_rotatedCoeff {a : ℕ → ℂ} {n : ℕ → ℕ} {w₀ : Circle} :
    IsWeakRegularPoint a n w₀ ↔ IsWeakRegularPoint (rotatedCoeff a n w₀) n 1 := by
  simp only [isWeakRegularPoint_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ exists_congr fun M ↦
    forall₂_congr fun r _ ↦ forall_congr' fun _ ↦ ?_
  have hint :
      ∫ w in circleArc w₀ ε, ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖ ∂(TauCeti.haarProb Circle) =
        ∫ w in circleArc 1 ε, ‖seriesEval (rotatedCoeff a n w₀) n ((r : ℂ) * (w : ℂ))‖
          ∂(TauCeti.haarProb Circle) := by
    rw [circleArc_eq_mul_circleArc_one w₀ ε, setIntegral_haarProb_circle_image_mul_left]
    refine MeasureTheory.setIntegral_congr_fun (isOpen_circleArc 1 ε).measurableSet fun w _ ↦ ?_
    rw [Circle.coe_mul, seriesEval_rotatedCoeff]; ring_nf
  rw [hint]

/-- `w₀ : Circle` is a regular point of `seriesEval a n` if and only if `1 : Circle` is a regular
point of the rotated series `seriesEval (rotatedCoeff a n w₀) n`. -/
theorem isRegularPoint_iff_rotatedCoeff {a : ℕ → ℂ} {n : ℕ → ℕ} {w₀ : Circle} :
    IsRegularPoint a n w₀ ↔ IsRegularPoint (rotatedCoeff a n w₀) n 1 := by
  simp only [isRegularPoint_def, Circle.coe_one]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  have hmul : ∀ {z : ℂ}, z ∈ Metric.ball (1 : ℂ) δ → (w₀ : ℂ) * z ∈ Metric.ball (w₀ : ℂ) δ :=
    fun {z} hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show (w₀ : ℂ) * z - (w₀ : ℂ) = (w₀ : ℂ) * (z - 1) by ring, norm_mul, Circle.norm_coe,
        one_mul]
      simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hinv : ∀ {z : ℂ}, z ∈ Metric.ball (w₀ : ℂ) δ → (w₀ : ℂ)⁻¹ * z ∈ Metric.ball (1 : ℂ) δ :=
    fun {z} hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show (w₀ : ℂ)⁻¹ * z - 1 = (w₀ : ℂ)⁻¹ * (z - (w₀ : ℂ)) by
          rw [mul_sub, inv_mul_cancel₀ (Circle.coe_ne_zero w₀)],
        norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
      simpa [Metric.mem_ball, dist_eq_norm] using hz
  constructor
  · rintro ⟨F, hFan, hFeq⟩
    refine ⟨fun z ↦ F ((w₀ : ℂ) * z),
      hFan.comp (analyticOnNhd_const.mul analyticOnNhd_id) (fun _ hz ↦ hmul hz),
      fun z ⟨hzδ, hz1⟩ ↦ ?_⟩
    dsimp only; rw [hFeq ((w₀ : ℂ) * z) ⟨hmul hzδ, by simpa using hz1⟩, seriesEval_rotatedCoeff]
  · rintro ⟨G, hGan, hGeq⟩
    refine ⟨fun z ↦ G ((w₀ : ℂ)⁻¹ * z),
      hGan.comp (analyticOnNhd_const.mul analyticOnNhd_id) (fun _ hz ↦ hinv hz),
      fun z ⟨hzδ, hz1⟩ ↦ ?_⟩
    dsimp only
    rw [hGeq ((w₀ : ℂ)⁻¹ * z) ⟨hinv hzδ, by simpa using hz1⟩, seriesEval_rotatedCoeff,
      mul_inv_cancel_left₀ (Circle.coe_ne_zero w₀)]

private theorem isWeakRegularPoint_one_of_isRegularPoint_one {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) (hreg : IsRegularPoint a n 1) :
    IsWeakRegularPoint a n 1 := by
  rw [isRegularPoint_def, Circle.coe_one] at hreg
  obtain ⟨δ₀, hδ₀, F, hFan, hFeq⟩ := hreg
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  let ε : ℝ := 2 * Real.sin (δ / 2)
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos)
    (by linarith [min_le_right (δ₀ / 2) (1 / 2), Real.two_le_pi]))
  have hε_lt_δ₀ : ε < δ₀ := by
    have hsin := Real.abs_sin_le_abs (x := δ / 2)
    rw [abs_of_pos (half_pos hδ_pos)] at hsin
    have hε_le_δ : ε ≤ δ := by linarith [(le_abs_self _).trans hsin]
    exact hε_le_δ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
  let R : ℝ := 1 - ε ^ 2
  have hR_lt : R < 1 := by have : 0 < ε ^ 2 := sq_pos_of_pos hε_pos; linarith
  have hsub1 : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans_lt hR_lt
  have hsub2 : Metric.closedBall (1 : ℂ) ε ⊆ Metric.ball (1 : ℂ) δ₀ := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz; exact (hz.trans_lt hε_lt_δ₀ : dist z 1 < δ₀)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((continuousOn_seriesEval hn hconv).mono hsub1)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (1 : ℂ) ε).exists_bound_of_continuousOn
    (hFan.continuousOn.mono hsub2)
  let M : ℝ := max (max M₁ M₂) 0
  rw [isWeakRegularPoint_iff]
  refine ⟨ε, hε_pos, M, fun r hr0 hr1 ↦ ?_⟩
  have hbound : ∀ w ∈ circleArc 1 ε, ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖ ≤ M := fun w hw ↦ by
    rw [mem_circleArc_iff, Circle.coe_one] at hw
    by_cases hrR : r ≤ R
    · have hz : (r : ℂ) * (w : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
        simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg hr0.le] using hrR
      exact (hM₁ _ hz).trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hrR
      have h1r : 1 - r ≤ ε ^ 2 := by dsimp only [R] at hrR; linarith
      have hdist_sq : ‖(r : ℂ) * (w : ℂ) - 1‖ ^ 2 ≤ ε ^ 2 := by
        rw [norm_sq_mul_sub_one_of_circle]
        have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
        have hsq1 : (1 - r) ^ 2 ≤ (1 - r) * ε ^ 2 := by nlinarith
        have hsq2 : ‖(w : ℂ) - 1‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg ((w : ℂ) - 1)]
        linarith [mul_le_mul_of_nonneg_left hsq2 hr0.le]
      have hz1 : (r : ℂ) * (w : ℂ) ∈ Metric.closedBall (1 : ℂ) ε := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        nlinarith [norm_nonneg ((r : ℂ) * (w : ℂ) - 1), hε_pos]
      have hz2 : (r : ℂ) * (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          using hr1
      rw [← hFeq _ ⟨hsub2 hz1, hz2⟩]
      exact (hM₂ _ hz1).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine (MeasureTheory.setIntegral_mono_on
    (integrable_norm_seriesEval_circle hn hconv hr0.le hr1).integrableOn
    (integrable_const M).integrableOn (isOpen_circleArc 1 ε).measurableSet hbound).trans ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  exact mul_le_of_le_one_left (le_max_right _ _)
    ((MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq
      (by simp [MeasureTheory.measureReal_def]))

/-- Every classical regular point of `seriesEval a n` on `Circle` is a weak regular point. -/
theorem isWeakRegularPoint_of_isRegularPoint {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n) {w₀ : Circle}
    (hreg : IsRegularPoint a n w₀) :
    IsWeakRegularPoint a n w₀ := by
  rw [isWeakRegularPoint_iff_rotatedCoeff]
  exact isWeakRegularPoint_one_of_isRegularPoint_one hn
    (hasUnitDiscConvergence_rotatedCoeff hconv w₀) (isRegularPoint_iff_rotatedCoeff.mp hreg)

/-- If `Circle` is a strong natural boundary of `seriesEval a n`, then `Circle` is also a
classical natural boundary of `seriesEval a n`. -/
theorem hasClassicalNaturalBoundary_of_hasStrongNaturalBoundary {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    (hstrong : HasStrongNaturalBoundary a n) :
    HasClassicalNaturalBoundary a n :=
  (hasClassicalNaturalBoundary_def a n).mpr fun w hw ↦
    (hasStrongNaturalBoundary_def a n).mp hstrong w
      (isWeakRegularPoint_of_isRegularPoint hn hconv hw)

/-! ### Integral and Fourier–Stieltjes identities for `iotaMeasure` -/

/-- Total variation norm of `iotaMeasure` written as a normalized interval integral on
`a₀..b₀`. -/
theorem norm_iotaMeasure_eq_intervalIntegral {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (h2pi : b₀ - a₀ ≤ 2 * Real.pi) (x : Circle) :
    ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ =
      (2 * Real.pi)⁻¹ *
        ∫ θ in a₀..b₀, ‖seriesEval a n ((r : ℂ) * (Circle.exp θ : ℂ) * (x : ℂ))‖ := by
  rw [norm_iotaMeasure_eq_setIntegral, setIntegral_haarProb_circle_exp_image hab h2pi,
    smul_eq_mul]

/-- Total variation norm of `iotaMeasure` at `Circle.exp t` written as the shifted arc integral
over `(a₀ + t)..(b₀ + t)`. -/
theorem norm_iotaMeasure_eq_shifted_intervalIntegral {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (h2pi : b₀ - a₀ ≤ 2 * Real.pi) (t : ℝ) :
    ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ (Circle.exp t)‖ =
      (2 * Real.pi)⁻¹ *
        ∫ ϑ in (a₀ + t)..(b₀ + t), ‖seriesEval a n ((r : ℂ) * (Circle.exp ϑ : ℂ))‖ := by
  rw [norm_iotaMeasure_eq_intervalIntegral hn hconv hr0 hr1 hab h2pi (Circle.exp t)]
  congr 1
  have hcongr :
      (fun θ : ℝ ↦ ‖seriesEval a n ((r : ℂ) * (Circle.exp θ : ℂ) * (Circle.exp t : ℂ))‖) =
        fun θ : ℝ ↦ ‖seriesEval a n ((r : ℂ) * (Circle.exp (θ + t) : ℂ))‖ := by
    ext θ; rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  rw [hcongr]
  exact intervalIntegral.integral_comp_add_right
    (fun ϑ : ℝ ↦ ‖seriesEval a n ((r : ℂ) * (Circle.exp ϑ : ℂ))‖) t

/-- Fourier–Stieltjes transform of `iotaMeasure` at the integer character `m : ℤ`, expressed as a
set integral over `Circle.exp '' Set.Ioo a₀ b₀`. -/
theorem fourierStieltjes_iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) (m : ℤ) :
    fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
        (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd m)) =
      ∫ w in Circle.exp '' Set.Ioo a₀ b₀,
        (w : ℂ) ^ (-m) * seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))
          ∂(TauCeti.haarProb Circle) := by
  rw [fourierStieltjes_apply, iotaMeasure_apply]
  have heq :
      (fun w : Circle ↦
        (PontryaginDual.toContinuousMapℂ
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd m))⁻¹) w *
            iotaDensity a n r a₀ b₀ x w) =
        (Circle.exp '' Set.Ioo a₀ b₀).indicator
          (fun w : Circle ↦ (w : ℂ) ^ (-m) * seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))) := by
    ext w
    have hchar :
        (PontryaginDual.toContinuousMapℂ
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd m))⁻¹) w =
          (w : ℂ) ^ (-m) := by
      rw [PontryaginDual.toContinuousMapℂ_inv, ContinuousMap.coe_star, Pi.star_apply,
        PontryaginDual.toContinuousMapℂ_apply, Circle.pontryaginDualMulEquivInt_symm_apply]
      change star (((Circle.zpowContinuousMonoidHom m w) : Circle) : ℂ) = (w : ℂ) ^ (-m)
      rw [Circle.zpowContinuousMonoidHom_apply, Complex.star_def, ← Circle.coe_inv_eq_conj,
        Circle.coe_inv, Circle.coe_zpow, zpow_neg]
    rw [hchar, iotaDensity_def, Set.indicator_mul_right]
  rw [heq, MeasureTheory.integral_indicator (measurableSet_exp_image_Ioo a₀ b₀)]

/-- Fourier–Stieltjes transform of `iotaMeasure` written as the normalized interval integral on
`a₀..b₀`. -/
theorem fourierStieltjes_iotaMeasure_eq_intervalIntegral {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (h2pi : b₀ - a₀ ≤ 2 * Real.pi) (x : Circle) (m : ℤ) :
    fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
        (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd m)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in a₀..b₀,
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) *
            seriesEval a n ((r : ℂ) * (Circle.exp θ : ℂ) * (x : ℂ)) := by
  rw [fourierStieltjes_iotaMeasure, setIntegral_haarProb_circle_exp_image hab h2pi,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : ((Circle.exp θ : ℂ) ^ (-m)) = Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  rw [hexp]

/-! ### Coefficient representation via localized Fourier–Stieltjes transforms -/

private theorem integral_haarProb_circle_zpow (m : ℤ) :
    ∫ x : Circle, (x : ℂ) ^ m ∂(TauCeti.haarProb Circle) = if m = 0 then 1 else 0 := by
  rw [integral_haarProb_circle_eq_neg_pi_pi, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcongr : (fun θ : ℝ ↦ (Circle.exp θ : ℂ) ^ m) =
      fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
    ext θ; rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; ring
  rw [hcongr, intervalIntegral_exp_int_mul_I m]
  split_ifs with hm
  · rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  · simp

private theorem fourierStieltjes_iotaMeasure_eq_tsum {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (x : Circle) (k : ℕ) :
    fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
        (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) =
      ∑' m : ℕ, (a m * (r : ℂ) ^ n m *
        (∫ w in Circle.exp '' Set.Ioo a₀ b₀, (w : ℂ) ^ ((n m : ℤ) - (n k : ℤ))
          ∂(TauCeti.haarProb Circle))) * (x : ℂ) ^ n m := by
  rw [fourierStieltjes_iotaMeasure]
  have hfun : (fun w : Circle ↦
      (w : ℂ) ^ (-(n k : ℤ)) * seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))) =
      fun w : Circle ↦ ∑' m : ℕ,
        (w : ℂ) ^ (-(n k : ℤ)) * (a m * ((r : ℂ) * (w : ℂ) * (x : ℂ)) ^ n m) := by
    ext w; rw [seriesEval_apply, tsum_mul_left]
  rw [hfun, MeasureTheory.integral_tsum]
  · refine tsum_congr fun m ↦ ?_
    have hterm :
        (fun w : Circle ↦ (w : ℂ) ^ (-(n k : ℤ)) * (a m * ((r : ℂ) * (w : ℂ) * (x : ℂ)) ^ n m)) =
          fun w : Circle ↦
            (a m * (r : ℂ) ^ n m * (x : ℂ) ^ n m) * (w : ℂ) ^ ((n m : ℤ) - (n k : ℤ)) := by
      ext w; rw [mul_pow, mul_pow, ← zpow_natCast (w : ℂ) (n m), sub_eq_add_neg,
        zpow_add₀ (Circle.coe_ne_zero w)]; ring
    rw [hterm, MeasureTheory.integral_const_mul]; ring
  · intro m
    exact ((continuous_subtype_val.zpow₀ _ (fun w ↦ Or.inl (Circle.coe_ne_zero w))).mul
      (continuous_const.mul (((continuous_const.mul continuous_subtype_val).mul
        continuous_const).pow _))).aestronglyMeasurable
  · refine ne_top_of_le_ne_top (tsum_enorm_coeff_mul_pow_ne_top hn hconv hr0.le hr1)
      (tsum_le_tsum fun m ↦ ?_)
    have hnorm_eq : ∀ w : Circle,
        ‖(w : ℂ) ^ (-(n k : ℤ)) * (a m * ((r : ℂ) * (w : ℂ) * (x : ℂ)) ^ n m)‖ₑ =
          ENNReal.ofReal (‖a m‖ * r ^ n m) := fun w ↦ by
      simp [← ofReal_norm, Real.norm_of_nonneg hr0.le]
    simp_rw [hnorm_eq, MeasureTheory.lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right zero_le
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)

/-- Recovery of `a k` from `fourierStieltjes (iotaMeasure ...)` integrated against `x ^ (-n k)`
with respect to `TauCeti.haarProb Circle`. -/
theorem coeff_eq_integral_fourierStieltjes_iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (h2pi : b₀ - a₀ ≤ 2 * Real.pi) (k : ℕ) :
    a k = (2 * Real.pi : ℂ) / ((r : ℂ) ^ n k * ((b₀ - a₀ : ℝ) : ℂ)) *
      ∫ x : Circle,
        fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) *
          (x : ℂ) ^ (-(n k : ℤ))
        ∂(TauCeti.haarProb Circle) := by
  let U : Set Circle := Circle.exp '' Set.Ioo a₀ b₀
  let τ : Measure Circle := TauCeti.haarProb Circle
  have houter_eq :
      (fun x : Circle ↦
        fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) *
          (x : ℂ) ^ (-(n k : ℤ))) =
        fun x : Circle ↦ ∑' m : ℕ,
          (a m * (r : ℂ) ^ n m * (∫ w in U, (w : ℂ) ^ ((n m : ℤ) - (n k : ℤ)) ∂τ)) *
            (x : ℂ) ^ ((n m : ℤ) - (n k : ℤ)) := by
    ext x; rw [fourierStieltjes_iotaMeasure_eq_tsum hn hconv hr0 hr1 a₀ b₀ x k, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    rw [mul_assoc, ← zpow_natCast (x : ℂ) (n m), sub_eq_add_neg, zpow_add₀ (Circle.coe_ne_zero x)]
  have hint_norm_le : ∀ m : ℕ, ‖∫ w in U, (w : ℂ) ^ ((n m : ℤ) - (n k : ℤ)) ∂τ‖ ≤ 1 := fun m ↦ by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_exp_image_Ioo a₀ b₀)
      fun w _ ↦ by rw [norm_zpow, Circle.norm_coe, one_zpow],
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq
      (by simp [τ, MeasureTheory.measureReal_def])
  rw [houter_eq, MeasureTheory.integral_tsum]
  · have hterm_eq :
        (fun m : ℕ ↦
          ∫ x : Circle,
            (a m * (r : ℂ) ^ n m * (∫ w in U, (w : ℂ) ^ ((n m : ℤ) - (n k : ℤ)) ∂τ)) *
              (x : ℂ) ^ ((n m : ℤ) - (n k : ℤ)) ∂τ) =
          fun m : ℕ ↦
            if m = k then a k * (r : ℂ) ^ n k * (((b₀ - a₀ : ℝ) : ℂ) / (2 * Real.pi : ℂ))
            else 0 := by
      ext m; rw [MeasureTheory.integral_const_mul, integral_haarProb_circle_zpow]
      have hiff : (n m : ℤ) - (n k : ℤ) = 0 ↔ m = k := by
        rw [sub_eq_zero, Int.natCast_inj]; exact hn.injective.eq_iff
      split_ifs with h1 h2 h2
      · subst h2
        have hU_int : ∫ w in U, (1 : ℂ) ∂τ = ((b₀ - a₀ : ℝ) : ℂ) / (2 * Real.pi : ℂ) := by
          rw [setIntegral_haarProb_circle_exp_image hab.le h2pi, intervalIntegral.integral_const]
          simp [Complex.real_smul]; ring
        simp only [sub_self, zpow_zero, hU_int, mul_one]
      · exact False.elim (h2 (hiff.mp h1))
      · exact False.elim (h1 (hiff.mpr h2))
      · simp
    rw [hterm_eq, tsum_ite_eq]
    have hr_ne : (r : ℂ) ^ n k ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
    have hba_ne : ((b₀ - a₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hr_ne, hba_ne, h2pi_ne]
  · intro m
    exact (continuous_const.mul (continuous_subtype_val.zpow₀ _
      (fun x ↦ Or.inl (Circle.coe_ne_zero x)))).aestronglyMeasurable
  · refine ne_top_of_le_ne_top (tsum_enorm_coeff_mul_pow_ne_top hn hconv hr0.le hr1)
      (tsum_le_tsum fun m ↦ ?_)
    have hle : ∀ x : Circle,
        ‖(a m * (r : ℂ) ^ n m * (∫ w in U, (w : ℂ) ^ ((n m : ℤ) - (n k : ℤ)) ∂τ)) *
            (x : ℂ) ^ ((n m : ℤ) - (n k : ℤ))‖ ≤ ‖a m‖ * r ^ n m := fun x ↦ by
      rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one, norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
        (hint_norm_le m)
    refine (MeasureTheory.lintegral_mono (g := fun _ : Circle ↦ ENNReal.ofReal (‖a m‖ * r ^ n m))
      fun x ↦ ?_).trans_eq ?_
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle x)
    · rw [MeasureTheory.lintegral_const, measure_univ, mul_one,
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- Recovery of `a k` from `fourierStieltjes (iotaMeasure ...)` written as a normalized interval
integral over `(-π)..π`. -/
theorem coeff_eq_intervalIntegral_fourierStieltjes_iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (h2pi : b₀ - a₀ ≤ 2 * Real.pi) (k : ℕ) :
    a k = (2 * Real.pi : ℂ) / ((r : ℂ) ^ n k * ((b₀ - a₀ : ℝ) : ℂ)) *
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ x in (-Real.pi)..Real.pi,
          fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ (Circle.exp x))
            (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) *
            Complex.exp (-((n k : ℂ) * (x : ℂ) * Complex.I))) := by
  rw [coeff_eq_integral_fourierStieltjes_iotaMeasure hn hconv hr0 hr1 hab h2pi k,
    integral_haarProb_circle_eq_neg_pi_pi, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hexp : ((Circle.exp x : ℂ) ^ (-(n k : ℤ))) =
      Complex.exp (-((n k : ℂ) * (x : ℂ) * Complex.I)) := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  rw [hexp]

/-- Under `IsWeakRegularPoint a n 1`, extracts a symmetric interval `(-δ, δ)` (`0 < δ ≤ π`) on
which the radial $L^1$ integral is bounded and the coefficient identity holds on every subinterval
`(a₀, b₀) ⊆ (-δ, δ)`. -/
theorem coeffProp_of_isWeakRegularPoint {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    (hw : IsWeakRegularPoint a n 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧
      BddAbove
        {M : ℝ | ∃ r : ℝ, 0 < r ∧ r < 1 ∧
          M = ∫ w in Circle.exp '' Set.Ioo (-δ) δ,
            ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖ ∂(TauCeti.haarProb Circle)} ∧
      ∀ {a₀ b₀ : ℝ}, -δ ≤ a₀ → a₀ < b₀ → b₀ ≤ δ →
        ∀ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ),
          a k = (2 * Real.pi : ℂ) / ((r : ℂ) ^ n k * ((b₀ - a₀ : ℝ) : ℂ)) *
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ x in (-Real.pi)..Real.pi,
                fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ (Circle.exp x))
                  (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) *
                  Complex.exp (-((n k : ℂ) * (x : ℂ) * Complex.I))) := by
  rw [isWeakRegularPoint_iff] at hw
  obtain ⟨ε, hε, M, hM⟩ := hw
  let δ : ℝ := min ε Real.pi
  have hδ0 : 0 < δ := lt_min hε Real.pi_pos
  have hδpi : δ ≤ Real.pi := min_le_right ε Real.pi
  have hsub : Circle.exp '' Set.Ioo (-δ) δ ⊆ circleArc 1 ε := by
    rw [← centeredArc_eq_exp_Ioo hδpi, ← circleArc_one_eq_centeredArc hδ0 hδpi]
    intro w hw'; rw [mem_circleArc_iff, Circle.coe_one]
    have hsin : 2 * Real.sin (δ / 2) ≤ δ := by
      have h1 := Real.abs_sin_le_abs (x := δ / 2)
      rw [abs_of_pos (half_pos hδ0)] at h1; linarith [(le_abs_self _).trans h1]
    exact lt_of_lt_of_le hw' (hsin.trans (min_le_left ε Real.pi))
  refine ⟨δ, hδ0, hδpi, ⟨M, ?_⟩, ?_⟩
  · rintro _ ⟨r, hr0, hr1, rfl⟩
    have hint := (integrable_norm_seriesEval_circle hn hconv hr0.le hr1).integrableOn
      (s := circleArc 1 ε)
    exact (MeasureTheory.setIntegral_mono_set hint (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hsub h)).trans (hM r hr0 hr1)
  · intro a₀ b₀ ha₀ hab hb₀ r hr0 hr1 k
    exact coeff_eq_intervalIntegral_fourierStieltjes_iotaMeasure hn hconv hr0 hr1 hab
      (by linarith) k

/-! ### Coefficient bounds and global weak regularity -/

private theorem exists_bound_norm_iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Circle, ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_seriesEval_prod_circle hn hconv hr0.le hr1).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [norm_iotaMeasure_eq_setIntegral]
  have hint : Integrable (fun w : Circle ↦ ‖seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))‖)
      (TauCeti.haarProb Circle) :=
    (continuous_seriesEval_mul_circle hn hconv hr0.le hr1 x).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (MeasureTheory.setIntegral_le_integral hint (ae_of_all _ fun _ ↦ norm_nonneg _)).trans
    ((MeasureTheory.integral_mono hint (integrable_const (max C 0)) fun w ↦
      (hC (w, x) (Set.mem_univ _)).trans (le_max_left _ _)).trans_eq (by simp))

/-- For fixed `r ∈ (0, 1)`, the total variation norms `‖iotaMeasure ... x‖` are uniformly bounded
above as `x` ranges over `Circle`. -/
theorem bddAbove_norm_iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) :
    BddAbove (Set.range fun x : Circle ↦ ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖) := by
  obtain ⟨C, _, hC⟩ := exists_bound_norm_iotaMeasure hn hconv hr0 hr1 a₀ b₀
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

private theorem integrable_fourierStieltjes_iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ) (k : ℕ) :
    Integrable
      (fun x : Circle ↦
        fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) *
          (x : ℂ) ^ (-(n k : ℤ)))
      (TauCeti.haarProb Circle) := by
  obtain ⟨C, _, hC⟩ := exists_bound_norm_iotaMeasure hn hconv hr0 hr1 a₀ b₀
  have hmeas_fs : AEStronglyMeasurable
      (fun x : Circle ↦
        fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
          (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))))
      (TauCeti.haarProb Circle) := by
    simp_rw [fourierStieltjes_iotaMeasure]
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := (TauCeti.haarProb Circle).restrict (Circle.exp '' Set.Ioo a₀ b₀))
      ((((continuous_subtype_val.comp continuous_snd).zpow₀ _
        (fun p ↦ Or.inl (Circle.coe_ne_zero p.2))).mul
        ((continuous_seriesEval_prod_circle hn hconv hr0.le hr1).comp
          continuous_swap)).stronglyMeasurable)).aestronglyMeasurable
  refine Integrable.of_bound
    (hmeas_fs.mul ((continuous_subtype_val.zpow₀ _
      (fun x ↦ Or.inl (Circle.coe_ne_zero x))).aestronglyMeasurable))
    C (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
  exact (norm_fourierStieltjes_le _ _).trans (hC x)

/-- Fixed-`r` coefficient bound: for `0 < r < 1`,
`‖a k‖ ≤ (2π / (r ^ n k * (b₀ - a₀))) * ⨆ x : Circle, ‖iotaMeasure ... x‖`. -/
theorem coeff_norm_le_sup_iotaMeasure {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (h2pi : b₀ - a₀ ≤ 2 * Real.pi) (k : ℕ) :
    ‖a k‖ ≤ (2 * Real.pi) / (r ^ n k * (b₀ - a₀)) *
      ⨆ x : Circle, ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ := by
  have heq := coeff_eq_integral_fourierStieltjes_iotaMeasure hn hconv hr0 hr1 hab h2pi k
  have hnorm_pref : ‖(2 * Real.pi : ℂ) / ((r : ℂ) ^ n k * ((b₀ - a₀ : ℝ) : ℂ))‖ =
      (2 * Real.pi) / (r ^ n k * (b₀ - a₀)) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
  have hbdd := bddAbove_norm_iotaMeasure hn hconv hr0 hr1 a₀ b₀
  have hmono :
      ‖∫ x : Circle,
          fourierStieltjes (iotaMeasure hn hconv hr0 hr1 a₀ b₀ x)
            (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (n k : ℤ))) *
            (x : ℂ) ^ (-(n k : ℤ)) ∂(TauCeti.haarProb Circle)‖ ≤
        ⨆ x : Circle, ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono
        (integrable_fourierStieltjes_iotaMeasure hn hconv hr0 hr1 a₀ b₀ k).norm
        (integrable_const (⨆ x : Circle, ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖))
        fun x ↦ ?_).trans_eq (by simp))
    rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
    exact (norm_fourierStieltjes_le _ _).trans (le_ciSup hbdd x)
  rw [heq, norm_mul, hnorm_pref]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Uniform `r ∈ (0, 1)` bound on `‖iotaMeasure ... x‖` yields `‖a k‖ ≤ (2π / (b₀ - a₀)) * M` by
letting `r → 1⁻`. -/
theorem coeff_norm_le_of_forall_iotaMeasure_le {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) (h2pi : b₀ - a₀ ≤ 2 * Real.pi) {M : ℝ}
    (hM : ∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (x : Circle),
      ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ ≤ M) (k : ℕ) :
    ‖a k‖ ≤ (2 * Real.pi) / (b₀ - a₀) * M := by
  have hle : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖a k‖ ≤ (2 * Real.pi) / (r ^ n k * (b₀ - a₀)) * M := by
    rintro r ⟨hr0, hr1⟩
    exact (coeff_norm_le_sup_iotaMeasure hn hconv hr0 hr1 hab h2pi k).trans
      (mul_le_mul_of_nonneg_left (ciSup_le (hM r hr0 hr1)) (by positivity))
  have htend :
      Tendsto (fun r : ℝ ↦ (2 * Real.pi) / (r ^ n k * (b₀ - a₀)) * M)
        (𝓝[<] (1 : ℝ)) (𝓝 ((2 * Real.pi) / (b₀ - a₀) * M)) := by
    have hlim : (2 * Real.pi) / ((1 : ℝ) ^ n k * (b₀ - a₀)) * M =
        (2 * Real.pi) / (b₀ - a₀) * M := by rw [one_pow, one_mul]
    rw [← hlim]
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hden : ((1 : ℝ) ^ n k * (b₀ - a₀)) ≠ 0 := by
      rw [one_pow, one_mul]; exact sub_ne_zero.mpr hab.ne'
    exact (tendsto_const_nhds.div ((tendsto_id.pow (n k)).mul tendsto_const_nhds) hden).mul
      tendsto_const_nhds
  exact ge_of_tendsto htend (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) hle)

/-- Taking the supremum over `r ∈ (0, 1)` and translations `t : ℝ` yields the arc-integral bound
without the denominator factor `r ^ n k`. -/
theorem coeff_norm_le_sup_arc {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) (h2pi : b₀ - a₀ ≤ 2 * Real.pi)
    (hbdd : BddAbove
      (Set.range fun p : Set.Ioo (0 : ℝ) 1 × ℝ ↦
        (2 * Real.pi)⁻¹ * ∫ ϑ in (a₀ + p.2)..(b₀ + p.2),
          ‖seriesEval a n ((p.1.1 : ℂ) * (Circle.exp ϑ : ℂ))‖))
    (k : ℕ) :
    ‖a k‖ ≤ (2 * Real.pi) / (b₀ - a₀) *
      ⨆ p : Set.Ioo (0 : ℝ) 1 × ℝ,
        (2 * Real.pi)⁻¹ * ∫ ϑ in (a₀ + p.2)..(b₀ + p.2),
          ‖seriesEval a n ((p.1.1 : ℂ) * (Circle.exp ϑ : ℂ))‖ := by
  refine coeff_norm_le_of_forall_iotaMeasure_le hn hconv hab h2pi (fun r hr0 hr1 x ↦ ?_) k
  rw [← Circle.exp_arg x,
    norm_iotaMeasure_eq_shifted_intervalIntegral hn hconv hr0 hr1 hab.le h2pi]
  exact le_ciSup hbdd (⟨r, hr0, hr1⟩, Complex.arg (x : ℂ))

/-- Counterexample showing that at a fixed radius `r ∈ (0, 1)`, the bound without `r ^ n k` or
`sup_{0 < r < 1}` fails for `f(z) = z`, `r = 1 / 2`, and `(a₀, b₀) = (-1, 1)`. -/
theorem coeffCor_fixed_r_counterexample :
    ∃ (a : ℕ → ℂ) (n : ℕ → ℕ) (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n),
      IsWeakRegularPoint a n 1 ∧
      ∃ (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (a₀ b₀ : ℝ),
        a₀ < b₀ ∧ b₀ - a₀ ≤ 2 * Real.pi ∧
        ¬ (‖a 0‖ ≤ (2 * Real.pi) / (b₀ - a₀) *
            ⨆ x : Circle, ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖) := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  let n : ℕ → ℕ := fun k ↦ k + 1
  have hn : StrictMono n := fun i j hij ↦ Nat.add_lt_add_right hij 1
  have hsplit : ∀ z : ℂ, (fun k : ℕ ↦ a k * z ^ n k) = fun k : ℕ ↦ if k = 0 then z else 0 :=
    fun z ↦ by ext k; split_ifs with hk <;> simp [a, n, hk]
  have heval : ∀ z : ℂ, seriesEval a n z = z := fun z ↦ by
    rw [seriesEval_def, hsplit z, tsum_ite_eq]
  have hconv : HasUnitDiscConvergence a n := hasUnitDiscConvergence_iff.mpr fun z _ ↦ by
    rw [hsplit z]; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [Finset.mem_singleton.not.mp hk]
  have hw : IsWeakRegularPoint a n 1 := by
    rw [isWeakRegularPoint_iff]
    refine ⟨1, one_pos, 1, fun r hr0 hr1 ↦ ?_⟩
    have hbd : ∀ w ∈ circleArc 1 1, ‖seriesEval a n ((r : ℂ) * (w : ℂ))‖ ≤ 1 := fun w _ ↦ by
      rw [heval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Circle.norm_coe]
      linarith
    refine (MeasureTheory.setIntegral_mono_on
      (integrable_norm_seriesEval_circle hn hconv hr0.le hr1).integrableOn
      (integrable_const _).integrableOn (isOpen_circleArc 1 1).measurableSet hbd).trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq
      (by simp [MeasureTheory.measureReal_def])
  refine ⟨a, n, hn, hconv, hw, 1 / 2, by norm_num, by norm_num, -1, 1, by norm_num,
    by linarith [Real.two_le_pi], ?_⟩
  have hnorm_iota : ∀ x : Circle,
      ‖iotaMeasure hn hconv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (-1) 1 x‖ = (2 * Real.pi)⁻¹ := fun x ↦ by
    rw [norm_iotaMeasure_eq_intervalIntegral hn hconv (by norm_num) (by norm_num)
      (by norm_num : (-1 : ℝ) ≤ 1) (by linarith [Real.two_le_pi]) x]
    have hcongr :
        (fun θ : ℝ ↦ ‖seriesEval a n (((1 / 2 : ℝ) : ℂ) * (Circle.exp θ : ℂ) * (x : ℂ))‖) =
          fun _ : ℝ ↦ (1 / 2 : ℝ) := by
      ext θ; rw [heval, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [show (⨆ x : Circle, ‖iotaMeasure hn hconv (by norm_num) (by norm_num) (-1) 1 x‖) =
      (2 * Real.pi)⁻¹ by simp_rw [hnorm_iota]; exact ciSup_const,
    show ‖a 0‖ = 1 by simp [a],
    show (2 * Real.pi) / (1 - -1) * (2 * Real.pi)⁻¹ = 1 / 2 by
      rw [show (1 : ℝ) - -1 = 2 by norm_num]; field_simp [Real.pi_ne_zero]]
  norm_num

/-- If every point on `Circle` is a weak regular point of `seriesEval a n`, then the coefficient
norms `k ↦ ‖a k‖` are bounded above. -/
theorem bddAbove_norm_coeff_of_forall_isWeakRegularPoint {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    (hall : ∀ w : Circle, IsWeakRegularPoint a n w) :
    BddAbove (Set.range fun k : ℕ ↦ ‖a k‖) := by
  choose ε hε M hM using fun w ↦ isWeakRegularPoint_iff.mp (hall w)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun w : Circle ↦ circleArc w (ε w))
    (fun w ↦ isOpen_circleArc w (ε w))
    (fun w _ ↦ Set.mem_iUnion.mpr ⟨w, self_mem_circleArc (hε w)⟩)
  let K : ℝ := ∑ w ∈ s, M w
  have hfull : ∀ (r : ℝ), 0 < r → r < 1 →
      ∫ u : Circle, ‖seriesEval a n ((r : ℂ) * (u : ℂ))‖ ∂(TauCeti.haarProb Circle) ≤ K := by
    intro r hr0 hr1
    rw [← MeasureTheory.setIntegral_univ,
      ← Set.eq_univ_iff_forall.mpr fun u ↦ hs (Set.mem_univ u)]
    refine (setIntegral_biUnion_finset_le s (fun w ↦ circleArc w (ε w))
      (fun w ↦ (isOpen_circleArc w (ε w)).measurableSet)
      (integrable_norm_seriesEval_circle hn hconv hr0.le hr1) (fun _ ↦ norm_nonneg _)).trans
      (Finset.sum_le_sum fun w _ ↦ hM w r hr0 hr1)
  have hiota_le : ∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (x : Circle),
      ‖iotaMeasure hn hconv hr0 hr1 (-Real.pi) Real.pi x‖ ≤ K := fun r hr0 hr1 x ↦ by
    rw [norm_iotaMeasure_eq_setIntegral]
    have hint_x : Integrable (fun w : Circle ↦ ‖seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))‖)
        (TauCeti.haarProb Circle) :=
      (continuous_seriesEval_mul_circle hn hconv hr0.le hr1 x).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (MeasureTheory.setIntegral_le_integral hint_x (ae_of_all _ fun _ ↦ norm_nonneg _))
      |>.trans ?_
    have hmul : (fun w : Circle ↦ ‖seriesEval a n ((r : ℂ) * (w : ℂ) * (x : ℂ))‖) =
        fun w : Circle ↦ ‖seriesEval a n ((r : ℂ) * ((w * x : Circle) : ℂ))‖ := by
      ext w; rw [Circle.coe_mul, mul_assoc]
    rw [hmul, MeasureTheory.integral_mul_right_eq_self
      (fun u : Circle ↦ ‖seriesEval a n ((r : ℂ) * (u : ℂ))‖) x]
    exact hfull r hr0 hr1
  refine ⟨(2 * Real.pi) / (Real.pi - (-Real.pi)) * K, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact coeff_norm_le_of_forall_iotaMeasure_le hn hconv (by linarith [Real.pi_pos])
    (by linarith) hiota_le k

end

end Papers.arxiv_2608_17197
