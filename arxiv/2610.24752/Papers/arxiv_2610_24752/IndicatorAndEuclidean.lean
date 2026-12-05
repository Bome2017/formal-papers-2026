module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24752.Defs
public import Papers.arxiv_2610_24752.Prelims
public import Papers.arxiv_2610_24752.EuclideanMeasure
public import Papers.arxiv_2610_24752.FatAnnuliLower
public import Papers.arxiv_2610_24752.FatAnnuliUpper
public import Papers.arxiv_2610_24752.FatAnnuliMain
public import Papers.arxiv_2610_24752.ThinAnnuli
public import Papers.arxiv_2610_24752.IndicatorEnergy

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Indicator-Energy Capacity Equivalences and Euclidean Estimates

This module formalizes the remaining indicator-energy equivalences and Euclidean corollaries of
`arxiv-2610.24752` under standard Lean axioms:

* Two-sided ball indicator energy estimates (`fracEnergy_indicator_ball_ge`,
  `fracEnergy_indicator_ball_two_sided`) valid for all radii `0 < r` with
  `ENNReal.ofReal (2 * r) < ediam (univ : Set X)`.
* Borel measurability and interval integrability of radial indicator energies on
  `OpensMeasurableSpace` metric measure spaces (`measurable_fracEnergy_indicator_ball`,
  `intervalIntegrable_fracEnergy_indicator_rpow`,
  `intervalIntegrable_fracEnergy_indicator_rpow_norm`, `rpow_one_div_mul_neg_div_eq`,
  `fracEnergy_rpow_neg_p_div_eq`).
* `Corollary 4.7` (`ind_fat annuli`, `main.tex:1898-1920`):
  `relCap_fat_annulus_equiv_indicator` and `relCap_fat_annulus_equiv_indicator_of_le`.
* Repaired `Corollary 4.8` (`ind_thin annuli`, `main.tex:1923-1929`, requiring `s * p < η`):
  `relCap_thin_annulus_equiv_indicator` and `relCap_thin_annulus_equiv_indicator_of_le`.
* `Corollary 1.2` (`coro_14.9`, `main.tex:404-420`):
  `relCap_euclidean_fat_equiv_indicator`, `relCap_euclidean_thin_equiv_indicator`, and
  `relCap_euclidean_fat_and_thin_equiv_indicator` on `EuclideanSpace ℝ (Fin n)`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

/-! ### 1. Lower and Two-Sided Energy Bounds for Ball Indicators -/

section IndicatorLowerBound

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma one_le_cD_ind_eucl {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (x₀ : X) : 1 ≤ cD :=
  hD.one_le_of_exists_closedBall_pos_ne_top ⟨x₀, 1, one_pos,
    (measure_ball_pos_of_openPos μ x₀ one_pos).trans_le (measure_mono ball_subset_closedBall),
    measure_closedBall_ne_top_of_bounded⟩

omit [PseudoMetricSpace X] in
private lemma median_eq_const_ind {μ : Measure X} {u : X → ℝ} {E : Set X}
    (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) (c : ℝ) (hu : ∀ x ∈ E, u x = c) :
    median μ u E = c := by
  rw [median_def]
  have hc_mem : c ∈ {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2} := by
    have hempty : E ∩ {x | c < u x} = ∅ := by
      ext x; simpa [Set.mem_ofPred_eq] using fun hx ↦ (hu x hx).le
    change μ (E ∩ {x | c < u x}) < μ E / 2
    rw [hempty, measure_empty]; exact ENNReal.div_pos hE_pos.ne' ENNReal.ofNat_ne_top
  have hc_lb : ∀ M ∈ {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2}, c ≤ M := by
    intro M hM; by_contra! hlt
    have heq : E ∩ {x | M < u x} = E := by
      ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by change M < u x; rw [hu x hx]; exact hlt⟩⟩
    change μ (E ∩ {x | M < u x}) < μ E / 2 at hM; rw [heq] at hM
    exact (not_lt_of_ge (ENNReal.half_lt_self hE_pos.ne' hE_fin).le) hM
  exact le_antisymm (csInf_le ⟨c, hc_lb⟩ hc_mem) (le_csInf ⟨c, hc_mem⟩ hc_lb)

/-- Energy lower bound for ball indicator functions valid for all `0 < r` with
`ENNReal.ofReal (2 * r) < ediam (univ : Set X)` (without requiring `ENNReal.ofReal (4 * r)` or
`ENNReal.ofReal (8 * r)` below `ediam univ`). -/
theorem fracEnergy_indicator_ball_ge [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {s p : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (O : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal (2 * r) < ediam (univ : Set X) →
      ENNReal.ofReal c * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
        fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hEmpty O⟩
  have hcD : 1 ≤ cD := one_le_cD_ind_eucl hD x₀
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le hcD
  have h1sub_pos : 0 < 1 - (cRD : ℝ) := sub_pos.mpr (by exact_mod_cast hRD.lt_one)
  let C_step : ℝ := if q = ⊤ then 2 * (3 : ℝ) ^ (s * p)
    else (2 : ℝ) ^ (1 + p / q.toReal) *
      ((1 - (cRD : ℝ))⁻¹ * (3 : ℝ) ^ (s * q.toReal) * (cD : ℝ) ^ 4) ^ (p / q.toReal)
  have hC_step : 0 < C_step := by dsimp [C_step]; split_ifs <;> positivity
  refine ⟨C_step⁻¹, inv_pos.mpr hC_step, fun O {r} hr hdiam ↦ ?_⟩
  let E : Set X := ball O r
  let F : Set X := ball O (2 * r) \ ball O r
  let u : X → ℝ := E.indicator fun _ ↦ (1 : ℝ)
  have hu : Measurable u := measurable_const.indicator measurableSet_ball
  have hE_meas : MeasurableSet E := measurableSet_ball
  have hF_meas : MeasurableSet F := measurableSet_ball.diff measurableSet_ball
  have hE_pos : 0 < μ E := measure_ball_pos_of_openPos μ O hr
  have hE_fin : μ E ≠ ∞ := measure_ball_ne_top_of_bounded
  have hF_ge : ENNReal.ofReal (1 - (cRD : ℝ)) * μ (ball O (2 * r)) ≤ μ F := by
    have hann := hRD.measure_annulus_ge O hr hdiam
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg cRD)] at hann
  have hF_pos : 0 < μ F := lt_of_lt_of_le (ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr h1sub_pos).ne'
    (measure_ball_pos_of_openPos μ O (by positivity)).ne') hF_ge
  have hF_fin : μ F ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_ne_top_of_bounded (measure_mono sdiff_subset)
  have hF_inv_mul : (μ F)⁻¹ * μ E ≤ ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) := by
    have hE_le : ENNReal.ofReal (1 - (cRD : ℝ)) * μ E ≤ μ F :=
      (mul_le_mul_right (measure_mono (ball_subset_ball (by linarith))) _).trans hF_ge
    have hinv := ENNReal.inv_le_inv.mpr hE_le
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h1sub_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos h1sub_pos] at hinv
    calc (μ F)⁻¹ * μ E
      _ ≤ ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) * ((μ E)⁻¹ * μ E) :=
        (mul_le_mul_left hinv (μ E)).trans_eq (by ring)
      _ = ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) := by
        rw [ENNReal.inv_mul_cancel hE_pos.ne' hE_fin, mul_one]
  have hmE : median μ u E = 1 :=
    median_eq_const_ind hE_pos hE_fin 1 fun x hx ↦ indicator_of_mem hx _
  have hmF : median μ u F = 0 :=
    median_eq_const_ind hF_pos hF_fin 0 fun y hy ↦ indicator_of_notMem hy.2 _
  have hdist : ∀ {x y : X}, x ∈ E → y ∈ F →
      0 < dist x y ∧ dist x y < 3 * r ∧ ball x (dist x y) ⊆ ball O (4 * r) := fun {x y} hx hy ↦ by
    have hxO : dist x O < r := mem_ball.mp hx
    have hyO_lt : dist y O < 2 * r := mem_ball.mp hy.1
    have hyO_ge : r ≤ dist y O := by simpa [F, mem_ball] using hy.2
    have hxy_lt : dist x y < 3 * r := by linarith [dist_triangle x O y, dist_comm O y]
    refine ⟨by linarith [dist_triangle y x O, dist_comm y x], hxy_lt, fun z hz ↦ ?_⟩
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z x O]
  have hμ_ball_xy : ∀ {x y : X}, x ∈ E → y ∈ F →
      μ (ball x (dist x y)) ≤ (cD : ℝ≥0∞) ^ 4 * μ E := fun hx hy ↦
    (measure_mono (hdist hx hy).2.2).trans (by
      simpa [show (2 : ℝ) ^ 2 * r = 4 * r by ring] using measure_ball_two_pow_mul_le hD 2 O hr)
  have hstep : 1 ≤ ENNReal.ofReal C_step * (ENNReal.ofReal (r ^ (s * p)) / μ E) *
      ∫⁻ x in E, (fracInner μ s q u x) ^ p ∂μ := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (|median μ u E - median μ u F| ^ p) by simp [hmE, hmF]]
    by_cases htop : q = ⊤
    · subst htop
      have hmed := median_sub_median_pow_le_top hu hE_meas hE_pos hE_fin hF_meas hF_pos hF_fin hp0
      have hess : ∀ x ∈ E,
          (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ≤
            ENNReal.ofReal ((3 : ℝ) ^ (s * p) * r ^ (s * p)) * (fracInner μ s ⊤ u x) ^ p :=
        fun x hx ↦ by
          have hess1 : essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ ≤
              ENNReal.ofReal ((3 * r) ^ s) * fracInner μ s ⊤ u x := by
            rw [fracInner_top]; refine essSup_le_of_ae_le _ ?_
            filter_upwards [ae_le_essSup (μ := μ) (f := fun y ↦ if dist x y = 0 then (0 : ℝ≥0∞)
              else ENNReal.ofReal (|u x - u y| / dist x y ^ s))] with y hy
            by_cases hyF : y ∈ F
            · rw [indicator_of_mem hyF]; obtain ⟨hxy_pos, hxy_lt, _⟩ := hdist hx hyF
              calc ENNReal.ofReal |u x - u y|
                _ = ENNReal.ofReal (dist x y ^ s) *
                    ENNReal.ofReal (|u x - u y| / dist x y ^ s) := by
                  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hxy_pos.le s),
                    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hxy_pos s).ne']
                _ ≤ _ := mul_le_mul (ENNReal.ofReal_le_ofReal
                  (Real.rpow_le_rpow hxy_pos.le hxy_lt.le hs0.le))
                  (by simpa [hxy_pos.ne'] using hy) zero_le zero_le
            · rw [indicator_of_notMem hyF]; exact zero_le
          have hpow1 := ENNReal.rpow_le_rpow hess1 hp0.le
          rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul (by positivity),
            Real.mul_rpow zero_le_three hr.le] at hpow1
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at hmed
      have hint := (lintegral_mono_ae ((ae_restrict_iff' (μ := μ) hE_meas).mpr
        (Eventually.of_forall hess))).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      refine (hmed.trans (mul_le_mul_right (mul_le_mul_right hint _) _)).trans_eq ?_
      dsimp [C_step]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]; ring
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      have hmed := median_sub_median_pow_le_of_ne_top hu hE_meas hE_pos hE_fin hF_meas hF_pos hF_fin
        hp0 hqr
      let Cq : ℝ := (3 : ℝ) ^ (s * q.toReal) * (cD : ℝ) ^ 4
      let C_ball : ℝ≥0∞ := ENNReal.ofReal (Cq * r ^ (s * q.toReal)) * μ E
      have hC_ball : C_ball ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_fin
      have hpt_xy : ∀ x ∈ E, ∀ y ∈ F, ENNReal.ofReal (|u x - u y| ^ q.toReal) ≤
          C_ball * fracKernel μ s q.toReal u x y := fun x hx y hy ↦ by
        obtain ⟨hxy_pos, hxy_lt, _⟩ := hdist hx hy
        let D : ℝ≥0∞ := ENNReal.ofReal (dist x y ^ (s * q.toReal)) * μ (ball x (dist x y))
        have hD_pos : D ≠ 0 := (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos hxy_pos _)).ne'
          (measure_ball_pos_of_openPos μ x hxy_pos).ne').ne'
        have hD_le : D ≤ C_ball := by
          have hcoe : ((cD : ℝ≥0∞) ^ 4) = ENNReal.ofReal ((cD : ℝ) ^ 4) := by
            rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
          refine (mul_le_mul (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hxy_pos.le hxy_lt.le
            (mul_pos hs0 hqr).le)) (hμ_ball_xy hx hy) zero_le zero_le).trans_eq ?_
          rw [hcoe, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow zero_le_three hr.le]; dsimp [C_ball, Cq]; congr 2; ring
        calc ENNReal.ofReal (|u x - u y| ^ q.toReal)
          _ = D * fracKernel μ s q.toReal u x y := by
            rw [fracKernel_of_dist_pos hqr hxy_pos, ENNReal.mul_div_cancel hD_pos
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top_of_bounded)]
          _ ≤ C_ball * fracKernel μ s q.toReal u x y := mul_le_mul_left hD_le _
      have hinner : ∀ x ∈ E,
          (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ) ^ (p / q.toReal) ≤
            ENNReal.ofReal (((1 - (cRD : ℝ))⁻¹ * Cq) ^ (p / q.toReal) * r ^ (s * p)) *
              (fracInner μ s q u x) ^ p := fun x hx ↦ by
        have hint_y : ∫⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ ≤
            C_ball * ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ :=
          ((lintegral_mono_ae ((ae_restrict_iff' (μ := μ) hF_meas).mpr
            (Eventually.of_forall (hpt_xy x hx)))).trans_eq
            (lintegral_const_mul' _ _ hC_ball)).trans
            (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
        have havg : ⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ ≤
            ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹ * (Cq * r ^ (s * q.toReal))) *
              ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
          calc (μ F)⁻¹ * ∫⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ
            _ ≤ ((μ F)⁻¹ * μ E) * (ENNReal.ofReal (Cq * r ^ (s * q.toReal)) *
                ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) :=
              (mul_le_mul_right hint_y _).trans_eq (by dsimp [C_ball]; ring)
            _ ≤ ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) * _ := mul_le_mul_left hF_inv_mul _
            _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1sub_pos.le)]
        have hpq : 0 ≤ p / q.toReal := (div_pos hp0 hqr).le
        have hpow := ENNReal.rpow_le_rpow havg hpq
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hpq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq,
          show (1 - (cRD : ℝ))⁻¹ * (Cq * r ^ (s * q.toReal)) =
            ((1 - (cRD : ℝ))⁻¹ * Cq) * r ^ (s * q.toReal) by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le,
          show s * q.toReal * (p / q.toReal) = s * p by field_simp [hqr.ne'],
          show (∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) ^ (p / q.toReal) =
            (fracInner μ s q u x) ^ p by
              rw [fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]] at hpow
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at hmed
      have hint_x := (lintegral_mono_ae ((ae_restrict_iff' (μ := μ) hE_meas).mpr
        (Eventually.of_forall hinner))).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      refine (hmed.trans (mul_le_mul_right (mul_le_mul_right hint_x _) _)).trans_eq ?_
      dsimp [C_step, Cq]; simp only [htop, ↓reduceIte, mul_assoc]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.div_eq_inv_mul]; ring
  have hstep_full : 1 ≤ ENNReal.ofReal C_step * (ENNReal.ofReal (r ^ (s * p)) / μ E) *
      fracEnergy μ s p q u :=
    hstep.trans (mul_le_mul_right (by rw [fracEnergy_def]; exact setLIntegral_le_lintegral _ _) _)
  have hcancel : (ENNReal.ofReal C_step⁻¹ * (μ E / ENNReal.ofReal (r ^ (s * p)))) *
      (ENNReal.ofReal C_step * (ENNReal.ofReal (r ^ (s * p)) / μ E)) = 1 := by
    have hsp_pos : ENNReal.ofReal (r ^ (s * p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    have hC_mul : ENNReal.ofReal C_step⁻¹ * ENNReal.ofReal C_step = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC_step.le), inv_mul_cancel₀ hC_step.ne',
        ENNReal.ofReal_one]
    rw [div_eq_mul_inv (μ E), div_eq_mul_inv (ENNReal.ofReal (r ^ (s * p)))]
    calc (ENNReal.ofReal C_step⁻¹ * (μ E * (ENNReal.ofReal (r ^ (s * p)))⁻¹)) *
          (ENNReal.ofReal C_step * (ENNReal.ofReal (r ^ (s * p)) * (μ E)⁻¹))
      _ = (ENNReal.ofReal C_step⁻¹ * ENNReal.ofReal C_step) * ((μ E * (μ E)⁻¹) *
            (ENNReal.ofReal (r ^ (s * p)) * (ENNReal.ofReal (r ^ (s * p)))⁻¹)) := by ring
      _ = 1 := by
        rw [hC_mul, ENNReal.mul_inv_cancel hE_pos.ne' hE_fin,
          ENNReal.mul_inv_cancel hsp_pos ENNReal.ofReal_ne_top, mul_one, mul_one]
  calc ENNReal.ofReal C_step⁻¹ * (μ E / ENNReal.ofReal (r ^ (s * p)))
    _ = (ENNReal.ofReal C_step⁻¹ * (μ E / ENNReal.ofReal (r ^ (s * p)))) * 1 := (mul_one _).symm
    _ ≤ (ENNReal.ofReal C_step⁻¹ * (μ E / ENNReal.ofReal (r ^ (s * p)))) *
        (ENNReal.ofReal C_step * (ENNReal.ofReal (r ^ (s * p)) / μ E) * fracEnergy μ s p q u) :=
      mul_le_mul_right hstep_full _
    _ = _ := by rw [← mul_assoc, hcancel, one_mul]

/-- Two-sided ball indicator energy estimate (`Lemma 4.6` + `fracEnergy_indicator_ball_ge`)
valid for all `0 < r` with `ENNReal.ofReal (2 * r) < ediam (univ : Set X)`. -/
theorem fracEnergy_indicator_ball_two_sided [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ} (hA : HasUpperAnnularDecay μ O η c_A)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hη : s * p < η) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r : ℝ}, 0 < r →
      ENNReal.ofReal (2 * r) < ediam (univ : Set X) →
      ENNReal.ofReal c * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
          fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ∧
        fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
          ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  obtain ⟨c, hc, hge⟩ := fracEnergy_indicator_ball_ge hD hRD hs0 hs1 hp0 hq
  obtain ⟨C, hC, hle⟩ := fracEnergy_indicator_ball_le hD hA hs0 hs1 hp0 hq hη hTail
  exact ⟨c, C, hc, hC, fun hr hdiam ↦ ⟨hge O hr hdiam, hle hr⟩⟩

end IndicatorLowerBound

/-! ### 2. Borel Measurability and Interval Integrability of Ball Indicator Energies -/

section MeasurabilityAndIntegrability

private lemma measurable_essSup_prod_left {β X : Type*} [MeasurableSpace β] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : β × X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun b : β ↦ essSup (fun y : X ↦ f (b, y)) μ) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hlt_iff : ∀ b : β, c < essSup (fun y : X ↦ f (b, y)) μ ↔
      0 < μ {y : X | c < f (b, y)} := fun b ↦ by
    rw [← not_iff_not, not_lt, not_lt, nonpos_iff_eq_zero]
    refine ⟨fun hle ↦ ?_, fun h0 ↦ essSup_le_of_ae_le _ (ae_iff.mpr (by simpa only [not_le]))⟩
    have hae : ∀ᵐ y ∂μ, f (b, y) ≤ c := by
      filter_upwards [ae_le_essSup (μ := μ) (f := fun y : X ↦ f (b, y))] with y hy
      exact hy.trans hle
    simpa only [ae_iff, not_le] using hae
  have hset : (fun b : β ↦ essSup (fun y : X ↦ f (b, y)) μ) ⁻¹' Ioi c =
      {b : β | 0 < ∫⁻ y : X, ({p : β × X | c < f p}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (b, y)
        ∂μ} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, hlt_iff b]
    have hmeas_sec : MeasurableSet {y : X | c < f (b, y)} :=
      (hf.comp (measurable_const.prodMk measurable_id)) measurableSet_Ioi
    have hind : (fun y : X ↦ ({p : β × X | c < f p}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (b, y)) =
        {y : X | c < f (b, y)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by ext y; simp [Set.indicator]
    simp [hind, lintegral_indicator hmeas_sec]
  rw [hset]
  exact ((Measurable.indicator measurable_const
    (hf measurableSet_Ioi)).lintegral_prod_right') measurableSet_Ioi

/-- Borel measurability of the radial ball indicator energy
`r' ↦ fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))` on `[OpensMeasurableSpace X]`
spaces without requiring `[BorelSpace X]`. -/
theorem measurable_fracEnergy_indicator_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (O : X) (s p : ℝ) (q : ℝ≥0∞) :
    Measurable (fun r' : ℝ ↦ fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))) := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_isOpenPosMeasure μ
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let S_ball : Set (ℝ × X) := {p : ℝ × X | dist p.2 O < p.1}
  have hS_open : IsOpen S_ball :=
    isOpen_lt (continuous_dist.comp (continuous_snd.prodMk continuous_const)) continuous_fst
  let u_prod : ℝ × X → ℝ := S_ball.indicator fun _ ↦ (1 : ℝ)
  have hu_prod : Measurable u_prod := measurable_const.indicator hS_open.measurableSet
  have hu_eq : ∀ r' : ℝ, ∀ x : X,
      ((ball O r').indicator fun _ ↦ (1 : ℝ)) x = u_prod (r', x) := fun r' x ↦ by
    simp [u_prod, S_ball, Set.indicator, mem_ball]
  have hux : Measurable (fun z : (ℝ × X) × X ↦ u_prod z.1) := hu_prod.comp measurable_fst
  have huy : Measurable (fun z : (ℝ × X) × X ↦ u_prod (z.1.1, z.2)) :=
    hu_prod.comp (measurable_fst.fst.prodMk measurable_snd)
  have hdist : Measurable (fun z : (ℝ × X) × X ↦ dist z.1.2 z.2) :=
    (continuous_dist.comp (continuous_fst.snd.prodMk continuous_snd)).measurable
  by_cases hq : q = ⊤
  · subst hq
    let f_top : (ℝ × X) × X → ℝ≥0∞ := fun z ↦
      if dist z.1.2 z.2 = 0 then 0
      else ENNReal.ofReal (|u_prod z.1 - u_prod (z.1.1, z.2)| / dist z.1.2 z.2 ^ s)
    have hf_top : Measurable f_top := Measurable.ite (measurableSet_eq_fun hdist measurable_const)
      measurable_const (((continuous_abs.measurable.comp (hux.sub huy)).div
        (hdist.pow_const s)).ennreal_ofReal)
    have hfun : (fun r' : ℝ ↦ fracEnergy μ s p ⊤ ((ball O r').indicator fun _ ↦ (1 : ℝ))) =
        fun r' : ℝ ↦ ∫⁻ x : X, (essSup (fun y : X ↦ f_top ((r', x), y)) μ) ^ p ∂μ := by
      ext r'; rw [fracEnergy_def]
      refine lintegral_congr fun x ↦ ?_; rw [fracInner_top]; congr 2
    rw [hfun]
    exact ((measurable_essSup_prod_left μ hf_top).pow_const p).lintegral_prod_right'
  · let f_fin : (ℝ × X) × X → ℝ≥0∞ := fun z ↦
      if dist z.1.2 z.2 = 0 ∨ u_prod z.1 = u_prod (z.1.1, z.2) then 0
      else ENNReal.ofReal (|u_prod z.1 - u_prod (z.1.1, z.2)| ^ q.toReal) /
        (ENNReal.ofReal (dist z.1.2 z.2 ^ (s * q.toReal)) * μ (ball z.1.2 (dist z.1.2 z.2)))
    have hf_fin : Measurable f_fin := by
      have hball : Measurable (fun z : (ℝ × X) × X ↦ μ (ball z.1.2 (dist z.1.2 z.2))) :=
        (measurable_measure_ball_prod_opens μ).comp (measurable_fst.snd.prodMk hdist)
      refine Measurable.ite ((measurableSet_eq_fun hdist measurable_const).union
        (measurableSet_eq_fun hux huy)) measurable_const ?_
      exact (((continuous_abs.measurable.comp (hux.sub huy)).pow_const
        q.toReal).ennreal_ofReal).div (((hdist.pow_const (s * q.toReal)).ennreal_ofReal).mul hball)
    have hfun : (fun r' : ℝ ↦ fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))) =
        fun r' : ℝ ↦ ∫⁻ x : X, ((∫⁻ y : X, f_fin ((r', x), y) ∂μ) ^ (1 / q.toReal)) ^ p ∂μ := by
      ext r'; rw [fracEnergy_def]
      refine lintegral_congr fun x ↦ ?_; rw [fracInner_of_ne_top _ _ hq]; congr 2
      exact lintegral_congr fun y ↦ by simp only [f_fin, fracKernel_def, hu_eq]
    rw [hfun]
    exact ((hf_fin.lintegral_prod_right'.pow_const (1 / q.toReal)).pow_const
      p).lintegral_prod_right'

/-- Real-power identity `(x ^ (1 / p)) ^ (-p / (p - 1)) = x ^ (-1 / (p - 1))` for `x ≥ 0` and
`p ≠ 0`. -/
theorem rpow_one_div_mul_neg_div_eq {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) :
    (x ^ (1 / p)) ^ (-p / (p - 1)) = x ^ (-1 / (p - 1)) := by
  rw [← Real.rpow_mul hx]; congr 1; field_simp [hp]

/-- Energy-to-norm exponent bridge
`((E.toReal ^ (1 / p)) ^ (-p / (p - 1))) = E.toReal ^ (-1 / (p - 1))`. -/
theorem fracEnergy_rpow_neg_p_div_eq {E : ℝ≥0∞} {p : ℝ} (hp : p ≠ 0) :
    (E.toReal ^ (1 / p)) ^ (-p / (p - 1)) = E.toReal ^ (-1 / (p - 1)) :=
  rpow_one_div_mul_neg_div_eq ENNReal.toReal_nonneg hp

private lemma rpow_mul_div_neg_one_div {K a b α : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (K * (a / b)) ^ (-1 / α) = K ^ (-1 / α) * (b / a) ^ (1 / α) := by
  rw [Real.mul_rpow hK (div_nonneg ha hb), neg_div, Real.rpow_neg (div_nonneg ha hb),
    ← Real.inv_rpow (div_nonneg ha hb), inv_div]

private lemma indicator_ball_toReal_bounds {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] {O : X} {s p r' c C : ℝ} {q : ℝ≥0∞}
    (hr' : 0 < r') (hc : 0 < c) (hC : 0 < C)
    (hge : ENNReal.ofReal c * (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) ≤
      fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ)))
    (hle : fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ)) ≤
      ENNReal.ofReal C * (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)))) :
    c * (μ.real (ball O r') / r' ^ (s * p)) ≤
        (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ∧
      (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ≤
        C * (μ.real (ball O r') / r' ^ (s * p)) := by
  have hdiv_ne : μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)) ≠ ⊤ :=
    (ENNReal.div_lt_top measure_ball_ne_top_of_bounded
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr' _)).ne').ne
  have hE_ne : fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ)) ≠ ⊤ :=
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiv_ne.lt_top)).ne
  have hm1 := ENNReal.toReal_mono hE_ne hge
  have hm2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiv_ne) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_div, ← measureReal_def,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr'.le _)] at hm1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_div, ← measureReal_def,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr'.le _)] at hm2
  exact ⟨hm1, hm2⟩

/-- Interval integrability of
`r' ↦ (fracEnergy μ s p q ((ball O r').indicator 1)).toReal ^ (-1 / (p - 1)) / r'`
on `[a, b]` for `1 < p`, `0 < a ≤ b`, `ENNReal.ofReal (2 * b) < ediam (univ : Set X)`,
`s * p < η`, and `(D2)` (when `p < q`). -/
theorem intervalIntegrable_fracEnergy_indicator_rpow {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hdiam : ENNReal.ofReal (2 * b) < ediam (univ : Set X)) :
    IntervalIntegrable
      (fun r' : ℝ ↦
        (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
          (-1 / (p - 1)) / r')
      volume a b := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨c, C, hc, hC, htwo⟩ :=
    fracEnergy_indicator_ball_two_sided hD hRD hA hs0 hs1 hp0 hq hη hTail
  have hdom : IntervalIntegrable
      (fun r' : ℝ ↦ c ^ (-1 / (p - 1)) * ((r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) /
        r')) volume a b :=
    (intervalIntegrable_rpow_ball_div (μ := μ) O ha hab (one_div_nonneg.mpr hp_sub.le)
      (α := s * p)).const_mul _
  have hmeas : Measurable (fun r' : ℝ ↦
      (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
        (-1 / (p - 1)) / r') :=
    (((measurable_fracEnergy_indicator_ball μ O s p q).ennreal_toReal).pow_const _).div
      measurable_id
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hdom ⊢
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun r' hr' ↦ ?_
  have hr'_pos : 0 < r' := ha.trans hr'.1
  obtain ⟨hge, hle⟩ :=
    htwo hr'_pos ((ENNReal.ofReal_le_ofReal (by linarith [hr'.2])).trans_lt hdiam)
  have hμ_pos : 0 < μ.real (ball O r') := measureReal_ball_pos μ O hr'_pos
  have hge_real := (indicator_ball_toReal_bounds hr'_pos hc hC hge hle).1
  have hpow_le : (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
      (-1 / (p - 1)) ≤
      c ^ (-1 / (p - 1)) * (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hge_real
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp_sub.le)).trans_eq
      (rpow_mul_div_neg_one_div hc.le hμ_pos.le (Real.rpow_nonneg hr'_pos.le _))
  rw [Real.norm_of_nonneg (by positivity)]
  calc (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^ (-1 / (p - 1)) / r'
    _ ≤ (c ^ (-1 / (p - 1)) * (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1))) / r' :=
      div_le_div_of_nonneg_right hpow_le hr'_pos.le
    _ = c ^ (-1 / (p - 1)) * ((r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') := by
      ring

/-- Interval integrability of the norm-exponent integrand
`r' ↦ ((fracEnergy μ s p q ((ball O r').indicator 1)).toReal ^ (1 / p)) ^ (-p / (p - 1)) / r'`. -/
theorem intervalIntegrable_fracEnergy_indicator_rpow_norm {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hdiam : ENNReal.ofReal (2 * b) < ediam (univ : Set X)) :
    IntervalIntegrable
      (fun r' : ℝ ↦
        ((fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
          (1 / p)) ^ (-p / (p - 1)) / r')
      volume a b := by
  simpa only [fracEnergy_rpow_neg_p_div_eq (zero_lt_one.trans hp1).ne'] using
    intervalIntegrable_fracEnergy_indicator_rpow hD hRD hA hs0 hs1 hp1 hq hη hTail ha hab hdiam

end MeasurabilityAndIntegrability

private lemma ennreal_equiv_common {A B W : ℝ≥0∞} {cA CA cB CB : ℝ}
    (hcA : 0 < cA) (hCA : 0 < CA) (hcB : 0 < cB) (hCB : 0 < CB)
    (hA1 : ENNReal.ofReal cA * W ≤ A) (hA2 : A ≤ ENNReal.ofReal CA * W)
    (hB1 : ENNReal.ofReal cB * W ≤ B) (hB2 : B ≤ ENNReal.ofReal CB * W) :
    ENNReal.ofReal (cA / CB) * B ≤ A ∧ A ≤ ENNReal.ofReal (CA / cB) * B := by
  refine ⟨(mul_le_mul_of_nonneg_left hB2 zero_le).trans ((le_of_eq ?_).trans hA1),
      hA2.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hB1 zero_le))⟩
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hcA.le hCB.le), div_mul_cancel₀ _ hCB.ne']
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hCA.le hcB.le), div_mul_cancel₀ _ hcB.ne']

/-! ### 3. Fat-Annulus Indicator-Energy Equivalence (`Corollary 4.7`, `ind_fat annuli`) -/

section Corollary47

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma iInf₂_equiv_of_pointwise {ι : Type*} (P : ι → Prop) (f g : ι → ℝ≥0∞)
    {c C : ℝ} (hC : 0 < C)
    (hfg : ∀ i, P i → ENNReal.ofReal c * g i ≤ f i ∧ f i ≤ ENNReal.ofReal C * g i) :
    ENNReal.ofReal c * (⨅ (i : ι) (_ : P i), g i) ≤ ⨅ (i : ι) (_ : P i), f i ∧
      ⨅ (i : ι) (_ : P i), f i ≤ ENNReal.ofReal C * (⨅ (i : ι) (_ : P i), g i) := by
  refine ⟨le_iInf₂ fun i hi ↦ (mul_le_mul_right (iInf₂_le i hi) _).trans (hfg i hi).1, ?_⟩
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top)]
  exact le_iInf₂ fun i hi ↦ (ENNReal.div_le_iff_le_mul (Or.inl hC0)
    (Or.inl ENNReal.ofReal_ne_top)).mpr
      ((iInf₂_le i hi).trans ((hfg i hi).2.trans_eq (mul_comm _ _)))

/-- `Corollary 4.7` (`ind_fat annuli`, `main.tex:1898-1920`): sharp two-sided capacity equivalence
for fat annuli `(ball O r, ball O R)` (`0 < 2 * r ≤ R`, `4 * R < diam X`) in terms of ball
indicator energies `[1_{B_{r'}}]_{W^s_{p,q}(X)}`, covering both `1 < p` and `0 < p ≤ 1`,
for `0 < q ≤ p` or `0 < p < q ≤ ∞` under `(D2)`. -/
theorem relCap_fat_annulus_equiv_indicator {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      (1 < p →
        ENNReal.ofReal (c * (∫ r' in r..R,
          ((fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
            (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p)) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal (C * (∫ r' in r..R,
            ((fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
              (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p))) ∧
      (p ≤ 1 →
        ENNReal.ofReal c * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
            fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ)))) := by
  obtain ⟨c_cap, C_cap, hc_cap, hC_cap, hcap⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq hTail
  obtain ⟨c_ind, C_ind, hc_ind, hC_ind, hind⟩ :=
    fracEnergy_indicator_ball_two_sided hD hRD hA hs0 hs1 hp0 hq hη hTail
  refine ⟨c_cap / C_ind, C_cap / c_ind, div_pos hc_cap hC_ind, div_pos hC_cap hc_ind,
    fun {r R} hr hrR hdiam ↦ ?_⟩
  have htwo_diam : ∀ {r' : ℝ}, r' ≤ R → ENNReal.ofReal (2 * r') < ediam (univ : Set X) :=
    fun hr' ↦ (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hdiam
  refine ⟨fun hp1 ↦ ?_, fun hp1 ↦ ?_⟩
  · have hcap_1 := (hcap hr hrR hdiam).1 hp1
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hrR_le : r ≤ R := by linarith
    let f_meas : ℝ → ℝ := fun r' ↦ (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r'
    let f_ind : ℝ → ℝ := fun r' ↦
      ((fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
        (1 / p)) ^ (-p / (p - 1)) / r'
    have hint_meas : IntervalIntegrable f_meas volume r R :=
      intervalIntegrable_rpow_ball_div (μ := μ) O hr hrR_le (one_div_nonneg.mpr hp_sub.le)
        (α := s * p)
    have hint_ind : IntervalIntegrable f_ind volume r R :=
      intervalIntegrable_fracEnergy_indicator_rpow_norm hD hRD hA hs0 hs1 hp1 hq hη hTail hr
        hrR_le (htwo_diam le_rfl)
    have hpt : ∀ r' ∈ Icc r R,
        C_ind ^ (-1 / (p - 1)) * f_meas r' ≤ f_ind r' ∧
          f_ind r' ≤ c_ind ^ (-1 / (p - 1)) * f_meas r' := fun r' hr' ↦ by
      have hr'_pos : 0 < r' := hr.trans_le hr'.1
      obtain ⟨hge, hle⟩ := hind hr'_pos (htwo_diam hr'.2)
      have hμ_pos : 0 < μ.real (ball O r') := measureReal_ball_pos μ O hr'_pos
      obtain ⟨hge_real, hle_real⟩ := indicator_ball_toReal_bounds hr'_pos hc_ind hC_ind hge hle
      have hE_real_pos : 0 < (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal :=
        lt_of_lt_of_le (by positivity) hge_real
      have h_eq : f_ind r' =
          (fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
            (-1 / (p - 1)) / r' := by
        dsimp [f_ind]; rw [fracEnergy_rpow_neg_p_div_eq hp0.ne']
      have hneg_exp : (-1 : ℝ) / (p - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_sub.le
      have hpow_lo := (Real.rpow_le_rpow_of_nonpos hE_real_pos hle_real hneg_exp).trans_eq'
        (rpow_mul_div_neg_one_div hC_ind.le hμ_pos.le (Real.rpow_nonneg hr'_pos.le _))
      have hpow_hi := (Real.rpow_le_rpow_of_nonpos (by positivity) hge_real hneg_exp).trans_eq
        (rpow_mul_div_neg_one_div hc_ind.le hμ_pos.le (Real.rpow_nonneg hr'_pos.le _))
      rw [h_eq]
      exact ⟨(div_le_div_of_nonneg_right hpow_lo hr'_pos.le).trans_eq' (by dsimp [f_meas]; ring),
        (div_le_div_of_nonneg_right hpow_hi hr'_pos.le).trans_eq (by dsimp [f_meas]; ring)⟩
    let I_meas : ℝ := ∫ r' in r..R, f_meas r'
    let I_ind : ℝ := ∫ r' in r..R, f_ind r'
    have hI_meas_pos : 0 < I_meas := integral_rpow_ball_div_pos hD O hr hrR (one_div_pos.mpr hp_sub)
    have hI_lo : C_ind ^ (-1 / (p - 1)) * I_meas ≤ I_ind := by
      have h := intervalIntegral.integral_mono_on hrR_le (hint_meas.const_mul _) hint_ind
        fun r' hr' ↦ (hpt r' hr').1
      rwa [intervalIntegral.integral_const_mul] at h
    have hI_hi : I_ind ≤ c_ind ^ (-1 / (p - 1)) * I_meas := by
      have h := intervalIntegral.integral_mono_on hrR_le hint_ind (hint_meas.const_mul _)
        fun r' hr' ↦ (hpt r' hr').2
      rwa [intervalIntegral.integral_const_mul] at h
    have hI_ind_pos : 0 < I_ind := lt_of_lt_of_le (by positivity) hI_lo
    have hexp : (-1 / (p - 1)) * (1 - p) = 1 := by field_simp [hp_sub.ne']; ring
    have h_meas_lo : C_ind⁻¹ * I_ind ^ (1 - p) ≤ I_meas ^ (1 - p) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hI_lo (sub_nonpos.mpr hp1.le)
      rw [Real.mul_rpow (by positivity) hI_meas_pos.le, ← Real.rpow_mul hC_ind.le, hexp,
        Real.rpow_one] at h
      rwa [inv_mul_le_iff₀ hC_ind]
    have h_meas_hi : I_meas ^ (1 - p) ≤ c_ind⁻¹ * I_ind ^ (1 - p) := by
      have h := Real.rpow_le_rpow_of_nonpos hI_ind_pos hI_hi (sub_nonpos.mpr hp1.le)
      rw [Real.mul_rpow (by positivity) hI_meas_pos.le, ← Real.rpow_mul hc_ind.le, hexp,
        Real.rpow_one] at h
      rwa [le_inv_mul_iff₀ hc_ind]
    exact ⟨le_trans (ENNReal.ofReal_le_ofReal (by
        calc (c_cap / C_ind) * I_ind ^ (1 - p) = c_cap * (C_ind⁻¹ * I_ind ^ (1 - p)) := by ring
          _ ≤ c_cap * I_meas ^ (1 - p) := mul_le_mul_of_nonneg_left h_meas_lo hc_cap.le))
        hcap_1.1,
      hcap_1.2.trans (ENNReal.ofReal_le_ofReal (by
        calc C_cap * I_meas ^ (1 - p) ≤ C_cap * (c_ind⁻¹ * I_ind ^ (1 - p)) :=
            mul_le_mul_of_nonneg_left h_meas_hi hC_cap.le
          _ = (C_cap / c_ind) * I_ind ^ (1 - p) := by ring))⟩
  · have hcap_2 := (hcap hr hrR hdiam).2 hp1
    have hinf := iInf₂_equiv_of_pointwise (fun r' : ℝ ↦ r ≤ r' ∧ 2 * r' ≤ R)
      (fun r' : ℝ ↦ fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ)))
      (fun r' : ℝ ↦ μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) hC_ind
      fun r' hr' ↦ hind (hr.trans_le hr'.1) (htwo_diam (by linarith [hr'.2]))
    exact ennreal_equiv_common hc_cap hC_cap hc_ind hC_ind hcap_2.1 hcap_2.2 hinf.1 hinf.2

/-- Specialization of `Corollary 4.7` to `0 < q ≤ p < ∞` without a `HasDyadicTail` hypothesis. -/
theorem relCap_fat_annulus_equiv_indicator_of_le {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) (hqp : q ≤ ENNReal.ofReal p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      (1 < p →
        ENNReal.ofReal (c * (∫ r' in r..R,
          ((fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
            (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p)) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal (C * (∫ r' in r..R,
            ((fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
              (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p))) ∧
      (p ≤ 1 →
        ENNReal.ofReal c * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ))) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
            fracEnergy μ s p q ((ball O r').indicator fun _ ↦ (1 : ℝ)))) :=
  relCap_fat_annulus_equiv_indicator hD hRD hA hs0 hs1 hp0 hq hη (C_DT := 1) (Or.inl hqp)

end Corollary47

/-! ### 4. Repaired Thin-Annulus Indicator Equivalence (`Corollary 4.8`, `ind_thin annuli`) -/

section Corollary48

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]


/-- Repaired `Corollary 4.8` (`ind_thin annuli`, `main.tex:1923-1929`, adding explicit `s * p < η`):
for all `0 < r` with `ENNReal.ofReal (4 * r) < ediam (univ : Set X)` and all `0 < ε < 1`,
`relCap μ s p q (ball O r) (ball O (r + ε * r))` is uniformly equivalent to
`fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ))`. -/
theorem relCap_thin_annulus_equiv_indicator {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r ε : ℝ},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → 0 < ε → ε < 1 →
      ENNReal.ofReal c * fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C * fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) := by
  obtain ⟨c_cap, C_cap, hc_cap, hC_cap, hcap⟩ :=
    relCap_thin_annulus_pos_and_lt_top_of_subcritical hD hRD hA hs0 hs1 hp0 hq hTail hη
  obtain ⟨c_ind, C_ind, hc_ind, hC_ind, hind⟩ :=
    fracEnergy_indicator_ball_two_sided hD hRD hA hs0 hs1 hp0 hq hη hTail
  refine ⟨c_cap / C_ind, C_cap / c_ind, div_pos hc_cap hC_ind, div_pos hC_cap hc_ind,
    fun {r ε} hr hdiam hε0 hε1 ↦ ?_⟩
  have hdiam2 : ENNReal.ofReal (2 * r) < ediam (univ : Set X) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hdiam
  obtain ⟨hc1, hc2, _⟩ := hcap hr hdiam hε0 hε1
  obtain ⟨hi1, hi2⟩ := hind hr hdiam2
  exact ennreal_equiv_common hc_cap hC_cap hc_ind hC_ind hc1 hc2 hi1 hi2

/-- Specialization of repaired `Corollary 4.8` to `0 < q ≤ p < ∞` without a `HasDyadicTail`
hypothesis. -/
theorem relCap_thin_annulus_equiv_indicator_of_le {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : s * p < η) (hqp : q ≤ ENNReal.ofReal p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r ε : ℝ},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → 0 < ε → ε < 1 →
      ENNReal.ofReal c * fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C * fracEnergy μ s p q ((ball O r).indicator fun _ ↦ (1 : ℝ)) :=
  relCap_thin_annulus_equiv_indicator hD hRD hA hs0 hs1 hp0 hq hη (C_DT := 1) (Or.inl hqp)

end Corollary48

/-! ### 5. Euclidean Capacity Equivalences (`Corollary 1.2`, `coro_14.9`) -/

section Corollary12

private lemma euclidean_dyadicTail_or_le (n : ℕ) [NeZero n] (O : EuclideanSpace ℝ (Fin n))
    {s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞}
    (hs_lo : max 0 (divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q) < s) :
    ∃ C_DT : ℝ, q ≤ ENNReal.ofReal p ∨
      HasDyadicTail (volume : Measure (EuclideanSpace ℝ (Fin n))) O s p q C_DT := by
  by_cases hqp : q ≤ ENNReal.ofReal p
  · exact ⟨1, Or.inl hqp⟩
  · have hpq : ENNReal.ofReal p < q := lt_of_not_ge hqp
    obtain ⟨C_DT, hDT⟩ :=
      hasDyadicTail_volume_euclidean n O hp hpq ((le_max_right _ _).trans_lt hs_lo)
    exact ⟨C_DT, Or.inr hDT⟩

/-- Fat-annulus regime of `Corollary 1.2` (`coro_14.9`, `main.tex:404-414`) on
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`). -/
theorem relCap_euclidean_fat_equiv_indicator (n : ℕ) [NeZero n]
    (O : EuclideanSpace ℝ (Fin n)) {s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hs_lo : max 0 (divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q) < s)
    (hs1 : s < 1) (hsp : s * p < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      (1 < p →
        ENNReal.ofReal (c * (∫ r' in r..R,
          ((fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
            ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
            (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p)) ≤
            relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ∧
        relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal (C * (∫ r' in r..R,
            ((fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
              ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
              (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p))) ∧
      (p ≤ 1 →
        ENNReal.ofReal c * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
            ((ball O r').indicator fun _ ↦ (1 : ℝ))) ≤
            relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ∧
        relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
            fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
              ((ball O r').indicator fun _ ↦ (1 : ℝ)))) := by
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs_lo
  obtain ⟨_, hTail⟩ := euclidean_dyadicTail_or_le n O hp hs_lo
  obtain ⟨c, C, hc, hC, hfat⟩ := relCap_fat_annulus_equiv_indicator
    (isDoublingMeasureWith_volume_euclidean n)
    (isReverseDoublingMeasureWith_volume_euclidean n)
    (hasUpperAnnularDecay_volume_euclidean n O) hs0 hs1 hp hq hsp hTail
  exact ⟨c, C, hc, hC, fun hr hrR ↦
    hfat hr hrR (by rw [ediam_univ_euclidean_eq_top n]; exact ENNReal.ofReal_lt_top)⟩

/-- Thin-annulus regime of `Corollary 1.2` (`coro_14.9`, `main.tex:415-418`) on
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), covering both `R < 2 * r` (via repaired `Corollary 4.8`)
and the boundary `R = 2 * r` (via `Corollary 3.2`, `Lemma 3.6`, and indicator energy bounds) with
unified comparison constants. -/
theorem relCap_euclidean_thin_equiv_indicator (n : ℕ) [NeZero n]
    (O : EuclideanSpace ℝ (Fin n)) {s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hs_lo : max 0 (divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q) < s)
    (hs1 : s < 1) (hsp : s * p < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r R : ℝ}, 0 < r → R / 2 ≤ r → r < R →
      ENNReal.ofReal c *
          fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
            ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
          relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ∧
        relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C *
            fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
              ((ball O r).indicator fun _ ↦ (1 : ℝ)) := by
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs_lo
  obtain ⟨_, hTail⟩ := euclidean_dyadicTail_or_le n O hp hs_lo
  let hD := isDoublingMeasureWith_volume_euclidean n
  let hRD := isReverseDoublingMeasureWith_volume_euclidean n
  let hA := hasUpperAnnularDecay_volume_euclidean n O
  obtain ⟨c₁, C₁, hc₁, hC₁, hthin⟩ :=
    relCap_thin_annulus_equiv_indicator hD hRD hA hs0 hs1 hp hq hsp hTail
  obtain ⟨c_cap2, hc_cap2, hcap2_lo⟩ := relCap_ball_two_mul_ge hD hRD hs0 hs1 hp hq
  obtain ⟨C_cap2, hC_cap2, hcap2_hi⟩ := relCap_ball_two_mul_le hD hs0 hs1 hp hq hTail
  obtain ⟨c_ind, C_ind, hc_ind, hC_ind, hind⟩ :=
    fracEnergy_indicator_ball_two_sided hD hRD hA hs0 hs1 hp hq hsp hTail
  let c₂ : ℝ := c_cap2 / C_ind
  let C₂ : ℝ := C_cap2 / c_ind
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ (div_pos hc_cap2 hC_ind), lt_max_of_lt_left hC₁,
    fun {r R} hr hR_half hrR ↦ ?_⟩
  rcases eq_or_lt_of_le (by linarith : R ≤ 2 * r) with rfl | hR_lt
  · have hdiam8 : ENNReal.ofReal (8 * r) <
        ediam (univ : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [ediam_univ_euclidean_eq_top n]; exact ENNReal.ofReal_lt_top
    have hdiam2 : ENNReal.ofReal (2 * r) <
        ediam (univ : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [ediam_univ_euclidean_eq_top n]; exact ENNReal.ofReal_lt_top
    obtain ⟨he1, he2⟩ := ennreal_equiv_common hc_cap2 hC_cap2 hc_ind hC_ind
      (hcap2_lo O hr hdiam8) (hcap2_hi hr) (hind hr hdiam2).1 (hind hr hdiam2).2
    exact ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans he1,
      he2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩
  · let ε : ℝ := (R - r) / r
    have hε0 : 0 < ε := div_pos (sub_pos.mpr hrR) hr
    have hε1 : ε < 1 := (div_lt_one hr).mpr (by linarith)
    have hR_eq : r + ε * r = R := by
      dsimp [ε]; rw [div_mul_cancel₀ _ hr.ne']; ring
    have hdiam4 : ENNReal.ofReal (4 * r) <
        ediam (univ : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [ediam_univ_euclidean_eq_top n]; exact ENNReal.ofReal_lt_top
    obtain ⟨he1, he2⟩ := hthin hr hdiam4 hε0 hε1
    rw [hR_eq] at he1 he2
    exact ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _).trans he1,
      he2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩

/-- `Corollary 1.2` (`coro_14.9`, `main.tex:404-420`): unified fat- and thin-annulus capacity
equivalences in terms of ball indicator energies on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`)
for all `p ∈ (0, ∞)`, `q ∈ (0, ∞]`, `max 0 (divQ n (ENNReal.ofReal p) - divQ n q) < s < 1`,
and `s * p < 1`. -/
theorem relCap_euclidean_fat_and_thin_equiv_indicator (n : ℕ) [NeZero n]
    (O : EuclideanSpace ℝ (Fin n)) {s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hs_lo : max 0 (divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q) < s)
    (hs1 : s < 1) (hsp : s * p < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
        (1 < p →
          ENNReal.ofReal (c * (∫ r' in r..R,
            ((fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
              ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
              (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p)) ≤
              relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ∧
          relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ≤
            ENNReal.ofReal (C * (∫ r' in r..R,
              ((fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
                ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
                (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p))) ∧
        (p ≤ 1 →
          ENNReal.ofReal c * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
            fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
              ((ball O r').indicator fun _ ↦ (1 : ℝ))) ≤
              relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ∧
          relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ≤
            ENNReal.ofReal C * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
              fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
                ((ball O r').indicator fun _ ↦ (1 : ℝ))))) ∧
      (∀ {r R : ℝ}, 0 < r → R / 2 ≤ r → r < R →
        ENNReal.ofReal c *
            fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
              ((ball O r).indicator fun _ ↦ (1 : ℝ)) ≤
            relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ∧
          relCap (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q (ball O r) (ball O R) ≤
            ENNReal.ofReal C *
              fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
                ((ball O r).indicator fun _ ↦ (1 : ℝ))) := by
  obtain ⟨c_f, C_f, hc_f, hC_f, hfat⟩ :=
    relCap_euclidean_fat_equiv_indicator n O hp hq hs_lo hs1 hsp
  obtain ⟨c_t, C_t, hc_t, hC_t, hthin⟩ :=
    relCap_euclidean_thin_equiv_indicator n O hp hq hs_lo hs1 hsp
  refine ⟨min c_f c_t, max C_f C_t, lt_min hc_f hc_t, lt_max_of_lt_left hC_f,
    fun {r R} hr hrR ↦ ⟨fun hp1 ↦ ?_, fun hp1 ↦ ?_⟩, fun {r R} hr hR_half hrR ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (hfat hr hrR).1 hp1
    have hpow_nn : 0 ≤ (∫ r' in r..R,
        ((fracEnergy (volume : Measure (EuclideanSpace ℝ (Fin n))) s p q
          ((ball O r').indicator fun _ ↦ (1 : ℝ))).toReal ^
          (1 / p)) ^ (-p / (p - 1)) / r') ^ (1 - p) :=
      Real.rpow_nonneg (intervalIntegral.integral_nonneg (by linarith) fun r' hr' ↦ by
        have : 0 < r' := hr.trans_le hr'.1; positivity) _
    exact ⟨le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        hpow_nn)) h1,
      h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        hpow_nn))⟩
  · obtain ⟨h1, h2⟩ := (hfat hr hrR).2 hp1
    exact ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _).trans h1,
      h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩
  · obtain ⟨h1, h2⟩ := hthin hr hR_half hrR
    exact ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans h1,
      h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩

end Corollary12

end Papers.arxiv_2610_24752

end
