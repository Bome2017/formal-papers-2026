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
public import Papers.arxiv_2610_24752.FatAnnuliLower
public import Papers.arxiv_2610_24752.FatAnnuliUpper
public import Papers.arxiv_2610_24752.FatAnnuliIterative
public import Papers.arxiv_2610_24752.ThinAnnuli

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Main Fat-Annulus Capacity Theorem and Corollaries (`Theorem 1.1`, `Corollary 1.3`)

Formalizes `Theorem 1.1` and `Corollary 1.3` of `arxiv-2610.24752` under standard Lean axioms:

* Scale-integrability, interval monotonicity, positivity, and `ℝ≥0∞` inversion helpers
  (`intervalIntegrable_rpow_ball_div`, `integral_rpow_ball_div_mono_interval`,
  `integral_rpow_ball_div_pos`, `ennreal_inv_div_rpow_eq_div`).
* `Theorem 1.1`: `relCap_fat_annulus_two_sided` and `relCap_fat_annulus_two_sided_of_le`.
* `Corollary 1.3(i)–(ii)`: `relCap_singleton_eq_zero_of_one_lt`,
  `relCap_singleton_eq_zero_of_one_lt_lintegral`, `relCap_singleton_eq_zero_of_le_one`,
  `globalCap_eq_zero_of_one_lt`, `globalCap_eq_zero_of_one_lt_lintegral`,
  `globalCap_eq_zero_of_le_one`, and non-totalized `ℝ≥0∞` equivalences
  (`tendsto_integral_rpow_ball_div_nhdsGT_zero_iff_lintegral_eq_top`,
  `limsup_div_ball_nhdsGT_zero_eq_top_iff`,
  `tendsto_integral_rpow_ball_div_atTop_iff_lintegral_eq_top`,
  `limsup_div_ball_atTop_eq_top_iff`).
* Repaired `Corollary 1.3(iii)` & `Remark`: `relCap_fat_annulus_equiv_fixed_exponent`,
  `relCap_fat_annulus_equiv_of_le_one`, plus re-exported `ThinAnnuli` equivalences.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

/-! ### 1. Scale-Integrability, Monotonicity, Positivity, and `ℝ≥0∞` Helpers -/

section ScaleIntegralHelpers

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Interval integrability of `(r' ^ α / μ.real (ball O r')) ^ lam / r'` on `[a, b]` for
`0 < a ≤ b` and `0 ≤ lam`. -/
theorem intervalIntegrable_rpow_ball_div {μ : Measure X} [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (O : X) {α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlam : 0 ≤ lam) :
    IntervalIntegrable (fun r' : ℝ ↦ (r' ^ α / μ.real (ball O r')) ^ lam / r') volume a b := by
  have hmeas_μ : Measurable fun r' : ℝ ↦ μ.real (ball O r') := Monotone.measurable fun _ _ h ↦
    measureReal_mono (ball_subset_ball h) measure_ball_ne_top_of_bounded
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.mono_set (IntegrableOn.of_bound measure_Icc_lt_top
    ((Measurable.pow_const (measurable_id.pow_const α |>.div hmeas_μ) lam).div
      measurable_id).aestronglyMeasurable
    ((max (a ^ α) (b ^ α) / μ.real (ball O a)) ^ lam * a⁻¹) ?_) Ioc_subset_Icc_self
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun r' hr' ↦ ?_
  have hr'_pos : 0 < r' := ha.trans_le hr'.1
  have hrpow : r' ^ α ≤ max (a ^ α) (b ^ α) := by
    by_cases hα : 0 ≤ α
    · exact (Real.rpow_le_rpow hr'_pos.le hr'.2 hα).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hr'.1 (le_of_not_ge hα)).trans (le_max_left _ _)
  have hquo := div_le_div₀ (by positivity) hrpow (measureReal_ball_pos μ O ha)
    (measureReal_mono (ball_subset_ball hr'.1) measure_ball_ne_top_of_bounded)
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) hquo hlam)
    ((inv_le_inv₀ hr'_pos ha).mpr hr'.1) (inv_nonneg.mpr hr'_pos.le) (by positivity)

/-- Monotonicity of the scale integral on `[a, b] ⊆ [a, c]` for `0 < a ≤ b ≤ c`. -/
theorem integral_rpow_ball_div_mono_interval {μ : Measure X} [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (O : X) {α lam a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hlam : 0 ≤ lam) :
    ∫ r' in a..b, (r' ^ α / μ.real (ball O r')) ^ lam / r' ≤
      ∫ r' in a..c, (r' ^ α / μ.real (ball O r')) ^ lam / r' := by
  have hint := intervalIntegrable_rpow_ball_div (μ := μ) O ha (hab.trans hbc) hlam (α := α)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hab, hbc⟩))))
    (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hab, hbc⟩))))
  have hnonneg : 0 ≤ ∫ r' in b..c, (r' ^ α / μ.real (ball O r')) ^ lam / r' :=
    intervalIntegral.integral_nonneg hbc fun r' hr' ↦ by
      have : 0 < r' := (ha.trans_le hab).trans_le hr'.1
      positivity
  linarith

/-- Strict positivity of the scale integral on `[r, R]` when `0 < 2 * r ≤ R` and `0 < lam`,
derived via `integral_rpow_ball_div_ge_of_doubling`. -/
theorem integral_rpow_ball_div_pos {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {α lam r R : ℝ} (hr : 0 < r) (hrR : 2 * r ≤ R) (hlam : 0 < lam) :
    0 < ∫ r' in r..R, (r' ^ α / μ.real (ball O r')) ^ lam / r' := by
  obtain ⟨k, hk, hge⟩ :=
    integral_rpow_ball_div_ge_of_doubling hD one_pos one_lt_two hlam (s := α) (p := 1)
  have hk_r := hge O hr
  simp only [one_mul, mul_one] at hk_r
  have hμ_pos : 0 < μ.real (ball O r) := measureReal_ball_pos μ O hr
  have hk_pos : 0 < k * (r ^ α / μ.real (ball O r)) ^ lam := by positivity
  exact hk_pos.trans_le (hk_r.trans
    (integral_rpow_ball_div_mono_interval (μ := μ) (α := α) O hr (by linarith) hrR hlam.le))

/-- Exact inversion identity in `ℝ≥0∞` for `r' ^ α / μ (ball O r')` when `0 < r'`. -/
theorem ennreal_inv_div_rpow_eq_div {μ : Measure X} {O : X} {α r' : ℝ} (hr' : 0 < r') :
    (ENNReal.ofReal (r' ^ α) / μ (ball O r'))⁻¹ = μ (ball O r') / ENNReal.ofReal (r' ^ α) := by
  have ha0 : ENNReal.ofReal (r' ^ α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr' α)).ne'
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top), inv_inv,
    div_eq_mul_inv, mul_comm]

end ScaleIntegralHelpers

/-! ### 2. Two-Sided Capacity Estimates for Fat Annuli (`Theorem 1.1`) -/

section FatAnnuliMainTheorem

private lemma exists_dyadic_subcover_index {r R : ℝ} (hr : 0 < r) (hrR : 2 * r ≤ R) :
    ∃ i₀ : ℕ, 1 ≤ i₀ ∧ (2 : ℝ) ^ i₀ * r ≤ R ∧ R < (2 : ℝ) ^ (i₀ + 1) * r := by
  classical
  have hex : ∃ m : ℕ, R < (2 : ℝ) ^ m * r :=
    let ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
    ⟨m, (div_lt_iff₀ hr).mp hm⟩
  let m := Nat.find hex
  have hm_spec : R < (2 : ℝ) ^ m * r := Nat.find_spec hex
  have hm_ge : 2 ≤ m := by
    by_contra! hm2
    have hpow : (2 : ℝ) ^ m ≤ 2 := by
      have : m ≤ 1 := by omega
      simpa using pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two this
    nlinarith [mul_le_mul_of_nonneg_right hpow hr.le]
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · exact not_lt.mp (Nat.find_min hex (by omega))
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hm_spec

private lemma relCap_fat_annulus_le_one_lt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      relCap μ s p q (ball O r) (ball O R) ≤
        ENNReal.ofReal (C * (∫ r' in r..R,
          (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') ^ (1 - p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  let lam : ℝ := 1 / (p - 1)
  have hlam : 0 < lam := one_div_pos.mpr hp_sub
  obtain ⟨C_iter, hC_iter, hiter⟩ := relCap_ball_dyadic_iterative_le hD hRD O hs0 hs1 hp1 hq hTail
  obtain ⟨c_low, hc_low, hlow⟩ := relCap_ball_two_mul_ge hD hRD hs0 hs1 hp0 hq
  obtain ⟨C_up, hC_up, hup⟩ := relCap_ball_two_mul_le hD hs0 hs1 hp0 hq hTail
  obtain ⟨K₂, hK₂, hK₂_le⟩ :=
    integral_rpow_ball_div_le_of_doubling hD one_pos one_lt_two hlam (s := s) (p := p)
  obtain ⟨K₄, hK₄, hK₄_le⟩ :=
    integral_rpow_ball_div_le_of_doubling hD one_pos (by norm_num : (1 : ℝ) < 4) hlam
      (s := s) (p := p)
  let M : ℝ := (K₂ + K₄) * C_up ^ lam
  have hM : 0 < M := by positivity
  refine ⟨C_iter * M ^ (p - 1), by positivity, fun {r R} hr hrR hdiam ↦ ?_⟩
  obtain ⟨i₀, hi₀1, hi₀_le, hi₀_lt⟩ := exists_dyadic_subcover_index hr hrR
  have hdiam_i₀ : ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hdiam
  have hcap_mono : relCap μ s p q (ball O r) (ball O R) ≤
      relCap μ s p q (ball O r) (ball O ((2 : ℝ) ^ i₀ * r)) :=
    relCap_mono μ s p q Subset.rfl (ball_subset_ball hi₀_le)
  let cap : ℕ → ℝ≥0∞ := fun i ↦
    relCap μ s p q (ball O ((2 : ℝ) ^ (i - 1) * r)) (ball O ((2 : ℝ) ^ i * r))
  let term : ℕ → ℝ := fun i ↦
    (((2 : ℝ) ^ (i - 1) * r) ^ (s * p) / μ.real (ball O ((2 : ℝ) ^ (i - 1) * r))) ^ lam
  have hcap_bounds : ∀ i ∈ Finset.Icc 1 i₀, 0 < cap i ∧ cap i < ⊤ ∧
      C_up ^ (1 / (1 - p)) * term i ≤ (cap i).toReal ^ (1 / (1 - p)) := fun i hi ↦ by
    obtain ⟨hi1, hii₀⟩ := Finset.mem_Icc.mp hi
    let r' : ℝ := (2 : ℝ) ^ (i - 1) * r
    have hr' : 0 < r' := by positivity
    have h2r' : 2 * r' = (2 : ℝ) ^ i * r := by
      dsimp [r']; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hi1]
    have hdiam' : ENNReal.ofReal (8 * r') < ediam (univ : Set X) := by
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdiam_i₀
      rw [show 8 * r' = 4 * (2 * r') by ring, h2r']
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hii₀) hr.le) zero_le_four
    have hgl := hlow O hr' hdiam'; have hgu := hup hr'; rw [h2r'] at hgl hgu
    have hcap_pos : 0 < cap i := lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr hc_low).ne'
      (ENNReal.div_pos (measure_ball_pos_of_openPos μ O hr').ne' ENNReal.ofReal_ne_top).ne') hgl
    have hcap_lt : cap i < ⊤ := hgu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top measure_ball_ne_top_of_bounded
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr' _)).ne'))
    have hcap_real_pos : 0 < (cap i).toReal := ENNReal.toReal_pos hcap_pos.ne' hcap_lt.ne
    have hμ_pos : 0 < μ.real (ball O r') := measureReal_ball_pos μ O hr'
    have hcap_le_real : (cap i).toReal ≤ C_up * (μ.real (ball O r') / r' ^ (s * p)) := by
      rw [← ENNReal.ofReal_toReal measure_ball_ne_top_of_bounded, ← measureReal_def,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr' _),
        ← ENNReal.ofReal_mul hC_up.le] at hgu
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hgu
    have hpow := Real.rpow_le_rpow_of_nonpos hcap_real_pos hcap_le_real
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr hp1.le))
    refine ⟨hcap_pos, hcap_lt, le_trans (le_of_eq ?_) hpow⟩
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne
    rw [Real.mul_rpow hC_up.le (by positivity)]; congr 1; dsimp [term, lam, r']
    rw [show 1 / (1 - p) = -(1 / (p - 1)) by field_simp [hp_sub.ne', h1p]; ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have h1m : 1 ≤ (2 : ℝ) ^ (i₀ - 1) := one_le_pow₀ one_le_two
  have h4_eq : 4 * ((2 : ℝ) ^ (i₀ - 1) * r) = (2 : ℝ) ^ (i₀ + 1) * r := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← mul_assoc, ← pow_add,
      show 2 + (i₀ - 1) = i₀ + 1 by omega]
  let I_int : ℝ := ∫ r' in r..R, (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r'
  have hI_pos : 0 < I_int := integral_rpow_ball_div_pos hD O hr hrR hlam
  have hI_split : I_int ≤ (∫ r' in r..((2 : ℝ) ^ (i₀ - 1) * r),
      (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r') +
      (∫ r' in ((2 : ℝ) ^ (i₀ - 1) * r)..(4 * ((2 : ℝ) ^ (i₀ - 1) * r)),
        (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r') := by
    have hmono := integral_rpow_ball_div_mono_interval (μ := μ) (α := s * p) (lam := lam)
      O hr (by linarith) (h4_eq.symm ▸ hi₀_lt.le) hlam.le
    have hint := intervalIntegrable_rpow_ball_div (μ := μ) (α := s * p) O hr
      (by nlinarith : r ≤ 4 * ((2 : ℝ) ^ (i₀ - 1) * r)) hlam.le
    have hmem : (2 : ℝ) ^ (i₀ - 1) * r ∈ uIcc r (4 * ((2 : ℝ) ^ (i₀ - 1) * r)) :=
      mem_uIcc.mpr (Or.inl ⟨le_mul_of_one_le_left hr.le h1m, by nlinarith⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hmem)) (hint.mono_set (uIcc_subset_uIcc_right hmem))
    linarith
  have hsum_term_nn : ∀ i ∈ Finset.Icc 1 i₀, 0 ≤ term i := fun i _ ↦ by
    have := measureReal_ball_pos μ O (by positivity : 0 < (2 : ℝ) ^ (i - 1) * r)
    dsimp [term]; positivity
  have hpart1 : ∫ r' in r..((2 : ℝ) ^ (i₀ - 1) * r),
      (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r' ≤ K₂ * ∑ i ∈ Finset.Icc 1 i₀, term i := by
    have hsum_eq := intervalIntegral.sum_integral_adjacent_intervals (n := i₀ - 1)
      (a := fun j ↦ (2 : ℝ) ^ j * r)
      (f := fun r' : ℝ ↦ (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r') fun j _ ↦
        intervalIntegrable_rpow_ball_div (μ := μ) (α := s * p) O (by positivity)
          (by rw [pow_succ']; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) j]) hlam.le
    simp only [pow_zero, one_mul] at hsum_eq
    have hrange : ∑ j ∈ Finset.range (i₀ - 1), ∫ r' in ((2 : ℝ) ^ j * r)..((2 : ℝ) ^ (j + 1) * r),
        (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r' ≤
        K₂ * ∑ j ∈ Finset.range (i₀ - 1), term (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := hK₂_le O (by positivity : 0 < (2 : ℝ) ^ j * r)
      rwa [one_mul, show (2 : ℝ) * ((2 : ℝ) ^ j * r) = (2 : ℝ) ^ (j + 1) * r by
        rw [pow_succ']; ring] at hj
    have hsum_sub : ∑ j ∈ Finset.range (i₀ - 1), term (j + 1) ≤ ∑ i ∈ Finset.Icc 1 i₀, term i := by
      have hbij : ∑ j ∈ Finset.range (i₀ - 1), term (j + 1) =
          ∑ i ∈ Finset.Icc 1 (i₀ - 1), term i :=
        Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
            by have := Finset.mem_Icc.mp hi; omega⟩) (fun _ _ ↦ rfl)
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le i₀ 1))
        fun i hi _ ↦ hsum_term_nn i hi
    exact hsum_eq.symm.trans_le (hrange.trans (mul_le_mul_of_nonneg_left hsum_sub hK₂.le))
  have hpart2 : ∫ r' in ((2 : ℝ) ^ (i₀ - 1) * r)..(4 * ((2 : ℝ) ^ (i₀ - 1) * r)),
      (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r' ≤ K₄ * ∑ i ∈ Finset.Icc 1 i₀, term i := by
    have hk4 := hK₄_le O (by positivity : 0 < (2 : ℝ) ^ (i₀ - 1) * r); rw [one_mul] at hk4
    exact hk4.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum hsum_term_nn
      (Finset.mem_Icc.mpr ⟨hi₀1, le_rfl⟩)) hK₄.le)
  let S_cap : ℝ := ∑ i ∈ Finset.Icc 1 i₀, (cap i).toReal ^ (1 / (1 - p))
  have hS_pos : 0 < S_cap := Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (hcap_bounds i hi).1.ne' (hcap_bounds i hi).2.1.ne) _)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hi₀1⟩⟩
  have hI_le_M : I_int ≤ M * S_cap := by
    have hsum_le : C_up ^ (1 / (1 - p)) * ∑ i ∈ Finset.Icc 1 i₀, term i ≤ S_cap := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (hcap_bounds i hi).2.2
    have hC_inv : C_up ^ lam = (C_up ^ (1 / (1 - p)))⁻¹ := by
      have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne
      rw [← Real.rpow_neg hC_up.le]; congr 1; dsimp [lam]; field_simp [hp_sub.ne', h1p]; ring
    calc I_int
      _ ≤ (K₂ + K₄) * ∑ i ∈ Finset.Icc 1 i₀, term i := by linarith
      _ = M * (C_up ^ (1 / (1 - p)) * ∑ i ∈ Finset.Icc 1 i₀, term i) := by
        dsimp [M]; rw [hC_inv]; field_simp [(Real.rpow_pos_of_pos hC_up _).ne']
      _ ≤ M * S_cap := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hS_pow_le : S_cap ^ (1 - p) ≤ M ^ (p - 1) * I_int ^ (1 - p) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hI_pos hI_le_M (sub_nonpos.mpr hp1.le)
    rw [Real.mul_rpow hM.le hS_pos.le] at hpow
    calc S_cap ^ (1 - p)
      _ = (M ^ (1 - p))⁻¹ * (M ^ (1 - p) * S_cap ^ (1 - p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hM _).ne', one_mul]
      _ ≤ (M ^ (1 - p))⁻¹ * I_int ^ (1 - p) :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Real.rpow_nonneg hM.le _))
      _ = M ^ (p - 1) * I_int ^ (1 - p) := by rw [← Real.rpow_neg hM.le, neg_sub]
  have hrhs_eq : (∑ i ∈ Finset.Icc 1 i₀, cap i ^ (1 / (1 - p))) ^ (1 - p) =
      ENNReal.ofReal (S_cap ^ (1 - p)) := by
    have hsum_eq : ∑ i ∈ Finset.Icc 1 i₀, cap i ^ (1 / (1 - p)) = ENNReal.ofReal S_cap := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hpos := ENNReal.toReal_pos (hcap_bounds i hi).1.ne' (hcap_bounds i hi).2.1.ne
      nth_rw 1 [← ENNReal.ofReal_toReal (hcap_bounds i hi).2.1.ne, ENNReal.ofReal_rpow_of_pos hpos]
    rw [hsum_eq, ENNReal.ofReal_rpow_of_pos hS_pos]
  calc relCap μ s p q (ball O r) (ball O R)
    _ ≤ relCap μ s p q (ball O r) (ball O ((2 : ℝ) ^ i₀ * r)) := hcap_mono
    _ ≤ ENNReal.ofReal C_iter * (∑ i ∈ Finset.Icc 1 i₀, cap i ^ (1 / (1 - p))) ^ (1 - p) :=
      hiter hr hi₀1 hdiam_i₀
    _ = ENNReal.ofReal (C_iter * S_cap ^ (1 - p)) := by
      rw [hrhs_eq, ← ENNReal.ofReal_mul hC_iter.le]
    _ ≤ ENNReal.ofReal (C_iter * M ^ (p - 1) * I_int ^ (1 - p)) := by
      rw [mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS_pow_le hC_iter.le)

/-- `Theorem 1.1` (`sharp capacity estimate annuli`, `main.tex:348-367`): sharp two-sided bounds
for `relCap μ s p q (ball O r) (ball O R)` when `0 < 2 * r ≤ R` and
`ENNReal.ofReal (4 * R) < ediam (univ : Set X)`, covering both `1 < p` and `0 < p ≤ 1` for all
`0 < q ≤ ∞` (under `HasDyadicTail` when `p < q`). -/
theorem relCap_fat_annulus_two_sided {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      (1 < p →
        ENNReal.ofReal (c * (∫ r' in r..R,
          (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') ^ (1 - p)) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal (C * (∫ r' in r..R,
            (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') ^ (1 - p))) ∧
      (p ≤ 1 →
        ENNReal.ofReal c * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
            μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)))) := by
  obtain ⟨c_lo, hc_lo, hlow⟩ :=
    relCap_ball_ge_of_doubling_reverseDoubling hD hRD hs0 hs1 hp0 hq
  by_cases hp1 : 1 < p
  · obtain ⟨C_hi, hC_hi, hup⟩ := relCap_fat_annulus_le_one_lt hD hRD O hs0 hs1 hp1 hq hTail
    refine ⟨c_lo, C_hi, hc_lo, hC_hi, fun {r R} hr hrR hdiam ↦ ?_⟩
    exact ⟨fun _ ↦ ⟨(hlow O hr hrR hdiam).1 hp1, hup hr hrR hdiam⟩,
      fun hle ↦ absurd hp1 (not_lt.mpr hle)⟩
  · obtain ⟨C_hi, hC_hi, hup⟩ := relCap_ball_le_iInf hD hs0 hs1 hp0 hq hTail
    refine ⟨c_lo, C_hi, hc_lo, hC_hi, fun {r R} hr hrR hdiam ↦ ?_⟩
    exact ⟨fun hlt ↦ absurd hlt hp1,
      fun hle ↦ ⟨(hlow O hr hrR hdiam).2 hle, hup hr hrR⟩⟩

/-- Specialization of `Theorem 1.1` to `0 < q ≤ p < ∞` without a `HasDyadicTail` hypothesis. -/
theorem relCap_fat_annulus_two_sided_of_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hqp : q ≤ ENNReal.ofReal p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      (1 < p →
        ENNReal.ofReal (c * (∫ r' in r..R,
          (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') ^ (1 - p)) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal (C * (∫ r' in r..R,
            (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') ^ (1 - p))) ∧
      (p ≤ 1 →
        ENNReal.ofReal c * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) ≤
            relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C * (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
            μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)))) :=
  relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq (C_DT := 1) (Or.inl hqp)

end FatAnnuliMainTheorem

/-! ### 3. Vanishing Capacity at a Point and at Infinity (`Corollary 1.3(i)–(ii)`) -/

section VanishingCapacity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma measurable_rpow_ball_div_ofReal {μ : Measure X} [IsFiniteMeasureOnBounded μ]
    (O : X) (α lam : ℝ) :
    Measurable fun r' : ℝ ↦ ENNReal.ofReal ((r' ^ α / μ.real (ball O r')) ^ lam / r') := by
  have hmeas_μ : Measurable fun r' : ℝ ↦ μ.real (ball O r') := Monotone.measurable fun _ _ h ↦
    measureReal_mono (ball_subset_ball h) measure_ball_ne_top_of_bounded
  exact ((Measurable.pow_const (measurable_id.pow_const α |>.div hmeas_μ) lam).div
    measurable_id).ennreal_ofReal

private lemma ofReal_integral_rpow_ball_div_eq_lintegral {μ : Measure X}
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X) {α lam a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hlam : 0 ≤ lam) :
    ENNReal.ofReal (∫ r' in a..b, (r' ^ α / μ.real (ball O r')) ^ lam / r') =
      ∫⁻ r' in Ioc a b, ENNReal.ofReal ((r' ^ α / μ.real (ball O r')) ^ lam / r') := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_rpow_ball_div (μ := μ) O ha hab hlam (α := α))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)]
      fun r' : ℝ ↦ (r' ^ α / μ.real (ball O r')) ^ lam / r' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r' hr'
    have : 0 < r' := ha.trans hr'.1
    positivity
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma tendsto_lintegral_set_of_monotone_eq_top {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {S : ℕ → Set ℝ} {T : Set ℝ} (hSm : ∀ n, MeasurableSet (S n)) (hTm : MeasurableSet T)
    (hSmono : Monotone S) (hsub : ∀ n, S n ⊆ T) (hcov : ∀ x ∈ T, ∃ n, x ∈ S n)
    (hT : ∫⁻ x in T, g x = ⊤) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in S n, g x) atTop (𝓝 ⊤) := by
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (S n).indicator g
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦ hg.indicator (hSm n)
  have hfn_mono : Monotone fn := fun a b hab x ↦
    indicator_le_indicator_of_subset (hSmono hab) (fun _ ↦ zero_le) x
  have hsup : ⨆ n : ℕ, fn n = T.indicator g := by
    ext x; rw [iSup_apply]
    by_cases hx : x ∈ T
    · obtain ⟨N, hN⟩ := hcov x hx
      refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le N ?_)
      · exact indicator_le_indicator_of_subset (hsub n) (fun _ ↦ zero_le) x
      · dsimp [fn]; rw [indicator_of_mem hx, indicator_of_mem hN]
    · have hnot : ∀ n : ℕ, x ∉ S n := fun n h ↦ hx (hsub n h)
      simp [fn, indicator_of_notMem hx, indicator_of_notMem (hnot _)]
  have hi : ⨆ n : ℕ, ∫⁻ x in S n, g x = ⊤ := by
    calc ⨆ n : ℕ, ∫⁻ x in S n, g x
      _ = ⨆ n : ℕ, ∫⁻ x, fn n x ∂volume := by
        congr 1; ext n; rw [← lintegral_indicator (hSm n)]
      _ = ∫⁻ x, ⨆ n : ℕ, fn n x ∂volume := (lintegral_iSup hfn_meas hfn_mono).symm
      _ = ∫⁻ x in T, g x := by simp_rw [← iSup_apply, hsup, lintegral_indicator hTm]
      _ = ⊤ := hT
  rw [← hi]
  exact tendsto_atTop_iSup fun a b hab ↦ lintegral_mono_set (hSmono hab)

private lemma ofReal_rpow_div_ball_eq {μ : Measure X} [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (O : X) {α r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ α) / μ (ball O r) = ENNReal.ofReal (r ^ α / μ.real (ball O r)) := by
  rw [ENNReal.ofReal_div_of_pos (measureReal_ball_pos μ O hr), measureReal_def,
    ENNReal.ofReal_toReal measure_ball_ne_top_of_bounded]

private lemma frequently_ofReal_lt_of_limsup_eq_top {F : Filter ℝ} {u : ℝ → ℝ≥0∞}
    (hlim : Filter.limsup u F = ⊤) (M : ℝ) : ∃ᶠ r in F, ENNReal.ofReal M < u r := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hle : Filter.limsup u F ≤ ENNReal.ofReal M :=
    Filter.limsup_le_of_le (h := hnot.mono fun x hx ↦ not_lt.mp hx)
  rw [hlim] at hle
  exact (not_le_of_gt ENNReal.ofReal_lt_top) hle

private lemma measure_ball_div_ofReal_le_inv {μ : Measure X} [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] {O : X} {α r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hrM : M < r ^ α / μ.real (ball O r)) :
    μ (ball O r) / ENNReal.ofReal (r ^ α) ≤ ENNReal.ofReal M⁻¹ := by
  rw [← ennreal_inv_div_rpow_eq_div hr, ofReal_rpow_div_ball_eq O hr,
    ENNReal.ofReal_inv_of_pos hM]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hrM.le)

/-- Non-totalized equivalence between divergence of the `r → 0⁺` interval scale integral and
`∫⁻ r' in Ioc 0 R, ... = ⊤`. -/
theorem tendsto_integral_rpow_ball_div_nhdsGT_zero_iff_lintegral_eq_top
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {α lam R : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam) :
    Tendsto (fun r : ℝ ↦ ∫ r' in r..R, (r' ^ α / μ.real (ball O r')) ^ lam / r')
        (𝓝[>] 0) atTop ↔
      ∫⁻ r' in Ioc 0 R, ENNReal.ofReal ((r' ^ α / μ.real (ball O r')) ^ lam / r') = ⊤ := by
  let g : ℝ → ℝ≥0∞ := fun r' ↦ ENNReal.ofReal ((r' ^ α / μ.real (ball O r')) ^ lam / r')
  constructor
  · intro htend
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
    obtain ⟨r, ⟨hr0, hrR⟩, hcr⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsGT hR) (htend.eventually (eventually_ge_atTop (c : ℝ))))
    calc (c : ℝ≥0∞)
      _ = ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (∫ r' in r..R, (r' ^ α / μ.real (ball O r')) ^ lam / r') :=
        ENNReal.ofReal_le_ofReal hcr
      _ = ∫⁻ r' in Ioc r R, g r' :=
        ofReal_integral_rpow_ball_div_eq_lintegral O hr0 hrR.le hlam
      _ ≤ ∫⁻ r' in Ioc 0 R, g r' := lintegral_mono_set (Ioc_subset_Ioc_left hr0.le)
  · intro htop
    let S : ℕ → Set ℝ := fun n ↦ Ioc (1 / ((n : ℝ) + 1)) R
    have hSmono : Monotone S := fun a b hab ↦ Ioc_subset_Ioc_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab))
    have htend_n : Tendsto (fun n : ℕ ↦ ∫⁻ r' in S n, g r') atTop (𝓝 ⊤) :=
      tendsto_lintegral_set_of_monotone_eq_top (measurable_rpow_ball_div_ofReal O α lam)
        (fun _ ↦ measurableSet_Ioc) measurableSet_Ioc hSmono
        (fun _ ↦ Ioc_subset_Ioc_left (by positivity))
        (fun r' hr' ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hr'.1; ⟨N, hN, hr'.2⟩) htop
    rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨N₁, hN₁⟩ := (htend_n.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := M)))).exists
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hR
    let N : ℕ := max N₁ N₂
    let δ : ℝ := 1 / ((N : ℝ) + 1)
    have hδ0 : 0 < δ := by positivity
    have hδR : δ < R := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (le_max_right N₁ N₂))) hN₂
    have hSN : ENNReal.ofReal M < ∫⁻ r' in Ioc δ R, g r' :=
      lt_of_lt_of_le hN₁ (lintegral_mono_set (Ioc_subset_Ioc_left (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left N₁ N₂)))))
    refine eventually_of_mem (Ioo_mem_nhdsGT hδ0) fun r ⟨hr0, hrδ⟩ ↦ ?_
    have hI : ENNReal.ofReal M <
        ENNReal.ofReal (∫ r' in r..R, (r' ^ α / μ.real (ball O r')) ^ lam / r') := by
      rw [ofReal_integral_rpow_ball_div_eq_lintegral O hr0 (hrδ.trans hδR).le hlam]
      exact hSN.trans_le (lintegral_mono_set (Ioc_subset_Ioc_left hrδ.le))
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp
      (lt_of_le_of_lt zero_le hI))).mp hI |>.le

/-- Non-totalized equivalence between `Filter.limsup (r ↦ ENNReal.ofReal (r ^ α) / μ (ball O r))
(𝓝[>] 0) = ⊤` and unboundedness of `r ^ α / μ.real (ball O r)` near `0⁺`. -/
theorem limsup_div_ball_nhdsGT_zero_eq_top_iff {μ : Measure X} [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (O : X) (α : ℝ) :
    Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (r ^ α) / μ (ball O r)) (𝓝[>] 0) = ⊤ ↔
      ∀ M δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧ M < r ^ α / μ.real (ball O r) := by
  constructor
  · intro hlim M δ hδ
    obtain ⟨r, hrM, ⟨hr0, hrδ⟩⟩ := ((frequently_ofReal_lt_of_limsup_eq_top hlim M).and_eventually
      (Ioo_mem_nhdsGT hδ)).exists
    rw [ofReal_rpow_div_ball_eq O hr0] at hrM
    exact ⟨r, hr0, hrδ, (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp
      (lt_of_le_of_lt zero_le hrM))).mp hrM⟩
  · intro hforall
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨r, hr0, hrδ, hrc⟩ := hforall (c : ℝ) δ hδ
    refine ⟨r, hIoo ⟨hr0, hrδ⟩, ?_⟩
    rw [ofReal_rpow_div_ball_eq O hr0, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hrc.le

private lemma tendsto_ofReal_mul_rpow_one_sub_zero {p : ℝ} (hp1 : 1 < p) (C : ℝ)
    {F : Filter ℝ} {f : ℝ → ℝ} (htend : Tendsto f F atTop) :
    Tendsto (fun x : ℝ ↦ ENNReal.ofReal (C * (f x) ^ (1 - p))) F (𝓝 0) := by
  have h1 := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).comp htend).const_mul C
  rw [mul_zero] at h1
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
    (h1.congr fun x ↦ by simp only [Function.comp_apply, neg_sub])

/-- `Corollary 1.3(i)` (`prop0_13.9(i)`, `main.tex:434-438`), case `1 < p` (interval-integral
divergence form): if the scale integral diverges as `r → 0⁺`, then
`relCap μ s p q {O} (ball O R) = 0`. -/
theorem relCap_singleton_eq_zero_of_one_lt [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    {R : ℝ} (hR : 0 < R) (hdiam : ENNReal.ofReal (4 * R) < ediam (univ : Set X))
    (htend : Tendsto (fun r : ℝ ↦
      ∫ r' in r..R, (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r')
        (𝓝[>] 0) atTop) :
    relCap μ s p q {O} (ball O R) = 0 := by
  obtain ⟨_, C, _, _, htwo⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs0 hs1 (zero_lt_one.trans hp1) hq hTail
  refine le_zero_iff.mp (ge_of_tendsto (tendsto_ofReal_mul_rpow_one_sub_zero hp1 C htend) ?_)
  refine eventually_of_mem (Ioo_mem_nhdsGT (half_pos hR)) fun r ⟨hr0, hrR⟩ ↦ ?_
  exact (relCap_mono μ s p q (singleton_subset_iff.mpr (mem_ball_self hr0)) Subset.rfl).trans
    ((htwo hr0 (by linarith) hdiam).1 hp1).2

/-- `Corollary 1.3(i)` (`prop0_13.9(i)`, `main.tex:434-438`), case `1 < p` (`ℝ≥0∞` `lintegral`
form): if `∫⁻ r' in Ioc 0 R, ... = ⊤`, then `relCap μ s p q {O} (ball O R) = 0`. -/
theorem relCap_singleton_eq_zero_of_one_lt_lintegral [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    {R : ℝ} (hR : 0 < R) (hdiam : ENNReal.ofReal (4 * R) < ediam (univ : Set X))
    (hdiv : ∫⁻ r' in Ioc 0 R,
      ENNReal.ofReal ((r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') = ⊤) :
    relCap μ s p q {O} (ball O R) = 0 :=
  relCap_singleton_eq_zero_of_one_lt hD hRD O hs0 hs1 hp1 hq hTail hR hdiam
    ((tendsto_integral_rpow_ball_div_nhdsGT_zero_iff_lintegral_eq_top O hR
      (one_div_nonneg.mpr (sub_pos.mpr hp1).le)).mpr hdiv)

/-- `Corollary 1.3(i)` (`prop0_13.9(i)`, `main.tex:434-438`), case `0 < p ≤ 1`: if
`Filter.limsup (r ↦ ENNReal.ofReal (r ^ (s * p)) / μ (ball O r)) (𝓝[>] 0) = ⊤`, then
`relCap μ s p q {O} (ball O R) = 0`. -/
theorem relCap_singleton_eq_zero_of_le_one [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    {R : ℝ} (hR : 0 < R) (hdiam : ENNReal.ofReal (4 * R) < ediam (univ : Set X))
    (hlim : Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (r ^ (s * p)) / μ (ball O r))
      (𝓝[>] 0) = ⊤) :
    relCap μ s p q {O} (ball O R) = 0 := by
  obtain ⟨_, C, _, hC, htwo⟩ := relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq hTail
  refine le_zero_iff.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let M : ℝ := C / (ε : ℝ)
  have hM_pos : 0 < M := div_pos hC hε_pos
  obtain ⟨r', hr'0, hr'δ, hr'M⟩ :=
    (limsup_div_ball_nhdsGT_zero_eq_top_iff O (s * p)).mp hlim M (R / 2) (half_pos hR)
  have hcap := (htwo hr'0 (by linarith) hdiam).2 hp1 |>.2
  have hinf : (⨅ (r'' : ℝ) (_ : r' ≤ r'' ∧ 2 * r'' ≤ R),
      μ (ball O r'') / ENNReal.ofReal (r'' ^ (s * p))) ≤
      μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)) := iInf₂_le r' ⟨le_rfl, by linarith⟩
  have hinv_le : μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)) ≤ ENNReal.ofReal M⁻¹ :=
    measure_ball_div_ofReal_le_inv hr'0 hM_pos hr'M
  calc relCap μ s p q {O} (ball O R)
    _ ≤ relCap μ s p q (ball O r') (ball O R) :=
      relCap_mono μ s p q (singleton_subset_iff.mpr (mem_ball_self hr'0)) Subset.rfl
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal M⁻¹ :=
      hcap.trans (mul_le_mul_of_nonneg_left (hinf.trans hinv_le) zero_le)
    _ = ENNReal.ofReal (C * M⁻¹) := (ENNReal.ofReal_mul hC.le).symm
    _ = (ε : ℝ≥0∞) := by
      rw [show C * M⁻¹ = (ε : ℝ) by dsimp [M]; field_simp [hC.ne', hε_pos.ne'],
        ENNReal.ofReal_coe_nnreal]

/-- Non-totalized equivalence between divergence of the `R → ∞` interval scale integral and
`∫⁻ r' in Ioi 1, ... = ⊤`. -/
theorem tendsto_integral_rpow_ball_div_atTop_iff_lintegral_eq_top
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {α lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun R : ℝ ↦ ∫ r' in (1 : ℝ)..R, (r' ^ α / μ.real (ball O r')) ^ lam / r')
        atTop atTop ↔
      ∫⁻ r' in Ioi (1 : ℝ), ENNReal.ofReal ((r' ^ α / μ.real (ball O r')) ^ lam / r') = ⊤ := by
  let g : ℝ → ℝ≥0∞ := fun r' ↦ ENNReal.ofReal ((r' ^ α / μ.real (ball O r')) ^ lam / r')
  constructor
  · intro htend
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
    obtain ⟨R, hR1, hRc⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and (htend.eventually (eventually_ge_atTop (c : ℝ)))).exists
    calc (c : ℝ≥0∞)
      _ = ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (∫ r' in (1 : ℝ)..R, (r' ^ α / μ.real (ball O r')) ^ lam / r') :=
        ENNReal.ofReal_le_ofReal hRc
      _ = ∫⁻ r' in Ioc 1 R, g r' :=
        ofReal_integral_rpow_ball_div_eq_lintegral O one_pos hR1 hlam
      _ ≤ ∫⁻ r' in Ioi 1, g r' := lintegral_mono_set Ioc_subset_Ioi_self
  · intro htop
    let S : ℕ → Set ℝ := fun n ↦ Ioc (1 : ℝ) ((n : ℝ) + 1)
    have hSmono : Monotone S := fun a b hab ↦
      Ioc_subset_Ioc_right (by exact_mod_cast Nat.succ_le_succ hab)
    have htend_n : Tendsto (fun n : ℕ ↦ ∫⁻ r' in S n, g r') atTop (𝓝 ⊤) :=
      tendsto_lintegral_set_of_monotone_eq_top (measurable_rpow_ball_div_ofReal O α lam)
        (fun _ ↦ measurableSet_Ioc) measurableSet_Ioi hSmono
        (fun _ ↦ Ioc_subset_Ioi_self)
        (fun r' hr' ↦ let ⟨N, hN⟩ := exists_nat_gt r'; ⟨N, hr', by linarith⟩) htop
    rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨N, hN⟩ := (htend_n.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := M)))).exists
    refine eventually_of_mem (Ici_mem_atTop ((N : ℝ) + 1)) fun R hR ↦ ?_
    change (N : ℝ) + 1 ≤ R at hR
    have h1R : (1 : ℝ) ≤ R := by linarith [show (0 : ℝ) ≤ N by positivity]
    have hI : ENNReal.ofReal M <
        ENNReal.ofReal (∫ r' in (1 : ℝ)..R, (r' ^ α / μ.real (ball O r')) ^ lam / r') := by
      rw [ofReal_integral_rpow_ball_div_eq_lintegral O one_pos h1R hlam]
      exact hN.trans_le (lintegral_mono_set (Ioc_subset_Ioc_right hR))
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp
      (lt_of_le_of_lt zero_le hI))).mp hI |>.le

/-- Non-totalized equivalence between `Filter.limsup (r ↦ ENNReal.ofReal (r ^ α) / μ (ball O r))
atTop = ⊤` and unboundedness of `r ^ α / μ.real (ball O r)` as `r → ∞`. -/
theorem limsup_div_ball_atTop_eq_top_iff {μ : Measure X} [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (O : X) (α : ℝ) :
    Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (r ^ α) / μ (ball O r)) atTop = ⊤ ↔
      ∀ M R₀ : ℝ, ∃ r : ℝ, 0 < r ∧ R₀ ≤ r ∧ M < r ^ α / μ.real (ball O r) := by
  constructor
  · intro hlim M R₀
    obtain ⟨r, hrM, hr_pos, hrR₀⟩ := ((frequently_ofReal_lt_of_limsup_eq_top hlim M).and_eventually
      ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop R₀))).exists
    rw [ofReal_rpow_div_ball_eq O hr_pos] at hrM
    exact ⟨r, hr_pos, hrR₀, (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp
      (lt_of_le_of_lt zero_le hrM))).mp hrM⟩
  · intro hforall
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro R₀
    obtain ⟨r, hr_pos, hrR₀, hrc⟩ := hforall (c : ℝ) R₀
    refine ⟨r, hrR₀, ?_⟩
    rw [ofReal_rpow_div_ball_eq O hr_pos, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hrc.le

/-- `Corollary 1.3(ii)` (`prop0_13.9(ii)`, `main.tex:439-443`), case `1 < p` (interval-integral
divergence form): on an unbounded space, if `∫_1^R ... → ∞` as `R → ∞`, then
`globalCap μ s p q C = 0` for every compact set `C`. -/
theorem globalCap_eq_zero_of_one_lt [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hdiam : ediam (univ : Set X) = ⊤) (O : X) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (htend : Tendsto (fun R : ℝ ↦
      ∫ r' in (1 : ℝ)..R, (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r')
        atTop atTop)
    {C : Set X} (hC : IsCompact C) :
    globalCap μ s p q C = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hlam : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr (sub_pos.mpr hp1).le
  obtain ⟨r₁, hr₁⟩ := hC.isBounded.subset_ball O
  let r₀ : ℝ := max 1 r₁
  have hr₀_1 : 1 ≤ r₀ := le_max_left 1 r₁
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_1
  have hC_sub : C ⊆ ball O r₀ := hr₁.trans (ball_subset_ball (le_max_right 1 r₁))
  obtain ⟨_, K_cap, _, hK_cap, htwo⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq hTail
  let c₀ : ℝ := ∫ r' in (1 : ℝ)..r₀, (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r'
  have htend_r₀ : Tendsto (fun R : ℝ ↦
      ∫ r' in r₀..R, (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r')
      atTop atTop := by
    have hev_eq : ∀ᶠ R in atTop,
        (∫ r' in (1 : ℝ)..R, (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') - c₀ =
          ∫ r' in r₀..R, (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r' := by
      refine eventually_of_mem (Ici_mem_atTop r₀) fun R hR ↦ ?_
      have hint := intervalIntegrable_rpow_ball_div (μ := μ) (α := s * p) O one_pos
        (hr₀_1.trans hR) hlam
      have hmem : r₀ ∈ uIcc (1 : ℝ) R := mem_uIcc.mpr (Or.inl ⟨hr₀_1, hR⟩)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left hmem)) (hint.mono_set (uIcc_subset_uIcc_right hmem))
      linarith
    exact (tendsto_atTop_add_const_right atTop (-c₀) htend).congr'
      (hev_eq.mono fun R hR ↦ by simpa [sub_eq_add_neg] using hR)
  refine le_zero_iff.mp (ge_of_tendsto (tendsto_ofReal_mul_rpow_one_sub_zero hp1 K_cap htend_r₀) ?_)
  refine eventually_of_mem (Ici_mem_atTop (2 * r₀)) fun R hR ↦ ?_
  have hdiam_R : ENNReal.ofReal (4 * R) < ediam (univ : Set X) := by
    rw [hdiam]; exact ENNReal.ofReal_lt_top
  calc globalCap μ s p q C
    _ ≤ relCap μ s p q C (ball O R) := globalCap_le_relCap μ s p q isBounded_ball
    _ ≤ relCap μ s p q (ball O r₀) (ball O R) := relCap_mono μ s p q hC_sub Subset.rfl
    _ ≤ _ := ((htwo hr₀_pos hR hdiam_R).1 hp1).2

/-- `Corollary 1.3(ii)` (`prop0_13.9(ii)`, `main.tex:439-443`), case `1 < p` (`ℝ≥0∞` `lintegral`
form): if `∫⁻ r' in Ioi 1, ... = ⊤` on an unbounded space, then `globalCap μ s p q C = 0` for
every compact set `C`. -/
theorem globalCap_eq_zero_of_one_lt_lintegral [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hdiam : ediam (univ : Set X) = ⊤) (O : X) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hdiv : ∫⁻ r' in Ioi (1 : ℝ),
      ENNReal.ofReal ((r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') = ⊤)
    {C : Set X} (hC : IsCompact C) :
    globalCap μ s p q C = 0 :=
  globalCap_eq_zero_of_one_lt hD hRD hdiam O hs0 hs1 hp1 hq hTail
    ((tendsto_integral_rpow_ball_div_atTop_iff_lintegral_eq_top O
      (one_div_nonneg.mpr (sub_pos.mpr hp1).le)).mpr hdiv) hC

/-- `Corollary 1.3(ii)` (`prop0_13.9(ii)`, `main.tex:439-443`), case `0 < p ≤ 1`: on an
unbounded space, if `Filter.limsup (r ↦ ENNReal.ofReal (r ^ (s * p)) / μ (ball O r)) atTop = ⊤`,
then `globalCap μ s p q C = 0` for every compact set `C`. -/
theorem globalCap_eq_zero_of_le_one [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hdiam : ediam (univ : Set X) = ⊤) (O : X) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hlim : Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (r ^ (s * p)) / μ (ball O r))
      atTop = ⊤)
    {C : Set X} (hC : IsCompact C) :
    globalCap μ s p q C = 0 := by
  obtain ⟨r₁, hr₁⟩ := hC.isBounded.subset_ball O
  let r₀ : ℝ := max 1 r₁
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le (le_max_left 1 r₁)
  have hC_sub : C ⊆ ball O r₀ := hr₁.trans (ball_subset_ball (le_max_right 1 r₁))
  obtain ⟨_, K_cap, _, hK_cap, htwo⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq hTail
  refine le_zero_iff.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let M : ℝ := K_cap / (ε : ℝ)
  have hM_pos : 0 < M := div_pos hK_cap hε_pos
  obtain ⟨r', hr'_pos, hr'r₀, hr'M⟩ := (limsup_div_ball_atTop_eq_top_iff O (s * p)).mp hlim M r₀
  have hdiam_R : ENNReal.ofReal (4 * (2 * r')) < ediam (univ : Set X) := by
    rw [hdiam]; exact ENNReal.ofReal_lt_top
  have hcap := (htwo hr₀_pos (by linarith) hdiam_R).2 hp1 |>.2
  have hinf : (⨅ (r'' : ℝ) (_ : r₀ ≤ r'' ∧ 2 * r'' ≤ 2 * r'),
      μ (ball O r'') / ENNReal.ofReal (r'' ^ (s * p))) ≤
      μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)) := iInf₂_le r' ⟨hr'r₀, le_rfl⟩
  have hinv_le : μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)) ≤ ENNReal.ofReal M⁻¹ :=
    measure_ball_div_ofReal_le_inv hr'_pos hM_pos hr'M
  calc globalCap μ s p q C
    _ ≤ relCap μ s p q C (ball O (2 * r')) := globalCap_le_relCap μ s p q isBounded_ball
    _ ≤ relCap μ s p q (ball O r₀) (ball O (2 * r')) := relCap_mono μ s p q hC_sub Subset.rfl
    _ ≤ ENNReal.ofReal K_cap * ENNReal.ofReal M⁻¹ :=
      hcap.trans (mul_le_mul_of_nonneg_left (hinf.trans hinv_le) zero_le)
    _ = ENNReal.ofReal (K_cap * M⁻¹) := (ENNReal.ofReal_mul hK_cap.le).symm
    _ = (ε : ℝ≥0∞) := by
      rw [show K_cap * M⁻¹ = (ε : ℝ) by dsimp [M]; field_simp [hK_cap.ne', hε_pos.ne'],
        ENNReal.ofReal_coe_nnreal]

end VanishingCapacity

/-! ### 4. Parameter Equivalence (`Corollary 1.3(iii)`) and Thin-Annulus Remark

For thin annuli `0 < R / 2 ≤ r < R`, the boundary `R = 2 * r` is covered by the fat-annulus
theorems below (`relCap_fat_annulus_equiv_fixed_exponent` and `relCap_fat_annulus_equiv_of_le_one`),
while the strict thin-annulus regime `R / 2 < r < R` (`R = r + ε * r`, `0 < ε < 1`) is covered
by the re-exported `ThinAnnuli` theorems (`relCap_thin_annulus_equiv_of_subcritical` and
`relCap_thin_annulus_equiv_of_eps_ge`, `Remark` at `main.tex:447-451`).
-/

section ParameterEquivalence

private lemma ennreal_equiv_of_common_bound {A B W : ℝ≥0∞} {cA CA cB CB : ℝ}
    (hcA : 0 < cA) (hCA : 0 < CA) (hcB : 0 < cB) (hCB : 0 < CB)
    (hA1 : ENNReal.ofReal cA * W ≤ A) (hA2 : A ≤ ENNReal.ofReal CA * W)
    (hB1 : ENNReal.ofReal cB * W ≤ B) (hB2 : B ≤ ENNReal.ofReal CB * W) :
    ENNReal.ofReal (cA / CB) * B ≤ A ∧ A ≤ ENNReal.ofReal (CA / cB) * B := by
  refine ⟨(mul_le_mul_of_nonneg_left hB2 zero_le).trans ((le_of_eq ?_).trans hA1),
      hA2.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hB1 zero_le))⟩
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hcA.le hCB.le),
      div_mul_cancel₀ _ hCB.ne']
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hCA.le hcB.le),
      div_mul_cancel₀ _ hcB.ne']

/-- Repaired `Corollary 1.3(iii)` (`prop0_13.9(iii)`, `main.tex:444`), fixed `(s, p)` across all
`0 < p < ∞`: for any `0 < q, q' ≤ ∞` (under `HasDyadicTail` when `p < q` or `p < q'`),
`relCap μ s p q (ball O r) (ball O R) ≃ relCap μ s p q' (ball O r) (ball O R) ≃
relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O R)` uniformly for `0 < 2 * r ≤ R` and
`4 * R < diam X`. -/
theorem relCap_fat_annulus_equiv_fixed_exponent
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q q' : ℝ≥0∞} (hq : 0 < q) (hq' : 0 < q')
    {C_DT C_DT' : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hTail' : q' ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q' C_DT') :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ ∀ {r R : ℝ},
      0 < r → 2 * r ≤ R → ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      (ENNReal.ofReal c₁ * relCap μ s p q' (ball O r) (ball O R) ≤
          relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C₁ * relCap μ s p q' (ball O r) (ball O R)) ∧
      (ENNReal.ofReal c₂ * relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O R) ≤
          relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C₂ * relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O R)) := by
  obtain ⟨cA, CA, hcA, hCA, hA⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq hTail
  obtain ⟨cB, CB, hcB, hCB, hB⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq' hTail'
  obtain ⟨cP, CP, hcP, hCP, hP⟩ :=
    relCap_fat_annulus_two_sided_of_le hD hRD O hs0 hs1 hp0 (ENNReal.ofReal_pos.mpr hp0) le_rfl
  refine ⟨cA / CB, CA / cB, cA / CP, CA / cP,
    div_pos hcA hCB, div_pos hCA hcB, div_pos hcA hCP, div_pos hCA hcP,
    fun {r R} hr hrR hdiam ↦ ?_⟩
  by_cases hp1 : 1 < p
  · have hA' := (hA hr hrR hdiam).1 hp1
    have hB' := (hB hr hrR hdiam).1 hp1
    have hP' := (hP hr hrR hdiam).1 hp1
    rw [ENNReal.ofReal_mul hcA.le, ENNReal.ofReal_mul hCA.le] at hA'
    rw [ENNReal.ofReal_mul hcB.le, ENNReal.ofReal_mul hCB.le] at hB'
    rw [ENNReal.ofReal_mul hcP.le, ENNReal.ofReal_mul hCP.le] at hP'
    exact ⟨ennreal_equiv_of_common_bound hcA hCA hcB hCB hA'.1 hA'.2 hB'.1 hB'.2,
      ennreal_equiv_of_common_bound hcA hCA hcP hCP hA'.1 hA'.2 hP'.1 hP'.2⟩
  · have hle : p ≤ 1 := not_lt.mp hp1
    have hA' := (hA hr hrR hdiam).2 hle
    have hB' := (hB hr hrR hdiam).2 hle
    have hP' := (hP hr hrR hdiam).2 hle
    exact ⟨ennreal_equiv_of_common_bound hcA hCA hcB hCB hA'.1 hA'.2 hB'.1 hB'.2,
      ennreal_equiv_of_common_bound hcA hCA hcP hCP hA'.1 hA'.2 hP'.1 hP'.2⟩

/-- Repaired `Corollary 1.3(iii)` (`prop0_13.9(iii)`, `main.tex:444`), range `0 < p, p' ≤ 1` with
`s * p = s' * p'`: under `HasDyadicTail` when `p < q` or `p' < q'`,
`relCap μ s p q (ball O r) (ball O R) ≃ relCap μ s' p' q' (ball O r) (ball O R) ≃
relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O R)` uniformly for `0 < 2 * r ≤ R` and
`4 * R < diam X`. -/
theorem relCap_fat_annulus_equiv_of_le_one
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X)
    {s p s' p' : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hs'0 : 0 < s') (hs'1 : s' < 1) (hp'0 : 0 < p') (hp'1 : p' ≤ 1)
    {q q' : ℝ≥0∞} (hq : 0 < q) (hq' : 0 < q') (hsp : s * p = s' * p')
    {C_DT C_DT' : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hTail' : q' ≤ ENNReal.ofReal p' ∨ HasDyadicTail μ O s' p' q' C_DT') :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ ∀ {r R : ℝ},
      0 < r → 2 * r ≤ R → ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      (ENNReal.ofReal c₁ * relCap μ s' p' q' (ball O r) (ball O R) ≤
          relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C₁ * relCap μ s' p' q' (ball O r) (ball O R)) ∧
      (ENNReal.ofReal c₂ * relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O R) ≤
          relCap μ s p q (ball O r) (ball O R) ∧
        relCap μ s p q (ball O r) (ball O R) ≤
          ENNReal.ofReal C₂ * relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O R)) := by
  obtain ⟨cA, CA, hcA, hCA, hA⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs0 hs1 hp0 hq hTail
  obtain ⟨cB, CB, hcB, hCB, hB⟩ :=
    relCap_fat_annulus_two_sided hD hRD O hs'0 hs'1 hp'0 hq' hTail'
  obtain ⟨cP, CP, hcP, hCP, hP⟩ :=
    relCap_fat_annulus_two_sided_of_le hD hRD O hs0 hs1 hp0 (ENNReal.ofReal_pos.mpr hp0) le_rfl
  refine ⟨cA / CB, CA / cB, cA / CP, CA / cP,
    div_pos hcA hCB, div_pos hCA hcB, div_pos hcA hCP, div_pos hCA hcP,
    fun {r R} hr hrR hdiam ↦ ?_⟩
  have hA' := (hA hr hrR hdiam).2 hp1
  have hB' := (hB hr hrR hdiam).2 hp'1
  have hP' := (hP hr hrR hdiam).2 hp1
  rw [← hsp] at hB'
  exact ⟨ennreal_equiv_of_common_bound hcA hCA hcB hCB hA'.1 hA'.2 hB'.1 hB'.2,
    ennreal_equiv_of_common_bound hcA hCA hcP hCP hA'.1 hA'.2 hP'.1 hP'.2⟩

end ParameterEquivalence

end Papers.arxiv_2610_24752

end
