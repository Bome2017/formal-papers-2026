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
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Capacity Lower Bounds for Fat Annuli

This module formalizes Section 3.1 of `arxiv-2610.24752` under standard Lean axioms:
* `Lemma 3.1` (`UB capacity_ball`, `main.tex:905-920`): lower bounds for `relCap μ s p q` on fat
  annuli `(ball O r, ball O R)` with `0 < 2 * r ≤ R` and `ENNReal.ofReal (4 * R) < ediam univ` for
  both `1 < p` and `0 < p ≤ 1` and all `0 < q ≤ ∞`.
* `Remark` (`main.tex:991-993`): sharpness of the diameter constraint illustrated on `Icc (-R) R`.
* `Corollary 3.2` (`lem0_4.9.26`, `main.tex:998-1005`): single-scale capacity lower bound
  `μ (ball O r) / r ^ (s * p) ≲ relCap μ s p q (ball O r) (ball O (2 * r))` when
  `ENNReal.ofReal (8 * r) < ediam univ`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section LowerBoundHelpers

private lemma abs_sub_le_sum_abs_sub (f : ℕ → ℝ) (n : ℕ) :
    |f 0 - f n| ≤ ∑ i ∈ Finset.range n, |f i - f (i + 1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (abs_sub_le (f 0) (f n) (f (n + 1))).trans (add_le_add ih le_rfl)

private lemma median_eq_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {E : Set X} (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) (c : ℝ)
    (hu : ∀ x ∈ E, u x = c) : median μ u E = c := by
  rw [median_def]
  have hc_mem : c ∈ {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2} := by
    have hempty : E ∩ {x | c < u x} = ∅ := by
      ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_and, not_lt]; exact fun hx ↦ (hu x hx).le
    change μ (E ∩ {x | c < u x}) < μ E / 2
    rw [hempty, measure_empty]; exact ENNReal.div_pos hE_pos.ne' ENNReal.ofNat_ne_top
  have hc_lb : ∀ M ∈ {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2}, c ≤ M := by
    intro M hM; by_contra! hlt
    have heq : E ∩ {x | M < u x} = E := by
      ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by change M < u x; rw [hu x hx]; exact hlt⟩⟩
    change μ (E ∩ {x | M < u x}) < μ E / 2 at hM; rw [heq] at hM
    exact (not_lt_of_ge (ENNReal.half_lt_self hE_pos.ne' hE_fin).le) hM
  exact le_antisymm (csInf_le ⟨c, hc_lb⟩ hc_mem) (le_csInf ⟨c, hc_mem⟩ hc_lb)

private lemma exists_dyadic_cover_index {r R : ℝ} (hr : 0 < r) (hrR : 2 * r ≤ R) :
    ∃ i₀ : ℕ, (2 : ℝ) ^ i₀ * r < R ∧ R ≤ (2 : ℝ) ^ (i₀ + 1) * r := by
  have hex : ∃ m : ℕ, R ≤ (2 : ℝ) ^ m * r :=
    let ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
    ⟨m, ((div_lt_iff₀ hr).mp hm).le⟩
  classical
  let m := Nat.find hex
  have hm_spec : R ≤ (2 : ℝ) ^ m * r := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero, one_mul] at hm_spec; linarith
  obtain ⟨i₀, hi₀⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  refine ⟨i₀, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  simpa only [hi₀, Nat.succ_eq_add_one] using hm_spec

private lemma intervalIntegrable_rpow_ball_div {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {α lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlam : 0 ≤ lam) :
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

private lemma integral_subinterval_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {α lam r b R : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hbR : b ≤ R) (hlam : 0 ≤ lam) :
    ∫ r' in r..b, (r' ^ α / μ.real (ball O r')) ^ lam / r' ≤
      ∫ r' in r..R, (r' ^ α / μ.real (ball O r')) ^ lam / r' := by
  have hint := intervalIntegrable_rpow_ball_div (μ := μ) O hr (hrb.trans hbR) hlam (α := α)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hrb, hbR⟩))))
    (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hrb, hbR⟩))))
  have hnonneg : 0 ≤ ∫ r' in b..R, (r' ^ α / μ.real (ball O r')) ^ lam / r' :=
    intervalIntegral.integral_nonneg hbR fun r' hr' ↦ by
      have : 0 < r' := (hr.trans_le hrb).trans_le hr'.1; positivity
  linarith

private lemma one_le_cD_of_nonempty {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (x₀ : X) : 1 ≤ cD :=
  hD.one_le_of_exists_closedBall_pos_ne_top ⟨x₀, 1, one_pos,
    (measure_ball_pos_of_openPos μ x₀ one_pos).trans_le (measure_mono ball_subset_closedBall),
    measure_closedBall_ne_top_of_bounded⟩

private noncomputable def dyadicAnnulus {X : Type*} [PseudoMetricSpace X]
    (O : X) (r : ℝ) : ℕ → Set X
  | 0 => ball O r
  | j + 1 => ball O ((2 : ℝ) ^ (j + 1) * r) \ ball O ((2 : ℝ) ^ j * r)

private lemma dyadicAnnulus_measurableSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (O : X) (r : ℝ) (j : ℕ) : MeasurableSet (dyadicAnnulus O r j) := by
  cases j <;> [exact measurableSet_ball; exact measurableSet_ball.diff measurableSet_ball]

private lemma dyadicAnnulus_subset_ball {X : Type*} [PseudoMetricSpace X]
    (O : X) (r : ℝ) (j : ℕ) : dyadicAnnulus O r j ⊆ ball O ((2 : ℝ) ^ j * r) := by
  cases j <;> [simp [dyadicAnnulus]; exact sdiff_subset]

private lemma dyadicAnnulus_pairwiseDisjoint {X : Type*} [PseudoMetricSpace X]
    (O : X) {r : ℝ} (hr : 0 < r) :
    Pairwise fun i j ↦ Disjoint (dyadicAnnulus O r i) (dyadicAnnulus O r j) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (dyadicAnnulus O r i) (dyadicAnnulus O r j) := by
    intro i j hij; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [disjoint_left]; intro x hxi hxk
    exact (by simpa [dyadicAnnulus] using hxk.2 : x ∉ ball O ((2 : ℝ) ^ k * r))
      (ball_subset_ball (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
        (by omega)) hr.le) (dyadicAnnulus_subset_ball O r i hxi))
  intro i j hij; rcases lt_or_gt_of_ne hij with h | h <;> [exact hlt h; exact (hlt h).symm]

private lemma dyadicAnnulus_measure_ge {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cRD : ℝ≥0} {μ : Measure X}
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ]
    (O : X) {r R : ℝ} (hr : 0 < r) {i₀ : ℕ} (hi₀_lt : (2 : ℝ) ^ i₀ * r < R)
    (hdiam : ENNReal.ofReal (4 * R) < ediam (univ : Set X)) {j : ℕ} (hj : j ≤ i₀ + 2) :
    ENNReal.ofReal (1 - (cRD : ℝ)) * μ (ball O ((2 : ℝ) ^ j * r)) ≤ μ (dyadicAnnulus O r j) := by
  rw [← show (1 : ℝ≥0∞) - (cRD : ℝ≥0∞) = ENNReal.ofReal (1 - (cRD : ℝ)) by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg cRD)]]
  cases j with
  | zero =>
    simp only [pow_zero, one_mul, dyadicAnnulus]; exact mul_le_of_le_one_left' tsub_le_self
  | succ j =>
    have hdiam_j : ENNReal.ofReal (2 * ((2 : ℝ) ^ j * r)) < ediam (univ : Set X) := by
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdiam
      have hle : (2 : ℝ) ^ (j + 1) * r ≤ (2 : ℝ) ^ (i₀ + 2) * r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hr.le
      have h4 : (2 : ℝ) ^ (i₀ + 2) * r = 4 * ((2 : ℝ) ^ i₀ * r) := by rw [pow_add]; norm_num; ring
      linarith [show 2 * ((2 : ℝ) ^ j * r) = (2 : ℝ) ^ (j + 1) * r by rw [pow_succ']; ring]
    have hann := hRD.measure_annulus_ge O (by positivity : 0 < (2 : ℝ) ^ j * r) hdiam_j
    rwa [show 2 * ((2 : ℝ) ^ j * r) = (2 : ℝ) ^ (j + 1) * r by rw [pow_succ']; ring] at hann

private lemma dyadicAnnulus_measure_pos {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cRD : ℝ≥0} {μ : Measure X}
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {r R : ℝ} (hr : 0 < r) {i₀ : ℕ} (hi₀_lt : (2 : ℝ) ^ i₀ * r < R)
    (hdiam : ENNReal.ofReal (4 * R) < ediam (univ : Set X)) {j : ℕ} (hj : j ≤ i₀ + 2) :
    0 < μ (dyadicAnnulus O r j) :=
  lt_of_lt_of_le (ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (by exact_mod_cast hRD.lt_one))).ne'
    (measure_ball_pos_of_openPos μ O (by positivity : 0 < (2 : ℝ) ^ j * r)).ne')
    (dyadicAnnulus_measure_ge hRD O hr hi₀_lt hdiam hj)

private lemma dyadicAnnulus_measure_ne_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] (O : X) (r : ℝ) (j : ℕ) :
    μ (dyadicAnnulus O r j) ≠ ∞ :=
  ne_top_of_le_ne_top measure_ball_ne_top_of_bounded
    (measure_mono (dyadicAnnulus_subset_ball O r j))

private noncomputable def lowerStepConst (s p : ℝ) (q : ℝ≥0∞) (cD cRD : ℝ≥0) : ℝ :=
  if q = ⊤ then 2 * (1 - (cRD : ℝ))⁻¹ * (3 : ℝ) ^ (s * p)
  else (2 : ℝ) ^ (1 + p / q.toReal) * (1 - (cRD : ℝ))⁻¹ *
    ((1 - (cRD : ℝ))⁻¹ * (3 : ℝ) ^ (s * q.toReal) * (cD : ℝ) ^ 4) ^ (p / q.toReal)

private lemma lowerStepConst_pos {s p : ℝ} {q : ℝ≥0∞} {cD cRD : ℝ≥0}
    (hcD : 1 ≤ cD) (hcRD : cRD < 1) : 0 < lowerStepConst s p q cD cRD := by
  have : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le hcD
  have : 0 < 1 - (cRD : ℝ) := sub_pos.mpr (by exact_mod_cast hcRD)
  dsimp [lowerStepConst]; split_ifs <;> positivity

private lemma annulus_median_step_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (hcD : 1 ≤ cD)
    (O : X) {r R : ℝ} (hr : 0 < r) {i₀ : ℕ} (hi₀_lt : (2 : ℝ) ^ i₀ * r < R)
    (hdiam : ENNReal.ofReal (4 * R) < ediam (univ : Set X))
    {s p : ℝ} (hs : 0 < s) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {u : X → ℝ} (hu : Measurable u) {i : ℕ} (hi : i ≤ i₀ + 1) :
    ENNReal.ofReal (|median μ u (dyadicAnnulus O r i) -
      median μ u (dyadicAnnulus O r (i + 1))| ^ p) ≤
      ENNReal.ofReal (lowerStepConst s p q cD cRD) *
        (ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) / μ (ball O ((2 : ℝ) ^ i * r))) *
        ∫⁻ x in dyadicAnnulus O r i, (fracInner μ s q u x) ^ p ∂μ := by
  let ρ : ℝ := (2 : ℝ) ^ i * r
  let B : ℕ → Set X := fun j ↦ ball O ((2 : ℝ) ^ j * r)
  let A : ℕ → Set X := dyadicAnnulus O r
  have hρ : 0 < ρ := by positivity
  have h1sub_pos : 0 < 1 - (cRD : ℝ) := sub_pos.mpr (by exact_mod_cast hRD.lt_one)
  have h1sub_ne0 : ENNReal.ofReal (1 - (cRD : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr h1sub_pos).ne'
  have hA_meas : ∀ j, MeasurableSet (A j) := dyadicAnnulus_measurableSet O r
  have hA_pos : ∀ j ≤ i₀ + 2, 0 < μ (A j) :=
    fun j hj ↦ dyadicAnnulus_measure_pos hRD O hr hi₀_lt hdiam hj
  have hA_fin : ∀ j, μ (A j) ≠ ∞ := dyadicAnnulus_measure_ne_top O r
  have hAi_inv : (μ (A i))⁻¹ ≤ ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) * (μ (B i))⁻¹ := by
    have hinv := ENNReal.inv_le_inv.mpr
      (dyadicAnnulus_measure_ge hRD O hr hi₀_lt hdiam (j := i) (by omega))
    rwa [ENNReal.mul_inv (Or.inl h1sub_ne0) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos h1sub_pos] at hinv
  have hAi1_inv_mul : (μ (A (i + 1)))⁻¹ * μ (B i) ≤ ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) := by
    have hBi_sub : μ (B i) ≤ μ (B (i + 1)) := measure_mono (ball_subset_ball (by
      rw [pow_succ']; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) i]))
    have hinv := ENNReal.inv_le_inv.mpr ((mul_le_mul_right hBi_sub _).trans
      (dyadicAnnulus_measure_ge hRD O hr hi₀_lt hdiam (j := i + 1) (by omega)))
    rw [ENNReal.mul_inv (Or.inl h1sub_ne0) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos h1sub_pos] at hinv
    calc (μ (A (i + 1)))⁻¹ * μ (B i)
      _ ≤ ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) * ((μ (B i))⁻¹ * μ (B i)) := by
        simpa only [mul_assoc] using mul_le_mul_left hinv (μ (B i))
      _ = ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) := by
        rw [ENNReal.inv_mul_cancel (measure_ball_pos_of_openPos μ O hρ).ne'
          measure_ball_ne_top_of_bounded, mul_one]
  have hdist : ∀ {x y : X}, x ∈ A i → y ∈ A (i + 1) →
      0 < dist x y ∧ dist x y < 3 * ρ ∧ ball x (dist x y) ⊆ B (i + 2) := fun {x y} hx hy ↦ by
    have hxO : dist x O < ρ := mem_ball.mp (dyadicAnnulus_subset_ball O r i hx)
    have hyO_lt : dist y O < 2 * ρ := by
      simpa [ρ, show (2 : ℝ) ^ (i + 1) * r = 2 * ((2 : ℝ) ^ i * r) by rw [pow_succ']; ring]
        using mem_ball.mp hy.1
    have hyO_ge : ρ ≤ dist y O := by simpa [A, dyadicAnnulus, mem_ball, ρ] using hy.2
    have hxy_lt : dist x y < 3 * ρ := by linarith [dist_triangle x O y, dist_comm O y]
    refine ⟨by linarith [dist_triangle y x O, dist_comm y x], hxy_lt, fun z hz ↦ ?_⟩
    rw [mem_ball] at hz ⊢
    have h4 : (2 : ℝ) ^ (i + 2) * r = 4 * ρ := by dsimp [ρ]; rw [pow_add]; norm_num; ring
    linarith [dist_triangle z x O]
  have hμ_ball_xy : ∀ {x y : X}, x ∈ A i → y ∈ A (i + 1) →
      μ (ball x (dist x y)) ≤ (cD : ℝ≥0∞) ^ 4 * μ (B i) := fun hx hy ↦ by
    refine (measure_mono (hdist hx hy).2.2).trans ?_
    have hpow : (2 : ℝ) ^ 2 * ρ = (2 : ℝ) ^ (i + 2) * r := by dsimp [ρ]; rw [pow_add]; ring
    simpa [hpow, B] using measure_ball_two_pow_mul_le hD 2 O hρ
  by_cases htop : q = ⊤
  · subst htop
    have hmed := median_sub_median_pow_le_top hu (hA_meas i) (hA_pos i (by omega)) (hA_fin i)
      (hA_meas (i + 1)) (hA_pos (i + 1) (by omega)) (hA_fin (i + 1)) hp
    have hess : ∀ x ∈ A i,
        (essSup ((A (i + 1)).indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ≤
          ENNReal.ofReal ((3 : ℝ) ^ (s * p) * ρ ^ (s * p)) * (fracInner μ s ⊤ u x) ^ p :=
      fun x hx ↦ by
        have hess1 : essSup ((A (i + 1)).indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ ≤
            ENNReal.ofReal ((3 * ρ) ^ s) * fracInner μ s ⊤ u x := by
          rw [fracInner_top]; refine essSup_le_of_ae_le _ ?_
          filter_upwards [ae_le_essSup (μ := μ) (f := fun y ↦ if dist x y = 0 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (|u x - u y| / dist x y ^ s))] with y hy
          by_cases hyA : y ∈ A (i + 1)
          · rw [indicator_of_mem hyA]; obtain ⟨hxy_pos, hxy_lt, _⟩ := hdist hx hyA
            calc ENNReal.ofReal |u x - u y|
              _ = ENNReal.ofReal (dist x y ^ s) *
                  ENNReal.ofReal (|u x - u y| / dist x y ^ s) := by
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hxy_pos.le s),
                  mul_div_cancel₀ _ (Real.rpow_pos_of_pos hxy_pos s).ne']
              _ ≤ _ := mul_le_mul (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow hxy_pos.le hxy_lt.le hs.le))
                (by simpa [hxy_pos.ne'] using hy) zero_le zero_le
          · rw [indicator_of_notMem hyA]; exact zero_le
        have hpow1 := ENNReal.rpow_le_rpow hess1 hp.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul (by positivity),
          Real.mul_rpow zero_le_three hρ.le] at hpow1
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at hmed
    have hint := (lintegral_mono_ae ((ae_restrict_iff' (μ := μ) (hA_meas i)).mpr
      (Eventually.of_forall hess))).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    refine (hmed.trans (mul_le_mul_right (mul_le_mul hAi_inv hint zero_le zero_le) _)).trans_eq ?_
    dsimp [lowerStepConst]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]; ring
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hmed := median_sub_median_pow_le_of_ne_top hu (hA_meas i) (hA_pos i (by omega))
      (hA_fin i) (hA_meas (i + 1)) (hA_pos (i + 1) (by omega)) (hA_fin (i + 1)) hp hqr
    have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le hcD
    let Cq : ℝ := (3 : ℝ) ^ (s * q.toReal) * (cD : ℝ) ^ 4
    let C_ball : ℝ≥0∞ := ENNReal.ofReal (Cq * ρ ^ (s * q.toReal)) * μ (B i)
    have hC_ball : C_ball ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top_of_bounded
    have hpt_xy : ∀ x ∈ A i, ∀ y ∈ A (i + 1), ENNReal.ofReal (|u x - u y| ^ q.toReal) ≤
        C_ball * fracKernel μ s q.toReal u x y := fun x hx y hy ↦ by
      obtain ⟨hxy_pos, hxy_lt, _⟩ := hdist hx hy
      let D : ℝ≥0∞ := ENNReal.ofReal (dist x y ^ (s * q.toReal)) * μ (ball x (dist x y))
      have hD_pos : D ≠ 0 := (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hxy_pos _)).ne' (measure_ball_pos_of_openPos μ x hxy_pos).ne').ne'
      have hD_le : D ≤ C_ball := by
        have hcoe : ((cD : ℝ≥0∞) ^ 4) = ENNReal.ofReal ((cD : ℝ) ^ 4) := by
          rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
        refine (mul_le_mul (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hxy_pos.le hxy_lt.le
          (mul_pos hs hqr).le)) (hμ_ball_xy hx hy) zero_le zero_le).trans_eq ?_
        rw [hcoe, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow zero_le_three hρ.le]; dsimp [C_ball, Cq]; congr 2; ring
      calc ENNReal.ofReal (|u x - u y| ^ q.toReal)
        _ = D * fracKernel μ s q.toReal u x y := by
          rw [fracKernel_of_dist_pos hqr hxy_pos, ENNReal.mul_div_cancel hD_pos
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top_of_bounded)]
        _ ≤ C_ball * fracKernel μ s q.toReal u x y := mul_le_mul_left hD_le _
    have hinner : ∀ x ∈ A i,
        (⨍⁻ y in A (i + 1), ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ) ^ (p / q.toReal) ≤
          ENNReal.ofReal (((1 - (cRD : ℝ))⁻¹ * Cq) ^ (p / q.toReal) * ρ ^ (s * p)) *
            (fracInner μ s q u x) ^ p := fun x hx ↦ by
      have hint_y : ∫⁻ y in A (i + 1), ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ ≤
          C_ball * ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ :=
        ((lintegral_mono_ae ((ae_restrict_iff' (hA_meas (i + 1))).mpr
          (Eventually.of_forall (hpt_xy x hx)))).trans_eq
          (lintegral_const_mul' _ _ hC_ball)).trans
          (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
      have havg : ⨍⁻ y in A (i + 1), ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ ≤
          ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹ * (Cq * ρ ^ (s * q.toReal))) *
            ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
        calc (μ (A (i + 1)))⁻¹ * ∫⁻ y in A (i + 1), ENNReal.ofReal (|u x - u y| ^ q.toReal) ∂μ
          _ ≤ ((μ (A (i + 1)))⁻¹ * μ (B i)) * (ENNReal.ofReal (Cq * ρ ^ (s * q.toReal)) *
              ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) :=
            (mul_le_mul_right hint_y _).trans_eq (by dsimp [C_ball]; ring)
          _ ≤ ENNReal.ofReal ((1 - (cRD : ℝ))⁻¹) * _ := mul_le_mul_left hAi1_inv_mul _
          _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1sub_pos.le)]
      have hpq : 0 ≤ p / q.toReal := (div_pos hp hqr).le
      have hpow := ENNReal.rpow_le_rpow havg hpq
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hpq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq,
        show (1 - (cRD : ℝ))⁻¹ * (Cq * ρ ^ (s * q.toReal)) =
          ((1 - (cRD : ℝ))⁻¹ * Cq) * ρ ^ (s * q.toReal) by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ.le,
        show s * q.toReal * (p / q.toReal) = s * p by field_simp [hqr.ne'],
        show (∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) ^ (p / q.toReal) =
          (fracInner μ s q u x) ^ p by
            rw [fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]] at hpow
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at hmed
    have hint_x := (lintegral_mono_ae ((ae_restrict_iff' (μ := μ) (hA_meas i)).mpr
      (Eventually.of_forall hinner))).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    refine (hmed.trans (mul_le_mul_right
      (mul_le_mul hAi_inv hint_x zero_le zero_le) _)).trans_eq ?_
    dsimp [lowerStepConst, Cq]; simp only [htop, ↓reduceIte, mul_assoc]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.div_eq_inv_mul]; ring

private lemma one_le_sum_annulus_median {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cRD : ℝ≥0} {μ : Measure X}
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (O : X) {r R : ℝ} (hr : 0 < r) {i₀ : ℕ} (hi₀_lt : (2 : ℝ) ^ i₀ * r < R)
    (hR_le : R ≤ (2 : ℝ) ^ (i₀ + 1) * r)
    (hdiam : ENNReal.ofReal (4 * R) < ediam (univ : Set X))
    {u : X → ℝ} (hu : IsCapAdmissible (ball O r) (ball O R) u) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.range (i₀ + 2),
      |median μ u (dyadicAnnulus O r i) - median μ u (dyadicAnnulus O r (i + 1))| := by
  let A : ℕ → Set X := dyadicAnnulus O r
  have hm0 : median μ u (A 0) = 1 :=
    median_eq_const (dyadicAnnulus_measure_pos hRD O hr hi₀_lt hdiam (by omega))
      (dyadicAnnulus_measure_ne_top O r 0) 1 fun x hx ↦
        hu.eq_one_of_mem (by simpa [A, dyadicAnnulus] using hx)
  have hm_end : median μ u (A (i₀ + 2)) = 0 :=
    median_eq_const (dyadicAnnulus_measure_pos hRD O hr hi₀_lt hdiam le_rfl)
      (dyadicAnnulus_measure_ne_top O r (i₀ + 2)) 0 fun y hy ↦ by
      apply hu.zero_compl; intro hyR
      exact (by simpa [A, dyadicAnnulus] using hy.2 : y ∉ ball O ((2 : ℝ) ^ (i₀ + 1) * r))
        (ball_subset_ball hR_le hyR)
  have htele := abs_sub_le_sum_abs_sub (fun i ↦ median μ u (A i)) (i₀ + 2)
  rwa [hm0, hm_end, sub_zero, abs_one] at htele

private lemma sum_annulus_energy_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞) (u : X → ℝ)
    (O : X) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫⁻ x in dyadicAnnulus O r i, (fracInner μ s q u x) ^ p ∂μ ≤
      fracEnergy μ s p q u := by
  rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ dyadicAnnulus_pairwiseDisjoint O hr hij)
    (fun i _ ↦ dyadicAnnulus_measurableSet O r i), fracEnergy_def]
  exact setLIntegral_le_lintegral _ _

end LowerBoundHelpers

section LowerBound

/-- `Lemma 3.1` (`UB capacity_ball`, `main.tex:905-920`) for `1 < p`: lower bound on the relative
fractional capacity of fat annuli `(ball O r, ball O R)` in terms of the scale integral. -/
theorem relCap_ball_ge_of_doubling_reverseDoubling_one_lt
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (_hs1 : s < 1) (hp1 : 1 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (O : X) {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      ENNReal.ofReal (c * (∫ r' in r..R,
        (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') ^ (1 - p)) ≤
        relCap μ s p q (ball O r) (ball O R) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hEmpty O⟩
  have hcD : 1 ≤ cD := one_le_cD_of_nonempty hD x₀
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  let lam : ℝ := 1 / (p - 1)
  have hlam : 0 < lam := one_div_pos.mpr hp_sub
  obtain ⟨k, hk_pos, hk_int⟩ := integral_rpow_ball_div_ge_of_doubling hD one_pos one_lt_two hlam
    (s := s) (p := p)
  let C₁ : ℝ := lowerStepConst s p q cD cRD
  have hC₁ : 0 < C₁ := lowerStepConst_pos hcD hRD.lt_one
  let C₂ : ℝ := 1 + (2 : ℝ) ^ (s * p / (p - 1)) + (2 : ℝ) ^ (2 * s * p / (p - 1))
  let M_sum : ℝ := C₂ * k⁻¹
  have hM_sum : 0 < M_sum := by positivity
  refine ⟨C₁⁻¹ * M_sum ^ (1 - p), by positivity, fun O {r R} hr hrR hdiam ↦
    le_relCap fun u hu ↦ ?_⟩
  obtain ⟨i₀, hi₀_lt, hi₀_le⟩ := exists_dyadic_cover_index hr hrR
  let B : ℕ → Set X := fun j ↦ ball O ((2 : ℝ) ^ j * r)
  let A : ℕ → Set X := dyadicAnnulus O r
  let E : ℕ → ℝ≥0∞ := fun i ↦ ∫⁻ x in A i, (fracInner μ s q u x) ^ p ∂μ
  let w : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) / μ (B i)
  let a : ℕ → ℝ := fun i ↦ (((2 : ℝ) ^ i * r) ^ (s * p) / μ.real (ball O ((2 : ℝ) ^ i * r))) ^ lam
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by
    have := measureReal_ball_pos μ O (by positivity : 0 < (2 : ℝ) ^ i * r); dsimp [a]; positivity
  have hw_eq : ∀ i, w i ^ lam = ENNReal.ofReal (a i) := fun i ↦ by
    have hμr := measureReal_ball_pos μ O (by positivity : 0 < (2 : ℝ) ^ i * r)
    have hne : μ (ball O ((2 : ℝ) ^ i * r)) ≠ ⊤ := measure_ball_ne_top_of_bounded
    dsimp [w, a, B]
    rw [← ENNReal.ofReal_toReal hne, ← measureReal_def, ← ENNReal.ofReal_div_of_pos hμr,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hlam.le]
  have hstep : ∀ i ∈ Finset.range (i₀ + 2),
      ENNReal.ofReal |median μ u (A i) - median μ u (A (i + 1))| ≤
        (w i ^ (1 / p)) * ((ENNReal.ofReal C₁ * E i) ^ (1 / p)) := fun i hi ↦ by
    have hpow := ENNReal.rpow_le_rpow (annulus_median_step_le hD hRD hcD O hr hi₀_lt hdiam hs0
      hp0 hq hu.measurable (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (one_div_nonneg.mpr hp0.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (by positivity),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hpow
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact hpow.trans_eq (by ring)
  let pconj : ℝ := p / (p - 1)
  have hconj : pconj.HolderConjugate p := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hp_sub).mpr (sub_lt_self p one_pos), by
      dsimp [pconj]; field_simp [hp0.ne', hp_sub.ne']; ring⟩
  let S_real : ℝ := ∑ i ∈ Finset.range (i₀ + 2), a i
  have hS_pos : 0 < S_real := lt_of_lt_of_le (ha_pos 0)
    (Finset.single_le_sum (fun i _ ↦ (ha_pos i).le) (Finset.mem_range.mpr (by omega)))
  have hprod_le :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C₁ * S_real ^ (p - 1)) * fracEnergy μ s p q u := by
    have h1_sum : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (i₀ + 2),
        ENNReal.ofReal |median μ u (A i) - median μ u (A (i + 1))| := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      exact ENNReal.ofReal_le_ofReal (one_le_sum_annulus_median hRD O hr hi₀_lt hi₀_le hdiam hu)
    have hholder := ENNReal.inner_le_Lp_mul_Lq (Finset.range (i₀ + 2))
      (fun i ↦ w i ^ (1 / p)) (fun i ↦ (ENNReal.ofReal C₁ * E i) ^ (1 / p)) hconj
    simp_rw [← ENNReal.rpow_mul,
      show (1 / p) * pconj = lam by dsimp [pconj, lam]; field_simp [hp0.ne', hp_sub.ne'],
      hw_eq, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hholder
    have hchain := ENNReal.rpow_le_rpow (h1_sum.trans ((Finset.sum_le_sum hstep).trans hholder))
      hp0.le
    rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      show (1 / pconj) * p = p - 1 by dsimp [pconj]; field_simp [hp0.ne', hp_sub.ne'],
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (ha_pos i).le, ← Finset.mul_sum] at hchain
    have hE_le := mul_le_mul_right
      (sum_annulus_energy_le μ s p q u O hr (i₀ + 2)) (ENNReal.ofReal C₁)
    refine (hchain.trans (mul_le_mul_right hE_le _)).trans_eq ?_
    rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_rpow_of_nonneg hS_pos.le hp_sub.le]; ring
  have ha_step : ∀ j, a (j + 1) ≤ (2 : ℝ) ^ (s * p / (p - 1)) * a j := fun j ↦ by
    have hμ_le : μ.real (ball O ((2 : ℝ) ^ j * r)) ≤
        μ.real (ball O (2 * ((2 : ℝ) ^ j * r))) := measureReal_mono
      (ball_subset_ball (by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) j]))
      measure_ball_ne_top_of_bounded
    have hbase : ((2 : ℝ) ^ (j + 1) * r) ^ (s * p) / μ.real (ball O ((2 : ℝ) ^ (j + 1) * r)) ≤
        (2 : ℝ) ^ (s * p) * (((2 : ℝ) ^ j * r) ^ (s * p) /
          μ.real (ball O ((2 : ℝ) ^ j * r))) := by
      rw [show (2 : ℝ) ^ (j + 1) * r = 2 * ((2 : ℝ) ^ j * r) by rw [pow_succ']; ring,
        Real.mul_rpow zero_le_two (by positivity), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (measureReal_ball_pos μ O (by positivity)) hμ_le) (by positivity)
    refine (Real.rpow_le_rpow (by positivity) hbase hlam.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two]
    dsimp [a]; congr 2; dsimp [lam]; ring
  let I_int : ℝ := ∫ r' in r..R, (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r'
  have hS_le_int : S_real ≤ M_sum * I_int := by
    rcases Nat.eq_zero_or_pos i₀ with rfl | hi₀_pos
    · have hS2 : S_real ≤ (1 + (2 : ℝ) ^ (s * p / (p - 1))) * a 0 := by
        dsimp [S_real]; rw [Finset.sum_range_succ, Finset.sum_range_one]; linarith [ha_step 0]
      have hk0 : k * a 0 ≤ ∫ r' in r..(2 * r),
          (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r' := by simpa [a] using hk_int O hr
      have ha0_le : a 0 ≤ k⁻¹ * I_int := by
        rw [inv_mul_eq_div, le_div_iff₀' hk_pos]
        exact hk0.trans (integral_subinterval_le O hr (by linarith) hrR hlam.le)
      have hcoeff : 1 + (2 : ℝ) ^ (s * p / (p - 1)) ≤ C₂ := by
        dsimp [C₂]; linarith [Real.rpow_nonneg zero_le_two (2 * s * p / (p - 1))]
      exact hS2.trans ((mul_le_mul hcoeff ha0_le (ha_pos 0).le (by positivity)).trans_eq
        (by dsimp [M_sum]; ring))
    · have ha_prev : a i₀ ≤ (2 : ℝ) ^ (s * p / (p - 1)) * a (i₀ - 1) := by
        have h2 := ha_step (i₀ - 1); rwa [show i₀ - 1 + 1 = i₀ by omega] at h2
      have ha_step2 : a (i₀ + 1) ≤ (2 : ℝ) ^ (2 * s * p / (p - 1)) * a (i₀ - 1) := by
        refine (ha_step i₀).trans
          ((mul_le_mul_of_nonneg_left ha_prev (by positivity)).trans_eq ?_)
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two,
          show s * p / (p - 1) + s * p / (p - 1) = 2 * s * p / (p - 1) by ring]
      have hS_bound : S_real ≤ C₂ * ∑ i ∈ Finset.range i₀, a i := by
        have ha_sum := Finset.single_le_sum (fun i _ ↦ (ha_pos i).le)
          (Finset.mem_range.mpr (by omega : i₀ - 1 < i₀))
        dsimp [S_real, C₂]; rw [Finset.sum_range_succ, Finset.sum_range_succ]
        nlinarith [ha_prev, ha_step2, ha_sum, Real.rpow_nonneg zero_le_two (s * p / (p - 1)),
          Real.rpow_nonneg zero_le_two (2 * s * p / (p - 1))]
      have hsum_int : k * ∑ i ∈ Finset.range i₀, a i ≤
          ∫ r' in r..((2 : ℝ) ^ i₀ * r), (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r' := by
        rw [Finset.mul_sum]
        have hsum_eq := intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦
          intervalIntegrable_rpow_ball_div O (by positivity : 0 < (2 : ℝ) ^ i * r)
            (by rw [pow_succ']; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) i]) hlam.le :
            ∀ i < i₀, IntervalIntegrable
              (fun r' : ℝ ↦ (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r') volume
                ((2 : ℝ) ^ i * r) ((2 : ℝ) ^ (i + 1) * r))
        simp only [pow_zero, one_mul] at hsum_eq
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hsum_eq
        have h := hk_int O (by positivity : 0 < (2 : ℝ) ^ i * r)
        rwa [one_mul, show (2 : ℝ) * ((2 : ℝ) ^ i * r) = (2 : ℝ) ^ (i + 1) * r by
          rw [pow_succ']; ring] at h
      have hsum_le_I : ∑ i ∈ Finset.range i₀, a i ≤ k⁻¹ * I_int := by
        rw [inv_mul_eq_div, le_div_iff₀' hk_pos]
        exact hsum_int.trans (integral_subinterval_le O hr
          (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)) hi₀_lt.le hlam.le)
      exact hS_bound.trans ((mul_le_mul_of_nonneg_left hsum_le_I (by positivity)).trans_eq
        (by dsimp [M_sum]; ring))
  have hpow_neg : M_sum ^ (1 - p) * I_int ^ (1 - p) ≤ S_real ^ (1 - p) := by
    have hI_pos : 0 < I_int := by
      by_contra! hI0; linarith [hS_le_int.trans (mul_nonpos_of_nonneg_of_nonpos hM_sum.le hI0)]
    rw [← Real.mul_rpow hM_sum.le hI_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hS_pos hS_le_int (sub_nonpos.mpr hp1.le)
  have hcancel : ENNReal.ofReal (C₁⁻¹ * S_real ^ (1 - p)) *
      ENNReal.ofReal (C₁ * S_real ^ (p - 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show (C₁⁻¹ * S_real ^ (1 - p)) * (C₁ * S_real ^ (p - 1)) =
        (C₁⁻¹ * C₁) * (S_real ^ (1 - p) * S_real ^ (p - 1)) by ring,
      inv_mul_cancel₀ hC₁.ne', ← Real.rpow_add hS_pos, show (1 - p) + (p - 1) = 0 by ring,
      Real.rpow_zero, mul_one, ENNReal.ofReal_one]
  have h1 := mul_le_mul_right hprod_le (ENNReal.ofReal (C₁⁻¹ * S_real ^ (1 - p)))
  rw [mul_one, ← mul_assoc, hcancel, one_mul] at h1
  refine (ENNReal.ofReal_le_ofReal ?_).trans h1
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_neg (inv_nonneg.mpr hC₁.le)

/-- `Lemma 3.1` (`UB capacity_ball`, `main.tex:905-920`) for `0 < p ≤ 1`: lower bound on the
relative fractional capacity of fat annuli `(ball O r, ball O R)` in terms of
`⨅ r' ∈ [r, R/2], μ (ball O r') / r' ^ (s * p)`. -/
theorem relCap_ball_ge_of_doubling_reverseDoubling_le_one
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (_hs1 : s < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (O : X) {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      ENNReal.ofReal c *
        (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) ≤
        relCap μ s p q (ball O r) (ball O R) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hEmpty O⟩
  have hcD : 1 ≤ cD := one_le_cD_of_nonempty hD x₀
  let C₁ : ℝ := lowerStepConst s p q cD cRD
  have hC₁ : 0 < C₁ := lowerStepConst_pos hcD hRD.lt_one
  let C₂ : ℝ := C₁ * (4 : ℝ) ^ (s * p)
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₂⁻¹, inv_pos.mpr hC₂, fun O {r R} hr hrR hdiam ↦ le_relCap fun u hu ↦ ?_⟩
  obtain ⟨i₀, hi₀_lt, hi₀_le⟩ := exists_dyadic_cover_index hr hrR
  let B : ℕ → Set X := fun j ↦ ball O ((2 : ℝ) ^ j * r)
  let A : ℕ → Set X := dyadicAnnulus O r
  let I_inf : ℝ≥0∞ :=
    ⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R), μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))
  have h1_le_p : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (i₀ + 2),
      ENNReal.ofReal (|median μ u (A i) - median μ u (A (i + 1))| ^ p) := by
    have h1_enn : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (i₀ + 2),
        ENNReal.ofReal |median μ u (A i) - median μ u (A (i + 1))| := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      exact ENNReal.ofReal_le_ofReal (one_le_sum_annulus_median hRD O hr hi₀_lt hi₀_le hdiam hu)
    refine ((by simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow h1_enn hp0.le :
      (1 : ℝ≥0∞) ≤ _).trans (ennreal_rpow_sum_le_sum_rpow _ _ hp0 hp1)).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le
  have hinf_step : ∀ i ∈ Finset.range (i₀ + 2),
      I_inf * (ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) / μ (B i)) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (s * p)) := fun i hi ↦ by
    have hi_le : i ≤ i₀ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hex_r' : ∃ r' : ℝ,
        r ≤ r' ∧ 2 * r' ≤ R ∧ r' ≤ (2 : ℝ) ^ i * r ∧ (2 : ℝ) ^ i * r ≤ 4 * r' := by
      by_cases hi_lt : i < i₀
      · refine ⟨(2 : ℝ) ^ i * r, le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two), ?_,
          le_rfl, by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i * r by positivity]⟩
        rw [show 2 * ((2 : ℝ) ^ i * r) = (2 : ℝ) ^ (i + 1) * r by rw [pow_succ']; ring]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi_lt) hr.le).trans
          hi₀_lt.le
      · rcases Nat.eq_zero_or_pos i₀ with rfl | hi₀_pos
        · exact ⟨r, le_rfl, hrR, le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two),
            mul_le_mul_of_nonneg_right
              ((pow_le_pow_right₀ one_le_two (by omega : i ≤ 1)).trans (by norm_num)) hr.le⟩
        · refine ⟨(2 : ℝ) ^ (i₀ - 1) * r, le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two),
            ?_, mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hr.le, ?_⟩
          · rw [show 2 * ((2 : ℝ) ^ (i₀ - 1) * r) = (2 : ℝ) ^ i₀ * r by
              rw [← mul_assoc, ← pow_succ']; congr 2; omega]; exact hi₀_lt.le
          · rw [show 4 * ((2 : ℝ) ^ (i₀ - 1) * r) = (2 : ℝ) ^ (i₀ + 1) * r by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← mul_assoc, ← pow_add]; congr 2; omega]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi_le) hr.le
    rcases hex_r' with ⟨r', hr'1, hr'2, hr'_le, h4r'⟩
    have hr'_pos : 0 < r' := hr.trans_le hr'1
    have hnum : ((2 : ℝ) ^ i * r) ^ (s * p) ≤ (4 : ℝ) ^ (s * p) * r' ^ (s * p) := by
      rw [← Real.mul_rpow (by norm_num) hr'_pos.le]
      exact Real.rpow_le_rpow (by positivity) h4r' (mul_pos hs0 hp0).le
    have hratio : ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) / μ (B i) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (s * p)) * (ENNReal.ofReal (r' ^ (s * p)) / μ (ball O r')) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      refine (mul_le_mul (ENNReal.inv_le_inv.mpr (measure_mono (ball_subset_ball hr'_le)))
        (ENNReal.ofReal_le_ofReal hnum) zero_le zero_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity)]; ring
    calc I_inf * (ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) / μ (B i))
      _ ≤ (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) * (ENNReal.ofReal ((4 : ℝ) ^ (s * p)) *
          (ENNReal.ofReal (r' ^ (s * p)) / μ (ball O r'))) :=
        mul_le_mul (iInf₂_le r' ⟨hr'1, hr'2⟩) hratio zero_le zero_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ (s * p)) * ((μ (ball O r') * (μ (ball O r'))⁻¹) *
          (ENNReal.ofReal (r' ^ (s * p)) * (ENNReal.ofReal (r' ^ (s * p)))⁻¹)) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ = ENNReal.ofReal ((4 : ℝ) ^ (s * p)) := by
        rw [ENNReal.mul_inv_cancel (measure_ball_pos_of_openPos μ O hr'_pos).ne'
            measure_ball_ne_top_of_bounded,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr'_pos _)).ne'
            ENNReal.ofReal_ne_top, mul_one, mul_one]
  have hI_bound : I_inf ≤ ENNReal.ofReal C₂ * fracEnergy μ s p q u := by
    calc I_inf = I_inf * 1 := (mul_one _).symm
      _ ≤ I_inf * ∑ i ∈ Finset.range (i₀ + 2),
          ENNReal.ofReal (|median μ u (A i) - median μ u (A (i + 1))| ^ p) :=
        mul_le_mul_right h1_le_p _
      _ ≤ I_inf * ∑ i ∈ Finset.range (i₀ + 2),
          ENNReal.ofReal C₁ * (ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) / μ (B i)) *
            ∫⁻ x in A i, (fracInner μ s q u x) ^ p ∂μ :=
        mul_le_mul_right (Finset.sum_le_sum fun i hi ↦ annulus_median_step_le hD hRD hcD O hr
          hi₀_lt hdiam hs0 hp0 hq hu.measurable (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) _
      _ = ∑ i ∈ Finset.range (i₀ + 2),
          ENNReal.ofReal C₁ * (I_inf * (ENNReal.ofReal (((2 : ℝ) ^ i * r) ^ (s * p)) / μ (B i))) *
            ∫⁻ x in A i, (fracInner μ s q u x) ^ p ∂μ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (i₀ + 2), ENNReal.ofReal C₁ * ENNReal.ofReal ((4 : ℝ) ^ (s * p)) *
            ∫⁻ x in A i, (fracInner μ s q u x) ^ p ∂μ :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_left (mul_le_mul_right (hinf_step i hi) _) _
      _ ≤ ENNReal.ofReal C₂ * fracEnergy μ s p q u := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_mul hC₁.le]
        exact mul_le_mul_right (sum_annulus_energy_le μ s p q u O hr (i₀ + 2)) _
  have hcancel : ENNReal.ofReal C₂⁻¹ * ENNReal.ofReal C₂ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC₂.le), inv_mul_cancel₀ hC₂.ne', ENNReal.ofReal_one]
  refine (mul_le_mul_right hI_bound (ENNReal.ofReal C₂⁻¹)).trans_eq ?_
  rw [← mul_assoc, hcancel, one_mul]

/-- Unified `Lemma 3.1` (`UB capacity_ball`, `main.tex:905-920`) covering both `1 < p` and
`0 < p ≤ 1` for all `0 < q ≤ ∞`. -/
theorem relCap_ball_ge_of_doubling_reverseDoubling
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (O : X) {r R : ℝ}, 0 < r → 2 * r ≤ R →
      ENNReal.ofReal (4 * R) < ediam (univ : Set X) →
      (1 < p → ENNReal.ofReal (c * (∫ r' in r..R,
        (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r') ^ (1 - p)) ≤
          relCap μ s p q (ball O r) (ball O R)) ∧
      (p ≤ 1 → ENNReal.ofReal c *
        (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) ≤
          relCap μ s p q (ball O r) (ball O R)) := by
  by_cases hp1 : 1 < p
  · obtain ⟨c, hc, hm⟩ := relCap_ball_ge_of_doubling_reverseDoubling_one_lt hD hRD hs0 hs1 hp1 hq
    exact ⟨c, hc, fun O _ _ hr hrR hd ↦
      ⟨fun _ ↦ hm O hr hrR hd, fun hle ↦ absurd hp1 (not_lt.mpr hle)⟩⟩
  · obtain ⟨c, hc, hm⟩ :=
      relCap_ball_ge_of_doubling_reverseDoubling_le_one hD hRD hs0 hs1 hp0 (not_lt.mp hp1) hq
    exact ⟨c, hc, fun O _ _ hr hrR hd ↦ ⟨fun hlt ↦ absurd hlt hp1, fun _ ↦ hm O hr hrR hd⟩⟩

/-- `Corollary 3.2` (`lem0_4.9.26`, `main.tex:998-1005`): single-scale lower bound for
`relCap μ s p q (ball O r) (ball O (2 * r))` when `0 < 2 * r < 1 / 4 * diam X`. -/
theorem relCap_ball_two_mul_ge
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (O : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal (8 * r) < ediam (univ : Set X) →
      ENNReal.ofReal c * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
        relCap μ s p q (ball O r) (ball O (2 * r)) := by
  by_cases hp1 : 1 < p
  · obtain ⟨c₁, hc₁, hlow⟩ :=
      relCap_ball_ge_of_doubling_reverseDoubling_one_lt hD hRD hs0 hs1 hp1 hq
    have hlam : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp1)
    obtain ⟨K, hK, hK_le⟩ := integral_rpow_ball_div_le_of_doubling hD one_pos one_lt_two hlam
      (s := s) (p := p)
    obtain ⟨k, hk_pos, hk_ge⟩ := integral_rpow_ball_div_ge_of_doubling hD one_pos one_lt_two hlam
      (s := s) (p := p)
    refine ⟨c₁ * K ^ (1 - p), mul_pos hc₁ (Real.rpow_pos_of_pos hK _), fun O {r} hr hdiam ↦ ?_⟩
    have hcap := hlow O hr (le_refl (2 * r)) (by rwa [show 4 * (2 * r) = 8 * r by ring])
    have hμ_pos : 0 < μ.real (ball O r) := measureReal_ball_pos μ O hr
    let I : ℝ := ∫ r' in r..(2 * r), (r' ^ (s * p) / μ.real (ball O r')) ^ (1 / (p - 1)) / r'
    have hk' := hk_ge O hr; rw [one_mul] at hk'
    have hK' := hK_le O hr; rw [one_mul] at hK'
    have hI_pow := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) hk') hK'
      (sub_nonpos.mpr hp1.le)
    have hlhs_eq : (K * (r ^ (s * p) / μ.real (ball O r)) ^ (1 / (p - 1))) ^ (1 - p) =
        K ^ (1 - p) * (μ.real (ball O r) / r ^ (s * p)) := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul (by positivity),
        show (1 / (p - 1)) * (1 - p) = -1 by field_simp [(sub_pos.mpr hp1).ne']; ring,
        Real.rpow_neg (by positivity), Real.rpow_one, inv_div]
    have hμ_eq : μ (ball O r) = ENNReal.ofReal (μ.real (ball O r)) := by
      rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_ne_top_of_bounded]
    refine le_trans ?_ hcap
    rw [hμ_eq, ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr _),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlhs_eq ▸ hI_pow) hc₁.le)
  · obtain ⟨c₂, hc₂, hlow⟩ :=
      relCap_ball_ge_of_doubling_reverseDoubling_le_one hD hRD hs0 hs1 hp0 (not_lt.mp hp1) hq
    refine ⟨c₂, hc₂, fun O {r} hr hdiam ↦ ?_⟩
    have hcap := hlow O hr (le_refl (2 * r)) (by rwa [show 4 * (2 * r) = 8 * r by ring])
    have hiInf : (⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ 2 * r),
        μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) =
        μ (ball O r) / ENNReal.ofReal (r ^ (s * p)) :=
      le_antisymm (iInf₂_le r ⟨le_rfl, le_rfl⟩)
        (le_iInf₂ fun r' ⟨h1, h2⟩ ↦ by rw [show r' = r by linarith])
    rwa [hiInf] at hcap

end LowerBound

section CounterexampleIcc

/-- `Remark` (`main.tex:991-993`): the diameter restriction `4 * R < diam X` cannot be removed;
on `X = Icc (-R) R` equipped with restricted Lebesgue measure, `(ball 0 R).indicator 1` is
admissible for `(ball 0 r, ball 0 R)` and has zero energy, so
`relCap μ s p q (ball 0 r) (ball 0 R) = 0`. -/
theorem relCap_Icc_eq_zero (s : ℝ) {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    relCap ((volume : Measure ℝ).comap Subtype.val) s p q
      (ball (⟨0, neg_nonpos.mpr (hr.trans hrR).le, (hr.trans hrR).le⟩ : Icc (-R) R) r)
      (ball (⟨0, neg_nonpos.mpr (hr.trans hrR).le, (hr.trans hrR).le⟩ : Icc (-R) R) R) = 0 := by
  let X := Icc (-R) R
  let O : X := ⟨0, neg_nonpos.mpr (hr.trans hrR).le, (hr.trans hrR).le⟩
  let μ : Measure X := (volume : Measure ℝ).comap Subtype.val
  let u : X → ℝ := (ball O R).indicator (fun _ ↦ (1 : ℝ))
  have hball_eq : ball O R = Subtype.val ⁻¹' Ioo (-R) R := by
    ext x; simp only [mem_ball, Subtype.dist_eq, Real.dist_eq, O, sub_zero, mem_preimage, mem_Ioo,
      abs_lt]
  have hball_meas : MeasurableSet (ball O R) :=
    hball_eq ▸ measurableSet_Ioo.preimage measurable_subtype_coe
  have hu_adm : IsCapAdmissible (ball O r) (ball O R) u := by
    rw [isCapAdmissible_iff]
    refine ⟨measurable_const.indicator hball_meas,
      ⟨ball O R, isOpen_ball, ball_subset_ball hrR.le, fun x hx ↦ indicator_of_mem hx _⟩,
      fun x hx ↦ by simp [u, indicator_of_mem hx], fun x hx ↦ indicator_of_notMem hx _⟩
  have hcompl_zero : μ (ball O R)ᶜ = 0 := by
    have hsub : Subtype.val '' (ball O R)ᶜ ⊆ ({-R, R} : Set ℝ) := by
      rintro t ⟨x, hx, rfl⟩
      have hnot : ¬ (-R < x.1 ∧ x.1 < R) := by
        simpa only [mem_compl_iff, hball_eq, mem_preimage, mem_Ioo] using hx
      simp only [mem_insert_iff, mem_singleton_iff]; by_contra! hne
      exact hnot ⟨lt_of_le_of_ne x.2.1 (Ne.symm hne.1), lt_of_le_of_ne x.2.2 hne.2⟩
    refine le_zero_iff.mp ((Measure.comap_apply_le _ _ hball_meas.compl.nullMeasurableSet).trans
      ((measure_mono hsub).trans ?_))
    rw [← Set.singleton_union]; exact (measure_union_le _ _).trans (by simp)
  have hae_ball : ∀ᵐ y ∂μ, y ∈ ball O R := ae_iff.mpr hcompl_zero
  have hinner_zero : ∀ x ∈ ball O R, fracInner μ s q u x = 0 := fun x hx ↦ by
    have hux : u x = 1 := indicator_of_mem hx _
    by_cases htop : q = ⊤
    · subst htop; rw [fracInner_top]; refine le_zero_iff.mp (essSup_le_of_ae_le 0 ?_)
      filter_upwards [hae_ball] with y hy
      have huy : u y = 1 := indicator_of_mem hy _; split_ifs <;> simp [hux, huy]
    · rw [fracInner_of_ne_top _ _ htop, lintegral_congr_ae (g := fun _ ↦ 0) (by
        filter_upwards [hae_ball] with y hy
        have huy : u y = 1 := indicator_of_mem hy _; simp [fracKernel_def, hux, huy]),
        lintegral_zero]
      exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq.ne' htop))
  refine le_zero_iff.mp ((relCap_le_of_isCapAdmissible hu_adm).trans_eq ?_)
  rw [fracEnergy_def, lintegral_congr_ae (g := fun _ ↦ 0) (by
    filter_upwards [hae_ball] with x hx; rw [hinner_zero x hx, ENNReal.zero_rpow_of_pos hp]),
    lintegral_zero]

end CounterexampleIcc

end Papers.arxiv_2610_24752

end
