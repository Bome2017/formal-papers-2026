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
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.MeanInequalities

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Analytic Preliminaries: Subadditivity, Minkowski, Medians, and Scale Integrals

This module formalizes Section 2.1–2.3 of `arxiv-2610.24752` under standard Lean axioms:
* The `p ≤ 1` subadditivity inequality (`main.tex:601-604`) for finite and countable sums in
  `ℝ≥0∞`, together with finite-sum and `lintegral` Minkowski inequalities for `p ≥ 1`.
* Properties (i)–(iii) of medians `Lemma 2.2` (`median prps`, `main.tex:584-599`), with the
  repaired statement in part (iii) dropping the extraneous kernel denominator.
* The scale-invariant dyadic integral equivalence `Lemma 2.3` (`Lemma 8.1`, `main.tex:606-621`),
  re-exported from `PaperLib.Analysis.MetricMeasure.ReverseDoubling`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

/-! ### 1. Power Inequalities for `p ≤ 1` and Minkowski for `p ≥ 1` -/

section PowerInequalities

/-- Subadditivity of `x ↦ x ^ p` for `0 < p ≤ 1` on `ℝ≥0∞` (`(a + b) ^ p ≤ a ^ p + b ^ p`). -/
theorem ennreal_rpow_add_le_add_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_ne (a + b) 0 with hab | hab
  · simp only [add_eq_zero] at hab
    simp [hab.1, hab.2, ENNReal.zero_rpow_of_pos hp0]
  rcases eq_or_ne (a + b) ⊤ with htop | hntop
  · rw [htop, ENNReal.top_rpow_of_pos hp0]
    rcases ENNReal.add_eq_top.mp htop with ha | hb
    · simp [ha, ENNReal.top_rpow_of_pos hp0]
    · simp [hb, ENNReal.top_rpow_of_pos hp0]
  have h1 : a ≤ a + b := le_self_add
  have h2 : b ≤ a + b := le_add_self
  have hpow1 : a ^ (1 - p) ≤ (a + b) ^ (1 - p) := ENNReal.rpow_le_rpow h1 (sub_nonneg.mpr hp1)
  have hpow2 : b ^ (1 - p) ≤ (a + b) ^ (1 - p) := ENNReal.rpow_le_rpow h2 (sub_nonneg.mpr hp1)
  have hmul1 : a ≤ a ^ p * (a + b) ^ (1 - p) := by
    calc a = a ^ (1 : ℝ) := (ENNReal.rpow_one a).symm
      _ = a ^ (p + (1 - p)) := by congr 1; ring
      _ = a ^ p * a ^ (1 - p) := ENNReal.rpow_add_of_nonneg p (1 - p) hp0.le (sub_nonneg.mpr hp1)
      _ ≤ a ^ p * (a + b) ^ (1 - p) := mul_le_mul_right hpow1 _
  have hmul2 : b ≤ b ^ p * (a + b) ^ (1 - p) := by
    calc b = b ^ (1 : ℝ) := (ENNReal.rpow_one b).symm
      _ = b ^ (p + (1 - p)) := by congr 1; ring
      _ = b ^ p * b ^ (1 - p) := ENNReal.rpow_add_of_nonneg p (1 - p) hp0.le (sub_nonneg.mpr hp1)
      _ ≤ b ^ p * (a + b) ^ (1 - p) := mul_le_mul_right hpow2 _
  have hsum : a + b ≤ (a ^ p + b ^ p) * (a + b) ^ (1 - p) := by
    rw [add_mul]
    exact add_le_add hmul1 hmul2
  have hsplit : (a + b) ^ p * (a + b) ^ (1 - p) = a + b := by
    rw [← ENNReal.rpow_add_of_nonneg p (1 - p) hp0.le (sub_nonneg.mpr hp1), add_sub_cancel,
      ENNReal.rpow_one]
  conv_lhs at hsum => rw [← hsplit]
  have hp_pos : 0 < (a + b) ^ (1 - p) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with h0 | hpos
    · rw [← h0, ENNReal.rpow_zero]; exact zero_lt_one
    · exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr hab) hntop
  have hp_ne : (a + b) ^ (1 - p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) hntop
  exact (ENNReal.mul_le_mul_iff_left hp_pos.ne' hp_ne).mp hsum

/-- Finite-sum `p ≤ 1` subadditivity (`\eqref{ineq-p<1}`, `main.tex:602`):
`(∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p` for `0 < p ≤ 1` in `ℝ≥0∞`. -/
theorem ennreal_rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (ennreal_rpow_add_le_add_rpow hp0 hp1 _ _).trans (add_le_add le_rfl ih)

/-- Finite-sum `p ≤ 1` inequality (`\eqref{ineq-p<1}`, `main.tex:603`):
`∑ i ∈ s, a i ≤ (∑ i ∈ s, a i ^ p) ^ (1 / p)` for `0 < p ≤ 1` in `ℝ≥0∞`. -/
theorem ennreal_sum_le_rpow_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : ∑ i ∈ s, a i ≤ (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  calc ∑ i ∈ s, a i
    _ = ((∑ i ∈ s, a i) ^ p) ^ (1 / p) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑ i ∈ s, a i ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (ennreal_rpow_sum_le_sum_rpow s a hp0 hp1) (one_div_nonneg.mpr hp0.le)

/-- Countable-sum `p ≤ 1` subadditivity in `ℝ≥0∞`:
`(∑' i, a i) ^ p ≤ ∑' i, a i ^ p` for `0 < p ≤ 1`. -/
theorem ennreal_rpow_tsum_le_tsum_rpow {ι : Type*} (a : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) : (∑' i, a i) ^ p ≤ ∑' i, a i ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp0]
  refine iSup_le fun s ↦ (ennreal_rpow_sum_le_sum_rpow s a hp0 hp1).trans (sum_le_tsum s)

/-- Countable-sum `p ≤ 1` inequality (`\eqref{ineq-p<1}`, `main.tex:603`):
`∑' i, a i ≤ (∑' i, a i ^ p) ^ (1 / p)` for `0 < p ≤ 1` in `ℝ≥0∞`. -/
theorem ennreal_tsum_le_rpow_tsum_rpow {ι : Type*} (a : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) : ∑' i, a i ≤ (∑' i, a i ^ p) ^ (1 / p) := by
  calc ∑' i, a i
    _ = ((∑' i, a i) ^ p) ^ (1 / p) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑' i, a i ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (ennreal_rpow_tsum_le_tsum_rpow a hp0 hp1) (one_div_nonneg.mpr hp0.le)

/-- Superadditivity of `x ↦ x ^ p` for `1 ≤ p` on `ℝ≥0∞`:
`∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p`. -/
theorem ennreal_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {p : ℝ}
    (hp : 1 ≤ p) : ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have hle : (∑ i ∈ s, a i ^ p) ^ (1 / p) ≤ ∑ i ∈ s, (a i ^ p) ^ (1 / p) :=
    ennreal_rpow_sum_le_sum_rpow s (fun i ↦ a i ^ p) h1p (div_le_one_of_le₀ hp hp0.le)
  have hsimp : ∑ i ∈ s, (a i ^ p) ^ (1 / p) = ∑ i ∈ s, a i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  rw [hsimp] at hle
  calc ∑ i ∈ s, a i ^ p
    _ = ((∑ i ∈ s, a i ^ p) ^ (1 / p)) ^ p := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑ i ∈ s, a i) ^ p := ENNReal.rpow_le_rpow hle hp0.le

/-- Minkowski inequality for iterated finite sums in `ℝ≥0∞` (`1 ≤ q`). -/
theorem ennreal_minkowski_finset_sum {ι κ : Type*} (t : Finset ι) (s : Finset κ)
    (f : ι → κ → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑ j ∈ t, (∑ k ∈ s, f j k) ^ q) ^ (1 / q) ≤ ∑ k ∈ s, (∑ j ∈ t, f j k ^ q) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  induction s using Finset.induction_on with
  | empty => simp [hq0]
  | @insert k₀ s hk₀ ih =>
    simp_rw [Finset.sum_insert hk₀]
    calc (∑ j ∈ t, (f j k₀ + ∑ k ∈ s, f j k) ^ q) ^ (1 / q)
      _ ≤ (∑ j ∈ t, f j k₀ ^ q) ^ (1 / q) +
          (∑ j ∈ t, (∑ k ∈ s, f j k) ^ q) ^ (1 / q) :=
        ENNReal.Lp_add_le t (fun j ↦ f j k₀) (fun j ↦ ∑ k ∈ s, f j k) hq
      _ ≤ (∑ j ∈ t, f j k₀ ^ q) ^ (1 / q) + ∑ k ∈ s, (∑ j ∈ t, f j k ^ q) ^ (1 / q) :=
        add_le_add le_rfl ih

/-- Minkowski inequality for a finite sum of `lintegral`s in `ℝ≥0∞` (`1 ≤ q`). -/
theorem ennreal_lintegral_Lp_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, (∑ i ∈ s, f i x) ^ q ∂μ) ^ (1 / q) ≤ ∑ i ∈ s, (∫⁻ x, f i x ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  induction s using Finset.induction_on with
  | empty => simp [hq0]
  | @insert i₀ s hi₀ ih =>
    have hsum_meas : Measurable (fun x ↦ ∑ i ∈ s, f i x) :=
      Finset.measurable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h_eq : (fun x ↦ (∑ i ∈ insert i₀ s, f i x) ^ q) =
        fun x ↦ (f i₀ + fun x ↦ ∑ i ∈ s, f i x) x ^ q := by
      ext x; simp [Finset.sum_insert hi₀]
    rw [h_eq]
    have hadd := ENNReal.lintegral_Lp_add_le (μ := μ)
      (hf i₀ (Finset.mem_insert_self i₀ s)).aemeasurable hsum_meas.aemeasurable hq
    rw [Finset.sum_insert hi₀]
    exact hadd.trans (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

end PowerInequalities

/-! ### 2. Properties of Medians (`Lemma 2.2`, `median prps`, `main.tex:584-599`) -/

section Medians

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma bddBelow_median_set {u : X → ℝ} {E : Set X} (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) :
    BddBelow {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2} := by
  by_contra hnbdd
  rw [not_bddBelow_iff] at hnbdd
  have hcov : E = ⋃ n : ℕ, (E ∩ {x | ((-n : ℤ) : ℝ) < u x}) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hxE ↦ ?_, fun ⟨_, hxE, _⟩ ↦ hxE⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-u x)
    exact ⟨n, hxE, by push_cast; linarith⟩
  have hmono : Monotone (fun n : ℕ ↦ E ∩ {x | ((-n : ℤ) : ℝ) < u x}) := by
    intro a b hab
    refine inter_subset_inter_right E fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hle : ((-b : ℤ) : ℝ) ≤ ((-a : ℤ) : ℝ) := by
      push_cast; exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hab)
    exact lt_of_le_of_lt hle hx
  have htend : Tendsto (fun n : ℕ ↦ μ (E ∩ {x | ((-n : ℤ) : ℝ) < u x})) atTop (𝓝 (μ E)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [← hcov] at ht
  have hhalf_lt : μ E / 2 < μ E := ENNReal.half_lt_self hE_pos.ne' hE_fin
  obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hhalf_lt)).exists_forall_of_atTop
  obtain ⟨M, hM_mem, hM_lt⟩ := hnbdd ((-N : ℤ) : ℝ)
  have hsub : E ∩ {x | ((-N : ℤ) : ℝ) < u x} ⊆ E ∩ {x | M < u x} :=
    inter_subset_inter_right E fun x hx ↦ lt_trans hM_lt hx
  have hge := (hN N le_rfl).le.trans (measure_mono hsub)
  exact (not_lt_of_ge hge) hM_mem

private lemma nonempty_median_set {u : X → ℝ} {E : Set X} (hu : Measurable u)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) :
    {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2}.Nonempty := by
  have hinter : (⋂ n : ℕ, E ∩ {x | (n : ℝ) < u x}) = ∅ := by
    ext x
    simp only [mem_iInter, mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_forall, not_and, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge (u x)
    exact ⟨n, fun _ ↦ hn⟩
  have hanti : Antitone (fun n : ℕ ↦ E ∩ {x | (n : ℝ) < u x}) := by
    intro a b hab
    refine inter_subset_inter_right E fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_le_of_lt (Nat.cast_le.mpr hab) hx
  have hmeas : ∀ n : ℕ, NullMeasurableSet (E ∩ {x | (n : ℝ) < u x}) μ := fun n ↦
    (hE.inter (measurableSet_lt measurable_const hu)).nullMeasurableSet
  have htend : Tendsto (fun n : ℕ ↦ μ (E ∩ {x | (n : ℝ) < u x})) atTop (𝓝 0) := by
    have h0 : μ (⋂ n : ℕ, E ∩ {x | (n : ℝ) < u x}) = 0 := by rw [hinter, measure_empty]
    rw [← h0]
    exact tendsto_measure_iInter_atTop hmeas hanti
      ⟨0, ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)⟩
  have hhalf_pos : 0 < μ E / 2 := ENNReal.div_pos hE_pos.ne' ENNReal.ofNat_ne_top
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hhalf_pos)).exists
  exact ⟨(N : ℝ), hN⟩

/-- Lower half-measure property of the median: `μ E / 2 ≤ μ (E ∩ {x | median μ u E ≤ u x})`. -/
theorem measure_ge_median_ge_half {u : X → ℝ} {E : Set X} (hu : Measurable u)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) :
    μ E / 2 ≤ μ (E ∩ {x | median μ u E ≤ u x}) := by
  let m : ℝ := median μ u E
  let T : ℕ → Set X := fun k ↦ E ∩ {x | m - 1 / ((k : ℝ) + 1) < u x}
  have hinter : E ∩ {x | m ≤ u x} = ⋂ k : ℕ, T k := by
    ext x
    simp only [T, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxE, hxm⟩ k ↦ ⟨hxE, ?_⟩, fun hx ↦ ⟨(hx 0).1, ?_⟩⟩
    · have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [(hx k).2]
  have hanti : Antitone T := by
    intro a b hab
    refine inter_subset_inter_right E fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hle : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
    linarith
  have hmeas : ∀ k : ℕ, NullMeasurableSet (T k) μ := fun k ↦
    (hE.inter (measurableSet_lt measurable_const hu)).nullMeasurableSet
  have htend : Tendsto (fun k : ℕ ↦ μ (T k)) atTop (𝓝 (μ (E ∩ {x | m ≤ u x}))) := by
    rw [hinter]
    exact tendsto_measure_iInter_atTop hmeas hanti
      ⟨0, ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)⟩
  refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  have hlt : m - 1 / ((k : ℝ) + 1) < m := by
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  by_contra! hmem
  have hle : m ≤ m - 1 / ((k : ℝ) + 1) := by
    change median μ u E ≤ m - 1 / ((k : ℝ) + 1)
    rw [median_def]
    exact csInf_le (bddBelow_median_set hE_pos hE_fin) hmem
  linarith

/-- Upper half-measure property of the median: `μ E / 2 ≤ μ (E ∩ {x | u x ≤ median μ u E})`. -/
theorem measure_le_median_ge_half {u : X → ℝ} {E : Set X} (hu : Measurable u)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) :
    μ E / 2 ≤ μ (E ∩ {x | u x ≤ median μ u E}) := by
  let m : ℝ := median μ u E
  let T : ℕ → Set X := fun k ↦ E ∩ {x | u x ≤ m + 1 / ((k : ℝ) + 1)}
  have hinter : E ∩ {x | u x ≤ m} = ⋂ k : ℕ, T k := by
    ext x
    simp only [T, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxE, hxm⟩ k ↦ ⟨hxE, ?_⟩, fun hx ↦ ⟨(hx 0).1, ?_⟩⟩
    · have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [(hx k).2]
  have hanti : Antitone T := by
    intro a b hab
    refine inter_subset_inter_right E fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hle : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
    linarith
  have hmeas : ∀ k : ℕ, NullMeasurableSet (T k) μ := fun k ↦
    (hE.inter (measurableSet_le hu measurable_const)).nullMeasurableSet
  have htend : Tendsto (fun k : ℕ ↦ μ (T k)) atTop (𝓝 (μ (E ∩ {x | u x ≤ m}))) := by
    rw [hinter]
    exact tendsto_measure_iInter_atTop hmeas hanti
      ⟨0, ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)⟩
  refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hm_def : m = sInf {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2} := median_def μ u E
  obtain ⟨M, hM_mem, hM_lt⟩ := exists_lt_of_csInf_lt
    (nonempty_median_set hu hE hE_pos hE_fin)
    (by simpa only [← hm_def] using (by linarith : m < m + 1 / ((k : ℝ) + 1)))
  have hgt_lt : μ (E ∩ {x | m + 1 / ((k : ℝ) + 1) < u x}) < μ E / 2 :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right E fun x hx ↦ lt_trans hM_lt hx)) hM_mem
  have hdiff : E ∩ {x | u x ≤ m + 1 / ((k : ℝ) + 1)} =
      E \ (E ∩ {x | m + 1 / ((k : ℝ) + 1) < u x}) := by
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
    tauto
  dsimp only [T]
  rw [hdiff, measure_sdiff inter_subset_left
    (hE.inter (measurableSet_lt measurable_const hu)).nullMeasurableSet
    (ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left))]
  have hsum : μ E / 2 + μ E / 2 = μ E := ENNReal.add_halves (μ E)
  calc μ E / 2 = μ E - μ E / 2 := (ENNReal.sub_eq_of_eq_add' hE_fin hsum.symm).symm
    _ ≤ μ E - μ (E ∩ {x | m + 1 / ((k : ℝ) + 1) < u x}) := tsub_le_tsub_left hgt_lt.le _

/-- `Lemma 2.2(i)` (`median prps`, `main.tex:589`): if `u ≤ v` `μ`-almost everywhere on `E`, then
`median μ u E ≤ median μ v E`. -/
theorem median_mono_ae {u v : X → ℝ} {E : Set X} (hv : Measurable v)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞)
    (huv : ∀ᵐ x ∂(μ.restrict E), u x ≤ v x) :
    median μ u E ≤ median μ v E := by
  have hnull : μ (E ∩ {x | v x < u x}) = 0 := by
    have hae : ∀ᵐ x ∂(μ.restrict E), ¬ (v x < u x) := huv.mono fun x hx ↦ not_lt.mpr hx
    rw [ae_restrict_iff' hE] at hae
    have hae' : ∀ᵐ x ∂μ, x ∉ E ∩ {y | v y < u y} := by
      filter_upwards [hae] with x hx ⟨hxE, hlt⟩
      exact hx hxE hlt
    simpa only [Set.ofPred_mem_eq, not_not] using ae_iff.mp hae'
  rw [median_def, median_def]
  refine csInf_le_csInf (bddBelow_median_set hE_pos hE_fin)
    (nonempty_median_set hv hE hE_pos hE_fin) fun M hM ↦ ?_
  have hsub : E ∩ {x | M < u x} ⊆ (E ∩ {x | M < v x}) ∪ (E ∩ {x | v x < u x}) := by
    intro x ⟨hxE, hxu⟩
    by_cases hxv : M < v x
    · exact Or.inl ⟨hxE, hxv⟩
    · exact Or.inr ⟨hxE, lt_of_le_of_lt (not_lt.mp hxv) hxu⟩
  calc μ (E ∩ {x | M < u x})
    _ ≤ μ ((E ∩ {x | M < v x}) ∪ (E ∩ {x | v x < u x})) := measure_mono hsub
    _ ≤ μ (E ∩ {x | M < v x}) + μ (E ∩ {x | v x < u x}) := measure_union_le _ _
    _ = μ (E ∩ {x | M < v x}) := by rw [hnull, add_zero]
    _ < μ E / 2 := hM

/-- Nonnegativity of `median μ (fun x ↦ |u x|) E`. -/
theorem median_abs_nonneg (u : X → ℝ) {E : Set X} (hu : Measurable u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) :
    0 ≤ median μ (fun x ↦ |u x|) E := by
  rw [median_def]
  refine le_csInf (nonempty_median_set (continuous_abs.measurable.comp hu) hE hE_pos hE_fin)
    fun M hM ↦ ?_
  by_contra! hM0
  have heq : E ∩ {x | M < |u x|} = E := by
    ext x
    simp only [mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    exact hM0.trans_le (abs_nonneg _)
  change μ (E ∩ {x | M < |u x|}) < μ E / 2 at hM
  rw [heq] at hM
  exact (not_lt_of_ge (ENNReal.half_lt_self hE_pos.ne' hE_fin).le) hM

/-- `Lemma 2.2(ii)` (`median prps`, `main.tex:590-593`): for every `p > 0`,
`(median μ |u| E) ^ p ≤ 2 * ⨍⁻ x in E, |u x| ^ p ∂μ` (in `ℝ≥0∞`). -/
theorem median_abs_rpow_le {u : X → ℝ} {E : Set X} (hu : Measurable u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (median μ (fun x ↦ |u x|) E ^ p) ≤
      2 * ⨍⁻ x in E, ENNReal.ofReal (|u x| ^ p) ∂μ := by
  set m := median μ (fun x ↦ |u x|) E
  have hm0 : 0 ≤ m := median_abs_nonneg u hu hE hE_pos hE_fin
  have huabs : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu
  let Eplus := E ∩ {x | m ≤ |u x|}
  have hEplus_sub : Eplus ⊆ E := inter_subset_left
  have hEplus_half : μ E / 2 ≤ μ Eplus := measure_ge_median_ge_half huabs hE hE_pos hE_fin
  have hmeas_g : Measurable (fun x ↦ ENNReal.ofReal (|u x| ^ p)) :=
    (huabs.pow_const p).ennreal_ofReal
  have hint : ENNReal.ofReal (m ^ p) * μ Eplus ≤ ∫⁻ x in E, ENNReal.ofReal (|u x| ^ p) ∂μ := by
    calc ENNReal.ofReal (m ^ p) * μ Eplus
      _ = ∫⁻ _ in Eplus, ENNReal.ofReal (m ^ p) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in Eplus, ENNReal.ofReal (|u x| ^ p) ∂μ := by
        refine setLIntegral_mono_ae hmeas_g.aemeasurable (Eventually.of_forall fun x hx ↦ ?_)
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hm0 hx.2 hp.le)
      _ ≤ ∫⁻ x in E, ENNReal.ofReal (|u x| ^ p) ∂μ := lintegral_mono_set hEplus_sub
  rw [setLAverage_eq]
  calc ENNReal.ofReal (m ^ p)
    _ = 2 * ((μ E)⁻¹ * (ENNReal.ofReal (m ^ p) * (μ E / 2))) := by
      rw [ENNReal.div_eq_inv_mul]
      calc ENNReal.ofReal (m ^ p)
        _ = ENNReal.ofReal (m ^ p) * ((μ E)⁻¹ * μ E) := by
          rw [ENNReal.inv_mul_cancel hE_pos.ne' hE_fin, mul_one]
        _ = (2 * 2⁻¹) * (ENNReal.ofReal (m ^ p) * ((μ E)⁻¹ * μ E)) := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ = 2 * ((μ E)⁻¹ * (ENNReal.ofReal (m ^ p) * (2⁻¹ * μ E))) := by ring
    _ ≤ 2 * ((μ E)⁻¹ * (ENNReal.ofReal (m ^ p) * μ Eplus)) :=
      mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hEplus_half _) _) _
    _ ≤ 2 * ((μ E)⁻¹ * ∫⁻ x in E, ENNReal.ofReal (|u x| ^ p) ∂μ) :=
      mul_le_mul_right (mul_le_mul_right hint _) _
    _ = 2 * ((∫⁻ x in E, ENNReal.ofReal (|u x| ^ p) ∂μ) / μ E) := by
      rw [ENNReal.div_eq_inv_mul]

/-- `Lemma 2.2(iii)` (`median prps`, `main.tex:594-598`, repaired per Erratum 1 by dropping
the extraneous denominator factor): for every `p > 0` and `0 < q < ∞`,
`|m_u(E) - m_u(F)|^p ≤ 2^(1 + p/q) * ⨍⁻ x in E, (⨍⁻ y in F, |u x - u y|^q dμ(y))^(p/q) dμ(x)`. -/
theorem median_sub_median_pow_le_of_ne_top {u : X → ℝ} {E F : Set X} (hu : Measurable u)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞)
    (hF : MeasurableSet F) (hF_pos : 0 < μ F) (hF_fin : μ F ≠ ∞)
    {p : ℝ} (hp : 0 < p) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (|median μ u E - median μ u F| ^ p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + p / q)) *
        ⨍⁻ x in E, (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ := by
  let mE := median μ u E
  let mF := median μ u F
  have hex : ∃ (E' F' : Set X), E' ⊆ E ∧ F' ⊆ F ∧ MeasurableSet E' ∧ MeasurableSet F' ∧
      μ E / 2 ≤ μ E' ∧ μ F / 2 ≤ μ F' ∧ ∀ x ∈ E', ∀ y ∈ F', |mE - mF| ≤ |u x - u y| := by
    by_cases hle : mF ≤ mE
    · refine ⟨E ∩ {x | mE ≤ u x}, F ∩ {y | u y ≤ mF}, inter_subset_left, inter_subset_left,
        hE.inter (measurableSet_le measurable_const hu),
        hF.inter (measurableSet_le hu measurable_const),
        measure_ge_median_ge_half hu hE hE_pos hE_fin,
        measure_le_median_ge_half hu hF hF_pos hF_fin, fun x hx y hy ↦ ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (sub_le_sub hx.2 hy.2).trans (le_abs_self _)
    · have hlt : mE < mF := lt_of_not_ge hle
      refine ⟨E ∩ {x | u x ≤ mE}, F ∩ {y | mF ≤ u y}, inter_subset_left, inter_subset_left,
        hE.inter (measurableSet_le hu measurable_const),
        hF.inter (measurableSet_le measurable_const hu),
        measure_le_median_ge_half hu hE hE_pos hE_fin,
        measure_ge_median_ge_half hu hF hF_pos hF_fin, fun x hx y hy ↦ ?_⟩
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, abs_sub_comm]
      exact (sub_le_sub hy.2 hx.2).trans (le_abs_self _)
  rcases hex with ⟨E', F', hE'sub, hF'sub, _, _, hE'half, hF'half, hdiff⟩
  have hinner : ∀ x ∈ E', ENNReal.ofReal ((2 : ℝ)⁻¹ * |mE - mF| ^ q) ≤
      ⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ := fun x hx ↦ by
    have hmeas_y : Measurable (fun y ↦ ENNReal.ofReal (|u x - u y| ^ q)) :=
      ((continuous_abs.measurable.comp (measurable_const.sub hu)).pow_const q).ennreal_ofReal
    have hlow : ENNReal.ofReal (|mE - mF| ^ q) * μ F' ≤
        ∫⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ := by
      calc ENNReal.ofReal (|mE - mF| ^ q) * μ F'
        _ = ∫⁻ _ in F', ENNReal.ofReal (|mE - mF| ^ q) ∂μ := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ y in F', ENNReal.ofReal (|u x - u y| ^ q) ∂μ :=
          setLIntegral_mono_ae hmeas_y.aemeasurable (Eventually.of_forall fun y hy ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hdiff x hx y hy) hq.le))
        _ ≤ ∫⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ := lintegral_mono_set hF'sub
    rw [setLAverage_eq]
    calc ENNReal.ofReal ((2 : ℝ)⁻¹ * |mE - mF| ^ q)
      _ = ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (|mE - mF| ^ q) :=
        ENNReal.ofReal_mul (by positivity)
      _ = (μ F)⁻¹ * (ENNReal.ofReal (|mE - mF| ^ q) * (μ F / 2)) := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
        calc 2⁻¹ * ENNReal.ofReal (|mE - mF| ^ q)
          _ = 2⁻¹ * (ENNReal.ofReal (|mE - mF| ^ q) * ((μ F)⁻¹ * μ F)) := by
            rw [ENNReal.inv_mul_cancel hF_pos.ne' hF_fin, mul_one]
          _ = (μ F)⁻¹ * (ENNReal.ofReal (|mE - mF| ^ q) * (2⁻¹ * μ F)) := by ring
      _ ≤ (μ F)⁻¹ * (ENNReal.ofReal (|mE - mF| ^ q) * μ F') :=
        mul_le_mul_right (mul_le_mul_right hF'half _) _
      _ ≤ (μ F)⁻¹ * ∫⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ :=
        mul_le_mul_right hlow _
      _ = (∫⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) / μ F := by
        rw [ENNReal.div_eq_inv_mul]
  have houter : ENNReal.ofReal ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) ≤
      ⨍⁻ x in E, (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ := by
    have : IsFiniteMeasure (μ.restrict F) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hF_fin.lt_top⟩
    have hprod : Measurable (fun p : X × X ↦ ENNReal.ofReal (|u p.1 - u p.2| ^ q)) :=
      ((continuous_abs.measurable.comp ((hu.comp measurable_fst).sub
        (hu.comp measurable_snd))).pow_const q).ennreal_ofReal
    have hmeas_x : Measurable
        (fun x ↦ (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q)) := by
      have heq : (fun x ↦ (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q)) =
          fun x ↦ ((∫⁻ y, ENNReal.ofReal (|u x - u y| ^ q) ∂(μ.restrict F)) / μ F) ^ (p / q) := by
        ext x; rw [setLAverage_eq]
      rw [heq]
      exact ((hprod.lintegral_prod_right').div_const (μ F)).pow_const (p / q)
    have hpq : 0 ≤ p / q := (div_pos hp hq).le
    have hlow : ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) * μ E' ≤
        ∫⁻ x in E, (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ := by
      calc ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) * μ E'
        _ = ∫⁻ _ in E', ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) ∂μ := by
          rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x in E', (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ := by
          refine setLIntegral_mono_ae hmeas_x.aemeasurable (Eventually.of_forall fun x hx ↦ ?_)
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq]
          exact ENNReal.rpow_le_rpow (hinner x hx) hpq
        _ ≤ ∫⁻ x in E, (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ :=
          lintegral_mono_set hE'sub
    rw [setLAverage_eq]
    calc ENNReal.ofReal ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q))
      _ = ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) :=
        ENNReal.ofReal_mul (by positivity)
      _ = (μ E)⁻¹ * (ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) * (μ E / 2)) := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
        calc 2⁻¹ * ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q))
          _ = 2⁻¹ * (ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) * ((μ E)⁻¹ * μ E)) := by
            rw [ENNReal.inv_mul_cancel hE_pos.ne' hE_fin, mul_one]
          _ = (μ E)⁻¹ * (ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) * (2⁻¹ * μ E)) := by
            ring
      _ ≤ (μ E)⁻¹ * (ENNReal.ofReal (((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) * μ E') :=
        mul_le_mul_right (mul_le_mul_right hE'half _) _
      _ ≤ (μ E)⁻¹ * ∫⁻ x in E, (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ :=
        mul_le_mul_right hlow _
      _ = (∫⁻ x in E, (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ) / μ E := by
        rw [ENNReal.div_eq_inv_mul]
  have hid : (2 : ℝ) ^ (1 + p / q) * ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) =
      |mE - mF| ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hq.ne', Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      Real.rpow_add zero_lt_two, Real.rpow_one]
    have h2 : (2 : ℝ) ^ (-(p / q)) * (2 : ℝ) ^ (p / q) = 1 := by
      rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
    calc 2 * (2 : ℝ) ^ (p / q) * ((2 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(p / q)) * |mE - mF| ^ p))
      _ = (2 * (2 : ℝ)⁻¹) * ((2 : ℝ) ^ (-(p / q)) * (2 : ℝ) ^ (p / q)) * |mE - mF| ^ p := by ring
      _ = |mE - mF| ^ p := by rw [mul_inv_cancel₀ two_ne_zero, h2, one_mul, one_mul]
  calc ENNReal.ofReal (|mE - mF| ^ p)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + p / q)) *
        ENNReal.ofReal ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * |mE - mF| ^ q) ^ (p / q)) := by
      rw [← ENNReal.ofReal_mul (by positivity), hid]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + p / q)) *
        ⨍⁻ x in E, (⨍⁻ y in F, ENNReal.ofReal (|u x - u y| ^ q) ∂μ) ^ (p / q) ∂μ :=
      mul_le_mul_right houter _

/-- `Lemma 2.2(iii)` (`median prps`, `main.tex:594-598`) for `q = ∞`. -/
theorem median_sub_median_pow_le_top {u : X → ℝ} {E F : Set X} (hu : Measurable u)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_fin : μ E ≠ ∞)
    (hF : MeasurableSet F) (hF_pos : 0 < μ F) (hF_fin : μ F ≠ ∞)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (|median μ u E - median μ u F| ^ p) ≤
      2 * ⨍⁻ x in E, (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ∂μ := by
  let mE := median μ u E
  let mF := median μ u F
  have hex : ∃ (E' F' : Set X), E' ⊆ E ∧ F' ⊆ F ∧ MeasurableSet E' ∧ MeasurableSet F' ∧
      μ E / 2 ≤ μ E' ∧ μ F / 2 ≤ μ F' ∧ ∀ x ∈ E', ∀ y ∈ F', |mE - mF| ≤ |u x - u y| := by
    by_cases hle : mF ≤ mE
    · refine ⟨E ∩ {x | mE ≤ u x}, F ∩ {y | u y ≤ mF}, inter_subset_left, inter_subset_left,
        hE.inter (measurableSet_le measurable_const hu),
        hF.inter (measurableSet_le hu measurable_const),
        measure_ge_median_ge_half hu hE hE_pos hE_fin,
        measure_le_median_ge_half hu hF hF_pos hF_fin, fun x hx y hy ↦ ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (sub_le_sub hx.2 hy.2).trans (le_abs_self _)
    · have hlt : mE < mF := lt_of_not_ge hle
      refine ⟨E ∩ {x | u x ≤ mE}, F ∩ {y | mF ≤ u y}, inter_subset_left, inter_subset_left,
        hE.inter (measurableSet_le hu measurable_const),
        hF.inter (measurableSet_le measurable_const hu),
        measure_le_median_ge_half hu hE hE_pos hE_fin,
        measure_ge_median_ge_half hu hF hF_pos hF_fin, fun x hx y hy ↦ ?_⟩
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, abs_sub_comm]
      exact (sub_le_sub hy.2 hx.2).trans (le_abs_self _)
  rcases hex with ⟨E', F', hE'sub, hF'sub, _, _, hE'half, hF'half, hdiff⟩
  have hF'pos : 0 < μ F' := lt_of_lt_of_le (ENNReal.div_pos hF_pos.ne' ENNReal.ofNat_ne_top) hF'half
  have hinner : ∀ x ∈ E', ENNReal.ofReal |mE - mF| ≤
      essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ := fun x hx ↦ by
    have hae : ∀ᵐ y ∂μ, F.indicator (fun y ↦ ENNReal.ofReal |u x - u y|) y ≤
        essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ := ae_le_essSup
    by_contra! hlt
    have hnull : μ F' = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, not_le]
      rw [indicator_of_mem (hF'sub hy)]
      exact hlt.trans_le (ENNReal.ofReal_le_ofReal (hdiff x hx y hy))
    exact hF'pos.ne' hnull
  have hess_eq : ∀ x : X,
      essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ =
        essSup (fun y ↦ ENNReal.ofReal |u x - u y|) (μ.restrict F) := fun x ↦ by
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      have hae : ∀ᵐ y ∂(μ.restrict F), ENNReal.ofReal |u x - u y| ≤
          essSup (fun y ↦ ENNReal.ofReal |u x - u y|) (μ.restrict F) := ae_le_essSup
      rw [ae_restrict_iff' hF] at hae
      filter_upwards [hae] with y hy
      by_cases hyF : y ∈ F
      · rw [indicator_of_mem hyF]; exact hy hyF
      · rw [indicator_of_notMem hyF]; exact zero_le
    · refine essSup_le_of_ae_le _ ?_
      change ∀ᵐ y ∂(μ.restrict F), ENNReal.ofReal |u x - u y| ≤
        essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ
      rw [ae_restrict_iff' hF]
      filter_upwards [ae_le_essSup (μ := μ)
        (f := F.indicator fun y ↦ ENNReal.ofReal |u x - u y|)] with y hy hyF
      rwa [indicator_of_mem hyF] at hy
  have : IsFiniteMeasure (μ.restrict F) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hF_fin.lt_top⟩
  have hprod : Measurable (fun p : X × X ↦ ENNReal.ofReal |u p.1 - u p.2|) :=
    (continuous_abs.measurable.comp ((hu.comp measurable_fst).sub
      (hu.comp measurable_snd))).ennreal_ofReal
  have hmeas_x : Measurable
      (fun x ↦ (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p) := by
    rw [show (fun x ↦ (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p) =
        fun x ↦ (essSup (fun y ↦ ENNReal.ofReal |u x - u y|) (μ.restrict F)) ^ p from
      funext fun x ↦ by rw [hess_eq x]]
    exact (measurable_essSup_prod (μ.restrict F) hprod).pow_const p
  have hlow : ENNReal.ofReal (|mE - mF| ^ p) * μ E' ≤
      ∫⁻ x in E, (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ∂μ := by
    calc ENNReal.ofReal (|mE - mF| ^ p) * μ E'
      _ = ∫⁻ _ in E', ENNReal.ofReal (|mE - mF| ^ p) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in E',
          (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ∂μ := by
        refine setLIntegral_mono_ae hmeas_x.aemeasurable
          (Eventually.of_forall fun x hx ↦ ?_)
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
        exact ENNReal.rpow_le_rpow (hinner x hx) hp.le
      _ ≤ ∫⁻ x in E,
          (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ∂μ :=
        lintegral_mono_set hE'sub
  rw [setLAverage_eq]
  calc ENNReal.ofReal (|mE - mF| ^ p)
    _ = 2 * ((μ E)⁻¹ * (ENNReal.ofReal (|mE - mF| ^ p) * (μ E / 2))) := by
      rw [ENNReal.div_eq_inv_mul]
      calc ENNReal.ofReal (|mE - mF| ^ p)
        _ = ENNReal.ofReal (|mE - mF| ^ p) * ((μ E)⁻¹ * μ E) := by
          rw [ENNReal.inv_mul_cancel hE_pos.ne' hE_fin, mul_one]
        _ = (2 * 2⁻¹) * (ENNReal.ofReal (|mE - mF| ^ p) * ((μ E)⁻¹ * μ E)) := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ = 2 * ((μ E)⁻¹ * (ENNReal.ofReal (|mE - mF| ^ p) * (2⁻¹ * μ E))) := by ring
    _ ≤ 2 * ((μ E)⁻¹ * (ENNReal.ofReal (|mE - mF| ^ p) * μ E')) :=
      mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hE'half _) _) _
    _ ≤ 2 * ((μ E)⁻¹ * ∫⁻ x in E,
        (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ∂μ) :=
      mul_le_mul_right (mul_le_mul_right hlow _) _
    _ = 2 * ((∫⁻ x in E,
        (essSup (F.indicator fun y ↦ ENNReal.ofReal |u x - u y|) μ) ^ p ∂μ) / μ E) := by
      rw [ENNReal.div_eq_inv_mul]

end Medians

/-! ### 3. Scale-Invariant Dyadic Integral (`Lemma 2.3` / `Lemma 8.1`, `main.tex:606-621`) -/

section ScaleIntegral

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Upper direction of `Lemma 2.3` (`Lemma 8.1` of Björn–Björn, `main.tex:606-621`). -/
theorem integral_rpow_ball_div_le_of_doubling {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {Θ₁ Θ₂ s p lam : ℝ} (hΘ₁ : 0 < Θ₁) (hΘ : Θ₁ < Θ₂) (hlam : 0 < lam) :
    ∃ K : ℝ, 0 < K ∧ ∀ (O : X) {r : ℝ}, 0 < r →
      (∫ r' in (Θ₁ * r)..(Θ₂ * r), (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r') ≤
        K * (r ^ (s * p) / μ.real (ball O r)) ^ lam :=
  hD.integral_rpow_ball_div_le hΘ₁ hΘ hlam

/-- Lower direction of `Lemma 2.3` (`Lemma 8.1` of Björn–Björn, `main.tex:606-621`). -/
theorem integral_rpow_ball_div_ge_of_doubling {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {Θ₁ Θ₂ s p lam : ℝ} (hΘ₁ : 0 < Θ₁) (hΘ : Θ₁ < Θ₂) (hlam : 0 < lam) :
    ∃ k : ℝ, 0 < k ∧ ∀ (O : X) {r : ℝ}, 0 < r →
      k * (r ^ (s * p) / μ.real (ball O r)) ^ lam ≤
        ∫ r' in (Θ₁ * r)..(Θ₂ * r), (r' ^ (s * p) / μ.real (ball O r')) ^ lam / r' :=
  hD.integral_rpow_ball_div_ge hΘ₁ hΘ hlam

end ScaleIntegral

end Papers.arxiv_2610_24752

end
