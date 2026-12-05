module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Concentration.SubGamma
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Chi-Square Concentration and Gaussian Nonvanishing

Weighted, unweighted, and minimum Laurent–Massart chi-square tail bounds together with
almost-sure nonvanishing of standard Gaussian vectors.

## Main declarations

* `Papers.arxiv_2605_26547.measureReal_weighted_chiSquare_le_ge_one_sub`,
  `Papers.arxiv_2605_26547.measureReal_weighted_norm_sq_stdGaussian_le_ge_one_sub`,
  `Papers.arxiv_2605_26547.measureReal_chiSquared_ge_le_exp_neg`,
  `Papers.arxiv_2605_26547.measureReal_chiSquared_le_le_exp_neg`,
  `Papers.arxiv_2605_26547.measureReal_sum_norm_sq_stdGaussian_le_ge_one_sub`,
  `Papers.arxiv_2605_26547.measureReal_min_chiSquared_le_le`.
* `Papers.arxiv_2605_26547.ae_ne_zero_of_hasLaw_stdGaussian`.

## Source correspondence

* `\label{lem:chi_all}`:
  `Papers.arxiv_2605_26547.measureReal_weighted_chiSquare_le_ge_one_sub`,
  `Papers.arxiv_2605_26547.measureReal_weighted_norm_sq_stdGaussian_le_ge_one_sub`,
  `Papers.arxiv_2605_26547.measureReal_chiSquared_ge_le_exp_neg`,
  `Papers.arxiv_2605_26547.measureReal_chiSquared_le_le_exp_neg`,
  `Papers.arxiv_2605_26547.measureReal_sum_norm_sq_stdGaussian_le_ge_one_sub`.
* `\label{lem:u_norm}`:
  `Papers.arxiv_2605_26547.measureReal_min_chiSquared_le_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-! ### 1. Weighted and unweighted chi-square bounds -/

section ChiSquare

private lemma one_sub_le_measureReal_of_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : AEMeasurable S P) {q δ : ℝ}
    (htail : P.real {ω | q < S ω} ≤ δ) :
    1 - δ ≤ P.real {ω | S ω ≤ q} := by
  have hnull : NullMeasurableSet {ω | q < S ω} P := hS.nullMeasurable measurableSet_Ioi
  have hcompl : ({ω | S ω ≤ q} : Set Ω) = {ω | q < S ω}ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  linarith

private lemma coe_sup_toNNReal_eq_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    ((s.sup (fun i ↦ Real.toNNReal (w i)) : ℝ≥0) : ℝ) = s.sup' hs w := by
  rw [← Finset.sup'_eq_sup hs]
  have hcomp := Finset.apply_sup'_eq_sup'_comp hs (f := fun i ↦ Real.toNNReal (w i))
    (g := ((↑) : ℝ≥0 → ℝ)) (fun _ _ ↦ NNReal.coe_max _ _)
  rw [hcomp]
  exact Finset.sup'_congr hs rfl fun i hi ↦ Real.coe_toNNReal (w i) (hw i hi)

/-- Weighted chi-square upper-tail bound (Laurent–Massart): for `K ≥ 1`, `δ ∈ (0, 1)`, nonnegative
weights `w : Fin K → ℝ`, and mutually independent standard Gaussian random variables
`X : Fin K → Ω → ℝ`, the weighted sum of squares `∑ k, w k * X k ω ^ 2` is at most
`∑ k, w k + 2 * √((∑ k, w k ^ 2) * log (1 / δ)) + 2 * max_k w k * log (1 / δ)` with probability at
least `1 - δ`. -/
theorem measureReal_weighted_chiSquare_le_ge_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    {X : Fin K → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (ProbabilityTheory.gaussianReal 0 1) P) :
    1 - δ ≤ P.real {ω | ∑ k : Fin K, w k * X k ω ^ 2 ≤
      ∑ k : Fin K, w k +
        2 * Real.sqrt ((∑ k : Fin K, w k ^ 2) * Real.log (1 / δ)) +
        2 * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) w) *
          Real.log (1 / δ)} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  let w₀ : Fin K → ℝ≥0 := fun k ↦ Real.toNNReal (w k)
  have hw₀ (k : Fin K) : (w₀ k : ℝ) = w k := Real.coe_toNNReal (w k) (hw k)
  set t : ℝ := Real.log (1 / δ)
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hexp : Real.exp (-t) = δ := by
    dsimp [t]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have htail := hindep.measureReal_sum_mul_sq_gt_gaussianReal_le hX w₀ Finset.univ ht
  rw [hexp, coe_sup_toNNReal_eq_sup' hK_ne (fun k _ ↦ hw k)] at htail
  simp_rw [hw₀] at htail
  have hS_meas : AEMeasurable (fun ω ↦ ∑ k : Fin K, w k * X k ω ^ 2) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      (((hX k).aemeasurable.pow_const 2).const_mul (w k))
  exact one_sub_le_measureReal_of_gt_le hS_meas htail

/-- Weighted squared-Euclidean-norm upper-tail bound for mutually independent `d`-dimensional
standard Gaussian random vectors (`d ≥ 1`, `T ≥ 1`, `δ ∈ (0, 1)`). -/
theorem measureReal_weighted_norm_sq_stdGaussian_le_ge_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : ℕ → ℝ} (hw : ∀ k < T, 0 ≤ w k)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hindep : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ k, ProbabilityTheory.HasLaw (u k)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    1 - δ ≤ P.real {ω | ∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2 ≤
      (d : ℝ) * ∑ k ∈ Finset.range T, w k +
        2 * Real.sqrt ((d : ℝ) * (∑ k ∈ Finset.range T, w k ^ 2) * Real.log (1 / δ)) +
        2 * ((Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w) *
          Real.log (1 / δ)} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have _ : NeZero d := ⟨by omega⟩
  have hT_ne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let w₀ : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (w k)
  have hchi (k : ℕ) :
      HasSubGammaMGF (fun ω ↦ ‖u k ω‖ ^ 2 - (d : ℝ)) (2 * (d : ℝ≥0)) 2 P := by
    have hlaw : HasLaw (fun ω ↦ ‖u k ω‖ ^ 2) (TauCeti.Probability.chiSquaredMeasure d) P := by
      simpa [finrank_euclideanSpace_fin] using (hu k).norm_sq_stdGaussian
    have hbase := (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (d : ℝ≥0)).right
    simp only [NNReal.coe_natCast] at hbase
    rw [← hlaw.map_eq] at hbase
    exact HasSubGammaMGF.of_map (X := fun y : ℝ ↦ y - (d : ℝ)) hlaw.aemeasurable hbase
  have hindep_term : iIndepFun (fun k ω ↦ (w₀ k : ℝ) * (‖u k ω‖ ^ 2 - (d : ℝ))) P :=
    hindep.comp (fun k (x : EuclideanSpace ℝ (Fin d)) ↦ (w₀ k : ℝ) * (‖x‖ ^ 2 - (d : ℝ)))
      (fun _ ↦ by fun_prop)
  have hsum_sg : HasSubGammaMGF
      (fun ω ↦ ∑ k ∈ Finset.range T, (w₀ k : ℝ) * (‖u k ω‖ ^ 2 - (d : ℝ)))
      (2 * (d : ℝ≥0) * ∑ k ∈ Finset.range T, w₀ k ^ 2)
      (2 * (Finset.range T).sup w₀) P := by
    refine (HasSubGammaMGF.sum_of_iIndepFun hindep_term (s := Finset.range T)
      fun k _ ↦ (hchi k).const_mul_nonneg (w₀ k)).mono (le_of_eq ?_) ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · exact Finset.sup_le_iff.mpr fun k hk ↦ (mul_comm (w₀ k) 2).trans_le
        (mul_le_mul_of_nonneg_left (Finset.le_sup hk) zero_le_two)
  set t : ℝ := Real.log (1 / δ)
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hexp : Real.exp (-t) = δ := by
    dsimp [t]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have hq := hsum_sg.measureReal_gt_quantile_le ht
  have hw₀_eq {k : ℕ} (hk : k ∈ Finset.range T) : (w₀ k : ℝ) = w k :=
    Real.coe_toNNReal (w k) (hw k (Finset.mem_range.mp hk))
  have hsum_sq : ∑ k ∈ Finset.range T, (w₀ k : ℝ) ^ 2 = ∑ k ∈ Finset.range T, w k ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hw₀_eq hk]
  have hsqrt : √(2 * ((2 * (d : ℝ≥0) * ∑ k ∈ Finset.range T, w₀ k ^ 2 : ℝ≥0) : ℝ) * t) =
      2 * Real.sqrt ((d : ℝ) * (∑ k ∈ Finset.range T, w k ^ 2) * t) := by
    push_cast
    rw [hsum_sq, show 2 * (2 * (d : ℝ) * ∑ k ∈ Finset.range T, w k ^ 2) * t =
        2 ^ 2 * ((d : ℝ) * (∑ k ∈ Finset.range T, w k ^ 2) * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hsqrt, hexp] at hq
  push_cast at hq
  rw [coe_sup_toNNReal_eq_sup' hT_ne (fun k hk ↦ hw k (Finset.mem_range.mp hk))] at hq
  set q : ℝ := (d : ℝ) * ∑ k ∈ Finset.range T, w k +
      2 * Real.sqrt ((d : ℝ) * (∑ k ∈ Finset.range T, w k ^ 2) * t) +
      2 * ((Finset.range T).sup' hT_ne w) * t
  have htail : P.real {ω | q < ∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2} ≤ δ := by
    refine (le_of_eq ?_).trans hq
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq]
    have hsplit : ∑ k ∈ Finset.range T, (w₀ k : ℝ) * (‖u k ω‖ ^ 2 - (d : ℝ)) =
        (∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2) - (d : ℝ) * ∑ k ∈ Finset.range T, w k := by
      calc ∑ k ∈ Finset.range T, (w₀ k : ℝ) * (‖u k ω‖ ^ 2 - (d : ℝ))
          = ∑ k ∈ Finset.range T, (w k * ‖u k ω‖ ^ 2 - w k * (d : ℝ)) :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hw₀_eq hk]; ring
        _ = (∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2) - (d : ℝ) * ∑ k ∈ Finset.range T, w k := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsplit]
    dsimp [q]
    constructor <;> intro hω <;> linarith
  have hS_meas : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range T, w k * ‖u k ω‖ ^ 2) P :=
    Finset.aemeasurable_fun_sum (Finset.range T) fun k _ ↦
      ((((hu k).aemeasurable.norm).pow_const 2).const_mul (w k))
  exact one_sub_le_measureReal_of_gt_le hS_meas htail

/-- Upper-tail bound for a chi-squared random variable `X ~ χ²(k)` with `k > 0`: for every `τ > 0`,
`P.real {ω | k + 2 * √(k * τ) + 2 * τ ≤ X ω} ≤ exp (-τ)`. -/
theorem measureReal_chiSquared_ge_le_exp_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ)
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.chiSquaredMeasure k) P) :
    P.real {ω | k + 2 * Real.sqrt (k * τ) + 2 * τ ≤ X ω} ≤ Real.exp (-τ) := by
  let a : ℝ≥0 := Real.toNNReal (k / 2)
  have ha : 0 < a := Real.toNNReal_pos.mpr (half_pos hk)
  have ha_coe : (a : ℝ) = k / 2 := Real.coe_toNNReal _ (half_pos hk).le
  have hr : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hbase := hasSubGammaMGF_sub_gammaMeasure ha hr
  have hlaw_eq : P.map X = gammaMeasure a (1 / 2 : ℝ≥0) := by
    rw [hX.map_eq, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk, ha_coe]
    norm_num
  rw [← hlaw_eq] at hbase
  have hsg := HasSubGammaMGF.of_map
    (X := fun x : ℝ ↦ x - (a : ℝ) / ((1 / 2 : ℝ≥0) : ℝ)) hX.aemeasurable hbase
  have hv_pos : 0 < a / (1 / 2 : ℝ≥0) ^ 2 := div_pos ha (by norm_num)
  have hq := hsg.measureReal_ge_quantile_le (Or.inl hv_pos) hτ.le
  have hv_coe : ((a / (1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = 2 * k := by
    push_cast; rw [ha_coe]; ring
  have hc_coe : ((1 / (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ) = 2 := by norm_num
  have hmean : (a : ℝ) / ((1 / 2 : ℝ≥0) : ℝ) = k := by
    push_cast; rw [ha_coe]; ring
  have hsqrt : √(2 * (2 * k) * τ) = 2 * Real.sqrt (k * τ) := by
    rw [show 2 * (2 * k) * τ = 2 ^ 2 * (k * τ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hv_coe, hc_coe, hsqrt] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Function.comp_apply, hmean]
  constructor <;> intro hω <;> linarith

/-- Lower-tail bound for a chi-squared random variable `X ~ χ²(k)` with `k > 0`: for every `τ > 0`,
`P.real {ω | X ω ≤ k - 2 * √(k * τ)} ≤ exp (-τ)`. -/
theorem measureReal_chiSquared_le_le_exp_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ)
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.chiSquaredMeasure k) P) :
    P.real {ω | X ω ≤ k - 2 * Real.sqrt (k * τ)} ≤ Real.exp (-τ) := by
  let a : ℝ≥0 := Real.toNNReal (k / 2)
  have ha : 0 < a := Real.toNNReal_pos.mpr (half_pos hk)
  have ha_coe : (a : ℝ) = k / 2 := Real.coe_toNNReal _ (half_pos hk).le
  have hr : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hbase := hasSubGammaMGF_const_sub_gammaMeasure ha hr
  have hlaw_eq : P.map X = gammaMeasure a (1 / 2 : ℝ≥0) := by
    rw [hX.map_eq, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk, ha_coe]
    norm_num
  rw [← hlaw_eq] at hbase
  have hsg := HasSubGammaMGF.of_map
    (X := fun x : ℝ ↦ (a : ℝ) / ((1 / 2 : ℝ≥0) : ℝ) - x) hX.aemeasurable hbase
  have hv_pos : 0 < a / (1 / 2 : ℝ≥0) ^ 2 := div_pos ha (by norm_num)
  have hq := hsg.measureReal_ge_quantile_le (Or.inl hv_pos) hτ.le
  have hv_coe : ((a / (1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = 2 * k := by
    push_cast; rw [ha_coe]; ring
  have hmean : (a : ℝ) / ((1 / 2 : ℝ≥0) : ℝ) = k := by
    push_cast; rw [ha_coe]; ring
  have hsqrt : √(2 * (2 * k) * τ) = 2 * Real.sqrt (k * τ) := by
    rw [show 2 * (2 * k) * τ = 2 ^ 2 * (k * τ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hv_coe, NNReal.coe_zero, zero_mul, add_zero, hsqrt] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Function.comp_apply, hmean]
  constructor <;> intro hω <;> linarith

/-- High-probability `1 - exp (-τ)` upper bound on the sum of squared norms
`∑ t ∈ Finset.range T, ‖u t ω‖ ^ 2` of `T` mutually independent `d`-dimensional standard Gaussian
vectors (`d ≥ 1`, `T ≥ 1`, `τ > 0`). -/
theorem measureReal_sum_norm_sq_stdGaussian_le_ge_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) {τ : ℝ} (hτ : 0 < τ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hindep : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    1 - Real.exp (-τ) ≤ P.real {ω | ∑ t ∈ Finset.range T, ‖u t ω‖ ^ 2 ≤
      (d : ℝ) * (T : ℝ) + 2 * Real.sqrt ((d : ℝ) * (T : ℝ) * τ) + 2 * τ} := by
  set δ : ℝ := Real.exp (-τ)
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ)
  have hlog : Real.log (1 / δ) = τ := by
    dsimp [δ]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hbase := measureReal_weighted_norm_sq_stdGaussian_le_ge_one_sub hd hT hδ0 hδ1
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hindep hu
  have hsup : (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun _ : ℕ ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (f := fun _ : ℕ ↦ (1 : ℝ)) (Finset.mem_range.mpr hT))
  rw [hlog, hsup] at hbase
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    using hbase

/-- Union-bound lower-tail concentration for the minimum of `N` independent `χ²(k)` random
variables (`N ≥ 1`, `k > 0`, `δ ∈ (0, 1)`):
`P.real {ω | min_{i < N} X i ω ≤ k - 2 * √(k * (log N + log (1 / δ)))} ≤ δ`. -/
theorem measureReal_min_chiSquared_le_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N)
    {k δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i < N, ProbabilityTheory.HasLaw (X i) (TauCeti.Probability.chiSquaredMeasure k) P) :
    P.real {ω | (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun i ↦ X i ω) ≤
      k - 2 * Real.sqrt (k * (Real.log (N : ℝ) + Real.log (1 / δ)))} ≤ δ := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hN_ne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  set τ : ℝ := Real.log (N : ℝ) + Real.log (1 / δ)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hτ : 0 < τ := add_pos_of_nonneg_of_pos hlogN hlogδ
  set q : ℝ := k - 2 * Real.sqrt (k * τ)
  have hsub : {ω | (Finset.range N).inf' hN_ne (fun i ↦ X i ω) ≤ q} ⊆
      ⋃ i ∈ Finset.range N, {ω | X i ω ≤ q} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Finset.inf'_le_iff] at hω
    rcases hω with ⟨i, hi, hi_le⟩
    exact Set.mem_biUnion hi hi_le
  have hexp : Real.exp (-τ) = (N : ℝ)⁻¹ * δ := by
    dsimp [τ]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hNpos, one_div, Real.log_inv,
      neg_neg, Real.exp_log hδ0]
  calc P.real {ω | (Finset.range N).inf' hN_ne (fun i ↦ X i ω) ≤ q}
      ≤ P.real (⋃ i ∈ Finset.range N, {ω | X i ω ≤ q}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ Finset.range N, P.real {ω | X i ω ≤ q} :=
        measureReal_biUnion_finset_le (Finset.range N) fun i ↦ {ω | X i ω ≤ q}
    _ ≤ ∑ _ ∈ Finset.range N, Real.exp (-τ) :=
        Finset.sum_le_sum fun i hi ↦
          measureReal_chiSquared_le_le_exp_neg hk hτ (hX i (Finset.mem_range.mp hi))
    _ = δ := by
        have hN_ne0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hexp, mul_inv_cancel_left₀ hN_ne0]

/-- In any positive dimension `d ≥ 1`, a random vector `u` with standard Gaussian law in
`EuclideanSpace ℝ (Fin d)` is almost surely nonzero. -/
theorem ae_ne_zero_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ProbabilityTheory.HasLaw u
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, u ω ≠ 0 := by
  have hlaw : HasLaw (fun ω ↦ ‖u ω‖ ^ 2) (TauCeti.Probability.chiSquaredMeasure d) P := by
    simpa [finrank_euclideanSpace_fin] using hu.norm_sq_stdGaussian
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [ae_iff]
  have hpre : {ω : Ω | ¬ u ω ≠ 0} = (fun ω ↦ ‖u ω‖ ^ 2) ⁻¹' {(0 : ℝ)} := by
    ext ω
    simp
  rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq]
  exact TauCeti.Probability.chiSquaredMeasure_singleton hd_pos 0

end ChiSquare

end Papers.arxiv_2605_26547

end
