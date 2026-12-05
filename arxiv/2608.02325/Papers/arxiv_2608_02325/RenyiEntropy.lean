module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Rényi Entropy Utilities (`arXiv:2608.02325`)

This module defines discrete $\alpha$-order Rényi entropy (in bits, base $2$) on finite nonnegative
weight vectors (`renyiEntropy`), used for both the dynamical stabilizer entropy (DSE) and the
operator stabilizer entropy (OSE) in `arXiv:2608.02325`.

## Main definitions

* `Papers.arxiv_2608_02325.renyiEntropy`: $\alpha$-order Rényi entropy of a finite weight
  function `w : ι → ℝ`, reducing to Shannon entropy at $\alpha = 1$.

## Main results

* `renyiEntropy_nonneg`: $S^{(\alpha)}(w) \ge 0$ for all $\alpha > 0$.
* `renyiEntropy_le_logb_support_card`, `renyiEntropy_le_logb_card`: support-size upper bound
  $S^{(\alpha)}(w) \le \log_2 |\mathrm{supp}(w)|$.
* `renyiEntropy_uniform_on`: exact value $\log_2 |S|$ on a uniform support $S$.
* `half_renyiEntropy_two_le`: $S^{(2)}(w) / 2 \le S^{(\alpha)}(w)$ for all $\alpha > 0$.
* `renyiEntropy_one_eq_pmf_entropy`: agreement with `Cslib.Probability.PMF.entropy` at $\alpha = 1$.
-/

public section

namespace Papers.arxiv_2608_02325

open Finset
open scoped BigOperators

/-- Discrete $\alpha$-order Rényi entropy (in bits, base 2) of a nonnegative finite weight vector
`w : ι → ℝ`, returning `0` when the total weight vanishes. At $\alpha = 1$ this is the Shannon
entropy $-\sum_i p_i \log_2 p_i$. -/
noncomputable def renyiEntropy {ι : Type*} [Fintype ι] (α : ℝ) (w : ι → ℝ) : ℝ :=
  let Z := ∑ i : ι, w i
  if Z ≤ 0 then 0
  else if α = 1 then
    -∑ i : ι, (w i / Z) * Real.logb 2 (w i / Z)
  else
    (1 - α)⁻¹ * Real.logb 2 (∑ i : ι, (w i / Z) ^ α)

theorem renyiEntropy_eq_zero_of_sum_le_zero {ι : Type*} [Fintype ι] (α : ℝ) {w : ι → ℝ}
    (hZ : ∑ i : ι, w i ≤ 0) : renyiEntropy α w = 0 := by
  simp [renyiEntropy, hZ]

theorem renyiEntropy_one_of_sum_pos {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hZ : 0 < ∑ i : ι, w i) :
    renyiEntropy 1 w =
      -∑ i : ι, (w i / ∑ j : ι, w j) * Real.logb 2 (w i / ∑ j : ι, w j) := by
  simp [renyiEntropy, hZ.not_ge]

theorem renyiEntropy_of_ne_one {ι : Type*} [Fintype ι] {α : ℝ} (hα : α ≠ 1) {w : ι → ℝ}
    (hZ : 0 < ∑ i : ι, w i) :
    renyiEntropy α w = (1 - α)⁻¹ * Real.logb 2 (∑ i : ι, (w i / ∑ j : ι, w j) ^ α) := by
  simp [renyiEntropy, hZ.not_ge, hα]

theorem renyiEntropy_scale_pos {ι : Type*} [Fintype ι] (α : ℝ) {w : ι → ℝ} {c : ℝ} (hc : 0 < c) :
    renyiEntropy α (fun i => c * w i) = renyiEntropy α w := by
  by_cases hZ : ∑ i : ι, w i ≤ 0
  · have hcZ : ∑ i : ι, c * w i ≤ 0 := by
      rw [← Finset.mul_sum]; exact mul_nonpos_of_nonneg_of_nonpos hc.le hZ
    rw [renyiEntropy_eq_zero_of_sum_le_zero α hcZ, renyiEntropy_eq_zero_of_sum_le_zero α hZ]
  · have hZpos : 0 < ∑ i : ι, w i := lt_of_not_ge hZ
    have hcZpos : 0 < ∑ i : ι, c * w i := by rw [← Finset.mul_sum]; exact mul_pos hc hZpos
    have hdiv : ∀ i : ι, c * w i / ∑ j : ι, c * w j = w i / ∑ j : ι, w j := fun i => by
      rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
    by_cases hα1 : α = 1
    · subst hα1
      rw [renyiEntropy_one_of_sum_pos hcZpos, renyiEntropy_one_of_sum_pos hZpos]
      simp_rw [hdiv]
    · rw [renyiEntropy_of_ne_one hα1 hcZpos, renyiEntropy_of_ne_one hα1 hZpos]
      simp_rw [hdiv]

/-- Non-negativity of discrete $\alpha$-order Rényi entropy for all $\alpha > 0$. -/
theorem renyiEntropy_nonneg {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ renyiEntropy α w := by
  by_cases hZ : ∑ i : ι, w i ≤ 0
  · rw [renyiEntropy_eq_zero_of_sum_le_zero α hZ]
  · have hZpos : 0 < ∑ i : ι, w i := lt_of_not_ge hZ
    have hp0 : ∀ i, 0 ≤ w i / ∑ j, w j := fun i => div_nonneg (hw i) hZpos.le
    have hp1 : ∀ i, w i / ∑ j, w j ≤ 1 := fun i =>
      (div_le_one hZpos).mpr (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i))
    have hsum1 : ∑ i : ι, w i / ∑ j, w j = 1 := by
      rw [← Finset.sum_div, div_self hZpos.ne']
    by_cases hα1 : α = 1
    · subst hα1
      rw [renyiEntropy_one_of_sum_pos hZpos, neg_nonneg]
      exact Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hp0 i) (Real.logb_nonpos one_lt_two (hp0 i) (hp1 i))
    · rw [renyiEntropy_of_ne_one hα1 hZpos]
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · have h1α : 0 < 1 - α := sub_pos.mpr hlt
        have hge1 : 1 ≤ ∑ i : ι, (w i / ∑ j, w j) ^ α := by
          rw [← hsum1]
          refine Finset.sum_le_sum fun i _ => ?_
          rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
          · rw [← h0, Real.zero_rpow hα.ne']
          · calc
              w i / ∑ j, w j = (w i / ∑ j, w j) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (w i / ∑ j, w j) ^ α :=
                Real.rpow_le_rpow_of_exponent_ge hpos (hp1 i) hlt.le
        exact mul_nonneg (inv_nonneg.mpr h1α.le) (Real.logb_nonneg one_lt_two hge1)
      · have h1α : 1 - α < 0 := sub_neg.mpr hgt
        have hle1 : ∑ i : ι, (w i / ∑ j, w j) ^ α ≤ 1 := by
          rw [← hsum1]
          refine Finset.sum_le_sum fun i _ => ?_
          rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
          · rw [← h0, Real.zero_rpow hα.ne']
          · calc
              (w i / ∑ j, w j) ^ α ≤ (w i / ∑ j, w j) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hpos (hp1 i) hgt.le
              _ = w i / ∑ j, w j := Real.rpow_one _
        have hpos_sum : 0 < ∑ i : ι, (w i / ∑ j, w j) ^ α := by
          have hex : ∃ i, 0 < w i := by
            by_contra hall; push Not at hall
            have hle : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
            linarith
          obtain ⟨i, hi⟩ := hex
          exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hp0 j) α)
            ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (div_pos hi hZpos) α⟩
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr h1α.le)
          (Real.logb_nonpos one_lt_two hpos_sum.le hle1)

/-- Support-size upper bound on discrete $\alpha$-order Rényi entropy:
$S^{(\alpha)}(w) \le \log_2 |\mathrm{supp}(w)|$. -/
theorem renyiEntropy_le_logb_support_card {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (hS : ∀ i, i ∉ S → w i = 0)
    (hSne : S.Nonempty) :
    renyiEntropy α w ≤ Real.logb 2 (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hSne.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hZ : ∑ i : ι, w i ≤ 0
  · rw [renyiEntropy_eq_zero_of_sum_le_zero α hZ]
    exact Real.logb_nonneg one_lt_two hcard_ge1
  · have hZpos : 0 < ∑ i : ι, w i := lt_of_not_ge hZ
    have hsumS : ∑ i ∈ S, (w i / ∑ j, w j) = 1 := by
      rw [← Finset.sum_div]
      have hsub : ∑ i ∈ S, w i = ∑ i : ι, w i :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hS i hi
      rw [hsub, div_self hZpos.ne']
    by_cases hα1 : α = 1
    · subst hα1
      rw [renyiEntropy_one_of_sum_pos hZpos]
      have hneg : -∑ i : ι, (w i / ∑ j, w j) * Real.logb 2 (w i / ∑ j, w j) =
          (∑ i ∈ S, Real.negMulLog (w i / ∑ j, w j)) / Real.log 2 := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        have hsub : ∑ i ∈ S, Real.negMulLog (w i / ∑ j, w j) / Real.log 2 =
            ∑ i : ι, Real.negMulLog (w i / ∑ j, w j) / Real.log 2 :=
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hS i hi]
        rw [hsub]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.negMulLog, Real.logb]
        ring
      rw [hneg]
      have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S)
        (w := fun _ => (S.card : ℝ)⁻¹) (p := fun i => w i / ∑ j, w j)
        (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        (fun i _ => div_nonneg (hw i) hZpos.le)
      simp only [smul_eq_mul, ← Finset.mul_sum, hsumS, mul_one] at hJ
      have hmul := mul_le_mul_of_nonneg_left hJ hcard_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul, Real.negMulLog, Real.log_inv] at hmul
      have hrhs : (S.card : ℝ) * (-(S.card : ℝ)⁻¹ * -Real.log (S.card : ℝ)) =
          Real.log (S.card : ℝ) := by
        field_simp
      rw [hrhs] at hmul
      rw [Real.logb]
      exact div_le_div_of_nonneg_right hmul hlog2_pos.le
    · rw [renyiEntropy_of_ne_one hα1 hZpos]
      have hpowS : ∑ i : ι, (w i / ∑ j, w j) ^ α = ∑ i ∈ S, (w i / ∑ j, w j) ^ α :=
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
          simp [hS i hi, Real.zero_rpow hα.ne']).symm
      rw [hpowS]
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · have h1α : 0 < 1 - α := sub_pos.mpr hlt
        have hconj : Real.HolderConjugate (1 / α) (1 / (1 - α)) := by
          rw [Real.holderConjugate_iff]
          refine ⟨(one_lt_div hα).mpr hlt, ?_⟩
          field_simp [hα.ne', h1α.ne']
          ring
        have hbound : ∑ i ∈ S, (w i / ∑ j, w j) ^ α ≤ (S.card : ℝ) ^ (1 - α) := by
          have hh := Real.inner_le_Lp_mul_Lq S (fun i => (w i / ∑ j, w j) ^ α) (fun _ => (1 : ℝ))
            hconj
          have hlhs_h : ∑ i ∈ S, (w i / ∑ j, w j) ^ α * 1 = ∑ i ∈ S, (w i / ∑ j, w j) ^ α := by
            simp
          have hr1 : ∑ i ∈ S, |(w i / ∑ j, w j) ^ α| ^ (1 / α) = 1 := by
            have hterm : ∀ i ∈ S, |(w i / ∑ j, w j) ^ α| ^ (1 / α) = w i / ∑ j, w j := fun i _ => by
              have hp0 : 0 ≤ w i / ∑ j, w j := div_nonneg (hw i) hZpos.le
              rw [abs_of_nonneg (Real.rpow_nonneg hp0 α), ← Real.rpow_mul hp0,
                mul_one_div_cancel hα.ne', Real.rpow_one]
            rw [Finset.sum_congr rfl hterm]
            exact hsumS
          have hr2 : ∑ _i ∈ S, |(1 : ℝ)| ^ (1 / (1 - α)) = (S.card : ℝ) := by
            simp
          rw [hlhs_h, hr1, hr2, Real.one_rpow, one_mul, one_div_one_div] at hh
          exact hh
        have hpos_sum : 0 < ∑ i ∈ S, (w i / ∑ j, w j) ^ α := by
          have hex : ∃ i ∈ S, 0 < w i := by
            by_contra hall; push Not at hall
            have : ∑ i ∈ S, w i ≤ 0 := Finset.sum_nonpos fun i hi => hall i hi
            have hsub : ∑ i ∈ S, w i = ∑ i : ι, w i :=
              Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hS i hi
            linarith
          obtain ⟨i, hiS, hi⟩ := hex
          exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (div_nonneg (hw j) hZpos.le) α)
            ⟨i, hiS, Real.rpow_pos_of_pos (div_pos hi hZpos) α⟩
        have hlog := Real.logb_le_logb_of_le one_lt_two hpos_sum hbound
        rw [Real.logb_rpow_eq_mul_logb_of_pos hcard_pos] at hlog
        calc
          (1 - α)⁻¹ * Real.logb 2 (∑ i ∈ S, (w i / ∑ j, w j) ^ α)
            ≤ (1 - α)⁻¹ * ((1 - α) * Real.logb 2 (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
          _ = Real.logb 2 (S.card : ℝ) := by field_simp [h1α.ne']
      · have h1α : 1 - α < 0 := sub_neg.mpr hgt
        have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ α) :=
          convexOn_rpow hgt.le
        have hJ := hconv.map_sum_le (t := S)
          (w := fun _ => (S.card : ℝ)⁻¹) (p := fun i => w i / ∑ j, w j)
          (fun _ _ => by positivity)
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
          (fun i _ => div_nonneg (hw i) hZpos.le)
        simp only [smul_eq_mul, ← Finset.mul_sum, hsumS, mul_one] at hJ
        have hbound : (S.card : ℝ) ^ (1 - α) ≤ ∑ i ∈ S, (w i / ∑ j, w j) ^ α := by
          have hmul := mul_le_mul_of_nonneg_left hJ hcard_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
          refine Eq.trans_le ?_ hmul
          rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le,
            Real.rpow_sub hcard_pos, Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hcard_pos.le]
        have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hcard_pos _) hbound
        rw [Real.logb_rpow_eq_mul_logb_of_pos hcard_pos] at hlog
        calc
          (1 - α)⁻¹ * Real.logb 2 (∑ i ∈ S, (w i / ∑ j, w j) ^ α)
            ≤ (1 - α)⁻¹ * ((1 - α) * Real.logb 2 (S.card : ℝ)) :=
              mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr h1α.le)
          _ = Real.logb 2 (S.card : ℝ) := by field_simp [h1α.ne']

/-- Full-domain cardinality upper bound $S^{(\alpha)}(w) \le \log_2 |\iota|$. -/
theorem renyiEntropy_le_logb_card {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} (hα : 0 < α)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    renyiEntropy α w ≤ Real.logb 2 (Fintype.card ι : ℝ) := by
  simpa using renyiEntropy_le_logb_support_card hα hw Finset.univ
    (fun _ h => absurd (Finset.mem_univ _) h) Finset.univ_nonempty

/-- Exact Rényi entropy of a uniform weight vector on a nonempty subset $S \subseteq \iota$:
$S^{(\alpha)} = \log_2 |S|$ for every $\alpha > 0$. -/
theorem renyiEntropy_uniform_on {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 < α)
    (S : Finset ι) (hSne : S.Nonempty) {c : ℝ} (hc : 0 < c) :
    renyiEntropy α (fun i => if i ∈ S then c else 0) = Real.logb 2 (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hZ : ∑ i : ι, (if i ∈ S then c else 0) = (S.card : ℝ) * c := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hZpos : 0 < ∑ i : ι, (if i ∈ S then c else 0) := by
    rw [hZ]; exact mul_pos hcard_pos hc
  have hdiv : ∀ i : ι, (if i ∈ S then c else 0) / ∑ j : ι, (if j ∈ S then c else 0) =
      if i ∈ S then (S.card : ℝ)⁻¹ else 0 := fun i => by
    rw [hZ]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; field_simp [hc.ne', hcard_pos.ne']
    · simp [hi]
  by_cases hα1 : α = 1
  · subst hα1
    rw [renyiEntropy_one_of_sum_pos hZpos]
    simp_rw [hdiv]
    have hsum : ∑ i : ι, (if i ∈ S then (S.card : ℝ)⁻¹ else 0) *
        Real.logb 2 (if i ∈ S then (S.card : ℝ)⁻¹ else 0) =
        ∑ _i ∈ S, (S.card : ℝ)⁻¹ * Real.logb 2 ((S.card : ℝ)⁻¹) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul,
      Real.logb_inv, neg_neg]
  · rw [renyiEntropy_of_ne_one hα1 hZpos]
    simp_rw [hdiv]
    have hsum : ∑ i : ι, (if i ∈ S then (S.card : ℝ)⁻¹ else 0) ^ α =
        (S.card : ℝ) ^ (1 - α) := by
      have hsub : ∑ i : ι, (if i ∈ S then (S.card : ℝ)⁻¹ else 0) ^ α =
          ∑ _i ∈ S, ((S.card : ℝ)⁻¹) ^ α := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi, Real.zero_rpow hα.ne']
      rw [hsub, Finset.sum_const, nsmul_eq_mul, Real.inv_rpow hcard_pos.le,
        Real.rpow_sub hcard_pos, Real.rpow_one, div_eq_mul_inv]
    rw [hsum, Real.logb_rpow_eq_mul_logb_of_pos hcard_pos]
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    field_simp [h1α]

/-- Every $\alpha$-order Rényi entropy ($\alpha > 0$) is at least half the order-2 Rényi entropy:
$S^{(\alpha)}(w) \ge \frac{1}{2} S^{(2)}(w)$. -/
theorem half_renyiEntropy_two_le {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    renyiEntropy 2 w / 2 ≤ renyiEntropy α w := by
  classical
  by_cases hZ : ∑ i : ι, w i ≤ 0
  · rw [renyiEntropy_eq_zero_of_sum_le_zero 2 hZ, renyiEntropy_eq_zero_of_sum_le_zero α hZ]
    norm_num
  · have hZpos : 0 < ∑ i : ι, w i := lt_of_not_ge hZ
    have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
    rw [renyiEntropy_of_ne_one h2ne1 hZpos]
    have h12 : ((1 : ℝ) - 2)⁻¹ = -1 := by norm_num
    rw [h12, neg_one_mul]
    have hp_sum : ∑ i : ι, w i / ∑ j, w j = 1 := by
      rw [← Finset.sum_div, div_self hZpos.ne']
    have hp0 : ∀ i, 0 ≤ w i / ∑ j, w j := fun i => div_nonneg (hw i) hZpos.le
    have hp1 : ∀ i, w i / ∑ j, w j ≤ 1 := fun i =>
      (div_le_one hZpos).mpr (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i))
    set S2 := ∑ i : ι, (w i / ∑ j, w j) ^ (2 : ℝ)
    have hsq_pos : 0 < S2 := by
      have hex : ∃ i, 0 < w i := by
        by_contra hall; push Not at hall
        have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hp0 j) 2)
        ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (div_pos hi hZpos) 2⟩
    have hsq_le1 : S2 ≤ 1 := by
      rw [← hp_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.rpow_two, sq]
      exact mul_le_of_le_one_right (hp0 i) (hp1 i)
    have hS2_nonneg : 0 ≤ -Real.logb 2 S2 :=
      neg_nonneg.mpr (Real.logb_nonpos one_lt_two hsq_pos.le hsq_le1)
    let S := Finset.univ.filter fun i : ι => 0 < w i
    have hSsum : ∑ i ∈ S, (w i / ∑ j, w j) = 1 := by
      rw [← hp_sum]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        have hle : w i ≤ 0 := not_lt.mp (by simpa [S] using hi)
        have heq : w i = 0 := le_antisymm hle (hw i)
        simp [heq]
    have hSsq : ∑ i ∈ S, (w i / ∑ j, w j) * (w i / ∑ j, w j) = S2 := by
      rw [Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i _ => by rw [Real.rpow_two, sq]
      · intro i _ hi
        have hle : w i ≤ 0 := not_lt.mp (by simpa [S] using hi)
        have heq : w i = 0 := le_antisymm hle (hw i)
        simp [heq]
    by_cases hα1 : α = 1
    · subst hα1
      rw [renyiEntropy_one_of_sum_pos hZpos]
      have hJ : ∑ i ∈ S, (w i / ∑ j, w j) * Real.log (w i / ∑ j, w j) ≤ Real.log S2 := by
        have hdiff : ∑ i ∈ S, (w i / ∑ j, w j) * Real.log ((w i / ∑ j, w j) / S2) ≤ 0 := by
          calc
            ∑ i ∈ S, (w i / ∑ j, w j) * Real.log ((w i / ∑ j, w j) / S2)
              ≤ ∑ i ∈ S, (w i / ∑ j, w j) * ((w i / ∑ j, w j) / S2 - 1) := by
                refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp0 i)
                exact Real.log_le_sub_one_of_pos
                  (div_pos (div_pos (by simpa [S] using hi) hZpos) hsq_pos)
            _ = (∑ i ∈ S, (w i / ∑ j, w j) * (w i / ∑ j, w j)) / S2 -
                ∑ i ∈ S, (w i / ∑ j, w j) := by
                rw [Finset.sum_div, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [hSsq, hSsum, div_self hsq_pos.ne', sub_self]
        have hsplit : ∑ i ∈ S, (w i / ∑ j, w j) * Real.log ((w i / ∑ j, w j) / S2) =
            (∑ i ∈ S, (w i / ∑ j, w j) * Real.log (w i / ∑ j, w j)) - Real.log S2 := by
          calc
            ∑ i ∈ S, (w i / ∑ j, w j) * Real.log ((w i / ∑ j, w j) / S2)
              = ∑ i ∈ S, ((w i / ∑ j, w j) * Real.log (w i / ∑ j, w j) -
                  (w i / ∑ j, w j) * Real.log S2) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Real.log_div (div_pos (by simpa [S] using hi) hZpos).ne' hsq_pos.ne', mul_sub]
            _ = (∑ i ∈ S, (w i / ∑ j, w j) * Real.log (w i / ∑ j, w j)) -
                (∑ i ∈ S, (w i / ∑ j, w j)) * Real.log S2 := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
            _ = (∑ i ∈ S, (w i / ∑ j, w j) * Real.log (w i / ∑ j, w j)) - Real.log S2 := by
                rw [hSsum, one_mul]
        linarith
      have hSlog : ∑ i ∈ S, (w i / ∑ j, w j) * Real.log (w i / ∑ j, w j) =
          ∑ i : ι, (w i / ∑ j, w j) * Real.log (w i / ∑ j, w j) :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
          have hle : w i ≤ 0 := not_lt.mp (by simpa [S] using hi)
          have heq : w i = 0 := le_antisymm hle (hw i)
          simp [heq]
      rw [hSlog] at hJ
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hH_ge : -Real.logb 2 S2 ≤
          -∑ i : ι, (w i / ∑ j, w j) * Real.logb 2 (w i / ∑ j, w j) := by
        simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hJ hlog2.le)
      linarith
    · rw [renyiEntropy_of_ne_one hα1 hZpos]
      rcases lt_or_gt_of_ne hα1 with hαlt1 | hαgt1
      · have hp_gt1 : (1 : ℝ) < 2 - α := by linarith
        have hconj : Real.HolderConjugate (2 - α) ((2 - α) / (1 - α)) := by
          rw [Real.holderConjugate_iff]
          refine ⟨hp_gt1, ?_⟩
          have h1 : 2 - α ≠ 0 := by linarith
          have h2 : 1 - α ≠ 0 := by linarith
          field_simp [h1, h2]
          ring
        have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
          (fun i : ι => (w i / ∑ j, w j) ^ (α / (2 - α)))
          (fun i : ι => (w i / ∑ j, w j) ^ (2 * (1 - α) / (2 - α))) hconj
        have hlhs_eq : ∑ i : ι,
            (w i / ∑ j, w j) ^ (α / (2 - α)) * (w i / ∑ j, w j) ^ (2 * (1 - α) / (2 - α)) =
            1 := by
          have hterm : ∀ i : ι,
              (w i / ∑ j, w j) ^ (α / (2 - α)) * (w i / ∑ j, w j) ^ (2 * (1 - α) / (2 - α)) =
                w i / ∑ j, w j := fun i => by
            rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
            · rw [← h0, Real.zero_rpow (div_ne_zero hα.ne' (by linarith)), zero_mul]
            · rw [← Real.rpow_add hpos]
              have hexp : α / (2 - α) + 2 * (1 - α) / (2 - α) = 1 := by
                have hne : 2 - α ≠ 0 := by linarith
                field_simp [hne]; ring
              rw [hexp, Real.rpow_one]
          simp_rw [hterm]
          exact hp_sum
        have hrhs1 : ∑ i : ι, |(w i / ∑ j, w j) ^ (α / (2 - α))| ^ (2 - α) =
            ∑ i : ι, (w i / ∑ j, w j) ^ α := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (hp0 i) _), ← Real.rpow_mul (hp0 i)]
          congr 1
          have hne : 2 - α ≠ 0 := by linarith
          field_simp [hne]
        have hrhs2 : ∑ i : ι, |(w i / ∑ j, w j) ^ (2 * (1 - α) / (2 - α))| ^
            ((2 - α) / (1 - α)) = S2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (hp0 i) _), ← Real.rpow_mul (hp0 i)]
          congr 1
          have h1 : 2 - α ≠ 0 := by linarith
          have h2 : 1 - α ≠ 0 := by linarith
          field_simp [h1, h2]
        rw [hlhs_eq, hrhs1, hrhs2] at hholder
        have hsumα_nonneg : 0 ≤ ∑ i : ι, (w i / ∑ j, w j) ^ α :=
          Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hp0 i) α
        have hpow_both := Real.rpow_le_rpow zero_le_one hholder (by linarith : (0 : ℝ) ≤ 2 - α)
        rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hsumα_nonneg _)
          (Real.rpow_nonneg hsq_pos.le _), ← Real.rpow_mul hsumα_nonneg,
          ← Real.rpow_mul hsq_pos.le] at hpow_both
        have hex1 : 1 / (2 - α) * (2 - α) = 1 := one_div_mul_cancel (by linarith)
        have hex2 : 1 / ((2 - α) / (1 - α)) * (2 - α) = 1 - α := by
          have h1 : 2 - α ≠ 0 := by linarith
          have h2 : 1 - α ≠ 0 := by linarith
          field_simp [h1, h2]
        rw [hex1, hex2, Real.rpow_one] at hpow_both
        have hS2_le : S2 ^ (α - 1) ≤ ∑ i : ι, (w i / ∑ j, w j) ^ α := by
          have hpos2 : 0 < S2 ^ (1 - α) := Real.rpow_pos_of_pos hsq_pos _
          have hdiv := (div_le_iff₀ hpos2).mpr
            (by linarith : 1 ≤ (∑ i : ι, (w i / ∑ j, w j) ^ α) * S2 ^ (1 - α))
          refine Eq.trans_le ?_ hdiv
          rw [one_div, ← Real.rpow_neg hsq_pos.le]
          congr 1; ring
        have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hsq_pos _) hS2_le
        rw [Real.logb_rpow_eq_mul_logb_of_pos hsq_pos] at hlog
        have h1α : 0 < 1 - α := sub_pos.mpr hαlt1
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
        have hlhs : (1 - α)⁻¹ * ((α - 1) * Real.logb 2 S2) = -Real.logb 2 S2 := by
          have hne : 1 - α ≠ 0 := h1α.ne'
          field_simp [hne]; ring
        rw [hlhs] at hmul
        linarith
      · -- α > 1: max_i p_i ≤ √S2, so ∑ p_i^α ≤ S2^((α - 1)/2)
        have hmax_le : ∀ i, w i / ∑ j, w j ≤ S2 ^ ((2 : ℝ)⁻¹) := fun i => by
          have hsq : (w i / ∑ j, w j) ^ (2 : ℝ) ≤ S2 :=
            Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp0 j) 2) (Finset.mem_univ i)
          calc
            w i / ∑ j, w j = ((w i / ∑ j, w j) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
              rw [← Real.rpow_mul (hp0 i)]; norm_num
            _ ≤ S2 ^ ((2 : ℝ)⁻¹) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (hp0 i) 2) hsq (by norm_num)
        have hpow_le : ∑ i : ι, (w i / ∑ j, w j) ^ α ≤ S2 ^ ((α - 1) / 2) := by
          calc
            ∑ i : ι, (w i / ∑ j, w j) ^ α
              = ∑ i : ι, (w i / ∑ j, w j) * (w i / ∑ j, w j) ^ (α - 1) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
                · rw [← h0, Real.zero_rpow hα.ne', zero_mul]
                · rw [← Real.rpow_one_add' hpos.le (by linarith)]
                  congr 1; ring
            _ ≤ ∑ i : ι, (w i / ∑ j, w j) * (S2 ^ ((2 : ℝ)⁻¹)) ^ (α - 1) := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (hp0 i) (hmax_le i) (by linarith)) (hp0 i)
            _ = (S2 ^ ((2 : ℝ)⁻¹)) ^ (α - 1) := by rw [← Finset.sum_mul, hp_sum, one_mul]
            _ = S2 ^ ((α - 1) / 2) := by rw [← Real.rpow_mul hsq_pos.le]; congr 1; ring
        have hαpos_sum : 0 < ∑ i : ι, (w i / ∑ j, w j) ^ α := by
          have hex : ∃ i, 0 < w i := by
            by_contra hall; push Not at hall
            have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
            linarith
          obtain ⟨i, hi⟩ := hex
          exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hp0 j) α)
            ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (div_pos hi hZpos) α⟩
        have hlog := Real.logb_le_logb_of_le one_lt_two hαpos_sum hpow_le
        rw [Real.logb_rpow_eq_mul_logb_of_pos hsq_pos] at hlog
        have h1α : 1 - α < 0 := sub_neg.mpr hαgt1
        have hmul := mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr h1α.le)
        refine le_trans ?_ hmul
        have : (1 - α)⁻¹ * ((α - 1) / 2 * Real.logb 2 S2) = -Real.logb 2 S2 / 2 := by
          have hne : 1 - α ≠ 0 := h1α.ne
          field_simp [hne]; ring
        rw [this]

/-- Bridge between `renyiEntropy 1` and `Cslib.Probability.PMF.entropy` for a finite `PMF`. -/
theorem renyiEntropy_one_eq_pmf_entropy {ι : Type*} [Fintype ι] (p : PMF ι) :
    renyiEntropy 1 (fun i => (p i).toReal) = Cslib.Probability.PMF.entropy p := by
  have hsum : ∑ i : ι, (p i).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
  have hpos : 0 < ∑ i : ι, (p i).toReal := by rw [hsum]; norm_num
  rw [renyiEntropy_one_of_sum_pos hpos, hsum, Cslib.Probability.PMF.entropy_eq_sum]
  simp only [div_one, Real.logb, Real.negMulLog, neg_mul, Finset.sum_neg_distrib,
    ← mul_div_assoc, ← Finset.sum_div, neg_div]

end Papers.arxiv_2608_02325
