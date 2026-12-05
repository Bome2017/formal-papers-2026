module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.EGamma

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total Variation and $\ell_r / \ell_\infty$ Optimality under $\varepsilon$-LDP

This module formalizes total variation (`ProbabilityTheory.finTvDist`) contraction and optimal
binary randomized response for $\ell_r$ ($1 \le r < \infty$) and $\ell_\infty$ (`PiLp`) output
distances under pure $\varepsilon$-local differential privacy:

1. **Total variation bridges and contraction**:
   `Papers.arxiv_2606_07443.finTvDist_eq_eGammaDiv_one`,
   `Papers.arxiv_2606_07443.finTvDist_eq_hockeyStickDivReal_one`, and
   `Papers.arxiv_2606_07443.finTvDist_pushforward_le`.
2. **$\ell_r / \ell_\infty$ (`PiLp`) upper bounds and binary RR tightness**:
   `Papers.arxiv_2606_07443.piLp_norm_ofReal_eq_rpow`,
   `Papers.arxiv_2606_07443.piLp_norm_sub_pushforward_le`,
   `Papers.arxiv_2606_07443.piLp_top_norm_sub_pushforward_le`,
   `Papers.arxiv_2606_07443.genBinaryMech_one_attains_piLp_norm`, and
   `Papers.arxiv_2606_07443.genBinaryMech_one_attains_piLp_top_norm`.

## Main declarations

- `Papers.arxiv_2606_07443.finTvDist_eq_eGammaDiv_one`,
  `Papers.arxiv_2606_07443.finTvDist_eq_hockeyStickDivReal_one`,
  `Papers.arxiv_2606_07443.finTvDist_pushforward_le`: identification of
  `ProbabilityTheory.finTvDist` with $E_1$ / `InformationTheory.hockeyStickDivReal 1` and
  Dobrushin-type TV contraction $d_{\mathrm{TV}}(Q^\top p, Q^\top q) \le \tanh(\varepsilon / 2)\,
  d_{\mathrm{TV}}(p, q)$.
- `Papers.arxiv_2606_07443.piLp_norm_ofReal_eq_rpow`,
  `Papers.arxiv_2606_07443.piLp_norm_sub_pushforward_le`,
  `Papers.arxiv_2606_07443.piLp_top_norm_sub_pushforward_le`,
  `Papers.arxiv_2606_07443.genBinaryMech_one_attains_piLp_norm`,
  `Papers.arxiv_2606_07443.genBinaryMech_one_attains_piLp_top_norm`: upper bounds and exact
  binary randomized response attainment (`genBinaryMech ε 1 p q`) for `PiLp (ENNReal.ofReal r)`
  ($1 \le r < \infty$) and `PiLp ⊤`.

## Source correspondence

From `arXiv:2606.07443v1` (`sections/03_main_results.tex`,
Section 3.4), proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

section LrDistanceOptimality

variable {X Y : Type*}

/-- For probability distributions $p, q$, canonical `ProbabilityTheory.finTvDist p q` agrees with
$E_1(p \| q)$. -/
theorem finTvDist_eq_eGammaDiv_one [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    finTvDist p q = eGammaDiv 1 p q := by
  have hsum0 : ∑ x : X, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have hpos_neg :
      ∑ x : X, max 0 (p x - q x) = ∑ x : X, max 0 (q x - p x) := by
    have hdiff :
        ∑ x : X, (max 0 (p x - q x) - max 0 (q x - p x)) = 0 := by
      have hcongr : ∀ x : X, max 0 (p x - q x) - max 0 (q x - p x) = p x - q x := by
        intro x
        rcases le_total (p x) (q x) with h | h
        · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
          ring
        · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
          ring
      simp_rw [hcongr, hsum0]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have habs :
      ∑ x : X, |p x - q x| = 2 * ∑ x : X, max 0 (p x - q x) := by
    have hcongr : ∀ x : X, |p x - q x| = max 0 (p x - q x) + max 0 (q x - p x) := by
      intro x
      rcases le_total (p x) (q x) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr h),
          max_eq_right (sub_nonneg.mpr h)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h),
          max_eq_left (sub_nonpos.mpr h)]
        ring
    simp_rw [hcongr, Finset.sum_add_distrib, hpos_neg]
    ring
  rw [finTvDist_apply, habs, eGammaDiv_def]
  simp only [one_mul]
  ring

/-- For probability distributions $p, q$, `ProbabilityTheory.finTvDist p q` coincides with
`InformationTheory.hockeyStickDivReal 1` on their induced `PMF` measures. -/
theorem finTvDist_eq_hockeyStickDivReal_one [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    finTvDist p q =
      InformationTheory.hockeyStickDivReal 1 hp.toPMF.toMeasure hq.toPMF.toMeasure := by
  rw [finTvDist_eq_eGammaDiv_one hp hq, eGammaDiv_eq_hockeyStickDivReal le_rfl hp hq]

private lemma exp_sub_one_div_exp_add_one_eq_tanh (ε : ℝ) :
    (Real.exp ε - 1) / (Real.exp ε + 1) = Real.tanh (ε / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp_pos : 0 < Real.exp (ε / 2) := Real.exp_pos (ε / 2)
  have hexp2 : Real.exp (ε / 2) ^ 2 = Real.exp ε := by
    rw [sq, ← Real.exp_add, add_halves]
  have hneg : Real.exp (-(ε / 2)) = (Real.exp (ε / 2))⁻¹ := Real.exp_neg (ε / 2)
  rw [hneg]
  field_simp [hexp_pos.ne']
  rw [hexp2]
  ring

/-- Total-variation contraction for $\varepsilon$-LDP channels:
$d_{\mathrm{TV}}(Q^\top p, Q^\top q) \le \tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$. -/
theorem finTvDist_pushforward_le [Fintype X] [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) :
    finTvDist (pushforwardDist Q p) (pushforwardDist Q q) ≤
      Real.tanh (ε / 2) * finTvDist p q := by
  rw [mem_ldpChannelSet_iff] at hQ
  have hp' := isProbDist_pushforwardDist hp hQ.1
  have hq' := isProbDist_pushforwardDist hq hQ.1
  rw [finTvDist_eq_eGammaDiv_one hp' hq', finTvDist_eq_eGammaDiv_one hp hq]
  have hbound := eGammaDiv_pushforward_le hε le_rfl hp hq (mem_ldpChannelSet_iff.mpr hQ)
  have htanh_nonneg : 0 ≤ Real.tanh (ε / 2) := by
    rw [← exp_sub_one_div_exp_add_one_eq_tanh]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by positivity)
  have hmax :
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv 1 p q +
        (1 - 1) / (Real.exp ε + 1)) =
        Real.tanh (ε / 2) * eGammaDiv 1 p q := by
    rw [sub_self, zero_div, add_zero, exp_sub_one_div_exp_add_one_eq_tanh]
    exact max_eq_right (mul_nonneg htanh_nonneg (eGammaDiv_nonneg 1 p q))
  rwa [hmax] at hbound

private lemma sum_rpow_le_sum_rpow_of_one_le {ι : Type*} (S : Finset ι) {a : ι → ℝ} {r : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hr : 1 ≤ r) :
    ∑ i ∈ S, (a i) ^ r ≤ (∑ i ∈ S, a i) ^ r := by
  set m : ℝ := ∑ i ∈ S, a i
  have hm_nonneg : 0 ≤ m := Finset.sum_nonneg ha
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · have hzero : ∀ i ∈ S, a i = 0 := by
      intro i hi
      exact le_antisymm (le_trans (Finset.single_le_sum ha hi) hm0.symm.le) (ha i hi)
    have hsum0 : ∑ i ∈ S, (a i) ^ r = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.zero_rpow hr_pos.ne']
    rw [hsum0, ← hm0, Real.zero_rpow hr_pos.ne']
  · have hterm : ∀ i ∈ S, (a i / m) ^ r ≤ a i / m := by
      intro i hi
      have h0 : 0 ≤ a i / m := div_nonneg (ha i hi) hm_pos.le
      have h1 : a i / m ≤ 1 :=
        (div_le_one hm_pos).mpr (Finset.single_le_sum ha hi)
      exact Real.rpow_le_self_of_le_one h0 h1 hr
    have hsum_le : ∑ i ∈ S, (a i / m) ^ r ≤ ∑ i ∈ S, a i / m := Finset.sum_le_sum hterm
    have hsum1 : ∑ i ∈ S, a i / m = 1 := by
      rw [← Finset.sum_div, div_self hm_pos.ne']
    have hscale : ∑ i ∈ S, (a i / m) ^ r = (∑ i ∈ S, (a i) ^ r) / m ^ r := by
      rw [Finset.sum_congr rfl (fun i hi ↦ Real.div_rpow (ha i hi) hm_pos.le r), ← Finset.sum_div]
    rw [hsum1, hscale, div_le_one (Real.rpow_pos_of_pos hm_pos r)] at hsum_le
    exact hsum_le

/-- Coordinate sum formula for the `PiLp (ENNReal.ofReal r)` norm on $Y \to \mathbb{R}$ when
$1 \le r$. -/
lemma piLp_norm_ofReal_eq_rpow [Fintype Y] {r : ℝ} (hr : 1 ≤ r) (v : Y → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal r) v‖ = (∑ y : Y, |v y| ^ r) ^ (1 / r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr_pos : 0 < (ENNReal.ofReal r).toReal := by
    rw [ENNReal.toReal_ofReal hr0]
    exact zero_lt_one.trans_le hr
  rw [PiLp.norm_eq_sum hr_pos, ENNReal.toReal_ofReal hr0]
  simp_rw [Real.norm_eq_abs]

/-- $\ell_r$ upper bound ($1 \le r < \infty$) on `PiLp (ENNReal.ofReal r)`: for every
$\varepsilon$-LDP channel $Q$,
$\|Q^\top p - Q^\top q\|_r \le 2^{1/r} \tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$. -/
theorem piLp_norm_sub_pushforward_le [Fintype X] [Fintype Y] {ε r : ℝ}
    (hε : 0 ≤ ε) (hr : 1 ≤ r) {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) :
    ‖WithLp.toLp (ENNReal.ofReal r) (pushforwardDist Q p - pushforwardDist Q q)‖ ≤
      (2 : ℝ) ^ (1 / r) * Real.tanh (ε / 2) * finTvDist p q := by
  classical
  have hQ_mem := mem_ldpChannelSet_iff.mp hQ
  set u := pushforwardDist Q p
  set v := pushforwardDist Q q
  have hu : IsProbDist u := isProbDist_pushforwardDist hp hQ_mem.1
  have hv : IsProbDist v := isProbDist_pushforwardDist hq hQ_mem.1
  set m := finTvDist u v
  have hm_nonneg : 0 ≤ m := finTvDist_nonneg u v
  let Ypos : Finset Y := Finset.univ.filter (fun y : Y ↦ v y ≤ u y)
  have hYpos_sum : ∑ y ∈ Ypos, |u y - v y| = m := by
    have hcongr : ∑ y ∈ Ypos, |u y - v y| = ∑ y ∈ Ypos, (u y - v y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hy).2)
    have he := eGammaDiv_eq_npThreshold 1 u v
    simp only [one_mul] at he
    change eGammaDiv 1 u v = ∑ y ∈ Ypos, u y - ∑ y ∈ Ypos, v y at he
    rw [hcongr, Finset.sum_sub_distrib, ← he]
    exact (finTvDist_eq_eGammaDiv_one hu hv).symm
  have hYneg_sum : ∑ y ∈ Yposᶜ, |u y - v y| = m := by
    have hcongr : ∑ y ∈ Yposᶜ, |u y - v y| = ∑ y ∈ Yposᶜ, (v y - u y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hlt : u y < v y := by
        simpa [Ypos, Finset.mem_compl, Finset.mem_filter] using hy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    have hcompl :
        ∑ y ∈ Yposᶜ, (v y - u y) = -(∑ y ∈ Yposᶜ, u y - ∑ y ∈ Yposᶜ, v y) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hcompl_eq := sum_compl_npThreshold_eq 1 hu hv
    simp only [one_mul, sub_self, zero_sub] at hcompl_eq
    change ∑ y ∈ Yposᶜ, u y - ∑ y ∈ Yposᶜ, v y = -eGammaDiv 1 u v at hcompl_eq
    rw [hcongr, hcompl, hcompl_eq, neg_neg]
    exact (finTvDist_eq_eGammaDiv_one hu hv).symm
  have hpow_pos : ∑ y ∈ Ypos, |u y - v y| ^ r ≤ m ^ r := by
    calc
      ∑ y ∈ Ypos, |u y - v y| ^ r ≤ (∑ y ∈ Ypos, |u y - v y|) ^ r :=
        sum_rpow_le_sum_rpow_of_one_le Ypos (fun _ _ ↦ abs_nonneg _) hr
      _ = m ^ r := by rw [hYpos_sum]
  have hpow_neg : ∑ y ∈ Yposᶜ, |u y - v y| ^ r ≤ m ^ r := by
    calc
      ∑ y ∈ Yposᶜ, |u y - v y| ^ r ≤ (∑ y ∈ Yposᶜ, |u y - v y|) ^ r :=
        sum_rpow_le_sum_rpow_of_one_le Yposᶜ (fun _ _ ↦ abs_nonneg _) hr
      _ = m ^ r := by rw [hYneg_sum]
  have hpow_total : ∑ y : Y, |(u - v) y| ^ r ≤ 2 * m ^ r := by
    have hsplit :
        ∑ y : Y, |(u - v) y| ^ r =
          ∑ y ∈ Ypos, |u y - v y| ^ r + ∑ y ∈ Yposᶜ, |u y - v y| ^ r := by
      simpa [Pi.sub_apply] using
        (Finset.sum_add_sum_compl Ypos (fun y ↦ |u y - v y| ^ r)).symm
    rw [hsplit]
    linarith
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hnorm_le : ‖WithLp.toLp (ENNReal.ofReal r) (u - v)‖ ≤ (2 : ℝ) ^ (1 / r) * m := by
    rw [piLp_norm_ofReal_eq_rpow hr]
    calc
      (∑ y : Y, |(u - v) y| ^ r) ^ (1 / r) ≤ (2 * m ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
          hpow_total (one_div_nonneg.mpr hr_pos.le)
      _ = (2 : ℝ) ^ (1 / r) * (m ^ r) ^ (1 / r) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hm_nonneg r)
      _ = (2 : ℝ) ^ (1 / r) * m := by
        rw [← Real.rpow_mul hm_nonneg, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  calc
    ‖WithLp.toLp (ENNReal.ofReal r) (u - v)‖ ≤ (2 : ℝ) ^ (1 / r) * m := hnorm_le
    _ ≤ (2 : ℝ) ^ (1 / r) * (Real.tanh (ε / 2) * finTvDist p q) :=
      mul_le_mul_of_nonneg_left (finTvDist_pushforward_le hε hp hq hQ)
        (Real.rpow_nonneg (by norm_num) (1 / r))
    _ = (2 : ℝ) ^ (1 / r) * Real.tanh (ε / 2) * finTvDist p q := by ring

/-- $\ell_\infty$ upper bound on `PiLp ⊤`: for every $\varepsilon$-LDP channel $Q$ into a
nonempty finite alphabet $Y$,
$\|Q^\top p - Q^\top q\|_\infty \le \tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$. -/
theorem piLp_top_norm_sub_pushforward_le [Fintype X] [Fintype Y] [Nonempty Y] {ε : ℝ}
    (hε : 0 ≤ ε) {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (pushforwardDist Q p - pushforwardDist Q q)‖ ≤
      Real.tanh (ε / 2) * finTvDist p q := by
  have hQ_mem := mem_ldpChannelSet_iff.mp hQ
  set u := pushforwardDist Q p
  set v := pushforwardDist Q q
  have hu : IsProbDist u := isProbDist_pushforwardDist hp hQ_mem.1
  have hv : IsProbDist v := isProbDist_pushforwardDist hq hQ_mem.1
  have hpt : ∀ y : Y, |u y - v y| ≤ finTvDist u v := by
    intro y
    rcases le_total (v y) (u y) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), finTvDist_eq_eGammaDiv_one hu hv, eGammaDiv_def]
      calc
        u y - v y = max 0 (u y - 1 * v y) := by
          rw [one_mul, max_eq_right (sub_nonneg.mpr hle)]
        _ ≤ ∑ y' : Y, max 0 (u y' - 1 * v y') :=
          Finset.single_le_sum (f := fun y' : Y ↦ max 0 (u y' - 1 * v y'))
            (fun _ _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ y)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), finTvDist_comm u v,
        finTvDist_eq_eGammaDiv_one hv hu, eGammaDiv_def]
      calc
        v y - u y = max 0 (v y - 1 * u y) := by
          rw [one_mul, max_eq_right (sub_nonneg.mpr hle)]
        _ ≤ ∑ y' : Y, max 0 (v y' - 1 * u y') :=
          Finset.single_le_sum (f := fun y' : Y ↦ max 0 (v y' - 1 * u y'))
            (fun _ _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ y)
  rw [PiLp.norm_eq_ciSup]
  have hsup : ⨆ y : Y, ‖(u - v) y‖ ≤ finTvDist u v :=
    ciSup_le fun y ↦ by simpa [Real.norm_eq_abs, Pi.sub_apply] using hpt y
  exact hsup.trans (finTvDist_pushforward_le hε hp hq hQ)

private lemma genBinaryMech_one_pushforward_sub [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    let Q := genBinaryMech ε 1 p q
    let a := Real.tanh (ε / 2) * finTvDist p q
    0 ≤ a ∧
      (pushforwardDist Q p - pushforwardDist Q q) 0 = a ∧
      (pushforwardDist Q p - pushforwardDist Q q) 1 = -a := by
  classical
  set Q := genBinaryMech ε 1 p q
  set a := Real.tanh (ε / 2) * finTvDist p q
  have htanh_nonneg : 0 ≤ Real.tanh (ε / 2) := by
    rw [← exp_sub_one_div_exp_add_one_eq_tanh]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by positivity)
  have ha_nonneg : 0 ≤ a := mul_nonneg htanh_nonneg (finTvDist_nonneg p q)
  set S := Finset.univ.filter (fun x : X ↦ q x ≤ p x)
  have hden_ne : 1 + Real.exp ε ≠ 0 := by positivity
  have h0 : (pushforwardDist Q p - pushforwardDist Q q) 0 = a := by
    rw [Pi.sub_apply, pushforwardDist_apply, pushforwardDist_apply, ← Finset.sum_sub_distrib]
    have hcongr :
        ∑ x : X, (p x * Q x 0 - q x * Q x 0) = ∑ x : X, (p x - q x) * Q x 0 :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hcongr, ← Finset.sum_add_sum_compl S (fun x ↦ (p x - q x) * Q x 0)]
    have hS_sum :
        ∑ x ∈ S, (p x - q x) * Q x 0 =
          (Real.exp ε / (1 + Real.exp ε)) * eGammaDiv 1 p q := by
      have hc :
          ∑ x ∈ S, (p x - q x) * Q x 0 =
            ∑ x ∈ S, (p x - q x) * (Real.exp ε / (1 + Real.exp ε)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : 1 * q x ≤ p x := by
          rw [one_mul]
          exact (Finset.mem_filter.mp hx).2
        rw [show Q x 0 = genBinaryMech ε 1 p q x 0 from rfl,
          genBinaryMech_apply_zero, ite_eq_left hx']
      have he := eGammaDiv_eq_npThreshold 1 p q
      simp only [one_mul] at he
      rw [hc, ← Finset.sum_mul, Finset.sum_sub_distrib, ← he, mul_comm]
    have hSc_sum :
        ∑ x ∈ Sᶜ, (p x - q x) * Q x 0 =
          (1 / (1 + Real.exp ε)) * (-eGammaDiv 1 p q) := by
      have hc :
          ∑ x ∈ Sᶜ, (p x - q x) * Q x 0 =
            ∑ x ∈ Sᶜ, (p x - q x) * (1 / (1 + Real.exp ε)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : ¬ 1 * q x ≤ p x := by
          rw [one_mul]
          simpa [S, Finset.mem_compl, Finset.mem_filter] using hx
        rw [show Q x 0 = genBinaryMech ε 1 p q x 0 from rfl,
          genBinaryMech_apply_zero, ite_eq_right hx']
      have hcomp := sum_compl_npThreshold_eq 1 hp hq
      simp only [one_mul, sub_self, zero_sub] at hcomp
      rw [hc, ← Finset.sum_mul, Finset.sum_sub_distrib, hcomp, mul_comm]
    rw [hS_sum, hSc_sum]
    dsimp only [a]
    rw [finTvDist_eq_eGammaDiv_one hp hq, ← exp_sub_one_div_exp_add_one_eq_tanh]
    field_simp [hden_ne]
    ring
  have h1 : (pushforwardDist Q p - pushforwardDist Q q) 1 = -a := by
    have hQ_mem := mem_ldpChannelSet_iff.mp (genBinaryMech_mem_ldpChannelSet hε 1 p q)
    have hsum0 : ∑ j : Fin 2, pushforwardDist Q p j = 1 :=
      (isProbDist_pushforwardDist hp hQ_mem.1).sum_eq_one
    have hsum1 : ∑ j : Fin 2, pushforwardDist Q q j = 1 :=
      (isProbDist_pushforwardDist hq hQ_mem.1).sum_eq_one
    rw [Fin.sum_univ_two] at hsum0 hsum1
    have hsub0 : (pushforwardDist Q p - pushforwardDist Q q) 0 =
        pushforwardDist Q p 0 - pushforwardDist Q q 0 := rfl
    have hsub1 : (pushforwardDist Q p - pushforwardDist Q q) 1 =
        pushforwardDist Q p 1 - pushforwardDist Q q 1 := rfl
    linarith
  exact ⟨ha_nonneg, h0, h1⟩

/-- Tightness for $\ell_r$ distance ($1 \le r < \infty$) in `PiLp (ENNReal.ofReal r)`: binary
randomized response `genBinaryMech ε 1 p q` attains the upper bound
$2^{1/r} \tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$. -/
theorem genBinaryMech_one_attains_piLp_norm [Fintype X] {ε r : ℝ} (hε : 0 ≤ ε) (hr : 1 ≤ r)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ‖WithLp.toLp (ENNReal.ofReal r)
        (pushforwardDist (genBinaryMech ε 1 p q) p -
          pushforwardDist (genBinaryMech ε 1 p q) q)‖ =
      (2 : ℝ) ^ (1 / r) * Real.tanh (ε / 2) * finTvDist p q := by
  obtain ⟨ha, h0, h1⟩ := genBinaryMech_one_pushforward_sub hε hp hq
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [piLp_norm_ofReal_eq_rpow hr, Fin.sum_univ_two, h0, h1, abs_neg, abs_of_nonneg ha]
  calc
    ((Real.tanh (ε / 2) * finTvDist p q) ^ r +
        (Real.tanh (ε / 2) * finTvDist p q) ^ r) ^ (1 / r) =
        ((2 : ℝ) * (Real.tanh (ε / 2) * finTvDist p q) ^ r) ^ (1 / r) := by ring_nf
    _ = (2 : ℝ) ^ (1 / r) * ((Real.tanh (ε / 2) * finTvDist p q) ^ r) ^ (1 / r) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg ha r)
    _ = (2 : ℝ) ^ (1 / r) * (Real.tanh (ε / 2) * finTvDist p q) := by
        rw [← Real.rpow_mul ha, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    _ = (2 : ℝ) ^ (1 / r) * Real.tanh (ε / 2) * finTvDist p q := by ring

/-- Tightness for $\ell_\infty$ distance in `PiLp ⊤`: binary randomized response
`genBinaryMech ε 1 p q` attains the upper bound $\tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$. -/
theorem genBinaryMech_one_attains_piLp_top_norm [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞)
        (pushforwardDist (genBinaryMech ε 1 p q) p -
          pushforwardDist (genBinaryMech ε 1 p q) q)‖ =
      Real.tanh (ε / 2) * finTvDist p q := by
  obtain ⟨ha, h0, h1⟩ := genBinaryMech_one_pushforward_sub hε hp hq
  rw [PiLp.norm_eq_ciSup]
  apply le_antisymm
  · refine ciSup_le fun j ↦ ?_
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · dsimp only; rw [Real.norm_eq_abs, h0, abs_of_nonneg ha]
    · dsimp only; rw [Real.norm_eq_abs, h1, abs_neg, abs_of_nonneg ha]
  · calc
      Real.tanh (ε / 2) * finTvDist p q =
          ‖(pushforwardDist (genBinaryMech ε 1 p q) p -
            pushforwardDist (genBinaryMech ε 1 p q) q) 0‖ := by
        rw [Real.norm_eq_abs, h0, abs_of_nonneg ha]
      _ ≤ ⨆ j : Fin 2, ‖(WithLp.toLp (⊤ : ℝ≥0∞)
            (pushforwardDist (genBinaryMech ε 1 p q) p -
              pushforwardDist (genBinaryMech ε 1 p q) q)) j‖ :=
        le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun j : Fin 2 ↦
          ‖(WithLp.toLp (⊤ : ℝ≥0∞)
            (pushforwardDist (genBinaryMech ε 1 p q) p -
              pushforwardDist (genBinaryMech ε 1 p q) q)) j‖))) (0 : Fin 2)

end LrDistanceOptimality

end Papers.arxiv_2606_07443
