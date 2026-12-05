module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Bound Recurrence Asymptotics for the Parking Permit Problem

This module defines the lower-bound recurrence `S_K` and formalizes Lemma 6
(`lem:recurrenceproperty`) from Coester and Turoczy's *Primal-Dual Online Algorithms for the
Parking Permit Problem* (`arXiv:2607.08262`):
`S_1 = 1`, `S_{K+1} = S_K + S_K / (exp(S_K) - 1)`, and `S_K = ln K + ln ln K + o(1)` as `K → ∞`.

## Main definitions

* `Papers.arxiv_2607_08262.lowerBoundSeq`: the sequence `S_K` defined by `S_1 = 1` and
  `S_{K+1} = S_K + S_K / (exp(S_K) - 1)`.

## Main results

* `Papers.arxiv_2607_08262.lowerBoundSeq_two`: `S_2 = e / (e - 1)` (the ski-rental constant).
* `Papers.arxiv_2607_08262.tendsto_lowerBoundSeq_sub`: Lemma 6 (`lem:recurrenceproperty`),
  showing `S_K - (ln K + ln ln K) → 0` as `K → ∞`.
* `Papers.arxiv_2607_08262.lowerBoundSeq_isLittleO`: `Asymptotics.IsLittleO` form of Lemma 6.
-/

public section

namespace Papers.arxiv_2607_08262

open scoped BigOperators
open Filter Topology

/-- Lower-bound recurrence `S_K` for randomized/fractional PPP:
`S_1 = 1` and `S_{K+1} = S_K + S_K / (exp(S_K) - 1)` for `K ≥ 1` (with `S_0 = 0`). -/
noncomputable def lowerBoundSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      let s := lowerBoundSeq (n + 1)
      s + s / (Real.exp s - 1)

theorem lowerBoundSeq_one : lowerBoundSeq 1 = 1 := by rfl

theorem lowerBoundSeq_succ {K : ℕ} (hK : 1 ≤ K) :
    lowerBoundSeq (K + 1) =
      lowerBoundSeq K + lowerBoundSeq K / (Real.exp (lowerBoundSeq K) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rfl

/-- `S_2 = e / (e - 1)`, matching the classic optimal randomized ski-rental ratio. -/
theorem lowerBoundSeq_two : lowerBoundSeq 2 = Real.exp 1 / (Real.exp 1 - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, lowerBoundSeq_succ (le_rfl), lowerBoundSeq_one]
  have hne : Real.exp 1 - 1 ≠ 0 := by linarith [Real.exp_one_gt_d9]
  field_simp [hne]
  ring

/-! ### Elementary properties of `h(x) = x / (e^x - 1)` and `Φ(x) = ∫_1^x (e^t - 1) / t dt` -/

private noncomputable def stepH (x : ℝ) : ℝ := x / (Real.exp x - 1)

private noncomputable def invH (t : ℝ) : ℝ := (Real.exp t - 1) / t

private noncomputable def phi (x : ℝ) : ℝ := ∫ t in (1 : ℝ)..x, invH t

private theorem exp_sub_one_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 := by
  linarith [Real.add_one_lt_exp (ne_of_gt hx)]

private theorem stepH_pos {x : ℝ} (hx : 0 < x) : 0 < stepH x :=
  div_pos hx (exp_sub_one_pos_of_pos hx)

private theorem stepH_lt_one {x : ℝ} (hx : 0 < x) : stepH x < 1 := by
  unfold stepH
  rw [div_lt_one (exp_sub_one_pos_of_pos hx)]
  linarith [Real.add_one_lt_exp (ne_of_gt hx)]

private theorem stepH_le_two_div {x : ℝ} (hx : 0 < x) : stepH x ≤ 2 / x := by
  unfold stepH
  have hquad : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hx) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hden : x ^ 2 / 2 ≤ Real.exp x - 1 := by linarith
  have hpos1 : 0 < Real.exp x - 1 := exp_sub_one_pos_of_pos hx
  rw [div_le_div_iff₀ hpos1 hx]
  nlinarith

private theorem hasDerivAt_invH {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt invH (((t - 1) * Real.exp t + 1) / t ^ 2) t := by
  have hnum : HasDerivAt (fun u => Real.exp u - 1) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const 1
  have hdiv := hnum.div (hasDerivAt_id' t) ht
  convert hdiv using 1
  · ext u; rfl
  · ring

private theorem deriv_invH_pos {t : ℝ} (ht : 0 < t) :
    0 < ((t - 1) * Real.exp t + 1) / t ^ 2 := by
  have h1 : 1 - t < Real.exp (-t) := by
    linarith [Real.add_one_lt_exp (by linarith : -t ≠ 0)]
  have h2 : (1 - t) * Real.exp t < Real.exp (-t) * Real.exp t :=
    mul_lt_mul_of_pos_right h1 (Real.exp_pos t)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  exact div_pos (by linarith) (sq_pos_of_pos ht)

private theorem strictMonoOn_invH : StrictMonoOn invH (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · exact fun t ht => (hasDerivAt_invH (ne_of_gt ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_invH (ne_of_gt ht)).deriv]
    exact deriv_invH_pos ht

private theorem continuousOn_invH {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn invH (Set.uIcc a b) := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le (lt_min ha hb) ht.1
  exact (hasDerivAt_invH (ne_of_gt htpos)).continuousAt.continuousWithinAt

private theorem invH_mul_stepH {x : ℝ} (hx : 0 < x) : invH x * stepH x = 1 := by
  unfold invH stepH
  have h1 : Real.exp x - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos_of_pos hx)
  have h2 : x ≠ 0 := ne_of_gt hx
  field_simp [h1, h2]

/-- Basic monotonicity and positivity of `lowerBoundSeq`. -/
theorem one_le_lowerBoundSeq {K : ℕ} (hK : 1 ≤ K) : 1 ≤ lowerBoundSeq K := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [lowerBoundSeq_one]
    · have hm1 : 1 ≤ m := by omega
      have hge := ih hm1
      rw [lowerBoundSeq_succ hm1]
      have hpos : 0 < stepH (lowerBoundSeq m) := stepH_pos (by linarith)
      unfold stepH at hpos
      linarith

theorem lowerBoundSeq_lt_succ {K : ℕ} (hK : 1 ≤ K) :
    lowerBoundSeq K < lowerBoundSeq (K + 1) := by
  rw [lowerBoundSeq_succ hK]
  have hpos : 0 < stepH (lowerBoundSeq K) := stepH_pos (by linarith [one_le_lowerBoundSeq hK])
  unfold stepH at hpos
  linarith

theorem lowerBoundSeq_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    lowerBoundSeq m ≤ lowerBoundSeq n := by
  induction hmn with
  | refl => exact le_rfl
  | step h ih => exact le_trans ih (le_of_lt (lowerBoundSeq_lt_succ (le_trans hm h)))

private theorem tendsto_lowerBoundSeq_atTop : Tendsto lowerBoundSeq atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hstep_pos : 0 < stepH B := stepH_pos hB_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (B / stepH B)
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle_B : ∀ j : ℕ, 1 ≤ j → j ≤ n → lowerBoundSeq j ≤ B := fun j hj hjn =>
    le_trans (lowerBoundSeq_mono hj hjn) (le_trans (le_of_lt hlt) (le_max_left M 1))
  have hgrow : ∀ k : ℕ, k + 1 ≤ n → 1 + (k : ℝ) * stepH B ≤ lowerBoundSeq (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [lowerBoundSeq_one]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [lowerBoundSeq_succ (by omega : 1 ≤ k + 1)]
      have hsk_pos : 0 < lowerBoundSeq (k + 1) := lt_of_lt_of_le one_pos
        (one_le_lowerBoundSeq (by omega))
      have hsk_le : lowerBoundSeq (k + 1) ≤ B := hle_B (k + 1) (by omega) (by omega)
      have hinv_le : invH (lowerBoundSeq (k + 1)) ≤ invH B :=
        strictMonoOn_invH.monotoneOn hsk_pos hB_pos hsk_le
      have hstep_ge : stepH B ≤ stepH (lowerBoundSeq (k + 1)) := by
        have h1 : 0 < invH (lowerBoundSeq (k + 1)) :=
          div_pos (exp_sub_one_pos_of_pos hsk_pos) hsk_pos
        have heq1 : stepH (lowerBoundSeq (k + 1)) = (invH (lowerBoundSeq (k + 1)))⁻¹ := by
          unfold stepH invH; rw [inv_div]
        have heq2 : stepH B = (invH B)⁻¹ := by unfold stepH invH; rw [inv_div]
        rw [heq1, heq2]
        exact inv_anti₀ h1 hinv_le
      have hstep_ge' : stepH B ≤ lowerBoundSeq (k + 1) / (Real.exp (lowerBoundSeq (k + 1)) - 1) :=
        hstep_ge
      push_cast
      linarith
  have hfinal := hgrow N (by omega)
  have hbound := hle_B (N + 1) (by omega) hn
  have hmul : B < (N : ℝ) * stepH B := (div_lt_iff₀ hstep_pos).mp hN
  linarith

private theorem tendsto_lowerBoundSeq_div_nat :
    Tendsto (fun K : ℕ => lowerBoundSeq K / (K : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_atTop.mp tendsto_lowerBoundSeq_atTop) (4 / ε))
  set N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hstep_small : ∀ j : ℕ, N ≤ j → stepH (lowerBoundSeq j) ≤ ε / 2 := by
    intro j hj
    have hbig : 4 / ε ≤ lowerBoundSeq j := hN₀ j (le_trans (le_max_left N₀ 1) hj)
    have hpos : 0 < lowerBoundSeq j := lt_of_lt_of_le (by positivity) hbig
    calc
      stepH (lowerBoundSeq j) ≤ 2 / lowerBoundSeq j := stepH_le_two_div hpos
      _ ≤ 2 / (4 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hbig
      _ = ε / 2 := by field_simp [ne_of_gt hε]; ring
  have hbound : ∀ m : ℕ, lowerBoundSeq (N + m) ≤ lowerBoundSeq N + (m : ℝ) * (ε / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, lowerBoundSeq_succ (by omega)]
      have hsm := hstep_small (N + m) (by omega)
      unfold stepH at hsm
      push_cast
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * lowerBoundSeq N / ε)
  refine ⟨max N (max M 1), fun K hK => ?_⟩
  have hKN : N ≤ K := le_trans (le_max_left _ _) hK
  have hKM : M ≤ K := le_trans (le_max_left M 1) (le_trans (le_max_right _ _) hK)
  have hK1 : 1 ≤ K := le_trans (le_max_right M 1) (le_trans (le_max_right _ _) hK)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hSn_nn : 0 ≤ lowerBoundSeq K := le_trans zero_le_one (one_le_lowerBoundSeq hK1)
  have hS_le : lowerBoundSeq K ≤ lowerBoundSeq N + (K : ℝ) * (ε / 2) := by
    have h1 := hbound (K - N)
    rw [Nat.add_sub_cancel' hKN] at h1
    have hsub_le : ((K - N : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K N
    nlinarith
  have hdiv_lt : lowerBoundSeq N / (K : ℝ) < ε / 2 := by
    have hKM' : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKM
    have h1 : 2 * lowerBoundSeq N / ε < (K : ℝ) := lt_of_lt_of_le hM hKM'
    rw [div_lt_iff₀ hKpos]
    have h2 : 2 * lowerBoundSeq N < (K : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hSn_nn (le_of_lt hKpos))]
  have hdiv_le : lowerBoundSeq K / (K : ℝ) ≤ lowerBoundSeq N / (K : ℝ) + ε / 2 := by
    rw [div_le_iff₀ hKpos]
    have : (lowerBoundSeq N / (K : ℝ) + ε / 2) * (K : ℝ) =
        lowerBoundSeq N + (K : ℝ) * (ε / 2) := by field_simp [ne_of_gt hKpos]
    linarith
  linarith

/-! ### Integral comparison `Φ(x + h(x)) - Φ(x) ∈ [1, 1 + 4 h(x)]` -/

private theorem exp_sub_one_le_two_mul {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    Real.exp h - 1 ≤ 2 * h := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - h) hh0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

private theorem phi_step_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ phi (x + stepH x) - phi x ∧ phi (x + stepH x) - phi x ≤ 1 + 4 * stepH x := by
  have hxpos : 0 < x := by linarith
  have hhpos : 0 < stepH x := stepH_pos hxpos
  have hhlt1 : stepH x < 1 := stepH_lt_one hxpos
  have hdiff : phi (x + stepH x) - phi x = ∫ t in x..(x + stepH x), invH t := by
    unfold phi
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := (1 : ℝ)) (b := x) (c := x + stepH x) (f := invH)
      ((continuousOn_invH one_pos hxpos).intervalIntegrable)
      ((continuousOn_invH hxpos (by linarith)).intervalIntegrable)
    linarith
  rw [hdiff]
  have hint_const_l : IntervalIntegrable (fun _ => invH x) MeasureTheory.volume x (x + stepH x) :=
    intervalIntegrable_const
  have hint_const_u : IntervalIntegrable (fun _ => invH (x + stepH x))
      MeasureTheory.volume x (x + stepH x) := intervalIntegrable_const
  have hint_f : IntervalIntegrable invH MeasureTheory.volume x (x + stepH x) :=
    (continuousOn_invH hxpos (by linarith)).intervalIntegrable
  constructor
  · have hle := intervalIntegral.integral_mono_on (le_of_lt (by linarith : x < x + stepH x))
      hint_const_l hint_f fun t ht =>
        strictMonoOn_invH.monotoneOn hxpos (show (0 : ℝ) < t by linarith [ht.1]) ht.1
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm,
      invH_mul_stepH hxpos] at hle
    exact hle
  · have hle := intervalIntegral.integral_mono_on (le_of_lt (by linarith : x < x + stepH x))
      hint_f hint_const_u fun t ht =>
        strictMonoOn_invH.monotoneOn (show (0 : ℝ) < t by linarith [ht.1])
          (show (0 : ℝ) < x + stepH x by linarith) ht.2
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm] at hle
    have hprod_le : invH (x + stepH x) * stepH x ≤ 1 + 4 * stepH x := by
      unfold invH
      have hxh_pos : 0 < x + stepH x := by linarith
      have hexp_ge2 : 2 ≤ Real.exp x := by
        have h1 : Real.exp 1 ≤ Real.exp x := Real.exp_le_exp.mpr hx
        linarith [Real.exp_one_gt_d9]
      have hden_pos : 0 < Real.exp x - 1 := exp_sub_one_pos_of_pos hxpos
      have hratio : Real.exp x / (Real.exp x - 1) ≤ 2 := by
        rw [div_le_iff₀ hden_pos]; linarith
      have hexp_h : Real.exp (stepH x) - 1 ≤ 2 * stepH x :=
        exp_sub_one_le_two_mul (le_of_lt hhpos) (le_of_lt hhlt1)
      have hx_div : x / (x + stepH x) ≤ 1 := (div_le_one hxh_pos).mpr (by linarith)
      have hnum_nn : 0 ≤ Real.exp (x + stepH x) - 1 := by
        linarith [Real.one_le_exp (le_of_lt hxh_pos)]
      have hstep1 : (Real.exp (x + stepH x) - 1) / (x + stepH x) * stepH x ≤
          (Real.exp (x + stepH x) - 1) / (Real.exp x - 1) := by
        have hrew : (Real.exp (x + stepH x) - 1) / (x + stepH x) * stepH x =
            (x / (x + stepH x)) * ((Real.exp (x + stepH x) - 1) / (Real.exp x - 1)) := by
          unfold stepH
          field_simp [ne_of_gt hxh_pos, ne_of_gt hden_pos]
        rw [hrew]
        have hq_nn : 0 ≤ (Real.exp (x + stepH x) - 1) / (Real.exp x - 1) :=
          div_nonneg hnum_nn (le_of_lt hden_pos)
        nlinarith
      have hstep2 : (Real.exp (x + stepH x) - 1) / (Real.exp x - 1) =
          1 + (Real.exp x / (Real.exp x - 1)) * (Real.exp (stepH x) - 1) := by
        rw [Real.exp_add]
        field_simp [ne_of_gt hden_pos]
        ring
      have hstep3 : (Real.exp x / (Real.exp x - 1)) * (Real.exp (stepH x) - 1) ≤
          2 * (2 * stepH x) := by
        have hnn1 : 0 ≤ Real.exp x / (Real.exp x - 1) := div_nonneg (le_of_lt (Real.exp_pos x))
          (le_of_lt hden_pos)
        have hnn2 : 0 ≤ Real.exp (stepH x) - 1 := by linarith [Real.one_le_exp (le_of_lt hhpos)]
        nlinarith
      linarith
    exact le_trans hle hprod_le

private theorem phi_lowerBoundSeq_bounds {K : ℕ} (hK : 1 ≤ K) :
    ((K : ℝ) - 1) ≤ phi (lowerBoundSeq K) ∧
      phi (lowerBoundSeq K) ≤ ((K : ℝ) - 1) + 4 * (lowerBoundSeq K - 1) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [lowerBoundSeq_one, phi]
    · have hm1 : 1 ≤ m := by omega
      have ⟨hlo, hhi⟩ := ih hm1
      have hge1 := one_le_lowerBoundSeq hm1
      have ⟨hs_lo, hs_hi⟩ := phi_step_bounds hge1
      have hsucc : lowerBoundSeq (m + 1) = lowerBoundSeq m + stepH (lowerBoundSeq m) :=
        lowerBoundSeq_succ hm1
      rw [hsucc]
      push_cast
      constructor <;> linarith

private theorem tendsto_phi_lowerBoundSeq_div_nat :
    Tendsto (fun K : ℕ => phi (lowerBoundSeq K) / (K : ℝ)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun K : ℕ => ((K : ℝ) - 1) / (K : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun K : ℕ => (1 : ℝ) - 1 / (K : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    field_simp [hKpos]
  have hhi : Tendsto (fun K : ℕ => (((K : ℝ) - 1) + 4 * (lowerBoundSeq K - 1)) / (K : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun K : ℕ =>
        ((K : ℝ) - 1) / (K : ℝ) + 4 * (lowerBoundSeq K / (K : ℝ)) - 4 * (1 / (K : ℝ)))
        atTop (𝓝 (1 + 4 * 0 - 4 * 0)) :=
      (hlo.add (tendsto_const_nhds.mul tendsto_lowerBoundSeq_div_nat)).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
    have h1' : Tendsto (fun K : ℕ =>
        ((K : ℝ) - 1) / (K : ℝ) + 4 * (lowerBoundSeq K / (K : ℝ)) - 4 * (1 / (K : ℝ)))
        atTop (𝓝 1) := by simpa using h1
    refine h1'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    field_simp [hKpos]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    exact div_le_div_of_nonneg_right (phi_lowerBoundSeq_bounds hK).1 (le_of_lt hKpos)
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    exact div_le_div_of_nonneg_right (phi_lowerBoundSeq_bounds hK).2 (le_of_lt hKpos)

/-! ### Direct FTC Asymptotic `Φ(x) / (e^x / x) → 1` -/

private theorem tendsto_id_div_exp : Tendsto (fun x : ℝ => x / Real.exp x) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop tendsto_id)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (by linarith) (le_of_lt (Real.exp_pos x))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hquad : x ^ 2 / 2 ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    dsimp only [id_eq]
    rw [div_le_div_iff₀ (Real.exp_pos x) (by linarith : 0 < x)]
    nlinarith

private theorem hasDerivAt_exp_div_id {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u => Real.exp u / u) (Real.exp t / t - Real.exp t / t ^ 2) t := by
  have h := (Real.hasDerivAt_exp t).div (hasDerivAt_id' t) ht
  convert h using 1
  field_simp [ht]

private theorem hasDerivAt_exp_div_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u => Real.exp u / u ^ 2) (Real.exp t / t ^ 2 - 2 * Real.exp t / t ^ 3) t := by
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have h := (Real.hasDerivAt_exp t).div hsq (pow_ne_zero 2 ht)
  convert h using 1
  field_simp [ht]

private theorem phi_ge_exp_div_sub_e {x : ℝ} (hx : 1 ≤ x) :
    Real.exp x / x - Real.exp 1 ≤ phi x := by
  unfold phi
  have hftc : ∫ t in (1 : ℝ)..x, (Real.exp t / t - Real.exp t / t ^ 2) =
      Real.exp x / x - Real.exp 1 / 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le one_pos (by rw [Set.uIcc_of_le hx] at ht; exact ht.1)
      exact hasDerivAt_exp_div_id (ne_of_gt htpos)
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le one_pos (by rw [Set.uIcc_of_le hx] at ht; exact ht.1)
      have hne : t ≠ 0 := ne_of_gt htpos
      exact ((Real.continuous_exp.continuousAt.div continuousAt_id hne).sub
        (Real.continuous_exp.continuousAt.div ((continuous_pow 2).continuousAt)
          (pow_ne_zero 2 hne))).continuousWithinAt
  have hmono : ∫ t in (1 : ℝ)..x, (Real.exp t / t - Real.exp t / t ^ 2) ≤
      ∫ t in (1 : ℝ)..x, invH t := by
    apply intervalIntegral.integral_mono_on hx
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le one_pos (by rw [Set.uIcc_of_le hx] at ht; exact ht.1)
      have hne : t ≠ 0 := ne_of_gt htpos
      exact ((Real.continuous_exp.continuousAt.div continuousAt_id hne).sub
        (Real.continuous_exp.continuousAt.div ((continuous_pow 2).continuousAt)
          (pow_ne_zero 2 hne))).continuousWithinAt
    · exact (continuousOn_invH one_pos (by linarith)).intervalIntegrable
    · intro t ht
      have htpos : 0 < t := by linarith [ht.1]
      unfold invH
      have hexp_ge : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h1 : Real.exp t / t - Real.exp t / t ^ 2 = (t * Real.exp t - Real.exp t) / t ^ 2 := by
        field_simp [ne_of_gt htpos]
      have h2 : (Real.exp t - 1) / t = (t * Real.exp t - t) / t ^ 2 := by
        field_simp [ne_of_gt htpos]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  simp only [div_one] at hftc
  linarith

private theorem phi_le_upper_four {x : ℝ} (hx : 4 ≤ x) :
    phi x ≤ phi 4 + Real.exp x / x + 2 * Real.exp x / x ^ 2 := by
  have hsplit : phi x = phi 4 + ∫ t in (4 : ℝ)..x, invH t := by
    unfold phi
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_invH one_pos (by norm_num)).intervalIntegrable)
      ((continuousOn_invH (by norm_num) (by linarith)).intervalIntegrable)).symm
  rw [hsplit]
  let g₂ : ℝ → ℝ := fun u => Real.exp u / u + 2 * (Real.exp u / u ^ 2)
  let g₂' : ℝ → ℝ := fun u =>
    (Real.exp u / u - Real.exp u / u ^ 2) + 2 * (Real.exp u / u ^ 2 - 2 * Real.exp u / u ^ 3)
  have hcont_g₂' : ContinuousOn g₂' (Set.uIcc 4 x) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
      (by rw [Set.uIcc_of_le hx] at ht; exact ht.1)
    have hne : t ≠ 0 := ne_of_gt htpos
    have hc1 : ContinuousAt (fun u => Real.exp u / u) t :=
      Real.continuous_exp.continuousAt.div continuousAt_id hne
    have hc2 : ContinuousAt (fun u => Real.exp u / u ^ 2) t :=
      Real.continuous_exp.continuousAt.div (continuous_pow 2).continuousAt (pow_ne_zero 2 hne)
    have hc3 : ContinuousAt (fun u => 2 * Real.exp u / u ^ 3) t :=
      (continuousAt_const.mul Real.continuous_exp.continuousAt).div
        (continuous_pow 3).continuousAt (pow_ne_zero 3 hne)
    exact ((hc1.sub hc2).add (continuousAt_const.mul (hc2.sub hc3))).continuousWithinAt
  have hftc : ∫ t in (4 : ℝ)..x, g₂' t = g₂ x - g₂ 4 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
        (by rw [Set.uIcc_of_le hx] at ht; exact ht.1)
      exact (hasDerivAt_exp_div_id (ne_of_gt htpos)).add
        ((hasDerivAt_exp_div_sq (ne_of_gt htpos)).const_mul 2)
    · exact hcont_g₂'.intervalIntegrable
  have hmono : ∫ t in (4 : ℝ)..x, invH t ≤ ∫ t in (4 : ℝ)..x, g₂' t := by
    apply intervalIntegral.integral_mono_on hx
      ((continuousOn_invH (by norm_num) (by linarith)).intervalIntegrable)
      hcont_g₂'.intervalIntegrable
    intro t ht
    have ht4 : 4 ≤ t := ht.1
    have htpos : 0 < t := by linarith
    unfold invH
    dsimp only [g₂']
    have hdiff_eq :
        ((Real.exp t / t - Real.exp t / t ^ 2) +
          2 * (Real.exp t / t ^ 2 - 2 * Real.exp t / t ^ 3)) - (Real.exp t - 1) / t =
        Real.exp t * (t - 4) / t ^ 3 + 1 / t := by
      field_simp [ne_of_gt htpos]
      ring
    have hpos_term : 0 ≤ Real.exp t * (t - 4) / t ^ 3 + 1 / t := by
      have h1 : 0 ≤ Real.exp t * (t - 4) / t ^ 3 :=
        div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos t)) (by linarith)) (by positivity)
      have h2 : 0 ≤ 1 / t := by positivity
      linarith
    linarith
  have hg4_pos : 0 < g₂ 4 := by dsimp only [g₂]; positivity
  have hgx : g₂ x = Real.exp x / x + 2 * Real.exp x / x ^ 2 := by dsimp only [g₂]; ring
  linarith

private theorem tendsto_phi_div_exp_div :
    Tendsto (fun x : ℝ => phi x / (Real.exp x / x)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ => 1 - Real.exp 1 * (x / Real.exp x)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_const_nhds (x := Real.exp 1) |>.mul tendsto_id_div_exp)
    simpa using h
  have hhi : Tendsto (fun x : ℝ =>
      1 + 2 / x + phi 4 * (x / Real.exp x)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.add
      (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop tendsto_id)).add
      (tendsto_const_nhds (x := phi 4) |>.mul tendsto_id_div_exp)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have h1 := phi_ge_exp_div_sub_e hx
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt (div_pos hexp_pos hxpos))
    have hlhs : (Real.exp x / x - Real.exp 1) / (Real.exp x / x) =
        1 - Real.exp 1 * (x / Real.exp x) := by
      field_simp [ne_of_gt hxpos, ne_of_gt hexp_pos]
    rwa [hlhs] at hdiv
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have h1 := phi_le_upper_four hx
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt (div_pos hexp_pos hxpos))
    have hrhs : (phi 4 + Real.exp x / x + 2 * Real.exp x / x ^ 2) / (Real.exp x / x) =
        1 + 2 / x + phi 4 * (x / Real.exp x) := by
      field_simp [ne_of_gt hxpos, ne_of_gt hexp_pos]
      ring
    rwa [hrhs] at hdiv

/-! ### Main Asymptotic Theorem (Lemma 6, `lem:recurrenceproperty`) -/

private theorem tendsto_log_div_id : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun x : ℝ => 2 / Real.sqrt x) atTop (𝓝 0) := by
    have h1 : Tendsto Real.sqrt atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
        have hle := Real.sqrt_le_sqrt hx
        rw [Real.sqrt_sq (le_max_right b 0)] at hle
        exact le_trans (le_max_left b 0) hle⟩
    exact tendsto_const_nhds.div_atTop h1
  refine squeeze_zero' ?_ ?_ hsqrt
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
        le_trans (Real.log_le_sub_one_of_pos hsqpos) (by linarith)
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        rw [Real.log_sqrt (le_of_lt hxpos)]; ring
      linarith
    calc
      Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog (le_of_lt hxpos)
      _ = 2 / Real.sqrt x := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hxpos)
          field_simp [ne_of_gt hxpos, ne_of_gt hsqpos]
          linarith

/-- Lemma 6 (`lem:recurrenceproperty`): `S_K - (ln K + ln ln K) → 0` as `K → ∞`. -/
theorem tendsto_lowerBoundSeq_sub :
    Tendsto (fun K : ℕ => lowerBoundSeq K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ))))
      atTop (𝓝 0) := by
  -- Step 1: `(e^{S_K} / S_K) / K → 1`
  have hphi_exp : Tendsto (fun K : ℕ =>
      phi (lowerBoundSeq K) / (Real.exp (lowerBoundSeq K) / lowerBoundSeq K)) atTop (𝓝 1) :=
    tendsto_phi_div_exp_div.comp tendsto_lowerBoundSeq_atTop
  have hratio : Tendsto (fun K : ℕ =>
      (Real.exp (lowerBoundSeq K) / lowerBoundSeq K) / (K : ℝ)) atTop (𝓝 1) := by
    have hdiv := tendsto_phi_lowerBoundSeq_div_nat.div hphi_exp one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hSpos : 0 < lowerBoundSeq K := lt_of_lt_of_le one_pos (one_le_lowerBoundSeq (by omega))
    have hphi_pos : 0 < phi (lowerBoundSeq K) := by
      have h1 := (phi_lowerBoundSeq_bounds (by omega : 1 ≤ K)).1
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hexp_pos : 0 < Real.exp (lowerBoundSeq K) := Real.exp_pos _
    dsimp only [Pi.div_apply]
    field_simp [ne_of_gt hKpos, ne_of_gt hSpos, ne_of_gt hphi_pos, ne_of_gt hexp_pos]
  -- Step 2: `S_K - ln S_K - ln K → 0`
  have hstep1 : Tendsto (fun K : ℕ =>
      lowerBoundSeq K - Real.log (lowerBoundSeq K) - Real.log (K : ℝ)) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hSpos : 0 < lowerBoundSeq K := lt_of_lt_of_le one_pos (one_le_lowerBoundSeq (by omega))
    have hexp_pos : 0 < Real.exp (lowerBoundSeq K) := Real.exp_pos _
    dsimp only [Function.comp_apply]
    rw [Real.log_div (ne_of_gt (div_pos hexp_pos hSpos)) (ne_of_gt hKpos),
      Real.log_div (ne_of_gt hexp_pos) (ne_of_gt hSpos), Real.log_exp]
  -- Step 3: `S_K / ln K → 1`
  have hlogS_div_S : Tendsto (fun K : ℕ => Real.log (lowerBoundSeq K) / lowerBoundSeq K)
      atTop (𝓝 0) := tendsto_log_div_id.comp tendsto_lowerBoundSeq_atTop
  have hdiff_div_S : Tendsto (fun K : ℕ =>
      (lowerBoundSeq K - Real.log (lowerBoundSeq K) - Real.log (K : ℝ)) / lowerBoundSeq K)
      atTop (𝓝 0) := by
    have h := hstep1.div_atTop tendsto_lowerBoundSeq_atTop
    exact h
  have hlogK_div_S : Tendsto (fun K : ℕ => Real.log (K : ℝ) / lowerBoundSeq K) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hlogS_div_S).sub hdiff_div_S
    have h' : Tendsto (fun K : ℕ =>
        1 - Real.log (lowerBoundSeq K) / lowerBoundSeq K -
          (lowerBoundSeq K - Real.log (lowerBoundSeq K) - Real.log (K : ℝ)) / lowerBoundSeq K)
        atTop (𝓝 1) := by simpa using h
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hSpos : 0 < lowerBoundSeq K := lt_of_lt_of_le one_pos (one_le_lowerBoundSeq hK)
    field_simp [ne_of_gt hSpos]
    ring
  have hS_div_logK : Tendsto (fun K : ℕ => lowerBoundSeq K / Real.log (K : ℝ)) atTop (𝓝 1) := by
    have h := hlogK_div_S.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun K => by rw [inv_div]
  -- Step 4: `ln S_K - ln ln K → 0`
  have hstep2 : Tendsto (fun K : ℕ =>
      Real.log (lowerBoundSeq K) - Real.log (Real.log (K : ℝ))) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hS_div_logK
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hSpos : 0 < lowerBoundSeq K := lt_of_lt_of_le one_pos (one_le_lowerBoundSeq (by omega))
    have hKgt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hKgt1
    dsimp only [Function.comp_apply]
    rw [Real.log_div (ne_of_gt hSpos) (ne_of_gt hlogK_pos)]
  -- Step 5: Add Steps 2 and 4
  have hfinal := hstep1.add hstep2
  rw [add_zero] at hfinal
  exact hfinal.congr fun K => by ring

/-- `Asymptotics.IsLittleO` form of Lemma 6 (`lem:recurrenceproperty`):
`S_K - (ln K + ln ln K) = o(1)` as `K → ∞`. -/
theorem lowerBoundSeq_isLittleO :
    (fun K : ℕ => lowerBoundSeq K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))) =o[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlt := eventually_atTop.mpr (Metric.tendsto_atTop.mp tendsto_lowerBoundSeq_sub c hc)
  filter_upwards [hlt] with K hK
  rw [Real.dist_eq, sub_zero] at hK
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using le_of_lt hK

/-! ### Discrete Integrating-Factor Lemma for the Inductive Lower Bound -/

/-- Exact antiderivative `F(y)` with `F'(y) = e^{-S y} (1 - R y)` for `S > 0`. -/
private noncomputable def lbAntiDeriv (S R y : ℝ) : ℝ :=
  (-1 / S + R / S ^ 2) * Real.exp (-S * y) + (R / S) * y * Real.exp (-S * y)

private theorem hasDerivAt_lbAntiDeriv {S R : ℝ} (hS : 0 < S) (y : ℝ) :
    HasDerivAt (lbAntiDeriv S R) (Real.exp (-S * y) * (1 - R * y)) y := by
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-S * u)) (Real.exp (-S * y) * (-S)) y := by
    have h1 : HasDerivAt (fun u : ℝ => -S * u) (-S) y := by
      simpa using (hasDerivAt_id' y).const_mul (-S)
    exact h1.exp
  have h1 : HasDerivAt (fun u => (-1 / S + R / S ^ 2) * Real.exp (-S * u))
      ((-1 / S + R / S ^ 2) * (Real.exp (-S * y) * (-S))) y := hexp.const_mul _
  have h2 : HasDerivAt (fun u => (R / S) * u * Real.exp (-S * u))
      (((R / S) * 1) * Real.exp (-S * y) + ((R / S) * y) * (Real.exp (-S * y) * (-S))) y := by
    have hlin : HasDerivAt (fun u : ℝ => (R / S) * u) ((R / S) * 1) y :=
      (hasDerivAt_id' y).const_mul (R / S)
    exact hlin.mul hexp
  have hsum : HasDerivAt (lbAntiDeriv S R)
      ((-1 / S + R / S ^ 2) * (Real.exp (-S * y) * (-S)) +
        (((R / S) * 1) * Real.exp (-S * y) + ((R / S) * y) * (Real.exp (-S * y) * (-S)))) y :=
    h1.add h2
  refine hsum.congr_deriv ?_
  field_simp [ne_of_gt hS]
  ring

/-- Core discrete integrating-factor lower bound corresponding to Eq. (9)–(10) of Lemma 7.
Given positive increments `Δ_i ∈ (0, δ]` with `Y_m = ∑_{i < m} Δ_i`, `1 ≤ Y_{m*} ≤ 1 + δ`,
and `z_i ≤ 1` satisfying `z_i + S · U_{i+1} ≤ R · Y_{i+1}` (where
`U_m = ∑_{i < m} Δ_i (1 - z_i)`), we obtain an explicit lower bound on `S · U_{m*}` up to `O(δ)`. -/
theorem discrete_integrating_factor {M : ℕ} {S R δ : ℝ} (hS : 0 < S) (hR : 0 ≤ R)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Δ z : Fin M → ℝ} (hΔ_pos : ∀ i, 0 < Δ i) (hΔ_le : ∀ i, Δ i ≤ δ)
    (hz_le1 : ∀ i, z i ≤ 1)
    {mStar : ℕ} (hmStar_le : mStar ≤ M)
    (hY_ge1 : 1 ≤ ∑ i : Fin mStar, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmStar_le⟩)
    (hY_le_one_add : (∑ i : Fin mStar, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmStar_le⟩) ≤ 1 + δ)
    (hconstr : ∀ (i : Fin mStar),
      z ⟨i.val, lt_of_lt_of_le i.isLt hmStar_le⟩ +
        S * (∑ j : Fin (i.val + 1),
          Δ ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩ *
            (1 - z ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩)) ≤
      R * (∑ j : Fin (i.val + 1), Δ ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩)) :
    (Real.exp S - 1) - (R / S) * (Real.exp S - 1 - S) -
      S * Real.exp S * (1 + 2 * R + 2 * ((1 + 2 * R) * S + R)) * δ ≤
      S * (∑ i : Fin mStar, Δ ⟨i.val, lt_of_lt_of_le i.isLt hmStar_le⟩ *
        (1 - z ⟨i.val, lt_of_lt_of_le i.isLt hmStar_le⟩)) := by
  let Y : ℕ → ℝ := fun m =>
    ∑ j : Fin m, if h : j.val < M then Δ ⟨j.val, h⟩ else 0
  let U : ℕ → ℝ := fun m =>
    ∑ j : Fin m, if h : j.val < M then Δ ⟨j.val, h⟩ * (1 - z ⟨j.val, h⟩) else 0
  have hY_eq : ∀ (m : ℕ) (hm : m ≤ M),
      Y m = ∑ j : Fin m, Δ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := fun m hm => by
    dsimp only [Y]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < M := lt_of_lt_of_le j.isLt hm
    simp only [hj, ↓reduceDIte]
  have hU_eq : ∀ (m : ℕ) (hm : m ≤ M),
      U m = ∑ j : Fin m, Δ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ *
        (1 - z ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := fun m hm => by
    dsimp only [U]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < M := lt_of_lt_of_le j.isLt hm
    simp only [hj, ↓reduceDIte]
  have hY_succ : ∀ (m : ℕ) (hm : m < M), Y (m + 1) = Y m + Δ ⟨m, hm⟩ := fun m hm => by
    dsimp only [Y]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hm, ↓reduceDIte]
  have hU_succ : ∀ (m : ℕ) (hm : m < M),
      U (m + 1) = U m + Δ ⟨m, hm⟩ * (1 - z ⟨m, hm⟩) := fun m hm => by
    dsimp only [U]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hm, ↓reduceDIte]
  have hY_nonneg : ∀ m : ℕ, 0 ≤ Y m := fun m => Finset.sum_nonneg fun j _ => by
    split_ifs with h
    · exact le_of_lt (hΔ_pos ⟨j.val, h⟩)
    · exact le_rfl
  have hU_nonneg : ∀ m : ℕ, 0 ≤ U m := fun m => Finset.sum_nonneg fun j _ => by
    split_ifs with h
    · exact mul_nonneg (le_of_lt (hΔ_pos ⟨j.val, h⟩)) (by linarith [hz_le1 ⟨j.val, h⟩])
    · exact le_rfl
  have hY_mono : ∀ {a b : ℕ}, a ≤ b → Y a ≤ Y b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih =>
      dsimp only [Y] at ih ⊢
      rw [Fin.sum_univ_castSucc]
      have hnn : 0 ≤ if h' : b < M then Δ ⟨b, h'⟩ else 0 := by
        split_ifs with h'
        · exact le_of_lt (hΔ_pos ⟨b, h'⟩)
        · exact le_rfl
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith
  set Cerr : ℝ := (1 + 2 * R) * S + R
  -- Single-step integrating factor telescope for each `m < mStar`
  have hstep : ∀ (m : ℕ) (hm : m < mStar),
      lbAntiDeriv S R (Y (m + 1)) - lbAntiDeriv S R (Y m) -
        Cerr * δ * Δ ⟨m, lt_of_lt_of_le hm hmStar_le⟩ ≤
      Real.exp (-S * Y (m + 1)) * U (m + 1) - Real.exp (-S * Y m) * U m := by
    intro m hm
    have hmM : m < M := lt_of_lt_of_le hm hmStar_le
    have hY_m1_le2 : Y (m + 1) ≤ 2 := by
      have h1 : Y (m + 1) ≤ Y mStar := hY_mono (by omega)
      rw [hY_eq mStar hmStar_le] at h1
      linarith
    have hΔm_pos : 0 < Δ ⟨m, hmM⟩ := hΔ_pos ⟨m, hmM⟩
    have hΔm_le : Δ ⟨m, hmM⟩ ≤ δ := hΔ_le ⟨m, hmM⟩
    have hY_lt : Y m < Y (m + 1) := by rw [hY_succ m hmM]; linarith
    have hc : z ⟨m, hmM⟩ + S * U (m + 1) ≤ R * Y (m + 1) := by
      have hc0 := hconstr ⟨m, hm⟩
      rwa [← hY_eq (m + 1) (by omega), ← hU_eq (m + 1) (by omega)] at hc0
    have hif : Real.exp (-S * Y m) * Δ ⟨m, hmM⟩ * (1 - R * Y (m + 1)) ≤
        Real.exp (-S * Y (m + 1)) * U (m + 1) - Real.exp (-S * Y m) * U m := by
      have h1 : 1 - S * Δ ⟨m, hmM⟩ ≤ Real.exp (-S * Δ ⟨m, hmM⟩) := by
        linarith [Real.add_one_le_exp (-S * Δ ⟨m, hmM⟩)]
      have hU1_nn : 0 ≤ U (m + 1) := hU_nonneg (m + 1)
      have h2 : (1 - S * Δ ⟨m, hmM⟩) * U (m + 1) - U m ≤
          Real.exp (-S * Δ ⟨m, hmM⟩) * U (m + 1) - U m := by nlinarith
      have h3 : Δ ⟨m, hmM⟩ * (1 - R * Y (m + 1)) ≤ (1 - S * Δ ⟨m, hmM⟩) * U (m + 1) - U m := by
        rw [hU_succ m hmM]
        have hdiff : (1 - S * Δ ⟨m, hmM⟩) * (U m + Δ ⟨m, hmM⟩ * (1 - z ⟨m, hmM⟩)) - U m =
            Δ ⟨m, hmM⟩ * (1 - (z ⟨m, hmM⟩ + S * (U m + Δ ⟨m, hmM⟩ * (1 - z ⟨m, hmM⟩)))) := by
          ring
        rw [hdiff, ← hU_succ m hmM]
        nlinarith
      have hexp_pos : 0 < Real.exp (-S * Y m) := Real.exp_pos _
      have hexp_split : Real.exp (-S * Y (m + 1)) =
          Real.exp (-S * Y m) * Real.exp (-S * Δ ⟨m, hmM⟩) := by
        rw [hY_succ m hmM, ← Real.exp_add]
        congr 1; ring
      rw [hexp_split]
      nlinarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (lbAntiDeriv S R)
      (fun u => Real.exp (-S * u) * (1 - R * u)) hY_lt
      (fun u _ => (hasDerivAt_lbAntiDeriv hS u).continuousAt.continuousWithinAt)
      (fun u _ => hasDerivAt_lbAntiDeriv hS u)
    have hmvt : lbAntiDeriv S R (Y (m + 1)) - lbAntiDeriv S R (Y m) =
        Real.exp (-S * ξ) * (1 - R * ξ) * Δ ⟨m, hmM⟩ := by
      have hsub : Y (m + 1) - Y m = Δ ⟨m, hmM⟩ := by rw [hY_succ m hmM]; ring
      rw [hsub] at hslope
      have := (eq_div_iff (ne_of_gt hΔm_pos)).mp hslope
      linarith
    have hξ_nn : 0 ≤ ξ := le_trans (hY_nonneg m) (le_of_lt hξ.1)
    have hξ_le2 : ξ ≤ 2 := le_trans (le_of_lt hξ.2) hY_m1_le2
    have hderiv_diff : Real.exp (-S * ξ) * (1 - R * ξ) ≤
        Real.exp (-S * Y m) * (1 - R * Y (m + 1)) + Cerr * Δ ⟨m, hmM⟩ := by
      have hexp_le1 : Real.exp (-S * Y m) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hY_nonneg m]
      have hexp_le : Real.exp (-S * ξ) ≤ Real.exp (-S * Y m) :=
        Real.exp_le_exp.mpr (by nlinarith [hξ.1])
      have hexp_gap : Real.exp (-S * Y m) - Real.exp (-S * ξ) ≤ S * Δ ⟨m, hmM⟩ := by
        have h1 : 1 - S * (ξ - Y m) ≤ Real.exp (-S * (ξ - Y m)) := by
          linarith [Real.add_one_le_exp (-S * (ξ - Y m))]
        have h2 : Real.exp (-S * ξ) = Real.exp (-S * Y m) * Real.exp (-S * (ξ - Y m)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (-S * Y m) - Real.exp (-S * ξ) ≤
            Real.exp (-S * Y m) * (S * (ξ - Y m)) := by
          rw [h2]; nlinarith [Real.exp_pos (-S * Y m)]
        have h4 : ξ - Y m ≤ Δ ⟨m, hmM⟩ := by
          have := hξ.2; rw [hY_succ m hmM] at this; linarith
        have h5 : S * (ξ - Y m) ≤ S * Δ ⟨m, hmM⟩ := mul_le_mul_of_nonneg_left h4 (le_of_lt hS)
        have h6 : Real.exp (-S * Y m) * (S * (ξ - Y m)) ≤ 1 * (S * Δ ⟨m, hmM⟩) :=
          mul_le_mul hexp_le1 h5 (mul_nonneg (le_of_lt hS) (by linarith [hξ.1])) zero_le_one
        linarith
      have hdecomp : Real.exp (-S * ξ) * (1 - R * ξ) - Real.exp (-S * Y m) * (1 - R * Y (m + 1)) =
          (Real.exp (-S * ξ) - Real.exp (-S * Y m)) * (1 - R * ξ) +
            Real.exp (-S * Y m) * R * (Y (m + 1) - ξ) := by ring
      have hterm1 : (Real.exp (-S * ξ) - Real.exp (-S * Y m)) * (1 - R * ξ) ≤
          (1 + 2 * R) * S * Δ ⟨m, hmM⟩ := by
        have hdiff_nn : 0 ≤ Real.exp (-S * Y m) - Real.exp (-S * ξ) := by linarith
        have hbound : -(1 + 2 * R) ≤ 1 - R * ξ := by nlinarith
        nlinarith
      have hterm2 : Real.exp (-S * Y m) * R * (Y (m + 1) - ξ) ≤ R * Δ ⟨m, hmM⟩ := by
        have hsub : Y (m + 1) - ξ ≤ Δ ⟨m, hmM⟩ := by
          have := hξ.1; rw [hY_succ m hmM]; linarith
        have hsub_nn : 0 ≤ Y (m + 1) - ξ := sub_nonneg.mpr (le_of_lt hξ.2)
        have h1 : Real.exp (-S * Y m) * R ≤ R := by
          have := mul_le_mul_of_nonneg_right hexp_le1 hR; linarith
        exact le_trans (mul_le_mul_of_nonneg_right h1 hsub_nn)
          (mul_le_mul_of_nonneg_left hsub hR)
      dsimp only [Cerr]
      linarith
    have hCerr_nn : 0 ≤ Cerr := by dsimp only [Cerr]; positivity
    have hstep1 : lbAntiDeriv S R (Y (m + 1)) - lbAntiDeriv S R (Y m) ≤
        Real.exp (-S * Y m) * Δ ⟨m, hmM⟩ * (1 - R * Y (m + 1)) +
          Cerr * Δ ⟨m, hmM⟩ * Δ ⟨m, hmM⟩ := by nlinarith
    have hstep2 : Cerr * Δ ⟨m, hmM⟩ * Δ ⟨m, hmM⟩ ≤ Cerr * δ * Δ ⟨m, hmM⟩ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔm_le hCerr_nn) (le_of_lt hΔm_pos)
    linarith
  -- Telescope from `m = 0` to `mStar`
  have htelesc : ∀ m : ℕ, m ≤ mStar →
      lbAntiDeriv S R (Y m) - lbAntiDeriv S R 0 - Cerr * δ * Y m ≤ Real.exp (-S * Y m) * U m := by
    intro m
    induction m with
    | zero =>
      intro _
      have hY0 : Y 0 = 0 := by simp [Y]
      have hU0 : U 0 = 0 := by simp [U]
      rw [hY0, hU0]; ring_nf; exact le_rfl
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hst := hstep m (by omega)
      have hmM : m < M := by omega
      rw [hY_succ m hmM] at hst ⊢
      linarith
  have hfinal := htelesc mStar le_rfl
  have hYstar_ge1 : 1 ≤ Y mStar := by rwa [hY_eq mStar hmStar_le]
  have hYstar_le : Y mStar ≤ 1 + δ := by rwa [hY_eq mStar hmStar_le]
  have hF_gap : lbAntiDeriv S R 1 - lbAntiDeriv S R (Y mStar) ≤ (1 + 2 * R) * δ := by
    rcases eq_or_lt_of_le hYstar_ge1 with heq | hlt
    · rw [← heq, sub_self]; positivity
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (lbAntiDeriv S R)
        (fun u => Real.exp (-S * u) * (1 - R * u)) hlt
        (fun u _ => (hasDerivAt_lbAntiDeriv hS u).continuousAt.continuousWithinAt)
        (fun u _ => hasDerivAt_lbAntiDeriv hS u)
      have hmvt : lbAntiDeriv S R (Y mStar) - lbAntiDeriv S R 1 =
          Real.exp (-S * ξ) * (1 - R * ξ) * (Y mStar - 1) := by
        have := (eq_div_iff (by linarith : Y mStar - 1 ≠ 0)).mp hslope
        linarith
      have hexp_le1 : Real.exp (-S * ξ) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hξ.1]
      have hξ_le2 : ξ ≤ 2 := by linarith [hξ.2]
      have hlow : -(1 + 2 * R) ≤ Real.exp (-S * ξ) * (1 - R * ξ) := by
        have h1 : -(1 + 2 * R) ≤ 1 - R * ξ := by nlinarith [hξ.1]
        have h2 : 0 ≤ Real.exp (-S * ξ) := le_of_lt (Real.exp_pos _)
        nlinarith
      nlinarith
  have hYstar_le2 : Y mStar ≤ 2 := by linarith
  have hCerr_nn : 0 ≤ Cerr := by dsimp only [Cerr]; positivity
  have hUstar_nn : 0 ≤ U mStar := hU_nonneg mStar
  have hexp_le_e : Real.exp (-S * Y mStar) ≤ Real.exp (-S) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hCerr_bound : Cerr * δ * Y mStar ≤ 2 * Cerr * δ := by
    have hcd : 0 ≤ Cerr * δ := mul_nonneg hCerr_nn (le_of_lt hδ0)
    nlinarith
  have hexp_U : Real.exp (-S * Y mStar) * U mStar ≤ Real.exp (-S) * U mStar :=
    mul_le_mul_of_nonneg_right hexp_le_e hUstar_nn
  have hcore : lbAntiDeriv S R 1 - lbAntiDeriv S R 0 - (1 + 2 * R + 2 * Cerr) * δ ≤
      Real.exp (-S) * U mStar := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcore (le_of_lt (mul_pos hS (Real.exp_pos S)))
  have hlhs_simp :
      S * Real.exp S * (lbAntiDeriv S R 1 - lbAntiDeriv S R 0 - (1 + 2 * R + 2 * Cerr) * δ) =
      (Real.exp S - 1) - (R / S) * (Real.exp S - 1 - S) -
        S * Real.exp S * (1 + 2 * R + 2 * Cerr) * δ := by
    unfold lbAntiDeriv
    have hexp_cancel : Real.exp S * Real.exp (-S) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : S * Real.exp S * (((-1 / S + R / S ^ 2) * Real.exp (-S) +
        (R / S) * Real.exp (-S)) - (-1 / S + R / S ^ 2)) =
        (S * (-1 / S + R / S ^ 2 + R / S)) * (Real.exp S * Real.exp (-S)) -
          S * (-1 / S + R / S ^ 2) * Real.exp S := by ring
    simp only [mul_zero, mul_one, Real.exp_zero, add_zero]
    have h2 : S * Real.exp S * ((-1 / S + R / S ^ 2) * Real.exp (-S) + (R / S) * Real.exp (-S) -
        (-1 / S + R / S ^ 2) - (1 + 2 * R + 2 * Cerr) * δ) =
        S * Real.exp S * (((-1 / S + R / S ^ 2) * Real.exp (-S) + (R / S) * Real.exp (-S)) -
          (-1 / S + R / S ^ 2)) - S * Real.exp S * (1 + 2 * R + 2 * Cerr) * δ := by ring
    rw [h2, h1, hexp_cancel, mul_one]
    have hS_ne : S ≠ 0 := ne_of_gt hS
    field_simp [hS_ne]
    ring
  have hrhs_simp : S * Real.exp S * (Real.exp (-S) * U mStar) = S * U mStar := by
    have hexp_cancel : Real.exp S * Real.exp (-S) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      S * Real.exp S * (Real.exp (-S) * U mStar)
        = S * (Real.exp S * Real.exp (-S)) * U mStar := by ring
      _ = S * U mStar := by rw [hexp_cancel, mul_one]
  rw [hlhs_simp, hrhs_simp, hU_eq mStar hmStar_le] at hmul
  exact hmul

end Papers.arxiv_2607_08262
