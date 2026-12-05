module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.Defs
public import PaperLib.Statistics.TimeSeries.RhoMixing
public import PaperLib.Statistics.TimeSeries.RhoMixingVariance
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Higher-Order Moment Bounds under $\rho$-Mixing (`arXiv:2609.04638`, Lemma A.1 & Eq. (3.16))

This module proves the elementary real-power inequality (Lemma A.1)
and the one-step dyadic $L^p$ partial-sum moment recurrence for $p \in (2, 4]$ (equation `(3.16)`)
from Muneya Matsui, *"Can we further improve the central limit theorem for stationary
$\rho$-mixing sequences $?$"*, `arXiv:2609.04638` (`v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section ElementaryInequality

private lemma rpow_one_add_le_one_add_mul {r t : ℝ} (_hr0 : 0 ≤ r) (ht0 : 0 ≤ t)
    (hderiv_bound : ∀ u ∈ Set.Icc (0 : ℝ) t,
      r * (1 + u) ^ (r - 1) ≤ r * max ((1 + t) ^ (r - 1)) 1) :
    (1 + t) ^ r ≤ 1 + r * max ((1 + t) ^ (r - 1)) 1 * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · have hdiff : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ ↦ (1 + s) ^ r) (r * (1 + u) ^ (r - 1)) u := by
      intro u hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := (hasDerivAt_id u).const_add 1
      simpa using (h1.rpow_const (Or.inl hu1.ne'))
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (1 + s) ^ r)
      (fun u ↦ r * (1 + u) ^ (r - 1)) ht_pos
      (fun u hu ↦ (hdiff u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ hdiff u (Set.Ioo_subset_Icc_self hu))
    have hc_mem : c ∈ Set.Icc (0 : ℝ) t := Set.Ioo_subset_Icc_self hc
    have hslope : ((1 + t) ^ r - (1 + (0 : ℝ)) ^ r) / (t - 0) ≤
        r * max ((1 + t) ^ (r - 1)) 1 := by
      rw [← hmv]; exact hderiv_bound c hc_mem
    simp only [add_zero, Real.one_rpow, sub_zero] at hslope
    rw [div_le_iff₀ ht_pos] at hslope
    linarith

private lemma aux_lem_ineq_unit {a t : ℝ} (ha : 1 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ a ≤ 1 + t ^ a + a * max ((2 : ℝ) ^ (a - 2)) 1 * (t + t ^ (a - 1)) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [add_zero, Real.one_rpow, zero_add]
    have h2 : 0 ≤ (0 : ℝ) ^ a + a * max ((2 : ℝ) ^ (a - 2)) 1 * (0 : ℝ) ^ (a - 1) := by
      have ha_nn : 0 ≤ a := by linarith
      have hmax_nn : 0 ≤ max ((2 : ℝ) ^ (a - 2)) 1 := le_max_of_le_right zero_le_one
      have h0a : 0 ≤ (0 : ℝ) ^ a := Real.rpow_nonneg le_rfl _
      have h0a1 : 0 ≤ (0 : ℝ) ^ (a - 1) := Real.rpow_nonneg le_rfl _
      positivity
    linarith
  by_cases ha2 : a ≤ 2
  · have hmax : max ((2 : ℝ) ^ (a - 2)) 1 = 1 :=
      max_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    rw [hmax, mul_one]
    have hr0 : 0 ≤ a - 1 := by linarith
    have hr1 : a - 1 ≤ 1 := by linarith
    have hpow_le1 : ∀ u ∈ Set.Icc (0 : ℝ) t, (1 + u) ^ (a - 2) ≤ 1 := fun u hu ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (by linarith)
    have hmv := rpow_one_add_le_one_add_mul (r := a - 1) hr0 ht0 fun u hu ↦ by
      have hmax1 : max ((1 + t) ^ (a - 1 - 1)) 1 = 1 :=
        max_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
      rw [hmax1, mul_one]
      have hsub : a - 1 - 1 = a - 2 := by ring
      rw [hsub]
      exact mul_le_of_le_one_right hr0 (hpow_le1 u hu)
    have hmax1 : max ((1 + t) ^ (a - 1 - 1)) 1 = 1 :=
      max_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    rw [hmax1, mul_one] at hmv
    have ht_le_rpow : t ≤ t ^ (a - 1) := by
      calc
        t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (a - 1) := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hr1
    have h1tr : (1 + t) ^ (a - 1) ≤ 1 + t ^ (a - 1) := by nlinarith
    have ha_split : (1 + t) ^ a = (1 + t) * (1 + t) ^ (a - 1) := by
      calc
        (1 + t) ^ a = (1 + t) ^ (1 + (a - 1)) := by congr 1; ring
        _ = (1 + t) ^ (1 : ℝ) * (1 + t) ^ (a - 1) := Real.rpow_add (by linarith) _ _
        _ = (1 + t) * (1 + t) ^ (a - 1) := by rw [Real.rpow_one]
    have hta_split : t ^ a = t * t ^ (a - 1) := by
      calc
        t ^ a = t ^ (1 + (a - 1)) := by congr 1; ring
        _ = t ^ (1 : ℝ) * t ^ (a - 1) := Real.rpow_add ht_pos _ _
        _ = t * t ^ (a - 1) := by rw [Real.rpow_one]
    have hnonneg_sum : 0 ≤ t + t ^ (a - 1) := by positivity
    calc
      (1 + t) ^ a = (1 + t) * (1 + t) ^ (a - 1) := ha_split
      _ ≤ (1 + t) * (1 + t ^ (a - 1)) := by gcongr
      _ = 1 + t * t ^ (a - 1) + 1 * (t + t ^ (a - 1)) := by ring
      _ ≤ 1 + t ^ a + a * (t + t ^ (a - 1)) := by rw [hta_split]; gcongr
  push Not at ha2
  have hmax : max ((2 : ℝ) ^ (a - 2)) 1 = (2 : ℝ) ^ (a - 2) :=
    max_eq_left (Real.one_le_rpow (by norm_num) (by linarith))
  rw [hmax]
  by_cases ha3 : a ≤ 3
  · have hr0 : 0 ≤ a - 1 := by linarith
    have hs0 : 0 ≤ a - 2 := by linarith
    have hs1 : a - 2 ≤ 1 := by linarith
    have hmv := rpow_one_add_le_one_add_mul (r := a - 1) hr0 ht0 fun u hu ↦ by
      have hsub : a - 1 - 1 = a - 2 := by ring
      rw [hsub]
      have h1 : (1 + u) ^ (a - 2) ≤ (1 + t) ^ (a - 2) :=
        Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) hs0
      have h2 : (1 + t) ^ (a - 2) ≤ max ((1 + t) ^ (a - 2)) 1 := le_max_left _ _
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hr0
    have hmax_le : max ((1 + t) ^ (a - 1 - 1)) 1 ≤ (2 : ℝ) ^ (a - 2) := by
      have hsub : a - 1 - 1 = a - 2 := by ring
      rw [hsub]
      exact max_le (Real.rpow_le_rpow (by linarith) (by linarith) hs0)
        (Real.one_le_rpow (by norm_num) hs0)
    have h1tr : (1 + t) ^ (a - 1) ≤ 1 + (a - 1) * (2 : ℝ) ^ (a - 2) * t := by
      have : 0 ≤ (a - 1) * t := mul_nonneg hr0 ht0
      nlinarith
    have ha_split : (1 + t) ^ a = (1 + t) * (1 + t) ^ (a - 1) := by
      calc
        (1 + t) ^ a = (1 + t) ^ (1 + (a - 1)) := by congr 1; ring
        _ = (1 + t) ^ (1 : ℝ) * (1 + t) ^ (a - 1) := Real.rpow_add (by linarith) _ _
        _ = (1 + t) * (1 + t) ^ (a - 1) := by rw [Real.rpow_one]
    have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a - 2) := Real.one_le_rpow (by norm_num) hs0
    have ht2_le : t ^ 2 ≤ t ^ (a - 1) := by
      have : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith)
    have hta_nn : 0 ≤ t ^ a := Real.rpow_nonneg ht0 a
    have h2s_nn : 0 ≤ (2 : ℝ) ^ (a - 2) := by positivity
    calc
      (1 + t) ^ a = (1 + t) * (1 + t) ^ (a - 1) := ha_split
      _ ≤ (1 + t) * (1 + (a - 1) * (2 : ℝ) ^ (a - 2) * t) := by gcongr
      _ = 1 + t + (a - 1) * (2 : ℝ) ^ (a - 2) * t + (a - 1) * (2 : ℝ) ^ (a - 2) * t ^ 2 := by
            ring
      _ ≤ 1 + (2 : ℝ) ^ (a - 2) * t + (a - 1) * (2 : ℝ) ^ (a - 2) * t +
            a * (2 : ℝ) ^ (a - 2) * t ^ (a - 1) + t ^ a := by
            have h1 : t ≤ (2 : ℝ) ^ (a - 2) * t := by nlinarith
            have h2 : (a - 1) * (2 : ℝ) ^ (a - 2) * t ^ 2 ≤
                a * (2 : ℝ) ^ (a - 2) * t ^ (a - 1) := by
              have : (a - 1) * t ^ 2 ≤ a * t ^ (a - 1) := by nlinarith [sq_nonneg t]
              nlinarith
            linarith
      _ = 1 + t ^ a + a * (2 : ℝ) ^ (a - 2) * (t + t ^ (a - 1)) := by ring
  · push Not at ha3
    let f : ℝ → ℝ := fun u ↦
      1 + u ^ a + a * (2 : ℝ) ^ (a - 2) * (u + u ^ (a - 1)) - (1 + u) ^ a
    let df : ℝ → ℝ := fun u ↦
      a * (u ^ (a - 1) + (2 : ℝ) ^ (a - 2) + (a - 1) * (2 : ℝ) ^ (a - 2) * u ^ (a - 2) -
        (1 + u) ^ (a - 1))
    have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt f (df u) u := by
      intro u hu
      have hu1 : 0 < 1 + u := by linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ a) (a * u ^ (a - 1)) u := by
        simpa using ((hasDerivAt_id u).rpow_const (Or.inl hu.ne')).const_add 1
      have hd2 : HasDerivAt (fun s : ℝ ↦ s + s ^ (a - 1)) (1 + (a - 1) * u ^ (a - 2)) u := by
        have hsub : a - 1 - 1 = a - 2 := by ring
        have h2 := (hasDerivAt_id u).rpow_const (p := a - 1) (Or.inl hu.ne')
        rw [hsub] at h2
        refine ((hasDerivAt_id u).add h2).congr_deriv ?_
        simp
      have hd3 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ a) (a * (1 + u) ^ (a - 1)) u := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := (hasDerivAt_id u).const_add 1
        simpa using h1.rpow_const (Or.inl hu1.ne')
      have htot := (hd1.add (hd2.const_mul (a * (2 : ℝ) ^ (a - 2)))).sub hd3
      refine htot.congr_deriv ?_
      dsimp only [df]; ring
    have hmono : MonotoneOn f (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun u hu ↦ (hderiv u (zero_lt_one.trans_le hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ ?_)
        (fun u hu ↦ ?_)
      · rw [interior_Ici] at hu
        exact (hderiv u (zero_lt_one.trans hu)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hu
        have hu1 : 1 < u := hu
        have hu_pos : 0 < u := zero_lt_one.trans hu1
        rw [(hderiv u hu_pos).deriv]
        dsimp only [df]
        have hz0 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
        have hz1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1.le
        have hr0 : 0 ≤ a - 1 := by linarith
        have hs0 : 0 ≤ a - 2 := by linarith
        have hmv_z := rpow_one_add_le_one_add_mul (r := a - 1) hr0 hz0 fun v hv ↦ by
          have hsub : a - 1 - 1 = a - 2 := by ring
          rw [hsub]
          have h1 : (1 + v) ^ (a - 2) ≤ (1 + u⁻¹) ^ (a - 2) :=
            Real.rpow_le_rpow (by linarith [hv.1]) (by linarith [hv.2]) hs0
          have h2 : (1 + u⁻¹) ^ (a - 2) ≤ max ((1 + u⁻¹) ^ (a - 2)) 1 := le_max_left _ _
          exact mul_le_mul_of_nonneg_left (h1.trans h2) hr0
        have hmax_z : max ((1 + u⁻¹) ^ (a - 1 - 1)) 1 ≤ (2 : ℝ) ^ (a - 2) := by
          have hsub : a - 1 - 1 = a - 2 := by ring
          rw [hsub]
          exact max_le (Real.rpow_le_rpow (by linarith) (by linarith) hs0)
            (Real.one_le_rpow (by norm_num) hs0)
        have h1zr : (1 + u⁻¹) ^ (a - 1) ≤ 1 + (a - 1) * (2 : ℝ) ^ (a - 2) * u⁻¹ := by
          have : 0 ≤ (a - 1) * u⁻¹ := mul_nonneg hr0 hz0
          nlinarith
        have hur_pos : 0 < u ^ (a - 1) := Real.rpow_pos_of_pos hu_pos _
        have h1u_eq : (1 + u) ^ (a - 1) = u ^ (a - 1) * (1 + u⁻¹) ^ (a - 1) := by
          rw [← Real.mul_rpow hu_pos.le (by positivity), mul_add, mul_one,
            mul_inv_cancel₀ hu_pos.ne', add_comm]
        have hu_pow_eq : u ^ (a - 1) * u⁻¹ = u ^ (a - 2) := by
          have ha_eq : a - 1 = (a - 2) + 1 := by ring
          rw [ha_eq, Real.rpow_add hu_pos, Real.rpow_one, mul_assoc,
            mul_inv_cancel₀ hu_pos.ne', mul_one]
        have h1u_bound : (1 + u) ^ (a - 1) ≤
            u ^ (a - 1) + (a - 1) * (2 : ℝ) ^ (a - 2) * u ^ (a - 2) := by
          calc
            (1 + u) ^ (a - 1) = u ^ (a - 1) * (1 + u⁻¹) ^ (a - 1) := h1u_eq
            _ ≤ u ^ (a - 1) * (1 + (a - 1) * (2 : ℝ) ^ (a - 2) * u⁻¹) := by gcongr
            _ = u ^ (a - 1) + (a - 1) * (2 : ℝ) ^ (a - 2) * (u ^ (a - 1) * u⁻¹) := by ring
            _ = u ^ (a - 1) + (a - 1) * (2 : ℝ) ^ (a - 2) * u ^ (a - 2) := by rw [hu_pow_eq]
        have h2s_pos : 0 ≤ (2 : ℝ) ^ (a - 2) := by positivity
        nlinarith
    have hf1 : 0 ≤ f 1 := by
      simp only [f, Real.one_rpow]
      have h11 : (1 + (1 : ℝ)) ^ a = (2 : ℝ) ^ a := by norm_num
      have h2a : (2 : ℝ) ^ a = 4 * (2 : ℝ) ^ (a - 2) := by
        have ha_eq : a = 2 + (a - 2) := by ring
        rw [ha_eq, Real.rpow_add (by norm_num)]
        norm_num
      rw [h11, h2a]
      have : 0 ≤ (2 : ℝ) ^ (a - 2) := by positivity
      nlinarith
    have htinv_ge1 : (1 : ℝ) ≤ t⁻¹ := by rw [one_le_inv₀ ht_pos]; exact ht1
    have hftinv : 0 ≤ f t⁻¹ := hf1.trans (hmono le_rfl htinv_ge1 htinv_ge1)
    have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht_pos a
    have hsymm : f t = t ^ a * f t⁻¹ := by
      simp only [f]
      have htinv_a : t ^ a * (t⁻¹) ^ a = 1 := by
        rw [← Real.mul_rpow ht_pos.le (inv_nonneg.mpr ht_pos.le),
          mul_inv_cancel₀ ht_pos.ne', Real.one_rpow]
      have htinv_r : t ^ a * (t⁻¹) ^ (a - 1) = t := by
        have hta : t ^ a = t * t ^ (a - 1) := by
          calc
            t ^ a = t ^ (1 + (a - 1)) := by congr 1; ring
            _ = t * t ^ (a - 1) := by rw [Real.rpow_add ht_pos, Real.rpow_one]
        rw [hta, mul_assoc, ← Real.mul_rpow ht_pos.le (inv_nonneg.mpr ht_pos.le),
          mul_inv_cancel₀ ht_pos.ne', Real.one_rpow, mul_one]
      have htinv_1 : t ^ a * t⁻¹ = t ^ (a - 1) := by
        have hta : t ^ a = t ^ (a - 1) * t := by
          calc
            t ^ a = t ^ ((a - 1) + 1) := by congr 1; ring
            _ = t ^ (a - 1) * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
        rw [hta, mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one]
      have h1t_eq : t ^ a * (1 + t⁻¹) ^ a = (1 + t) ^ a := by
        rw [← Real.mul_rpow ht_pos.le (by positivity), mul_add, mul_one,
          mul_inv_cancel₀ ht_pos.ne', add_comm]
      symm
      calc
        t ^ a * (1 + (t⁻¹) ^ a + a * (2 : ℝ) ^ (a - 2) * (t⁻¹ + (t⁻¹) ^ (a - 1)) -
            (1 + t⁻¹) ^ a)
            = t ^ a + t ^ a * (t⁻¹) ^ a +
                a * (2 : ℝ) ^ (a - 2) * (t ^ a * t⁻¹ + t ^ a * (t⁻¹) ^ (a - 1)) -
                t ^ a * (1 + t⁻¹) ^ a := by ring
        _ = t ^ a + 1 + a * (2 : ℝ) ^ (a - 2) * (t ^ (a - 1) + t) - (1 + t) ^ a := by
              rw [htinv_a, htinv_1, htinv_r, h1t_eq]
        _ = 1 + t ^ a + a * (2 : ℝ) ^ (a - 2) * (t + t ^ (a - 1)) - (1 + t) ^ a := by ring
    have hft_nn : 0 ≤ f t := by rw [hsymm]; exact mul_nonneg hta_pos.le hftinv
    simp only [f] at hft_nn
    linarith

/-- Lemma A.1 (`\label{aux:lem:ineq}` in `arXiv:2609.04638`):
For all $x, y \ge 0$ and $a \ge 1$,
$(x + y)^a \le x^a + y^a + a (2^{a-2} \vee 1) (x^{a-1} y + x y^{a-1})$. -/
theorem aux_lem_ineq {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 1 ≤ a) :
    (x + y) ^ a ≤
      x ^ a + y ^ a + a * max ((2 : ℝ) ^ (a - 2)) 1 * (x ^ (a - 1) * y + x * y ^ (a - 1)) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hmax_nn : 0 ≤ max ((2 : ℝ) ^ (a - 2)) 1 := le_max_of_le_right zero_le_one
  have hsymm_goal : ∀ u v : ℝ, 0 < u → 0 ≤ v → v ≤ u →
      (u + v) ^ a ≤
        u ^ a + v ^ a + a * max ((2 : ℝ) ^ (a - 2)) 1 * (u ^ (a - 1) * v + u * v ^ (a - 1)) := by
    intro u v hu hv hvu
    have ht0 : 0 ≤ v / u := div_nonneg hv hu.le
    have ht1 : v / u ≤ 1 := (div_le_one hu).mpr hvu
    have h1 := aux_lem_ineq_unit ha ht0 ht1
    have hua_pos : 0 < u ^ a := Real.rpow_pos_of_pos hu a
    have h2 := mul_le_mul_of_nonneg_left h1 hua_pos.le
    have hlhs : u ^ a * (1 + v / u) ^ a = (u + v) ^ a := by
      rw [← Real.mul_rpow hu.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hu.ne']
    have hva : u ^ a * (v / u) ^ a = v ^ a := by
      rw [← Real.mul_rpow hu.le ht0, mul_div_cancel₀ _ hu.ne']
    have hurv : u ^ a * (v / u) = u ^ (a - 1) * v := by
      have hua : u ^ a = u ^ (a - 1) * u := by
        calc
          u ^ a = u ^ ((a - 1) + 1) := by congr 1; ring
          _ = u ^ (a - 1) * u := by rw [Real.rpow_add hu, Real.rpow_one]
      rw [hua, mul_assoc, mul_div_cancel₀ _ hu.ne']
    have huvr : u ^ a * (v / u) ^ (a - 1) = u * v ^ (a - 1) := by
      have hua : u ^ a = u * u ^ (a - 1) := by
        calc
          u ^ a = u ^ (1 + (a - 1)) := by congr 1; ring
          _ = u * u ^ (a - 1) := by rw [Real.rpow_add hu, Real.rpow_one]
      rw [hua, mul_assoc, ← Real.mul_rpow hu.le ht0, mul_div_cancel₀ _ hu.ne']
    rw [hlhs] at h2
    calc
      (u + v) ^ a
          ≤ u ^ a * (1 + (v / u) ^ a +
              a * max ((2 : ℝ) ^ (a - 2)) 1 * (v / u + (v / u) ^ (a - 1))) := h2
      _ = u ^ a + u ^ a * (v / u) ^ a +
            a * max ((2 : ℝ) ^ (a - 2)) 1 * (u ^ a * (v / u) + u ^ a * (v / u) ^ (a - 1)) := by
            ring
      _ = u ^ a + v ^ a +
            a * max ((2 : ℝ) ^ (a - 2)) 1 * (u ^ (a - 1) * v + u * v ^ (a - 1)) := by
            rw [hva, hurv, huvr]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_add, Real.zero_rpow ha_pos.ne']
    have : 0 ≤ a * max ((2 : ℝ) ^ (a - 2)) 1 * ((0 : ℝ) ^ (a - 1) * y + 0 * y ^ (a - 1)) := by
      have : 0 ≤ (0 : ℝ) ^ (a - 1) := Real.rpow_nonneg le_rfl (a - 1)
      positivity
    linarith
  rcases le_total y x with hyx | hxy
  · exact hsymm_goal x y hx_pos hy hyx
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    have h := hsymm_goal y x hy_pos hx hxy
    have h1 : x + y = y + x := add_comm x y
    have h2 : x ^ a + y ^ a = y ^ a + x ^ a := add_comm _ _
    have h3 : x ^ (a - 1) * y + x * y ^ (a - 1) = y ^ (a - 1) * x + y * x ^ (a - 1) := by ring
    rw [h1, h2, h3]
    exact h

end ElementaryInequality

section FourthMomentBound

lemma identDistrib_shiftedPartialSum_of_stat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (m : ℤ) (n : ℕ) :
    IdentDistrib (shiftedPartialSum X m n) (partialSum X n) μ μ := by
  refine ⟨(measurable_shiftedPartialSum hX_meas m n).aemeasurable,
    (measurable_shiftedPartialSum hX_meas 0 n).aemeasurable, ?_⟩
  have hshift := hX_stat.map_intShift m
  let evalSum : (ℤ → ℝ) → ℝ := fun f ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), f i
  have heval_meas : Measurable evalSum :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmap0 : (μ.map fun ω t ↦ X t ω).map evalSum = μ.map (partialSum X n) := by
    rw [Measure.map_map heval_meas (Measurable.of_eval hX_meas)]
    congr 1; ext ω; simp [evalSum, partialSum_apply, shiftedPartialSum_apply]
  have hmapm : ((μ.map fun ω t ↦ X t ω).map (intCoordShift m)).map evalSum =
      μ.map (shiftedPartialSum X m n) := by
    rw [Measure.map_map heval_meas (measurable_intCoordShift m),
      Measure.map_map (heval_meas.comp (measurable_intCoordShift m))
        (Measurable.of_eval hX_meas)]
    congr 1; ext ω
    simp only [Function.comp_apply, evalSum, intCoordShift_apply, shiftedPartialSum_apply]
    refine Finset.sum_bij (fun i _ ↦ m + i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun b hb ↦ ?_) (fun _ _ ↦ by rw [add_comm])
    · simp only [Finset.mem_Icc] at hi ⊢; exact ⟨by linarith, by linarith⟩
    · simp only [Finset.mem_Icc] at hb
      exact ⟨b - m, Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, add_sub_cancel m b⟩
  rw [← hmapm, ← hmap0, hshift]

lemma identDistrib_shiftedPartialSum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) (m : ℤ) (n : ℕ) :
    IdentDistrib (shiftedPartialSum X m n) (partialSum X n) μ μ :=
  identDistrib_shiftedPartialSum_of_stat hX.measurable hX.stationary m n

lemma memLp_shiftedPartialSum_of_stat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) {p : ℝ≥0∞}
    (hXp : MemLp (X 0) p μ) (m : ℤ) (n : ℕ) :
    MemLp (shiftedPartialSum X m n) p μ := by
  have hterm : ∀ i : ℤ, MemLp (X i) p μ := by
    intro i
    have hid : IdentDistrib (X i) (X 0) μ μ := by
      refine ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
      have hshift := hX_stat.map_intShift i
      have hp0 : Measurable (fun f : ℤ → ℝ ↦ f 0) := measurable_pi_apply 0
      have hmap0 : (μ.map fun ω t ↦ X t ω).map (fun f : ℤ → ℝ ↦ f 0) = μ.map (X 0) := by
        rw [Measure.map_map hp0 (Measurable.of_eval hX_meas)]; rfl
      have hmapi : ((μ.map fun ω t ↦ X t ω).map (intCoordShift i)).map
          (fun f : ℤ → ℝ ↦ f 0) = μ.map (X i) := by
        rw [Measure.map_map hp0 (measurable_intCoordShift i),
          Measure.map_map (hp0.comp (measurable_intCoordShift i))
            (Measurable.of_eval hX_meas)]
        congr 1; funext ω; simp [intCoordShift_apply]
      rw [← hmapi, ← hmap0, hshift]
    exact hid.symm.memLp_snd hXp
  have hsum : ∀ s : Finset ℤ, MemLp (fun ω ↦ ∑ i ∈ s, X i ω) p μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  exact hsum _

lemma memLp_shiftedPartialSum_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) {p : ℝ≥0∞}
    (hXp : MemLp (X 0) p μ) (m : ℤ) (n : ℕ) :
    MemLp (shiftedPartialSum X m n) p μ :=
  memLp_shiftedPartialSum_of_stat hX.measurable hX.stationary hXp m n

private lemma memLp_separated_blocks_setup {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω))
    {p : ℝ} (hp2 : 2 < p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (m ℓ : ℕ) :
    let U := partialSum X m
    let V := shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m
    Measurable U ∧ Measurable V ∧
      MemLp U (ENNReal.ofReal p) μ ∧ MemLp V (ENNReal.ofReal p) μ ∧
      IdentDistrib V U μ μ ∧ ∫ ω, |V ω| ^ p ∂μ = ∫ ω, |U ω| ^ p ∂μ := by
  intro U V
  have hp_pos : 0 < p := by linarith
  have hU_meas : Measurable U := measurable_shiftedPartialSum hX_meas 0 m
  have hV_meas : Measurable V := measurable_shiftedPartialSum hX_meas ((m + ℓ : ℕ) : ℤ) m
  have hU_memLp : MemLp U (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp 0 m
  have hV_memLp : MemLp V (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp ((m + ℓ : ℕ) : ℤ) m
  have hV_id : IdentDistrib V U μ μ :=
    identDistrib_shiftedPartialSum_of_stat hX_meas hX_stat ((m + ℓ : ℕ) : ℤ) m
  have hV_int_p : ∫ ω, |V ω| ^ p ∂μ = ∫ ω, |U ω| ^ p ∂μ :=
    (hV_id.comp (u := fun x : ℝ ↦ |x| ^ p)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable).integral_eq
  exact ⟨hU_meas, hV_meas, hU_memLp, hV_memLp, hV_id, hV_int_p⟩

private lemma integral_rpow_q2_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω))
    (hX_mean : ∫ ω, X 0 ω ∂μ = 0) {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (m ℓ : ℕ) :
    let q₂ : ℝ := p / 2
    let a_m := (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p)
    (∫ ω, (|partialSum X m ω| * |shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m ω|) ^ q₂ ∂μ) ^ (1 / q₂) ≤
      rhoCoeff X μ ℓ ^ (2 / p) * a_m ^ 2 + sigma X μ m ^ 2 := by
  intro q₂ a_m
  have hp_pos : 0 < p := by linarith
  have hq2_pos : 0 < q₂ := by dsimp only [q₂]; positivity
  set U : Ω → ℝ := partialSum X m
  set V : Ω → ℝ := shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m
  obtain ⟨hU_meas, hV_meas, hU_memLp, hV_memLp, hV_id, hV_int_p⟩ :=
    memLp_separated_blocks_setup hX_meas hX_stat hp2 hXp m ℓ
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp2.le
  have hU_mem2 : MemLp U 2 μ := hU_memLp.mono_exponent h2_le_p
  have hX_mem2 : MemLp (X 0) 2 μ := hXp.mono_exponent h2_le_p
  have hU_int_sq : ∫ ω, U ω ^ 2 ∂μ = sigma X μ m ^ 2 := by
    have hvar := variance_eq_sub hU_mem2
    have hU_mean : ∫ ω, U ω ∂μ = 0 :=
      integral_shiftedPartialSum_eq_zero hX_meas hX_stat hX_mem2 hX_mean 0 m
    rw [hU_mean] at hvar
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Pi.pow_apply] at hvar
    rw [sq_sigma, ← hvar]
  have hU_int_p : Integrable (fun ω ↦ |U ω| ^ p) μ := by
    have h := hU_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h
    exact h
  have hV_int_p' : Integrable (fun ω ↦ |V ω| ^ p) μ := by
    have h := hV_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h
    exact h
  let f : Ω → ℝ := fun ω ↦ |U ω| ^ q₂
  let g : Ω → ℝ := fun ω ↦ |V ω| ^ q₂
  have hf_sq : ∀ ω, f ω ^ 2 = |U ω| ^ p := fun ω ↦ by
    dsimp only [f]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; dsimp only [q₂]; push_cast; ring
  have hg_sq : ∀ ω, g ω ^ 2 = |V ω| ^ p := fun ω ↦ by
    dsimp only [g]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; dsimp only [q₂]; push_cast; ring
  have hf_mem2 : MemLp f 2 μ := by
    have hf_meas : Measurable f := hU_meas.norm.pow_const q₂
    rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
    simpa [hf_sq] using hU_int_p
  have hg_mem2 : MemLp g 2 μ := by
    have hg_meas : Measurable g := hV_meas.norm.pow_const q₂
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    simpa [hg_sq] using hV_int_p'
  have hf_past : Measurable[pastSigma X (m : ℤ)] f := by
    have h0m : (0 : ℤ) + (m : ℤ) = (m : ℤ) := zero_add _
    have hU_past : Measurable[pastSigma X (m : ℤ)] U :=
      h0m ▸ measurable_pastSigma_shiftedPartialSum (X := X) 0 m
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr hq2_pos.le).measurable.comp hU_past
  have hg_fut : Measurable[futureSigma X ((m + ℓ + 1 : ℕ) : ℤ)] g := by
    have hml : ((m + ℓ : ℕ) : ℤ) + 1 = ((m + ℓ + 1 : ℕ) : ℤ) := by push_cast; ring
    have hV_fut : Measurable[futureSigma X ((m + ℓ + 1 : ℕ) : ℤ)] V :=
      hml ▸ measurable_futureSigma_shiftedPartialSum (X := X) ((m + ℓ : ℕ) : ℤ) m
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr hq2_pos.le).measurable.comp hV_fut
  have hcov := abs_cov_le_rhoMixing_mul_sqrt_var (μ := μ) hf_past hg_fut hf_mem2 hg_mem2
  have hrho_shift : rhoMixing (pastSigma X (m : ℤ))
      (futureSigma X ((m + ℓ + 1 : ℕ) : ℤ)) μ ≤ rhoCoeff X μ ℓ := by
    have hlag : ((m + ℓ + 1 : ℕ) : ℤ) = (m : ℤ) + ((ℓ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hlag]
    exact (rhoMixing_pastSigma_futureSigma_le X μ (m : ℤ) (ℓ + 1)).trans
      (rhoCoeff_anti X μ (Nat.le_succ ℓ))
  have hvar_f : Var[f; μ] ≤ ∫ ω, |U ω| ^ p ∂μ := by
    rw [variance_eq_sub hf_mem2]
    have : ∀ ω, (f ^ 2) ω = |U ω| ^ p := fun ω ↦ by simp [Pi.pow_apply, hf_sq]
    simp_rw [this]
    linarith [sq_nonneg (∫ ω, f ω ∂μ)]
  have hvar_g : Var[g; μ] ≤ ∫ ω, |U ω| ^ p ∂μ := by
    rw [variance_eq_sub hg_mem2, ← hV_int_p]
    have : ∀ ω, (g ^ 2) ω = |V ω| ^ p := fun ω ↦ by simp [Pi.pow_apply, hg_sq]
    simp_rw [this]
    linarith [sq_nonneg (∫ ω, g ω ∂μ)]
  have hcov_bound : |cov[f, g; μ]| ≤ rhoCoeff X μ ℓ * ∫ ω, |U ω| ^ p ∂μ := by
    have hsqrt_le : Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] ≤ ∫ ω, |U ω| ^ p ∂μ := by
      calc
        Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ]
            ≤ Real.sqrt (∫ ω, |U ω| ^ p ∂μ) * Real.sqrt (∫ ω, |U ω| ^ p ∂μ) := by gcongr
        _ = ∫ ω, |U ω| ^ p ∂μ :=
              Real.mul_self_sqrt (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    calc
      |cov[f, g; μ]|
          ≤ rhoMixing (pastSigma X (m : ℤ))
              (futureSigma X ((m + ℓ + 1 : ℕ) : ℤ)) μ *
              Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := hcov
      _ ≤ rhoCoeff X μ ℓ * (Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ]) := by
            rw [mul_assoc]; gcongr
      _ ≤ rhoCoeff X μ ℓ * ∫ ω, |U ω| ^ p ∂μ := by
            gcongr; exact rhoCoeff_nonneg X μ ℓ
  have hmean_fg : (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) ≤ sigma X μ m ^ p := by
    have hfg_id : IdentDistrib g f μ μ :=
      hV_id.comp (u := fun x : ℝ ↦ |x| ^ q₂)
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable
    rw [hfg_id.integral_eq, ← sq]
    have hq2_le2 : q₂ ≤ 2 := by dsimp only [q₂]; linarith
    have h1 : eLpNorm U (ENNReal.ofReal q₂) μ ≤ eLpNorm U 2 μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hq2_le2)
    have hLHS_eq : (eLpNorm U (ENNReal.ofReal q₂) μ).toReal = (∫ ω, f ω ∂μ) ^ (1 / q₂) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (ENNReal.ofReal_pos.mpr hq2_pos).ne'
            ENNReal.ofReal_ne_top hU_mem2.aestronglyMeasurable,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hq2_pos.le,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (hU_meas.norm.pow_const q₂).aestronglyMeasurable]
      refine congr_arg (· ^ (1 / q₂)) (congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_))
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq2_pos.le]
    have hRHS_eq : (eLpNorm U 2 μ).toReal = sigma X μ m := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hU_mem2.aestronglyMeasurable,
        ← ENNReal.toReal_rpow]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hlint : (∫⁻ ω, ‖U ω‖ₑ ^ (2 : ℝ) ∂μ).toReal = ∫ ω, U ω ^ 2 ∂μ := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          (hU_meas.pow_const 2).aestronglyMeasurable]
        refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
      rw [h2, hlint, hU_int_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (sigma_nonneg X μ m)]
    have hnorm_le : (∫ ω, f ω ∂μ) ^ (1 / q₂) ≤ sigma X μ m := by
      rw [← hLHS_eq, ← hRHS_eq]
      exact ENNReal.toReal_mono hU_mem2.eLpNorm_ne_top h1
    have hf_nn : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h1' : ∫ ω, f ω ∂μ ≤ sigma X μ m ^ q₂ := by
      calc
        ∫ ω, f ω ∂μ = ((∫ ω, f ω ∂μ) ^ (1 / q₂)) ^ q₂ := by
              rw [← Real.rpow_mul hf_nn, one_div_mul_cancel (by positivity), Real.rpow_one]
        _ ≤ sigma X μ m ^ q₂ := Real.rpow_le_rpow (by positivity) hnorm_le (by positivity)
    calc
      (∫ ω, f ω ∂μ) ^ 2 ≤ (sigma X μ m ^ q₂) ^ 2 := pow_le_pow_left₀ hf_nn h1' 2
      _ = sigma X μ m ^ p := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (sigma_nonneg X μ m)]
            congr 1; dsimp only [q₂]; push_cast; ring
  have hfg_int : ∫ ω, (|U ω| * |V ω|) ^ q₂ ∂μ ≤ rhoCoeff X μ ℓ * a_m ^ p + sigma X μ m ^ p := by
    have hrew : ∀ ω, (|U ω| * |V ω|) ^ q₂ = f ω * g ω := fun ω ↦ by
      dsimp only [f, g]; exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    simp_rw [hrew]
    have hcov_eq : ∫ ω, f ω * g ω ∂μ = cov[f, g; μ] + (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
      rw [covariance_eq_sub hf_mem2 hg_mem2]; simp only [Pi.mul_apply]; ring
    have ha_pow : a_m ^ p = ∫ ω, |U ω| ^ p ∂μ := by
      dsimp only [a_m]
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hcov_eq, ha_pow]
    linarith [(abs_le.mp hcov_bound).2, hmean_fg]
  have h1q2 : 1 / q₂ = 2 / p := by dsimp only [q₂]; field_simp [hp_pos.ne']
  have h2p_le1 : 2 / p ≤ 1 := (div_le_one hp_pos).mpr hp2.le
  have hsubadd : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (A + B) ^ (2 / p) ≤ A ^ (2 / p) + B ^ (2 / p) := by
    intro A B hA hB
    rcases eq_or_lt_of_le hA with rfl | hA_pos
    · simp [Real.zero_rpow (by positivity : (2 / p) ≠ 0)]
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · simp [Real.zero_rpow (by positivity : (2 / p) ≠ 0)]
    have hAB_pos : 0 < A + B := by linarith
    have h1 : A / (A + B) ≤ (A / (A + B)) ^ (2 / p) := by
      calc
        A / (A + B) = (A / (A + B)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (A / (A + B)) ^ (2 / p) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity)
                ((div_le_one hAB_pos).mpr (by linarith)) h2p_le1
    have h2 : B / (A + B) ≤ (B / (A + B)) ^ (2 / p) := by
      calc
        B / (A + B) = (B / (A + B)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (B / (A + B)) ^ (2 / p) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity)
                ((div_le_one hAB_pos).mpr (by linarith)) h2p_le1
    rw [Real.div_rpow hA hAB_pos.le] at h1
    rw [Real.div_rpow hB hAB_pos.le] at h2
    rw [div_le_div_iff₀ hAB_pos (Real.rpow_pos_of_pos hAB_pos _)] at h1 h2
    have hsum : (A + B) * (A + B) ^ (2 / p) ≤ (A + B) * (A ^ (2 / p) + B ^ (2 / p)) := by
      linarith
    exact le_of_mul_le_mul_left hsum hAB_pos
  have ha_nn : 0 ≤ a_m :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  rw [h1q2]
  calc
    (∫ ω, (|U ω| * |V ω|) ^ q₂ ∂μ) ^ (2 / p)
        ≤ (rhoCoeff X μ ℓ * a_m ^ p + sigma X μ m ^ p) ^ (2 / p) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)
              hfg_int (by positivity)
    _ ≤ (rhoCoeff X μ ℓ * a_m ^ p) ^ (2 / p) + (sigma X μ m ^ p) ^ (2 / p) :=
            hsubadd _ _ (mul_nonneg (rhoCoeff_nonneg X μ ℓ) (Real.rpow_nonneg ha_nn p))
              (Real.rpow_nonneg (sigma_nonneg X μ m) p)
    _ = rhoCoeff X μ ℓ ^ (2 / p) * a_m ^ 2 + sigma X μ m ^ 2 := by
            rw [Real.mul_rpow (rhoCoeff_nonneg X μ ℓ) (Real.rpow_nonneg ha_nn p),
              ← Real.rpow_mul ha_nn, ← Real.rpow_mul (sigma_nonneg X μ m)]
            have hp_eq : p * (2 / p) = (2 : ℕ) := by push_cast; field_simp [hp_pos.ne']
            rw [hp_eq, Real.rpow_natCast, Real.rpow_natCast]

private lemma cross_moment_holder_core {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p C_rho C_sig : ℝ} (hp2 : 2 < p)
    {A B : Ω → ℝ} (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA_mem : MemLp A (ENNReal.ofReal p) μ) (hB_mem : MemLp B (ENNReal.ofReal p) μ)
    (hprod_bound : (∫ ω, (|A ω| * |B ω|) ^ (p / 2) ∂μ) ^ (1 / (p / 2)) ≤
      C_rho * ((∫ ω, |A ω| ^ p ∂μ) ^ (1 / p)) ^ 2 + C_sig) :
    let a_m := (∫ ω, |A ω| ^ p ∂μ) ^ (1 / p)
    ∫ ω, |A ω| ^ (p - 1) * |B ω| ∂μ ≤ C_rho * a_m ^ p + C_sig * a_m ^ (p - 2) := by
  intro a_m
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  let q₁ : ℝ := p / (p - 2)
  let q₂ : ℝ := p / 2
  have hq₁_gt1 : 1 < q₁ := (one_lt_div hp2_pos).mpr (by linarith)
  have hq₂_gt1 : 1 < q₂ := (one_lt_div (by norm_num)).mpr hp2
  have hconj : q₁.HolderConjugate q₂ := by
    rw [Real.holderConjugate_iff]; refine ⟨hq₁_gt1, ?_⟩; dsimp only [q₁, q₂]
    field_simp [hp_pos.ne']; ring
  have hA_int_lt : ∫⁻ ω, ‖A ω‖ₑ ^ p ∂μ < ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hA_mem.aestronglyMeasurable).mp hA_mem.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp_pos.le] at h
  have hB_int_lt : ∫⁻ ω, ‖B ω‖ₑ ^ p ∂μ < ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hB_mem.aestronglyMeasurable).mp hB_mem.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp_pos.le] at h
  have hf_mem : MemLp (fun ω ↦ |A ω| ^ (p - 2)) (ENNReal.ofReal q₁) μ := by
    have hf_meas : Measurable (fun ω ↦ |A ω| ^ (p - 2)) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp2_pos.le).measurable.comp hA_meas
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr
      (by positivity)).ne' ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity)]
    have hrew : (fun ω ↦ ‖|A ω| ^ (p - 2)‖ₑ ^ q₁) = (fun ω ↦ ‖A ω‖ₑ ^ p) := by
      ext ω
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg (A ω)) (p - 2))
          (by positivity),
        ← Real.rpow_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (A ω)) hp_pos.le]
      congr 2; dsimp only [q₁]; field_simp [hp2_pos.ne']
    rw [hrew]; exact hA_int_lt
  have hg_mem : MemLp (fun ω ↦ |A ω| * |B ω|) (ENNReal.ofReal q₂) μ := by
    have hg_meas : Measurable (fun ω ↦ |A ω| * |B ω|) :=
      (continuous_abs.measurable.comp hA_meas).mul (continuous_abs.measurable.comp hB_meas)
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr
      (by positivity)).ne' ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity)]
    have hpoint : ∀ ω, ‖|A ω| * |B ω|‖ₑ ^ q₂ ≤ ‖A ω‖ₑ ^ p + ‖B ω‖ₑ ^ p := by
      intro ω
      rw [Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg (A ω)) (abs_nonneg (B ω)))
          (by positivity),
        Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (A ω)) hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (B ω)) hp_pos.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity),
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hsq : |A ω| ^ q₂ * |B ω| ^ q₂ ≤ ((|A ω| ^ q₂) ^ 2 + (|B ω| ^ q₂) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|A ω| ^ q₂ - |B ω| ^ q₂)]
      have hq2_sq : ∀ x : ℝ, 0 ≤ x → (x ^ q₂) ^ 2 = x ^ p := fun x hx ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        congr 1; dsimp only [q₂]; push_cast; ring
      rw [hq2_sq _ (abs_nonneg _), hq2_sq _ (abs_nonneg _)] at hsq
      linarith [Real.rpow_nonneg (abs_nonneg (A ω)) p, Real.rpow_nonneg (abs_nonneg (B ω)) p]
    refine (lintegral_mono hpoint).trans_lt ?_
    rw [lintegral_add_left (hA_meas.eNorm.pow_const p)]
    exact ENNReal.add_lt_top.mpr ⟨hA_int_lt, hB_int_lt⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (.of_forall fun ω ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    hf_mem hg_mem
  have hsplit_pow : ∀ ω, |A ω| ^ (p - 1) * |B ω| = |A ω| ^ (p - 2) * (|A ω| * |B ω|) := by
    intro ω
    have : p - 1 = (p - 2) + 1 := by ring
    rw [this, Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]; ring
  simp_rw [hsplit_pow]
  have hL1 : (∫ ω, (|A ω| ^ (p - 2)) ^ q₁ ∂μ) ^ (1 / q₁) = a_m ^ (p - 2) := by
    have hrew : ∀ ω, (|A ω| ^ (p - 2)) ^ q₁ = |A ω| ^ p := fun ω ↦ by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp only [q₁]; field_simp [hp2_pos.ne']
    simp_rw [hrew]
    dsimp only [a_m]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; dsimp only [q₁]; field_simp [hp_pos.ne']
  have ha_nn : 0 ≤ a_m :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hL2 : (∫ ω, (|A ω| * |B ω|) ^ q₂ ∂μ) ^ (1 / q₂) ≤ C_rho * a_m ^ 2 + C_sig := hprod_bound
  calc
    ∫ ω, |A ω| ^ (p - 2) * (|A ω| * |B ω|) ∂μ
        ≤ (∫ ω, (|A ω| ^ (p - 2)) ^ q₁ ∂μ) ^ (1 / q₁) *
            (∫ ω, (|A ω| * |B ω|) ^ q₂ ∂μ) ^ (1 / q₂) := hholder
    _ ≤ a_m ^ (p - 2) * (C_rho * a_m ^ 2 + C_sig) := by
          rw [hL1]; gcongr
    _ = C_rho * (a_m ^ (p - 2) * a_m ^ 2) + C_sig * a_m ^ (p - 2) := by ring
    _ = C_rho * a_m ^ p + C_sig * a_m ^ (p - 2) := by
          have hap : a_m ^ (p - 2) * a_m ^ 2 = a_m ^ p := by
            rw [← Real.rpow_natCast, ← Real.rpow_add' ha_nn (by linarith)]
            congr 1; push_cast; ring
          rw [hap]

private lemma cross_moment_separated_blocks_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω))
    (hX_mean : ∫ ω, X 0 ω ∂μ = 0) {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (m ℓ : ℕ) :
    let a_m := (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p)
    ∫ ω, |partialSum X m ω| ^ (p - 1) * |shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m ω| ∂μ ≤
      rhoCoeff X μ ℓ ^ (2 / p) * a_m ^ p + sigma X μ m ^ 2 * a_m ^ (p - 2) := by
  obtain ⟨hU_meas, hV_meas, hU_memLp, hV_memLp, _, _⟩ :=
    memLp_separated_blocks_setup hX_meas hX_stat hp2 hXp m ℓ
  exact cross_moment_holder_core hp2 hU_meas hV_meas hU_memLp hV_memLp
    (integral_rpow_q2_mul_le hX_meas hX_stat hX_mean hp2 hp4 hXp m ℓ)

private lemma cross_moment_separated_blocks_symm_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω))
    (hX_mean : ∫ ω, X 0 ω ∂μ = 0) {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (m ℓ : ℕ) :
    let a_m := (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p)
    ∫ ω, |partialSum X m ω| * |shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m ω| ^ (p - 1) ∂μ ≤
      rhoCoeff X μ ℓ ^ (2 / p) * a_m ^ p + sigma X μ m ^ 2 * a_m ^ (p - 2) := by
  obtain ⟨hU_meas, hV_meas, hU_memLp, hV_memLp, _, hV_int_p⟩ :=
    memLp_separated_blocks_setup hX_meas hX_stat hp2 hXp m ℓ
  have hprod : (∫ ω, (|shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m ω| *
      |partialSum X m ω|) ^ (p / 2) ∂μ) ^ (1 / (p / 2)) ≤
      rhoCoeff X μ ℓ ^ (2 / p) *
        ((∫ ω, |shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m ω| ^ p ∂μ) ^ (1 / p)) ^ 2 +
        sigma X μ m ^ 2 := by
    have hL2_eq : (∫ ω, (|shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m ω| *
        |partialSum X m ω|) ^ (p / 2) ∂μ) ^ (1 / (p / 2)) =
        (∫ ω, (|partialSum X m ω| *
          |shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m ω|) ^ (p / 2) ∂μ) ^ (1 / (p / 2)) := by
      congr 1; exact integral_congr_ae (.of_forall fun ω ↦ congr_arg (· ^ (p / 2)) (mul_comm _ _))
    rw [hL2_eq, hV_int_p]
    exact integral_rpow_q2_mul_le hX_meas hX_stat hX_mean hp2 hp4 hXp m ℓ
  have hcore := cross_moment_holder_core hp2 hV_meas hU_meas hV_memLp hU_memLp hprod
  simp only [hV_int_p] at hcore
  simpa [mul_comm] using hcore

/-- One-step dyadic $L^p$ moment recurrence (equation `(3.16)` in `arXiv:2609.04638`) for any
measurable strictly stationary centered process with finite $L^p$ marginal ($p \in (2, 4]$). -/
theorem pth_moment_two_mul_step_of_stat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω))
    (hX_mean : ∫ ω, X 0 ω ∂μ = 0)
    {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (m ℓ : ℕ) :
    (∫ ω, |partialSum X (2 * m) ω| ^ p ∂μ) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p) * (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) *
        (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p) +
        (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ m +
        2 * (ℓ : ℝ) * (∫ ω, |partialSum X 1 ω| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp1_ge1 : 1 ≤ p := by linarith
  let a : ℕ → ℝ := fun k ↦ (∫ ω, |partialSum X k ω| ^ p ∂μ) ^ (1 / p)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have ha_pow_p : ∀ k : ℕ, a k ^ p = ∫ ω, |partialSum X k ω| ^ p ∂μ := fun k ↦ by
    dsimp only [a]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have ha_eLpNorm : ∀ k : ℕ, a k = (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ).toReal := by
    intro k
    have hk_mem : MemLp (partialSum X k) (ENNReal.ofReal p) μ :=
      memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp 0 k
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity)
          ENNReal.ofReal_ne_top hk_mem.aestronglyMeasurable,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp_pos.le]
    dsimp only [a]; congr 1
    have hmeas_k : Measurable (fun ω ↦ |partialSum X k ω| ^ p) :=
      (measurable_shiftedPartialSum hX_meas 0 k).norm.pow_const p
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hmeas_k.aestronglyMeasurable]
    refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have ha_shift : ∀ (z : ℤ) (k : ℕ),
      (eLpNorm (shiftedPartialSum X z k) (ENNReal.ofReal p) μ).toReal = a k := by
    intro z k
    rw [ha_eLpNorm k]
    have hid := identDistrib_shiftedPartialSum_of_stat hX_meas hX_stat z k
    exact congr_arg ENNReal.toReal (hid.eLpNorm_eq (ENNReal.ofReal p))
  have ha_add : ∀ k n : ℕ, a (k + n) ≤ a k + a n := by
    intro k n
    rw [ha_eLpNorm, ha_eLpNorm, ha_eLpNorm]
    have hdecomp : partialSum X (k + n) =
        partialSum X k + shiftedPartialSum X (k : ℤ) n := by
      ext ω; simpa [partialSum_apply] using shiftedPartialSum_add X 0 k n ω
    rw [hdecomp]
    have htri := eLpNorm_add_le (f := partialSum X k) (g := shiftedPartialSum X (k : ℤ) n)
      (μ := μ) (ENNReal.one_le_ofReal.mpr hp1_ge1)
    have hk_top := (memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp 0 k).eLpNorm_ne_top
    have hn_top := (memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp (k : ℤ) n).eLpNorm_ne_top
    have hfin : eLpNorm (partialSum X k) (ENNReal.ofReal p) μ +
        eLpNorm (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hk_top, hn_top⟩
    calc
      (eLpNorm (partialSum X k + shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ).toReal
          ≤ (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ +
              eLpNorm (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ).toReal :=
            ENNReal.toReal_mono hfin htri
      _ = (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ).toReal +
            (eLpNorm (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ).toReal :=
            ENNReal.toReal_add hk_top hn_top
      _ = (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ).toReal +
            (eLpNorm (partialSum X n) (ENNReal.ofReal p) μ).toReal := by
            rw [ha_shift (k : ℤ) n, ha_eLpNorm n]
  have ha_lin : ∀ k : ℕ, a k ≤ (k : ℝ) * a 1 := by
    intro k
    induction k with
    | zero =>
      have ha0 : a 0 = 0 := by
        dsimp only [a]
        simp only [partialSum_apply, shiftedPartialSum_apply, zero_add, CharP.cast_eq_zero,
          add_zero, zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, abs_zero,
          integral_const, probReal_univ, smul_eq_mul, one_mul, one_div]
        rw [Real.zero_rpow hp_pos.ne', Real.zero_rpow (inv_ne_zero hp_pos.ne')]
      simp [ha0]
    | succ k ihk =>
      have := ha_add k 1
      push_cast; linarith
  set U : Ω → ℝ := partialSum X m
  set V : Ω → ℝ := shiftedPartialSum X ((m + ℓ : ℕ) : ℤ) m
  have hUV_norm : (eLpNorm (U + V) (ENNReal.ofReal p) μ).toReal ≤
      (2 : ℝ) ^ (1 / p) * (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) * a m +
        (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ m := by
    have hU_mem : MemLp U (ENNReal.ofReal p) μ :=
      memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp 0 m
    have hV_mem : MemLp V (ENNReal.ofReal p) μ :=
      memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp ((m + ℓ : ℕ) : ℤ) m
    have hV_id : IdentDistrib V U μ μ :=
      identDistrib_shiftedPartialSum_of_stat hX_meas hX_stat ((m + ℓ : ℕ) : ℤ) m
    have hU_int_p : Integrable (fun ω ↦ |U ω| ^ p) μ := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hU_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hV_int_p : Integrable (fun ω ↦ |V ω| ^ p) μ := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hV_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hcross1 := cross_moment_separated_blocks_le hX_meas hX_stat hX_mean hp2 hp4 hXp m ℓ
    have hcross2 := cross_moment_separated_blocks_symm_le hX_meas hX_stat hX_mean hp2 hp4 hXp m ℓ
    have hmax_p : max ((2 : ℝ) ^ (p - 2)) 1 = (2 : ℝ) ^ (p - 2) :=
      max_eq_left (Real.one_le_rpow (by norm_num) (by linarith))
    have hpoint_p : ∀ ω, |U ω + V ω| ^ p ≤
        |U ω| ^ p + |V ω| ^ p +
          p * (2 : ℝ) ^ (p - 2) * (|U ω| ^ (p - 1) * |V ω| + |U ω| * |V ω| ^ (p - 1)) := by
      intro ω
      calc
        |U ω + V ω| ^ p ≤ (|U ω| + |V ω|) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp_pos.le
        _ ≤ |U ω| ^ p + |V ω| ^ p +
              p * max ((2 : ℝ) ^ (p - 2)) 1 *
                (|U ω| ^ (p - 1) * |V ω| + |U ω| * |V ω| ^ (p - 1)) :=
              aux_lem_ineq (abs_nonneg _) (abs_nonneg _) hp1_ge1
        _ = |U ω| ^ p + |V ω| ^ p +
              p * (2 : ℝ) ^ (p - 2) *
                (|U ω| ^ (p - 1) * |V ω| + |U ω| * |V ω| ^ (p - 1)) := by rw [hmax_p]
    have hV_int_eq : ∫ ω, |V ω| ^ p ∂μ = ∫ ω, |U ω| ^ p ∂μ :=
      (hV_id.comp (u := fun x : ℝ ↦ |x| ^ p)
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable).integral_eq
    have hcr1_int : Integrable (fun ω ↦ |U ω| ^ (p - 1) * |V ω|) μ := by
      have hmeas1 : Measurable (fun ω ↦ |U ω| ^ (p - 1) * |V ω|) :=
        ((measurable_shiftedPartialSum hX_meas 0 m).norm.pow_const (p - 1)).mul
          (measurable_shiftedPartialSum hX_meas ((m + ℓ : ℕ) : ℤ) m).norm
      refine Integrable.mono' (hU_int_p.add hV_int_p) hmeas1.aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      rcases le_total (|U ω|) (|V ω|) with huv | hvu
      · calc
          |U ω| ^ (p - 1) * |V ω| ≤ |V ω| ^ (p - 1) * |V ω| := by gcongr
          _ = |V ω| ^ p := by
                have : p = (p - 1) + 1 := by ring
                conv_rhs => rw [this, Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
          _ ≤ |U ω| ^ p + |V ω| ^ p := le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      · calc
          |U ω| ^ (p - 1) * |V ω| ≤ |U ω| ^ (p - 1) * |U ω| := by gcongr
          _ = |U ω| ^ p := by
                have : p = (p - 1) + 1 := by ring
                conv_rhs => rw [this, Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
          _ ≤ |U ω| ^ p + |V ω| ^ p := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    have hcr2_int : Integrable (fun ω ↦ |U ω| * |V ω| ^ (p - 1)) μ := by
      have hmeas2 : Measurable (fun ω ↦ |U ω| * |V ω| ^ (p - 1)) :=
        (measurable_shiftedPartialSum hX_meas 0 m).norm.mul
          ((measurable_shiftedPartialSum hX_meas ((m + ℓ : ℕ) : ℤ) m).norm.pow_const (p - 1))
      refine Integrable.mono' (hU_int_p.add hV_int_p) hmeas2.aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      rcases le_total (|U ω|) (|V ω|) with huv | hvu
      · calc
          |U ω| * |V ω| ^ (p - 1) ≤ |V ω| * |V ω| ^ (p - 1) := by gcongr
          _ = |V ω| ^ p := by
                have ha_eq : p = 1 + (p - 1) := by ring
                conv_rhs => rw [ha_eq, Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
          _ ≤ |U ω| ^ p + |V ω| ^ p := le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      · calc
          |U ω| * |V ω| ^ (p - 1) ≤ |U ω| * |U ω| ^ (p - 1) := by gcongr
          _ = |U ω| ^ p := by
                have ha_eq : p = 1 + (p - 1) := by ring
                conv_rhs => rw [ha_eq, Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
          _ ≤ |U ω| ^ p + |V ω| ^ p := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    have hint_UV : ∫ ω, |U ω + V ω| ^ p ∂μ ≤
        2 * a m ^ p + p * (2 : ℝ) ^ (p - 1) *
          (rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p + sigma X μ m ^ 2 * a m ^ (p - 2)) := by
      have hUV_sum_int : Integrable (fun ω ↦ |U ω| ^ p + |V ω| ^ p) μ :=
        hU_int_p.add hV_int_p
      have hcr_sum_int : Integrable
          (fun ω ↦ |U ω| ^ (p - 1) * |V ω| + |U ω| * |V ω| ^ (p - 1)) μ :=
        hcr1_int.add hcr2_int
      have hmono_int := integral_mono
        (f := fun ω ↦ |U ω + V ω| ^ p)
        (g := fun ω ↦ (|U ω| ^ p + |V ω| ^ p) +
          p * (2 : ℝ) ^ (p - 2) * (|U ω| ^ (p - 1) * |V ω| + |U ω| * |V ω| ^ (p - 1)))
        (by
          simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
            (hU_mem.add hV_mem).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
              ENNReal.ofReal_ne_top)
        (hUV_sum_int.add (hcr_sum_int.const_mul (p * (2 : ℝ) ^ (p - 2))))
        hpoint_p
      rw [integral_add hUV_sum_int (hcr_sum_int.const_mul (p * (2 : ℝ) ^ (p - 2))),
        integral_add hU_int_p hV_int_p, integral_const_mul,
        integral_add hcr1_int hcr2_int, hV_int_eq, ← ha_pow_p m] at hmono_int
      have hcr1 : ∫ ω, |U ω| ^ (p - 1) * |V ω| ∂μ ≤
          rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p + sigma X μ m ^ 2 * a m ^ (p - 2) := hcross1
      have hcr2 : ∫ ω, |U ω| * |V ω| ^ (p - 1) ∂μ ≤
          rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p + sigma X μ m ^ 2 * a m ^ (p - 2) := hcross2
      have h2p : p * (2 : ℝ) ^ (p - 2) * 2 = p * (2 : ℝ) ^ (p - 1) := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have hp2_nn : 0 ≤ p * (2 : ℝ) ^ (p - 2) := by positivity
      calc
        ∫ ω, |U ω + V ω| ^ p ∂μ
            ≤ a m ^ p + a m ^ p + p * (2 : ℝ) ^ (p - 2) *
                ((∫ ω, |U ω| ^ (p - 1) * |V ω| ∂μ) +
                  (∫ ω, |U ω| * |V ω| ^ (p - 1) ∂μ)) := hmono_int
        _ ≤ a m ^ p + a m ^ p + p * (2 : ℝ) ^ (p - 2) *
              (2 * (rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p +
                sigma X μ m ^ 2 * a m ^ (p - 2))) := by gcongr; linarith
        _ = 2 * a m ^ p + p * (2 : ℝ) ^ (p - 1) *
              (rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p +
                sigma X μ m ^ 2 * a m ^ (p - 2)) := by rw [← h2p]; ring
    let A_term : ℝ := (2 : ℝ) ^ (1 / p) *
      (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) * a m
    let B_term : ℝ := (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ m
    have hrho_nn : 0 ≤ rhoCoeff X μ ℓ := rhoCoeff_nonneg X μ ℓ
    have hA_nn : 0 ≤ A_term := by
      have := ha_nonneg m; dsimp only [A_term]; positivity
    have hB_nn : 0 ≤ B_term := by
      have := sigma_nonneg X μ m; dsimp only [B_term]; positivity
    have hA_pow : A_term ^ p =
        2 * a m ^ p + p * (2 : ℝ) ^ (p - 1) * rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p := by
      dsimp only [A_term]
      rw [Real.mul_rpow (by positivity) (ha_nonneg m),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one]
      have h2p : 2 * (p * (2 : ℝ) ^ (p - 2)) = p * (2 : ℝ) ^ (p - 1) := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add (by norm_num), Real.rpow_one]; ring
      calc
        2 * (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) * a m ^ p
            = 2 * a m ^ p + (2 * (p * (2 : ℝ) ^ (p - 2))) * rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p := by
                ring
        _ = 2 * a m ^ p + p * (2 : ℝ) ^ (p - 1) * rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p := by
                rw [h2p]
    have hAB_pow : 2 * a m ^ p + p * (2 : ℝ) ^ (p - 1) *
        (rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p + sigma X μ m ^ 2 * a m ^ (p - 2)) ≤
        (A_term + B_term) ^ p := by
      have hsplit : (A_term + B_term) ^ p =
          (A_term + B_term) ^ 2 * (A_term + B_term) ^ (p - 2) := by
        have ha_eq : p = ((2 : ℕ) : ℝ) + (p - 2) := by push_cast; ring
        conv_lhs => rw [ha_eq, Real.rpow_add' (by linarith) (by linarith), Real.rpow_natCast]
      have hsq_ge : A_term ^ 2 + B_term ^ 2 ≤ (A_term + B_term) ^ 2 := by nlinarith
      have hpow_ge : A_term ^ (p - 2) ≤ (A_term + B_term) ^ (p - 2) :=
        Real.rpow_le_rpow hA_nn (by linarith) (by linarith)
      have hAp : A_term ^ 2 * A_term ^ (p - 2) = A_term ^ p := by
        have ha_eq : p = ((2 : ℕ) : ℝ) + (p - 2) := by push_cast; ring
        conv_rhs => rw [ha_eq, Real.rpow_add' hA_nn (by positivity), Real.rpow_natCast]
      have hB2_ge : p * (2 : ℝ) ^ (p - 1) * sigma X μ m ^ 2 ≤ B_term ^ 2 := by
        dsimp only [B_term]
        have h2pow : ((2 : ℝ) ^ ((p + 1) / 2)) ^ 2 = (2 : ℝ) ^ (p + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        have h2p1 : (2 : ℝ) ^ (p + 1) = 4 * (2 : ℝ) ^ (p - 1) := by
          have : p + 1 = 2 + (p - 1) := by ring
          rw [this, Real.rpow_add (by norm_num)]; norm_num
        rw [mul_pow, h2pow, h2p1]
        have hsig_nn : 0 ≤ sigma X μ m ^ 2 := sq_nonneg _
        have h2p_nn : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
        gcongr
      have hAp2_ge : a m ^ (p - 2) ≤ A_term ^ (p - 2) := by
        refine Real.rpow_le_rpow (ha_nonneg m) ?_ (by linarith)
        dsimp only [A_term]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p) := Real.one_le_rpow (by norm_num) (by positivity)
        have h2 : (1 : ℝ) ≤ (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) := by
          refine Real.one_le_rpow ?_ (by positivity)
          have hrho_nn : 0 ≤ rhoCoeff X μ ℓ ^ (2 / p) :=
            Real.rpow_nonneg (rhoCoeff_nonneg X μ ℓ) _
          have h2p_nn : 0 ≤ (2 : ℝ) ^ (p - 2) := by positivity
          nlinarith [mul_nonneg (mul_nonneg hp_pos.le h2p_nn) hrho_nn]
        have ha_nn_m := ha_nonneg m
        calc
          a m = 1 * 1 * a m := by ring
          _ ≤ (2 : ℝ) ^ (1 / p) *
                (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) * a m := by
                gcongr
      calc
        2 * a m ^ p + p * (2 : ℝ) ^ (p - 1) *
            (rhoCoeff X μ ℓ ^ (2 / p) * a m ^ p + sigma X μ m ^ 2 * a m ^ (p - 2))
            = A_term ^ p + (p * (2 : ℝ) ^ (p - 1) * sigma X μ m ^ 2) * a m ^ (p - 2) := by
                rw [hA_pow]; ring
        _ ≤ A_term ^ p + B_term ^ 2 * A_term ^ (p - 2) := by gcongr
        _ = (A_term ^ 2 + B_term ^ 2) * A_term ^ (p - 2) := by rw [← hAp]; ring
        _ ≤ (A_term + B_term) ^ 2 * (A_term + B_term) ^ (p - 2) := by gcongr
        _ = (A_term + B_term) ^ p := hsplit.symm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity)
          ENNReal.ofReal_ne_top (hU_mem.add hV_mem).aestronglyMeasurable,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp_pos.le]
    have hint_eq : (∫⁻ ω, ‖(U + V) ω‖ₑ ^ p ∂μ).toReal = ∫ ω, |U ω + V ω| ^ p ∂μ := by
      have hmeas_UV : Measurable (fun ω ↦ |U ω + V ω| ^ p) :=
        ((measurable_shiftedPartialSum hX_meas 0 m).add
          (measurable_shiftedPartialSum hX_meas ((m + ℓ : ℕ) : ℤ) m)).norm.pow_const p
      rw [integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hmeas_UV.aestronglyMeasurable]
      refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
      rw [Pi.add_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [hint_eq]
    calc
      (∫ ω, |U ω + V ω| ^ p ∂μ) ^ (1 / p)
          ≤ ((A_term + B_term) ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                (hint_UV.trans hAB_pow) (by positivity)
      _ = A_term + B_term := by
              rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hS2m : partialSum X (2 * m) =
      (U + V) + shiftedPartialSum X (m : ℤ) ℓ -
        shiftedPartialSum X ((2 * m : ℕ) : ℤ) ℓ := by
    ext ω
    have h2m_split : partialSum X (2 * m) ω =
        partialSum X m ω + shiftedPartialSum X (m : ℤ) m ω := by
      have hnat : 2 * m = m + m := by ring
      simpa [hnat, partialSum_apply] using shiftedPartialSum_add X 0 m m ω
    have ha := shiftedPartialSum_add X (m : ℤ) m ℓ ω
    have hb := shiftedPartialSum_add X (m : ℤ) ℓ m ω
    have hcomm : m + ℓ = ℓ + m := Nat.add_comm m ℓ
    have hc : shiftedPartialSum X (m : ℤ) (m + ℓ) ω = shiftedPartialSum X (m : ℤ) (ℓ + m) ω := by
      rw [hcomm]
    have hz2m : (m : ℤ) + (m : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
    have hzml : (m : ℤ) + (ℓ : ℤ) = ((m + ℓ : ℕ) : ℤ) := by push_cast; ring
    rw [hz2m] at ha
    rw [hzml] at hb
    simp only [Pi.add_apply, Pi.sub_apply, U, V]
    linarith [h2m_split, ha, hb, hc]
  change a (2 * m) ≤
    (2 : ℝ) ^ (1 / p) * (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) * a m +
      (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ m + 2 * (ℓ : ℝ) * a 1
  rw [ha_eLpNorm, hS2m]
  have hUV_norm' : (eLpNorm (U + V) (ENNReal.ofReal p) μ).toReal ≤
      (2 : ℝ) ^ (1 / p) * (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) * a m +
        (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ m := hUV_norm
  have hUV_mem : MemLp (U + V) (ENNReal.ofReal p) μ :=
    (memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp 0 m).add
      (memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp ((m + ℓ : ℕ) : ℤ) m)
  have hG1_mem : MemLp (shiftedPartialSum X (m : ℤ) ℓ) (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp (m : ℤ) ℓ
  have hG2_mem : MemLp (shiftedPartialSum X ((2 * m : ℕ) : ℤ) ℓ) (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp ((2 * m : ℕ) : ℤ) ℓ
  have htri1 := eLpNorm_sub_le (f := (U + V) + shiftedPartialSum X (m : ℤ) ℓ)
    (g := shiftedPartialSum X ((2 * m : ℕ) : ℤ) ℓ) (μ := μ) (ENNReal.one_le_ofReal.mpr hp1_ge1)
  have htri2 := eLpNorm_add_le (f := U + V)
    (g := shiftedPartialSum X (m : ℤ) ℓ) (μ := μ) (ENNReal.one_le_ofReal.mpr hp1_ge1)
  have hfin1 : eLpNorm ((U + V) + shiftedPartialSum X (m : ℤ) ℓ) (ENNReal.ofReal p) μ +
      eLpNorm (shiftedPartialSum X ((2 * m : ℕ) : ℤ) ℓ) (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(hUV_mem.add hG1_mem).eLpNorm_ne_top, hG2_mem.eLpNorm_ne_top⟩
  have hfin2 : eLpNorm (U + V) (ENNReal.ofReal p) μ +
      eLpNorm (shiftedPartialSum X (m : ℤ) ℓ) (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hUV_mem.eLpNorm_ne_top, hG1_mem.eLpNorm_ne_top⟩
  have h1 := (ENNReal.toReal_mono hfin1 htri1).trans_eq
    (ENNReal.toReal_add (hUV_mem.add hG1_mem).eLpNorm_ne_top hG2_mem.eLpNorm_ne_top)
  have h2 := (ENNReal.toReal_mono hfin2 htri2).trans_eq
    (ENNReal.toReal_add hUV_mem.eLpNorm_ne_top hG1_mem.eLpNorm_ne_top)
  rw [ha_shift (m : ℤ) ℓ] at h2
  rw [ha_shift ((2 * m : ℕ) : ℤ) ℓ] at h1
  have hℓ_bound := ha_lin ℓ
  linarith

/-- One-step dyadic $L^p$ moment recurrence (equation `(3.16)` in `arXiv:2609.04638`):
for $p \in (2, 4]$ and $m, \ell \in \mathbb{N}$,
$\|S_{2m}\|_p \le 2^{1/p}(1 + p 2^{p-2} \rho^{2/p}(\ell))^{1/p} \|S_m\|_p +
2^{(p+1)/2} \sigma_m + 2 \ell \|S_1\|_p$. -/
theorem pth_moment_two_mul_step {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (m ℓ : ℕ) :
    (∫ ω, |partialSum X (2 * m) ω| ^ p ∂μ) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p) * (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ ℓ ^ (2 / p)) ^ (1 / p) *
        (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p) +
        (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ m +
        2 * (ℓ : ℝ) * (∫ ω, |partialSum X 1 ω| ^ p ∂μ) ^ (1 / p) :=
  pth_moment_two_mul_step_of_stat hX.measurable hX.stationary hX.mean_zero hp2 hp4 hXp m ℓ

/-- Triangle-inequality subadditivity for the $L^p$ norm of stationary partial sums
when $p \ge 1$. -/
lemma lpNorm_partialSum_add_le_of_stat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX_meas : ∀ t : ℤ, Measurable (X t))
    (hX_stat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω))
    {p : ℝ} (hp1 : 1 ≤ p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (k n : ℕ) :
    (eLpNorm (partialSum X (k + n)) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ).toReal +
        (eLpNorm (partialSum X n) (ENNReal.ofReal p) μ).toReal := by
  have hsplit : partialSum X (k + n) = partialSum X k + shiftedPartialSum X (k : ℤ) n := by
    ext ω; simp only [Pi.add_apply, partialSum_apply]
    simpa using shiftedPartialSum_add X 0 k n ω
  have hk_mem : MemLp (partialSum X k) (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp 0 k
  have hn_mem : MemLp (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_stat hX_meas hX_stat hXp (k : ℤ) n
  have htri := eLpNorm_add_le (f := partialSum X k) (g := shiftedPartialSum X (k : ℤ) n)
    (μ := μ) (ENNReal.one_le_ofReal.mpr hp1)
  have hfin : eLpNorm (partialSum X k) (ENNReal.ofReal p) μ +
      eLpNorm (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hk_mem.eLpNorm_ne_top, hn_mem.eLpNorm_ne_top⟩
  have hid : eLpNorm (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ =
      eLpNorm (partialSum X n) (ENNReal.ofReal p) μ :=
    (identDistrib_shiftedPartialSum_of_stat hX_meas hX_stat (k : ℤ) n).eLpNorm_eq (ENNReal.ofReal p)
  rw [hsplit]
  calc
    (eLpNorm (partialSum X k + shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ).toReal
        ≤ (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ +
            eLpNorm (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ).toReal :=
          ENNReal.toReal_mono hfin htri
    _ = (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ).toReal +
          (eLpNorm (shiftedPartialSum X (k : ℤ) n) (ENNReal.ofReal p) μ).toReal :=
          ENNReal.toReal_add hk_mem.eLpNorm_ne_top hn_mem.eLpNorm_ne_top
    _ = (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ).toReal +
          (eLpNorm (partialSum X n) (ENNReal.ofReal p) μ).toReal := by rw [hid]

/-- Triangle-inequality subadditivity for the $L^p$ norm of stationary partial sums
when $p \ge 1$. -/
lemma lpNorm_partialSum_add_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {p : ℝ} (hp1 : 1 ≤ p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (k n : ℕ) :
    (eLpNorm (partialSum X (k + n)) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (partialSum X k) (ENNReal.ofReal p) μ).toReal +
        (eLpNorm (partialSum X n) (ENNReal.ofReal p) μ).toReal :=
  lpNorm_partialSum_add_le_of_stat hX.measurable hX.stationary hp1 hXp k n

end FourthMomentBound

end Papers.arxiv_2609_04638
