module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting
public import Papers.arxiv_2609_29748.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum

/-!
# Auxiliary Analytic and Combinatorial Estimates

This module formalizes Lemmas 3.2–3.5 of Giovanna De Lauri, Dan Fretwell, and Jack Ye,
*"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`), under standard Lean axioms.

## Main declarations

- `exists_abs_integral_rpow_sub_one_div_log_sub_le`, `integral_rpow_sub_one_div_log_isBigO`:
  logarithmic power integral $\int_c^x t^{\alpha - 1} / \log t\,\mathrm{d}t$ asymptotic
- `exists_weighted_primeSum_rpow_neg_le`, `weighted_primeSum_rpow_neg_isBigO`: weighted prime sum
  bound $\sum_{|p| \le x} |p|^{-\eta} \ll x^{\delta - \eta} / \log x$
- `smoothCount_eq_one_add_sum_primeNormFinset`: largest-prime-norm inclusion-exclusion identity
- `exists_tsum_primeMultiplicity_sq_mul_rpow_le`: equal-norm prime collision tail bound
  $\sum_{t > L} d_t^2 t^{-2\delta} \ll 1 / \log L$

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 3.3):
- Lemma 3.2: `exists_abs_integral_rpow_sub_one_div_log_sub_le`,
  `integral_rpow_sub_one_div_log_isBigO`
- Lemma 3.3: `exists_weighted_primeSum_rpow_neg_le`,
  `weighted_primeSum_rpow_neg_isBigO`
- Lemma 3.4: `smoothCount_eq_one_add_sum_primeNormFinset`
- Lemma 3.5: `exists_tsum_primeMultiplicity_sq_mul_rpow_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_29748

open Asymptotics Filter MeasureTheory NumberTheory Set intervalIntegral
open scoped Topology

/-! ### Lemma 3.2 (`lem:integral`): Logarithmic Power Integral -/

section IntegralEstimate

private lemma hasDerivAt_rpow_div_self {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ α / α) (t ^ (α - 1)) t := by
  have h1 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α
  refine h1.congr_deriv ?_
  field_simp [hα]

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 := (Real.hasDerivAt_log ht0).inv hlog
  refine h1.congr_deriv ?_
  field_simp [ht0, hlog]

private lemma intervalIntegrable_rpow_div_log_pow {α a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1) / (Real.log t) ^ k) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.div (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl ((zero_lt_one.trans ha).trans_le ht.1).ne')
    ((Real.continuousOn_log.mono (t := Set.Icc a b) fun t ht ↦
      ((zero_lt_one.trans ha).trans_le ht.1).ne').pow k) fun t ht ↦ ?_
  exact pow_ne_zero k (Real.log_pos (ha.trans_le ht.1)).ne'

/-- **Lemma 3.2 (`lem:integral`)**: for fixed `α > 0` and `c > 1`, there exists `C > 0` such that
for all `x ≥ c ^ 2`,
$$\left|\int_c^x \frac{t^{\alpha - 1}}{\log t}\,\mathrm{d}t - \frac{x^\alpha}{\alpha \log x}\right|
  \le C \frac{x^\alpha}{(\log x)^2}.$$ -/
theorem exists_abs_integral_rpow_sub_one_div_log_sub_le {α c : ℝ} (hα : 0 < α) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, c ^ 2 ≤ x →
      |(∫ t : ℝ in c..x, t ^ (α - 1) / Real.log t) - x ^ α / (α * Real.log x)| ≤
        C * (x ^ α / (Real.log x) ^ 2) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have h4α : 0 < 4 / α := by positivity
  let C_log : ℝ := (4 / α) ^ 2
  let C : ℝ := |c ^ α / (α * Real.log c)| * C_log +
    (1 / α) * ((1 / (α * (Real.log c) ^ 2)) * C_log + 4 / α) + 1
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hc_le_sqrt : c ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq hc_pos.le]
    exact Real.sqrt_le_sqrt hx
  have hx1' : 1 < x := by nlinarith [sq_nonneg (c - 1)]
  have hxx : x ≤ x ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by linarith) hx1'.le
  have hsqrt_le_x : Real.sqrt x ≤ x :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hxx⟩
  have hcx : c ≤ x := hc_le_sqrt.trans hsqrt_le_x
  have hx1 : 1 < x := hc.trans_le hcx
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ (Real.log t)⁻¹)
    (v := fun t : ℝ ↦ t ^ α / α)
    (u' := fun t : ℝ ↦ -(t * (Real.log t) ^ 2)⁻¹)
    (v' := fun t : ℝ ↦ t ^ (α - 1))
    (fun t ht ↦ hasDerivAt_inv_log (hc.trans_le (Set.uIcc_of_le hcx ▸ ht).1))
    (fun t ht ↦ hasDerivAt_rpow_div_self hα.ne' (hc_pos.trans_le (Set.uIcc_of_le hcx ▸ ht).1))
    (by
      have h1 := (intervalIntegrable_rpow_div_log_pow (α := 0) hc hcx 2).neg
      refine h1.congr fun t _ ↦ ?_
      simp [Real.rpow_neg_one, div_eq_mul_inv, mul_comm])
    (by
      have h1 := intervalIntegrable_rpow_div_log_pow (α := α) hc hcx 0
      simpa using h1)
  have hlhs_eq : (∫ t : ℝ in c..x, (Real.log t)⁻¹ * t ^ (α - 1)) =
      ∫ t : ℝ in c..x, t ^ (α - 1) / Real.log t := by
    refine integral_congr fun t _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
  have hrhs_eq : (∫ t : ℝ in c..x, -(t * (Real.log t) ^ 2)⁻¹ * (t ^ α / α)) =
      -(1 / α) * ∫ t : ℝ in c..x, t ^ (α - 1) / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun t ht ↦ ?_
    have ht_pos : 0 < t := hc_pos.trans_le (Set.uIcc_of_le hcx ▸ ht).1
    have hsplit : t ^ α = t * t ^ (α - 1) := by
      conv_lhs => rw [← sub_add_cancel α 1, Real.rpow_add ht_pos, Real.rpow_one, mul_comm]
    rw [hsplit]
    field_simp [ht_pos.ne', hα.ne']
  rw [hlhs_eq, hrhs_eq] at hibp
  have hdiff_id : (∫ t : ℝ in c..x, t ^ (α - 1) / Real.log t) - x ^ α / (α * Real.log x) =
      -(c ^ α / (α * Real.log c)) + (1 / α) * ∫ t : ℝ in c..x, t ^ (α - 1) / (Real.log t) ^ 2 := by
    have h1 : (Real.log x)⁻¹ * (x ^ α / α) = x ^ α / (α * Real.log x) := by ring
    have h2 : (Real.log c)⁻¹ * (c ^ α / α) = c ^ α / (α * Real.log c) := by ring
    linarith
  have hlog_sq_le : (Real.log x) ^ 2 ≤ C_log * x ^ (α / 2) := by
    have hlog_rpow : Real.log x = (4 / α) * Real.log (x ^ (α / 4)) := by
      rw [Real.log_rpow hx_pos]
      field_simp [hα.ne']
    have h1 : Real.log (x ^ (α / 4)) ≤ x ^ (α / 4) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
    have h2 : Real.log x ≤ (4 / α) * x ^ (α / 4) := by
      rw [hlog_rpow]
      exact mul_le_mul_of_nonneg_left h1 h4α.le
    calc (Real.log x) ^ 2
        ≤ ((4 / α) * x ^ (α / 4)) ^ 2 := sq_le_sq' (by linarith) h2
      _ = C_log * (x ^ (α / 4)) ^ 2 := by dsimp [C_log]; ring
      _ = C_log * x ^ (α / 2) := by
          rw [← Real.rpow_natCast (x ^ (α / 4)) 2, ← Real.rpow_mul hx_pos.le]
          congr 2; ring
  have hone_le_rpow_div : 1 ≤ C_log * (x ^ α / (Real.log x) ^ 2) := by
    have hx_le : x ^ (α / 2) ≤ x ^ α :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    rw [← mul_div_assoc, one_le_div (sq_pos_of_pos hlogx)]
    exact hlog_sq_le.trans (mul_le_mul_of_nonneg_left hx_le (by positivity))
  have hrpow_half_le : x ^ (α / 2) ≤ C_log * (x ^ α / (Real.log x) ^ 2) := by
    have hmul : x ^ (α / 2) * x ^ (α / 2) = x ^ α := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hlogx)]
    calc x ^ (α / 2) * (Real.log x) ^ 2
        ≤ x ^ (α / 2) * (C_log * x ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hlog_sq_le (Real.rpow_nonneg hx_pos.le _)
      _ = C_log * (x ^ (α / 2) * x ^ (α / 2)) := by ring
      _ = C_log * x ^ α := by rw [hmul]
  have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rpow_div_log_pow (α := α) hc hc_le_sqrt 2)
    (intervalIntegrable_rpow_div_log_pow (α := α) (hc.trans_le hc_le_sqrt) hsqrt_le_x 2)
  have hint_left : (∫ t : ℝ in c..Real.sqrt x, t ^ (α - 1) / (Real.log t) ^ 2) ≤
      (1 / (α * (Real.log c) ^ 2)) * x ^ (α / 2) := by
    have hmono := intervalIntegral.integral_mono_on hc_le_sqrt
      (intervalIntegrable_rpow_div_log_pow (α := α) hc hc_le_sqrt 2)
      ((intervalIntegrable_rpow_div_log_pow (α := α) hc hc_le_sqrt 0).const_mul
        ((Real.log c) ^ 2)⁻¹)
      fun t ht ↦ by
        rw [pow_zero, div_one, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sq_pos_of_pos hlogc)
            (sq_le_sq' (by linarith [Real.log_nonneg (hc.le.trans ht.1)])
              (Real.log_le_log hc_pos ht.1)))
          (Real.rpow_nonneg (hc_pos.trans_le ht.1).le _)
    have heval :
        (∫ t : ℝ in c..Real.sqrt x, ((Real.log c) ^ 2)⁻¹ * (t ^ (α - 1) / (Real.log t) ^ 0)) =
        ((Real.log c) ^ 2)⁻¹ * ((Real.sqrt x) ^ α / α - c ^ α / α) := by
      simp only [pow_zero, div_one, intervalIntegral.integral_const_mul]
      rw [integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_rpow_div_self hα.ne'
          (hc_pos.trans_le (Set.uIcc_of_le hc_le_sqrt ▸ ht).1))
        (by simpa using intervalIntegrable_rpow_div_log_pow (α := α) hc hc_le_sqrt 0)]
    refine hmono.trans ?_
    rw [heval, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le,
      show (1 / 2 : ℝ) * α = α / 2 by ring]
    have hc_nonneg : 0 ≤ c ^ α / α := div_nonneg (Real.rpow_nonneg hc_pos.le _) hα.le
    calc ((Real.log c) ^ 2)⁻¹ * (x ^ (α / 2) / α - c ^ α / α)
        ≤ ((Real.log c) ^ 2)⁻¹ * (x ^ (α / 2) / α) := by
          gcongr; linarith
      _ = (1 / (α * (Real.log c) ^ 2)) * x ^ (α / 2) := by ring
  have hint_right : (∫ t : ℝ in Real.sqrt x..x, t ^ (α - 1) / (Real.log t) ^ 2) ≤
      (4 / α) * (x ^ α / (Real.log x) ^ 2) := by
    have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
    have hmono := intervalIntegral.integral_mono_on hsqrt_le_x
      (intervalIntegrable_rpow_div_log_pow (α := α) (hc.trans_le hc_le_sqrt) hsqrt_le_x 2)
      ((intervalIntegrable_rpow_div_log_pow (α := α)
        (hc.trans_le hc_le_sqrt) hsqrt_le_x 0).const_mul (4 / (Real.log x) ^ 2))
      fun t ht ↦ by
        simp only [pow_zero, div_one]
        rw [div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg ((Real.sqrt_pos.mpr hx_pos).trans_le ht.1).le _)
        have hlt_log : Real.log x / 2 ≤ Real.log t :=
          hlog_sqrt ▸ Real.log_le_log (Real.sqrt_pos.mpr hx_pos) ht.1
        have hsq : (Real.log x) ^ 2 / 4 ≤ (Real.log t) ^ 2 := by nlinarith
        rw [div_eq_mul_inv, inv_le_comm₀
          (sq_pos_of_pos (Real.log_pos (hc.trans_le (hc_le_sqrt.trans ht.1)))) (by positivity)]
        calc (4 * ((Real.log x) ^ 2)⁻¹)⁻¹ = (Real.log x) ^ 2 / 4 := by field_simp
          _ ≤ (Real.log t) ^ 2 := hsq
    have heval :
        (∫ t : ℝ in Real.sqrt x..x,
          (4 / (Real.log x) ^ 2) * (t ^ (α - 1) / (Real.log t) ^ 0)) =
        (4 / (Real.log x) ^ 2) * (x ^ α / α - (Real.sqrt x) ^ α / α) := by
      simp only [pow_zero, div_one, intervalIntegral.integral_const_mul]
      rw [integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_rpow_div_self hα.ne'
          ((Real.sqrt_pos.mpr hx_pos).trans_le (Set.uIcc_of_le hsqrt_le_x ▸ ht).1))
        (by simpa using
          intervalIntegrable_rpow_div_log_pow (α := α) (hc.trans_le hc_le_sqrt) hsqrt_le_x 0)]
    refine hmono.trans ?_
    rw [heval]
    have hsqrt_nonneg : 0 ≤ (Real.sqrt x) ^ α / α :=
      div_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg x) _) hα.le
    calc (4 / (Real.log x) ^ 2) * (x ^ α / α - (Real.sqrt x) ^ α / α)
        ≤ (4 / (Real.log x) ^ 2) * (x ^ α / α) := by gcongr; linarith
      _ = (4 / α) * (x ^ α / (Real.log x) ^ 2) := by ring
  have hint_nonneg : 0 ≤ ∫ t : ℝ in c..x, t ^ (α - 1) / (Real.log t) ^ 2 :=
    intervalIntegral.integral_nonneg hcx fun t ht ↦
      div_nonneg (Real.rpow_nonneg (hc_pos.trans_le ht.1).le _) (sq_nonneg _)
  have hint_total : (∫ t : ℝ in c..x, t ^ (α - 1) / (Real.log t) ^ 2) ≤
      ((1 / (α * (Real.log c) ^ 2)) * C_log + 4 / α) * (x ^ α / (Real.log x) ^ 2) := by
    rw [← hsplit_int]
    calc (∫ t : ℝ in c..Real.sqrt x, t ^ (α - 1) / (Real.log t) ^ 2) +
          (∫ t : ℝ in Real.sqrt x..x, t ^ (α - 1) / (Real.log t) ^ 2)
        ≤ (1 / (α * (Real.log c) ^ 2)) * x ^ (α / 2) +
          (4 / α) * (x ^ α / (Real.log x) ^ 2) := add_le_add hint_left hint_right
      _ ≤ (1 / (α * (Real.log c) ^ 2)) * (C_log * (x ^ α / (Real.log x) ^ 2)) +
          (4 / α) * (x ^ α / (Real.log x) ^ 2) := by gcongr
      _ = ((1 / (α * (Real.log c) ^ 2)) * C_log + 4 / α) * (x ^ α / (Real.log x) ^ 2) := by ring
  rw [hdiff_id]
  calc |-(c ^ α / (α * Real.log c)) + (1 / α) * ∫ t : ℝ in c..x, t ^ (α - 1) / (Real.log t) ^ 2|
      ≤ |-(c ^ α / (α * Real.log c))| +
          |(1 / α) * ∫ t : ℝ in c..x, t ^ (α - 1) / (Real.log t) ^ 2| := abs_add_le _ _
    _ = |c ^ α / (α * Real.log c)| * 1 +
          (1 / α) * ∫ t : ℝ in c..x, t ^ (α - 1) / (Real.log t) ^ 2 := by
        rw [abs_neg, mul_one, abs_of_nonneg (mul_nonneg (by positivity) hint_nonneg)]
    _ ≤ |c ^ α / (α * Real.log c)| * (C_log * (x ^ α / (Real.log x) ^ 2)) +
          (1 / α) * (((1 / (α * (Real.log c) ^ 2)) * C_log + 4 / α) *
            (x ^ α / (Real.log x) ^ 2)) := by gcongr
    _ ≤ C * (x ^ α / (Real.log x) ^ 2) := by
        dsimp [C]
        have hterm_pos : 0 ≤ x ^ α / (Real.log x) ^ 2 :=
          div_nonneg (Real.rpow_nonneg hx_pos.le _) (sq_nonneg _)
        nlinarith

/-- Asymptotic `IsBigO` form of Lemma 3.2 (`lem:integral`). -/
theorem integral_rpow_sub_one_div_log_isBigO {α c : ℝ} (hα : 0 < α) (hc : 1 < c) :
    (fun x : ℝ ↦ (∫ t : ℝ in c..x, t ^ (α - 1) / Real.log t) - x ^ α / (α * Real.log x))
      =O[atTop] fun x : ℝ ↦ x ^ α / (Real.log x) ^ 2 := by
  obtain ⟨C, _, hC⟩ := exists_abs_integral_rpow_sub_one_div_log_sub_le hα hc
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (c ^ 2)] with x hx
  have hx1 : 1 < x := hc.trans_le ((by nlinarith : c ≤ c ^ 2).trans hx)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx1).le _) (sq_nonneg _))]
  exact hC x hx

end IntegralEstimate

/-! ### Lemma 3.3 (`lem:weighted`): Weighted Prime Sums -/

section WeightedPrimeSums

variable {G : Type*} [CommMonoid G]

/-- **Lemma 3.3 (`lem:weighted`)**: under Axiom A with `0 ≤ η < δ`, there exists `C > 0` such that
for all `x ≥ 2`,
$$\sum_{\substack{p \in P \\ |p| \le x}} |p|^{-\eta} \le C \frac{x^{\delta - \eta}}{\log x}.$$ -/
theorem exists_weighted_primeSum_rpow_neg_le {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η)) ≤ C * (x ^ (δ - η) / Real.log x) := by
  have ⟨_, hδ, _, hηδ, _⟩ := h
  have hα : 0 < δ - η := sub_pos.mpr hηδ
  obtain ⟨q₁, hq₁, hlow⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_lower_prime_norm A h
  let q₀ : ℝ := min q₁ 2
  have hq₀1 : 1 < q₀ := lt_min hq₁ one_lt_two
  have hq₀2 : q₀ ≤ 2 := min_le_right _ _
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀1
  have hlogq₀ : 0 < Real.log q₀ := Real.log_pos hq₀1
  have hlow₀ : ∀ p ∈ A.primes, q₀ < A.norm p := fun p hp ↦ (min_le_left _ _).trans_lt (hlow p hp)
  let T : ℝ → ℝ := fun t ↦ ∑ p ∈ A.primeFinset t, (A.norm p) ^ (-δ)
  have hTq₀ : T q₀ = 0 := by
    have hempty : A.primeFinset q₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hp_prime, hp_le⟩ := A.mem_primeFinset.mp hp
      linarith [hlow₀ p hp_prime]
    simp [T, hempty]
  obtain ⟨C_M, hCM0, hCM⟩ := h.exists_abs_primeSum_rpow_neg_sub_le
  let B_G : ℝ := A.mertensConstant δ
  let C_init : ℝ :=
    (T 2 + |Real.log (Real.log q₀) + B_G| + |Real.log (Real.log 2) + B_G|) * Real.log 2
  let C_M' : ℝ := max C_M (max C_init 0)
  have hCM'0 : 0 ≤ C_M' := le_max_of_le_right (le_max_right _ _)
  have hCM'_all : ∀ t : ℝ, q₀ ≤ t →
      |T t - (Real.log (Real.log t) + B_G)| ≤ C_M' / Real.log t := by
    intro t ht
    by_cases ht2 : 2 ≤ t
    · exact (hCM t ht2).trans (div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.log_pos (one_lt_two.trans_le ht2)).le)
    · push Not at ht2
      have hlogt_pos : 0 < Real.log t := Real.log_pos (hq₀1.trans_le ht)
      have hlogt_le : Real.log t ≤ Real.log 2 := Real.log_le_log (hq₀_pos.trans_le ht) ht2.le
      have hT_nonneg : 0 ≤ T t := Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (A.norm_pos p).le _
      have hT_le2 : T t ≤ T 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ A.mem_primeFinset.mpr ⟨(A.mem_primeFinset.mp hp).1,
          (A.mem_primeFinset.mp hp).2.trans ht2.le⟩)
        (fun _ _ _ ↦ Real.rpow_nonneg (A.norm_pos _).le _)
      have hll_mono1 : Real.log (Real.log q₀) ≤ Real.log (Real.log t) :=
        Real.log_le_log hlogq₀ (Real.log_le_log hq₀_pos ht)
      have hll_mono2 : Real.log (Real.log t) ≤ Real.log (Real.log 2) :=
        Real.log_le_log hlogt_pos hlogt_le
      have hll_abs : |Real.log (Real.log t) + B_G| ≤
          |Real.log (Real.log q₀) + B_G| + |Real.log (Real.log 2) + B_G| := by
        rcases le_total 0 (Real.log (Real.log t) + B_G) with hpos | hneg
        · rw [abs_of_nonneg hpos]
          linarith [le_abs_self (Real.log (Real.log 2) + B_G),
            abs_nonneg (Real.log (Real.log q₀) + B_G)]
        · rw [abs_of_nonpos hneg]
          linarith [neg_le_abs (Real.log (Real.log q₀) + B_G),
            abs_nonneg (Real.log (Real.log 2) + B_G)]
      rw [le_div_iff₀ hlogt_pos]
      calc |T t - (Real.log (Real.log t) + B_G)| * Real.log t
          ≤ (|T t| + |Real.log (Real.log t) + B_G|) * Real.log 2 := by
            gcongr; exact abs_sub _ _
        _ ≤ (T 2 + (|Real.log (Real.log q₀) + B_G| + |Real.log (Real.log 2) + B_G|)) *
              Real.log 2 := by
            rw [abs_of_nonneg hT_nonneg]; gcongr
        _ = C_init := by dsimp [C_init]; ring
        _ ≤ C_M' := le_max_of_le_right (le_max_left _ _)
  obtain ⟨C_int, hCint0, hCint⟩ := exists_abs_integral_rpow_sub_one_div_log_sub_le hα hq₀1
  let X₁ : ℝ := max 2 (q₀ ^ 2)
  have hX₁2 : 2 ≤ X₁ := le_max_left _ _
  let K_init : ℝ := (∑ p ∈ A.primeFinset X₁, (A.norm p) ^ (-η)) * Real.log X₁ / (2 ^ (δ - η))
  let C_main : ℝ := max (|K_init| + 1)
    (|q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η)) +
      (1 + (δ - η) * C_M') * (1 / (δ - η) + C_int / Real.log 2) + C_M' + 1)
  refine ⟨C_main, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hK_le : |K_init| ≤ C_main :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  by_cases hxX₁ : x ≤ X₁
  · have hsum_le : (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η)) ≤
        ∑ p ∈ A.primeFinset X₁, (A.norm p) ^ (-η) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ A.mem_primeFinset.mpr ⟨(A.mem_primeFinset.mp hp).1,
          (A.mem_primeFinset.mp hp).2.trans hxX₁⟩)
        (fun _ _ _ ↦ Real.rpow_nonneg (A.norm_pos _).le _)
    have hlog_le : Real.log x ≤ Real.log X₁ := Real.log_le_log hx_pos hxX₁
    have hlogX₁_pos : 0 < Real.log X₁ := Real.log_pos (one_lt_two.trans_le hX₁2)
    have hrpow_ge : 2 ^ (δ - η) ≤ x ^ (δ - η) :=
      Real.rpow_le_rpow zero_le_two hx hα.le
    calc (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η))
        ≤ ∑ p ∈ A.primeFinset X₁, (A.norm p) ^ (-η) := hsum_le
      _ = K_init * (2 ^ (δ - η) / Real.log X₁) := by
          dsimp [K_init]
          have hlogX₁ : Real.log X₁ ≠ 0 := hlogX₁_pos.ne'
          have h2pow : (2 : ℝ) ^ (δ - η) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
          field_simp [hlogX₁, h2pow]
      _ ≤ |K_init| * (x ^ (δ - η) / Real.log x) := by
          refine mul_le_mul (le_abs_self _) ?_
            (div_nonneg (Real.rpow_nonneg zero_le_two _) hlogX₁_pos.le) (abs_nonneg _)
          exact div_le_div₀ (Real.rpow_nonneg hx_pos.le _) hrpow_ge hlogx hlog_le
      _ ≤ C_main * (x ^ (δ - η) / Real.log x) :=
          mul_le_mul_of_nonneg_right hK_le (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le)
  · push Not at hxX₁
    have hq₀x : q₀ ≤ x := hq₀2.trans hx
    have habel := NumberTheory.abel_sum_rpow_norm_Ioc
      (S := A.primeFinset x) (n := A.norm) (w := fun p ↦ (A.norm p) ^ (-δ))
      hq₀x (g := fun t : ℝ ↦ t ^ (δ - η))
      (fun t ht ↦
        (Real.hasDerivAt_rpow_const (Or.inl (hq₀_pos.trans_le ht.1).ne')).differentiableAt)
      (by
        have hcont : ContinuousOn (deriv fun t : ℝ ↦ t ^ (δ - η)) (Set.uIcc q₀ x) := by
          rw [Set.uIcc_of_le hq₀x]
          refine ContinuousOn.congr (f := fun t : ℝ ↦ (δ - η) * t ^ (δ - η - 1)) ?_ fun t ht ↦ ?_
          · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
              fun t ht ↦ Or.inl (hq₀_pos.trans_le ht.1).ne')
          · dsimp only
            exact (Real.hasDerivAt_rpow_const (Or.inl (hq₀_pos.trans_le ht.1).ne')).deriv
        exact hcont.intervalIntegrable)
    have hlhs_eq : (∑ p ∈ A.primeFinset x with q₀ < A.norm p ∧ A.norm p ≤ x,
        (A.norm p) ^ (-δ) * (A.norm p) ^ (δ - η)) =
        ∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η) := by
      have hfilt : (A.primeFinset x).filter (fun p ↦ q₀ < A.norm p ∧ A.norm p ≤ x) =
          A.primeFinset x := by
        ext p
        simp only [Finset.mem_filter, A.mem_primeFinset, and_iff_left_iff_imp]
        rintro ⟨hp_prime, hp_le⟩
        exact ⟨hlow₀ p hp_prime, hp_le⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Real.rpow_add (A.norm_pos p)]
      congr 1; ring
    have hsum_b : (∑ p ∈ A.primeFinset x with A.norm p ≤ x, (A.norm p) ^ (-δ)) = T x := by
      congr 1
      ext p
      simp only [Finset.mem_filter, A.mem_primeFinset, and_iff_left_iff_imp]
      exact fun h ↦ h.2
    have hsum_a : (∑ p ∈ A.primeFinset x with A.norm p ≤ q₀, (A.norm p) ^ (-δ)) = 0 := by
      have hemp : (A.primeFinset x).filter (fun p ↦ A.norm p ≤ q₀) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Finset.mem_filter, A.mem_primeFinset] at hp
        linarith [hlow₀ p hp.1.1]
      simp [hemp]
    have hsum_t : ∀ t ∈ Set.Ioc q₀ x,
        (∑ p ∈ A.primeFinset x with A.norm p ≤ t, (A.norm p) ^ (-δ)) = T t := by
      intro t ht
      congr 1
      ext p
      simp only [Finset.mem_filter, A.mem_primeFinset]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [hlhs_eq, hsum_b, hsum_a, mul_zero, sub_zero] at habel
    have hint_T : (∫ t : ℝ in q₀..x,
        deriv (fun u : ℝ ↦ u ^ (δ - η)) t *
          ∑ p ∈ A.primeFinset x with A.norm p ≤ t, (A.norm p) ^ (-δ)) =
        (δ - η) * ∫ t : ℝ in q₀..x, T t * t ^ (δ - η - 1) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hq₀x,
        intervalIntegral.integral_of_le hq₀x]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [hsum_t t ht, (Real.hasDerivAt_rpow_const (Or.inl (hq₀_pos.trans ht.1).ne')).deriv]
      ring
    rw [hint_T] at habel
    let M : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + B_G
    let E : ℝ → ℝ := fun t ↦ T t - M t
    have hM_ibp : (δ - η) * (∫ t : ℝ in q₀..x, M t * t ^ (δ - η - 1)) =
        x ^ (δ - η) * M x - q₀ ^ (δ - η) * M q₀ -
          ∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t := by
      have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := M) (v := fun t : ℝ ↦ t ^ (δ - η))
        (u' := fun t : ℝ ↦ (t * Real.log t)⁻¹)
        (v' := fun t : ℝ ↦ (δ - η) * t ^ (δ - η - 1))
        (fun t ht ↦ by
          have ht1 : 1 < t := hq₀1.trans_le (Set.uIcc_of_le hq₀x ▸ ht).1
          have ht0 : 0 < t := zero_lt_one.trans ht1
          have hlogt : 0 < Real.log t := Real.log_pos ht1
          have h1 := ((Real.hasDerivAt_log hlogt.ne').comp t
            (Real.hasDerivAt_log ht0.ne')).add_const B_G
          refine h1.congr_deriv ?_
          field_simp [ht0.ne', hlogt.ne'])
        (fun t ht ↦ Real.hasDerivAt_rpow_const
          (Or.inl (hq₀_pos.trans_le (Set.uIcc_of_le hq₀x ▸ ht).1).ne'))
        (by
          have h1 := intervalIntegrable_rpow_div_log_pow (α := 0) hq₀1 hq₀x 1
          refine h1.congr fun t _ ↦ ?_
          rw [zero_sub, Real.rpow_neg_one, pow_one, div_eq_mul_inv, mul_inv, mul_comm])
        (by
          have h1 := intervalIntegrable_rpow_div_log_pow (α := δ - η) hq₀1 hq₀x 0
          simpa using h1.const_mul (δ - η))
      have hl1 : (∫ t : ℝ in q₀..x, M t * ((δ - η) * t ^ (δ - η - 1))) =
          (δ - η) * ∫ t : ℝ in q₀..x, M t * t ^ (δ - η - 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun t _ ↦ by ring
      have hl2 : (∫ t : ℝ in q₀..x, (t * Real.log t)⁻¹ * t ^ (δ - η)) =
          ∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t := by
        refine integral_congr fun t ht ↦ ?_
        have ht0 : 0 < t := hq₀_pos.trans_le (Set.uIcc_of_le hq₀x ▸ ht).1
        have hsplit : t ^ (δ - η) = t * t ^ (δ - η - 1) := by
          conv_lhs => rw [← sub_add_cancel (δ - η) 1, Real.rpow_add ht0, Real.rpow_one, mul_comm]
        rw [hsplit]
        field_simp [ht0.ne']
      rw [hl1, hl2] at hibp2
      linarith
    have hM_int : IntervalIntegrable (fun t : ℝ ↦ M t * t ^ (δ - η - 1)) volume q₀ x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hq₀x]
      refine ((Real.continuousOn_log.comp (Real.continuousOn_log.mono (t := Set.Icc q₀ x)
          fun t ht ↦ (hq₀_pos.trans_le ht.1).ne') fun t ht ↦
          (Real.log_pos (hq₀1.trans_le ht.1)).ne').add continuousOn_const).mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hq₀_pos.trans_le ht.1).ne')
    have hT_int : IntervalIntegrable (fun t : ℝ ↦ T t * t ^ (δ - η - 1)) volume q₀ x := by
      have hT_mono : Monotone T := fun t₁ t₂ ht12 ↦
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp ↦ A.mem_primeFinset.mpr ⟨(A.mem_primeFinset.mp hp).1,
            (A.mem_primeFinset.mp hp).2.trans ht12⟩)
          (fun _ _ _ ↦ Real.rpow_nonneg (A.norm_pos _).le _)
      have hT_intOn : IntegrableOn T (Set.Ioc q₀ x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hq₀x).mp hT_mono.intervalIntegrable
      have hpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (δ - η - 1)) (Set.Icc q₀ x) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hq₀_pos.trans_le ht.1).ne'
      obtain ⟨C_p, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hpow_cont
      have hprod_intOn : IntegrableOn (fun t : ℝ ↦ T t * t ^ (δ - η - 1)) (Set.Ioc q₀ x) := by
        have h := Integrable.bdd_mul hT_intOn
          ((hpow_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            hCp t (Set.Ioc_subset_Icc_self ht))
        exact h.congr (ae_of_all _ fun t ↦ mul_comm _ _)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq₀x).mpr hprod_intOn
    have hE_int : IntervalIntegrable (fun t : ℝ ↦ E t * t ^ (δ - η - 1)) volume q₀ x := by
      refine (hT_int.sub hM_int).congr fun t _ ↦ ?_
      dsimp [E]; ring
    have hT_split : (∫ t : ℝ in q₀..x, T t * t ^ (δ - η - 1)) =
        (∫ t : ℝ in q₀..x, M t * t ^ (δ - η - 1)) +
          ∫ t : ℝ in q₀..x, E t * t ^ (δ - η - 1) := by
      rw [← intervalIntegral.integral_add hM_int hE_int]
      refine integral_congr fun t _ ↦ ?_
      dsimp [E]; ring
    have hsum_exact : (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η)) =
        x ^ (δ - η) * E x + q₀ ^ (δ - η) * M q₀ +
          (∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t) -
          (δ - η) * ∫ t : ℝ in q₀..x, E t * t ^ (δ - η - 1) := by
      rw [habel, hT_split, mul_add, hM_ibp]
      dsimp [E]
      ring
    have hE_int_bound : |(δ - η) * ∫ t : ℝ in q₀..x, E t * t ^ (δ - η - 1)| ≤
        ((δ - η) * C_M') * ∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t := by
      rw [abs_mul, abs_of_pos hα, intervalIntegral.integral_of_le hq₀x,
        intervalIntegral.integral_of_le hq₀x]
      have hE_intOn : IntegrableOn (fun t : ℝ ↦ E t * t ^ (δ - η - 1)) (Set.Ioc q₀ x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hq₀x).mp hE_int
      have hmaj_int : IntegrableOn (fun t : ℝ ↦ C_M' * (t ^ (δ - η - 1) / Real.log t))
          (Set.Ioc q₀ x) :=
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hq₀x).mp
          (intervalIntegrable_rpow_div_log_pow (α := δ - η) hq₀1 hq₀x 1)).const_mul C_M').congr
          (ae_of_all _ fun t ↦ by simp)
      calc (δ - η) * ‖∫ t : ℝ in Set.Ioc q₀ x, E t * t ^ (δ - η - 1)‖
          ≤ (δ - η) * ∫ t : ℝ in Set.Ioc q₀ x, C_M' * (t ^ (δ - η - 1) / Real.log t) := by
            gcongr
            refine norm_integral_le_of_norm_le hmaj_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (hq₀_pos.trans ht.1).le _)]
            calc |E t| * t ^ (δ - η - 1)
                ≤ (C_M' / Real.log t) * t ^ (δ - η - 1) :=
                  mul_le_mul_of_nonneg_right (hCM'_all t ht.1.le)
                    (Real.rpow_nonneg (hq₀_pos.trans ht.1).le _)
              _ = C_M' * (t ^ (δ - η - 1) / Real.log t) := by
                simp only [div_eq_mul_inv]; ring
        _ = ((δ - η) * C_M') * ∫ t : ℝ in Set.Ioc q₀ x, t ^ (δ - η - 1) / Real.log t := by
            rw [MeasureTheory.integral_const_mul, ← mul_assoc]
    have hint_main_le : (∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t) ≤
        (1 / (δ - η) + C_int / Real.log 2) * (x ^ (δ - η) / Real.log x) := by
      have h1 := hCint x ((le_max_right 2 (q₀ ^ 2)).trans hxX₁.le)
      have h2 := (abs_le.mp h1).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog_ge : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
      have hsq_le : x ^ (δ - η) / (Real.log x) ^ 2 ≤
          (1 / Real.log 2) * (x ^ (δ - η) / Real.log x) := by
        rw [sq, div_mul_eq_div_div, div_eq_mul_inv (x ^ (δ - η) / Real.log x), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((one_div (Real.log 2)).symm ▸ inv_anti₀ hlog2 hlog_ge) (by positivity)
      calc (∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t)
          ≤ x ^ (δ - η) / ((δ - η) * Real.log x) + C_int * (x ^ (δ - η) / (Real.log x) ^ 2) := by
            linarith
        _ ≤ (1 / (δ - η)) * (x ^ (δ - η) / Real.log x) +
            C_int * ((1 / Real.log 2) * (x ^ (δ - η) / Real.log x)) := by
            have : x ^ (δ - η) / ((δ - η) * Real.log x) =
                (1 / (δ - η)) * (x ^ (δ - η) / Real.log x) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
            rw [this]; gcongr
        _ = (1 / (δ - η) + C_int / Real.log 2) * (x ^ (δ - η) / Real.log x) := by ring
    have hEx_le : |x ^ (δ - η) * E x| ≤ C_M' * (x ^ (δ - η) / Real.log x) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      calc x ^ (δ - η) * |E x|
          ≤ x ^ (δ - η) * (C_M' / Real.log x) :=
            mul_le_mul_of_nonneg_left (hCM'_all x hq₀x) (Real.rpow_nonneg hx_pos.le _)
        _ = C_M' * (x ^ (δ - η) / Real.log x) := by ring
    have hMq₀_le : |q₀ ^ (δ - η) * M q₀| ≤
        (|q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η))) *
          (x ^ (δ - η) / Real.log x) := by
      have hlog_le_rpow : Real.log x ≤ (1 / (δ - η)) * x ^ (δ - η) := by
        have h1 : Real.log (x ^ (δ - η)) ≤ x ^ (δ - η) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
        rw [Real.log_rpow hx_pos] at h1
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
        exact h1
      have hone_le : 1 ≤ (1 / (δ - η)) * (x ^ (δ - η) / Real.log x) := by
        rw [← mul_div_assoc, one_le_div hlogx]
        exact hlog_le_rpow
      calc |q₀ ^ (δ - η) * M q₀|
          = |q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * 1 := by simp [M]
        _ ≤ |q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| *
              ((1 / (δ - η)) * (x ^ (δ - η) / Real.log x)) :=
            mul_le_mul_of_nonneg_left hone_le (abs_nonneg _)
        _ = (|q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η))) *
              (x ^ (δ - η) / Real.log x) := by ring
    have hsum_nonneg : 0 ≤ ∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η) :=
      Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (A.norm_pos p).le _
    have h1 : ∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η) ≤
        |x ^ (δ - η) * E x| + |q₀ ^ (δ - η) * M q₀| +
          |(∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t)| +
          |(δ - η) * ∫ t : ℝ in q₀..x, E t * t ^ (δ - η - 1)| := by
      rw [hsum_exact]
      linarith [le_abs_self (x ^ (δ - η) * E x), le_abs_self (q₀ ^ (δ - η) * M q₀),
        le_abs_self (∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t),
        neg_le_abs ((δ - η) * ∫ t : ℝ in q₀..x, E t * t ^ (δ - η - 1))]
    have hint_nonneg : 0 ≤ ∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t :=
      intervalIntegral.integral_nonneg hq₀x fun t ht ↦
        div_nonneg (Real.rpow_nonneg (hq₀_pos.trans_le ht.1).le _)
          (Real.log_pos (hq₀1.trans_le ht.1)).le
    rw [abs_of_nonneg hint_nonneg] at h1
    have hC_ge : |q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η)) +
        (1 + (δ - η) * C_M') * (1 / (δ - η) + C_int / Real.log 2) + C_M' ≤ C_main := by
      have hle1 : |q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η)) +
          (1 + (δ - η) * C_M') * (1 / (δ - η) + C_int / Real.log 2) + C_M' ≤
          |q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η)) +
            (1 + (δ - η) * C_M') * (1 / (δ - η) + C_int / Real.log 2) + C_M' + 1 := by linarith
      exact hle1.trans (le_max_right _ _)
    have hterm_nn : 0 ≤ x ^ (δ - η) / Real.log x :=
      div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le
    have hE_tot : |(δ - η) * ∫ t : ℝ in q₀..x, E t * t ^ (δ - η - 1)| ≤
        ((δ - η) * C_M') * ((1 / (δ - η) + C_int / Real.log 2) * (x ^ (δ - η) / Real.log x)) :=
      hE_int_bound.trans (mul_le_mul_of_nonneg_left hint_main_le (by positivity))
    calc ∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η)
        ≤ |x ^ (δ - η) * E x| + |q₀ ^ (δ - η) * M q₀| +
            (∫ t : ℝ in q₀..x, t ^ (δ - η - 1) / Real.log t) +
            |(δ - η) * ∫ t : ℝ in q₀..x, E t * t ^ (δ - η - 1)| := h1
      _ ≤ C_M' * (x ^ (δ - η) / Real.log x) +
            (|q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η))) *
              (x ^ (δ - η) / Real.log x) +
            (1 / (δ - η) + C_int / Real.log 2) * (x ^ (δ - η) / Real.log x) +
            ((δ - η) * C_M') * ((1 / (δ - η) + C_int / Real.log 2) *
              (x ^ (δ - η) / Real.log x)) := by
          gcongr
      _ = (|q₀ ^ (δ - η) * (Real.log (Real.log q₀) + B_G)| * (1 / (δ - η)) +
            (1 + (δ - η) * C_M') * (1 / (δ - η) + C_int / Real.log 2) + C_M') *
            (x ^ (δ - η) / Real.log x) := by ring
      _ ≤ C_main * (x ^ (δ - η) / Real.log x) :=
          mul_le_mul_of_nonneg_right hC_ge hterm_nn

/-- Asymptotic `IsBigO` form of Lemma 3.3 (`lem:weighted`). -/
theorem weighted_primeSum_rpow_neg_isBigO {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) :
    (fun x : ℝ ↦ ∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η)) =O[atTop]
      fun x : ℝ ↦ x ^ (δ - η) / Real.log x := by
  obtain ⟨C, _, hC⟩ := exists_weighted_primeSum_rpow_neg_le h
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsum_nn : 0 ≤ ∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η) :=
    Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (A.norm_pos p).le _
  rw [Real.norm_of_nonneg hsum_nn,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le)]
  exact hC x hx

end WeightedPrimeSums

/-! ### Lemma 3.4 (`lem:ie`): Largest-Prime-Norm Inclusion-Exclusion -/

section InclusionExclusion

variable {G : Type*} [CommMonoid G]

private lemma finset_card_biUnion_eq_sum_powerset {α β : Type*} [DecidableEq β]
    (P : Finset α) (F : α → Finset β) (U : Finset β) (hsub : ∀ p ∈ P, F p ⊆ U) :
    ((P.biUnion F).card : ℝ) =
      ∑ J ∈ P.powerset with J.Nonempty,
        (-1 : ℝ) ^ (J.card - 1) * ((U.filter fun a ↦ ∀ p ∈ J, a ∈ F p).card : ℝ) := by
  classical
  have hcard_inter : ∀ J : Finset α,
      ((U.filter fun a ↦ ∀ p ∈ J, a ∈ F p).card : ℝ) =
        ∑ a ∈ U, if ∀ p ∈ J, a ∈ F p then (1 : ℝ) else 0 := by
    intro J
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcard_inter, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hunion_card : ((P.biUnion F).card : ℝ) =
      ∑ a ∈ U, if a ∈ P.biUnion F then (1 : ℝ) else 0 := by
    have hsubU : P.biUnion F ⊆ U := Finset.biUnion_subset.mpr hsub
    rw [← Finset.inter_eq_right.mpr hsubU, ← Finset.filter_mem_eq_inter,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.mem_filter]
    split_ifs with h1 h2 <;> simp_all
  rw [hunion_card]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let M : Finset α := P.filter (fun p ↦ a ∈ F p)
  have hfilt_pow : (P.powerset.filter fun J ↦ J.Nonempty).filter (fun J ↦ ∀ p ∈ J, a ∈ F p) =
      M.powerset.filter fun J ↦ J.Nonempty := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, M]
    exact ⟨fun ⟨⟨hJP, hne⟩, hall⟩ ↦ ⟨fun p hp ↦ Finset.mem_filter.mpr ⟨hJP hp, hall p hp⟩, hne⟩,
      fun ⟨hJM, hne⟩ ↦ ⟨⟨fun p hp ↦ (Finset.mem_filter.mp (hJM hp)).1, hne⟩,
        fun p hp ↦ (Finset.mem_filter.mp (hJM hp)).2⟩⟩
  have hsum_M : (∑ J ∈ P.powerset with J.Nonempty,
      (-1 : ℝ) ^ (J.card - 1) * if ∀ p ∈ J, a ∈ F p then (1 : ℝ) else 0) =
      ∑ J ∈ M.powerset with J.Nonempty, (-1 : ℝ) ^ (J.card - 1) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hfilt_pow]
  rw [hsum_M]
  by_cases ha : a ∈ P.biUnion F
  · simp only [ha, ↓reduceIte]
    obtain ⟨p₀, hp₀P, hap₀⟩ := Finset.mem_biUnion.mp ha
    have hM_ne : M.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀P, hap₀⟩⟩
    have h0 : (∑ J ∈ M.powerset, (-1 : ℝ) ^ J.card) = 0 := by
      have hbin : (∑ J ∈ M.powerset, (-1 : ℤ) ^ J.card) = if M = ∅ then 1 else 0 :=
        Finset.sum_powerset_neg_one_pow_card
      simp only [hM_ne.ne_empty, ↓reduceIte] at hbin
      exact_mod_cast hbin
    have hsplit_empty : (∑ J ∈ M.powerset, (-1 : ℝ) ^ J.card) =
        (-1 : ℝ) ^ (∅ : Finset α).card +
          ∑ J ∈ M.powerset with J.Nonempty, (-1 : ℝ) ^ J.card := by
      have hpart := Finset.sum_filter_add_sum_filter_not M.powerset
        (fun J : Finset α ↦ J.Nonempty) (fun J : Finset α ↦ (-1 : ℝ) ^ J.card)
      have hempty_only : M.powerset.filter (fun J : Finset α ↦ ¬ J.Nonempty) = {∅} := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ Finset.empty_subset M, h⟩⟩
      rw [hempty_only, Finset.sum_singleton, add_comm] at hpart
      exact hpart.symm
    rw [hsplit_empty, Finset.card_empty, pow_zero] at h0
    have hrel : (∑ J ∈ M.powerset with J.Nonempty, (-1 : ℝ) ^ (J.card - 1)) =
        -(∑ J ∈ M.powerset with J.Nonempty, (-1 : ℝ) ^ J.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have h1 : 1 ≤ J.card := Finset.card_pos.mpr (Finset.mem_filter.mp hJ).2
      have hpow : (-1 : ℝ) ^ J.card = (-1 : ℝ) ^ (J.card - 1) * (-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
      linarith
    linarith
  · simp only [ha, ↓reduceIte]
    have hM_empty : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hpP, hap⟩ := Finset.mem_filter.mp hp
      exact ha (Finset.mem_biUnion.mpr ⟨p, hpP, hap⟩)
    have hfilt_empty : ({∅} : Finset (Finset α)).filter Finset.Nonempty = ∅ := by
      ext J; simp
    simp [hM_empty, hfilt_empty]

private lemma card_filter_forall_dvd_eq_smoothCount (A : ArithmeticSemigroup G)
    {x t : ℝ} (ht : 1 ≤ t) (J : Finset G) (hJ : J ⊆ A.primeNormFiber t)
    [DecidablePred (fun a : G ↦ ∀ p ∈ J, p ∣ a)] :
    ((smoothFinset A x t).filter fun a ↦ ∀ p ∈ J, p ∣ a).card =
      smoothCount A (x / t ^ J.card) t := by
  classical
  let P_J : G := ∏ p ∈ J, p
  have hP_norm : A.norm P_J = t ^ J.card := by
    dsimp [P_J]
    rw [A.norm_prod]
    calc ∏ p ∈ J, A.norm p = ∏ _p ∈ J, t :=
          Finset.prod_congr rfl fun p hp ↦ (A.mem_primeNormFiber.mp (hJ hp)).2
      _ = t ^ J.card := by rw [Finset.prod_const]
  have hP_smooth : IsSmooth A t P_J := by
    refine isSmooth_prod A ht J (fun p ↦ p) fun p hp ↦ ?_
    obtain ⟨hp_prime, hp_norm⟩ := A.mem_primeNormFiber.mp (hJ hp)
    exact (isSmooth_prime_iff A ht hp_prime).mpr hp_norm.le
  have hP_exp : ∀ (q : G) (hq : q ∈ A.primes),
      A.primeExponent P_J ⟨q, hq⟩ = if q ∈ J then 1 else 0 := by
    intro q hq
    have hprod_exp : ∀ S : Finset G, S ⊆ A.primeNormFiber t →
        A.primeExponent (∏ p ∈ S, p) ⟨q, hq⟩ = if q ∈ S then 1 else 0 := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | insert p S hp ih =>
        have hp_prime : p ∈ A.primes :=
          (A.mem_primeNormFiber.mp (hS (Finset.mem_insert_self p S))).1
        rw [Finset.prod_insert hp, A.primeExponent_mul, A.primeExponent_single hp_prime,
          ih (fun r hr ↦ hS (Finset.mem_insert_of_mem hr))]
        by_cases hqp : p = q
        · subst hqp; simp [hp]
        · have hne : q ≠ p := Ne.symm hqp
          have hsub_ne : (⟨p, hp_prime⟩ : A.primes) ≠ ⟨q, hq⟩ :=
            fun h ↦ hqp (congrArg Subtype.val h)
          simp [hne, hsub_ne]
    exact hprod_exp J hJ
  have hdvd_iff : ∀ a : G, (∀ p ∈ J, p ∣ a) ↔ P_J ∣ a := by
    intro a
    refine ⟨fun hall ↦ ?_, fun hPa p hp ↦ dvd_trans (Finset.dvd_prod_of_mem _ hp) hPa⟩
    rw [A.dvd_iff_forall_primeExponent_le]
    intro q
    rw [hP_exp q.1 q.2]
    split_ifs with hqJ
    · exact (A.prime_dvd_iff_primeExponent_pos q.2 a).mp (hall q.1 hqJ)
    · exact Nat.zero_le _
  rw [smoothCount_def]
  symm
  refine Finset.card_bij (fun b _ ↦ b * P_J) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb_norm, hb_smooth⟩ := (mem_smoothFinset A).mp hb
    have ht_pow_pos : 0 < t ^ J.card := pow_pos (zero_lt_one.trans_le ht) _
    rw [Finset.mem_filter, mem_smoothFinset A]
    refine ⟨⟨?_, (isSmooth_mul_iff A ht b P_J).mpr ⟨hb_smooth, hP_smooth⟩⟩,
      (hdvd_iff _).mpr (dvd_mul_left P_J b)⟩
    rw [A.norm_mul, hP_norm, ← le_div_iff₀ ht_pow_pos]
    exact hb_norm
  · intro b₁ _ b₂ _ heq
    rw [mul_comm b₁, mul_comm b₂] at heq
    exact A.mul_left_cancel heq
  · intro a ha
    rw [Finset.mem_filter, mem_smoothFinset A] at ha
    obtain ⟨⟨ha_norm, ha_smooth⟩, hall⟩ := ha
    obtain ⟨b, rfl⟩ := (hdvd_iff a).mp hall
    refine ⟨b, (mem_smoothFinset A).mpr ⟨?_, isSmooth_of_dvd A ha_smooth (dvd_mul_left b P_J)⟩,
      mul_comm b P_J⟩
    have ht_pow_pos : 0 < t ^ J.card := pow_pos (zero_lt_one.trans_le ht) _
    rw [le_div_iff₀ ht_pow_pos, ← hP_norm, ← A.norm_mul]
    exact mul_comm b P_J ▸ ha_norm

/-- **Lemma 3.4 (`lem:ie`)**: for `x ≥ 1` and `y ≥ 1`,
$$\Psi_G(x, y) = 1 + \sum_{t \le y} \sum_{k = 1}^{d_t}
  (-1)^{k - 1} \binom{d_t}{k} \Psi_G(x / t^k, t),$$
where `t` ranges over distinct prime norms `≤ y` and `d_t = #{p ∈ P : |p| = t}`. -/
theorem smoothCount_eq_one_add_sum_primeNormFinset (A : ArithmeticSemigroup G)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (smoothCount A x y : ℝ) = 1 + ∑ t ∈ A.primeNormFinset y,
      ∑ k ∈ Finset.Icc 1 (A.primeMultiplicity t),
        (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
          (smoothCount A (x / t ^ k) t : ℝ) := by
  classical
  let fiberUnion (t : ℝ) : Finset G :=
    (A.primeNormFiber t).biUnion fun p ↦ (smoothFinset A x t).filter fun a ↦ p ∣ a
  have hpart : smoothFinset A x y =
      insert (1 : G) ((A.primeNormFinset y).biUnion fiberUnion) := by
    ext a
    simp only [mem_smoothFinset, Finset.mem_insert, Finset.mem_biUnion, fiberUnion,
      Finset.mem_filter, A.mem_primeNormFinset, A.mem_primeNormFiber]
    refine ⟨fun ⟨ha_norm, ha_smooth⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases ha1 : a = 1
      · exact Or.inl ha1
      · refine Or.inr ?_
        have hsupp_ne : (A.factorization a).support.Nonempty := by
          rw [Finsupp.support_nonempty_iff]
          intro h0
          apply ha1
          have := A.prod_prime_pow_primeExponent a
          simp [ArithmeticSemigroup.primeExponent_def, h0] at this
          exact this.symm
        let norms : Finset ℝ := (A.factorization a).support.image fun p ↦ A.norm p.1
        have hnorms_ne : norms.Nonempty := hsupp_ne.image _
        let t : ℝ := norms.max' hnorms_ne
        obtain ⟨p₀, hp₀_supp, hp₀_norm⟩ := Finset.mem_image.mp (Finset.max'_mem norms hnorms_ne)
        have hp₀_dvd : p₀.1 ∣ a := (A.prime_dvd_iff_primeExponent_pos p₀.2 a).mpr
          (Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp₀_supp))
        have hp₀_le_y : A.norm p₀.1 ≤ y := ha_smooth.2 p₀.1 p₀.2 hp₀_dvd
        have ht_le_y : t ≤ y := hp₀_norm.symm.trans_le hp₀_le_y
        have ha_t_smooth : IsSmooth A t a := by
          rw [isSmooth_def]
          refine ⟨(A.one_lt_norm_prime p₀.2).le.trans_eq hp₀_norm, fun q hq hqa ↦ ?_⟩
          have hq_supp : (⟨q, hq⟩ : A.primes) ∈ (A.factorization a).support :=
            Finsupp.mem_support_iff.mpr
              (Nat.ne_of_gt ((A.prime_dvd_iff_primeExponent_pos hq a).mp hqa))
          exact Finset.le_max' norms (A.norm q) (Finset.mem_image.mpr ⟨⟨q, hq⟩, hq_supp, rfl⟩)
        exact ⟨t, ⟨p₀.1, p₀.2, hp₀_le_y, hp₀_norm⟩, p₀.1, ⟨p₀.2, hp₀_norm⟩,
          ⟨ha_norm, ha_t_smooth⟩, hp₀_dvd⟩
    · rcases h with rfl | ⟨t, ⟨_, _, hty, hpeq⟩, p, _, ⟨ha_norm, ha_t_smooth⟩, _⟩
      · exact ⟨A.norm_one.le.trans hx, isSmooth_one A hy⟩
      · have ht_le : t ≤ y := hpeq ▸ hty
        exact ⟨ha_norm, ha_t_smooth.mono A ht_le⟩
  have h1_not_mem : (1 : G) ∉ (A.primeNormFinset y).biUnion fiberUnion := by
    simp only [Finset.mem_biUnion, fiberUnion, Finset.mem_filter, A.mem_primeNormFiber]
    rintro ⟨_, _, p, ⟨hp, _⟩, _, ⟨c, hc⟩⟩
    have h1 := congrArg A.norm hc.symm
    rw [A.norm_one, A.norm_mul] at h1
    nlinarith [A.one_lt_norm_prime hp, A.one_le_norm c]
  have hdisj : ((A.primeNormFinset y : Set ℝ)).PairwiseDisjoint fiberUnion := by
    intro t₁ _ t₂ _ hne
    change Disjoint (fiberUnion t₁) (fiberUnion t₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨p₁, hp₁, ha₁_f⟩ := Finset.mem_biUnion.mp ha₁
    obtain ⟨p₂, hp₂, ha₂_f⟩ := Finset.mem_biUnion.mp ha₂
    obtain ⟨hp₁_prime, hp₁_norm⟩ := A.mem_primeNormFiber.mp hp₁
    obtain ⟨hp₂_prime, hp₂_norm⟩ := A.mem_primeNormFiber.mp hp₂
    rw [Finset.mem_filter, mem_smoothFinset] at ha₁_f ha₂_f
    obtain ⟨⟨_, ha₁_sm⟩, hp₁_dvd⟩ := ha₁_f
    obtain ⟨⟨_, ha₂_sm⟩, hp₂_dvd⟩ := ha₂_f
    have h12 : t₁ ≤ t₂ := hp₁_norm ▸ ha₂_sm.2 p₁ hp₁_prime hp₁_dvd
    have h21 : t₂ ≤ t₁ := hp₂_norm ▸ ha₁_sm.2 p₂ hp₂_prime hp₂_dvd
    exact hne (le_antisymm h12 h21)
  rw [smoothCount_def, hpart, Finset.card_insert_of_notMem h1_not_mem,
    Finset.card_biUnion hdisj, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (A.one_lt_and_le_of_mem_primeNormFinset ht).1.le
  rw [finset_card_biUnion_eq_sum_powerset (A.primeNormFiber t)
    (fun p ↦ (smoothFinset A x t).filter fun a ↦ p ∣ a) (smoothFinset A x t)
    (fun _ _ ↦ Finset.filter_subset _ _)]
  have hgroup : (∑ J ∈ (A.primeNormFiber t).powerset with J.Nonempty,
      (-1 : ℝ) ^ (J.card - 1) *
        (((smoothFinset A x t).filter fun a ↦ ∀ p ∈ J, p ∣ a).card : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (A.primeMultiplicity t),
        ∑ J ∈ (A.primeNormFiber t).powersetCard k,
          (-1 : ℝ) ^ (J.card - 1) *
            (((smoothFinset A x t).filter fun a ↦ ∀ p ∈ J, p ∣ a).card : ℝ) := by
    have hbiU : (A.primeNormFiber t).powerset.filter Finset.Nonempty =
        (Finset.Icc 1 (A.primeMultiplicity t)).biUnion (A.primeNormFiber t).powersetCard := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard, Finset.nonempty_iff_ne_empty]
      refine ⟨fun ⟨hJ, hne⟩ ↦ ⟨J.card,
          ⟨Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
            Finset.card_le_card hJ⟩, hJ, rfl⟩,
        fun ⟨k, ⟨hk1, _⟩, hJ, hcard⟩ ↦ ⟨hJ, (Finset.card_pos.mp (by omega)).ne_empty⟩⟩
    have hdisj_k : ((Finset.Icc 1 (A.primeMultiplicity t) : Set ℕ)).PairwiseDisjoint
        (A.primeNormFiber t).powersetCard := by
      intro k₁ _ k₂ _ hne
      change Disjoint ((A.primeNormFiber t).powersetCard k₁) ((A.primeNormFiber t).powersetCard k₂)
      rw [Finset.disjoint_left]
      intro J hJ₁ hJ₂
      exact hne ((Finset.mem_powersetCard.mp hJ₁).2.symm.trans (Finset.mem_powersetCard.mp hJ₂).2)
    rw [hbiU, Finset.sum_biUnion hdisj_k]
  have hfilt_eq : ∀ J : Finset G,
      ((smoothFinset A x t).filter fun a ↦
        ∀ p ∈ J, a ∈ (smoothFinset A x t).filter fun b ↦ p ∣ b) =
        (smoothFinset A x t).filter fun a ↦ ∀ p ∈ J, p ∣ a := by
    intro J; ext a; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun p hp ↦ (h2 p hp).2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun p hp ↦ ⟨h1, h2 p hp⟩⟩⟩
  simp_rw [hfilt_eq]
  rw [hgroup]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ J ∈ (A.primeNormFiber t).powersetCard k,
      (-1 : ℝ) ^ (J.card - 1) *
        (((smoothFinset A x t).filter fun a ↦ ∀ p ∈ J, p ∣ a).card : ℝ) =
      (-1 : ℝ) ^ (k - 1) * (smoothCount A (x / t ^ k) t : ℝ) := by
    intro J hJ
    obtain ⟨hJ_sub, hJ_card⟩ := Finset.mem_powersetCard.mp hJ
    rw [card_filter_forall_dvd_eq_smoothCount A ht1 J hJ_sub, hJ_card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  change (Nat.choose (A.primeMultiplicity t) k : ℝ) *
    ((-1 : ℝ) ^ (k - 1) * (smoothCount A (x / t ^ k) t : ℝ)) = _
  ring

end InclusionExclusion

/-! ### Lemma 3.5 (`lem:collision`): Equal-Norm Prime Pair Tail -/

section EqualNormCollision

variable {G : Type*} [CommMonoid G]

/-- **Lemma 3.5 (`lem:collision`)**: under Axiom A with exponent `δ > 0`, there exists `C > 0`
such that for all `L ≥ 2`, the equal-norm prime collision tail satisfies
$$\sum_{t > L} d_t^2 t^{-2\delta} \le \frac{C}{\log L},$$
where `t` ranges over distinct prime norms `> L` and `d_t = #{p ∈ P : |p| = t}`. -/
theorem exists_tsum_primeMultiplicity_sq_mul_rpow_le {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      Summable (fun t : {t : ℝ // ∃ p ∈ A.primes, A.norm p = t ∧ L < t} ↦
        (A.primeMultiplicity t.1 : ℝ) ^ 2 * t.1 ^ (-(2 * δ))) ∧
      (∑' t : {t : ℝ // ∃ p ∈ A.primes, A.norm p = t ∧ L < t},
        (A.primeMultiplicity t.1 : ℝ) ^ 2 * t.1 ^ (-(2 * δ))) ≤ C / Real.log L := by
  classical
  have hδ : 0 < δ := h.2.1
  obtain ⟨C_π, hCπ0, hCπ⟩ := h.exists_primeCount_le_mul_rpow_div_log
  let C_shell : ℝ := (C_π * (2 : ℝ) ^ δ) ^ 2
  have hC_shell0 : 0 ≤ C_shell := sq_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := C_shell * (2 / Real.log 2) + 1
  refine ⟨C, by positivity, fun L hL ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  let SubT := {t : ℝ // ∃ p ∈ A.primes, A.norm p = t ∧ L < t}
  let jIdx : SubT → ℕ := fun t ↦ ⌊Real.log (t.1 / L) / Real.log 2⌋₊
  have hjIdx_bounds : ∀ t : SubT,
      (2 : ℝ) ^ (jIdx t) * L ≤ t.1 ∧ t.1 < (2 : ℝ) ^ (jIdx t + 1) * L := by
    intro t
    obtain ⟨_, _, _, hLt⟩ := t.2
    have ht_pos : 0 < t.1 := hL_pos.trans hLt
    have h1 : 1 ≤ t.1 / L := (one_le_div hL_pos).mpr hLt.le
    have hnn : 0 ≤ Real.log (t.1 / L) / Real.log 2 := div_nonneg (Real.log_nonneg h1) hlog2.le
    have hle : (jIdx t : ℝ) ≤ Real.log (t.1 / L) / Real.log 2 := Nat.floor_le hnn
    have hlt : Real.log (t.1 / L) / Real.log 2 < (jIdx t : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hlog2] at hle
    rw [div_lt_iff₀ hlog2] at hlt
    refine ⟨?_, ?_⟩
    · have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_log (div_pos ht_pos hL_pos), mul_comm, Real.exp_mul, Real.exp_log zero_lt_two,
        Real.rpow_natCast, le_div_iff₀ hL_pos] at hexp
      exact hexp
    · have hexp := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log (div_pos ht_pos hL_pos), add_mul, one_mul, Real.exp_add,
        mul_comm ((jIdx t : ℝ)) _, Real.exp_mul, Real.exp_log zero_lt_two,
        Real.rpow_natCast, div_lt_iff₀ hL_pos] at hexp
      linarith [show (2 : ℝ) ^ jIdx t * 2 * L = (2 : ℝ) ^ (jIdx t + 1) * L by ring]
  let maj (j : ℕ) : ℝ :=
    if j = 0 then C_shell / (Real.log L) ^ 2
    else (C_shell / Real.log 2) *
      (1 / (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) -
        1 / (Real.log L + (j : ℝ) * Real.log 2))
  have hmaj_nn : ∀ j : ℕ, 0 ≤ maj j := by
    intro j
    dsimp [maj]
    split_ifs with hj0
    · positivity
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have h1 : (j - 1 : ℕ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
      have ha : 0 < Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2 := by positivity
      have hb : Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2 ≤
          Real.log L + (j : ℝ) * Real.log 2 := by gcongr
      have hsub : 0 ≤ 1 / (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) -
          1 / (Real.log L + (j : ℝ) * Real.log 2) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le ha hb)
      positivity
  have hmaj_hasSum :
      HasSum maj (C_shell / (Real.log L) ^ 2 + (C_shell / Real.log 2) * (1 / Real.log L)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hmaj_nn]
    have htele : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), maj j) =
        C_shell / (Real.log L) ^ 2 +
          (C_shell / Real.log 2) * (1 / Real.log L - 1 / (Real.log L + (N : ℝ) * Real.log 2)) := by
      intro N
      induction N with
      | zero =>
        simp [maj]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [maj, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        ring
    have hlim_sub : Tendsto (fun N : ℕ ↦ 1 / (Real.log L + (N : ℝ) * Real.log 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine tendsto_atTop_add_const_left atTop (Real.log L) ?_
      exact Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop
    have hlim_N : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), maj j) atTop
        (𝓝 (C_shell / (Real.log L) ^ 2 + (C_shell / Real.log 2) * (1 / Real.log L))) := by
      simp_rw [htele]
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds.sub hlim_sub).const_mul (C_shell / Real.log 2))
    exact (tendsto_add_atTop_iff_nat 1).mp hlim_N
  have hfiber (j : ℕ) :
      Summable (fun t : {t : SubT // jIdx t = j} ↦
        (A.primeMultiplicity t.1.1 : ℝ) ^ 2 * t.1.1 ^ (-(2 * δ))) ∧
      (∑' t : {t : SubT // jIdx t = j},
        (A.primeMultiplicity t.1.1 : ℝ) ^ 2 * t.1.1 ^ (-(2 * δ))) ≤ maj j := by
    let T_j : ℝ := (2 : ℝ) ^ j * L
    have hTj2 : 2 ≤ T_j := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      dsimp [T_j]; nlinarith
    have hTj_pos : 0 < T_j := by linarith
    have hlogTj : 0 < Real.log T_j := Real.log_pos (by linarith)
    let f_emb : {x : ℝ // x ∈ (A.primeNormFinset (2 * T_j)).filter (fun x ↦ L < x)} ↪ SubT :=
      ⟨fun x ↦ ⟨x.1, by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp x.2
        obtain ⟨p, hp, _, hpeq⟩ := A.mem_primeNormFinset.mp h1
        exact ⟨p, hp, hpeq, h2⟩⟩,
       fun _ _ h ↦ Subtype.ext (congrArg (fun s : SubT ↦ s.1) h)⟩
    let shellJ : Finset SubT :=
      ((A.primeNormFinset (2 * T_j)).filter (fun x ↦ L < x)).attach.map f_emb
    have hfin : Set.Finite {t : SubT | jIdx t = j} := by
      refine Set.Finite.subset shellJ.finite_toSet fun t ht ↦ ?_
      have hb := hjIdx_bounds t
      change jIdx t = j at ht
      rw [ht] at hb
      have h2Tj : (2 : ℝ) ^ (j + 1) * L = 2 * T_j := by dsimp [T_j]; ring
      obtain ⟨p, hp, hpt, hLt⟩ := t.2
      have hmemPN : t.1 ∈ (A.primeNormFinset (2 * T_j)).filter (fun x ↦ L < x) :=
        Finset.mem_filter.mpr ⟨A.mem_primeNormFinset.mpr ⟨p, hp, by linarith [hb.2], hpt⟩, hLt⟩
      exact Finset.mem_map.mpr ⟨⟨t.1, hmemPN⟩, Finset.mem_attach _ _, rfl⟩
    let _ : Fintype {t : SubT // jIdx t = j} := hfin.fintype
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    let normsJ : Finset ℝ := Finset.univ.image fun t : {t : SubT // jIdx t = j} ↦ t.1.1
    have hnormsJ_sub : normsJ ⊆ A.primeNormFinset (2 * T_j) := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      have hb := hjIdx_bounds t.1
      have hjt : jIdx t.1 = j := t.2
      rw [hjt] at hb
      obtain ⟨p, hp, hpt, _⟩ := t.1.2
      exact A.mem_primeNormFinset.mpr
        ⟨p, hp, by linarith [show (2 : ℝ) ^ (j + 1) * L = 2 * T_j by dsimp [T_j]; ring], hpt⟩
    have hsum_d_le : (∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ)) ≤
        (C_π * (2 : ℝ) ^ δ) * (T_j ^ δ / Real.log T_j) := by
      have hsub_prime : normsJ.biUnion A.primeNormFiber ⊆ A.primeFinset (2 * T_j) := by
        intro p hp
        obtain ⟨x, hxN, hpF⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hp_prime, hpx⟩ := A.mem_primeNormFiber.mp hpF
        obtain ⟨_, _, hxb, hpeq⟩ := A.mem_primeNormFinset.mp (hnormsJ_sub hxN)
        exact A.mem_primeFinset.mpr ⟨hp_prime, hpx ▸ hpeq ▸ hxb⟩
      have hdisj_F : (normsJ : Set ℝ).PairwiseDisjoint A.primeNormFiber := by
        intro x₁ _ x₂ _ hne
        change Disjoint (A.primeNormFiber x₁) (A.primeNormFiber x₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((A.mem_primeNormFiber.mp hp₁).2.symm.trans (A.mem_primeNormFiber.mp hp₂).2)
      have hcard_le : (∑ x ∈ normsJ, A.primeMultiplicity x) ≤ A.primeCount (2 * T_j) := by
        simp_rw [ArithmeticSemigroup.primeMultiplicity_def]
        rw [← Finset.card_biUnion hdisj_F, ArithmeticSemigroup.primeCount_def]
        exact Finset.card_le_card hsub_prime
      calc (∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ))
          ≤ (A.primeCount (2 * T_j) : ℝ) := by exact_mod_cast hcard_le
        _ ≤ C_π * ((2 * T_j) ^ δ / Real.log (2 * T_j)) := hCπ (2 * T_j) (by linarith)
        _ ≤ C_π * (((2 : ℝ) ^ δ * T_j ^ δ) / Real.log T_j) := by
            refine mul_le_mul_of_nonneg_left ?_ hCπ0.le
            exact div_le_div₀ (by positivity)
              (Real.mul_rpow zero_le_two hTj_pos.le).le
              hlogTj (Real.log_le_log hTj_pos (by linarith))
        _ = (C_π * (2 : ℝ) ^ δ) * (T_j ^ δ / Real.log T_j) := by ring
    have hsum_sq_le : (∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ) ^ 2) ≤
        (∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hshell_bound : (∑ t : {t : SubT // jIdx t = j},
        (A.primeMultiplicity t.1.1 : ℝ) ^ 2 * t.1.1 ^ (-(2 * δ))) ≤
        C_shell / (Real.log T_j) ^ 2 := by
      have hinj_val : Function.Injective (fun t : {t : SubT // jIdx t = j} ↦ t.1.1) :=
        fun a b h ↦ Subtype.ext (Subtype.ext h)
      have hsum_eq : (∑ t : {t : SubT // jIdx t = j},
          (A.primeMultiplicity t.1.1 : ℝ) ^ 2 * t.1.1 ^ (-(2 * δ))) =
          ∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ) ^ 2 * x ^ (-(2 * δ)) := by
        dsimp [normsJ]
        rw [Finset.sum_image fun a _ b _ h ↦ hinj_val h]
      rw [hsum_eq]
      calc ∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ) ^ 2 * x ^ (-(2 * δ))
          ≤ ∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ) ^ 2 * T_j ^ (-(2 * δ)) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
            have hb := (hjIdx_bounds t.1).1
            have hjt : jIdx t.1 = j := t.2
            rw [hjt] at hb
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hTj_pos hb (by linarith)) (sq_nonneg _)
        _ = (∑ x ∈ normsJ, (A.primeMultiplicity x : ℝ) ^ 2) * T_j ^ (-(2 * δ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((C_π * (2 : ℝ) ^ δ) * (T_j ^ δ / Real.log T_j)) ^ 2 * T_j ^ (-(2 * δ)) := by
            gcongr
            exact hsum_sq_le.trans (pow_le_pow_left₀
              (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum_d_le 2)
        _ = C_shell / (Real.log T_j) ^ 2 := by
            dsimp [C_shell]
            have h1 : (T_j ^ δ) ^ 2 * T_j ^ (-(2 * δ)) = 1 := by
              rw [← Real.rpow_natCast (T_j ^ δ), ← Real.rpow_mul hTj_pos.le,
                ← Real.rpow_add hTj_pos]
              have hexp : δ * (2 : ℕ) + -(2 * δ) = 0 := by push_cast; ring
              rw [hexp, Real.rpow_zero]
            calc ((C_π * (2 : ℝ) ^ δ) * (T_j ^ δ / Real.log T_j)) ^ 2 * T_j ^ (-(2 * δ))
                = (C_π * (2 : ℝ) ^ δ) ^ 2 / (Real.log T_j) ^ 2 *
                    ((T_j ^ δ) ^ 2 * T_j ^ (-(2 * δ))) := by ring
              _ = (C_π * (2 : ℝ) ^ δ) ^ 2 / (Real.log T_j) ^ 2 := by rw [h1, mul_one]
    refine hshell_bound.trans ?_
    have hlogTj_eq : Real.log T_j = Real.log L + (j : ℝ) * Real.log 2 := by
      dsimp [T_j]
      rw [Real.log_mul (pow_ne_zero j two_ne_zero) hL_pos.ne', Real.log_pow, add_comm]
    dsimp [maj]
    split_ifs with hj0
    · subst hj0; simp [hlogTj_eq]
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have ha : 0 < Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2 := by positivity
      have hb : 0 < Real.log L + (j : ℝ) * Real.log 2 := by positivity
      have hdiff_eq : Real.log L + (j : ℝ) * Real.log 2 -
          (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) = Real.log 2 := by
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
        rw [hcast]; ring
      have htele_step : 1 / (Real.log T_j) ^ 2 ≤ (1 / Real.log 2) *
          (1 / (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) -
            1 / (Real.log L + (j : ℝ) * Real.log 2)) := by
        rw [hlogTj_eq]
        have halg : (1 / Real.log 2) *
            (1 / (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) -
              1 / (Real.log L + (j : ℝ) * Real.log 2)) =
            1 / ((Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) *
              (Real.log L + (j : ℝ) * Real.log 2)) := by
          have : 1 / (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) -
              1 / (Real.log L + (j : ℝ) * Real.log 2) =
              Real.log 2 / ((Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) *
                (Real.log L + (j : ℝ) * Real.log 2)) := by
            rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, hdiff_eq]
          rw [this]; field_simp [hlog2.ne', ha.ne', hb.ne']
        rw [halg]
        refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
        have hle_ab : Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2 ≤
            Real.log L + (j : ℝ) * Real.log 2 := by
          gcongr; exact_mod_cast Nat.sub_le j 1
        nlinarith
      calc C_shell / (Real.log T_j) ^ 2 = C_shell * (1 / (Real.log T_j) ^ 2) := by ring
        _ ≤ C_shell * ((1 / Real.log 2) *
              (1 / (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) -
                1 / (Real.log L + (j : ℝ) * Real.log 2))) :=
            mul_le_mul_of_nonneg_left htele_step hC_shell0
        _ = (C_shell / Real.log 2) *
              (1 / (Real.log L + ((j - 1 : ℕ) : ℝ) * Real.log 2) -
                1 / (Real.log L + (j : ℝ) * Real.log 2)) := by ring
  let e : SubT ≃ Σ j : ℕ, {t : SubT // jIdx t = j} :=
    { toFun := fun t ↦ ⟨jIdx t, ⟨t, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨j, ⟨t, htj⟩⟩ ↦ by subst htj; rfl }
  have hsigma_sum : Summable fun p : Σ j : ℕ, {t : SubT // jIdx t = j} ↦
      (A.primeMultiplicity p.2.1.1 : ℝ) ^ 2 * p.2.1.1 ^ (-(2 * δ)) :=
    (summable_sigma_of_nonneg fun p ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (hL_pos.trans p.2.1.2.choose_spec.2.2).le _)).mpr
      ⟨fun j ↦ (hfiber j).1, hmaj_hasSum.summable.of_nonneg_of_le
        (fun j ↦ tsum_nonneg fun t ↦ mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (hL_pos.trans t.1.2.choose_spec.2.2).le _))
        fun j ↦ (hfiber j).2⟩
  refine ⟨e.summable_iff.mpr hsigma_sum, ?_⟩
  have htsum_eq : (∑' t : SubT, (A.primeMultiplicity t.1 : ℝ) ^ 2 * t.1 ^ (-(2 * δ))) =
      ∑' p : Σ j : ℕ, {t : SubT // jIdx t = j},
        (A.primeMultiplicity p.2.1.1 : ℝ) ^ 2 * p.2.1.1 ^ (-(2 * δ)) :=
    e.tsum_eq fun p ↦ (A.primeMultiplicity p.2.1.1 : ℝ) ^ 2 * p.2.1.1 ^ (-(2 * δ))
  rw [htsum_eq, hsigma_sum.tsum_sigma]
  have htsum_le : (∑' j : ℕ, ∑' t : {t : SubT // jIdx t = j},
      (A.primeMultiplicity t.1.1 : ℝ) ^ 2 * t.1.1 ^ (-(2 * δ))) ≤
      C_shell / (Real.log L) ^ 2 + (C_shell / Real.log 2) * (1 / Real.log L) := by
    rw [← hmaj_hasSum.tsum_eq]
    exact (Summable.of_nonneg_of_le
      (fun j ↦ tsum_nonneg fun t ↦ mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (hL_pos.trans t.1.2.choose_spec.2.2).le _))
      (fun j ↦ (hfiber j).2) hmaj_hasSum.summable).tsum_le_tsum
      (fun j ↦ (hfiber j).2) hmaj_hasSum.summable
  refine htsum_le.trans ?_
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog2_le_L : Real.log 2 ≤ Real.log L := Real.log_le_log zero_lt_two hL
  have hinv_sq : 1 / (Real.log L) ^ 2 ≤ (1 / Real.log 2) * (1 / Real.log L) := by
    rw [sq, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hlog2 (hlog2.trans_le hlog2_le_L))
      (mul_le_mul_of_nonneg_right hlog2_le_L (hlog2.trans_le hlog2_le_L).le)
  have h1 : C_shell / (Real.log L) ^ 2 + (C_shell / Real.log 2) * (1 / Real.log L) ≤
      (C_shell * (2 / Real.log 2)) * (1 / Real.log L) := by
    calc C_shell / (Real.log L) ^ 2 + (C_shell / Real.log 2) * (1 / Real.log L)
        = C_shell * (1 / (Real.log L) ^ 2) + (C_shell / Real.log 2) * (1 / Real.log L) := by ring
      _ ≤ C_shell * ((1 / Real.log 2) * (1 / Real.log L)) +
            (C_shell / Real.log 2) * (1 / Real.log L) := by gcongr
      _ = (C_shell * (2 / Real.log 2)) * (1 / Real.log L) := by ring
  dsimp [C]
  have hpos_inv : 0 ≤ 1 / Real.log L := by positivity
  calc C_shell / (Real.log L) ^ 2 + (C_shell / Real.log 2) * (1 / Real.log L)
      ≤ (C_shell * (2 / Real.log 2)) * (1 / Real.log L) := h1
    _ ≤ (C_shell * (2 / Real.log 2) + 1) * (1 / Real.log L) := by nlinarith
    _ = (C_shell * (2 / Real.log 2) + 1) / Real.log L := by ring

end EqualNormCollision

end Papers.arxiv_2609_29748
