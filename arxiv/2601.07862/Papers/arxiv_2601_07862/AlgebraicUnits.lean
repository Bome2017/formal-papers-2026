module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, Nikita Kalinin, "Weighted
   error-sum identities for periodic continued fractions and their generalizations",
   arXiv:2601.07862 (v2), https://arxiv.org/abs/2601.07862. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.MultiplierUnits
public import Papers.arxiv_2601_07862.ContinuedFractions

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Algebraic Units, Error-Sum Closed Forms, and Examples Table

Formalization of the first half of Section 3 (`\label{s3}`, `lines 780–884`) of Kevin Calderon
and Nikita Kalinin, *Weighted error-sum identities for periodic continued fractions and their
generalizations* (`FQtemplate25g.tex`, `arXiv:2601.07862v2`,
updated `2026-08-03`):

1. **Fundamental unit of the multiplier order and non-primitive period powers**:
   - `periodUnit_is_fundamental_of_multiplierSubring`: when `N` is the primitive pure period of `ξ`,
     `Real.periodUnit ξ N` generates `(Real.multiplierSubring ξ)ˣ` (the units of the
     corresponding real quadratic order), embeds into `(𝓞 K)ˣ` (`K = ℚ(ξ)`) with norm
     `(-1) ^ N`, equals `k_{N-1} ξ + k_{N-2}`, and equals
     `∏ i ∈ Finset.range N, Dynamics.cfIter ξ i`.
   - Non-primitive period powers `periodUnit_mul_period_eq_pow` and
     `periodUnit_eq_pow_of_isPrimitivePeriod`.
2. **Closed-form weighted error sums (`lines 825–838`)**:
   - Period shift identity `cfErr_add_period` (`ε_{n+N} = ε_n * ((-1)^N / u)`).
   - Closed-form identities `hasSum_weighted_cfErr_rpow_eq_periodUnit`,
     `hasSum_weighted_cfErr_rpow_eq_periodUnit_Icc` (exact `r = -1, …, N - 2` indexing matching
     `lines 834–838`), and `hasSum_weighted_cfErr_rpow_eq_periodUnit_pow` for every `s > 0`.
3. **Explicit examples table (`lines 846–883`)**:
   - All five table rows (`table_row1_silverRatio`, `table_row2_sqrtThree`,
     `table_row3_goldenRatio`, `table_row4_sqrtSix`, `table_row5_sqrtSeven`).

## Main declarations

- `Papers.arxiv_2601_07862.periodUnit_eq_cfDenZ`
- `Papers.arxiv_2601_07862.periodUnit_is_fundamental_of_multiplierSubring`
- `Papers.arxiv_2601_07862.periodUnit_mul_period_eq_pow`
- `Papers.arxiv_2601_07862.periodUnit_eq_pow_of_isPrimitivePeriod`
- `Papers.arxiv_2601_07862.cfErr_add_period`
- `Papers.arxiv_2601_07862.hasSum_weighted_cfErr_rpow_eq_periodUnit`
- `Papers.arxiv_2601_07862.hasSum_weighted_cfErr_rpow_eq_periodUnit_Icc`
- `Papers.arxiv_2601_07862.hasSum_weighted_cfErr_rpow_eq_periodUnit_pow`
- `Papers.arxiv_2601_07862.table_row1_silverRatio`,
  `Papers.arxiv_2601_07862.table_row2_sqrtThree`,
  `Papers.arxiv_2601_07862.table_row3_goldenRatio`,
  `Papers.arxiv_2601_07862.table_row4_sqrtSix`,
  `Papers.arxiv_2601_07862.table_row5_sqrtSeven`

## Source correspondence

All references are to `FQtemplate25g.tex` (`arXiv:2601.07862v2`,
updated `2026-08-03`), Section 3 (`\label{s3}`, lines 780–884):
- `\label{th_unit}` (`lines 795–821`): `periodUnit_is_fundamental_of_multiplierSubring`,
  `periodUnit_mul_period_eq_pow`, `periodUnit_eq_pow_of_isPrimitivePeriod`.
- `lines 825–838`: `cfErr_add_period`, `hasSum_weighted_cfErr_rpow_eq_periodUnit`,
  `hasSum_weighted_cfErr_rpow_eq_periodUnit_Icc`, `hasSum_weighted_cfErr_rpow_eq_periodUnit_pow`.
- Table (`lines 846–883`): `table_row1_silverRatio`, `table_row2_sqrtThree`,
  `table_row3_goldenRatio`, `table_row4_sqrtSix`, `table_row5_sqrtSeven`.
-/

public section

namespace Papers.arxiv_2601_07862

open PaperLib
open scoped NumberField

/-! ### 1. Fundamental Unit of the Multiplier Order and Period Powers -/

section FundamentalUnit

/-- For `1 ≤ N`, `Real.periodUnit ξ N` agrees with the integer-indexed formula
`(cfDenZ ξ (N - 1) : ℝ) * ξ + (cfDenZ ξ (N - 2) : ℝ)`. -/
theorem periodUnit_eq_cfDenZ (ξ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Real.periodUnit ξ N =
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ) := by
  rw [Real.periodUnit_def]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN
  subst hm
  have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [h1, cfDenZ_natCast, Dynamics.convDenPred_succ, Nat.add_sub_cancel]
  cases m with
  | zero =>
    have h2 : ((0 + 1 : ℕ) : ℤ) - 2 = -1 := by omega
    rw [h2, cfDenZ_neg_one, Dynamics.convDenPred_zero]
    simp
  | succ k =>
    have h2 : ((k + 1 + 1 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [h2, cfDenZ_natCast, Dynamics.convDenPred_succ]
    push_cast; rfl

private lemma cfIter_add_mul_period {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N)
    (m i : ℕ) : Dynamics.cfIter ξ (m * N + i) = Dynamics.cfIter ξ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, hper.cfIter_add_period, ih]

private lemma isPurelyPeriodicWith_mul {ξ : ℝ} {N k : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N)
    (hk : 1 ≤ k) : Real.IsPurelyPeriodicWith ξ (k * N) := by
  refine ⟨hper.irrational, Nat.mul_pos hk hper.period_pos, fun n ↦ ?_⟩
  exact hper.add_mul k n

/-- Theorem `\label{th_unit}` (`FQtemplate25g.tex` lines 795–821, fundamental unit of the
corresponding real quadratic order): when `N` is the primitive pure period of `ξ`,
`Real.periodUnit ξ N` generates `(Real.multiplierSubring ξ)ˣ`, embeds into `(𝓞 K)ˣ`
(`K = ℚ(ξ)`) with norm `(-1) ^ N`, equals `k_{N-1} ξ + k_{N-2}`, and equals
`∏ i ∈ Finset.range N, Dynamics.cfIter ξ i`. -/
theorem periodUnit_is_fundamental_of_multiplierSubring {ξ : ℝ} {N : ℕ}
    (hprim : Real.IsPrimitivePeriod ξ N) :
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    1 < Real.periodUnit ξ N ∧
      Real.periodUnit ξ N =
        (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ) ∧
      Real.periodUnit ξ N = ∏ i ∈ Finset.range N, Dynamics.cfIter ξ i ∧
      IsUnit (⟨Real.periodUnit ξ N, Real.periodUnit_mem_multiplierSubring hprim.1⟩ :
        Real.multiplierSubring ξ) ∧
      (∀ v : (Real.multiplierSubring ξ)ˣ,
        ∃ t : ℤ, (v : ℝ) = Real.periodUnit ξ N ^ t ∨
          (v : ℝ) = -(Real.periodUnit ξ N ^ t)) ∧
      (∃ uO : (𝓞 K)ˣ,
        (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ N ∧
          Algebra.norm ℚ ((uO : 𝓞 K) : K) = (-1 : ℚ) ^ N) := by
  intro K
  have hqi : Real.IsQuadraticIrrational ξ :=
    Real.IsPurelyPeriodic.isQuadraticIrrational ⟨N, hprim.1⟩
  have hu_unit := Real.isUnit_periodUnit_multiplierSubring hprim.1
  let uM : (Real.multiplierSubring ξ)ˣ := hu_unit.unit
  let uO : (𝓞 K)ˣ := Real.multiplierUnitsToFieldUnits hqi uM
  refine ⟨Real.one_lt_periodUnit hprim.1, periodUnit_eq_cfDenZ ξ hprim.1.period_pos,
    Real.periodUnit_eq_prod_cfIter hprim.1, hu_unit,
    fun v ↦ Real.exists_zpow_eq_or_neg_periodUnit_of_isPrimitivePeriod hprim hqi v,
    uO, Real.coe_multiplierUnitsToFieldUnits hqi uM, ?_⟩
  exact Real.norm_periodUnit_eq_neg_one_pow hprim.1 hqi

/-- Multiplicativity of period units over repeated periods: for any pure period `N` and `1 ≤ k`,
`Real.periodUnit ξ (k * N) = Real.periodUnit ξ N ^ k`. -/
theorem periodUnit_mul_period_eq_pow {ξ : ℝ} {N k : ℕ}
    (hper : Real.IsPurelyPeriodicWith ξ N) (hk : 1 ≤ k) :
    Real.periodUnit ξ (k * N) = Real.periodUnit ξ N ^ k := by
  have hkper := isPurelyPeriodicWith_mul hper hk
  rw [Real.periodUnit_eq_prod_cfIter hkper, Real.periodUnit_eq_prod_cfIter hper]
  clear hkper hk
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact cfIter_add_mul_period hper m i

/-- Second part of Theorem `\label{th_unit}` (`FQtemplate25g.tex` lines 815–821): for any pure
period `M` of a purely periodic continued fraction `ξ` with primitive period `N`, `N ∣ M`,
`1 ≤ M / N`, `Real.periodUnit ξ M = Real.periodUnit ξ N ^ (M / N)`, `Real.periodUnit ξ M` equals
the `M`-fold product of complete quotients, and embeds in `(𝓞 ℚ(ξ))ˣ` with norm `(-1) ^ M`. -/
theorem periodUnit_eq_pow_of_isPrimitivePeriod {ξ : ℝ} {N M : ℕ}
    (hprim : Real.IsPrimitivePeriod ξ N) (hM : Real.IsPurelyPeriodicWith ξ M) :
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    N ∣ M ∧ 1 ≤ M / N ∧
      Real.periodUnit ξ M = Real.periodUnit ξ N ^ (M / N) ∧
      Real.periodUnit ξ M = ∏ i ∈ Finset.range M, Dynamics.cfIter ξ i ∧
      (∃ uO : (𝓞 K)ˣ,
        (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ M ∧
          Algebra.norm ℚ ((uO : 𝓞 K) : K) = (-1 : ℚ) ^ M) := by
  intro K
  obtain ⟨k, hk_eq⟩ := hprim.dvd_of_isPurelyPeriodicWith hM
  have hk_pos : 1 ≤ k := by
    have hMpos := hM.period_pos
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mul_zero] at hk_eq; omega
    · exact hk
  have hdiv : M / N = k := by
    rw [hk_eq, mul_comm, Nat.mul_div_cancel k hprim.1.period_pos]
  have hpow : Real.periodUnit ξ M = Real.periodUnit ξ N ^ (M / N) := by
    rw [hdiv, hk_eq, mul_comm]
    exact periodUnit_mul_period_eq_pow hprim.1 hk_pos
  have hqi : Real.IsQuadraticIrrational ξ :=
    Real.IsPurelyPeriodic.isQuadraticIrrational ⟨M, hM⟩
  let uM := (Real.isUnit_periodUnit_multiplierSubring hM).unit
  let uO : (𝓞 K)ˣ := Real.multiplierUnitsToFieldUnits hqi uM
  refine ⟨⟨k, hk_eq⟩, hdiv ▸ hk_pos, hpow, Real.periodUnit_eq_prod_cfIter hM, uO,
    Real.coe_multiplierUnitsToFieldUnits hqi uM, Real.norm_periodUnit_eq_neg_one_pow hM hqi⟩

end FundamentalUnit

/-! ### 2. Weighted Error-Sum Identities (`FQtemplate25g.tex` lines 823–839) -/

section WeightedErrorSums

private lemma cfDenZ_period_mul_sub {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N) :
    (cfNumZ ξ ((N : ℤ) - 1) : ℝ) * (cfDenZ ξ ((N : ℤ) - 2) : ℝ) -
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (cfNumZ ξ ((N : ℤ) - 2) : ℝ) = (-1 : ℝ) ^ N := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hper.period_pos
  subst hm
  have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  have h2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
  rw [h1, h2]
  have hdet : (cfNumZ ξ ((m : ℤ) - 1) : ℝ) * (cfDenZ ξ m : ℝ) -
      (cfDenZ ξ ((m : ℤ) - 1) : ℝ) * (cfNumZ ξ m : ℝ) = (-1 : ℝ) ^ m := by
    exact_mod_cast cfNumZ_mul_cfDenZ_pred_sub hper.irrational m
  rw [pow_succ]
  linear_combination -hdet

private lemma periodUnit_mul_self_cfNumZ {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N) :
    Real.periodUnit ξ N * ξ =
      (cfNumZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfNumZ ξ ((N : ℤ) - 2) : ℝ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hper.period_pos
  have hmob := hper.mobius_eq
  have hden_pos : 0 < ξ * (Dynamics.convDenPred ξ N : ℝ) +
      (Dynamics.convDenPred ξ (N - 1) : ℝ) := by
    have hu := Real.one_lt_periodUnit hper
    rw [Real.periodUnit_def] at hu
    linarith
  have hm_cross := congrArg
    (· * (ξ * (Dynamics.convDenPred ξ N : ℝ) + (Dynamics.convDenPred ξ (N - 1) : ℝ))) hmob
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hm_cross
  have h1 : ((N : ℤ) - 1) = (m : ℤ) := by omega
  have h2 : ((N : ℤ) - 2) = (m : ℤ) - 1 := by omega
  have hnum_m : (cfNumZ ξ ((N : ℤ) - 1) : ℝ) = (Dynamics.convNumPred ξ N : ℝ) := by
    rw [h1, cfNumZ_natCast, hm, Dynamics.convNumPred_succ]
  have hnum_p : (cfNumZ ξ ((N : ℤ) - 2) : ℝ) = (Dynamics.convNumPred ξ (N - 1) : ℝ) := by
    rw [h2]
    cases m with
    | zero =>
      have hN1 : N - 1 = 0 := by omega
      rw [hN1, Dynamics.convNumPred_zero]
      simp
    | succ k =>
      have hN1 : N - 1 = k + 1 := by omega
      rw [hN1, Dynamics.convNumPred_succ, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        cfNumZ_natCast]
  rw [Real.periodUnit_def, hnum_m, hnum_p]
  linear_combination hm_cross

/-- Period shift identity for continued-fraction approximation errors: for any purely `N`-periodic
`ξ` and `n ≥ -2`, `ε_{n+N} = ε_n * ((-1)^N / u)`. -/
theorem cfErr_add_period {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N) {n : ℤ}
    (hn : -2 ≤ n) :
    cfErr ξ (n + N) = cfErr ξ n * ((-1 : ℝ) ^ N / Real.periodUnit ξ N) := by
  have hu_pos : 0 < Real.periodUnit ξ N := zero_lt_one.trans (Real.one_lt_periodUnit hper)
  have hu_ne : Real.periodUnit ξ N ≠ 0 := hu_pos.ne'
  have hdet := cfDenZ_period_mul_sub hper
  have hm := periodUnit_mul_self_cfNumZ hper
  have hu_eq := periodUnit_eq_cfDenZ ξ hper.period_pos
  have hbase_neg2 : cfErr ξ (-2 + (N : ℤ)) =
      cfErr ξ (-2) * ((-1 : ℝ) ^ N / Real.periodUnit ξ N) := by
    have he2 : (-2 : ℤ) + (N : ℤ) = (N : ℤ) - 2 := by omega
    rw [he2, cfErr_neg_two, cfErr_def]
    have hmul_u : ((cfNumZ ξ ((N : ℤ) - 2) : ℝ) - ξ * (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) *
        Real.periodUnit ξ N = (-ξ) * (-1 : ℝ) ^ N := by
      have hexp : ((cfNumZ ξ ((N : ℤ) - 2) : ℝ) - ξ * (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) *
          Real.periodUnit ξ N =
          (cfNumZ ξ ((N : ℤ) - 2) : ℝ) * Real.periodUnit ξ N -
            (cfDenZ ξ ((N : ℤ) - 2) : ℝ) * (Real.periodUnit ξ N * ξ) := by ring
      rw [hexp, hm, hu_eq]
      linear_combination -ξ * hdet
    field_simp [hu_ne]
    linear_combination hmul_u
  have hbase_neg1 : cfErr ξ (-1 + (N : ℤ)) =
      cfErr ξ (-1) * ((-1 : ℝ) ^ N / Real.periodUnit ξ N) := by
    have he1 : (-1 : ℤ) + (N : ℤ) = (N : ℤ) - 1 := by omega
    rw [he1, cfErr_neg_one, cfErr_def, one_mul]
    have hmul_u : ((cfNumZ ξ ((N : ℤ) - 1) : ℝ) - ξ * (cfDenZ ξ ((N : ℤ) - 1) : ℝ)) *
        Real.periodUnit ξ N = (-1 : ℝ) ^ N := by
      have hexp : ((cfNumZ ξ ((N : ℤ) - 1) : ℝ) - ξ * (cfDenZ ξ ((N : ℤ) - 1) : ℝ)) *
          Real.periodUnit ξ N =
          (cfNumZ ξ ((N : ℤ) - 1) : ℝ) * Real.periodUnit ξ N -
            (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (Real.periodUnit ξ N * ξ) := by ring
      rw [hexp, hm, hu_eq]
      linear_combination hdet
    field_simp [hu_ne]
    exact hmul_u
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n + 2)
  have hn_eq : n = (k : ℤ) - 2 := by omega
  rw [hn_eq]
  clear hn_eq hk hn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa using hbase_neg2
    · simpa using hbase_neg1
    · have hk_nonneg : (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) - 2 := by omega
      have hkn_nonneg : (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) - 2 + (N : ℤ) := by omega
      have hrec1 := cfErr_recurrence hper.irrational hk_nonneg
      have hrec2 := cfErr_recurrence hper.irrational hkn_nonneg
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have ha_eq : cfCoeff ξ (((k + 2 : ℕ) : ℤ) - 2 + (N : ℤ)) =
          cfCoeff ξ (((k + 2 : ℕ) : ℤ) - 2) := by
        rw [show (((k + 2 : ℕ) : ℤ) - 2 + (N : ℤ)) = ((k + N : ℕ) : ℤ) by omega,
          show (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) by omega,
          cfCoeff_natCast, cfCoeff_natCast, hper.period_eq]
      rw [show (((k + 2 : ℕ) : ℤ) - 2 + (N : ℤ)) - 1 = (((k + 1 : ℕ) : ℤ) - 2) + (N : ℤ)
          by omega,
        show (((k + 2 : ℕ) : ℤ) - 2 + (N : ℤ)) - 2 = ((k : ℤ) - 2) + (N : ℤ) by omega] at hrec2
      rw [show (((k + 2 : ℕ) : ℤ) - 2) - 1 = ((k + 1 : ℕ) : ℤ) - 2 by omega,
        show (((k + 2 : ℕ) : ℤ) - 2) - 2 = (k : ℤ) - 2 by omega] at hrec1
      rw [hrec2, ha_eq, ih1, ih0, hrec1]
      ring

private lemma abs_cfErr_mul_period_add {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N)
    (m i : ℕ) :
    |cfErr ξ ((m * N + i : ℕ) - 1 : ℤ)| =
      |cfErr ξ ((i : ℤ) - 1)| * |Real.periodUnit ξ N|⁻¹ ^ m := by
  have hpow : cfErr ξ ((m * N + i : ℕ) - 1 : ℤ) =
      cfErr ξ ((i : ℤ) - 1) * ((-1 : ℝ) ^ N / Real.periodUnit ξ N) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hidx : (((m + 1) * N + i : ℕ) : ℤ) - 1 = ((m * N + i : ℕ) : ℤ) - 1 + (N : ℤ) := by
        push_cast; ring
      rw [hidx, cfErr_add_period hper (by omega), ih, pow_succ]
      ring
  have habs_rho : |(-1 : ℝ) ^ N / Real.periodUnit ξ N| = |Real.periodUnit ξ N|⁻¹ := by
    rw [abs_div, abs_neg_one_pow, one_div]
  rw [hpow, abs_mul, abs_pow, habs_rho]

/-- Section 3 closed-form weighted error-sum formula (`FQtemplate25g.tex` lines 834–838): for any
purely `N`-periodic continued fraction `ξ`, `u = Real.periodUnit ξ N`, and any `0 < s`,
`∑_{n=-1}^∞ a_{n+1} |h_n - ξ k_n|^s` equals
`(|u|^s / (|u|^s - 1)) ∑_{i=0}^{N-1} a_i |h_{i-1} - ξ k_{i-1}|^s`. -/
theorem hasSum_weighted_cfErr_rpow_eq_periodUnit {ξ : ℝ} {N : ℕ}
    (hper : Real.IsPurelyPeriodicWith ξ N) {s : ℝ} (hs : 0 < s) :
    let u : ℝ := Real.periodUnit ξ N
    HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s)
      ((|u| ^ s / (|u| ^ s - 1)) *
        ∑ i ∈ Finset.range N, (cfCoeff ξ i : ℝ) * |cfErr ξ ((i : ℤ) - 1)| ^ s) := by
  intro u
  have hN_pos : 0 < N := hper.period_pos
  have hu_gt : 1 < u := Real.one_lt_periodUnit hper
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt
  have habs_u_gt : 1 < |u| := by rwa [abs_of_pos hu_pos]
  have hr_nonneg : 0 ≤ |u|⁻¹ ^ s := by positivity
  have hr_lt : |u|⁻¹ ^ s < 1 := by
    have hinv_lt : |u|⁻¹ < 1 := inv_lt_one_of_one_lt₀ habs_u_gt
    exact Real.rpow_lt_one (inv_nonneg.mpr (abs_nonneg u)) hinv_lt hs
  have hus_gt : 1 < |u| ^ s := Real.one_lt_rpow habs_u_gt hs
  have hus_ne : |u| ^ s ≠ 0 := (zero_lt_one.trans hus_gt).ne'
  have hus_sub_ne : |u| ^ s - 1 ≠ 0 := sub_ne_zero.mpr hus_gt.ne'
  have hgeom_val : (1 - |u|⁻¹ ^ s)⁻¹ = |u| ^ s / (|u| ^ s - 1) := by
    rw [Real.inv_rpow (abs_nonneg u)]
    field_simp [hus_ne, hus_sub_ne]
  have hgeom : HasSum (fun m : ℕ ↦ (|u|⁻¹ ^ s) ^ m) (|u| ^ s / (|u| ^ s - 1)) := by
    simpa [hgeom_val] using hasSum_geometric_of_lt_one hr_nonneg hr_lt
  let c : Fin N → ℝ := fun i ↦ (cfCoeff ξ i : ℝ) * |cfErr ξ ((i : ℤ) - 1)| ^ s
  have hc_nonneg : ∀ i : Fin N, 0 ≤ c i := fun i ↦ by
    dsimp only [c]
    have ha : (0 : ℝ) ≤ (cfCoeff ξ i : ℝ) := by
      rw [cfCoeff_natCast]
      exact_mod_cast le_trans zero_le_one (hper.one_le_cfPartQuot i)
    positivity
  have hslice : ∀ i : Fin N,
      HasSum (fun m : ℕ ↦ c i * (|u|⁻¹ ^ s) ^ m) (c i * (|u| ^ s / (|u| ^ s - 1))) :=
    fun i ↦ hgeom.mul_left (c i)
  have hsumm_prod : Summable (fun p : Fin N × ℕ ↦ c p.1 * (|u|⁻¹ ^ s) ^ p.2) :=
    (summable_prod_of_nonneg fun p ↦
      mul_nonneg (hc_nonneg p.1) (pow_nonneg hr_nonneg p.2)).mpr
      ⟨fun i ↦ (hslice i).summable, (hasSum_fintype _).summable⟩
  have htsum_prod : (∑' p : Fin N × ℕ, c p.1 * (|u|⁻¹ ^ s) ^ p.2) =
      ∑ i : Fin N, c i * (|u| ^ s / (|u| ^ s - 1)) := by
    rw [hsumm_prod.tsum_prod' fun i ↦ (hslice i).summable, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ (hslice i).tsum_eq
  have hprod : HasSum (fun p : Fin N × ℕ ↦ c p.1 * (|u|⁻¹ ^ s) ^ p.2)
      (∑ i : Fin N, c i * (|u| ^ s / (|u| ^ s - 1))) :=
    htsum_prod ▸ hsumm_prod.hasSum
  let e : Fin N × ℕ ≃ ℕ :=
    { toFun := fun ⟨i, m⟩ ↦ m * N + i.1
      invFun := fun n ↦ (⟨n % N, Nat.mod_lt n hN_pos⟩, n / N)
      left_inv := fun ⟨⟨i, hi⟩, m⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hi, add_zero]
      right_inv := fun n ↦ by
        dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod] }
  have he_sum : HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s)
      (∑ i : Fin N, c i * (|u| ^ s / (|u| ^ s - 1))) := by
    refine (e.hasSum_iff (f := fun n : ℕ ↦
      (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s)).mp ?_
    refine hprod.congr_fun fun ⟨i, m⟩ ↦ ?_
    dsimp only [e, Function.comp_def, c]
    change (cfCoeff ξ (m * N + i.1 : ℕ) : ℝ) * |cfErr ξ ((m * N + i.1 : ℕ) - 1 : ℤ)| ^ s =
      (cfCoeff ξ i.1 : ℝ) * |cfErr ξ ((i.1 : ℤ) - 1)| ^ s * (|u|⁻¹ ^ s) ^ m
    have ha : cfCoeff ξ (m * N + i.1 : ℕ) = cfCoeff ξ i.1 := by
      rw [cfCoeff_natCast, cfCoeff_natCast, Nat.add_comm, hper.add_mul m i.1]
    have herr : |cfErr ξ ((m * N + i.1 : ℕ) - 1 : ℤ)| ^ s =
        |cfErr ξ ((i.1 : ℤ) - 1)| ^ s * (|u|⁻¹ ^ s) ^ m := by
      rw [abs_cfErr_mul_period_add hper m i.1,
        Real.mul_rpow (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) m),
        ← Real.rpow_natCast (|u|⁻¹) m, ← Real.rpow_natCast (|u|⁻¹ ^ s) m,
        ← Real.rpow_mul (inv_nonneg.mpr (abs_nonneg _)),
        ← Real.rpow_mul (inv_nonneg.mpr (abs_nonneg _)), mul_comm (m : ℝ) s]
    rw [ha, herr]
    ring
  have hrhs : (∑ i : Fin N, c i * (|u| ^ s / (|u| ^ s - 1))) =
      (|u| ^ s / (|u| ^ s - 1)) *
        ∑ i ∈ Finset.range N, (cfCoeff ξ i : ℝ) * |cfErr ξ ((i : ℤ) - 1)| ^ s := by
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ (cfCoeff ξ i : ℝ) * |cfErr ξ ((i : ℤ) - 1)| ^ s) N
  rwa [hrhs] at he_sum

/-- Non-primitive power variant of `hasSum_weighted_cfErr_rpow_eq_periodUnit`: when `ξ` is purely
`N₀`-periodic, `1 ≤ k`, and `0 < s`, `u₀ := Real.periodUnit ξ N₀` satisfies the same identity
with period `k * N₀` and factor `|u₀| ^ (k * s)`. -/
theorem hasSum_weighted_cfErr_rpow_eq_periodUnit_pow {ξ : ℝ} {N₀ k : ℕ}
    (hper : Real.IsPurelyPeriodicWith ξ N₀) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    let u₀ : ℝ := Real.periodUnit ξ N₀
    HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s)
      ((|u₀| ^ (k * s) / (|u₀| ^ (k * s) - 1)) *
        ∑ i ∈ Finset.range (k * N₀), (cfCoeff ξ i : ℝ) * |cfErr ξ ((i : ℤ) - 1)| ^ s) := by
  intro u₀
  have hmain := hasSum_weighted_cfErr_rpow_eq_periodUnit (isPurelyPeriodicWith_mul hper hk) hs
  have hpow : |Real.periodUnit ξ (k * N₀)| ^ s = |u₀| ^ ((k : ℝ) * s) := by
    rw [periodUnit_mul_period_eq_pow hper hk, abs_pow, ← Real.rpow_natCast (|u₀|) k,
      ← Real.rpow_mul (abs_nonneg u₀)]
  simpa [hpow] using hmain

/-- Exact `r = -1, …, N - 2` indexing of the Section 3 closed-form weighted error-sum formula
(`FQtemplate25g.tex` lines 834–838): for purely `N`-periodic `ξ`, `u = Real.periodUnit ξ N > 0`,
and `0 < s`,
`∑_{n=0}^∞ a_n |h_{n-1} - ξ k_{n-1}|^s = (u^s / (u^s - 1)) ∑_{r=-1}^{N-2} a_{r+1} |h_r - ξ k_r|^s`.
-/
theorem hasSum_weighted_cfErr_rpow_eq_periodUnit_Icc {ξ : ℝ} {N : ℕ}
    (hper : Real.IsPurelyPeriodicWith ξ N) {s : ℝ} (hs : 0 < s) :
    let u : ℝ := Real.periodUnit ξ N
    HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s)
      ((u ^ s / (u ^ s - 1)) *
        ∑ r ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) - 2),
          (cfCoeff ξ (r + 1) : ℝ) * |cfErr ξ r| ^ s) := by
  intro u
  have hu_pos : 0 < u := zero_lt_one.trans (Real.one_lt_periodUnit hper)
  have hmain := hasSum_weighted_cfErr_rpow_eq_periodUnit hper hs
  change HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s)
    ((|u| ^ s / (|u| ^ s - 1)) *
      ∑ i ∈ Finset.range N, (cfCoeff ξ i : ℝ) * |cfErr ξ ((i : ℤ) - 1)| ^ s) at hmain
  rw [abs_of_pos hu_pos] at hmain
  have hsum : (∑ i ∈ Finset.range N, (cfCoeff ξ i : ℝ) * |cfErr ξ ((i : ℤ) - 1)| ^ s) =
      ∑ r ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) - 2),
        (cfCoeff ξ (r + 1) : ℝ) * |cfErr ξ r| ^ s := by
    refine Finset.sum_nbij (fun i : ℕ ↦ (i : ℤ) - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      dsimp only at h
      omega
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_Icc] at hr
      refine ⟨(r + 1).toNat, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]
        omega
      · dsimp only
        rw [Int.toNat_of_nonneg (by omega)]
        ring
    · intro i _
      simp [sub_add_cancel]
  rwa [hsum] at hmain

end WeightedErrorSums

/-! ### 3. Five-Row Examples Table (`FQtemplate25g.tex` lines 846–883) -/

section ExamplesTable

private lemma cfIter_step_of_mul_eq_one {x y : ℝ} {a : ℤ}
    (ha : (a : ℝ) ≤ x) (ha1 : x < (a : ℝ) + 1) (hxy : (x - (a : ℝ)) * y = 1) :
    ⌊x⌋ = a ∧ (Int.fract x)⁻¹ = y := by
  have hfl : ⌊x⌋ = a := Int.floor_eq_iff.mpr ⟨ha, ha1⟩
  refine ⟨hfl, ?_⟩
  rw [Int.fract, hfl]
  exact inv_eq_of_mul_eq_one_right hxy

private lemma sqrt_nat_bounds {d a b : ℕ} (ha : a ^ 2 < d) (hb : d < b ^ 2) :
    (a : ℝ) < √(d : ℝ) ∧ √(d : ℝ) < (b : ℝ) := by
  have ha' : √((a : ℝ) ^ 2) < √(d : ℝ) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) (by exact_mod_cast ha)
  have hb' : √(d : ℝ) < √((b : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg d) (by exact_mod_cast hb)
  rw [Real.sqrt_sq (Nat.cast_nonneg a)] at ha'
  rw [Real.sqrt_sq (Nat.cast_nonneg b)] at hb'
  exact ⟨ha', hb'⟩

private lemma not_isSquare_of_irrational_sqrt {d : ℕ} (h : Irrational √(d : ℝ)) : ¬ IsSquare d :=
  _root_.irrational_sqrt_natCast_iff.mp h

private lemma isPrimitivePeriod_two_of_ne {ξ : ℝ} (hp2 : Real.IsPurelyPeriodicWith ξ 2)
    (hne : cfCoeff ξ 0 ≠ cfCoeff ξ 1) : Real.IsPrimitivePeriod ξ 2 := by
  refine ⟨hp2, fun M hM ↦ ?_⟩
  by_contra hlt
  have hM1 : M = 1 := by have := hM.period_pos; omega
  subst hM1
  have heq := hM.period_eq 0
  rw [← cfCoeff_natCast, ← cfCoeff_natCast] at heq
  rw [zero_add, show ((1 : ℕ) : ℤ) = 1 from rfl, show ((0 : ℕ) : ℤ) = 0 from rfl] at heq
  exact hne heq.symm

private lemma sqrtThree_half_isPurelyPeriodicWith_two :
    Real.IsPurelyPeriodicWith ((1 + √3) / 2) 2 ∧
      Real.IsPrimitivePeriod ((1 + √3) / 2) 2 ∧
      cfCoeff ((1 + √3) / 2) 0 = 1 ∧ cfCoeff ((1 + √3) / 2) 1 = 2 := by
  let ξ : ℝ := (1 + √3) / 2
  have hnsq3 : ¬ IsSquare (3 : ℕ) :=
    not_isSquare_of_irrational_sqrt (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3))
  have hirr : Irrational ξ := by
    have h := (Real.irrational_rat_add_rat_mul_sqrt_natCast_iff hnsq3
      (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ))).mpr (by norm_num)
    convert h using 1
    dsimp only [ξ]; push_cast; ring
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbd := sqrt_nat_bounds (d := 3) (a := 1) (b := 2) (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at hbd
  have hstep0 := cfIter_step_of_mul_eq_one (x := ξ) (y := 1 + √3) (a := 1)
    (by dsimp only [ξ]; push_cast; linarith) (by dsimp only [ξ]; push_cast; linarith)
    (by dsimp only [ξ]; push_cast; linear_combination (1 / 2 : ℝ) * hsq3)
  have hstep1 := cfIter_step_of_mul_eq_one (x := 1 + √3) (y := ξ) (a := 2)
    (by push_cast; linarith) (by push_cast; linarith)
    (by dsimp only [ξ]; push_cast; linear_combination (1 / 2 : ℝ) * hsq3)
  have hcf1 : Dynamics.cfIter ξ 1 = 1 + √3 := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero]; exact hstep0.2
  have hcf2 : Dynamics.cfIter ξ 2 = ξ := by
    rw [Dynamics.cfIter_succ, hcf1]; exact hstep1.2
  have hp2 : Real.IsPurelyPeriodicWith ξ 2 :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq hirr (by omega)).mpr hcf2
  have ha0 : cfCoeff ξ 0 = 1 := by rw [cfCoeff_zero]; exact hstep0.1
  have ha1 : cfCoeff ξ 1 = 2 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, cfCoeff_natCast, Dynamics.cfPartQuot_def, hcf1]
    exact hstep1.1
  exact ⟨hp2, isPrimitivePeriod_two_of_ne hp2 (by rw [ha0, ha1]; omega), ha0, ha1⟩

private lemma table_unit_and_norm {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N) :
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    ∃ uO : (𝓞 K)ˣ,
      (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ N ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = (-1 : ℚ) ^ N := by
  intro K
  have hqi : Real.IsQuadraticIrrational ξ :=
    Real.IsPurelyPeriodic.isQuadraticIrrational ⟨N, hper⟩
  let uM := (Real.isUnit_periodUnit_multiplierSubring hper).unit
  let uO : (𝓞 K)ˣ := Real.multiplierUnitsToFieldUnits hqi uM
  exact ⟨uO, Real.coe_multiplierUnitsToFieldUnits hqi uM,
    Real.norm_periodUnit_eq_neg_one_pow hper hqi⟩

/-- Row 1 of the Section 3 table (`FQtemplate25g.tex` lines 852–856):
`1 + √2 = [\overline{2}]`, `N = 1`, `u = 1 + √2`, `N(u) = -1`. -/
theorem table_row1_silverRatio :
    let ξ : ℝ := 1 + √2
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    Real.IsPurelyPeriodicWith ξ 1 ∧ Real.IsPrimitivePeriod ξ 1 ∧
      cfCoeff ξ 0 = 2 ∧ Real.periodUnit ξ 1 = 1 + √2 ∧
      ∃ uO : (𝓞 K)ˣ, (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ 1 ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = -1 := by
  intro ξ K
  have hp1 : Real.IsPurelyPeriodicWith ξ 1 := Real.one_add_sqrt_two_isPurelyPeriodicWith_one
  have hprim : Real.IsPrimitivePeriod ξ 1 := ⟨hp1, fun _ hM ↦ hM.period_pos⟩
  have hbd := sqrt_nat_bounds (d := 2) (a := 1) (b := 2) (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at hbd
  have ha0 : cfCoeff ξ 0 = 2 := by
    rw [cfCoeff_zero]
    exact Int.floor_eq_iff.mpr ⟨by dsimp only [ξ]; push_cast; linarith,
      by dsimp only [ξ]; push_cast; linarith⟩
  have hu : Real.periodUnit ξ 1 = 1 + √2 := by
    rw [Real.periodUnit_eq_prod_cfIter hp1, Finset.range_one, Finset.prod_singleton,
      Dynamics.cfIter_zero]
  obtain ⟨uO, huO, hnorm⟩ := table_unit_and_norm hp1
  exact ⟨hp1, hprim, ha0, hu, uO, huO, by simpa using hnorm⟩

/-- Row 2 of the Section 3 table (`FQtemplate25g.tex` lines 858–862):
`(1 + √3) / 2 = [\overline{1, 2}]`, `N = 2`, `u = 2 + √3`, `N(u) = 1`. -/
theorem table_row2_sqrtThree :
    let ξ : ℝ := (1 + √3) / 2
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    Real.IsPurelyPeriodicWith ξ 2 ∧ Real.IsPrimitivePeriod ξ 2 ∧
      cfCoeff ξ 0 = 1 ∧ cfCoeff ξ 1 = 2 ∧ Real.periodUnit ξ 2 = 2 + √3 ∧
      ∃ uO : (𝓞 K)ˣ, (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ 2 ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = 1 := by
  intro ξ K
  obtain ⟨hp2, hprim, ha0, ha1⟩ := sqrtThree_half_isPurelyPeriodicWith_two
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbd := sqrt_nat_bounds (d := 3) (a := 1) (b := 2) (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at hbd
  have hcf1 : Dynamics.cfIter ξ 1 = 1 + √3 := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero]
    exact (cfIter_step_of_mul_eq_one (x := ξ) (y := 1 + √3) (a := 1)
      (by dsimp only [ξ]; push_cast; linarith) (by dsimp only [ξ]; push_cast; linarith)
      (by dsimp only [ξ]; push_cast; linear_combination (1 / 2 : ℝ) * hsq3)).2
  have hu : Real.periodUnit ξ 2 = 2 + √3 := by
    rw [Real.periodUnit_eq_prod_cfIter hp2, Finset.prod_range_succ, Finset.range_one,
      Finset.prod_singleton, Dynamics.cfIter_zero, hcf1]
    linear_combination (1 / 2 : ℝ) * hsq3
  obtain ⟨uO, huO, hnorm⟩ := table_unit_and_norm hp2
  exact ⟨hp2, hprim, ha0, ha1, hu, uO, huO, by simpa using hnorm⟩

/-- Row 3 of the Section 3 table (`FQtemplate25g.tex` lines 864–868):
`(1 + √5) / 2 = [\overline{1}]`, `N = 1`, `u = (1 + √5) / 2`, `N(u) = -1`. -/
theorem table_row3_goldenRatio :
    let ξ : ℝ := (1 + √5) / 2
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    Real.IsPurelyPeriodicWith ξ 1 ∧ Real.IsPrimitivePeriod ξ 1 ∧
      cfCoeff ξ 0 = 1 ∧ Real.periodUnit ξ 1 = (1 + √5) / 2 ∧
      ∃ uO : (𝓞 K)ˣ, (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ 1 ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = -1 := by
  intro ξ K
  obtain ⟨hp1, hprim⟩ := Real.goldenRatio_isPurelyPeriodicWith_one
  have hbd := sqrt_nat_bounds (d := 5) (a := 2) (b := 3) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at hbd
  have ha0 : cfCoeff ξ 0 = 1 := by
    rw [cfCoeff_zero]
    exact Int.floor_eq_iff.mpr ⟨by dsimp only [ξ]; push_cast; linarith,
      by dsimp only [ξ]; push_cast; linarith⟩
  have hu : Real.periodUnit ξ 1 = (1 + √5) / 2 := by
    rw [Real.periodUnit_eq_prod_cfIter hp1, Finset.range_one, Finset.prod_singleton,
      Dynamics.cfIter_zero]
  obtain ⟨uO, huO, hnorm⟩ := table_unit_and_norm hp1
  exact ⟨hp1, hprim, ha0, hu, uO, huO, by simpa using hnorm⟩

/-- Row 4 of the Section 3 table (`FQtemplate25g.tex` lines 870–874):
`1 + √6 / 2 = [\overline{2, 4}]`, `N = 2`, `u = 5 + 2 √6`, `N(u) = 1`. -/
theorem table_row4_sqrtSix :
    let ξ : ℝ := 1 + √6 / 2
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    Real.IsPurelyPeriodicWith ξ 2 ∧ Real.IsPrimitivePeriod ξ 2 ∧
      cfCoeff ξ 0 = 2 ∧ cfCoeff ξ 1 = 4 ∧ Real.periodUnit ξ 2 = 5 + 2 * √6 ∧
      ∃ uO : (𝓞 K)ˣ, (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ 2 ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = 1 := by
  intro ξ K
  have hnsq6 : ¬ IsSquare (6 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases le_or_gt k 2 with hk2 | hk2
    · interval_cases k <;> omega
    · have h9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk2 hk2
      omega
  have hirr : Irrational ξ := by
    have h := (Real.irrational_rat_add_rat_mul_sqrt_natCast_iff hnsq6
      (a := (1 : ℚ)) (b := (1 / 2 : ℚ))).mpr (by norm_num)
    convert h using 1
    dsimp only [ξ]; push_cast; ring
  have hsq6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hbd := sqrt_nat_bounds (d := 6) (a := 2) (b := 3) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at hbd
  have hstep0 := cfIter_step_of_mul_eq_one (x := ξ) (y := 2 + √6) (a := 2)
    (by dsimp only [ξ]; push_cast; linarith) (by dsimp only [ξ]; push_cast; linarith)
    (by dsimp only [ξ]; push_cast; linear_combination (1 / 2 : ℝ) * hsq6)
  have hstep1 := cfIter_step_of_mul_eq_one (x := 2 + √6) (y := ξ) (a := 4)
    (by push_cast; linarith) (by push_cast; linarith)
    (by dsimp only [ξ]; push_cast; linear_combination (1 / 2 : ℝ) * hsq6)
  have hcf1 : Dynamics.cfIter ξ 1 = 2 + √6 := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero]; exact hstep0.2
  have hcf2 : Dynamics.cfIter ξ 2 = ξ := by
    rw [Dynamics.cfIter_succ, hcf1]; exact hstep1.2
  have hp2 : Real.IsPurelyPeriodicWith ξ 2 :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq hirr (by omega)).mpr hcf2
  have ha0 : cfCoeff ξ 0 = 2 := by rw [cfCoeff_zero]; exact hstep0.1
  have ha1 : cfCoeff ξ 1 = 4 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, cfCoeff_natCast, Dynamics.cfPartQuot_def, hcf1]
    exact hstep1.1
  have hu : Real.periodUnit ξ 2 = 5 + 2 * √6 := by
    rw [Real.periodUnit_eq_prod_cfIter hp2, Finset.prod_range_succ, Finset.range_one,
      Finset.prod_singleton, Dynamics.cfIter_zero, hcf1]
    dsimp only [ξ]
    linear_combination (1 / 2 : ℝ) * hsq6
  obtain ⟨uO, huO, hnorm⟩ := table_unit_and_norm hp2
  exact ⟨hp2, isPrimitivePeriod_two_of_ne hp2 (by rw [ha0, ha1]; omega),
    ha0, ha1, hu, uO, huO, by simpa using hnorm⟩

/-- Row 5 of the Section 3 table (`FQtemplate25g.tex` lines 876–880):
`(2 + √7) / 3 = [\overline{1, 1, 1, 4}]`, `N = 4`, `u = 8 + 3 √7`, `N(u) = 1`. -/
theorem table_row5_sqrtSeven :
    let ξ : ℝ := (2 + √7) / 3
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    Real.IsPurelyPeriodicWith ξ 4 ∧ Real.IsPrimitivePeriod ξ 4 ∧
      cfCoeff ξ 0 = 1 ∧ cfCoeff ξ 1 = 1 ∧ cfCoeff ξ 2 = 1 ∧ cfCoeff ξ 3 = 4 ∧
      Real.periodUnit ξ 4 = 8 + 3 * √7 ∧
      ∃ uO : (𝓞 K)ˣ, (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ 4 ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = 1 := by
  intro ξ K
  have hirr7 : Irrational √7 := by
    simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 7)
  have hnsq7 : ¬ IsSquare (7 : ℕ) :=
    not_isSquare_of_irrational_sqrt (by simpa using hirr7)
  have hirr : Irrational ξ := by
    have h := (Real.irrational_rat_add_rat_mul_sqrt_natCast_iff hnsq7
      (a := (2 / 3 : ℚ)) (b := (1 / 3 : ℚ))).mpr (by norm_num)
    convert h using 1
    dsimp only [ξ]; push_cast; ring
  have hsq7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hbd := sqrt_nat_bounds (d := 7) (a := 2) (b := 3) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at hbd
  have hstep0 := cfIter_step_of_mul_eq_one (x := ξ) (y := (1 + √7) / 2) (a := 1)
    (by dsimp only [ξ]; push_cast; linarith) (by dsimp only [ξ]; push_cast; linarith)
    (by dsimp only [ξ]; push_cast; linear_combination (1 / 6 : ℝ) * hsq7)
  have hstep1 := cfIter_step_of_mul_eq_one (x := (1 + √7) / 2) (y := (1 + √7) / 3) (a := 1)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linear_combination (1 / 6 : ℝ) * hsq7)
  have hstep2 := cfIter_step_of_mul_eq_one (x := (1 + √7) / 3) (y := 2 + √7) (a := 1)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linear_combination (1 / 3 : ℝ) * hsq7)
  have hstep3 := cfIter_step_of_mul_eq_one (x := 2 + √7) (y := ξ) (a := 4)
    (by push_cast; linarith) (by push_cast; linarith)
    (by dsimp only [ξ]; push_cast; linear_combination (1 / 3 : ℝ) * hsq7)
  have hcf1 : Dynamics.cfIter ξ 1 = (1 + √7) / 2 := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero]; exact hstep0.2
  have hcf2 : Dynamics.cfIter ξ 2 = (1 + √7) / 3 := by
    rw [Dynamics.cfIter_succ, hcf1]; exact hstep1.2
  have hcf3 : Dynamics.cfIter ξ 3 = 2 + √7 := by
    rw [Dynamics.cfIter_succ, hcf2]; exact hstep2.2
  have hcf4 : Dynamics.cfIter ξ 4 = ξ := by
    rw [Dynamics.cfIter_succ, hcf3]; exact hstep3.2
  have hp4 : Real.IsPurelyPeriodicWith ξ 4 :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq hirr (by omega)).mpr hcf4
  have ha0 : cfCoeff ξ 0 = 1 := by rw [cfCoeff_zero]; exact hstep0.1
  have ha1 : cfCoeff ξ 1 = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, cfCoeff_natCast, Dynamics.cfPartQuot_def, hcf1]
    exact hstep1.1
  have ha2 : cfCoeff ξ 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, cfCoeff_natCast, Dynamics.cfPartQuot_def, hcf2]
    exact hstep2.1
  have ha3 : cfCoeff ξ 3 = 4 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, cfCoeff_natCast, Dynamics.cfPartQuot_def, hcf3]
    exact hstep3.1
  have hprim : Real.IsPrimitivePeriod ξ 4 := by
    refine ⟨hp4, fun M hM ↦ ?_⟩
    by_contra hlt
    have hMpos := hM.period_pos
    interval_cases M
    · have heq := hM.period_eq 2
      rw [← cfCoeff_natCast, ← cfCoeff_natCast, show ((3 : ℕ) : ℤ) = 3 by rfl,
        show ((2 : ℕ) : ℤ) = 2 by rfl, ha3, ha2] at heq
      omega
    · have heq := hM.period_eq 1
      rw [← cfCoeff_natCast, ← cfCoeff_natCast, show ((3 : ℕ) : ℤ) = 3 by rfl,
        show ((1 : ℕ) : ℤ) = 1 by rfl, ha3, ha1] at heq
      omega
    · have heq := hM.period_eq 0
      rw [← cfCoeff_natCast, ← cfCoeff_natCast, show ((3 : ℕ) : ℤ) = 3 by rfl,
        show ((0 : ℕ) : ℤ) = 0 by rfl, ha3, ha0] at heq
      omega
  have hu : Real.periodUnit ξ 4 = 8 + 3 * √7 := by
    rw [Real.periodUnit_eq_prod_cfIter hp4, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton, Dynamics.cfIter_zero,
      hcf1, hcf2, hcf3]
    dsimp only [ξ]
    have hpow4 : (1 + √7) ^ 2 = 8 + 2 * √7 := by linear_combination hsq7
    have hpow5 : (2 + √7) ^ 2 = 11 + 4 * √7 := by linear_combination hsq7
    calc ((2 + √7) / 3) * ((1 + √7) / 2) * ((1 + √7) / 3) * (2 + √7)
        = (((1 + √7) ^ 2) * ((2 + √7) ^ 2)) / 18 := by ring
      _ = ((8 + 2 * √7) * (11 + 4 * √7)) / 18 := by rw [hpow4, hpow5]
      _ = 8 + 3 * √7 := by linear_combination (4 / 9 : ℝ) * hsq7
  obtain ⟨uO, huO, hnorm⟩ := table_unit_and_norm hp4
  refine ⟨hp4, hprim, ha0, ha1, ha2, ha3, hu, uO, huO, ?_⟩
  rw [hnorm]; norm_num

end ExamplesTable

end Papers.arxiv_2601_07862
