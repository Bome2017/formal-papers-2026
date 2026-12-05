module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio F. Alonso, Susana Montes, Susana
   Diaz-Vazquez, "On the formal definition of average function for interval data",
   arXiv:2610.30138 (v1), https://arxiv.org/abs/2610.30138v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30138.Preliminaries

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Interval Power Means

This module formalizes the interval power, interval root, and generalized interval power mean
operators and their order-theoretic averaging characterizations from Section 5.3 of Alonso, Montes,
and Diaz-Vazquez (`arXiv:2610.30138v1`) under standard Lean axioms.

## Main declarations

* **Interval powers and roots**:
  `intervalPow`, `isLeast_image_pow_fst_intervalPow`, `fst_intervalPow_eq_sInf`,
  `intervalPow_eq_sInf_max`, `coe_intervalPow_eq_image`, `coe_intervalPow_subset_prod`,
  `coe_intervalPow_eq_prod_of_nonneg`, `coe_intervalPow_eq_prod_of_nonpos`,
  `coe_intervalPow_one_eq_prod`, `intervalPow_neg_one_two_sq_strict_ssubset`, `intervalRoot`.
* **Generalized interval power mean and arithmetic mean**:
  `powerMean`, `arithmeticMean`, `powerMean_endpoints`, `realPowerMean_mem_powerMean`,
  `isSeparableWith_powerMean_of_odd`, `isIdempotent_powerMean_of_odd`,
  `isIntervalAverage_powerMean_of_odd`.
* **Even-exponent counterexamples and full order characterization**:
  `not_isIdempotent_powerMean_of_even`, `example7_powerMean_pair_reversal`,
  `not_isOrderIncreasing_latticeLe_powerMean_of_even`,
  `not_isOrderIncreasing_admissible_powerMean_of_even`,
  `isIntervalAverage_arithmeticMean_alphaBetaLe`, `powerMean_characterization`.
* **Non-negative intervals and generated-order sharpness**:
  `posPowerMean`, `posPowerMean_endpoints`, `isSeparable_posPowerMean`,
  `isIntervalAverage_posPowerMean`, `not_isOrderIncreasing_posPowerMean_alphaBetaLe`,
  `not_isOrderIncreasing_powerMean_alphaBetaLe`, `not_isIntervalAverage_powerMean_xuYagerLe`.

## Source correspondence

From `251209_main_AveragesID.tex` (`arXiv:2610.30138v1`,
Section 5.3, lines 1045–1350):

* Definition 24 (`\label{def:secondpower}`, line 1049) -> `intervalPow`, `Odd.intervalPow_eq`.
* Proposition 9 (`\label{prop:power}`, line 1065) -> `isLeast_image_pow_fst_intervalPow`,
  `fst_intervalPow_eq_sInf`, `intervalPow_eq_sInf_max`.
* Remark 3 (lines 1086–1095) -> `coe_intervalPow_eq_image`, `coe_intervalPow_subset_prod`,
  `coe_intervalPow_eq_prod_of_nonneg`, `coe_intervalPow_eq_prod_of_nonpos`,
  `coe_intervalPow_one_eq_prod`, `intervalPow_neg_one_two_sq_strict_ssubset`.
* Definition 25 (lines 1103–1107) -> `intervalRoot`.
* Definition 26 (lines 1112–1115) & line 1318 -> `powerMean`, `arithmeticMean`.
* Corollary 10 (`\label{cor:mPM}`, line 1119) -> `powerMean_endpoints`.
* Corollary 11 (lines 1136–1148) -> `fst_powerMean_of_odd`, `snd_powerMean_of_odd`,
  `isSeparableWith_powerMean_of_odd`, `realPowerMean_mem_powerMean`.
* Corollary 12 (`\label{cor:mPMidempotent}`, line 1153) -> `isIdempotent_powerMean_of_odd`.
* Proposition 13 (`\label{prop:su2}`, line 1162) -> `isIntervalAverage_powerMean_of_odd`.
* Example 6 (line 1176) & Example 7 (`\label{exem:su3}`, lines 1183–1188) ->
  `not_isIdempotent_powerMean_of_even`, `example7_powerMean_pair_reversal`,
  `not_isOrderIncreasing_latticeLe_powerMean_of_even`,
  `not_isOrderIncreasing_admissible_powerMean_of_even`.
* Proposition 14 (lines 1190–1250) -> `isIntervalAverage_arithmeticMean_alphaBetaLe`,
  `powerMean_characterization`.
* Example 8 (lines 1252–1316) -> `not_isOrderIncreasing_posPowerMean_alphaBetaLe`,
  `not_isOrderIncreasing_powerMean_alphaBetaLe`, `not_isIntervalAverage_powerMean_xuYagerLe`.
* Proposition 15 (`\label{prop:mPMseparable}`, line 1323) & Proposition 16 (line 1333) ->
  `posPowerMean`, `posPowerMean_endpoints`, `isSeparable_posPowerMean`,
  `isIntervalAverage_posPowerMean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30138

/-! ### Interval $m$-th power and image/product characterizations -/

private lemma even_pow_anti_nonpos {m : ℕ} (hm : Even m) {x y : ℝ} (hx : x ≤ y) (hy : y ≤ 0) :
    y ^ m ≤ x ^ m := by
  have habs : |y| ≤ |x| := by rw [abs_of_nonpos (hx.trans hy), abs_of_nonpos hy]; linarith
  have h1 : |y| ^ m ≤ |x| ^ m := pow_le_pow_left₀ (abs_nonneg y) habs m
  rwa [hm.pow_abs, hm.pow_abs] at h1

/-- The $m$-th power of a compact real interval $a = [\underline{a}, \overline{a}]$, equal to
$[0, \max\{\underline{a}^m, \overline{a}^m\}]$ when $0 \in a$ and $m$ is even, and
$[\min\{\underline{a}^m, \overline{a}^m\}, \max\{\underline{a}^m, \overline{a}^m\}]$ otherwise. -/
noncomputable def intervalPow (m : ℕ) (a : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  have := Classical.propDecidable ((0 : ℝ) ∈ a ∧ Even m)
  if h : (0 : ℝ) ∈ a ∧ Even m then
    ⟨(0, max (a.fst ^ m) (a.snd ^ m)), le_max_of_le_left (h.2.pow_nonneg a.fst)⟩
  else
    ⟨(min (a.fst ^ m) (a.snd ^ m), max (a.fst ^ m) (a.snd ^ m)), min_le_max⟩

/-- Definitional expansion of `intervalPow`. -/
theorem intervalPow_def (m : ℕ) (a : NonemptyInterval ℝ) :
    intervalPow m a =
      have := Classical.propDecidable ((0 : ℝ) ∈ a ∧ Even m)
      if h : (0 : ℝ) ∈ a ∧ Even m then
        ⟨(0, max (a.fst ^ m) (a.snd ^ m)), le_max_of_le_left (h.2.pow_nonneg a.fst)⟩
      else
        ⟨(min (a.fst ^ m) (a.snd ^ m), max (a.fst ^ m) (a.snd ^ m)), min_le_max⟩ := rfl

/-- Upper endpoint of `intervalPow m a`. -/
@[simp, grind =] theorem snd_intervalPow (m : ℕ) (a : NonemptyInterval ℝ) :
    (intervalPow m a).snd = max (a.fst ^ m) (a.snd ^ m) := by
  rw [intervalPow_def]; split_ifs <;> rfl

/-- Lower endpoint of `intervalPow m a` when `0 ∈ a` and `m` is even. -/
theorem fst_intervalPow_of_zero_mem_even {m : ℕ} {a : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∈ a) (hm : Even m) : (intervalPow m a).fst = 0 := by
  rw [intervalPow_def]; split_ifs with h
  · rfl
  · exact absurd ⟨h0, hm⟩ h

/-- Lower endpoint of `intervalPow m a` when `¬ ((0 : ℝ) ∈ a ∧ Even m)`. -/
theorem fst_intervalPow_of_not {m : ℕ} {a : NonemptyInterval ℝ}
    (h : ¬ ((0 : ℝ) ∈ a ∧ Even m)) :
    (intervalPow m a).fst = min (a.fst ^ m) (a.snd ^ m) := by
  rw [intervalPow_def]; split_ifs; rfl

/-- For odd exponents `m`, `intervalPow m a` has endpoints `[a.fst ^ m, a.snd ^ m]`. -/
theorem Odd.intervalPow_eq {m : ℕ} (hm : Odd m) (a : NonemptyInterval ℝ) :
    intervalPow m a =
      ⟨(a.fst ^ m, a.snd ^ m), hm.strictMono_pow.monotone a.fst_le_snd⟩ := by
  have hnot : ¬ ((0 : ℝ) ∈ a ∧ Even m) := fun ⟨_, he⟩ ↦ (Nat.not_even_iff_odd.mpr hm) he
  have hle : a.fst ^ m ≤ a.snd ^ m := hm.strictMono_pow.monotone a.fst_le_snd
  ext
  · rw [fst_intervalPow_of_not hnot]; exact min_eq_left hle
  · rw [snd_intervalPow]; exact max_eq_right hle

/-- For `1 ≤ m` and intervals with non-negative lower endpoint,
`intervalPow m a = [a.fst ^ m, a.snd ^ m]`. -/
theorem intervalPow_of_fst_nonneg {m : ℕ} (hm : 1 ≤ m) {a : NonemptyInterval ℝ} (ha : 0 ≤ a.fst) :
    intervalPow m a =
      ⟨(a.fst ^ m, a.snd ^ m), pow_le_pow_left₀ ha a.fst_le_snd m⟩ := by
  have hle : a.fst ^ m ≤ a.snd ^ m := pow_le_pow_left₀ ha a.fst_le_snd m
  ext
  · rw [intervalPow_def]; split_ifs with h
    · have ha0 : a.fst = 0 := le_antisymm h.1.1 ha
      have hm0 : m ≠ 0 := by omega
      change (0 : ℝ) = a.fst ^ m
      rw [ha0, zero_pow hm0]
    · exact min_eq_left hle
  · rw [snd_intervalPow]; exact max_eq_right hle

/-- For even exponents `m`, the lower endpoint of `intervalPow m a` is non-negative. -/
theorem Even.fst_intervalPow_nonneg {m : ℕ} (hm : Even m) (a : NonemptyInterval ℝ) :
    0 ≤ (intervalPow m a).fst := by
  rw [intervalPow_def]; split_ifs
  · exact le_rfl
  · exact le_min (hm.pow_nonneg a.fst) (hm.pow_nonneg a.snd)

/-- The first interval power `intervalPow 1 a` equals `a`. -/
@[simp, grind =] theorem intervalPow_one (a : NonemptyInterval ℝ) : intervalPow 1 a = a := by
  rw [Odd.intervalPow_eq odd_one a]; ext <;> simp

/-- For `1 ≤ m`, `(intervalPow m a).fst` is the minimum element of `{x ^ m | x ∈ a}`. -/
theorem isLeast_image_pow_fst_intervalPow {m : ℕ} (hm : 1 ≤ m) (a : NonemptyInterval ℝ) :
    IsLeast ((fun x : ℝ ↦ x ^ m) '' (a : Set ℝ)) (intervalPow m a).fst := by
  have hm0 : m ≠ 0 := by omega
  have ha_fst : a.fst ∈ (a : Set ℝ) := Set.left_mem_Icc.mpr a.fst_le_snd
  have ha_snd : a.snd ∈ (a : Set ℝ) := Set.right_mem_Icc.mpr a.fst_le_snd
  rcases Nat.even_or_odd m with heven | hodd
  · by_cases h0 : (0 : ℝ) ∈ a
    · rw [fst_intervalPow_of_zero_mem_even h0 heven]
      refine ⟨⟨0, h0, zero_pow hm0⟩, ?_⟩
      rintro _ ⟨x, -, rfl⟩; exact heven.pow_nonneg x
    · have hnot : ¬ ((0 : ℝ) ∈ a ∧ Even m) := fun ⟨h0', _⟩ ↦ h0 h0'
      rw [fst_intervalPow_of_not hnot]
      have h0' : ¬ (a.fst ≤ 0 ∧ 0 ≤ a.snd) := h0
      rcases le_or_gt a.fst 0 with hfst | hfst
      · have hsnd : a.snd < 0 := lt_of_not_ge fun hs ↦ h0' ⟨hfst, hs⟩
        have hle : a.snd ^ m ≤ a.fst ^ m := even_pow_anti_nonpos heven a.fst_le_snd hsnd.le
        rw [min_eq_right hle]
        refine ⟨⟨a.snd, ha_snd, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact even_pow_anti_nonpos heven hx.2 hsnd.le
      · have hle : a.fst ^ m ≤ a.snd ^ m := pow_le_pow_left₀ hfst.le a.fst_le_snd m
        rw [min_eq_left hle]
        refine ⟨⟨a.fst, ha_fst, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact pow_le_pow_left₀ hfst.le hx.1 m
  · have heq := Odd.intervalPow_eq hodd a
    have hfst_eq : (intervalPow m a).fst = a.fst ^ m := by rw [heq]
    rw [hfst_eq]
    refine ⟨⟨a.fst, ha_fst, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hodd.strictMono_pow.monotone hx.1

private lemma isGreatest_image_pow_snd_intervalPow (m : ℕ) (a : NonemptyInterval ℝ) :
    IsGreatest ((fun x : ℝ ↦ x ^ m) '' (a : Set ℝ)) (intervalPow m a).snd := by
  rw [snd_intervalPow]
  have ha_fst : a.fst ∈ (a : Set ℝ) := Set.left_mem_Icc.mpr a.fst_le_snd
  have ha_snd : a.snd ∈ (a : Set ℝ) := Set.right_mem_Icc.mpr a.fst_le_snd
  have hmem : max (a.fst ^ m) (a.snd ^ m) ∈ (fun x : ℝ ↦ x ^ m) '' (a : Set ℝ) := by
    rcases max_cases (a.fst ^ m) (a.snd ^ m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact ⟨a.fst, ha_fst, rfl⟩
    · exact ⟨a.snd, ha_snd, rfl⟩
  refine ⟨hmem, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases Nat.even_or_odd m with heven | hodd
  · rcases le_total x 0 with hx0 | hx0
    · exact (even_pow_anti_nonpos heven hx.1 hx0).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ hx0 hx.2 m).trans (le_max_right _ _)
  · exact (hodd.strictMono_pow.monotone hx.2).trans (le_max_right _ _)

/-- For `1 ≤ m`, the lower endpoint of `intervalPow m a` equals the infimum `sInf` of
`{x ^ m | x ∈ a}`. -/
theorem fst_intervalPow_eq_sInf {m : ℕ} (hm : 1 ≤ m) (a : NonemptyInterval ℝ) :
    (intervalPow m a).fst = sInf ((fun x : ℝ ↦ x ^ m) '' (a : Set ℝ)) :=
  (isLeast_image_pow_fst_intervalPow hm a).csInf_eq.symm

/-- Endpoint characterization of `intervalPow m a` as
`[\min_{x ∈ a} x ^ m, \max\{\underline{a}^m, \overline{a}^m\}]` for `1 ≤ m`. -/
theorem intervalPow_eq_sInf_max {m : ℕ} (hm : 1 ≤ m) (a : NonemptyInterval ℝ) :
    intervalPow m a =
      ⟨(sInf ((fun x : ℝ ↦ x ^ m) '' (a : Set ℝ)), max (a.fst ^ m) (a.snd ^ m)), by
        rw [← fst_intervalPow_eq_sInf hm a, ← snd_intervalPow m a]
        exact (intervalPow m a).fst_le_snd⟩ := by
  ext
  · exact fst_intervalPow_eq_sInf hm a
  · exact snd_intervalPow m a

/-- For `1 ≤ m`, the underlying set of `intervalPow m a` equals the pointwise power image
`{x ^ m | x ∈ a}`. -/
theorem coe_intervalPow_eq_image {m : ℕ} (hm : 1 ≤ m) (a : NonemptyInterval ℝ) :
    ((intervalPow m a : NonemptyInterval ℝ) : Set ℝ) = (fun x : ℝ ↦ x ^ m) '' (a : Set ℝ) := by
  have hleast := isLeast_image_pow_fst_intervalPow hm a
  have hgreat := isGreatest_image_pow_snd_intervalPow m a
  apply Set.Subset.antisymm
  · have hconn : IsPreconnected ((fun x : ℝ ↦ x ^ m) '' (a : Set ℝ)) :=
      ((isConnected_Icc a.fst_le_snd).isPreconnected).image _ (continuous_pow m).continuousOn
    exact hconn.Icc_subset hleast.1 hgreat.1
  · intro y hy
    exact ⟨hleast.2 hy, hgreat.2 hy⟩

/-- Every element of `intervalPow m a` (`1 ≤ m`) is an $m$-fold product of elements of `a`. -/
theorem coe_intervalPow_subset_prod {m : ℕ} (hm : 1 ≤ m) (a : NonemptyInterval ℝ) :
    ((intervalPow m a : NonemptyInterval ℝ) : Set ℝ) ⊆
      {y : ℝ | ∃ x : Fin m → ℝ, (∀ i, x i ∈ a) ∧ y = ∏ i, x i} := by
  rw [coe_intervalPow_eq_image hm a]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨fun _ ↦ t, fun _ ↦ ht, by simp⟩

private lemma prod_le_prod_fin {k : ℕ} {u v : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) : (∏ i, u i) ≤ ∏ i, v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (huv 0) (ih (fun j ↦ hu j.succ) (fun j ↦ huv j.succ))
      (Finset.prod_nonneg fun j _ ↦ hu j.succ) ((hu 0).trans (huv 0))

/-- For non-negative intervals (`0 ≤ a.fst`) and `1 ≤ m`, `intervalPow m a` equals the $m$-fold
elementwise product set `{∏ i, x i | ∀ i, x i ∈ a}`. -/
theorem coe_intervalPow_eq_prod_of_nonneg {m : ℕ} (hm : 1 ≤ m) {a : NonemptyInterval ℝ}
    (ha : 0 ≤ a.fst) :
    ((intervalPow m a : NonemptyInterval ℝ) : Set ℝ) =
      {y : ℝ | ∃ x : Fin m → ℝ, (∀ i, x i ∈ a) ∧ y = ∏ i, x i} := by
  apply Set.Subset.antisymm (coe_intervalPow_subset_prod hm a)
  rintro y ⟨x, hx, rfl⟩
  rw [intervalPow_of_fst_nonneg hm ha]
  change a.fst ^ m ≤ ∏ i : Fin m, x i ∧ (∏ i : Fin m, x i) ≤ a.snd ^ m
  have h1 : a.fst ^ m ≤ ∏ i : Fin m, x i := by
    simpa using prod_le_prod_fin (fun _ ↦ ha) (fun i ↦ (hx i).1)
  have h2 : (∏ i : Fin m, x i) ≤ a.snd ^ m := by
    simpa using prod_le_prod_fin (fun i ↦ ha.trans (hx i).1) (fun i ↦ (hx i).2)
  exact ⟨h1, h2⟩

/-- For non-positive intervals (`a.snd ≤ 0`) and `1 ≤ m`, `intervalPow m a` equals the $m$-fold
elementwise product set `{∏ i, x i | ∀ i, x i ∈ a}`. -/
theorem coe_intervalPow_eq_prod_of_nonpos {m : ℕ} (hm : 1 ≤ m) {a : NonemptyInterval ℝ}
    (ha : a.snd ≤ 0) :
    ((intervalPow m a : NonemptyInterval ℝ) : Set ℝ) =
      {y : ℝ | ∃ x : Fin m → ℝ, (∀ i, x i ∈ a) ∧ y = ∏ i, x i} := by
  apply Set.Subset.antisymm (coe_intervalPow_subset_prod hm a)
  rintro y ⟨x, hx, rfl⟩
  let b : NonemptyInterval ℝ := -a
  have hb : 0 ≤ b.fst := by change 0 ≤ -a.snd; linarith
  have hprod_neg : (∏ i : Fin m, (-x i)) ∈ intervalPow m b := by
    have hmem : (∏ i : Fin m, (-x i)) ∈
        {z : ℝ | ∃ u : Fin m → ℝ, (∀ i, u i ∈ b) ∧ z = ∏ i, u i} :=
      ⟨fun i ↦ -x i, fun i ↦ ⟨by change -a.snd ≤ -x i; linarith [(hx i).2],
        by change -x i ≤ -a.fst; linarith [(hx i).1]⟩, rfl⟩
    rwa [← coe_intervalPow_eq_prod_of_nonneg hm hb] at hmem
  rw [intervalPow_of_fst_nonneg hm hb] at hprod_neg
  change (-a.snd) ^ m ≤ ∏ i : Fin m, (-x i) ∧ (∏ i : Fin m, (-x i)) ≤ (-a.fst) ^ m at hprod_neg
  have hsign : (∏ i : Fin m, (-x i)) = (-1 : ℝ) ^ m * ∏ i : Fin m, x i := by
    have hfun : (fun i : Fin m ↦ -x i) = fun i : Fin m ↦ (-1 : ℝ) * x i := by ext i; ring
    rw [hfun, Finset.prod_mul_distrib]; simp
  rw [hsign] at hprod_neg
  rcases Nat.even_or_odd m with heven | hodd
  · rw [heven.neg_one_pow, one_mul, heven.neg_pow, heven.neg_pow] at hprod_neg
    have hmin : (intervalPow m a).fst ≤ a.snd ^ m := by
      by_cases h0 : (0 : ℝ) ∈ a
      · rw [fst_intervalPow_of_zero_mem_even h0 heven]; exact heven.pow_nonneg a.snd
      · rw [fst_intervalPow_of_not fun ⟨h0', _⟩ ↦ h0 h0']; exact min_le_right _ _
    have hmax : a.fst ^ m ≤ (intervalPow m a).snd := by
      rw [snd_intervalPow]; exact le_max_left _ _
    exact ⟨hmin.trans hprod_neg.1, hprod_neg.2.trans hmax⟩
  · rw [hodd.neg_one_pow, hodd.neg_pow, hodd.neg_pow] at hprod_neg
    rw [Odd.intervalPow_eq hodd a]
    exact ⟨by linarith [hprod_neg.2], by linarith [hprod_neg.1]⟩

/-- For `m = 1`, `intervalPow 1 a` equals the 1-fold product set `{∏ i : Fin 1, x i | x 0 ∈ a}`. -/
theorem coe_intervalPow_one_eq_prod (a : NonemptyInterval ℝ) :
    ((intervalPow 1 a : NonemptyInterval ℝ) : Set ℝ) =
      {y : ℝ | ∃ x : Fin 1 → ℝ, (∀ i, x i ∈ a) ∧ y = ∏ i, x i} := by
  ext y
  rw [intervalPow_one]
  refine ⟨fun hy ↦ ⟨fun _ ↦ y, fun _ ↦ hy, by simp⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx 0

/-- Strict inclusion witness for mixed-sign intervals:
`[-1, 2]^2 = [0, 4] ⊂ [-2, 4] = {x_0 * x_1 | x_0, x_1 ∈ [-1, 2]}`. -/
theorem intervalPow_neg_one_two_sq_strict_ssubset :
    let a : NonemptyInterval ℝ := ⟨(-1, 2), by norm_num⟩
    intervalPow 2 a = ⟨(0, 4), by norm_num⟩ ∧
      {y : ℝ | ∃ x : Fin 2 → ℝ, (∀ i, x i ∈ a) ∧ y = ∏ i, x i} = Set.Icc (-2) 4 ∧
      ((intervalPow 2 a : NonemptyInterval ℝ) : Set ℝ) ⊂
        {y : ℝ | ∃ x : Fin 2 → ℝ, (∀ i, x i ∈ a) ∧ y = ∏ i, x i} := by
  intro a
  have hpow : intervalPow 2 a = ⟨(0, 4), by norm_num⟩ := by
    have h0 : (0 : ℝ) ∈ a := ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 2; norm_num⟩
    ext
    · exact fst_intervalPow_of_zero_mem_even h0 even_two
    · rw [snd_intervalPow]; change max ((-1 : ℝ) ^ 2) ((2 : ℝ) ^ 2) = 4; norm_num
  have hprod : {y : ℝ | ∃ x : Fin 2 → ℝ, (∀ i, x i ∈ a) ∧ y = ∏ i, x i} = Set.Icc (-2) 4 := by
    have hmul : a * a = ⟨(-2, 4), by norm_num⟩ := by
      ext
      · rw [NonemptyInterval.fst_mul_eq]; norm_num [a]
      · rw [NonemptyInterval.snd_mul_eq]; norm_num [a]
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [Fin.prod_univ_two]
      have hmem : x 0 * x 1 ∈ a * a := NonemptyInterval.mem_mul_of_mem (hx 0) (hx 1)
      rwa [hmul] at hmem
    · intro y hy
      have hmem : y ∈ ((a * a : NonemptyInterval ℝ) : Set ℝ) := by rw [hmul]; exact hy
      rw [NonemptyInterval.coe_mul] at hmem
      rcases hmem with ⟨u, hu, v, hv, rfl⟩
      refine ⟨![u, v], ?_, by simp [Fin.prod_univ_two]⟩
      intro i; fin_cases i <;> [exact hu; exact hv]
  refine ⟨hpow, hprod, ?_⟩
  rw [hpow, hprod]
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩, fun heq ↦ ?_⟩
  have hmem : (-1 : ℝ) ∈ Set.Icc (-2 : ℝ) 4 := by norm_num
  rw [← heq] at hmem
  change (0 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ 4 at hmem
  linarith [hmem.1]

/-! ### Interval $m$-th root and generalized power mean $m\mathrm{PM}$ -/

/-- The $m$-th root of a compact real interval $a = [\underline{a}, \overline{a}]$ (`1 ≤ m`),
requiring `0 ≤ a.fst` when `m` is even, defined by
`[\sqrt[m]{\underline{a}}, \sqrt[m]{\overline{a}}]`. -/
noncomputable def intervalRoot (m : ℕ) (hm : 1 ≤ m) (a : NonemptyInterval ℝ)
    (ha : Even m → 0 ≤ a.fst) : NonemptyInterval ℝ :=
  have := Classical.propDecidable (Even m)
  if he : Even m then
    ⟨(a.fst ^ (1 / (m : ℝ)), a.snd ^ (1 / (m : ℝ))),
      Real.rpow_le_rpow (ha he) a.fst_le_snd (one_div_nonneg.mpr (Nat.cast_nonneg m))⟩
  else
    ⟨(realNthRoot m a.fst, realNthRoot m a.snd), realNthRoot_mono hm a.fst_le_snd⟩

/-- Lower endpoint of `intervalRoot`. -/
@[simp, grind =] theorem fst_intervalRoot (m : ℕ) (hm : 1 ≤ m) (a : NonemptyInterval ℝ)
    (ha : Even m → 0 ≤ a.fst) :
    (intervalRoot m hm a ha).fst = realNthRoot m a.fst := by
  dsimp [intervalRoot]; split_ifs with he
  · exact (realNthRoot_of_nonneg m (ha he)).symm
  · rfl

/-- Upper endpoint of `intervalRoot`. -/
@[simp, grind =] theorem snd_intervalRoot (m : ℕ) (hm : 1 ≤ m) (a : NonemptyInterval ℝ)
    (ha : Even m → 0 ≤ a.fst) :
    (intervalRoot m hm a ha).snd = realNthRoot m a.snd := by
  dsimp [intervalRoot]; split_ifs with he
  · exact (realNthRoot_of_nonneg m ((ha he).trans a.fst_le_snd)).symm
  · rfl

/-- Endpoint characterization of `intervalRoot` via `realNthRoot`. -/
theorem intervalRoot_def (m : ℕ) (hm : 1 ≤ m) (a : NonemptyInterval ℝ)
    (ha : Even m → 0 ≤ a.fst) :
    intervalRoot m hm a ha =
      ⟨(realNthRoot m a.fst, realNthRoot m a.snd), realNthRoot_mono hm a.fst_le_snd⟩ := by
  ext <;> simp

private lemma fst_sum_intervals {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma snd_sum_intervals {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Generalized interval power mean of order `m` (`1 ≤ m`) on `n`-tuples (`n ≥ 1`):
`mPM(a_1, ..., a_n) = \sqrt[m]{(a_1^m + ... + a_n^m) / n}`. -/
noncomputable def powerMean (m : ℕ) (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  intervalRoot m hm (((n : ℝ)⁻¹) • ∑ i : Fin n, intervalPow m (a i)) (by
    intro he
    have hn : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
    rw [(interval_smul_endpoints_of_nonneg hn.le _).1, fst_sum_intervals]
    exact mul_nonneg hn.le (Finset.sum_nonneg fun i _ ↦ Even.fst_intervalPow_nonneg he (a i)))

/-- Definitional expansion of `powerMean`. -/
theorem powerMean_def (m : ℕ) (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    ∃ hrad : Even m → 0 ≤ (((n : ℝ)⁻¹) • ∑ i : Fin n, intervalPow m (a i)).fst,
      powerMean m hm a =
        intervalRoot m hm (((n : ℝ)⁻¹) • ∑ i : Fin n, intervalPow m (a i)) hrad :=
  ⟨_, rfl⟩

/-- Lower endpoint of `powerMean m hm a` in terms of `(intervalPow m (a i)).fst`. -/
@[simp, grind =] theorem fst_powerMean (m : ℕ) (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (powerMean m hm a).fst =
      realNthRoot m ((∑ i : Fin n, (intervalPow m (a i)).fst) / (n : ℝ)) := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rcases powerMean_def m hm a with ⟨_, heq⟩
  rw [heq, fst_intervalRoot, (interval_smul_endpoints_of_nonneg hn _).1,
    fst_sum_intervals, inv_mul_eq_div]

/-- Upper endpoint of `powerMean m hm a`. -/
@[simp, grind =] theorem snd_powerMean (m : ℕ) (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (powerMean m hm a).snd =
      realNthRoot m ((∑ i : Fin n, max ((a i).fst ^ m) ((a i).snd ^ m)) / (n : ℝ)) := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rcases powerMean_def m hm a with ⟨_, heq⟩
  rw [heq, snd_intervalRoot, (interval_smul_endpoints_of_nonneg hn _).2,
    snd_sum_intervals, inv_mul_eq_div]
  simp only [snd_intervalPow]

/-- Endpoint characterization of the generalized interval power mean `powerMean m hm a` via
infima of $m$-th powers on each input interval and maxima of endpoint $m$-th powers. -/
theorem powerMean_endpoints {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (powerMean m hm a).fst =
      realNthRoot m
        ((∑ i : Fin n, sInf ((fun x : ℝ ↦ x ^ m) '' (a i : Set ℝ))) / (n : ℝ)) ∧
    (powerMean m hm a).snd =
      realNthRoot m ((∑ i : Fin n, max ((a i).fst ^ m) ((a i).snd ^ m)) / (n : ℝ)) := by
  refine ⟨?_, snd_powerMean m hm a⟩
  rw [fst_powerMean]
  simp only [fst_intervalPow_eq_sInf hm]

/-- Interval arithmetic mean `1PM`, defined as the generalized interval power mean of order `1`. -/
noncomputable def arithmeticMean {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  powerMean 1 le_rfl a

/-- Definitional agreement between `arithmeticMean` and `powerMean 1 le_rfl`. -/
theorem arithmeticMean_def {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    arithmeticMean a = powerMean 1 le_rfl a := rfl

/-- `arithmeticMean` equals `powerMean 1 le_rfl`. -/
theorem arithmeticMean_eq_powerMean_one {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    arithmeticMean a = powerMean 1 le_rfl a := rfl

/-- Lower endpoint of `arithmeticMean a`. -/
@[simp, grind =] theorem fst_arithmeticMean {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (arithmeticMean a).fst = (∑ i : Fin n, (a i).fst) / (n : ℝ) := by
  rw [arithmeticMean_def, fst_powerMean, realNthRoot_one_left]
  simp only [intervalPow_one]

/-- Upper endpoint of `arithmeticMean a`. -/
@[simp, grind =] theorem snd_arithmeticMean {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (arithmeticMean a).snd = (∑ i : Fin n, (a i).snd) / (n : ℝ) := by
  rw [arithmeticMean_def, snd_powerMean, realNthRoot_one_left]
  have hmax : ∀ i : Fin n, max ((a i).fst ^ 1) ((a i).snd ^ 1) = (a i).snd := fun i ↦ by
    simp [max_eq_right (a i).fst_le_snd]
  simp only [hmax]

/-! ### Odd-exponent separability, epistemic enclosure, idempotency, and average properties -/

/-- Epistemic enclosure for `powerMean`: for every `1 ≤ m` and every tuple `x : Fin n → ℝ` with
`x i ∈ a i`, the numerical power mean `realPowerMean m x` belongs to `powerMean m hm a`. -/
theorem realPowerMean_mem_powerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ a i) :
    realPowerMean m x ∈ powerMean m hm a := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmem_pow : ∀ i, (intervalPow m (a i)).fst ≤ x i ^ m ∧
      x i ^ m ≤ max ((a i).fst ^ m) ((a i).snd ^ m) := fun i ↦ by
    have hi : x i ^ m ∈ ((intervalPow m (a i) : NonemptyInterval ℝ) : Set ℝ) := by
      rw [coe_intervalPow_eq_image hm (a i)]
      exact ⟨x i, hx i, rfl⟩
    exact ⟨hi.1, by simpa [snd_intervalPow] using hi.2⟩
  change (powerMean m hm a).fst ≤ realPowerMean m x ∧
    realPowerMean m x ≤ (powerMean m hm a).snd
  rw [fst_powerMean, snd_powerMean, realPowerMean_apply]
  exact ⟨realNthRoot_mono hm (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ (hmem_pow i).1) hn),
    realNthRoot_mono hm (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ (hmem_pow i).2) hn)⟩

/-- Lower endpoint of `powerMean` for odd exponents `m` equals `realPowerMean m` on lower
endpoints. -/
theorem fst_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (powerMean m hm1 a).fst = realPowerMean m (fun i ↦ (a i).fst) := by
  rw [fst_powerMean, realPowerMean_apply]
  have hpow : ∀ i : Fin n, (intervalPow m (a i)).fst = (a i).fst ^ m := fun i ↦ by
    rw [Odd.intervalPow_eq hm (a i)]
  simp only [hpow]

/-- Upper endpoint of `powerMean` for odd exponents `m` equals `realPowerMean m` on upper
endpoints. -/
theorem snd_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (powerMean m hm1 a).snd = realPowerMean m (fun i ↦ (a i).snd) := by
  rw [snd_powerMean, realPowerMean_apply]
  have hpow : ∀ i : Fin n, max ((a i).fst ^ m) ((a i).snd ^ m) = (a i).snd ^ m := fun i ↦
    max_eq_right (hm.strictMono_pow.monotone (a i).fst_le_snd)
  simp only [hpow]

/-- For odd exponents `m`, `powerMean m hm1` is separable with both component functions equal to
`realPowerMean m`. -/
theorem isSeparableWith_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsSeparableWith (powerMean m hm1 (n := n)) (realPowerMean m) (realPowerMean m) :=
  isSeparableWith_iff.mpr fun a ↦ ⟨fst_powerMean_of_odd hm hm1 a, snd_powerMean_of_odd hm hm1 a⟩

/-- For odd exponents `m`, `powerMean m hm1` is a separable interval operator. -/
theorem isSeparable_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsSeparable (powerMean m hm1 (n := n)) :=
  isSeparable_iff.mpr ⟨realPowerMean m, realPowerMean m, isSeparableWith_powerMean_of_odd hm hm1⟩

/-- For odd exponents `m`, `powerMean m hm1` is idempotent on `NonemptyInterval ℝ`. -/
theorem isIdempotent_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsIdempotent (powerMean m hm1 (n := n)) :=
  (isIdempotent_iff_components (isSeparableWith_powerMean_of_odd hm hm1)).mpr
    ⟨isIdempotent_realPowerMean_of_odd hm, isIdempotent_realPowerMean_of_odd hm⟩

/-- For odd exponents `m`, `powerMean m hm1` is a `latticeLe`-average, a `lex1Le`-average, and a
`lex2Le`-average. -/
theorem isIntervalAverage_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsIntervalAverage latticeLe (powerMean m hm1 (n := n)) ∧
      IsIntervalAverage lex1Le (powerMean m hm1 (n := n)) ∧
      IsIntervalAverage lex2Le (powerMean m hm1 (n := n)) := by
  have hsep := isSeparableWith_powerMean_of_odd hm hm1 (n := n)
  have hidem := isIdempotent_powerMean_of_odd hm hm1 (n := n)
  have hstrict := isStrictOrderIncreasing_realPowerMean_of_odd (n := n) hm
  have hinc := isOrderIncreasing_realPowerMean_of_odd (n := n) hm
  exact ⟨isIntervalAverage_iff.mpr ⟨hidem,
      (isOrderIncreasing_latticeLe_iff_components hsep).mpr ⟨hinc, hinc⟩⟩,
    isIntervalAverage_iff.mpr ⟨hidem, isOrderIncreasing_lex1Le_of_components hsep hstrict hinc⟩,
    isIntervalAverage_iff.mpr ⟨hidem, isOrderIncreasing_lex2Le_of_components hsep hstrict hinc⟩⟩

/-- For odd exponents `m`, `powerMean m hm1` is a `latticeLe`-average. -/
theorem isIntervalAverage_latticeLe_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m)
    {n : ℕ} [NeZero n] : IsIntervalAverage latticeLe (powerMean m hm1 (n := n)) :=
  (isIntervalAverage_powerMean_of_odd hm hm1).1

/-- For odd exponents `m`, `powerMean m hm1` is a `lex1Le`-average. -/
theorem isIntervalAverage_lex1Le_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m)
    {n : ℕ} [NeZero n] : IsIntervalAverage lex1Le (powerMean m hm1 (n := n)) :=
  (isIntervalAverage_powerMean_of_odd hm hm1).2.1

/-- For odd exponents `m`, `powerMean m hm1` is a `lex2Le`-average. -/
theorem isIntervalAverage_lex2Le_powerMean_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m)
    {n : ℕ} [NeZero n] : IsIntervalAverage lex2Le (powerMean m hm1 (n := n)) :=
  (isIntervalAverage_powerMean_of_odd hm hm1).2.2

/-! ### Even-exponent counterexamples and Proposition 14 characterization -/

/-- For every even `m` (`1 ≤ m`) and `n ≥ 1`, `powerMean m hm` maps the constant `[-1, 1]` tuple
to `[0, 1]`, and hence is not idempotent. -/
theorem not_isIdempotent_powerMean_of_even {m : ℕ} (he : Even m) (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    powerMean m hm (fun _ : Fin n ↦ ⟨(-1, 1), by norm_num⟩) = ⟨(0, 1), by norm_num⟩ ∧
      ¬ IsIdempotent (powerMean m hm (n := n)) := by
  let c : NonemptyInterval ℝ := ⟨(-1, 1), by norm_num⟩
  have h0 : (0 : ℝ) ∈ c := ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have heval : powerMean m hm (fun _ : Fin n ↦ c) = ⟨(0, 1), by norm_num⟩ := by
    ext
    · rw [fst_powerMean, fst_intervalPow_of_zero_mem_even h0 he]
      simp [realNthRoot_zero hm]
    · rw [snd_powerMean]
      have hmax : max (c.fst ^ m) (c.snd ^ m) = 1 := by
        change max ((-1 : ℝ) ^ m) ((1 : ℝ) ^ m) = 1
        rw [he.neg_one_pow, one_pow, max_self]
      simp [hmax, hn]
  refine ⟨heval, fun hidem ↦ ?_⟩
  have h := isIdempotent_iff.mp hidem c
  rw [heval] at h
  have hfst := congrArg (fun t : NonemptyInterval ℝ ↦ t.fst) h
  norm_num [c] at hfst

/-- Explicit evaluation on the pair `([0.5, 1], [-1, 0.1])` vs `([0.5, 1], [0, 0.75])` for even
`m` (`1 ≤ m`): `[-1, 0.1] ≤_{Lo} [0, 0.75]`, yet `mPM([0.5, 1], [0, 0.75])` is strictly smaller
than `mPM([0.5, 1], [-1, 0.1])` under `latticeLe`. -/
theorem example7_powerMean_pair_reversal {m : ℕ} (he : Even m) (hm : 1 ≤ m) :
    let u : Fin 2 → NonemptyInterval ℝ := ![⟨(0.5, 1), by norm_num⟩, ⟨(-1, 0.1), by norm_num⟩]
    let v : Fin 2 → NonemptyInterval ℝ := ![⟨(0.5, 1), by norm_num⟩, ⟨(0, 0.75), by norm_num⟩]
    latticeLe (u 1) (v 1) ∧
      powerMean m hm u =
        ⟨(realNthRoot m ((0.5 : ℝ) ^ m / 2), 1), by
          have hle : (0.5 : ℝ) ^ m / 2 ≤ 1 := by
            have h1 : (0.5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          simpa using realNthRoot_mono hm hle⟩ ∧
      powerMean m hm v =
        ⟨(realNthRoot m ((0.5 : ℝ) ^ m / 2), realNthRoot m ((1 + (0.75 : ℝ) ^ m) / 2)), by
          apply realNthRoot_mono hm
          have h1 : (0.5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h2 : 0 ≤ (0.75 : ℝ) ^ m := pow_nonneg (by norm_num) m
          linarith⟩ ∧
      latticeLe (powerMean m hm v) (powerMean m hm u) ∧
      powerMean m hm v ≠ powerMean m hm u ∧
      ¬ latticeLe (powerMean m hm u) (powerMean m hm v) := by
  intro u v
  have hm0 : m ≠ 0 := by omega
  have hlat_in : latticeLe (u 1) (v 1) := by
    rw [latticeLe_iff]; change (-1 : ℝ) ≤ 0 ∧ (0.1 : ℝ) ≤ 0.75; norm_num
  have hu0_fst : (intervalPow m (u 0)).fst = (0.5 : ℝ) ^ m := by
    have h := intervalPow_of_fst_nonneg hm (a := u 0) (by change (0 : ℝ) ≤ 0.5; norm_num)
    exact congrArg (fun t : NonemptyInterval ℝ ↦ t.fst) h
  have hu1_fst : (intervalPow m (u 1)).fst = 0 :=
    fst_intervalPow_of_zero_mem_even
      ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 0.1; norm_num⟩ he
  have hv1_fst : (intervalPow m (v 1)).fst = 0 :=
    fst_intervalPow_of_zero_mem_even
      ⟨by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 0.75; norm_num⟩ he
  have hu_eq : powerMean m hm u = ⟨(realNthRoot m ((0.5 : ℝ) ^ m / 2), 1), by
      have hle : (0.5 : ℝ) ^ m / 2 ≤ 1 := by
        have h1 : (0.5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      simpa using realNthRoot_mono hm hle⟩ := by
    ext
    · rw [fst_powerMean, Fin.sum_univ_two, hu0_fst, hu1_fst]; norm_num
    · rw [snd_powerMean, Fin.sum_univ_two]
      have hm1 : max ((u 0).fst ^ m) ((u 0).snd ^ m) = 1 := by
        change max ((0.5 : ℝ) ^ m) ((1 : ℝ) ^ m) = 1
        rw [one_pow, max_eq_right (pow_le_one₀ (by norm_num) (by norm_num))]
      have hm2 : max ((u 1).fst ^ m) ((u 1).snd ^ m) = 1 := by
        change max ((-1 : ℝ) ^ m) ((0.1 : ℝ) ^ m) = 1
        rw [he.neg_one_pow, max_eq_left (pow_le_one₀ (by norm_num) (by norm_num))]
      rw [hm1, hm2]; norm_num
  have hv_eq : powerMean m hm v =
      ⟨(realNthRoot m ((0.5 : ℝ) ^ m / 2), realNthRoot m ((1 + (0.75 : ℝ) ^ m) / 2)), by
        apply realNthRoot_mono hm
        have h1 : (0.5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (0.75 : ℝ) ^ m := pow_nonneg (by norm_num) m
        linarith⟩ := by
    ext
    · rw [fst_powerMean, Fin.sum_univ_two]
      have hv0_fst : (intervalPow m (v 0)).fst = (0.5 : ℝ) ^ m := hu0_fst
      rw [hv0_fst, hv1_fst]; norm_num
    · rw [snd_powerMean, Fin.sum_univ_two]
      have hm1 : max ((v 0).fst ^ m) ((v 0).snd ^ m) = 1 := by
        change max ((0.5 : ℝ) ^ m) ((1 : ℝ) ^ m) = 1
        rw [one_pow, max_eq_right (pow_le_one₀ (by norm_num) (by norm_num))]
      have hm2 : max ((v 1).fst ^ m) ((v 1).snd ^ m) = (0.75 : ℝ) ^ m := by
        change max ((0 : ℝ) ^ m) ((0.75 : ℝ) ^ m) = (0.75 : ℝ) ^ m
        rw [zero_pow hm0, max_eq_right (pow_nonneg (by norm_num) m)]
      rw [hm1, hm2]; norm_num
  have hlt_snd : realNthRoot m ((1 + (0.75 : ℝ) ^ m) / 2) < 1 := by
    have hpow : (0.75 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hm0
    have hdiv : (1 + (0.75 : ℝ) ^ m) / 2 < 1 := by linarith
    simpa using realNthRoot_strictMono hm hdiv
  refine ⟨hlat_in, hu_eq, hv_eq, ?_, ?_, ?_⟩
  · rw [hu_eq, hv_eq, latticeLe_iff]; exact ⟨le_rfl, hlt_snd.le⟩
  · intro heq; rw [hu_eq, hv_eq] at heq
    have hs := congrArg (fun t : NonemptyInterval ℝ ↦ t.snd) heq; dsimp at hs; linarith
  · rw [hu_eq, hv_eq, latticeLe_iff]; rintro ⟨-, hle⟩; dsimp at hle; linarith

private lemma even_powerMean_step_reversal {m : ℕ} (he : Even m) (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    ∃ (u : Fin n → NonemptyInterval ℝ) (i₀ : Fin n) (b : NonemptyInterval ℝ),
      latticeLe (u i₀) b ∧
      latticeLe (powerMean m hm (Function.update u i₀ b)) (powerMean m hm u) ∧
      powerMean m hm (Function.update u i₀ b) ≠ powerMean m hm u := by
  have hm0 : m ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let x : NonemptyInterval ℝ := ⟨(-1, 0.1), by norm_num⟩
  let b : NonemptyInterval ℝ := ⟨(0, 0.75), by norm_num⟩
  let u : Fin n → NonemptyInterval ℝ := Function.update (fun _ : Fin n ↦ 0) i₀ x
  let v : Fin n → NonemptyInterval ℝ := Function.update u i₀ b
  have hv_eq : v = Function.update (fun _ : Fin n ↦ 0) i₀ b := by simp [u, v]
  have hui₀ : u i₀ = x := by simp [u]
  have hlat_in : latticeLe (u i₀) b := by
    rw [hui₀, latticeLe_iff]; change (-1 : ℝ) ≤ 0 ∧ (0.1 : ℝ) ≤ 0.75; norm_num
  have hfst_u : (powerMean m hm u).fst = 0 := by
    rw [fst_powerMean]
    have h0 : ∀ j : Fin n, (intervalPow m (u j)).fst = 0 := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [u, Function.update_self]
        exact fst_intervalPow_of_zero_mem_even
          ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 0.1; norm_num⟩ he
      · simp only [u, Function.update_of_ne hj]
        exact fst_intervalPow_of_zero_mem_even ⟨le_rfl, le_rfl⟩ he
    simp [h0, realNthRoot_zero hm]
  have hfst_v : (powerMean m hm v).fst = 0 := by
    rw [fst_powerMean]
    have h0 : ∀ j : Fin n, (intervalPow m (v j)).fst = 0 := fun j ↦ by
      rw [hv_eq]
      by_cases hj : j = i₀
      · subst hj; simp only [Function.update_self]
        exact fst_intervalPow_of_zero_mem_even
          ⟨by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 0.75; norm_num⟩ he
      · simp only [Function.update_of_ne hj]
        exact fst_intervalPow_of_zero_mem_even ⟨le_rfl, le_rfl⟩ he
    simp [h0, realNthRoot_zero hm]
  have hsnd_u : (powerMean m hm u).snd = realNthRoot m (1 / (n : ℝ)) := by
    rw [snd_powerMean]
    have hsum : (∑ j : Fin n, max ((u j).fst ^ m) ((u j).snd ^ m)) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp only [u, Function.update_self]
        change max ((-1 : ℝ) ^ m) ((0.1 : ℝ) ^ m) = 1
        rw [he.neg_one_pow, max_eq_left (pow_le_one₀ (by norm_num) (by norm_num))]
      · intro j _ hj; simp only [u, Function.update_of_ne hj]
        change max ((0 : ℝ) ^ m) ((0 : ℝ) ^ m) = 0
        rw [zero_pow hm0, max_self]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    rw [hsum]
  have hsnd_v : (powerMean m hm v).snd = realNthRoot m ((0.75 : ℝ) ^ m / (n : ℝ)) := by
    rw [snd_powerMean]
    have hsum : (∑ j : Fin n, max ((v j).fst ^ m) ((v j).snd ^ m)) = (0.75 : ℝ) ^ m := by
      rw [hv_eq, Finset.sum_eq_single i₀]
      · simp only [Function.update_self]
        change max ((0 : ℝ) ^ m) ((0.75 : ℝ) ^ m) = (0.75 : ℝ) ^ m
        rw [zero_pow hm0, max_eq_right (pow_nonneg (by norm_num) m)]
      · intro j _ hj; simp only [Function.update_of_ne hj]
        change max ((0 : ℝ) ^ m) ((0 : ℝ) ^ m) = 0
        rw [zero_pow hm0, max_self]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    rw [hsum]
  have hsnd_lt : (powerMean m hm v).snd < (powerMean m hm u).snd := by
    rw [hsnd_v, hsnd_u]
    refine realNthRoot_strictMono hm ((div_lt_div_iff_of_pos_right hn_pos).mpr ?_)
    exact pow_lt_one₀ (by norm_num) (by norm_num) hm0
  refine ⟨u, i₀, b, hlat_in, latticeLe_iff.mpr ⟨?_, hsnd_lt.le⟩, fun heq ↦ ?_⟩
  · change (powerMean m hm v).fst ≤ (powerMean m hm u).fst
    rw [hfst_v, hfst_u]
  · have hs : (powerMean m hm v).snd = (powerMean m hm u).snd :=
      congrArg (fun t : NonemptyInterval ℝ ↦ t.snd) heq
    linarith

/-- For every even `m` (`1 ≤ m`) and `n ≥ 1`, `powerMean m hm` is not `latticeLe`-increasing. -/
theorem not_isOrderIncreasing_latticeLe_powerMean_of_even {m : ℕ} (he : Even m) (hm : 1 ≤ m)
    {n : ℕ} [NeZero n] : ¬ IsOrderIncreasing latticeLe (powerMean m hm (n := n)) := by
  intro hinc
  rcases even_powerMean_step_reversal he hm (n := n) with ⟨u, i₀, b, hin, hout_le, hout_ne⟩
  have hout_ge := isOrderIncreasing_iff.mp hinc u i₀ b hin
  exact hout_ne (antisymm hout_le hout_ge)

/-- For every even `m` (`1 ≤ m`), `n ≥ 1`, and every admissible order `r`, `powerMean m hm` is not
`r`-increasing. -/
theorem not_isOrderIncreasing_admissible_powerMean_of_even {m : ℕ} (he : Even m) (hm : 1 ≤ m)
    {n : ℕ} [NeZero n] (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsAdmissibleOrder r] : ¬ IsOrderIncreasing r (powerMean m hm (n := n)) := by
  intro hinc
  rcases even_powerMean_step_reversal he hm (n := n) with ⟨u, i₀, b, hin, hout_le, hout_ne⟩
  have hstep := isOrderIncreasing_iff.mp hinc u i₀ b (IsAdmissibleOrder.of_latticeLe hin)
  exact (IsAdmissibleOrder.strict_of_latticeLe_of_ne (r := r) hout_le hout_ne).2 hstep

/-- For every even `m` (`1 ≤ m`) and `n ≥ 1`, `powerMean m hm` is not a `latticeLe`-average. -/
theorem not_isIntervalAverage_latticeLe_powerMean_of_even {m : ℕ} (he : Even m) (hm : 1 ≤ m)
    {n : ℕ} [NeZero n] : ¬ IsIntervalAverage latticeLe (powerMean m hm (n := n)) :=
  fun h ↦ not_isOrderIncreasing_latticeLe_powerMean_of_even he hm (isIntervalAverage_iff.mp h).2

/-- For every even `m` (`1 ≤ m`), `n ≥ 1`, and every admissible order `r`, `powerMean m hm` is not
an `r`-average. -/
theorem not_isIntervalAverage_admissible_powerMean_of_even {m : ℕ} (he : Even m) (hm : 1 ≤ m)
    {n : ℕ} [NeZero n] (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsAdmissibleOrder r] : ¬ IsIntervalAverage r (powerMean m hm (n := n)) :=
  fun h ↦ not_isOrderIncreasing_admissible_powerMean_of_even he hm r (isIntervalAverage_iff.mp h).2

private lemma atanassovK_sum {ι : Type*} (α : ℝ) (s : Finset ι) (x y : ι → ℝ) :
    atanassovK α (∑ j ∈ s, x j) (∑ j ∈ s, y j) = ∑ j ∈ s, atanassovK α (x j) (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atanassovK_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, atanassovK_add, ih, Finset.sum_insert hi]

private lemma atanassovK_arithmeticMean {n : ℕ} [NeZero n] (α : ℝ)
    (a : Fin n → NonemptyInterval ℝ) :
    atanassovK α (arithmeticMean a).fst (arithmeticMean a).snd =
      (∑ j : Fin n, atanassovK α (a j).fst (a j).snd) / (n : ℝ) := by
  rw [fst_arithmeticMean, snd_arithmeticMean, div_eq_inv_mul, div_eq_inv_mul,
    atanassovK_smul, atanassovK_sum, ← div_eq_inv_mul]

/-- The interval arithmetic mean `arithmeticMean` is `alphaBetaLe α β`-increasing for all real
parameters `α` and `β`. -/
theorem isOrderIncreasing_arithmeticMean_alphaBetaLe {n : ℕ} [NeZero n] (α β : ℝ) :
    IsOrderIncreasing (alphaBetaLe α β) (arithmeticMean (n := n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine isOrderIncreasing_iff.mpr fun a i b hab ↦ ?_
  rw [alphaBetaLe_iff, pairLexLe_iff] at hab ⊢
  rw [atanassovK_arithmeticMean, atanassovK_arithmeticMean,
    atanassovK_arithmeticMean, atanassovK_arithmeticMean]
  have hdiff : ∀ γ : ℝ,
      (∑ j : Fin n, atanassovK γ (Function.update a i b j).fst (Function.update a i b j).snd) -
        ∑ j : Fin n, atanassovK γ (a j).fst (a j).snd =
      atanassovK γ b.fst b.snd - atanassovK γ (a i).fst (a i).snd := fun γ ↦ by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Function.update_of_ne hj]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  rcases hab with hlt | ⟨heq, hle⟩
  · left
    refine (div_lt_div_iff_of_pos_right hn_pos).mpr ?_
    linarith [hdiff α]
  · right
    refine ⟨?_, (div_le_div_iff_of_pos_right hn_pos).mpr (by linarith [hdiff β])⟩
    have hsub := hdiff α
    have heq_sum : (∑ j : Fin n,
        atanassovK α (Function.update a i b j).fst (Function.update a i b j).snd) =
        ∑ j : Fin n, atanassovK α (a j).fst (a j).snd := by linarith
    rw [heq_sum]

/-- The interval arithmetic mean `arithmeticMean` is an `alphaBetaLe α β`-average for all real
parameters `α` and `β`. -/
theorem isIntervalAverage_arithmeticMean_alphaBetaLe {n : ℕ} [NeZero n] (α β : ℝ) :
    IsIntervalAverage (alphaBetaLe α β) (arithmeticMean (n := n)) :=
  isIntervalAverage_iff.mpr
    ⟨isIdempotent_powerMean_of_odd odd_one le_rfl,
      isOrderIncreasing_arithmeticMean_alphaBetaLe α β⟩

/-- Three-clause averaging characterization of `powerMean m hm` on `NonemptyInterval ℝ`:
1. for odd `m ≥ 3`, `powerMean m hm` is a `latticeLe`-, `lex1Le`-, and `lex2Le`-average;
2. for even `m`, `powerMean m hm` is neither a `latticeLe`-average nor an `r`-average for any
   admissible order `r`;
3. for `m = 1`, `powerMean 1 le_rfl` is a `latticeLe`-average and an `alphaBetaLe α β`-average for
   every `α, β ∈ [0, 1]` with `α ≠ β` (under the admissible order `alphaBetaLe α β`). -/
theorem powerMean_characterization {n : ℕ} [NeZero n] :
    (∀ {m : ℕ} (hm : 1 ≤ m), Odd m → 3 ≤ m →
      IsIntervalAverage latticeLe (powerMean m hm (n := n)) ∧
      IsIntervalAverage lex1Le (powerMean m hm (n := n)) ∧
      IsIntervalAverage lex2Le (powerMean m hm (n := n))) ∧
    (∀ {m : ℕ} (hm : 1 ≤ m), Even m →
      ¬ IsIntervalAverage latticeLe (powerMean m hm (n := n)) ∧
      ∀ (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsAdmissibleOrder r],
        ¬ IsIntervalAverage r (powerMean m hm (n := n))) ∧
    (IsIntervalAverage latticeLe (powerMean 1 le_rfl (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Icc 0 1 → β ∈ Set.Icc 0 1 → α ≠ β →
        IsAdmissibleOrder (alphaBetaLe α β) ∧
          IsIntervalAverage (alphaBetaLe α β) (powerMean 1 le_rfl (n := n))) :=
  ⟨fun hm hodd _ ↦ isIntervalAverage_powerMean_of_odd hodd hm,
    fun hm heven ↦ ⟨not_isIntervalAverage_latticeLe_powerMean_of_even heven hm,
      fun r _ ↦ not_isIntervalAverage_admissible_powerMean_of_even heven hm r⟩,
    ⟨isIntervalAverage_latticeLe_powerMean_of_odd odd_one le_rfl,
      fun α β hα hβ hne ↦ ⟨isAdmissibleOrder_alphaBetaLe hα hβ hne,
        isIntervalAverage_arithmeticMean_alphaBetaLe α β⟩⟩⟩

/-! ### Power mean on non-negative intervals (`PosInterval`) and Example 8 sharpness -/

/-- Generalized interval power mean of order `m` (`1 ≤ m`) restricted to `PosInterval` tuples
`a : Fin n → PosInterval`. -/
noncomputable def posPowerMean (m : ℕ) (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → PosInterval) : PosInterval :=
  PosInterval.mk' (powerMean m hm (fun i ↦ (a i).1)) (by
    rw [fst_powerMean]
    refine realNthRoot_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg n))
    have heq := intervalPow_of_fst_nonneg hm (a i).fst_nonneg
    have hfst : (intervalPow m (a i).1).fst = (a i).1.fst ^ m :=
      congrArg (fun t : NonemptyInterval ℝ ↦ t.fst) heq
    rw [hfst]
    exact pow_nonneg (a i).fst_nonneg m)

/-- Definitional expansion of `posPowerMean` on underlying compact intervals. -/
theorem posPowerMean_def (m : ℕ) (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → PosInterval) :
    (posPowerMean m hm a).1 = powerMean m hm (fun i ↦ (a i).1) := rfl

/-- Underlying compact interval of `posPowerMean m hm a`. -/
@[simp, grind =] theorem coe_posPowerMean (m : ℕ) (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → PosInterval) :
    (posPowerMean m hm a).1 = powerMean m hm (fun i ↦ (a i).1) := rfl

/-- On non-negative intervals (`PosInterval`), `posPowerMean m hm` has lower and upper endpoints
equal to `realPowerMean m` applied to the lower and upper endpoints for every `1 ≤ m`. -/
theorem posPowerMean_endpoints {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → PosInterval) :
    (posPowerMean m hm a).1.fst = realPowerMean m (fun i ↦ (a i).1.fst) ∧
      (posPowerMean m hm a).1.snd = realPowerMean m (fun i ↦ (a i).1.snd) := by
  rw [coe_posPowerMean, fst_powerMean, snd_powerMean, realPowerMean_apply, realPowerMean_apply]
  have hfst : ∀ i : Fin n, (intervalPow m (a i).1).fst = (a i).1.fst ^ m := fun i ↦
    congrArg (fun t : NonemptyInterval ℝ ↦ t.fst) (intervalPow_of_fst_nonneg hm (a i).fst_nonneg)
  have hsnd : ∀ i : Fin n, max ((a i).1.fst ^ m) ((a i).1.snd ^ m) = (a i).1.snd ^ m := fun i ↦
    max_eq_right (pow_le_pow_left₀ (a i).fst_nonneg (a i).1.fst_le_snd m)
  simp [hfst, hsnd]

/-- Lower endpoint of `posPowerMean m hm a`. -/
@[grind =] theorem fst_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → PosInterval) :
    (posPowerMean m hm a).1.fst = realPowerMean m (fun i ↦ (a i).1.fst) :=
  (posPowerMean_endpoints hm a).1

/-- Upper endpoint of `posPowerMean m hm a`. -/
@[grind =] theorem snd_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n]
    (a : Fin n → PosInterval) :
    (posPowerMean m hm a).1.snd = realPowerMean m (fun i ↦ (a i).1.snd) :=
  (posPowerMean_endpoints hm a).2

/-- Componentwise separability of `posPowerMean m hm` on `PosInterval^n` with both component
functions equal to `realPowerMean m`. -/
theorem isSeparable_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    ∀ a : Fin n → PosInterval,
      (posPowerMean m hm a).1.fst = realPowerMean m (fun i ↦ (a i).1.fst) ∧
        (posPowerMean m hm a).1.snd = realPowerMean m (fun i ↦ (a i).1.snd) :=
  posPowerMean_endpoints hm

/-- For every `1 ≤ m` and `n ≥ 1`, `posPowerMean m hm` is idempotent on `PosInterval`. -/
theorem isIdempotent_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsIdempotent (posPowerMean m hm (n := n)) := by
  refine isIdempotent_iff.mpr fun c ↦ ?_
  apply PosInterval.ext
  ext
  · rw [fst_posPowerMean hm]
    have h := congrArg Subtype.val
      (isIdempotent_iff.mp (isIdempotent_nonnegRealPowerMean (n := n) hm) ⟨c.1.fst, c.fst_nonneg⟩)
    rwa [coe_nonnegRealPowerMean] at h
  · rw [snd_posPowerMean hm]
    have h := congrArg Subtype.val
      (isIdempotent_iff.mp (isIdempotent_nonnegRealPowerMean (n := n) hm) ⟨c.1.snd, c.snd_nonneg⟩)
    rwa [coe_nonnegRealPowerMean] at h

private lemma realPowerMean_update_nonneg_mono {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (x : Fin n → {t : ℝ // 0 ≤ t}) (i : Fin n) (y : {t : ℝ // 0 ≤ t}) :
    ((x i : ℝ) < (y : ℝ) →
      realPowerMean m (fun j ↦ (x j : ℝ)) <
        realPowerMean m (fun j ↦ (Function.update x i y j : ℝ))) ∧
    ((x i : ℝ) ≤ (y : ℝ) →
      realPowerMean m (fun j ↦ (x j : ℝ)) ≤
        realPowerMean m (fun j ↦ (Function.update x i y j : ℝ))) := by
  have hs := isStrictOrderIncreasing_iff.mp
    (isStrictOrderIncreasing_nonnegRealPowerMean (n := n) hm) x i y
  have hw := isOrderIncreasing_iff.mp (isOrderIncreasing_nonnegRealPowerMean (n := n) hm) x i y
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have h := hs hlt
    change (nonnegRealPowerMean m x : ℝ) < (nonnegRealPowerMean m (Function.update x i y) : ℝ) at h
    rwa [coe_nonnegRealPowerMean, coe_nonnegRealPowerMean] at h
  · have h := hw hle
    change (nonnegRealPowerMean m x : ℝ) ≤ (nonnegRealPowerMean m (Function.update x i y) : ℝ) at h
    rwa [coe_nonnegRealPowerMean, coe_nonnegRealPowerMean] at h

/-- For every `1 ≤ m` and `n ≥ 1`, `posPowerMean m hm` is an interval average on `PosInterval`
under the induced `latticeLe`, `lex1Le`, and `lex2Le` orders. -/
theorem isIntervalAverage_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsIntervalAverage (fun x y : PosInterval ↦ latticeLe x.1 y.1)
        (posPowerMean m hm (n := n)) ∧
      IsIntervalAverage (fun x y : PosInterval ↦ lex1Le x.1 y.1)
        (posPowerMean m hm (n := n)) ∧
      IsIntervalAverage (fun x y : PosInterval ↦ lex2Le x.1 y.1)
        (posPowerMean m hm (n := n)) := by
  have hidem := isIdempotent_posPowerMean hm (n := n)
  let lower (a : Fin n → PosInterval) : Fin n → {t : ℝ // 0 ≤ t} :=
    fun k ↦ ⟨(a k).1.fst, (a k).fst_nonneg⟩
  let upper (a : Fin n → PosInterval) : Fin n → {t : ℝ // 0 ≤ t} :=
    fun k ↦ ⟨(a k).1.snd, (a k).snd_nonneg⟩
  have hupd_fst : ∀ (a : Fin n → PosInterval) (i : Fin n) (b : PosInterval),
      (fun j ↦ (Function.update a i b j).1.fst) =
        fun j ↦ (Function.update (lower a) i ⟨b.1.fst, b.fst_nonneg⟩ j : ℝ) := fun a i b ↦ by
    funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [lower, *]
  have hupd_snd : ∀ (a : Fin n → PosInterval) (i : Fin n) (b : PosInterval),
      (fun j ↦ (Function.update a i b j).1.snd) =
        fun j ↦ (Function.update (upper a) i ⟨b.1.snd, b.snd_nonneg⟩ j : ℝ) := fun a i b ↦ by
    funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [upper, *]
  refine ⟨isIntervalAverage_iff.mpr ⟨hidem, isOrderIncreasing_iff.mpr fun a i b hab ↦ ?_⟩,
    isIntervalAverage_iff.mpr ⟨hidem, isOrderIncreasing_iff.mpr fun a i b hab ↦ ?_⟩,
    isIntervalAverage_iff.mpr ⟨hidem, isOrderIncreasing_iff.mpr fun a i b hab ↦ ?_⟩⟩
  · rw [latticeLe_iff] at hab ⊢
    rw [fst_posPowerMean hm, fst_posPowerMean hm, hupd_fst,
      snd_posPowerMean hm, snd_posPowerMean hm, hupd_snd]
    exact ⟨(realPowerMean_update_nonneg_mono hm (lower a) i ⟨b.1.fst, b.fst_nonneg⟩).2 hab.1,
      (realPowerMean_update_nonneg_mono hm (upper a) i ⟨b.1.snd, b.snd_nonneg⟩).2 hab.2⟩
  · rw [lex1Le_iff] at hab ⊢
    rw [fst_posPowerMean hm, fst_posPowerMean hm, hupd_fst,
      snd_posPowerMean hm, snd_posPowerMean hm, hupd_snd]
    rcases hab with hlt | ⟨heq, hle⟩
    · exact .inl ((realPowerMean_update_nonneg_mono hm (lower a) i ⟨b.1.fst, b.fst_nonneg⟩).1 hlt)
    · refine .inr ⟨congrArg (realPowerMean m) (funext fun j ↦ ?_),
        (realPowerMean_update_nonneg_mono hm (upper a) i ⟨b.1.snd, b.snd_nonneg⟩).2 hle⟩
      by_cases hj : j = i
      · subst hj; simpa [lower] using heq
      · simp [lower, Function.update_of_ne hj]
  · rw [lex2Le_iff] at hab ⊢
    rw [snd_posPowerMean hm, snd_posPowerMean hm, hupd_snd,
      fst_posPowerMean hm, fst_posPowerMean hm, hupd_fst]
    rcases hab with hlt | ⟨heq, hle⟩
    · exact .inl ((realPowerMean_update_nonneg_mono hm (upper a) i ⟨b.1.snd, b.snd_nonneg⟩).1 hlt)
    · refine .inr ⟨congrArg (realPowerMean m) (funext fun j ↦ ?_),
        (realPowerMean_update_nonneg_mono hm (lower a) i ⟨b.1.fst, b.fst_nonneg⟩).2 hle⟩
      by_cases hj : j = i
      · subst hj; simpa [upper] using heq
      · simp [upper, Function.update_of_ne hj]

/-- For every `1 ≤ m` and `n ≥ 1`, `posPowerMean m hm` is an interval average under the induced
`latticeLe` order on `PosInterval`. -/
theorem isIntervalAverage_latticeLe_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsIntervalAverage (fun x y : PosInterval ↦ latticeLe x.1 y.1)
      (posPowerMean m hm (n := n)) :=
  (isIntervalAverage_posPowerMean hm).1

/-- For every `1 ≤ m` and `n ≥ 1`, `posPowerMean m hm` is an interval average under the induced
`lex1Le` order on `PosInterval`. -/
theorem isIntervalAverage_lex1Le_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsIntervalAverage (fun x y : PosInterval ↦ lex1Le x.1 y.1)
      (posPowerMean m hm (n := n)) :=
  (isIntervalAverage_posPowerMean hm).2.1

/-- For every `1 ≤ m` and `n ≥ 1`, `posPowerMean m hm` is an interval average under the induced
`lex2Le` order on `PosInterval`. -/
theorem isIntervalAverage_lex2Le_posPowerMean {m : ℕ} (hm : 1 ≤ m) {n : ℕ} [NeZero n] :
    IsIntervalAverage (fun x y : PosInterval ↦ lex2Le x.1 y.1)
      (posPowerMean m hm (n := n)) :=
  (isIntervalAverage_posPowerMean hm).2.2

private lemma pow_add_sub_pow_lt {m : ℕ} (hm2 : 2 ≤ m) {u v d : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hd : 0 < d) :
    (u + d) ^ m - u ^ m < (v + d) ^ m - v ^ m := by
  have hexp : ∀ w : ℝ, (w + d) ^ m - w ^ m =
      ∑ j ∈ Finset.range m, w ^ j * d ^ (m - j) * (m.choose j : ℝ) := fun w ↦ by
    have h := add_pow w d m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one] at h
    linarith
  rw [hexp u, hexp v]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv.le j) (pow_nonneg hd.le _))
      (Nat.cast_nonneg _)
  · have hm_pos : (0 : ℝ) < (m.choose 1 : ℝ) := by
      rw [Nat.choose_one_right]; exact Nat.cast_pos.mpr (by omega)
    have hd_pos : 0 < d ^ (m - 1) := pow_pos hd _
    simp only [pow_one]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right huv hd_pos) hm_pos

private lemma realNthRoot_div_eq_mul {m : ℕ} (hm : 1 ≤ m) {w k : ℝ} (hw : 0 ≤ w) (hk : 0 < k) :
    realNthRoot m (w / k) = realNthRoot m (1 / k) * realNthRoot m w := by
  have hs_nonneg : 0 ≤ realNthRoot m (1 / k) := realNthRoot_nonneg (one_div_nonneg.mpr hk.le)
  have hw_nonneg : 0 ≤ realNthRoot m w := realNthRoot_nonneg hw
  have hpow : (realNthRoot m (1 / k) * realNthRoot m w) ^ m = w / k := by
    rw [mul_pow, pow_realNthRoot_of_nonneg hm (one_div_nonneg.mpr hk.le),
      pow_realNthRoot_of_nonneg hm hw, one_div_mul_eq_div]
  calc
    realNthRoot m (w / k) =
        realNthRoot m ((realNthRoot m (1 / k) * realNthRoot m w) ^ m) := by rw [hpow]
    _ = realNthRoot m (1 / k) * realNthRoot m w :=
        realNthRoot_pow_of_nonneg hm (mul_nonneg hs_nonneg hw_nonneg)

private lemma nthRoot_one_add_pow_diff_lt {m : ℕ} (hm2 : 2 ≤ m) {b₂ b₂' : ℝ}
    (hb₂ : 0 ≤ b₂) (hbb : b₂ < b₂') :
    0 ≤ realNthRoot m (1 + b₂' ^ m) - realNthRoot m (1 + b₂ ^ m) ∧
      realNthRoot m (1 + b₂' ^ m) - realNthRoot m (1 + b₂ ^ m) < b₂' - b₂ := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  let v := realNthRoot m (1 + b₂ ^ m)
  let d := b₂' - b₂
  have hd : 0 < d := sub_pos.mpr hbb
  have h1b : 0 ≤ 1 + b₂ ^ m := by positivity
  have hv_nonneg : 0 ≤ v := realNthRoot_nonneg h1b
  have hv_pow : v ^ m = 1 + b₂ ^ m := pow_realNthRoot_of_nonneg hm1 h1b
  have hb_lt_v : b₂ < v := by
    calc
      b₂ = realNthRoot m (b₂ ^ m) := (realNthRoot_pow_of_nonneg hm1 hb₂).symm
      _ < realNthRoot m (1 + b₂ ^ m) := realNthRoot_strictMono hm1 (by linarith)
  have hdiff_nonneg : 0 ≤ realNthRoot m (1 + b₂' ^ m) - v := by
    have hle : 1 + b₂ ^ m ≤ 1 + b₂' ^ m := add_le_add_right (pow_le_pow_left₀ hb₂ hbb.le m) 1
    linarith [realNthRoot_mono hm1 hle]
  have hpow_lt : 1 + b₂' ^ m < (v + d) ^ m := by
    have hstep := pow_add_sub_pow_lt hm2 hb₂ hb_lt_v hd
    have hbd : b₂ + d = b₂' := by dsimp [d]; ring
    rw [hbd, hv_pow] at hstep
    linarith
  have hroot_lt : realNthRoot m (1 + b₂' ^ m) < v + d := by
    calc
      realNthRoot m (1 + b₂' ^ m) < realNthRoot m ((v + d) ^ m) :=
        realNthRoot_strictMono hm1 hpow_lt
      _ = v + d := realNthRoot_pow_of_nonneg hm1 (by linarith)
  exact ⟨hdiff_nonneg, by dsimp [d] at hroot_lt; linarith⟩

private lemma example8_posInterval_step_reversal {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (β : ℝ) :
    ∃ (tup : Fin n → PosInterval) (i₁ : Fin n) (y : PosInterval),
      alphaBetaLe α β (tup i₁).1 y.1 ∧
      ¬ alphaBetaLe α β (posPowerMean m hm1 tup).1
        (posPowerMean m hm1 (Function.update tup i₁ y)).1 := by
  rcases hα with ⟨hα0, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have hm0 : m ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let b₂ : ℝ := 2
  let b₂' : ℝ := 2 + (1 - α) / 2
  have hbb : b₂ < b₂' := by dsimp [b₂, b₂']; linarith
  rcases nthRoot_one_add_pow_diff_lt hm2 (by norm_num : (0 : ℝ) ≤ b₂) hbb with ⟨hΔ0, hΔlt⟩
  let Δ : ℝ := realNthRoot m (1 + b₂' ^ m) - realNthRoot m (1 + b₂ ^ m)
  let a₂' : ℝ := b₂' - 1
  have ha₂'_pos : 0 < a₂' := by dsimp [a₂', b₂']; linarith
  let L : ℝ := a₂' + (α / (1 - α)) * Δ
  let R : ℝ := a₂' + (α / (1 - α)) * (b₂' - b₂)
  have hratio_pos : 0 < α / (1 - α) := div_pos hα0 h1α
  have hLR : L < R := by
    dsimp [L, R]
    linarith [mul_lt_mul_of_pos_left hΔlt hratio_pos]
  let a₂ : ℝ := (L + R) / 2
  have hLa : L < a₂ := by dsimp [a₂]; linarith
  have haR : a₂ < R := by dsimp [a₂]; linarith
  have ha₂_nonneg : 0 ≤ a₂ := by
    have hL0 : 0 ≤ L := add_nonneg ha₂'_pos.le (mul_nonneg hratio_pos.le hΔ0)
    linarith
  have ha₂_le : a₂ ≤ b₂ := by
    have hR_mul : (1 - α) * R = (1 - α) * a₂' + α * (b₂' - b₂) := by
      dsimp [R]; rw [mul_add, ← mul_assoc, mul_div_cancel₀ α h1α_ne]
    have hR_lt : (1 - α) * R < (1 - α) * b₂ := by
      rw [hR_mul]; dsimp [a₂', b₂, b₂']; nlinarith
    have hRb : R < b₂ := lt_of_mul_lt_mul_left hR_lt h1α.le
    linarith
  let c₀ : PosInterval := ⟨⟨(0, 1), zero_le_one⟩, le_rfl⟩
  let x : PosInterval := ⟨⟨(a₂, b₂), ha₂_le⟩, ha₂_nonneg⟩
  let y : PosInterval := ⟨⟨(a₂', b₂'), by dsimp [a₂']; linarith⟩, ha₂'_pos.le⟩
  let z : PosInterval := ⟨0, le_rfl⟩
  have hxy : alphaBetaLe α β x.1 y.1 := by
    rw [alphaBetaLe_iff, pairLexLe_iff]; left
    change atanassovK α a₂ b₂ < atanassovK α a₂' b₂'
    rw [atanassovK_apply, atanassovK_apply]
    have hmul : (1 - α) * a₂ < (1 - α) * R := mul_lt_mul_of_pos_left haR h1α
    have hR_mul : (1 - α) * R = (1 - α) * a₂' + α * (b₂' - b₂) := by
      dsimp [R]; rw [mul_add, ← mul_assoc, mul_div_cancel₀ α h1α_ne]
    linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let tup : Fin n → PosInterval := fun j ↦
    if j = i₀ then c₀ else if j = i₁ then x else z
  have htup_i₁ : tup i₁ = x := by simp [tup, h01.symm]
  let tup' : Fin n → PosInterval := Function.update tup i₁ y
  have hsum_two : ∀ f : Fin n → ℝ, (∀ j, j ≠ i₀ → j ≠ i₁ → f j = 0) →
      ∑ j : Fin n, f j = f i₀ + f i₁ := fun f hf0 ↦ by
    classical
    have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_pair h01
    · intro j _ hj
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf0 j hj.1 hj.2
  let s : ℝ := realNthRoot m (1 / (n : ℝ))
  have hs_pos : 0 < s := by
    have h0 : realNthRoot m 0 < realNthRoot m (1 / (n : ℝ)) :=
      realNthRoot_strictMono hm1 (one_div_pos.mpr hn_pos)
    rwa [realNthRoot_zero hm1] at h0
  have hU_fst : (posPowerMean m hm1 tup).1.fst = s * a₂ := by
    rw [fst_posPowerMean hm1, realPowerMean_apply]
    have hsum : (∑ j : Fin n, (tup j).1.fst ^ m) = a₂ ^ m := by
      rw [hsum_two]
      · simp only [tup, ↓reduceIte, h01.symm]
        change (0 : ℝ) ^ m + a₂ ^ m = a₂ ^ m
        rw [zero_pow hm0, zero_add]
      · intro j hj0 hj1; simp only [tup, hj0, hj1, ↓reduceIte]
        exact zero_pow hm0
    rw [hsum, realNthRoot_div_eq_mul hm1 (pow_nonneg ha₂_nonneg m) hn_pos,
      realNthRoot_pow_of_nonneg hm1 ha₂_nonneg]
  have hU_snd : (posPowerMean m hm1 tup).1.snd = s * realNthRoot m (1 + b₂ ^ m) := by
    rw [snd_posPowerMean hm1, realPowerMean_apply]
    have hsum : (∑ j : Fin n, (tup j).1.snd ^ m) = 1 + b₂ ^ m := by
      rw [hsum_two]
      · simp only [tup, ↓reduceIte, h01.symm]
        change (1 : ℝ) ^ m + b₂ ^ m = 1 + b₂ ^ m
        rw [one_pow]
      · intro j hj0 hj1; simp only [tup, hj0, hj1, ↓reduceIte]
        exact zero_pow hm0
    rw [hsum, realNthRoot_div_eq_mul hm1 (by positivity) hn_pos]
  have hV_fst : (posPowerMean m hm1 tup').1.fst = s * a₂' := by
    rw [fst_posPowerMean hm1, realPowerMean_apply]
    have hsum : (∑ j : Fin n, (tup' j).1.fst ^ m) = a₂' ^ m := by
      rw [hsum_two]
      · simp only [tup', Function.update_of_ne h01, Function.update_self, tup, ↓reduceIte]
        change (0 : ℝ) ^ m + a₂' ^ m = a₂' ^ m
        rw [zero_pow hm0, zero_add]
      · intro j hj0 hj1
        simp only [tup', Function.update_of_ne hj1, tup, hj0, hj1, ↓reduceIte]
        exact zero_pow hm0
    rw [hsum, realNthRoot_div_eq_mul hm1 (pow_nonneg ha₂'_pos.le m) hn_pos,
      realNthRoot_pow_of_nonneg hm1 ha₂'_pos.le]
  have hV_snd : (posPowerMean m hm1 tup').1.snd = s * realNthRoot m (1 + b₂' ^ m) := by
    rw [snd_posPowerMean hm1, realPowerMean_apply]
    have hsum : (∑ j : Fin n, (tup' j).1.snd ^ m) = 1 + b₂' ^ m := by
      rw [hsum_two]
      · simp only [tup', Function.update_of_ne h01, Function.update_self, tup, ↓reduceIte]
        change (1 : ℝ) ^ m + b₂' ^ m = 1 + b₂' ^ m
        rw [one_pow]
      · intro j hj0 hj1
        simp only [tup', Function.update_of_ne hj1, tup, hj0, hj1, ↓reduceIte]
        exact zero_pow hm0
    rw [hsum, realNthRoot_div_eq_mul hm1 (by positivity) hn_pos]
  refine ⟨tup, i₁, y, htup_i₁ ▸ hxy, ?_⟩
  change ¬ alphaBetaLe α β (posPowerMean m hm1 tup).1 (posPowerMean m hm1 tup').1
  rw [alphaBetaLe_iff, pairLexLe_iff]
  dsimp only
  rw [hU_fst, hU_snd, hV_fst, hV_snd, atanassovK_smul, atanassovK_smul]
  have hL_mul : (1 - α) * L = (1 - α) * a₂' + α * Δ := by
    dsimp [L]; rw [mul_add, ← mul_assoc, mul_div_cancel₀ α h1α_ne]
  have hK_lt : atanassovK α a₂' (realNthRoot m (1 + b₂' ^ m)) <
      atanassovK α a₂ (realNthRoot m (1 + b₂ ^ m)) := by
    simp only [atanassovK_apply]
    have hmul : (1 - α) * L < (1 - α) * a₂ := mul_lt_mul_of_pos_left hLa h1α
    dsimp [Δ] at hL_mul
    linarith
  have hsK_lt : s * atanassovK α a₂' (realNthRoot m (1 + b₂' ^ m)) <
      s * atanassovK α a₂ (realNthRoot m (1 + b₂ ^ m)) :=
    mul_lt_mul_of_pos_left hK_lt hs_pos
  rintro (hlt | ⟨heq, -⟩) <;> linarith

/-- For every `m ≥ 2`, `n ≥ 2`, `α ∈ (0, 1)`, and `β : ℝ`, `posPowerMean m hm1` is not
`alphaBetaLe α β`-increasing on `PosInterval`. -/
theorem not_isOrderIncreasing_posPowerMean_alphaBetaLe {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (β : ℝ) :
    ¬ IsOrderIncreasing (fun x y : PosInterval ↦ alphaBetaLe α β x.1 y.1)
      (posPowerMean m hm1 (n := n)) := by
  intro hinc
  rcases example8_posInterval_step_reversal hm1 hm2 hn hα β with ⟨tup, i₁, y, hin, hout⟩
  exact hout (isOrderIncreasing_iff.mp hinc tup i₁ y hin)

/-- For every `m ≥ 2`, `n ≥ 2`, `α ∈ (0, 1)`, and `β : ℝ`, `posPowerMean m hm1` is not an
`alphaBetaLe α β`-average on `PosInterval`. -/
theorem not_isIntervalAverage_posPowerMean_alphaBetaLe {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (β : ℝ) :
    ¬ IsIntervalAverage (fun x y : PosInterval ↦ alphaBetaLe α β x.1 y.1)
      (posPowerMean m hm1 (n := n)) :=
  fun h ↦ not_isOrderIncreasing_posPowerMean_alphaBetaLe hm1 hm2 hn hα β
    (isIntervalAverage_iff.mp h).2

/-- For every `m ≥ 2`, `n ≥ 2`, `α ∈ (0, 1)`, and `β : ℝ`, `powerMean m hm1` is not
`alphaBetaLe α β`-increasing on `NonemptyInterval ℝ`. -/
theorem not_isOrderIncreasing_powerMean_alphaBetaLe {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (β : ℝ) :
    ¬ IsOrderIncreasing (alphaBetaLe α β) (powerMean m hm1 (n := n)) := by
  intro hinc
  rcases example8_posInterval_step_reversal hm1 hm2 hn hα β with ⟨tup, i₁, y, hin, hout⟩
  have hupd : (fun j ↦ (Function.update tup i₁ y j).1) =
      Function.update (fun j ↦ (tup j).1) i₁ y.1 := by
    funext j; by_cases hj : j = i₁ <;> [subst hj; skip] <;> simp [*]
  rw [coe_posPowerMean, coe_posPowerMean, hupd] at hout
  exact hout (isOrderIncreasing_iff.mp hinc (fun j ↦ (tup j).1) i₁ y.1 hin)

/-- For every `m ≥ 2`, `n ≥ 2`, `α ∈ (0, 1)`, and `β : ℝ`, `powerMean m hm1` is not an
`alphaBetaLe α β`-average on `NonemptyInterval ℝ`. -/
theorem not_isIntervalAverage_powerMean_alphaBetaLe {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (β : ℝ) :
    ¬ IsIntervalAverage (alphaBetaLe α β) (powerMean m hm1 (n := n)) :=
  fun h ↦ not_isOrderIncreasing_powerMean_alphaBetaLe hm1 hm2 hn hα β
    (isIntervalAverage_iff.mp h).2

/-- For every `m ≥ 2` and `n ≥ 2`, `posPowerMean m hm1` is neither `xuYagerLe`-increasing nor a
`xuYagerLe`-average on `PosInterval`. -/
theorem not_isIntervalAverage_posPowerMean_xuYagerLe {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ IsOrderIncreasing (fun x y : PosInterval ↦ xuYagerLe x.1 y.1)
        (posPowerMean m hm1 (n := n)) ∧
      ¬ IsIntervalAverage (fun x y : PosInterval ↦ xuYagerLe x.1 y.1)
        (posPowerMean m hm1 (n := n)) := by
  have hrel : (fun x y : PosInterval ↦ xuYagerLe x.1 y.1) =
      fun x y : PosInterval ↦ alphaBetaLe (1 / 2) 1 x.1 y.1 := by
    ext x y; rw [xuYagerLe_eq_alphaBetaLe (by norm_num : (1 / 2 : ℝ) < 1)]
  rw [hrel]
  have hnot := not_isOrderIncreasing_posPowerMean_alphaBetaLe hm1 hm2 hn
    (α := 1 / 2) ⟨by norm_num, by norm_num⟩ 1
  exact ⟨hnot, fun h ↦ hnot (isIntervalAverage_iff.mp h).2⟩

/-- For every `m ≥ 2` and `n ≥ 2`, `powerMean m hm1` is neither `xuYagerLe`-increasing nor a
`xuYagerLe`-average on `NonemptyInterval ℝ`. -/
theorem not_isIntervalAverage_powerMean_xuYagerLe {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ IsOrderIncreasing xuYagerLe (powerMean m hm1 (n := n)) ∧
      ¬ IsIntervalAverage xuYagerLe (powerMean m hm1 (n := n)) := by
  rw [xuYagerLe_eq_alphaBetaLe (by norm_num : (1 / 2 : ℝ) < 1)]
  have hnot := not_isOrderIncreasing_powerMean_alphaBetaLe hm1 hm2 hn
    (α := 1 / 2) ⟨by norm_num, by norm_num⟩ 1
  exact ⟨hnot, fun h ↦ hnot (isIntervalAverage_iff.mp h).2⟩

/-- For `m ≥ 2`, `n ≥ 2`, and `α, β ∈ [0, 1]` with `α ≠ β`, `posPowerMean m hm1` is an
`alphaBetaLe α β`-average on `PosInterval` if and only if `α = 0 ∨ α = 1` (corresponding to
`lex1Le` and `lex2Le`). -/
theorem isIntervalAverage_posPowerMean_alphaBetaLe_iff {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hne : α ≠ β) :
    IsIntervalAverage (fun x y : PosInterval ↦ alphaBetaLe α β x.1 y.1)
        (posPowerMean m hm1 (n := n)) ↔
      α = 0 ∨ α = 1 := by
  refine ⟨fun havg ↦ ?_, fun h01 ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hα_oo : α ∈ Set.Ioo 0 1 :=
      ⟨lt_of_le_of_ne hα.1 hnot.1.symm, lt_of_le_of_ne hα.2 hnot.2⟩
    exact not_isIntervalAverage_posPowerMean_alphaBetaLe hm1 hm2 hn hα_oo β havg
  · rcases h01 with rfl | rfl
    · have hβpos : 0 < β := lt_of_le_of_ne hβ.1 hne
      have hrel : (fun x y : PosInterval ↦ alphaBetaLe 0 β x.1 y.1) =
          fun x y : PosInterval ↦ lex1Le x.1 y.1 := by
        ext x y; rw [← lex1Le_eq_alphaBetaLe hβpos]
      rw [hrel]; exact (isIntervalAverage_posPowerMean hm1).2.1
    · have hβlt : β < 1 := lt_of_le_of_ne hβ.2 hne.symm
      have hrel : (fun x y : PosInterval ↦ alphaBetaLe 1 β x.1 y.1) =
          fun x y : PosInterval ↦ lex2Le x.1 y.1 := by
        ext x y; rw [← lex2Le_eq_alphaBetaLe hβlt]
      rw [hrel]; exact (isIntervalAverage_posPowerMean hm1).2.2

/-- For odd `m ≥ 3`, `n ≥ 2`, and `α, β ∈ [0, 1]` with `α ≠ β`, `powerMean m hm1` is an
`alphaBetaLe α β`-average on `NonemptyInterval ℝ` if and only if `α = 0 ∨ α = 1` (corresponding
to `lex1Le` and `lex2Le`). -/
theorem isIntervalAverage_powerMean_alphaBetaLe_iff_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m)
    (hm3 : 3 ≤ m) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α β : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    IsIntervalAverage (alphaBetaLe α β) (powerMean m hm1 (n := n)) ↔ α = 0 ∨ α = 1 := by
  have hm2 : 2 ≤ m := by omega
  refine ⟨fun havg ↦ ?_, fun h01 ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hα_oo : α ∈ Set.Ioo 0 1 :=
      ⟨lt_of_le_of_ne hα.1 hnot.1.symm, lt_of_le_of_ne hα.2 hnot.2⟩
    exact not_isIntervalAverage_powerMean_alphaBetaLe hm1 hm2 hn hα_oo β havg
  · rcases h01 with rfl | rfl
    · rw [← lex1Le_eq_alphaBetaLe (lt_of_le_of_ne hβ.1 hne)]
      exact isIntervalAverage_lex1Le_powerMean_of_odd hm hm1
    · rw [← lex2Le_eq_alphaBetaLe (lt_of_le_of_ne hβ.2 hne.symm)]
      exact isIntervalAverage_lex2Le_powerMean_of_odd hm hm1

end Papers.arxiv_2610_30138
