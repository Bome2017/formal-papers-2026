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

public import Papers.arxiv_2610_30138.IntervalAverage
public import Papers.arxiv_2610_30138.PowerMean
public import Papers.arxiv_2610_30138.Median

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Application Example: Aggregation of Air Pollution Interval Data

This module formalizes Section 6 ("Application Example: Aggregation of Air Pollution Interval
Data") of Alonso, Montes, and Diaz-Vazquez (`arXiv:2610.30138v1`) under standard
Lean axioms, evaluating the arithmetic mean (`1PM`), componentwise infimum (`Inf_{Lo}`),
componentwise supremum (`Sup_{Lo}`), separable median (`Median*`), and root mean square (`2PM`) on
the 10-day PM2.5 air-pollution dataset, proving their epistemic enclosure and comparative ordering
properties, and verifying the exact arithmetic values alongside disproofs of three numerical
transcription discrepancies in the source text.

## Main declarations

* **Ten-day PM2.5 interval dataset**:
  `pm25Lower`, `pm25Upper`, `pm25Data`, `pm25PosData`.
* **Exact interval aggregations and numerical errata verifications**:
  `sum_pm25Lower`, `sum_pm25Upper`, `arithmeticMean_pm25Data`, `arithmeticMean_pm25Data_ne_paper`,
  `latticeInf_pm25Data`, `latticeSup_pm25Data`, `separableMedian_pm25Data`,
  `separableMedian_pm25Data_ne_paper`, `sum_sq_pm25Lower`, `sum_sq_pm25Upper`, `rms_pm25Data`,
  `posPowerMean_two_pm25PosData`, `rms_pm25Data_bounds`, `rms_pm25Data_ne_paper`,
  `paper_rms_radicands_ne_paper_decimals`.
* **Epistemic enclosure and optimistic/pessimistic/RMS comparative ordering**:
  `epistemic_enclosure_pm25Data`, `pm25Data_summary_ordering`.

## Source correspondence

From `251209_main_AveragesID.tex` (`arXiv:2610.30138v1`, Section 6,
lines 1595–1665):

* Table 1 (`\label{tab:pm25data}`, lines 1606–1626) -> `pm25Lower`, `pm25Upper`, `pm25Data`,
  `pm25PosData`.
* Arithmetic Mean (`1PM`, lines 1631–1637) -> `sum_pm25Lower`, `sum_pm25Upper`,
  `arithmeticMean_pm25Data`, `arithmeticMean_pm25Data_ne_paper`.
* Infimum (`Inf_{Lo}`, lines 1639–1642) -> `latticeInf_pm25Data`.
* Supremum (`Sup_{Lo}`, lines 1644–1647) -> `latticeSup_pm25Data`.
* Median (`Median*`, lines 1649–1652) -> `separableMedian_pm25Data`,
  `separableMedian_pm25Data_ne_paper`.
* Root Mean Square (`2PM`, lines 1654–1659) -> `sum_sq_pm25Lower`, `sum_sq_pm25Upper`,
  `rms_pm25Data`, `posPowerMean_two_pm25PosData`, `rms_pm25Data_bounds`, `rms_pm25Data_ne_paper`,
  `paper_rms_radicands_ne_paper_decimals`.
* Epistemic & comparative interpretation (lines 1601–1604, 1662–1664) ->
  `epistemic_enclosure_pm25Data`, `pm25Data_summary_ordering`.

## Formalization Notes

* Section 6 (`arXiv:2610.30138v1`, lines 1634–1635, 1651, and 1657): relative to the 10-day PM2.5
  concentration intervals tabulated in Table 1 (`\label{tab:pm25data}`, lines 1612–1621):
  1. **Arithmetic Mean (`1PM`, lines 1634–1635)**: the sum of the ten lower bounds is $125.2$
     rather than $123.2$, so $1\mathrm{PM}$ equals $[12.52, 15.92]$ rather than $[12.32, 15.92]$
     (`sum_pm25Lower`, `arithmeticMean_pm25Data`, `arithmeticMean_pm25Data_ne_paper`).
  2. **Separable Median (`Median*`, line 1651)**: the 5th and 6th sorted lower bounds are $12.3$
     and $12.8$ (midpoint $12.55$, rather than $12.3$) and the 5th and 6th sorted upper bounds are
     $15.8$ and $16.0$ (midpoint $15.9$, rather than $15.85$), so $\mathrm{Median}^*$ equals
     $[12.55, 15.9]$ (`separableMedian_pm25Data`, `separableMedian_pm25Data_ne_paper`).
  3. **Root Mean Square (`2PM`, line 1657)**: the sums of squares of the tabulated bounds are
     $\sum_{j=1}^{10} \underline{a}_j^2 = 1571.18$ and $\sum_{j=1}^{10} \overline{a}_j^2 = 2539.48$
     (rather than $1527.34$ and $2559.91$), yielding exact quadratic mean
     $[\sqrt{1571.18 / 10}, \sqrt{2539.48 / 10}] \subset (12.53, 12.54) \times (15.93, 15.94)$
     rather than $[12.38, 16.03]$ (`sum_sq_pm25Lower`, `sum_sq_pm25Upper`, `rms_pm25Data`,
     `rms_pm25Data_bounds`, `rms_pm25Data_ne_paper`).
  Documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_30138

/-! ### Section 6: Ten-day PM2.5 air-pollution interval dataset (Table 1) -/

/-- Daily lower PM2.5 concentration bounds $\underline{a}_1, \dots, \underline{a}_{10}$
($\mu\mathrm{g}/\mathrm{m}^3$) of the 10-day air-pollution dataset. -/
def pm25Lower : Fin 10 → ℝ :=
  ![12.1, 11.7, 13.5, 12.9, 13.2, 11.9, 12.8, 13.0, 12.3, 11.8]

/-- Definitional unfolding of `pm25Lower`. -/
theorem pm25Lower_def :
    pm25Lower = ![12.1, 11.7, 13.5, 12.9, 13.2, 11.9, 12.8, 13.0, 12.3, 11.8] := rfl

/-- Daily upper PM2.5 concentration bounds $\overline{a}_1, \dots, \overline{a}_{10}$
($\mu\mathrm{g}/\mathrm{m}^3$) of the 10-day air-pollution dataset. -/
def pm25Upper : Fin 10 → ℝ :=
  ![15.3, 16.1, 17.2, 16.8, 15.7, 15.0, 16.4, 15.8, 16.0, 14.9]

/-- Definitional unfolding of `pm25Upper`. -/
theorem pm25Upper_def :
    pm25Upper = ![15.3, 16.1, 17.2, 16.8, 15.7, 15.0, 16.4, 15.8, 16.0, 14.9] := rfl

/-- Every daily lower PM2.5 bound `pm25Lower j` is non-negative. -/
theorem pm25Lower_nonneg (j : Fin 10) : 0 ≤ pm25Lower j := by
  fin_cases j <;> norm_num [pm25Lower]

/-- Every daily lower PM2.5 bound `pm25Lower j` is at most the corresponding upper bound
`pm25Upper j`. -/
theorem pm25Lower_le_upper (j : Fin 10) : pm25Lower j ≤ pm25Upper j := by
  fin_cases j <;> norm_num [pm25Lower, pm25Upper]

/-- The 10-day PM2.5 air-pollution concentration interval dataset
$([\underline{a}_1, \overline{a}_1], \dots, [\underline{a}_{10}, \overline{a}_{10}])$ in
`NonemptyInterval ℝ`. -/
def pm25Data (j : Fin 10) : NonemptyInterval ℝ :=
  ⟨(pm25Lower j, pm25Upper j), pm25Lower_le_upper j⟩

/-- Definitional unfolding of `pm25Data`. -/
theorem pm25Data_def (j : Fin 10) :
    pm25Data j = ⟨(pm25Lower j, pm25Upper j), pm25Lower_le_upper j⟩ := rfl

@[simp, grind =] theorem fst_pm25Data (j : Fin 10) : (pm25Data j).fst = pm25Lower j := rfl
@[simp, grind =] theorem snd_pm25Data (j : Fin 10) : (pm25Data j).snd = pm25Upper j := rfl

/-- The 10-day PM2.5 dataset viewed as a tuple of non-negative intervals in `PosInterval`. -/
def pm25PosData (j : Fin 10) : PosInterval :=
  PosInterval.mk' (pm25Data j) (pm25Lower_nonneg j)

/-- Definitional unfolding of `pm25PosData`. -/
theorem pm25PosData_def (j : Fin 10) :
    pm25PosData j = PosInterval.mk' (pm25Data j) (pm25Lower_nonneg j) := rfl

@[simp, grind =] theorem coe_pm25PosData (j : Fin 10) : (pm25PosData j).1 = pm25Data j := rfl

/-! ### Exact Section 6 interval aggregations and numerical discrepancy verifications -/

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

/-- Exact sum of the ten lower PM2.5 bounds of `pm25Data`:
$\sum_{j=1}^{10} \underline{a}_j = 125.2$. -/
theorem sum_pm25Lower : ∑ j : Fin 10, (pm25Data j).fst = 125.2 := by
  rw [sum_fin10]
  norm_num [pm25Lower]

/-- Exact sum of the ten upper PM2.5 bounds of `pm25Data`:
$\sum_{j=1}^{10} \overline{a}_j = 159.2$. -/
theorem sum_pm25Upper : ∑ j : Fin 10, (pm25Data j).snd = 159.2 := by
  rw [sum_fin10]
  norm_num [pm25Upper]

/-- Exact interval arithmetic mean of the PM2.5 dataset:
$1\mathrm{PM}(\mathrm{pm25Data}) = [12.52, 15.92]$. -/
theorem arithmeticMean_pm25Data :
    arithmeticMean pm25Data = ⟨(12.52, 15.92), by norm_num⟩ := by
  ext
  · rw [fst_arithmeticMean, sum_pm25Lower]; norm_num
  · rw [snd_arithmeticMean, sum_pm25Upper]; norm_num

/-- Non-equality of `arithmeticMean pm25Data` (`[12.52, 15.92]`) with `[12.32, 15.92]`. -/
theorem arithmeticMean_pm25Data_ne_paper :
    arithmeticMean pm25Data ≠ ⟨(12.32, 15.92), by norm_num⟩ := by
  rw [arithmeticMean_pm25Data]
  intro h
  have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) h
  norm_num at hfst

/-- Exact optimistic (componentwise infimum) aggregation of the PM2.5 dataset:
$\mathrm{Inf}_{Lo}(\mathrm{pm25Data}) = [11.7, 14.9]$. -/
theorem latticeInf_pm25Data :
    latticeInf pm25Data = ⟨(11.7, 14.9), by norm_num⟩ := by
  ext
  · rw [fst_latticeInf, realMin_apply]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun i : Fin 10 ↦ (pm25Data i).fst) (Finset.mem_univ 1)).trans_eq
        (by norm_num [pm25Lower])
    · rw [Finset.le_inf'_iff]
      intro i _; fin_cases i <;> norm_num [pm25Lower]
  · rw [snd_latticeInf, realMin_apply]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun i : Fin 10 ↦ (pm25Data i).snd) (Finset.mem_univ 9)).trans_eq
        (by norm_num [pm25Upper])
    · rw [Finset.le_inf'_iff]
      intro i _; fin_cases i <;> norm_num [pm25Upper]

/-- Exact pessimistic (componentwise supremum) aggregation of the PM2.5 dataset:
$\mathrm{Sup}_{Lo}(\mathrm{pm25Data}) = [13.5, 17.2]$. -/
theorem latticeSup_pm25Data :
    latticeSup pm25Data = ⟨(13.5, 17.2), by norm_num⟩ := by
  ext
  · rw [fst_latticeSup, realMax_apply]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro i _; fin_cases i <;> norm_num [pm25Lower]
    · exact (show ({ fst := 13.5, snd := 17.2, fst_le_snd := _ } : NonemptyInterval ℝ).fst =
          (pm25Data 2).fst by norm_num [pm25Lower]).trans_le
        (Finset.le_sup' (fun i : Fin 10 ↦ (pm25Data i).fst) (Finset.mem_univ 2))
  · rw [snd_latticeSup, realMax_apply]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro i _; fin_cases i <;> norm_num [pm25Upper]
    · exact (show ({ fst := 13.5, snd := 17.2, fst_le_snd := _ } : NonemptyInterval ℝ).snd =
          (pm25Data 2).snd by norm_num [pm25Upper]).trans_le
        (Finset.le_sup' (fun i : Fin 10 ↦ (pm25Data i).snd) (Finset.mem_univ 2))

private lemma orderStatistic_eq_iff_card10 (k : Fin 10) (x : Fin 10 → ℝ) (v : ℝ) :
    TauCeti.orderStatistic k x = v ↔
      (k : ℕ) < (Finset.univ.filter fun i : Fin 10 ↦ x i ≤ v).card ∧
        (Finset.univ.filter fun i : Fin 10 ↦ x i < v).card ≤ (k : ℕ) := by
  rw [le_antisymm_iff, TauCeti.orderStatistic_le_iff, ← not_lt, TauCeti.orderStatistic_lt_iff,
    not_lt]

/-- Exact separable median of the PM2.5 dataset:
$\mathrm{Median}^*(\mathrm{pm25Data}) = [12.55, 15.9]$. -/
theorem separableMedian_pm25Data :
    separableMedian pm25Data = ⟨(12.55, 15.9), by norm_num⟩ := by
  ext
  · change ProbabilityTheory.centralSampleMedian pm25Lower = 12.55
    rw [ProbabilityTheory.centralSampleMedian_two_mul 5 pm25Lower]
    have h4 : TauCeti.orderStatistic (⟨5 - 1, by omega⟩ : Fin 10) pm25Lower = 12.3 := by
      rw [orderStatistic_eq_iff_card10]
      have hle : (Finset.univ.filter fun i : Fin 10 ↦ pm25Lower i ≤ 12.3) = {0, 1, 5, 8, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Lower]
      have hlt : (Finset.univ.filter fun i : Fin 10 ↦ pm25Lower i < 12.3) = {0, 1, 5, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Lower]
      rw [hle, hlt]; decide
    have h5 : TauCeti.orderStatistic (⟨5, by omega⟩ : Fin 10) pm25Lower = 12.8 := by
      rw [orderStatistic_eq_iff_card10]
      have hle : (Finset.univ.filter fun i : Fin 10 ↦ pm25Lower i ≤ 12.8) =
          {0, 1, 5, 6, 8, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Lower]
      have hlt : (Finset.univ.filter fun i : Fin 10 ↦ pm25Lower i < 12.8) = {0, 1, 5, 8, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Lower]
      rw [hle, hlt]; decide
    rw [h4, h5]; norm_num
  · change ProbabilityTheory.centralSampleMedian pm25Upper = 15.9
    rw [ProbabilityTheory.centralSampleMedian_two_mul 5 pm25Upper]
    have h4 : TauCeti.orderStatistic (⟨5 - 1, by omega⟩ : Fin 10) pm25Upper = 15.8 := by
      rw [orderStatistic_eq_iff_card10]
      have hle : (Finset.univ.filter fun i : Fin 10 ↦ pm25Upper i ≤ 15.8) = {0, 4, 5, 7, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Upper]
      have hlt : (Finset.univ.filter fun i : Fin 10 ↦ pm25Upper i < 15.8) = {0, 4, 5, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Upper]
      rw [hle, hlt]; decide
    have h5 : TauCeti.orderStatistic (⟨5, by omega⟩ : Fin 10) pm25Upper = 16.0 := by
      rw [orderStatistic_eq_iff_card10]
      have hle : (Finset.univ.filter fun i : Fin 10 ↦ pm25Upper i ≤ 16.0) =
          {0, 4, 5, 7, 8, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Upper]
      have hlt : (Finset.univ.filter fun i : Fin 10 ↦ pm25Upper i < 16.0) = {0, 4, 5, 7, 9} := by
        ext i; fin_cases i <;> norm_num [pm25Upper]
      rw [hle, hlt]; decide
    rw [h4, h5]; norm_num

/-- Non-equality of `separableMedian pm25Data` (`[12.55, 15.9]`) with `[12.3, 15.85]` on both lower
and upper endpoints. -/
theorem separableMedian_pm25Data_ne_paper :
    (separableMedian pm25Data).fst ≠ 12.3 ∧
      (separableMedian pm25Data).snd ≠ 15.85 ∧
      separableMedian pm25Data ≠ ⟨(12.3, 15.85), by norm_num⟩ := by
  rw [separableMedian_pm25Data]
  refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩
  have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) h
  norm_num at hfst

/-- Exact sum of squares of the ten lower PM2.5 bounds of `pm25Data`:
$\sum_{j=1}^{10} \underline{a}_j^2 = 1571.18$. -/
theorem sum_sq_pm25Lower : ∑ j : Fin 10, (pm25Data j).fst ^ 2 = 1571.18 := by
  rw [sum_fin10]
  norm_num [pm25Lower]

/-- Exact sum of squares of the ten upper PM2.5 bounds of `pm25Data`:
$\sum_{j=1}^{10} \overline{a}_j^2 = 2539.48$. -/
theorem sum_sq_pm25Upper : ∑ j : Fin 10, (pm25Data j).snd ^ 2 = 2539.48 := by
  rw [sum_fin10]
  norm_num [pm25Upper]

private lemma realNthRoot_two_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    realNthRoot 2 x = Real.sqrt x := by
  have h0 : 0 ≤ realNthRoot 2 x := realNthRoot_nonneg hx
  have hsq : (realNthRoot 2 x) ^ 2 = x := pow_realNthRoot_of_nonneg (by decide) hx
  conv_rhs => rw [← hsq, Real.sqrt_sq h0]

/-- Exact root mean square (`2PM`) of the PM2.5 dataset:
$2\mathrm{PM}(\mathrm{pm25Data}) = [\sqrt{1571.18 / 10}, \sqrt{2539.48 / 10}]$. -/
theorem rms_pm25Data :
    powerMean 2 (by decide) pm25Data =
      ⟨(Real.sqrt (1571.18 / 10), Real.sqrt (2539.48 / 10)),
        Real.sqrt_le_sqrt (by norm_num)⟩ := by
  have hpos : powerMean 2 (by decide) pm25Data = (posPowerMean 2 (by decide) pm25PosData).1 := rfl
  rw [hpos]
  rcases posPowerMean_endpoints (m := 2) (by decide) pm25PosData with ⟨hfst, hsnd⟩
  ext
  · rw [hfst, realPowerMean_apply]
    simp only [coe_pm25PosData]
    rw [sum_sq_pm25Lower]
    change realNthRoot 2 (1571.18 / (10 : ℝ)) = Real.sqrt (1571.18 / 10)
    exact realNthRoot_two_eq_sqrt (by norm_num)
  · rw [hsnd, realPowerMean_apply]
    simp only [coe_pm25PosData]
    rw [sum_sq_pm25Upper]
    change realNthRoot 2 (2539.48 / (10 : ℝ)) = Real.sqrt (2539.48 / 10)
    exact realNthRoot_two_eq_sqrt (by norm_num)

/-- Agreement of `posPowerMean 2` on `pm25PosData` with the exact RMS interval. -/
theorem posPowerMean_two_pm25PosData :
    (posPowerMean 2 (by decide) pm25PosData).1 =
      ⟨(Real.sqrt (1571.18 / 10), Real.sqrt (2539.48 / 10)),
        Real.sqrt_le_sqrt (by norm_num)⟩ :=
  rms_pm25Data

/-- Tight two-decimal enclosure for the exact RMS endpoints on `pm25Data`:
$12.53 < (2\mathrm{PM}(\mathrm{pm25Data})).\mathrm{fst} < 12.54$ and
$15.93 < (2\mathrm{PM}(\mathrm{pm25Data})).\mathrm{snd} < 15.94$. -/
theorem rms_pm25Data_bounds :
    (12.53 < (powerMean 2 (by decide) pm25Data).fst ∧
      (powerMean 2 (by decide) pm25Data).fst < 12.54) ∧
    (15.93 < (powerMean 2 (by decide) pm25Data).snd ∧
      (powerMean 2 (by decide) pm25Data).snd < 15.94) := by
  rw [rms_pm25Data]
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12.53)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12.54)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15.93)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15.94)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Non-equality of `powerMean 2 (by decide) pm25Data` with `[12.38, 16.03]` on both lower and
upper endpoints. -/
theorem rms_pm25Data_ne_paper :
    (powerMean 2 (by decide) pm25Data).fst ≠ 12.38 ∧
      (powerMean 2 (by decide) pm25Data).snd ≠ 16.03 ∧
      powerMean 2 (by decide) pm25Data ≠ ⟨(12.38, 16.03), by norm_num⟩ := by
  rcases rms_pm25Data_bounds with ⟨⟨hl1, _⟩, ⟨_, hu2⟩⟩
  refine ⟨by linarith, by linarith, fun h ↦ ?_⟩
  have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) h
  dsimp at hfst
  linarith

/-- Strict two-decimal bounds for the radicals $\sqrt{1527.34 / 10} \in (12.35, 12.36)$ and
$\sqrt{2559.91 / 10} \in (15.99, 16.00)$. -/
theorem paper_rms_radicands_ne_paper_decimals :
    (12.35 < Real.sqrt (1527.34 / 10) ∧ Real.sqrt (1527.34 / 10) < 12.36) ∧
      (15.99 < Real.sqrt (2559.91 / 10) ∧ Real.sqrt (2559.91 / 10) < 16.00) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12.35)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12.36)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15.99)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16.00)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Epistemic enclosure and comparative ordering on the PM2.5 dataset -/

/-- Epistemic enclosure on the PM2.5 dataset: for any true 10-day concentration trajectory
`x : Fin 10 → ℝ` with `x j ∈ pm25Data j` for every day `j`, the numerical mean, minimum, maximum,
median, and RMS of `x` belong to their respective aggregated intervals. -/
theorem epistemic_enclosure_pm25Data {x : Fin 10 → ℝ} (hx : ∀ j, x j ∈ pm25Data j) :
    realPowerMean 1 x ∈ arithmeticMean pm25Data ∧
      realMin x ∈ latticeInf pm25Data ∧
      realMax x ∈ latticeSup pm25Data ∧
      realMedian x ∈ separableMedian pm25Data ∧
      realPowerMean 2 x ∈ powerMean 2 (by decide) pm25Data := by
  refine ⟨realPowerMean_mem_powerMean le_rfl pm25Data hx, ?_, ?_, ?_,
    realPowerMean_mem_powerMean (by decide) pm25Data hx⟩
  · exact ⟨isOrderIncreasing_iff_forall_rel.mp isOrderIncreasing_realMin _ _ fun j ↦ (hx j).1,
      isOrderIncreasing_iff_forall_rel.mp isOrderIncreasing_realMin _ _ fun j ↦ (hx j).2⟩
  · exact ⟨isOrderIncreasing_iff_forall_rel.mp isOrderIncreasing_realMax _ _ fun j ↦ (hx j).1,
      isOrderIncreasing_iff_forall_rel.mp isOrderIncreasing_realMax _ _ fun j ↦ (hx j).2⟩
  · exact ⟨ProbabilityTheory.centralSampleMedian_mono fun j ↦ (hx j).1,
      ProbabilityTheory.centralSampleMedian_mono fun j ↦ (hx j).2⟩

/-- Comparative summary ordering on `pm25Data`: `latticeInf` and `latticeSup` provide optimistic
and pessimistic `latticeLe` bounds around `arithmeticMean`, `separableMedian`, and `powerMean 2`,
while `powerMean 2` strictly exceeds `arithmeticMean` on both endpoints. -/
theorem pm25Data_summary_ordering :
    latticeLe (latticeInf pm25Data) (arithmeticMean pm25Data) ∧
      latticeLe (latticeInf pm25Data) (separableMedian pm25Data) ∧
      latticeLe (latticeInf pm25Data) (powerMean 2 (by decide) pm25Data) ∧
      ((arithmeticMean pm25Data).fst < (powerMean 2 (by decide) pm25Data).fst ∧
        (arithmeticMean pm25Data).snd < (powerMean 2 (by decide) pm25Data).snd) ∧
      latticeLe (arithmeticMean pm25Data) (latticeSup pm25Data) ∧
      latticeLe (separableMedian pm25Data) (latticeSup pm25Data) ∧
      latticeLe (powerMean 2 (by decide) pm25Data) (latticeSup pm25Data) := by
  rcases rms_pm25Data_bounds with ⟨⟨hrl1, hrl2⟩, ⟨hru1, hru2⟩⟩
  rw [latticeInf_pm25Data, latticeSup_pm25Data, arithmeticMean_pm25Data, separableMedian_pm25Data]
  simp only [latticeLe_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2610_30138
