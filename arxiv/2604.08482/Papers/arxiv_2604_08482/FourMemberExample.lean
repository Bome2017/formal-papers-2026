module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torgeir Aambø, "Collective deterrence as a
   classification problem: Voting rules, deterrence credibility, and escalation risk",
   arXiv:2604.08482, https://arxiv.org/abs/2604.08482. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_08482/README.md.
-/

public import Papers.arxiv_2604_08482.FourMemberComputations
public import Papers.arxiv_2604_08482.RocAnalysis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Valued Four-Member Coalition Analysis and Section 5 Conclusions

This module bridges the exact rational and integer evaluations in `FourMemberEvaluators` and
`FourMemberComputations` to the real-valued measure-theoretic model in `Model` and `RocAnalysis`,
and formalizes the single-environment comparisons, summary-table comparisons, discrete-threshold
optimality analysis, Section 5 13-environment deterrence conclusions, and joint model non-vacuity
under standard Lean axioms.

## Main declarations

- **Rational-to-real bridges**: `schemeWeightsR`, `schemeWeightsR_nonneg`, `sum_schemeWeightsR`,
  `schemeWeightsR_unbiased`, `schemeWeightsR_dictator`, `poissonBinomialWeight_table1PUnit`,
  `poissonBinomialWeight_table1QUnit`, `retaliationProb_table1_eq_rat`,
  `escalationRisk_table1_eq_rat`, `youdenJ_table1_eq_rat`, `coalitionAuc_table1_eq_rat`,
  `youdenJMax_table1_eq_rat`.
- **Trapezoidal grid bridges**: `openGrid41`, `closedToOpenGrid42`,
  `retaliationTrapzArea_openGrid41_eq_rat`, `retaliationTrapzArea_openGrid41_eq_coalitionAuc_sub`,
  `retaliationTrapzArea_closedToOpenGrid42_eq_coalitionAuc`.
- **Single-environment comparisons**: `coalitionAuc_pair0_sym_eq`,
  `coalitionAuc_pair0_sym_bounds`, `coalitionAuc_pair0_le_unbiased`,
  `coalitionAuc_pair0_lt_unbiased_of_not_sym`, `coalitionAuc_pair0_dictator_lt`,
  `coalitionAuc_dictator_pair0`, `retaliationTrapzArea_dictator_pair0_openGrid41`,
  `coalitionAuc_pair2_gt_half`, `coalitionAuc_pair2_lt_pair0`, `coalitionAuc_pair2_sym_eq`,
  `coalitionAuc_pair2_le_unbiased`, `coalitionAuc_pair2_lt_unbiased_of_not_sym`,
  `coalitionAuc_pair2_dictator_lt`, `coalitionAuc_pair4_unbiased_lt_technology`,
  `coalitionAuc_pair4_unbiased_lt_geographical`, `coalitionAuc_pair4_lt_geographical`,
  `coalitionAuc_pair4_dictator_lt`, `coalitionAuc_pair7_lt_unbiased`,
  `coalitionAuc_pair7_dictator_lt`.
- **Real-valued summary statistics and discrete-threshold analysis**: `meanAucR`, `minAucR`,
  `maxAucR`, `meanTrapz41R`, `minTrapz41R`, `maxTrapz41R`, `meanYoudenJMaxR`, `minYoudenJMaxR`,
  `maxYoudenJMaxR`, `meanYoudenJAtIntR`, `meanYoudenJAtIntR_lt_two`,
  `meanYoudenJAtIntR_veto_lt_one`, `meanYoudenJAtIntR_dictator_eq`,
  `meanYoudenJAtIntR_technology_lt_unbiased_two`, `youdenJ_unbiased_two_eq_youdenJMax`,
  `youdenJ_technology_pair4_two_eq_youdenJMax`, `youdenJ_pair4_unbiased_lt_technology`,
  `youdenJ_twoBloc_pair0_two_lt_youdenJMax`, `youdenJ_veto_pair3_one_lt_youdenJMax`.
- **Section 5 conclusions and joint non-vacuity**: `avgRetaliation13`, `avgEscalation13`,
  `avgRetaliation13_eq_rat`, `avgEscalation13_eq_rat`, `avgRetaliation13_mem_Icc`,
  `avgEscalation13_mem_Icc`, `ninetyTwoPercent_le_deterrenceThreshold_iff`, and
  `joint_model_nonvacuous`.

## Source correspondence

- `3-ROC.tex` (Section 4.3 `ssec:the-example`): single-environment comparisons for Pairs 0, 2, 4,
  and 7.
- `3-ROC.tex` (Section 4.4 `table:AUC-statistics`): real-valued AUC and open-grid trapezoidal mean,
  min, max bridges, tight intervals, and strict comparisons across schemes.
- `3-ROC.tex` (Section 4.5 `table:J-statistics` and Remark 4.1): `youdenJMax` summary bridges,
  integer-threshold optimality (`τ = 2` vs `τ = 1`), and `youdenJ_pair4_unbiased_lt_technology` vs
  `meanYoudenJAtIntR_technology_lt_unbiased_two`.
- `4-conclusions.tex` (Section 5): `avgRetaliation13`, `avgEscalation13`, and
  `ninetyTwoPercent_le_deterrenceThreshold_iff`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2604_08482/Errata.lean` for
discrepancies between the exact values proved here and `3-ROC.tex`.
-/

namespace Papers.arxiv_2604_08482

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped BigOperators unitInterval ProbabilityTheory

/-! ### Rational-to-real bridges -/

section RationalToRealBridges

/-- Real-valued coalition weight vector for each `CoalitionScheme`, cast from `schemeWeightsQ`. -/
def schemeWeightsR (s : CoalitionScheme) : Fin 4 → ℝ :=
  fun i ↦ (schemeWeightsQ s i : ℝ)

/-- Unfolding formula for `schemeWeightsR`. -/
theorem schemeWeightsR_def (s : CoalitionScheme) (i : Fin 4) :
    schemeWeightsR s i = (schemeWeightsQ s i : ℝ) :=
  rfl

/-- Every scheme's real weights are nonnegative. -/
theorem schemeWeightsR_nonneg (s : CoalitionScheme) (i : Fin 4) :
    0 ≤ schemeWeightsR s i := by
  rw [schemeWeightsR_def]
  exact_mod_cast schemeWeightsQ_nonneg s i

/-- Every scheme's real weights sum to `4`. -/
theorem sum_schemeWeightsR (s : CoalitionScheme) :
    ∑ i : Fin 4, schemeWeightsR s i = 4 := by
  have h : (∑ i : Fin 4, schemeWeightsR s i) = ((∑ i : Fin 4, schemeWeightsQ s i : ℚ) : ℝ) := by
    simp only [schemeWeightsR_def]
    push_cast
    rfl
  rw [h, sum_schemeWeightsQ]
  norm_num

/-- Real weight vector of the `unbiased` scheme equals the constant `1` vector. -/
theorem schemeWeightsR_unbiased :
    schemeWeightsR .unbiased = fun _ ↦ 1 := by
  ext i
  rw [schemeWeightsR_def, schemeWeightsQ_eq_div_ten]
  have hz : ∀ j : Fin 4, schemeWeightsZ .unbiased j = 10 := by decide
  rw [hz i]
  norm_num

/-- Real weight vector of the `dictator` scheme equals `Pi.single 0 4`. -/
theorem schemeWeightsR_dictator :
    schemeWeightsR .dictator = Pi.single 0 4 := by
  ext i
  rw [schemeWeightsR_def, schemeWeightsQ_eq_div_ten]
  have hz : ∀ j : Fin 4, schemeWeightsZ .dictator j = if j = 0 then 40 else 0 := by decide
  rw [hz i]
  fin_cases i <;> simp
  norm_num

private lemma schemeWeightsR_eq_div_ten (s : CoalitionScheme) (i : Fin 4) :
    schemeWeightsR s i = (schemeWeightsZ s i : ℝ) / 10 := by
  rw [schemeWeightsR_def, schemeWeightsQ_eq_div_ten]
  push_cast
  rfl

private lemma sum_schemeWeightsR_subset_eq (s : CoalitionScheme) (S : Finset (Fin 4)) :
    ∑ i ∈ S, schemeWeightsR s i = ((∑ i ∈ S, schemeWeightsZ s i : ℕ) : ℝ) / 10 := by
  simp_rw [schemeWeightsR_eq_div_ten, ← Finset.sum_div]
  push_cast
  rfl

private lemma sum_schemeWeightsZ_subset_le (s : CoalitionScheme) (S : Finset (Fin 4)) :
    ∑ i ∈ S, schemeWeightsZ s i ≤ 40 :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans (sum_schemeWeightsZ s).le

private lemma poissonBinomialWeight_eq_voteSetProbQ {pQ : Fin 4 → ℚ} (pU : Fin 4 → unitInterval)
    (hp : ∀ i, (pU i : ℝ) = (pQ i : ℝ)) (S : Finset (Fin 4)) :
    (TauCeti.Probability.poissonBinomialWeight pU S : ℝ) = (voteSetProbQ pQ S : ℝ) := by
  rw [TauCeti.Probability.poissonBinomialWeight_def, voteSetProbQ_def]
  push_cast
  simp_rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hp]

/-- Real Poisson-binomial weight of `table1PUnit k` equals `(voteSetProbQ (table1PQ k).1 S : ℝ)`. -/
theorem poissonBinomialWeight_table1PUnit (k : Fin 14) (S : Finset (Fin 4)) :
    (TauCeti.Probability.poissonBinomialWeight (table1PUnit k) S : ℝ) =
      (voteSetProbQ (table1PQ k).1 S : ℝ) :=
  poissonBinomialWeight_eq_voteSetProbQ (table1PUnit k) (coe_table1PUnit k) S

/-- Real Poisson-binomial weight of `table1QUnit k` equals `(voteSetProbQ (table1PQ k).2 S : ℝ)`. -/
theorem poissonBinomialWeight_table1QUnit (k : Fin 14) (S : Finset (Fin 4)) :
    (TauCeti.Probability.poissonBinomialWeight (table1QUnit k) S : ℝ) =
      (voteSetProbQ (table1PQ k).2 S : ℝ) :=
  poissonBinomialWeight_eq_voteSetProbQ (table1QUnit k) (coe_table1QUnit k) S

private lemma retaliationProb_rat_eq (wQ pQ : Fin 4 → ℚ) (pU : Fin 4 → unitInterval)
    (hp : ∀ i, (pU i : ℝ) = (pQ i : ℝ)) (tauQ : ℚ) :
    retaliationProb (fun i ↦ (wQ i : ℝ)) pU (tauQ : ℝ) =
      (retaliationProbQ wQ pQ tauQ : ℝ) := by
  rw [retaliationProb_eq_sum_poissonBinomialWeight, retaliationProbQ_def]
  push_cast
  have hfilt :
      Finset.univ.filter (fun S : Finset (Fin 4) ↦ (tauQ : ℝ) ≤ ∑ i ∈ S, (wQ i : ℝ)) =
        Finset.univ.filter (fun S : Finset (Fin 4) ↦ tauQ ≤ coalitionScoreQ wQ S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hscore : ∑ i ∈ S, (wQ i : ℝ) = (coalitionScoreQ wQ S : ℝ) := by
      rw [coalitionScoreQ_def]
      push_cast
      rfl
    rw [hscore]
    exact Rat.cast_le
  rw [hfilt]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  exact poissonBinomialWeight_eq_voteSetProbQ pU hp S

/-- `retaliationProb` on `schemeWeightsR s`, `table1PUnit k`, and rational threshold `(tauQ : ℝ)`
equals `(retaliationProbQ (schemeWeightsQ s) (table1PQ k).1 tauQ : ℝ)`. -/
theorem retaliationProb_table1_eq_rat (s : CoalitionScheme) (k : Fin 14) (tauQ : ℚ) :
    retaliationProb (schemeWeightsR s) (table1PUnit k) (tauQ : ℝ) =
      (retaliationProbQ (schemeWeightsQ s) (table1PQ k).1 tauQ : ℝ) :=
  retaliationProb_rat_eq (schemeWeightsQ s) (table1PQ k).1 (table1PUnit k)
    (coe_table1PUnit k) tauQ

/-- `escalationRisk` on `schemeWeightsR s`, `table1QUnit k`, and rational threshold `(tauQ : ℝ)`
equals `(retaliationProbQ (schemeWeightsQ s) (table1PQ k).2 tauQ : ℝ)`. -/
theorem escalationRisk_table1_eq_rat (s : CoalitionScheme) (k : Fin 14) (tauQ : ℚ) :
    escalationRisk (schemeWeightsR s) (table1QUnit k) (tauQ : ℝ) =
      (retaliationProbQ (schemeWeightsQ s) (table1PQ k).2 tauQ : ℝ) :=
  retaliationProb_rat_eq (schemeWeightsQ s) (table1PQ k).2 (table1QUnit k)
    (coe_table1QUnit k) tauQ

/-- `youdenJ` on `schemeWeightsR s`, `table1PUnit k`, `table1QUnit k`, and `(tauQ : ℝ)` equals
`(youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 tauQ : ℝ)`. -/
theorem youdenJ_table1_eq_rat (s : CoalitionScheme) (k : Fin 14) (tauQ : ℚ) :
    youdenJ (schemeWeightsR s) (table1PUnit k) (table1QUnit k) (tauQ : ℝ) =
      (youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 tauQ : ℝ) := by
  rw [youdenJ_def, youdenJQ_def, retaliationProb_table1_eq_rat, escalationRisk_table1_eq_rat]
  push_cast
  rfl

private lemma coalitionAuc_rat_eq (wQ pQ qQ : Fin 4 → ℚ) (pU qU : Fin 4 → unitInterval)
    (hp : ∀ i, (pU i : ℝ) = (pQ i : ℝ)) (hq : ∀ i, (qU i : ℝ) = (qQ i : ℝ)) :
    coalitionAuc (fun i ↦ (wQ i : ℝ)) pU qU = (weightedScoreAucQ wQ pQ qQ : ℝ) := by
  rw [coalitionAuc_eq_sum_poissonBinomialWeight, weightedScoreAucQ_def]
  push_cast
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₀ _ ↦ ?_
  rw [poissonBinomialWeight_eq_voteSetProbQ pU hp S₁,
    poissonBinomialWeight_eq_voteSetProbQ qU hq S₀]
  congr 1
  have h1 : ∑ i ∈ S₁, (wQ i : ℝ) = (coalitionScoreQ wQ S₁ : ℝ) := by
    rw [coalitionScoreQ_def]
    push_cast
    rfl
  have h0 : ∑ i ∈ S₀, (wQ i : ℝ) = (coalitionScoreQ wQ S₀ : ℝ) := by
    rw [coalitionScoreQ_def]
    push_cast
    rfl
  rw [h1, h0]
  rcases lt_trichotomy (coalitionScoreQ wQ S₀) (coalitionScoreQ wQ S₁) with hlt | heq | hgt
  · have hltr : (coalitionScoreQ wQ S₀ : ℝ) < (coalitionScoreQ wQ S₁ : ℝ) :=
      Rat.cast_lt.mpr hlt
    rw [rocIndicator_of_lt hltr, rocKernelQ_def, ite_eq_left hlt]
    norm_num
  · rw [heq, rocIndicator_self, rocKernelQ_def]
    simp
  · have hgtr : (coalitionScoreQ wQ S₁ : ℝ) < (coalitionScoreQ wQ S₀ : ℝ) :=
      Rat.cast_lt.mpr hgt
    rw [rocIndicator_of_gt hgtr, rocKernelQ_def, ite_eq_right (not_lt_of_gt hgt),
      ite_eq_right (ne_of_gt hgt)]
    norm_num

/-- `coalitionAuc` on `schemeWeightsR s`, `table1PUnit k`, and `table1QUnit k` equals
`(weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ)`. -/
theorem coalitionAuc_table1_eq_rat (s : CoalitionScheme) (k : Fin 14) :
    coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k) =
      (weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ) :=
  coalitionAuc_rat_eq (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2
    (table1PUnit k) (table1QUnit k) (coe_table1PUnit k) (coe_table1QUnit k)

/-- `youdenJMax` on `schemeWeightsR s`, `table1PUnit k`, and `table1QUnit k` equals
`(youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ)`. -/
theorem youdenJMax_table1_eq_rat (s : CoalitionScheme) (k : Fin 14) :
    youdenJMax (schemeWeightsR s) (table1PUnit k) (table1QUnit k) =
      (youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ) := by
  rw [youdenJMax_def, youdenJMaxQ_def, Rat.cast_max]
  congr 1
  · norm_num
  · have hterm : ∀ S : Finset (Fin 4),
        youdenJ (schemeWeightsR s) (table1PUnit k) (table1QUnit k)
            (∑ i ∈ S, schemeWeightsR s i) =
          (youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2
            (coalitionScoreQ (schemeWeightsQ s) S) : ℝ) := by
      intro S
      have hs : ∑ i ∈ S, schemeWeightsR s i = (coalitionScoreQ (schemeWeightsQ s) S : ℝ) := by
        rw [coalitionScoreQ_def]
        simp only [schemeWeightsR_def]
        push_cast
        rfl
      rw [hs, youdenJ_table1_eq_rat]
    simp_rw [hterm]
    have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
    exact (Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ)
      (fun _ _ ↦ hmono.map_max)).symm

/-- Uniform 41-point threshold grid `0, 0.1, ..., 4.0` on `[0, 4]`. -/
def openGrid41 : Fin 41 → ℝ :=
  fun j ↦ (j : ℝ) / 10

/-- Unfolding formula for `openGrid41`. -/
theorem openGrid41_def (j : Fin 41) :
    openGrid41 j = (j : ℝ) / 10 :=
  rfl

/-- `openGrid41` is strictly increasing. -/
theorem openGrid41_strictMono : StrictMono openGrid41 := by
  intro a b hab
  rw [openGrid41_def, openGrid41_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)

/-- Uniform 42-point threshold grid `0, 0.1, ..., 4.1` covering `[0, 4.1)` on `[0, 4]`. -/
def closedToOpenGrid42 : Fin 42 → ℝ :=
  fun j ↦ (j : ℝ) / 10

/-- Unfolding formula for `closedToOpenGrid42`. -/
theorem closedToOpenGrid42_def (j : Fin 42) :
    closedToOpenGrid42 j = (j : ℝ) / 10 :=
  rfl

/-- `closedToOpenGrid42` is strictly increasing. -/
theorem closedToOpenGrid42_strictMono : StrictMono closedToOpenGrid42 := by
  intro a b hab
  rw [closedToOpenGrid42_def, closedToOpenGrid42_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)

/-- `retaliationTrapzArea` on `openGrid41` equals `(openGridTrapz41Q ... : ℝ)`. -/
theorem retaliationTrapzArea_openGrid41_eq_rat (s : CoalitionScheme) (k : Fin 14) :
    retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41 =
      (openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ) := by
  rw [retaliationTrapzArea_def, openGridTrapz41Q_def]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcs : openGrid41 j.castSucc = (((j.castSucc : ℕ) / 10 : ℚ) : ℝ) := by
    rw [openGrid41_def]
    push_cast
    rfl
  have hsc : openGrid41 j.succ = (((j.succ : ℕ) / 10 : ℚ) : ℝ) := by
    rw [openGrid41_def]
    push_cast
    rfl
  rw [hcs, hsc, retaliationProb_table1_eq_rat, retaliationProb_table1_eq_rat,
    escalationRisk_table1_eq_rat, escalationRisk_table1_eq_rat]

private lemma openGrid_sep_aux (s : CoalitionScheme) (j : ℕ) (S₁ S₀ : Finset (Fin 4))
    (hx₁ : (j : ℝ) / 10 ≤ ∑ i ∈ S₁, schemeWeightsR s i)
    (hx₂ : ∑ i ∈ S₁, schemeWeightsR s i < ((j + 1 : ℕ) : ℝ) / 10)
    (hy₁ : (j : ℝ) / 10 ≤ ∑ i ∈ S₀, schemeWeightsR s i)
    (hy₂ : ∑ i ∈ S₀, schemeWeightsR s i < ((j + 1 : ℕ) : ℝ) / 10) :
    ∑ i ∈ S₁, schemeWeightsR s i = ∑ i ∈ S₀, schemeWeightsR s i := by
  rw [sum_schemeWeightsR_subset_eq] at hx₁ hx₂
  rw [sum_schemeWeightsR_subset_eq] at hy₁ hy₂
  rw [sum_schemeWeightsR_subset_eq, sum_schemeWeightsR_subset_eq]
  have hn1_ge : j ≤ ∑ i ∈ S₁, schemeWeightsZ s i := by
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).mp hx₁
  have hn1_lt : ∑ i ∈ S₁, schemeWeightsZ s i < j + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).mp hx₂
  have hn0_ge : j ≤ ∑ i ∈ S₀, schemeWeightsZ s i := by
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).mp hy₁
  have hn0_lt : ∑ i ∈ S₀, schemeWeightsZ s i < j + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).mp hy₂
  have heq : ∑ i ∈ S₁, schemeWeightsZ s i = ∑ i ∈ S₀, schemeWeightsZ s i := by omega
  rw [heq]

/-- `retaliationTrapzArea` on `openGrid41` equals `coalitionAuc` minus the terminal triangle
`(1 / 2) * R(4) * F(4)`. -/
theorem retaliationTrapzArea_openGrid41_eq_coalitionAuc_sub (s : CoalitionScheme) (k : Fin 14) :
    retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41 =
      coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k) -
        (1 / 2 : ℝ) * retaliationProb (schemeWeightsR s) (table1PUnit k) 4 *
          escalationRisk (schemeWeightsR s) (table1QUnit k) 4 := by
  have ht0 : openGrid41 0 = 0 := by
    rw [openGrid41_def]
    norm_num
  have htm : openGrid41 (Fin.last 40) = ∑ i, schemeWeightsR s i := by
    rw [openGrid41_def, sum_schemeWeightsR]
    norm_num
  have hsep : ∀ (j : Fin 40) (S₁ S₀ : Finset (Fin 4)),
      openGrid41 j.castSucc ≤ ∑ i ∈ S₁, schemeWeightsR s i →
      ∑ i ∈ S₁, schemeWeightsR s i < openGrid41 j.succ →
      openGrid41 j.castSucc ≤ ∑ i ∈ S₀, schemeWeightsR s i →
      ∑ i ∈ S₀, schemeWeightsR s i < openGrid41 j.succ →
      ∑ i ∈ S₁, schemeWeightsR s i = ∑ i ∈ S₀, schemeWeightsR s i := by
    intro j S₁ S₀ hx₁ hx₂ hy₁ hy₂
    simp only [openGrid41_def, Fin.val_castSucc, Fin.val_succ] at hx₁ hx₂ hy₁ hy₂
    exact openGrid_sep_aux s j.val S₁ S₀ hx₁ hx₂ hy₁ hy₂
  have hmain := retaliationTrapzArea_eq_coalitionAuc_sub_sum (schemeWeightsR_nonneg s)
    (table1PUnit k) (table1QUnit k) openGrid41 openGrid41_strictMono ht0 htm hsep
  rwa [sum_schemeWeightsR] at hmain

/-- `retaliationTrapzArea` on `closedToOpenGrid42` equals `coalitionAuc` exactly. -/
theorem retaliationTrapzArea_closedToOpenGrid42_eq_coalitionAuc
    (s : CoalitionScheme) (k : Fin 14) :
    retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) closedToOpenGrid42 =
      coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k) := by
  have hcov : ∀ S : Finset (Fin 4),
      closedToOpenGrid42 0 ≤ ∑ i ∈ S, schemeWeightsR s i ∧
      ∑ i ∈ S, schemeWeightsR s i < closedToOpenGrid42 (Fin.last 41) := by
    intro S
    rw [closedToOpenGrid42_def, closedToOpenGrid42_def]
    refine ⟨?_, ?_⟩
    · simp only [Fin.val_zero, Nat.cast_zero, zero_div]
      exact Finset.sum_nonneg fun i _ ↦ schemeWeightsR_nonneg s i
    · have hle : ∑ i ∈ S, schemeWeightsR s i ≤ ∑ i : Fin 4, schemeWeightsR s i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ ↦ schemeWeightsR_nonneg s i
      rw [sum_schemeWeightsR] at hle
      have h41 : (4 : ℝ) < ((Fin.last 41 : Fin 42) : ℝ) / 10 := by norm_num
      exact lt_of_le_of_lt hle h41
  have hsep : ∀ (j : Fin 41) (S₁ S₀ : Finset (Fin 4)),
      closedToOpenGrid42 j.castSucc ≤ ∑ i ∈ S₁, schemeWeightsR s i →
      ∑ i ∈ S₁, schemeWeightsR s i < closedToOpenGrid42 j.succ →
      closedToOpenGrid42 j.castSucc ≤ ∑ i ∈ S₀, schemeWeightsR s i →
      ∑ i ∈ S₀, schemeWeightsR s i < closedToOpenGrid42 j.succ →
      ∑ i ∈ S₁, schemeWeightsR s i = ∑ i ∈ S₀, schemeWeightsR s i := by
    intro j S₁ S₀ hx₁ hx₂ hy₁ hy₂
    simp only [closedToOpenGrid42_def, Fin.val_castSucc, Fin.val_succ] at hx₁ hx₂ hy₁ hy₂
    exact openGrid_sep_aux s j.val S₁ S₀ hx₁ hx₂ hy₁ hy₂
  exact retaliationTrapzArea_eq_coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k)
    closedToOpenGrid42 closedToOpenGrid42_strictMono hcov hsep

end RationalToRealBridges

/-! ### Section 4.3 single-environment comparisons -/

section SingleEnvironmentComparisons

private lemma coalitionAuc_table1_eq_fast (s : CoalitionScheme) (k : Fin 14) :
    coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k) =
      (((fastStats (schemeWeightsZ s) (table1PZ k) (table1QZ k)).1 : ℕ) : ℝ) /
        (2 * 100 ^ 8) := by
  have hw : ∑ i : Fin 4, schemeWeightsZ s i ≤ 40 := (sum_schemeWeightsZ s).le
  have hq : weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 =
      ((aucNum (schemeWeightsZ s) (table1PZ k) (table1QZ k) : ℕ) : ℚ) / (2 * 100 ^ 8) := by
    have hfun : schemeWeightsQ s = fun i ↦ (schemeWeightsZ s i : ℚ) / 10 :=
      funext (schemeWeightsQ_eq_div_ten s)
    rw [hfun, table1PQ_def]
    exact weightedScoreAucQ_eq_aucNum hw (table1PZ_le_100 k) (table1QZ_le_100 k)
  rw [coalitionAuc_table1_eq_rat, hq,
    fastStats_eq hw (table1PZ_le_100 k) (table1QZ_le_100 k)]
  push_cast
  rfl

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`, `p = 0.85`, `q = 0.05`), `unbiased`,
`technology`, and `twoBloc` all achieve exact `coalitionAuc = 7982053 / 8000000`. -/
theorem coalitionAuc_pair0_sym_eq (s : CoalitionScheme)
    (hs : s = .unbiased ∨ s = .technology ∨ s = .twoBloc) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 0) (table1QUnit 0) = 7982053 / 8000000 := by
  rw [coalitionAuc_table1_eq_fast]
  have hnum : (fastStats (schemeWeightsZ s) (table1PZ 0) (table1QZ 0)).1 =
      19955132500000000 := by
    rcases hs with rfl | rfl | rfl <;> decide
  rw [hnum]
  norm_num

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`, `p = 0.85`, `q = 0.05`), `unbiased`,
`technology`, and `twoBloc` all achieve `coalitionAuc ∈ [0.9977, 0.9978]`. -/
theorem coalitionAuc_pair0_sym_bounds (s : CoalitionScheme)
    (hs : s = .unbiased ∨ s = .technology ∨ s = .twoBloc) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 0) (table1QUnit 0) ∈
      Set.Icc (9977 / 10000 : ℝ) (9978 / 10000) := by
  rw [coalitionAuc_pair0_sym_eq s hs]
  norm_num

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`), `unbiased`, `technology`, and
`twoBloc` attain the maximum `coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair0_le_unbiased (s : CoalitionScheme) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 0) (table1QUnit 0) ≤
      coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 0) (table1QUnit 0) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hle : ∀ s' : CoalitionScheme,
      (fastStats (schemeWeightsZ s') (table1PZ 0) (table1QZ 0)).1 ≤
        (fastStats (schemeWeightsZ .unbiased) (table1PZ 0) (table1QZ 0)).1 := by decide
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle s)) (by norm_num)

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`), every scheme outside the symmetric
trio `{unbiased, technology, twoBloc}` has strictly smaller `coalitionAuc` than `unbiased`. -/
theorem coalitionAuc_pair0_lt_unbiased_of_not_sym (s : CoalitionScheme)
    (h1 : s ≠ .unbiased) (h2 : s ≠ .technology) (h3 : s ≠ .twoBloc) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 0) (table1QUnit 0) <
      coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 0) (table1QUnit 0) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .unbiased → s' ≠ .technology → s' ≠ .twoBloc →
      (fastStats (schemeWeightsZ s') (table1PZ 0) (table1QZ 0)).1 <
        (fastStats (schemeWeightsZ .unbiased) (table1PZ 0) (table1QZ 0)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s h1 h2 h3)) (by norm_num)

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`), `dictator` has strictly the lowest
`coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair0_dictator_lt (s : CoalitionScheme) (hs : s ≠ .dictator) :
    coalitionAuc (schemeWeightsR .dictator) (table1PUnit 0) (table1QUnit 0) <
      coalitionAuc (schemeWeightsR s) (table1PUnit 0) (table1QUnit 0) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .dictator →
      (fastStats (schemeWeightsZ .dictator) (table1PZ 0) (table1QZ 0)).1 <
        (fastStats (schemeWeightsZ s') (table1PZ 0) (table1QZ 0)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s hs)) (by norm_num)

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`), `coalitionAuc` of `dictator` equals
`9 / 10` (`0.9`). -/
theorem coalitionAuc_dictator_pair0 :
    coalitionAuc (schemeWeightsR .dictator) (table1PUnit 0) (table1QUnit 0) = 9 / 10 := by
  rw [schemeWeightsR_dictator, coalitionAuc_single 0 (by norm_num) (table1PUnit 0) (table1QUnit 0),
    coe_table1PUnit, coe_table1QUnit, table1PQ_fst_apply, table1PQ_snd_apply]
  have hp0 : table1PZ 0 0 = 85 := by decide
  have hq0 : table1QZ 0 0 = 5 := by decide
  rw [hp0, hq0]
  norm_num

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`), the open-grid trapezoidal AUC of
`dictator` on `openGrid41` equals `703 / 800` (`0.87875`). -/
theorem retaliationTrapzArea_dictator_pair0_openGrid41 :
    retaliationTrapzArea (schemeWeightsR .dictator) (table1PUnit 0) (table1QUnit 0)
      openGrid41 = 703 / 800 := by
  rw [retaliationTrapzArea_openGrid41_eq_rat]
  have hd : schemeWeightsQ .dictator = dictatorWeightsQ := funext (by decide)
  rw [hd, openGridTrapz41Q_dictator_pair0]
  norm_num

/-- On the lower-resolve symmetric baseline (`table1PUnit 2`, `table1QUnit 2`, `p = 0.60`,
`q = 0.20`), every scheme outperforms random guessing (`1 / 2 < coalitionAuc`). -/
theorem coalitionAuc_pair2_gt_half (s : CoalitionScheme) :
    (1 / 2 : ℝ) < coalitionAuc (schemeWeightsR s) (table1PUnit 2) (table1QUnit 2) := by
  rw [coalitionAuc_table1_eq_fast]
  have hgt : ∀ s' : CoalitionScheme,
      100 ^ 8 < (fastStats (schemeWeightsZ s') (table1PZ 2) (table1QZ 2)).1 := by decide
  have hr : (100 ^ 8 : ℝ) < ((fastStats (schemeWeightsZ s) (table1PZ 2) (table1QZ 2)).1 : ℝ) := by
    exact_mod_cast hgt s
  have hhalf : (1 / 2 : ℝ) = (100 ^ 8 : ℝ) / (2 * 100 ^ 8) := by norm_num
  rw [hhalf]
  exact div_lt_div_of_pos_right hr (by norm_num)

/-- Across all seven schemes, `coalitionAuc` on the lower-resolve symmetric baseline
(`table1PUnit 2`, `table1QUnit 2`) is strictly smaller than on the high-resolve baseline
(`table1PUnit 0`, `table1QUnit 0`). -/
theorem coalitionAuc_pair2_lt_pair0 (s : CoalitionScheme) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 2) (table1QUnit 2) <
      coalitionAuc (schemeWeightsR s) (table1PUnit 0) (table1QUnit 0) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme,
      (fastStats (schemeWeightsZ s') (table1PZ 2) (table1QZ 2)).1 <
        (fastStats (schemeWeightsZ s') (table1PZ 0) (table1QZ 0)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s)) (by norm_num)

/-- On the lower-resolve symmetric baseline (`table1PUnit 2`, `table1QUnit 2`), `unbiased`,
`technology`, and `twoBloc` all achieve exact `coalitionAuc = 27481 / 31250`. -/
theorem coalitionAuc_pair2_sym_eq (s : CoalitionScheme)
    (hs : s = .unbiased ∨ s = .technology ∨ s = .twoBloc) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 2) (table1QUnit 2) = 27481 / 31250 := by
  rw [coalitionAuc_table1_eq_fast]
  have hnum : (fastStats (schemeWeightsZ s) (table1PZ 2) (table1QZ 2)).1 =
      17587840000000000 := by
    rcases hs with rfl | rfl | rfl <;> decide
  rw [hnum]
  norm_num

/-- On the lower-resolve symmetric baseline (`table1PUnit 2`, `table1QUnit 2`), `unbiased`,
`technology`, and `twoBloc` attain the maximum `coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair2_le_unbiased (s : CoalitionScheme) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 2) (table1QUnit 2) ≤
      coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 2) (table1QUnit 2) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hle : ∀ s' : CoalitionScheme,
      (fastStats (schemeWeightsZ s') (table1PZ 2) (table1QZ 2)).1 ≤
        (fastStats (schemeWeightsZ .unbiased) (table1PZ 2) (table1QZ 2)).1 := by decide
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle s)) (by norm_num)

/-- On the lower-resolve symmetric baseline (`table1PUnit 2`, `table1QUnit 2`), every scheme
outside `{unbiased, technology, twoBloc}` has strictly smaller `coalitionAuc` than `unbiased`. -/
theorem coalitionAuc_pair2_lt_unbiased_of_not_sym (s : CoalitionScheme)
    (h1 : s ≠ .unbiased) (h2 : s ≠ .technology) (h3 : s ≠ .twoBloc) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 2) (table1QUnit 2) <
      coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 2) (table1QUnit 2) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .unbiased → s' ≠ .technology → s' ≠ .twoBloc →
      (fastStats (schemeWeightsZ s') (table1PZ 2) (table1QZ 2)).1 <
        (fastStats (schemeWeightsZ .unbiased) (table1PZ 2) (table1QZ 2)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s h1 h2 h3)) (by norm_num)

/-- On the lower-resolve symmetric baseline (`table1PUnit 2`, `table1QUnit 2`), `dictator` has
strictly the lowest `coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair2_dictator_lt (s : CoalitionScheme) (hs : s ≠ .dictator) :
    coalitionAuc (schemeWeightsR .dictator) (table1PUnit 2) (table1QUnit 2) <
      coalitionAuc (schemeWeightsR s) (table1PUnit 2) (table1QUnit 2) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .dictator →
      (fastStats (schemeWeightsZ .dictator) (table1PZ 2) (table1QZ 2)).1 <
        (fastStats (schemeWeightsZ s') (table1PZ 2) (table1QZ 2)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s hs)) (by norm_num)

/-- On environment index 4 (`table1PUnit 4`, `table1QUnit 4`, aligned decreasing probabilities),
`technology` strictly outperforms `unbiased` on `coalitionAuc`. -/
theorem coalitionAuc_pair4_unbiased_lt_technology :
    coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 4) (table1QUnit 4) <
      coalitionAuc (schemeWeightsR .technology) (table1PUnit 4) (table1QUnit 4) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have h1 : (fastStats (schemeWeightsZ .unbiased) (table1PZ 4) (table1QZ 4)).1 =
      18550111250000000 := by decide
  have h2 : (fastStats (schemeWeightsZ .technology) (table1PZ 4) (table1QZ 4)).1 =
      19224740000000000 := by decide
  rw [h1, h2]
  norm_num

/-- On environment index 4 (`table1PUnit 4`, `table1QUnit 4`, aligned decreasing probabilities),
`geographical` strictly outperforms `unbiased` on `coalitionAuc`. -/
theorem coalitionAuc_pair4_unbiased_lt_geographical :
    coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 4) (table1QUnit 4) <
      coalitionAuc (schemeWeightsR .geographical) (table1PUnit 4) (table1QUnit 4) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have h1 : (fastStats (schemeWeightsZ .unbiased) (table1PZ 4) (table1QZ 4)).1 =
      18550111250000000 := by decide
  have h2 : (fastStats (schemeWeightsZ .geographical) (table1PZ 4) (table1QZ 4)).1 =
      19333730750000000 := by decide
  rw [h1, h2]
  norm_num

/-- On environment index 4 (`table1PUnit 4`, `table1QUnit 4`), `geographical` strictly maximizes
`coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair4_lt_geographical (s : CoalitionScheme) (hs : s ≠ .geographical) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 4) (table1QUnit 4) <
      coalitionAuc (schemeWeightsR .geographical) (table1PUnit 4) (table1QUnit 4) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .geographical →
      (fastStats (schemeWeightsZ s') (table1PZ 4) (table1QZ 4)).1 <
        (fastStats (schemeWeightsZ .geographical) (table1PZ 4) (table1QZ 4)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s hs)) (by norm_num)

/-- On environment index 4 (`table1PUnit 4`, `table1QUnit 4`), `dictator` has strictly the lowest
`coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair4_dictator_lt (s : CoalitionScheme) (hs : s ≠ .dictator) :
    coalitionAuc (schemeWeightsR .dictator) (table1PUnit 4) (table1QUnit 4) <
      coalitionAuc (schemeWeightsR s) (table1PUnit 4) (table1QUnit 4) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .dictator →
      (fastStats (schemeWeightsZ .dictator) (table1PZ 4) (table1QZ 4)).1 <
        (fastStats (schemeWeightsZ s') (table1PZ 4) (table1QZ 4)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s hs)) (by norm_num)

/-- On environment index 7 (`table1PUnit 7`, `table1QUnit 7`, misaligned increasing probabilities),
`unbiased` strictly maximizes `coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair7_lt_unbiased (s : CoalitionScheme) (hs : s ≠ .unbiased) :
    coalitionAuc (schemeWeightsR s) (table1PUnit 7) (table1QUnit 7) <
      coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 7) (table1QUnit 7) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .unbiased →
      (fastStats (schemeWeightsZ s') (table1PZ 7) (table1QZ 7)).1 <
        (fastStats (schemeWeightsZ .unbiased) (table1PZ 7) (table1QZ 7)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s hs)) (by norm_num)

/-- On environment index 7 (`table1PUnit 7`, `table1QUnit 7`), `dictator` has strictly the lowest
`coalitionAuc` among all seven schemes. -/
theorem coalitionAuc_pair7_dictator_lt (s : CoalitionScheme) (hs : s ≠ .dictator) :
    coalitionAuc (schemeWeightsR .dictator) (table1PUnit 7) (table1QUnit 7) <
      coalitionAuc (schemeWeightsR s) (table1PUnit 7) (table1QUnit 7) := by
  rw [coalitionAuc_table1_eq_fast, coalitionAuc_table1_eq_fast]
  have hlt : ∀ s' : CoalitionScheme, s' ≠ .dictator →
      (fastStats (schemeWeightsZ .dictator) (table1PZ 7) (table1QZ 7)).1 <
        (fastStats (schemeWeightsZ s') (table1PZ 7) (table1QZ 7)).1 := by decide
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hlt s hs)) (by norm_num)

end SingleEnvironmentComparisons

/-! ### Real-valued summary statistics and comparisons -/

section RealSummaryStatistics

/-- Real-valued mean tie-adjusted Mann–Whitney AUC of scheme `s` across the 14 environments. -/
def meanAucR (s : CoalitionScheme) : ℝ :=
  (∑ k : Fin 14, coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) / 14

/-- Unfolding formula for `meanAucR`. -/
theorem meanAucR_def (s : CoalitionScheme) :
    meanAucR s =
      (∑ k : Fin 14, coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) / 14 := rfl

/-- Real-valued minimum tie-adjusted Mann–Whitney AUC of scheme `s` across the 14 environments. -/
def minAucR (s : CoalitionScheme) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin 14 ↦ coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k))

/-- Unfolding formula for `minAucR`. -/
theorem minAucR_def (s : CoalitionScheme) :
    minAucR s = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦ coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) := rfl

/-- Real-valued maximum tie-adjusted Mann–Whitney AUC of scheme `s` across the 14 environments. -/
def maxAucR (s : CoalitionScheme) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin 14 ↦ coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k))

/-- Unfolding formula for `maxAucR`. -/
theorem maxAucR_def (s : CoalitionScheme) :
    maxAucR s = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦ coalitionAuc (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) := rfl

/-- Real-valued mean 41-point open-grid trapezoidal AUC of scheme `s` across the 14 environments. -/
def meanTrapz41R (s : CoalitionScheme) : ℝ :=
  (∑ k : Fin 14,
    retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41) / 14

/-- Unfolding formula for `meanTrapz41R`. -/
theorem meanTrapz41R_def (s : CoalitionScheme) :
    meanTrapz41R s = (∑ k : Fin 14,
      retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41) /
      14 := rfl

/-- Real-valued minimum 41-point open-grid trapezoidal AUC of scheme `s`. -/
def minTrapz41R (s : CoalitionScheme) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin 14 ↦
      retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41)

/-- Unfolding formula for `minTrapz41R`. -/
theorem minTrapz41R_def (s : CoalitionScheme) :
    minTrapz41R s = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41) := rfl

/-- Real-valued maximum 41-point open-grid trapezoidal AUC of scheme `s`. -/
def maxTrapz41R (s : CoalitionScheme) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin 14 ↦
      retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41)

/-- Unfolding formula for `maxTrapz41R`. -/
theorem maxTrapz41R_def (s : CoalitionScheme) :
    maxTrapz41R s = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (schemeWeightsR s) (table1PUnit k) (table1QUnit k) openGrid41) := rfl

/-- Real-valued mean maximum Youden's `J` statistic of scheme `s` across the 14 environments. -/
def meanYoudenJMaxR (s : CoalitionScheme) : ℝ :=
  (∑ k : Fin 14, youdenJMax (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) / 14

/-- Unfolding formula for `meanYoudenJMaxR`. -/
theorem meanYoudenJMaxR_def (s : CoalitionScheme) :
    meanYoudenJMaxR s =
      (∑ k : Fin 14, youdenJMax (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) / 14 := rfl

/-- Real-valued minimum maximum Youden's `J` statistic of scheme `s`. -/
def minYoudenJMaxR (s : CoalitionScheme) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin 14 ↦ youdenJMax (schemeWeightsR s) (table1PUnit k) (table1QUnit k))

/-- Unfolding formula for `minYoudenJMaxR`. -/
theorem minYoudenJMaxR_def (s : CoalitionScheme) :
    minYoudenJMaxR s = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦ youdenJMax (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) := rfl

/-- Real-valued maximum maximum Youden's `J` statistic of scheme `s`. -/
def maxYoudenJMaxR (s : CoalitionScheme) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin 14 ↦ youdenJMax (schemeWeightsR s) (table1PUnit k) (table1QUnit k))

/-- Unfolding formula for `maxYoudenJMaxR`. -/
theorem maxYoudenJMaxR_def (s : CoalitionScheme) :
    maxYoudenJMaxR s = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦ youdenJMax (schemeWeightsR s) (table1PUnit k) (table1QUnit k)) := rfl

/-- `meanAucR s` equals `(meanAucQ s : ℝ)`. -/
theorem meanAucR_eq_rat (s : CoalitionScheme) : meanAucR s = (meanAucQ s : ℝ) := by
  rw [meanAucR_def, meanAucQ_def]
  simp_rw [coalitionAuc_table1_eq_rat]
  push_cast
  rfl

/-- `minAucR s` equals `(minAucQ s : ℝ)`. -/
theorem minAucR_eq_rat (s : CoalitionScheme) : minAucR s = (minAucQ s : ℝ) := by
  rw [minAucR_def, minAucQ_def]
  simp_rw [coalitionAuc_table1_eq_rat]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_inf'_eq_inf'_comp _ (Rat.cast : ℚ → ℝ)
    (fun _ _ ↦ hmono.map_min)).symm

/-- `maxAucR s` equals `(maxAucQ s : ℝ)`. -/
theorem maxAucR_eq_rat (s : CoalitionScheme) : maxAucR s = (maxAucQ s : ℝ) := by
  rw [maxAucR_def, maxAucQ_def]
  simp_rw [coalitionAuc_table1_eq_rat]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ)
    (fun _ _ ↦ hmono.map_max)).symm

/-- `meanTrapz41R s` equals `(meanTrapz41Q s : ℝ)`. -/
theorem meanTrapz41R_eq_rat (s : CoalitionScheme) : meanTrapz41R s = (meanTrapz41Q s : ℝ) := by
  rw [meanTrapz41R_def, meanTrapz41Q_def]
  simp_rw [retaliationTrapzArea_openGrid41_eq_rat]
  push_cast
  rfl

/-- `minTrapz41R s` equals `(minTrapz41Q s : ℝ)`. -/
theorem minTrapz41R_eq_rat (s : CoalitionScheme) : minTrapz41R s = (minTrapz41Q s : ℝ) := by
  rw [minTrapz41R_def, minTrapz41Q_def]
  simp_rw [retaliationTrapzArea_openGrid41_eq_rat]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_inf'_eq_inf'_comp _ (Rat.cast : ℚ → ℝ)
    (fun _ _ ↦ hmono.map_min)).symm

/-- `maxTrapz41R s` equals `(maxTrapz41Q s : ℝ)`. -/
theorem maxTrapz41R_eq_rat (s : CoalitionScheme) : maxTrapz41R s = (maxTrapz41Q s : ℝ) := by
  rw [maxTrapz41R_def, maxTrapz41Q_def]
  simp_rw [retaliationTrapzArea_openGrid41_eq_rat]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ)
    (fun _ _ ↦ hmono.map_max)).symm

/-- `meanYoudenJMaxR s` equals `(meanYoudenJMaxQ s : ℝ)`. -/
theorem meanYoudenJMaxR_eq_rat (s : CoalitionScheme) :
    meanYoudenJMaxR s = (meanYoudenJMaxQ s : ℝ) := by
  rw [meanYoudenJMaxR_def, meanYoudenJMaxQ_def]
  simp_rw [youdenJMax_table1_eq_rat]
  push_cast
  rfl

/-- `minYoudenJMaxR s` equals `(minYoudenJMaxQ s : ℝ)`. -/
theorem minYoudenJMaxR_eq_rat (s : CoalitionScheme) :
    minYoudenJMaxR s = (minYoudenJMaxQ s : ℝ) := by
  rw [minYoudenJMaxR_def, minYoudenJMaxQ_def]
  simp_rw [youdenJMax_table1_eq_rat]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_inf'_eq_inf'_comp _ (Rat.cast : ℚ → ℝ)
    (fun _ _ ↦ hmono.map_min)).symm

/-- `maxYoudenJMaxR s` equals `(maxYoudenJMaxQ s : ℝ)`. -/
theorem maxYoudenJMaxR_eq_rat (s : CoalitionScheme) :
    maxYoudenJMaxR s = (maxYoudenJMaxQ s : ℝ) := by
  rw [maxYoudenJMaxR_def, maxYoudenJMaxQ_def]
  simp_rw [youdenJMax_table1_eq_rat]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ)
    (fun _ _ ↦ hmono.map_max)).symm

private lemma rat_div_thousand_le_cast {a : ℕ} {q : ℚ} (h : (a : ℚ) / 1000 ≤ q) :
    (a : ℝ) / 1000 ≤ (q : ℝ) := by
  have hcast : (a : ℝ) / 1000 = (((a : ℚ) / 1000 : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact Rat.cast_le.mpr h

private lemma cast_le_rat_div_thousand {a : ℕ} {q : ℚ} (h : q ≤ (a : ℚ) / 1000) :
    (q : ℝ) ≤ (a : ℝ) / 1000 := by
  have hcast : (a : ℝ) / 1000 = (((a : ℚ) / 1000 : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact Rat.cast_le.mpr h

/-- Real-valued tight `[a/1000, b/1000]` decimal intervals for exact AUC mean, min, and max. -/
theorem aucR_summary_intervals (s : CoalitionScheme) :
    (((aucBoundsThousandths s).1.1 : ℝ) / 1000 ≤ meanAucR s ∧
      meanAucR s ≤ ((aucBoundsThousandths s).1.2 : ℝ) / 1000) ∧
    (((aucBoundsThousandths s).2.1.1 : ℝ) / 1000 ≤ minAucR s ∧
      minAucR s ≤ ((aucBoundsThousandths s).2.1.2 : ℝ) / 1000) ∧
    (((aucBoundsThousandths s).2.2.1 : ℝ) / 1000 ≤ maxAucR s ∧
      maxAucR s ≤ ((aucBoundsThousandths s).2.2.2 : ℝ) / 1000) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := auc_summary_intervals s
  rw [meanAucR_eq_rat, minAucR_eq_rat, maxAucR_eq_rat]
  exact ⟨⟨rat_div_thousand_le_cast h1, cast_le_rat_div_thousand h2⟩,
    ⟨rat_div_thousand_le_cast h3, cast_le_rat_div_thousand h4⟩,
    ⟨rat_div_thousand_le_cast h5, cast_le_rat_div_thousand h6⟩⟩

/-- Real-valued tight `[a/1000, b/1000]` decimal intervals for open-grid trapezoidal AUC. -/
theorem trapz41R_summary_intervals (s : CoalitionScheme) :
    (((trapzBoundsThousandths s).1.1 : ℝ) / 1000 ≤ meanTrapz41R s ∧
      meanTrapz41R s ≤ ((trapzBoundsThousandths s).1.2 : ℝ) / 1000) ∧
    (((trapzBoundsThousandths s).2.1.1 : ℝ) / 1000 ≤ minTrapz41R s ∧
      minTrapz41R s ≤ ((trapzBoundsThousandths s).2.1.2 : ℝ) / 1000) ∧
    (((trapzBoundsThousandths s).2.2.1 : ℝ) / 1000 ≤ maxTrapz41R s ∧
      maxTrapz41R s ≤ ((trapzBoundsThousandths s).2.2.2 : ℝ) / 1000) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := trapz41_summary_intervals s
  rw [meanTrapz41R_eq_rat, minTrapz41R_eq_rat, maxTrapz41R_eq_rat]
  exact ⟨⟨rat_div_thousand_le_cast h1, cast_le_rat_div_thousand h2⟩,
    ⟨rat_div_thousand_le_cast h3, cast_le_rat_div_thousand h4⟩,
    ⟨rat_div_thousand_le_cast h5, cast_le_rat_div_thousand h6⟩⟩

/-- Real-valued tight `[a/1000, b/1000]` decimal intervals for maximum Youden's `J`. -/
theorem youdenJMaxR_summary_intervals (s : CoalitionScheme) :
    (((youdenBoundsThousandths s).1.1 : ℝ) / 1000 ≤ meanYoudenJMaxR s ∧
      meanYoudenJMaxR s ≤ ((youdenBoundsThousandths s).1.2 : ℝ) / 1000) ∧
    (((youdenBoundsThousandths s).2.1.1 : ℝ) / 1000 ≤ minYoudenJMaxR s ∧
      minYoudenJMaxR s ≤ ((youdenBoundsThousandths s).2.1.2 : ℝ) / 1000) ∧
    (((youdenBoundsThousandths s).2.2.1 : ℝ) / 1000 ≤ maxYoudenJMaxR s ∧
      maxYoudenJMaxR s ≤ ((youdenBoundsThousandths s).2.2.2 : ℝ) / 1000) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := youdenJMax_summary_intervals s
  rw [meanYoudenJMaxR_eq_rat, minYoudenJMaxR_eq_rat, maxYoudenJMaxR_eq_rat]
  exact ⟨⟨rat_div_thousand_le_cast h1, cast_le_rat_div_thousand h2⟩,
    ⟨rat_div_thousand_le_cast h3, cast_le_rat_div_thousand h4⟩,
    ⟨rat_div_thousand_le_cast h5, cast_le_rat_div_thousand h6⟩⟩

/-- Real-valued mean Mann–Whitney AUC is strictly larger for `technology` than `unbiased`. -/
theorem meanAucR_unbiased_lt_technology : meanAucR .unbiased < meanAucR .technology := by
  rw [meanAucR_eq_rat, meanAucR_eq_rat]
  exact Rat.cast_lt.mpr meanAucQ_unbiased_lt_technology

/-- Real-valued mean Mann–Whitney AUC is strictly larger for `twoBloc` than `unbiased`. -/
theorem meanAucR_unbiased_lt_twoBloc : meanAucR .unbiased < meanAucR .twoBloc := by
  rw [meanAucR_eq_rat, meanAucR_eq_rat]
  exact Rat.cast_lt.mpr meanAucQ_unbiased_lt_twoBloc

/-- Real-valued mean 41-point open-grid trapezoidal AUC is strictly larger for `technology` than
`unbiased`. -/
theorem meanTrapz41R_unbiased_lt_technology :
    meanTrapz41R .unbiased < meanTrapz41R .technology := by
  rw [meanTrapz41R_eq_rat, meanTrapz41R_eq_rat]
  exact Rat.cast_lt.mpr meanTrapz41Q_unbiased_lt_technology

/-- Real-valued mean 41-point open-grid trapezoidal AUC is strictly larger for `twoBloc` than
`unbiased`. -/
theorem meanTrapz41R_unbiased_lt_twoBloc :
    meanTrapz41R .unbiased < meanTrapz41R .twoBloc := by
  rw [meanTrapz41R_eq_rat, meanTrapz41R_eq_rat]
  exact Rat.cast_lt.mpr meanTrapz41Q_unbiased_lt_twoBloc

/-- Real-valued mean maximum Youden's `J` is strictly larger for `technology` than `unbiased`. -/
theorem meanYoudenJMaxR_unbiased_lt_technology :
    meanYoudenJMaxR .unbiased < meanYoudenJMaxR .technology := by
  rw [meanYoudenJMaxR_eq_rat, meanYoudenJMaxR_eq_rat]
  exact Rat.cast_lt.mpr meanYoudenJMaxQ_unbiased_lt_technology

/-- Real-valued mean maximum Youden's `J` is strictly larger for `twoBloc` than `unbiased`. -/
theorem meanYoudenJMaxR_unbiased_lt_twoBloc :
    meanYoudenJMaxR .unbiased < meanYoudenJMaxR .twoBloc := by
  rw [meanYoudenJMaxR_eq_rat, meanYoudenJMaxR_eq_rat]
  exact Rat.cast_lt.mpr meanYoudenJMaxQ_unbiased_lt_twoBloc

end RealSummaryStatistics

/-! ### Section 4.5 discrete integer-threshold optimality and Remark 4.1 -/

section RealDiscreteThresholds

/-- Real-valued mean Youden's `J` statistic of scheme `s` across the 14 environments at integer
threshold `τ.val + 1 ∈ {1, 2, 3, 4}`. -/
def meanYoudenJAtIntR (s : CoalitionScheme) (τ : Fin 4) : ℝ :=
  (∑ k : Fin 14,
    youdenJ (schemeWeightsR s) (table1PUnit k) (table1QUnit k) ((τ.val + 1 : ℕ) : ℝ)) / 14

/-- Unfolding formula for `meanYoudenJAtIntR`. -/
theorem meanYoudenJAtIntR_def (s : CoalitionScheme) (τ : Fin 4) :
    meanYoudenJAtIntR s τ =
      (∑ k : Fin 14,
        youdenJ (schemeWeightsR s) (table1PUnit k) (table1QUnit k) ((τ.val + 1 : ℕ) : ℝ)) /
        14 := rfl

/-- `meanYoudenJAtIntR s τ` equals `(meanYoudenJAtIntQ s τ : ℝ)`. -/
theorem meanYoudenJAtIntR_eq_rat (s : CoalitionScheme) (τ : Fin 4) :
    meanYoudenJAtIntR s τ = (meanYoudenJAtIntQ s τ : ℝ) := by
  rw [meanYoudenJAtIntR_def, meanYoudenJAtIntQ_def]
  have hterm : ∀ k : Fin 14,
      youdenJ (schemeWeightsR s) (table1PUnit k) (table1QUnit k) ((τ.val + 1 : ℕ) : ℝ) =
        (youdenJQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 ((τ.val + 1 : ℕ) : ℚ) :
          ℝ) := fun k ↦ by
    have hq : (((τ.val + 1 : ℕ) : ℚ) : ℝ) = ((τ.val + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [← hq, youdenJ_table1_eq_rat]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  push_cast
  rfl

/-- Among integer thresholds `{1, 2, 3, 4}`, `τ = 2` (`τ = 1 : Fin 4`) strictly maximizes the
14-environment real mean Youden's `J` for `unbiased`, `technology`, `frontline`, `geographical`,
and `twoBloc`. -/
theorem meanYoudenJAtIntR_lt_two (s : CoalitionScheme)
    (hs : s = .unbiased ∨ s = .technology ∨ s = .frontline ∨ s = .geographical ∨ s = .twoBloc)
    (τ : Fin 4) (hτ : τ ≠ 1) :
    meanYoudenJAtIntR s τ < meanYoudenJAtIntR s 1 := by
  rw [meanYoudenJAtIntR_eq_rat, meanYoudenJAtIntR_eq_rat]
  exact Rat.cast_lt.mpr (meanYoudenJAtIntQ_lt_two s hs τ hτ)

/-- Among integer thresholds `{1, 2, 3, 4}`, `τ = 1` (`τ = 0 : Fin 4`) strictly maximizes the
14-environment real mean Youden's `J` for `veto`. -/
theorem meanYoudenJAtIntR_veto_lt_one (τ : Fin 4) (hτ : τ ≠ 0) :
    meanYoudenJAtIntR .veto τ < meanYoudenJAtIntR .veto 0 := by
  rw [meanYoudenJAtIntR_eq_rat, meanYoudenJAtIntR_eq_rat]
  exact Rat.cast_lt.mpr (meanYoudenJAtIntQ_veto_lt_one τ hτ)

/-- For `dictator`, every integer threshold `{1, 2, 3, 4}` attains the global optimal mean
`meanYoudenJMaxR .dictator`. -/
theorem meanYoudenJAtIntR_dictator_eq (τ : Fin 4) :
    meanYoudenJAtIntR .dictator τ = meanYoudenJMaxR .dictator := by
  rw [meanYoudenJAtIntR_eq_rat, meanYoudenJMaxR_eq_rat]
  exact congrArg (Rat.cast : ℚ → ℝ) (meanYoudenJAtIntQ_dictator_eq τ)

/-- At integer threshold `τ = 2`, `unbiased` strictly outperforms `technology` on the
14-environment mean Youden's `J` (`0.723.. < 0.755..`). -/
theorem meanYoudenJAtIntR_technology_lt_unbiased_two :
    meanYoudenJAtIntR .technology 1 < meanYoudenJAtIntR .unbiased 1 := by
  rw [meanYoudenJAtIntR_eq_rat, meanYoudenJAtIntR_eq_rat]
  exact Rat.cast_lt.mpr meanYoudenJAtIntQ_technology_lt_unbiased_two

/-- At integer threshold `τ = 2`, the 14-environment mean Youden's `J` lies in `[0.723, 0.724]`
for `technology` and in `[0.755, 0.756]` for `unbiased`. -/
theorem meanYoudenJAtIntR_two_bounds :
    meanYoudenJAtIntR .technology 1 ∈ Set.Icc (723 / 1000 : ℝ) (724 / 1000) ∧
    meanYoudenJAtIntR .unbiased 1 ∈ Set.Icc (755 / 1000 : ℝ) (756 / 1000) := by
  rw [meanYoudenJAtIntR_eq_rat, meanYoudenJAtIntR_eq_rat,
    meanYoudenJAtIntQ_eq .technology 1, meanYoudenJAtIntQ_eq .unbiased 1]
  have ht : expectedYoudenIntSum .technology 1 = 1013435187 := by decide
  have hu : expectedYoudenIntSum .unbiased 1 = 1058069061 := by decide
  rw [ht, hu]
  push_cast
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- For `unbiased` (majority rule), integer threshold `τ = 2` attains the global maximum
`youdenJMax` in every one of the 14 environments in `table1PUnit`/`table1QUnit`. -/
theorem youdenJ_unbiased_two_eq_youdenJMax (k : Fin 14) :
    youdenJ (schemeWeightsR .unbiased) (table1PUnit k) (table1QUnit k) 2 =
      youdenJMax (schemeWeightsR .unbiased) (table1PUnit k) (table1QUnit k) := by
  have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  rw [← h2, youdenJ_table1_eq_rat, youdenJMax_table1_eq_rat]
  exact congrArg (Rat.cast : ℚ → ℝ) (youdenJQ_unbiased_two_eq_max k)

/-- On environment index 4 (`table1PUnit 4`, `table1QUnit 4`), `technology` attains its global
maximum `youdenJMax` at integer threshold `τ = 2`. -/
theorem youdenJ_technology_pair4_two_eq_youdenJMax :
    youdenJ (schemeWeightsR .technology) (table1PUnit 4) (table1QUnit 4) 2 =
      youdenJMax (schemeWeightsR .technology) (table1PUnit 4) (table1QUnit 4) := by
  have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  rw [← h2, youdenJ_table1_eq_rat, youdenJMax_table1_eq_rat]
  exact congrArg (Rat.cast : ℚ → ℝ) youdenJQ_technology_pair4_two_eq_max

/-- On environment index 4 (`table1PUnit 4`, `table1QUnit 4`), `technology` strictly outperforms
`unbiased` on Youden's `J` at threshold `τ = 2`. -/
theorem youdenJ_pair4_unbiased_lt_technology :
    youdenJ (schemeWeightsR .unbiased) (table1PUnit 4) (table1QUnit 4) 2 <
      youdenJ (schemeWeightsR .technology) (table1PUnit 4) (table1QUnit 4) 2 := by
  have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  rw [← h2, youdenJ_table1_eq_rat, youdenJ_table1_eq_rat]
  exact Rat.cast_lt.mpr youdenJQ_pair4_unbiased_lt_technology

/-- On environment index 0 (`table1PUnit 0`, `table1QUnit 0`), `twoBloc` at `τ = 2` is strictly
below its global maximum `youdenJMax`. -/
theorem youdenJ_twoBloc_pair0_two_lt_youdenJMax :
    youdenJ (schemeWeightsR .twoBloc) (table1PUnit 0) (table1QUnit 0) 2 <
      youdenJMax (schemeWeightsR .twoBloc) (table1PUnit 0) (table1QUnit 0) := by
  have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  rw [← h2, youdenJ_table1_eq_rat, youdenJMax_table1_eq_rat]
  exact Rat.cast_lt.mpr youdenJQ_twoBloc_pair0_two_lt_max

/-- On environment index 3 (`table1PUnit 3`, `table1QUnit 3`), `veto` at `τ = 1` is strictly below
its global maximum `youdenJMax`. -/
theorem youdenJ_veto_pair3_one_lt_youdenJMax :
    youdenJ (schemeWeightsR .veto) (table1PUnit 3) (table1QUnit 3) 1 <
      youdenJMax (schemeWeightsR .veto) (table1PUnit 3) (table1QUnit 3) := by
  have h1 : ((1 : ℚ) : ℝ) = 1 := by norm_num
  rw [← h1, youdenJ_table1_eq_rat, youdenJMax_table1_eq_rat]
  exact Rat.cast_lt.mpr youdenJQ_veto_pair3_one_lt_max

end RealDiscreteThresholds

/-! ### Section 5 conclusions and joint non-vacuity -/

section Section5AndNonVacuity

/-- Real-valued average retaliation probability `R(2)` for majority rule across the 13 non-outlier
environments (omitting environment index `8`). -/
def avgRetaliation13 : ℝ :=
  (∑ k : Fin 14 with k ≠ 8, retaliationProb (schemeWeightsR .unbiased) (table1PUnit k) 2) / 13

/-- Unfolding formula for `avgRetaliation13`. -/
theorem avgRetaliation13_def : avgRetaliation13 =
    (∑ k : Fin 14 with k ≠ 8, retaliationProb (schemeWeightsR .unbiased) (table1PUnit k) 2) /
      13 := rfl

/-- Real-valued average escalation risk `F(2)` for majority rule across the 13 non-outlier
environments (omitting environment index `8`). -/
def avgEscalation13 : ℝ :=
  (∑ k : Fin 14 with k ≠ 8, escalationRisk (schemeWeightsR .unbiased) (table1QUnit k) 2) / 13

/-- Unfolding formula for `avgEscalation13`. -/
theorem avgEscalation13_def : avgEscalation13 =
    (∑ k : Fin 14 with k ≠ 8, escalationRisk (schemeWeightsR .unbiased) (table1QUnit k) 2) /
      13 := rfl

/-- `avgRetaliation13` equals `(avgRetaliation13Q : ℝ)`. -/
theorem avgRetaliation13_eq_rat : avgRetaliation13 = (avgRetaliation13Q : ℝ) := by
  rw [avgRetaliation13_def, avgRetaliation13Q_def]
  have hterm : ∀ k : Fin 14,
      retaliationProb (schemeWeightsR .unbiased) (table1PUnit k) 2 =
        (retaliationProbQ unbiasedWeightsQ (table1PQ k).1 2 : ℝ) := fun k ↦ by
    have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [← h2, retaliationProb_table1_eq_rat]
    rfl
  have hcongr : ∑ k : Fin 14 with k ≠ 8,
      retaliationProb (schemeWeightsR .unbiased) (table1PUnit k) 2 =
      ∑ k : Fin 14 with k ≠ 8, (retaliationProbQ unbiasedWeightsQ (table1PQ k).1 2 : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hcongr]
  push_cast
  rfl

/-- `avgEscalation13` equals `(avgEscalation13Q : ℝ)`. -/
theorem avgEscalation13_eq_rat : avgEscalation13 = (avgEscalation13Q : ℝ) := by
  rw [avgEscalation13_def, avgEscalation13Q_def]
  have hterm : ∀ k : Fin 14,
      escalationRisk (schemeWeightsR .unbiased) (table1QUnit k) 2 =
        (retaliationProbQ unbiasedWeightsQ (table1PQ k).2 2 : ℝ) := fun k ↦ by
    have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [← h2, escalationRisk_table1_eq_rat]
    rfl
  have hcongr : ∑ k : Fin 14 with k ≠ 8,
      escalationRisk (schemeWeightsR .unbiased) (table1QUnit k) 2 =
      ∑ k : Fin 14 with k ≠ 8, (retaliationProbQ unbiasedWeightsQ (table1PQ k).2 2 : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hcongr]
  push_cast
  rfl

/-- `avgRetaliation13` lies in `[0.922, 0.923]`. -/
theorem avgRetaliation13_mem_Icc :
    avgRetaliation13 ∈ Set.Icc (922 / 1000 : ℝ) (923 / 1000) := by
  rw [avgRetaliation13_eq_rat]
  obtain ⟨h1, h2⟩ := avgRetaliation13Q_bounds
  exact ⟨rat_div_thousand_le_cast h1, cast_le_rat_div_thousand h2⟩

/-- `avgEscalation13` lies in `[0.119, 0.120]`. -/
theorem avgEscalation13_mem_Icc :
    avgEscalation13 ∈ Set.Icc (119 / 1000 : ℝ) (120 / 1000) := by
  rw [avgEscalation13_eq_rat]
  obtain ⟨h1, h2⟩ := avgEscalation13Q_bounds
  exact ⟨rat_div_thousand_le_cast h1, cast_le_rat_div_thousand h2⟩

/-- For `0 < B + C`, `0.92 ≤ deterrenceThreshold B C` holds if and only if `11.5 * C ≤ B`. -/
theorem ninetyTwoPercent_le_deterrenceThreshold_iff {B C : ℝ} (hBC : 0 < B + C) :
    (92 / 100 : ℝ) ≤ deterrenceThreshold B C ↔ (23 / 2 : ℝ) * C ≤ B := by
  rw [deterrenceThreshold_def, le_div_iff₀ hBC]
  constructor <;> intro h <;> linarith

/-- For `0 < B + C`, `deterrenceThreshold B C < 0.92` holds if and only if `B < 11.5 * C`. -/
theorem deterrenceThreshold_lt_ninetyTwoPercent_iff {B C : ℝ} (hBC : 0 < B + C) :
    deterrenceThreshold B C < (92 / 100 : ℝ) ↔ B < (23 / 2 : ℝ) * C := by
  rw [deterrenceThreshold_def, div_lt_iff₀ hBC]
  constructor <;> intro h <;> linarith

/-- At average majority-rule retaliation probability `0.92` (with `0 < B + C`), attacking has
strictly positive expected payoff iff `11.5 * C < B`. -/
theorem attackExpectedPayoff_ninetyTwoPercent_pos_iff {B C : ℝ} (hBC : 0 < B + C) :
    0 < attackExpectedPayoff (92 / 100) B C ↔ (23 / 2 : ℝ) * C < B := by
  rw [attackExpectedPayoff_pos_iff hBC, deterrenceThreshold_def, lt_div_iff₀ hBC]
  constructor <;> intro h <;> linarith

/-- At average majority-rule retaliation probability `0.92` (with `0 < B + C`), the aggressive
adversary is deterred (`attackExpectedPayoff ≤ 0`) iff `B ≤ 11.5 * C`. -/
theorem attackExpectedPayoff_ninetyTwoPercent_nonpos_iff {B C : ℝ} (hBC : 0 < B + C) :
    attackExpectedPayoff (92 / 100) B C ≤ 0 ↔ B ≤ (23 / 2 : ℝ) * C := by
  rw [deterrence_of_ge_threshold hBC, deterrenceThreshold_def, div_le_iff₀ hBC]
  constructor <;> intro h <;> linarith

/-- **Joint intended-domain non-vacuity**: exhibits genuine four-member coalition parameters
(`Fin 4`, `schemeWeightsR .unbiased`, `table1PUnit 0`, `table1QUnit 0`, `τ = 2`, `π = 1 / 2`,
`B = 1`, `C = 1`, `c₀ = 1`) satisfying all model and classification conditions simultaneously. -/
theorem joint_model_nonvacuous :
    ∃ (w : Fin 4 → ℝ) (p q : Fin 4 → unitInterval) (τ : ℝ) (π : unitInterval) (B C c₀ : ℝ),
      (∀ i, 0 ≤ w i) ∧ 0 < (π : ℝ) ∧ (π : ℝ) < 1 ∧ 0 < B + C ∧ 0 < c₀ ∧
      ((deterrenceJointMeasure π p q)[|{ω | ω.1 = 1}]).real {ω | τ ≤ weightedScore w ω.2} =
        retaliationProb w p τ ∧
      0 < escalationRisk w q τ ∧
      escalationRisk w q τ < retaliationProb w p τ ∧
      retaliationProb w p τ < 1 ∧
      1 / 2 < coalitionAuc w p q ∧
      0 < youdenJ w p q τ ∧
      deterrenceThreshold B C < retaliationProb w p τ ∧
      IsDeterrenceEquilibrium (retaliationProb w p τ) B C c₀ (fun _ ↦ false) := by
  let π : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hπ0 : 0 < (π : ℝ) := by norm_num
  have hπ1 : (π : ℝ) < 1 := by norm_num
  have hBC : 0 < (1 : ℝ) + 1 := by norm_num
  have hc₀ : 0 < (1 : ℝ) := by norm_num
  have hR : retaliationProb (schemeWeightsR .unbiased) (table1PUnit 0) 2 = 158083 / 160000 := by
    have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [← h2, retaliationProb_table1_eq_rat]
    have h2q : ((20 : Fin 41).val : ℚ) / 10 = 2 := by norm_num
    have hfun : schemeWeightsQ .unbiased = fun i ↦ (schemeWeightsZ .unbiased i : ℚ) / 10 :=
      funext (schemeWeightsQ_eq_div_ten .unbiased)
    rw [← h2q, hfun, table1PQ_def,
      retaliationProbQ_eq_retaliationNum (sum_schemeWeightsZ .unbiased).le (table1PZ_le_100 0) 20]
    have hnum : retaliationNum (schemeWeightsZ .unbiased) (table1PZ 0) 20 = 98801875 := by decide
    rw [hnum]
    norm_num
  have hF : escalationRisk (schemeWeightsR .unbiased) (table1QUnit 0) 2 = 2243 / 160000 := by
    have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [← h2, escalationRisk_table1_eq_rat]
    have h2q : ((20 : Fin 41).val : ℚ) / 10 = 2 := by norm_num
    have hfun : schemeWeightsQ .unbiased = fun i ↦ (schemeWeightsZ .unbiased i : ℚ) / 10 :=
      funext (schemeWeightsQ_eq_div_ten .unbiased)
    rw [← h2q, hfun, table1PQ_def,
      retaliationProbQ_eq_retaliationNum (sum_schemeWeightsZ .unbiased).le (table1QZ_le_100 0) 20]
    have hnum : retaliationNum (schemeWeightsZ .unbiased) (table1QZ 0) 20 = 1401875 := by decide
    rw [hnum]
    norm_num
  have hauc : 1 / 2 < coalitionAuc (schemeWeightsR .unbiased) (table1PUnit 0) (table1QUnit 0) := by
    have hmem := coalitionAuc_pair0_sym_bounds .unbiased (Or.inl rfl)
    linarith [hmem.1]
  have hJ : 0 < youdenJ (schemeWeightsR .unbiased) (table1PUnit 0) (table1QUnit 0) 2 := by
    rw [youdenJ_def, hR, hF]
    norm_num
  have hthr : deterrenceThreshold 1 1 <
      retaliationProb (schemeWeightsR .unbiased) (table1PUnit 0) 2 := by
    rw [deterrenceThreshold_def, hR]
    norm_num
  refine ⟨schemeWeightsR .unbiased, table1PUnit 0, table1QUnit 0, 2, π, 1, 1, 1,
    schemeWeightsR_nonneg .unbiased, hπ0, hπ1, hBC, hc₀,
    deterrenceJointMeasure_cond_attack_retaliationProb hπ0 _ _ _ _,
    ?_, ?_, ?_, hauc, hJ, hthr, ?_⟩
  · rw [hF]
    norm_num
  · rw [hF, hR]
    norm_num
  · rw [hR]
    norm_num
  · exact (isDeterrenceEquilibrium_pooling_iff hBC hc₀ hthr (fun _ ↦ false)).mpr rfl

end Section5AndNonVacuity

end

end

end Papers.arxiv_2604_08482
