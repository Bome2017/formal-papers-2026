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
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancies and Sharp Repairs (`arXiv:2604.08482`)

This module formalizes under standard Lean axioms both (a) explicit counterexamples on the
genuine `Model`, `RocAnalysis`, `FourMemberEvaluators`, and `FourMemberComputations` carriers to
three verified mathematical discrepancies in `tex/`
(`2-model.tex` and `3-ROC.tex`), and (b) the corresponding sharp repaired statements.

## Main declarations

- **Erratum 1 (Dictator AUC and open-grid endpoint truncation)**:
  - `erratum1_dictator_pair7_gt_half`: exact tie-adjusted AUC `11 / 20 > 1 / 2` on pairs 7 and 8.
  - `erratum1_dictator_all_pairs_gt_half`: strict `1 / 2 < coalitionAuc` across all 14 environments,
    with exact minimum `11 / 20`, mean `2199 / 2800 ∈ (0.785, 0.786)`, and maximum `37 / 40`.
  - `erratum1_openGridTrapz41_diagnosis`: exact terminal-triangle defect `(1 / 2) * R(4) * F(4)` on
    the 41-point grid `[0, 4]` yielding `9 / 20 = 0.45 < 1 / 2` on pair 7 and
    `341 / 800 = 0.42625` on pair 8 (matching the reported minimum `0.426`).
  - `erratum1_repaired_single_auc` and `erratum1_repaired_closedToOpenGrid`: sharp dictatorial AUC
    formula `(1 + p_j - q_j) / 2` and exact trapezoidal equality on the 42-point grid `[0, 4.1]` (or
    by adding `(1 / 2) * R(4) * F(4)`).
- **Erratum 2 (Summary statistics and scheme rankings)**:
  - `erratum2_technology_beats_unbiased_auc`: `unbiased < twoBloc < technology` on exact mean AUC.
  - `erratum2_technology_beats_unbiased_trapz41`: `unbiased < twoBloc < technology` on 41-point
    open-grid trapezoidal mean AUC.
  - `erratum2_technology_and_twoBloc_beat_unbiased_youdenJ`: `unbiased < twoBloc < technology` on
    mean maximum Youden's `J`.
  - `erratum2_geographical_max_gt_995`: `0.995 < coalitionAuc` and `0.995 < retaliationTrapzArea`
    for `geographical` on pair 0, strictly above the reported `0.988`.
  - `erratum2_repaired_auc_and_youden_bounds`: repaired 3-decimal interval summaries on the genuine
    `RocAnalysis` functionals across all 7 schemes in `CoalitionScheme`.
- **Erratum 3 (Equilibrium classification in Remark 3.3)**:
  - `erratum3_pooling_counterexample`: whenever `deterrenceThreshold B C < R`, the unique
    best-response profile is pooling (`fun _ ↦ false`) and no separating equilibrium exists.
  - `erratum3_fourMember_majority_pooling`: concrete four-member majority-rule witness on
    `table1PUnit 0` at threshold `2` with `B = 1`, `C = 1`, `c₀ = 1`.
  - `erratum3_repaired_equilibrium_trichotomy`: complete three-case classification for
    `R < B / (B + C)`, `B / (B + C) < R`, and `R = B / (B + C)`.

## Source correspondence

- `3-ROC.tex`, Section 4.3 (`ssec:the-example`, line 111) and Section 4.4
  (`table:AUC-statistics`, line 151): Erratum 1.
- `3-ROC.tex`, Section 4.4 (`table:AUC-statistics`, lines 144–163) and Section 4.5
  (`table:J-statistics`, lines 205–262): Erratum 2.
- `2-model.tex`, Section 3.5 ("Attack conditions", Remark 3.3, lines 120–122): Erratum 3.

## Formalization Notes

This module is the formal Lean companion to `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2604_08482

@[expose] public section

noncomputable section

open scoped BigOperators unitInterval

/-! ### Private bridges between `RocAnalysis` and `FourMemberComputations` -/

section Bridges

private lemma poissonBinomialWeight_coe_eq_voteSetProbQ
    (p : Fin 4 → unitInterval) (pQ : Fin 4 → ℚ) (hp : ∀ i, (p i : ℝ) = (pQ i : ℝ))
    (S : Finset (Fin 4)) :
    (TauCeti.Probability.poissonBinomialWeight p S : ℝ) = (voteSetProbQ pQ S : ℝ) := by
  rw [TauCeti.Probability.poissonBinomialWeight_def, voteSetProbQ_def]
  push_cast
  simp_rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hp]

private lemma retaliationProb_eq_retaliationProbQ
    (wQ : Fin 4 → ℚ) (p : Fin 4 → unitInterval) (pQ : Fin 4 → ℚ)
    (hp : ∀ i, (p i : ℝ) = (pQ i : ℝ)) (τ : ℚ) :
    retaliationProb (fun i ↦ (wQ i : ℝ)) p (τ : ℝ) = (retaliationProbQ wQ pQ τ : ℝ) := by
  classical
  rw [retaliationProb_eq_sum_poissonBinomialWeight, retaliationProbQ_def,
    Finset.sum_filter, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hiff : ((τ : ℝ) ≤ ∑ i ∈ s, (wQ i : ℝ)) ↔ τ ≤ coalitionScoreQ wQ s := by
    rw [coalitionScoreQ_def, ← Rat.cast_sum, Rat.cast_le]
  by_cases hs : τ ≤ coalitionScoreQ wQ s
  · have hsR : (τ : ℝ) ≤ ∑ i ∈ s, (wQ i : ℝ) := hiff.mpr hs
    rw [ite_eq_left hsR, ite_eq_left hs, poissonBinomialWeight_coe_eq_voteSetProbQ p pQ hp s]
  · have hsR : ¬ (τ : ℝ) ≤ ∑ i ∈ s, (wQ i : ℝ) := fun h ↦ hs (hiff.mp h)
    rw [ite_eq_right hsR, ite_eq_right hs, Rat.cast_zero]

private lemma escalationRisk_eq_retaliationProbQ
    (wQ : Fin 4 → ℚ) (q : Fin 4 → unitInterval) (qQ : Fin 4 → ℚ)
    (hq : ∀ i, (q i : ℝ) = (qQ i : ℝ)) (τ : ℚ) :
    escalationRisk (fun i ↦ (wQ i : ℝ)) q (τ : ℝ) = (retaliationProbQ wQ qQ τ : ℝ) :=
  retaliationProb_eq_retaliationProbQ wQ q qQ hq τ

private lemma rocKernelQ_cast_eq_rocIndicator (x y : ℚ) :
    (rocKernelQ x y : ℝ) = ProbabilityTheory.rocIndicator (x : ℝ) (y : ℝ) := by
  rw [ProbabilityTheory.rocIndicator_def, rocKernelQ_def]
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · rw [ite_eq_left hlt, ite_eq_left (Rat.cast_lt.mpr hlt), Rat.cast_one]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    norm_num
  · have hgtR : (x : ℝ) < (y : ℝ) := Rat.cast_lt.mpr hgt
    rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne',
      ite_eq_right (not_lt.mpr hgtR.le), ite_eq_right hgtR.ne', Rat.cast_zero]

private lemma coalitionAuc_eq_weightedScoreAucQ
    (wQ : Fin 4 → ℚ) (p q : Fin 4 → unitInterval) (pQ qQ : Fin 4 → ℚ)
    (hp : ∀ i, (p i : ℝ) = (pQ i : ℝ)) (hq : ∀ i, (q i : ℝ) = (qQ i : ℝ)) :
    coalitionAuc (fun i ↦ (wQ i : ℝ)) p q = (weightedScoreAucQ wQ pQ qQ : ℝ) := by
  rw [coalitionAuc_eq_sum_poissonBinomialWeight, weightedScoreAucQ_def]
  push_cast
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [poissonBinomialWeight_coe_eq_voteSetProbQ p pQ hp s₁,
    poissonBinomialWeight_coe_eq_voteSetProbQ q qQ hq s₀]
  congr 1
  rw [coalitionScoreQ_def, coalitionScoreQ_def]
  have h1 : (∑ i ∈ s₁, (wQ i : ℝ)) = ((∑ i ∈ s₁, wQ i : ℚ) : ℝ) := by push_cast; rfl
  have h0 : (∑ i ∈ s₀, (wQ i : ℝ)) = ((∑ i ∈ s₀, wQ i : ℚ) : ℝ) := by push_cast; rfl
  rw [h1, h0, rocKernelQ_cast_eq_rocIndicator]

private lemma grid41_cast_eq (j : Fin 41) :
    ((j : ℝ) / 10) = (((j.val : ℚ) / 10 : ℚ) : ℝ) := by
  push_cast; rfl

private lemma retaliationTrapzArea_grid41_eq_openGridTrapz41Q
    (wQ : Fin 4 → ℚ) (p q : Fin 4 → unitInterval) (pQ qQ : Fin 4 → ℚ)
    (hp : ∀ i, (p i : ℝ) = (pQ i : ℝ)) (hq : ∀ i, (q i : ℝ) = (qQ i : ℝ)) :
    retaliationTrapzArea (fun i ↦ (wQ i : ℝ)) p q (fun j : Fin 41 ↦ (j : ℝ) / 10) =
      (openGridTrapz41Q wQ pQ qQ : ℝ) := by
  rw [retaliationTrapzArea_def, openGridTrapz41Q_def]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [grid41_cast_eq k.castSucc, grid41_cast_eq k.succ]
  rw [retaliationProb_eq_retaliationProbQ wQ p pQ hp,
    retaliationProb_eq_retaliationProbQ wQ p pQ hp,
    escalationRisk_eq_retaliationProbQ wQ q qQ hq,
    escalationRisk_eq_retaliationProbQ wQ q qQ hq]

private lemma youdenJMax_eq_youdenJMaxQ
    (wQ : Fin 4 → ℚ) (p q : Fin 4 → unitInterval) (pQ qQ : Fin 4 → ℚ)
    (hp : ∀ i, (p i : ℝ) = (pQ i : ℝ)) (hq : ∀ i, (q i : ℝ) = (qQ i : ℝ)) :
    youdenJMax (fun i ↦ (wQ i : ℝ)) p q = (youdenJMaxQ wQ pQ qQ : ℝ) := by
  rw [youdenJMax_def, youdenJMaxQ_def]
  have hterm : ∀ S : Finset (Fin 4),
      youdenJ (fun i ↦ (wQ i : ℝ)) p q (∑ i ∈ S, (wQ i : ℝ)) =
        (youdenJQ wQ pQ qQ (coalitionScoreQ wQ S) : ℝ) := fun S ↦ by
    have hscore : (∑ i ∈ S, (wQ i : ℝ)) = ((coalitionScoreQ wQ S : ℚ) : ℝ) := by
      rw [coalitionScoreQ_def]; push_cast; rfl
    rw [hscore, youdenJ_def, youdenJQ_def, Rat.cast_sub,
      retaliationProb_eq_retaliationProbQ wQ p pQ hp,
      escalationRisk_eq_retaliationProbQ wQ q qQ hq]
  simp_rw [hterm]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  rw [Rat.cast_max, Rat.cast_zero,
    Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ) (fun _ _ ↦ hmono.map_max)]
  rfl

private lemma coalitionAuc_scheme_eq (s : CoalitionScheme) (k : Fin 14) :
    coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k) =
      (weightedScoreAucQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ) :=
  coalitionAuc_eq_weightedScoreAucQ (schemeWeightsQ s) (table1PUnit k) (table1QUnit k)
    (table1PQ k).1 (table1PQ k).2 (coe_table1PUnit k) (coe_table1QUnit k)

private lemma trapz41_scheme_eq (s : CoalitionScheme) (k : Fin 14) :
    retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)
        (fun j : Fin 41 ↦ (j : ℝ) / 10) =
      (openGridTrapz41Q (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ) :=
  retaliationTrapzArea_grid41_eq_openGridTrapz41Q (schemeWeightsQ s) (table1PUnit k)
    (table1QUnit k) (table1PQ k).1 (table1PQ k).2 (coe_table1PUnit k) (coe_table1QUnit k)

private lemma youdenJMax_scheme_eq (s : CoalitionScheme) (k : Fin 14) :
    youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k) =
      (youdenJMaxQ (schemeWeightsQ s) (table1PQ k).1 (table1PQ k).2 : ℝ) :=
  youdenJMax_eq_youdenJMaxQ (schemeWeightsQ s) (table1PUnit k) (table1QUnit k)
    (table1PQ k).1 (table1PQ k).2 (coe_table1PUnit k) (coe_table1QUnit k)

private lemma mean_coalitionAuc_eq (s : CoalitionScheme) :
    (∑ k : Fin 14,
      coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 =
        (meanAucQ s : ℝ) := by
  simp_rw [coalitionAuc_scheme_eq]; rw [meanAucQ_def]; push_cast; rfl

private lemma min_coalitionAuc_eq (s : CoalitionScheme) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) =
        (minAucQ s : ℝ) := by
  simp_rw [coalitionAuc_scheme_eq]; rw [minAucQ_def]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_inf'_eq_inf'_comp _ (Rat.cast : ℚ → ℝ) (fun _ _ ↦ hmono.map_min)).symm

private lemma max_coalitionAuc_eq (s : CoalitionScheme) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) =
        (maxAucQ s : ℝ) := by
  simp_rw [coalitionAuc_scheme_eq]; rw [maxAucQ_def]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ) (fun _ _ ↦ hmono.map_max)).symm

private lemma mean_trapz41_eq (s : CoalitionScheme) :
    (∑ k : Fin 14,
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)
        (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 = (meanTrapz41Q s : ℝ) := by
  simp_rw [trapz41_scheme_eq]; rw [meanTrapz41Q_def]; push_cast; rfl

private lemma min_trapz41_eq (s : CoalitionScheme) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)
          (fun j : Fin 41 ↦ (j : ℝ) / 10)) = (minTrapz41Q s : ℝ) := by
  simp_rw [trapz41_scheme_eq]; rw [minTrapz41Q_def]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_inf'_eq_inf'_comp _ (Rat.cast : ℚ → ℝ) (fun _ _ ↦ hmono.map_min)).symm

private lemma max_trapz41_eq (s : CoalitionScheme) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)
          (fun j : Fin 41 ↦ (j : ℝ) / 10)) = (maxTrapz41Q s : ℝ) := by
  simp_rw [trapz41_scheme_eq]; rw [maxTrapz41Q_def]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ) (fun _ _ ↦ hmono.map_max)).symm

private lemma mean_youdenJMax_eq (s : CoalitionScheme) :
    (∑ k : Fin 14,
      youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 =
        (meanYoudenJMaxQ s : ℝ) := by
  simp_rw [youdenJMax_scheme_eq]; rw [meanYoudenJMaxQ_def]; push_cast; rfl

private lemma min_youdenJMax_eq (s : CoalitionScheme) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) =
        (minYoudenJMaxQ s : ℝ) := by
  simp_rw [youdenJMax_scheme_eq]; rw [minYoudenJMaxQ_def]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_inf'_eq_inf'_comp _ (Rat.cast : ℚ → ℝ) (fun _ _ ↦ hmono.map_min)).symm

private lemma max_youdenJMax_eq (s : CoalitionScheme) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) =
        (maxYoudenJMaxQ s : ℝ) := by
  simp_rw [youdenJMax_scheme_eq]; rw [maxYoudenJMaxQ_def]
  have hmono : Monotone (Rat.cast : ℚ → ℝ) := fun _ _ hab ↦ Rat.cast_le.mpr hab
  exact (Finset.apply_sup'_eq_sup'_comp _ (Rat.cast : ℚ → ℝ) (fun _ _ ↦ hmono.map_max)).symm

private lemma dictatorWeightsR_eq_single :
    (fun i : Fin 4 ↦ (dictatorWeightsQ i : ℝ)) = Pi.single 0 (4 : ℝ) := by
  have hd : ∀ i : Fin 4, dictatorWeightsQ i = (Pi.single 0 (4 : ℚ) : Fin 4 → ℚ) i := by
    decide
  ext i
  rw [hd i]
  fin_cases i <;> simp

private lemma sum_schemeWeightsR (s : CoalitionScheme) :
    ∑ i : Fin 4, (schemeWeightsQ s i : ℝ) = 4 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (sum_schemeWeightsQ s)
  push_cast at h; exact h

private lemma schemeWeightsR_nonneg (s : CoalitionScheme) (i : Fin 4) :
    0 ≤ (schemeWeightsQ s i : ℝ) :=
  Rat.cast_nonneg.mpr (schemeWeightsQ_nonneg s i)

private lemma scheme_subset_score_eq_nat (s : CoalitionScheme) (S : Finset (Fin 4)) :
    ∑ i ∈ S, (schemeWeightsQ s i : ℝ) = ((∑ i ∈ S, schemeWeightsZ s i : ℕ) : ℝ) / 10 := by
  have h1 : ∀ i : Fin 4, (schemeWeightsQ s i : ℝ) = ((schemeWeightsZ s i : ℕ) : ℝ) / 10 := by
    intro i
    have hq := congrArg (Rat.cast : ℚ → ℝ) (schemeWeightsQ_eq_div_ten s i)
    push_cast at hq; exact hq
  simp_rw [h1, ← Finset.sum_div]; push_cast; rfl

private lemma scheme_subset_score_le_four (s : CoalitionScheme) (S : Finset (Fin 4)) :
    ∑ i ∈ S, (schemeWeightsQ s i : ℝ) ≤ 4 := by
  calc
    ∑ i ∈ S, (schemeWeightsQ s i : ℝ)
        ≤ ∑ i : Fin 4, (schemeWeightsQ s i : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg (schemeWeightsR_nonneg s)
    _ = 4 := sum_schemeWeightsR s

private lemma grid_sep_tenth {N : ℕ} (s : CoalitionScheme) (k : Fin N) (S₁ S₀ : Finset (Fin 4))
    (h1l : ((k.castSucc : Fin (N + 1)) : ℝ) / 10 ≤ ∑ i ∈ S₁, (schemeWeightsQ s i : ℝ))
    (h1u : ∑ i ∈ S₁, (schemeWeightsQ s i : ℝ) < ((k.succ : Fin (N + 1)) : ℝ) / 10)
    (h0l : ((k.castSucc : Fin (N + 1)) : ℝ) / 10 ≤ ∑ i ∈ S₀, (schemeWeightsQ s i : ℝ))
    (h0u : ∑ i ∈ S₀, (schemeWeightsQ s i : ℝ) < ((k.succ : Fin (N + 1)) : ℝ) / 10) :
    ∑ i ∈ S₁, (schemeWeightsQ s i : ℝ) = ∑ i ∈ S₀, (schemeWeightsQ s i : ℝ) := by
  rw [scheme_subset_score_eq_nat s S₁] at h1l h1u ⊢
  rw [scheme_subset_score_eq_nat s S₀] at h0l h0u ⊢
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1l h1u h0l h0u
  have h1l' : k.val ≤ ∑ i ∈ S₁, schemeWeightsZ s i := by
    exact_mod_cast (by linarith : (k.val : ℝ) ≤ ((∑ i ∈ S₁, schemeWeightsZ s i : ℕ) : ℝ))
  have h1u' : ∑ i ∈ S₁, schemeWeightsZ s i < k.val + 1 := by
    exact_mod_cast (by linarith : ((∑ i ∈ S₁, schemeWeightsZ s i : ℕ) : ℝ) < (k.val : ℝ) + 1)
  have h0l' : k.val ≤ ∑ i ∈ S₀, schemeWeightsZ s i := by
    exact_mod_cast (by linarith : (k.val : ℝ) ≤ ((∑ i ∈ S₀, schemeWeightsZ s i : ℕ) : ℝ))
  have h0u' : ∑ i ∈ S₀, schemeWeightsZ s i < k.val + 1 := by
    exact_mod_cast (by linarith : ((∑ i ∈ S₀, schemeWeightsZ s i : ℕ) : ℝ) < (k.val : ℝ) + 1)
  have heq : ∑ i ∈ S₁, schemeWeightsZ s i = ∑ i ∈ S₀, schemeWeightsZ s i := by omega
  rw [heq]

private lemma trapz41_grid_defect_aux (s : CoalitionScheme) (p q : Fin 4 → unitInterval) :
    retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) p q (fun j : Fin 41 ↦ (j : ℝ) / 10) =
      coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) p q -
        (1 / 2 : ℝ) * retaliationProb (fun i ↦ (schemeWeightsQ s i : ℝ)) p 4 *
          escalationRisk (fun i ↦ (schemeWeightsQ s i : ℝ)) q 4 := by
  have hmono : StrictMono (fun j : Fin 41 ↦ (j : ℝ) / 10) := fun _ _ hab ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  have ht0 : ((0 : Fin 41) : ℝ) / 10 = 0 := by norm_num
  have htm : ((Fin.last 40 : Fin 41) : ℝ) / 10 = ∑ i : Fin 4, (schemeWeightsQ s i : ℝ) := by
    rw [sum_schemeWeightsR s]; norm_num
  have h := retaliationTrapzArea_eq_coalitionAuc_sub_sum (schemeWeightsR_nonneg s) p q
    (fun j : Fin 41 ↦ (j : ℝ) / 10) hmono ht0 htm (fun k S₁ S₀ ↦ grid_sep_tenth s k S₁ S₀)
  rwa [sum_schemeWeightsR s] at h

end Bridges

/-! ### Erratum 1: Dictator AUC and open-grid right-endpoint truncation -/

section Erratum1

/-- Counterexample showing the dictator scheme strictly exceeds `1 / 2` AUC (`= 11 / 20`) on
both the misaligned seventh environment and the eighth environment. -/
theorem erratum1_dictator_pair7_gt_half :
    coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 7) (table1QUnit 7) = 11 / 20 ∧
    (1 / 2 : ℝ) <
      coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 7) (table1QUnit 7) ∧
    coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 8) (table1QUnit 8) = 11 / 20 ∧
    (1 / 2 : ℝ) <
      coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 8) (table1QUnit 8) := by
  have h7 : coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 7) (table1QUnit 7) =
      11 / 20 := by
    rw [dictatorWeightsR_eq_single, coalitionAuc_single 0 (by norm_num : (0 : ℝ) < 4)]
    simp only [coe_table1PUnit, coe_table1QUnit, table1PQ_fst_apply, table1PQ_snd_apply]
    have hp7 : table1PZ 7 0 = 50 := by decide
    have hq7 : table1QZ 7 0 = 40 := by decide
    rw [hp7, hq7]; norm_num
  have h8 : coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 8) (table1QUnit 8) =
      11 / 20 := by
    rw [dictatorWeightsR_eq_single, coalitionAuc_single 0 (by norm_num : (0 : ℝ) < 4)]
    simp only [coe_table1PUnit, coe_table1QUnit, table1PQ_fst_apply, table1PQ_snd_apply]
    have hp8 : table1PZ 8 0 = 55 := by decide
    have hq8 : table1QZ 8 0 = 45 := by decide
    rw [hp8, hq8]; norm_num
  refine ⟨h7, ?_, h8, ?_⟩
  · rw [h7]; norm_num
  · rw [h8]; norm_num

/-- For every one of the 14 probability environments, the dictator scheme achieves tie-adjusted AUC
strictly above `1 / 2`, with minimum `11 / 20 = 0.55`, exact mean `2199 / 2800 ∈ (0.785, 0.786)`,
and maximum `37 / 40 = 0.925`. -/
theorem erratum1_dictator_all_pairs_gt_half :
    (∀ k : Fin 14, (1 / 2 : ℝ) <
      coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) ∧
    Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) =
      11 / 20 ∧
    (∑ k : Fin 14,
      coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 =
      2199 / 2800 ∧
    (785 / 1000 : ℝ) <
      (∑ k : Fin 14,
        coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 ∧
    (∑ k : Fin 14,
      coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 <
      786 / 1000 ∧
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) =
      37 / 40 := by
  have hall : ∀ k : Fin 14, (1 / 2 : ℝ) <
      coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k) := by
    intro k
    rw [dictatorWeightsR_eq_single,
      one_half_lt_coalitionAuc_single_iff 0 (by norm_num : (0 : ℝ) < 4)]
    simp only [coe_table1QUnit, coe_table1PUnit, table1PQ_snd_apply, table1PQ_fst_apply]
    have hlt : ∀ m : Fin 14, table1QZ m 0 < table1PZ m 0 := by decide
    have hltR : (table1QZ k 0 : ℝ) < (table1PZ k 0 : ℝ) := by exact_mod_cast hlt k
    push_cast
    exact div_lt_div_of_pos_right hltR (by norm_num)
  have hmin : Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) =
      11 / 20 := by
    have hd : schemeWeightsQ .dictator = dictatorWeightsQ := funext (by decide)
    have hdr : (fun i ↦ (schemeWeightsQ .dictator i : ℝ)) =
        fun i ↦ (dictatorWeightsQ i : ℝ) := by simp_rw [hd]
    have heq := min_coalitionAuc_eq .dictator
    rw [hdr] at heq; rw [heq, minAucQ_eq]
    have hs : expectedAucSummary .dictator =
        (219900000000000000, 11000000000000000, 18500000000000000) := by decide
    rw [hs]; norm_num
  have hmean : (∑ k : Fin 14,
      coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 =
      2199 / 2800 := by
    have hd : schemeWeightsQ .dictator = dictatorWeightsQ := funext (by decide)
    have hdr : (fun i ↦ (schemeWeightsQ .dictator i : ℝ)) =
        fun i ↦ (dictatorWeightsQ i : ℝ) := by simp_rw [hd]
    have heq := mean_coalitionAuc_eq .dictator
    rw [hdr] at heq; rw [heq, meanAucQ_eq]
    have hs : expectedAucSummary .dictator =
        (219900000000000000, 11000000000000000, 18500000000000000) := by decide
    rw [hs]; norm_num
  have hmax : Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)) =
      37 / 40 := by
    have hd : schemeWeightsQ .dictator = dictatorWeightsQ := funext (by decide)
    have hdr : (fun i ↦ (schemeWeightsQ .dictator i : ℝ)) =
        fun i ↦ (dictatorWeightsQ i : ℝ) := by simp_rw [hd]
    have heq := max_coalitionAuc_eq .dictator
    rw [hdr] at heq; rw [heq, maxAucQ_eq]
    have hs : expectedAucSummary .dictator =
        (219900000000000000, 11000000000000000, 18500000000000000) := by decide
    rw [hs]; norm_num
  refine ⟨hall, hmin, hmean, ?_, ?_, hmax⟩
  · rw [hmean]; norm_num
  · rw [hmean]; norm_num

/-- Diagnostic explanation of the reported sub-`0.5` dictator AUC: evaluating trapezoidal area
on the closed `[0, 4]` grid `fun j : Fin 41 ↦ (j : ℝ) / 10` omits the terminal triangle
`(1 / 2) * R(4) * F(4)` (equal to `(1 / 2) * p_0 * q_0` for dictator), yielding `9 / 20 = 0.45`
at environment index 7 and minimum `341 / 800 = 0.42625` at environment index 8 (and maximum
`361 / 400 = 0.9025`). -/
theorem erratum1_openGridTrapz41_diagnosis :
    (∀ (s : CoalitionScheme) (p q : Fin 4 → unitInterval),
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) p q
          (fun j : Fin 41 ↦ (j : ℝ) / 10) =
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) p q -
          (1 / 2 : ℝ) * retaliationProb (fun i ↦ (schemeWeightsQ s i : ℝ)) p 4 *
            escalationRisk (fun i ↦ (schemeWeightsQ s i : ℝ)) q 4) ∧
    (∀ (p q : Fin 4 → unitInterval),
      retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) p q
          (fun j : Fin 41 ↦ (j : ℝ) / 10) =
        coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) p q -
          (1 / 2 : ℝ) * (p 0 : ℝ) * (q 0 : ℝ)) ∧
    retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 7) (table1QUnit 7)
        (fun j : Fin 41 ↦ (j : ℝ) / 10) = 9 / 20 ∧
    retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 7) (table1QUnit 7)
        (fun j : Fin 41 ↦ (j : ℝ) / 10) < 1 / 2 ∧
    retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 8) (table1QUnit 8)
        (fun j : Fin 41 ↦ (j : ℝ) / 10) = 341 / 800 ∧
    (426 / 1000 : ℝ) <
      retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 8) (table1QUnit 8)
        (fun j : Fin 41 ↦ (j : ℝ) / 10) ∧
    retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 8) (table1QUnit 8)
        (fun j : Fin 41 ↦ (j : ℝ) / 10) < 427 / 1000 ∧
    Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)
          (fun j : Fin 41 ↦ (j : ℝ) / 10)) = 341 / 800 ∧
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)
          (fun j : Fin 41 ↦ (j : ℝ) / 10)) = 361 / 400 := by
  have hd : schemeWeightsQ .dictator = dictatorWeightsQ := funext (by decide)
  have hdr : (fun i ↦ (schemeWeightsQ .dictator i : ℝ)) =
      fun i ↦ (dictatorWeightsQ i : ℝ) := by simp_rw [hd]
  have hdict : ∀ (p q : Fin 4 → unitInterval),
      retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) p q
          (fun j : Fin 41 ↦ (j : ℝ) / 10) =
        coalitionAuc (fun i ↦ (dictatorWeightsQ i : ℝ)) p q -
          (1 / 2 : ℝ) * (p 0 : ℝ) * (q 0 : ℝ) := fun p q ↦ by
    have hgen := trapz41_grid_defect_aux .dictator p q
    rw [hdr] at hgen
    rw [hgen, dictatorWeightsR_eq_single,
      retaliationProb_single_of_mem_Ioc 0 4 p ⟨by norm_num, le_rfl⟩,
      escalationRisk_single_of_mem_Ioc 0 4 q ⟨by norm_num, le_rfl⟩]
  have hp7 : retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 7) (table1QUnit 7)
      (fun j : Fin 41 ↦ (j : ℝ) / 10) = 9 / 20 := by
    have h := trapz41_scheme_eq .dictator 7
    rw [hdr, hd] at h
    rw [h]
    have hq := congrArg (Rat.cast : ℚ → ℝ) openGridTrapz41Q_dictator_pair7
    push_cast at hq; exact hq
  have hp8 : retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit 8) (table1QUnit 8)
      (fun j : Fin 41 ↦ (j : ℝ) / 10) = 341 / 800 := by
    have h := trapz41_scheme_eq .dictator 8
    rw [hdr, hd] at h
    rw [h]
    have hq := congrArg (Rat.cast : ℚ → ℝ) openGridTrapz41Q_dictator_pair8
    push_cast at hq; exact hq
  have hmin : Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)
          (fun j : Fin 41 ↦ (j : ℝ) / 10)) = 341 / 800 := by
    have heq := min_trapz41_eq .dictator
    rw [hdr] at heq; rw [heq, minTrapz41Q_eq]
    have hs : expectedTrapzSummary .dictator =
        (205619000000000000, 8525000000000000, 18050000000000000) := by decide
    rw [hs]; norm_num
  have hmax : Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (dictatorWeightsQ i : ℝ)) (table1PUnit k) (table1QUnit k)
          (fun j : Fin 41 ↦ (j : ℝ) / 10)) = 361 / 400 := by
    have heq := max_trapz41_eq .dictator
    rw [hdr] at heq; rw [heq, maxTrapz41Q_eq]
    have hs : expectedTrapzSummary .dictator =
        (205619000000000000, 8525000000000000, 18050000000000000) := by decide
    rw [hs]; norm_num
  refine ⟨trapz41_grid_defect_aux, hdict, hp7, ?_, hp8, ?_, ?_, hmin, hmax⟩
  · rw [hp7]; norm_num
  · rw [hp8]; norm_num
  · rw [hp8]; norm_num

/-- Sharp general closed-form AUC for any dictatorial weight vector `Pi.single j W` (`0 < W`):
`coalitionAuc (Pi.single j W) p q = (1 + p j - q j) / 2`, which exceeds `1 / 2` iff `q j < p j`. -/
theorem erratum1_repaired_single_auc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) {W : ℝ} (hW : 0 < W) (p q : ι → unitInterval) :
    coalitionAuc (Pi.single j W) p q = (1 + (p j : ℝ) - (q j : ℝ)) / 2 ∧
    ((1 / 2 : ℝ) < coalitionAuc (Pi.single j W) p q ↔ (q j : ℝ) < (p j : ℝ)) :=
  ⟨coalitionAuc_single j hW p q, one_half_lt_coalitionAuc_single_iff j hW p q⟩

/-- Repaired four-member dictatorial AUC formula and exact trapezoidal ROC equivalence: extending
the threshold grid from `Fin 41` (`[0, 4]`) to `Fin 42` (`[0, 4.1]`), or adding the missing
terminal triangle `(1 / 2) * R(4) * F(4)`, recovers `coalitionAuc` identically for every
`CoalitionScheme`. -/
theorem erratum1_repaired_closedToOpenGrid :
    (∀ (j : Fin 4) {W : ℝ}, 0 < W → ∀ (p q : Fin 4 → unitInterval),
      coalitionAuc (Pi.single j W) p q = (1 + (p j : ℝ) - (q j : ℝ)) / 2 ∧
      ((1 / 2 : ℝ) < coalitionAuc (Pi.single j W) p q ↔ (q j : ℝ) < (p j : ℝ))) ∧
    (∀ (s : CoalitionScheme) (p q : Fin 4 → unitInterval),
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) p q
          (fun j : Fin 42 ↦ (j : ℝ) / 10) =
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) p q) ∧
    (∀ (s : CoalitionScheme) (p q : Fin 4 → unitInterval),
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ)) p q
          (fun j : Fin 41 ↦ (j : ℝ) / 10) +
        (1 / 2 : ℝ) * retaliationProb (fun i ↦ (schemeWeightsQ s i : ℝ)) p 4 *
          escalationRisk (fun i ↦ (schemeWeightsQ s i : ℝ)) q 4 =
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) p q) := by
  refine ⟨fun j _ hW p q ↦ erratum1_repaired_single_auc j hW p q, ?_, ?_⟩
  · intro s p q
    have hmono : StrictMono (fun j : Fin 42 ↦ (j : ℝ) / 10) := fun _ _ hab ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
    have hcov : ∀ S : Finset (Fin 4),
        ((0 : Fin 42) : ℝ) / 10 ≤ ∑ i ∈ S, (schemeWeightsQ s i : ℝ) ∧
          ∑ i ∈ S, (schemeWeightsQ s i : ℝ) < ((Fin.last 41 : Fin 42) : ℝ) / 10 := fun S ↦ by
      refine ⟨?_, ?_⟩
      · have h0 : ((0 : Fin 42) : ℝ) / 10 = 0 := by norm_num
        rw [h0]
        exact Finset.sum_nonneg fun i _ ↦ schemeWeightsR_nonneg s i
      · have hle := scheme_subset_score_le_four s S
        have hlt : (4 : ℝ) < ((Fin.last 41 : Fin 42) : ℝ) / 10 := by norm_num
        exact lt_of_le_of_lt hle hlt
    exact retaliationTrapzArea_eq_coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) p q
      (fun j : Fin 42 ↦ (j : ℝ) / 10) hmono hcov (fun k S₁ S₀ ↦ grid_sep_tenth s k S₁ S₀)
  · intro s p q
    rw [trapz41_grid_defect_aux s p q]
    ring

end Erratum1

/-! ### Erratum 2: Summary statistics and scheme rankings -/

section Erratum2

/-- Counterexample on genuine `coalitionAuc`: across the 14 environments, both `technology` and
`twoBloc` strictly outperform `unbiased` on mean tie-adjusted AUC
(`unbiased < twoBloc < technology`). -/
theorem erratum2_technology_beats_unbiased_auc :
    (∑ k : Fin 14, coalitionAuc (fun i ↦ (schemeWeightsQ .unbiased i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 <
    (∑ k : Fin 14, coalitionAuc (fun i ↦ (schemeWeightsQ .technology i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 ∧
    (∑ k : Fin 14, coalitionAuc (fun i ↦ (schemeWeightsQ .unbiased i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 <
    (∑ k : Fin 14, coalitionAuc (fun i ↦ (schemeWeightsQ .twoBloc i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 ∧
    (∑ k : Fin 14, coalitionAuc (fun i ↦ (schemeWeightsQ .twoBloc i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 <
    (∑ k : Fin 14, coalitionAuc (fun i ↦ (schemeWeightsQ .technology i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 := by
  rw [mean_coalitionAuc_eq, mean_coalitionAuc_eq, mean_coalitionAuc_eq]
  refine ⟨Rat.cast_lt.mpr meanAucQ_unbiased_lt_technology,
    Rat.cast_lt.mpr meanAucQ_unbiased_lt_twoBloc, ?_⟩
  rw [meanAucQ_eq, meanAucQ_eq]
  have h2b : expectedAucSummary .twoBloc =
      (258992782080408000, 12165755937500000, 19955132500000000) := by decide
  have htc : expectedAucSummary .technology =
      (259493949232090000, 12165755937500000, 19955132500000000) := by decide
  rw [h2b, htc]; norm_num

/-- Counterexample on 41-point open-grid trapezoidal AUC: across the 14 environments, both
`technology` and `twoBloc` strictly outperform `unbiased` (`unbiased < twoBloc < technology`). -/
theorem erratum2_technology_beats_unbiased_trapz41 :
    (∑ k : Fin 14,
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .unbiased i : ℝ))
        (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 <
    (∑ k : Fin 14,
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .technology i : ℝ))
        (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 ∧
    (∑ k : Fin 14,
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .unbiased i : ℝ))
        (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 <
    (∑ k : Fin 14,
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .twoBloc i : ℝ))
        (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 ∧
    (∑ k : Fin 14,
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .twoBloc i : ℝ))
        (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 <
    (∑ k : Fin 14,
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .technology i : ℝ))
        (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 := by
  rw [mean_trapz41_eq, mean_trapz41_eq, mean_trapz41_eq]
  refine ⟨Rat.cast_lt.mpr meanTrapz41Q_unbiased_lt_technology,
    Rat.cast_lt.mpr meanTrapz41Q_unbiased_lt_twoBloc, ?_⟩
  rw [meanTrapz41Q_eq, meanTrapz41Q_eq]
  have h2b : expectedTrapzSummary .twoBloc =
      (258943430243853317, 12128232655859375, 19955099874609375) := by decide
  have htc : expectedTrapzSummary .technology =
      (259444597395535317, 12128232655859375, 19955099874609375) := by decide
  rw [h2b, htc]; norm_num

/-- Counterexample on genuine `youdenJMax`: across the 14 environments, both `twoBloc` and
`technology` strictly outperform `unbiased` on mean maximum Youden's `J`
(`unbiased < twoBloc < technology`). -/
theorem erratum2_technology_and_twoBloc_beat_unbiased_youdenJ :
    (∑ k : Fin 14, youdenJMax (fun i ↦ (schemeWeightsQ .unbiased i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 <
    (∑ k : Fin 14, youdenJMax (fun i ↦ (schemeWeightsQ .technology i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 ∧
    (∑ k : Fin 14, youdenJMax (fun i ↦ (schemeWeightsQ .unbiased i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 <
    (∑ k : Fin 14, youdenJMax (fun i ↦ (schemeWeightsQ .twoBloc i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 ∧
    (∑ k : Fin 14, youdenJMax (fun i ↦ (schemeWeightsQ .twoBloc i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 <
    (∑ k : Fin 14, youdenJMax (fun i ↦ (schemeWeightsQ .technology i : ℝ))
      (table1PUnit k) (table1QUnit k)) / 14 := by
  rw [mean_youdenJMax_eq, mean_youdenJMax_eq, mean_youdenJMax_eq]
  refine ⟨Rat.cast_lt.mpr meanYoudenJMaxQ_unbiased_lt_technology,
    Rat.cast_lt.mpr meanYoudenJMaxQ_unbiased_lt_twoBloc, ?_⟩
  rw [meanYoudenJMaxQ_eq, meanYoudenJMaxQ_eq]
  have h2b : expectedYoudenSummary .twoBloc = (1072069401, 14950000, 97400000) := by decide
  have htc : expectedYoudenSummary .technology = (1078885241, 14950000, 97400000) := by decide
  rw [h2b, htc]; norm_num

/-- Counterexample showing `geographical` achieves AUC strictly above `0.995` (and thus well above
the reported `0.988`) at environment index 0 under both `coalitionAuc` and 41-point
`retaliationTrapzArea`. -/
theorem erratum2_geographical_max_gt_995 :
    (995 / 1000 : ℝ) <
      coalitionAuc (fun i ↦ (schemeWeightsQ .geographical i : ℝ)) (table1PUnit 0) (table1QUnit 0) ∧
    (995 / 1000 : ℝ) <
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .geographical i : ℝ))
        (table1PUnit 0) (table1QUnit 0) (fun j : Fin 41 ↦ (j : ℝ) / 10) ∧
    (988 / 1000 : ℝ) <
      coalitionAuc (fun i ↦ (schemeWeightsQ .geographical i : ℝ)) (table1PUnit 0) (table1QUnit 0) ∧
    (988 / 1000 : ℝ) <
      retaliationTrapzArea (fun i ↦ (schemeWeightsQ .geographical i : ℝ))
        (table1PUnit 0) (table1QUnit 0) (fun j : Fin 41 ↦ (j : ℝ) / 10) := by
  have hsum : ∑ i : Fin 4, schemeWeightsZ .geographical i ≤ 40 :=
    le_of_eq (sum_schemeWeightsZ .geographical)
  have hsch : schemeWeightsQ .geographical = fun i ↦ (schemeWeightsZ .geographical i : ℚ) / 10 :=
    funext (schemeWeightsQ_eq_div_ten .geographical)
  have hfast := fastStats_eq hsum (table1PZ_le_100 0) (table1QZ_le_100 0)
  have h1 : aucNum (schemeWeightsZ .geographical) (table1PZ 0) (table1QZ 0) =
      (fastStats (schemeWeightsZ .geographical) (table1PZ 0) (table1QZ 0)).1 :=
    (congrArg Prod.fst hfast).symm
  have h2 : trapz41Num (schemeWeightsZ .geographical) (table1PZ 0) (table1QZ 0) =
      (fastStats (schemeWeightsZ .geographical) (table1PZ 0) (table1QZ 0)).2.1 :=
    (congrArg (fun t ↦ t.2.1) hfast).symm
  have hauc : coalitionAuc (fun i ↦ (schemeWeightsQ .geographical i : ℝ))
      (table1PUnit 0) (table1QUnit 0) = 19919279500000000 / (2 * 100 ^ 8) := by
    rw [coalitionAuc_scheme_eq, hsch, table1PQ_def,
      weightedScoreAucQ_eq_aucNum hsum (table1PZ_le_100 0) (table1QZ_le_100 0), h1]
    have hval : (fastStats (schemeWeightsZ .geographical) (table1PZ 0) (table1QZ 0)).1 =
        19919279500000000 := by decide
    rw [hval]; push_cast; rfl
  have htrapz : retaliationTrapzArea (fun i ↦ (schemeWeightsQ .geographical i : ℝ))
      (table1PUnit 0) (table1QUnit 0) (fun j : Fin 41 ↦ (j : ℝ) / 10) =
      19919246874609375 / (2 * 100 ^ 8) := by
    rw [trapz41_scheme_eq, hsch, table1PQ_def,
      openGridTrapz41Q_eq_trapz41Num hsum (table1PZ_le_100 0) (table1QZ_le_100 0), h2]
    have hval : (fastStats (schemeWeightsZ .geographical) (table1PZ 0) (table1QZ 0)).2.1 =
        19919246874609375 := by decide
    rw [hval]; push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hauc]; norm_num
  · rw [htrapz]; norm_num
  · rw [hauc]; norm_num
  · rw [htrapz]; norm_num

/-- Repaired real-valued 3-decimal interval summaries across all 7 schemes in `CoalitionScheme` for
exact `coalitionAuc`, 41-point open-grid `retaliationTrapzArea`, and `youdenJMax` (mean, minimum,
and maximum across the 14 environments). -/
theorem erratum2_repaired_auc_and_youden_bounds (s : CoalitionScheme) :
    (((aucBoundsThousandths s).1.1 : ℝ) / 1000 ≤
        (∑ k : Fin 14,
          coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 ∧
      (∑ k : Fin 14,
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 ≤
        ((aucBoundsThousandths s).1.2 : ℝ) / 1000) ∧
    (((aucBoundsThousandths s).2.1.1 : ℝ) / 1000 ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 14 ↦
          coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ≤
        ((aucBoundsThousandths s).2.1.2 : ℝ) / 1000) ∧
    (((aucBoundsThousandths s).2.2.1 : ℝ) / 1000 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 14 ↦
          coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 14 ↦
        coalitionAuc (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ≤
        ((aucBoundsThousandths s).2.2.2 : ℝ) / 1000) ∧
    (((trapzBoundsThousandths s).1.1 : ℝ) / 1000 ≤
        (∑ k : Fin 14,
          retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ))
            (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 ∧
      (∑ k : Fin 14,
        retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ))
          (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) / 14 ≤
        ((trapzBoundsThousandths s).1.2 : ℝ) / 1000) ∧
    (((trapzBoundsThousandths s).2.1.1 : ℝ) / 1000 ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 14 ↦
          retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ))
            (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ))
          (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) ≤
        ((trapzBoundsThousandths s).2.1.2 : ℝ) / 1000) ∧
    (((trapzBoundsThousandths s).2.2.1 : ℝ) / 1000 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 14 ↦
          retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ))
            (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 14 ↦
        retaliationTrapzArea (fun i ↦ (schemeWeightsQ s i : ℝ))
          (table1PUnit k) (table1QUnit k) (fun j : Fin 41 ↦ (j : ℝ) / 10)) ≤
        ((trapzBoundsThousandths s).2.2.2 : ℝ) / 1000) ∧
    (((youdenBoundsThousandths s).1.1 : ℝ) / 1000 ≤
        (∑ k : Fin 14,
          youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 ∧
      (∑ k : Fin 14,
        youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) / 14 ≤
        ((youdenBoundsThousandths s).1.2 : ℝ) / 1000) ∧
    (((youdenBoundsThousandths s).2.1.1 : ℝ) / 1000 ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 14 ↦
          youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 14 ↦
        youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ≤
        ((youdenBoundsThousandths s).2.1.2 : ℝ) / 1000) ∧
    (((youdenBoundsThousandths s).2.2.1 : ℝ) / 1000 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 14 ↦
          youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 14 ↦
        youdenJMax (fun i ↦ (schemeWeightsQ s i : ℝ)) (table1PUnit k) (table1QUnit k)) ≤
        ((youdenBoundsThousandths s).2.2.2 : ℝ) / 1000) := by
  rw [mean_coalitionAuc_eq, min_coalitionAuc_eq, max_coalitionAuc_eq,
    mean_trapz41_eq, min_trapz41_eq, max_trapz41_eq,
    mean_youdenJMax_eq, min_youdenJMax_eq, max_youdenJMax_eq]
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩, ⟨ha5, ha6⟩⟩ := auc_summary_intervals s
  obtain ⟨⟨ht1, ht2⟩, ⟨ht3, ht4⟩, ⟨ht5, ht6⟩⟩ := trapz41_summary_intervals s
  obtain ⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩, ⟨hy5, hy6⟩⟩ := youdenJMax_summary_intervals s
  have cast_le : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ (b : ℝ) := fun h ↦ Rat.cast_le.mpr h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · have h := cast_le ha1; push_cast at h; exact h
  · have h := cast_le ha2; push_cast at h; exact h
  · have h := cast_le ha3; push_cast at h; exact h
  · have h := cast_le ha4; push_cast at h; exact h
  · have h := cast_le ha5; push_cast at h; exact h
  · have h := cast_le ha6; push_cast at h; exact h
  · have h := cast_le ht1; push_cast at h; exact h
  · have h := cast_le ht2; push_cast at h; exact h
  · have h := cast_le ht3; push_cast at h; exact h
  · have h := cast_le ht4; push_cast at h; exact h
  · have h := cast_le ht5; push_cast at h; exact h
  · have h := cast_le ht6; push_cast at h; exact h
  · have h := cast_le hy1; push_cast at h; exact h
  · have h := cast_le hy2; push_cast at h; exact h
  · have h := cast_le hy3; push_cast at h; exact h
  · have h := cast_le hy4; push_cast at h; exact h
  · have h := cast_le hy5; push_cast at h; exact h
  · have h := cast_le hy6; push_cast at h; exact h

end Erratum2

/-! ### Erratum 3: Separating versus pooling equilibrium classification -/

section Erratum3

/-- Whenever `deterrenceThreshold B C < R` (with `0 < B + C` and `0 < c₀`), a best-response
equilibrium exists (`fun _ ↦ false`), every equilibrium pools both adversary types, and no
separating equilibrium exists. -/
theorem erratum3_pooling_counterexample {R B C c₀ : ℝ}
    (hBC : 0 < B + C) (hc₀ : 0 < c₀) (hR : deterrenceThreshold B C < R) :
    (∃ strat, IsDeterrenceEquilibrium R B C c₀ strat) ∧
    (∀ strat, IsDeterrenceEquilibrium R B C c₀ strat → strat = fun _ ↦ false) ∧
    ¬ ∃ strat, IsDeterrenceEquilibrium R B C c₀ strat ∧ strat true ≠ strat false := by
  refine ⟨⟨fun _ ↦ false, (isDeterrenceEquilibrium_pooling_iff hBC hc₀ hR _).mpr rfl⟩, ?_, ?_⟩
  · intro strat hstrat
    exact (isDeterrenceEquilibrium_pooling_iff hBC hc₀ hR strat).mp hstrat
  · rintro ⟨strat, hstrat, hne⟩
    exact hne (isDeterrenceEquilibrium_pooling_eq hBC hc₀ hR hstrat)

/-- Concrete four-member majority-coalition counterexample on `table1PUnit 0` at threshold `2`
with `B = 1`, `C = 1`, `c₀ = 1`: `R = 158083 / 160000 > 1 / 2 = deterrenceThreshold 1 1`, so
only the pooling equilibrium `fun _ ↦ false` exists and no separating equilibrium exists. -/
theorem erratum3_fourMember_majority_pooling :
    deterrenceThreshold 1 1 = 1 / 2 ∧
    deterrenceThreshold 1 1 < retaliationProb (fun _ : Fin 4 ↦ 1) (table1PUnit 0) 2 ∧
    retaliationProb (fun _ : Fin 4 ↦ 1) (table1PUnit 0) 2 = 158083 / 160000 ∧
    (∃ strat, IsDeterrenceEquilibrium
      (retaliationProb (fun _ : Fin 4 ↦ 1) (table1PUnit 0) 2) 1 1 1 strat) ∧
    (∀ strat, IsDeterrenceEquilibrium
      (retaliationProb (fun _ : Fin 4 ↦ 1) (table1PUnit 0) 2) 1 1 1 strat →
      strat = fun _ ↦ false) ∧
    ¬ ∃ strat, IsDeterrenceEquilibrium
        (retaliationProb (fun _ : Fin 4 ↦ 1) (table1PUnit 0) 2) 1 1 1 strat ∧
      strat true ≠ strat false := by
  have hthresh : deterrenceThreshold (1 : ℝ) 1 = 1 / 2 := by
    rw [deterrenceThreshold_def]; norm_num
  have hR : retaliationProb (fun _ : Fin 4 ↦ 1) (table1PUnit 0) 2 = 158083 / 160000 := by
    have hw1 : ∀ i : Fin 4, unbiasedWeightsQ i = 1 := by decide
    have hw : (fun _ : Fin 4 ↦ (1 : ℝ)) = fun i ↦ (unbiasedWeightsQ i : ℝ) := by
      ext i; rw [hw1 i, Rat.cast_one]
    have h2 : (2 : ℝ) = ((2 : ℚ) : ℝ) := by norm_num
    rw [hw, h2, retaliationProb_eq_retaliationProbQ unbiasedWeightsQ (table1PUnit 0)
      (table1PQ 0).1 (coe_table1PUnit 0) 2]
    have h2' : (2 : ℚ) = ((20 : Fin 41).val : ℚ) / 10 := by norm_num
    have hsum : ∑ i : Fin 4, unbiasedWeightsZ i ≤ 40 := by decide
    have hsch : unbiasedWeightsQ = fun i ↦ (unbiasedWeightsZ i : ℚ) / 10 :=
      funext (schemeWeightsQ_eq_div_ten .unbiased)
    rw [h2', hsch, table1PQ_def,
      retaliationProbQ_eq_retaliationNum hsum (table1PZ_le_100 0) 20]
    have hnum : retaliationNum unbiasedWeightsZ (table1PZ 0) 20 = 98801875 := by decide
    rw [hnum]; norm_num
  have hgt : deterrenceThreshold 1 1 < retaliationProb (fun _ : Fin 4 ↦ 1) (table1PUnit 0) 2 := by
    rw [hthresh, hR]; norm_num
  obtain ⟨hex, huniq, hnosep⟩ :=
    erratum3_pooling_counterexample (by norm_num : (0 : ℝ) < 1 + 1) (by norm_num : (0 : ℝ) < 1) hgt
  exact ⟨hthresh, hgt, hR, hex, huniq, hnosep⟩

/-- Sharp three-case classification of best-response equilibrium profiles for all `R`, `B`, `C`,
`c₀` with `0 < B + C` and `0 < c₀`:
1. `R < deterrenceThreshold B C`: unique equilibrium `id` (separating).
2. `deterrenceThreshold B C < R`: unique equilibrium `fun _ ↦ false` (pooling).
3. `R = deterrenceThreshold B C`: exactly two equilibria, `fun _ ↦ false` (pooling) and `id`
   (separating). -/
theorem erratum3_repaired_equilibrium_trichotomy {R B C c₀ : ℝ}
    (hBC : 0 < B + C) (hc₀ : 0 < c₀) :
    (R < deterrenceThreshold B C →
      (∀ strat, IsDeterrenceEquilibrium R B C c₀ strat ↔ strat = id) ∧
      (∀ strat, IsDeterrenceEquilibrium R B C c₀ strat → strat true ≠ strat false)) ∧
    (deterrenceThreshold B C < R →
      (∀ strat, IsDeterrenceEquilibrium R B C c₀ strat ↔ strat = fun _ ↦ false) ∧
      (∀ strat, IsDeterrenceEquilibrium R B C c₀ strat → strat true = strat false)) ∧
    (R = deterrenceThreshold B C →
      (∀ strat, IsDeterrenceEquilibrium R B C c₀ strat ↔
        strat = (fun _ ↦ false) ∨ strat = id) ∧
      (fun _ : Bool ↦ false) ≠ id) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hR
    refine ⟨fun strat ↦ ?_, fun _ hstrat ↦ isDeterrenceEquilibrium_separating_ne hBC hc₀ hR hstrat⟩
    exact isDeterrenceEquilibrium_separating_iff hBC hc₀ hR strat
  · intro hR
    exact ⟨fun strat ↦ isDeterrenceEquilibrium_pooling_iff hBC hc₀ hR strat,
      fun _ hstrat ↦ isDeterrenceEquilibrium_pooling_eq hBC hc₀ hR hstrat⟩
  · rintro rfl
    have hpay : attackExpectedPayoff (deterrenceThreshold B C) B C = 0 := by
      rw [attackExpectedPayoff_def, deterrenceThreshold_def]
      field_simp [hBC.ne']
      ring
    refine ⟨fun strat ↦ ?_, fun h ↦ by simpa using congrArg (fun f : Bool → Bool ↦ f true) h⟩
    constructor
    · intro hstrat
      have hf : strat false = false := by
        have hfalse := hstrat false false
        cases hsf : strat false
        · rfl
        · simp only [hsf, adversaryPayoff_def, Bool.false_eq_true, ↓reduceIte] at hfalse
          linarith
      cases hst : strat true
      · left; funext b; cases b <;> simp [hf, hst]
      · right; funext b; cases b <;> simp [hf, hst]
    · rintro (rfl | rfl) aggressive a'
      · cases aggressive <;> cases a' <;> simp [adversaryPayoff_def, hpay, hc₀.le]
      · cases aggressive <;> cases a' <;> simp [adversaryPayoff_def, hpay, hc₀.le]

end Erratum3

end

end

end Papers.arxiv_2604_08482
