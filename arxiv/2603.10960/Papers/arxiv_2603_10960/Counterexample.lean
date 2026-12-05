module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Hariri, Michael Hinczewski, Jing Ma,
   Vipin Chaudhary, "Ranking Reasoning LLMs under Test-Time Scaling", arXiv:2603.10960 (v1),
   https://arxiv.org/abs/2603.10960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.PairedComparison.BradleyTerry
public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Papers.arxiv_2603_10960.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Counterexample: Average Accuracy and Bradley–Terry ML Rankings Disagree

This module formalizes the deterministic `L = 3`, `M = 8`, `N = 1` counterexample from
`arXiv:2603.10960v1` (`appendix/gold_standard.tex`),
establishing under standard Lean axioms that average accuracy (`avg@N`) and uniform-prior
Bayesian evaluation (`Bayes_U@N`) strictly rank `0 > 1 > 2` while the strongly connected
Bradley–Terry maximum-likelihood ranking strictly ranks `1 > 0 > 2`, with Kendall's
`τ_b = 1 / 3 < 1`.

## Main declarations

- `counterexampleTensor`: explicit `3 × 8 × 1` binary tensor with `2` Type-A `(0, 1, 1)`,
  `3` Type-B `(1, 0, 0)`, and `3` Type-C `(1, 1, 0)` questions.
- `meanAccuracy_counterexampleTensor_strictOrder`,
  `bayesUniformBinary_counterexampleTensor_strictOrder`: exact marginal scores
  (`3/4 > 5/8 > 1/4` and `7/12 > 13/24 > 5/12`) inducing `0 > 1 > 2`.
- `winCountReal_counterexampleTensor`, `winDigraph_counterexampleTensor_isStronglyConnected`:
  decisive win matrix `!![0, 3, 6; 2, 0, 3; 2, 0, 0]` and strong connectivity `0 → 1 → 2 → 0`.
- `btCubic`, `bStar`, `aStar`: characteristic cubic `2 b^3 - 5 b^2 - 16 b - 15`, unique root
  `bStar ∈ (4, 5)`, and `aStar = 3 bStar^2 / (2 bStar + 5)` with `1 < aStar < bStar`.
- `counterexample_bt_maximizer_strictOrder`,
  `counterexample_centered_minimizer_strictOrder`, `kendallTauB_meanAccuracy_bt_maximizer`,
  `counterexample_avg_bt_disagreement`: universal `1 > 0 > 2` BT-ML ordering,
  `kendallTauB = 1 / 3`, and full disagreement summary.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2603_10960

/-! ### Explicit `L = 3, M = 8, N = 1` tensor and marginal rankings -/

/-- Deterministic `L = 3, M = 8, N = 1` counterexample tensor with `2` Type-A `(0, 1, 1)`,
`3` Type-B `(1, 0, 0)`, and `3` Type-C `(1, 1, 0)` questions. -/
def counterexampleTensor : ResponseTensor 3 8 1 :=
  fun l m _ ↦
    if m.val < 2 then (![false, true, true] : Fin 3 → Bool) l
    else if m.val < 5 then (![true, false, false] : Fin 3 → Bool) l
    else (![true, true, false] : Fin 3 → Bool) l

/-- Definitional expansion of `counterexampleTensor`. -/
theorem counterexampleTensor_def :
    counterexampleTensor = fun l m _ ↦
      if m.val < 2 then (![false, true, true] : Fin 3 → Bool) l
      else if m.val < 5 then (![true, false, false] : Fin 3 → Bool) l
      else (![true, true, false] : Fin 3 → Bool) l := by
  rfl

/-- Pointwise evaluation of `counterexampleTensor`. -/
theorem counterexampleTensor_apply (l : Fin 3) (m : Fin 8) (n : Fin 1) :
    counterexampleTensor l m n =
      if m.val < 2 then (![false, true, true] : Fin 3 → Bool) l
      else if m.val < 5 then (![true, false, false] : Fin 3 → Bool) l
      else (![true, true, false] : Fin 3 → Bool) l := by
  rfl

/-- Total success count of model `0` on `counterexampleTensor` is `6`. -/
theorem totalSolveCount_counterexampleTensor_zero :
    totalSolveCount counterexampleTensor 0 = 6 := by
  rw [totalSolveCount_apply, Fin.sum_univ_eight]
  simp [solveCount_apply, counterexampleTensor_apply]

/-- Total success count of model `1` on `counterexampleTensor` is `5`. -/
theorem totalSolveCount_counterexampleTensor_one :
    totalSolveCount counterexampleTensor 1 = 5 := by
  rw [totalSolveCount_apply, Fin.sum_univ_eight]
  simp [solveCount_apply, counterexampleTensor_apply]

/-- Total success count of model `2` on `counterexampleTensor` is `2`. -/
theorem totalSolveCount_counterexampleTensor_two :
    totalSolveCount counterexampleTensor 2 = 2 := by
  rw [totalSolveCount_apply, Fin.sum_univ_eight]
  simp [solveCount_apply, counterexampleTensor_apply]

private lemma meanAccuracy_counterexampleTensor_eq (l : Fin 3) :
    meanAccuracy counterexampleTensor l = (totalSolveCount counterexampleTensor l : ℝ) / 8 := by
  rw [meanAccuracy_apply, totalSolveCount_apply]
  simp only [solveRate_apply, Nat.cast_one, div_one, Nat.cast_ofNat]
  push_cast
  rfl

/-- Mean accuracy of model `0` on `counterexampleTensor` is `3 / 4`. -/
theorem meanAccuracy_counterexampleTensor_zero :
    meanAccuracy counterexampleTensor 0 = 3 / 4 := by
  rw [meanAccuracy_counterexampleTensor_eq, totalSolveCount_counterexampleTensor_zero]
  norm_num

/-- Mean accuracy of model `1` on `counterexampleTensor` is `5 / 8`. -/
theorem meanAccuracy_counterexampleTensor_one :
    meanAccuracy counterexampleTensor 1 = 5 / 8 := by
  rw [meanAccuracy_counterexampleTensor_eq, totalSolveCount_counterexampleTensor_one]
  norm_num

/-- Mean accuracy of model `2` on `counterexampleTensor` is `1 / 4`. -/
theorem meanAccuracy_counterexampleTensor_two :
    meanAccuracy counterexampleTensor 2 = 1 / 4 := by
  rw [meanAccuracy_counterexampleTensor_eq, totalSolveCount_counterexampleTensor_two]
  norm_num

/-- Average accuracy strictly orders the three models as `0 > 1 > 2`. -/
theorem meanAccuracy_counterexampleTensor_strictOrder :
    meanAccuracy counterexampleTensor 2 < meanAccuracy counterexampleTensor 1 ∧
      meanAccuracy counterexampleTensor 1 < meanAccuracy counterexampleTensor 0 := by
  rw [meanAccuracy_counterexampleTensor_zero, meanAccuracy_counterexampleTensor_one,
    meanAccuracy_counterexampleTensor_two]
  constructor <;> norm_num

/-- Uniform-prior binary Bayes score agrees with its closed form on `counterexampleTensor`. -/
theorem bayesUniformBinary_counterexampleTensor_eq_score (l : Fin 3) :
    bayesUniformBinary counterexampleTensor l =
      bayesUniformBinaryScore counterexampleTensor l := by
  rw [bayesUniformBinary_apply, bayesMean_apply, bayesUniformBinaryScore_apply,
    totalSolveCount_apply]
  simp only [Matrix.cons_val_zero, zero_add, bayesNu_apply, priorPseudoCount_apply,
    Fin.sum_univ_zero, add_zero, bayesTotalConcentration_apply, Nat.cast_ofNat, Nat.cast_one]
  have hinner (m : Fin 8) :
      (∑ k : Fin (1 + 1),
        ((catCount (fun l' m' n' ↦ if counterexampleTensor l' m' n' then (1 : Fin 2) else 0)
            l m k + 1 : ℕ) : ℝ) *
          ((![0, 1] : Fin 2 → ℝ) k - 0)) =
        (solveCount counterexampleTensor l m : ℝ) + 1 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, sub_self, mul_zero, zero_add, Matrix.cons_val_one,
      sub_zero, mul_one]
    have hcat :
        catCount (fun l' m' n' ↦ if counterexampleTensor l' m' n' then (1 : Fin 2) else 0)
            l m 1 =
          solveCount counterexampleTensor l m := by
      rw [catCount_apply, solveCount_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      cases counterexampleTensor l m n
      · simp
      · simp
    rw [hcat]
    push_cast
    rfl
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  norm_num

/-- Uniform-prior `Bayes_U@1` score of model `0` on `counterexampleTensor` is `7 / 12`. -/
theorem bayesUniformBinary_counterexampleTensor_zero :
    bayesUniformBinary counterexampleTensor 0 = 7 / 12 := by
  rw [bayesUniformBinary_counterexampleTensor_eq_score, bayesUniformBinaryScore_apply,
    totalSolveCount_counterexampleTensor_zero]
  norm_num

/-- Uniform-prior `Bayes_U@1` score of model `1` on `counterexampleTensor` is `13 / 24`. -/
theorem bayesUniformBinary_counterexampleTensor_one :
    bayesUniformBinary counterexampleTensor 1 = 13 / 24 := by
  rw [bayesUniformBinary_counterexampleTensor_eq_score, bayesUniformBinaryScore_apply,
    totalSolveCount_counterexampleTensor_one]
  norm_num

/-- Uniform-prior `Bayes_U@1` score of model `2` on `counterexampleTensor` is `5 / 12`. -/
theorem bayesUniformBinary_counterexampleTensor_two :
    bayesUniformBinary counterexampleTensor 2 = 5 / 12 := by
  rw [bayesUniformBinary_counterexampleTensor_eq_score, bayesUniformBinaryScore_apply,
    totalSolveCount_counterexampleTensor_two]
  norm_num

/-- Uniform-prior `Bayes_U@1` strictly orders the three models as `0 > 1 > 2`. -/
theorem bayesUniformBinary_counterexampleTensor_strictOrder :
    bayesUniformBinary counterexampleTensor 2 < bayesUniformBinary counterexampleTensor 1 ∧
      bayesUniformBinary counterexampleTensor 1 < bayesUniformBinary counterexampleTensor 0 := by
  rw [bayesUniformBinary_counterexampleTensor_zero, bayesUniformBinary_counterexampleTensor_one,
    bayesUniformBinary_counterexampleTensor_two]
  constructor <;> norm_num

/-! ### Decisive win matrix and strong connectivity -/

/-- Exact natural-number decisive win count matrix of `counterexampleTensor`. -/
theorem winCount_counterexampleTensor :
    winCount counterexampleTensor = !![0, 3, 6; 2, 0, 3; 2, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [winCount_apply, Fin.sum_univ_eight]
     simp only [Fin.sum_univ_one, counterexampleTensor_apply]
     decide)

/-- Exact real-valued decisive win count matrix of `counterexampleTensor`. -/
theorem winCountReal_counterexampleTensor :
    winCountReal counterexampleTensor = !![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] := by
  ext i j
  rw [winCountReal_apply, winCount_counterexampleTensor]
  fin_cases i <;> fin_cases j <;> norm_num

/-- All entries of `winCountReal counterexampleTensor` are nonnegative. -/
theorem winCountReal_counterexampleTensor_nonneg (i j : Fin 3) :
    0 ≤ winCountReal counterexampleTensor i j := by
  rw [winCountReal_apply]
  exact Nat.cast_nonneg _

/-- The win digraph of `counterexampleTensor` is strongly connected via `0 → 1 → 2 → 0`. -/
theorem winDigraph_counterexampleTensor_isStronglyConnected :
    (ProbabilityTheory.winDigraph (winCountReal counterexampleTensor)).IsStronglyConnected := by
  have h01 : (ProbabilityTheory.winDigraph (winCountReal counterexampleTensor)).Adj 0 1 := by
    rw [ProbabilityTheory.winDigraph_adj, winCountReal_counterexampleTensor]
    norm_num
  have h12 : (ProbabilityTheory.winDigraph (winCountReal counterexampleTensor)).Adj 1 2 := by
    rw [ProbabilityTheory.winDigraph_adj, winCountReal_counterexampleTensor]
    norm_num
  have h20 : (ProbabilityTheory.winDigraph (winCountReal counterexampleTensor)).Adj 2 0 := by
    rw [ProbabilityTheory.winDigraph_adj, winCountReal_counterexampleTensor]
    norm_num
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact .refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact .refl

/-! ### Bradley–Terry first-order conditions and cubic reduction -/

/-- Characteristic cubic polynomial `2 b^3 - 5 b^2 - 16 b - 15` arising from eliminating `a` in
the anchor-normalized Bradley–Terry first-order equations for `counterexampleTensor`. -/
def btCubic (b : ℝ) : ℝ :=
  2 * b ^ 3 - 5 * b ^ 2 - 16 * b - 15

/-- Definitional expansion of `btCubic`. -/
theorem btCubic_def : btCubic = fun b : ℝ ↦ 2 * b ^ 3 - 5 * b ^ 2 - 16 * b - 15 := by
  rfl

/-- Pointwise evaluation of `btCubic`. -/
@[simp]
theorem btCubic_apply (b : ℝ) : btCubic b = 2 * b ^ 3 - 5 * b ^ 2 - 16 * b - 15 := by
  rfl

/-- Explicit two-equation characterization of the anchor-normalized (`π 2 = 1`) Bradley–Terry
first-order condition on `counterexampleTensor`. -/
theorem counterexample_bradleyTerryFOC_iff_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.bradleyTerryFOC (winCountReal counterexampleTensor) ![a, b, 1] ↔
      9 = 5 * (a / (a + b)) + 8 * (a / (a + 1)) ∧
        5 = 5 * (b / (a + b)) + 3 * (b / (b + 1)) := by
  rw [ProbabilityTheory.bradleyTerryFOC_def, winCountReal_counterexampleTensor]
  constructor
  · rintro ⟨_, hk⟩
    have h0 := hk 0
    have h1 := hk 1
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
    rw [add_comm b a] at h1
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨heq0, heq1⟩
    have h0 :
        ∑ j : Fin 3, (!![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] : Fin 3 → Fin 3 → ℝ) 0 j =
          ∑ j : Fin 3,
            (!![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] 0 j +
              !![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] j 0) *
              ((![a, b, 1] : Fin 3 → ℝ) 0 / (![a, b, 1] 0 + ![a, b, 1] j)) := by
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have h1 :
        ∑ j : Fin 3, (!![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] : Fin 3 → Fin 3 → ℝ) 1 j =
          ∑ j : Fin 3,
            (!![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] 1 j +
              !![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] j 1) *
              ((![a, b, 1] : Fin 3 → ℝ) 1 / (![a, b, 1] 1 + ![a, b, 1] j)) := by
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val]
      rw [add_comm b a]
      linarith
    have h2 :
        ∑ j : Fin 3, (!![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] : Fin 3 → Fin 3 → ℝ) 2 j =
          ∑ j : Fin 3,
            (!![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] 2 j +
              !![(0 : ℝ), 3, 6; 2, 0, 3; 2, 0, 0] j 2) *
              ((![a, b, 1] : Fin 3 → ℝ) 2 / (![a, b, 1] 2 + ![a, b, 1] j)) := by
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.sum_univ_three, Matrix.cons_val_one, Matrix.cons_val]
      have hab_pos : a + b ≠ 0 := (add_pos ha hb).ne'
      have ha1_pos : a + 1 ≠ 0 := (add_pos ha zero_lt_one).ne'
      have hb1_pos : b + 1 ≠ 0 := (add_pos hb zero_lt_one).ne'
      grind
    refine ⟨fun i ↦ by fin_cases i <;> [exact ha; exact hb; exact zero_lt_one], fun k ↦ ?_⟩
    fin_cases k
    · exact h0
    · exact h1
    · exact h2

/-- Any anchor-normalized Bradley–Terry stationary point `![a, b, 1]` satisfies
`a = 3 * b ^ 2 / (2 * b + 5)`. -/
theorem counterexample_foc_step1 {a b : ℝ}
    (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal counterexampleTensor) ![a, b, 1]) :
    a = 3 * b ^ 2 / (2 * b + 5) := by
  have hpos := ((ProbabilityTheory.bradleyTerryFOC_def _ _).mp hfoc).1
  have ha : 0 < a := hpos 0
  have hb : 0 < b := hpos 1
  obtain ⟨_, heq1⟩ := (counterexample_bradleyTerryFOC_iff_pair ha hb).mp hfoc
  have hb1 : b + 1 ≠ 0 := (add_pos hb zero_lt_one).ne'
  have h2b5 : 2 * b + 5 ≠ 0 := by linarith
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hstep : 5 * (b / (a + b)) = (2 * b + 5) / (b + 1) := by
    have hsub : 5 - 3 * (b / (b + 1)) = (2 * b + 5) / (b + 1) := by
      field_simp
      ring
    linarith
  have hdiv : 5 * b / (a + b) = (2 * b + 5) / (b + 1) := by
    rw [mul_div_assoc]
    exact hstep
  have hprod : 5 * b * (b + 1) = (2 * b + 5) * (a + b) := (div_eq_div_iff hab hb1).mp hdiv
  have ha_eq : (2 * b + 5) * a = 3 * b ^ 2 := by linarith
  exact (eq_div_iff h2b5).mpr (by linarith [ha_eq])

private lemma foc_a_add_b {a b : ℝ} (h2b5 : 2 * b + 5 ≠ 0) (ha_eq : a = 3 * b ^ 2 / (2 * b + 5)) :
    a + b = 5 * b * (b + 1) / (2 * b + 5) := by
  rw [ha_eq]
  grind

private lemma foc_a_add_one {a b : ℝ} (h2b5 : 2 * b + 5 ≠ 0)
    (ha_eq : a = 3 * b ^ 2 / (2 * b + 5)) :
    a + 1 = (3 * b ^ 2 + 2 * b + 5) / (2 * b + 5) := by
  rw [ha_eq]
  grind

private lemma foc_a_term1 {a b : ℝ} (hb : b ≠ 0) (hb1 : b + 1 ≠ 0) (h2b5 : 2 * b + 5 ≠ 0)
    (ha_eq : a = 3 * b ^ 2 / (2 * b + 5)) :
    a / (a + b) = 3 * b / (5 * (b + 1)) := by
  rw [foc_a_add_b h2b5 ha_eq, ha_eq]
  grind

private lemma foc_a_term2 {a b : ℝ} (h2b5 : 2 * b + 5 ≠ 0) (hden2 : 3 * b ^ 2 + 2 * b + 5 ≠ 0)
    (ha_eq : a = 3 * b ^ 2 / (2 * b + 5)) :
    a / (a + 1) = 3 * b ^ 2 / (3 * b ^ 2 + 2 * b + 5) := by
  rw [foc_a_add_one h2b5 ha_eq, ha_eq]
  grind

private lemma foc_a_diff {b : ℝ} (hb1 : b + 1 ≠ 0) (hden2 : 3 * b ^ 2 + 2 * b + 5 ≠ 0) :
    5 * (3 * b / (5 * (b + 1))) + 8 * (3 * b ^ 2 / (3 * b ^ 2 + 2 * b + 5)) - 9 =
      3 * btCubic b / ((b + 1) * (3 * b ^ 2 + 2 * b + 5)) := by
  rw [btCubic_apply]
  grind

/-- Any anchor-normalized Bradley–Terry stationary point `![a, b, 1]` satisfies
`btCubic b = 0`. -/
theorem counterexample_foc_step2_cubic {a b : ℝ}
    (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal counterexampleTensor) ![a, b, 1]) :
    btCubic b = 0 := by
  have hpos := ((ProbabilityTheory.bradleyTerryFOC_def _ _).mp hfoc).1
  have ha : 0 < a := hpos 0
  have hb : 0 < b := hpos 1
  have ha_eq : a = 3 * b ^ 2 / (2 * b + 5) := counterexample_foc_step1 hfoc
  obtain ⟨heq0, _⟩ := (counterexample_bradleyTerryFOC_iff_pair ha hb).mp hfoc
  have h2b5 : 2 * b + 5 ≠ 0 := by linarith
  have hb1 : b + 1 ≠ 0 := (add_pos hb zero_lt_one).ne'
  have hden2 : 3 * b ^ 2 + 2 * b + 5 ≠ 0 := by nlinarith
  rw [foc_a_term1 hb.ne' hb1 h2b5 ha_eq, foc_a_term2 h2b5 hden2 ha_eq] at heq0
  have hfrac0 : 3 * btCubic b / ((b + 1) * (3 * b ^ 2 + 2 * b + 5)) = 0 := by
    linarith [heq0, foc_a_diff hb1 hden2]
  have hnum0 : 3 * btCubic b = 0 :=
    (div_eq_zero_iff.mp hfrac0).resolve_right (mul_ne_zero hb1 hden2)
  linarith

/-- Equivalence characterizing positive anchor-normalized (`π 2 = 1`) Bradley–Terry stationary
points on `counterexampleTensor` in terms of `a = 3 b^2 / (2 b + 5)` and `btCubic b = 0`. -/
theorem counterexample_bradleyTerryFOC_iff {a b : ℝ} (hb : 0 < b) :
    ProbabilityTheory.bradleyTerryFOC (winCountReal counterexampleTensor) ![a, b, 1] ↔
      a = 3 * b ^ 2 / (2 * b + 5) ∧ btCubic b = 0 := by
  constructor
  · intro hfoc
    exact ⟨counterexample_foc_step1 hfoc, counterexample_foc_step2_cubic hfoc⟩
  · rintro ⟨ha_eq, hcub⟩
    have h2b5_pos : 0 < 2 * b + 5 := by linarith
    have ha : 0 < a := by
      rw [ha_eq]
      exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hb)) h2b5_pos
    rw [counterexample_bradleyTerryFOC_iff_pair ha hb]
    have hb1 : b + 1 ≠ 0 := (add_pos hb zero_lt_one).ne'
    have hden2 : 3 * b ^ 2 + 2 * b + 5 ≠ 0 := by nlinarith
    have h2b5 : 2 * b + 5 ≠ 0 := h2b5_pos.ne'
    have hterm3 : b / (a + b) = (2 * b + 5) / (5 * (b + 1)) := by
      rw [foc_a_add_b h2b5 ha_eq]
      grind
    refine ⟨?_, ?_⟩
    · rw [foc_a_term1 hb.ne' hb1 h2b5 ha_eq, foc_a_term2 h2b5 hden2 ha_eq]
      have hdiff := foc_a_diff hb1 hden2
      rw [hcub, mul_zero, zero_div] at hdiff
      linarith
    · rw [hterm3]
      grind

/-! ### Existence and uniqueness of the cubic root `bStar` and ordering `1 < aStar < bStar` -/

/-- Endpoint value `btCubic 4 = -31`. -/
theorem btCubic_four : btCubic 4 = -31 := by
  rw [btCubic_apply]
  norm_num

/-- Endpoint value `btCubic 5 = 30`. -/
theorem btCubic_five : btCubic 5 = 30 := by
  rw [btCubic_apply]
  norm_num

/-- Continuity of `btCubic` on `ℝ`. -/
theorem continuous_btCubic : Continuous btCubic := by
  rw [btCubic_def]
  fun_prop

/-- Derivative of `btCubic` at `b` is `6 * b ^ 2 - 10 * b - 16`. -/
theorem hasDerivAt_btCubic (b : ℝ) : HasDerivAt btCubic (6 * b ^ 2 - 10 * b - 16) b := by
  rw [btCubic_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * b ^ 2)) b := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using
      (hasDerivAt_pow 3 b).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 5 * x ^ 2) (5 * (2 * b ^ 1)) b := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using
      (hasDerivAt_pow 2 b).const_mul (5 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ ↦ 16 * x) (16 * 1) b :=
    (hasDerivAt_id' b).const_mul (16 : ℝ)
  have hcomb := ((h1.sub h2).sub h3).sub (hasDerivAt_const b (15 : ℝ))
  convert hcomb using 1
  ring

/-- Positivity of `btCubic`'s derivative `6 * b ^ 2 - 10 * b - 16` for `b > 8 / 3`. -/
theorem btCubic_deriv_pos {b : ℝ} (hb : (8 : ℝ) / 3 < b) :
    0 < 6 * b ^ 2 - 10 * b - 16 := by
  have hfac : 6 * b ^ 2 - 10 * b - 16 = 2 * (3 * b - 8) * (b + 1) := by ring
  rw [hfac]
  have h1 : 0 < 3 * b - 8 := by linarith
  have h2 : 0 < b + 1 := by linarith
  positivity

/-- `btCubic` is strictly increasing on `(8 / 3, ∞)`. -/
theorem btCubic_strictMonoOn : StrictMonoOn btCubic (Set.Ioi ((8 : ℝ) / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) continuous_btCubic.continuousOn fun x hx ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hx
  rw [(hasDerivAt_btCubic x).deriv]
  exact btCubic_deriv_pos hx

/-- `btCubic` has a unique root in the open interval `(4, 5)`. -/
theorem existsUnique_btCubic_root_Ioo :
    ∃! b : ℝ, b ∈ Set.Ioo (4 : ℝ) 5 ∧ btCubic b = 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (btCubic 4) (btCubic 5) := by
    rw [btCubic_four, btCubic_five]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨b, hb_icc, hb_root⟩ :=
    intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5) continuous_btCubic.continuousOn h0_mem
  have hb_ne4 : b ≠ 4 := fun h ↦ by
    rw [h, btCubic_four] at hb_root
    norm_num at hb_root
  have hb_ne5 : b ≠ 5 := fun h ↦ by
    rw [h, btCubic_five] at hb_root
    norm_num at hb_root
  have hb_ioo : b ∈ Set.Ioo (4 : ℝ) 5 :=
    ⟨lt_of_le_of_ne hb_icc.1 hb_ne4.symm, lt_of_le_of_ne hb_icc.2 hb_ne5⟩
  refine ⟨b, ⟨hb_ioo, hb_root⟩, fun b' ⟨hb'_ioo, hb'_root⟩ ↦ ?_⟩
  have hb_i : b ∈ Set.Ioi ((8 : ℝ) / 3) := lt_trans (by norm_num) hb_ioo.1
  have hb'_i : b' ∈ Set.Ioi ((8 : ℝ) / 3) := lt_trans (by norm_num) hb'_ioo.1
  exact btCubic_strictMonoOn.injOn hb'_i hb_i (hb'_root.trans hb_root.symm)

/-- `btCubic` has a unique positive root on `(0, ∞)`. -/
theorem existsUnique_btCubic_root_pos :
    ∃! b : ℝ, 0 < b ∧ btCubic b = 0 := by
  obtain ⟨b, ⟨hb_ioo, hb_root⟩, hb_uniq⟩ := existsUnique_btCubic_root_Ioo
  refine ⟨b, ⟨lt_trans (by norm_num) hb_ioo.1, hb_root⟩, fun b' ⟨hb'_pos, hb'_root⟩ ↦ ?_⟩
  have hb'_gt4 : 4 < b' := by
    by_contra hle
    push Not at hle
    have hle_neg : btCubic b' ≤ -15 := by
      have hid : btCubic b' = b' * (2 * (b' - 4) * (b' + 3 / 2) - 4) - 15 := by
        rw [btCubic_apply]
        ring
      have hfac : 2 * (b' - 4) * (b' + 3 / 2) - 4 ≤ 0 := by nlinarith
      rw [hid]
      nlinarith
    linarith
  have hb'_lt5 : b' < 5 := by
    by_contra hge
    push Not at hge
    have hge_pos : 30 ≤ btCubic b' := by
      have hid : btCubic b' = (b' - 5) * (2 * b' ^ 2 + 5 * b' + 9) + 30 := by
        rw [btCubic_apply]
        ring
      rw [hid]
      nlinarith
    linarith
  exact hb_uniq b' ⟨⟨hb'_gt4, hb'_lt5⟩, hb'_root⟩

/-- Unique positive root `b★ ∈ (4, 5)` of `btCubic`, representing the Bradley–Terry strength of
model `1` under the anchor normalization `π 2 = 1`. -/
noncomputable def bStar : ℝ :=
  Classical.choose existsUnique_btCubic_root_Ioo.exists

/-- `bStar` lies in the open interval `(4, 5)`. -/
theorem bStar_mem_Ioo : bStar ∈ Set.Ioo (4 : ℝ) 5 :=
  (Classical.choose_spec existsUnique_btCubic_root_Ioo.exists).1

/-- `bStar` is a root of `btCubic`. -/
theorem btCubic_bStar : btCubic bStar = 0 :=
  (Classical.choose_spec existsUnique_btCubic_root_Ioo.exists).2

/-- `bStar` is strictly positive. -/
theorem bStar_pos : 0 < bStar :=
  lt_trans (by norm_num) bStar_mem_Ioo.1

/-- Uniqueness of `bStar` among roots of `btCubic` in `(4, 5)`. -/
theorem bStar_unique_Ioo {b : ℝ} (hb : b ∈ Set.Ioo (4 : ℝ) 5) (hroot : btCubic b = 0) :
    b = bStar :=
  existsUnique_btCubic_root_Ioo.unique ⟨hb, hroot⟩ ⟨bStar_mem_Ioo, btCubic_bStar⟩

/-- Uniqueness of `bStar` among all positive roots of `btCubic`. -/
theorem bStar_unique_pos {b : ℝ} (hb : 0 < b) (hroot : btCubic b = 0) : b = bStar :=
  existsUnique_btCubic_root_pos.unique ⟨hb, hroot⟩ ⟨bStar_pos, btCubic_bStar⟩

/-- Anchor-normalized (`π 2 = 1`) Bradley–Terry strength `a★ = 3 (b★)² / (2 b★ + 5)` of model `0`.
-/
noncomputable def aStar : ℝ :=
  3 * bStar ^ 2 / (2 * bStar + 5)

/-- Definitional formula for `aStar`. -/
theorem aStar_def : aStar = 3 * bStar ^ 2 / (2 * bStar + 5) := by
  rfl

/-- `aStar` is strictly positive. -/
theorem aStar_pos : 0 < aStar := by
  rw [aStar_def]
  have hb : 0 < bStar := bStar_pos
  have hden : 0 < 2 * bStar + 5 := by linarith
  positivity

/-- Strict inequality `aStar < bStar`, derived from `bStar < 5`. -/
theorem aStar_lt_bStar : aStar < bStar := by
  rw [aStar_def]
  have hb_pos : 0 < bStar := bStar_pos
  have hb_lt5 : bStar < 5 := bStar_mem_Ioo.2
  have hden : 0 < 2 * bStar + 5 := by linarith
  rw [div_lt_iff₀ hden]
  nlinarith

/-- `(aStar, bStar, 1)` satisfies the Bradley–Terry first-order condition on
`counterexampleTensor`. -/
theorem bradleyTerryFOC_counterexample_anchor :
    ProbabilityTheory.bradleyTerryFOC (winCountReal counterexampleTensor) ![aStar, bStar, 1] :=
  (counterexample_bradleyTerryFOC_iff bStar_pos).mpr ⟨aStar_def, btCubic_bStar⟩

/-- Strict inequality `1 < aStar`, proved by contradiction against the first-order equation for
model `0`. -/
theorem one_lt_aStar : 1 < aStar := by
  by_contra hle
  push Not at hle
  have ha_pos : 0 < aStar := aStar_pos
  have ha_lt_b : aStar < bStar := aStar_lt_bStar
  have heq0 :
      9 = 5 * (aStar / (aStar + bStar)) + 8 * (aStar / (aStar + 1)) :=
    ((counterexample_bradleyTerryFOC_iff_pair ha_pos bStar_pos).mp
      bradleyTerryFOC_counterexample_anchor).1
  have hterm1 : aStar / (aStar + bStar) ≤ 1 / 2 :=
    (div_le_div_iff₀ (add_pos ha_pos bStar_pos) zero_lt_two).mpr (by linarith)
  have hterm2 : aStar / (aStar + 1) ≤ 1 / 2 :=
    (div_le_div_iff₀ (add_pos ha_pos zero_lt_one) zero_lt_two).mpr (by linarith)
  linarith

/-! ### Unique Bradley–Terry ML ranking `1 > 0 > 2` and Kendall's `τ_b` disagreement -/

/-- `![aStar, bStar, 1]` is a positive global maximizer of `bradleyTerryLogLik` on
`counterexampleTensor` with anchor `π 2 = 1`. -/
theorem isMaxOn_bradleyTerryLogLik_counterexample_anchor :
    IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
      {p | ∀ i, 0 < p i} ![aStar, bStar, 1] := by
  have hpos : ∀ i : Fin 3, 0 < (![aStar, bStar, 1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> [exact aStar_pos; exact bStar_pos; exact zero_lt_one]
  exact (ProbabilityTheory.isMaxOn_pos_bradleyTerryLogLik_iff_foc
    winCountReal_counterexampleTensor_nonneg hpos).mpr bradleyTerryFOC_counterexample_anchor

/-- `![aStar, bStar, 1]` is the unique positive Bradley–Terry ML maximizer on
`counterexampleTensor` with `π 2 = 1`. -/
theorem existsUnique_bradleyTerry_maximizer_counterexample_anchor :
    ∃! π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ π 2 = 1 ∧
      IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
        {p | ∀ i, 0 < p i} π := by
  have hpos : ∀ i : Fin 3, 0 < (![aStar, bStar, 1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> [exact aStar_pos; exact bStar_pos; exact zero_lt_one]
  have huniq := ProbabilityTheory.existsUnique_bradleyTerry_maximizer_at_anchor
    winCountReal_counterexampleTensor_nonneg winDigraph_counterexampleTensor_isStronglyConnected 2
  refine ⟨![aStar, bStar, 1], ⟨hpos, rfl, isMaxOn_bradleyTerryLogLik_counterexample_anchor⟩, ?_⟩
  intro π hπ
  exact huniq.unique hπ ⟨hpos, rfl, isMaxOn_bradleyTerryLogLik_counterexample_anchor⟩

/-- Every positive Bradley–Terry ML maximizer `π` on `counterexampleTensor` is a positive scalar
multiple of `![aStar, bStar, 1]`. -/
theorem counterexample_bt_maximizer_eq_smul {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i)
    (hmax : IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
      {p | ∀ i, 0 < p i} π) :
    ∃ c : ℝ, 0 < c ∧ π = c • (![aStar, bStar, 1] : Fin 3 → ℝ) := by
  have hpos : ∀ i : Fin 3, 0 < (![aStar, bStar, 1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> [exact aStar_pos; exact bStar_pos; exact zero_lt_one]
  exact ProbabilityTheory.isMaxOn_pos_bradleyTerryLogLik_eq_smul
    winCountReal_counterexampleTensor_nonneg winDigraph_counterexampleTensor_isStronglyConnected
    hpos hπ isMaxOn_bradleyTerryLogLik_counterexample_anchor hmax

/-- Every positive Bradley–Terry ML maximizer `π` on `counterexampleTensor` strictly ranks the
models as `1 > 0 > 2`. -/
theorem counterexample_bt_maximizer_strictOrder {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i)
    (hmax : IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
      {p | ∀ i, 0 < p i} π) :
    π 2 < π 0 ∧ π 0 < π 1 := by
  obtain ⟨c, hc, hsmul⟩ := counterexample_bt_maximizer_eq_smul hπ hmax
  have h0 : π 0 = c * aStar := by simp [hsmul]
  have h1 : π 1 = c * bStar := by simp [hsmul]
  have h2 : π 2 = c := by simp [hsmul]
  rw [h0, h1, h2]
  exact ⟨(lt_mul_iff_one_lt_right hc).mpr one_lt_aStar,
    mul_lt_mul_of_pos_left aStar_lt_bStar hc⟩

/-- Every centered log-strength Bradley–Terry ML minimizer `θ` on `counterexampleTensor` strictly
ranks the models as `1 > 0 > 2`. -/
theorem counterexample_centered_minimizer_strictOrder {θ : EuclideanSpace ℝ (Fin 3)}
    (hmin : IsMinOn (ProbabilityTheory.bradleyTerryNegLogLik (winCountReal counterexampleTensor))
      (ProbabilityTheory.bradleyTerryCenteredSet (Fin 3)) θ) :
    θ 2 < θ 0 ∧ θ 0 < θ 1 := by
  have hfoc :
      ProbabilityTheory.bradleyTerryFOC (winCountReal counterexampleTensor)
        (fun i ↦ Real.exp (θ i)) :=
    (ProbabilityTheory.isMinOn_centered_bradleyTerryNegLogLik_iff_foc
      winCountReal_counterexampleTensor_nonneg θ).mp hmin
  have hexp_pos : ∀ i : Fin 3, 0 < Real.exp (θ i) := fun i ↦ Real.exp_pos (θ i)
  have hmax :
      IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
        {p | ∀ i, 0 < p i} (fun i ↦ Real.exp (θ i)) :=
    (ProbabilityTheory.isMaxOn_pos_bradleyTerryLogLik_iff_foc
      winCountReal_counterexampleTensor_nonneg hexp_pos).mpr hfoc
  have hord := counterexample_bt_maximizer_strictOrder hexp_pos hmax
  exact ⟨Real.exp_lt_exp.mp hord.1, Real.exp_lt_exp.mp hord.2⟩

private lemma kendallTauB_order_012_vs_102 {x y : Fin 3 → ℝ}
    (hx : x 2 < x 1 ∧ x 1 < x 0) (hy : y 2 < y 0 ∧ y 0 < y 1) :
    ProbabilityTheory.kendallTauB x y = 1 / 3 := by
  rw [ProbabilityTheory.kendallTauB_def, ProbabilityTheory.kendallConcordanceDiff_def,
    ProbabilityTheory.kendallPairNonTies_def, ProbabilityTheory.kendallPairNonTies_def]
  simp only [Fin.sum_univ_three, sub_self, Real.sign_zero, mul_zero, add_zero, zero_add]
  have hx01 : Real.sign (x 0 - x 1) = 1 := Real.sign_of_pos (sub_pos.mpr hx.2)
  have hx10 : Real.sign (x 1 - x 0) = -1 := Real.sign_of_neg (sub_neg.mpr hx.2)
  have hx02 : Real.sign (x 0 - x 2) = 1 := Real.sign_of_pos (sub_pos.mpr (hx.1.trans hx.2))
  have hx20 : Real.sign (x 2 - x 0) = -1 := Real.sign_of_neg (sub_neg.mpr (hx.1.trans hx.2))
  have hx12 : Real.sign (x 1 - x 2) = 1 := Real.sign_of_pos (sub_pos.mpr hx.1)
  have hx21 : Real.sign (x 2 - x 1) = -1 := Real.sign_of_neg (sub_neg.mpr hx.1)
  have hy01 : Real.sign (y 0 - y 1) = -1 := Real.sign_of_neg (sub_neg.mpr hy.2)
  have hy10 : Real.sign (y 1 - y 0) = 1 := Real.sign_of_pos (sub_pos.mpr hy.2)
  have hy02 : Real.sign (y 0 - y 2) = 1 := Real.sign_of_pos (sub_pos.mpr hy.1)
  have hy20 : Real.sign (y 2 - y 0) = -1 := Real.sign_of_neg (sub_neg.mpr hy.1)
  have hy12 : Real.sign (y 1 - y 2) = 1 := Real.sign_of_pos (sub_pos.mpr (hy.1.trans hy.2))
  have hy21 : Real.sign (y 2 - y 1) = -1 := Real.sign_of_neg (sub_neg.mpr (hy.1.trans hy.2))
  rw [hx01, hx10, hx02, hx20, hx12, hx21, hy01, hy10, hy02, hy20, hy12, hy21]
  norm_num
  rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Kendall's `τ_b` between `meanAccuracy counterexampleTensor` (`0 > 1 > 2`) and any positive
Bradley–Terry ML maximizer `π` (`1 > 0 > 2`) equals `1 / 3`. -/
theorem kendallTauB_meanAccuracy_bt_maximizer {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i)
    (hmax : IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
      {p | ∀ i, 0 < p i} π) :
    ProbabilityTheory.kendallTauB (meanAccuracy counterexampleTensor) π = 1 / 3 :=
  kendallTauB_order_012_vs_102 meanAccuracy_counterexampleTensor_strictOrder
    (counterexample_bt_maximizer_strictOrder hπ hmax)

/-- Kendall's `τ_b` between `bayesUniformBinary counterexampleTensor` (`0 > 1 > 2`) and any
positive Bradley–Terry ML maximizer `π` (`1 > 0 > 2`) equals `1 / 3`. -/
theorem kendallTauB_bayesUniformBinary_bt_maximizer {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i)
    (hmax : IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
      {p | ∀ i, 0 < p i} π) :
    ProbabilityTheory.kendallTauB (bayesUniformBinary counterexampleTensor) π = 1 / 3 :=
  kendallTauB_order_012_vs_102 bayesUniformBinary_counterexampleTensor_strictOrder
    (counterexample_bt_maximizer_strictOrder hπ hmax)

/-- Kendall's `τ_b` between `meanAccuracy counterexampleTensor` (`0 > 1 > 2`) and any centered
Bradley–Terry ML minimizer `θ` (`1 > 0 > 2`) equals `1 / 3`. -/
theorem kendallTauB_meanAccuracy_centered_minimizer {θ : EuclideanSpace ℝ (Fin 3)}
    (hmin : IsMinOn (ProbabilityTheory.bradleyTerryNegLogLik (winCountReal counterexampleTensor))
      (ProbabilityTheory.bradleyTerryCenteredSet (Fin 3)) θ) :
    ProbabilityTheory.kendallTauB (meanAccuracy counterexampleTensor) θ = 1 / 3 :=
  kendallTauB_order_012_vs_102 meanAccuracy_counterexampleTensor_strictOrder
    (counterexample_centered_minimizer_strictOrder hmin)

/-- Kendall's `τ_b` between `bayesUniformBinary counterexampleTensor` (`0 > 1 > 2`) and any
centered Bradley–Terry ML minimizer `θ` (`1 > 0 > 2`) equals `1 / 3`. -/
theorem kendallTauB_bayesUniformBinary_centered_minimizer {θ : EuclideanSpace ℝ (Fin 3)}
    (hmin : IsMinOn (ProbabilityTheory.bradleyTerryNegLogLik (winCountReal counterexampleTensor))
      (ProbabilityTheory.bradleyTerryCenteredSet (Fin 3)) θ) :
    ProbabilityTheory.kendallTauB (bayesUniformBinary counterexampleTensor) θ = 1 / 3 :=
  kendallTauB_order_012_vs_102 bayesUniformBinary_counterexampleTensor_strictOrder
    (counterexample_centered_minimizer_strictOrder hmin)

/-- Main counterexample summary: on the strongly connected `L = 3, M = 8, N = 1` tensor
`counterexampleTensor`, both `meanAccuracy` and `bayesUniformBinary` induce `0 > 1 > 2`, there is
a unique centered Bradley–Terry ML minimizer and a unique anchor-normalized positive Bradley–Terry
ML maximizer (`π 2 = 1`), and every positive Bradley–Terry ML maximizer strictly ranks `1 > 0 > 2`
with Kendall's `τ_b = 1 / 3 < 1` against both marginal rankings. -/
theorem counterexample_avg_bt_disagreement :
    (ProbabilityTheory.winDigraph (winCountReal counterexampleTensor)).IsStronglyConnected ∧
      (meanAccuracy counterexampleTensor 2 < meanAccuracy counterexampleTensor 1 ∧
        meanAccuracy counterexampleTensor 1 < meanAccuracy counterexampleTensor 0) ∧
      (bayesUniformBinary counterexampleTensor 2 < bayesUniformBinary counterexampleTensor 1 ∧
        bayesUniformBinary counterexampleTensor 1 < bayesUniformBinary counterexampleTensor 0) ∧
      (∃! θ : EuclideanSpace ℝ (Fin 3),
        θ ∈ ProbabilityTheory.bradleyTerryCenteredSet (Fin 3) ∧
          IsMinOn (ProbabilityTheory.bradleyTerryNegLogLik (winCountReal counterexampleTensor))
            (ProbabilityTheory.bradleyTerryCenteredSet (Fin 3)) θ) ∧
      (∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) →
        IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal counterexampleTensor))
          {p | ∀ i, 0 < p i} π →
          π 2 < π 0 ∧ π 0 < π 1 ∧
            ProbabilityTheory.kendallTauB (meanAccuracy counterexampleTensor) π = 1 / 3 ∧
            ProbabilityTheory.kendallTauB (bayesUniformBinary counterexampleTensor) π =
              1 / 3) := by
  refine ⟨winDigraph_counterexampleTensor_isStronglyConnected,
    meanAccuracy_counterexampleTensor_strictOrder,
    bayesUniformBinary_counterexampleTensor_strictOrder,
    ProbabilityTheory.existsUnique_isMinOn_bradleyTerryNegLogLik
      winCountReal_counterexampleTensor_nonneg
      winDigraph_counterexampleTensor_isStronglyConnected,
    fun π hπ hmax ↦ ?_⟩
  have hord := counterexample_bt_maximizer_strictOrder hπ hmax
  exact ⟨hord.1, hord.2, kendallTauB_meanAccuracy_bt_maximizer hπ hmax,
    kendallTauB_bayesUniformBinary_bt_maximizer hπ hmax⟩

end Papers.arxiv_2603_10960
